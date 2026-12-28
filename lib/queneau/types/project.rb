# frozen_string_literal: true

require_relative 'options'

module Queneau
  module Types
    # One immutable input for a complete analysis. In particular, changing a
    # caller changes the key even if the definition and call site are intact.
    class Project
      MAX_FILES = 512
      MAX_BYTES = 8 * 1024 * 1024
      MANIFESTS = %w[Gemfile Gemfile.lock .ruby-version rbs_collection.yaml rbs_collection.lock.yaml
                     typeprof.conf.jsonc].freeze

      def self.relevant?(path)
        path.end_with?('.rb', '.rbs') || MANIFESTS.include?(path)
      end

      def self.directory
        new(Directory.new.files)
      rescue SystemCallError
        raise Unavailable, 'cannot read project files'
      end

      def self.git(repo, ref)
        new(Tree.new(repo, ref).files)
      end

      def self.relative(path)
        name = File.expand_path(path).delete_prefix("#{Dir.pwd}/")
        if name.empty? || name.start_with?('/') || !name.valid_encoding? || name.split('/').include?('.git')
          raise Unavailable, 'unsupported source path'
        end

        name
      end

      attr_reader :files, :id

      def initialize(files)
        raise Unavailable, 'project too large' if files.size > MAX_FILES || files.values.sum(&:bytesize) > MAX_BYTES

        @files = files.sort.to_h.transform_values { |s| s.frozen? ? s : s.dup.freeze }.freeze
        manifest = @files.map { |path, text| [path, Digest::SHA256.hexdigest(text)] }
        @id = Digest::SHA256.hexdigest(JSON.generate(manifest)).freeze
      end

      def overlay(changes)
        updates = changes.transform_keys { |path| self.class.relative(path) }
        return self if updates.all? { |path, text| @files[path] == text }

        self.class.new(@files.merge(updates))
      end

      def ruby_files
        @ruby_files ||= @files.select { |path, _| path.end_with?('.rb') }.freeze
      end

      def index
        @index ||= Index.new(ruby_files)
      end

      def signatures
        @signatures ||= @files.select { |path, _| path.start_with?('sig/') && path.end_with?('.rbs') }.freeze
      end

      # No gitignore filtering. An untracked caller may change inference.
      class Directory
        def initialize
          @files = {}
          @size = 0
          @todo = ['.']
        end

        def files
          until @todo.empty?
            dir = @todo.pop
            Dir.each_child(dir) do |name|
              next if name == '.git'

              visit(File.join(dir, name).delete_prefix('./'))
            end
          end
          @files
        end

        private

        def visit(path)
          stat = File.lstat(path)
          raise Unavailable, 'symbolic link in type input' if stat.symlink?
          return @todo << path if stat.directory?
          return unless Project.relevant?(path)
          raise Unavailable, 'invalid project file' unless path.valid_encoding? && stat.file?

          @size += stat.size
          raise Unavailable, 'project too large' if @files.size >= MAX_FILES || @size > MAX_BYTES

          @files[path] = read(path, stat.size)
        end

        def read(path, size)
          text = (File.binread(path, size + 1) || +'').force_encoding(Encoding::UTF_8)
          raise Unavailable, 'project changed during analysis' unless text.bytesize == size

          text
        end
      end

      # Read exact blobs in one batch, with no filters or temporary checkout.
      class Tree
        def initialize(repo, ref)
          @repo = repo
          @ref = ref
        end

        def files
          entries = manifest
          return {} if entries.empty?

          verify_size(entries)
          input = entries.values.map(&:first).join("\n") << "\n"
          data = @repo.git('cat-file', '--batch', input: input).b
          read(entries, data)
        end

        private

        def manifest
          @repo.git('ls-tree', '-r', '-l', '-z', @ref, '--').split("\0").each_with_object({}) do |row, result|
            meta, path = row.split("\t", 2)
            mode, kind, id, size = meta.split
            unless kind == 'blob' && %w[100644 100755].include?(mode)
              raise Unavailable, 'unsupported link or submodule in type input'
            end
            next unless Project.relevant?(path)
            raise Unavailable, 'invalid project path' unless path.valid_encoding?

            result[path] = [id, Integer(size)]
          end
        end

        def verify_size(entries)
          return if entries.size <= MAX_FILES && entries.values.sum(&:last) <= MAX_BYTES

          raise Unavailable, 'project too large'
        end

        def read(entries, data)
          offset = 0
          result = entries.transform_values do |id, size|
            header = "#{id} blob #{size}\n"
            raise Unavailable, 'invalid git blob header' unless data.byteslice(offset, header.bytesize) == header

            offset += header.bytesize
            text = data.byteslice(offset, size)
            offset += size + 1
            raise Unavailable, 'invalid git blob length' unless data.getbyte(offset - 1) == 10

            text.force_encoding(Encoding::UTF_8)
          end
          raise Unavailable, 'unexpected git data' unless offset == data.bytesize

          result
        end
      end
    end
  end
end
