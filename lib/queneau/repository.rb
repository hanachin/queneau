# frozen_string_literal: true

module Queneau
  # Only the temporary worktree is ever staged or committed. The original
  # checkout is updated only after the last check.
  class Repository
    RUBY_EXTENSIONS = %w[.rb .rake .gemspec .ru .rabl .rjb .thor .jbuilder .podspec].freeze
    RUBY_NAMES = %w[Gemfile Rakefile Guardfile Podfile Capfile Thorfile Brewfile Vagrantfile].freeze
    GIT_ENV = %w[GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE GIT_PREFIX
                 GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES].to_h { |key| [key, nil] }.freeze

    def self.ruby_path?(path, text = nil)
      return true if RUBY_EXTENSIONS.include?(File.extname(path)) || RUBY_NAMES.include?(File.basename(path))
      return false unless File.extname(path).empty?

      header = text ? text.b.lines.first : File.open(path, 'rb', &:gets)
      header&.match?(%r{\A\#!.*(?:/|\s)ruby(?:\d+(?:\.\d+)*)?(?:\s|$)})
    end

    def self.open
      root = new(Dir.pwd).git('rev-parse', '--show-toplevel').chomp
      new(root)
    end

    def initialize(root)
      @root = root
    end

    def git(*args, input: '')
      out, err, status = Open3.capture3(GIT_ENV, 'git', '--literal-pathspecs', *args,
                                        chdir: @root, stdin_data: input, binmode: true)
      raise Error, "git #{args.first} failed: #{err.strip}" unless status.success?

      out.force_encoding(Encoding::UTF_8)
    end

    def resolve(ref)
      git('rev-parse', '--verify', '--end-of-options', "#{ref}^{commit}").chomp
    end

    def tree(ref)
      git('rev-parse', '--verify', "#{ref}^{tree}").chomp
    end

    def isolated(base)
      Dir.mktmpdir('queneau-') do |dir|
        work = File.join(dir, 'tree')
        git('worktree', 'add', '--quiet', '--detach', work, base)
        begin
          Dir.chdir(work) { yield self.class.new(work) }
        ensure
          git('worktree', 'remove', '--force', work)
        end
      end
    end

    def tracked
      git('ls-files', '--stage', '-z').split("\0").filter_map do |record|
        meta, path = record.split("\t", 2)
        path if meta.start_with?('100644 ', '100755 ') && path.valid_encoding?
      end.to_set
    end

    def check_worktree!(tree)
      return if git('write-tree').chomp == tree && git('diff-files', '--name-only', '-z').empty?

      raise Error, 'temporary worktree does not match the verified tree'
    end

    def read(path)
      raise Error, "not a regular file: #{path}" if File.symlink?(path) || !File.file?(path)

      File.binread(path).force_encoding(Encoding::UTF_8)
    end

    def stage(previous, edits, **verification)
      edits.each do |path, versions|
        raise Error, "changed during analysis: #{path}" unless read(path) == versions.first

        File.binwrite(path, versions.last)
      end
      git('add', '--pathspec-from-file=-', '--pathspec-file-nul', input: "#{edits.keys.join("\0")}\0")
      staged = git('write-tree').chomp
      verify_trees(previous, staged, edits, **verification)
      staged
    end

    def commit(parent, staged, message)
      git('commit', '--quiet', '--file=-', input: message)
      head = resolve('HEAD')
      unless git('show', '-s', '--format=%P', head).chomp == parent && tree(head) == staged
        raise Error, 'commit differs from the verified parent or tree'
      end

      head
    end

    def patch(base, final)
      git('diff', '--no-ext-diff', '--no-textconv', '--no-color', '--binary', base, final, '--')
    end

    def parent(commit)
      parents = git('show', '-s', '--format=%P', commit).split
      raise Error, "verification requires a single parent for #{commit}" unless parents.one?

      parents.first
    end

    # Re-read Git objects. A clean filter, hook or different file mode must
    # never silently change the patch that passed the in-memory checks.
    def verify_trees(before, after, expected = nil, pool: VerificationPool.new, **verification, &report)
      raw = git('diff-tree', '--no-commit-id', '--no-renames', '--no-abbrev',
                '--raw', '-r', '-z', before, after, '--')
      matches = with_versions(pool, before, after) do
        pool.map(raw.split("\0").each_slice(2)) do |(header, path), worker|
          [path, verify_file(header, path, expected, worker, explain: pool.explainer, **verification)]
        end
      end
      paths = matches.map(&:first)
      raise Error, 'empty change' if paths.empty?
      raise Error, 'staged paths differ from selection' if expected && paths.sort != expected.keys.sort

      matches.each(&report) if report
      paths
    end

    private

    def with_versions(pool, before, after, &)
      return yield unless pool.types

      pool.types.workspace.comparing(self, before, after, &)
    end

    def verify_file(header, path, expected, worker, **verification)
      old_mode, new_mode, old_id, new_id, status = header.delete_prefix(':').split
      unless status == 'M' && old_mode == new_mode && %w[100644 100755].include?(old_mode)
        raise Error, "unexpected change: #{path}"
      end

      old_text = git('cat-file', 'blob', old_id)
      new_text = git('cat-file', 'blob', new_id)
      raise Error, "unexpected path: #{path}" unless self.class.ruby_path?(path, old_text)

      versions = expected ? expected[path] : [old_text, new_text]
      unless versions && versions.first == old_text && versions.last == new_text
        raise Error, "staged content differs from selected edits: #{path}"
      end

      Verifier.verify_steps!(versions, path, worker, **verification)
    end
  end
end
