# frozen_string_literal: true

module Queneau
  # All RuboCop internals are confined to this adapter. Discovery uses one
  # traversal per file. Only a fresh, single-cop investigation can supply edits.
  class Inspector
    Batch = Data.define(:text, :pending, :unsafe, :rewrite)
    OPTIONS = { autocorrect: true, safe_autocorrect: false, raise_error: true }.freeze

    def initialize(only)
      RuboCop::PathUtil.reset_pwd
      @store = RuboCop::ConfigStore.new
      @only = only
      @registries = {}
    end

    def targets(paths: [], tracked: nil)
      targets = RuboCop::TargetFinder.new(@store, force_exclusion: true).find(paths, :only_recognized_file_types)
      paths = targets.filter_map do |absolute|
        path = absolute.delete_prefix("#{Dir.pwd}/")
        next if tracked && !tracked.include?(path)
        next unless File.file?(path) && File.realpath(path) == absolute
        next unless Repository.ruby_path?(path)

        next if @store.for_file(absolute).file_to_exclude?(absolute)

        path
      end
      validate_cops
      paths.uniq.sort
    end

    def stdin_target?(path, text)
      file = File.expand_path(path)
      config = @store.for_file(file)
      validate_cops
      Repository.ruby_path?(path, text) && !@store.for_pwd.file_to_exclude?(file) && !config.file_to_exclude?(file)
    end

    def validate_cops
      @store.for_pwd
      missing = @only - registry([]).names
      raise Error, "unknown cop(s) #{missing.join(', ')}" unless missing.empty?
    end

    def discover(path, text)
      _, fixes = investigate(path, text, @only)
      fixes.map(&:cop_name).uniq.sort
    end

    def propose(path, text, cop)
      corrected, fixes = investigate(path, text, [cop])
      raise Error, "unexpected corrections for #{cop}" unless fixes.all? { |f| f.cop_name == cop }
      raise Error, "edit without offense for #{cop}" if corrected && fixes.empty?

      ordered = fixes.sort_by { |f| [f.location.begin_pos, f.location.end_pos, f.message] }
      rewrite = ->(index) { ordered.fetch(index).corrector.rewrite }
      Batch.new(corrected || text, ordered.size, fixes.any? { |f| !f.correction_safe }, rewrite)
    end

    private

    def registry(names)
      # RuboCop owns the set of public cops, including loaded plugins.
      @available ||= RuboCop::Cop::Registry.new(RuboCop::Cop::Registry.all, OPTIONS)
      return @available if names.empty?

      @registries[names] ||= @available.filter_by_badge(OPTIONS) { |badge| names.include?(badge.to_s) }
    end

    def processed_source(path, text, names)
      file = File.expand_path(path)
      config = @store.for_file(file).validate_parser_engine
      source = RuboCop::ProcessedSource.new(text.dup, config.target_ruby_version, file,
                                            parser_engine: config.parser_engine)
      raise Unsupported, 'RuboCop parse error' unless source.valid_syntax?
      raise Unsupported, 'RuboCop normalized the input' unless source.buffer.source.b == text.b

      source.config = config
      source.registry = registry(names)
      source
    end

    def investigate(path, text, names)
      source = processed_source(path, text, names)
      # Every proposal is for an in-memory revision. Deferring the team's
      # writes alone still lets a cop change permissions during inspection.
      options = OPTIONS.merge(stdin: text.dup)
      team = RuboCop::Cop::Team.mobilize(source.registry, source.config, options)
      report = team.investigate(source)
      unless report.errors.empty? && team.errors.empty? && team.warnings.empty?
        raise Error, "RuboCop inspection failed for #{path}"
      end

      fixes = report.offenses.select { |o| o.corrected? && !o.corrected_with_todo? && o.corrector }
      [team.updated_source_file? ? options.fetch(:stdin) : nil, fixes]
    end
  end
end
