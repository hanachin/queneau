# frozen_string_literal: true

module Queneau
  # Use MRI's own parsers for validation, independent of the gem used by RuboCop.
  class Verifier
    Result = Data.define(:reason, :matched_by, :evidence) do
      def initialize(reason:, matched_by:, evidence: nil) = super
    end

    DEFAULT_SOURCES = %w[ast iseq].freeze
    SOURCES = (DEFAULT_SOURCES + %w[flow]).freeze
    ALL_SOURCES = (SOURCES + %w[guards]).freeze
    PARSERS = %w[prism parse.y].freeze
    DEFAULTS = { sources: DEFAULT_SOURCES, parsers: %w[prism].freeze, compare_node_ids: false, compare_warnings: false,
                 compare_trace_events: false, compare_comment_whitespace: false, compare_empty_comments: false,
                 compare_line_numbers: false, compare_local_variable_names: false, compare_vcall: true }.freeze

    def self.policy(**options)
      unknown = options.keys - DEFAULTS.keys
      raise ArgumentError, "unknown comparison: #{unknown.first}" unless unknown.empty?

      policy = DEFAULTS.merge(options)
      policy[:sources] = ordered(policy[:sources], ALL_SOURCES, 'sources')
      policy[:parsers] = ordered(policy[:parsers], PARSERS, 'parsers')
      if policy[:compare_node_ids] || policy[:compare_trace_events]
        raise Error, 'node-ids and trace-events require iseq in --sources' unless policy[:sources].include?('iseq')

        policy[:sources] = ['iseq'].freeze
      end
      policy
    end

    def self.ordered(values, choices, name)
      raise Error, "invalid --#{name}" if values.empty? || !(values - choices).empty?

      values.uniq.freeze
    end

    def self.compilers(sources:, parsers:, **)
      return [] unless sources.intersect?(%w[iseq flow])

      parser_ids(parsers)
    end

    def self.parser_ids(parsers)
      parsers.map { |parser| parser == 'parse.y' ? :parsey : :prism }
    end

    def self.parse(text, path)
      unless text.encoding == Encoding::UTF_8 && text.valid_encoding? &&
             !text.start_with?("\uFEFF") && !text.include?("\r") && !text.include?("\0")
        raise Unsupported, 'requires UTF-8, LF and no BOM or NUL'
      end

      result = Ruby::Prism.parse(text, filepath: path)
      raise Unsupported, 'syntax error' unless result.success?
      raise Unsupported, '__END__' if result.data_loc
      raise Unsupported, 'non-UTF-8 source encoding' unless result.source.encoding == Encoding::UTF_8

      result
    end

    # Consecutive edits can match by different methods, even within one cop.
    def self.verify_steps!(versions, path, worker, explain: nil, **)
      raise Error, "missing edit for #{path}" if versions.size < 2

      match = nil
      record = explain&.verification(path)
      versions.each_cons(2) do |before, after|
        result = worker.verifier(before, path, **).compare(after)
        record&.call(before, after, result)
        raise Error, "verification failed for #{path}: #{result.reason}" if result.reason

        match = result.matched_by
      end
      match
    end

    def initialize(original, path, **)
      @path = path
      @policy = Verifier.policy(**)
      @bytecode_options = @policy.slice(:compare_node_ids, :compare_trace_events, :compare_vcall,
                                        :compare_local_variable_names)
      @parsers = Verifier.parser_ids(@policy[:parsers])
      @original_images = {}
      @original = self.class.parse(original, path)
      @comments = comments(@original)
      @warnings = warnings(@original) if @policy[:compare_warnings]
    end

    def difference(candidate) = compare(candidate).reason

    def compare(candidate)
      other = self.class.parse(candidate, @path)
      reason = mismatch(other)
      return Result.new(reason, nil) if reason

      compare_sources(other)
    rescue SyntaxError
      Result.new('compilation failed', nil)
    rescue Unsupported => e
      Result.new(e.message, nil)
    end

    private

    def compare_sources(other)
      lines = SourceLines.new(other) if @policy[:compare_line_numbers]
      return Result.new('line-numbers', nil) if lines && original_lines.numbers != lines.numbers

      first_match(other, lines)
    end

    def first_match(other, lines)
      comparisons = {}
      @policy[:sources].each do |source|
        parser = @parsers.find do |name|
          if source == 'ast'
            ast_match?(other, name)
          else
            lines ||= SourceLines.new(other)
            comparisons[name] ||= bytecode_comparison(lines, name)
            comparisons[name].match?(source)
          end
        end
        return Result.new(nil, "#{parser}_#{source}") if parser
      end
      Result.new(failure_reason, nil)
    end

    def failure_reason
      return 'ISeq' if @policy[:sources].include?('iseq')

      @policy[:sources].include?('flow') ? 'flow' : 'AST'
    end

    def mismatch(other)
      return 'comments' unless @comments == comments(other)
      return 'warnings' if @warnings && @warnings != warnings(other)
      return unless @policy[:compare_local_variable_names]

      @original_names ||= SyntaxTree.local_names(@original.value)
      'local-variable-names' unless @original_names == SyntaxTree.local_names(other.value)
    end

    def capture(text, parser)
      Bytecode.capture(text, @path, parser: parser, **@bytecode_options)
    end

    def original_lines
      @original_lines ||= SourceLines.new(@original)
    end

    def bytecode_comparison(candidate, parser, flow: Bytecode::Bisimulation)
      Bytecode::Comparison.new(original_lines, candidate, flow: flow) do |text|
        if text.equal?(original_lines.source)
          @original_images[parser] ||= capture(text, parser)
        else
          capture(text, parser)
        end
      end
    end

    def ast_match?(other, parser)
      @syntax_tree ||= SyntaxTree.new(@original)
      @syntax_tree.match?(other, parser)
    end

    def comments(parsed)
      [
        # A shebang selects an interpreter only at the start of the file.
        parsed.source.source.start_with?('#!'),
        parsed.comments.filter_map { |c| comment_text(c) },
        parsed.magic_comments.map { |c| [c.key.b, c.value.b] }
      ]
    end

    def comment_text(comment)
      text = comment.location.slice.b
      return if !@policy[:compare_empty_comments] && text.match?(/\A#[ \t]*\z/)

      return text if @policy[:compare_comment_whitespace]
      return text if comment.location.start_offset.zero? && text.start_with?('#!')
      return text.delete_prefix('#').strip if comment.is_a?(Ruby::Prism::InlineComment)

      # Keep the =begin and =end lines intact, including any format directive.
      lines = text.lines
      [lines.first, lines[1...-1].join.strip, lines.last]
    end

    def warnings(parsed)
      parsed.warnings.map { |w| [w.type, w.level, w.message.b] }
    end
  end
end
