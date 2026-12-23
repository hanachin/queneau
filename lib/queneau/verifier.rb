# frozen_string_literal: true

module Queneau
  # Use MRI's own parsers for validation, independent of the gem used by RuboCop.
  class Verifier
    Result = Data.define(:reason, :matched_by)

    SOURCES = %w[ast iseq].freeze
    PARSERS = %w[prism parse.y].freeze
    DEFAULTS = { sources: SOURCES, parsers: %w[prism].freeze, compare_node_ids: false, compare_warnings: false,
                 compare_trace_events: false, compare_comment_whitespace: false, compare_empty_comments: false,
                 compare_line_numbers: false, compare_local_variable_names: false, compare_vcall: true }.freeze

    def self.policy(**options)
      unknown = options.keys - DEFAULTS.keys
      raise ArgumentError, "unknown comparison: #{unknown.first}" unless unknown.empty?

      policy = DEFAULTS.merge(options)
      policy[:sources] = ordered(policy[:sources], SOURCES, 'sources')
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
      return [] unless sources.include?('iseq')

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
    def self.verify_steps!(versions, path, worker, **)
      raise Error, "missing edit for #{path}" if versions.size < 2

      match = nil
      versions.each_cons(2) do |before, after|
        result = worker.verifier(before, path, **).compare(after)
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

    def difference(candidate)
      compare(candidate).reason
    end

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
      @policy[:sources].each do |source|
        parser = if source == 'ast'
                   @parsers.find { |name| ast_match?(other, name) }
                 else
                   lines ||= SourceLines.new(other)
                   @parsers.find { |name| iseq_match?(lines, name) }
                 end
        return Result.new(nil, "#{parser}_#{source}") if parser
      end
      Result.new(@policy[:sources].include?('iseq') ? 'ISeq' : 'AST', nil)
    end

    def mismatch(other)
      return 'comments' unless @comments == comments(other)
      return 'warnings' if @warnings && @warnings != warnings(other)
      return unless @policy[:compare_local_variable_names]

      'local-variable-names' unless local_names(@original.value) == local_names(other.value)
    end

    # Keep strict checks for names in scopes eliminated by the compiler too.
    # BlockParametersNode#locals holds AST nodes instead of a symbol table.
    def local_names(ast)
      scopes = ast.find_all { |node| node.respond_to?(:locals) && node.type != :block_parameters_node }
      scopes.map(&:locals).reject(&:empty?)
    end

    def capture(text, parser)
      Bytecode.capture(text, @path, parser: parser, **@bytecode_options)
    end

    def original_lines
      @original_lines ||= SourceLines.new(@original)
    end

    def iseq_match?(candidate, parser)
      original = @original_images[parser] ||= capture(original_lines.source, parser)
      return original == capture(candidate.source, parser) unless original_lines.shifted?(candidate)

      # Require the same compiler to agree at both sets of __LINE__ values.
      # A coincidentally equal integer on one side is insufficient.
      original == capture(candidate.with_numbers(original_lines.numbers), parser) &&
        capture(candidate.source, parser) == capture(original_lines.with_numbers(candidate.numbers), parser)
    rescue SyntaxError
      # A parser that cannot compile either side provides no evidence.
      false
    end

    def ast_match?(other, parser)
      return @original.value === other.value if parser == :prism # rubocop:disable Style/CaseEquality

      @parsey_ast = ParseyAST.parse(@original.source.source) unless defined?(@parsey_ast)
      return false unless @parsey_ast && ParseyAST.match?(@parsey_ast, ParseyAST.parse(other.source.source))

      @literal_modes ||= ParseyAST.literal_modes(@original)
      @literal_modes == ParseyAST.literal_modes(other)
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
