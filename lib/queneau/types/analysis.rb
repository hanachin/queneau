# frozen_string_literal: true

require_relative 'providers'

module Queneau
  module Types
    # The cache is private to one run, bounded and keyed by the whole
    # analysis input. One report covers every site in that version.
    class Analysis
      VERSIONS = { 'rbs' => SignaturesReport::RBS, 'typeprof' => SignaturesReport::TYPEPROF,
                   'spinel' => SpinelReport::REVISION }.freeze
      FORMAT = 2
      CAPACITY = 16

      attr_reader :runner, :hits

      def initialize(runner = ProcessRunner.new)
        @runner = runner
        @cache = {}
        @hits = 0
      end

      def context(project, options)
        stamp = [FORMAT, RUBY_DESCRIPTION, Ruby::Prism::VERSION, VERSIONS.slice(*options.origins),
                 options.mode, project.id]
        Digest::SHA256.hexdigest(JSON.generate(stamp))
      end

      def lookup(origin, project, site)
        key = [origin, input_key(origin, project)]
        report = cached(key) { analyze(origin, project) }
        raise report if report.is_a?(Unavailable)

        report.lookup(site)
      rescue KeyError, TypeError, ArgumentError, NoMethodError
        raise Unavailable, 'malformed type report'
      end

      private

      # The declaration reader receives only sig/**/*.rbs and the names
      # of classes. Reuse its syntax analysis, never a call binding, grant
      # or answer. Inference can depend on every caller in the project.
      def input_key(origin, project)
        return project.id unless origin == 'rbs'

        [project.signatures, project.index.classes.keys.sort]
      end

      def cached(key)
        if (hit = @cache.delete(key))
          @hits += 1
          return @cache[key] = hit
        end

        @cache.shift if @cache.size >= CAPACITY
        @cache[key] = yield
      rescue Unavailable => e
        @cache[key] = e
      end

      def analyze(origin, project)
        case origin
        when 'rbs', 'typeprof' then SignaturesReport.new(project, runner, origin)
        when 'spinel' then SpinelReport.new(project, runner, spinel)
        else raise Unavailable, 'unsupported analyzer'
        end
      rescue JSON::ParserError, TypeError, NoMethodError, ArgumentError, SystemCallError
        raise Unavailable, 'malformed type report'
      end

      def spinel
        @spinel ||= @runner.open({}) do |dir|
          path = runner.executable('spinel')
          version = runner.run(dir, path, '--version')
          unless version.match?(/\Aspinel \S+ \(#{SpinelReport::REVISION}\) /)
            raise Unavailable, 'unsupported Spinel revision'
          end

          path
        end
      end
    end
  end
end
