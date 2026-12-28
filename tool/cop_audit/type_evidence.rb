# frozen_string_literal: true

require_relative 'assumptions'

module CopAudit
  # Sample aggregate resident memory of this process and its live children
  # on Linux. Shared pages count once per process, short peaks can be missed.
  class ProcessMemory
    def self.sample
      return yield unless File.directory?('/proc/self/task')

      peak = 0
      done = false
      thread = Thread.new do
        until done
          peak = [peak, rss].max
          sleep 0.01
        end
      end
      yield
      peak
    ensure
      done = true
      thread&.join
    end

    def self.rss
      memory = {}
      children = Hash.new { |h, k| h[k] = [] }
      Dir.glob('/proc/[0-9]*/status').each do |path|
        status = File.read(path)
        pid = status[/^Pid:\s*(\d+)/, 1].to_i
        children[status[/^PPid:\s*(\d+)/, 1].to_i] << pid
        memory[pid] = status[/^VmRSS:\s*(\d+)/, 1].to_i
      rescue SystemCallError
        next
      end
      total = 0
      todo = [Process.pid]
      until todo.empty?
        pid = todo.pop
        total += memory.fetch(pid, 0)
        todo.concat(children.delete(pid) || [])
      end
      total
    end
  end

  # Fixed probes derived from the guard shapes in the spec inventory.
  # They have a real class, caller and signature, unlike the raw fragments.
  class TypeEvidence
    PATH = 'session.rb'
    CONFIG = "AllCops:\n  TargetRubyVersion: 4.1\n  NewCops: enable\n"
    SIGNATURE = "class Session\n  def current_user: () -> User\nend\n"
    GUEST = "Session.new(nil).label\n"
    BODIES = {
      empty: "who = current_user\n    return if who&.empty?",
      dispatch: 'run if current_user&.respond_to?(:name)',
      assigned: "if (who = current_user)\n      run if who&.respond_to?(:name)\n    end"
    }.freeze
    TEMPLATE = <<~RUBY
      class User
        def name = "Ada"
        def empty? = false
      end

      class Session
        def initialize(user)
          @user = user
        end

        def current_user = @user
        def run = 42
        def label
          BODY
        end
      end

      Session.new(User.new).label
    RUBY

    def initialize(binary, origin)
      @binary = File.expand_path(binary)
      @origin = origin
      @options = Queneau::ComparisonOptions.new
      parser = OptionParser.new
      @options.register(parser)
      flags = %w[--lean --sources=iseq,flow,guards]
      if origin != 'none'
        flags << "--trust=#{origin}:Session#current_user:truthy,#{origin}:Session#current_user:non-nil"
      end
      parser.parse(flags)
      @policy = @options.policy
    end

    def run
      start = now
      peak = ProcessMemory.sample do
        Dir.mktmpdir('queneau-measure-') do |root|
          Dir.chdir(root) { cases }
        end
      end
      puts JSON.generate(event: 'complete', origin: @origin, ms: elapsed(start), peak_rss_kib: peak, **@stats)
    end

    private

    def cases
      File.write('.rubocop.yml', CONFIG)
      Dir.mkdir('sig')
      File.write('sig/session.rbs', SIGNATURE)
      audit = ModePairs.new(PATH)
      Queneau::VerificationPool.open(1, lean: @binary, types: @options.types) do |pool|
        BODIES.each do |id, body|
          cop = id == :empty ? 'Lint/SafeNavigationWithEmpty' : 'Lint/RedundantSafeNavigation'
          pair = audit.replay(cop: cop, versions: [TEMPLATE.sub('BODY') { body }])
          raise 'unexpected RuboCop -A result' unless pair[:all_mode]
          raise 'unexpected RuboCop -a result' unless pair[:safe_mode] == (id == :empty ? pair[:all_mode] : nil)

          measure(pool, id, pair)
        end
        @stats = pool.stats
      end
    end

    def measure(pool, id, pair)
      modes = pair[:safe_mode] ? %w[-a -A] : %w[-A]
      left, right = pair.fetch(:all_mode)
      File.write(PATH, left)
      inputs = { first: '', cached: '', caller: GUEST, signature: '' }
      inputs.each do |step, caller_text|
        File.write('guest.rb', caller_text)
        File.write('sig/session.rbs', step == :signature ? SIGNATURE.sub('User', 'User?') : SIGNATURE)
        check(pool, left, right, { id: id, modes: modes, cop: pair[:cop], step: step })
      end
    end

    def check(pool, left, right, info)
      previous = pool.stats.fetch(:type_processes, 0)
      start = now
      result = pool.map([left]) { |text, worker| worker.verifier(text, PATH, **@policy).compare(right) }.first
      row = info.merge(origin: @origin, ms: elapsed(start), starts: pool.stats.fetch(:type_processes, 0) - previous,
                       matched_by: result.matched_by, reason: result.reason, evidence: result.evidence)
      puts JSON.generate(row)
    end

    def now
      Process.clock_gettime(Process::CLOCK_MONOTONIC)
    end

    def elapsed(start)
      ((now - start) * 1000).round(2)
    end
  end
end

if $PROGRAM_NAME == __FILE__
  args = 'Usage: ruby tool/cop_audit/type_evidence.rb CHECKER none|rbs|spinel|typeprof'
  abort args unless ARGV.size == 2 && (Queneau::Types::Options::ORIGINS + ['none']).include?(ARGV.last)

  Queneau::Bytecode.check!(parsers: [:prism], flow: true)
  CopAudit::TypeEvidence.new(*ARGV).run
end
