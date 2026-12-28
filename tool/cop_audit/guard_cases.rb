# frozen_string_literal: true

# This part must also run on an instrumented miniruby without gems.
module CopAudit
  # Keep numbering and source strings identical across both VMs.
  module GuardCases
    GUARDS = ['x', 'y', '(y=x)', '(x=y)', '(x = audit)', '(x ? y : false)', '(y ? x : nil)', '(x ||= y)'].freeze
    WRITES = ['', 'x=y;', 'y=x;', 'x=false;', 'y=nil;', 'audit;', 'x=audit;', 'y=audit;', 'x=y if x;'].freeze
    RECEIVERS = ['x', 'y', '(x=y)', '(y=x)', '(x ? false : 1)', '(x ? nil : 1)', '(x=false)', '(y=nil)'].freeze
    SENDS = ['&.to_s', '&.respond_to?(:itself)', '&.respond_to?(audit)'].freeze
    CASES = GUARDS.product(WRITES, RECEIVERS, SENDS).each(&:freeze).freeze

    def self.source(index, use)
      guard, write, receiver, call = CASES.fetch(index)
      prefix = "def f(x,y); remember(binding); if #{guard}; #{write} "
      expression = "#{receiver}#{call}"
      case use
      when :value then "#{prefix}#{expression}; else; :other; end; end\n"
      when :condition then "#{prefix}return 42 if #{expression}; else; :other; end; 0; end\n"
      else raise ArgumentError, use.inspect
      end
    end
  end
end
