# frozen_string_literal: true

# Retain the input stack at taken branches and leave, and the names
# of the exceptional frame pops. Any unclassified poll fails the run.
module HandlerHistory
  def self.checkpoint(name, stack)
    return name if name.end_with?('-pop')

    [name, *stack].join(' ')
  end

  def self.history(lines)
    stack = nil
    pending = false
    events = []
    lines.drop(1).each do |kind, *args|
      abort 'missing poll location' if pending && kind != 'K'

      case kind
      when 'I' then stack = args.drop(2)
      when 'B' then events << "gate #{stack.join(' ')}"
      when 'P' then pending = true
      when 'K'
        abort 'unexpected poll location' unless pending

        pending = false
        events << checkpoint(args.first, stack)
      when 'H', 'E', 'R' then events << args.join(' ')
      else abort "unknown observation #{kind}"
      end
    end
    events
  end
end
