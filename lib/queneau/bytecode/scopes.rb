# frozen_string_literal: true

module Queneau
  module Bytecode
    # ibf_dump_outer_variables stores captures by name, sorted by ID. A rename
    # can reorder them. Resolve them to the original defining ISeq and slot,
    # preserving the read/write flags. The instructions still carry depth/index.
    class Scopes
      def initialize(objects, strict)
        @objects = objects
        @strict = strict
        @parents = []
        @slots = []
        @captures = []
      end

      def record(parent, locals, captures)
        @parents << (parent - 1) # nullable ISeq references are written plus one
        @slots << locals
        @captures << captures
        return locals.map { |id| @objects.reference(id) } if @strict

        locals.each { |id| @objects.local(id) }
        nil
      end

      def resolve
        @captures.each_with_index do |entries, index|
          entries.map! { |id, flags| [*target(index, id), flags] }
          entries.sort!
        end
      end

      private

      def target(index, id)
        unless @strict
          @parents.size.times do
            index = @parents.fetch(index)
            break if index.negative?

            slot = @slots.fetch(index).index(id)
            return [index, slot] if slot
          end
        end
        # Special captures such as yield have no corresponding local declaration.
        [-1, @objects.reference(id)]
      end
    end
  end
end
