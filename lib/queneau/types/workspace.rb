# frozen_string_literal: true

require_relative 'project'

module Queneau
  module Types
    # Lazily capture the directory or the pair of trees that is being
    # compared. Never fall back to disk during history verification.
    class Workspace
      def initialize
        @trees = {}
      end

      def directory(current)
        @current = current
      end

      def git(repo, before, after = before)
        @pair = [repo, before, after]
      end

      def comparing(repo, before, after)
        previous = @pair
        git(repo, before, after)
        yield
      ensure
        @pair = previous
      end

      # Selections are speculative and can run concurrently. At the point
      # of adoption each postcondition must also cover the other files
      # being changed in this batch.
      def staging(edits)
        @staged = edits.transform_values(&:last)
        yield
      ensure
        @staged = nil
      end

      def versions(path, left, right)
        before, after = snapshots
        [before.overlay(path => left), after.overlay(path => right)]
      end

      def check!
        return unless @original
        return if @original.id == Project.directory.id

        raise Error, 'type inputs changed during analysis'
      end

      private

      def snapshots
        if @pair
          repo, before, after = @pair
          return [tree(repo, before), tree(repo, after)]
        end

        base = if @current
                 @original ||= Project.directory
                 @original.overlay(@current)
               else
                 Project.directory
               end
        [base, @staged ? base.overlay(@staged) : base]
      end

      def tree(repo, ref)
        key = [repo, ref]
        return @trees[key] if @trees.key?(key)

        @trees.shift if @trees.size >= 3
        @trees[key] = Project.git(repo, ref)
      end
    end
  end
end
