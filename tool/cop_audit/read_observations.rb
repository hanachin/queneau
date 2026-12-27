# frozen_string_literal: true

require_relative 'stdlib_observations'

module CopAudit
  # Four separate Unsafe corrections in a trusted copy of MRI's libraries.
  # Use the current process only to find an existing uid and gid. No
  # account details enter the output. FTP is an in-process test double.
  module ReadObservations
    module_function

    def directory(lookup, method, field)
      <<~RUBY
        require 'etc'
        name = Etc.#{lookup}(Process.#{field}).name
        raise 'a non-numeric name is required' if name.match?(/^[0-9]+$/)
        calls = 0
        subject = Object.new
        subject.define_singleton_method(:to_str) { calls += 1; name }
        [FileUtils.send(:#{method}, subject) == Process.#{field}, calls]
      RUBY
    end

    def option(key)
      <<~RUBY
        raise 'FTP must be stubbed before loading net/ftp' if defined?(Net::FTP)
        module Net
          class FTP
            attr_writer :passive
            def connect(*) = nil
            def login(*) = nil
            def size(*) = 3
            def retrbinary(*) = yield('abc')
            def close = nil
          end
        end
        uri = URI('ftp://example.invalid/item')
        def uri.require(path)
          raise path unless path == 'net/ftp'
          false
        end
        events = []
        options = Hash.new do |_, name|
          next unless name == :#{key}

          events << :read
          index = events.size
          ->(length) { events << [index, length] }
        end
        uri.buffer_open(OpenURI::Buffer.new, nil, options)
        events
      RUBY
    end

    def probes
      { 137 => directory(:getpwuid, :fu_get_uid, :uid), 138 => directory(:getgrgid, :fu_get_gid, :gid),
        148 => option(:content_length_proc), 149 => option(:progress_proc) }
    end
  end
end

CopAudit::StdlibObservations.new.run($stdout, probes: CopAudit::ReadObservations.probes) if $PROGRAM_NAME == __FILE__
