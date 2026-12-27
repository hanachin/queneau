# frozen_string_literal: true

require_relative 'lib/queneau/version'
require_relative 'lib/queneau/lean/build'

Gem::Specification.new do |spec|
  spec.name = 'queneau'
  spec.version = Queneau::VERSION
  spec.authors = ['Queneau contributors']
  spec.license = 'MIT'
  spec.summary = 'Verify RuboCop corrections with MRI and Prism for files, stdin and Git branches'
  spec.homepage = 'https://github.com/hanachin/queneau'
  spec.metadata['rubygems_mfa_required'] = 'true'
  spec.required_ruby_version = ['>= 4.1.0.preview2', '< 4.2.0.a']
  spec.files = Dir['lib/**/*.rb', 'exe/queneau', 'LICENSE', '*.md', 'queneau.svg', 'doc/*.{md,csv}']
  spec.files.concat Dir['tool/flow_check/{lean-toolchain,lakefile.toml,lake-manifest.json,*.lean}']
  spec.files.concat(Queneau::Lean::Build::CONTEXTS.map { |name| "tool/flow_check/#{name}" })
  spec.bindir = 'exe'
  spec.executables = ['queneau']
  spec.add_dependency 'prism', '~> 2.1'
  spec.add_dependency 'rubocop', '~> 1.93.0'
  spec.add_dependency 'rubocop-ast', '~> 1.54.0'
end
