{ pkgs }:
let
  # The preview installs both libruby and gems under an ABI-suffixed path.
  version = (pkgs.mkRubyVersion "4" "1" "0" "preview2") // { libDir = "4.1.0+8"; };
  ruby = pkgs.mkRuby {
    inherit version;
    hash = "sha256-Gn5rX3TdQfTq1Lelg0p72CTbudzMRMIJqU2JCHLuzkw=";
  };
in
assert toString version == pkgs.lib.trim (builtins.readFile ../.ruby-version);
(ruby.override {
  docSupport = false;
  jitSupport = false;
  yjitSupport = false;
  # Use the RubyGems and Bundler shipped with this MRI.
  rubygemsSupport = false;
}).overrideAttrs (old: {
  # The release includes config.{guess,sub}. The nixpkgs edit to configure.ac
  # for older Ruby breaks 4.1's AS_IF block.
  postPatch = "";

  # Prism is bundled as a gem in 4.1. Its top-level Makefile has no distclean
  # target, unlike the generated Makefiles for native extensions.
  postInstall = pkgs.lib.replaceStrings
    [ "-name Makefile" ]
    [ "-name Makefile ! -path '*/gems/prism-*/Makefile'" ]
    old.postInstall;
})
