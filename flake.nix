{
  description = "Queneau development and tests on MRI 4.1";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { self, nixpkgs }:
    let
      eachSystem = f: nixpkgs.lib.genAttrs [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ] (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          ruby = import ./nix/ruby.nix { inherit pkgs; };
          # Bundler loads Queneau itself from the working tree.
          gemset = builtins.removeAttrs (import ./gemset.nix) [ "queneau" ];
          rubyEnv = ruby.withPackages (_: builtins.attrValues (ruby.buildGems gemset));
          tools = [ rubyEnv pkgs.gitMinimal pkgs.actionlint ];
          # Ruby needs a UTF-8 filesystem encoding for non-ASCII Git paths.
          locale = if pkgs.stdenv.hostPlatform.isDarwin then "en_US.UTF-8" else "C.UTF-8";
        in
        f { inherit pkgs ruby tools locale; }
      );
    in {
      packages = eachSystem ({ pkgs, ruby, ... }: {
        inherit ruby;
        default = pkgs.runCommand "queneau-gem" { nativeBuildInputs = [ ruby ]; } ''
          cd ${self}
          mkdir -p "$out"
          gem build queneau.gemspec --output "$out/queneau.gem"
        '';
      });

      devShells = eachSystem ({ pkgs, tools, locale, ... }: {
        default = pkgs.mkShell {
          packages = tools ++ [ pkgs.bundix ];
          LC_ALL = locale;
        };
      });

      checks = eachSystem ({ pkgs, tools, locale, ... }: {
        queneau = pkgs.runCommand "queneau-check" {
          nativeBuildInputs = tools;
          LC_ALL = locale;
        } ''
          export HOME="$TMPDIR/home" BUNDLE_FROZEN=true
          mkdir -p "$HOME"
          cp -R ${self} source
          chmod -R u+w source
          cd source
          bundle check
          bundle exec rake test
          bundle exec rubocop
          actionlint .github/workflows/*.yml
          touch "$out"
        '';
      });
    };
}
