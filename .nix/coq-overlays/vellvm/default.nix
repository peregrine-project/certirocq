{
  lib,
  mkCoqDerivation,
  coq,
  ExtLib,
  paco,
  ITree,
  flocq,
  equations,
  version ? null,
}:

mkCoqDerivation {
  pname = "vellvm";
  owner = "peregrine-project";
  repo = "vellvm";

  inherit version;
  # The LLVM backend needs Vellvm's current AST (CONV_Impure), which no
  # release contains yet; the rocq-9.2 branch of the fork adds two changes
  # for Rocq 9.2. Same commit as the pin-depends of rocq-certirocq.opam and
  # the vellvm/ submodule.
  defaultVersion = "d4a966f55d996add6553f9a8a0b1de3412c9ee0e";

  # Vellvm has no ML plugin of its own, but it loads Equations' plugin,
  # which Rocq 9 finds through findlib; mlPlugin puts findlib in the build.
  mlPlugin = true;

  propagatedBuildInputs = [
    ExtLib
    paco
    ITree
    flocq
    equations
  ];

  # Only the Rocq library, not the extracted interpreter. src/Makefile
  # forwards its targets to RocqMakefile with an unbounded -j, so the
  # generated makefile is called directly.
  buildPhase = ''
    runHook preBuild

    make -C src RocqMakefile
    make -C src -f RocqMakefile -j$NIX_BUILD_CORES

    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall

    make -C src -f RocqMakefile install \
      COQLIBINSTALL=$out/lib/coq/${coq.coq-version}/user-contrib

    runHook postInstall
  '';

  meta = {
    description = "Vellvm: verified semantics of LLVM IR";
    license = lib.licenses.mit;
  };
}
