# Reproducing the Lean checks

The package uses Lean 4.37.0 and the Lake distributed with it. The toolchain pin is `leanprover/lean4:v4.37.0`, Linux build `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The first build requires Git and the public dependency at the revision in both [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). No other Lean package is required.

## Fresh run

Extract the source into a new directory, enter the directory containing `lakefile.toml`, and run the following on Linux with the pinned toolchain available.

```sh
sh verify.sh
```

This writes logs to a new temporary directory. To choose the directory, pass a path that does not exist, for example `sh verify.sh ../mixed-logs`. The default is four Lean threads. The largest finite checks can take several minutes without producing another line. The file [verify.sh](verify.sh) runs these commands in order.

```sh
lake build
lake env lean Check.lean
lake env lean ProofTrace.lean > proof-trace.tsv
lake env leanchecker --fresh -v MixedForest
```

For an offline build, the pinned public project may be checked out at `.lake/packages/even_forest_lean` before running Lake. Its Git origin must match the package URL. Use a clean source tree. No compiled dependency or project objects are needed in the archive.

## What each command verifies

1. The root [MixedForest.lean](MixedForest.lean) imports the final theorems, the examples and both projects' definitions. The ordinary build checks all proof modules.
2. [Check.lean](Check.lean) prints the underlying definitions, theorem types and axiom lists. It checks that every module in the two source directories is loaded and inspects every declaration in those modules and both roots. It rejects project axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. That also rejects proofs depending on the placeholder axiom or a compiler trust axiom.
3. [ProofTrace.lean](ProofTrace.lean) outputs the project declarations reached from `MixedForest.antiRamsey_mixed`. This tracks actual use of imported theorems separately from their presence in an imported module.
4. Lean's bundled `leanchecker --fresh` replays the root and imported constants in an empty kernel environment. The script records success only after a zero exit status, then checks the input hashes again.

