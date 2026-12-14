# Arithmetic Deformations of Crystalline Cohomology

This repository contains Alessandro Maria Masullo’s *Arithmetic Deformations of Crystalline Cohomology* (revised 13 December 2026) and a partial Lean 4 formalization.

- [Read the manuscript](paper/Arithmetic-Deformations-Complete.pdf) or [browse the formalization by chapter](docs/Complete/README.md).
- [See what the proofs cover](docs/Complete/COVERAGE.md) and [compare the Lean statements with the manuscript](docs/Concordance/scope.md).
- [Inspect the four audited statements](Statements.lean) and [their proofs](Main.lean).

The chapter guide follows the final manuscript. Some Lean files retain earlier paper numbers. The library includes unfinished proofs. [Challenge.lean](Challenge.lean) is a comparison harness with placeholders for the four statements.

## Contents

- `paper/Arithmetic-Deformations-Complete.tex` — Complete LaTeX source of the manuscript.
- `paper/Arithmetic-Deformations-Complete.pdf` — Compiled PDF of the manuscript.

### Manuscript Overview

- **Part I:** Global $q$-crystalline cohomology ($q$-divided power envelopes and $h$-factorial filtration, the $q$-crystalline theory, comparison isomorphisms)
- **Part II:** Global Prismatic Cohomology (filtered Adams envelopes, the global Prismatic site, comparison isomorphisms)
- **Part III:** Global Lubin–Tate structures (global Lubin–Tate formal modules, local division schemes and geometric quotients, Kronecker–Weber, Lubin–Tate cohomology)
- **Part IV:** Arithmetic crystals (Lubin–Tate unit discs, shtukas)
- **Appendices:** Global $q$-de Rham cohomology via $\lambda$-operations; the Borger–de Smit incarnation of Kronecker's Jugendtraum

## Building the formalization

Use Git, Bash, Python 3 and Lean via elan. The Lean version is pinned in [lean-toolchain](lean-toolchain). Run these commands from the repository root.

```sh
bash scripts/prepare-tauceti.sh
lake build Masullo Challenge Main
python3 scripts/check-targets.py
```

The first command reconstructs the pinned Tau Ceti dependency using the supplied patch and verifies its Git tree. The final command checks the four audited targets. See [SOURCE_REVISION](SOURCE_REVISION) and [LEAN_SOURCE_SHA256](LEAN_SOURCE_SHA256) for the source revision and file hashes.

## Building the Paper

```bash
cd paper
latexmk -pdf Arithmetic-Deformations-Complete.tex
```

## Privacy & Licensing

This repository is private. The manuscript files in `paper/` are private and remain separate from the licensing of the Lean formalization code or dependencies.
