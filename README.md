# Arithmetic Deformations of Crystalline Cohomology

Private repository for the Lean 4 formalization of *Arithmetic Deformations of Crystalline Cohomology* by Alessandro Maria Masullo (Revised 13 December 2026).

> **Status:** The Lean 4 formalization is currently in progress separately and will be integrated into this repository.

## Contents

- `paper/Arithmetic-Deformations-Complete.tex` — Complete LaTeX source of the manuscript.
- `paper/Arithmetic-Deformations-Complete.pdf` — Compiled PDF of the manuscript.

### Manuscript Overview

- **Part I:** Global $q$-crystalline cohomology ($q$-divided power envelopes and $h$-factorial filtration, the $q$-crystalline theory, comparison isomorphisms)
- **Part II:** Global Prismatic Cohomology (filtered Adams envelopes, the global Prismatic site, comparison isomorphisms)
- **Part III:** Global Lubin–Tate structures (global Lubin–Tate formal modules, local division schemes and geometric quotients, Kronecker–Weber, Lubin–Tate cohomology)
- **Part IV:** Arithmetic crystals (Lubin–Tate unit discs, shtukas)
- **Appendices:** Global $q$-de Rham cohomology via $\lambda$-operations; the Borger–de Smit incarnation of Kronecker's Jugendtraum

## Building the Paper

```bash
cd paper
latexmk -pdf Arithmetic-Deformations-Complete.tex
```

## Privacy & Licensing

This repository is private. The manuscript files in `paper/` are private and remain separate from the licensing of any future Lean formalization code or dependencies.
