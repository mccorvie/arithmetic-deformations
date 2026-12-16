# A · Global q-de Rham cohomology: envelopes via λ-operations, examples and counterexamples

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-a)

## Introduction

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-1-3-1"></a>A.1.3.1 | 452 | Definition · The base and the special fibre | — |
| <a id="r-a-1-3-2"></a>A.1.3.2 | 453 | Definition · Étale coordinates and polynomial presentations with chosen equations | — |
| — | 453 | Terminology · The point over which a presentation sits | — |
| <a id="r-a-1-3-3"></a>A.1.3.3 | 454 | Definition · Global sections of the deformation | — |
## q-de Rham theory: preparations and corrected powers

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-2-1-1"></a>A.2.1.1 | 458 | Definition · Completion and reduction | — |
| <a id="r-a-2-1-2"></a>A.2.1.2 | 459 | Definition · Gaussian coefficients | — |
| <a id="r-a-2-1-3"></a>A.2.1.3 | 459 | Lemma · The Gaussian binomial identity · [Lean](#lean-r-a-2-1-3) | [ADI 2.1.3](ADI.md#r-adi-2-1-3) |
| <a id="r-a-2-2-1"></a>A.2.2.1 | 459 | Definition · Polynomial variables | — |
| <a id="r-a-2-2-2"></a>A.2.2.2 | 459 | Example · A localization of the affine line · [Lean](#lean-r-a-2-2-2) | — |
| <a id="r-a-2-2-3"></a>A.2.2.3 | 459 | Lemma · Lifting the individual scalings · [Lean](#lean-r-a-2-2-3) | [ADI 2.2.2](ADI.md#r-adi-2-2-2) |
| <a id="r-a-2-2-4"></a>A.2.2.4 | 460 | Definition · The Aomoto–Jackson complex with étale coordinates | — |
| <a id="r-a-2-2-5"></a>A.2.2.5 | 460 | Lemma · Differential and special fibre · [Lean](#lean-r-a-2-2-5) | [ADI 2.2.4](ADI.md#r-adi-2-2-4) |
| <a id="r-a-2-2-6"></a>A.2.2.6 | 461 | Example · The affine line with its standard étale coordinate · [Lean](#lean-r-a-2-2-6) | — |
| <a id="r-a-2-3-1"></a>A.2.3.1 | 461 | Definition · Exterior powers and rank-one elements | — |
| <a id="r-a-2-3-2"></a>A.2.3.2 | 461 | Definition · The augmentation and its list of equations | — |
| <a id="r-a-2-3-3"></a>A.2.3.3 | 461 | Definition · Corrected powers of an equation | — |
| <a id="r-a-2-3-4"></a>A.2.3.4 | 462 | Definition · The two coefficient rings | — |
| <a id="r-a-2-3-5"></a>A.2.3.5 | 462 | Lemma · Exterior powers after localization · [Lean](#lean-r-a-2-3-5) | [ADI 2.3.5](ADI.md#r-adi-2-3-5) |
| <a id="r-a-2-3-6"></a>A.2.3.6 | 462 | Lemma · Denominators of the corrected powers · [Lean](#lean-r-a-2-3-6) | [ADI 2.3.6](ADI.md#r-adi-2-3-6) |
| <a id="r-a-2-3-7"></a>A.2.3.7 | 463 | Lemma · Regularity of the completion · [Lean](#lean-r-a-2-3-7) | [ADI 2.3.7](ADI.md#r-adi-2-3-7) |
| <a id="r-a-2-3-8"></a>A.2.3.8 | 463 | Lemma · Specialization and addition of the corrected powers · [Lean](#lean-r-a-2-3-8) | [ADI 2.3.8](ADI.md#r-adi-2-3-8) |
| <a id="r-a-2-3-9"></a>A.2.3.9 | 463 | Lemma · The difference of two rank-one elements · [Lean](#lean-r-a-2-3-9) | [ADI 2.3.9](ADI.md#r-adi-2-3-9) |
| <a id="r-a-2-3-10"></a>A.2.3.10 | 463 | Example · The second power of a variable difference · [Lean](#lean-r-a-2-3-10) | — |
| <a id="r-a-2-3-11"></a>A.2.3.11 | 463 | Definition · Universal polynomials for products and iteration | — |
| <a id="r-a-2-3-12"></a>A.2.3.12 | 464 | Proposition · Scalar multiplication, products and iteration of the corrected powers · [Lean](#lean-r-a-2-3-12) | [ADI 2.3.11](ADI.md#r-adi-2-3-11) |
| <a id="r-a-2-3-13"></a>A.2.3.13 | 464 | Lemma · The second and third corrected powers · [Lean](#lean-r-a-2-3-13) | [ADI 2.3.12](ADI.md#r-adi-2-3-12) |
| <a id="r-a-2-4-1"></a>A.2.4.1 | 465 | Definition · Derived completion | — |
| <a id="r-a-2-4-2"></a>A.2.4.2 | 465 | Lemma · Reduction and derived completeness · [Lean](#lean-r-a-2-4-2) | [ADI 2.4.2](ADI.md#r-adi-2-4-2) |
| <a id="r-a-2-4-3"></a>A.2.4.3 | 465 | Example · What completion detects · [Lean](#lean-r-a-2-4-3) | — |
## Independence of étale coordinates and affine functoriality

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-3-1-1"></a>A.3.1.1 | 466 | Definition · Substitution and restriction to a graph | — |
| <a id="r-a-3-1-2"></a>A.3.1.2 | 466 | Lemma · Regularity of the graph equations · [Lean](#lean-r-a-3-1-2) | [ADI 3.1.2](ADI.md#r-adi-3-1-2) |
| <a id="r-a-3-1-3"></a>A.3.1.3 | 466 | Definition · Polynomial change of étale coordinates | — |
| <a id="r-a-3-1-4"></a>A.3.1.4 | 466 | Example · Translation of the affine line · [Lean](#lean-r-a-3-1-4) | — |
| <a id="r-a-3-1-5"></a>A.3.1.5 | 466 | Definition · The module of a polynomial graph | — |
| <a id="r-a-3-1-6"></a>A.3.1.6 | 467 | Lemma · Leading terms of the graph symbols · [Lean](#lean-r-a-3-1-6) | [ADI 3.1.5](ADI.md#r-adi-3-1-5) |
| <a id="r-a-3-1-7"></a>A.3.1.7 | 467 | Proposition · The basis of the graph module and its special fibre · [Lean](#lean-r-a-3-1-7) | [ADI 3.1.6](ADI.md#r-adi-3-1-6) |
| <a id="r-a-3-1-8"></a>A.3.1.8 | 467 | Remark | — |
| <a id="r-a-3-2-1"></a>A.3.2.1 | 468 | Definition · Forms on a polynomial graph | — |
| <a id="r-a-3-2-2"></a>A.3.2.2 | 468 | Proposition · Jackson derivatives of the corrected powers of the graph equations · [Lean](#lean-r-a-3-2-2) | [ADI 3.2.2](ADI.md#r-adi-3-2-2) |
| <a id="r-a-3-2-3"></a>A.3.2.3 | 469 | Example · The graph of a translation · [Lean](#lean-r-a-3-2-3) | — |
| <a id="r-a-3-2-4"></a>A.3.2.4 | 470 | Lemma · Pullback by a polynomial substitution · [Lean](#lean-r-a-3-2-4) | [ADI 3.2.3](ADI.md#r-adi-3-2-3) |
| <a id="r-a-3-3-1"></a>A.3.3.1 | 470 | Definition · The envelope of the chosen equations and its two filtrations | — |
| <a id="r-a-3-3-2"></a>A.3.3.2 | 470 | Definition · The symbols and their relations | — |
| <a id="r-a-3-3-3"></a>A.3.3.3 | 470 | Lemma · Relations among the mixed powers · [Lean](#lean-r-a-3-3-3) | [ADI 3.3.3](ADI.md#r-adi-3-3-3) |
| <a id="r-a-3-3-4"></a>A.3.3.4 | 471 | Definition · Weighted neighbourhoods modulo $h^m$ | — |
| <a id="r-a-3-3-5"></a>A.3.3.5 | 471 | Lemma · Cofinality of the weighted neighbourhoods · [Lean](#lean-r-a-3-3-5) | [ADI 3.3.5](ADI.md#r-adi-3-3-5) |
| <a id="r-a-3-3-6"></a>A.3.3.6 | 472 | Example · Torsion at one factorial level · [Lean](#lean-r-a-3-3-6) | — |
| <a id="r-a-3-3-7"></a>A.3.3.7 | 472 | Lemma · Exactness of the successive layers · [Lean](#lean-r-a-3-3-7) | [ADI 3.3.6](ADI.md#r-adi-3-3-6) |
| <a id="r-a-3-3-8"></a>A.3.3.8 | 473 | Proposition · Completion and reduction of the coefficient module · [Lean](#lean-r-a-3-3-8) | [ADI 3.3.7](ADI.md#r-adi-3-3-7) |
| <a id="r-a-3-3-9"></a>A.3.3.9 | 474 | Definition · The equation of the hyperbola | — |
| <a id="r-a-3-3-10"></a>A.3.3.10 | 474 | Lemma · A basis for the hyperbola · [Lean](#lean-r-a-3-3-10) | [ADI 3.3.9](ADI.md#r-adi-3-3-9) |
| <a id="r-a-3-3-11"></a>A.3.3.11 | 475 | Lemma · Products of the rank-one difference powers · [Lean](#lean-r-a-3-3-11) | [ADI 3.3.10](ADI.md#r-adi-3-3-10) |
| <a id="r-a-3-3-12"></a>A.3.3.12 | 475 | Lemma · The completed comparison on the hyperbola · [Lean](#lean-r-a-3-3-12) | [ADI 3.3.11](ADI.md#r-adi-3-3-11) |
| <a id="r-a-3-3-13"></a>A.3.3.13 | 476 | Definition · The augmented standard presentation | — |
| <a id="r-a-3-3-14"></a>A.3.3.14 | 477 | Lemma · Regularity of the augmented equations · [Lean](#lean-r-a-3-3-14) | [ADI 3.3.13](ADI.md#r-adi-3-3-13) |
| <a id="r-a-3-3-15"></a>A.3.3.15 | 477 | Proposition · The comparison for a standard étale presentation · [Lean](#lean-r-a-3-3-15) | [ADI 3.3.14](ADI.md#r-adi-3-3-14) |
| <a id="r-a-3-3-16"></a>A.3.3.16 | 479 | Definition · Presentations with a common auxiliary system of étale coordinates | — |
| <a id="r-a-3-3-17"></a>A.3.3.17 | 479 | Lemma · The diagonal idempotent · [Lean](#lean-r-a-3-3-17) | [ADI 3.3.16](ADI.md#r-adi-3-3-16) |
| <a id="r-a-3-3-18"></a>A.3.3.18 | 479 | Example · The diagonal of a split étale algebra · [Lean](#lean-r-a-3-3-18) | — |
| <a id="r-a-3-3-19"></a>A.3.3.19 | 480 | Definition · The common presentation with chosen equations | — |
| <a id="r-a-3-3-20"></a>A.3.3.20 | 480 | Proposition · The factor inclusions · [Lean](#lean-r-a-3-3-20) | [ADI 3.3.18](ADI.md#r-adi-3-3-18) |
| <a id="r-a-3-3-21"></a>A.3.3.21 | 482 | Proposition · Composition of the comparisons · [Lean](#lean-r-a-3-3-21) | [ADI 3.3.19](ADI.md#r-adi-3-3-19) |
| <a id="r-a-3-3-22"></a>A.3.3.22 | 482 | Example · Three translated parameters on the affine line · [Lean](#lean-r-a-3-3-22) | — |
| <a id="r-a-3-3-23"></a>A.3.3.23 | 482 | Lemma · The third translated edge · [Lean](#lean-r-a-3-3-23) | [ADI 3.3.20](ADI.md#r-adi-3-3-20) |
| <a id="r-a-3-3-24"></a>A.3.3.24 | 483 | Lemma · Composition for rank-one substitutions · [Lean](#lean-r-a-3-3-24) | [ADI 3.3.21](ADI.md#r-adi-3-3-21) |
| <a id="r-a-3-3-25"></a>A.3.3.25 | 483 | Lemma · Comparison through a common section · [Lean](#lean-r-a-3-3-25) | [ADI 3.3.22](ADI.md#r-adi-3-3-22) |
| <a id="r-a-3-3-26"></a>A.3.3.26 | 484 | Example · An equation which is a zero-divisor · [Lean](#lean-r-a-3-3-26) | — |
| <a id="r-a-3-4-1"></a>A.3.4.1 | 484 | Definition · The comparison at a presentation | — |
| <a id="r-a-3-4-2"></a>A.3.4.2 | 484 | Lemma · An augmented presentation for a system of étale coordinates · [Lean](#lean-r-a-3-4-2) | [ADI 3.4.2](ADI.md#r-adi-3-4-2) |
| <a id="r-a-3-4-3"></a>A.3.4.3 | 486 | Proposition · Independence of the choice of étale coordinates · [Lean](#lean-r-a-3-4-3) | [ADI 3.4.3](ADI.md#r-adi-3-4-3) |
| <a id="r-a-3-4-4"></a>A.3.4.4 | 487 | Definition · A parameter lift | — |
| <a id="r-a-3-4-5"></a>A.3.4.5 | 487 | Lemma · The list of equations after adjoining parameters · [Lean](#lean-r-a-3-4-5) | [ADI 3.4.5](ADI.md#r-adi-3-4-5) |
| <a id="r-a-3-4-6"></a>A.3.4.6 | 488 | Proposition · Pullback for a chosen lift · [Lean](#lean-r-a-3-4-6) | [ADI 3.4.6](ADI.md#r-adi-3-4-6) |
| <a id="r-a-3-4-7"></a>A.3.4.7 | 489 | Definition · The graph of a supplied lift | — |
| <a id="r-a-3-4-8"></a>A.3.4.8 | 489 | Lemma · Pullback through the graph of a lift · [Lean](#lean-r-a-3-4-8) | [ADI 3.4.8](ADI.md#r-adi-3-4-8) |
| <a id="r-a-3-4-9"></a>A.3.4.9 | 489 | Definition · Changes of étale coordinates for a fixed parameter lift | — |
| <a id="r-a-3-4-10"></a>A.3.4.10 | 489 | Proposition · Change of étale coordinates for a fixed pullback · [Lean](#lean-r-a-3-4-10) | [ADI 3.4.10](ADI.md#r-adi-3-4-10) |
| <a id="r-a-3-4-11"></a>A.3.4.11 | 491 | Definition · The two coefficient completions | — |
| <a id="r-a-3-4-12"></a>A.3.4.12 | 491 | Lemma · A cyclotomic congruence · [Lean](#lean-r-a-3-4-12) | [ADI 3.4.12](ADI.md#r-adi-3-4-12) |
| <a id="r-a-3-4-13"></a>A.3.4.13 | 492 | Lemma · Divided differences of two lifts of a parameter · [Lean](#lean-r-a-3-4-13) | [ADI 3.4.13](ADI.md#r-adi-3-4-13) |
| <a id="r-a-3-4-14"></a>A.3.4.14 | 493 | Proposition · A homotopy for permutations · [Lean](#lean-r-a-3-4-14) | [ADI 3.4.14](ADI.md#r-adi-3-4-14) |
| <a id="r-a-3-4-15"></a>A.3.4.15 | 494 | Lemma · Independence of the parameter lift in a fixed target · [Lean](#lean-r-a-3-4-15) | [ADI 3.4.15](ADI.md#r-adi-3-4-15) |
| <a id="r-a-3-4-16"></a>A.3.4.16 | 495 | Lemma · Independence of the presentations with chosen equations · [Lean](#lean-r-a-3-4-16) | [ADI 3.4.16](ADI.md#r-adi-3-4-16) |
| <a id="r-a-3-4-17"></a>A.3.4.17 | 495 | Definition · Compatible lifts of a composable pair | — |
| <a id="r-a-3-4-18"></a>A.3.4.18 | 495 | Lemma · The composite parameter lift · [Lean](#lean-r-a-3-4-18) | [ADI 3.4.18](ADI.md#r-adi-3-4-18) |
| <a id="r-a-3-4-19"></a>A.3.4.19 | 496 | Proposition · Compatibility with composition · [Lean](#lean-r-a-3-4-19) | [ADI 3.4.19](ADI.md#r-adi-3-4-19) |
| <a id="r-a-3-5-1"></a>A.3.5.1 | 498 | Definition · Nilpotent thickenings of the special fibre | — |
| <a id="r-a-3-5-2"></a>A.3.5.2 | 498 | Lemma · The small étale sites of the thickenings $X^{(m)}$ · [Lean](#lean-r-a-3-5-2) | [ADI 3.5.2](ADI.md#r-adi-3-5-2) |
| <a id="r-a-3-5-3"></a>A.3.5.3 | 498 | Proposition · Descent with inherited étale coordinates · [Lean](#lean-r-a-3-5-3) | [ADI 3.5.3](ADI.md#r-adi-3-5-3) |
| <a id="r-a-3-5-4"></a>A.3.5.4 | 499 | Definition · Restriction with inherited étale coordinates | — |
| <a id="r-a-3-5-5"></a>A.3.5.5 | 499 | Lemma · Agreement of affine pullback and restriction | [ADI 3.5.5](ADI.md#r-adi-3-5-5) |
| <a id="r-a-3-6-1"></a>A.3.6.1 | 500 | Definition · Coefficients on an affine neighbourhood | — |
| <a id="r-a-3-6-2"></a>A.3.6.2 | 500 | Proposition · The factor inclusions on the small étale site · [Lean](#lean-r-a-3-6-2) | [ADI 3.6.2](ADI.md#r-adi-3-6-2) |
| <a id="r-a-3-6-3"></a>A.3.6.3 | 502 | Definition · The homotopy with values in $H_{m,\ell,N}$ | — |
| <a id="r-a-3-6-4"></a>A.3.6.4 | 502 | Lemma · Order of the operators with values in $H_{m,\ell,N}$ · [Lean](#lean-r-a-3-6-4) | [ADI 3.6.4](ADI.md#r-adi-3-6-4) |
| <a id="r-a-3-6-5"></a>A.3.6.5 | 502 | Definition · Principal parts | — |
| <a id="r-a-3-6-6"></a>A.3.6.6 | 502 | Lemma · Extension of the permutation homotopy · [Lean](#lean-r-a-3-6-6) | [ADI 3.6.6](ADI.md#r-adi-3-6-6) |
| <a id="r-a-3-6-7"></a>A.3.6.7 | 503 | Definition · The ordinary de Rham augmentation | — |
| <a id="r-a-3-6-8"></a>A.3.6.8 | 503 | Lemma · The homotopy over the augmentation · [Lean](#lean-r-a-3-6-8) | [ADI 3.6.8](ADI.md#r-adi-3-6-8) |
| <a id="r-a-3-6-9"></a>A.3.6.9 | 503 | Proposition · The triangle on an overlap · [Lean](#lean-r-a-3-6-9) | [ADI 3.6.9](ADI.md#r-adi-3-6-9) |
| <a id="r-a-3-6-10"></a>A.3.6.10 | 504 | Definition · Faces of a fixed étale flag | — |
| <a id="r-a-3-6-11"></a>A.3.6.11 | 504 | Proposition · The complexes of an étale flag · [Lean](#lean-r-a-3-6-11) | [ADI 3.6.11](ADI.md#r-adi-3-6-11) |
## Primewise envelopes and affine functoriality

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-4-1-1"></a>A.4.1.1 | 506 | Definition · The base at a prime | — |
| <a id="r-a-4-1-2"></a>A.4.1.2 | 506 | Definition · The graph of a homomorphism in polynomial variables | — |
| <a id="r-a-4-1-3"></a>A.4.1.3 | 506 | Lemma · Regular equations for a polynomial graph · [Lean](#lean-r-a-4-1-3) | [ADI 4.1.3](ADI.md#r-adi-4-1-3) |
| <a id="r-a-4-1-4"></a>A.4.1.4 | 506 | Definition · The coefficient envelope at $p$ | — |
| <a id="r-a-4-1-5"></a>A.4.1.5 | 507 | Lemma · Independence of the generators and maps on faces · [Lean](#lean-r-a-4-1-5) | [ADI 4.1.5](ADI.md#r-adi-4-1-5) |
| <a id="r-a-4-1-6"></a>A.4.1.6 | 507 | Lemma · Reduction and flatness of the coefficient envelope · [Lean](#lean-r-a-4-1-6) | [ADI 4.1.6](ADI.md#r-adi-4-1-6) |
| <a id="r-a-4-1-7"></a>A.4.1.7 | 508 | Definition · The completed Aomoto–Jackson complex of a graph | — |
| <a id="r-a-4-1-8"></a>A.4.1.8 | 509 | Example · The diagonal at $p=2$ · [Lean](#lean-r-a-4-1-8) | — |
| <a id="r-a-4-1-9"></a>A.4.1.9 | 509 | Lemma · Stability under Jackson differentiation · [Lean](#lean-r-a-4-1-9) | [ADI 4.1.8](ADI.md#r-adi-4-1-8) |
| <a id="r-a-4-1-10"></a>A.4.1.10 | 509 | Lemma · The section at the last algebra · [Lean](#lean-r-a-4-1-10) | [ADI 4.1.9](ADI.md#r-adi-4-1-9) |
| <a id="r-a-4-1-11"></a>A.4.1.11 | 510 | Proposition · The chosen and the primewise graph maps · [Lean](#lean-r-a-4-1-11) | [ADI 4.1.10](ADI.md#r-adi-4-1-10) |
| <a id="r-a-4-2-1"></a>A.4.2.1 | 512 | Definition · The affine category and its presentations with étale coordinates | — |
| <a id="r-a-4-2-2"></a>A.4.2.2 | 513 | Definition · Strings, objects and faces | — |
| <a id="r-a-4-2-3"></a>A.4.2.3 | 513 | Definition · The graph of a string | — |
| <a id="r-a-4-2-4"></a>A.4.2.4 | 513 | Lemma · Strings with empty special fibre · [Lean](#lean-r-a-4-2-4) | [ADI 4.2.4](ADI.md#r-adi-4-2-4) |
| <a id="r-a-4-2-5"></a>A.4.2.5 | 514 | Definition · The Taylor operators modulo $h^m$ | — |
| <a id="r-a-4-2-6"></a>A.4.2.6 | 514 | Lemma · Comparison of the two differentials by Taylor expansion · [Lean](#lean-r-a-4-2-6) | [ADI 4.2.6](ADI.md#r-adi-4-2-6) |
| <a id="r-a-4-2-7"></a>A.4.2.7 | 514 | Example · Translation modulo $h^2$ · [Lean](#lean-r-a-4-2-7) | — |
| <a id="r-a-4-2-8"></a>A.4.2.8 | 514 | Definition · Ordinary de Rham coefficients of a string | — |
| <a id="r-a-4-2-9"></a>A.4.2.9 | 514 | Lemma · Ordinary evaluation at a prime · [Lean](#lean-r-a-4-2-9) | [ADI 4.2.8](ADI.md#r-adi-4-2-8) |
| <a id="r-a-4-2-10"></a>A.4.2.10 | 516 | Definition · The arithmetic complex of a string | — |
| <a id="r-a-4-2-11"></a>A.4.2.11 | 516 | Lemma · Strict maps of arithmetic fibres · [Lean](#lean-r-a-4-2-11) | [ADI 4.2.10](ADI.md#r-adi-4-2-10) |
| <a id="r-a-4-2-12"></a>A.4.2.12 | 517 | Lemma · The complex at the last object · [Lean](#lean-r-a-4-2-12) | [ADI 4.2.11](ADI.md#r-adi-4-2-11) |
| <a id="r-a-4-2-13"></a>A.4.2.13 | 518 | Proposition · Recovery of the affine diagram from its strings · [Lean](#lean-r-a-4-2-13) | [ADI 4.2.12](ADI.md#r-adi-4-2-12) |
| <a id="r-a-4-2-14"></a>A.4.2.14 | 519 | Example · The faces of two composable homomorphisms · [Lean](#lean-r-a-4-2-14) | — |
| <a id="r-a-4-2-15"></a>A.4.2.15 | 519 | Definition · The additional polynomial factor for inherited étale coordinates | — |
| <a id="r-a-4-2-16"></a>A.4.2.16 | 520 | Lemma · Changing the polynomial presentations in a diagram · [Lean](#lean-r-a-4-2-16) | [ADI 4.2.14](ADI.md#r-adi-4-2-14) |
| <a id="r-a-4-2-17"></a>A.4.2.17 | 520 | Lemma · Ordinary specialization of the affine diagram · [Lean](#lean-r-a-4-2-17) | [ADI 4.2.15](ADI.md#r-adi-4-2-15) |
| <a id="r-a-4-2-18"></a>A.4.2.18 | 521 | Proposition · The completed affine diagram · [Lean](#lean-r-a-4-2-18) | [ADI 4.2.16](ADI.md#r-adi-4-2-16) |
| <a id="r-a-4-2-19"></a>A.4.2.19 | 521 | Definition · The two spans for an affine pullback | — |
| <a id="r-a-4-2-20"></a>A.4.2.20 | 522 | Lemma · Ordinary evaluation of the graph with its chosen equations · [Lean](#lean-r-a-4-2-20) | [ADI 4.2.18](ADI.md#r-adi-4-2-18) |
| <a id="r-a-4-2-21"></a>A.4.2.21 | 523 | Lemma · Compatibility of the primewise comparison with evaluation · [Lean](#lean-r-a-4-2-21) | [ADI 4.2.19](ADI.md#r-adi-4-2-19) |
| <a id="r-a-4-2-22"></a>A.4.2.22 | 524 | Proposition · Recovery of the integral affine pullbacks · [Lean](#lean-r-a-4-2-22) | [ADI 4.2.20](ADI.md#r-adi-4-2-20) |
| <a id="r-a-4-2-23"></a>A.4.2.23 | 525 | Proposition · The coherent affine functor on the completed presentation complexes · [Lean](#lean-r-a-4-2-23) | [ADI 4.2.21](ADI.md#r-adi-4-2-21) |
## Étale descent and globalisation

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-5-1-1"></a>A.5.1.1 | 528 | Definition · The derived category and its homotopy category | — |
| <a id="r-a-5-1-2"></a>A.5.1.2 | 528 | Example · Three successive restrictions | — |
| <a id="r-a-5-1-3"></a>A.5.1.3 | 528 | Example · Two choices of equations of the same graph · [Lean](#lean-r-a-5-1-3) | — |
| <a id="r-a-5-1-4"></a>A.5.1.4 | 529 | Definition · Derived algebras | — |
| <a id="r-a-5-1-5"></a>A.5.1.5 | 529 | Proposition · Extension to derived algebras · [Lean](#lean-r-a-5-1-5) | [ADI 5.1.3](ADI.md#r-adi-5-1-3) |
| <a id="r-a-5-2-1"></a>A.5.2.1 | 530 | Definition · Presentations with chosen equations and their structure modules | — |
| <a id="r-a-5-2-2"></a>A.5.2.2 | 531 | Definition · Admissible substitutions | — |
| <a id="r-a-5-2-3"></a>A.5.2.3 | 531 | Lemma · Action on the structure modules · [Lean](#lean-r-a-5-2-3) | [ADI 5.2.3](ADI.md#r-adi-5-2-3) |
| <a id="r-a-5-2-4"></a>A.5.2.4 | 531 | Definition · The site of admissible presentations | — |
| <a id="r-a-5-2-5"></a>A.5.2.5 | 531 | Example · A graph equivalence and the coefficient quotients · [Lean](#lean-r-a-5-2-5) | — |
| <a id="r-a-5-2-6"></a>A.5.2.6 | 532 | Definition · The topology given by rank-one localizations | — |
| <a id="r-a-5-2-7"></a>A.5.2.7 | 532 | Lemma · Descent of $\mathcal{O}_{q;a,b}$ for rank-one localizations · [Lean](#lean-r-a-5-2-7) | [ADI 5.2.6](ADI.md#r-adi-5-2-6) |
| <a id="r-a-5-3-1"></a>A.5.3.1 | 532 | Lemma · The constant coefficient at the augmentation $Y\mapsto2$ · [Lean](#lean-r-a-5-3-1) | [ADI 5.3.1](ADI.md#r-adi-5-3-1) |
| <a id="r-a-5-3-2"></a>A.5.3.2 | 533 | Proposition · An obstruction to changing the chosen equations · [Lean](#lean-r-a-5-3-2) | [ADI 5.3.2](ADI.md#r-adi-5-3-2) |
| <a id="r-a-5-3-3"></a>A.5.3.3 | 534 | Definition · The completed structure module | — |
| <a id="r-a-5-4-1"></a>A.5.4.1 | 534 | Definition · The tensor powers of a presentation with étale coordinates | — |
| <a id="r-a-5-4-2"></a>A.5.4.2 | 535 | Definition · The single-presentation site and its coefficients | — |
| <a id="r-a-5-4-3"></a>A.5.4.3 | 535 | Lemma · Derived sections of the inverse limit · [Lean](#lean-r-a-5-4-3) | [ADI 5.4.3](ADI.md#r-adi-5-4-3) |
| <a id="r-a-5-4-4"></a>A.5.4.4 | 535 | Proposition · The Čech–Alexander comparison for one presentation · [Lean](#lean-r-a-5-4-4) | [ADI 5.4.4](ADI.md#r-adi-5-4-4) |
| <a id="r-a-5-4-5"></a>A.5.4.5 | 537 | Remark · Positive form degree and derived inverse limits | — |
| <a id="r-a-5-4-6"></a>A.5.4.6 | 537 | Proposition · The polynomial comparison before completion · [Lean](#lean-r-a-5-4-6) | [ADI 5.4.5](ADI.md#r-adi-5-4-5) |
| <a id="r-a-5-5-1"></a>A.5.5.1 | 539 | Definition · The ambient algebra of a sequence | — |
| <a id="r-a-5-5-2"></a>A.5.5.2 | 539 | Lemma · Regularity and restriction along subsequences · [Lean](#lean-r-a-5-5-2) | [ADI 5.5.2](ADI.md#r-adi-5-5-2) |
| <a id="r-a-5-5-3"></a>A.5.5.3 | 539 | Definition · The flag site of a family of presentations | — |
| <a id="r-a-5-5-4"></a>A.5.5.4 | 540 | Example · Two occurrences of the same presentation · [Lean](#lean-r-a-5-5-4) | — |
| <a id="r-a-5-5-5"></a>A.5.5.5 | 540 | Definition · Isomorphic copies of a flag with chosen equations | — |
| <a id="r-a-5-5-6"></a>A.5.5.6 | 540 | Lemma · Invariance under recorded isomorphisms · [Lean](#lean-r-a-5-5-6) | [ADI 5.5.5](ADI.md#r-adi-5-5-5) |
| <a id="r-a-5-5-7"></a>A.5.5.7 | 540 | Lemma · Reduction of the coefficients of a flag · [Lean](#lean-r-a-5-5-7) | [ADI 5.5.6](ADI.md#r-adi-5-5-6) |
| <a id="r-a-5-5-8"></a>A.5.5.8 | 541 | Proposition · Restriction to the distinguished presentation · [Lean](#lean-r-a-5-5-8) | [ADI 5.5.7](ADI.md#r-adi-5-5-7) |
| <a id="r-a-5-5-9"></a>A.5.5.9 | 542 | Lemma · Failure of initiality for the single-presentation diagram · [Lean](#lean-r-a-5-5-9) | [ADI 5.5.8](ADI.md#r-adi-5-5-8) |
| <a id="r-a-5-6-1"></a>A.5.6.1 | 543 | Lemma · Hyperdescent on the basis of affines with étale coordinates · [Lean](#lean-r-a-5-6-1) | [ADI 5.6.1](ADI.md#r-adi-5-6-1) |
| <a id="r-a-5-6-2"></a>A.5.6.2 | 544 | Proposition · The complex on the small étale site · [Lean](#lean-r-a-5-6-2) | [ADI 5.6.2](ADI.md#r-adi-5-6-2) |
| <a id="r-a-5-7-1"></a>A.5.7.1 | 545 | Definition · The site of presentations with chosen equations over a smooth scheme | — |
| <a id="r-a-5-7-2"></a>A.5.7.2 | 545 | Lemma · Projection of the presentation site to the special fibre · [Lean](#lean-r-a-5-7-2) | [ADI 5.7.2](ADI.md#r-adi-5-7-2) |
| <a id="r-a-5-7-3"></a>A.5.7.3 | 546 | Definition · The ordinary ideal at a presentation with chosen equations | — |
| <a id="r-a-5-7-4"></a>A.5.7.4 | 546 | Lemma · A nilpotent thickening supporting the structure module · [Lean](#lean-r-a-5-7-4) | [ADI 5.7.4](ADI.md#r-adi-5-7-4) |
| <a id="r-a-5-7-5"></a>A.5.7.5 | 546 | Definition · Sections on the lifted neighbourhood | — |
| <a id="r-a-5-7-6"></a>A.5.7.6 | 546 | Lemma · Independence of the thickening and functoriality · [Lean](#lean-r-a-5-7-6) | [ADI 5.7.6](ADI.md#r-adi-5-7-6) |
| <a id="r-a-5-7-7"></a>A.5.7.7 | 546 | Definition · The structure sheaf of topological modules | — |
| <a id="r-a-5-7-8"></a>A.5.7.8 | 546 | Lemma · Derived limit on the presentation site · [Lean](#lean-r-a-5-7-8) | [ADI 5.7.8](ADI.md#r-adi-5-7-8) |
| <a id="r-a-5-7-9"></a>A.5.7.9 | 547 | Definition · The product of the flag site with the small étale site | — |
| <a id="r-a-5-7-10"></a>A.5.7.10 | 547 | Proposition · Direct image from the site of flags · [Lean](#lean-r-a-5-7-10) | [ADI 5.7.10](ADI.md#r-adi-5-7-10) |
| <a id="r-a-5-7-11"></a>A.5.7.11 | 549 | Proposition · Reduction to the special fibre for the full presentation site · [Lean](#lean-r-a-5-7-11) | [ADI 5.7.11](ADI.md#r-adi-5-7-11) |
| <a id="r-a-5-8-1"></a>A.5.8.1 | 549 | Definition · The coefficient rings for the site of resolutions | — |
| <a id="r-a-5-8-2"></a>A.5.8.2 | 550 | Definition · Local sequences and their structure modules | — |
| <a id="r-a-5-8-3"></a>A.5.8.3 | 550 | Definition · The alternating complex of the constant-index sequences | — |
| <a id="r-a-5-8-4"></a>A.5.8.4 | 550 | Lemma · The tower on the distinguished sequences · [Lean](#lean-r-a-5-8-4) | [ADI 5.8.4](ADI.md#r-adi-5-8-4) |
| <a id="r-a-5-8-5"></a>A.5.8.5 | 550 | Definition · A common resolution of the two towers | — |
| <a id="r-a-5-8-6"></a>A.5.8.6 | 551 | Lemma · Simultaneous choice of the roof · [Lean](#lean-r-a-5-8-6) | [ADI 5.8.6](ADI.md#r-adi-5-8-6) |
| <a id="r-a-5-8-7"></a>A.5.8.7 | 551 | Definition · The cosimplicial extension and normalized cochains | — |
| <a id="r-a-5-8-8"></a>A.5.8.8 | 551 | Lemma · Adding the codegeneracies · [Lean](#lean-r-a-5-8-8) | [ADI 5.8.8](ADI.md#r-adi-5-8-8) |
| <a id="r-a-5-8-9"></a>A.5.8.9 | 551 | Definition · The site of resolutions | — |
| <a id="r-a-5-8-10"></a>A.5.8.10 | 552 | Lemma · Coverings on the site of resolutions · [Lean](#lean-r-a-5-8-10) | [ADI 5.8.10](ADI.md#r-adi-5-8-10) |
| <a id="r-a-5-8-11"></a>A.5.8.11 | 552 | Definition · The structure module on the site of resolutions | — |
| <a id="r-a-5-8-12"></a>A.5.8.12 | 552 | Definition · The site of resolutions indexed by pairs $(m,N)$ | — |
| <a id="r-a-5-8-13"></a>A.5.8.13 | 553 | Proposition · Direct image from the site of resolutions · [Lean](#lean-r-a-5-8-13) | [ADI 5.8.13](ADI.md#r-adi-5-8-13) |
| <a id="r-a-5-8-14"></a>A.5.8.14 | 554 | Definition · The affine basis and its augmentation | — |
| <a id="r-a-5-8-15"></a>A.5.8.15 | 555 | Lemma · Derived sections from the affine basis · [Lean](#lean-r-a-5-8-15) | [ADI 5.8.15](ADI.md#r-adi-5-8-15) |
| <a id="r-a-5-8-16"></a>A.5.8.16 | 555 | Definition · Derived reduction | — |
| <a id="r-a-5-8-17"></a>A.5.8.17 | 555 | Lemma · The augmentation and its special fibre · [Lean](#lean-r-a-5-8-17) | [ADI 5.8.17](ADI.md#r-adi-5-8-17) |
| <a id="r-a-5-8-18"></a>A.5.8.18 | 556 | Definition · The two complexes on a smooth scheme | — |
| <a id="r-a-5-8-19"></a>A.5.8.19 | 556 | Proposition · Étale descent · [Lean](#lean-r-a-5-8-19) | [ADI 5.8.19](ADI.md#r-adi-5-8-19) |
| <a id="r-a-5-8-20"></a>A.5.8.20 | 556 | Lemma · The two-open formula · [Lean](#lean-r-a-5-8-20) | [ADI 5.8.20](ADI.md#r-adi-5-8-20) |
| <a id="r-a-5-8-21"></a>A.5.8.21 | 557 | Example · A nonaffine overlap · [Lean](#lean-r-a-5-8-21) | — |
| <a id="r-a-5-8-22"></a>A.5.8.22 | 557 | Theorem · Globalisation of the $q$-de Rham complex with étale coordinates · [Lean](#lean-r-a-5-8-22) | [ADI 5.8.21](ADI.md#r-adi-5-8-21) |
| <a id="r-a-5-9-1"></a>A.5.9.1 | 559 | Definition · The cohomology modules | — |
| <a id="r-a-5-9-2"></a>A.5.9.2 | 559 | Lemma · Finite resolutions over the completed base · [Lean](#lean-r-a-5-9-2) | [ADI 5.9.2](ADI.md#r-adi-5-9-2) |
| <a id="r-a-5-9-3"></a>A.5.9.3 | 559 | Proposition · Perfectness for proper smooth schemes · [Lean](#lean-r-a-5-9-3) | [ADI 5.9.3](ADI.md#r-adi-5-9-3) |
| <a id="r-a-5-9-4"></a>A.5.9.4 | 560 | Proposition · Products of projective lines · [Lean](#lean-r-a-5-9-4) | [ADI 5.9.4](ADI.md#r-adi-5-9-4) |
| <a id="r-a-5-10-1"></a>A.5.10.1 | 561 | Definition · Regularity of the structure map | — |
| <a id="r-a-5-10-2"></a>A.5.10.2 | 561 | Example · A finite free map without smooth approximation · [Lean](#lean-r-a-5-10-2) | — |
| <a id="r-a-5-10-3"></a>A.5.10.3 | 561 | Definition · The complex of a regular algebra | — |
| <a id="r-a-5-10-4"></a>A.5.10.4 | 561 | Lemma · Finality of a smooth approximation · [Lean](#lean-r-a-5-10-4) | [ADI 5.10.3](ADI.md#r-adi-5-10-3) |
| <a id="r-a-5-10-5"></a>A.5.10.5 | 561 | Lemma · The special fibre of a smooth approximation · [Lean](#lean-r-a-5-10-5) | [ADI 5.10.4](ADI.md#r-adi-5-10-4) |
| <a id="r-a-5-10-6"></a>A.5.10.6 | 562 | Definition · The inherited Aomoto–Jackson complex of a filtered colimit | — |
| <a id="r-a-5-10-7"></a>A.5.10.7 | 562 | Lemma · Calculation in inherited étale coordinates · [Lean](#lean-r-a-5-10-7) | [ADI 5.10.6](ADI.md#r-adi-5-10-6) |
## Comparison isomorphisms

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-6-1-1"></a>A.6.1.1 | 563 | Definition · The thickenings at $q=1$ | — |
| <a id="r-a-6-1-2"></a>A.6.1.2 | 563 | Definition · Completion at a rational prime | — |
| <a id="r-a-6-1-3"></a>A.6.1.3 | 563 | Definition · The two local complexes and Frobenius base change | — |
| <a id="r-a-6-1-4"></a>A.6.1.4 | 563 | Lemma · Projection to one prime · [Lean](#lean-r-a-6-1-4) | [ADI 6.1.4](ADI.md#r-adi-6-1-4) |
| <a id="r-a-6-1-5"></a>A.6.1.5 | 564 | Lemma · The graph presentation on a chart with étale coordinates · [Lean](#lean-r-a-6-1-5) | [ADI 6.1.5](ADI.md#r-adi-6-1-5) |
| <a id="r-a-6-1-6"></a>A.6.1.6 | 564 | Lemma · Naturality for inclusions of graph factors · [Lean](#lean-r-a-6-1-6) | [ADI 6.1.6](ADI.md#r-adi-6-1-6) |
| <a id="r-a-6-1-7"></a>A.6.1.7 | 565 | Theorem · Comparison with $p$-adic $q$-crystalline cohomology · [Lean](#lean-r-a-6-1-7) | [ADI 6.1.7](ADI.md#r-adi-6-1-7) |
| <a id="r-a-6-1-8"></a>A.6.1.8 | 567 | Example · Two specializations on the affine line · [Lean](#lean-r-a-6-1-8) | — |
| <a id="r-a-6-1-9"></a>A.6.1.9 | 567 | Lemma · Completing a perfect complex at a prime · [Lean](#lean-r-a-6-1-9) | [ADI 6.1.8](ADI.md#r-adi-6-1-8) |
| <a id="r-a-6-1-10"></a>A.6.1.10 | 568 | Proposition · The $p$-adic comparison for proper smooth schemes · [Lean](#lean-r-a-6-1-10) | [ADI 6.1.9](ADI.md#r-adi-6-1-9) |
## The conjectures on canonical q-deformations

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-a-7-1-1"></a>A.7.1.1 | 569 | Definition · The constant family | — |
| <a id="r-a-7-1-2"></a>A.7.1.2 | 569 | Definition · Presentations of constant families | — |
| <a id="r-a-7-1-3"></a>A.7.1.3 | 569 | Lemma · Maps of constant presentations · [Lean](#lean-r-a-7-1-3) | [ADI 7.1.3](ADI.md#r-adi-7-1-3) |
| <a id="r-a-7-1-4"></a>A.7.1.4 | 570 | Lemma · External products on graphs · [Lean](#lean-r-a-7-1-4) | [ADI 7.1.4](ADI.md#r-adi-7-1-4) |
| <a id="r-a-7-1-5"></a>A.7.1.5 | 571 | Lemma · Products after passage to the affine diagram · [Lean](#lean-r-a-7-1-5) | [ADI 7.1.5](ADI.md#r-adi-7-1-5) |
| <a id="r-a-7-1-6"></a>A.7.1.6 | 572 | Theorem · The functorial $E_\infty$-algebra and its special fibre · [Lean](#lean-r-a-7-1-6) | [ADI 7.1.6](ADI.md#r-adi-7-1-6) |
| <a id="r-a-7-1-7"></a>A.7.1.7 | 572 | Example · An integral change of basis for a translation · [Lean](#lean-r-a-7-1-7) | — |
| <a id="r-a-7-2-1"></a>A.7.2.1 | 573 | Definition · Semilinear operations on a constant graph | — |
| <a id="r-a-7-2-2"></a>A.7.2.2 | 573 | Lemma · Frobenius on the primewise complex · [Lean](#lean-r-a-7-2-2) | [ADI 7.2.2](ADI.md#r-adi-7-2-2) |
| <a id="r-a-7-2-3"></a>A.7.2.3 | 574 | Lemma · Change of parameter on a primewise graph · [Lean](#lean-r-a-7-2-3) | [ADI 7.2.3](ADI.md#r-adi-7-2-3) |
| <a id="r-a-7-2-4"></a>A.7.2.4 | 574 | Proposition · Frobenius and change of the parameter · [Lean](#lean-r-a-7-2-4) | [ADI 7.2.4](ADI.md#r-adi-7-2-4) |
| <a id="r-a-7-2-5"></a>A.7.2.5 | 575 | Definition · The Tate generator | — |
| <a id="r-a-7-2-6"></a>A.7.2.6 | 575 | Lemma · The two operations on the Tate generator · [Lean](#lean-r-a-7-2-6) | [ADI 7.2.6](ADI.md#r-adi-7-2-6) |
| <a id="r-a-7-2-7"></a>A.7.2.7 | 576 | Lemma · Ordinary comparison of the Tate class · [Lean](#lean-r-a-7-2-7) | [ADI 7.2.7](ADI.md#r-adi-7-2-7) |
| <a id="r-a-7-3-1"></a>A.7.3.1 | 576 | Definition · The relative base with étale coordinates | — |
| <a id="r-a-7-3-2"></a>A.7.3.2 | 576 | Definition · The relative Aomoto–Jackson complex of a graph | — |
| <a id="r-a-7-3-3"></a>A.7.3.3 | 577 | Lemma · The last object over the base with étale coordinates · [Lean](#lean-r-a-7-3-3) | [ADI 7.3.3](ADI.md#r-adi-7-3-3) |
| <a id="r-a-7-3-4"></a>A.7.3.4 | 577 | Definition · Ordinary evaluation over the base with étale coordinates | — |
| <a id="r-a-7-3-5"></a>A.7.3.5 | 577 | Lemma · Denominators in relative evaluation · [Lean](#lean-r-a-7-3-5) | [ADI 7.3.5](ADI.md#r-adi-7-3-5) |
| <a id="r-a-7-3-6"></a>A.7.3.6 | 578 | Theorem · The relative $q$-de Rham algebra · [Lean](#lean-r-a-7-3-6) | [ADI 7.3.6](ADI.md#r-adi-7-3-6) |
| <a id="r-a-7-3-7"></a>A.7.3.7 | 579 | Lemma · Lifting cohomology from $h^{m-1}$ to $h^m$ · [Lean](#lean-r-a-7-3-7) | [ADI 7.3.7](ADI.md#r-adi-7-3-7) |
| <a id="r-a-7-3-8"></a>A.7.3.8 | 579 | Proposition · Projectivity over a base with étale coordinates · [Lean](#lean-r-a-7-3-8) | [ADI 7.3.8](ADI.md#r-adi-7-3-8) |
| <a id="r-a-7-3-9"></a>A.7.3.9 | 579 | Definition · The finite Taylor operator on relative cohomology | — |
| <a id="r-a-7-3-10"></a>A.7.3.10 | 580 | Lemma · Ordinary derivatives on a rationalized graph · [Lean](#lean-r-a-7-3-10) | [ADI 7.3.10](ADI.md#r-adi-7-3-10) |
| <a id="r-a-7-3-11"></a>A.7.3.11 | 580 | Lemma · The base operator on relative graphs · [Lean](#lean-r-a-7-3-11) | [ADI 7.3.11](ADI.md#r-adi-7-3-11) |
| <a id="r-a-7-3-12"></a>A.7.3.12 | 581 | Proposition · The relative $q$-connection · [Lean](#lean-r-a-7-3-12) | [ADI 7.3.12](ADI.md#r-adi-7-3-12) |
| <a id="r-a-7-4-1"></a>A.7.4.1 | 582 | Definition · A flat connection in étale coordinates | — |
| <a id="r-a-7-4-2"></a>A.7.4.2 | 582 | Lemma · Semilinear operators in étale torus parameters · [Lean](#lean-r-a-7-4-2) | [ADI 7.4.2](ADI.md#r-adi-7-4-2) |
| <a id="r-a-7-4-3"></a>A.7.4.3 | 582 | Proposition · Monomial changes of coordinates on the torus · [Lean](#lean-r-a-7-4-3) | [ADI 7.4.3](ADI.md#r-adi-7-4-3) |
| <a id="r-a-7-4-4"></a>A.7.4.4 | 583 | Lemma · A signed permutation of étale coordinates · [Lean](#lean-r-a-7-4-4) | [ADI 7.4.4](ADI.md#r-adi-7-4-4) |
| <a id="r-a-7-4-5"></a>A.7.4.5 | 583 | Lemma · The logarithm of a semilinear scaling · [Lean](#lean-r-a-7-4-5) | [ADI 7.4.5](ADI.md#r-adi-7-4-5) |
| <a id="r-a-7-4-6"></a>A.7.4.6 | 584 | Proposition · Changes of étale coordinates over the rational completed base · [Lean](#lean-r-a-7-4-6) | [ADI 7.4.6](ADI.md#r-adi-7-4-6) |
| <a id="r-a-7-4-7"></a>A.7.4.7 | 584 | Remark · Quasi-nilpotence on the special fibre | — |
| <a id="r-a-7-4-8"></a>A.7.4.8 | 585 | Example · A translated rank-one connection · [Lean](#lean-r-a-7-4-8) | — |
| <a id="r-a-7-5-1"></a>A.7.5.1 | 585 | Definition · Coefficients for the comparison with singular cohomology | — |
| <a id="r-a-7-5-2"></a>A.7.5.2 | 585 | Lemma · Coefficient rings and rational reductions · [Lean](#lean-r-a-7-5-2) | [ADI 7.5.2](ADI.md#r-adi-7-5-2) |
| <a id="r-a-7-5-3"></a>A.7.5.3 | 586 | Proposition · The case of free de Rham cohomology · [Lean](#lean-r-a-7-5-3) | [ADI 7.5.3](ADI.md#r-adi-7-5-3) |
| <a id="r-a-7-5-4"></a>A.7.5.4 | 586 | Lemma · Products of projective lines · [Lean](#lean-r-a-7-5-4) | [ADI 7.5.4](ADI.md#r-adi-7-5-4) |
| <a id="r-a-7-5-5"></a>A.7.5.5 | 587 | Definition · The double cover used for the elliptic example | — |
| <a id="r-a-7-5-6"></a>A.7.5.6 | 587 | Lemma · The elliptic calculation · [Lean](#lean-r-a-7-5-6) | [ADI 7.5.6](ADI.md#r-adi-7-5-6) |
| <a id="r-a-7-5-7"></a>A.7.5.7 | 588 | Lemma · The linearized Frobenius away from its divisor · [Lean](#lean-r-a-7-5-7) | [ADI 7.5.7](ADI.md#r-adi-7-5-7) |
| <a id="r-a-7-5-8"></a>A.7.5.8 | 589 | Lemma · Torsion support above a fixed prime · [Lean](#lean-r-a-7-5-8) | [ADI 7.5.8](ADI.md#r-adi-7-5-8) |
| <a id="r-a-7-5-9"></a>A.7.5.9 | 589 | Lemma · The coefficient ring after inverting the parameter · [Lean](#lean-r-a-7-5-9) | [ADI 7.5.9](ADI.md#r-adi-7-5-9) |
| <a id="r-a-7-5-10"></a>A.7.5.10 | 589 | Proposition · The elementary divisors after inverting $h$ · [Lean](#lean-r-a-7-5-10) | [ADI 7.5.10](ADI.md#r-adi-7-5-10) |
| <a id="r-a-7-5-11"></a>A.7.5.11 | 590 | Example · Torsion elementary divisors · [Lean](#lean-r-a-7-5-11) | — |
| <a id="r-a-7-5-12"></a>A.7.5.12 | 590 | Lemma · Descent of the Betti elementary divisors · [Lean](#lean-r-a-7-5-12) | [ADI 7.5.11](ADI.md#r-adi-7-5-11) |
| <a id="r-a-7-6-1"></a>A.7.6.1 | 591 | Definition · The two coefficient maps to the period ring | — |
| <a id="r-a-7-6-2"></a>A.7.6.2 | 591 | Lemma · Residues and finite scalar extensions · [Lean](#lean-r-a-7-6-2) | [ADI 7.6.2](ADI.md#r-adi-7-6-2) |
| <a id="r-a-7-6-3"></a>A.7.6.3 | 592 | Lemma · Change of coefficients on the graph of a constant family · [Lean](#lean-r-a-7-6-3) | [ADI 7.6.3](ADI.md#r-adi-7-6-3) |
| <a id="r-a-7-6-4"></a>A.7.6.4 | 592 | Example · A polynomial chart over the period ring · [Lean](#lean-r-a-7-6-4) | — |
| <a id="r-a-7-6-5"></a>A.7.6.5 | 592 | Definition · The two bases and the divided variable differences | — |
| <a id="r-a-7-6-6"></a>A.7.6.6 | 593 | Lemma · The ideal and completion of a test prism · [Lean](#lean-r-a-7-6-6) | [ADI 7.6.5](ADI.md#r-adi-7-6-5) |
| <a id="r-a-7-6-7"></a>A.7.6.7 | 593 | Lemma · The prisms representing lifts of parameters · [Lean](#lean-r-a-7-6-7) | [ADI 7.6.6](ADI.md#r-adi-7-6-6) |
| <a id="r-a-7-6-8"></a>A.7.6.8 | 594 | Lemma · Acyclicity for the sheaf of lifts · [Lean](#lean-r-a-7-6-8) | [ADI 7.6.7](ADI.md#r-adi-7-6-7) |
| <a id="r-a-7-6-9"></a>A.7.6.9 | 594 | Lemma · Geometric base change on a constant family | [ADI 7.6.8](ADI.md#r-adi-7-6-8) |
| <a id="r-a-7-6-10"></a>A.7.6.10 | 595 | Lemma · The two completed scalar extensions | [ADI 7.6.9](ADI.md#r-adi-7-6-9) |
| <a id="r-a-7-6-11"></a>A.7.6.11 | 595 | Definition · The pro-étale complex | — |
| <a id="r-a-7-6-12"></a>A.7.6.12 | 595 | Lemma · Identification of the value at the cyclotomic parameter | [ADI 7.6.11](ADI.md#r-adi-7-6-11) |
| <a id="r-a-7-6-13"></a>A.7.6.13 | 595 | Example · Finite étale algebras · [Lean](#lean-r-a-7-6-13) | — |
| <a id="r-a-7-6-14"></a>A.7.6.14 | 596 | Proposition · Multiplication and Frobenius in the period comparison | [ADI 7.6.12](ADI.md#r-adi-7-6-12) |
| <a id="r-a-7-6-15"></a>A.7.6.15 | 597 | Theorem · Comparison with integral singular cohomology · [Lean](#lean-r-a-7-6-15) | [ADI 7.6.13](ADI.md#r-adi-7-6-13) |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-a-2-1-3"></a>
### [A.2.1.3](A.md#r-a-2-1-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.qInt_eval_one`](../../Masullo/AppendixA/Preparations/GaussianAnalogs.lean#L289) | No gap found |
| [`ADI.factorial_eval_one`](../../Masullo/AppendixA/Preparations/GaussianAnalogs.lean#L295) | No gap found |
| [`ADI.gaussian_eval_one`](../../Masullo/AppendixA/Preparations/GaussianAnalogs.lean#L309) | No gap found |
| [`ADI.gaussian_product`](../../Masullo/AppendixA/Preparations/GaussianAnalogs.lean#L373) | No gap found |

<a id="lean-r-a-2-2-2"></a>
### [A.2.2.2](A.md#r-a-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.laurent_chart`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L896) | No gap found |

<a id="lean-r-a-2-2-3"></a>
### [A.2.2.3](A.md#r-a-2-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Chart.existsUnique_scaling`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L343) | No gap found |
| [`ADI.Chart.scaling_spec`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L394) | No gap found |
| [`ADI.Chart.scaling_commute`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L398) | No gap found |
| [`ADI.Chart.existsUnique_difference`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L657) | No gap found |

<a id="lean-r-a-2-2-5"></a>
### [A.2.2.5](A.md#r-a-2-2-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Chart.special_fibre_termwise`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L278) | No gap found |
| [`ADI.Chart.derived_special_fibre`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L439) | No gap found |
| [`ADI.Chart.factor_map`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L561) | No gap found |
| [`ADI.Chart.factor_inclusion_witness`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L691) | No gap found |
| [`ADI.Chart.two_variable_square`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L780) | No gap found |
| [`ADI.Chart.differential_squared`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L826) | No gap found |
| [`ADI.Chart.jackson_mul`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L867) | No gap found |
| [`ADI.Chart.jackson_coord`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L883) | No gap found |

<a id="lean-r-a-2-2-6"></a>
### [A.2.2.6](A.md#r-a-2-2-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Line.derivative_monomial`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L817) | No gap found |
| [`ADI.Line.finite_complex`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1065) | No gap found |
| [`ADI.Line.regular_qInt`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1180) | No gap found |
| [`ADI.Line.finite_H0`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1259) | No gap found |
| [`ADI.Line.weightIdeal_le`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1289) | No gap found |
| [`ADI.Line.finite_H1`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1609) | No gap found |
| [`ADI.Line.complete`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1755) | No gap found |
| [`ADI.Line.H0`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L1883) | No gap found |
| [`ADI.Line.H1`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L2045) | No gap found |
| [`ADI.Line.special_weight`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L2068) | No gap found |
| [`ADI.Line.weight_two_witness`](../../Masullo/AppendixA/Preparations/AffineLine.lean#L2107) | No gap found |
| [`ADI.line_chart_witness`](../../Masullo/AppendixA/Preparations/JacksonComplex.lean#L916) | No gap found |

<a id="lean-r-a-2-3-5"></a>
### [A.2.3.5](A.md#r-a-2-3-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.existsUnique_powerLambda`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L730) | No gap found |
| [`ADI.Presentation.powerLambda_spec`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L743) | No gap found |
| [`ADI.Presentation.localized_frobenius`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L748) | No gap found |
| [`ADI.Presentation.integral_adams_series`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L782) | No gap found |

<a id="lean-r-a-2-3-6"></a>
### [A.2.3.6](A.md#r-a-2-3-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.localization_injective`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L470) | No gap found |
| [`ADI.Presentation.existsUnique_power`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L986) | No gap found |
| [`ADI.Presentation.power_spec`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L1025) | No gap found |
| [`ADI.Presentation.power_rec`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L1042) | No gap found |

<a id="lean-r-a-2-3-7"></a>
### [A.2.3.7](A.md#r-a-2-3-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.regular_span`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L1071) | No gap found |
| [`ADI.Presentation.regular_completedSpan`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L1079) | No gap found |
| [`ADI.Presentation.regular_closedSpan`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L1084) | No gap found |

<a id="lean-r-a-2-3-8"></a>
### [A.2.3.8](A.md#r-a-2-3-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.exists_fibreEquiv`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L40) | No gap found |
| [`ADI.specialize_numerator`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L80) | No gap found |
| [`ADI.Presentation.specialize_power`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L176) | No gap found |
| [`ADI.Presentation.power_add`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L201) | No gap found |

<a id="lean-r-a-2-3-9"></a>
### [A.2.3.9](A.md#r-a-2-3-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.factorial_unit`](../../Masullo/AppendixA/CorrectedPowers/Presentations.lean#L388) | No gap found |
| [`ADI.Presentation.power_sub_lines`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L294) | No gap found |

<a id="lean-r-a-2-3-10"></a>
### [A.2.3.10](A.md#r-a-2-3-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.diagonal_witness`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L450) | No gap found |

<a id="lean-r-a-2-3-12"></a>
### [A.2.3.12](A.md#r-a-2-3-12)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.existsUnique_scalarLambda`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L821) | No gap found |
| [`ADI.Presentation.adams_qInt`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L847) | No gap found |
| [`ADI.Presentation.power_rec_localized`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L879) | No gap found |
| [`ADI.Presentation.power_scalar`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L960) | No gap found |
| [`ADI.Presentation.power_product`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L1004) | No gap found |
| [`ADI.Presentation.power_comp`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L1049) | No gap found |

<a id="lean-r-a-2-3-13"></a>
### [A.2.3.13](A.md#r-a-2-3-13)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.power_two`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L1099) | No gap found |
| [`ADI.Presentation.power_two_scalar`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L1110) | No gap found |
| [`ADI.Presentation.power_three`](../../Masullo/AppendixA/CorrectedPowers/RecursiveLaws.lean#L1122) | No gap found |

<a id="lean-r-a-2-4-2"></a>
### [A.2.4.2](A.md#r-a-2-4-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Derived.nakayama`](../../Masullo/AppendixA/Derived/Nakayama.lean#L177) | No gap found |
| [`ADI.Derived.complete_of_terms`](../../Masullo/AppendixA/Derived/Nakayama.lean#L209) | No gap found |

<a id="lean-r-a-2-4-3"></a>
### [A.2.4.3](A.md#r-a-2-4-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Derived.completed_base_witness`](../../Masullo/AppendixA/Derived/Nakayama.lean#L342) | No gap found |
| [`ADI.Derived.not_complete_base`](../../Masullo/AppendixA/Derived/Nakayama.lean#L390) | No gap found |
| [`ADI.cyclotomic_six_eq`](../../Masullo/AppendixA/Derived/Nakayama.lean#L411) | No gap found |
| [`ADI.cyclotomic_six_inverse`](../../Masullo/AppendixA/Derived/Nakayama.lean#L416) | No gap found |
| [`ADI.cyclotomic_six_completed`](../../Masullo/AppendixA/Derived/Nakayama.lean#L429) | No gap found |
| [`ADI.cyclotomic_six_special`](../../Masullo/AppendixA/Derived/Nakayama.lean#L452) | No gap found |
| [`ADI.cyclotomic_six_nonunit`](../../Masullo/AppendixA/Derived/Nakayama.lean#L458) | No gap found |
| [`ADI.cyclotomic_six_cokernel`](../../Masullo/AppendixA/Derived/Nakayama.lean#L465) | No gap found |

<a id="lean-r-a-3-1-2"></a>
### [A.3.1.2](A.md#r-a-3-1-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.ker_augment`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L66) | No gap found |
| [`ADI.Graph.regular_equations`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L155) | No gap found |

<a id="lean-r-a-3-1-4"></a>
### [A.3.1.4](A.md#r-a-3-1-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.translation_witness`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L1002) | No gap found |

<a id="lean-r-a-3-1-6"></a>
### [A.3.1.6](A.md#r-a-3-1-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.expansion_injective`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L447) | No gap found |
| [`ADI.Graph.mul_symbol`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L531) | No gap found |

<a id="lean-r-a-3-1-7"></a>
### [A.3.1.7](A.md#r-a-3-1-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.special_fibre_pd`](../../Masullo/AppendixA/CoordinateChange/SpecialFibreResiduals.lean#L40) | Open here |
| [`ADI.Graph.mem_span_iff`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L710) | No gap found |
| [`ADI.Graph.polynomial_mem`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L715) | No gap found |
| [`ADI.Graph.completion_closure`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L860) | No gap found |
| [`ADI.Graph.special_fibre`](../../Masullo/AppendixA/Graphs/ModuleBasis.lean#L982) | No gap found |

<a id="lean-r-a-3-2-2"></a>
### [A.3.2.2](A.md#r-a-3-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.exists_localPartial`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L146) | No gap found |
| [`ADI.localPartial_fraction`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L167) | No gap found |
| [`ADI.Graph.partial_right`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L638) | No gap found |
| [`ADI.Graph.partial_left`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L654) | No gap found |
| [`ADI.Graph.partial_mem`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L721) | No gap found |
| [`ADI.Graph.exists_partial`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L746) | No gap found |
| [`ADI.Graph.partialOp_of`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L757) | No gap found |
| [`ADI.Graph.partial_commute`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L764) | No gap found |
| [`ADI.Graph.exists_identityChart`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L778) | No gap found |
| [`ADI.Graph.exists_factors`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1088) | No gap found |
| [`ADI.Graph.factors_spec`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1104) | No gap found |
| [`ADI.Graph.quasiIso_iX`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1146) | No gap found |
| [`ADI.Graph.quasiIso_iY`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1151) | No gap found |
| [`ADI.Graph.Contraction.quasiIso`](../../Masullo/AppendixA/Graphs/JacksonMaps/QuasiIso.lean#L410) | No gap found |
| [`ADI.Graph.quasiIso_block`](../../Masullo/AppendixA/Graphs/JacksonMaps/QuasiIso.lean#L1121) | No gap found |

<a id="lean-r-a-3-2-3"></a>
### [A.3.2.3](A.md#r-a-3-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.translation_square`](../../Masullo/AppendixA/CoordinateChange/SpecialFibreResiduals.lean#L76) | No gap found |
| [`ADI.Graph.translation_differential_witness`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1187) | No gap found |

<a id="lean-r-a-3-2-4"></a>
### [A.3.2.4](A.md#r-a-3-2-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.pullback_special_fibre`](../../Masullo/AppendixA/CoordinateChange/SpecialFibreResiduals.lean#L23) | Open here |
| [`ADI.Graph.existsUnique_pullback`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1168) | No gap found |
| [`ADI.Graph.pullback_comp_iX`](../../Masullo/AppendixA/Graphs/JacksonMaps.lean#L1331) | No gap found |
| [`ADI.Graph.pullback_spec`](../../Masullo/AppendixA/Graphs/RankOneComposition.lean#L98) | No gap found |

<a id="lean-r-a-3-3-3"></a>
### [A.3.3.3](A.md#r-a-3-3-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.relation_commute`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L121) | No gap found |
| [`ADI.Presentation.relations_mod`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L639) | No gap found |
| [`ADI.Presentation.relations_classical`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L1126) | No gap found |

<a id="lean-r-a-3-3-5"></a>
### [A.3.3.5](A.md#r-a-3-3-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.relation_preserves_weight`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L1205) | No gap found |
| [`ADI.Presentation.weighted_cofinal`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L1306) | No gap found |
| [`ADI.Presentation.layer_equiv`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L1530) | No gap found |

<a id="lean-r-a-3-3-6"></a>
### [A.3.3.6](A.md#r-a-3-3-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.PolynomialPresentation.line_witness`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L1346) | No gap found |
| [`ADI.Presentation.factorial_torsion_witness`](../../Masullo/AppendixA/Envelopes/WeightedFiltration.lean#L1794) | No gap found |

<a id="lean-r-a-3-3-7"></a>
### [A.3.3.7](A.md#r-a-3-3-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Presentation.exists_layerProjection`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L51) | No gap found |
| [`ADI.Presentation.weightedLevel_precision`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L72) | No gap found |
| [`ADI.Presentation.layer_exact`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L87) | No gap found |
| [`ADI.Presentation.completed_regular`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L101) | No gap found |
| [`ADI.Presentation.exact_weighted_sections`](../../Masullo/AppendixA/Envelopes/ExactLayers/Layers.lean#L797) | No gap found |
| [`ADI.Presentation.exact_diagonal_sections`](../../Masullo/AppendixA/Envelopes/ExactLayers/Layers.lean#L820) | No gap found |

<a id="lean-r-a-3-3-8"></a>
### [A.3.3.8](A.md#r-a-3-3-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.ClassicalFibre.monomial_val`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L330) | No gap found |
| [`ADI.ClassicalFibre.exists_differential`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L338) | No gap found |
| [`ADI.ClassicalFibre.differential_squared`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L365) | No gap found |
| [`ADI.ClassicalFibre.dTerm_comp`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L382) | No gap found |
| [`ADI.PolynomialPresentation.derived_special_fibre`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L511) | Open here |
| [`ADI.PolynomialPresentation.monomial_line_witness`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L535) | No gap found |
| [`ADI.PolynomialPresentation.classical_line_witness`](../../Masullo/AppendixA/Envelopes/ClassicalFibre.lean#L554) | No gap found |
| [`ADI.Presentation.completed_separated`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L179) | No gap found |
| [`ADI.Presentation.completed_complete`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L185) | No gap found |
| [`ADI.Presentation.completed_special`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L332) | No gap found |
| [`ADI.PolynomialPresentation.partial_mem`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L1027) | No gap found |
| [`ADI.PolynomialPresentation.exists_partial`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L1113) | No gap found |
| [`ADI.PolynomialPresentation.partialOp_spec`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L1128) | No gap found |
| [`ADI.PolynomialPresentation.partial_commute`](../../Masullo/AppendixA/Envelopes/ExactLayers.lean#L1174) | No gap found |

<a id="lean-r-a-3-3-10"></a>
### [A.3.3.10](A.md#r-a-3-3-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Hyperbola.basis_independent`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L478) | No gap found |
| [`ADI.Hyperbola.tail_eq`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L492) | No gap found |
| [`ADI.Hyperbola.derivatives`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L597) | No gap found |

<a id="lean-r-a-3-3-11"></a>
### [A.3.3.11](A.md#r-a-3-3-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Hyperbola.difference_product`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L851) | No gap found |
| [`ADI.Hyperbola.mul_tail`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L939) | No gap found |
| [`ADI.Hyperbola.partial_tail`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L963) | No gap found |

<a id="lean-r-a-3-3-12"></a>
### [A.3.3.12](A.md#r-a-3-3-12)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Hyperbola.comparison`](../../Masullo/AppendixA/Envelopes/Hyperbola.lean#L997) | Open here |

<a id="lean-r-a-3-3-14"></a>
### [A.3.3.14](A.md#r-a-3-3-14)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.StandardEtale.regular`](../../Masullo/AppendixA/Envelopes/StandardEtale.lean#L398) | No gap found |

<a id="lean-r-a-3-3-15"></a>
### [A.3.3.15](A.md#r-a-3-3-15)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.special_restriction`](../../Masullo/AppendixA/CoordinateChange/SpecialFibreResiduals.lean#L132) | Open here |
| [`ADI.PolynomialPresentation.exists_coeffMap`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L442) | No gap found |
| [`ADI.PolynomialPresentation.exists_ordinaryPartial`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L471) | No gap found |
| [`ADI.PolynomialPresentation.ordinaryPartial_algebraMap`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L496) | No gap found |
| [`ADI.PolynomialPresentation.ordinaryPartial_cont`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L502) | No gap found |
| [`ADI.PolynomialPresentation.ordinaryPartial_commute`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L509) | No gap found |
| [`ADI.FramedPresentation.exists_section`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L1075) | No gap found |
| [`ADI.FramedPresentation.sectionMap_spec`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L1388) | No gap found |
| [`ADI.StandardEtale.comparison`](../../Masullo/AppendixA/Envelopes/StandardEtale.lean#L431) | Depends on a gap |
| [`ADI.StandardEtale.zero_target`](../../Masullo/AppendixA/Envelopes/StandardEtale.lean#L625) | No gap found |

<a id="lean-r-a-3-3-17"></a>
### [A.3.3.17](A.md#r-a-3-3-17)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.diagonal_idempotent`](../../Masullo/AppendixA/CoordinateChange/PresentationFlags.lean#L20) | No gap found |

<a id="lean-r-a-3-3-18"></a>
### [A.3.3.18](A.md#r-a-3-3-18)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.split_selector`](../../Masullo/AppendixA/CoordinateChange/LiftGraphExamples.lean#L211) | No gap found |

<a id="lean-r-a-3-3-20"></a>
### [A.3.3.20](A.md#r-a-3-3-20)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.PresentationFlag.constant_injective`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L377) | Open here |
| [`ADI.PresentationFlag.constant_quasiIso`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L383) | Open here |
| [`ADI.PresentationFlag.inclusion_witness`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L400) | Open here |

<a id="lean-r-a-3-3-21"></a>
### [A.3.3.21](A.md#r-a-3-3-21)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineChart.change_cocycle`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L188) | Depends on a gap |
| [`ADI.FrameFamily.comparison_in_face`](../../Masullo/AppendixA/CoordinateChange/OrderedFamilies.lean#L104) | Open here |

<a id="lean-r-a-3-3-22"></a>
### [A.3.3.22](A.md#r-a-3-3-22)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FrameFamily.translated_family_witness`](../../Masullo/AppendixA/CoordinateChange/OrderedFamilies.lean#L180) | Depends on a gap |
| [`ADI.PresentationFlag.translated_flag_witness`](../../Masullo/AppendixA/CoordinateChange/PresentationFlags.lean#L699) | No gap found |

<a id="lean-r-a-3-3-23"></a>
### [A.3.3.23](A.md#r-a-3-3-23)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.translated_third_edge`](../../Masullo/AppendixA/Graphs/TranslatedEdge.lean#L272) | No gap found |

<a id="lean-r-a-3-3-24"></a>
### [A.3.3.24](A.md#r-a-3-3-24)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.rank_one_edges`](../../Masullo/AppendixA/Graphs/RankOneComposition.lean#L109) | Open here |
| [`ADI.Graph.pullback_rank_one`](../../Masullo/AppendixA/Graphs/RankOneComposition.lean#L122) | Depends on a gap |
| [`ADI.Graph.rank_one_witness`](../../Masullo/AppendixA/Graphs/RankOneComposition.lean#L162) | Depends on a gap |

<a id="lean-r-a-3-3-25"></a>
### [A.3.3.25](A.md#r-a-3-3-25)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Graph.common_section`](../../Masullo/AppendixA/Graphs/RankOneComposition.lean#L147) | No gap found |

<a id="lean-r-a-3-3-26"></a>
### [A.3.3.26](A.md#r-a-3-3-26)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.nonregular_equation`](../../Masullo/AppendixA/CoordinateChange/LiftGraphExamples.lean#L539) | No gap found |

<a id="lean-r-a-3-4-2"></a>
### [A.3.4.2](A.md#r-a-3-4-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.exists_of_chart`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L1405) | Open here |
| [`ADI.FramedPresentation.quasiIso_j`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L1410) | Open here |
| [`ADI.FramedPresentation.line_witness`](../../Masullo/AppendixA/Envelopes/ComparisonSections.lean#L1414) | Open here |

<a id="lean-r-a-3-4-3"></a>
### [A.3.4.3](A.md#r-a-3-4-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineChart.change_isIso`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L177) | Depends on a gap |
| [`ADI.AffineChart.translation_witness`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L224) | Depends on a gap |
| [`ADI.face_colimit`](../../Masullo/AppendixA/CoordinateChange/LiftGraphExamples.lean#L622) | No gap found |
| [`ADI.face_colimit_transport`](../../Masullo/AppendixA/CoordinateChange/LiftGraphExamples.lean#L645) | No gap found |
| [`ADI.FrameFamily.card_pred`](../../Masullo/AppendixA/CoordinateChange/OrderedFamilies.lean#L39) | No gap found |
| [`ADI.FrameFamily.common_complex`](../../Masullo/AppendixA/CoordinateChange/OrderedFamilies.lean#L78) | Open here |

<a id="lean-r-a-3-4-5"></a>
### [A.3.4.5](A.md#r-a-3-4-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.adjoin_lift`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L28) | Open here |

<a id="lean-r-a-3-4-6"></a>
### [A.3.4.6](A.md#r-a-3-4-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineChart.map_of_lift`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L139) | Depends on a gap |
| [`ADI.AffineChart.special_fibre_natural`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L206) | Open here |
| [`ADI.ParameterLift.ideal_le`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L519) | No gap found |
| [`ADI.ParameterLift.map_apply`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L628) | No gap found |
| [`ADI.FramedPresentation.isIso_j`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L773) | Depends on a gap |

<a id="lean-r-a-3-4-8"></a>
### [A.3.4.8](A.md#r-a-3-4-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.graph_roof`](../../Masullo/AppendixA/CoordinateChange/LiftGraphExamples.lean#L589) | Open here |

<a id="lean-r-a-3-4-10"></a>
### [A.3.4.10](A.md#r-a-3-4-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineChart.change_natural`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L194) | Depends on a gap |

<a id="lean-r-a-3-4-12"></a>
### [A.3.4.12](A.md#r-a-3-4-12)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.cyclotomic`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L789) | Open here |

<a id="lean-r-a-3-4-13"></a>
### [A.3.4.13](A.md#r-a-3-4-13)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.permutation_coefficients`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L797) | Open here |

<a id="lean-r-a-3-4-14"></a>
### [A.3.4.14](A.md#r-a-3-4-14)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.permutation_homotopy`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L809) | Open here |
| [`ADI.FramedPresentation.permutation_witness`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L846) | Open here |

<a id="lean-r-a-3-4-15"></a>
### [A.3.4.15](A.md#r-a-3-4-15)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.FramedPresentation.pullback_eq_of_lifts`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L817) | Depends on a gap |

<a id="lean-r-a-3-4-16"></a>
### [A.3.4.16](A.md#r-a-3-4-16)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineChart.existsUnique_map`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L124) | Depends on a gap |
| [`ADI.FramedPresentation.pullback_eq`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L827) | Open here |

<a id="lean-r-a-3-4-18"></a>
### [A.3.4.18](A.md#r-a-3-4-18)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.ParameterLift.comp_over`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L635) | No gap found |

<a id="lean-r-a-3-4-19"></a>
### [A.3.4.19](A.md#r-a-3-4-19)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineChart.map_id`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L145) | Depends on a gap |
| [`ADI.AffineChart.map_comp`](../../Masullo/AppendixA/CoordinateChange/AffineChartFunctor.lean#L154) | Depends on a gap |
| [`ADI.ParameterLift.map_comp`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L663) | No gap found |
| [`ADI.FramedPresentation.pullback_comp`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L833) | Open here |
| [`ADI.FramedPresentation.pullback_id`](../../Masullo/AppendixA/CoordinateChange/ParameterLifts.lean#L837) | Depends on a gap |

<a id="lean-r-a-3-5-2"></a>
### [A.3.5.2](A.md#r-a-3-5-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.exists_formalLift`](../../Masullo/AppendixA/SmallEtale/FormalLiftDescent.lean#L472) | No gap found |
| [`ADI.EtaleSite.exists_closed`](../../Masullo/AppendixA/SmallEtale/Thickenings.lean#L30) | No gap found |
| [`ADI.EtaleSite.etale_equivalence`](../../Masullo/AppendixA/SmallEtale/Thickenings.lean#L100) | No gap found |

<a id="lean-r-a-3-5-3"></a>
### [A.3.5.3](A.md#r-a-3-5-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.h_action_witness`](../../Masullo/AppendixA/CoordinateChange/SpecialFibreResiduals.lean#L182) | Depends on a gap |
| [`ADI.EtaleSite.sheaf_derived_fibre`](../../Masullo/AppendixA/SmallEtale/AugmentedRoofs.lean#L80) | Open here |
| [`ADI.EtaleSite.FormalLift.exists_partial`](../../Masullo/AppendixA/SmallEtale/FormalLiftDescent.lean#L1027) | No gap found |
| [`ADI.EtaleSite.FormalLift.partial_commute`](../../Masullo/AppendixA/SmallEtale/FormalLiftDescent.lean#L1107) | No gap found |
| [`ADI.EtaleSite.formal_descent`](../../Masullo/AppendixA/SmallEtale/FormalLiftDescent.lean#L1130) | Open here |
| [`ADI.EtaleSite.formal_line_witness`](../../Masullo/AppendixA/SmallEtale/FormalLiftDescent.lean#L1146) | No gap found |
| [`ADI.EtaleSite.open_descent`](../../Masullo/AppendixA/SmallEtale/NonaffineDescent.lean#L73) | Open here |
| [`ADI.EtaleSite.open_affine_line_witness`](../../Masullo/AppendixA/SmallEtale/NonaffineDescent.lean#L118) | Open here |
| [`ADI.EtaleSite.exists_fibreMap`](../../Masullo/AppendixA/SmallEtale/Thickenings.lean#L137) | No gap found |
| [`ADI.EtaleSite.etale_fibreMap`](../../Masullo/AppendixA/SmallEtale/Thickenings.lean#L190) | No gap found |
| [`ADI.EtaleSite.inherited_descent`](../../Masullo/AppendixA/SmallEtale/Thickenings.lean#L206) | Open here |
| [`ADI.EtaleSite.affine_line_witness`](../../Masullo/AppendixA/SmallEtale/Thickenings.lean#L239) | Depends on a gap |

<a id="lean-r-a-3-6-2"></a>
### [A.3.6.2](A.md#r-a-3-6-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.constantFace_regular`](../../Masullo/AppendixA/SmallEtale/OverlapDiagrams.lean#L625) | Depends on a gap |
| [`ADI.EtaleSite.sheafified_faces`](../../Masullo/AppendixA/SmallEtale/OverlapDiagrams.lean#L638) | Open here |
| [`ADI.EtaleSite.AmbientLift.level_anti`](../../Masullo/AppendixA/SmallEtale/SheafifiedEnvelopes.lean#L51) | No gap found |
| [`ADI.EtaleSite.AmbientLift.commute`](../../Masullo/AppendixA/SmallEtale/SheafifiedEnvelopes.lean#L83) | Open here |
| [`ADI.EtaleSite.ambient_line_witness`](../../Masullo/AppendixA/SmallEtale/SheafifiedEnvelopes.lean#L718) | Depends on a gap |
| [`ADI.EtaleSite.AmbientLift.exists_ordinaryPartial`](../../Masullo/AppendixA/SmallEtale/TranspositionHomotopy.lean#L446) | No gap found |

<a id="lean-r-a-3-6-4"></a>
### [A.3.6.4](A.md#r-a-3-6-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.jackson_finite_order`](../../Masullo/AppendixA/SmallEtale/DifferentialOrder.lean#L386) | Open here |
| [`ADI.EtaleSite.homotopy_finite_order`](../../Masullo/AppendixA/SmallEtale/DifferentialOrder.lean#L394) | Open here |

<a id="lean-r-a-3-6-6"></a>
### [A.3.6.6](A.md#r-a-3-6-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.extend_operator`](../../Masullo/AppendixA/SmallEtale/DifferentialOrder.lean#L39) | No gap found |
| [`ADI.EtaleSite.AmbientLift.ordinary_commute`](../../Masullo/AppendixA/SmallEtale/TranspositionHomotopy.lean#L455) | No gap found |

<a id="lean-r-a-3-6-8"></a>
### [A.3.6.8](A.md#r-a-3-6-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.homotopy_over`](../../Masullo/AppendixA/SmallEtale/OverlapDiagrams.lean#L562) | No gap found |
| [`ADI.EtaleSite.sheaf_homotopy`](../../Masullo/AppendixA/SmallEtale/TranspositionHomotopy.lean#L484) | Open here |
| [`ADI.EtaleSite.homotopy_witness`](../../Masullo/AppendixA/SmallEtale/TranspositionHomotopy.lean#L505) | Open here |

<a id="lean-r-a-3-6-9"></a>
### [A.3.6.9](A.md#r-a-3-6-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.EtaleSite.overlap_roofs`](../../Masullo/AppendixA/SmallEtale/AugmentedRoofs.lean#L94) | Open here |
| [`ADI.EtaleSite.augmented_line_witness`](../../Masullo/AppendixA/SmallEtale/AugmentedRoofs.lean#L161) | Depends on a gap |
| [`ADI.EtaleSite.etale_stable`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L19) | No gap found |
| [`ADI.EtaleSite.compose_continuous`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L97) | No gap found |
| [`ADI.EtaleSite.restrict_zero`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L110) | No gap found |
| [`ADI.EtaleSite.restrict_forms`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L142) | No gap found |
| [`ADI.EtaleSite.restrict_localization`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L229) | No gap found |
| [`ADI.EtaleSite.restrict_change`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L241) | Open here |
| [`ADI.EtaleSite.restriction_witness`](../../Masullo/AppendixA/SmallEtale/RoofRestriction.lean#L287) | Depends on a gap |

<a id="lean-r-a-3-6-11"></a>
### [A.3.6.11](A.md#r-a-3-6-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.PresentationFlag.exists_inclusion`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L290) | Open here |
| [`ADI.PresentationFlag.map_spec`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L299) | Depends on a gap |
| [`ADI.PresentationFlag.map_id`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L305) | Depends on a gap |
| [`ADI.PresentationFlag.map_comp`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L310) | Depends on a gap |
| [`ADI.PresentationFlag.exists_last`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L318) | Open here |
| [`ADI.PresentationFlag.last_quasiIso`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L328) | Open here |
| [`ADI.PresentationFlag.map_quasiIso`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L359) | Depends on a gap |
| [`ADI.PresentationFlag.represents_pullback`](../../Masullo/AppendixA/CoordinateChange/FlagFaceMaps.lean#L388) | Open here |
| [`ADI.PresentationFlag.equations_generate`](../../Masullo/AppendixA/CoordinateChange/PresentationFlags.lean#L486) | No gap found |
| [`ADI.PresentationFlag.equations_regular`](../../Masullo/AppendixA/CoordinateChange/PresentationFlags.lean#L551) | Open here |
| [`ADI.PresentationFlag.exists_face`](../../Masullo/AppendixA/CoordinateChange/PresentationFlags.lean#L568) | No gap found |

<a id="lean-r-a-4-1-3"></a>
### [A.4.1.3](A.md#r-a-4-1-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.liftsInheritedJoint`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L555) | Open here |
| [`ADI.AffineDiagram.regularWithLifts`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L886) | Open here |
| [`ADI.AffineDiagram.idealAt_regular`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L247) | Open here |
| [`ADI.Primewise.graphList_regular`](../../Masullo/AppendixA/Primewise/BaseAndGraphs.lean#L944) | No gap found |
| [`ADI.Primewise.graphList_koszul_mod_h`](../../Masullo/AppendixA/Primewise/BaseAndGraphs.lean#L953) | No gap found |
| [`ADI.Primewise.graphList_koszul_mod_ph`](../../Masullo/AppendixA/Primewise/BaseAndGraphs.lean#L967) | No gap found |
| [`ADI.Primewise.exists_graphLift`](../../Masullo/AppendixA/Primewise/BaseAndGraphs.lean#L1017) | No gap found |

<a id="lean-r-a-4-1-5"></a>
### [A.4.1.5](A.md#r-a-4-1-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Primewise.envelopeAlg_of_span`](../../Masullo/AppendixA/Primewise/Flatness.lean#L177) | No gap found |
| [`ADI.Primewise.envelopeAlg_sup_h`](../../Masullo/AppendixA/Primewise/Flatness.lean#L206) | No gap found |
| [`ADI.Primewise.denoms_le_comap_rename`](../../Masullo/AppendixA/Primewise/Flatness.lean#L213) | No gap found |
| [`ADI.Primewise.locRename_mem`](../../Masullo/AppendixA/Primewise/Flatness.lean#L303) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_algebraMap`](../../Masullo/AppendixA/Primewise/Flatness.lean#L329) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_h`](../../Masullo/AppendixA/Primewise/Flatness.lean#L342) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_delta`](../../Masullo/AppendixA/Primewise/Flatness.lean#L349) | No gap found |
| [`ADI.Primewise.envelopeRectMap_reduce`](../../Masullo/AppendixA/Primewise/Flatness.lean#L372) | No gap found |
| [`ADI.Primewise.envelopeHPrecMap_proj`](../../Masullo/AppendixA/Primewise/Flatness.lean#L378) | No gap found |
| [`ADI.Primewise.envelopeCompleteMap_proj`](../../Masullo/AppendixA/Primewise/Flatness.lean#L384) | No gap found |
| [`ADI.Primewise.envelopeCompleteMap_ap`](../../Masullo/AppendixA/Primewise/Flatness.lean#L399) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_comp`](../../Masullo/AppendixA/Primewise/Flatness.lean#L411) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_witness`](../../Masullo/AppendixA/Primewise/Flatness.lean#L510) | No gap found |

<a id="lean-r-a-4-1-6"></a>
### [A.4.1.6](A.md#r-a-4-1-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Primewise.envelope_flat_of_koszul`](../../Masullo/AppendixA/Primewise/Flatness.lean#L580) | No gap found |
| [`ADI.Primewise.envelope_quotient_rect_of_koszul`](../../Masullo/AppendixA/Primewise/Flatness.lean#L594) | No gap found |
| [`ADI.Primewise.envelope_quotient_h_of_koszul`](../../Masullo/AppendixA/Primewise/Flatness.lean#L608) | No gap found |
| [`ADI.Primewise.envelope_special_of_koszul`](../../Masullo/AppendixA/Primewise/Flatness.lean#L623) | No gap found |
| [`ADI.Primewise.reducedEnvelope_witness`](../../Masullo/AppendixA/Primewise/Flatness.lean#L696) | No gap found |
| [`ADI.Primewise.envelope_flat`](../../Masullo/AppendixA/Primewise/Flatness.lean#L754) | No gap found |
| [`ADI.Primewise.envelope_quotient_rect`](../../Masullo/AppendixA/Primewise/Flatness.lean#L760) | No gap found |
| [`ADI.Primewise.envelope_quotient_h`](../../Masullo/AppendixA/Primewise/Flatness.lean#L769) | No gap found |
| [`ADI.Primewise.envelope_special`](../../Masullo/AppendixA/Primewise/Flatness.lean#L778) | No gap found |
| [`ADI.Primewise.KoszulReduction.divided_generators`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L264) | No gap found |
| [`ADI.Primewise.KoszulReduction.algebraic_fibre`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L602) | No gap found |
| [`ADI.Primewise.KoszulReduction.regular_and_fibre`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L667) | No gap found |
| [`ADI.Primewise.KoszulReduction.flat`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L1063) | No gap found |
| [`ADI.Primewise.KoszulReduction.rect`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L1071) | No gap found |
| [`ADI.Primewise.KoszulReduction.hprec`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L1077) | No gap found |
| [`ADI.Primewise.KoszulReduction.special`](../../Masullo/AppendixA/Primewise/Flatness/Koszul.lean#L1121) | No gap found |

<a id="lean-r-a-4-1-8"></a>
### [A.4.1.8](A.md#r-a-4-1-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Primewise.diagonal_example`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L1015) | No gap found |

<a id="lean-r-a-4-1-9"></a>
### [A.4.1.9](A.md#r-a-4-1-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Primewise.exists_jackson`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L561) | No gap found |
| [`ADI.Primewise.jackson_commute`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L606) | No gap found |
| [`ADI.Primewise.exists_jacksonHPrec`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L658) | No gap found |
| [`ADI.Primewise.jacksonHPrec_spec`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L687) | No gap found |
| [`ADI.Primewise.exists_jacksonComplete`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L693) | No gap found |
| [`ADI.Primewise.jacksonComplete_spec`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L721) | No gap found |
| [`ADI.Primewise.jacksonHPrec_commute`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L727) | No gap found |
| [`ADI.Primewise.jacksonComplete_commute`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L737) | No gap found |
| [`ADI.Primewise.completeToHPrec_jackson`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L759) | No gap found |
| [`ADI.Primewise.specializeBase_units`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L776) | No gap found |
| [`ADI.Primewise.specialize_units`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L790) | No gap found |
| [`ADI.Primewise.jackson_specialize`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L852) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_jackson`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L936) | No gap found |
| [`ADI.Primewise.envelopeAlgMap_jackson_new`](../../Masullo/AppendixA/Primewise/GraphComplex.lean#L949) | No gap found |
| [`ADI.Primewise.completeToHPrec_algebraMap`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L534) | No gap found |
| [`ADI.Primewise.exists_faceComplete`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L561) | No gap found |
| [`ADI.Primewise.faceComplete_spec`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L582) | No gap found |
| [`ADI.Primewise.exists_faceHPrec`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L592) | No gap found |
| [`ADI.Primewise.faceHPrec_spec`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L612) | No gap found |

<a id="lean-r-a-4-1-10"></a>
### [A.4.1.10](A.md#r-a-4-1-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.faceQuasiIso`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L912) | Open here |
| [`ADI.AffineDiagram.lastBlock_mem`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L732) | No gap found |
| [`ADI.AffineDiagram.quasiIso_jHPrec_string`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L750) | Open here |
| [`ADI.AffineDiagram.quasiIso_jComplete_string`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L762) | Open here |
| [`ADI.AffineDiagram.quasiIso_faceHPrecStr_of_last`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L773) | Open here |
| [`ADI.Primewise.overAp_witness`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L287) | No gap found |
| [`ADI.Primewise.exists_coeffComplete`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L915) | No gap found |
| [`ADI.Primewise.coeffComplete_spec`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L940) | No gap found |
| [`ADI.Primewise.exists_kComplete`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L950) | Open here |
| [`ADI.Primewise.kComplete_spec`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L966) | Depends on a gap |
| [`ADI.Primewise.presIdeal_mem`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L993) | No gap found |
| [`ADI.Primewise.quasiIso_jHPrec_presentation`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1003) | Open here |
| [`ADI.Primewise.quasiIso_jComplete_presentation`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1010) | Open here |
| [`ADI.Primewise.quasiIso_jHPrec_graph`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1051) | Open here |
| [`ADI.Primewise.quasiIso_jComplete_graph`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1058) | Open here |
| [`ADI.Primewise.quasiIso_faceComplete_target`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1065) | Open here |
| [`ADI.Primewise.quasiIso_faceHPrec_target`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1072) | Open here |
| [`ADI.Primewise.jComplete_witness`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1083) | Open here |

<a id="lean-r-a-4-1-11"></a>
### [A.4.1.11](A.md#r-a-4-1-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.exists_levelOp`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L37) | Open here |
| [`ADI.AffineDiagram.exists_nabla`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L76) | Open here |
| [`ADI.AffineDiagram.nabla_commute`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L90) | Open here |
| [`ADI.AffineDiagram.exists_aCoeff`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L107) | Open here |
| [`ADI.AffineDiagram.exists_bCoeff`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L122) | Open here |
| [`ADI.AffineDiagram.exists_aComplex`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L137) | Open here |
| [`ADI.AffineDiagram.exists_bComplex`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L157) | Open here |
| [`ADI.AffineDiagram.exists_newton`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L213) | Open here |
| [`ADI.AffineDiagram.exists_newtonTower`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L290) | Open here |
| [`ADI.AffineDiagram.exists_newtonHomotopy`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L309) | Open here |
| [`ADI.AffineDiagram.exists_mQuotOp`](../../Masullo/AppendixA/AffineDiagram/MixedModule.lean#L265) | No gap found |
| [`ADI.AffineDiagram.mQuotOp_mk`](../../Masullo/AppendixA/AffineDiagram/MixedModule.lean#L294) | No gap found |
| [`ADI.AffineDiagram.exists_eQuotOp`](../../Masullo/AppendixA/AffineDiagram/MixedModule.lean#L301) | No gap found |
| [`ADI.AffineDiagram.eQuotOp_mk`](../../Masullo/AppendixA/AffineDiagram/MixedModule.lean#L325) | No gap found |
| [`ADI.Primewise.isIso_overAp_j`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1102) | Open here |
| [`ADI.Primewise.isIso_targetEndpoint`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1127) | Depends on a gap |
| [`ADI.Primewise.completedPullback_eq`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1132) | Open here |
| [`ADI.Primewise.completedPullback_witness`](../../Masullo/AppendixA/Primewise/LastAlgebraComparison.lean#L1147) | Open here |

<a id="lean-r-a-4-2-4"></a>
### [A.4.2.4](A.md#r-a-4-2-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.emptyChart`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L500) | No gap found |
| [`ADI.AffineDiagram.isZero_dComplex_of_not_specialNonempty`](../../Masullo/AppendixA/AffineDiagram/OrdinaryDeRham.lean#L295) | No gap found |
| [`ADI.AffineDiagram.not_specialNonempty_last`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L790) | No gap found |
| [`ADI.AffineDiagram.isZero_hPrecComplex_of_special_eq_zero`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L884) | No gap found |
| [`ADI.AffineDiagram.emptyFibre_witness`](../../Masullo/AppendixA/AffineDiagram/StringGraphs.lean#L922) | No gap found |
| [`ADI.Scholze.primeEntry_zero`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L621) | No gap found |
| [`ADI.Scholze.presFibre_zero`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L2248) | Depends on a gap |

<a id="lean-r-a-4-2-6"></a>
### [A.4.2.6](A.md#r-a-4-2-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.ordPartialLoc_commute`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L282) | No gap found |
| [`ADI.AffineDiagram.exists_jacksonLoc`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L307) | No gap found |
| [`ADI.AffineDiagram.jacksonLoc_spec`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L328) | No gap found |
| [`ADI.AffineDiagram.jacksonLoc_commute`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L334) | No gap found |
| [`ADI.AffineDiagram.jacksonLoc_eq_taylor`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L555) | Open here |
| [`ADI.AffineDiagram.exists_taylorIso`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L664) | Depends on a gap |
| [`ADI.AffineDiagram.taylorChart_rename`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L696) | No gap found |
| [`ADI.AffineDiagram.taylorChart_inv`](../../Masullo/AppendixA/AffineDiagram/TaylorOperators.lean#L517) | No gap found |
| [`ADI.AffineDiagram.taylorChart_commute`](../../Masullo/AppendixA/AffineDiagram/TaylorOperators.lean#L524) | No gap found |

<a id="lean-r-a-4-2-7"></a>
### [A.4.2.7](A.md#r-a-4-2-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.translation_taylor`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L820) | No gap found |
| [`ADI.AffineDiagram.translation_conjugate`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L833) | No gap found |
| [`ADI.AffineDiagram.translationSquare`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L845) | No gap found |
| [`ADI.AffineDiagram.translated`](../../Masullo/AppendixA/AffineDiagram/TaylorComparison.lean#L865) | No gap found |

<a id="lean-r-a-4-2-9"></a>
### [A.4.2.9](A.md#r-a-4-2-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.exists_evalP`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L89) | Open here |
| [`ADI.AffineDiagram.evalP_spec`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L123) | Depends on a gap |
| [`ADI.AffineDiagram.evalP_bounded`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L139) | Open here |
| [`ADI.AffineDiagram.evalP_face`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L148) | Open here |
| [`ADI.AffineDiagram.evalP_witness`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L216) | Depends on a gap |
| [`ADI.AffineDiagram.exists_primeStep`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L324) | No gap found |
| [`ADI.AffineDiagram.primeStep_spec`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L341) | No gap found |
| [`ADI.AffineDiagram.primeStep_face`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L347) | No gap found |
| [`ADI.AffineDiagram.exists_toSmStep`](../../Masullo/AppendixA/AffineDiagram/OrdinaryDeRham.lean#L401) | No gap found |
| [`ADI.AffineDiagram.toSmStep_spec`](../../Masullo/AppendixA/AffineDiagram/OrdinaryDeRham.lean#L428) | No gap found |
| [`ADI.AffineDiagram.exists_dStep`](../../Masullo/AppendixA/AffineDiagram/OrdinaryDeRham.lean#L434) | No gap found |
| [`ADI.AffineDiagram.dStep_spec`](../../Masullo/AppendixA/AffineDiagram/OrdinaryDeRham.lean#L471) | No gap found |
| [`ADI.AffineDiagram.exists_dpStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L298) | No gap found |
| [`ADI.AffineDiagram.pUnitC_dpStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L350) | No gap found |
| [`ADI.AffineDiagram.evalStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L875) | Open here |
| [`ADI.AffineDiagram.rmStep_mk`](../../Masullo/AppendixA/AffineDiagram/TaylorOperators.lean#L79) | No gap found |

<a id="lean-r-a-4-2-11"></a>
### [A.4.2.11](A.md#r-a-4-2-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.fiberMap_face`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L777) | Depends on a gap |
| [`ADI.AffineDiagram.faceFiber_comp`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L863) | Depends on a gap |
| [`ADI.AffineDiagram.faceFiber_id`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L877) | Depends on a gap |
| [`ADI.AffineDiagram.exists_fiberFunctor`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L888) | Depends on a gap |
| [`ADI.AffineDiagram.fiberFunctor_obj`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L931) | Depends on a gap |
| [`ADI.AffineDiagram.isZero_fiberFunctor`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L937) | Depends on a gap |
| [`ADI.AffineDiagram.fiberFunctor_map`](../../Masullo/AppendixA/AffineDiagram/ArithmeticFibre.lean#L943) | Depends on a gap |
| [`ADI.AffineDiagram.exists_extResIso`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L363) | No gap found |
| [`ADI.AffineDiagram.extResIso_hom_f`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L380) | No gap found |
| [`ADI.AffineDiagram.extResIso_hom_naturality`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L404) | No gap found |
| [`ADI.AffineDiagram.exists_piStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L356) | No gap found |
| [`ADI.AffineDiagram.piStep_π`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L374) | No gap found |
| [`ADI.AffineDiagram.exists_ratStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L380) | No gap found |
| [`ADI.AffineDiagram.ratUnitC_ratStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L425) | No gap found |
| [`ADI.AffineDiagram.fiberMap_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L451) | Open here |
| [`ADI.AffineDiagram.extFiberMap_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L459) | Depends on a gap |
| [`ADI.AffineDiagram.faceFiberStep_face`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L745) | Depends on a gap |
| [`ADI.AffineDiagram.exists_fiberStep`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L753) | Depends on a gap |
| [`ADI.AffineDiagram.fiberStep_app`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L793) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectMap_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L808) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectIso_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L833) | Depends on a gap |
| [`ADI.AffineDiagram.fiberStep_witness`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L858) | Open here |

<a id="lean-r-a-4-2-12"></a>
### [A.4.2.12](A.md#r-a-4-2-12)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.exists_taylorEvalQ`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L274) | Open here |
| [`ADI.AffineDiagram.taylorEvalQ_spec`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L296) | Depends on a gap |
| [`ADI.AffineDiagram.isIso_faceFiber_of_last`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L308) | Open here |
| [`ADI.AffineDiagram.lastObjectToSource_comp_fiberMap`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L427) | Open here |
| [`ADI.AffineDiagram.isIso_lastObjectMap`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L447) | Open here |
| [`ADI.AffineDiagram.lastObjectIso_hom`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L461) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectMap_fiberToSource`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L466) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectIso_prime`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L473) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectIso_rational`](../../Masullo/AppendixA/AffineDiagram/LastObjectComparison.lean#L484) | Depends on a gap |
| [`ADI.AffineDiagram.taylorDenom_clears`](../../Masullo/AppendixA/AffineDiagram/TaylorOperators.lean#L752) | No gap found |
| [`ADI.AffineDiagram.taylorDenom_witness`](../../Masullo/AppendixA/AffineDiagram/TaylorOperators.lean#L776) | No gap found |

<a id="lean-r-a-4-2-13"></a>
### [A.4.2.13](A.md#r-a-4-2-13)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.kan`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L123) | Open here |
| [`ADI.AffineDiagram.qmUnit_naturality`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L153) | Depends on a gap |
| [`ADI.AffineDiagram.isIso_Q_unit`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L105) | Depends on a gap |
| [`ADI.AffineDiagram.qm_obj_iso`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L109) | Depends on a gap |
| [`ADI.AffineDiagram.qm_witness`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L128) | Depends on a gap |

<a id="lean-r-a-4-2-14"></a>
### [A.4.2.14](A.md#r-a-4-2-14)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.edgePullback_eq_qm`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L179) | Depends on a gap |
| [`ADI.AffineDiagram.isIso_targetFace`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L237) | Depends on a gap |
| [`ADI.AffineDiagram.edgePullback_comp`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L250) | Depends on a gap |
| [`ADI.AffineDiagram.example_edge_equation`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L270) | No gap found |
| [`ADI.AffineDiagram.edgePullback_witness`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L277) | Depends on a gap |

<a id="lean-r-a-4-2-16"></a>
### [A.4.2.16](A.md#r-a-4-2-16)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.common_refl`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L56) | No gap found |
| [`ADI.AffineDiagram.change`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L211) | Open here |
| [`ADI.AffineDiagram.inherited`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L227) | Open here |
| [`ADI.AffineDiagram.idealStarAt_face`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L436) | No gap found |
| [`ADI.AffineDiagram.quasiIso_factorStar`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L482) | Open here |
| [`ADI.AffineDiagram.arithDiagram_inherited_witness`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L491) | Open here |

<a id="lean-r-a-4-2-17"></a>
### [A.4.2.17](A.md#r-a-4-2-17)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.specialize`](../../Masullo/AppendixA/AffineDiagram/CoherentUnit.lean#L218) | Open here |
| [`ADI.AffineDiagram.invertFact_witness`](../../Masullo/AppendixA/AffineDiagram/KanRecovery.lean#L554) | Open here |

<a id="lean-r-a-4-2-18"></a>
### [A.4.2.18](A.md#r-a-4-2-18)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.shToSm_algebraMap`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L76) | No gap found |
| [`ADI.AffineDiagram.shToSm_step`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L85) | No gap found |
| [`ADI.AffineDiagram.shToSm_witness`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L109) | No gap found |
| [`ADI.AffineDiagram.exists_extTranspose`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L157) | No gap found |
| [`ADI.AffineDiagram.extTranspose_spec`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L182) | No gap found |
| [`ADI.AffineDiagram.towerShift_naturality`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L235) | No gap found |
| [`ADI.AffineDiagram.milnorMap_id`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L258) | No gap found |
| [`ADI.AffineDiagram.milnorMap_comp`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L268) | No gap found |
| [`ADI.AffineDiagram.reductionMap_naturality`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L418) | No gap found |
| [`ADI.AffineDiagram.isIso_reductionMap`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L433) | Open here |
| [`ADI.AffineDiagram.completedDiagram_complete`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L445) | Open here |
| [`ADI.AffineDiagram.completedDiagram_obj_iso`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L452) | Open here |
| [`ADI.AffineDiagram.completedDiagram_witness`](../../Masullo/AppendixA/AffineDiagram/CompletedDiagram.lean#L458) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectToSource_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L800) | Open here |
| [`ADI.AffineDiagram.lastObjectMap_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L808) | Depends on a gap |
| [`ADI.AffineDiagram.lastObjectIso_step`](../../Masullo/AppendixA/AffineDiagram/PrecisionTransitions.lean#L833) | Depends on a gap |
| [`ADI.AffineDiagram.isIso_redMap`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L375) | Open here |

<a id="lean-r-a-4-2-20"></a>
### [A.4.2.20](A.md#r-a-4-2-20)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.exists_taylorEvalLoc`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L578) | Open here |
| [`ADI.AffineDiagram.marked`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L628) | Open here |
| [`ADI.AffineDiagram.markedReduction`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L641) | Open here |
| [`ADI.AffineDiagram.markedJoint`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L655) | Open here |
| [`ADI.AffineDiagram.ordEnvMod_witness`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L684) | No gap found |
| [`ADI.AffineDiagram.exists_markedCoeffComparison`](../../Masullo/AppendixA/AffineDiagram/PullbackSpans.lean#L696) | Open here |

<a id="lean-r-a-4-2-21"></a>
### [A.4.2.21](A.md#r-a-4-2-21)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.isIso_pUnitC_mixedN`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L174) | Open here |
| [`ADI.AffineDiagram.newtonHomotopy_spec`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L340) | Depends on a gap |
| [`ADI.AffineDiagram.mixed`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L403) | Open here |
| [`ADI.AffineDiagram.mixed_witness`](../../Masullo/AppendixA/AffineDiagram/MixedEvaluation.lean#L426) | Open here |

<a id="lean-r-a-4-2-22"></a>
### [A.4.2.22](A.md#r-a-4-2-22)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.recovery_finite`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L109) | Open here |
| [`ADI.AffineDiagram.recovery_finite_charts`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L126) | Depends on a gap |
| [`ADI.AffineDiagram.recovery_witness`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L152) | Depends on a gap |
| [`ADI.AffineDiagram.towerSpan`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L258) | Open here |
| [`ADI.AffineDiagram.independent`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L271) | Open here |
| [`ADI.AffineDiagram.emptyTarget`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L290) | Depends on a gap |
| [`ADI.AffineDiagram.allArrows`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L299) | Depends on a gap |

<a id="lean-r-a-4-2-23"></a>
### [A.4.2.23](A.md#r-a-4-2-23)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.AffineDiagram.kAffObj_pos`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L325) | No gap found |
| [`ADI.AffineDiagram.kAffMap_id`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L342) | Depends on a gap |
| [`ADI.AffineDiagram.kAffMap_comp`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L355) | Depends on a gap |
| [`ADI.AffineDiagram.kAff_map`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L379) | Depends on a gap |
| [`ADI.AffineDiagram.kAff_witness`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L390) | Depends on a gap |
| [`ADI.AffineDiagram.transport`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L408) | Open here |
| [`ADI.AffineDiagram.transportChoices`](../../Masullo/AppendixA/AffineDiagram/IntegralRecovery.lean#L422) | Open here |
| [`ADI.AffineDiagram.nontrivial_of_hom`](../../Masullo/AppendixA/AffineDiagram/Strings.lean#L166) | No gap found |

<a id="lean-r-a-5-1-3"></a>
### [A.5.1.3](A.md#r-a-5-1-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.twoChoices`](../../Masullo/AppendixA/PresentationSites/DerivedAlgebras.lean#L138) | Open here |
| [`ADI.Globalization.twoChoices_witness`](../../Masullo/AppendixA/PresentationSites/DerivedAlgebras.lean#L392) | No gap found |

<a id="lean-r-a-5-1-5"></a>
### [A.5.1.5](A.md#r-a-5-1-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.ordinaryFullyFaithfulExtension`](../../Masullo/AppendixA/PresentationSites/DerivedAlgebras.lean#L532) | Open here |
| [`ADI.Globalization.ordinaryFullyFaithfulExtension_witness`](../../Masullo/AppendixA/PresentationSites/DerivedAlgebras.lean#L558) | Depends on a gap |
| [`ADI.Globalization.simplicialWeights`](../../Masullo/AppendixA/PresentationSites/DerivedAlgebras.lean#L595) | Open here |

<a id="lean-r-a-5-2-3"></a>
### [A.5.2.3](A.md#r-a-5-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.locMap_smul`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L101) | No gap found |
| [`ADI.Globalization.IsAdmissibleOver.dMap_level`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L113) | No gap found |
| [`ADI.Globalization.IsAdmissibleOver.inducedMap_mk`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L145) | No gap found |
| [`ADI.Globalization.IsAdmissibleOver.inducedMap_transition`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L151) | No gap found |
| [`ADI.Globalization.IsAdmissibleOver.inducedMap_smulS`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L158) | No gap found |
| [`ADI.Globalization.disjointOver`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L403) | No gap found |
| [`ADI.Globalization.isAdmissible_of_disjoint`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L434) | No gap found |
| [`ADI.Globalization.isAdmissible_id`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L474) | No gap found |
| [`ADI.Globalization.IsAdmissibleOver.comp`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L478) | No gap found |
| [`ADI.Globalization.IsAdmissible.comp`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L488) | No gap found |
| [`ADI.Globalization.disjointNontrivial`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L637) | No gap found |

<a id="lean-r-a-5-2-5"></a>
### [A.5.2.5](A.md#r-a-5-2-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.precisionIsos_witness`](../../Masullo/AppendixA/PresentationSites/AdmissibleSite.lean#L841) | No gap found |
| [`ADI.Globalization.graphEquivalence_misses`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L265) | No gap found |
| [`ADI.Globalization.graphComparison`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L314) | No gap found |
| [`ADI.Globalization.graphEquivalence_witness`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L608) | No gap found |

<a id="lean-r-a-5-2-7"></a>
### [A.5.2.7](A.md#r-a-5-2-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.rankOne_localized`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L698) | Open here |
| [`ADI.Globalization.locRestrict_units`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L714) | No gap found |
| [`ADI.Globalization.rankOne_descent`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L834) | No gap found |
| [`ADI.Globalization.rankOne_isSheaf`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L848) | Open here |
| [`ADI.Globalization.localizationWitness`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L878) | No gap found |

<a id="lean-r-a-5-3-1"></a>
### [A.5.3.1](A.md#r-a-5-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.constantCoefficient`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L921) | Open here |
| [`ADI.Globalization.constantCoefficient_witness`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L945) | Open here |

<a id="lean-r-a-5-3-2"></a>
### [A.5.3.2](A.md#r-a-5-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.sec5d_n_core`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L1068) | No gap found |
| [`ADI.Globalization.signObstruction`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L1124) | Depends on a gap |
| [`ADI.Globalization.foldObstruction`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L1243) | Depends on a gap |
| [`ADI.Globalization.siteObstruction_witness`](../../Masullo/AppendixA/PresentationSites/ObstructionAndDescent.lean#L1290) | Depends on a gap |

<a id="lean-r-a-5-4-3"></a>
### [A.5.4.3](A.md#r-a-5-4-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.singleLimit`](../../Masullo/AppendixA/PresentationSites/SinglePresentation.lean#L676) | No gap found |
| [`ADI.Globalization.derivedTower`](../../Masullo/AppendixA/PresentationSites/SinglePresentation.lean#L698) | Open here |
| [`ADI.Globalization.pointwiseTower`](../../Masullo/AppendixA/PresentationSites/SinglePresentation.lean#L714) | Open here |

<a id="lean-r-a-5-4-4"></a>
### [A.5.4.4](A.md#r-a-5-4-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.FlagData.selEval_pairVar`](../../Masullo/AppendixA/PresentationSites/SinglePresentation.lean#L772) | No gap found |
| [`ADI.Globalization.tensorEnvelope_witness`](../../Masullo/AppendixA/PresentationSites/SinglePresentation.lean#L814) | Depends on a gap |
| [`ADI.Globalization.localEdges`](../../Masullo/AppendixA/PresentationSites/SinglePresentation.lean#L942) | Open here |
| [`ADI.Globalization.altComplex_computes`](../../Masullo/AppendixA/PresentationSites/WordComplexes.lean#L249) | Open here |

<a id="lean-r-a-5-4-6"></a>
### [A.5.4.6](A.md#r-a-5-4-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.exists_diagPres`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L242) | No gap found |
| [`ADI.Globalization.diagPres_spec`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L278) | No gap found |
| [`ADI.Globalization.diagMap_admissible`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L507) | No gap found |
| [`ADI.Globalization.diagMap_id`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L519) | No gap found |
| [`ADI.Globalization.diagMap_comp`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L530) | No gap found |
| [`ADI.Globalization.factorialStep_naturality`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L549) | No gap found |
| [`ADI.Globalization.finiteCorrect`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L591) | Open here |
| [`ADI.Globalization.precisionWitness`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L759) | No gap found |
| [`ADI.Globalization.finitePoly_excluded`](../../Masullo/AppendixA/PresentationSites/PolynomialDiagonal.lean#L788) | Open here |

<a id="lean-r-a-5-5-2"></a>
### [A.5.5.2](A.md#r-a-5-5-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.subwords`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L97) | Depends on a gap |
| [`ADI.Globalization.FlagData.wordMap_admissible`](../../Masullo/AppendixA/PresentationSites/WordComplexes.lean#L843) | Depends on a gap |
| [`ADI.Globalization.FlagData.wordMap_id`](../../Masullo/AppendixA/PresentationSites/WordComplexes.lean#L861) | No gap found |
| [`ADI.Globalization.FlagData.wordMap_comp`](../../Masullo/AppendixA/PresentationSites/WordComplexes.lean#L879) | No gap found |

<a id="lean-r-a-5-5-4"></a>
### [A.5.5.4](A.md#r-a-5-5-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.twoPositions`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L134) | No gap found |

<a id="lean-r-a-5-5-6"></a>
### [A.5.5.6](A.md#r-a-5-5-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.transportedFlag`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L230) | Depends on a gap |
| [`ADI.Globalization.transportedWitness`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L681) | Depends on a gap |

<a id="lean-r-a-5-5-7"></a>
### [A.5.5.7](A.md#r-a-5-5-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.siteCoeffReduction`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L526) | Open here |
| [`ADI.Globalization.flagCoeffReduction`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L551) | Depends on a gap |

<a id="lean-r-a-5-5-8"></a>
### [A.5.5.8](A.md#r-a-5-5-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.altRestrict_comm`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L576) | No gap found |
| [`ADI.Globalization.overHatU_witness`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L616) | No gap found |
| [`ADI.Globalization.flagCoeffAlexander`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L643) | Open here |
| [`ADI.Globalization.altRestrict_comp`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L661) | No gap found |
| [`ADI.Globalization.flagFamily_witness`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L670) | Depends on a gap |
| [`ADI.Globalization.flagRestrictionWitness`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L691) | Depends on a gap |
| [`ADI.Globalization.altD_comp`](../../Masullo/AppendixA/PresentationSites/WordComplexes.lean#L192) | No gap found |
| [`ADI.Globalization.altMap_comm`](../../Masullo/AppendixA/PresentationSites/WordComplexes.lean#L214) | No gap found |

<a id="lean-r-a-5-5-9"></a>
### [A.5.5.9](A.md#r-a-5-5-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.sec5h_d_core`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L803) | No gap found |
| [`ADI.Globalization.sec5h_d_word`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L840) | Depends on a gap |
| [`ADI.Globalization.notInitial_comma`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L925) | Depends on a gap |
| [`ADI.Globalization.notInitial_sequences`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L952) | No gap found |
| [`ADI.Globalization.notInitial_witness`](../../Masullo/AppendixA/PresentationSites/FlagSite.lean#L982) | No gap found |

<a id="lean-r-a-5-6-1"></a>
### [A.5.6.1](A.md#r-a-5-6-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.etale_specMap`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L80) | No gap found |
| [`ADI.Globalization.basisHyperdescent`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L106) | Open here |
| [`ADI.Globalization.constantCover_joint`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L168) | Depends on a gap |

<a id="lean-r-a-5-6-2"></a>
### [A.5.6.2](A.md#r-a-5-6-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.hIdeal_le_comap_sec5i`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L199) | No gap found |
| [`ADI.Globalization.hIdeal_one_le_comap`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L213) | No gap found |
| [`ADI.Globalization.EtaleChartOver.fibreTo_comm`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L305) | No gap found |
| [`ADI.Globalization.EtaleChartOver.isPullback_fibreTo`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L318) | No gap found |
| [`ADI.Globalization.EtaleChartOver.etale_fibreTo`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L330) | No gap found |
| [`ADI.Globalization.globalEtale`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L420) | Open here |
| [`ADI.Globalization.specialMap_comp`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L460) | No gap found |
| [`ADI.Globalization.globalPullback`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L475) | Open here |
| [`ADI.Globalization.globalEtale_witness`](../../Masullo/AppendixA/GlobalSite/SmallEtaleHyperdescent.lean#L531) | Depends on a gap |
| [`ADI.Globalization.line_joint`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2869) | Open here |

<a id="lean-r-a-5-7-2"></a>
### [A.5.7.2](A.md#r-a-5-7-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.SiteTriple.toSpecial_comm`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L327) | No gap found |
| [`ADI.Globalization.SiteTriple.etale_toSpecial`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L340) | No gap found |
| [`ADI.Globalization.SiteTriple.toSpecial_naturality`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L345) | No gap found |
| [`ADI.Globalization.SiteTriple.etale_projHom`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L363) | No gap found |
| [`ADI.Globalization.SiteTriple.proj_condition`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L369) | No gap found |
| [`ADI.Globalization.SiteTriple.projMap_id_comp`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L385) | No gap found |
| [`ADI.Globalization.siteTopology_mem_iff`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L405) | No gap found |
| [`ADI.Globalization.siteProj_isContinuous`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L423) | No gap found |
| [`ADI.Globalization.siteProj_isCocontinuous`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L531) | No gap found |
| [`ADI.Globalization.siteTopology_hasSheafify`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L549) | No gap found |
| [`ADI.Globalization.siteTopology_isGrothendieckAbelian`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L553) | No gap found |
| [`ADI.Globalization.specialTopology_isGrothendieckAbelian`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L558) | No gap found |
| [`ADI.Globalization.siteProj_hasRan`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L564) | No gap found |
| [`ADI.Globalization.projInverse_obj_val`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L591) | No gap found |
| [`ADI.Globalization.projInverse_preservesFiniteLimits`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L609) | No gap found |
| [`ADI.Globalization.projDirect_additive`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L624) | No gap found |
| [`ADI.Globalization.topoi`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L631) | No gap found |

<a id="lean-r-a-5-7-4"></a>
### [A.5.7.4](A.md#r-a-5-7-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.nilpotentSupport`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L1065) | No gap found |
| [`ADI.Globalization.bIdeal_empty_witness`](../../Masullo/AppendixA/GlobalSite/ProjectionAndThickenings.lean#L1089) | No gap found |

<a id="lean-r-a-5-7-6"></a>
### [A.5.7.6](A.md#r-a-5-7-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.exists_structureSystem`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2511) | No gap found |
| [`ADI.Globalization.structureSystem_unique`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2521) | No gap found |
| [`ADI.Globalization.structureSystem_spec`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2675) | No gap found |
| [`ADI.Globalization.structureSystem_isSheaf`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2683) | No gap found |
| [`ADI.Globalization.structureSystem_self`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2705) | No gap found |
| [`ADI.Globalization.smooth_system`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2861) | No gap found |

<a id="lean-r-a-5-7-8"></a>
### [A.5.7.8](A.md#r-a-5-7-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.diagTower_isSheaf`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2784) | No gap found |
| [`ADI.Globalization.completedCone_isHomotopyLimit`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2820) | Open here |
| [`ADI.Globalization.derivedLimit_projDirect`](../../Masullo/AppendixA/GlobalSite/StructureSheaf.lean#L2834) | Open here |

<a id="lean-r-a-5-7-10"></a>
### [A.5.7.10](A.md#r-a-5-7-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.hatCompose`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L132) | No gap found |
| [`ADI.Globalization.hatForget`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L138) | No gap found |
| [`ADI.Globalization.hatAdditive`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L143) | No gap found |
| [`ADI.Globalization.towerHat`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L413) | No gap found |
| [`ADI.Globalization.inclContinuous`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L477) | No gap found |
| [`ADI.Globalization.ranHat`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L508) | No gap found |
| [`ADI.Globalization.flagPush_add`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L534) | No gap found |
| [`ADI.Globalization.subRes_add`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L543) | No gap found |
| [`ADI.Globalization.flagComparison`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L557) | Open here |
| [`ADI.Globalization.hat_joint`](../../Masullo/AppendixA/GlobalSite/FlagDirectImage.lean#L602) | Depends on a gap |
| [`ADI.Globalization.hasSheafCompose_liftShSU`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L221) | No gap found |
| [`ADI.Globalization.sheafCompose_liftShSU_additive`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L230) | No gap found |
| [`ADI.Globalization.flagDirect_additive`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L440) | No gap found |
| [`ADI.Globalization.FlagChart.restrict_additive`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L467) | Depends on a gap |
| [`ADI.Globalization.exists_jacksonComplex`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L645) | Depends on a gap |
| [`ADI.Globalization.flagSections`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L664) | Open here |
| [`ADI.Globalization.flagSubfamily`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L682) | Open here |
| [`ADI.Globalization.flag_joint`](../../Masullo/AppendixA/GlobalSite/FlagProduct.lean#L693) | Open here |

<a id="lean-r-a-5-7-11"></a>
### [A.5.7.11](A.md#r-a-5-7-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.hSU_smul_comm`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L48) | No gap found |
| [`ADI.Globalization.FlagChart.sliceRestrict_additive`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L162) | Depends on a gap |
| [`ADI.Globalization.FlagChart.sliceRestrict_preservesFiniteLimits`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L170) | Depends on a gap |
| [`ADI.Globalization.FlagChart.sliceRestrict_preservesFiniteColimits`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L222) | Depends on a gap |
| [`ADI.Globalization.FlagChart.fullSiteTest`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L359) | Open here |
| [`ADI.Globalization.sObj_over`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L369) | No gap found |
| [`ADI.Globalization.sObj_counit`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L569) | No gap found |
| [`ADI.Globalization.specComparison`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L627) | Open here |
| [`ADI.Globalization.test_joint`](../../Masullo/AppendixA/GlobalSite/SpecialFibreTest.lean#L648) | Open here |

<a id="lean-r-a-5-8-4"></a>
### [A.5.8.4](A.md#r-a-5-8-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.chartRestrict_isContinuous`](../../Masullo/AppendixA/Globalisation/TowerResolutions.lean#L477) | Depends on a gap |
| [`ADI.Globalization.chartRestrict_additive`](../../Masullo/AppendixA/Globalisation/TowerResolutions.lean#L508) | Depends on a gap |
| [`ADI.Globalization.towerComparison`](../../Masullo/AppendixA/Globalisation/TowerResolutions.lean#L529) | Open here |

<a id="lean-r-a-5-8-6"></a>
### [A.5.8.6](A.md#r-a-5-8-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.simultaneousRoof`](../../Masullo/AppendixA/Globalisation/TowerResolutions.lean#L603) | Open here |

<a id="lean-r-a-5-8-8"></a>
### [A.5.8.8](A.md#r-a-5-8-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.ranJ_exists`](../../Masullo/AppendixA/Globalisation/CosimplicialRings.lean#L662) | No gap found |
| [`ADI.Globalization.ranJ_product`](../../Masullo/AppendixA/Globalisation/CosimplicialRings.lean#L671) | No gap found |
| [`ADI.Globalization.ranJ_normalized`](../../Masullo/AppendixA/Globalisation/CosimplicialRings.lean#L853) | No gap found |
| [`ADI.Globalization.ranJ_counit_quasiIso`](../../Masullo/AppendixA/Globalisation/CosimplicialRings.lean#L895) | No gap found |
| [`ADI.Globalization.ranJ_witness`](../../Masullo/AppendixA/Globalisation/CosimplicialRings.lean#L939) | No gap found |

<a id="lean-r-a-5-8-10"></a>
### [A.5.8.10](A.md#r-a-5-8-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.resolution_isSheaf_iff`](../../Masullo/AppendixA/Globalisation/ResolutionSite.lean#L751) | Depends on a gap |
| [`ADI.Globalization.resTopology_mem_G`](../../Masullo/AppendixA/Globalisation/ResolutionSite.lean#L797) | Depends on a gap |
| [`ADI.Globalization.resTopology_mem_ch`](../../Masullo/AppendixA/Globalisation/ResolutionSite.lean#L810) | Depends on a gap |

<a id="lean-r-a-5-8-13"></a>
### [A.5.8.13](A.md#r-a-5-8-13)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.resProj_isCocontinuous`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L456) | Depends on a gap |
| [`ADI.Globalization.resProj_hasRan`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L509) | Depends on a gap |
| [`ADI.Globalization.resDirect_additive`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L545) | Depends on a gap |
| [`ADI.Globalization.precProj_isContinuous`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L1225) | Depends on a gap |
| [`ADI.Globalization.precProj_isCocontinuous`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L1233) | Depends on a gap |
| [`ADI.Globalization.precProj_hasRan`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L1246) | Depends on a gap |
| [`ADI.Globalization.precDirect_additive`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L1260) | Depends on a gap |
| [`ADI.Globalization.precisionBound_of_structure`](../../Masullo/AppendixA/Globalisation/PrecisionSheaf.lean#L2384) | Depends on a gap |
| [`ADI.Globalization.toTop_comp`](../../Masullo/AppendixA/Globalisation/ResolutionDirectImage.lean#L58) | No gap found |
| [`ADI.Globalization.qindexedGlobal`](../../Masullo/AppendixA/Globalisation/ResolutionDirectImage.lean#L169) | Open here |
| [`ADI.Globalization.qindexedGlobal_prec`](../../Masullo/AppendixA/Globalisation/ResolutionDirectImage.lean#L196) | Open here |
| [`ADI.Globalization.qindexedGlobal_branches`](../../Masullo/AppendixA/Globalisation/ResolutionDirectImage.lean#L260) | Open here |
| [`ADI.Globalization.rhoValue_holds`](../../Masullo/AppendixA/Globalisation/ResolutionDirectImage.lean#L296) | Depends on a gap |

<a id="lean-r-a-5-8-15"></a>
### [A.5.8.15](A.md#r-a-5-8-15)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.basisFibre_w`](../../Masullo/AppendixA/Globalisation/AffineBasisSections.lean#L329) | No gap found |
| [`ADI.Globalization.basisFibreMap_id`](../../Masullo/AppendixA/Globalisation/AffineBasisSections.lean#L360) | No gap found |
| [`ADI.Globalization.basisFibreMap_comp`](../../Masullo/AppendixA/Globalisation/AffineBasisSections.lean#L364) | No gap found |
| [`ADI.Globalization.basis_sections`](../../Masullo/AppendixA/Globalisation/AffineBasisSections.lean#L389) | Open here |

<a id="lean-r-a-5-8-17"></a>
### [A.5.8.17](A.md#r-a-5-8-17)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.augmented_special`](../../Masullo/AppendixA/Globalisation/AffineBasisSections.lean#L442) | Open here |

<a id="lean-r-a-5-8-19"></a>
### [A.5.8.19](A.md#r-a-5-8-19)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.exists_descent`](../../Masullo/AppendixA/Globalisation/EtaleDescent.lean#L234) | Open here |
| [`ADI.Globalization.etaleDescent`](../../Masullo/AppendixA/Globalisation/EtaleDescent.lean#L244) | Open here |

<a id="lean-r-a-5-8-20"></a>
### [A.5.8.20](A.md#r-a-5-8-20)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.twoOpen`](../../Masullo/AppendixA/Globalisation/EtaleDescent.lean#L564) | Depends on a gap |

<a id="lean-r-a-5-8-21"></a>
### [A.5.8.21](A.md#r-a-5-8-21)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.nonaffineOverlap`](../../Masullo/AppendixA/Globalisation/EtaleDescent.lean#L759) | Open here |
| [`ADI.Globalization.nonaffineOverlap_witness`](../../Masullo/AppendixA/Globalisation/EtaleDescent.lean#L780) | Depends on a gap |

<a id="lean-r-a-5-8-22"></a>
### [A.5.8.22](A.md#r-a-5-8-22)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.secMap_naturality`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L53) | No gap found |
| [`ADI.Globalization.framedqGlobalisation`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L83) | Open here |
| [`ADI.Globalization.framedq_unique`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L128) | Open here |
| [`ADI.Globalization.framedq_tot`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L146) | Depends on a gap |
| [`ADI.Globalization.framedq_joint`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L214) | Depends on a gap |

<a id="lean-r-a-5-9-2"></a>
### [A.5.9.2](A.md#r-a-5-9-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.completedBase_gldim`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L477) | No gap found |
| [`ADI.Globalization.completedBase_resolution`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L501) | No gap found |

<a id="lean-r-a-5-9-3"></a>
### [A.5.9.3](A.md#r-a-5-9-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.properqFinite`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L540) | Open here |

<a id="lean-r-a-5-9-4"></a>
### [A.5.9.4](A.md#r-a-5-9-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.properProducts`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L563) | Open here |
| [`ADI.Globalization.projLinePow_geometry`](../../Masullo/AppendixA/Globalisation/FramedTheorem.lean#L572) | Open here |

<a id="lean-r-a-5-10-2"></a>
### [A.5.10.2](A.md#r-a-5-10-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.noSmoothApproximation`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L232) | No gap found |

<a id="lean-r-a-5-10-4"></a>
### [A.5.10.4](A.md#r-a-5-10-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.approx_map_id`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L392) | No gap found |
| [`ADI.Globalization.approx_map_comp`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L398) | No gap found |
| [`ADI.Globalization.smoothFinality`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L582) | No gap found |

<a id="lean-r-a-5-10-5"></a>
### [A.5.10.5](A.md#r-a-5-10-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.approxFibre`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L612) | Open here |

<a id="lean-r-a-5-10-7"></a>
### [A.5.10.7](A.md#r-a-5-10-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Globalization.inherited_diagram`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L705) | Open here |
| [`ADI.Globalization.inheritedCalculation`](../../Masullo/AppendixA/Globalisation/SmoothApproximation.lean#L881) | Open here |

<a id="lean-r-a-6-1-4"></a>
### [A.6.1.4](A.md#r-a-6-1-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.prime_projection_stage`](../../Masullo/AppendixA/Comparisons/PrimeProjection.lean#L530) | Depends on a gap |
| [`ADI.Comparison.prime_projection_zero`](../../Masullo/AppendixA/Comparisons/PrimeProjection.lean#L622) | Depends on a gap |
| [`ADI.Comparison.prime_projection`](../../Masullo/AppendixA/Comparisons/PrimeProjection.lean#L660) | Open here |

<a id="lean-r-a-6-1-5"></a>
### [A.6.1.5](A.md#r-a-6-1-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.crys_graph`](../../Masullo/AppendixA/Comparisons/ChartPresentations.lean#L141) | Open here |

<a id="lean-r-a-6-1-6"></a>
### [A.6.1.6](A.md#r-a-6-1-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.onAffines_map`](../../Masullo/AppendixA/Comparisons/ChartPresentations.lean#L46) | No gap found |
| [`ADI.Comparison.crys_edges`](../../Masullo/AppendixA/Comparisons/ChartPresentations.lean#L154) | Open here |
| [`ADI.Comparison.qSite_chart`](../../Masullo/AppendixA/Comparisons/ChartPresentations.lean#L162) | Open here |

<a id="lean-r-a-6-1-7"></a>
### [A.6.1.7](A.md#r-a-6-1-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.derivedRedMap_id`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L50) | No gap found |
| [`ADI.Comparison.derivedRedMap_comp`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L56) | No gap found |
| [`ADI.Comparison.qcomp_special`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L123) | Open here |
| [`ADI.Comparison.qcomp_away`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L130) | Open here |
| [`ADI.Comparison.qcomp_prime`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L140) | Open here |
| [`ADI.Comparison.qcomp_natural`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L161) | Open here |
| [`ADI.Comparison.qcomp_crys`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L193) | Open here |
| [`ADI.Comparison.transportPull_comp`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L265) | No gap found |
| [`ADI.Comparison.qcomp_site_padic`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L274) | Open here |
| [`ADI.Comparison.qcomp_presentation`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L288) | Depends on a gap |
| [`ADI.Comparison.qcomp_flag`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L332) | Depends on a gap |
| [`ADI.Comparison.flagged_witness`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L590) | Depends on a gap |

<a id="lean-r-a-6-1-8"></a>
### [A.6.1.8](A.md#r-a-6-1-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.line_specializations`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L607) | No gap found |

<a id="lean-r-a-6-1-9"></a>
### [A.6.1.9](A.md#r-a-6-1-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.perfect_pCompletion`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L1569) | No gap found |

<a id="lean-r-a-6-1-10"></a>
### [A.6.1.10](A.md#r-a-6-1-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Comparison.proper_padic`](../../Masullo/AppendixA/Comparisons/GlobalTheorems.lean#L1616) | Depends on a gap |

<a id="lean-r-a-7-1-3"></a>
### [A.7.1.3](A.md#r-a-7-1-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.idealAt_le_comap`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L76) | No gap found |
| [`ADI.Scholze.signedPrimeMap`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L408) | No gap found |
| [`ADI.Scholze.primeMap_spec`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L469) | No gap found |
| [`ADI.Scholze.primeMap_functorial`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L547) | No gap found |
| [`ADI.Scholze.quasiIso_primeMap`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L600) | Open here |
| [`ADI.Scholze.exists_presEvalP`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L677) | Open here |
| [`ADI.Scholze.presEvalP_spec`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L701) | Depends on a gap |
| [`ADI.Scholze.exists_presEvalSm`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L743) | Depends on a gap |
| [`ADI.Scholze.presEvalSm_spec`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L755) | Depends on a gap |
| [`ADI.Scholze.exists_presEvalProd`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L1014) | Depends on a gap |
| [`ADI.Scholze.presEvalProd_spec`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L1065) | Depends on a gap |
| [`ADI.Scholze.exists_presFibreFunctor`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L1810) | Depends on a gap |
| [`ADI.Scholze.presFibreFunctor_spec`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L1859) | Depends on a gap |
| [`ADI.Scholze.quasiIso_presFibreFunctor`](../../Masullo/AppendixA/CanonicalFunctor/ArithmeticFibreMaps.lean#L2165) | Depends on a gap |

<a id="lean-r-a-7-1-4"></a>
### [A.7.1.4](A.md#r-a-7-1-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.concat_strictMono`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L54) | No gap found |
| [`ADI.Scholze.extForm_concat`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L136) | No gap found |
| [`ADI.Scholze.idealAt_le_tensor_left`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L174) | No gap found |
| [`ADI.Scholze.idealAt_le_tensor_right`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L209) | No gap found |
| [`ADI.Scholze.primeExt_leibniz`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L658) | No gap found |
| [`ADI.Scholze.primeExt_unit`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L699) | No gap found |
| [`ADI.Scholze.swap_comm`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L720) | No gap found |
| [`ADI.Scholze.primeExt_swap`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1225) | No gap found |
| [`ADI.Scholze.assoc_comm`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1272) | No gap found |
| [`ADI.Scholze.primeExt_assoc`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1369) | No gap found |
| [`ADI.Scholze.taylorSetInv_mul`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1598) | No gap found |

<a id="lean-r-a-7-1-5"></a>
### [A.7.1.5](A.md#r-a-7-1-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.products_kan`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1686) | Open here |
| [`ADI.Scholze.kanWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2724) | Open here |

<a id="lean-r-a-7-1-6"></a>
### [A.7.1.6](A.md#r-a-7-1-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.constChart_map_X`](../../Masullo/AppendixA/CanonicalFunctor/ConstantPresentations.lean#L162) | No gap found |
| [`ADI.Scholze.scholze_functor`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1746) | Open here |
| [`ADI.Scholze.scholze_functor_witness`](../../Masullo/AppendixA/CanonicalFunctor/ExternalProducts.lean#L1766) | No gap found |

<a id="lean-r-a-7-1-7"></a>
### [A.7.1.7](A.md#r-a-7-1-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.transPoly_scale`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L40) | No gap found |
| [`ADI.Scholze.transPoly_jackson`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L65) | No gap found |
| [`ADI.Scholze.transPoly_monic`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L76) | No gap found |
| [`ADI.Scholze.transPoly_at_one`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L87) | No gap found |
| [`ADI.Scholze.transPoly_not_multiplicative`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L99) | No gap found |
| [`ADI.Scholze.translation_ambiguity`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L120) | No gap found |
| [`ADI.Scholze.transGraph`](../../Masullo/AppendixA/CanonicalFunctor/TranslationBasis.lean#L1099) | No gap found |

<a id="lean-r-a-7-2-2"></a>
### [A.7.2.2](A.md#r-a-7-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_envFrob`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L245) | No gap found |
| [`ADI.Scholze.envFrob_spec`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L278) | No gap found |
| [`ADI.Scholze.graphFrob_cochain`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L696) | No gap found |
| [`ADI.Scholze.graphFrob_semilinear`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L723) | No gap found |
| [`ADI.Scholze.graphFrob_natural`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L732) | No gap found |
| [`ADI.Scholze.graphFrob_ext`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L782) | No gap found |

<a id="lean-r-a-7-2-3"></a>
### [A.7.2.3](A.md#r-a-7-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_envParam`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L914) | Open here |
| [`ADI.Scholze.param_spec`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L930) | Depends on a gap |
| [`ADI.Scholze.envParam_prec`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1141) | Depends on a gap |
| [`ADI.Scholze.paramUnit_identity`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1242) | No gap found |
| [`ADI.Scholze.isUnit_envQAlpha`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1592) | No gap found |
| [`ADI.Scholze.isUnit_qIntOp_q`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1598) | No gap found |
| [`ADI.Scholze.isUnit_paramB`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1653) | No gap found |
| [`ADI.Scholze.graphParam_cochain`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1779) | Open here |
| [`ADI.Scholze.graphParam_bijective`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1855) | Depends on a gap |
| [`ADI.Scholze.param_scalar`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1877) | Depends on a gap |
| [`ADI.Scholze.param_scale`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L1944) | Open here |
| [`ADI.Scholze.exists_completeMap`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L2158) | No gap found |
| [`ADI.Scholze.graphParam_natural`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L2250) | Open here |

<a id="lean-r-a-7-2-4"></a>
### [A.7.2.4](A.md#r-a-7-2-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.graphParam_ext`](../../Masullo/AppendixA/CanonicalFunctor/GraphOperations.lean#L2269) | Open here |
| [`ADI.Scholze.scholze_operations`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L238) | Open here |
| [`ADI.Scholze.qInt_param_identity`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L313) | No gap found |
| [`ADI.Scholze.operationsWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2552) | Depends on a gap |

<a id="lean-r-a-7-2-6"></a>
### [A.7.2.6](A.md#r-a-7-2-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.tate_generator`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L1285) | Open here |
| [`ADI.Scholze.tate_operations`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L1308) | Depends on a gap |
| [`ADI.Scholze.tate_unique`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L2028) | Depends on a gap |
| [`ADI.Scholze.tate_unique_series`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L2059) | No gap found |
| [`ADI.Scholze.tate_unique_series_witness`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L2118) | No gap found |

<a id="lean-r-a-7-2-7"></a>
### [A.7.2.7](A.md#r-a-7-2-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.tate_taylor_series`](../../Masullo/AppendixA/CanonicalFunctor/TateGenerator.lean#L2131) | No gap found |

<a id="lean-r-a-7-3-3"></a>
### [A.7.3.3](A.md#r-a-7-3-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.RelPres.idealAt_le_comap`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L190) | No gap found |
| [`ADI.Scholze.exists_relFace`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L568) | No gap found |
| [`ADI.Scholze.relFace_spec`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L605) | No gap found |
| [`ADI.Scholze.quasiIso_relFace`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L629) | Open here |
| [`ADI.Scholze.exists_relSection`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L638) | Open here |
| [`ADI.Scholze.tubeFlat`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L662) | Open here |

<a id="lean-r-a-7-3-5"></a>
### [A.7.3.5](A.md#r-a-7-3-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.relEval_spec`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L755) | Depends on a gap |
| [`ADI.Scholze.relEval_face`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L1506) | Depends on a gap |
| [`ADI.Scholze.relEval_quasiIso`](../../Masullo/AppendixA/Relative/GraphComplex.lean#L1716) | Open here |

<a id="lean-r-a-7-3-6"></a>
### [A.7.3.6](A.md#r-a-7-3-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.relTowerWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2542) | No gap found |
| [`ADI.Scholze.Construction.IntegralOrbit.compatible_of_realization`](../../Masullo/AppendixA/Relative/Construction/CompatiblePrecision.lean#L52) | No gap found |
| [`ADI.Scholze.Construction.compatiblePrec`](../../Masullo/AppendixA/Relative/Construction/Complete.lean#L19) | No gap found |
| [`ADI.Scholze.Construction.isRelConstruction`](../../Masullo/AppendixA/Relative/Construction/Complete.lean#L25) | No gap found |
| [`ADI.Scholze.Construction.relative_projectivity`](../../Masullo/AppendixA/Relative/Construction/Complete.lean#L30) | No gap found |
| [`ADI.Scholze.Construction.deRhamIso_products`](../../Masullo/AppendixA/Relative/Construction/DeRhamAlgebra.lean#L16) | No gap found |
| [`ADI.Scholze.Construction.deRhamAlgebra`](../../Masullo/AppendixA/Relative/Construction/DeRhamAlgebra.lean#L24) | No gap found |
| [`ADI.Scholze.Construction.IntegralOrbit.integral_quasi`](../../Masullo/AppendixA/Relative/Construction/IntegralQuasi.lean#L58) | No gap found |
| [`ADI.Scholze.scholze_relative_construction`](../../Masullo/AppendixA/Relative/Projectivity.lean#L39) | No gap found |
| [`ADI.Scholze.factPrec_nontrivial`](../../Masullo/AppendixA/Relative/Projectivity.lean#L45) | No gap found |

<a id="lean-r-a-7-3-7"></a>
### [A.7.3.7](A.md#r-a-7-3-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.relTowerWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2542) | No gap found |
| [`ADI.Scholze.Construction.relative_projectivity`](../../Masullo/AppendixA/Relative/Construction/Complete.lean#L30) | No gap found |
| [`ADI.Scholze.Construction.computesPrec`](../../Masullo/AppendixA/Relative/Construction/Precision.lean#L31) | No gap found |
| [`ADI.Scholze.Construction.layerSequences`](../../Masullo/AppendixA/Relative/Construction/Precision.lean#L51) | No gap found |
| [`ADI.Scholze.scholze_relative_projectivity`](../../Masullo/AppendixA/Relative/Projectivity.lean#L69) | No gap found |

<a id="lean-r-a-7-3-8"></a>
### [A.7.3.8](A.md#r-a-7-3-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.relTowerWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2542) | No gap found |
| [`ADI.Scholze.scholze_relative_projectivity`](../../Masullo/AppendixA/Relative/Projectivity.lean#L69) | No gap found |

<a id="lean-r-a-7-3-10"></a>
### [A.7.3.10](A.md#r-a-7-3-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.graph_derivative_monomial`](../../Masullo/AppendixA/Relative/GaussManin.lean#L96) | No gap found |
| [`ADI.Scholze.exists_graphDerivative`](../../Masullo/AppendixA/Relative/GaussManin.lean#L1625) | No gap found |

<a id="lean-r-a-7-3-11"></a>
### [A.7.3.11](A.md#r-a-7-3-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.finiteTaylor_two`](../../Masullo/AppendixA/Relative/GaussManin.lean#L65) | No gap found |
| [`ADI.Scholze.exists_relBaseOp`](../../Masullo/AppendixA/Relative/GaussManin.lean#L1707) | No gap found |
| [`ADI.Scholze.relBaseOp_spec`](../../Masullo/AppendixA/Relative/GaussManin.lean#L1728) | No gap found |
| [`ADI.Scholze.relBaseOp_natural`](../../Masullo/AppendixA/Relative/GaussManin.lean#L1735) | No gap found |

<a id="lean-r-a-7-3-12"></a>
### [A.7.3.12](A.md#r-a-7-3-12)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.scholze_gauss_manin`](../../Masullo/AppendixA/Relative/GaussManin.lean#L2183) | No gap found |
| [`ADI.Scholze.scholze_gauss_manin_witness`](../../Masullo/AppendixA/Relative/GaussManin.lean#L2215) | No gap found |
| [`ADI.Scholze.baseDerivative_polynomial`](../../Masullo/AppendixA/Relative/GaussManin.lean#L2261) | No gap found |
| [`ADI.Scholze.scholze_gauss_manin_comparison`](../../Masullo/AppendixA/Relative/GaussManinComparison.lean#L21) | No gap found |

<a id="lean-r-a-7-4-2"></a>
### [A.7.4.2](A.md#r-a-7-4-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.tensorWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2733) | No gap found |
| [`ADI.Scholze.torus_scaling`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L152) | No gap found |
| [`ADI.Scholze.dilation_bijective`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L265) | No gap found |
| [`ADI.Scholze.dilationAut_apply`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L276) | No gap found |

<a id="lean-r-a-7-4-3"></a>
### [A.7.4.3](A.md#r-a-7-4-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_twTensorD`](../../Masullo/AppendixA/Connections/FlatStructure.lean#L98) | No gap found |
| [`ADI.Scholze.twTensorD_tmul`](../../Masullo/AppendixA/Connections/FlatStructure.lean#L241) | No gap found |
| [`ADI.Scholze.twTensorD_leibniz`](../../Masullo/AppendixA/Connections/FlatStructure.lean#L248) | No gap found |
| [`ADI.Scholze.twTensorD_comm`](../../Masullo/AppendixA/Connections/FlatStructure.lean#L293) | No gap found |
| [`ADI.Scholze.twObj_tensor_finite_projective`](../../Masullo/AppendixA/Connections/FlatStructure.lean#L327) | No gap found |
| [`ADI.Scholze.tensorWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2733) | No gap found |
| [`ADI.Scholze.exists_monomialConn`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L693) | No gap found |
| [`ADI.Scholze.monomialConn_spec`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L773) | No gap found |
| [`ADI.Scholze.monomialConn_horizontal`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L780) | No gap found |
| [`ADI.Scholze.monomial_exists`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L799) | No gap found |
| [`ADI.Scholze.monomial_mul`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1018) | No gap found |
| [`ADI.Scholze.toric_connections`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1589) | No gap found |
| [`ADI.Scholze.laurentInv_etale`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1665) | No gap found |
| [`ADI.Scholze.toric_connections_witness`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1726) | No gap found |

<a id="lean-r-a-7-4-4"></a>
### [A.7.4.4](A.md#r-a-7-4-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.signedWitness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2363) | No gap found |
| [`ADI.Scholze.exists_signedConn`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1840) | No gap found |
| [`ADI.Scholze.signedConn_spec`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1863) | No gap found |
| [`ADI.Scholze.signed_horizontal`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1869) | No gap found |
| [`ADI.Scholze.signed_coordinate`](../../Masullo/AppendixA/Connections/ToricCoordinateChange.lean#L1880) | No gap found |

<a id="lean-r-a-7-4-5"></a>
### [A.7.4.5](A.md#r-a-7-4-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_logq`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L262) | No gap found |
| [`ADI.Scholze.logq_spec`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L358) | No gap found |
| [`ADI.Scholze.exists_ratDeriv`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L525) | No gap found |
| [`ADI.Scholze.ratDeriv_spec`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L693) | No gap found |
| [`ADI.Scholze.exists_logConn`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L969) | No gap found |
| [`ADI.Scholze.logConn_spec`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L1116) | No gap found |
| [`ADI.Scholze.log_connection`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L1938) | No gap found |
| [`ADI.Scholze.logNabla_laws`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2072) | No gap found |

<a id="lean-r-a-7-4-6"></a>
### [A.7.4.6](A.md#r-a-7-4-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.logNabla_laws`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2072) | No gap found |
| [`ADI.Scholze.logNabla_horizontal`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2134) | No gap found |
| [`ADI.Scholze.rational_connections`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2190) | Open here |

<a id="lean-r-a-7-4-8"></a>
### [A.7.4.8](A.md#r-a-7-4-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.translate_etale`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2220) | No gap found |
| [`ADI.Scholze.rankOne_leibniz`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2248) | No gap found |
| [`ADI.Scholze.translate_witness`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2266) | No gap found |
| [`ADI.Scholze.rankOne_integral`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2280) | No gap found |
| [`ADI.Scholze.rankOne_translated`](../../Masullo/AppendixA/Connections/RationalLogarithm.lean#L2327) | Open here |

<a id="lean-r-a-7-5-2"></a>
### [A.7.5.2](A.md#r-a-7-5-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_bettiDToRatMod`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L235) | No gap found |
| [`ADI.Scholze.bettiDToRatMod_spec`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L320) | No gap found |
| [`ADI.Scholze.bettiDToRatMod_tower`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L417) | No gap found |
| [`ADI.Scholze.betti_perfect`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L432) | Open here |

<a id="lean-r-a-7-5-3"></a>
### [A.7.5.3](A.md#r-a-7-5-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.scholze_betti_criterion`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L461) | Open here |

<a id="lean-r-a-7-5-4"></a>
### [A.7.5.4](A.md#r-a-7-5-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.projLineBPow_geometry`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L658) | Depends on a gap |
| [`ADI.Scholze.betti_lines`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L677) | Open here |

<a id="lean-r-a-7-5-6"></a>
### [A.7.5.6](A.md#r-a-7-5-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.elliptic_geometry`](../../Masullo/AppendixA/SingularComparison/EllipticCurve.lean#L2166) | Depends on a gap |
| [`ADI.Scholze.elliptic_coboundary`](../../Masullo/AppendixA/SingularComparison/EllipticCurve.lean#L2658) | No gap found |
| [`ADI.Scholze.elliptic_betti`](../../Masullo/AppendixA/SingularComparison/EllipticCurve.lean#L2703) | Open here |

<a id="lean-r-a-7-5-7"></a>
### [A.7.5.7](A.md#r-a-7-5-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_bettiDToDp`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L61) | Open here |
| [`ADI.Scholze.bettiDToDp_spec`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L74) | Depends on a gap |
| [`ADI.Scholze.linear_frobenius`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L222) | Open here |

<a id="lean-r-a-7-5-8"></a>
### [A.7.5.8](A.md#r-a-7-5-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.local_support`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L260) | Open here |

<a id="lean-r-a-7-5-9"></a>
### [A.7.5.9](A.md#r-a-7-5-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_bettiLToDpH`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L81) | Open here |
| [`ADI.Scholze.bettiLToDpH_spec`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L92) | Depends on a gap |
| [`ADI.Scholze.bettiL_pid`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L568) | No gap found |
| [`ADI.Scholze.bettiL_jointly_faithfully_flat`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L593) | Depends on a gap |

<a id="lean-r-a-7-5-10"></a>
### [A.7.5.10](A.md#r-a-7-5-10)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.laurent_smulCommClass`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L709) | No gap found |
| [`ADI.Scholze.scholze_integral_support`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L717) | Open here |
| [`ADI.Scholze.baseChangeToRat_smooth`](../../Masullo/AppendixA/SingularComparison/FreeDeRhamCriterion.lean#L361) | No gap found |

<a id="lean-r-a-7-5-11"></a>
### [A.7.5.11](A.md#r-a-7-5-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_psParamSubst`](../../Masullo/AppendixA/SingularComparison/ScalarDescent.lean#L53) | Open here |
| [`ADI.Scholze.exists_psQInt`](../../Masullo/AppendixA/SingularComparison/ScalarDescent.lean#L68) | Open here |
| [`ADI.Scholze.torsion_example`](../../Masullo/AppendixA/SingularComparison/ScalarDescent.lean#L82) | Open here |

<a id="lean-r-a-7-5-12"></a>
### [A.7.5.12](A.md#r-a-7-5-12)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.exists_periodMapDp`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L98) | Open here |
| [`ADI.Scholze.periodMapDp_spec`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L121) | Depends on a gap |
| [`ADI.Scholze.exists_periodMapDpH`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L133) | Open here |
| [`ADI.Scholze.periodMapDpH_spec`](../../Masullo/AppendixA/SingularComparison/ElementaryDivisors.lean#L155) | Depends on a gap |
| [`ADI.Scholze.periodMapDp_faithfullyFlat`](../../Masullo/AppendixA/SingularComparison/ScalarDescent.lean#L136) | Open here |
| [`ADI.Scholze.betti_scalar_descent`](../../Masullo/AppendixA/SingularComparison/ScalarDescent.lean#L175) | Open here |

<a id="lean-r-a-7-6-2"></a>
### [A.7.6.2](A.md#r-a-7-6-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.period_scalars`](../../Masullo/AppendixA/PeriodComparison/CoefficientMaps.lean#L195) | Open here |
| [`ADI.Scholze.period_topologies_agree`](../../Masullo/AppendixA/PeriodComparison/CoefficientMaps.lean#L214) | No gap found |
| [`ADI.Scholze.periodMapDp_ideal_le`](../../Masullo/AppendixA/PeriodComparison/CoefficientMaps.lean#L256) | Open here |
| [`ADI.Scholze.period_finite_flat`](../../Masullo/AppendixA/PeriodComparison/CoefficientMaps.lean#L271) | Open here |
| [`ADI.Scholze.periodComplete_iff_ideals`](../../Masullo/AppendixA/PeriodComparison/CoefficientMaps.lean#L443) | No gap found |
| [`ADI.Scholze.period_baseModRing_equiv`](../../Masullo/AppendixA/PeriodComparison/TestPrisms.lean#L846) | Open here |

<a id="lean-r-a-7-6-3"></a>
### [A.7.6.3](A.md#r-a-7-6-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.period_graphs_eq`](../../Masullo/AppendixA/PeriodComparison/GraphComparison.lean#L802) | Depends on a gap |
| [`ADI.Scholze.period_graphs`](../../Masullo/AppendixA/PeriodComparison/GraphComparison.lean#L848) | Open here |

<a id="lean-r-a-7-6-4"></a>
### [A.7.6.4](A.md#r-a-7-6-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.period_polynomial_chart`](../../Masullo/AppendixA/PeriodComparison/GraphComparison.lean#L897) | Open here |

<a id="lean-r-a-7-6-6"></a>
### [A.7.6.6](A.md#r-a-7-6-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.bounded_prism_ideal_and_limit_Dp`](../../Masullo/AppendixA/PeriodComparison/TestPrisms.lean#L1190) | No gap found |
| [`ADI.Scholze.bounded_prism_ideal_and_limit_Ainf`](../../Masullo/AppendixA/PeriodComparison/TestPrisms.lean#L1206) | Depends on a gap |

<a id="lean-r-a-7-6-7"></a>
### [A.7.6.7](A.md#r-a-7-6-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.prism_lifts_Dp`](../../Masullo/AppendixA/PeriodComparison/PrismNerve.lean#L329) | Depends on a gap |
| [`ADI.Scholze.prism_lifts_Ainf`](../../Masullo/AppendixA/PeriodComparison/PrismNerve.lean#L366) | Depends on a gap |

<a id="lean-r-a-7-6-8"></a>
### [A.7.6.8](A.md#r-a-7-6-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.prism_amitsur_exact_Dp`](../../Masullo/AppendixA/PeriodComparison/LiftSheafAcyclicity.lean#L186) | Open here |
| [`ADI.Scholze.prism_amitsur_exact_Ainf`](../../Masullo/AppendixA/PeriodComparison/LiftSheafAcyclicity.lean#L208) | Open here |
| [`ADI.Scholze.relativeMark_extend_unique`](../../Masullo/AppendixA/PeriodComparison/LiftSheafAcyclicity.lean#L244) | Open here |
| [`ADI.Scholze.prism_cech_computes_Dp`](../../Masullo/AppendixA/PeriodComparison/LiftSheafAcyclicity.lean#L282) | Open here |
| [`ADI.Scholze.prism_cech_computes_Ainf`](../../Masullo/AppendixA/PeriodComparison/LiftSheafAcyclicity.lean#L300) | Open here |
| [`ADI.Scholze.prism_cech_deltaSite`](../../Masullo/AppendixA/PeriodComparison/LiftSheafAcyclicity.lean#L323) | Open here |

<a id="lean-r-a-7-6-13"></a>
### [A.7.6.13](A.md#r-a-7-6-13)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.leta_single_zero`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L171) | No gap found |
| [`ADI.Scholze.periodRings_local`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L330) | No gap found |
| [`ADI.Scholze.betti_isUnit_period`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L339) | No gap found |
| [`ADI.Scholze.finiteEtale_period`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L2298) | No gap found |
| [`ADI.Scholze.finiteEtale_period_swap`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L2490) | No gap found |
| [`ADI.Scholze.periodPart2Witness`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L2666) | Depends on a gap |

<a id="lean-r-a-7-6-15"></a>
### [A.7.6.15](A.md#r-a-7-6-15)

| Lean declaration | Dependency scan |
|---|---|
| [`ADI.Scholze.proper_betti`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L2591) | Open here |
| [`ADI.Scholze.periodPart2Witness`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L2666) | Depends on a gap |
| [`ADI.Scholze.properBettiWitness`](../../Masullo/AppendixA/PeriodComparison/ProperBettiTheorem.lean#L2722) | Depends on a gap |
