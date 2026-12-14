# Priority results

[All chapters](README.md) · [Exact comparator statements](../../Statements.lean)

**These are counts of Lean declarations. They do not establish that a printed result is proved.** For example, ADII 9.2.1 has results about coefficients while the AΩ comparison remains open. [Read the scope of the proofs](COVERAGE.md).

Follow an earlier number for the Lean names and a complete manuscript number for the chapter. The three counts refer to individual theorem citations in source revision `9e29d9aab6fd`. The declaration index groups theorems by the paper, kind and number in their citation. It includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

**Open** counts direct gaps, including any literature assumptions. **Dependent** counts declarations with a gap elsewhere in their proof. **Clear** counts declarations with no gap found. [Compare the 28 statements with the final manuscript](../Concordance/scope.md) before using these counts.

## ADII

| Earlier result | Complete | Open | Dependent | Clear |
|---|---|---:|---:|---:|
| [ADII 7.1.3](ADII.md#r-adii-7-1-3) | [I.3.2.4.1](I.3.md#r-i-3-2-4-1) | 0 | 0 | 10 |
| [ADII 7.2.1](ADII.md#r-adii-7-2-1) | [I.1.6.4.3](I.1.md#r-i-1-6-4-3) | 0 | 0 | 34 |
| [ADII 7.2.2](ADII.md#r-adii-7-2-2) | [I.1.7.2.1](I.1.md#r-i-1-7-2-1) | 0 | 0 | 114 |
| [ADII 7.3.1](ADII.md#r-adii-7-3-1) | [I.3.2.1.4](I.3.md#r-i-3-2-1-4) | 0 | 0 | 218 |
| [ADII 9.1.1](ADII.md#r-adii-9-1-1) | [I.3.5.1.1](I.3.md#r-i-3-5-1-1) | 0 | 4 | 4 |
| [ADII 9.1.2](ADII.md#r-adii-9-1-2) | [I.3.5.2.2](I.3.md#r-i-3-5-2-2) | 4 | 2 | 31 |
| [ADII 9.2.1](ADII.md#r-adii-9-2-1) | [I.3.5.3.1](I.3.md#r-i-3-5-3-1) | 0 | 0 | 8 |
| [ADII 9.3.1](ADII.md#r-adii-9-3-1) | [I.3.5.5.1](I.3.md#r-i-3-5-5-1) | 5 | 0 | 15 |
| [ADII 9.3.2](ADII.md#r-adii-9-3-2) | [I.3.5.5.2](I.3.md#r-i-3-5-5-2) | 2 | 0 | 2 |
| [ADII 9.4.1](ADII.md#r-adii-9-4-1) | [I.3.5.6.1](I.3.md#r-i-3-5-6-1) | 4 | 2 | 23 |
| [ADII 10.1.1](ADII.md#r-adii-10-1-1) | [I.3.2.1.3](I.3.md#r-i-3-2-1-3) | 0 | 0 | 9 |
| [ADII 10.3.1](ADII.md#r-adii-10-3-1) | — | 0 | 0 | 8 |
| [ADII 10.5.1](ADII.md#r-adii-10-5-1) | [I.3.1.3.1](I.3.md#r-i-3-1-3-1) | 2 | 4 | 6 |

### Scope of the ADII comparisons

- **7.1.3** · The affine zigzag, independence of presentation and composition of pullbacks are checked. Compare the Taylor completion in the final statement.
- **7.2.1** · Lean constructs the strict totalization and compares its underlying complex with normalized cochains over Ŝ. The final statement starts with Habiro coefficients.
- **7.2.2** · Lean proves natural reduction to de Rham cochains over Ŝ. Compare the change of coefficients from the Habiro ring on all maps of the hypercover.
- **7.3.1** · Lean proves affine descent, globalization, pullbacks and specialization in the completed model. The final theorem also includes ADII 8.2.1. Check the derived limit and change of site.
- **9.1.1** · Route through §7 for the framed complex and special fibre. Also identify the inverse limit of Habiro reductions and the completed structure sheaf on the final site.
- **9.1.2** · Check semilinearity, naturality, the derived p-completion for Frobenius and the unit condition on the integer b for change of parameter.
- **9.2.1** · Include the map from the Habiro complex. Both coefficient maps send q to the Teichmüller element and both completions use the indicated two-generator ideal.
- **9.3.1** · Separate the affine comparison from proper smooth projectivity. Retain the finite projectivity assumption in all degrees. Compare the relative Habiro input.
- **9.3.2** · The item is a corollary. Read the hypothesis at line 8508 and require the additional identification with the ordinary Gauss–Manin connection after reduction.
- **9.4.1** · Check the symmetric monoidal equivalence, three-frame composition, four-frame coherence and integrality at 2. The logarithm lemma moved to line 6956.
- **10.1.1** · Compare the definition at line 6306. The final statement identifies the completed site sections, Taylor complex and normalized diagonal.
- **10.3.1** · No active replacement identified for the U-filtration statement. Keep the original proof task identifiable under v1. The related sixth-root remark at line 5808 concerns a different claim.
- **10.5.1** · Separate prime-power orders for the original algebra from all orders for the enlargements. Check Bockstein normalization, the décalage parameter and descent.

## ADIV

| Earlier result | Complete | Open | Dependent | Clear |
|---|---|---:|---:|---:|
| [ADIV 3.1.2](ADIV.md#r-adiv-3-1-2) | [II.1.3.3.1](II.1.md#r-ii-1-3-3-1) | 0 | 0 | 9 |
| [ADIV 3.2.1](ADIV.md#r-adiv-3-2-1) | [II.1.4.3.1](II.1.md#r-ii-1-4-3-1) | 0 | 0 | 2 |
| [ADIV 3.2.2](ADIV.md#r-adiv-3-2-2) | [II.1.4.3.2](II.1.md#r-ii-1-4-3-2) | 0 | 0 | 6 |
| [ADIV 3.2.3](ADIV.md#r-adiv-3-2-3) | [II.1.5.3.2](II.1.md#r-ii-1-5-3-2) | 0 | 0 | 14 |
| [ADIV 3.2.4](ADIV.md#r-adiv-3-2-4) | [II.3.3.3.2](II.3.md#r-ii-3-3-3-2) | 0 | 0 | 21 |
| [ADIV 3.2.5](ADIV.md#r-adiv-3-2-5) | [II.3.3.3.4](II.3.md#r-ii-3-3-3-4) | 0 | 0 | 11 |
| [ADIV 4.1.2](ADIV.md#r-adiv-4-1-2) | [II.2.2.1.1](II.2.md#r-ii-2-2-1-1) · [II.2.2.2.2](II.2.md#r-ii-2-2-2-2) | 0 | 0 | 7 |
| [ADIV 4.1.4](ADIV.md#r-adiv-4-1-4) | [II.3.4.1.3](II.3.md#r-ii-3-4-1-3) | 0 | 0 | 32 |
| [ADIV 4.1.5](ADIV.md#r-adiv-4-1-5) | [II.3.4.1.4](II.3.md#r-ii-3-4-1-4) | 1 | 0 | 0 |
| [ADIV 4.1.6](ADIV.md#r-adiv-4-1-6) | [II.3.4.2.1](II.3.md#r-ii-3-4-2-1) | 0 | 0 | 16 |
| [ADIV 4.2.2](ADIV.md#r-adiv-4-2-2) | [II.3.5.1.2](II.3.md#r-ii-3-5-1-2) | 1 | 1 | 4 |
| [ADIV 5.1.2](ADIV.md#r-adiv-5-1-2) | [II.3.7.1.2](II.3.md#r-ii-3-7-1-2) | 0 | 0 | 39 |
| [ADIV 5.3.1](ADIV.md#r-adiv-5-3-1) | [II.3.8.2.1](II.3.md#r-ii-3-8-2-1) | 1 | 0 | 11 |
| [ADIV 5.4.1](ADIV.md#r-adiv-5-4-1) | [II.3.8.3.1](II.3.md#r-ii-3-8-3-1) · [II.3.8.3.2](II.3.md#r-ii-3-8-3-2) | 2 | 0 | 11 |
| [ADIV 5.5.1](ADIV.md#r-adiv-5-5-1) | [II.3.8.4.1](II.3.md#r-ii-3-8-4-1) | 3 | 0 | 0 |

### Scope of the ADIV comparisons

- **3.1.2** · Distinguish the fractions before completion from their completed versions. Check the change from M to G for the factorial bound and comparison at each order.
- **3.2.1** · Reuse the integral estimate only after checking the input algebra and divisibility condition.
- **3.2.2** · Check uniformity in the presentation, both fractions and the refinement for the lower bound.
- **3.2.3** · Separate factorial completion from coefficient completion. Compare injectivity and reduction and the coefficient diagram at line 14779.
- **3.2.4** · Prove the completed étale and Zariski comparisons and affine independence. Check the scalar ring for derived reduction.
- **3.2.5** · Perfectness and finite generation are over the completed base. Check the identification of the global complex before reusing the finiteness argument.
- **4.1.2** · Check the stratification first, then recover the connection by taking the difference of pullbacks. Compare the site and precisions.
- **4.1.4** · Check the completed coefficient system at line 15022 and distinguish the earlier result on successive factorial quotients.
- **4.1.5** · Track the connection in the differential and the change of sites and coefficients.
- **4.1.6** · Require finite local freeness, integrability, divided power quasi-nilpotence and compatible lifts over all charts and precisions with the specified fibre.
- **4.2.2** · Identify the restriction from the larger diagram with the completed étale construction and compare the actual pullbacks.
- **5.1.2** · Keep affine evaluation, existence of resolutions and global multiplicative descent separate. Check the completed factorial comparison II.3.7.1.4 separately.
- **5.3.1** · Track Frobenius, its scalar twist on affine charts and derived p-completion through descent.
- **5.4.1** · The sheaf comparison is the theorem. The spectral sequence and twist are now a distinct proposition with an explicit twisted abutment.
- **5.5.1** · Check the site and the Frobenius fixed points after inversion for every precision. Retain the affine consequence.
