# III.1 · Global Lubin–Tate formal modules

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-iii-1)

## Global Lubin–Tate formal modules

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-iii-1-2-1-1"></a>III.1.2.1.1 | 234 | Definition · The ground fields and Frobenius | — |
| <a id="r-iii-1-2-1-2"></a>III.1.2.1.2 | 234 | Definition · The prime generators for the construction | — |
| <a id="r-iii-1-2-1-3"></a>III.1.2.1.3 | 234 | Definition · The norm parameter | — |
| <a id="r-iii-1-2-1-4"></a>III.1.2.1.4 | 234 | Example · A generator over the Hilbert class field | — |
| <a id="r-iii-1-2-2-1"></a>III.1.2.2.1 | 235 | Definition · The principalizer of an ideal | — |
| <a id="r-iii-1-2-2-2"></a>III.1.2.2.2 | 235 | Lemma · Multiplication of principalizers · [Lean](#lean-r-iii-1-2-2-2) | [ADIII 1.5](ADIII.md#r-adiii-1-5) |
| <a id="r-iii-1-2-2-3"></a>III.1.2.2.3 | 235 | Definition · The ideal sum and conjugation of coefficients | — |
| <a id="r-iii-1-2-2-4"></a>III.1.2.2.4 | 235 | Definition · Global Lubin–Tate formal modules | — |
| <a id="r-iii-1-2-2-5"></a>III.1.2.2.5 | 236 | Example · The logarithm over the rational integers · [Lean](#lean-r-iii-1-2-2-5) | — |
| <a id="r-iii-1-2-3-1"></a>III.1.2.3.1 | 236 | Definition · The homomorphism attached to an ideal | — |
| <a id="r-iii-1-2-3-2"></a>III.1.2.3.2 | 236 | Theorem · The global formal module and its relative Frobenius isogenies · [Lean](#lean-r-iii-1-2-3-2) | [ADIII 1.9](ADIII.md#r-adiii-1-9) |
| <a id="r-iii-1-2-3-3"></a>III.1.2.3.3 | 237 | Definition · The local functional equation operator | — |
| <a id="r-iii-1-2-3-4"></a>III.1.2.3.4 | 237 | Lemma · The local equation for the ideal sum · [Lean](#lean-r-iii-1-2-3-4) | [ADIII 1.11](ADIII.md#r-adiii-1-11) |
| <a id="r-iii-1-2-3-5"></a>III.1.2.3.5 | 237 | Lemma · Integrality after applying the inverse logarithm · [Lean](#lean-r-iii-1-2-3-5) | [ADIII 1.12](ADIII.md#r-adiii-1-12) |
| <a id="r-iii-1-2-3-6"></a>III.1.2.3.6 | 239 | Example · Two relative isogenies over $\mathbb{Q}(\sqrt{10})$ | — |
## The choice of coherent principalizers

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-iii-1-3-1-1"></a>III.1.3.1.1 | 239 | Definition · Coherent principalizers | — |
| <a id="r-iii-1-3-1-2"></a>III.1.3.1.2 | 239 | Proposition · Existence and norms of coherent principalizers · [Lean](#lean-r-iii-1-3-1-2) | [ADIII 2.2](ADIII.md#r-adiii-2-2) |
| <a id="r-iii-1-3-1-3"></a>III.1.3.1.3 | 240 | Lemma · The norm of a coherent principalizer · [Lean](#lean-r-iii-1-3-1-3) | [ADIII 2.3](ADIII.md#r-adiii-2-3) |
| <a id="r-iii-1-3-1-4"></a>III.1.3.1.4 | 240 | Definition · The fields in the transfer calculation | — |
| <a id="r-iii-1-3-1-5"></a>III.1.3.1.5 | 240 | Lemma · Class groups in the transfer diagram · [Lean](#lean-r-iii-1-3-1-5) | [ADIII 2.5](ADIII.md#r-adiii-2-5) |
| <a id="r-iii-1-3-1-6"></a>III.1.3.1.6 | 241 | Proposition · The transfer and its image modulo norms · [Lean](#lean-r-iii-1-3-1-6) | [ADIII 2.1.1](ADIII.md#r-adiii-2-1-1) |
| <a id="r-iii-1-3-1-7"></a>III.1.3.1.7 | 242 | Example · A test on a square-zero ideal · [Lean](#lean-r-iii-1-3-1-7) | — |
| <a id="r-iii-1-3-1-8"></a>III.1.3.1.8 | 246 | Example · A ramified test for the prime operation · [Lean](#lean-r-iii-1-3-1-8) | — |
| <a id="r-iii-1-3-2-1"></a>III.1.3.2.1 | 246 | Definition · Transfer | — |
| <a id="r-iii-1-3-2-2"></a>III.1.3.2.2 | 247 | Lemma · The transfer on abelianizations · [Lean](#lean-r-iii-1-3-2-2) | [ADIII 2.7](ADIII.md#r-adiii-2-7) |
| <a id="r-iii-1-3-2-3"></a>III.1.3.2.3 | 247 | Example · The two factors of an index-two transfer · [Lean](#lean-r-iii-1-3-2-3) | — |
| <a id="r-iii-1-3-2-4"></a>III.1.3.2.4 | 247 | Lemma · Simultaneous transfer through the cyclic subextensions · [Lean](#lean-r-iii-1-3-2-4) | [ADIII 2.8](ADIII.md#r-adiii-2-8) |
| <a id="r-iii-1-3-2-5"></a>III.1.3.2.5 | 247 | Definition · The norm operators | — |
| <a id="r-iii-1-3-2-6"></a>III.1.3.2.6 | 248 | Definition · The transfer module | — |
| <a id="r-iii-1-3-2-7"></a>III.1.3.2.7 | 248 | Lemma · Calculation of the transfer in the auxiliary module · [Lean](#lean-r-iii-1-3-2-7) | [ADIII 2.11](ADIII.md#r-adiii-2-11) |
| <a id="r-iii-1-3-2-8"></a>III.1.3.2.8 | 248 | Definition · The commutator coefficients | — |
| <a id="r-iii-1-3-2-9"></a>III.1.3.2.9 | 248 | Lemma · The first transfer identity · [Lean](#lean-r-iii-1-3-2-9) | [ADIII 2.13](ADIII.md#r-adiii-2-13) |
| <a id="r-iii-1-3-2-10"></a>III.1.3.2.10 | 249 | Definition · The cofactor matrix | — |
| <a id="r-iii-1-3-2-11"></a>III.1.3.2.11 | 249 | Lemma · A cofactor identity over the polynomial ring · [Lean](#lean-r-iii-1-3-2-11) | [ADIII 2.15](ADIII.md#r-adiii-2-15) |
| <a id="r-iii-1-3-2-12"></a>III.1.3.2.12 | 250 | Definition · The partial transfer sums | — |
| <a id="r-iii-1-3-2-13"></a>III.1.3.2.13 | 250 | Lemma · Cancellation of the partial sums · [Lean](#lean-r-iii-1-3-2-13) | [ADIII 2.17](ADIII.md#r-adiii-2-17) |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-iii-1-2-2-2"></a>
### [III.1.2.2.2](III.1.md#r-iii-1-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.primePairProduct_eq`](../../Masullo/PartIII/Chapter1/FormalModules/PrimeGenerators.lean#L212) | No gap found |
| [`ADIII.idealPrincipalizer_generates`](../../Masullo/PartIII/Chapter1/FormalModules/PrimeGenerators.lean#L222) | No gap found |
| [`ADIII.idealPrincipalizer_ne_zero`](../../Masullo/PartIII/Chapter1/FormalModules/PrimeGenerators.lean#L229) | No gap found |
| [`ADIII.idealPrincipalizer_mul`](../../Masullo/PartIII/Chapter1/FormalModules/PrimeGenerators.lean#L245) | No gap found |

<a id="lean-r-iii-1-2-2-5"></a>
### [III.1.2.2.5](III.1.md#r-iii-1-2-2-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.rationalExample`](../../Masullo/PartIII/Chapter1/FormalModules/PrimeGenerators.lean#L585) | No gap found |

<a id="lean-r-iii-1-2-3-2"></a>
### [III.1.2.3.2](III.1.md#r-iii-1-2-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.globalRelativeFormalModule`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1271) | No gap found |
| [`ADIII.IntegralModel.exists_idealHom`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1457) | No gap found |
| [`ADIII.IntegralModel.idealHom_map`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1469) | No gap found |
| [`ADIII.IntegralModel.idealHom_mul`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1474) | No gap found |
| [`ADIII.IntegralModel.primeHom_linear`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1488) | No gap found |
| [`ADIII.IntegralModel.localFormalModule`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1575) | No gap found |
| [`ADIII.IntegralModel.primeHom_reduction`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L1690) | No gap found |

<a id="lean-r-iii-1-2-3-4"></a>
### [III.1.2.3.4](III.1.md#r-iii-1-2-3-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.localEquation`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L528) | No gap found |
| [`ADIII.localEquation_integral`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L538) | No gap found |
| [`ADIII.idealLog_conjugate_bound`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L582) | No gap found |

<a id="lean-r-iii-1-2-3-5"></a>
### [III.1.2.3.5](III.1.md#r-iii-1-2-3-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.log_congruence`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L701) | No gap found |
| [`ADIII.inverseLog_integral`](../../Masullo/PartIII/Chapter1/FormalModules/RelativeFrobenius.lean#L899) | No gap found |

<a id="lean-r-iii-1-3-1-2"></a>
### [III.1.3.1.2](III.1.md#r-iii-1-3-1-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.normParameter_descends`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L137) | No gap found |
| [`ADIII.simultaneousFractionalIdeals`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2160) | Depends on a gap |
| [`ADIII.simultaneousGeneratorPairs`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2328) | Depends on a gap |
| [`ADIII.exists_primeFactorizations`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2388) | No gap found |
| [`ADIII.primePairs_of_factorizations`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2517) | No gap found |
| [`ADIII.coherentGenerators_nonempty`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2572) | Depends on a gap |
| [`ADIII.exists_ground_coherent`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2851) | Depends on a gap |

<a id="lean-r-iii-1-3-1-3"></a>
### [III.1.3.1.3](III.1.md#r-iii-1-3-1-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.normParameter_descends`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L137) | No gap found |
| [`ADIII.normParameter_localNorm`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L310) | No gap found |

<a id="lean-r-iii-1-3-1-5"></a>
### [III.1.3.1.5](III.1.md#r-iii-1-3-1-5)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.secondHilbert_isGalois`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L666) | No gap found |
| [`ADIII.secondHilbert_commutator`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L682) | Open here |
| [`ADIII.classGroup_transferDiagram`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L695) | Open here |
| [`ADIII.coordinateArtin_transfer`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2131) | Open here |

<a id="lean-r-iii-1-3-1-6"></a>
### [III.1.3.1.6](III.1.md#r-iii-1-3-1-6)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.NormFactorSet.translate_mem`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L768) | No gap found |
| [`ADIII.NormFactorSet.continuousTransfer`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L844) | No gap found |
| [`ADIII.NormFactorSet.normQuotient`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L897) | No gap found |
| [`ADIII.NormFactorSet.changeByCoboundary`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L944) | No gap found |
| [`ADIII.factorSetCarryWitness`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L954) | No gap found |

<a id="lean-r-iii-1-3-1-7"></a>
### [III.1.3.1.7](III.1.md#r-iii-1-3-1-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.gaussianSquareZeroNorm`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L1029) | No gap found |
| [`ADIII.gaussianUnitsCocycles`](../../Masullo/PartIII/Chapter1/Principalizers/Coherence.lean#L1092) | No gap found |

<a id="lean-r-iii-1-3-1-8"></a>
### [III.1.3.1.8](III.1.md#r-iii-1-3-1-8)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.ramifiedFrameObstruction`](../../Masullo/PartIII/Chapter1/Principalizers/FramedComplex.lean#L1140) | No gap found |

<a id="lean-r-iii-1-3-2-2"></a>
### [III.1.3.2.2](III.1.md#r-iii-1-3-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.transfer_rightCosets`](../../Masullo/PartIII/Chapter1/Principalizers/FramedComplex.lean#L1264) | No gap found |

<a id="lean-r-iii-1-3-2-3"></a>
### [III.1.3.2.3](III.1.md#r-iii-1-3-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.transfer_indexTwo`](../../Masullo/PartIII/Chapter1/Principalizers/FramedComplex.lean#L1306) | No gap found |

<a id="lean-r-iii-1-3-2-4"></a>
### [III.1.3.2.4](III.1.md#r-iii-1-3-2-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.CyclicFactors.commutator_le`](../../Masullo/PartIII/Chapter1/Principalizers/FramedComplex.lean#L1355) | No gap found |
| [`ADIII.dihedralTransferWitness`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1042) | No gap found |
| [`ADIII.CommutatorCoefficients.normDeterminant`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1737) | No gap found |
| [`ADIII.transfer_to_commutator_trivial`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1855) | No gap found |
| [`ADIII.simultaneousTransfer`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L2063) | No gap found |

<a id="lean-r-iii-1-3-2-7"></a>
### [III.1.3.2.7](III.1.md#r-iii-1-3-2-7)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.TransferSection.exists_module`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L158) | No gap found |
| [`ADIII.TransferSection.derivative_derived`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L196) | No gap found |
| [`ADIII.TransferSection.transfer_eq_sum`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L265) | No gap found |

<a id="lean-r-iii-1-3-2-9"></a>
### [III.1.3.2.9](III.1.md#r-iii-1-3-2-9)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.exists_commutatorCoefficients`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L460) | No gap found |
| [`ADIII.transferClass_difference`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L681) | No gap found |
| [`ADIII.transferClass_sum`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L874) | No gap found |

<a id="lean-r-iii-1-3-2-11"></a>
### [III.1.3.2.11](III.1.md#r-iii-1-3-2-11)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.existsUnique_cofactorColumn`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1174) | No gap found |
| [`ADIII.cofactorColumn_adjugate`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1209) | No gap found |
| [`ADIII.cofactorColumn_annihilates`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1215) | No gap found |
| [`ADIII.cofactorColumn_insert`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1340) | No gap found |
| [`ADIII.cofactorTwoWitness`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1610) | No gap found |

<a id="lean-r-iii-1-3-2-13"></a>
### [III.1.3.2.13](III.1.md#r-iii-1-3-2-13)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIII.CommutatorCoefficients.partialSum_succ`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1573) | No gap found |
| [`ADIII.CommutatorCoefficients.partialSum_one`](../../Masullo/PartIII/Chapter1/Principalizers/SimultaneousTransfer.lean#L1597) | No gap found |
