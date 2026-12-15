# II.1 · Filtered Adams envelopes

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-ii-1)

## Global prisms and the divisors of all orders

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-1-2-1-1"></a>II.1.2.1.1 | 140 | Definition · Global prisms | — |
| <a id="r-ii-1-2-1-2"></a>II.1.2.1.2 | 140 | Definition · Normalization | — |
| <a id="r-ii-1-2-1-3"></a>II.1.2.1.3 | 140 | Definition · $I$-crystalline global prisms | — |
| <a id="r-ii-1-2-1-4"></a>II.1.2.1.4 | 140 | Lemma · A sufficient condition for the $I$-crystalline property · [Lean](#lean-r-ii-1-2-1-4) | [ADIV 1.1.4](ADIV.md#r-adiv-1-1-4) |
| <a id="r-ii-1-2-2-1"></a>II.1.2.2.1 | 141 | Example · The cyclotomic base | — |
| <a id="r-ii-1-2-2-2"></a>II.1.2.2.2 | 141 | Example · The crystalline base and complete bases · [Lean](#lean-r-ii-1-2-2-2) | — |
## Adams envelopes

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-1-3-1-1"></a>II.1.3.1.1 | 142 | Definition · The two Adams algebras | — |
| <a id="r-ii-1-3-1-2"></a>II.1.3.1.2 | 142 | Example · Coincidence of the divisors at distinct primes | — |
| <a id="r-ii-1-3-2-1"></a>II.1.3.2.1 | 143 | Definition · Hypotheses on a presentation | — |
| <a id="r-ii-1-3-2-2"></a>II.1.3.2.2 | 143 | Lemma · The denominators near the special fibre · [Lean](#lean-r-ii-1-3-2-2) | [ADIV 2.1.2](ADIV.md#r-adiv-2-1-2) |
| <a id="r-ii-1-3-2-3"></a>II.1.3.2.3 | 144 | Lemma · Equations for the divisions · [Lean](#lean-r-ii-1-3-2-3) | [ADIV 2.1.4](ADIV.md#r-adiv-2-1-4) |
| <a id="r-ii-1-3-3-1"></a>II.1.3.3.1 | 145 | Lemma · The special fibre before $h$-factorial completion · [Lean](#lean-r-ii-1-3-3-1) | [ADIV 3.1.2](ADIV.md#r-adiv-3-1-2) |
## The h-factorial filtration

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-1-4-1-1"></a>II.1.4.1.1 | 146 | Definition · The $h$-factorial filtration | — |
| <a id="r-ii-1-4-1-2"></a>II.1.4.1.2 | 147 | Lemma · Reduction of the scalar factorial · [Lean](#lean-r-ii-1-4-1-2) | [ADIV 2.2.2](ADIV.md#r-adiv-2-2-2) |
| <a id="r-ii-1-4-1-3"></a>II.1.4.1.3 | 147 | Corollary · Change of envelope on a global prism | — |
| <a id="r-ii-1-4-2-1"></a>II.1.4.2.1 | 148 | Theorem · Derived reduction of the $h$-factorial filtration in the variables · [Lean](#lean-r-ii-1-4-2-1) | [ADIV 2.2.3](ADIV.md#r-adiv-2-2-3) |
| <a id="r-ii-1-4-2-2"></a>II.1.4.2.2 | 149 | Example · An obstruction in filtration degree one | — |
| <a id="r-ii-1-4-3-1"></a>II.1.4.3.1 | 150 | Lemma · A sufficient integral estimate · [Lean](#lean-r-ii-1-4-3-1) | [ADIV 3.2.1](ADIV.md#r-adiv-3-2-1) |
| <a id="r-ii-1-4-3-2"></a>II.1.4.3.2 | 150 | Theorem · Uniform cofinality of the diagonal ideals · [Lean](#lean-r-ii-1-4-3-2) | [ADIV 3.2.2](ADIV.md#r-adiv-3-2-2) |
| <a id="r-ii-1-4-3-3"></a>II.1.4.3.3 | 152 | Proposition · The $I$-crystalline condition on the affine line | — |
## The h-factorial completion and its fibres

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-1-5-2-1"></a>II.1.5.2.1 | 153 | Lemma · Reduction modulo a power of $J_n$ for $n>1$ | — |
| <a id="r-ii-1-5-3-1"></a>II.1.5.3.1 | 153 | Proposition · Reduction modulo $I^s$ of the $h$-factorial completion · [Lean](#lean-r-ii-1-5-3-1) | — |
| <a id="r-ii-1-5-3-2"></a>II.1.5.3.2 | 154 | Theorem · Reduction of the completed diagonal envelope · [Lean](#lean-r-ii-1-5-3-2) | [ADIV 3.2.3](ADIV.md#r-adiv-3-2-3) |
## The Čech–Alexander complex

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-1-6-1-1"></a>II.1.6.1.1 | 155 | Definition · The affine Čech–Alexander complex | — |
| <a id="r-ii-1-6-2-1"></a>II.1.6.2.1 | 155 | Lemma · Completeness for the scalar ideals | — |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-ii-1-2-1-4"></a>
### [II.1.2.1.4](II.1.md#r-ii-1-2-1-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.GlobalPrism.map_J_mod_prime`](../../Masullo/PartII/Chapter3/PrimeBase/PrimePrism.lean#L446) | No gap found |
| [`ADIV.GlobalPrism.isICrystalline_of_factorization`](../../Masullo/PartII/Chapter3/PrimeBase/PrimePrism.lean#L498) | No gap found |

<a id="lean-r-ii-1-2-2-2"></a>
### [II.1.2.2.2](II.1.md#r-ii-1-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Normalization.allOrderDenom_primePower`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate/Weight.lean#L38) | No gap found |
| [`ADIV.Normalization.allOrderDenom_regular`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate/Weight.lean#L47) | No gap found |
| [`ADIV.Normalization.span_allOrderDenom`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate/Weight.lean#L78) | No gap found |

<a id="lean-r-ii-1-3-2-2"></a>
### [II.1.3.2.2](II.1.md#r-ii-1-3-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Normalization.orderIdeal_primePower`](../../Masullo/PartII/Chapter1/Adams/Fractions.lean#L133) | No gap found |
| [`ADIV.Normalization.denom_regular`](../../Masullo/PartII/Chapter1/Adams/Fractions.lean#L178) | No gap found |
| [`ADIV.Normalization.orderIdeal_mixed`](../../Masullo/PartII/Chapter1/Adams/Fractions.lean#L216) | No gap found |
| [`ADIV.Normalization.prime_unit_mod`](../../Masullo/PartII/Chapter1/Adams/Fractions.lean#L260) | No gap found |
| [`ADIV.Normalization.denom_unit_mod`](../../Masullo/PartII/Chapter1/Adams/Fractions.lean#L269) | No gap found |
| [`ADIV.MixedOrders.adamsSum_sup_pow`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Base.lean#L33) | No gap found |
| [`ADIV.Normalization.mixed_isUnit`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Base.lean#L81) | No gap found |

<a id="lean-r-ii-1-3-2-3"></a>
### [II.1.3.2.3](II.1.md#r-ii-1-3-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.AdamsPresentation.freeDelta_exists`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L503) | No gap found |
| [`ADIV.AdamsPresentation.factorEval_exists`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L620) | No gap found |
| [`ADIV.AdamsPresentation.evaluation_surjective`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L675) | No gap found |
| [`ADIV.AdamsPresentation.finiteDivision_flatAt`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L1747) | No gap found |
| [`ADIV.AdamsPresentation.evaluation_mod_I`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L1989) | No gap found |
| [`ADIV.AdamsPresentation.factorEval_mod_prime`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L2189) | No gap found |
| [`ADIV.AdamsPresentation.fractions_flatAt`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L2230) | No gap found |
| [`ADIV.AdamsPresentation.envelope_flat`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L2363) | No gap found |
| [`ADIV.AdamsPresentation.completion_mod_I`](../../Masullo/PartII/Chapter1/Adams/Divisions.lean#L2378) | No gap found |
| [`ADIV.MixedOrders.clears`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fractions.lean#L130) | No gap found |

<a id="lean-r-ii-1-3-3-1"></a>
### [II.1.3.3.1](II.1.md#r-ii-1-3-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.reduction_exists`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L1814) | No gap found |
| [`ADIV.DiagonalChart.discrete_fibre`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L3343) | No gap found |
| [`ADIV.DiagonalChart.discrete_derived`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L3349) | No gap found |
| [`ADIV.DiagonalChart.envelope_flat`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L3405) | No gap found |
| [`ADIV.DiagonalChart.reduction_upper`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L3503) | No gap found |
| [`ADIV.DiagonalChart.diagonal_taylor_square`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L3528) | No gap found |
| [`ADIV.DiagonalChart.diagonal_displacements`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre.lean#L3559) | No gap found |
| [`ADIV.DiagonalChart.polynomialJet_denominator_isUnit`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted.lean#L97) | No gap found |
| [`ADIV.DiagonalChart.fractionJet_eq`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted.lean#L149) | No gap found |
| [`ADIV.DiagonalChart.fractionReduction_upper`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted.lean#L197) | No gap found |
| [`ADIV.DiagonalChart.fraction_discrete_fibre`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted.lean#L279) | No gap found |
| [`ADIV.DiagonalChart.orderIdeal_reduction_le`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted.lean#L338) | No gap found |
| [`ADIV.DiagonalChart.fraction_discrete_derived`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted.lean#L391) | No gap found |
| [`ADIV.DiagonalChart.fractionReduction_natural`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted/Naturality.lean#L370) | No gap found |
| [`ADIV.DiagonalChart.fractionJet_natural`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted/Naturality.lean#L408) | No gap found |
| [`ADIV.DiagonalChart.fractionTensorEquiv_natural`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted/Naturality.lean#L481) | No gap found |
| [`ADIV.DiagonalChart.fractionDerivedFibre_natural`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted/Naturality.lean#L506) | No gap found |
| [`ADIV.DiagonalChart.pdTruncation_flat`](../../Masullo/PartII/Chapter1/Adams/DiagonalFibre/Uncompleted/Truncation.lean#L274) | No gap found |
| [`ADIV.DiagonalChart.reduction_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3793) | No gap found |
| [`ADIV.MixedOrders.Clears.modPowEquiv_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Clearing.lean#L215) | No gap found |
| [`ADIV.DiagonalChart.mixed_discrete_fibre`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fibre.lean#L67) | No gap found |
| [`ADIV.DiagonalChart.mixedReduction_upper`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fibre.lean#L83) | No gap found |
| [`ADIV.DiagonalChart.mixed_discrete_derived`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fibre.lean#L113) | No gap found |
| [`ADIV.MixedOrders.mapsTo_fractions`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fractions.lean#L187) | No gap found |
| [`ADIV.DiagonalChart.mixedReduction_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Naturality.lean#L73) | No gap found |
| [`ADIV.DiagonalChart.mixedDerivedFibre_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Naturality.lean#L158) | No gap found |
| [`ADIV.PrimeComparison.toric_chart_reduction`](../../Masullo/PartII/Chapter3/PrimewiseComparison/ToricFibre_Chart.lean#L360) | No gap found |

<a id="lean-r-ii-1-4-1-2"></a>
### [II.1.4.1.2](II.1.md#r-ii-1-4-1-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Normalization.factorialGenerator_residue`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate/Weight.lean#L176) | No gap found |
| [`ADIV.factorialIdeal_eq_span`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L259) | No gap found |
| [`ADIV.factorialIdeal_cartier`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L267) | No gap found |
| [`ADIV.factorialIdeal_antitone`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L281) | No gap found |
| [`ADIV.factorialIdeal_specialFibre`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L291) | No gap found |
| [`ADIV.factorialIdeal_cyclotomic`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L436) | No gap found |
| [`ADIV.cyclotomic_factorial_witness`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L5090) | No gap found |

<a id="lean-r-ii-1-4-2-1"></a>
### [II.1.4.2.1](II.1.md#r-ii-1-4-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Toric.lambdaAlgebra_exists`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L785) | No gap found |
| [`ADIV.Toric.presentation_exists`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L905) | No gap found |
| [`ADIV.Toric.factorialLevel_zero`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L1020) | No gap found |
| [`ADIV.Toric.factorialLevel_antitone`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L1038) | No gap found |
| [`ADIV.Toric.reduction_exists`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4333) | No gap found |
| [`ADIV.Toric.reduction_specialFibre`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4438) | No gap found |
| [`ADIV.Toric.reduction_level_image`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4456) | No gap found |
| [`ADIV.Toric.reduction_level_kernel`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4526) | No gap found |
| [`ADIV.Toric.derived_envelope`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4746) | No gap found |
| [`ADIV.Toric.derived_level`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4760) | No gap found |
| [`ADIV.Toric.filtered_reduction`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L4776) | No gap found |
| [`ADIV.Toric.derived_quotient`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L5015) | No gap found |
| [`ADIV.Toric.reduction_quotient`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L5033) | No gap found |
| [`ADIV.cyclotomic_factorial_witness`](../../Masullo/PartII/Chapter1/Factorial/ToricFiltration.lean#L5090) | No gap found |

<a id="lean-r-ii-1-4-3-1"></a>
### [II.1.4.3.1](II.1.md#r-ii-1-4-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.estimate`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2803) | No gap found |
| [`ADIV.DiagonalChart.estimate_cofinal`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2869) | No gap found |
| [`ADIV.DiagonalChart.fraction_estimate`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L131) | No gap found |
| [`ADIV.DiagonalChart.fraction_estimate_cofinal`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L157) | No gap found |
| [`ADIV.DiagonalChart.fraction_zeroIdeal_level`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L182) | No gap found |
| [`ADIV.DiagonalChart.fractionReduction_bijective_of_zeroIdeal`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L189) | No gap found |
| [`ADIV.DiagonalChart.fraction_zeroIdeal_order`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L197) | No gap found |

<a id="lean-r-ii-1-4-3-2"></a>
### [II.1.4.3.2](II.1.md#r-ii-1-4-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.uniform_jet_bound`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2891) | No gap found |
| [`ADIV.DiagonalChart.uniform_lower`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2947) | No gap found |
| [`ADIV.DiagonalChart.uniform_cofinality`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2955) | No gap found |
| [`ADIV.DiagonalChart.exists_uniform_order`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2966) | No gap found |
| [`ADIV.DiagonalChart.factorization_lower`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L2982) | No gap found |
| [`ADIV.DiagonalChart.factorization_cofinal`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3018) | No gap found |
| [`ADIV.Normalization.isICrystalline_of_zeroIdeal`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L44) | No gap found |
| [`ADIV.cofinalConstant_zeroIdeal`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L52) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_jet_bound`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L165) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_bounds`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L172) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_cofinality`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L220) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_order`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L232) | No gap found |
| [`ADIV.DiagonalChart.fraction_factorization_bounds`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate.lean#L256) | No gap found |
| [`ADIV.DiagonalChart.fractionWeightedIdeal_reduction_eq`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate/Weight.lean#L249) | No gap found |
| [`ADIV.DiagonalChart.fractionWeightedIdeal_upper`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionEstimate/Weight.lean#L263) | No gap found |
| [`ADIV.DiagonalChart.mixed_uniform_jet_bound`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fibre.lean#L98) | No gap found |
| [`ADIV.DiagonalChart.mixed_uniform_bounds`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Fibre.lean#L105) | No gap found |
| [`ADIV.MixedOrders.unit_mod_order`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Weights.lean#L69) | No gap found |
| [`ADIV.MixedOrders.jet_range_eq`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Weights.lean#L97) | No gap found |

<a id="lean-r-ii-1-5-3-1"></a>
### [II.1.5.3.1](II.1.md#r-ii-1-5-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.fractionOrderIdeal_colon`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit.lean#L107) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorial_colon`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit.lean#L207) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorial_regular`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit.lean#L239) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorial_discrete`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit.lean#L282) | No gap found |
| [`ADIV.FactorialLimit.coefficient_hypotheses`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit/Base.lean#L89) | No gap found |
| [`ADIV.FactorialLimit.polynomial_colon`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit/Kernel.lean#L207) | No gap found |
| [`ADIV.FactorialLimit.colon_powers`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit/Reduction.lean#L35) | No gap found |
| [`ADIV.FactorialLimit.regular`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit/Reduction.lean#L58) | No gap found |
| [`ADIV.FactorialLimit.ker_zero`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit/Reduction.lean#L92) | No gap found |
| [`ADIV.FactorialLimit.derived_discrete`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FactorialLimit/Reduction.lean#L273) | No gap found |
| [`ADIV.DiagonalChart.mixedFactorialDerived_isIso`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders.lean#L161) | No gap found |
| [`ADIV.DiagonalChart.mixedFactorial_hypotheses`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Chart.lean#L137) | No gap found |

<a id="lean-r-ii-1-5-3-2"></a>
### [II.1.5.3.2](II.1.md#r-ii-1-5-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.zeroIdeal_level`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3045) | No gap found |
| [`ADIV.DiagonalChart.precision_le_pd`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3108) | No gap found |
| [`ADIV.DiagonalChart.completedReduction_zero`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3134) | No gap found |
| [`ADIV.DiagonalChart.precision_colon`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3216) | No gap found |
| [`ADIV.DiagonalChart.completed_regular`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3396) | No gap found |
| [`ADIV.DiagonalChart.completed_derived`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3407) | No gap found |
| [`ADIV.DiagonalChart.completed_fibre`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3416) | No gap found |
| [`ADIV.DiagonalChart.tensorMap_exists`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3610) | No gap found |
| [`ADIV.DiagonalChart.derivedFibreMap_isIso`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3665) | No gap found |
| [`ADIV.DiagonalChart.pdMap_exists`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3734) | No gap found |
| [`ADIV.DiagonalChart.completedReduction_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3866) | No gap found |
| [`ADIV.DiagonalChart.completedPDMap_commutes`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3890) | No gap found |
| [`ADIV.DiagonalChart.derivedFibreMap_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion.lean#L3912) | No gap found |
| [`ADIV.DiagonalChart.fractionDerivedComparison_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionComparison.lean#L184) | No gap found |
| [`ADIV.DiagonalChart.fractionComparison`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionComparison.lean#L218) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorialToPD_apply`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionComparison/Algebra.lean#L127) | No gap found |
| [`ADIV.DiagonalChart.fractionReducedToPD_bijective`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionComparison/Tower.lean#L136) | No gap found |
| [`ADIV.DiagonalChart.fractionReducedEquiv_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/FractionComparison/Tower.lean#L177) | No gap found |
| [`ADIV.DiagonalChart.mixedReducedFibre_natural`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders.lean#L200) | No gap found |
| [`ADIV.MixedOrders.WeightedLevels.derived_isIso`](../../Masullo/PartII/Chapter1/Factorial/DiagonalCompletion/MixedOrders/Limit.lean#L235) | No gap found |
| [`ADIV.DiagonalChart.completedReduction_quotient`](../../Masullo/PartII/Chapter3/Crystals/TaylorLifts/Rings.lean#L23) | No gap found |
