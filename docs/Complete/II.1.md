# II.1 · Filtered Adams envelopes

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

## Global prisms and the divisors of all orders

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-1-2-1-1"></a>II.1.2.1.1 | 140 | Definition · Global prisms | — |
| <a id="r-ii-1-2-1-2"></a>II.1.2.1.2 | 140 | Definition · Normalization | — |
| <a id="r-ii-1-2-1-3"></a>II.1.2.1.3 | 140 | Definition · $I$-crystalline global prisms | — |
| <a id="r-ii-1-2-1-4"></a>II.1.2.1.4 | 140 | Lemma · A sufficient condition for the $I$-crystalline property | [ADIV 1.1.4](ADIV.md#r-adiv-1-1-4) |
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
| <a id="r-ii-1-4-2-1"></a>II.1.4.2.1 | 148 | Theorem · Derived reduction of the $h$-factorial filtration in the variables | [ADIV 2.2.3](ADIV.md#r-adiv-2-2-3) |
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

<a id="lean-r-ii-1-2-2-2"></a>
### [II.1.2.2.2](II.1.md#r-ii-1-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Normalization.allOrderDenom_primePower`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate_Weight.lean#L38) | No gap found |
| [`ADIV.Normalization.allOrderDenom_regular`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate_Weight.lean#L47) | No gap found |
| [`ADIV.Normalization.span_allOrderDenom`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate_Weight.lean#L78) | No gap found |

<a id="lean-r-ii-1-3-2-2"></a>
### [II.1.3.2.2](II.1.md#r-ii-1-3-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.MixedOrders.adamsSum_sup_pow`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Base.lean#L33) | No gap found |

<a id="lean-r-ii-1-3-2-3"></a>
### [II.1.3.2.3](II.1.md#r-ii-1-3-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.MixedOrders.clears`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fractions.lean#L130) | No gap found |

<a id="lean-r-ii-1-3-3-1"></a>
### [II.1.3.3.1](II.1.md#r-ii-1-3-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.polynomialJet_denominator_isUnit`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted.lean#L97) | No gap found |
| [`ADIV.DiagonalChart.fractionJet_eq`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted.lean#L149) | No gap found |
| [`ADIV.DiagonalChart.fractionReduction_upper`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted.lean#L197) | No gap found |
| [`ADIV.DiagonalChart.fraction_discrete_fibre`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted.lean#L279) | No gap found |
| [`ADIV.DiagonalChart.orderIdeal_reduction_le`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted.lean#L338) | No gap found |
| [`ADIV.DiagonalChart.fraction_discrete_derived`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted.lean#L391) | No gap found |
| [`ADIV.DiagonalChart.fractionReduction_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted_Naturality.lean#L370) | No gap found |
| [`ADIV.DiagonalChart.fractionJet_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted_Naturality.lean#L408) | No gap found |
| [`ADIV.DiagonalChart.fractionTensorEquiv_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted_Naturality.lean#L481) | No gap found |
| [`ADIV.DiagonalChart.fractionDerivedFibre_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted_Naturality.lean#L506) | No gap found |
| [`ADIV.DiagonalChart.pdTruncation_flat`](../../Masullo/ArithmeticDeformations/IV/Sec3a_Uncompleted_Truncation.lean#L274) | No gap found |
| [`ADIV.MixedOrders.Clears.modPowEquiv_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Clearing.lean#L215) | No gap found |
| [`ADIV.DiagonalChart.mixed_discrete_fibre`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fibre.lean#L67) | No gap found |
| [`ADIV.DiagonalChart.mixedReduction_upper`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fibre.lean#L83) | No gap found |
| [`ADIV.DiagonalChart.mixed_discrete_derived`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fibre.lean#L113) | No gap found |
| [`ADIV.MixedOrders.mapsTo_fractions`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fractions.lean#L187) | No gap found |
| [`ADIV.DiagonalChart.mixedReduction_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Naturality.lean#L73) | No gap found |
| [`ADIV.DiagonalChart.mixedDerivedFibre_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Naturality.lean#L158) | No gap found |
| [`ADIV.PrimeComparison.toric_chart_reduction`](../../Masullo/PartII/Chapter3/PrimewiseComparison/ToricFibre_Chart.lean#L360) | No gap found |

<a id="lean-r-ii-1-4-1-2"></a>
### [II.1.4.1.2](II.1.md#r-ii-1-4-1-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Normalization.factorialGenerator_residue`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate_Weight.lean#L176) | No gap found |

<a id="lean-r-ii-1-4-3-1"></a>
### [II.1.4.3.1](II.1.md#r-ii-1-4-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.fraction_estimate`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L131) | No gap found |
| [`ADIV.DiagonalChart.fraction_estimate_cofinal`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L157) | No gap found |
| [`ADIV.DiagonalChart.fraction_zeroIdeal_level`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L182) | No gap found |
| [`ADIV.DiagonalChart.fractionReduction_bijective_of_zeroIdeal`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L189) | No gap found |
| [`ADIV.DiagonalChart.fraction_zeroIdeal_order`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L197) | No gap found |

<a id="lean-r-ii-1-4-3-2"></a>
### [II.1.4.3.2](II.1.md#r-ii-1-4-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.Normalization.isICrystalline_of_zeroIdeal`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L44) | No gap found |
| [`ADIV.cofinalConstant_zeroIdeal`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L52) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_jet_bound`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L165) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_bounds`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L172) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_cofinality`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L220) | No gap found |
| [`ADIV.DiagonalChart.fraction_uniform_order`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L232) | No gap found |
| [`ADIV.DiagonalChart.fraction_factorization_bounds`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate.lean#L256) | No gap found |
| [`ADIV.DiagonalChart.fractionWeightedIdeal_reduction_eq`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate_Weight.lean#L249) | No gap found |
| [`ADIV.DiagonalChart.fractionWeightedIdeal_upper`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionEstimate_Weight.lean#L263) | No gap found |
| [`ADIV.DiagonalChart.mixed_uniform_jet_bound`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fibre.lean#L98) | No gap found |
| [`ADIV.DiagonalChart.mixed_uniform_bounds`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Fibre.lean#L105) | No gap found |
| [`ADIV.MixedOrders.unit_mod_order`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Weights.lean#L69) | No gap found |
| [`ADIV.MixedOrders.jet_range_eq`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Weights.lean#L97) | No gap found |

<a id="lean-r-ii-1-5-3-1"></a>
### [II.1.5.3.1](II.1.md#r-ii-1-5-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.fractionOrderIdeal_colon`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit.lean#L107) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorial_colon`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit.lean#L207) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorial_regular`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit.lean#L239) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorial_discrete`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit.lean#L282) | No gap found |
| [`ADIV.FactorialLimit.coefficient_hypotheses`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit_Base.lean#L89) | No gap found |
| [`ADIV.FactorialLimit.polynomial_colon`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit_Kernel.lean#L207) | No gap found |
| [`ADIV.FactorialLimit.colon_powers`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit_Reduction.lean#L35) | No gap found |
| [`ADIV.FactorialLimit.regular`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit_Reduction.lean#L58) | No gap found |
| [`ADIV.FactorialLimit.ker_zero`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit_Reduction.lean#L92) | No gap found |
| [`ADIV.FactorialLimit.derived_discrete`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FactorialLimit_Reduction.lean#L273) | No gap found |
| [`ADIV.DiagonalChart.mixedFactorialDerived_isIso`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders.lean#L161) | No gap found |
| [`ADIV.DiagonalChart.mixedFactorial_hypotheses`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Chart.lean#L137) | No gap found |

<a id="lean-r-ii-1-5-3-2"></a>
### [II.1.5.3.2](II.1.md#r-ii-1-5-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADIV.DiagonalChart.fractionDerivedComparison_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionComparison.lean#L184) | No gap found |
| [`ADIV.DiagonalChart.fractionComparison`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionComparison.lean#L218) | No gap found |
| [`ADIV.DiagonalChart.fractionFactorialToPD_apply`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionComparison_Algebra.lean#L127) | No gap found |
| [`ADIV.DiagonalChart.fractionReducedToPD_bijective`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionComparison_Tower.lean#L136) | No gap found |
| [`ADIV.DiagonalChart.fractionReducedEquiv_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3e_FractionComparison_Tower.lean#L177) | No gap found |
| [`ADIV.DiagonalChart.mixedReducedFibre_natural`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders.lean#L200) | No gap found |
| [`ADIV.MixedOrders.WeightedLevels.derived_isIso`](../../Masullo/ArithmeticDeformations/IV/Sec3e_MixedOrders_Limit.lean#L235) | No gap found |
