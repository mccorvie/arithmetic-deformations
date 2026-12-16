# I.1 · q-divided power envelopes and h-factorial filtration

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-i-1)

## The tensor product of the prime-wise envelopes

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-1-2-1-1"></a>I.1.2.1.1 | 30 | Definition · Hypotheses and notation | — |
| <a id="r-i-1-2-1-2"></a>I.1.2.1.2 | 31 | Definition · The prime-wise envelopes and their tensor product | — |
| <a id="r-i-1-2-2-1"></a>I.1.2.2.1 | 31 | Proposition · The tensor product and the prime-power Adams algebra | — |
| <a id="r-i-1-2-3-1"></a>I.1.2.3.1 | 32 | Lemma · Equations and fractions modulo powers of $h$ · [Lean](#lean-r-i-1-2-3-1) | [ADII 2.1.3](ADII.md#r-adii-2-1-3) |
| <a id="r-i-1-2-3-2"></a>I.1.2.3.2 | 33 | Lemma · Equations for a polynomial presentation | — |
| <a id="r-i-1-2-3-3"></a>I.1.2.3.3 | 34 | Example · Why we take the algebra of fractions | — |
| <a id="r-i-1-2-4-1"></a>I.1.2.4.1 | 34 | Proposition · Integral special fibre · [Lean](#lean-r-i-1-2-4-1) | [ADII 2.1.4](ADII.md#r-adii-2-1-4) |
| <a id="r-i-1-2-4-2"></a>I.1.2.4.2 | 34 | Example · The target of the augmentation · [Lean](#lean-r-i-1-2-4-2) | — |
| <a id="r-i-1-2-4-3"></a>I.1.2.4.3 | 35 | Proposition · Local equations and functoriality · [Lean](#lean-r-i-1-2-4-3) | [ADII 2.2.1](ADII.md#r-adii-2-2-1) |
| <a id="r-i-1-2-4-4"></a>I.1.2.4.4 | 35 | Remark | — |
## The h-factorial filtration

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-1-3-1-1"></a>I.1.3.1.1 | 36 | Lemma · Integral quotients and cancellation · [Lean](#lean-r-i-1-3-1-1) | [ADII 3.1.1](ADII.md#r-adii-3-1-1) |
| <a id="r-i-1-3-2-1"></a>I.1.3.2.1 | 37 | Lemma · A common denominator for the neighbourhood of order $r$ · [Lean](#lean-r-i-1-3-2-1) | [ADII 3.2.1](ADII.md#r-adii-3-2-1) |
| <a id="r-i-1-3-2-2"></a>I.1.3.2.2 | 37 | Example · A divided square · [Lean](#lean-r-i-1-3-2-2) | — |
| <a id="r-i-1-3-3-1"></a>I.1.3.3.1 | 38 | Definition · The $h$-factorial ideals | — |
| <a id="r-i-1-3-3-2"></a>I.1.3.3.2 | 38 | Theorem · The image of the $h$-factorial filtration at $q=1$ · [Lean](#lean-r-i-1-3-3-2) | [ADII 3.3.2](ADII.md#r-adii-3-3-2) |
## The h-factorial completion

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-1-4-1-1"></a>I.1.4.1.1 | 38 | Lemma · Reduction modulo $h^m$ and the inverse limit · [Lean](#lean-r-i-1-4-1-1) | [ADII 4.1.1](ADII.md#r-adii-4-1-1) |
| <a id="r-i-1-4-2-1"></a>I.1.4.2.1 | 39 | Theorem · Specialization of the completed $q$-divided power envelope · [Lean](#lean-r-i-1-4-2-1) | [ADII 4.1.2](ADII.md#r-adii-4-1-2) |
| <a id="r-i-1-4-2-2"></a>I.1.4.2.2 | 39 | Example · The presentation with zero kernel | — |
| <a id="r-i-1-4-2-3"></a>I.1.4.2.3 | 40 | Example · Two primes in one divided cube · [Lean](#lean-r-i-1-4-2-3) | — |
## Jackson differentials on the coefficient algebra

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-1-5-1-1"></a>I.1.5.1.1 | 40 | Lemma · Stability under a Jackson differential · [Lean](#lean-r-i-1-5-1-1) | [ADII 5.1.1](ADII.md#r-adii-5-1-1) |
## The Čech–Alexander complex

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-1-6-1-1"></a>I.1.6.1.1 | 42 | Definition · The $q$-crystalline complex over the Habiro ring | — |
| <a id="r-i-1-6-2-1"></a>I.1.6.2.1 | 42 | Proposition · Cyclotomic quotients and the affine crystalline comparison · [Lean](#lean-r-i-1-6-2-1) | — |
| <a id="r-i-1-6-3-1"></a>I.1.6.3.1 | 43 | Theorem · Independence of the polynomial presentation · [Lean](#lean-r-i-1-6-3-1) | — |
| <a id="r-i-1-6-4-1"></a>I.1.6.4.1 | 45 | Definition · A common representative | — |
| <a id="r-i-1-6-4-2"></a>I.1.6.4.2 | 45 | Lemma · Computation by a single presentation · [Lean](#lean-r-i-1-6-4-2) | [ADII 7.1.2](ADII.md#r-adii-7-1-2) |
| <a id="r-i-1-6-4-3"></a>I.1.6.4.3 | 46 | Theorem · Functoriality of the $q$-crystalline complex · [Lean](#lean-r-i-1-6-4-3) | [ADII 7.2.1](ADII.md#r-adii-7-2-1) |
| <a id="r-i-1-6-4-4"></a>I.1.6.4.4 | 46 | Example · A homotopy supplied by multiplication · [Lean](#lean-r-i-1-6-4-4) | — |
## The double complex of a presentation

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-1-7-1-1"></a>I.1.7.1.1 | 47 | Theorem · The cochain maps of the double complex · [Lean](#lean-r-i-1-7-1-1) | [ADII 6.1.1](ADII.md#r-adii-6-1-1) |
| <a id="r-i-1-7-1-2"></a>I.1.7.1.2 | 49 | Example · The column comparison before specialization | — |
| <a id="r-i-1-7-1-3"></a>I.1.7.1.3 | 49 | Example · The column comparison at $q=-1$ | — |
| <a id="r-i-1-7-1-4"></a>I.1.7.1.4 | 49 | Proposition · The column comparison on the localized prime-power divisor | — |
| <a id="r-i-1-7-2-1"></a>I.1.7.2.1 | 50 | Proposition · Naturality of the de Rham comparison · [Lean](#lean-r-i-1-7-2-1) | [ADII 7.2.2](ADII.md#r-adii-7-2-2) |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-i-1-2-3-1"></a>
### [I.1.2.3.1](I.1.md#r-i-1-2-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.other_prime_trunc`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L194) | No gap found |
| [`ADII.one_prime_injective`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L779) | No gap found |
| [`ADII.one_prime_fiber`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L942) | No gap found |
| [`ADII.special_h_delta_mem`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre/Regular.lean#L372) | No gap found |

<a id="lean-r-i-1-2-4-1"></a>
### [I.1.2.4.1](I.1.md#r-i-1-2-4-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.completion_trunc`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L366) | No gap found |
| [`ADII.integral_fiber_embedding`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L956) | No gap found |
| [`ADII.integral_fiber`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1206) | No gap found |
| [`ADII.rational_trunc`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1261) | No gap found |
| [`ADII.h_regular_B`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1288) | No gap found |
| [`ADII.h_regular_D`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1331) | No gap found |
| [`ADII.Setup.rho_factors`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1352) | No gap found |
| [`ADII.Setup.augmentation_eq`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1358) | No gap found |
| [`ADII.joint_presentation_h_regular`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre/Regular.lean#L945) | No gap found |
| [`ADII.Presentation.exists_specialAug`](../../Masullo/PartI/Chapter1/Envelopes/TensorEnvelope.lean#L603) | No gap found |
| [`ADII.Presentation.specialAug_spec`](../../Masullo/PartI/Chapter1/Envelopes/TensorEnvelope.lean#L616) | No gap found |
| [`ADII.Presentation.ker_specialAug`](../../Masullo/PartI/Chapter1/Envelopes/TensorEnvelope.lean#L623) | No gap found |

<a id="lean-r-i-1-2-4-2"></a>
### [I.1.2.4.2](I.1.md#r-i-1-2-4-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.toric_free_fraction_witness`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L830) | No gap found |
| [`ADII.polynomial_map_witness`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3293) | No gap found |
| [`ADII.minus_local_reduction_witness`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3333) | No gap found |
| [`ADII.toric_minus_setup`](../../Masullo/PartI/Chapter1/Envelopes/PrimeAdjunction.lean#L498) | No gap found |
| [`ADII.minus_relation`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1362) | No gap found |
| [`ADII.minus_no_integral_series`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1394) | No gap found |
| [`ADII.minus_no_padic_series`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1399) | No gap found |
| [`ADII.minus_no_lift`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1406) | No gap found |
| [`ADII.minus_special_value`](../../Masullo/PartI/Chapter1/Envelopes/SpecialFibre.lean#L1425) | No gap found |

<a id="lean-r-i-1-2-4-3"></a>
### [I.1.2.4.3](I.1.md#r-i-1-2-4-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Ambient.denoms_stable`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L44) | No gap found |
| [`ADII.Ambient.localizationFrobenius_unique`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L100) | No gap found |
| [`ADII.Ambient.frobenius_localizationDelta_mk`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L132) | No gap found |
| [`ADII.Ambient.localizationCoeff_isDeltaMap`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L150) | No gap found |
| [`ADII.Ambient.delta_mem_Ef`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L181) | No gap found |
| [`ADII.fractional_add_h`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L283) | No gap found |
| [`ADII.Setup.exists_factorComparison`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L380) | No gap found |
| [`ADII.fractional_trunc`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L662) | No gap found |
| [`ADII.fractional_completion`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L737) | No gap found |
| [`ADII.Setup.fractionEquiv_spec`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L785) | No gap found |
| [`ADII.minus_fraction_nonconstant`](../../Masullo/PartI/Chapter1/Envelopes/FractionAlgebras.lean#L791) | No gap found |
| [`ADII.polynomial_local_equations`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L76) | No gap found |
| [`ADII.local_integral_fiber_embedding`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L315) | No gap found |
| [`ADII.local_completion_trunc`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L389) | No gap found |
| [`ADII.local_rational_trunc`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L624) | No gap found |
| [`ADII.fraction_chart_prime_regular`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L2414) | No gap found |
| [`ADII.local_integral_fiber`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L2755) | No gap found |
| [`ADII.local_h_regular_B`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L2811) | No gap found |
| [`ADII.local_h_regular_D`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L2880) | No gap found |
| [`ADII.Presentation.localRho_factors`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L2897) | No gap found |
| [`ADII.PresentationMap.maps_denoms`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L2943) | No gap found |
| [`ADII.PresentationMap.maps_fraction`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3003) | No gap found |
| [`ADII.PresentationMap.exists_completedMap`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3105) | No gap found |
| [`ADII.PresentationMap.completedMap_apply`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3131) | No gap found |
| [`ADII.completedMap_id`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3138) | No gap found |
| [`ADII.completedMap_comp`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3154) | No gap found |
| [`ADII.Setup.map_id`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3180) | No gap found |
| [`ADII.Setup.map_comp`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3188) | No gap found |
| [`ADII.minus_local_reduction_witness`](../../Masullo/PartI/Chapter1/Envelopes/LocalEquations.lean#L3333) | No gap found |

<a id="lean-r-i-1-3-1-1"></a>
### [I.1.3.1.1](I.1.md#r-i-1-3-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.OrderRing.ordinary_quotient_torsionFree`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L553) | No gap found |
| [`ADII.local_divided_monomial_component`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L1550) | No gap found |
| [`ADII.OrderRing.divided_quotient_torsionFree`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L1652) | No gap found |
| [`ADII.OrderRing.rational_intersection`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L1745) | No gap found |
| [`ADII.OrderRing.F_colon_h`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L1985) | No gap found |

<a id="lean-r-i-1-3-2-1"></a>
### [I.1.3.2.1](I.1.md#r-i-1-3-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.fractionGenerator_expansion`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L2789) | No gap found |
| [`ADII.OrderRing.denominator_tau`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L2958) | No gap found |
| [`ADII.OrderRing.denominator_lift`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3090) | No gap found |
| [`ADII.OrderRing.reduce_F_le`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3145) | No gap found |

<a id="lean-r-i-1-3-2-2"></a>
### [I.1.3.2.2](I.1.md#r-i-1-3-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.minus_divided_square_lift`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3204) | No gap found |
| [`ADII.minus_divided_square_no_lift`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3257) | No gap found |
| [`ADII.minus_twice_divided_square_not_in_G_image`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3335) | No gap found |
| [`ADII.toric_filtration_witness`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3921) | No gap found |

<a id="lean-r-i-1-3-3-2"></a>
### [I.1.3.3.2](I.1.md#r-i-1-3-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.OrderRing.G_antitone`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3403) | No gap found |
| [`ADII.OrderRing.H_antitone`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3424) | No gap found |
| [`ADII.OrderRing.G_le_H`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3461) | No gap found |
| [`ADII.OrderRing.H_le_G`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3475) | No gap found |
| [`ADII.OrderRing.rho_image_H`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3481) | No gap found |
| [`ADII.Setup.map_H`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3712) | No gap found |
| [`ADII.Setup.map_H_from_B`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3719) | No gap found |
| [`ADII.OrderRing.map_H`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3738) | No gap found |
| [`ADII.Presentation.local_map_H`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3750) | No gap found |
| [`ADII.Presentation.local_map_H_B`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3781) | No gap found |
| [`ADII.two_variable_product_not_mem`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3818) | No gap found |
| [`ADII.toric_filtration_witness`](../../Masullo/PartI/Chapter1/HFactorialFiltration.lean#L3921) | No gap found |

<a id="lean-r-i-1-4-1-1"></a>
### [I.1.4.1.1](I.1.md#r-i-1-4-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.OrderRing.G_colon_pow`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L247) | No gap found |
| [`ADII.OrderRing.G_colonShrinks`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L252) | No gap found |
| [`ADII.OrderRing.G_limit_regular`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L270) | No gap found |

<a id="lean-r-i-1-4-2-1"></a>
### [I.1.4.2.1](I.1.md#r-i-1-4-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.OrderRing.H_three_le_G`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L277) | No gap found |
| [`ADII.OrderRing.H_limit_regular`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L1161) | No gap found |
| [`ADII.Setup.map_parameter`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L1435) | No gap found |
| [`ADII.PresentationMap.completedMap_parameter`](../../Masullo/PartI/Chapter1/Completion/FactorialCompletion.lean#L1443) | No gap found |
| [`ADII.Affine.ClassicalCech.specialize_eq_specialFiberEquiv`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageReduction.lean#L213) | No gap found |
| [`ADII.Affine.ClassicalCech.specialize_exact`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageReduction.lean#L256) | No gap found |
| [`ADII.Affine.Comparison.coefficient_regular`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Classical.lean#L208) | No gap found |
| [`ADII.Hab.fractional_regular`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/PrimeDerived.lean#L89) | No gap found |
| [`ADII.Hab.habiroEnvelope_regular`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/PrimeDerived.lean#L135) | No gap found |
| [`ADII.Hab.habiroEnvelope_quotient_bijective`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/PrimeDerived.lean#L146) | No gap found |
| [`ADII.CompletionPair.derivedComplete`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L1288) | No gap found |
| [`ADII.Setup.completedMap_overBase`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L1541) | No gap found |
| [`ADII.Presentation.localCompletedMap_overBase`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L1557) | No gap found |

<a id="lean-r-i-1-4-2-3"></a>
### [I.1.4.2.3](I.1.md#r-i-1-4-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.two_prime_divided_cube`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L5458) | No gap found |
| [`ADII.divided_cube_denominators`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L5538) | No gap found |
| [`ADII.divided_cube_at_one`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L5543) | No gap found |
| [`ADII.divided_cube_witness`](../../Masullo/PartI/Chapter3/PrimeComparison/PrimeEnvelope.lean#L5572) | No gap found |

<a id="lean-r-i-1-5-1-1"></a>
### [I.1.5.1.1](I.1.md#r-i-1-5-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.jacksonShift_adams`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L134) | No gap found |
| [`ADII.Ambient.jackson_mem_Ef`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L563) | No gap found |
| [`ADII.CompletionPair.rationalResidues_injective`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L727) | No gap found |
| [`ADII.CompletionPair.exists_jacksonD`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1153) | No gap found |
| [`ADII.CompletionPair.jacksonD_coeff`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1199) | No gap found |
| [`ADII.CompletionPair.jacksonD_mul`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1212) | No gap found |
| [`ADII.CompletionPair.jacksonD_image`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1258) | No gap found |
| [`ADII.Presentation.jacksonShift_a`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1273) | No gap found |
| [`ADII.Presentation.jacksonPolynomial_a_pow`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1285) | No gap found |
| [`ADII.Presentation.exists_jacksonTrunc`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1305) | No gap found |
| [`ADII.CompletionPair.jacksonD_tau`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1366) | No gap found |
| [`ADII.CompletionPair.jacksonD_F`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1384) | No gap found |
| [`ADII.CompletionPair.jacksonD_G`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1399) | No gap found |
| [`ADII.CompletionPair.exists_jacksonCcD`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1647) | No gap found |
| [`ADII.CompletionPair.jacksonCcD_of`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1712) | No gap found |
| [`ADII.CompletionPair.jacksonCcD_mul`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1718) | No gap found |
| [`ADII.CompletionPair.jackson_specialFiber`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1746) | No gap found |
| [`ADII.CompletionPair.jackson_completedFiber`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L1758) | No gap found |
| [`ADII.jackson_coefficient_witness`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L2159) | No gap found |
| [`ADII.jackson_fiber_witness`](../../Masullo/PartI/Chapter1/Jackson/CoefficientDifferentials.lean#L2232) | No gap found |

<a id="lean-r-i-1-6-2-1"></a>
### [I.1.6.2.1](I.1.md#r-i-1-6-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Hab.cyclotomicCompletion_quotient_of_isCyclOrQInt`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/PrimeDerived.lean#L255) | No gap found |

<a id="lean-r-i-1-6-3-1"></a>
### [I.1.6.3.1](I.1.md#r-i-1-6-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Hab.PowerDescent.NormalCone.exists_normalEquiv`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Conormal.lean#L269) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.normal_flat`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Flat.lean#L59) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.integralEquiv_exists`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Integral.lean#L111) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.integralScalar_flat`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Integral.lean#L139) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.blockPoint_surjective`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Points.lean#L197) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.blockPoint_eq_iff`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Points.lean#L212) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.exists_chartEquiv`](../../Masullo/PartI/Chapter1/TaylorModel/NormalCone/Stage.lean#L170) | No gap found |
| [`ADII.Hab.TangentNerve.functionEquiv_natural`](../../Masullo/PartI/Chapter1/TaylorModel/TangentNerve/Homotopy.lean#L244) | No gap found |
| [`ADII.Hab.TangentNerve.descend_delta`](../../Masullo/PartI/Chapter1/TaylorModel/TangentNerve/Quotient.lean#L264) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.stageEquiv_label`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/NormalCone.lean#L146) | No gap found |

<a id="lean-r-i-1-6-4-2"></a>
### [I.1.6.4.2](I.1.md#r-i-1-6-4-2)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Affine.Comparison.quasiIso_reduced_substitution`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Classical.lean#L585) | No gap found |
| [`ADII.Affine.exists_commonMap`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L58) | No gap found |
| [`ADII.Affine.commonMap_id`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L104) | No gap found |
| [`ADII.Affine.commonMap_comp`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L110) | No gap found |
| [`ADII.Affine.exists_normalizeMap`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L269) | No gap found |
| [`ADII.Affine.normalizeMap_apply_val`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L304) | No gap found |
| [`ADII.Affine.normalizeMap_id`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L310) | No gap found |
| [`ADII.Affine.normalizeMap_comp`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L316) | No gap found |
| [`ADII.Affine.quasiIso_substitution`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L733) | No gap found |
| [`ADII.Affine.quasiIso_stage`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L749) | No gap found |
| [`ADII.Affine.cochains_complete`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Common.lean#L760) | No gap found |
| [`ADII.Affine.Comparison.quasiIso_of_reduction`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Reduction.lean#L202) | No gap found |
| [`ADII.Affine.exists_substitution`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Substitutions.lean#L205) | No gap found |
| [`ADII.Affine.substitution_spec`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Substitutions.lean#L266) | No gap found |
| [`ADII.Affine.substitution_X`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Substitutions.lean#L321) | No gap found |
| [`ADII.Affine.stageMap_id`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Substitutions.lean#L537) | No gap found |
| [`ADII.Affine.stageMap_comp`](../../Masullo/PartI/Chapter1/TaylorModel/Presentations/Substitutions.lean#L562) | No gap found |
| [`ADII.Affine.exists_liftLabels`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L82) | No gap found |
| [`ADII.Affine.exists_liftMap`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L133) | No gap found |
| [`ADII.Affine.quasiIso_lift`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L162) | No gap found |
| [`ADII.Affine.quasiIso_substitution_surjective`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L412) | No gap found |
| [`ADII.Affine.quasiIso_lift_of_substitution`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L497) | No gap found |
| [`ADII.Affine.exists_liftStage`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L511) | No gap found |
| [`ADII.Affine.quasiIso_lift_of_normalization`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L528) | No gap found |
| [`ADII.Affine.quasiIso_lastArrow`](../../Masullo/PartI/Chapter3/EtaleFrames/Comparison.lean#L545) | No gap found |
| [`ADII.Affine.substitution_comp_of_labels`](../../Masullo/PartI/Chapter3/EtaleFrames/Transport.lean#L87) | No gap found |
| [`ADII.Affine.exists_fixed_star_transport`](../../Masullo/PartI/Chapter3/EtaleFrames/Transport.lean#L799) | No gap found |
| [`ADII.Hab.TaylorNatural.liftMap_naturality`](../../Masullo/PartI/Chapter3/QDeRham/TaylorComparison/SiteComparison/Lifts.lean#L69) | No gap found |

<a id="lean-r-i-1-6-4-3"></a>
### [I.1.6.4.3](I.1.md#r-i-1-6-4-3)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Scholze.RelativeTotal.projection_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/RelativeProjection.lean#L100) | No gap found |
| [`ADII.Higher.Weighted.WeightDiagram.totalization_of_operations`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Additive.lean#L36) | No gap found |
| [`ADII.Higher.Weighted.Cell.products_associative`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/CellAssoc.lean#L263) | No gap found |
| [`ADII.Higher.Weighted.Cell.products_augmented`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/CellAug.lean#L56) | No gap found |
| [`ADII.Higher.Weighted.Cell.products_compatible_apply`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/CellNatural.lean#L139) | No gap found |
| [`ADII.Higher.Weighted.Cell.products_symmetric`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/CellSymmetry.lean#L170) | No gap found |
| [`ADII.Higher.Weighted.Cell.products_unital_explicit`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/CellUnit.lean#L112) | No gap found |
| [`ADII.Descent.normalizationInclusion_apply`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Completeness.lean#L278) | No gap found |
| [`ADII.Descent.quasiIso_normalizationInclusion`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Completeness.lean#L282) | No gap found |
| [`ADII.Higher.Weighted.WeightDiagram.totalization_of_constant_laws`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/ConstantAlgebra.lean#L92) | No gap found |
| [`ADII.Higher.discrete_base_witness`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Core.lean#L161) | No gap found |
| [`ADII.Higher.DiscreteModel.embed_presentation`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Core.lean#L186) | No gap found |
| [`ADII.Higher.exists_discreteModel`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Core.lean#L193) | No gap found |
| [`ADII.Higher.exists_totalization`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L29) | No gap found |
| [`ADII.Higher.algebraFunctor_limit`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L52) | No gap found |
| [`ADII.Higher.underlying_comparison`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L76) | No gap found |
| [`ADII.Higher.framed_transport`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L84) | No gap found |
| [`ADII.Higher.total_weak_iff`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L101) | No gap found |
| [`ADII.Higher.discrete_limit_witness`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L246) | No gap found |
| [`ADII.Higher.algebraFunctor_complete`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L266) | No gap found |
| [`ADII.Higher.totalization_point_witness`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Functoriality.lean#L417) | No gap found |
| [`ADII.Higher.IAlgebra.instPreservesProductsUnderlying`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/Products.lean#L275) | No gap found |
| [`ADII.Higher.Weighted.WeightDiagram.totalization_of_pairings`](../../Masullo/PartI/Chapter1/TaylorModel/Totalization/WeightUnit.lean#L179) | No gap found |
| [`ADII.Higher.Weighted.Cell.quasiIso_augmentation`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/CellAugmentation.lean#L603) | No gap found |
| [`ADII.Higher.Weighted.Cell.modules_projective`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/CellProjective.lean#L68) | No gap found |
| [`ADII.Higher.Weighted.Cell.chains_projective`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/CellProjective.lean#L99) | No gap found |
| [`ADII.Higher.Weighted.Cell.cellWeight_d_gen`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/CellProjective.lean#L216) | No gap found |
| [`ADII.Higher.Weighted.Cell.pull_comp`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/CellPull.lean#L378) | No gap found |
| [`ADII.Higher.IAlgebra.underlying_presentation`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/ChainAlgebras.lean#L129) | No gap found |
| [`ADII.Higher.IAlgebra.const_inverts`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/ChainAlgebras.lean#L143) | No gap found |
| [`ADII.Higher.Weighted.quasiIso_constComparison_simplexChains`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/ConstWeight.lean#L262) | No gap found |
| [`ADII.Higher.Weighted.simplexChainsAugmentation_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/SimplexChains.lean#L380) | No gap found |
| [`ADII.Higher.Weighted.WeightDiagram.totalization`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/WeightDiagrams.lean#L344) | No gap found |
| [`ADII.Higher.Weighted.projection_totalMul`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/WeightedPairing.lean#L378) | No gap found |
| [`ADII.Higher.Weighted.totalMul_leibniz`](../../Masullo/PartI/Chapter1/TaylorModel/Weights/WeightedPairing.lean#L455) | No gap found |
| [`ADII.Higher.IAlgebra.Precision.integralTotal_exists`](../../Masullo/PartI/Chapter3/QDeRham/CompletedSiteSections/PrecisionLimit/Total.lean#L94) | No gap found |
| [`ADII.Scholze.RelativeAlgebra.limit_family`](../../Masullo/PartI/Chapter3/Relative/FramedComplex/RelativeAlgebra.lean#L211) | No gap found |

<a id="lean-r-i-1-6-4-4"></a>
### [I.1.6.4.4](I.1.md#r-i-1-6-4-4)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Affine.cup_mem`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L128) | No gap found |
| [`ADII.Affine.cup_homotopy`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L164) | No gap found |
| [`ADII.Affine.cup_primitive_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L174) | No gap found |
| [`ADII.Affine.cup_line_witness`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L381) | No gap found |

<a id="lean-r-i-1-7-1-1"></a>
### [I.1.7.1.1](I.1.md#r-i-1-7-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.ToricPresentation.cech_derivedComplete`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L901) | No gap found |
| [`ADII.ToricPresentation.total_derivedComplete`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L907) | No gap found |
| [`ADII.ToricPresentation.jackson_derivedComplete`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L911) | No gap found |
| [`ADII.ToricPresentation.derivedHComplete_witness`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L958) | No gap found |
| [`ADII.ToricPresentation.hCompletion_witness`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1031) | No gap found |
| [`ADII.ToricPresentation.termwise_h_complete`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1039) | No gap found |
| [`ADII.ToricPresentation.derivedComplete_completedBase`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1102) | No gap found |
| [`ADII.ToricPresentation.rowContraction_augmentation`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1133) | No gap found |
| [`ADII.ToricPresentation.rowContraction_identity`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1149) | No gap found |
| [`ADII.ToricPresentation.quasiIso_eta`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1452) | No gap found |
| [`ADII.ToricPresentation.quasiIso_eta_completedBase`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1463) | No gap found |
| [`ADII.ToricPresentation.starPartial_commute`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1470) | No gap found |
| [`ADII.ToricPresentation.derivedFiber_witness`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1490) | No gap found |
| [`ADII.ToricPresentation.column_derived_reduction`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L1765) | No gap found |
| [`ADII.ToricPresentation.classical_column`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L2043) | No gap found |
| [`ADII.ToricPresentation.homotopy_jointLevel`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L2079) | No gap found |
| [`ADII.ToricPresentation.reduced_closed_constants`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L2846) | No gap found |
| [`ADII.ToricPresentation.reduced_cycle_primitives`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L2904) | No gap found |
| [`ADII.ToricPresentation.column_reduced_contraction`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L2938) | No gap found |
| [`ADII.ToricPresentation.column_comparison`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L3026) | No gap found |
| [`ADII.ToricPresentation.quasiIso_iota`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L3278) | No gap found |
| [`ADII.ToricPresentation.quasiIso_iota_completedBase`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L3298) | No gap found |
| [`ADII.ToricPresentation.row_witness`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L3306) | No gap found |
| [`ADII.ToricPresentation.comparison_witness`](../../Masullo/PartI/Chapter1/DoubleComplex/Augmentations.lean#L3363) | No gap found |
| [`ADII.ToricPresentation.exists_normalizedPartial`](../../Masullo/PartI/Chapter1/DoubleComplex/NormalizedComplex.lean#L238) | No gap found |
| [`ADII.ToricPresentation.normalizedPartial_commute`](../../Masullo/PartI/Chapter1/DoubleComplex/NormalizedComplex.lean#L276) | No gap found |
| [`ADII.ToricPresentation.keepStar_id`](../../Masullo/PartI/Chapter1/DoubleComplex/PolynomialBlocks.lean#L539) | No gap found |
| [`ADII.ToricPresentation.keepStar_comp`](../../Masullo/PartI/Chapter1/DoubleComplex/PolynomialBlocks.lean#L546) | No gap found |
| [`ADII.ToricPresentation.block_witness`](../../Masullo/PartI/Chapter1/DoubleComplex/PolynomialBlocks.lean#L646) | No gap found |

<a id="lean-r-i-1-7-2-1"></a>
### [I.1.7.2.1](I.1.md#r-i-1-7-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.Affine.ClassicalCech.Column.fullInclude_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnComparison.lean#L97) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.fromPolynomialD_completedPolynomialDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnProjectionD.lean#L181) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.fromPolynomial_X`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnProjectionD.lean#L195) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.completedSection_projection`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnRetraction.lean#L515) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.exists_polynomial_retraction`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnRetraction.lean#L530) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.toPolynomialOneForm_one_tmul_D`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnSectionD.lean#L74) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.toPolynomialOneForm_slotPDDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/ColumnSectionD.lean#L92) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.d_comp_d`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Connection.lean#L270) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.map_d`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Connection.lean#L452) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.curvature_map_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Curvature.lean#L151) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.curvature_toPDCompletion`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Curvature.lean#L218) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.curvature_limitDerivation_toPDCompletion`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Curvature.lean#L238) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.d_mem_moduleLevel`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/CurvatureContinuous.lean#L58) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.curvature_continuous_of_limitDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/CurvatureContinuous.lean#L106) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.isFlat_of_limitDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/CurvatureContinuous.lean#L113) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.existsUnique_moduleLimit`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L99) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.pdDerivation_congr`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L206) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.existsUnique_approximation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L223) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.limitDerivation_rep`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L286) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.limitDerivation_congr`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L298) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.limitDerivation_map_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L337) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.limitDerivation_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationLimit.lean#L396) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.vertexDerivationAlong_ext`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L76) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.completedVertexDerivation_ext`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L94) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.completedLastDerivation_ext`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L105) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.vertexDerivation_compare`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L144) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.completedVertexDerivation_compare`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L203) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.completedLastDerivation_compare`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L214) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.limitLastDerivation_compare`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L240) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.completedSection_derivation_compare`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/DerivationRestriction.lean#L325) | No gap found |
| [`ADII.Affine.ClassicalCech.specialize_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Evaluation.lean#L91) | No gap found |
| [`ADII.Affine.ClassicalCech.exists_stagePD`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Evaluation.lean#L205) | No gap found |
| [`ADII.Affine.ClassicalCech.evaluate_stageMap`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Evaluation.lean#L293) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_isFlat`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/FlatSlots.lean#L16) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.formSubstitution_leftInverse`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/FormSubstitution.lean#L172) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.joint_augmentation_eq_repr`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointConstant.lean#L37) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.jointZeroProjector_isProj`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointConstant.lean#L418) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.differential_mem_jointLevel`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointContraction.lean#L82) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.homotopy_mem_jointLevel`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointContraction.lean#L88) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.jointDifferential_squared`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointContraction.lean#L317) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.joint_contraction`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointContraction.lean#L332) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.joint_cycle_boundary`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointContraction.lean#L348) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.jointHomotopy_differential_zero`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointContraction.lean#L444) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.quasiIso_of_joint_retract`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/JointRetract.lean#L68) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.vertexDerivation_ext`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/LastDerivation.lean#L270) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.existsUnique_vertexDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/LastDerivation.lean#L544) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.existsUnique_lastDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/LastDerivation.lean#L581) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.lastDerivation_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/LastDerivation.lean#L640) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.lastDerivation_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/LastDerivation.lean#L655) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.lastDerivation_zero_on_image`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/LastDerivation.lean#L689) | No gap found |
| [`ADII.Affine.exists_deRhamMap`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L469) | No gap found |
| [`ADII.Affine.deRhamMap_smul_ιMulti_D`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L500) | No gap found |
| [`ADII.Affine.deRhamMap_id`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L508) | No gap found |
| [`ADII.Affine.deRhamMap_comp`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L514) | No gap found |
| [`ADII.Affine.common_h_regular`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L564) | No gap found |
| [`ADII.Affine.derived_reduction`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L786) | No gap found |
| [`ADII.Affine.quasiIso_reducedStage`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L836) | No gap found |
| [`ADII.Affine.reduction_line_witness`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Multiplication.lean#L982) | No gap found |
| [`ADII.Affine.reduction_as_diagrams_of_classical`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Naturality.lean#L80) | No gap found |
| [`ADII.Affine.reduction_as_diagrams`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Naturality.lean#L105) | No gap found |
| [`ADII.Affine.ClassicalCech.SlotConnections.oldInclude_apply`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/OldColumn.lean#L129) | No gap found |
| [`ADII.Affine.ClassicalCech.SlotConnections.oldInclude_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/OldColumn.lean#L584) | No gap found |
| [`ADII.Affine.ClassicalCech.SlotConnections.fromRow_oldInclude_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/OldColumn.lean#L592) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.envelopeDerivation_ext`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L242) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.existsUnique_envelopeDerivation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L274) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.existsUnique_envelopeDerivation_along`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L318) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.envelopeDerivation_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L334) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.envelopeDerivation_zero_on_image`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L356) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.extend_algebraMap`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L382) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.extend_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L393) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.pdDerivation_mem_pdFiltration_smul`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L460) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.pdDerivation_mem_pdSystem_smul`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L477) | No gap found |
| [`ADII.Affine.ClassicalCech.PDVertical.pdDerivation_mem_pdSystem_smul_along`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PDUniversal.lean#L497) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.exists_relativePolynomialIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialColumn_Relative.lean#L242) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.polynomialOneFormEquiv_polynomialConnection`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialConnection.lean#L85) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.polynomialConnection_algebraMap`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialConnection.lean#L106) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.polynomialConnection_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialConnection.lean#L126) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.polynomialConnection_continuous`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialConnection.lean#L142) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.dividedPowerDifferential_joint_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialDerivation.lean#L129) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.completedPolynomialDerivation_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialDerivation.lean#L318) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.completedPolynomialDerivation_congr`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialDerivation.lean#L325) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.jointDifferential_pdFormsLimitEquiv`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialDifferential.lean#L133) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.polynomialFrameLimit_d`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialDifferential.lean#L209) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.isFlat_of_polynomialOneFormEquiv`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialDifferential.lean#L228) | No gap found |
| [`ADII.Affine.ClassicalCech.Column.polynomialFrameLimit_unit`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/PolynomialUnit.lean#L47) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.d_smul_coeff`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/RelativeForms.lean#L94) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.d_relativeLeftWedge_exact`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/RelativeForms.lean#L110) | No gap found |
| [`ADII.Affine.ClassicalCech.Relative.exists_lift_pdMap`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/RelativeLift.lean#L109) | No gap found |
| [`ADII.Affine.ClassicalCech.rowAugmentation_naturality`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/RowMaps.lean#L144) | No gap found |
| [`ADII.Affine.ClassicalCech.rowFold_identity`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Rows.lean#L152) | No gap found |
| [`ADII.Affine.ClassicalCech.IsNormalizedRow.quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Rows.lean#L253) | No gap found |
| [`ADII.Affine.ClassicalCech.rowAugmentation_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Rows.lean#L455) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_dpow`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L164) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_congr`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L173) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_natural`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L285) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_old`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L305) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_pull`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L317) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_zero_on_image`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L345) | No gap found |
| [`ADII.Affine.ClassicalCech.slotConnection_oldSlot`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SlotConnection.lean#L357) | No gap found |
| [`ADII.Affine.ClassicalCech.step_ker_nil`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SmoothSection.lean#L57) | No gap found |
| [`ADII.Affine.ClassicalCech.quasiIso_stage_classical`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageComparison.lean#L46) | No gap found |
| [`ADII.Affine.ClassicalCech.stage_comparisons`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageComparison.lean#L58) | No gap found |
| [`ADII.Affine.ClassicalCech.stageProjection_homotopy`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageHomotopy.lean#L146) | No gap found |
| [`ADII.Affine.ClassicalCech.completedStageEvaluation_homotopy`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageHomotopy.lean#L369) | No gap found |
| [`ADII.Affine.ClassicalCech.quasiIso_completedStageEvaluation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageHomotopy.lean#L393) | No gap found |
| [`ADII.Affine.ClassicalCech.exists_stageLiftZero`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageHomotopy_Stage.lean#L269) | No gap found |
| [`ADII.Affine.ClassicalCech.quasiIso_descend_stageEvaluation`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/StageReduction.lean#L525) | No gap found |
| [`ADII.Affine.ClassicalCech.Connection.formSubstitution_d`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/SubstitutionChain.lean#L84) | No gap found |
| [`ADII.Affine.ClassicalCech.fromRow_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Total.lean#L106) | No gap found |
| [`ADII.Affine.ClassicalCech.fromColumn_quasiIso`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Total.lean#L112) | No gap found |
| [`ADII.Affine.ClassicalCech.SlotConnections.d_mem`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Vertical.lean#L152) | No gap found |
| [`ADII.Affine.ClassicalCech.SlotConnections.rowD_comm`](../../Masullo/PartI/Chapter1/TaylorModel/DeRham/Vertical.lean#L232) | No gap found |
| [`ADII.Descent.formsMap_eq_mapExteriorPower`](../../Masullo/PartI/Chapter3/EtaleDescent/Affine/EtaleForms.lean#L37) | No gap found |
| [`ADII.Descent.formsMap_comp`](../../Masullo/PartI/Chapter3/EtaleDescent/Affine/EtaleForms.lean#L68) | No gap found |
| [`ADII.Hab.atOne_reduction_as_diagrams`](../../Masullo/PartI/Chapter3/HodgeTate/RationalComparison/AtOneNormalization.lean#L240) | No gap found |
