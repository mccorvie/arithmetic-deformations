# B · On the Borger–de Smit incarnation of Kronecker's Jugendtraum

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-b)

## Bounded ray class groups and the failure of (Q2) and (Q3)

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-2-1-1"></a>B.2.1.1 | 603 | Proposition · Boundedness along a tower supported at one prime · [Lean](#lean-r-b-2-1-1) | — |
| <a id="r-b-2-2-1"></a>B.2.2.1 | 604 | Lemma · Finiteness of the set of periodic points in the tower · [Lean](#lean-r-b-2-2-1) | — |
| <a id="r-b-2-2-2"></a>B.2.2.2 | 604 | Theorem · Question (Q2) fails in positive unit rank · [Lean](#lean-r-b-2-2-2) | — |
| <a id="r-b-2-2-3"></a>B.2.2.3 | 605 | Theorem · Question (Q3) fails in positive unit rank · [Lean](#lean-r-b-2-2-3) | — |
| <a id="r-b-2-2-4"></a>B.2.2.4 | 605 | Remark | — |
## The failure of (Q7) in positive unit rank

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-3-1-1"></a>B.3.1.1 | 606 | Lemma · Functions depending only on the index · [Lean](#lean-r-b-3-1-1) | — |
| <a id="r-b-3-2-1"></a>B.3.2.1 | 606 | Theorem · Question (Q7) fails in positive unit rank · [Lean](#lean-r-b-3-2-1) | — |
| <a id="r-b-3-3-1"></a>B.3.3.1 | 608 | Proposition · The conormal module when the ray class groups are trivial · [Lean](#lean-r-b-3-3-1) | — |
| <a id="r-b-3-3-2"></a>B.3.3.2 | 609 | Example · A tower above $7$ in $\mathbb{Q}(\sqrt2)$ · [Lean](#lean-r-b-3-3-2) | — |
| <a id="r-b-3-3-3"></a>B.3.3.3 | 609 | Example · A tower above $11$ in $\mathbb{Q}(\sqrt5)$ · [Lean](#lean-r-b-3-3-3) | — |
| <a id="r-b-3-3-4"></a>B.3.3.4 | 609 | Remark · Transition maps and Question (Q6) | — |
| <a id="r-b-3-3-5"></a>B.3.3.5 | 609 | Corollary · Simultaneous realization fails · [Lean](#lean-r-b-3-3-5) | — |
## What cohomology detects

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-4-1-1"></a>B.4.1.1 | 610 | Proposition · The Galois action on étale cohomology · [Lean](#lean-r-b-4-1-1) | — |
| <a id="r-b-4-2-1"></a>B.4.2.1 | 611 | Theorem · Diagonal Hodge numbers and cycle classes over the narrow Hilbert class field · [Lean](#lean-r-b-4-2-1) | — |
| <a id="r-b-4-2-2"></a>B.4.2.2 | 612 | Example · [Lean](#lean-r-b-4-2-2) | — |
| <a id="r-b-4-2-3"></a>B.4.2.3 | 612 | Example · [Lean](#lean-r-b-4-2-3) | — |
## Positivity, simple connectedness and toricity

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-5-1-1"></a>B.5.1.1 | 613 | Proposition · Fano type and simple connectedness | — |
| <a id="r-b-5-2-1"></a>B.5.2.1 | 614 | Theorem · Conditional toricity of the geometric generic fibre | — |
| <a id="r-b-5-2-2"></a>B.5.2.2 | 614 | Example | — |
| <a id="r-b-5-2-3"></a>B.5.2.3 | 614 | Example | — |
## The field bound for a torus action

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-6-1-1"></a>B.6.1.1 | 616 | Lemma · Quadratic extensions outside $L^{\mathrm{cyc}}$ | — |
| <a id="r-b-6-2-1"></a>B.6.2.1 | 616 | Theorem · The field requirements of (Q1) and (Q4) fail for a common invariant torus | — |
| <a id="r-b-6-3-1"></a>B.6.3.1 | 617 | Proposition · A rigid boundary gives a common invariant torus | — |
| <a id="r-b-6-3-2"></a>B.6.3.2 | 618 | Example | — |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-b-2-1-1"></a>
### [B.2.1.1](B.md#r-b-2-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.boundedTower_mono`](../../Masullo/AppendixB/BoundedTowers.lean#L615) | No gap found |
| [`AppendixB.boundedTower_eventually_constant`](../../Masullo/AppendixB/BoundedTowers.lean#L625) | No gap found |
| [`AppendixB.boundedTower_common_exponent`](../../Masullo/AppendixB/BoundedTowers.lean#L647) | No gap found |
| [`AppendixB.boundedTower_exists_split_prime_over_H`](../../Masullo/AppendixB/BoundedTowers.lean#L683) | No gap found |

<a id="lean-r-b-2-2-1"></a>
### [B.2.2.1](B.md#r-b-2-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.commonFixedIdealSheaf_le_periodicIdealSheaf`](../../Masullo/AppendixB/BoundedTowers.lean#L1498) | No gap found |
| [`AppendixB.periodicGeomPoints_tower_subset_finite`](../../Masullo/AppendixB/BoundedTowers.lean#L1515) | No gap found |
| [`AppendixB.commonFixedLocus_witness`](../../Masullo/AppendixB/BoundedTowers.lean#L2994) | No gap found |

<a id="lean-r-b-2-2-2"></a>
### [B.2.2.2](B.md#r-b-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.genericRayClassAlgebra_tower_points_eq_sum`](../../Masullo/AppendixB/BoundedTowers.lean#L1538) | No gap found |
| [`AppendixB.genericRayClassAlgebra_tower_points_ge`](../../Masullo/AppendixB/BoundedTowers.lean#L1561) | No gap found |
| [`AppendixB.not_realize_genericRayClassAlgebra_tower`](../../Masullo/AppendixB/BoundedTowers.lean#L1575) | No gap found |
| [`AppendixB.questionQ2_false`](../../Masullo/AppendixB/BoundedTowers.lean#L1601) | No gap found |

<a id="lean-r-b-2-2-3"></a>
### [B.2.2.3](B.md#r-b-2-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.not_realize_maximalOrder_tower`](../../Masullo/AppendixB/BoundedTowers.lean#L1616) | No gap found |
| [`AppendixB.not_realize_maximalOrder_tower_asAlgebra`](../../Masullo/AppendixB/BoundedTowers.lean#L1643) | No gap found |
| [`AppendixB.questionQ3_false`](../../Masullo/AppendixB/BoundedTowers.lean#L1666) | No gap found |

<a id="lean-r-b-3-1-1"></a>
### [B.3.1.1](B.md#r-b-3-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.drIndex_galois_invariant`](../../Masullo/AppendixB/TupleRings.lean#L458) | No gap found |
| [`AppendixB.mem_localTupleSubalgebra_iff`](../../Masullo/AppendixB/TupleRings.lean#L788) | No gap found |
| [`AppendixB.localTupleShift_dwork_congruence`](../../Masullo/AppendixB/TupleRings.lean#L871) | No gap found |
| [`AppendixB.completedRayClassAlgebra_contains_localTuple`](../../Masullo/AppendixB/TupleRings.lean#L1233) | No gap found |
| [`AppendixB.completedRayClassAlgebra_contains_localTuple_paper`](../../Masullo/AppendixB/TupleRings.lean#L1316) | No gap found |
| [`AppendixB.localTuple_single_mem_completedAugmentationIdeal`](../../Masullo/AppendixB/TupleRings.lean#L1344) | No gap found |
| [`AppendixB.localTuple_single_mem_completedAugmentationIdeal_paper`](../../Masullo/AppendixB/TupleRings.lean#L1377) | No gap found |
| [`AppendixB.localTuple_one_sub_last_mem_completedAugmentationIdeal`](../../Masullo/AppendixB/TupleRings.lean#L1394) | No gap found |
| [`AppendixB.localTuple_one_sub_last_mem_completedAugmentationIdeal_paper`](../../Masullo/AppendixB/TupleRings.lean#L1433) | No gap found |
| [`AppendixB.localTupleRing_rational_seven_witness`](../../Masullo/AppendixB/TupleRings.lean#L1456) | No gap found |

<a id="lean-r-b-3-2-1"></a>
### [B.3.2.1](B.md#r-b-3-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.valuationRecursion_linear_lower`](../../Masullo/AppendixB/ConormalObstruction.lean#L1209) | No gap found |
| [`AppendixB.completedAugmentationIdeal_pow_annihil`](../../Masullo/AppendixB/ConormalObstruction.lean#L1252) | No gap found |
| [`AppendixB.completedConormal_length_lower`](../../Masullo/AppendixB/ConormalObstruction.lean#L1947) | No gap found |
| [`AppendixB.conormalDim_eq_of_liesOver`](../../Masullo/AppendixB/ConormalObstruction.lean#L1997) | No gap found |
| [`AppendixB.sum_conormalDim_eq_mod_p`](../../Masullo/AppendixB/ConormalObstruction.lean#L2047) | No gap found |
| [`AppendixB.conormalDim_tower_linear_lower`](../../Masullo/AppendixB/ConormalObstruction.lean#L2171) | No gap found |
| [`AppendixB.integralRayClass_retract_of_coprime`](../../Masullo/AppendixB/ConormalObstruction.lean#L2225) | No gap found |
| [`AppendixB.conormalDim_mul_coprime_ge`](../../Masullo/AppendixB/ConormalObstruction.lean#L2261) | No gap found |
| [`AppendixB.conormalDim_mul_coprime_ge_paper`](../../Masullo/AppendixB/ConormalObstruction.lean#L2288) | No gap found |
| [`AppendixB.conormalDim_unbounded_multiples`](../../Masullo/AppendixB/ConormalObstruction.lean#L2324) | No gap found |
| [`AppendixB.questionQ7_false_at`](../../Masullo/AppendixB/ConormalObstruction.lean#L2359) | No gap found |
| [`AppendixB.questionQ7_false`](../../Masullo/AppendixB/ConormalObstruction.lean#L2379) | No gap found |

<a id="lean-r-b-3-3-1"></a>
### [B.3.3.1](B.md#r-b-3-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.rayClassGroup_tower_subsingleton_of_dense`](../../Masullo/AppendixB/ConormalObstruction.lean#L2551) | No gap found |
| [`AppendixB.mem_localTupleAugmentationIdeal_iff`](../../Masullo/AppendixB/ConormalObstruction.lean#L2604) | No gap found |
| [`AppendixB.mem_localTupleAugmentationIdeal_sq_iff`](../../Masullo/AppendixB/ConormalObstruction.lean#L2656) | No gap found |
| [`AppendixB.completedRayClassAlgebra_iso_localTupleRing`](../../Masullo/AppendixB/ConormalObstruction.lean#L3070) | No gap found |
| [`AppendixB.completedConormal_iso_directSum_of_trivial_rayClass`](../../Masullo/AppendixB/ConormalObstruction.lean#L3240) | No gap found |
| [`AppendixB.conormalDim_eq_of_trivial_rayClass`](../../Masullo/AppendixB/ConormalObstruction.lean#L3362) | No gap found |

<a id="lean-r-b-3-3-2"></a>
### [B.3.3.2](B.md#r-b-3-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.example_realQuadraticTwo_seven`](../../Masullo/AppendixB/ConormalObstruction.lean#L4066) | No gap found |
| [`AppendixB.conormal_joint_seven`](../../Masullo/AppendixB/ConormalObstruction.lean#L4684) | No gap found |

<a id="lean-r-b-3-3-3"></a>
### [B.3.3.3](B.md#r-b-3-3-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.example_realQuadraticFive_eleven`](../../Masullo/AppendixB/ConormalObstruction.lean#L4130) | No gap found |

<a id="lean-r-b-3-3-5"></a>
### [B.3.3.5](B.md#r-b-3-3-5)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.simultaneous_realization_fails`](../../Masullo/AppendixB/ConormalObstruction.lean#L4794) | No gap found |

<a id="lean-r-b-4-1-1"></a>
### [B.4.1.1](B.md#r-b-4-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.chebotarev_geomFrob_dense`](../../Masullo/AppendixB/CohomologyDetection.lean#L57) | No gap found |
| [`AppendixB.etaleCoh_psiPullback_eq_geomFrob`](../../Masullo/AppendixB/CohomologyDetection.lean#L841) | No gap found |
| [`AppendixB.etaleCoh_galoisAction_abelian`](../../Masullo/AppendixB/CohomologyDetection.lean#L857) | No gap found |
| [`AppendixB.etaleCoh_psiPullback_pure`](../../Masullo/AppendixB/CohomologyDetection.lean#L880) | No gap found |
| [`AppendixB.frobenius_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2134) | Depends on a gap |

<a id="lean-r-b-4-2-1"></a>
### [B.4.2.1](B.md#r-b-4-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.globalCFT_unramified_abelian_factorsThrough_narrowClassGroup`](../../Masullo/AppendixB/CohomologyDetection.lean#L363) | No gap found |
| [`AppendixB.diagonalHodgeNumbers_of_noCMSubfield`](../../Masullo/AppendixB/CohomologyDetection.lean#L1105) | No gap found |
| [`AppendixB.hodge_vanishing_of_jointInputs`](../../Masullo/AppendixB/CohomologyDetection.lean#L1166) | No gap found |
| [`AppendixB.oddEtaleCoh_subsingleton_of_noCMSubfield`](../../Masullo/AppendixB/CohomologyDetection.lean#L1207) | No gap found |
| [`AppendixB.evenTwistedEtaleCoh_factorsThrough_narrowClassGroup`](../../Masullo/AppendixB/CohomologyDetection.lean#L1222) | No gap found |
| [`AppendixB.bettiCoh_spanned_by_cycles_over_narrowHilbert`](../../Masullo/AppendixB/CohomologyDetection.lean#L1268) | No gap found |
| [`AppendixB.untwisted_action_scalar_on_narrowHilbert`](../../Masullo/AppendixB/CohomologyDetection.lean#L1316) | No gap found |
| [`AppendixB.jointGeometricInputs_rat_witness`](../../Masullo/AppendixB/CohomologyDetection.lean#L1840) | Open here |
| [`AppendixB.abelian_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2082) | No gap found |
| [`AppendixB.cyclotomic_ramification_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2186) | No gap found |
| [`AppendixB.factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L613) | No gap found |

<a id="lean-r-b-4-2-2"></a>
### [B.4.2.2](B.md#r-b-4-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.realQuadraticTwo_numberField`](../../Masullo/AppendixB/CohomologyDetection.lean#L1379) | No gap found |
| [`AppendixB.realQuadraticTwo_degree`](../../Masullo/AppendixB/CohomologyDetection.lean#L1387) | No gap found |
| [`AppendixB.realQuadraticTwo_classGroup_and_narrowClassGroup_trivial`](../../Masullo/AppendixB/CohomologyDetection.lean#L1529) | No gap found |
| [`AppendixB.realQuadraticTwo_etaleCoh_directSum_tateTwist`](../../Masullo/AppendixB/CohomologyDetection.lean#L1588) | No gap found |
| [`AppendixB.realQuadraticTwo_surface_bettiH2_spanned_by_divisors`](../../Masullo/AppendixB/CohomologyDetection.lean#L1619) | No gap found |
| [`AppendixB.surface_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2048) | Open here |
| [`AppendixB.CohomologyRealization.cycleMapBetti_transfer`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L851) | No gap found |

<a id="lean-r-b-4-2-3"></a>
### [B.4.2.3](B.md#r-b-4-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.cmEllipticCurve_discr_and_j`](../../Masullo/AppendixB/CohomologyCMExample.lean#L31) | No gap found |
| [`AppendixB.cmThreeTorsionField_numberField`](../../Masullo/AppendixB/CohomologyCMExample.lean#L111) | No gap found |
| [`AppendixB.cmThreeTorsionField_containsCMSubfield`](../../Masullo/AppendixB/CohomologyCMExample.lean#L151) | No gap found |
| [`AppendixB.cmSurfaceIntersectionMatrix_det`](../../Masullo/AppendixB/CohomologyCMExample.lean#L198) | No gap found |
| [`AppendixB.periodicField_le_maxAbelian`](../../Masullo/AppendixB/CohomologyDetection.lean#L820) | No gap found |
| [`AppendixB.cmEllipticSquare_fullLambda_nonDiagonal_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L1669) | Open here |
| [`AppendixB.periodicField_le_product_of_invariantSection`](../../Masullo/AppendixB/CohomologyDetection.lean#L1745) | No gap found |
| [`AppendixB.product_realizes_questionQ4_of_invariantSection`](../../Masullo/AppendixB/CohomologyDetection.lean#L1798) | No gap found |
| [`AppendixB.product_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2411) | No gap found |
| [`AppendixB.exists_fullLambdaProductStructure`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L271) | No gap found |
