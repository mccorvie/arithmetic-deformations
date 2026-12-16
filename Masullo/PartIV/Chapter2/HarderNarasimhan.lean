module

public import Masullo.PartIV.Chapter2.SubobjectCancellation
public import Masullo.PartIV.Chapter2.HN.DegreeMaximum
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Masullo.PartIV.Chapter2.HarderNarasimhan_Imports

/-! Complete, Part IV, Chapter 2, §IV.2.3.3 ("The slope filtration"), pp. 417–418, together with
the intrinsic determinant shtuka (`detShtuka`) and Example IV.2.3.3.2 ("Two slopes and one
determinant").

This module completes the formalization of §IV.2.3 ("Degrees and slopes", pp. 416–418) by
connecting `Masullo.PartIV.Chapter2.SubobjectCancellation` directly to the proved pillar
`Masullo.PartIV.Chapter2.HN.DegreeMaximum` and `TauCeti.Order.HarderNarasimhan.Basic`:
* Semistability (`IsSemistableWith`, `IsSemistable`), the rank-1 semistability theorem, and the
  `TauCeti.RankDegree (StableSubspace X) ℝ` instance `hnRankDegree` built directly from
  `SubobjectCancellation.subspaceDegreeWith_supermodular`.
* Attainment of degree maxima (`hnRankDegree_degreeMaxAttained`, connecting to
  `HN.divisorDegree_pole_bounds`, `HN.finite_range_weighted_sum_of_bounded`, and
  `HN.degreeMaxAttained_of_finite_degree_image`).
* Theorem IV.2.3.3.1 (`sht:HN`, pp. 417–418) — all clauses:
  - Existence and uniqueness of the Harder–Narasimhan filtration `0 = W_0 ⊂ W_1 ⊂ ⋯ ⊂ W_s = W`
    (eq. (IV.2.3.3.1) `sht:filtration`), proved directly from `hnRankDegree_degreeMaxAttained`
    and `TauCeti.RankDegree.DegreeMaxAttained.existsUnique_isHNSeries`.
  - Equivalence between paper semistability and `TauCeti.RankDegree.Semistable`.
  - Naturality / preservation by shtuka isomorphisms (`hnFiltration_map_equiv`) and preservation
    of every step by automorphisms (`hnFiltration_aut_fixed`, p. 418).
  - The Harder–Narasimhan polygon (`seriesPolygon`, `hnPolygon`) with vertex evaluation
    (`hnPolygon_vertex`), concavity (`hnPolygon_concave`), majorization of all stable subspaces
    (`hnPolygon_majorizes`), and minimality among concave majorants
    (`hnPolygon_le_of_concave_majorant`), jointly characterizing the upper concave envelope of
    `{(dim U, deg U) | U stable}`.
* Intrinsic determinant shtuka `detShtuka` via `⋀[S_R]^r M` and `exteriorPower.baseChangeEquiv`.
* Example IV.2.3.3.2 ("Two slopes and one determinant", p. 418): the rank-2 shtuka
  `twoSlopeShtuka` with `diag(z^{-a}, z^a)` at a chosen `(w₀, j₀ + 1)` and identity elsewhere,
  its finite support, stability and degrees of the two coordinate lines, explicit 2-step
  Harder–Narasimhan filtration with slopes `a · wt(w₀)` and `-a · wt(w₀)` (specializing to
  `± a · log |B / w₀|`), and triviality of `detShtuka` for every `a : ℤ`.
* Two zero-local-sorry non-vacuity witnesses: an axiom-clean (zero transitive `sorry`) witness
  `seriesPolygon_nonvacuity_witness` verifying the upper concave envelope characterization of
  `seriesPolygon`, and a joint-hypothesis non-vacuity witness `harderNarasimhan_nonvacuity_witness`
  over `F = H = ℚ`.
* A joint arithmetic witness `cancellation_nonvacuity` for the local invariants and cancellation
  at two successive divisors over `2`.

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `G : IntegralModel c`,
`hfin : HasFiniteSupport X`, `hwt : ∀ w, 0 ≤ wt w`) are passed explicitly rather than via
proposition-typed `variable` binders. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Semistability and Theorem IV.2.3.3.1 (`sht:HN`, Harder–Narasimhan filtration) -/

section SlopeFiltration

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete IV.2.3.3, p. 417. A nonzero shtuka with finite support and nonnegative place
weights `wt` is semistable if `μ(U) ≤ μ(W)` for every nonzero stable subspace `U ⊆ W`. -/
@[expose] def IsSemistableWith {G : IntegralModel c} {r : ℕ}
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (X : Shtuka G (𝓞 F) r) : Prop :=
  HasFiniteSupport X ∧ (∀ w, 0 ≤ wt w) ∧ 0 < r ∧
    ∀ U : StableSubspace X, U ≠ ⊥ →
      rawSubspaceSlopeWith wt X U.toSubmodule ≤ rawSubspaceSlopeWith wt X ⊤

/-- Paper: Complete IV.2.3.3, p. 417. Semistability for the canonical weight
`w ↦ log |B / w|` of (IV.2.3.1.2). -/
@[expose] def IsSemistable {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) : Prop :=
  IsSemistableWith canonicalWeight X

/-- Paper: Complete Example IV.2.3.3.2, p. 418 ("each line has rank one and is semistable").
Every rank-1 shtuka with finite support is semistable for nonnegative place weights. -/
theorem isSemistableWith_of_rank_one {G : IntegralModel c} (X : Shtuka G (𝓞 F) 1)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ)
    (hwt : ∀ w, 0 ≤ wt w) : IsSemistableWith wt X := by
  refine ⟨hfin, hwt, Nat.one_pos, fun U hU => ?_⟩
  have : Module.Finite (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) :=
    genericSpace_finite X
  have hrk : Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) = 1 :=
    finrank_genericSpace X
  have hne : U.toSubmodule ≠ ⊥ := fun h => hU (StableSubspace.ext h)
  have hpos : 0 < Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U.toSubmodule := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne bot_le hne.symm)
    simpa using hlt
  have hle : Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U.toSubmodule ≤ 1 :=
    (Submodule.finrank_le U.toSubmodule).trans hrk.le
  have heq : U.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  rw [heq]

/-- Paper: Complete IV.2.3.3, p. 417. The `TauCeti.RankDegree` structure on the lattice
`StableSubspace X` of stable `K`-subspaces of `W = M ⊗_S K`, with rank `dim_K U` and degree
`rawSubspaceDegreeWith wt X U` (supermodular by Lemma IV.2.3.2.1, `subspaceDegreeWith_supermodular`). -/
@[expose] def hnRankDegree {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    TauCeti.RankDegree (StableSubspace X) ℝ where
  rank U := Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U.toSubmodule
  degree U := rawSubspaceDegreeWith wt X U.toSubmodule
  rank_strictMono := fun U V hUV => by
    have : Module.Finite (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) :=
      genericSpace_finite X
    exact Submodule.finrank_lt_finrank_of_lt hUV
  rank_sup_add_rank_inf := fun U V => by
    have : Module.Finite (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X) :=
      genericSpace_finite X
    exact Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule V.toSubmodule
  isSubmodular_neg_degree := (TauCeti.isSubmodular_def _).2 fun U V => by
    have hsup := subspaceDegreeWith_supermodular X hfin wt hwt U.isStable V.isStable
    change -rawSubspaceDegreeWith wt X (U.toSubmodule ⊔ V.toSubmodule) +
        -rawSubspaceDegreeWith wt X (U.toSubmodule ⊓ V.toSubmodule) ≤
      -rawSubspaceDegreeWith wt X U.toSubmodule + -rawSubspaceDegreeWith wt X V.toSubmodule
    linarith

section HNRankDegreeLemmas

/-- Characterizing equation for the rank of `hnRankDegree`. -/
private theorem hn_rank_eq {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (U : StableSubspace X) :
    (hnRankDegree X hfin wt hwt).rank U =
      Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U.toSubmodule :=
  rfl

/-- Characterizing equation for the degree of `hnRankDegree`. -/
private theorem hn_degree_eq {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (U : StableSubspace X) :
    (hnRankDegree X hfin wt hwt).degree U = rawSubspaceDegreeWith wt X U.toSubmodule :=
  rfl

/-- The bottom stable subspace has the zero submodule as its carrier. -/
private theorem hn_bot_toSubmodule {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    (⊥ : StableSubspace X).toSubmodule = (⊥ : Submodule (FractionRing (GlobalDisc F H (𝓞 F)))
      (GenericSpace X)) :=
  rfl

/-- The top stable subspace has the full generic space as its carrier. -/
private theorem hn_top_toSubmodule {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r) :
    (⊤ : StableSubspace X).toSubmodule = (⊤ : Submodule (FractionRing (GlobalDisc F H (𝓞 F)))
      (GenericSpace X)) :=
  rfl

/-- The zero subspace has zero weighted degree. -/
private theorem rawSubspaceDegreeWith_bot {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) :
    rawSubspaceDegreeWith wt X (⊥ : Submodule (FractionRing (GlobalDisc F H (𝓞 F)))
      (GenericSpace X)) = 0 := by
  rw [rawSubspaceDegreeWith]
  have hz : ∀ w : HeightOneSpectrum (𝓞 H),
      wt w * ((∑ᶠ j : ℕ, rawSubspaceLocalDegree X
        (⊥ : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
        (liesOver_placeBelow F H w) j : ℤ) : ℝ) = 0 := by
    intro w
    have : ∀ j : ℕ, rawSubspaceLocalDegree X
        (⊥ : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
        (liesOver_placeBelow F H w) j = 0 :=
      fun j => subspaceLocalDegree_bot X (liesOver_placeBelow F H w) j
    simp only [this, finsum_zero, Int.cast_zero, mul_zero]
  simp only [hz, finsum_zero]

end HNRankDegreeLemmas

section DegreeRange

/-- Transport the source lattice across the comparison. Stability identifies its generic
subspace with the target subspace, so the degree can be computed by intersecting both lattices
with the same subspace in the target. -/
private theorem hn_pullback_degree {O S K E V W : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Field E] [Algebra S E] [IsFractionRing S E]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    [AddCommGroup W] [Module S W] [Module E W] [IsScalarTower S E W]
    (d : O →+* S) (f : K →+* E) (hf : f.comp (algebraMap O K) = (algebraMap S E).comp d)
    {z : O} (hz : Irreducible z) (hd : Irreducible (d z))
    (a : PullbackModule f V ≃ₗ[E] W) (A : Submodule O V) (B : Submodule S W)
    (U : Submodule K V) (T : Submodule E W)
    (h : (baseChangePullbackSubmodule f U).map a.toLinearMap = T) :
    pullbackDivisorDegree d f hf a A B U T =
      HN.relativeDegree (HN.saturated
        (Submodule.span S (Set.range fun x : A => a (PullbackModule.tmul f 1 x.val))) T)
        (HN.saturated B T) := by
  let : Algebra O S := d.toAlgebra
  let : Algebra K E := f.toAlgebra
  let : Algebra O E := ((algebraMap S E).comp d).toAlgebra
  let : IsScalarTower O S E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq' hf.symm
  let : Module.Flat O S := HN.flat_of_uniformizer hz hd
  let e : E ⊗[K] V ≃ₗ[E] PullbackModule f V := LinearEquiv.refl E (E ⊗[K] V)
  have hU : (U.baseChange E).map (e.trans a).toLinearMap = T := by
    rw [Submodule.baseChange_eq_span, Submodule.map_coe, Submodule.map_span, Set.image_image]
    rw [baseChangePullbackSubmodule, Submodule.map_span, Set.image_image] at h
    simp only [PullbackModule.toBase_apply] at h
    exact h
  have hA : (HN.latticeBaseChange S K E A).map ((e.trans a).toLinearMap.restrictScalars S) =
      Submodule.span S (Set.range fun x : A => a (PullbackModule.tmul f 1 x.val)) := by
    rw [HN.latticeBaseChange_eq, Set.image_eq_range, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [pullbackDivisorDegree, HN.divisorDegree_eq, HN.localDegree_eq, HN.map_saturated, hU, hA]

private theorem hn_local_degree {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (h : IsStableAt X U v w hw j) :
    letI := divisionDisc_isDomain G hw (j + 1)
    letI := divisionDisc_isDiscreteValuationRing G hw (j + 1)
    letI := puncturedDivisionDiscField G hw (j + 1)
    letI := puncturedDivisionDisc_isFractionRing G hw (j + 1)
    let T := inducedPuncturedSubspace X U hw (j + 1)
    rawSubspaceLocalDegree X U hw j = HN.relativeDegree
      (HN.saturated ((frobAmbientLattice X hw j).map
        ((X.edge v w hw j).toLinearMap.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1)))) T)
      (HN.saturated (ambientLattice X v w (j + 1)) T) := by
  let := divisionDisc_isDomain G hw j
  let := divisionDisc_isDiscreteValuationRing G hw j
  let := puncturedDivisionDiscField G hw j
  let := puncturedDivisionDisc_isFractionRing G hw j
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  intro T
  rw [frobAmbientLattice, Submodule.map_span, ← Set.range_comp]
  exact hn_pullback_degree _ _ (puncturedDiscFrob_comp_algebraMap G (𝓞 F)
    (canonicalLocalGround g hw) j) (divisionFactorDisc_irreducible G hw j)
    ((divisionDiscFrob_uniformizer_associated G hw j).irreducible_iff.mpr
      (divisionFactorDisc_irreducible G hw (j + 1))) (X.edge v w hw j)
    (ambientLattice X v w j) (ambientLattice X v w (j + 1))
    (inducedPuncturedSubspace X U hw j) T h

/-- The quotient of the intersections of A and B with U injects into the image of A
modulo B. Applying the bound in both orders gives an interval independent of U. -/
private theorem hn_colength_le {O K V : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (A B : Submodule O V) [A.IsFullLattice K] [B.IsFullLattice K] (U : Submodule K V) :
    (HN.colength (HN.saturated A U) (HN.saturated B U)).toNat ≤ (HN.colength A B).toNat := by
  apply ENat.toNat_le_toNat _ (HN.colength_full K A B)
  have he : (HN.saturated B U).comap (HN.saturated A U).subtype =
      B.comap (HN.saturated A U).subtype := by
    rw [HN.saturated_eq B, Submodule.comap_inf, inf_eq_left]
    exact fun x _ => (show HN.saturated A U ≤ U.restrictScalars O by
      rw [HN.saturated_eq]; exact inf_le_right) x.property
  rw [HN.colength_eq, he, HN.colength_eq]
  exact TauCeti.length_quotient_comap_subtype_mono
    (show HN.saturated A U ≤ A by rw [HN.saturated_eq]; exact inf_le_left) B

private theorem hn_local_range {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (Set.range fun U : StableSubspace X => rawSubspaceLocalDegree X U.toSubmodule hw j).Finite := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let A := (frobAmbientLattice X hw j).map
    ((X.edge v w hw j).toLinearMap.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1)))
  let B := ambientLattice X v w (j + 1)
  let := frobAmbientLattice_isFullLattice X hw j
  let := Submodule.isFullLattice_map (frobAmbientLattice X hw j)
    (X.edge v w hw j).toLinearMap (X.edge v w hw j).surjective
  let := ambientLattice_isFullLattice X hw (j + 1)
  refine (Set.finite_Icc (-(HN.colength B A).toNat : ℤ) ((HN.colength A B).toNat : ℤ)).subset ?_
  rintro _ ⟨U, rfl⟩
  dsimp only
  rw [hn_local_degree X hw j (U.isStable v w hw j), HN.relativeDegree_eq, Set.mem_Icc]
  have h₁ := hn_colength_le A B (inducedPuncturedSubspace X U.toSubmodule hw (j + 1))
  have h₂ := hn_colength_le B A (inducedPuncturedSubspace X U.toSubmodule hw (j + 1))
  constructor
  · rw [sub_eq_add_neg]
    exact (neg_le_neg (Int.ofNat_le.mpr h₂)).trans (le_add_of_nonneg_left (Int.natCast_nonneg _))
  · exact (sub_le_self _ (Int.natCast_nonneg _)).trans (Int.ofNat_le.mpr h₁)

private theorem hn_finsum_range {ι Z R : Type*} [AddCommMonoid R] (s : Set ι) (hs : s.Finite)
    (d : Z → ι → R) (hd : ∀ i, (Set.range fun x => d x i).Finite)
    (hz : ∀ x, Function.support (d x) ⊆ s) :
    (Set.range fun x => ∑ᶠ i, d x i).Finite := by
  classical
  have hsum (t : Finset ι) : (Set.range fun x => ∑ i ∈ t, d x i).Finite := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Set.finite_singleton (0 : R)).subset (by rintro _ ⟨x, rfl⟩; rfl)
    | @insert i t hi ih =>
      refine ((hd i).image2 (· + ·) ih).subset ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, (Finset.sum_insert hi).symm⟩
  refine (hsum hs.toFinset).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (finsum_eq_sum_of_support_subset _ (by rw [hs.coe_toFinset]; exact hz x)).symm⟩

/-- Project the finite modification set onto places and levels. The inner and outer
sums then have fixed finite supports, even when some weights are negative. -/
private theorem hn_degree_range {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) :
    (Set.range fun U : StableSubspace X => rawSubspaceDegreeWith wt X U.toSubmodule).Finite := by
  let d (U : StableSubspace X) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :=
    rawSubspaceLocalDegree X U.toSubmodule (liesOver_placeBelow F H w) j
  have hz (U : StableSubspace X) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
      (h : d U w j ≠ 0) : (w, j) ∈ {p : HeightOneSpectrum (𝓞 H) × ℕ |
        ¬ IdentifiesLattices X (placeBelow F H p.1) p.1 (liesOver_placeBelow F H p.1) p.2} :=
    fun hi => h (subspaceLocalDegree_eq_zero_of_identifiesLattices X (liesOver_placeBelow F H w)
      j (U.isStable _ _ _ j) hi)
  refine hn_finsum_range _ (hfin.image Prod.fst)
    (fun U w => wt w * ((∑ᶠ j, d U w j : ℤ) : ℝ)) ?_ ?_
  · intro w
    have hf := hn_finsum_range _ (hfin.image Prod.snd) (fun U => d U w)
      (hn_local_range X (liesOver_placeBelow F H w)) (fun U j hj => ⟨_, hz U w j hj, rfl⟩)
    exact (hf.image (fun n : ℤ => wt w * (n : ℝ))).subset
      (by rintro _ ⟨U, rfl⟩; exact ⟨_, ⟨U, rfl⟩, rfl⟩)
  · intro U w hw
    by_contra h
    have hzero (j : ℕ) : d U w j = 0 := by
      by_contra hj
      exact h ⟨_, hz U w j hj, rfl⟩
    exact hw (by simp only [hzero, finsum_zero, Int.cast_zero, mul_zero])

end DegreeRange

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), proof, p. 417. Only finitely many slopes of
nonzero stable subspaces occur when the shtuka has finite support. -/
theorem subspaceSlopeWith_finite_range {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) :
    Set.Finite (Set.range fun U : { U : StableSubspace X // U.toSubmodule ≠ ⊥ } =>
      subspaceSlopeWith wt X U.val.toSubmodule hfin U.val.isStable U.property) := by
  let := genericSpace_finite X
  refine ((hn_degree_range X hfin wt).image2 (fun (d : ℝ) (n : ℕ) => d / n) (Set.finite_Iic r)).subset ?_
  rintro _ ⟨U, rfl⟩
  exact ⟨_, ⟨U.val, rfl⟩, _, (Submodule.finrank_le U.val.toSubmodule).trans
    (finrank_genericSpace X).le, rfl⟩

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), proof, p. 417. Under the finite-support
hypothesis, degree attains its maximum on every nonempty rank slice of every interval of stable
subspaces (via `HN.degreeMaxAttained_of_finite_degree_image`). -/
theorem hnRankDegree_degreeMaxAttained {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    (hnRankDegree X hfin wt hwt).DegreeMaxAttained := by
  apply HN.degreeMaxAttained_of_finite_degree_image
  intro a b n
  refine (hn_degree_range X hfin wt).subset ?_
  rintro _ ⟨U, _, rfl⟩
  exact ⟨U, (hn_degree_eq X hfin wt hwt U).symm⟩

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), (IV.2.3.3.1) (`sht:filtration`), p. 417.
The canonical Harder–Narasimhan filtration `0 = W_0 ⊂ W_1 ⊂ ⋯ ⊂ W_s = W` of `W = M ⊗_S K`. -/
def hnFiltration {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    LTSeries (StableSubspace X) :=
  (hnRankDegree_degreeMaxAttained X hfin wt hwt).hnSeries (bot_le : (⊥ : StableSubspace X) ≤ ⊤)

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), (IV.2.3.3.1) (`sht:filtration`), p. 417.
Under the finite-support hypothesis of Definition IV.2.3.1.1, the generic space `W` with its
comparisons and saturated lattices has a unique stable filtration `0 = W_0 ⊂ W_1 ⊂ ⋯ ⊂ W_s = W`
whose nonzero successive quotients are semistable with strictly decreasing slopes (directly via
`TauCeti.RankDegree.DegreeMaxAttained.existsUnique_isHNSeries`). -/
theorem existsUnique_hnFiltration {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    ∃! p : LTSeries (StableSubspace X),
      p.head = ⊥ ∧ p.last = ⊤ ∧ (hnRankDegree X hfin wt hwt).IsHNSeries p :=
  (hnRankDegree_degreeMaxAttained X hfin wt hwt).existsUnique_isHNSeries
    (bot_le : (⊥ : StableSubspace X) ≤ ⊤)

/-- Characterizing properties of `hnFiltration`: it starts at `0 = ⊥`, ends at `W = ⊤`, and is a
Harder–Narasimhan series for `hnRankDegree`. -/
theorem hnFiltration_spec {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    (hnFiltration X hfin wt hwt).head = ⊥ ∧
      (hnFiltration X hfin wt hwt).last = ⊤ ∧
      (hnRankDegree X hfin wt hwt).IsHNSeries (hnFiltration X hfin wt hwt) := by
  exact ⟨(hnRankDegree_degreeMaxAttained X hfin wt hwt).head_hnSeries
      (bot_le : (⊥ : StableSubspace X) ≤ ⊤),
    (hnRankDegree_degreeMaxAttained X hfin wt hwt).last_hnSeries
      (bot_le : (⊥ : StableSubspace X) ≤ ⊤),
    (hnRankDegree_degreeMaxAttained X hfin wt hwt).isHNSeries_hnSeries
      (bot_le : (⊥ : StableSubspace X) ≤ ⊤)⟩

/-- Paper: Complete IV.2.3.3, p. 417. For a nonzero shtuka `X` (`r > 0`), semistability in the
sense of §IV.2.3.3 (`IsSemistableWith`) agrees with `TauCeti.RankDegree.Semistable ⊥ ⊤` on
`StableSubspace X`. -/
theorem isSemistableWith_iff_rankDegree_semistable {G : IntegralModel c} {r : ℕ}
    (X : Shtuka G (𝓞 F) r) (hr : 0 < r) (hfin : HasFiniteSupport X)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    IsSemistableWith wt X ↔ (hnRankDegree X hfin wt hwt).Semistable ⊥ ⊤ := by
  have hslope : ∀ U : StableSubspace X, (hnRankDegree X hfin wt hwt).slope ⊥ U =
      rawSubspaceSlopeWith wt X U.toSubmodule := by
    intro U
    rw [TauCeti.RankDegree.slope_def, hn_degree_eq, hn_degree_eq, hn_rank_eq, hn_rank_eq,
      hn_bot_toSubmodule, rawSubspaceDegreeWith_bot, finrank_bot, rawSubspaceSlopeWith]
    norm_num
  rw [TauCeti.RankDegree.semistable_iff]
  constructor
  · intro h U hU _
    rw [hslope U, hslope ⊤, hn_top_toSubmodule]
    exact h.2.2.2 U (ne_of_gt hU)
  · intro h
    refine ⟨hfin, hwt, hr, fun U hU => ?_⟩
    have hlt : (⊥ : StableSubspace X) < U := lt_of_le_of_ne bot_le (Ne.symm hU)
    have := h U hlt le_top
    rwa [hslope U, hslope ⊤, hn_top_toSubmodule] at this

end SlopeFiltration

/-! ### Naturality under isomorphisms (Theorem IV.2.3.3.1, p. 417–418) -/

section Naturality

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- The `K`-linear isomorphism `GenericSpace X ≃ₗ[K] GenericSpace Y` induced on generic spaces by
an isomorphism of shtukas `e : ShtukaEquiv X Y`. -/
def ShtukaEquiv.genericEquiv {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y) :
    GenericSpace X ≃ₗ[FractionRing (GlobalDisc F H (𝓞 F))] GenericSpace Y :=
  e.toLinearEquiv.baseChange (GlobalDisc F H (𝓞 F)) (FractionRing (GlobalDisc F H (𝓞 F)))
    X.carrier Y.carrier

/-- Characterizing equation for `ShtukaEquiv.genericEquiv` on pure tensors `k ⊗ m`. -/
theorem ShtukaEquiv.genericEquiv_tmul {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y)
    (k : FractionRing (GlobalDisc F H (𝓞 F))) (m : X.carrier) :
    e.genericEquiv (k ⊗ₜ[GlobalDisc F H (𝓞 F)] m) =
      k ⊗ₜ[GlobalDisc F H (𝓞 F)] e.toLinearEquiv m := by rfl

section TransportSubspaces

private theorem hn_baseChange_map {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : R →+* S) (u : M →ₗ[R] N) (A : Submodule R M) :
    baseChangePullbackSubmodule f (A.map u) =
      (baseChangePullbackSubmodule f A).map (PullbackModule.map f u) := by
  simp only [baseChangePullbackSubmodule, Submodule.map_coe, Submodule.map_span,
    Set.image_image, PullbackModule.toBase_apply, PullbackModule.map_tmul]

private theorem hn_induced_map {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y)
    (U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X))
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    inducedPuncturedSubspace Y (U.map e.genericEquiv.toLinearMap) hw j =
      (inducedPuncturedSubspace X U hw j).map
        (PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j) e.toLinearEquiv.toLinearMap) := by
  let l := PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j) e.toLinearEquiv.toLinearMap
  have h (x : GenericSpace X) :
      genericToPunctured Y hw j (e.genericEquiv x) = l (genericToPunctured X hw j x) := by
    refine TensorProduct.inductionOn (motive := fun y : GenericSpace X =>
      genericToPunctured Y hw j (e.genericEquiv y) = l (genericToPunctured X hw j y)) x ?_ ?_
    · intro k m
      rw [ShtukaEquiv.genericEquiv_tmul, genericToPunctured_tmul, genericToPunctured_tmul]
      exact (PullbackModule.map_tmul _ _ _ _).symm
    · intro x y hx hy
      let f := genericToPunctured X hw j
      let g' := genericToPunctured Y hw j
      exact (congrArg g' (e.genericEquiv.map_add x y)).trans ((g'.map_add _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((l.map_add _ _).symm.trans (congrArg l (f.map_add x y).symm))))
  simp only [inducedPuncturedSubspace, Submodule.map_coe, Submodule.map_span,
    Set.image_image, LinearEquiv.coe_toLinearMap, h, l]

end TransportSubspaces

/-- An isomorphism of shtukas carries stable subspaces of `X` to stable subspaces of `Y`. -/
theorem isStable_map_genericEquiv {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y)
    {U : Submodule (FractionRing (GlobalDisc F H (𝓞 F))) (GenericSpace X)}
    (hU : IsStable X U) :
    IsStable Y (U.map e.genericEquiv.toLinearMap) := by
  intro v w hw j
  have hs := hU v w hw j
  rw [IsStableAt] at hs ⊢
  rw [hn_induced_map e U hw j, hn_induced_map e U hw (j + 1), hn_baseChange_map,
    ← Submodule.map_comp, e.comm, Submodule.map_comp, hs]

/-- The lattice isomorphism `StableSubspace X ≃o StableSubspace Y` induced by an isomorphism of
shtukas `e : ShtukaEquiv X Y`. -/
def ShtukaEquiv.stableSubspaceOrderIso {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y) :
    StableSubspace X ≃o StableSubspace Y where
  toFun U := ⟨U.toSubmodule.map e.genericEquiv.toLinearMap, isStable_map_genericEquiv e U.isStable⟩
  invFun V :=
    ⟨V.toSubmodule.map e.symm.genericEquiv.toLinearMap, isStable_map_genericEquiv e.symm V.isStable⟩
  left_inv U := by
    apply StableSubspace.ext
    change (U.toSubmodule.map e.genericEquiv.toLinearMap).map e.symm.genericEquiv.toLinearMap =
      U.toSubmodule
    rw [← Submodule.map_comp]
    have hcomp : e.symm.genericEquiv.toLinearMap.comp e.genericEquiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change e.symm.genericEquiv (e.genericEquiv x) = x
      unfold ShtukaEquiv.genericEquiv GenericSpace at x ⊢
      refine TensorProduct.inductionOn
        (motive := fun z : FractionRing (GlobalDisc F H (𝓞 F)) ⊗[GlobalDisc F H (𝓞 F)] X.carrier =>
          (e.symm.toLinearEquiv.baseChange (GlobalDisc F H (𝓞 F))
            (FractionRing (GlobalDisc F H (𝓞 F))) Y.carrier X.carrier)
            ((e.toLinearEquiv.baseChange (GlobalDisc F H (𝓞 F))
              (FractionRing (GlobalDisc F H (𝓞 F))) X.carrier Y.carrier) z) = z) x ?_ ?_
      · intro k m
        simp [ShtukaEquiv.symm]
      · intro z₁ z₂ hz₁ hz₂
        rw [map_add, map_add, hz₁, hz₂]
    rw [hcomp, Submodule.map_id]
  right_inv V := by
    apply StableSubspace.ext
    change (V.toSubmodule.map e.symm.genericEquiv.toLinearMap).map e.genericEquiv.toLinearMap =
      V.toSubmodule
    rw [← Submodule.map_comp]
    have hcomp : e.genericEquiv.toLinearMap.comp e.symm.genericEquiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change e.genericEquiv (e.symm.genericEquiv x) = x
      unfold ShtukaEquiv.genericEquiv GenericSpace at x ⊢
      refine TensorProduct.inductionOn
        (motive := fun z : FractionRing (GlobalDisc F H (𝓞 F)) ⊗[GlobalDisc F H (𝓞 F)] Y.carrier =>
          (e.toLinearEquiv.baseChange (GlobalDisc F H (𝓞 F))
            (FractionRing (GlobalDisc F H (𝓞 F))) X.carrier Y.carrier)
            ((e.symm.toLinearEquiv.baseChange (GlobalDisc F H (𝓞 F))
              (FractionRing (GlobalDisc F H (𝓞 F))) Y.carrier X.carrier) z) = z) x ?_ ?_
      · intro k m
        simp [ShtukaEquiv.symm]
      · intro z₁ z₂ hz₁ hz₂
        rw [map_add, map_add, hz₁, hz₂]
    rw [hcomp, Submodule.map_id]
  map_rel_iff' := by
    intro U V
    change U.toSubmodule.map e.genericEquiv.toLinearMap ≤
      V.toSubmodule.map e.genericEquiv.toLinearMap ↔ U.toSubmodule ≤ V.toSubmodule
    exact Submodule.map_le_map_iff_of_injective e.genericEquiv.injective U.toSubmodule V.toSubmodule

/-- Characterizing equation for `ShtukaEquiv.stableSubspaceOrderIso` on underlying submodules. -/
theorem ShtukaEquiv.stableSubspaceOrderIso_toSubmodule {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y)
    (U : StableSubspace X) :
    (e.stableSubspaceOrderIso U).toSubmodule = U.toSubmodule.map e.genericEquiv.toLinearMap := by
  rfl

section TransportDegrees

variable {G : IntegralModel c} {r₁ r₂ : ℕ}
variable {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂}

private theorem hn_ambient_map (e : ShtukaEquiv X Y) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    (ambientLattice X v w j).map
      ((PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j)
        e.toLinearEquiv.toLinearMap).restrictScalars (DivisionDisc G v w (𝓞 F) j)) =
      ambientLattice Y v w j := by
  rw [ambientLattice, ambientLattice, Submodule.map_span, ← Set.range_comp]
  congr 1
  refine Eq.trans ?_ (e.toLinearEquiv.surjective.range_comp
    (PullbackModule.toBase (globalToPuncturedDisc G v w (𝓞 F) j) Y.carrier))
  simp only [Function.comp_def, LinearMap.restrictScalars_apply, PullbackModule.toBase_apply,
    PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap]

private theorem hn_frob_map (e : ShtukaEquiv X Y)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (frobAmbientLattice X hw j).map
      ((PullbackModule.map (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
        (PullbackModule.map (globalToPuncturedDisc G v w (𝓞 F) j)
          e.toLinearEquiv.toLinearMap)).restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1))) =
      frobAmbientLattice Y hw j := by
  let f := puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
  have he (Z : Shtuka G (𝓞 F) r₂) : frobAmbientLattice Z hw j =
      Submodule.span (DivisionDisc G v w (𝓞 F) (j + 1))
        (PullbackModule.tmul f 1 '' (ambientLattice Z v w j : Set _)) := by
    rw [Set.image_eq_range]; rfl
  rw [he, ← hn_ambient_map e, Submodule.map_coe, Set.image_image, Set.image_eq_range,
    frobAmbientLattice, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, LinearMap.restrictScalars_apply, PullbackModule.map_tmul, f]
  rfl

/-- After transporting the two lattices and the induced subspace, both intersections
are images under the same injective map. Their relative degree is unchanged. -/
private theorem hn_local_map (e : ShtukaEquiv X Y) (U : StableSubspace X)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    rawSubspaceLocalDegree Y (e.stableSubspaceOrderIso U).toSubmodule hw j =
      rawSubspaceLocalDegree X U.toSubmodule hw j := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let l := PullbackModule.mapEquiv (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) e.toLinearEquiv
  have hi : Function.Injective
      (l.toLinearMap.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1))) := l.injective
  rw [hn_local_degree Y hw j ((e.stableSubspaceOrderIso U).isStable v w hw j),
    hn_local_degree X hw j (U.isStable v w hw j),
    ← HN.relativeDegree_map hi
      (HN.saturated ((frobAmbientLattice X hw j).map _) _) (HN.saturated (ambientLattice X v w _) _),
    HN.map_saturated, HN.map_saturated, ShtukaEquiv.stableSubspaceOrderIso_toSubmodule,
    hn_induced_map]
  dsimp only [l]
  rw [PullbackModule.mapEquiv_toLinearMap, hn_ambient_map, ← Submodule.map_comp,
    ← LinearMap.restrictScalars_comp, ← e.comm, LinearMap.restrictScalars_comp,
    Submodule.map_comp, hn_frob_map]

private theorem hn_series_map {L M : Type*} [Lattice L] [Lattice M]
    (D : TauCeti.RankDegree L ℝ) (E : TauCeti.RankDegree M ℝ) (e : L ≃o M)
    (hr : ∀ x, E.rank (e x) = D.rank x) (hd : ∀ x, E.degree (e x) = D.degree x)
    {p : LTSeries L} (hp : D.IsHNSeries p) : E.IsHNSeries (p.map e e.strictMono) := by
  have hs (x y : L) : E.slope (e x) (e y) = D.slope x y := by
    rw [TauCeti.RankDegree.slope_def, TauCeti.RankDegree.slope_def, hr, hr, hd, hd]
  constructor
  · intro i
    suffices E.Semistable (e (p i.castSucc)) (e (p i.succ)) from this
    rw [TauCeti.RankDegree.semistable_iff]
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [e.lt_iff_lt, e.le_iff_le, hs, hs]
    have hi := hp.semistable i
    rw [TauCeti.RankDegree.semistable_iff] at hi
    exact hi x
  · intro i j hij
    suffices E.slope (e (p j.castSucc)) (e (p j.succ)) <
        E.slope (e (p i.castSucc)) (e (p i.succ)) from this
    rw [hs, hs]
    exact hp.strictAnti_slope hij

end TransportDegrees

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417 ("It is preserved by isomorphisms.").
Any isomorphism `e : ShtukaEquiv X Y` maps the Harder–Narasimhan filtration of `X` step-by-step
onto the Harder–Narasimhan filtration of `Y`. -/
theorem hnFiltration_map_equiv {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂} (e : ShtukaEquiv X Y)
    (hfinX : HasFiniteSupport X) (hfinY : HasFiniteSupport Y)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    (hnFiltration X hfinX wt hwt).map e.stableSubspaceOrderIso
        e.stableSubspaceOrderIso.strictMono =
      hnFiltration Y hfinY wt hwt := by
  obtain ⟨hx, lx, px⟩ := hnFiltration_spec X hfinX wt hwt
  obtain ⟨hy, ly, py⟩ := hnFiltration_spec Y hfinY wt hwt
  have hr (U : StableSubspace X) :
      (hnRankDegree Y hfinY wt hwt).rank (e.stableSubspaceOrderIso U) =
        (hnRankDegree X hfinX wt hwt).rank U := by
    rw [hn_rank_eq, hn_rank_eq, ShtukaEquiv.stableSubspaceOrderIso_toSubmodule]
    exact (e.genericEquiv.submoduleMap U.toSubmodule).finrank_eq.symm
  have hd (U : StableSubspace X) :
      (hnRankDegree Y hfinY wt hwt).degree (e.stableSubspaceOrderIso U) =
        (hnRankDegree X hfinX wt hwt).degree U := by
    rw [hn_degree_eq, hn_degree_eq, rawSubspaceDegreeWith, rawSubspaceDegreeWith]
    refine finsum_congr fun w => ?_
    rw [finsum_congr (hn_local_map e U (liesOver_placeBelow F H w))]
  apply (hn_series_map _ _ e.stableSubspaceOrderIso hr hd px).eq py
  · rw [LTSeries.head_map, hx, hy, OrderIso.map_bot]
  · rw [LTSeries.last_map, lx, ly, OrderIso.map_top]

/-- Paper: Complete IV.2.3.3, p. 418. Two systems equipped with Harder–Narasimhan flags are
isomorphic as flagged systems exactly when their underlying shtukas are isomorphic. Together
with existence of the flag, this gives the forgetful bijection on isomorphism classes. -/
theorem hnFlags_iso_iff {G : IntegralModel c} {r₁ r₂ : ℕ}
    {X : Shtuka G (𝓞 F) r₁} {Y : Shtuka G (𝓞 F) r₂}
    (hfinX : HasFiniteSupport X) (hfinY : HasFiniteSupport Y)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (p : LTSeries (StableSubspace X)) (q : LTSeries (StableSubspace Y))
    (hp : p.head = ⊥ ∧ p.last = ⊤ ∧ (hnRankDegree X hfinX wt hwt).IsHNSeries p)
    (hq : q.head = ⊥ ∧ q.last = ⊤ ∧ (hnRankDegree Y hfinY wt hwt).IsHNSeries q) :
    (∃ e : ShtukaEquiv X Y, p.map e.stableSubspaceOrderIso e.stableSubspaceOrderIso.strictMono = q) ↔
      Nonempty (ShtukaEquiv X Y) := by
  constructor
  · rintro ⟨e, _⟩
    exact ⟨e⟩
  · rintro ⟨e⟩
    refine ⟨e, ?_⟩
    rw [(existsUnique_hnFiltration X hfinX wt hwt).unique hp (hnFiltration_spec X hfinX wt hwt),
      (existsUnique_hnFiltration Y hfinY wt hwt).unique hq (hnFiltration_spec Y hfinY wt hwt)]
    exact hnFiltration_map_equiv e hfinX hfinY wt hwt

/-- Paper: Complete IV.2.3.3, p. 418 ("Forgetting that flag is bijective on isomorphism classes
and preserves the automorphism groups, by uniqueness."). Every automorphism of `X` preserves each
step of its Harder–Narasimhan filtration. -/
theorem hnFiltration_aut_fixed {G : IntegralModel c} {r : ℕ} {X : Shtuka G (𝓞 F) r}
    (e : ShtukaEquiv X X) (hfin : HasFiniteSupport X)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (i : Fin ((hnFiltration X hfin wt hwt).length + 1)) :
    e.stableSubspaceOrderIso (hnFiltration X hfin wt hwt i) = hnFiltration X hfin wt hwt i := by
  have h := hnFiltration_map_equiv e hfin hfin wt hwt
  have hstep : ∀ (p q : LTSeries (StableSubspace X)) (f : StableSubspace X → StableSubspace X)
      (hf : StrictMono f) (heq : p.map f hf = q) (k : Fin (p.length + 1)),
      f (p k) = q (Fin.cast (by cases heq; rfl) k) := by
    intro p q f hf heq k
    cases heq
    rfl
  exact hstep _ _ _ _ h i

end Naturality

/-! ### The Harder–Narasimhan polygon (Theorem IV.2.3.3.1, p. 417) -/

section Polygon

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417. The piecewise-linear polygon associated
to an `LTSeries p` in a lattice with `TauCeti.RankDegree D`: affine on each rank interval
`[D.rank (p i), D.rank (p (i + 1))]` with slope `D.slope (p i) (p (i + 1))`, interpolating the
vertices `(D.rank (p i), D.degree (p i))`. -/
@[expose] def seriesPolygon {L : Type*} [Lattice L] (D : TauCeti.RankDegree L ℝ)
    (p : LTSeries L) (t : ℝ) : ℝ :=
  D.degree p.head +
    ∑ i : Fin p.length,
      D.slope (p i.castSucc) (p i.succ) *
        max 0 (min t (D.rank (p i.succ) : ℝ) - (D.rank (p i.castSucc) : ℝ))

section SeriesPolygonArith

variable (a b σ : ℕ → ℝ)

private theorem poly_term_eq_of_lt {n : ℕ} (hmono : Monotone a)
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : a k ≤ t) {i : ℕ} (hi : i < k) :
    σ i * max 0 (min t (a (i + 1)) - a i) = b (i + 1) - b i := by
  have h1 : a (i + 1) ≤ t := le_trans (hmono (by omega)) ht
  have h2 : a i ≤ a (i + 1) := hmono (by omega)
  rw [min_eq_right h1, max_eq_right (by linarith)]
  exact hσ i (by omega)

private theorem poly_term_eq_zero_of_ge (hmono : Monotone a)
    {k : ℕ} {t : ℝ} (ht : t ≤ a k) {i : ℕ} (hi : k ≤ i) :
    σ i * max 0 (min t (a (i + 1)) - a i) = 0 := by
  have h1 : t ≤ a i := le_trans ht (hmono hi)
  have h2 : min t (a (i + 1)) - a i ≤ 0 := by
    have := min_le_left t (a (i + 1)); linarith
  rw [max_eq_left h2, mul_zero]

private theorem poly_sum_vertex {n : ℕ} (hmono : Monotone a)
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    {k : ℕ} (hk : k ≤ n) :
    b 0 + ∑ i ∈ Finset.range n, σ i * max 0 (min (a k) (a (i + 1)) - a i) = b k := by
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h1 : ∑ i ∈ Finset.range k, σ i * max 0 (min (a k) (a (i + 1)) - a i)
      = ∑ i ∈ Finset.range k, (b (i + 1) - b i) :=
    Finset.sum_congr rfl fun i hi =>
      poly_term_eq_of_lt a b σ hmono hσ hk le_rfl (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.Ico k n, σ i * max 0 (min (a k) (a (i + 1)) - a i) = 0 :=
    Finset.sum_eq_zero fun i hi =>
      poly_term_eq_zero_of_ge a σ hmono le_rfl (Finset.mem_Ico.mp hi).1
  rw [h1, h2, Finset.sum_range_sub]
  ring

private theorem poly_sum_segment {n : ℕ} (hmono : Monotone a)
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    {k : ℕ} (hk : k < n) {t : ℝ} (ht0 : a k ≤ t) (ht1 : t ≤ a (k + 1)) :
    b 0 + ∑ i ∈ Finset.range n, σ i * max 0 (min t (a (i + 1)) - a i)
      = b k + σ k * (t - a k) := by
  rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ n by omega)]
  have h1 : ∑ i ∈ Finset.range k, σ i * max 0 (min t (a (i + 1)) - a i)
      = ∑ i ∈ Finset.range k, (b (i + 1) - b i) :=
    Finset.sum_congr rfl fun i hi =>
      poly_term_eq_of_lt a b σ hmono hσ (le_of_lt hk) ht0 (Finset.mem_range.mp hi)
  have hIco : ∑ i ∈ Finset.Ico k n, σ i * max 0 (min t (a (i + 1)) - a i)
      = σ k * (t - a k) := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)]
    · rw [min_eq_left ht1, max_eq_right (by linarith)]
    · intro i hi hik
      exact poly_term_eq_zero_of_ge a σ hmono ht1
        (by have := (Finset.mem_Ico.mp hi).1; omega)
  rw [h1, hIco, Finset.sum_range_sub]
  ring

private theorem poly_affine_mono {n : ℕ}
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    (hanti : ∀ i j, i ≤ j → j < n → σ j ≤ σ i) (hmono : Monotone a) {t : ℝ} :
    ∀ j, j < n → ∀ i, i ≤ j → t ≤ a (i + 1) →
      b i + σ i * (t - a i) ≤ b j + σ j * (t - a j) := by
  intro j
  induction j with
  | zero =>
    intro _ i hi _
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    intro hj i hi ht
    rcases Nat.lt_or_ge i (j + 1) with hij | hij
    · have hstep : b j + σ j * (t - a j) ≤ b (j + 1) + σ (j + 1) * (t - a (j + 1)) := by
        have hs := hσ j (by omega)
        have hle : t ≤ a (j + 1) := le_trans ht (hmono (by omega))
        have hmul : σ j * (t - a (j + 1)) ≤ σ (j + 1) * (t - a (j + 1)) :=
          mul_le_mul_of_nonpos_right (hanti j (j + 1) (by omega) hj) (by linarith)
        nlinarith [hmul, hs]
      exact le_trans (ih (by omega) i (by omega) ht) hstep
    · have : i = j + 1 := by omega
      subst this
      exact le_rfl

private theorem poly_affine_anti {n : ℕ}
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    (hanti : ∀ i j, i ≤ j → j < n → σ j ≤ σ i) (hmono : Monotone a) {t : ℝ} :
    ∀ i, i < n → ∀ j, j ≤ i → a i ≤ t →
      b i + σ i * (t - a i) ≤ b j + σ j * (t - a j) := by
  intro i
  induction i with
  | zero =>
    intro _ j hj _
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ i ih =>
    intro hi j hj ht
    rcases Nat.lt_or_ge j (i + 1) with hij | hij
    · have hstep : b (i + 1) + σ (i + 1) * (t - a (i + 1)) ≤ b i + σ i * (t - a i) := by
        have hs := hσ i (by omega)
        have hmul : σ (i + 1) * (t - a (i + 1)) ≤ σ i * (t - a (i + 1)) :=
          mul_le_mul_of_nonneg_right (hanti i (i + 1) (by omega) hi) (by linarith)
        nlinarith [hmul, hs]
      refine le_trans hstep (ih (by omega) j (by omega) ?_)
      exact le_trans (hmono (by omega)) ht
    · have : j = i + 1 := by omega
      subst this
      exact le_rfl

private theorem exists_segment (hmono : Monotone a) :
    ∀ n : ℕ, ∀ {t : ℝ}, a 0 ≤ t → t ≤ a n → 0 < n →
      ∃ k, k < n ∧ a k ≤ t ∧ t ≤ a (k + 1) := by
  intro n
  induction n with
  | zero => intro t _ _ h; omega
  | succ m ih =>
    intro t ht0 htn _
    by_cases hm : t ≤ a m
    · rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact ⟨0, by omega, ht0, htn⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih ht0 hm hmpos
        exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m, by omega, le_of_lt (not_le.mp hm), htn⟩

private theorem poly_le_affine {n : ℕ} (hmono : Monotone a)
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    (hanti : ∀ i j, i ≤ j → j < n → σ j ≤ σ i)
    {t : ℝ} (ht0 : a 0 ≤ t) (htn : t ≤ a n) {i : ℕ} (hi : i < n) :
    b 0 + ∑ l ∈ Finset.range n, σ l * max 0 (min t (a (l + 1)) - a l)
      ≤ b i + σ i * (t - a i) := by
  obtain ⟨k, hk, hk0, hk1⟩ := exists_segment a hmono n ht0 htn (by omega)
  rw [poly_sum_segment a b σ hmono hσ hk hk0 hk1]
  rcases Nat.le_total k i with h | h
  · exact poly_affine_mono a b σ hσ hanti hmono i hi k h hk1
  · exact poly_affine_anti a b σ hσ hanti hmono k hk i h hk0

private theorem poly_concaveOn {n : ℕ} (hmono : Monotone a)
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    (hanti : ∀ i j, i ≤ j → j < n → σ j ≤ σ i) :
    ConcaveOn ℝ (Set.Icc (a 0) (a n))
      (fun t => b 0 + ∑ l ∈ Finset.range n, σ l * max 0 (min t (a (l + 1)) - a l)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using concaveOn_const (b 0) (convex_Icc (a 0) (a 0))
  refine ⟨convex_Icc _ _, fun x hx y hy u v hu hv huv => ?_⟩
  have hz : u • x + v • y ∈ Set.Icc (a 0) (a n) := convex_Icc _ _ hx hy hu hv huv
  simp only [smul_eq_mul] at hz ⊢
  obtain ⟨k, hk, hk0, hk1⟩ := exists_segment a hmono n hz.1 hz.2 hn
  rw [poly_sum_segment a b σ hmono hσ hk hk0 hk1]
  have hx' := poly_le_affine a b σ hmono hσ hanti hx.1 hx.2 hk
  have hy' := poly_le_affine a b σ hmono hσ hanti hy.1 hy.2 hk
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
  refine hcomb.trans (le_of_eq ?_)
  have hv1 : v = 1 - u := by linarith
  rw [hv1]
  ring

private theorem poly_le_of_concave_majorant {n : ℕ} (hmono : Monotone a)
    (hσ : ∀ i, i < n → σ i * (a (i + 1) - a i) = b (i + 1) - b i)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc (a 0) (a n)) f)
    (hmaj : ∀ k, k ≤ n → b k ≤ f (a k))
    {t : ℝ} (ht : t ∈ Set.Icc (a 0) (a n)) :
    b 0 + ∑ l ∈ Finset.range n, σ l * max 0 (min t (a (l + 1)) - a l) ≤ f t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hteq : t = a 0 := le_antisymm ht.2 ht.1
    subst hteq
    simpa using hmaj 0 le_rfl
  obtain ⟨k, hk, hk0, hk1⟩ := exists_segment a hmono n ht.1 ht.2 hn
  rw [poly_sum_segment a b σ hmono hσ hk hk0 hk1]
  have hmemk : a k ∈ Set.Icc (a 0) (a n) := ⟨hmono (by omega), hmono (by omega)⟩
  have hmemk1 : a (k + 1) ∈ Set.Icc (a 0) (a n) := ⟨hmono (by omega), hmono (by omega)⟩
  rcases eq_or_lt_of_le (hk0.trans hk1) with heq | hlt
  · have hteq : t = a k := le_antisymm (heq ▸ hk1) hk0
    subst hteq
    have := hmaj k (by omega)
    simp only [sub_self, mul_zero, add_zero]
    linarith
  · set Δ := a (k + 1) - a k with hΔ
    have hΔpos : 0 < Δ := by rw [hΔ]; linarith
    set u := (a (k + 1) - t) / Δ with hu'
    set v := (t - a k) / Δ with hv'
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hΔpos.le
    have hv0 : 0 ≤ v := div_nonneg (by linarith) hΔpos.le
    have huv : u + v = 1 := by
      rw [hu', hv', ← add_div, show a (k + 1) - t + (t - a k) = Δ by rw [hΔ]; ring]
      exact div_self (ne_of_gt hΔpos)
    have hcomb : u • a k + v • a (k + 1) = t := by
      simp only [smul_eq_mul, hu', hv']
      field_simp
      ring
    have hfc := hf.2 hmemk hmemk1 hu0 hv0 huv
    rw [hcomb] at hfc
    have h1 := hmaj k (by omega)
    have h2 := hmaj (k + 1) (by omega)
    have hs := hσ k hk
    have hsk : σ k * (t - a k) = (b (k + 1) - b k) * v := by
      rw [hv', ← hs, hΔ]
      field_simp
    rw [hsk]
    simp only [smul_eq_mul] at hfc
    have hrw : b k + (b (k + 1) - b k) * v = u * b k + v * b (k + 1) := by
      have hu1 : u = 1 - v := by linarith
      rw [hu1]; ring
    rw [hrw]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 hu0)
      (mul_le_mul_of_nonneg_left h2 hv0)).trans hfc


end SeriesPolygonArith

section SeriesPolygonIndex

variable {L : Type*} [Lattice L]

/-- Index of a natural number in an `LTSeries`, clamped to the last index. -/
private def polyIdx (p : LTSeries L) (i : ℕ) : Fin (p.length + 1) :=
  ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Rank of the `i`-th term of an `LTSeries` (clamped), as a real number. -/
private def polyRank (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) : ℝ :=
  (D.rank (p (polyIdx p i)) : ℝ)

/-- Degree of the `i`-th term of an `LTSeries` (clamped). -/
private def polyDeg (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) : ℝ :=
  D.degree (p (polyIdx p i))

/-- Slope of the `i`-th step of an `LTSeries` (clamped). -/
private def polySlope (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) : ℝ :=
  D.slope (p (polyIdx p i)) (p (polyIdx p (i + 1)))

private theorem polyIdx_def (p : LTSeries L) (i : ℕ) :
    polyIdx p i = ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  rfl

private theorem polyRank_def (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) :
    polyRank D p i = (D.rank (p (polyIdx p i)) : ℝ) :=
  rfl

private theorem polyDeg_def (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) :
    polyDeg D p i = D.degree (p (polyIdx p i)) :=
  rfl

private theorem polySlope_def (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) :
    polySlope D p i = D.slope (p (polyIdx p i)) (p (polyIdx p (i + 1))) :=
  rfl

private theorem polyIdx_val (p : LTSeries L) (i : Fin (p.length + 1)) :
    polyIdx p i.val = i :=
  Fin.ext (by simp [polyIdx_def, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)])

private theorem polyIdx_eq_castSucc (p : LTSeries L) {i : ℕ} (hi : i < p.length) :
    polyIdx p i = Fin.castSucc ⟨i, hi⟩ :=
  Fin.ext (by simp [polyIdx_def, Nat.min_eq_left hi.le])

private theorem polyIdx_eq_succ (p : LTSeries L) {i : ℕ} (hi : i < p.length) :
    polyIdx p (i + 1) = Fin.succ ⟨i, hi⟩ :=
  Fin.ext (by simp [polyIdx_def, Nat.min_eq_left hi])

private theorem polyIdx_mono (p : LTSeries L) : Monotone (polyIdx p) := by
  intro i j hij
  rw [polyIdx_def, polyIdx_def, Fin.mk_le_mk]
  exact min_le_min hij le_rfl

private theorem polyRank_monotone (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) :
    Monotone (polyRank D p) := by
  intro i j hij
  rw [polyRank_def, polyRank_def]
  exact Nat.cast_le.mpr (D.rank_le_rank (p.monotone (polyIdx_mono p hij)))

private theorem polySlope_mul (D : TauCeti.RankDegree L ℝ) (p : LTSeries L) (i : ℕ) :
    polySlope D p i * (polyRank D p (i + 1) - polyRank D p i) =
      polyDeg D p (i + 1) - polyDeg D p i := by
  rw [polySlope_def, polyRank_def, polyRank_def, polyDeg_def, polyDeg_def]
  exact (D.degree_sub_degree_eq_slope_mul (p.monotone (polyIdx_mono p (Nat.le_succ i)))).symm

private theorem polySlope_antitone (D : TauCeti.RankDegree L ℝ) {p : LTSeries L}
    (hp : D.IsHNSeries p) (i j : ℕ) (hij : i ≤ j) (hj : j < p.length) :
    polySlope D p j ≤ polySlope D p i := by
  have hi : i < p.length := lt_of_le_of_lt hij hj
  have ei : polySlope D p i =
      (fun k : Fin p.length => D.slope (p k.castSucc) (p k.succ)) ⟨i, hi⟩ := by
    rw [polySlope_def, polyIdx_eq_castSucc p hi, polyIdx_eq_succ p hi]
  have ej : polySlope D p j =
      (fun k : Fin p.length => D.slope (p k.castSucc) (p k.succ)) ⟨j, hj⟩ := by
    rw [polySlope_def, polyIdx_eq_castSucc p hj, polyIdx_eq_succ p hj]
  rw [ei, ej]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hp.strictAnti_slope (show (⟨i, hi⟩ : Fin p.length) < ⟨j, hj⟩ from hlt)).le

private theorem polyIdx_zero (p : LTSeries L) : polyIdx p 0 = 0 :=
  Fin.ext (by simp [polyIdx_def])

private theorem polyIdx_length (p : LTSeries L) : polyIdx p p.length = Fin.last p.length :=
  Fin.ext (by simp [polyIdx_def])

private theorem poly_head (p : LTSeries L) : p (polyIdx p 0) = p.head := by
  rw [polyIdx_zero]
  rfl

private theorem poly_last (p : LTSeries L) : p (polyIdx p p.length) = p.last := by
  rw [polyIdx_length]
  rfl

/-- Maximal destabilizing bound at the `k`-th step of a Harder–Narasimhan series. -/
private theorem hn_step_bound (D : TauCeti.RankDegree L ℝ) {p : LTSeries L}
    (hp : D.IsHNSeries p) {k : ℕ} (hk : k < p.length) {V : L}
    (hlt : p (polyIdx p k) < V) (hV : V ≤ p.last) :
    D.degree V - polyDeg D p k ≤ polySlope D p k * ((D.rank V : ℝ) - polyRank D p k) := by
  have hmd := hp.isMaxDestabilizing ⟨k, hk⟩
  have hc : p (polyIdx p k) = p (Fin.castSucc ⟨k, hk⟩) := congrArg p (polyIdx_eq_castSucc p hk)
  have hs : polySlope D p k =
      D.slope (p (Fin.castSucc ⟨k, hk⟩)) (p (Fin.succ ⟨k, hk⟩)) := by
    rw [polySlope_def, polyIdx_eq_castSucc p hk, polyIdx_eq_succ p hk]
  rw [hc] at hlt
  rw [polyDeg_def, polyRank_def, hc, hs]
  exact (D.slope_le_iff hlt).1 (hmd.slope_le V hlt hV)

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), proof, p. 417. Every element below the end of a
Harder–Narasimhan series lies below the affine extension of each step. -/
private theorem hn_degree_le_affine (D : TauCeti.RankDegree L ℝ) {p : LTSeries L}
    (hp : D.IsHNSeries p) (hbot : ∀ V : L, V ≤ p.last → p.head ≤ V) :
    ∀ k : ℕ, k < p.length → ∀ V : L, V ≤ p.last →
      D.degree V ≤ polyDeg D p k + polySlope D p k * ((D.rank V : ℝ) - polyRank D p k) := by
  intro k
  induction k with
  | zero =>
    intro hk V hV
    rcases eq_or_lt_of_le (hbot V hV) with heq | hlt
    · rw [polyDeg_def, polyRank_def, poly_head, ← heq, sub_self, mul_zero, add_zero]
    · have hlt' : p (polyIdx p 0) < V := by rw [poly_head]; exact hlt
      have := hn_step_bound D hp hk hlt' hV
      linarith
  | succ k ih =>
    intro hk V hV
    have hkk : k < p.length := by omega
    have hanti := polySlope_antitone D hp k (k + 1) (Nat.le_succ k) hk
    have hmul := polySlope_mul D p k
    have hWlast : p (polyIdx p (k + 1)) ≤ p.last := p.monotone (Fin.le_last _)
    have hshift : ∀ W : L, W ≤ p (polyIdx p (k + 1)) →
        D.degree W ≤ polyDeg D p (k + 1) +
          polySlope D p (k + 1) * ((D.rank W : ℝ) - polyRank D p (k + 1)) := by
      intro W hW
      have hrk : (D.rank W : ℝ) ≤ polyRank D p (k + 1) := by
        rw [polyRank_def]
        exact Nat.cast_le.mpr (D.rank_le_rank hW)
      have hih := ih hkk W (le_trans hW hWlast)
      nlinarith [hanti, hmul, hrk, hih]
    by_cases hle : V ≤ p (polyIdx p (k + 1))
    · exact hshift V hle
    · have hltS : p (polyIdx p (k + 1)) < V ⊔ p (polyIdx p (k + 1)) := right_lt_sup.mpr hle
      have hSle : V ⊔ p (polyIdx p (k + 1)) ≤ p.last := sup_le hV hWlast
      have hstep := hn_step_bound D hp hk hltS hSle
      have hsuper := D.degree_add_degree_le V (p (polyIdx p (k + 1)))
      have hinf := hshift (V ⊓ p (polyIdx p (k + 1))) inf_le_right
      have hmod := D.cast_rank_sup_add_cast_rank_inf V (p (polyIdx p (k + 1)))
      have hrankW : (D.rank (p (polyIdx p (k + 1))) : ℝ) = polyRank D p (k + 1) := by
        rw [polyRank_def]
      have hdegW : D.degree (p (polyIdx p (k + 1))) = polyDeg D p (k + 1) := by
        rw [polyDeg_def]
      have hdist : polySlope D p (k + 1) *
            ((D.rank (V ⊔ p (polyIdx p (k + 1))) : ℝ) - polyRank D p (k + 1)) +
          polySlope D p (k + 1) *
            ((D.rank (V ⊓ p (polyIdx p (k + 1))) : ℝ) - polyRank D p (k + 1)) =
          polySlope D p (k + 1) * ((D.rank V : ℝ) - polyRank D p (k + 1)) := by
        rw [← mul_add]
        congr 1
        linarith [hmod, hrankW]
      linarith [hstep, hsuper, hinf, hdist, hdegW]

private theorem seriesPolygon_eq_sum_range (D : TauCeti.RankDegree L ℝ) (p : LTSeries L)
    (t : ℝ) :
    seriesPolygon D p t = polyDeg D p 0 + ∑ i ∈ Finset.range p.length,
      polySlope D p i * max 0 (min t (polyRank D p (i + 1)) - polyRank D p i) := by
  have hhead : D.degree p.head = polyDeg D p 0 := by
    rw [polyDeg_def]
    exact congrArg (fun x => D.degree (p x)) (polyIdx_val p 0).symm
  have hterm : ∀ i : Fin p.length,
      D.slope (p i.castSucc) (p i.succ) *
          max 0 (min t (D.rank (p i.succ) : ℝ) - (D.rank (p i.castSucc) : ℝ)) =
        polySlope D p i.val * max 0 (min t (polyRank D p (i.val + 1)) - polyRank D p i.val) := by
    intro i
    rw [polySlope_def, polyRank_def, polyRank_def, polyIdx_eq_castSucc p i.isLt,
      polyIdx_eq_succ p i.isLt]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => polySlope D p i * max 0 (min t (polyRank D p (i + 1)) - polyRank D p i)) p.length]
  unfold seriesPolygon
  rw [hhead]
  exact congrArg (fun z : ℝ => polyDeg D p 0 + z) (Finset.sum_congr rfl fun i _ => hterm i)

/-- Vertex evaluation of `seriesPolygon` at the rank of any term of the series. -/
private theorem seriesPolygon_vertex_aux (D : TauCeti.RankDegree L ℝ) (p : LTSeries L)
    (i : Fin (p.length + 1)) :
    seriesPolygon D p (D.rank (p i) : ℝ) = D.degree (p i) := by
  have hi : (D.rank (p i) : ℝ) = polyRank D p i.val := by
    rw [polyRank_def, polyIdx_val]
  have hd : D.degree (p i) = polyDeg D p i.val := by
    rw [polyDeg_def, polyIdx_val]
  rw [hi, hd, seriesPolygon_eq_sum_range]
  exact poly_sum_vertex (polyRank D p) (polyDeg D p) (polySlope D p) (polyRank_monotone D p)
    (fun k _ => polySlope_mul D p k) (Nat.lt_succ_iff.mp i.isLt)

/-- Concavity of `seriesPolygon` for a Harder–Narasimhan series. -/
private theorem seriesPolygon_concaveOn_aux (D : TauCeti.RankDegree L ℝ) {p : LTSeries L}
    (hp : D.IsHNSeries p) :
    ConcaveOn ℝ (Set.Icc (D.rank p.head : ℝ) (D.rank p.last : ℝ)) (seriesPolygon D p) := by
  have h0 : (D.rank p.head : ℝ) = polyRank D p 0 := by
    rw [polyRank_def]
    exact congrArg (fun x => ((D.rank (p x) : ℝ))) (polyIdx_val p 0).symm
  have hn : (D.rank p.last : ℝ) = polyRank D p p.length := by
    rw [polyRank_def]
    exact congrArg (fun x => ((D.rank (p x) : ℝ))) (polyIdx_val p (Fin.last p.length)).symm
  rw [h0, hn]
  have hfun : seriesPolygon D p = fun t => polyDeg D p 0 + ∑ i ∈ Finset.range p.length,
      polySlope D p i * max 0 (min t (polyRank D p (i + 1)) - polyRank D p i) :=
    funext fun t => seriesPolygon_eq_sum_range D p t
  rw [hfun]
  exact poly_concaveOn (polyRank D p) (polyDeg D p) (polySlope D p) (polyRank_monotone D p)
    (fun k _ => polySlope_mul D p k) (polySlope_antitone D hp)

/-- Minimality of `seriesPolygon` among concave majorants of its vertices. -/
private theorem seriesPolygon_le_of_concave_majorant_aux (D : TauCeti.RankDegree L ℝ)
    (p : LTSeries L) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Set.Icc (D.rank p.head : ℝ) (D.rank p.last : ℝ)) f)
    (hmaj : ∀ i : Fin (p.length + 1), D.degree (p i) ≤ f (D.rank (p i) : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (D.rank p.head : ℝ) (D.rank p.last : ℝ)) :
    seriesPolygon D p t ≤ f t := by
  have h0 : (D.rank p.head : ℝ) = polyRank D p 0 := by
    rw [polyRank_def]
    exact congrArg (fun x => ((D.rank (p x) : ℝ))) (polyIdx_val p 0).symm
  have hn : (D.rank p.last : ℝ) = polyRank D p p.length := by
    rw [polyRank_def]
    exact congrArg (fun x => ((D.rank (p x) : ℝ))) (polyIdx_val p (Fin.last p.length)).symm
  rw [h0, hn] at hf ht
  rw [seriesPolygon_eq_sum_range]
  refine poly_le_of_concave_majorant (polyRank D p) (polyDeg D p) (polySlope D p)
    (polyRank_monotone D p) (fun k _ => polySlope_mul D p k) f hf (fun k hk => ?_) ht
  have := hmaj (polyIdx p k)
  rwa [polyDeg_def, polyRank_def]

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417. The polygon of a Harder–Narasimhan
series majorizes every element of the lattice below its end. -/
private theorem seriesPolygon_majorizes_aux (D : TauCeti.RankDegree L ℝ) {p : LTSeries L}
    (hp : D.IsHNSeries p) (hbot : ∀ V : L, V ≤ p.last → p.head ≤ V) (V : L)
    (hV : V ≤ p.last) (hVb : p.head ≤ V) :
    D.degree V ≤ seriesPolygon D p (D.rank V : ℝ) := by
  have h0 : polyRank D p 0 ≤ (D.rank V : ℝ) := by
    rw [polyRank_def, poly_head]
    exact Nat.cast_le.mpr (D.rank_le_rank hVb)
  have hn : (D.rank V : ℝ) ≤ polyRank D p p.length := by
    rw [polyRank_def, poly_last]
    exact Nat.cast_le.mpr (D.rank_le_rank hV)
  rcases Nat.eq_zero_or_pos p.length with hlen | hpos
  · have heq : polyRank D p p.length = polyRank D p 0 := by rw [hlen]
    have hrkV : (D.rank V : ℝ) = polyRank D p 0 := le_antisymm (heq ▸ hn) h0
    rw [polyRank_def, poly_head] at hrkV
    have hle : D.rank V ≤ D.rank p.head := le_of_eq (by exact_mod_cast hrkV)
    have hVeq : p.head = V := D.eq_of_le_of_rank_le hVb hle
    have hv := seriesPolygon_vertex_aux D p (0 : Fin (p.length + 1))
    rw [p.apply_zero, hVeq] at hv
    exact hv.ge
  · obtain ⟨k, hk, hk0, hk1⟩ :=
      exists_segment (polyRank D p) (polyRank_monotone D p) p.length h0 hn hpos
    rw [seriesPolygon_eq_sum_range,
      poly_sum_segment (polyRank D p) (polyDeg D p) (polySlope D p) (polyRank_monotone D p)
        (fun i _ => polySlope_mul D p i) hk hk0 hk1]
    exact hn_degree_le_affine D hp hbot k hk V hV


end SeriesPolygonIndex

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417. The Harder–Narasimhan polygon of a
shtuka `X` with finite support and place weights `wt`: the piecewise-linear function on `[0, r]`
formed from the ranks and degrees of the steps `W_i` of `hnFiltration X`. -/
@[expose] def hnPolygon {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    ℝ → ℝ :=
  seriesPolygon (hnRankDegree X hfin wt hwt) (hnFiltration X hfin wt hwt)

section HNPolygonLemmas

/-- Characterizing equation for `hnPolygon` in terms of `seriesPolygon`. -/
private theorem hnPolygon_eq {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (t : ℝ) :
    hnPolygon X hfin wt hwt t =
      seriesPolygon (hnRankDegree X hfin wt hwt) (hnFiltration X hfin wt hwt) t :=
  rfl

/-- The Harder–Narasimhan filtration starts at rank `0` and ends at rank `r`. -/
private theorem hn_rank_head_last {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    (((hnRankDegree X hfin wt hwt).rank (hnFiltration X hfin wt hwt).head : ℝ)) = 0 ∧
      (((hnRankDegree X hfin wt hwt).rank (hnFiltration X hfin wt hwt).last : ℝ)) = (r : ℝ) := by
  have hhead := (hnFiltration_spec X hfin wt hwt).1
  have hlast := (hnFiltration_spec X hfin wt hwt).2.1
  constructor
  · rw [hhead, hn_rank_eq, hn_bot_toSubmodule, finrank_bot, Nat.cast_zero]
  · rw [hlast, hn_rank_eq, hn_top_toSubmodule, finrank_top, finrank_genericSpace X]

/-- The polygon's domain `[0, r]` is the rank interval of the Harder–Narasimhan filtration. -/
private theorem hn_rank_Icc {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    Set.Icc (((hnRankDegree X hfin wt hwt).rank (hnFiltration X hfin wt hwt).head : ℝ))
        (((hnRankDegree X hfin wt hwt).rank (hnFiltration X hfin wt hwt).last : ℝ)) =
      Set.Icc (0 : ℝ) (r : ℝ) := by
  rw [(hn_rank_head_last X hfin wt hwt).1, (hn_rank_head_last X hfin wt hwt).2]

end HNPolygonLemmas

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417. At each step `W_i` of the
Harder–Narasimhan filtration, `hnPolygon` attains the vertex `(dim W_i, deg W_i)`. -/
theorem hnPolygon_vertex {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (i : Fin ((hnFiltration X hfin wt hwt).length + 1)) :
    hnPolygon X hfin wt hwt
        (Module.finrank (FractionRing (GlobalDisc F H (𝓞 F)))
          (hnFiltration X hfin wt hwt i).toSubmodule : ℝ) =
      rawSubspaceDegreeWith wt X (hnFiltration X hfin wt hwt i).toSubmodule := by
  have h := seriesPolygon_vertex_aux (hnRankDegree X hfin wt hwt) (hnFiltration X hfin wt hwt) i
  rwa [hn_rank_eq, hn_degree_eq, ← hnPolygon_eq] at h

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417 (polygon clause, part 1: concavity).
The Harder–Narasimhan polygon is concave on `[0, r]`. -/
theorem hnPolygon_concave {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (r : ℝ)) (hnPolygon X hfin wt hwt) := by
  have h := seriesPolygon_concaveOn_aux (hnRankDegree X hfin wt hwt)
    (hnFiltration_spec X hfin wt hwt).2.2
  rw [hn_rank_Icc X hfin wt hwt] at h
  have hfun : hnPolygon X hfin wt hwt =
      seriesPolygon (hnRankDegree X hfin wt hwt) (hnFiltration X hfin wt hwt) :=
    funext fun t => hnPolygon_eq X hfin wt hwt t
  rw [hfun]
  exact h

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417 (polygon clause, part 2: upper bound).
Every stable subspace `U` has its point `(dim U, deg U)` on or below the Harder–Narasimhan
polygon. -/
theorem hnPolygon_majorizes {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (U : StableSubspace X) :
    rawSubspaceDegreeWith wt X U.toSubmodule ≤
      hnPolygon X hfin wt hwt
        (Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U.toSubmodule : ℝ) := by
  have hhead := (hnFiltration_spec X hfin wt hwt).1
  have hlast := (hnFiltration_spec X hfin wt hwt).2.1
  have hbot : ∀ V : StableSubspace X, V ≤ (hnFiltration X hfin wt hwt).last →
      (hnFiltration X hfin wt hwt).head ≤ V := by
    intro V _
    rw [hhead]
    exact bot_le
  have hV : U ≤ (hnFiltration X hfin wt hwt).last := by
    rw [hlast]
    exact le_top
  have h := seriesPolygon_majorizes_aux (hnRankDegree X hfin wt hwt)
    (hnFiltration_spec X hfin wt hwt).2.2 hbot U hV (hbot U hV)
  rwa [hn_degree_eq, hn_rank_eq, ← hnPolygon_eq] at h

/-- Paper: Complete Theorem IV.2.3.3.1 (`sht:HN`), p. 417 (polygon clause, part 3: least concave
majorant). Any concave function on `[0, r]` dominating `(dim U, deg U)` for all stable `U` lies on
or above `hnPolygon` on `[0, r]`. Together with `hnPolygon_concave` and `hnPolygon_majorizes`,
this uniquely characterizes `hnPolygon` as the upper concave envelope of `{(dim U, deg U)}`. -/
theorem hnPolygon_le_of_concave_majorant {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (hfin : HasFiniteSupport X) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) (r : ℝ)) f)
    (hmaj : ∀ U : StableSubspace X,
      rawSubspaceDegreeWith wt X U.toSubmodule ≤
        f (Module.finrank (FractionRing (GlobalDisc F H (𝓞 F))) U.toSubmodule : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (r : ℝ)) :
    hnPolygon X hfin wt hwt t ≤ f t := by
  have hIcc := hn_rank_Icc X hfin wt hwt
  rw [hnPolygon_eq]
  refine seriesPolygon_le_of_concave_majorant_aux (hnRankDegree X hfin wt hwt)
    (hnFiltration X hfin wt hwt) f (by rw [hIcc]; exact hf) (fun i => ?_) (by rw [hIcc]; exact ht)
  rw [hn_degree_eq, hn_rank_eq]
  exact hmaj (hnFiltration X hfin wt hwt i)

end Polygon

/-! ### Intrinsic determinant shtuka `det(X) = ⋀^r M` -/

section DeterminantShtuka

section ExteriorHelpers

private def pullbackTensorEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Type*) [AddCommGroup M] [Module R M] :
    letI := f.toAlgebra
    PullbackModule f M ≃ₗ[S] S ⊗[R] M :=
  letI := f.toAlgebra
  LinearEquiv.refl S (S ⊗[R] M)

private def pullbackExteriorPowerEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    PullbackModule f (⋀[R]^n M) ≃ₗ[S] ⋀[S]^n (PullbackModule f M) :=
  letI := f.toAlgebra
  ((pullbackTensorEquiv f (⋀[R]^n M)).trans
    (exteriorPower.baseChangeEquiv R M S n)).trans
    ((pullbackTensorEquiv f M).symm.exteriorPower n)

private def exteriorPowerEdge {R P₀ P₁ : Type*} [CommRing R] [CommRing P₀] [CommRing P₁]
    (i₀ : R →+* P₀) (i₁ : R →+* P₁) (f : P₀ →+* P₁)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ)
    (α : PullbackModule f (PullbackModule i₀ M) ≃ₗ[P₁] PullbackModule i₁ M) :
    PullbackModule f (PullbackModule i₀ (⋀[R]^n M)) ≃ₗ[P₁] PullbackModule i₁ (⋀[R]^n M) :=
  let e1 := PullbackModule.mapEquiv f (pullbackExteriorPowerEquiv i₀ M n)
  let e2 := pullbackExteriorPowerEquiv f (PullbackModule i₀ M) n
  let e3 := α.exteriorPower n
  let e4 := (pullbackExteriorPowerEquiv i₁ M n).symm
  ((e1.trans e2).trans e3).trans e4

end ExteriorHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- The top exterior power `⋀^r M` of a finite projective module of constant rank `r` has constant
stalk rank `1` (including `r = 0`). -/
theorem exteriorPower_rankAtStalk {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] {r : ℕ}
    (hr : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M p = r) (p : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (⋀[A]^r M) p = 1 := by
  have hfin : Module.Finite (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] M) := inferInstance
  have hproj : Module.Projective (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] M) := inferInstance
  have hflat : Module.Flat (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] M) := Module.Flat.of_projective
  have hfree : Module.Free (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] M) := Module.free_of_flat_of_isLocalRing
  have hrk : Module.finrank (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] M) = r := by
    rw [← Module.rankAtStalk_eq_finrank_tensorProduct p]
    exact hr p
  rw [Module.rankAtStalk_eq_finrank_tensorProduct,
    (exteriorPower.baseChangeEquiv A M (Localization.AtPrime p.asIdeal) r).finrank_eq,
    exteriorPower.finrank_eq (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] M) r, hrk, Nat.choose_self]

/-- Paper: Complete IV.2.3.1, p. 416; Example IV.2.3.3.2, p. 418. The intrinsic determinant object
`det(X)` of a rank-`r` shtuka `X` over `R`: global module `⋀[S_R]^r M` of rank `1` equipped with
the induced top exterior power comparison `⋀^r α_{w,j+1}` at every `(v, w, j)`. -/
def detShtuka {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R] {r : ℕ}
    (X : Shtuka G R r) : Shtuka G R 1 where
  carrier := ⋀[GlobalDisc F H R]^r X.carrier
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := exteriorPower_rankAtStalk X.carrier X.rank_eq
  edge v w hw j :=
    exteriorPowerEdge
      (globalToPuncturedDisc G v w R j) (globalToPuncturedDisc G v w R (j + 1))
      (puncturedDiscFrob G R (canonicalLocalGround g hw) j) X.carrier r (X.edge v w hw j)

section DiagonalDegree
open Module Submodule

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]

/-- Use the two integral bases obtained from a field basis and its diagonal rescaling.
The comparison is the identity on the vector space, with the rescaling in its matrix. -/
private theorem hn_scaled_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (u : ι → Kˣ) :
    HN.relativeDegree (span O (Set.range fun i => (u i).val • b i))
      (span O (Set.range b)) = -WithZero.log (Ring.ordFrac O (∏ i, (u i).val)) := by
  let a := b.unitsSMul u
  let e := LinearEquiv.refl K V
  have h := HN.localDegree_eq_neg_ord_det e (a.restrictScalars O) (b.restrictScalars O)
  have hm : LinearMap.toMatrix ((a.restrictScalars O).extendOfIsFullLattice K)
      ((b.restrictScalars O).extendOfIsFullLattice K) e.toLinearMap =
      Matrix.diagonal fun i => (u i).val := by
    ext i k
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_apply,
      Basis.extendOfIsFullLattice_apply, Basis.restrictScalars_apply, Basis.unitsSMul_apply,
      Units.smul_def]
    have hb (l : ι) : ((b.restrictScalars O).extendOfIsFullLattice K) l = b l := by
      rw [Basis.extendOfIsFullLattice_apply, Basis.restrictScalars_apply]
    rw [← hb k, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hi : i = k
    · subst i
      rw [Finsupp.single_eq_same, Matrix.diagonal_apply_eq]
    · rw [Finsupp.single_eq_of_ne hi, Matrix.diagonal_apply_ne _ hi]
  have hid : e.toLinearMap.restrictScalars O = LinearMap.id := rfl
  rw [HN.localDegree_eq, hid, Submodule.map_id, hm, Matrix.det_diagonal] at h
  have ha : (a : ι → V) = fun i => (u i).val • b i :=
    funext fun i => by rw [Basis.unitsSMul_apply, Units.smul_def]
  rw [ha] at h
  exact h

private theorem hn_scaled_line (x : V) (hx : x ≠ 0) (u : Kˣ) :
    HN.relativeDegree (span O {u.val • x}) (span O {x}) =
      -WithZero.log (Ring.ordFrac O u.val) := by
  have h := hn_scaled_degree (O := O) (Basis.singleton Unit K) (fun _ => u)
  have hb : (Basis.singleton Unit K : Unit → K) = fun _ => 1 := funext (Basis.singleton_apply _ _)
  simp only [hb, smul_eq_mul, mul_one, Set.range_const,
    Fintype.prod_unique] at h
  let f := (LinearMap.toSpanSingleton K V x).restrictScalars O
  have hi : Function.Injective f := by
    intro a b hab
    exact smul_left_injective K hx hab
  rw [← HN.relativeDegree_map hi, Submodule.map_span, Submodule.map_span,
    Set.image_singleton, Set.image_singleton] at h
  simpa only [f, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, one_smul] using h

end DiagonalDegree

section LatticeGenerators

private theorem hn_span_generators {A B M N ι : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] (f : M → N)
    (d : A →+* B) (ha : ∀ x y, f (x + y) = f x + f y) (hz : f 0 = 0)
    (hs : ∀ a x, f (a • x) = d a • f x) (b : ι → M) :
    Submodule.span B (f '' (Submodule.span A (Set.range b) : Set M)) =
      Submodule.span B (Set.range fun i => f (b i)) := by
  rw [← Function.comp_def, Set.range_comp]
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  let L := Submodule.span B (f '' Set.range b)
  refine Submodule.span_induction (p := fun x _ => f x ∈ L) ?_ ?_ ?_ ?_ hx
  · exact fun x h => Submodule.subset_span ⟨x, h, rfl⟩
  · rw [hz]; exact L.zero_mem
  · intro x y _ _ hx hy
    rw [ha]; exact L.add_mem hx hy
  · intro a x _ hx
    rw [hs]; exact L.smul_mem _ hx

private theorem hn_ambient_span {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {ι : Type*} (b : ι → X.carrier) (hb : Submodule.span (GlobalDisc F H (𝓞 F)) (Set.range b) = ⊤) :
    ambientLattice X v w j = Submodule.span (DivisionDisc G v w (𝓞 F) j)
      (Set.range fun k => PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 (b k)) := by
  let t := PullbackModule.toBase (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier
  have hs (a : GlobalDisc F H (𝓞 F)) (x : X.carrier) :
      t (a • x) = globalToDivisionDisc G v w (𝓞 F) j a • t x := by
    rw [map_smulₛₗ]
    exact algebraMap_smul (PuncturedDivisionDisc G v w (𝓞 F) j)
      (globalToDivisionDisc G v w (𝓞 F) j a) (t x)
  have h := hn_span_generators t _ t.map_add t.map_zero hs b
  rw [hb, Submodule.top_coe, Set.image_univ] at h
  simp only [t, PullbackModule.toBase_apply] at h
  exact h

private theorem hn_frob_span {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    {ι : Type*} (b : ι → X.carrier) (hb : Submodule.span (GlobalDisc F H (𝓞 F)) (Set.range b) = ⊤) :
    frobAmbientLattice X hw j = Submodule.span (DivisionDisc G v w (𝓞 F) (j + 1))
      (Set.range fun k => PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
        1 (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 (b k))) := by
  let s := canonicalLocalGround g hw
  let E := PuncturedDivisionDisc G v w (𝓞 F) j
  let f := puncturedDiscFrob G (𝓞 F) s j
  let t := PullbackModule.toBase f
    (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier)
  have hs (a : DivisionDisc G v w (𝓞 F) j) (x) :
      t (a • x) = divisionDiscFrob G (𝓞 F) s j a • t x := by
    have ha := RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G (𝓞 F) s j) a
    rw [RingHom.comp_apply, RingHom.comp_apply] at ha
    rw [← algebraMap_smul E, map_smulₛₗ, ha, algebraMap_smul]
  have h := hn_span_generators t _ t.map_add t.map_zero hs
    (fun k => PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 (b k))
  rw [← hn_ambient_span X v w j b hb, Set.image_eq_range] at h
  simp only [t, PullbackModule.toBase_apply] at h
  exact h

end LatticeGenerators

section DeterminantLatticeAux

open exteriorPower

private theorem hn_pullback_wedge {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] (f : R →+* S) (n : ℕ) (m : Fin n → M) :
    pullbackExteriorPowerEquiv f M n (PullbackModule.tmul f 1 (ιMulti R n m)) =
      ιMulti S n (fun i => PullbackModule.tmul f 1 (m i)) := by
  let := f.toAlgebra
  have ht : pullbackTensorEquiv f (⋀[R]^n M) (PullbackModule.tmul f 1 (ιMulti R n m)) =
      (1 : S) ⊗ₜ[R] (ιMulti R n m) := rfl
  rw [pullbackExteriorPowerEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ht,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, LinearEquiv.exteriorPower_apply_ιMulti]
  rfl

private theorem hn_induced_top {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    inducedPuncturedSubspace X ⊤ hw j = ⊤ := by
  let L := inducedPuncturedSubspace X ⊤ hw j
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using PullbackModule.inductionOn with
  | add x y hx hy => exact L.add_mem hx hy
  | tmul q m =>
    have h : PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m ∈ L := by
      refine Submodule.subset_span ⟨(1 : FractionRing (GlobalDisc F H (𝓞 F))) ⊗ₜ[GlobalDisc F H (𝓞 F)] m,
        Submodule.mem_top, ?_⟩
      rw [genericToPunctured_tmul, map_one]
    simpa only [PullbackModule.smul_tmul, mul_one] using L.smul_mem q h

private theorem hn_wedge_basis {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] (i : R →+* S) (k : R →+* T) (f : S →+* T) (n : ℕ)
    (a : PullbackModule f (PullbackModule i M) ≃ₗ[T] PullbackModule k M)
    (b : Module.Basis (Fin n) T (PullbackModule k M)) (m : Fin n → M) :
    let l := (pullbackExteriorPowerEquiv k M n).trans b.exteriorPowerTopEquiv
    l (exteriorPowerEdge i k f M n a (PullbackModule.tmul f 1
      (PullbackModule.tmul i 1 (ιMulti R n m)))) =
        b.det (fun j => a (PullbackModule.tmul f 1 (PullbackModule.tmul i 1 (m j)))) ∧
    l (PullbackModule.tmul k 1 (ιMulti R n m)) =
      b.det (fun j => PullbackModule.tmul k 1 (m j)) := by
  simp only [exteriorPowerEdge, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    PullbackModule.mapEquiv_tmul, hn_pullback_wedge, LinearEquiv.exteriorPower_apply_ιMulti,
    Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Function.comp_def, and_self]

private theorem hn_top_relative {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    localDegreeAt X hw j = HN.relativeDegree
      ((frobAmbientLattice X hw j).map
        ((X.edge v w hw j).toLinearMap.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1))))
      (ambientLattice X v w (j + 1)) := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  rw [← subspaceLocalDegree_top, hn_local_degree X hw j (isStable_top X v w hw j),
    hn_induced_top]
  simp only [HN.saturated_eq, Submodule.restrictScalars_top, inf_top_eq]

end DeterminantLatticeAux

section DeterminantLattice

open Module Submodule exteriorPower

private theorem hn_alt_span {O V N ι : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [AddCommGroup N] [Module O N] {n : ℕ} (f : V [⋀^Fin n]→ₗ[O] N)
    (m : ι → V) (hm : span O (Set.range m) = ⊤) :
    span O (Set.range fun v : Fin n → ι => f (m ∘ v)) =
      LinearMap.range (alternatingMapLinearEquiv f) := by
  rw [← Submodule.map_top, ← ιMulti_span_of_span O n V hm, Submodule.map_span, Set.image_image]
  simp only [alternatingMapLinearEquiv_apply_ιMulti]
  congr 1
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨m ∘ v, fun _ ⟨j, hj⟩ => ⟨v j, hj⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    choose v hv using fun j => (show w j ∈ Set.range m from hw (Set.mem_range_self j))
    exact ⟨v, congrArg f (funext hv)⟩

/-- Wedges of a generating family of a lattice generate the same determinant line
as the wedge of an integral basis. This applies to the images of all global sections even when
the global module has no chosen basis. -/
private theorem hn_det_span {O K V ι : Type*} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V] {n : ℕ}
    (f : V [⋀^Fin n]→ₗ[K] K) (A : Submodule O V) (b : Basis (Fin n) O A)
    (m : ι → V) (hm : A = span O (Set.range m)) :
    span O (Set.range fun v : Fin n → ι => f (m ∘ v)) =
      span O {f (fun i => (b i : V))} := by
  let g : V [⋀^Fin n]→ₗ[O] K := {
    toMultilinearMap := f.toMultilinearMap.restrictScalars O
    map_eq_zero_of_eq' := fun v _ _ h hne => f.map_eq_zero_of_eq v h hne }
  let l := g.compLinearMap A.subtype
  let t : ι → A := fun i => ⟨m i, by rw [hm]; exact subset_span (Set.mem_range_self i)⟩
  have ht : span O (Set.range t) = ⊤ := by
    apply Submodule.map_injective_of_injective A.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, range_subtype]
    exact hm.symm
  have he : span O (Set.range fun v : Fin n → ι => f (m ∘ v)) =
      LinearMap.range (alternatingMapLinearEquiv l) := hn_alt_span l t ht
  rw [he]
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr ⟨ιMulti O n b, ?_⟩)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := b.exists_smul_ιMulti_eq x
    rw [map_smul, alternatingMapLinearEquiv_apply_ιMulti]
    exact mem_span_singleton.mpr ⟨r, rfl⟩
  · rw [alternatingMapLinearEquiv_apply_ιMulti]; rfl

end DeterminantLattice

section DeterminantComparison

open Module Submodule

/-- In the target determinant coordinate, the two lattices are generated by the
determinant of the comparison matrix and by 1. Compute their relative degree on the scalar line. -/
private theorem hn_det_relative {O K V W P Q ι : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    [AddCommGroup W] [Module O W] [Module K W] [IsScalarTower O K W]
    [AddCommGroup P] [Module O P] [Module K P] [IsScalarTower O K P]
    [AddCommGroup Q] [Module O Q] [Module K Q] [IsScalarTower O K Q]
    {n : ℕ} (α : V ≃ₗ[K] W) (β : P ≃ₗ[K] Q)
    (A : Submodule O V) (B : Submodule O W) [A.IsFullLattice K] [B.IsFullLattice K]
    (a : Basis (Fin n) O A) (b : Basis (Fin n) O B)
    (s : ι → V) (t : ι → W) (hs : A = span O (Set.range s)) (ht : B = span O (Set.range t))
    (d : (Fin n → ι) → P) (e : (Fin n → ι) → Q)
    (l : Q ≃ₗ[K] K)
    (hd : ∀ v, l (β (d v)) = (b.extendOfIsFullLattice K).det (α ∘ s ∘ v))
    (he : ∀ v, l (e v) = (b.extendOfIsFullLattice K).det (t ∘ v)) :
    HN.relativeDegree ((span O (Set.range d)).map (β.toLinearMap.restrictScalars O))
      (span O (Set.range e)) = -WithZero.log (Ring.ordFrac O
        (LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
          α.toLinearMap).det) := by
  let c := b.extendOfIsFullLattice K
  let p := a.extendOfIsFullLattice K
  have h₁ := hn_det_span (c.det.compLinearMap α.toLinearMap) A a s hs
  have h₂ := hn_det_span c.det B b t ht
  have hm : c.det (p.map α) = (LinearMap.toMatrix p c α.toLinearMap).det := by
    rw [Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap]
  have hi : Function.Injective (l.toLinearMap.restrictScalars O) := l.injective
  rw [← HN.relativeDegree_map hi, Submodule.map_span, ← Set.range_comp,
    Submodule.map_span, ← Set.range_comp, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    hd, he]
  have h₃ : (fun i => (b i : W)) = c := funext fun i =>
    (Basis.extendOfIsFullLattice_apply K b i).symm
  have h₄ : (fun i => α (a i : V)) = p.map α := funext fun i => by
    rw [Basis.map_apply, Basis.extendOfIsFullLattice_apply]
  simp only [AlternatingMap.compLinearMap_apply, Function.comp_def, LinearEquiv.coe_toLinearMap,
    h₄] at h₁
  simp only [Function.comp_def, h₃, Basis.det_self] at h₂
  rw [h₁, h₂, ← hm]
  have hunit := c.isUnit_det (p.map α)
  simpa only [smul_eq_mul, mul_one, IsUnit.unit_spec] using
    hn_scaled_line (O := O) (1 : K) one_ne_zero hunit.unit

end DeterminantComparison

/-- Paper: Complete IV.2.3.1, (IV.2.3.1.1), p. 416. The determinant shtuka `det(X)` has the same
local degree as `X` at every `(w, j + 1)`. -/
theorem detShtuka_localDegreeAt {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    localDegreeAt (detShtuka X) hw j = localDegreeAt X hw j := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let := frobAmbientLattice_isFullLattice X hw j
  let := ambientLattice_isFullLattice X hw (j + 1)
  obtain ⟨_, a, b, _⟩ := hodgeType_spec X hw j
  let R := GlobalDisc F H (𝓞 F)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let i := globalToPuncturedDisc G v w (𝓞 F) j
  let k := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
  let f := puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
  let l := (pullbackExteriorPowerEquiv k X.carrier r).trans
    (b.extendOfIsFullLattice K).exteriorPowerTopEquiv
  let m : (Fin r → X.carrier) → (detShtuka X).carrier := exteriorPower.ιMulti R r
  have hm : Submodule.span R (Set.range m) = ⊤ := exteriorPower.ιMulti_span R r X.carrier
  have hx : Submodule.span R (Set.range (id : X.carrier → X.carrier)) = ⊤ := by
    rw [Set.range_id, Submodule.span_univ]
  rw [hn_top_relative, hn_frob_span (detShtuka X) hw j m hm,
    hn_ambient_span (detShtuka X) v w (j + 1) m hm, localDegreeAt_eq_neg_ord_det X hw j a b]
  refine hn_det_relative (X.edge v w hw j) (exteriorPowerEdge i k f X.carrier r
    (X.edge v w hw j)) _ _ a b _ _ (hn_frob_span X hw j id hx)
    (hn_ambient_span X v w (j + 1) id hx)
    (fun z => PullbackModule.tmul f 1 (PullbackModule.tmul i 1 (exteriorPower.ιMulti R r z)))
    (fun z => PullbackModule.tmul k 1 (exteriorPower.ιMulti R r z)) l ?_ ?_
  · exact fun z => (hn_wedge_basis i k f r (X.edge v w hw j) (b.extendOfIsFullLattice K) z).1
  · exact fun z => (hn_wedge_basis i k f r (X.edge v w hw j) (b.extendOfIsFullLattice K) z).2

end DeterminantShtuka

/-! ### Example IV.2.3.3.2 ("Two slopes and one determinant", p. 418) -/

section TwoSlopeExample

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

section DiagEdgeHelper

private def diagTwoEdge {P : Type*} [CommRing P] (u₀ u₁ : Pˣ) :
    (Fin 2 → P) ≃ₗ[P] (Fin 2 → P) where
  toFun f i := if i = 0 then (u₀ : P) * f 0 else (u₁ : P) * f 1
  invFun f i := if i = 0 then ((u₀⁻¹ : Pˣ) : P) * f 0 else ((u₁⁻¹ : Pˣ) : P) * f 1
  map_add' f₁ f₂ := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c f := by
    ext i
    fin_cases i <;> simp [smul_eq_mul, mul_left_comm]
  left_inv f := by
    ext i
    fin_cases i <;> simp [← mul_assoc]
  right_inv f := by
    ext i
    fin_cases i <;> simp [← mul_assoc]

end DiagEdgeHelper

/-- Paper: Complete Example IV.2.3.3.2 ("Two slopes and one determinant"), p. 418.
Fix one pair `x = (w₀, j₀ + 1)` with `w₀ ∣ v₀` and parameter `z = d_{v₀, j₀+1}`. On `S^2`
(`Fin 2 → GlobalDisc F H (𝓞 F)`), take `diag(z^{-a}, z^a)` at `x` and the identity in the standard
basis at every other pair. -/
def twoSlopeShtuka (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (_hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ) :
    Shtuka G (𝓞 F) 2 where
  carrier := Fin 2 → GlobalDisc F H (𝓞 F)
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  projective := inferInstance
  rank_eq := globalDisc_pi_rankAtStalk (𝓞 F) 2
  edge v w hw j :=
    letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
    letI := Classical.decEq (HeightOneSpectrum (𝓞 H))
    let s := canonicalLocalGround g hw
    if v = v₀ ∧ w = w₀ ∧ j = j₀ then
      let z : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
        (IsLocalization.Away.algebraMap_isUnit
          (S := PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
          (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit
      let e1 :=
        (PullbackModule.compEquiv (globalToPuncturedDisc G v w (𝓞 F) j)
          (puncturedDiscFrob G (𝓞 F) s j) (Fin 2 → GlobalDisc F H (𝓞 F))).trans
        (PullbackModule.piEquiv
          ((puncturedDiscFrob G (𝓞 F) s j).comp (globalToPuncturedDisc G v w (𝓞 F) j)) 2)
      (e1.trans (diagTwoEdge (z ^ (-a)) (z ^ a))).trans
        (PullbackModule.piEquiv (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) 2).symm
    else
      trivialRankEdge G (𝓞 F) s 2 j

/-- Paper: Complete Example IV.2.3.3.2, p. 418. The `k`-th coordinate line (`k = 0` or `k = 1`)
inside the generic space `W = K ⊗_S S^2` of `twoSlopeShtuka`. -/
def twoSlopeCoordLine (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ)
    (k : Fin 2) :
    Submodule (FractionRing (GlobalDisc F H (𝓞 F)))
      (GenericSpace (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a)) :=
  Submodule.span (FractionRing (GlobalDisc F H (𝓞 F)))
    { (1 : FractionRing (GlobalDisc F H (𝓞 F))) ⊗ₜ[GlobalDisc F H (𝓞 F)]
        (Pi.single k (1 : GlobalDisc F H (𝓞 F)) :
          (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a).carrier) }

/-- Paper: Complete Example IV.2.3.3.2, p. 418. `twoSlopeShtuka` has finite support (at most the
single pair `(w₀, j₀ + 1)` fails `IdentifiesLattices`). -/
theorem twoSlopeShtuka_hasFiniteSupport (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ) :
    HasFiniteSupport (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a) := by
  classical
  refine ((trivialShtuka_hasFiniteSupport G 2).insert (w₀, j₀)).subset ?_
  rintro ⟨w, j⟩ h
  by_cases hp : (w, j) = (w₀, j₀)
  · exact Or.inl hp
  refine Or.inr fun ht => h ?_
  have hn : ¬ (placeBelow F H w = v₀ ∧ w = w₀ ∧ j = j₀) :=
    fun he => hp (Prod.ext he.2.1 he.2.2)
  simpa only [IdentifiesLattices, twoSlopeShtuka, ite_eq_right hn, trivialShtuka] using! ht

section CoordinateAction

private theorem hn_span_image {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} (f : M →ₛₗ[σ] N) (s : Set M) :
    Submodule.span S (f '' (Submodule.span R s : Set M)) = Submodule.span S (f '' s) :=
  le_antisymm (Submodule.span_le.mpr (Submodule.image_span_subset_span f s))
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))

private theorem hn_induced_line {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    (m : X.carrier) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    inducedPuncturedSubspace X (Submodule.span (FractionRing (GlobalDisc F H (𝓞 F)))
      {(1 : FractionRing (GlobalDisc F H (𝓞 F))) ⊗ₜ[GlobalDisc F H (𝓞 F)] m}) hw j =
    Submodule.span (PuncturedDivisionDisc G v w (𝓞 F) j)
      {PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m} := by
  erw [inducedPuncturedSubspace, hn_span_image, Set.image_singleton,
    genericToPunctured_tmul, map_one]

private theorem hn_diag_single {P : Type*} [CommRing P] (u₀ u₁ : Pˣ) (k : Fin 2) :
    diagTwoEdge u₀ u₁ (Pi.single k 1) =
      ((if k = 0 then u₀ else u₁) : Pˣ).val • (Pi.single k (1 : P) : Fin 2 → P) := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [diagTwoEdge]

private def hn_z (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
    (divisionFactorDisc G v w (𝓞 F) (j + 1))).unit

private def hn_exponent (v₀ : HeightOneSpectrum (𝓞 F)) (w₀ : HeightOneSpectrum (𝓞 H))
    (j₀ : ℕ) (a : ℤ) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ) (k : Fin 2) : ℤ :=
  open Classical in
  if v = v₀ ∧ w = w₀ ∧ j = j₀ then (if k = 0 then -a else a) else 0

private theorem hn_pi_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 2) :
    PullbackModule.piEquiv f 2 (PullbackModule.tmul f 1 (Pi.single k 1 : Fin 2 → R)) =
      Pi.single k 1 :=
  (LinearEquiv.eq_symm_apply _).mp (PullbackModule.piEquiv_symm_single f 2 k 1).symm

private theorem hn_free_action {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (h : R →+* T) (k : Fin 2) (u : Tˣ) (a : ℤ) :
    let e := (PullbackModule.compEquiv f g (Fin 2 → R)).trans (PullbackModule.piEquiv (g.comp f) 2)
    let b := (PullbackModule.piEquiv h 2).symm
    let x := PullbackModule.tmul g 1 (PullbackModule.tmul f 1 (Pi.single k 1 : Fin 2 → R))
    let y := PullbackModule.tmul h 1 (Pi.single k 1 : Fin 2 → R)
    ((e.trans (diagTwoEdge (u ^ (-a)) (u ^ a))).trans b) x =
      (u ^ (if k = 0 then -a else a)).val • y ∧ (e.trans b) x = y := by
  simp only [LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, map_one, one_mul,
    hn_pi_single, hn_diag_single, map_smul, PullbackModule.piEquiv_symm_single]
  exact ⟨by split <;> rfl, trivial⟩

private theorem hn_two_edge (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (k : Fin 2) :
    (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a).edge v w hw j
      (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j) 1
        (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1
          (Pi.single k 1 : Fin 2 → GlobalDisc F H (𝓞 F)))) =
      (hn_z G v w j ^ hn_exponent v₀ w₀ j₀ a v w j k).val •
        PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) 1
          (Pi.single k 1 : Fin 2 → GlobalDisc F H (𝓞 F)) := by
  classical
  have he := hn_free_action (globalToPuncturedDisc G v w (𝓞 F) j)
    (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j)
    (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) k (hn_z G v w j) a
  by_cases h : v = v₀ ∧ w = w₀ ∧ j = j₀
  · simp only [twoSlopeShtuka, ite_eq_left h, hn_exponent]
    exact he.1
  · simp only [twoSlopeShtuka, ite_eq_right h, hn_exponent, zpow_zero, Units.val_one, one_smul]
    exact he.2

private theorem hn_line_at {G : IntegralModel c} {r : ℕ} (X : Shtuka G (𝓞 F) r)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (m : X.carrier)
    (u : (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ)
    (he : X.edge v w hw j
      (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j) 1
        (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m)) =
      u.val • PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) 1 m) :
    IsStableAt X (Submodule.span (FractionRing (GlobalDisc F H (𝓞 F)))
      {(1 : FractionRing (GlobalDisc F H (𝓞 F))) ⊗ₜ[GlobalDisc F H (𝓞 F)] m}) v w hw j := by
  erw [IsStableAt, hn_induced_line X m, hn_induced_line X m, baseChangePullbackSubmodule,
    hn_span_image, Set.image_singleton, PullbackModule.toBase_apply, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_toLinearMap, he, Submodule.span_singleton_smul_eq u.isUnit]

private theorem hn_single_rank {R K : Type*} [CommRing R] [Field K] [Algebra R K] (k : Fin 2) :
    Module.finrank K (Submodule.span K {(1 : K) ⊗ₜ[R] (Pi.single k 1 : Fin 2 → R)}) = 1 := by
  apply finrank_span_singleton
  rw [← TensorProduct.piScalarRight_symm_single R K K (Fin 2) 1 k,
    EmbeddingLike.map_ne_zero_iff]
  intro h
  exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h k)

end CoordinateAction

/-- Paper: Complete Example IV.2.3.3.2, p. 418. Both coordinate lines in `twoSlopeShtuka` are
stable subspaces of dimension `1`. -/
theorem twoSlopeShtuka_coordLine_stable (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ)
    (k : Fin 2) :
    IsStable (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a) (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a k) ∧
      Module.finrank (FractionRing (GlobalDisc F H (𝓞 F)))
        (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a k) = 1 := by
  constructor
  · intro v w hw j
    exact hn_line_at (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a) hw j
      (Pi.single k 1 : Fin 2 → GlobalDisc F H (𝓞 F))
      (hn_z G v w j ^ hn_exponent v₀ w₀ j₀ a v w j k)
      (hn_two_edge G v₀ w₀ hw₀ j₀ a hw j k)
  · exact hn_single_rank (R := GlobalDisc F H (𝓞 F)) (K := FractionRing (GlobalDisc F H (𝓞 F))) k

section DiagonalDegree
open Module Submodule

variable {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]

private theorem hn_saturated_basis {ι : Type*} [DecidableEq ι] (b : Basis ι K V) (k : ι) :
    HN.saturated (span O (Set.range b)) (span K {b k}) = span O {b k} := by
  rw [HN.saturated_eq]
  refine le_antisymm ?_ (span_singleton_le_iff_mem _ _ |>.mpr
    ⟨subset_span (Set.mem_range_self k), subset_span (Set.mem_singleton _)⟩)
  intro x hx
  obtain ⟨y, hy⟩ := mem_span_singleton.mp (show x ∈ span K {b k} from hx.2)
  subst x
  obtain ⟨a, ha⟩ := (b.mem_span_iff_repr_mem O _).mp hx.1 k
  rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at ha
  exact mem_span_singleton.mpr ⟨a, by rw [← algebraMap_smul K, ha]⟩

private theorem hn_diagonal_line {ι : Type*} [DecidableEq ι]
    (b : Basis ι K V) (u : ι → Kˣ) (k : ι) :
    HN.relativeDegree
      (HN.saturated (span O (Set.range fun i => (u i).val • b i)) (span K {b k}))
      (HN.saturated (span O (Set.range b)) (span K {b k})) =
      -WithZero.log (Ring.ordFrac O (u k).val) := by
  have h := hn_saturated_basis (O := O) (b.unitsSMul u) k
  rw [Basis.unitsSMul_apply, Units.smul_def, span_singleton_smul_eq (u k).isUnit] at h
  have hu : (b.unitsSMul u : ι → V) = fun i => (u i).val • b i :=
    funext fun i => by rw [Basis.unitsSMul_apply, Units.smul_def]
  rw [hu] at h
  rw [hn_saturated_basis b]
  exact (congrArg (fun L => HN.relativeDegree L (span O {b k})) h).trans
    (hn_scaled_line _ (b.ne_zero k) _)

end DiagonalDegree

section TwoLocal

/-- Compute the coordinate degrees and the total degree in the same diagonal basis.
Each coordinate of the induced lattice is saturated, so no index correction enters. -/
private theorem hn_two_lattices {G : IntegralModel c} (X : Shtuka G (𝓞 F) 2)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (m : Fin 2 → X.carrier) (hm : Submodule.span (GlobalDisc F H (𝓞 F)) (Set.range m) = ⊤)
    (u : Fin 2 → (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))ˣ)
    (b : Module.Basis (Fin 2) (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
      (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) X.carrier))
    (hb : ∀ i, PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) 1 (m i) = b i)
    (he : ∀ i, X.edge v w hw j
      (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j) 1
        (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 (m i))) =
          (u i).val • PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) 1 (m i)) :
    letI := divisionDisc_isDomain G hw (j + 1)
    letI := divisionDisc_isDiscreteValuationRing G hw (j + 1)
    letI := puncturedDivisionDiscField G hw (j + 1)
    letI := puncturedDivisionDisc_isFractionRing G hw (j + 1)
    let ord := Ring.ordFrac (DivisionDisc G v w (𝓞 F) (j + 1))
      (K := PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
    (∀ i, rawSubspaceLocalDegree X (Submodule.span (FractionRing (GlobalDisc F H (𝓞 F)))
      {(1 : FractionRing (GlobalDisc F H (𝓞 F))) ⊗ₜ[GlobalDisc F H (𝓞 F)] m i}) hw j =
        -WithZero.log (ord (u i).val)) ∧
      rawSubspaceLocalDegree X ⊤ hw j = -WithZero.log (ord (∏ i, (u i).val)) := by
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let O := DivisionDisc G v w (𝓞 F) (j + 1)
  have hA : (frobAmbientLattice X hw j).map ((X.edge v w hw j).toLinearMap.restrictScalars O) =
      Submodule.span O (Set.range fun i => (u i).val • b i) := by
    rw [hn_frob_span X hw j m hm, Submodule.map_span, ← Set.range_comp]
    simp only [Function.comp_def, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, he, hb]
  have hB : ambientLattice X v w (j + 1) = Submodule.span O (Set.range b) := by
    rw [hn_ambient_span X v w (j + 1) m hm, funext hb]
  constructor
  · intro i
    rw [hn_local_degree X hw j (hn_line_at X hw j (m i) (u i) (he i)), hA, hB]
    erw [hn_induced_line X (m i), hb]
    exact hn_diagonal_line b u i
  · rw [hn_local_degree X hw j (isStable_top X v w hw j), hA, hB, hn_induced_top]
    simp only [HN.saturated_eq, Submodule.restrictScalars_top, inf_top_eq]
    exact hn_scaled_degree b u

private theorem hn_two_prod (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (j₀ : ℕ) (a : ℤ)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) :
    (∏ i : Fin 2, (hn_z G v w j ^ hn_exponent v₀ w₀ j₀ a v w j i).val) = 1 := by
  rw [Fin.prod_univ_two, ← Units.val_mul, ← zpow_add]
  by_cases h : v = v₀ ∧ w = w₀ ∧ j = j₀ <;> simp [hn_exponent, h]

private theorem hn_two_local (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    let X := twoSlopeShtuka G v₀ w₀ hw₀ j₀ a
    (∀ i, rawSubspaceLocalDegree X (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a i) hw j =
      -hn_exponent v₀ w₀ j₀ a v w j i) ∧ rawSubspaceLocalDegree X ⊤ hw j = 0 := by
  let O := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let := divisionDisc_isDomain G hw (j + 1)
  let := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  let := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  let m := Pi.basisFun (GlobalDisc F H (𝓞 F)) (Fin 2)
  let p := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
  let b := (Pi.basisFun K (Fin 2)).map (PullbackModule.piEquiv p 2).symm
  let u (i : Fin 2) := hn_z G v w j ^ hn_exponent v₀ w₀ j₀ a v w j i
  have hb (i : Fin 2) : PullbackModule.tmul p 1 (m i) = b i := by
    simp only [b, m, Module.Basis.map_apply, Pi.basisFun_apply, PullbackModule.piEquiv_symm_single]
  have he (i : Fin 2) : m i = Pi.single i 1 := Pi.basisFun_apply _ _ _
  obtain ⟨hd, ht⟩ := hn_two_lattices (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a) hw j
    m m.span_eq u b hb (fun i => by rw [he]; exact hn_two_edge G v₀ w₀ hw₀ j₀ a hw j i)
  constructor
  · intro i
    have hz : Ring.ordFrac O (hn_z G v w j).val = WithZero.exp 1 := by
      rw [hn_z, IsUnit.unit_spec]
      exact Ring.ordFrac_irreducible (divisionFactorDisc_irreducible G hw (j + 1))
    specialize hd i
    erw [he] at hd
    refine hd.trans ?_
    dsimp only [u]
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hz, ← WithZero.exp_zsmul,
      Int.zsmul_eq_mul, mul_one, WithZero.log_exp]
  · refine ht.trans ?_
    dsimp only [u]
    rw [hn_two_prod, map_one, WithZero.log_one, neg_zero]

end TwoLocal

/-- Paper: Complete Example IV.2.3.3.2, p. 418. Degrees of the two coordinate lines and total
degree of `twoSlopeShtuka`: the first coordinate line has degree `a · wt(w₀)`, the second has
degree `-a · wt(w₀)`, and the ambient space has total degree `0`. -/
theorem twoSlopeShtuka_coordLine_degree (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ)
    (wt : HeightOneSpectrum (𝓞 H) → ℝ) :
    rawSubspaceDegreeWith wt (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a)
        (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a 0) = (a : ℝ) * wt w₀ ∧
      rawSubspaceDegreeWith wt (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a)
        (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a 1) = -(a : ℝ) * wt w₀ ∧
      rawSubspaceDegreeWith wt (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a) ⊤ = 0 := by
  classical
  let X := twoSlopeShtuka G v₀ w₀ hw₀ j₀ a
  have hd (i : Fin 2) : rawSubspaceDegreeWith wt X (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a i) =
      wt w₀ * ((-(if i = 0 then -a else a) : ℤ) : ℝ) := by
    rw [rawSubspaceDegreeWith, finsum_eq_single _ w₀]
    · rw [finsum_eq_single _ j₀]
      · rw [(hn_two_local G v₀ w₀ hw₀ j₀ a (liesOver_placeBelow F H w₀) j₀).1]
        simp only [hn_exponent, placeBelow_eq_of_liesOver F H hw₀, and_self, ↓reduceIte]
      · intro j hj
        rw [(hn_two_local G v₀ w₀ hw₀ j₀ a (liesOver_placeBelow F H w₀) j).1]
        simp [hn_exponent, hj]
    · intro w hw
      rw [finsum_eq_zero_of_forall_eq_zero, Int.cast_zero, mul_zero]
      intro j
      rw [(hn_two_local G v₀ w₀ hw₀ j₀ a (liesOver_placeBelow F H w) j).1]
      simp [hn_exponent, hw]
  refine ⟨?_, ?_, ?_⟩
  · simpa [mul_comm] using hd 0
  · simpa [mul_comm] using hd 1
  · rw [rawSubspaceDegreeWith]
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [finsum_eq_zero_of_forall_eq_zero, Int.cast_zero, mul_zero]
    exact fun j => (hn_two_local G v₀ w₀ hw₀ j₀ a (liesOver_placeBelow F H w) j).2

section TwoSteps

variable {L : Type*} [Lattice L] [BoundedOrder L]

private theorem hn_rank_one_step (D : TauCeti.RankDegree L ℝ) (x y : L)
    (h : D.rank y = D.rank x + 1) : D.Semistable x y := by
  rw [TauCeti.RankDegree.semistable_iff]
  intro z hx hy
  rcases hy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have := D.rank_strictMono hx
    have := D.rank_strictMono hlt
    omega

/-- The two intervals have rank difference one. The degree of the middle step
forces strictly decreasing slopes, and uniqueness identifies the resulting series with p. -/
private theorem hn_two_steps (D : TauCeti.RankDegree L ℝ) (p : LTSeries L)
    (hp : p.head = ⊥ ∧ p.last = ⊤ ∧ D.IsHNSeries p) (u : L)
    (h₀ : D.rank ⊥ = 0) (h₁ : D.rank u = 1) (h₂ : D.rank ⊤ = 2)
    (d₀ : D.degree ⊥ = 0) (d₂ : D.degree ⊤ = 0) (hd : 0 < D.degree u) :
    ∃ hlen : p.length = 2,
      p (Fin.cast (by omega) (1 : Fin 3)) = u ∧
      D.slope (p (Fin.cast (by omega) (0 : Fin 3))) (p (Fin.cast (by omega) (1 : Fin 3))) =
        D.degree u ∧
      D.slope (p (Fin.cast (by omega) (1 : Fin 3))) (p (Fin.cast (by omega) (2 : Fin 3))) =
        -D.degree u := by
  have lo : ⊥ < u := lt_of_le_of_ne bot_le (fun he => by rw [he] at h₀; omega)
  have hi : u < ⊤ := lt_of_le_of_ne le_top (fun he => by rw [he] at h₁; omega)
  let q : LTSeries L := {
    length := 2
    toFun := ![⊥, u, ⊤]
    step := by
      intro i
      fin_cases i
      · exact lo
      · exact hi }
  have hs : D.slope ⊥ u = D.degree u := by
    rw [TauCeti.RankDegree.slope_def, h₀, h₁, d₀]
    norm_num
  have ht : D.slope u ⊤ = -D.degree u := by
    rw [TauCeti.RankDegree.slope_def, h₁, h₂, d₂]
    norm_num
  have hq : D.IsHNSeries q := by
    constructor
    · intro i
      fin_cases i
      · exact hn_rank_one_step D ⊥ u (by omega)
      · exact hn_rank_one_step D u ⊤ (by omega)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact ht.trans_lt ((neg_lt_self hd).trans_eq hs.symm)
      · exact (not_lt_of_ge (show (0 : Fin 2) ≤ 1 by decide) hij).elim
      · exact (lt_irrefl _ hij).elim
  have he : p = q := hp.2.2.eq hq hp.1 hp.2.1
  subst p
  exact ⟨rfl, rfl, hs, ht⟩

end TwoSteps

/-- Paper: Complete Example IV.2.3.3.2, p. 418. For `a > 0` and positive weight `wt w₀ > 0`
(in particular `wt = canonicalWeight`, `w₀ ↦ log |B / w₀|`), the Harder–Narasimhan filtration of
`twoSlopeShtuka` has length `2`, starts with the first coordinate line, and has successive slopes
`a · wt(w₀)` and `-a · wt(w₀)`. -/
theorem twoSlopeShtuka_hnFiltration (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ)
    {a : ℤ} (ha : 0 < a) (wt : HeightOneSpectrum (𝓞 H) → ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hwt₀ : 0 < wt w₀) :
    let X := twoSlopeShtuka G v₀ w₀ hw₀ j₀ a
    let hfin := twoSlopeShtuka_hasFiniteSupport G v₀ w₀ hw₀ j₀ a
    let D := hnRankDegree X hfin wt hwt
    let p := hnFiltration X hfin wt hwt
    ∃ hlen : p.length = 2,
      (p (Fin.cast (by omega) (1 : Fin 3))).toSubmodule = twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a 0 ∧
      D.slope (p (Fin.cast (by omega) (0 : Fin 3))) (p (Fin.cast (by omega) (1 : Fin 3))) =
        (a : ℝ) * wt w₀ ∧
      D.slope (p (Fin.cast (by omega) (1 : Fin 3))) (p (Fin.cast (by omega) (2 : Fin 3))) =
        -(a : ℝ) * wt w₀ := by
  intro X hf D p
  have hs : IsStable X (twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a 0) := fun v w hw j =>
    hn_line_at X hw j (Pi.single 0 1 : Fin 2 → GlobalDisc F H (𝓞 F))
      (hn_z G v w j ^ hn_exponent v₀ w₀ j₀ a v w j 0) (hn_two_edge G v₀ w₀ hw₀ j₀ a hw j 0)
  obtain ⟨hd, _, ht⟩ := twoSlopeShtuka_coordLine_degree G v₀ w₀ hw₀ j₀ a wt
  let u : StableSubspace X := ⟨twoSlopeCoordLine G v₀ w₀ hw₀ j₀ a 0, hs⟩
  have h₀ : D.rank ⊥ = 0 := by rw [hn_rank_eq, hn_bot_toSubmodule, finrank_bot]
  have h₂ : D.rank ⊤ = 2 := by
    rw [hn_rank_eq, hn_top_toSubmodule, finrank_top, finrank_genericSpace]
  have du : D.degree u = (a : ℝ) * wt w₀ := hd
  have hpos : 0 < D.degree u := by rw [du]; exact mul_pos (Int.cast_pos.mpr ha) hwt₀
  obtain ⟨hlen, hu, hfirst, hlast⟩ := hn_two_steps D p (hnFiltration_spec X hf wt hwt) u
    h₀ (hn_single_rank (R := GlobalDisc F H (𝓞 F)) (K := FractionRing (GlobalDisc F H (𝓞 F))) 0)
    h₂ (rawSubspaceDegreeWith_bot X wt) ht hpos
  refine ⟨hlen, congrArg StableSubspace.toSubmodule hu, hfirst.trans du, ?_⟩
  rw [hlast, du, neg_mul]

section DeterminantGenerators

open exteriorPower

private theorem hn_wedge_edge {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] (i : R →+* S) (k : R →+* T) (f : S →+* T) (n : ℕ)
    (a : PullbackModule f (PullbackModule i M) ≃ₗ[T] PullbackModule k M)
    (m : Fin n → M) (u : Fin n → T)
    (ha : ∀ l, a (PullbackModule.tmul f 1 (PullbackModule.tmul i 1 (m l))) =
      u l • PullbackModule.tmul k 1 (m l)) (hu : ∏ l, u l = 1) :
    exteriorPowerEdge i k f M n a (PullbackModule.tmul f 1
      (PullbackModule.tmul i 1 (ιMulti R n m))) = PullbackModule.tmul k 1 (ιMulti R n m) := by
  apply (pullbackExteriorPowerEquiv k M n).injective
  simp only [exteriorPowerEdge, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    PullbackModule.mapEquiv_tmul, hn_pullback_wedge, LinearEquiv.exteriorPower_apply_ιMulti,
    Function.comp_def, ha, AlternatingMap.map_smul_univ, hu, one_smul]

private theorem hn_generator_ext {R S T M N : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module T N]
    (i : R →+* S) (f : S →+* T) (m : M) (hm : ∀ x : M, ∃ r : R, r • m = x)
    (a b : PullbackModule f (PullbackModule i M) →ₗ[T] N)
    (h : a (PullbackModule.tmul f 1 (PullbackModule.tmul i 1 m)) =
      b (PullbackModule.tmul f 1 (PullbackModule.tmul i 1 m))) : a = b := by
  apply PullbackModule.semilinear_ext (g := RingHom.id T)
  intro x
  induction x using PullbackModule.inductionOn with
  | add x y hx hy => rw [PullbackModule.tmul_add, map_add, map_add, hx, hy]
  | tmul s x =>
    obtain ⟨r, rfl⟩ := hm x
    have he : PullbackModule.tmul f 1 (PullbackModule.tmul i s (r • m)) =
        f (s * i r) • PullbackModule.tmul f 1 (PullbackModule.tmul i 1 m) := by
      have h₁ : PullbackModule.tmul i s (r • m) = (s * i r) • PullbackModule.tmul i 1 m := by
        rw [PullbackModule.tmul_smul, PullbackModule.smul_tmul, mul_one]
      rw [h₁, PullbackModule.tmul_smul, one_mul, PullbackModule.smul_tmul, mul_one]
    rw [he, map_smul, map_smul, h]

private theorem hn_generator_comm {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] (i : R →+* S) (k : R →+* T) (f : S →+* T)
    (m : M) (hm : ∀ x : M, ∃ r : R, r • m = x)
    (a : PullbackModule f (PullbackModule i M) ≃ₗ[T] PullbackModule k M)
    (ha : a (PullbackModule.tmul f 1 (PullbackModule.tmul i 1 m)) = PullbackModule.tmul k 1 m)
    (e : M ≃ₗ[R] (Fin 1 → R)) (he : e m = Pi.single 0 1) :
    let t := ((PullbackModule.compEquiv i f (Fin 1 → R)).trans
      (PullbackModule.piEquiv (f.comp i) 1)).trans (PullbackModule.piEquiv k 1).symm
    t.toLinearMap.comp (PullbackModule.map f (PullbackModule.map i e.toLinearMap)) =
      (PullbackModule.map k e.toLinearMap).comp a.toLinearMap := by
  intro t
  apply hn_generator_ext i f m hm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, ha, PullbackModule.map_tmul, PullbackModule.map_tmul,
    PullbackModule.map_tmul, LinearEquiv.coe_toLinearMap, he]
  simp only [t, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, map_one, one_mul]
  rw [← PullbackModule.piEquiv_symm_single (f.comp i), LinearEquiv.apply_symm_apply,
    PullbackModule.piEquiv_symm_single]

/-- The basis wedge generates the determinant module. It suffices to check the
comparison square on this generator, where the diagonal entries contribute their product. -/
private theorem hn_free_det {G : IntegralModel c} {n : ℕ} (X : Shtuka G (𝓞 F) n)
    (b : Module.Basis (Fin n) (GlobalDisc F H (𝓞 F)) X.carrier)
    (h : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
      (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ),
      ∃ u : Fin n → PuncturedDivisionDisc G v w (𝓞 F) (j + 1),
        (∀ l, X.edge v w hw j
          (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j) 1
            (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 (b l))) =
          u l • PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) (j + 1)) 1 (b l)) ∧
        ∏ l, u l = 1) :
    Nonempty (ShtukaEquiv (detShtuka X) (trivialShtuka G (𝓞 F) 1)) := by
  let R := GlobalDisc F H (𝓞 F)
  let e := b.exteriorPowerTopEquiv.trans (LinearEquiv.funUnique (Fin 1) R R).symm
  have he : e (ιMulti R n b) = (Pi.single 0 1 : Fin 1 → R) := by
    rw [LinearEquiv.trans_apply, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
      Module.Basis.det_self]
    funext i
    rw [Subsingleton.elim i 0, Pi.single_eq_same]
    rfl
  refine ⟨⟨e, ?_⟩⟩
  intro v w hw j
  obtain ⟨u, hu, hp⟩ := h v w hw j
  let i := globalToPuncturedDisc G v w (𝓞 F) j
  let k := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
  let f := puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) j
  have ha := hn_wedge_edge i k f n (X.edge v w hw j) b u hu hp
  exact hn_generator_comm i k f _ b.exists_smul_ιMulti_eq _ ha e he

end DeterminantGenerators

/-- Paper: Complete Example IV.2.3.3.2, p. 418 ("The determinant object is trivial for every `a`.").
For every `a : ℤ`, the determinant shtuka `detShtuka (twoSlopeShtuka ... a)` is isomorphic to the
trivial rank-1 shtuka `trivialShtuka G (𝓞 F) 1`. -/
theorem twoSlopeShtuka_det_trivial (G : IntegralModel c) (v₀ : HeightOneSpectrum (𝓞 F))
    (w₀ : HeightOneSpectrum (𝓞 H)) (hw₀ : w₀.asIdeal.LiesOver v₀.asIdeal) (j₀ : ℕ) (a : ℤ) :
    Nonempty (ShtukaEquiv (detShtuka (twoSlopeShtuka G v₀ w₀ hw₀ j₀ a))
      (trivialShtuka G (𝓞 F) 1)) := by
  let b := Pi.basisFun (GlobalDisc F H (𝓞 F)) (Fin 2)
  apply hn_free_det _ b
  intro v w hw j
  refine ⟨fun i => (hn_z G v w j ^ hn_exponent v₀ w₀ j₀ a v w j i).val,
    ?_, hn_two_prod G v₀ w₀ j₀ a v w j⟩
  intro i
  have he : b i = Pi.single i 1 := Pi.basisFun_apply _ _ _
  erw [he]
  exact hn_two_edge G v₀ w₀ hw₀ j₀ a hw j i

end TwoSlopeExample

/-! ### Mandatory zero-sorry non-vacuity and sanity witnesses -/

section NonVacuityWitnesses

section PolygonWitnessAux

private def twoSlopeLatticeRD (a : ℝ) : TauCeti.RankDegree (Bool × Bool) ℝ where
  rank x := (if x.1 then 1 else 0) + (if x.2 then 1 else 0)
  degree x := (if x.1 then a else 0) + (if x.2 then -a else 0)
  rank_strictMono := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all [Prod.lt_iff]
    all_goals revert h; decide
  rank_sup_add_rank_inf := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> decide
  isSubmodular_neg_degree := (TauCeti.isSubmodular_def _).2 fun x y => by
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp

private def twoSlopeLatticeSeries : LTSeries (Bool × Bool) where
  length := 2
  toFun
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (true, false)
    | ⟨2, _⟩ => (true, true)
  step := by
    intro i
    fin_cases i
    · exact Prod.lt_iff.mpr (by decide)
    · exact Prod.lt_iff.mpr (by decide)

private theorem twoSlopeLattice_polygon_eq (a : ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    seriesPolygon (twoSlopeLatticeRD a) twoSlopeLatticeSeries t =
      if t ≤ 1 then a * t else a * (2 - t) := by
  have hslope0 : (twoSlopeLatticeRD a).slope (false, false) (true, false) = a := by
    simp [TauCeti.RankDegree.slope_def, twoSlopeLatticeRD]
  have hslope1 : (twoSlopeLatticeRD a).slope (true, false) (true, true) = -a := by
    simp [TauCeti.RankDegree.slope_def, twoSlopeLatticeRD]
    norm_num
  unfold seriesPolygon
  change (twoSlopeLatticeRD a).degree twoSlopeLatticeSeries.head +
      ∑ i : Fin 2,
        (twoSlopeLatticeRD a).slope (twoSlopeLatticeSeries i.castSucc)
          (twoSlopeLatticeSeries i.succ) *
          max 0 (min t ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries i.succ) : ℝ) -
            ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries i.castSucc) : ℝ)) = _
  rw [Fin.sum_univ_two]
  have hhead : (twoSlopeLatticeRD a).degree twoSlopeLatticeSeries.head = 0 := by
    change (twoSlopeLatticeRD a).degree (false, false) = 0
    simp [twoSlopeLatticeRD]
  have hr0 : ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 0) : ℝ) = 0 := by
    have : (twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 0) = 0 := rfl
    exact_mod_cast this
  have hr1 : ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 1) : ℝ) = 1 := by
    have : (twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 1) = 1 := rfl
    exact_mod_cast this
  have hr2 : ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 2) : ℝ) = 2 := by
    have : (twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 2) = 2 := rfl
    exact_mod_cast this
  have hs0 : (twoSlopeLatticeRD a).slope (twoSlopeLatticeSeries 0) (twoSlopeLatticeSeries 1) = a :=
    hslope0
  have hs1 : (twoSlopeLatticeRD a).slope (twoSlopeLatticeSeries 1) (twoSlopeLatticeSeries 2) = -a :=
    hslope1
  change (twoSlopeLatticeRD a).degree twoSlopeLatticeSeries.head +
      ((twoSlopeLatticeRD a).slope (twoSlopeLatticeSeries 0) (twoSlopeLatticeSeries 1) *
          max 0 (min t ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 1) : ℝ) -
            ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 0) : ℝ)) +
        (twoSlopeLatticeRD a).slope (twoSlopeLatticeSeries 1) (twoSlopeLatticeSeries 2) *
          max 0 (min t ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 2) : ℝ) -
            ((twoSlopeLatticeRD a).rank (twoSlopeLatticeSeries 1) : ℝ))) = _
  rw [hhead, hr0, hr1, hr2, hs0, hs1]
  split_ifs with ht1
  · have hmin1 : min t 1 = t := min_eq_left ht1
    have hmin2 : min t 2 = t := min_eq_left ht2
    have hmax1 : max 0 (t - 0) = t - 0 := max_eq_right (by linarith)
    have hmax2 : max 0 (t - 1) = 0 := max_eq_left (by linarith)
    rw [hmin1, hmin2, hmax1, hmax2]
    ring
  · have h1t : 1 ≤ t := le_of_not_ge ht1
    have hmin1 : min t 1 = 1 := min_eq_right h1t
    have hmin2 : min t 2 = t := min_eq_left ht2
    have hmax1 : max 0 ((1 : ℝ) - 0) = (1 : ℝ) - 0 := max_eq_right (by norm_num)
    have hmax2 : max 0 (t - 1) = t - 1 := max_eq_right (by linarith)
    rw [hmin1, hmin2, hmax1, hmax2]
    ring

end PolygonWitnessAux

/-- Zero-transitive-sorry sanity witness for `seriesPolygon`: on the abstract two-slope rank-2
lattice `Bool × Bool` with slopes `+a > 0` and `-a < 0`, `twoSlopeLatticeSeries` is an HN series,
and `seriesPolygon` is non-constant, concave on `[0, 2]`, hits every vertex `(rank, degree)`,
majorizes all elements of the lattice, and is bounded above by every concave majorant. -/
theorem seriesPolygon_nonvacuity_witness (a : ℝ) (ha : 0 < a) :
    ∃ (D : TauCeti.RankDegree (Bool × Bool) ℝ) (p : LTSeries (Bool × Bool)),
      D.IsHNSeries p ∧
      seriesPolygon D p 0 = 0 ∧
      seriesPolygon D p 1 = a ∧
      seriesPolygon D p 2 = 0 ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 2) (seriesPolygon D p) ∧
      (∀ x : Bool × Bool, D.degree x ≤ seriesPolygon D p (D.rank x : ℝ)) ∧
      (∀ f : ℝ → ℝ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 2) f →
        (∀ x : Bool × Bool, D.degree x ≤ f (D.rank x : ℝ)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 2, seriesPolygon D p t ≤ f t) := by
  refine ⟨twoSlopeLatticeRD a, twoSlopeLatticeSeries, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i
      rw [TauCeti.RankDegree.semistable_iff]
      fin_cases i
      · rintro ⟨c₁, c₂⟩ hc1 hc2
        cases c₁ <;> cases c₂ <;> simp [twoSlopeLatticeSeries, twoSlopeLatticeRD] at hc1 hc2 ⊢
        all_goals (exfalso; revert hc2; decide)
      · rintro ⟨c₁, c₂⟩ hc1 hc2
        cases c₁ <;> cases c₂ <;> simp [twoSlopeLatticeSeries, twoSlopeLatticeRD] at hc1 hc2 ⊢
        all_goals (exfalso; revert hc1; decide)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [twoSlopeLatticeSeries, TauCeti.RankDegree.slope_def,
        twoSlopeLatticeRD]
      linarith
  · rw [twoSlopeLattice_polygon_eq a 0 le_rfl (by norm_num)]
    simp
  · rw [twoSlopeLattice_polygon_eq a 1 (by norm_num) (by norm_num)]
    simp
  · rw [twoSlopeLattice_polygon_eq a 2 (by norm_num) le_rfl]
    norm_num
  · refine ⟨convex_Icc 0 2, fun x hx y hy u v hu hv huv => ?_⟩
    simp only [smul_eq_mul]
    have hxy : u * x + v * y ∈ Set.Icc (0 : ℝ) 2 := by
      have := convex_Icc (0 : ℝ) 2 hx hy hu hv huv
      simpa [smul_eq_mul] using this
    rw [twoSlopeLattice_polygon_eq a x hx.1 hx.2,
      twoSlopeLattice_polygon_eq a y hy.1 hy.2,
      twoSlopeLattice_polygon_eq a (u * x + v * y) hxy.1 hxy.2]
    have hle_min : ∀ z : ℝ, (if z ≤ 1 then a * z else a * (2 - z)) = min (a * z) (a * (2 - z)) := by
      intro z
      split_ifs with hz
      · exact (min_eq_left (by nlinarith)).symm
      · exact (min_eq_right (by nlinarith)).symm
    rw [hle_min x, hle_min y, hle_min (u * x + v * y)]
    rw [le_min_iff]
    constructor
    · have hx1 : min (a * x) (a * (2 - x)) ≤ a * x := min_le_left _ _
      have hy1 : min (a * y) (a * (2 - y)) ≤ a * y := min_le_left _ _
      nlinarith
    · have hx2 : min (a * x) (a * (2 - x)) ≤ a * (2 - x) := min_le_right _ _
      have hy2 : min (a * y) (a * (2 - y)) ≤ a * (2 - y) := min_le_right _ _
      nlinarith
  · rintro ⟨x₁, x₂⟩
    cases x₁ <;> cases x₂
    · rw [show ((twoSlopeLatticeRD a).rank (false, false) : ℝ) = 0 by simp [twoSlopeLatticeRD],
        twoSlopeLattice_polygon_eq a 0 le_rfl (by norm_num)]
      simp [twoSlopeLatticeRD]
    · rw [show ((twoSlopeLatticeRD a).rank (false, true) : ℝ) = 1 by simp [twoSlopeLatticeRD],
        twoSlopeLattice_polygon_eq a 1 (by norm_num) (by norm_num)]
      simp only [twoSlopeLatticeRD, Bool.false_eq_true, ↓reduceIte, zero_add, le_refl, mul_one]
      linarith
    · rw [show ((twoSlopeLatticeRD a).rank (true, false) : ℝ) = 1 by simp [twoSlopeLatticeRD],
        twoSlopeLattice_polygon_eq a 1 (by norm_num) (by norm_num)]
      simp [twoSlopeLatticeRD]
    · rw [show ((twoSlopeLatticeRD a).rank (true, true) : ℝ) = 2 by simp [twoSlopeLatticeRD],
        twoSlopeLattice_polygon_eq a 2 (by norm_num) le_rfl]
      norm_num [twoSlopeLatticeRD]
  · intro f hf hmaj t ht
    have ht0 : 0 ≤ t := ht.1
    have ht2 : t ≤ 2 := ht.2
    rw [twoSlopeLattice_polygon_eq a t ht0 ht2]
    have hf0 : 0 ≤ f 0 := by simpa [twoSlopeLatticeRD] using hmaj (false, false)
    have hf1 : a ≤ f 1 := by simpa [twoSlopeLatticeRD] using hmaj (true, false)
    have hf2 : 0 ≤ f 2 := by simpa [twoSlopeLatticeRD] using hmaj (true, true)
    split_ifs with ht1
    · have hcomb := hf.2 (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 2)
        (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 0 2)
        (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomb
      nlinarith
    · have h1t : 1 ≤ t := le_of_not_ge ht1
      have hcomb := hf.2 (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 0 2)
        (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc 0 2)
        (by linarith : 0 ≤ 2 - t) (by linarith : 0 ≤ t - 1) (by ring : (2 - t) + (t - 1) = 1)
      have harg : (2 - t) • (1 : ℝ) + (t - 1) • (2 : ℝ) = t := by
        simp only [smul_eq_mul]; ring
      rw [harg] at hcomb
      simp only [smul_eq_mul] at hcomb
      nlinarith

/-- Zero-local-sorry joint-hypothesis non-vacuity witness for Complete §IV.2.3: over `F = H = ℚ`
and `R = A = 𝓞 ℚ`, for every rational prime `p`, the ground data `(g, c, v, s, G)` exist with
`residueChar v = p` and `canonicalWeight v = log p > 0`; `X = twoSlopeShtuka G v v s.liesOver 0 1`
has finite support (whereas `allFirstFactorTwistLine G` fails finite support), has trivial
determinant shtuka `detShtuka X ≃ trivialShtuka G (𝓞 ℚ) 1`, fails semistability (whereas
`trivialShtuka G (𝓞 ℚ) 1` is semistable), has a 2-step Harder–Narasimhan filtration starting at
the first coordinate line with strictly positive slope `log p > 0` and strictly negative slope
`-log p < 0`, and has non-constant Harder–Narasimhan polygon with `hnPolygon 1 = log p > 0` and
`hnPolygon 2 = 0`. -/
theorem harderNarasimhan_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (G : IntegralModel c)
      (X : Shtuka.{0, 0, 0, 0} G (𝓞 ℚ) 2) (hfin : HasFiniteSupport X),
      Nonempty (LocalGround g v v) ∧
      residueChar v = p ∧
      canonicalWeight v = Real.log (p : ℝ) ∧
      0 < canonicalWeight v ∧
      ¬ HasFiniteSupport (allFirstFactorTwistLine G) ∧
      Nonempty (ShtukaEquiv (detShtuka X) (trivialShtuka G (𝓞 ℚ) 1)) ∧
      IsSemistable (trivialShtuka G (𝓞 ℚ) 1) ∧
      ¬ IsSemistable X ∧
      (∃ hlen : (hnFiltration X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)).length = 2,
        (hnRankDegree X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)).slope
            (hnFiltration X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)
              (Fin.cast (by omega) (0 : Fin 3)))
            (hnFiltration X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)
              (Fin.cast (by omega) (1 : Fin 3))) = Real.log (p : ℝ) ∧
        (hnRankDegree X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)).slope
            (hnFiltration X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)
              (Fin.cast (by omega) (1 : Fin 3)))
            (hnFiltration X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le)
              (Fin.cast (by omega) (2 : Fin 3))) = -Real.log (p : ℝ)) ∧
      hnPolygon X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le) 1 = Real.log (p : ℝ) ∧
      hnPolygon X hfin canonicalWeight (fun w => (canonicalWeight_pos w).le) 2 = 0 := by
  obtain ⟨g, c, v, s, G, _, _, _, hchar, habs, _, _, _, _, _, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  let X : Shtuka.{0, 0, 0, 0} G (𝓞 ℚ) 2 := twoSlopeShtuka G v v s.liesOver 0 1
  have hfin : HasFiniteSupport X := twoSlopeShtuka_hasFiniteSupport G v v s.liesOver 0 1
  have hwt : canonicalWeight v = Real.log (p : ℝ) := by
    rw [canonicalWeight, habs]
  have hwt_pos : 0 < canonicalWeight v := canonicalWeight_pos v
  have hwt_nonneg : ∀ w : HeightOneSpectrum (𝓞 ℚ), 0 ≤ canonicalWeight w :=
    fun w => (canonicalWeight_pos w).le
  obtain ⟨hstab0, hrk0⟩ := twoSlopeShtuka_coordLine_stable G v v s.liesOver 0 1 0
  obtain ⟨hdeg0, _, hdegTop⟩ :=
    twoSlopeShtuka_coordLine_degree G v v s.liesOver 0 1 canonicalWeight
  obtain ⟨hlen, hstep1, hslope1, hslope2⟩ :=
    twoSlopeShtuka_hnFiltration G v v s.liesOver 0 (a := 1) Int.one_pos canonicalWeight
      hwt_nonneg hwt_pos
  have hnot_ss : ¬ IsSemistable X := by
    intro hss
    let U0 : StableSubspace X := ⟨twoSlopeCoordLine G v v s.liesOver 0 1 0, hstab0⟩
    have hU0_ne : U0 ≠ ⊥ := by
      intro hbot
      have hsub : U0.toSubmodule = ⊥ := congrArg StableSubspace.toSubmodule hbot
      have : Module.finrank (FractionRing (GlobalDisc ℚ ℚ (𝓞 ℚ))) U0.toSubmodule = 0 := by
        rw [hsub, finrank_bot]
      exact Nat.one_ne_zero (hrk0.symm.trans this)
    have hle := hss.2.2.2 U0 hU0_ne
    have hsl0 : rawSubspaceSlopeWith canonicalWeight X U0.toSubmodule = canonicalWeight v := by
      rw [rawSubspaceSlopeWith, hdeg0, hrk0]
      simp
    have hslTop : rawSubspaceSlopeWith canonicalWeight X ⊤ = 0 := by
      rw [rawSubspaceSlopeWith, hdegTop, zero_div]
    rw [hsl0, hslTop] at hle
    exact not_lt_of_ge hle hwt_pos
  have hpoly1 : hnPolygon X hfin canonicalWeight hwt_nonneg 1 = Real.log (p : ℝ) := by
    have hv := hnPolygon_vertex X hfin canonicalWeight hwt_nonneg
      (Fin.cast (congrArg (· + 1) hlen.symm) (1 : Fin 3))
    rw [hstep1, hrk0, hdeg0] at hv
    simpa [hwt] using hv
  have hpoly2 : hnPolygon X hfin canonicalWeight hwt_nonneg 2 = 0 := by
    have hv := hnPolygon_vertex X hfin canonicalWeight hwt_nonneg
      (Fin.last (hnFiltration X hfin canonicalWeight hwt_nonneg).length)
    have hlast : (hnFiltration X hfin canonicalWeight hwt_nonneg)
        (Fin.last (hnFiltration X hfin canonicalWeight hwt_nonneg).length) = ⊤ :=
      (hnFiltration_spec X hfin canonicalWeight hwt_nonneg).2.1
    rw [hlast] at hv
    have hrkTop : Module.finrank (FractionRing (GlobalDisc ℚ ℚ (𝓞 ℚ)))
        (⊤ : Submodule (FractionRing (GlobalDisc ℚ ℚ (𝓞 ℚ))) (GenericSpace X)) = 2 := by
      rw [finrank_top, finrank_genericSpace X]
    change hnPolygon X hfin canonicalWeight hwt_nonneg
        (Module.finrank (FractionRing (GlobalDisc ℚ ℚ (𝓞 ℚ)))
          (⊤ : Submodule (FractionRing (GlobalDisc ℚ ℚ (𝓞 ℚ))) (GenericSpace X)) : ℝ) =
      rawSubspaceDegreeWith canonicalWeight X ⊤ at hv
    rw [hrkTop, hdegTop] at hv
    simpa using hv
  refine ⟨g, c, v, G, X, hfin, ⟨s⟩, hchar, hwt, hwt_pos,
    allFirstFactorTwistLine_not_hasFiniteSupport G,
    twoSlopeShtuka_det_trivial G v v s.liesOver 0 1,
    isSemistableWith_of_rank_one _ (trivialShtuka_hasFiniteSupport G 1) canonicalWeight hwt_nonneg,
    hnot_ss, ⟨hlen, ?_, ?_⟩, hpoly1, hpoly2⟩
  · simpa [hwt] using hslope1
  · simpa [hwt] using hslope2

/-- Paper: Complete IV.2.3.1 and Lemma IV.2.3.2.1, pp. 416–417. Joint arithmetic witness over
`ℚ` at the prime `2`. In the coordinate `q = 1 - h` of
`multiplicativeGroup_divisionSeries_witness`, take `b = 2 - h`, the lines `e₁` and `e₁ + b e₂`,
and the comparisons `diag(1, b / φᵥ(b))`. The numerator and denominator are the first and second
division factors at `2`, and both are units at odd primes. The determinant of the line
generators is `b`, giving the correction `1` at the first divisor. The finite fibre at `w`
also gives the restricted hypotheses with `S = {w}` and weight `canonicalWeight w` supported there. -/
theorem cancellation_nonvacuity :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (w : HeightOneSpectrum (𝓞 ℚ)) (X : Shtuka.{0,0,0,0} G (𝓞 ℚ) 2)
      (hf : HasFiniteSupport X) (U V : StableSubspace X),
      let v := placeBelow ℚ ℚ w
      let hw := liesOver_placeBelow ℚ ℚ w
      let C := saturationCorrection X U.toSubmodule V.toSubmodule hw
      w.asIdeal.absNorm = 2 ∧ U ≠ ⊥ ∧ V ≠ ⊥ ∧ U ≠ V ∧
      C 0 = 0 ∧ C 1 = 1 ∧ C 2 = 0 ∧
      Set.Finite {j : ℕ | ¬ IdentifiesLattices X v w hw j} ∧
      IdentifiesLattices X v w hw 2 ∧
      hodgeType X hw 0 = ![1, 0] ∧ hodgeType X hw 1 = ![0, -1] ∧
      localSlopeAt X hw 0 (by decide) = -(1/2 : ℝ) ∧
      globalSlopeWith canonicalWeight X hf (by decide) = 0 := by sorry

end NonVacuityWitnesses

end Masullo.PartIV.Shtukas
