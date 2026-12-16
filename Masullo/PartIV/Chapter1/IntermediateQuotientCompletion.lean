module

public import Masullo.PartIV.Chapter1.IntermediateQuotientProjections
public import Masullo.PartIV.Chapter1.LargeGenericLocus
import Masullo.PartIV.Chapter1.IntermediateQuotientCompletion_Imports

/-! Complete §IV.1.8 (2026-12-13), the decomposition homomorphism at w, p. 401. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "K" => D.w.w.adicCompletion H
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

local notation "GH" => Gal(AlgebraicClosure H / H)
local notation "Hur" => (maximalUnramifiedExtension H)
variable {A : ClosureData D}

/-- Paper: Complete IV.1.8.5 (iv:maplist), p. 401. Choose an embedding
of the global algebraic closure above w, factored through the algebraic
closure of K. Only the field embedding of H in K is required. -/
structure Above (A : ClosureData D) where
  j : AlgebraicClosure H →+* AlgebraicClosure (D.w.w.adicCompletion H)
  over : ∀ x : H, j (algebraMap H _ x) =
    algebraMap (D.w.w.adicCompletion H) _ (algebraMap H (D.w.w.adicCompletion H) x)

/-- Paper: Complete IV.1.8.5, p. 401. An embedding above w exists. -/
theorem above_nonempty (A : ClosureData D) : Nonempty (Above A) := by
  let : Algebra H (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap H K)).toAlgebra
  let j : AlgebraicClosure H →ₐ[H] AlgebraicClosure K := IsAlgClosed.lift
  exact ⟨⟨j.toRingHom, j.commutes⟩⟩

variable (b : Above A)

/-- Paper: Complete IV.1.8.5, p. 401. The chosen embedding into C. -/
@[expose] def Above.embed (b : Above A) : AlgebraicClosure H →+* A.C := A.emb.comp b.j

/-- Every embedding above w is obtained in this way. -/
theorem above_exists (j : AlgebraicClosure H →+* A.C)
    (hj : ∀ x : H, j (algebraMap H _ x) = A.inc (algebraMap H K x)) :
    ∃ b : Above A, b.embed = j := by
  let i := (algebraMap K (AlgebraicClosure K)).comp (algebraMap H K)
  have hi : A.emb.comp i = j.comp (algebraMap H (AlgebraicClosure H)) :=
    RingHom.ext fun x ↦
      (RingHom.congr_fun A.extendsK (algebraMap H K x)).trans (hj x).symm
  have hrange (x : AlgebraicClosure H) : j x ∈ A.emb.range := by
    obtain ⟨p, hp, hx⟩ := Algebra.IsIntegral.isIntegral (R := H) x
    have hroot : ((p.map i).map A.emb).IsRoot (j x) := by
      rw [Polynomial.IsRoot.def, Polynomial.map_map, ← Polynomial.eval₂_eq_eval_map, hi,
        ← Polynomial.hom_eval₂, hx, map_zero]
    exact (IsAlgClosed.splits (p.map i)).mem_range_of_isRoot (hp.map i).ne_zero hroot
  let e := RingEquiv.ofBijective A.emb.rangeRestrict
    ⟨fun _ _ h ↦ A.emb.injective (congrArg Subtype.val h), A.emb.rangeRestrict_surjective⟩
  let k : AlgebraicClosure H →+* AlgebraicClosure K :=
    e.symm.toRingHom.comp (j.codRestrict A.emb.range hrange)
  have hk (x : AlgebraicClosure H) : A.emb (k x) = j x :=
    congrArg Subtype.val (e.apply_symm_apply (j.codRestrict A.emb.range hrange x))
  exact ⟨⟨k, fun x ↦ A.emb.injective ((hk _).trans (RingHom.congr_fun hi x).symm)⟩,
    RingHom.ext hk⟩

open scoped NormedField in
/-- Paper: Complete IV.1.8.5, p. 401. The prime on the unramified
extension is induced by the very same embedding. -/
theorem existsUnique_reduction (b : Above A) :
    ∃! w : Reduction D, ∀ x : 𝓞 Hur, ∃ y : normedFieldPlus A.C,
      b.embed ((x : Hur) : AlgebraicClosure H) = y.val ∧ A.red y = w.red x := by
  let f := b.embed.comp (maximalUnramifiedExtension H).subtype
  have hf (x : Hur) (hx : IsIntegral ℤ x) : f x ∈ normedFieldPlus A.C := by
    have h : IsIntegral (Valued.integer A.C) (f x) :=
      IsIntegral.map_of_comp_eq (algebraMap ℤ (Valued.integer A.C)) f
        (Subsingleton.elim _ _) hx
    exact Valued.integer.mem_iff_norm_le_one.mp
      ((Valuation.integer.integers (Valued.v : Valuation A.C _)).mem_of_integral h)
  let i : 𝓞 Hur →+* normedFieldPlus A.C :=
    (f.comp (algebraMap (𝓞 Hur) Hur)).codRestrict _ fun x ↦ hf x x.isIntegral_coe
  have hi (x : 𝓞 H) :
      i (algebraMap (𝓞 H) (𝓞 Hur) x) =
        A.integers (algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H) x) := by
    apply Subtype.ext
    have hx : ((algebraMap (𝓞 H) (𝓞 Hur) x : 𝓞 Hur) : Hur) =
        algebraMap H Hur (x : H) :=
      (IsScalarTower.algebraMap_apply (𝓞 H) (𝓞 Hur) Hur x).symm.trans
        (IsScalarTower.algebraMap_apply (𝓞 H) H Hur x)
    change A.emb (b.j ((↑(algebraMap (𝓞 H) (𝓞 Hur) x) : Hur) : AlgebraicClosure H)) = _
    rw [hx, ← IntermediateField.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply H Hur (AlgebraicClosure H), b.over]
    exact (RingHom.congr_fun A.extendsK (algebraMap H K (x : H))).trans
      (RingHom.congr_fun A.over (algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H) x)).symm
  let w : Reduction D :=
    ⟨A.red.comp i, fun x ↦ (congrArg A.red (hi x)).trans (RingHom.congr_fun A.residue _)⟩
  refine ⟨w, fun x ↦ ⟨i x, rfl, rfl⟩, ?_⟩
  rintro ⟨r, hr⟩ h
  suffices r = w.red by cases this; rfl
  apply RingHom.ext
  intro x
  obtain ⟨y, hy, hyr⟩ := h x
  exact hyr.symm.trans (congrArg A.red (Subtype.ext hy.symm))

/-- Paper: Complete IV.1.8.5, p. 401. The induced prime of the maximal unramified extension. -/
def Above.reduction (b : Above A) : Reduction D := (existsUnique_reduction b).exists.choose

/-- Paper: Complete IV.1.8.5, p. 401. Reduction of integral elements at that prime. -/
theorem Above.reduction_apply (b : Above A) (x : 𝓞 Hur) :
    ∃ y : normedFieldPlus A.C, b.embed ((x : Hur) : AlgebraicClosure H) = y.val ∧
      A.red y = b.reduction.red x := (existsUnique_reduction b).exists.choose_spec x

/-- Paper: Complete IV.1.8.5, p. 401. The coefficient map is restriction
of local Galois elements along the embedding above w. -/
theorem existsUnique_jw (b : Above A) :
    ∃! j : GK →ₜ* GH, ∀ s x, b.j (j s x) = s (b.j x) := by
  let L := AlgebraicClosure K
  let : Algebra (AlgebraicClosure H) L := b.j.toAlgebra
  have : IsScalarTower H (AlgebraicClosure H) L :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (IsScalarTower.algebraMap_apply H K L x).trans (b.over x).symm
  let r : GK →* GH := (AlgEquiv.restrictNormalHom (AlgebraicClosure H)).comp
    (AlgEquiv.restrictScalarsHom H)
  have hr (s : GK) (x : AlgebraicClosure H) : b.j (r s x) = s (b.j x) :=
    AlgEquiv.restrictNormal_commutes (s.restrictScalars H) _ x
  have hc : Continuous r := by
    apply continuous_of_tendsto_nhds_one
    refine Filter.tendsto_def.mpr fun U hU ↦ ?_
    obtain ⟨P, hP, hPU⟩ := (krullTopology_mem_nhds_one_iff H (AlgebraicClosure H) U).mp hU
    let basis := Module.finBasis H P
    have hfix : ∀ᶠ s in nhds (1 : GK), ∀ k,
        s (b.j (basis k : AlgebraicClosure H)) = b.j (basis k : AlgebraicClosure H) := by
      refine Filter.eventually_all.mpr fun k ↦ ?_
      have h := Algebra.IsIntegral.isIntegral (R := K) (b.j (basis k : AlgebraicClosure H))
      exact h.isLocallyConstant_apply.eventually_eq (1 : GK)
    filter_upwards [hfix] with s hs
    apply hPU
    refine (IntermediateField.mem_fixingSubgroup_iff P (r s)).mpr fun x hx ↦ ?_
    exact AlgEquiv.eq_of_eq_on_basis basis (r s)
      (fun k ↦ b.j.injective ((hr s _).trans (hs k))) ⟨x, hx⟩
  refine ⟨⟨r, hc⟩, hr, fun j hj ↦ ContinuousMonoidHom.ext fun s ↦ AlgEquiv.ext fun x ↦ ?_⟩
  exact b.j.injective ((hj s x).trans (hr s x).symm)

/-- Paper: Complete IV.1.8.5, p. 401. The homomorphism into the global Galois group. -/
def jw (b : Above A) : GK →ₜ* GH := (existsUnique_jw b).exists.choose

/-- Paper: Complete IV.1.8.5, p. 401. Restriction along the chosen embedding. -/
theorem jw_apply (s : GK) (x : AlgebraicClosure H) :
    b.j (jw b s x) = s (b.j x) := (existsUnique_jw b).exists.choose_spec s x

section

open Polynomial in
private theorem denseRange_closure_embedding {B L S T : Type*} [Field B] [NormedField L]
    [Algebra B L] [Field S] [Algebra B S] [IsAlgClosed S] [NormedField T] [NormedAlgebra L T]
    [Algebra B T] [IsScalarTower B L T] [Algebra.IsAlgebraic L T]
    (j : S →ₐ[B] T) (hd : DenseRange (algebraMap B L)) : DenseRange j := by
  refine Metric.denseRange_iff.mpr fun x δ hδ ↦ ?_
  let f := minpoly L x
  have hx := Algebra.IsIntegral.isIntegral (R := L) x
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos hx).ne'
  let ε := (δ / max ‖x‖ 1) ^ f.natDegree / (f.natDegree + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨g, hg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd (minpoly.monic hx) hε
  have hmap : (g.map (algebraMap B L)).map (algebraMap L T) =
      (g.map (algebraMap B S)).map j.toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq B L T]
    exact congrArg (fun m : B →+* T ↦ g.map m) (j.comp_algebraMap).symm
  obtain ⟨y, hy, hyδ⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval L x)
    (minpoly.monic hx) (hg.map (algebraMap B L)) (by rw [natDegree_map, ← hdeg]) hcoeff
    (hmap ▸ (IsAlgClosed.splits (g.map (algebraMap B S))).map j.toRingHom)
  rw [aroots_def, hmap] at hy
  have hyroot := (isRoot_of_mem_roots hy)
  obtain ⟨z, rfl⟩ := (IsAlgClosed.splits (g.map (algebraMap B S))).mem_range_of_isRoot
    (hg.map (algebraMap B S)).ne_zero hyroot
  have hmax : 0 < max ‖x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ' : ‖x - j z‖ < δ := by
    change ‖x - j z‖ < ((f.natDegree + 1) * ε) ^ (f.natDegree : ℝ)⁻¹ * max ‖x‖ 1 at hyδ
    dsimp only [ε] at hyδ
    rw [mul_div_cancel₀ _ (by positivity : (f.natDegree + 1 : ℝ) ≠ 0),
      ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ.le hmax.le),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (f.natDegree : ℝ) ≠ 0), Real.rpow_one,
      div_mul_cancel₀ _ hmax.ne'] at hyδ
    exact hyδ
  exact ⟨z, by simpa only [dist_eq_norm, norm_sub_rev] using hδ'⟩

private theorem gal_eq_of_dense_global {B L S T : Type*} [Field B] [NontriviallyNormedField L]
    [CompleteSpace L] [IsUltrametricDist L] [Algebra B L] [Field S] [Algebra B S]
    [IsAlgClosed S] [Field T] [Algebra L T] [Algebra B T] [IsScalarTower B L T]
    [Algebra.IsAlgebraic L T] (hd : DenseRange (algebraMap B L)) (j : S →ₐ[B] T)
    {s t : Gal(T/L)} (h : ∀ x, s (j x) = t (j x)) : s = t := by
  let : NormedField T := spectralNorm.normedField L T
  let : NormedAlgebra L T := spectralNorm.normedAlgebra L T
  have hj := denseRange_closure_embedding j hd
  have hc (u : Gal(T/L)) : Continuous u :=
    (AddMonoidHomClass.isometry_of_norm u fun x ↦ (spectralNorm_eq_of_equiv u x).symm).continuous
  exact AlgEquiv.ext (congrFun (hj.equalizer (hc s) (hc t) (funext h)))

end

/-- Paper: Complete IV.1.8.5, p. 401. The decomposition homomorphism is injective. -/
theorem jw_injective : Function.Injective (jw b) := by
  have hd := D.w.w.denseRange_algebraMap H
  rw [← TauCeti.normalizedNormedField_topology_eq K] at hd
  let j : AlgebraicClosure H →ₐ[H] AlgebraicClosure K :=
    { b.j with commutes' := fun x ↦ (b.over x).trans <|
        (IsScalarTower.algebraMap_apply H K (AlgebraicClosure K) x).symm }
  intro s t h
  refine @gal_eq_of_dense_global H K (AlgebraicClosure H) (AlgebraicClosure K) _
    (TauCeti.normalizedNontriviallyNormedField K) (TauCeti.normalizedNormedField_completeSpace K)
    (TauCeti.normalizedNormedField_isUltrametricDist K) _ _ _ _ _ _ _ _ _ hd j s t fun x ↦ ?_
  change s (b.j x) = t (b.j x)
  exact (jw_apply b s x).symm.trans ((congrArg (fun σ : GH ↦ b.j (σ x)) h).trans
    (jw_apply b t x))

/-- Paper: Complete IV.1.8.5, p. 401. D_w in G_H. -/
@[expose] def decompositionGroup (b : Above A) : Subgroup GH := (jw b).toMonoidHom.range

/-- Paper: Complete IV.1.8.5, p. 401. The image D̄_w in the unramified quotient. -/
@[expose] def residualGroup (w : Reduction D) : Subgroup ΠB := (delta w).toMonoidHom.range

section

open Algebra.FormallyUnramified in
private theorem unramified_eq_of_comp_eq {R S T U : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [CommRing T] [IsDomain T] [Algebra R T] [CommRing U] [Nontrivial U] [Algebra R U]
    (r : T →ₐ[R] U) (f g : S →ₐ[R] T) (h : r.comp f = r.comp g) : f = g := by
  have he : r (equalizerIdempotent f g) = 1 := by
    rw [map_equalizerIdempotent, h, equalizerIdempotent_self]
  apply equalizerIdempotent_eq_one_iff.mp
  have hcases := IsIdempotentElem.iff_eq_zero_or_one.mp (isIdempotentElem_equalizerIdempotent f g)
  refine hcases.resolve_left fun hz ↦ ?_
  rw [hz, map_zero] at he
  exact zero_ne_one he

private theorem gal_eq_of_reduction (w : Reduction D) (s t : ΠB)
    (h : ∀ x : 𝓞 Hur, w.red (RingOfIntegers.mapAlgHom s x) =
      w.red (RingOfIntegers.mapAlgHom t x)) : s = t := by
  let J := s.toAlgHom.fieldEqualizer t.toAlgHom
  let j := (maximalUnramifiedExtension H).val
  have hle : maximalUnramifiedExtension H ≤ J.map j := by
    conv_lhs => rw [maximalUnramifiedExtension_def]
    refine iSup₂_le fun L hL ↦ ?_
    have hinc : L ≤ maximalUnramifiedExtension H := by
      rw [maximalUnramifiedExtension_def]
      exact le_iSup₂_of_le L hL le_rfl
    obtain ⟨hfin, hu⟩ := hL
    let : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
    have : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
      Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
        by_cases hq : q.asIdeal = ⊥
        · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
          exact Algebra.isUnramifiedAt_bot
        · exact hu ⟨q.asIdeal, q.2, hq⟩
    let i := IntermediateField.inclusion hinc
    let fs := s.toAlgHom.comp i
    let ft := t.toAlgHom.comp i
    let : Algebra (𝓞 H) (AlgebraicClosure
        (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H))) :=
      (w.red.comp (algebraMap (𝓞 H) (𝓞 Hur))).toAlgebra
    let r : 𝓞 Hur →ₐ[𝓞 H] AlgebraicClosure
        (IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H)) :=
      { w.red with commutes' := fun _ ↦ rfl }
    have hmaps : RingOfIntegers.mapAlgHom fs = RingOfIntegers.mapAlgHom ft :=
      unramified_eq_of_comp_eq r _ _ (AlgHom.ext fun x ↦ h (RingOfIntegers.mapAlgHom i x))
    have he : fs.toRingHom = ft.toRingHom := IsFractionRing.ringHom_ext fun x ↦
      congrArg (fun u : 𝓞 Hur ↦ (u : Hur)) (AlgHom.congr_fun hmaps x)
    intro x hx
    exact ⟨i ⟨x, hx⟩, RingHom.congr_fun he ⟨x, hx⟩, rfl⟩
  apply AlgEquiv.ext
  intro x
  obtain ⟨y, hy, hyx⟩ := hle x.property
  have he : y = x := j.injective hyx
  exact he ▸ hy

end

/-- Paper: Complete IV.1.8.5, p. 401. Unramifiedness on the coefficient side. -/
theorem jw_unramified (s : GK) :
    letI := maximalUnramifiedExtension_normal (H := H)
    AlgEquiv.restrictNormalHom Hur (jw b s) = delta b.reduction (res A s) := by
  let _ := maximalUnramifiedExtension_normal (H := H)
  let t := AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (jw b s)
  apply gal_eq_of_reduction b.reduction
  intro x
  let x' := RingOfIntegers.mapAlgHom t x
  obtain ⟨y, hy, hyr⟩ := b.reduction_apply x
  obtain ⟨z, hz, hzr⟩ := res_spec A s _ y hy
  obtain ⟨z', hz', hz'r⟩ := b.reduction_apply x'
  have hx' : b.j ((x' : Hur) : AlgebraicClosure H) = s (b.j ((x : Hur) : AlgebraicClosure H)) := by
    exact (congrArg b.j (AlgEquiv.restrictNormalHom_apply _ (jw b s) (x : Hur))).trans (jw_apply b s _)
  have he : z' = z := Subtype.ext (hz'.symm.trans ((congrArg A.emb hx').trans hz))
  obtain ⟨u, hu, hur⟩ := delta_apply b.reduction (res A s) x
  have hu' : u = RingOfIntegers.mapAlgHom (delta b.reduction (res A s)) x := Subtype.ext hu
  calc
    b.reduction.red x' = A.red z' := hz'r.symm
    _ = A.red z := congrArg A.red he
    _ = res A s (A.red y) := hzr
    _ = b.reduction.red u := ((congrArg (res A s) hyr).trans hur.symm)
    _ = b.reduction.red _ := congrArg b.reduction.red hu'

/-- Paper: Complete IV.1.8.5, p. 401. The closed procyclic image of
arithmetic Frobenius, allowing a proper quotient of G_k. -/
theorem residual_procyclic (w : Reduction D) :
    residualGroup w = (Subgroup.zpowers (delta w (frobeniusAt D))).topologicalClosure := by
  let G := GrpCat.of (Multiplicative ℤ)
  let η := (ProfiniteGrp.ProfiniteCompletion.eta G).hom
  let f := (delta w).comp (degree D).symm.toContinuousMonoidHom
  have hη : DenseRange η := ProfiniteGrp.ProfiniteCompletion.denseRange G
  have hpow (n : ℤ) : f (η (Multiplicative.ofAdd n)) = delta w (frobeniusAt D) ^ n := by
    have hgen : Multiplicative.ofAdd (1 : ℤ) ^ n = Multiplicative.ofAdd n := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul, mul_one]
    calc
      f (η (Multiplicative.ofAdd n)) = f (η (Multiplicative.ofAdd (1 : ℤ) ^ n)) :=
        congrArg (fun m : Multiplicative ℤ ↦ f (η m)) hgen.symm
      _ = f (η (Multiplicative.ofAdd (1 : ℤ))) ^ n :=
        (congrArg f (map_zpow η (Multiplicative.ofAdd (1 : ℤ)) n)).trans (map_zpow f _ _)
      _ = delta w (frobeniusAt D) ^ n :=
        congrArg (fun x ↦ delta w x ^ n) ((degree D).injective
          (((degree D).apply_symm_apply (η (Multiplicative.ofAdd (1 : ℤ)))).trans
            (degree_frobenius D).symm))
  have himage : f '' Set.range η = (Subgroup.zpowers (delta w (frobeniusAt D)) : Set ΠB) := by
    rw [← Set.range_comp]
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n.toAdd, (hpow n.toAdd).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Multiplicative.ofAdd n, hpow n⟩
  have : T2Space ΠB := krullTopology_t2
  apply SetLike.coe_injective
  rw [Subgroup.topologicalClosure_coe, ← himage,
    ← image_closure_of_isCompact (s := Set.range ⇑η) (f := ⇑f)
      isClosed_closure.isCompact f.continuous.continuousOn,
    hη.closure_range, Set.image_univ]
  exact ((degree D).symm.surjective.range_comp (delta w)).symm

section Large

variable {B : Base D}

/-- Paper: Complete (IV.1.8.5.1), p. 401. Restrict a cover of the larger
generic locus using only boundedness on the integers. -/
@[expose] def largeFamily (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (Y : LargeGenericCover M) : Family M (Zv B) where
  alg U := Y.alg (toLarge h U)
  pull {U T} f :=
    let d := (discreteArrow_unique f).exists.choose
    (Y.act d.d (toLarge h T)).toRingHom.comp
      (Y.pull (U := toLarge h U) (V := (toLarge h T).scalar d.d) (d.large h))

section

private theorem chosen_discreteArrow_spec {U T : X M B} (f : LocalCompletion.Arrow (Zv B) U T) :
    let d := (discreteArrow_unique f).exists.choose
    Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom d.d = f.a ∧ d.φ = f.φ := by
  let hd := (discreteArrow_unique f).exists.choose_spec
  exact ⟨congrArg LocalCompletion.Arrow.a hd, congrArg LocalCompletion.Arrow.φ hd⟩

open scoped TensorProduct in
private theorem large_arrow_cartesian (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (Y : LargeGenericCover M) {U T : X M B} (f : LocalCompletion.Arrow (Zv B) U T)
    (d : DiscreteArrow U T) (hd : d.φ = f.φ) :
    Cartesian (R := Y.alg (toLarge h U)) (S := Y.alg (toLarge h T)) f
      ((Y.act d.d (toLarge h T)).toRingHom.comp
        (Y.pull (U := toLarge h U) (V := (toLarge h T).scalar d.d) (d.large h))) := by
  rcases f with ⟨a, ha, φ, hc, hp⟩
  change d.φ = φ at hd
  subst φ
  simp only [Cartesian]
  let V := (toLarge h T).scalar d.d
  let k := d.large h
  let : Algebra (toLarge h U).test.carrier V.test.carrier := k.hom.toRingHom.toAlgebra
  let e := AlgEquiv.ofBijective (baseChangeHom M k (Y.pull k) (Y.over k)) (Y.cartesian k)
  refine ⟨e.trans (Y.act d.d (toLarge h T)), fun x ↦ ?_⟩
  let : Algebra (toLarge h U).test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp k.hom.toRingHom).toAlgebra
  have : IsScalarTower (toLarge h U).test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have he : baseChangeHom M k (Y.pull k) (Y.over k) (1 ⊗ₜ x) =
      algebraMap V.test.carrier (Y.alg V).obj 1 * Y.pull k x :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  change Y.act d.d (toLarge h T) (baseChangeHom M k (Y.pull k) (Y.over k) (1 ⊗ₜ x)) = _
  rw [he, map_one, one_mul]
  rfl

private theorem large_arrow_one (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (Y : LargeGenericCover M) {U : X M B} (d : DiscreteArrow U U)
    (ha : d.d = 1) (hφ : d.φ = 𝟙 U.test) :
    (Y.act d.d (toLarge h U)).toRingHom.comp
      (Y.pull (U := toLarge h U) (V := (toLarge h U).scalar d.d) (d.large h)) =
      RingHom.id _ := by
  rcases d with ⟨a, φ, hc, hp⟩
  change a = 1 at ha
  subst a
  let V := toLarge h U
  let f := (DiscreteArrow.mk 1 φ hc hp).large h
  have hf : f ≫ (scalarEndoOneIso M V.toTestOverX).hom = 𝟙 V.toTestOverX := by
    apply TestOverX.Hom.ext
    change φ ≫ 𝟙 U.test = 𝟙 U.test
    exact (Category.comp_id φ).trans hφ
  apply RingHom.ext
  intro x
  change Y.act 1 V (Y.pull (U := V) (V := V.scalar 1) f x) = x
  rw [Y.act_one, ← RingHom.comp_apply, ← Y.pull_comp, hf, Y.pull_id]
  rfl

private theorem large_arrow_mul (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (Y : LargeGenericCover M) {U T R : X M B} (d : DiscreteArrow U T)
    (e : DiscreteArrow T R) (j : DiscreteArrow U R) (ha : j.d = d.d * e.d)
    (hφ : j.φ = d.φ ≫ e.φ) :
    (Y.act j.d (toLarge h R)).toRingHom.comp
      (Y.pull (U := toLarge h U) (V := (toLarge h R).scalar j.d) (j.large h)) =
      ((Y.act e.d (toLarge h R)).toRingHom.comp
        (Y.pull (U := toLarge h T) (V := (toLarge h R).scalar e.d) (e.large h))).comp
      ((Y.act d.d (toLarge h T)).toRingHom.comp
        (Y.pull (U := toLarge h U) (V := (toLarge h T).scalar d.d) (d.large h))) := by
  rcases j with ⟨a, φ, hc, hp⟩
  change a = d.d * e.d at ha
  subst a
  let W := toLarge h R
  let f := (DiscreteArrow.mk (d.d * e.d) φ hc hp).large h
  have hf : f ≫ (scalarEndoMulIso M d.d e.d W.toTestOverX).hom =
      d.large h ≫ scalarEndoMap M d.d (e.large h) := by
    apply TestOverX.Hom.ext
    change φ ≫ 𝟙 R.test = d.φ ≫ e.φ
    exact (Category.comp_id φ).trans hφ
  apply RingHom.ext
  intro x
  change Y.act (d.d * e.d) W (Y.pull (U := toLarge h U) (V := W.scalar (d.d * e.d)) f x) =
    Y.act e.d W (Y.pull (U := toLarge h T) (V := W.scalar e.d) (e.large h)
      (Y.act d.d (toLarge h T)
        (Y.pull (U := toLarge h U) (V := (toLarge h T).scalar d.d) (d.large h) x)))
  rw [Y.act_mul, ← RingHom.comp_apply, ← Y.pull_comp, hf,
    Y.pull_comp (U := toLarge h U) (V := (toLarge h T).scalar d.d)
      (W := (W.scalar e.d).scalar d.d), RingHom.comp_apply]
  exact congrArg (Y.act e.d W)
    (Y.natural d.d (U := toLarge h T) (V := W.scalar e.d) (e.large h) _)

end

/-- Paper: Complete (IV.1.8.5.1), p. 401. The larger generic pullback satisfies discrete descent. -/
theorem large_discrete (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (Y : LargeGenericCover M) : ∃ T : W M B, T.toFamily = largeFamily h Y := by
  let i := Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom
  have hi : Function.Injective i := Units.map_injective (RingHom.injective (algebraMap F _))
  refine ⟨⟨largeFamily h Y, ?_, ?_, ?_⟩, rfl⟩
  · intro U T f
    exact large_arrow_cartesian h Y f _ (chosen_discreteArrow_spec f).2
  · intro U f ha hφ
    obtain ⟨hd, hf⟩ := chosen_discreteArrow_spec f
    exact large_arrow_one h Y _ (hi (hd.trans (ha.trans (map_one i).symm))) (hf.trans hφ)
  · intro U T R f g j ha hφ
    obtain ⟨hf, hfφ⟩ := chosen_discreteArrow_spec f
    obtain ⟨hg, hgφ⟩ := chosen_discreteArrow_spec g
    obtain ⟨hj, hjφ⟩ := chosen_discreteArrow_spec j
    exact large_arrow_mul h Y _ _ _
      (hi (hj.trans (ha.trans ((congrArg₂ (· * ·) hf hg).symm.trans (map_mul i _ _).symm))))
      (hjφ.trans (hφ.trans (congrArg₂ (· ≫ ·) hfφ hgφ).symm))

/-- Paper: Complete IV.1.8.5, p. 401. The completed discrete cover on either generic fibre. -/
@[expose] def largeObj (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (Y : LargeGenericCover M) : W M B where
  toFamily := largeFamily h Y
  cartesian := (large_discrete h Y).choose_spec ▸ (large_discrete h Y).choose.cartesian
  identity := (large_discrete h Y).choose_spec ▸ (large_discrete h Y).choose.identity
  composition := (large_discrete h Y).choose_spec ▸ (large_discrete h Y).choose.composition

/-- Paper: Complete IV.1.8.5, p. 401. Base change of maps intertwines every scalar. -/
theorem large_natural (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    {Y Y' : LargeGenericCover M} (f : Y ⟶ Y') {U T : X M B}
    (d : LocalCompletion.Arrow (Zv B) U T) (x : (Y'.alg (toLarge h U)).obj) :
    f.app (toLarge h T) ((largeObj h Y').pull d x) =
      (largeObj h Y).pull d (f.app (toLarge h U) x) := by
  let a := (discreteArrow_unique d).exists.choose
  let φ := a.large h
  calc
    _ = Y.act a.d (toLarge h T)
        (f.app ((toLarge h T).scalar a.d) (Y'.pull φ x)) :=
      (f.comm a.d (toLarge h T) (Y'.pull φ x)).symm
    _ = _ := congrArg (Y.act a.d (toLarge h T)) (f.naturality φ x)

/-- Paper: Complete (IV.1.8.5.1), p. 401. The morphism into 𝒳_η on finite étale covers. -/
@[expose] def largePull (M : IntegralModel c)
    (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    LargeGenericCover M ⥤ W M B where
  obj := largeObj h
  map f := ⟨fun U ↦ f.app (toLarge h U), large_natural h f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete IV.1.8.5, p. 401. Pullback of integral covers factors through the large locus. -/
theorem largePull_integral (M : IntegralModel c)
    (h : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    restrictIntegralToLarge M ⋙ largePull M h = left M B := by
  rfl

end Large

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete IV.1.8.5, p. 401. Transport through the equivalence
of generic loci of Corollary IV.1.5.2.1. -/
@[expose] def largeCoordinates (M : IntegralModel c) :
    Aut (largeGenericFiberFunctor M Ω) →ₜ* GH × Dhat :=
  (arithPiToProd F H H Ω).comp (genericToLargePi M Ω).symm.toContinuousMonoidHom

variable {p : Points M A} (e : Coordinates p)

/-- Paper: Complete (IV.1.8.5.1) (iv:decomposition), p. 401. Send
((g,s),d) to (j_w(s),d), retaining the original discrete labels. -/
@[expose] def decompositionMap (b : Above A) (p : Points M A) :
    Aut (fiber (point p .arith)) →ₜ* GH × Dhat :=
  ((jw b).comp (p.genericProjection.comp (rightPi (point p .arith)))).prod
    (scalar (point p .arith))

/-- Paper: Complete IV.1.8.5, p. 401. The formula in (IV.1.8.5.1) in matching coordinates. -/
theorem decomposition_apply (x : middle p .arith) :
    decompositionMap b p ((intergroup p .arith).symm x) =
      (jw b (e.overK x.val.1).2, x.val.2) := by
  let γ := (intergroup p .arith).symm x
  have h := intergroup_apply p .arith γ
  have hx : intergroup p .arith γ = x := (intergroup p .arith).apply_symm_apply x
  rw [hx] at h
  have hr : rightPi (point p .arith) γ = x.val.1 := (congrArg Prod.fst h).symm
  exact Prod.ext (congrArg (jw b) ((congrArg p.genericProjection hr).trans
    (e.coefficientsK x.val.1).symm)) (congrArg Prod.snd h).symm

/-- Paper: Complete (IV.1.8.5.1), p. 401. The formula is induced by
the actual pullback to W_η and the identification with the smaller locus. -/
theorem decomposition (p : Points M A) :
    let T := largePull M (B := generic D) (Or.inl rfl)
    ∃ path : largeGenericFiberFunctor M Ω ≅ T ⋙ fiber (point p .arith),
      ∀ γ, largeCoordinates Ω M (induced T path γ) = decompositionMap b p γ := by sorry

section

private theorem induced_refl_component {J L : Type 1} [Category.{1} J] [Category.{1} L]
    (T : J ⥤ L) (Φ : L ⥤ FintypeCat.{0}) (γ : Aut Φ) (Y : J) :
    (induced T (Iso.refl (T ⋙ Φ)) γ).asIso.hom.app Y = γ.asIso.hom.app (T.obj Y) := by
  rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rfl

private def largePull_geometricHom (Y : LargeGenericCover M) :
    (restrict M (extendGeneric A)).obj (largeObj (B := generic D) (Or.inl rfl) Y) ⟶
      largeObj (B := geometric A) (Or.inr ⟨A, rfl⟩) Y := by
  let q : LocalCompletion.Map (Zv (geometric A)) (Zv (generic D)) := ⟨extendGeneric A, le_rfl⟩
  let h₁ : generic D = generic D ∨ ∃ A' : ClosureData D, generic D = geometric A' := Or.inl rfl
  let h₂ : geometric A = generic D ∨ ∃ A' : ClosureData D, geometric A = geometric A' :=
    Or.inr ⟨A, rfl⟩
  refine ⟨fun _ ↦ AlgHom.id _ _, fun {U T} f x ↦ ?_⟩
  let g := q.onArrow f
  let d₁ := (discreteArrow_unique g).exists.choose
  let d₂ := (discreteArrow_unique f).exists.choose
  have hφ : d₁.φ = d₂.φ :=
    (chosen_discreteArrow_spec g).2.trans (chosen_discreteArrow_spec f).2.symm
  have hd : d₁.d = d₂.d := Units.map_injective (RingHom.injective (algebraMap F _))
    ((chosen_discreteArrow_spec g).1.trans (chosen_discreteArrow_spec f).1.symm)
  change Y.act d₂.d (toLarge h₂ T)
      (Y.pull (U := toLarge h₂ U) (V := (toLarge h₂ T).scalar d₂.d) (d₂.large h₂) x) =
    Y.act d₁.d (toLarge h₁ (q.onTest T))
      (Y.pull (U := toLarge h₁ (q.onTest U)) (V := (toLarge h₁ (q.onTest T)).scalar d₁.d)
        (d₁.large h₁) x)
  clear_value d₁ d₂
  rcases d₁ with ⟨a₁, φ₁, hc₁, hp₁⟩
  rcases d₂ with ⟨a₂, φ₂, hc₂, hp₂⟩
  change a₁ = a₂ at hd
  change φ₁ = φ₂ at hφ
  subst a₁
  subst φ₁
  rfl

end

/-- Paper: Complete IV.1.8.5, p. 401. W_C maps to the large generic
locus by the same pullback followed by the extension of coefficients. -/
theorem geometric_decomposition (p : Points M A) :
    let T := largePull M (B := geometric A) (Or.inr ⟨A, rfl⟩)
    ∃ path : largeGenericFiberFunctor M Ω ≅ T ⋙ fiber p.pc,
      ∀ γ, largeCoordinates Ω M (induced T path γ) = (1, scalar p.pc γ) := by
  let T₁ := largePull M (B := generic D) (Or.inl rfl)
  let T₂ := largePull M (B := geometric A) (Or.inr ⟨A, rfl⟩)
  let R := restrict M (extendGeneric A)
  obtain ⟨b⟩ := above_nonempty A
  obtain ⟨path, hpath⟩ := decomposition b Ω p
  refine ⟨path, fun γ ↦ ?_⟩
  have hγ (Y : LargeGenericCover M) :
      γ.asIso.hom.app (T₂.obj Y) = γ.asIso.hom.app (R.obj (T₁.obj Y)) := by
    have hn := γ.asIso.hom.naturality (largePull_geometricHom Y)
    change 𝟙 _ ≫ γ.asIso.hom.app (T₂.obj Y) =
      γ.asIso.hom.app (R.obj (T₁.obj Y)) ≫ 𝟙 _ at hn
    exact (Category.id_comp _).symm.trans (hn.trans (Category.comp_id _))
  have hfrom (Y : LargeGenericCover M) :
      (fromC p γ).asIso.hom.app (T₁.obj Y) = γ.asIso.hom.app (R.obj (T₁.obj Y)) :=
    induced_refl_component R (fiber p.pc) γ (T₁.obj Y)
  have hmap : induced T₂ path γ = induced T₁ path (fromC p γ) := by
    refine (induced_apply T₂ path γ).trans (Eq.trans ?_ (induced_apply T₁ path (fromC p γ)).symm)
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    exact congrArg (fun f ↦ path.hom.app Y ≫ f ≫ path.inv.app Y)
      ((hγ Y).trans (hfrom Y).symm)
  refine (congrArg (largeCoordinates Ω M) hmap).trans ((hpath (fromC p γ)).trans ?_)
  have h := (intergroup_apply p .arith (fromC p γ)).symm.trans (generic_horizontal p γ)
  have hr : rightPi (point p .arith) (fromC p γ) = p.fromC (rightPi p.pc γ) := congrArg Prod.fst h
  change (jw b (p.genericProjection (rightPi (point p .arith) (fromC p γ))),
    scalar (point p .arith) (fromC p γ)) = _
  have hs : scalar (point p .arith) (fromC p γ) = scalar p.pc γ := congrArg Prod.snd h
  refine Prod.ext ?_ hs
  exact (congrArg (fun σ : Aut p.η ↦ jw b (p.genericProjection σ)) hr).trans
    ((congrArg (jw b) (p.geometric_coefficients (rightPi p.pc γ))).trans (map_one (jw b)))

end Masullo.PartIV.Chapter1.IntermediateQuotient
