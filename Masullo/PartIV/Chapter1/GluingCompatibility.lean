module

public import Masullo.PartIV.Chapter1.GluingFixed
public import Masullo.PartIV.Chapter1.GluingRows
import Masullo.PartIV.Chapter1.GluingCompatibility_Imports

/-! Complete IV.1.5.1 (2026-12-13), arcs, the special fibre and Lemma IV.1.5.1.1 (pp. 388–389). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

open LocalChart

/-- Paper: Complete IV.1.5.1, p. 388. Evaluation at a field-valued
endpoint of a chart, with the resulting normalized rank-one point. -/
structure ChartEndpoint {v : ChartPlace H} (W : IntegralLocalTest M v.w)
    (Z : TestOverX M) (ρ : ℝ) where
  field : RankOneFieldTest Z
  map : W.toTestOverX ⟶ Z
  point : RankOneSpectrum W.test (W.pt.coord 1) ρ
  norm : ∀ a, point.seminorm a =
    normalizedSpectralNorm Z.test (Z.pt.coord 1) ρ (map.hom.toRingHom a)

section

private theorem chart_spectrum_nonempty (U : TestOverX M) [Nontrivial U.test.carrier]
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := by
  by_contra! h
  have hz := (normalizedSpectralNorm_spec U.test _ hu (U.pt.isTopologicallyNilpotent 1)
    ρ hρ hρ').2.2.2.2.2.2.1 1
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

private theorem field_spectral_eq {U : TestOverX M} (hf : RankOneFieldTest U)
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (a : U.test.carrier) :
    normalizedSpectralNorm U.test (U.pt.coord 1) ρ a = x.seminorm a := by
  let := hf.1.toField
  have hplus (z : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : U.test.carrier)
      (hb : z.seminorm b < 1) : b ∈ U.test.plus := by
    by_cases h : b = 0
    · exact h.symm ▸ U.test.plus.zero_mem
    refine (hf.2.2 b).resolve_right fun hi ↦ ?_
    rw [Ring.inverse_eq_inv] at hi
    have hc := (mul_le_of_le_one_right (apply_nonneg z.seminorm b)
      (z.le_one_on_plus _ hi)).trans_lt hb
    rw [← map_mul, mul_inv_cancel₀ h, map_one] at hc
    exact (lt_irrefl 1) hc
  have hlt (z w : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : U.test.carrier)
      (hb : z.seminorm b < 1) : w.seminorm b < 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ hb
    have h := w.le_one_on_plus _ (hplus z (b ^ n / U.pt.coord 1) (by
      rw [map_div₀, map_pow, z.normalized, div_lt_one hρ]
      exact hn))
    rw [map_div₀, map_pow, w.normalized, div_le_one hρ] at h
    by_contra! hn
    exact hρ'.not_ge ((one_le_pow₀ hn).trans h)
  let abv (z : RankOneSpectrum U.test (U.pt.coord 1) ρ) : AbsoluteValue U.test.carrier ℝ :=
    MulRingNorm.toAbsoluteValue
      { z.seminorm with
        eq_zero_of_map_eq_zero' := fun b hb ↦ by
          by_contra h
          exact ((isUnit_iff_ne_zero.mpr h).map z.seminorm).ne_zero hb }
  have he (y : RankOneSpectrum U.test (U.pt.coord 1) ρ) : abv y = abv x := by
    have heq : (abv y).IsEquiv (abv x) :=
      AbsoluteValue.isEquiv_iff_lt_one_iff.mpr (fun b ↦ ⟨hlt y x b, hlt x y b⟩)
    exact heq.eq_of_apply_eq hu.ne_zero (y.normalized.trans_ne hρ'.ne)
      (y.normalized.trans x.normalized.symm)
  have : Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := ⟨x⟩
  rw [normalizedSpectralNorm, show Set.range (fun y : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦
      y.seminorm a) = {x.seminorm a} from
    Set.range_eq_singleton_iff.mpr (fun y ↦ DFunLike.congr_fun (he y) a), csSup_singleton]

private theorem chart_endpoint_nonempty {w : ChartPlace H} (W : IntegralLocalTest M w.w)
    {Z : TestOverX M} (φ : W.toTestOverX ⟶ Z) (hf : RankOneFieldTest Z)
    (hu : IsUnit (Z.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nonempty (ChartEndpoint (v := w) W Z ρ) := by
  have := hf.1.nontrivial
  obtain ⟨x⟩ := chart_spectrum_nonempty Z hu hρ hρ'
  let f := φ.hom.toRingHom
  let p : MulRingSeminorm W.test.carrier :=
    { toFun := fun a ↦ x.seminorm (f a)
      map_zero' := by rw [map_zero, map_zero]
      add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add x.seminorm _ _
      neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
      map_one' := by rw [map_one, map_one]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
  let q : RankOneSpectrum W.test (W.pt.coord 1) ρ :=
    ⟨p, x.continuous_seminorm.comp φ.hom.continuous_toRingHom,
      fun a ha ↦ x.le_one_on_plus _ (φ.hom.map_mem_plus a ha),
      (congrArg x.seminorm (congrArg (fun p ↦ p.coord 1) φ.map_pt)).trans x.normalized⟩
  exact ⟨⟨hf, φ, q, fun a ↦ (field_spectral_eq hf hu hρ hρ' x (f a)).symm⟩⟩

end

section

private theorem iso_ext_tmul {R A S E : Type*} [CommRing R] [CommRing A] [CommRing S]
    [CommRing E] [Algebra R A] [Algebra R S] [Algebra A E]
    {f g : (A ⊗[R] S) ≃ₐ[A] E} (h : ∀ s, f (1 ⊗ₜ[R] s) = g (1 ⊗ₜ[R] s)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro a s
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

private theorem chart_local_iso (P : C.Normalization) (v : ChartPlace H)
    (W : IntegralLocalTest M v.w) :
    letI := W.test.algebraMapB.toAlgebra
    letI := W.toV.toAlgebra
    ∃ e : (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
        (C.Y.cover.alg W.toTestOverX).obj,
      ∀ s, e (1 ⊗ₜ[𝓞 H] s) =
        C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s) := by
  let V := v.w.adicCompletionIntegers H
  let := W.test.algebraMapB.toAlgebra
  let := W.toV.toAlgebra
  have : IsScalarTower (𝓞 H) V W.test.carrier := IsScalarTower.of_algebraMap_eq
    fun b ↦ (RingHom.congr_fun W.commutes b).symm
  obtain ⟨e, he, _⟩ := P.baseChange v
  refine ⟨(Algebra.TensorProduct.cancelBaseChange (𝓞 H) V W.test.carrier W.test.carrier
    P.P.V.unop.obj).symm.trans ((Algebra.TensorProduct.congr
      (AlgEquiv.refl : W.test.carrier ≃ₐ[W.test.carrier] W.test.carrier) e).trans
        (C.integralIso v W)), fun s ↦ ?_⟩
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply]
  rw [Algebra.TensorProduct.map_tmul]
  exact congrArg (fun y ↦ C.integralIso v W (1 ⊗ₜ[V] y)) (he s)

private theorem isom_points_map (P : C.Normalization) {U Z : TestOverX M} (φ : U ⟶ Z)
    (a : (P.J U).alg.obj →ₐ[U.test.carrier] U.test.carrier) (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := Z.test.algebraMapB.toAlgebra
    letI := φ.hom.toRingHom.toAlgebra
    C.Y.cover.pullbackMap φ ((P.J U).points (𝟙 U) a (1 ⊗ₜ[𝓞 H] s)) =
      (P.J U).points φ ((Algebra.ofId U.test.carrier Z.test.carrier).comp a)
        (1 ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := Z.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let j := P.J U
  let ψ := Algebra.ofId U.test.carrier Z.test.carrier
  let β := baseChangeHom M φ (C.Y.cover.pullbackMap φ) (C.Y.cover.pullbackMap_algebraMap φ)
  let α : (U.test.carrier ⊗[U.test.carrier] (C.Y.cover.alg U).obj) →ₐ[U.test.carrier]
      (C.Y.cover.alg U).obj :=
    baseChangeHom M (𝟙 U) (C.Y.cover.pullbackMap (𝟙 U)) (C.Y.cover.pullbackMap_algebraMap (𝟙 U))
  have h (z : U.test.carrier ⊗[U.test.carrier] (C.Y.cover.alg U).obj) :
      C.Y.cover.pullbackMap φ (α z) =
        β (Algebra.TensorProduct.map ψ (AlgHom.id _ (C.Y.cover.alg U).obj) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      show C.Y.cover.pullbackMap φ
          (algebraMap U.test.carrier (C.Y.cover.alg U).obj b * C.Y.cover.pullbackMap (𝟙 U) x) =
        algebraMap Z.test.carrier (C.Y.cover.alg Z).obj (φ.hom.toRingHom b) *
          C.Y.cover.pullbackMap φ x
      rw [map_mul, C.Y.cover.pullbackMap_id, RingHom.id_apply]
      exact congrArg (· * C.Y.cover.pullbackMap φ x)
        (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap φ) b)
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (congrArg (C.Y.cover.pullbackMap φ) (j.points_spec (𝟙 U) a s)).trans
    ((h _).trans ((congrArg β (j.natural ψ a s)).trans (j.points_spec φ (ψ.comp a) s).symm))

end

section

private theorem chart_agreement_idempotent (P : C.Normalization) (v : ChartPlace H)
    (W : IntegralLocalTest M v.w)
    (e : letI := W.test.algebraMapB.toAlgebra
         (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) :
    ∃ d : W.test.carrier, IsIdempotentElem d ∧
      ∀ {Z : TestOverX M} (φ : W.toTestOverX ⟶ Z) (hf : RankOneFieldTest Z),
        letI := W.test.algebraMapB.toAlgebra
        letI := Z.test.algebraMapB.toAlgebra
        (∀ s : P.P.V.unop.obj, C.Y.cover.pullbackMap φ (e (1 ⊗ₜ[𝓞 H] s)) =
          P.prescribed Z hf (1 ⊗ₜ[𝓞 H] s)) ↔ φ.hom.toRingHom d = 1 := by
  let U := W.toTestOverX
  let := U.test.algebraMapB.toAlgebra
  obtain ⟨f, hf⟩ := chart_local_iso P v W
  let j := P.J U
  let a : j.alg.obj →ₐ[U.test.carrier] U.test.carrier := (j.points (𝟙 U)).symm e
  let b : j.alg.obj →ₐ[U.test.carrier] U.test.carrier := (j.points (𝟙 U)).symm f
  have : Algebra.FormallyUnramified U.test.carrier j.alg.obj := inferInstance
  let d := Algebra.FormallyUnramified.equalizerIdempotent a b
  refine ⟨d, Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent a b, ?_⟩
  intro Z φ hZ
  let := Z.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let ψ := Algebra.ofId U.test.carrier Z.test.carrier
  let W' : IntegralLocalTest M v.w :=
    ⟨Z, φ.hom.toRingHom.comp W.toV, φ.hom.continuous_toRingHom.comp W.continuous_toV,
      fun z ↦ φ.hom.map_mem_plus _ (W.map_plus z),
      by rw [RingHom.comp_assoc, W.commutes, φ.hom.commutes]⟩
  have hb (s : P.P.V.unop.obj) :
      C.Y.cover.pullbackMap φ (f (1 ⊗ₜ[𝓞 H] s)) = P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s) := by
    refine (congrArg (C.Y.cover.pullbackMap φ) (hf s)).trans ?_
    refine ((C.integralIso_spec v).natural (W := W) (Z := W') ⟨φ, rfl⟩ 1
      (P.atPlace v s)).trans ?_
    rw [map_one]
    exact (P.prescribed_spec.local_eq v W' hZ s).symm
  have ha' (s : P.P.V.unop.obj) := isom_points_map P (U := U) φ a s
  have hb' (s : P.P.V.unop.obj) := isom_points_map P (U := U) φ b s
  simp only [a, b, Equiv.apply_symm_apply, j] at ha' hb'
  have heval : (∀ s : P.P.V.unop.obj,
      C.Y.cover.pullbackMap φ (e (1 ⊗ₜ[𝓞 H] s)) = P.prescribed Z hZ (1 ⊗ₜ[𝓞 H] s)) ↔
      ψ.comp a = ψ.comp b := by
    constructor
    · intro he
      apply (j.points φ).injective
      exact iso_ext_tmul fun s ↦ (ha' s).symm.trans ((he s).trans ((hb s).symm.trans (hb' s)))
    · intro he s
      exact (ha' s).trans ((congrArg (fun k ↦ j.points φ k (1 ⊗ₜ[𝓞 H] s)) he).trans
        ((hb' s).symm.trans (hb s)))
  rw [heval, ← Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff, ←
    Algebra.FormallyUnramified.map_equalizerIdempotent a b ψ]
  rfl

private theorem idempotent_value_clopen {U : TestOverX M} (d : U.test.carrier)
    (hd : IsIdempotentElem d) :
    IsClopen {x : RankOneSpectrum U.test (U.pt.coord 1) ρ | x.seminorm d = 1} := by
  have hc : Continuous fun x : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦ x.seminorm d :=
    (continuous_apply d).comp continuous_induced_dom
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have he : {x : RankOneSpectrum U.test (U.pt.coord 1) ρ | x.seminorm d = 1} =
      {x | x.seminorm d = 0}ᶜ := by
    ext x
    exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
      fun h₀ ↦ (IsIdempotentElem.eq_zero_or_one (hd.map x.seminorm)).resolve_left h₀⟩
  rw [he]
  exact (isClosed_eq hc continuous_const).isOpen_compl

private theorem endpoint_idempotent {v : ChartPlace H} {W : IntegralLocalTest M v.w}
    {Z : TestOverX M} (x : ChartEndpoint (v := v) W Z ρ) (hu : IsUnit (Z.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) (d : W.test.carrier) (hd : IsIdempotentElem d) :
    x.map.hom.toRingHom d = 1 ↔ x.point.seminorm d = 1 := by
  let := x.field.1.toField
  obtain ⟨z⟩ := chart_spectrum_nonempty Z hu hρ hρ'
  rw [x.norm, field_spectral_eq x.field hu hρ hρ' z]
  rcases IsIdempotentElem.eq_zero_or_one (hd.map x.map.hom.toRingHom) with h | h
  · simp only [h, map_zero, zero_ne_one]
  · simp only [h, map_one]

private theorem tail_agrees_iff {P : C.Normalization} {A : AdmissibleFamily M ρ}
    (t : P.Tail A) (i : ℕ) (hi : t.start ≤ i) (hf : RankOneFieldTest (A.member i)) :
    t.Agrees i ↔ ∀ s : P.P.V.unop.obj,
      letI := (A.member i).test.algebraMapB.toAlgebra
      t.atIndex i hi (1 ⊗ₜ[𝓞 H] s) = P.prescribed (A.member i) hf (1 ⊗ₜ[𝓞 H] s) := by
  let := (A.member i).test.algebraMapB.toAlgebra
  exact ⟨fun ⟨_, _, h⟩ s ↦ DFunLike.congr_fun h _, fun h ↦ ⟨hi, hf, iso_ext_tmul h⟩⟩

end

/-- Paper: Complete IV.1.5.1, pp. 388–389. Compare an arbitrary
section on a local chart with the prescription from the integral model.
Both sections exist on this chart before global gluing. -/
theorem chart_agreement_clopen (P : C.Normalization) (v : ChartPlace H)
    (W : IntegralLocalTest M v.w) (hu : IsUnit (W.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (e : letI := W.test.algebraMapB.toAlgebra
         (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
           (C.Y.cover.alg W.toTestOverX).obj) :
    IsClopen {x : RankOneSpectrum W.test (W.pt.coord 1) ρ | ∀ s : P.P.V.unop.obj,
      letI := W.test.algebraMapB.toAlgebra
      letI := (W.toTestOverX.atRankOne x hρ hρ').test.algebraMapB.toAlgebra
      C.Y.cover.pullbackMap (W.toTestOverX.toRankOne x hρ hρ') (e (1 ⊗ₜ[𝓞 H] s)) =
        P.prescribedAt W.toTestOverX x hρ hρ' (1 ⊗ₜ[𝓞 H] s)} := by
  obtain ⟨d, hd, hde⟩ := chart_agreement_idempotent P v W e
  convert idempotent_value_clopen (U := W.toTestOverX) (ρ := ρ) d hd using 1
  ext x
  refine (hde (W.toTestOverX.toRankOne x hρ hρ')
    (W.toTestOverX.atRankOne_isFieldTest x hρ hρ')).trans ?_
  have he : (W.toTestOverX.toRankOne x hρ hρ').hom.toRingHom = x.residueMap :=
    x.residueFieldTestHom_toRingHom hρ hρ'
  rw [he]
  let n : x.CompletedResidueField → ℝ := fun a ↦ ‖a‖
  have hn := x.norm_residueMap d
  have h1 : n 1 = 1 := (congrArg n (map_one x.residueMap)).symm.trans
    ((x.norm_residueMap 1).trans (map_one x.seminorm))
  refine ⟨fun h ↦ hn.symm.trans ((congrArg n h).trans h1),
    fun h ↦ (IsIdempotentElem.eq_zero_or_one (hd.map x.residueMap)).resolve_left fun h0 ↦ ?_⟩
  have hz := (congrArg n h0).trans (show n 0 = 0 from norm_zero)
  exact zero_ne_one (hz.symm.trans (hn.trans h))

section

private theorem product_norm_le_iff (A : AdmissibleFamily M ρ)
    (f : BoundedProduct A) (r : ℝ) :
    BoundedProduct.norm A f ≤ r ↔ ∀ i, A.memberNorm i (f.val i) ≤ r := by
  obtain ⟨s, hs⟩ := f.property
  exact (csSup_le_iff ⟨s, Set.forall_mem_range.mpr hs⟩ (Set.range_nonempty _)).trans Set.forall_mem_range

private theorem member_norm_nonneg (A : AdmissibleFamily M ρ) (i : ℕ)
    (a : (A.member i).test.carrier) : 0 ≤ A.memberNorm i a :=
  Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a

private theorem product_norm_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f :=
  (member_norm_nonneg A 0 _).trans ((product_norm_le_iff A f _).mp le_rfl 0)

private theorem quotient_norm_le (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    quotientNorm A (Ideal.Quotient.mk (vanishingIdeal A) f) ≤ BoundedProduct.norm A f :=
  csInf_le ⟨0, fun _ ⟨g, _, he⟩ ↦ he.symm ▸ product_norm_nonneg A g⟩ ⟨f, rfl, rfl⟩

private theorem product_norm_mul_le (A : AdmissibleFamily M ρ) (f g : BoundedProduct A) :
    BoundedProduct.norm A (f * g) ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
  refine (product_norm_le_iff A _ _).mpr fun i ↦ ?_
  have h := normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  exact (h.2.2.2.1 _ _).trans (mul_le_mul
    ((product_norm_le_iff A f _).mp le_rfl i) ((product_norm_le_iff A g _).mp le_rfl i)
    (member_norm_nonneg A i _) (product_norm_nonneg A f))

private theorem horizontal_boundary_isometric (A : AdmissibleFamily M ρ)
    (φ : HorizontalField H →+* (BoundedProduct A ⧸ vanishingIdeal A))
    (h : ∀ x, quotientNorm A (φ x) ≤ horizontalNorm H ρ x) (x : HorizontalField H) :
    quotientNorm A (φ x) = horizontalNorm H ρ x := by
  have h1 : quotientNorm A 1 = 1 := by
    simpa only [map_one, horizontalNorm, one_ne_zero, ite_false, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec A).2.2.1 1
  refine le_antisymm (h x) ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ x)
  refine le_csInf ⟨_, y, hy, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  by_cases hx : x = 0
  · rw [horizontalNorm, ite_eq_left hx]
    exact product_norm_nonneg A f
  have hmul (g : BoundedProduct A) (hg : Ideal.Quotient.mk (vanishingIdeal A) g = φ x⁻¹) :
      1 ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
    have hu := quotient_norm_le A (f * g)
    rw [map_mul, hf, hg, ← map_mul, mul_inv_cancel₀ hx, map_one, h1] at hu
    exact hu.trans (product_norm_mul_le A f g)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ x⁻¹)
  have hf₀ : 0 < BoundedProduct.norm A f :=
    lt_of_le_of_ne (product_norm_nonneg A f) (fun he ↦ by
      have hu := hmul z hz
      rw [← he, zero_mul] at hu
      exact one_pos.not_ge hu)
  have hq : (BoundedProduct.norm A f)⁻¹ ≤ quotientNorm A (φ x⁻¹) := by
    refine le_csInf ⟨_, z, hz, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (inv_le_iff_one_le_mul₀ hf₀).mpr (by rw [mul_comm]; exact hmul g hg)
  have hnorm : horizontalNorm H ρ x⁻¹ = (horizontalNorm H ρ x)⁻¹ := by
    have hne : HorizontalField.toLaurentSeries H x ≠ 0 := (map_ne_zero _).mpr hx
    have horder := HahnSeries.order_mul (inv_ne_zero hne) hne
    rw [inv_mul_cancel₀ hne, HahnSeries.order_one] at horder
    rw [horizontalNorm, horizontalNorm, ite_eq_right (inv_ne_zero hx), ite_eq_right hx, map_inv₀,
      eq_neg_of_add_eq_zero_left horder.symm, zpow_neg]
  have h' := hq.trans (h x⁻¹)
  rw [hnorm] at h'
  exact (inv_le_inv₀ hf₀ (by rw [horizontalNorm, ite_eq_right hx]; exact zpow_pos A.hρ₀ _)).mp h'

private theorem family_map_of_contractions (A B : AdmissibleFamily M ρ)
    (φ : ∀ i, A.member i ⟶ B.member i)
    (hφ : ∀ i a, B.memberNorm i ((φ i).hom.toRingHom a) ≤ A.memberNorm i a) :
    ∃ Φ : FamilyHom A B, (∀ i, Φ.memberHom i = (φ i).hom) ∧
      Φ.boundaryMap = RingHom.id _ ∧ Continuous Φ.toRingHom := by
  let q : BoundedProduct A →+* BoundedProduct B :=
    { toFun := fun x ↦ ⟨fun i ↦ (φ i).hom.toRingHom (x.val i), BoundedProduct.norm A x,
        fun i ↦ (hφ i _).trans ((product_norm_le_iff A x _).mp le_rfl i)⟩
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (φ i).hom.toRingHom)
      map_one' := Subtype.ext (funext fun i ↦ map_one (φ i).hom.toRingHom)
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (φ i).hom.toRingHom (x.val i) (y.val i))
      map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (φ i).hom.toRingHom (x.val i) (y.val i)) }
  have hq (x : BoundedProduct A) : BoundedProduct.norm B (q x) ≤ BoundedProduct.norm A x :=
    (product_norm_le_iff B _ _).mpr fun i ↦
      (hφ i _).trans ((product_norm_le_iff A x _).mp le_rfl i)
  have hi (x : BoundedProduct A) (hx : x ∈ vanishingIdeal A) : q x ∈ vanishingIdeal B :=
    squeeze_zero (fun i ↦ member_norm_nonneg B i ((q x).val i)) (fun i ↦ hφ i (x.val i)) hx
  let Q := Ideal.Quotient.lift (vanishingIdeal A) ((Ideal.Quotient.mk (vanishingIdeal B)).comp q)
    (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hi x hx))
  have hm (x : BoundedProduct A) : Q (Ideal.Quotient.mk (vanishingIdeal A) x) =
      Ideal.Quotient.mk (vanishingIdeal B) (q x) := Ideal.Quotient.lift_mk _ _ _
  let ψ := Q.comp (familyBoundaryMap A)
  have hle (y : HorizontalField H) : quotientNorm B (ψ y) ≤ horizontalNorm H ρ y := by
    rw [← (familyBoundaryMap_spec A).2.2.1 y]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (familyBoundaryMap A y)
    refine le_csInf ⟨_, f, hf, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have he : ψ y = Ideal.Quotient.mk (vanishingIdeal B) (q x) :=
      (congrArg Q hx).symm.trans (hm x)
    exact (congrArg (quotientNorm B) he).le.trans ((quotient_norm_le B (q x)).trans (hq x))
  have he : ψ = familyBoundaryMap B := by
    refine (existsUnique_familyBoundaryMap B).unique
      ⟨?_, ?_, horizontal_boundary_isometric B ψ hle⟩
      ⟨(familyBoundaryMap_spec B).1, (familyBoundaryMap_spec B).2.1, (familyBoundaryMap_spec B).2.2.1⟩
    · dsimp only [ψ, RingHom.comp_apply]
      rw [(familyBoundaryMap_spec A).1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        congrArg (fun z ↦ z.coord 1) (φ i).map_pt))
    · intro b
      dsimp only [ψ, RingHom.comp_apply]
      rw [(familyBoundaryMap_spec A).2.1, hm]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (funext fun i ↦
        RingHom.congr_fun (φ i).hom.commutes b))
  have hb (f : FamilyTestRing A) :
      familyBoundaryMap B ((familyTestToHorizontal A).toRingHom f) =
        Ideal.Quotient.mk (vanishingIdeal B) (q f.val) :=
    (congrFun (congrArg DFunLike.coe he.symm) _).trans
      ((congrArg Q ((familyTestToHorizontal_spec A).1 f)).trans (hm f.val))
  let f : FamilyTestRing A →+* FamilyTestRing B :=
    (q.comp (familyTestSubring A).subtype).codRestrict (familyTestSubring B)
      (fun x ↦ ⟨_, hb x⟩)
  refine ⟨⟨f, fun i ↦ (φ i).hom, RingHom.id _, continuous_id, fun _ _ ↦ rfl,
    RingHom.ext fun x ↦ (familyBoundaryMap_spec B).2.2.2
      (((familyTestToHorizontal_spec B).1 (f x)).trans (hb x).symm)⟩,
    fun _ ↦ rfl, rfl, ?_⟩
  let : MetricSpace (FamilyTestRing A) := inferInstanceAs (MetricSpace (familyTestSubring A))
  let : MetricSpace (FamilyTestRing B) := inferInstanceAs (MetricSpace (familyTestSubring B))
  apply (LipschitzWith.of_dist_le_mul (K := 1) (f := f) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  show BoundedProduct.norm B (q x.val - q y.val) ≤ BoundedProduct.norm A (x.val - y.val)
  rw [← map_sub]
  exact hq _

end
/-- Paper: Complete IV.1.5.1, pp. 388–389. Evaluate a family of charts
at both ends. On each chart the equality locus of the two sections of J
is clopen, so equality crosses any connected subset joining the ends. -/
theorem agreement_across_charts {A B : AdmissibleFamily M ρ}
    (v : ℕ → ChartPlace H) (hv : Function.Injective (fun i ↦ (v i).p))
    (W : ∀ i, IntegralLocalTest M (v i).w) (hu : ∀ i, IsUnit ((W i).pt.coord 1))
    (x : ∀ i, ChartEndpoint (v := v i) (W i) (A.member i) ρ)
    (y : ∀ i, ChartEndpoint (v := v i) (W i) (B.member i) ρ)
    (h : ∀ i, ∃ K, IsConnected K ∧ (x i).point ∈ K ∧ (y i).point ∈ K)
    {P : C.Normalization} (s : P.Tail A) (t : P.Tail B) :
    ∀ᶠ i in cofinite, s.Agrees i ↔ t.Agrees i := by
  have hn (i : ℕ) : Nontrivial (W i).test.carrier :=
    have := (x i).field.1.nontrivial
    (x i).map.hom.toRingHom.domain_nontrivial
  obtain ⟨D, hD, _, _⟩ := distinct_admissible v hv W hn hu A.hρ₀ A.hρ₁
  let E : AdmissibleFamily M ρ := .realize _ ⟨D, hD⟩
  have hcontract (i : ℕ) (a : (W i).test.carrier)
      (z : RankOneSpectrum (W i).test ((W i).pt.coord 1) ρ) : z.seminorm a ≤ E.memberNorm i a :=
    le_csSup ((normalizedSpectralNorm_spec _ _ (hu i)
      ((W i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 a) ⟨z, rfl⟩
  obtain ⟨Φ, hΦ, hbΦ, hcΦ⟩ := family_map_of_contractions E A (fun i ↦ (x i).map)
    (fun i a ↦ (le_of_eq ((x i).norm a).symm).trans (hcontract i a (x i).point))
  obtain ⟨Ψ, hΨ, hbΨ, hcΨ⟩ := family_map_of_contractions E B (fun i ↦ (y i).map)
    (fun i a ↦ (le_of_eq ((y i).norm a).symm).trans (hcontract i a (y i).point))
  let r := P.chosenTail E
  filter_upwards [r.evaluate s (fun i ↦ (x i).map) Φ hΦ hbΦ hcΦ,
    r.evaluate t (fun i ↦ (y i).map) Ψ hΨ hbΨ hcΨ] with i hs ht
  obtain ⟨hr, hs, he₁⟩ := hs
  obtain ⟨_, ht, he₂⟩ := ht
  obtain ⟨d, hd, hde⟩ := chart_agreement_idempotent P (v i) (W i) (r.atIndex i hr)
  have hx : s.Agrees i ↔ (x i).point.seminorm d = 1 := by
    rw [tail_agrees_iff s i hs (x i).field, ← endpoint_idempotent (x i) (A.isUnit_h i) A.hρ₀ A.hρ₁ d hd,
      ← hde (x i).map (x i).field]
    exact ⟨fun hs b ↦ (he₁ b).trans (hs b), fun hs b ↦ (he₁ b).symm.trans (hs b)⟩
  have hy : t.Agrees i ↔ (y i).point.seminorm d = 1 := by
    rw [tail_agrees_iff t i ht (y i).field, ← endpoint_idempotent (y i) (B.isUnit_h i) B.hρ₀ B.hρ₁ d hd,
      ← hde (y i).map (y i).field]
    exact ⟨fun ht b ↦ (he₂ b).trans (ht b), fun ht b ↦ (he₂ b).symm.trans (ht b)⟩
  rw [hx, hy]
  obtain ⟨K, hK, hxK, hyK⟩ := h i
  have hc : IsClopen {z : RankOneSpectrum (W i).test ((W i).pt.coord 1) ρ | z.seminorm d = 1} :=
    idempotent_value_clopen (U := (W i).toTestOverX) d hd
  exact ⟨fun hx ↦ hK.isPreconnected.subset_isClopen hc ⟨_, hxK, hx⟩ hyK,
    fun hy ↦ hK.isPreconnected.subset_isClopen hc ⟨_, hyK, hy⟩ hxK⟩

namespace PrimeRows

variable {v : ℕ → ChartPlace H} (D : PrimeRows M ρ v)

/-- Paper: Complete IV.1.5.1, p. 388. The original mixed points extended
to the complete algebraically closed fields carrying the yᵢ. -/
structure Enlargement (A : AdmissibleFamily M ρ) where
  closed : ∀ i, letI := (D.field i).1.toField
                IsAlgClosed (D.y i).test.carrier
  x : AdmissibleFamily M ρ
  same : ∀ i, (x.member i).test = (D.y i).test
  extend : ∀ i, A.member i ⟶ x.member i
  field : ∀ i, RankOneFieldTest (x.member i)

section SmallPoint

-- The division and completion arguments here adapt the private torsion construction
-- in LocalChartTorsion. The input coordinate here is prescribed and nonzero.
private theorem complete_closure {K : Type u} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (E : Type u) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : IsAlgClosed E) (ι : K →+* E), ∀ a, ‖ι a‖ = ‖a‖ := by
  let A := AlgebraicClosure K
  let : NormedField A := spectralNorm.normedField K A
  let : NormedAlgebra K A := spectralNorm.normedAlgebra K A
  have : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := K) (L := A))
  let E := UniformSpace.Completion A
  let ι := (algebraMap A E).comp (algebraMap K A)
  have hi (a) : ‖ι a‖ = ‖a‖ := by rw [RingHom.comp_apply, norm_algebraMap', norm_algebraMap']
  have : CharZero E := (RingHom.charZero_iff ι.injective).mp inferInstance
  let : NontriviallyNormedField E :=
    { (inferInstance : NormedField E) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
        exact ⟨ι x, hx.trans_eq (hi x).symm⟩ }
  have : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed E := IsAlgClosed.of_denseRange (K := A) UniformSpace.Completion.denseRange_coe
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ι, hi⟩

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]

/-- A positive-degree distinguished polynomial has a root in its disc.
The coefficient estimate is the root bound of Tau Ceti, PowerSeries/RootBound. -/
private theorem distinguished_root {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : s ≠ 0)
    {f : PowerSeries L} (hd : TauCeti.PowerSeries.IsDistinguished r s f)
    (hf : f.IsRestricted r) : ∃ x : L, ‖x‖ ≤ r ∧ f.evalAt x = 0 := by
  obtain ⟨e, P, he, hm, heq⟩ := hd.exists_isUnit_isMonicOfDegree_mul_eq
    hd.coeff_ne_zero.isUnit hr hf
  have hP := TauCeti.PowerSeries.IsDistinguished.of_isUnit_mul
    (g := (P : PowerSeries L)) (heq.symm ▸ hd) hr he
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (fun h ↦ hs (hm.natDegree_eq.symm.trans
    (Polynomial.natDegree_eq_of_degree_eq_some h)))
  obtain ⟨i, hi, hxi⟩ := hm.monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero norm_nonneg
    norm_mul_le (MulHomClass.isPowMul normHom) IsUltrametricDist.isNonarchimedean_norm hx
  rw [hm.natDegree_eq] at hi hxi
  have hcoeff : ‖P.coeff i‖ * r ^ i ≤ r ^ s := by
    have h := PowerSeries.le_gaussNorm norm r (P : PowerSeries L) hP.hasGaussNorm i
    rw [← hP.norm_coeff_mul_pow_eq, Polynomial.coeff_coe, Polynomial.coeff_coe,
      ← hm.natDegree_eq, Polynomial.coeff_natDegree, hm.monic, norm_one, one_mul] at h
    rwa [hm.natDegree_eq] at h
  have hxr : ‖x‖ ≤ r := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le (Nat.sub_ne_zero_of_lt hi)).mp
    apply (mul_le_mul_iff_left₀ (pow_pos hr i)).mp
    rw [← pow_add, Nat.sub_add_cancel hi.le]
    exact (mul_le_mul_of_nonneg_right hxi (pow_nonneg hr.le i)).trans hcoeff
  refine ⟨x, hxr, ?_⟩
  have her : (e : PowerSeries L).IsRestricted r := e.property
  rw [← heq, her.evalAt_mul (TauCeti.PowerSeries.isRestricted_polynomial P) hxr,
    PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval, hx, mul_zero]

/-- Choose a closed disc of radius less than one on which a unit coefficient
dominates the constant term. Preparation then gives a positive-degree factor. -/
private theorem small_series_root (a : ℕ → L) (ha : ∀ i, ‖a i‖ ≤ 1) (h₀ : ‖a 0‖ < 1)
    (h₁ : ∃ i, ‖a i‖ = 1) :
    ∃ x : L, ‖x‖ < 1 ∧ HasSum (fun i ↦ a i * x ^ i) 0 := by
  obtain ⟨i, hi⟩ := h₁
  have hc : Continuous (fun r : ℝ ↦ r ^ i) := continuous_id.pow i
  have hnear : ∀ᶠ r : ℝ in nhds 1, ‖a 0‖ < r ^ i :=
    (hc.tendsto 1).eventually (lt_mem_nhds (by simpa only [one_pow] using h₀))
  have hpos : ∀ᶠ r : ℝ in nhds 1, 0 < r := Ioi_mem_nhds zero_lt_one
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hr, hr', hri⟩ := (hlt.and ((hpos.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  let P := PowerSeries.mk a
  have hP : P ≠ 0 := by
    intro h
    have hh : a i = 0 := (PowerSeries.coeff_mk i a).symm.trans
      ((congrArg (PowerSeries.coeff i) h).trans (map_zero _))
    rw [hh, norm_zero] at hi
    exact zero_ne_one hi
  have hres : P.IsRestricted r := by
    rw [PowerSeries.isRestricted_iff']
    simp only [P, PowerSeries.coeff_mk]
    exact squeeze_zero (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _))
      (fun j ↦ mul_le_of_le_one_left (pow_nonneg hr'.le _) (ha j))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr'.le hr)
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished hr' hres hP
  have hs₀ : s ≠ 0 := by
    intro h
    have hle := PowerSeries.le_gaussNorm norm r P hs.hasGaussNorm i
    rw [← hs.norm_coeff_mul_pow_eq, h, pow_zero, mul_one] at hle
    simp only [P, PowerSeries.coeff_mk, hi, one_mul] at hle
    exact hri.not_ge hle
  obtain ⟨x, hx, he⟩ := distinguished_root hr' hs₀ hs hres
  refine ⟨x, hx.trans_lt hr, ?_⟩
  have h := hres.hasSum_evalAt hx
  rw [he] at h
  simpa only [P, PowerSeries.coeff_mk, smul_eq_mul] using h

-- Choose divisions successively at factorial indices, then restrict to every divisor.
private theorem compatible_divisions {E : Type*} (d : ℕ → E → E)
    (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hs : ∀ n, 0 < n → Function.Surjective (d n)) (x : E) :
    ∃ y : ℕ+ → E, (∀ n m : ℕ+, y n = d m.val (y (n * m))) ∧ y 1 = x := by
  choose u hu using fun (n : ℕ) (e : E) ↦ hs (n + 1) (Nat.succ_pos n) e
  let z := Nat.rec (motive := fun _ ↦ E) x u
  have step (n : ℕ) : d (n + 1) (z (n + 1)) = z n := hu n (z n)
  let a (n : ℕ) := n.factorial
  have ha (n : ℕ+) : (n : ℕ) ∣ a n := Nat.dvd_factorial n.pos le_rfl
  let y (n : ℕ+) := d (a n / n) (z n)
  have hy (n : ℕ+) (k : ℕ) (hk : n.val ≤ k) (m : ℕ) (he : n.val * m = a k) :
      y n = d m (z k) := by
    induction k, hk using Nat.le_induction generalizing m with
    | base =>
      have h : a n / n.val = m := by rw [← he, Nat.mul_div_cancel_left _ n.pos]
      exact congrArg (fun t ↦ d t (z n)) h
    | succ k hk ih =>
      have e : a (k + 1) = a k * (k + 1) := by
        dsimp only [a]
        rw [Nat.factorial_succ]
        ac_rfl
      have hd : n.val ∣ a k := Nat.dvd_factorial n.pos hk
      obtain ⟨q, hq⟩ := hd
      have hm' : m = q * (k + 1) := Nat.eq_of_mul_eq_mul_left n.pos (by
        rw [he, e, hq, mul_assoc])
      rw [hm', hm, step, ih q hq.symm]
  refine ⟨y, fun n m ↦ ?_, ?_⟩
  · have h := hy n (n * m).val (Nat.le_mul_of_pos_right _ m.pos)
      (m.val * (a (n * m).val / (n * m).val)) (by
        rw [← mul_assoc, ← PNat.mul_coe, Nat.mul_div_cancel' (ha (n * m))])
    rw [hm] at h
    exact h
  · simp only [y, a, PNat.val_ofNat, Nat.div_one, Nat.factorial_one]
    exact step 0

private theorem nil_norm_lt_one {x : L} (hx : IsTopologicallyNilpotent x) : ‖x‖ < 1 := by
  obtain ⟨n, hn⟩ := (hx.eventually_mem (Metric.ball_mem_nhds (0 : L) zero_lt_one)).exists
  rw [Metric.mem_ball, dist_zero_right, norm_pow] at hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (one_le_pow₀ h)

private def divisionAction (M : IntegralModel c) (S : UniformTateTest (𝓞 H)) (n : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (n : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem division_mul (S : UniformTateTest (𝓞 H)) (n m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    divisionAction M S (n * m) x = divisionAction M S n (divisionAction M S m x) := by
  apply Subtype.ext
  dsimp only [divisionAction]
  rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]

private theorem division_surjective (M : IntegralModel c)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0) (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (n : ℕ) (hn : ∃ i, ‖φ (PowerSeries.coeff i (M.action.act (n : 𝓞 F)).toPowerSeries)‖ = 1) :
    Function.Surjective (divisionAction M (normedFieldTest L π hπ hπ' φ hφ) n) := by
  let S := normedFieldTest L π hπ hπ' φ hφ
  let e := M.action.act (n : 𝓞 F)
  let b (i : ℕ) := φ (PowerSeries.coeff i e.toPowerSeries)
  have h0 : b 0 = 0 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      e.zero_constantCoeff, map_zero]
  intro y
  let t : L := y.val
  let a (i : ℕ) : L := if i = 0 then -t else b i
  have hy : ‖t‖ < 1 := nil_norm_lt_one (x := t) y.property
  have ha : ‖a 0‖ < 1 := by simpa only [a, ite_true, norm_neg] using hy
  have hb (i) : ‖a i‖ ≤ 1 := by
    by_cases h : i = 0
    · subst i; exact ha.le
    · simp only [a, ite_eq_right h]; exact hφ _
  obtain ⟨j, hj⟩ : ∃ j, ‖b j‖ = 1 := hn
  have hj' : j ≠ 0 := fun h ↦ by rw [h, h0, norm_zero] at hj; exact zero_ne_one hj
  obtain ⟨x, hx, hs⟩ := small_series_root a hb ha ⟨j, by simp only [a, ite_eq_right hj', hj]⟩
  have hx' : IsTopologicallyNilpotent x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  refine ⟨⟨x, hx'⟩, Subtype.ext ?_⟩
  have ht : HasSum (fun i ↦ b i * x ^ i) t := by
    rw [← hasSum_nat_add_iff' 1] at hs ⊢
    simpa only [a, Finset.sum_range_one, Nat.succ_ne_zero, ite_false, ite_true,
      pow_zero, mul_one, zero_sub, neg_neg, h0, sub_zero] using hs
  exact (S.hasSum_evalFormalEndo e x hx').unique ht

-- A unit of the coefficient valuation ring still has norm one in any bounded
-- extension. This avoids imposing a specific normalization on the local field.
private theorem norm_of_local_unit {w : ChartPlace H} (ι : w.w.adicCompletion H →+* L)
    (hi : ∀ a ∈ w.w.adicCompletionIntegers H, ‖ι a‖ ≤ 1)
    {b : 𝓞 H} (hb : IsUnit (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)) :
    ‖ι (algebraMap (𝓞 H) (w.w.adicCompletion H) b)‖ = 1 := by
  let f := ι.comp (w.w.adicCompletionIntegers H).subtype
  have h (a : w.w.adicCompletionIntegers H) : ‖f a‖ ≤ 1 := hi a a.property
  refine le_antisymm (h (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)) ?_
  have hh := mul_le_of_le_one_right (norm_nonneg (f (hb.unit : w.w.adicCompletionIntegers H)))
    (h ↑hb.unit⁻¹)
  rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one] at hh
  exact hh

private theorem prime_coefficient (w : ChartPlace H) (M : IntegralModel c) :
    ∃ j, IsUnit (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H)
      (PowerSeries.coeff j (M.action.act (w.p : 𝓞 F)).toPowerSeries)) := by
  let q := w.w.under (𝓞 F)
  obtain ⟨s⟩ := localGround_nonempty g (v := q) (w := w.w) ⟨rfl⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (q.adicCompletionIntegers F)
  obtain ⟨r, u, _, _, _, hu, he⟩ := divisionStep_height w M q s ϖ hϖ
  let j := w.p ^ r
  have hj : 0 < j := pow_pos w.prime.pos _
  have hb : IsLocalRing.residue _ (PowerSeries.coeff j (divisionStep w M)) =
      PowerSeries.coeff 1 u := by
    rw [← PowerSeries.coeff_map, he, PowerSeries.coeff_subst_X_pow hj.ne', ite_eq_left dvd_rfl,
      Nat.div_self hj, Algebra.algebraMap_self_apply]
  rw [divisionStep, localDiscMap, PowerSeries.coeff_map] at hb
  refine ⟨j, IsLocalRing.notMem_maximalIdeal.mp ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, hb]
  exact hu.ne_zero

private theorem all_divisions (w : ChartPlace H) (M : IntegralModel c)
    (ι : w.w.adicCompletion H →+* L) (hi : ∀ a ∈ w.w.adicCompletionIntegers H, ‖ι a‖ ≤ 1)
    (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0)
    (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (he : ι.comp (algebraMap (𝓞 H) (w.w.adicCompletion H)) = φ)
    (m : ℕ) (hm : 0 < m) :
    Function.Surjective (divisionAction M (normedFieldTest L π hπ hπ' φ hφ) m) := by
  have hu (b : 𝓞 H) (hb : IsUnit (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)) :
      ‖φ b‖ = 1 := by
    rw [← he]
    exact norm_of_local_unit (w := w) ι hi hb
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hd : w.p ∣ m
    · obtain ⟨k, rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hm; omega)
      have hs := ih k (by simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right w.prime.one_lt hk) hk
      obtain ⟨j, hj⟩ := prime_coefficient w M
      have hp := division_surjective M π hπ hπ' φ hφ w.p ⟨j, hu _ hj⟩
      intro y
      obtain ⟨z, rfl⟩ := hp y
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, division_mul _ _ _ _⟩
    · apply division_surjective
      refine ⟨1, hu _ ?_⟩
      have : Fact w.p.Prime := ⟨w.prime⟩
      rw [M.action.coeff_one_act, map_natCast, map_natCast]
      exact w.w.isUnit_natCast_adicCompletionIntegers w.p w.above hd

-- Prescribing p² makes the point punctured already at the first coordinate.
private theorem square_tower (w : ChartPlace H) (M : IntegralModel c)
    (ι : w.w.adicCompletion H →+* L) (hi : ∀ a ∈ w.w.adicCompletionIntegers H, ‖ι a‖ ≤ 1)
    (hp : ‖(w.p : L)‖ < 1) (hp' : (w.p : L) ≠ 0)
    (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (he : ι.comp (algebraMap (𝓞 H) (w.w.adicCompletion H)) = φ) :
    let S := normedFieldTest L _ hp hp' φ hφ
    ∃ y : PuncturedTowerPoint M.action S, y.coord 1 = (w.p : S.carrier) ^ 2 := by
  intro S
  have hn : IsTopologicallyNilpotent ((w.p : L) ^ 2) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by decide))
  let t : {x : S.carrier // IsTopologicallyNilpotent x} := ⟨(w.p : L) ^ 2, hn⟩
  obtain ⟨y, hy, hy₁⟩ := compatible_divisions (divisionAction M S) (division_mul S)
    (all_divisions w M ι hi _ hp hp' φ hφ he) t
  have hu : IsUnit (y 1).val := by
    rw [hy₁]
    exact hp'.isUnit.pow 2
  exact ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property, fun n m ↦ congrArg Subtype.val (hy n m),
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self 1)) hu⟩,
    congrArg Subtype.val hy₁⟩

-- On the smaller disc the linear term strictly dominates all other terms of [p].
private theorem norm_prime_step (S : UniformTateTest (𝓞 H)) {t : S.carrier}
    (z : RankOneSpectrum S t ρ) (p : ℕ) (hp : z.seminorm (p : S.carrier) < 1)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) (h₀ : 0 < z.seminorm y)
    (hlt : z.seminorm y < z.seminorm (p : S.carrier)) :
    z.seminorm (S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy) =
      z.seminorm (p : S.carrier) * z.seminorm y := by
  let a := M.action.act (p : 𝓞 F)
  let f := fun k : ℕ ↦ S.algebraMapB (PowerSeries.coeff k a.toPowerSeries) * y ^ k
  have h1 : z.seminorm (f 1) = z.seminorm (p : S.carrier) * z.seminorm y := by
    simp only [f, a, M.action.coeff_one_act, map_natCast, pow_one, map_mul]
  have he : ∀ᶠ s : Finset ℕ in atTop, z.seminorm (∑ k ∈ s, f k) =
      z.seminorm (p : S.carrier) * z.seminorm y := by
    filter_upwards [eventually_ge_atTop ({1} : Finset ℕ)] with s hs
    have hm : 1 ∈ s := hs (Finset.mem_singleton_self _)
    refine (z.isNonarchimedean.apply_sum_eq_of_lt f (fun _ ↦ map_neg_eq_map _ _) hm ?_).trans h1
    intro j _ hj
    rw [h1]
    by_cases hj₀ : j = 0
    · subst j
      simpa only [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, a.zero_constantCoeff,
        map_zero, zero_mul] using mul_pos (h₀.trans hlt) h₀
    simp only [f, map_mul, map_pow]
    calc
      _ ≤ z.seminorm y ^ j :=
        mul_le_of_le_one_left (pow_nonneg h₀.le _) (z.le_one_on_plus _ (S.map_mem_plus _))
      _ ≤ z.seminorm y ^ 2 := pow_le_pow_of_le_one h₀.le (hlt.trans hp).le (by omega)
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_right hlt h₀
  exact tendsto_nhds_unique ((z.continuous_seminorm.tendsto _).comp (S.hasSum_evalFormalEndo a y hy))
    (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))

private theorem square_bounds {S : UniformTateTest (𝓞 H)} {t : S.carrier}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (p : ℕ) (ht : t = (p : S.carrier) ^ 2)
    (z : RankOneSpectrum S t ρ) :
    ρ < z.seminorm (p : S.carrier) ∧ z.seminorm (p : S.carrier) < 1 := by
  have he : z.seminorm (p : S.carrier) ^ 2 = ρ := by rw [← map_pow, ← ht, z.normalized]
  have hp : z.seminorm (p : S.carrier) < 1 :=
    lt_of_not_ge fun h ↦ hρ'.not_ge (he ▸ one_le_pow₀ h)
  have hp₀ : 0 < z.seminorm (p : S.carrier) :=
    (apply_nonneg z.seminorm _).lt_of_ne fun h ↦ by
      rw [← h, zero_pow (by decide : 2 ≠ 0)] at he
      exact hρ.ne he
  exact ⟨he.symm.trans_lt (pow_lt_self_of_lt_one₀ hp₀ hp (by decide)), hp⟩

-- Every [p]-iterate stays nonzero and strictly below |p|, excluding logarithm zeros.
private theorem square_log_unit (w : ChartPlace H) (W : LocalTestOverX M w.w)
    (hf : IsField W.test.carrier) (ht : W.pt.coord 1 = (w.p : W.test.carrier) ^ 2)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : IsUnit (evalIdealLog W (W.pt.coord 1)) := by
  let := hf.toField
  have hu : IsUnit (W.pt.coord 1) := by
    rw [ht, ← map_natCast W.toH]
    exact ((Nat.cast_ne_zero.mpr w.prime.ne_zero : (w.p : H) ≠ 0).isUnit.map W.toH).pow 2
  obtain ⟨z⟩ := chart_spectrum_nonempty W.toTestOverX hu hρ hρ'
  obtain ⟨hlt, hp⟩ := square_bounds hρ hρ' w.p ht z
  let p := pUnit F w.p w.prime
  have hm : algebraMap (𝓞 F) F (w.p : 𝓞 F) = (1 : ℕ+) * (p : F) := by
    simp only [p, map_natCast, PNat.val_ofNat, Nat.cast_one, one_mul, pUnit, Units.val_mk0]
  have h (j : ℕ) : 0 < z.seminorm ((p ^ j • W.pt).coord 1) ∧
      z.seminorm ((p ^ j • W.pt).coord 1) < z.seminorm (w.p : W.test.carrier) := by
    induction j with
    | zero => simpa only [pow_zero, one_smul, z.normalized] using And.intro hρ hlt
    | succ j ih =>
      let x := p ^ j • W.pt
      have he : ((p ^ (j + 1)) • W.pt).coord 1 =
          W.test.evalFormalEndo (M.action.act (w.p : 𝓞 F)) (x.coord 1) (x.isTopologicallyNilpotent 1) := by
        rw [pow_succ', mul_smul]
        simpa only [one_mul] using scalarAct_coord_of_mul_eq M W.test x p hm 1
      rw [he, norm_prime_step W.test z w.p hp _ _ ih.1 ih.2]
      exact ⟨mul_pos (hρ.trans hlt) ih.1, (mul_le_of_le_one_left ih.1.le hp.le).trans_lt ih.2⟩
  refine isUnit_iff_ne_zero.mpr fun hz ↦ ?_
  obtain ⟨j, hj⟩ := torsion_of_log_zero w W hf hz
  exact (h j).1.ne' ((congrArg z.seminorm hj).trans (map_zero _))

private theorem closed_extension {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (hf : RankOneFieldTest W.toTestOverX) (hu : IsUnit (W.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (E : Type u) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
      (_ : IsAlgClosed E) (f : W.test.carrier →+* E),
      Continuous f ∧ ∀ a ∈ W.test.plus, ‖f a‖ ≤ 1 := by
  have := hf.1.nontrivial
  obtain ⟨z⟩ := chart_spectrum_nonempty W.toTestOverX hu hρ hρ'
  let K := z.CompletedResidueField
  have hn : ∃ t : K, 1 < ‖t‖ :=
    ⟨(z.residueMap (W.pt.coord 1))⁻¹, by
      rw [norm_inv, z.norm_residueMap, z.normalized]
      exact (one_lt_inv₀ hρ).mpr hρ'⟩
  let _ : NontriviallyNormedField K := .mk hn
  have : IsUltrametricDist K := z.isUltrametricDist_completedResidueField
  have : CharZero K := (RingHom.charZero_iff (z.residueMap.comp W.toH).injective).mp inferInstance
  obtain ⟨E, _, _, _, _, ι, hi⟩ := complete_closure (K := K)
  have hc : Continuous ι := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, ← map_sub, hi, dist_eq_norm]).continuous
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ι.comp z.residueMap,
    hc.comp z.continuous_residueMap, fun a ha ↦ ?_⟩
  rw [RingHom.comp_apply, hi, z.norm_residueMap]
  exact z.le_one_on_plus a ha

private theorem normed_test_field (π : L) (hπ : ‖π‖ < 1) (hπ' : π ≠ 0)
    (φ : 𝓞 H →+* L) (hφ : ∀ b, ‖φ b‖ ≤ 1)
    (y : PuncturedTowerPoint M.action (normedFieldTest L π hπ hπ' φ hφ)) :
    RankOneFieldTest (M := M) ⟨normedFieldTest L π hπ hπ' φ hφ, y⟩ := by
  refine ⟨Field.toIsField L, ?_, ?_⟩
  · apply SetLike.ext
    intro a
    exact (Huber.mem_powerBoundedSubring.trans
      (Huber.isPowerBounded_iff_norm_le_one (K := L) (x := a))).symm
  · suffices ∀ a : L, ‖a‖ ≤ 1 ∨ ‖Ring.inverse a‖ ≤ 1 from this
    intro a
    rcases le_or_gt ‖a‖ 1 with ha | ha
    · exact Or.inl ha
    · rw [Ring.inverse_eq_inv, norm_inv]
      exact Or.inr (inv_lt_one_of_one_lt₀ ha).le

private theorem enlarge_member (w : ChartPlace H) (U : TestOverX M)
    (hf : RankOneFieldTest U) (hu : IsUnit (U.pt.coord 1))
    (hm : ∃ W : LocalTestOverX M w.w, W.toTestOverX = U) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (Y : InvertibleLogTest M w.w) (fy : RankOneFieldTest Y.toTestOverX) (_ : U.test ⟶ Y.test),
      (letI := fy.1.toField; IsAlgClosed Y.test.carrier) ∧
      Y.pt.coord 1 = (w.p : Y.test.carrier) ^ 2 := by
  obtain ⟨W, rfl⟩ := hm
  obtain ⟨E, nE, _, _, hE, f, hc, hb⟩ := closed_extension W hf hu hρ hρ'
  let ι := f.comp W.toK
  have hi : Continuous ι := hc.comp W.continuous_toK
  have hι (a) (ha : a ∈ w.w.adicCompletionIntegers H) : ‖ι a‖ ≤ 1 :=
    hb _ (W.toK_map_plus a ha)
  have hp : ‖(w.p : E)‖ < 1 := by
    have hv := (w.w.valuedAdicCompletion_eq_valuation (K := H) (w.p : 𝓞 H)).trans_lt
      ((w.w.valuation_lt_one_iff_mem (K := H) _).mpr w.above)
    have hn : IsTopologicallyNilpotent (algebraMap (𝓞 H) (w.w.adicCompletion H) (w.p : 𝓞 H)) :=
      Valued.tendsto_zero_pow_of_v_lt_one hv
    exact nil_norm_lt_one (by simpa only [map_natCast] using hn.map hi)
  have hp' : (w.p : E) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero_iff _ ι.injective).mpr (Nat.cast_ne_zero.mpr w.prime.ne_zero)
  let φ := f.comp W.test.algebraMapB
  have hφ (b) : ‖φ b‖ ≤ 1 := hb _ (W.test.map_mem_plus b)
  have he : ι.comp (algebraMap (𝓞 H) (w.w.adicCompletion H)) = φ := by
    dsimp only [ι]
    rw [RingHom.comp_assoc, W.toK_comp_algebraMapB]
  let S := normedFieldTest E _ hp hp' φ hφ
  obtain ⟨y, hy⟩ := square_tower w M ι hι hp hp' φ hφ he
  let Z : LocalTestOverX M w.w := ⟨⟨S, y⟩, ι, hi, hι, he⟩
  have hz : RankOneFieldTest Z.toTestOverX := normed_test_field _ hp hp' φ hφ y
  let Y : InvertibleLogTest M w.w :=
    ⟨Z, hz.1.nontrivial, square_log_unit w Z hz.1 hy hρ hρ'⟩
  refine ⟨Y, hz, ⟨f, hc, hb, rfl⟩, ?_, hy⟩
  -- Splitting depends only on the ring, even when the field is rebuilt from IsField.
  exact @IsAlgClosed.mk Y.test.carrier hz.1.toField (@IsAlgClosed.splits E nE.toField hE)

end SmallPoint

/-- Paper: Complete IV.1.5.1, p. 388. Enlarge and choose a small
non-torsion point and its compatible division coordinates on each field. -/
theorem enlarge (A : AdmissibleFamily M ρ) (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hm : ∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = A.member i) :
    ∃ D : PrimeRows M ρ v, Nonempty (D.Enlargement A) ∧
      ∀ i, ∀ z : RankOneSpectrum (D.y i).test ((D.y i).pt.coord 1) ρ,
        ρ < z.seminorm ((v i).p : (D.y i).test.carrier) := by
  choose Y fy φ hclosed hs using fun i ↦
    enlarge_member (v i) (A.member i) (hf i) (A.isUnit_h i) (hm i) A.hρ₀ A.hρ₁
  let D : PrimeRows M ρ v := ⟨A.hρ₀, A.hρ₁, hv, Y, fy⟩
  let X (i : ℕ) : IntegralLocalTest M (v i).w :=
    { (Y i).toLocalTestOverX.integral with pt := (A.member i).pt.map (φ i) }
  have hu (i : ℕ) : IsUnit ((X i).pt.coord 1) := (A.isUnit_h i).map (φ i).toRingHom
  obtain ⟨B, hB, _, _⟩ := distinct_admissible v hv X (fun i ↦ (fy i).1.nontrivial) hu A.hρ₀ A.hρ₁
  let x : AdmissibleFamily M ρ := .realize (fun i ↦ (X i).toTestOverX) ⟨B, hB⟩
  exact ⟨D, ⟨⟨hclosed, x, fun _ ↦ rfl, fun i ↦ ⟨φ i, rfl⟩, fy⟩⟩,
    fun i z ↦ (square_bounds A.hρ₀ A.hρ₁ (v i).p (hs i) z).1⟩

/-- Paper: Complete IV.1.5.1, p. 388. The geometric arc lies in a
closed t-band intersected with a positive lower bound on h from the
value group. Both endpoints are evaluated on the indicated field tests. -/
theorem arc {A : AdmissibleFamily M ρ} (E : D.Enlargement A) (j : ℕ → ℕ) (i : ℕ) :
    ∃ (T : TowerParameter (v i) M) (W : IntegralLocalTest M (v i).w)
      (x : ChartEndpoint (v := v i) W (E.x.member i) ρ)
      (y : ChartEndpoint (v := v i) W ((D.diagonal j).member i) ρ)
      (ι : (D.y i).test ⟶ W.test),
      IsUnit (W.pt.coord 1) ∧
      (∃ (a b : ℚ) (ha : 0 < a) (hab : a < b), Factors T W (.mixed a b ha hab)) ∧
      (∃ d : (D.y i).test.carrier, d ≠ 0 ∧
        ∃ b ∈ W.test.plus, ι.toRingHom d = W.pt.coord 1 * b) ∧
      ι.toRingHom.comp (D.y i).toLocalTestOverX.integral.toV = W.toV ∧
      ι ≫ x.map.hom = eqToHom (E.same i).symm ∧
      ι ≫ y.map.hom = 𝟙 (D.y i).test ∧
      Nonempty (Path x.point y.point) := by sorry

end PrimeRows

namespace HorizontalComparison.Normalization.Tail

variable {P : C.Normalization} {A : AdmissibleFamily M ρ}
variable (v : ℕ → ChartPlace H)

/-- Paper: Complete Lemma IV.1.5.1.1, pp. 388–389. The mixed case
uses only admissibility, so it also applies to auxiliary mixed points
chosen independently in the integral charts. -/
theorem distinct_mixed (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hm : ∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = A.member i)
    (t : P.Tail A) : ∀ᶠ i in cofinite, t.Agrees i := by
  obtain ⟨D, ⟨E⟩, _⟩ := PrimeRows.enlarge A hv hf hm
  obtain ⟨j, hj⟩ := D.select (P.chosenTail D.outer)
  let s := P.chosenTail E.x
  let r := P.chosenTail (D.diagonal j)
  choose T W x y ι harc using fun i ↦ D.arc E j i
  have hu (i : ℕ) : IsUnit ((W i).pt.coord 1) := (harc i).1
  have hk (i : ℕ) : ∃ K, IsConnected K ∧ (x i).point ∈ K ∧ (y i).point ∈ K := by
    obtain ⟨_, _, _, _, _, _, ⟨p⟩⟩ := harc i
    exact ⟨Set.range p, isConnected_range p.continuous, ⟨0, p.source⟩, ⟨1, p.target⟩⟩
  filter_upwards [t.agrees_map s E.extend hf E.field,
    agreement_across_charts v hv W hu x y hk s r, hj r] with i hts hsr hi
  exact hts.mpr (hsr.mpr hi.2)

section

private theorem tower_eval_power_bounded {v : ChartPlace H} (W : IntegralLocalTest M v.w)
    {f : CompletedTower v.π (divisionStep v M) →+* W.test.carrier} (hf : IsTowerEvaluation v W f)
    {t : CompletedTower v.π (divisionStep v M)}
    (ht : t ∈ towerIdeal v.π (divisionStep v M)) (hu : IsUnit (f t))
    (a : CompletedTower v.π (divisionStep v M)) : Huber.IsPowerBounded (f a) := by
  obtain ⟨n, hn⟩ := hf.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  obtain ⟨b, hb⟩ := (hu.pow n).exists_left_inv
  have hbd := (Huber.IsUniform.isBounded_powerBoundedSubring (A := W.test.carrier)).subset
    W.test.le_powerBounded
  refine Huber.isPowerBounded_iff.mpr (((Huber.isBounded_singleton b).mul hbd).subset ?_)
  rintro _ ⟨k, rfl⟩
  have hmem := hn _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n) :
    t ^ n * a ^ k ∈ towerIdeal v.π (divisionStep v M) ^ n)
  rw [map_mul, map_pow, map_pow] at hmem
  exact ⟨b, rfl, _, hmem, show b * (f t ^ n * f a ^ k) = f a ^ k by rw [← mul_assoc, hb, one_mul]⟩

private theorem integral_chart_coordinate {w : ChartPlace H} {T : TowerParameter w M}
    {N : ℕ} {hN : 1 < N} {L : LaurentChart (baseField w) (.integral N hN)}
    (z : ChartPoint T L) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ a : z.testOverV.test.carrier, IsTopologicallyNilpotent a ∧
      z.testOverV.pt.coord 1 = T.root z.testOverV 0 * (1 - a) := by
  let W := z.testOverV
  let f := divisionStep w M
  let I := towerIdeal w.π f
  let t₀ := T.equiv (towerStage w.π (PowerSeries.X ^ w.p) 0 PowerSeries.X)
  let h₀ := towerStage w.π f 0 PowerSeries.X
  let π₀ := towerStage w.π f 0 (PowerSeries.C w.π)
  let φ := (existsUnique_towerEvaluation w W).exists.choose
  have hφ : IsTowerEvaluation w W φ := (existsUnique_towerEvaluation w W).exists.choose_spec
  have ht : Huber.IsPseudoUniformizer (φ t₀) := T.punctured W
  have hπ₀ : π₀ ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hh₀ : h₀ ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hspan : Ideal.span {π₀} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hπ₀
  have hdiff : t₀ - h₀ ∈ I := hspan T.mod_pi
  have ht₀ : t₀ ∈ I := sub_add_cancel t₀ h₀ ▸ I.add_mem hdiff hh₀
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have hd := congrArg φ hb
  have hcoord : φ h₀ = W.pt.coord 1 := by
    have hindex : (⟨w.p ^ 0, pow_pos w.prime.pos 0⟩ : ℕ+) = 1 := PNat.eq (pow_zero _)
    exact (hφ.coord 0).trans (congrArg W.pt.coord hindex)
  rw [map_sub, map_mul, hcoord, show φ π₀ = W.toV w.π from hφ.constants w.π] at hd
  obtain ⟨d, hdinv⟩ := (ht.isUnit.pow N).exists_right_inv
  let a := d * W.toV w.π
  have hπ' : W.toV w.π = (φ t₀) ^ N * a := by
    dsimp only [a]
    rw [← mul_assoc, hdinv, one_mul]
  rw [hπ'] at hd
  let b₀ := a * (φ t₀) ^ (N - 1)
  let r := ρ ^ (N - 1)
  have hr : 0 ≤ r := pow_nonneg hρ.le _
  have hr' : r < 1 := pow_lt_one₀ hρ.le hρ' (by omega)
  have hle (x : RankOneSpectrum W.test (φ t₀) ρ) : x.seminorm b₀ ≤ r := by
    have hband := (z.radii ht hρ hρ' x).2.2.2.2
    have hπnorm := congrArg x.seminorm hπ'
    rw [map_mul, map_pow, x.normalized] at hπnorm
    have ha : x.seminorm a ≤ 1 := (mul_le_mul_iff_right₀ (pow_pos hρ N)).mp
      (by rw [← hπnorm, mul_one]; exact hband.trans_eq (congrArg (· ^ N) x.normalized))
    show x.seminorm (a * (φ t₀) ^ (N - 1)) ≤ r
    rw [map_mul, map_pow, x.normalized]
    exact mul_le_of_le_one_left hr ha
  have hnil : IsTopologicallyNilpotent b₀ := by
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := (normalizedSpectralNorm_spec W.test _ ht.isUnit
      ht.isTopologicallyNilpotent ρ hρ hρ').2.2.2.2.2.2.2 U |>.mp hU
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
    refine Filter.mem_map.mpr ((hlim.eventually_mem (Iio_mem_nhds hε)).mono fun n hn ↦ hsub ?_)
    have hnorm : normalizedSpectralNorm W.test (φ t₀) ρ (b₀ ^ n) ≤ r ^ n :=
      Real.iSup_le (fun x ↦ by rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg x.seminorm _) (hle x) n)
        (pow_nonneg hr n)
    exact hnorm.trans_lt hn
  let q := φ b * b₀
  refine ⟨q, (tower_eval_power_bounded W hφ ht₀ ht.isUnit b).isTopologicallyNilpotent_mul hnil, ?_⟩
  have hN' : N - 1 + 1 = N := by omega
  show W.pt.coord 1 = φ t₀ * (1 - q)
  calc
    W.pt.coord 1 = φ t₀ - ((φ t₀) ^ N * a * φ b) :=
      eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hd).symm)
    _ = φ t₀ * (1 - q) := by
      have hp : (φ t₀) ^ N = (φ t₀) ^ (N - 1) * φ t₀ :=
        (congrArg (fun k : ℕ ↦ (φ t₀) ^ k) hN'.symm).trans (pow_succ _ _)
      rw [hp, mul_sub, mul_one]
      dsimp only [q, b₀]
      congr 1
      ac_rfl

private theorem seminorm_one_sub_of_topologicallyNilpotent {U : TestOverX M}
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) {a : U.test.carrier}
    (ha : IsTopologicallyNilpotent a) : x.seminorm (1 - a) = 1 := by
  have h : Tendsto (fun n : ℕ ↦ x.seminorm a ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using (x.continuous_seminorm.tendsto 0).comp ha
  obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
  have ha' : x.seminorm a < 1 := lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn
  refine le_antisymm ?_ ?_
  · simpa only [← sub_eq_add_neg, map_one, map_neg_eq_map, max_eq_left ha'.le]
      using x.isNonarchimedean 1 (-a)
  · have h := x.isNonarchimedean (1 - a) a
    rw [sub_add_cancel, map_one, le_max_iff] at h
    exact h.resolve_right ha'.not_ge

end

section

variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier}

private theorem spectrum_domain_connected [IsDomain S.carrier] (hu : Huber.IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) : ConnectedSpace (RankOneSpectrum S ϖ ρ) := by
  classical
  let A := S.carrier
  let E := A × A
  have : Algebra.Etale A E := Algebra.Etale.of_equiv (A := Fin 2 → A)
    (AlgEquiv.ofCommutes (RingEquiv.piFinTwo fun _ ↦ A) fun _ ↦ rfl)
  refine connectedSpace_iff_clopen.mpr ⟨?_, fun V hV ↦ ?_⟩
  · by_contra! h
    have hz := (normalizedSpectralNorm_spec S ϖ hu.isUnit hu.isTopologicallyNilpotent
      ρ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  let π₀ : E →ₐ[A] A := AlgHom.fst A A A
  let π₁ : E →ₐ[A] A := AlgHom.snd A A A
  let e₀ : E := (1, 0)
  let e₁ : E := (0, 1)
  have he₀ : IsIdempotentElem e₀ := Prod.ext (one_mul _) (zero_mul _)
  have he₁ : IsIdempotentElem e₁ := Prod.ext (zero_mul _) (one_mul _)
  let X := RankOneSpectrum S ϖ ρ
  let Y := RankOneSpectrumOver S ϖ ρ E
  let base (y : Y) : X :=
    ⟨{ toFun := fun a ↦ y.seminorm (algebraMap A E a)
       map_zero' := by rw [map_zero, map_zero]
       add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add y.seminorm _ _
       neg' := fun a ↦ by rw [map_neg, map_neg_eq_map]
       map_one' := by rw [map_one, map_one]
       map_mul' := fun a b ↦ by rw [map_mul, map_mul] },
      y.continuous_comap, y.le_one_on_plus, y.normalized⟩
  have hc : Continuous base := continuous_induced_rng.mpr (continuous_pi fun a ↦
    (continuous_apply (algebraMap A E a)).comp continuous_induced_dom)
  let point (x : X) (π : E →ₐ[A] A) :
      letI := x.residueMap.toAlgebra
      E →ₐ[A] x.CompletedResidueField :=
    letI := x.residueMap.toAlgebra
    (Algebra.ofId A x.CompletedResidueField).comp π
  have hp (x : X) (π : E →ₐ[A] A) (e : E) :
      (x.liftPoint (point x π)).seminorm e = x.seminorm (π e) :=
    (x.liftPoint_seminorm (point x π) e).trans (x.norm_residueMap (π e))
  have hbase (x : X) (π : E →ₐ[A] A) : base (x.liftPoint (point x π)) = x :=
    RankOneSpectrum.ext (DFunLike.ext _ _ fun a ↦
      (hp x π (algebraMap A E a)).trans (congrArg x.seminorm (π.commutes a)))
  have hs (π : E →ₐ[A] A) (e : E) (he : ∀ a : E, e * a = e * algebraMap A E (π a))
      (y : Y) (hy : y.seminorm e = 1) : RankOneSpectrum.liftPoint (base y) (point (base y) π) = y := by
    refine RankOneSpectrumOver.ext (DFunLike.ext _ _ fun a ↦ (hp _ _ _).trans ?_)
    have h := congrArg y.seminorm (he a)
    rw [map_mul, map_mul, hy, one_mul, one_mul] at h
    exact h.symm
  have hm₀ (a : E) : e₀ * a = e₀ * algebraMap A E (π₀ a) :=
    Prod.ext rfl ((zero_mul a.2).trans (zero_mul a.1).symm)
  have hm₁ (a : E) : e₁ * a = e₁ * algebraMap A E (π₁ a) :=
    Prod.ext ((zero_mul a.1).trans (zero_mul a.2).symm) rfl
  let σ (x : X) := point x (if x ∈ V then π₀ else π₁)
  have hcl (e : E) (he : IsIdempotentElem e) : IsClopen {y : Y | y.seminorm e = 1} := by
    have h : Continuous fun y : Y ↦ y.seminorm e := (continuous_apply e).comp continuous_induced_dom
    refine ⟨isClosed_eq h continuous_const, ?_⟩
    have hcompl : {y : Y | y.seminorm e = 1} = {y : Y | y.seminorm e = 0}ᶜ := by
      ext y
      exact ⟨fun h₁ h₀ ↦ zero_ne_one (h₀.symm.trans h₁),
        fun h₀ ↦ (IsIdempotentElem.eq_zero_or_one (he.map y.seminorm)).resolve_left h₀⟩
    rw [hcompl]
    exact (isClosed_eq h continuous_const).isOpen_compl
  have hgraph : RankOneSpectrum.sectionGraph σ =
      (base ⁻¹' V ∩ {y : Y | y.seminorm e₀ = 1}) ∪
      (base ⁻¹' Vᶜ ∩ {y : Y | y.seminorm e₁ = 1}) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ V
      · simp only [σ, ite_eq_left hx]
        exact Or.inl ⟨by simpa only [Set.mem_preimage, hbase] using hx,
          (hp x π₀ e₀).trans (map_one x.seminorm)⟩
      · simp only [σ, ite_eq_right hx]
        exact Or.inr ⟨by simpa only [Set.mem_preimage, Set.mem_compl_iff, hbase] using hx,
          (hp x π₁ e₁).trans (map_one x.seminorm)⟩
    · rintro (⟨hy, he⟩ | ⟨hy, he⟩)
      · have hy' : base y ∈ V := hy
        exact ⟨base y, by simpa only [σ, ite_eq_left hy'] using hs π₀ e₀ hm₀ y he⟩
      · have hy' : base y ∉ V := hy
        exact ⟨base y, by simpa only [σ, ite_eq_right hy'] using hs π₁ e₁ hm₁ y he⟩
  have hg : IsClopen (RankOneSpectrum.sectionGraph σ) := by
    rw [hgraph]
    exact ((hV.preimage hc).inter (hcl e₀ he₀)).union ((hV.compl.preimage hc).inter (hcl e₁ he₁))
  obtain ⟨s, hsec, _⟩ := RankOneSpectrum.existsUnique_section_of_isClopen_graph hu hρ hρ' σ hg
  rcases IsIdempotentElem.eq_zero_or_one (he₀.map s) with h0 | h1
  · left
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have h := hsec x e₀
    rw [h0, map_zero] at h
    have h' : σ x e₀ = 1 := by
      simp only [σ, ite_eq_left hx, point, AlgHom.comp_apply, show π₀ e₀ = 1 from rfl, map_one]
    exact zero_ne_one (h.trans h')
  · right
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_contra hx
    have h := hsec x e₀
    rw [h1, map_one] at h
    have h' : σ x e₀ = 0 := by
      simp only [σ, ite_eq_right hx, point, AlgHom.comp_apply, show π₁ e₀ = 0 from rfl, map_zero]
    exact one_ne_zero (h.trans h')

end

/-- Paper: Complete IV.1.5.1, p. 389. On U_N, N > 1, h is a unit of
absolute value |t|. The integral chart is a domain with connected spectrum. -/
theorem integral_chart {w : ChartPlace H} {T : TowerParameter w M} {N : ℕ} {hN : 1 < N}
    {L : LaurentChart (baseField w) (.integral N hN)} (z : ChartPoint T L)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsUnit (z.pt.coord 1) ∧ IsDomain L.test.carrier ∧
    ConnectedSpace (RankOneSpectrum L.test (z.pt.coord 1) ρ) ∧
    ∀ x : RankOneSpectrum L.test (z.pt.coord 1) ρ,
      x.seminorm (T.root z.testOverV 0) = ρ := by
  obtain ⟨a, ha, he⟩ := integral_chart_coordinate z hρ hρ'
  have hu : IsUnit (z.testOverV.pt.coord 1) := he ▸ ((T.punctured z.testOverV).isUnit.mul ha.isUnit_one_sub)
  have : IsDomain L.test.carrier := L.domain
  refine ⟨hu, L.domain, spectrum_domain_connected
    (Huber.isPseudoUniformizer_iff.mpr ⟨hu, z.pt.isTopologicallyNilpotent 1⟩) hρ hρ', ?_⟩
  intro x
  let y : RankOneSpectrum z.testOverV.test (z.testOverV.pt.coord 1) ρ := x
  have hnorm := seminorm_one_sub_of_topologicallyNilpotent (U := z.testOverV.toTestOverX) y ha
  calc
    x.seminorm (T.root z.testOverV 0) = y.seminorm (T.root z.testOverV 0 * (1 - a)) :=
      ((map_mul y.seminorm _ _).trans
        ((congrArg (y.seminorm (T.root z.testOverV 0) * ·) hnorm).trans (mul_one _))).symm
    _ = y.seminorm (z.testOverV.pt.coord 1) := congrArg y.seminorm he.symm
    _ = ρ := y.normalized

/-- Paper: Complete IV.1.5.1, p. 389. In the chart of a special point
choose a mixed point. The new endpoints constitute an admissible family. -/
theorem mixed_neighbours (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hs : ∀ i, ∃ W : IntegralLocalTest M (v i).w,
      W.toTestOverX = A.member i ∧ W.toV (v i).π = 0) (N : ℕ) (hN : 1 < N) :
    ∃ B : AdmissibleFamily M ρ, ∀ i,
      (∃ W : LocalTestOverX M (v i).w, W.toTestOverX = B.member i) ∧
      ∃ (T : TowerParameter (v i) M) (L : LaurentChart (baseField (v i)) (.integral N hN))
        (z : ChartPoint T L),
        Nonempty (ChartEndpoint (v := v i) z.testOverV (A.member i) ρ) ∧
        Nonempty (ChartEndpoint (v := v i) z.testOverV (B.member i) ρ) := by
  classical
  have h (i : ℕ) : ∃ (V : LocalTestOverX M (v i).w),
      Nontrivial V.test.carrier ∧ IsUnit (V.pt.coord 1) ∧
      ∃ (T : TowerParameter (v i) M) (L : LaurentChart (baseField (v i)) (.integral N hN))
        (z : ChartPoint T L),
        Nonempty (ChartEndpoint (v := v i) z.testOverV (A.member i) ρ) ∧
        Nonempty (ChartEndpoint (v := v i) z.testOverV V.toTestOverX ρ) := by
    obtain ⟨W, hW, hπ⟩ := hs i
    obtain ⟨T⟩ := towerParameter_nonempty (v := v i) M
    obtain ⟨L⟩ := laurentChart_nonempty (baseField (v i)) (.integral N hN)
    obtain ⟨z⟩ := chartPoint_nonempty T L
    have hfactor : Factors T W (.integral N hN) :=
      ⟨0, W.test.plus.zero_mem, hπ.trans (mul_zero _).symm⟩
    obtain ⟨f⟩ := (z.factor_iff W).mp hfactor
    have hx := chart_endpoint_nonempty z.testOverV (f.toHom ≫ eqToHom hW)
      (hf i) (A.isUnit_h i) A.hρ₀ A.hρ₁
    let X := exhaust L
    let m : {n : ℕ // N < n} := ⟨N + 1, Nat.lt_succ_self N⟩
    obtain ⟨y⟩ := chartPoint_nonempty T (X.mixed m)
    obtain ⟨V, hV, _⟩ := y.mixed
    have he : V.toTestOverX = y.testOverV.toTestOverX := congrArg IntegralLocalTest.toTestOverX hV
    have hr := z.restrict y (X.res m) (X.res_coeff m)
    let f' : z.testOverV.toTestOverX ⟶ y.testOverV.toTestOverX := ⟨X.res m, hr.1⟩
    let φ : z.testOverV.toTestOverX ⟶ V.toTestOverX := f' ≫ eqToHom he.symm
    have hu := (integral_chart z A.hρ₀ A.hρ₁).1
    have hv : IsUnit (V.pt.coord 1) :=
      (congrArg (fun p ↦ p.coord 1) φ.map_pt) ▸ hu.map φ.hom.toRingHom
    have : Nontrivial V.test.carrier := he.symm ▸ (X.mixed m).domain.toNontrivial
    obtain ⟨q⟩ := chart_spectrum_nonempty V.toTestOverX hv A.hρ₀ A.hρ₁
    let ψ := V.toTestOverX.toRankOne q A.hρ₀ A.hρ₁
    let Z : LocalTestOverX M (v i).w :=
      ⟨V.toTestOverX.atRankOne q A.hρ₀ A.hρ₁, ψ.hom.toRingHom.comp V.toK,
        ψ.hom.continuous_toRingHom.comp V.continuous_toK,
        fun b hb ↦ ψ.hom.map_mem_plus _ (V.toK_map_plus b hb),
        by rw [RingHom.comp_assoc, V.toK_comp_algebraMapB, ψ.hom.commutes]⟩
    have hZ := V.toTestOverX.atRankOne_isFieldTest q A.hρ₀ A.hρ₁
    have hz : IsUnit (Z.pt.coord 1) :=
      (congrArg (fun p ↦ p.coord 1) ψ.map_pt) ▸ hv.map ψ.hom.toRingHom
    exact ⟨Z, hZ.1.nontrivial, hz, T, L, z, hx,
      chart_endpoint_nonempty z.testOverV (φ ≫ ψ) hZ hz A.hρ₀ A.hρ₁⟩
  choose V hV using h
  obtain ⟨B, hB, _, _⟩ := distinct_admissible v hv (fun i ↦ (V i).integral)
    (fun i ↦ (hV i).1) (fun i ↦ (hV i).2.1) A.hρ₀ A.hρ₁
  refine ⟨B, fun i ↦ ?_⟩
  have he : (V i).toTestOverX = B.member i := (congrFun hB i).symm
  obtain ⟨T, L, z, hx, hy⟩ := (hV i).2.2
  exact ⟨⟨V i, he⟩, T, L, z, hx, he ▸ hy⟩

/-- Paper: Complete Lemma IV.1.5.1.1, p. 389. Connectedness transfers
agreement from the mixed neighbours to πᵢ = 0. -/
theorem distinct_special (hv : Function.Injective (fun i ↦ (v i).p))
    (hf : ∀ i, RankOneFieldTest (A.member i))
    (hs : ∀ i, ∃ W : IntegralLocalTest M (v i).w,
      W.toTestOverX = A.member i ∧ W.toV (v i).π = 0)
    (t : P.Tail A) : ∀ᶠ i in cofinite, t.Agrees i := by
  obtain ⟨B, hB⟩ := mixed_neighbours v hv hf hs 2 (by decide)
  choose T L z hx hy using fun i ↦ (hB i).2
  let x (i : ℕ) := (hx i).some
  let y (i : ℕ) := (hy i).some
  have hchart (i : ℕ) := integral_chart (z i) A.hρ₀ A.hρ₁
  have hk (i : ℕ) : ∃ K, IsConnected K ∧ (x i).point ∈ K ∧ (y i).point ∈ K := by
    have : ConnectedSpace (RankOneSpectrum (z i).testOverV.test
        ((z i).testOverV.pt.coord 1) ρ) := (hchart i).2.2.1
    exact ⟨Set.univ, isConnected_univ, Set.mem_univ _, Set.mem_univ _⟩
  let s := P.chosenTail B
  filter_upwards [agreement_across_charts v hv (fun i ↦ (z i).testOverV)
      (fun i ↦ (hchart i).1) x y hk t s,
    distinct_mixed v hv (fun i ↦ (y i).field) (fun i ↦ (hB i).1) s] with i hts hi
  exact hts.mpr hi

end HorizontalComparison.Normalization.Tail

/-- Paper: Complete IV.1.5.1, p. 389. Combine the two subfamilies,
including the possibility that either is finite. -/
theorem cofinite_two_kinds (kind good : ℕ → Prop)
    (first : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ i, kind (σ i)) → ∀ᶠ i in cofinite, good (σ i))
    (second : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ i, ¬ kind (σ i)) → ∀ᶠ i in cofinite, good (σ i)) :
    ∀ᶠ i in cofinite, good i := by
  classical
  have hfinite (p : ℕ → Prop)
      (h : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ i, p (σ i)) → ∀ᶠ i in cofinite, good (σ i)) :
      {i | p i ∧ ¬ good i}.Finite := by
    by_contra! hinf
    let σ := Nat.nth fun i ↦ p i ∧ ¬ good i
    have hm (i : ℕ) := Nat.nth_mem_of_infinite hinf i
    obtain ⟨i, hi⟩ := (h σ (Nat.nth_strictMono hinf) (fun i ↦ (hm i).1)).exists
    exact (hm i).2 hi
  filter_upwards [(hfinite kind first).eventually_cofinite_notMem,
    (hfinite (fun i ↦ ¬ kind i) second).eventually_cofinite_notMem] with i h₁ h₂
  by_contra hg
  by_cases hk : kind i
  · exact h₁ ⟨hk, hg⟩
  · exact h₂ ⟨hk, hg⟩

section

private theorem agrees_subfamily {P : C.Normalization} {A : AdmissibleFamily M ρ}
    (t : P.Tail A) (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite)
    (s : P.Tail (A.subfamily σ hσ)) : ∀ᶠ i in cofinite, t.Agrees (σ i) ↔ s.Agrees i := by
  filter_upwards [t.subfamily σ hσ s] with i hi
  obtain ⟨ht, hs, he⟩ := hi
  exact ⟨fun ⟨_, hf, ha⟩ ↦ ⟨hs, hf, he.symm.trans ha⟩,
    fun ⟨_, hf, ha⟩ ↦ ⟨ht, hf, he.trans ha⟩⟩

private theorem approach_field {U : TestOverX M} (X : Approach U ρ) (i : ℕ) :
    RankOneFieldTest (X.family.member i) :=
  U.atRankOne_isFieldTest (X.x i) X.pos X.lt

private theorem integral_center_lt_one {U : TestOverX M} {w : HeightOneSpectrum (𝓞 H)}
    (W : IntegralLocalTest M w) (hW : W.toTestOverX = U)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (b : 𝓞 H) (hb : b ∈ w.asIdeal) :
    x.seminorm (U.test.algebraMapB b) < 1 := by
  subst U
  let V := w.adicCompletionIntegers H
  let a := algebraMap (𝓞 H) V b
  have ha : a ∈ IsLocalRing.maximalIdeal V := by
    rw [← w.under_maximalIdeal_adicCompletionIntegers (K := H)] at hb
    exact hb
  have ht : IsTopologicallyNilpotent a := by
    intro S hS
    obtain ⟨n, hn⟩ := w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := H) hS
    exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop n).mono fun k hk ↦
      hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ha k)))
  have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
    (show W.toV a = W.test.algebraMapB b from RingHom.congr_fun W.commutes b) ▸
      ht.map W.continuous_toV
  have h : Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using (x.continuous_seminorm.tendsto 0).comp hnil
  obtain ⟨n, hn⟩ := (h.eventually_mem (Iio_mem_nhds zero_lt_one)).exists
  exact lt_of_not_ge fun he ↦ (not_lt_of_ge (one_le_pow₀ he)) hn

private theorem approach_integral {U : TestOverX M} (X : Approach U ρ) (i : ℕ)
    (z : ChartPlace H) (hz : X.over i z) :
    ∃ W : IntegralLocalTest M z.w, W.toTestOverX = X.family.member i := by
  let Z := X.family.member i
  have hf := approach_field X i
  have := hf.1.nontrivial
  obtain ⟨x⟩ := chart_spectrum_nonempty Z (X.family.isUnit_h i) X.pos X.lt
  have hn (b : 𝓞 H) : x.seminorm (Z.test.algebraMapB b) = (X.x i).seminorm (U.test.algebraMapB b) :=
    (field_spectral_eq hf (X.family.isUnit_h i) X.pos X.lt x _).symm.trans
      (X.memberNorm i (U.test.algebraMapB b))
  rcases hf.cases with hφ | ⟨w, W, hW⟩
  · obtain ⟨φ⟩ := hφ
    exfalso
    apply X.vertical i
    intro b hb
    let a := algebraMap (𝓞 H) H b
    let k : H →+* (horizontalTestObj M).test.carrier := algebraMap H (HorizontalField H)
    have ha : a ≠ 0 := (IsFractionRing.injective (𝓞 H) H).ne hb
    have hplus : k a⁻¹ ∈ (horizontalTestObj M).test.plus := ⟨PowerSeries.C a⁻¹, trivial, rfl⟩
    have he : φ.hom.toRingHom (k a) = Z.test.algebraMapB b := RingHom.congr_fun φ.hom.commutes b
    rw [← hn]
    refine (x.le_one_on_plus _ (Z.test.map_mem_plus b)).antisymm ?_
    rw [← he]
    have h := mul_le_of_le_one_right (apply_nonneg x.seminorm (φ.hom.toRingHom (k a)))
      (x.le_one_on_plus _ (φ.hom.map_mem_plus _ hplus))
    rwa [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one, map_one] at h
  · have he : w.w = z.w := HeightOneSpectrum.ext (w.w.isMaximal.eq_of_le z.w.isMaximal.ne_top
      fun b hb ↦ (hz b).mpr ((hn b) ▸ integral_center_lt_one W hW x b hb))
    revert W
    generalize w.w = w₀ at he ⊢
    intro W hW
    subst w₀
    exact ⟨W, hW⟩

private theorem local_of_uniformizer_ne_zero {w : ChartPlace H} (W : IntegralLocalTest M w.w)
    (hf : RankOneFieldTest W.toTestOverX) (hπ : W.toV w.π ≠ 0) :
    ∃ V : LocalTestOverX M w.w, V.toTestOverX = W.toTestOverX := by
  let := hf.1.toField
  have hu := isUnit_iff_ne_zero.mpr hπ
  let V := (w.w.adicCompletionIntegers H).toSubring
  let : Algebra V (w.w.adicCompletion H) := Algebra.ofSubsemiring V
  have hV : IsOpen (V : Set (w.w.adicCompletion H)) := Valued.isOpen_valuationSubring _
  have hv : (w.π : w.w.adicCompletion H) ≠ 0 := by
    intro h
    have hv := w.uniformizer
    rw [h, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have : IsLocalization.Away (w.π : V) (w.w.adicCompletion H) :=
    V.isLocalizationAway_of_isOpen hV _ (Valued.tendsto_zero_pow_of_le_exp_neg_one w.uniformizer.le)
      hv.isUnit
  let f : w.w.adicCompletion H →+* W.test.carrier :=
    IsLocalization.Away.lift (S := w.w.adicCompletion H) (w.π : V) hu
  have he (b : V) : f b = W.toV b := IsLocalization.Away.lift_eq w.π hu b
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f
    have hm : Filter.map (fun b : V ↦ (b : w.w.adicCompletion H)) (𝓝 0) = 𝓝 0 :=
      hV.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
    rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, he, map_zero] using W.continuous_toV.tendsto 0
  refine ⟨⟨W.toTestOverX, f, hcont, fun b hb ↦ ?_, RingHom.ext fun b ↦ ?_⟩, rfl⟩
  · rw [he (⟨b, hb⟩ : V)]
    exact W.map_plus _
  · exact (he (algebraMap (𝓞 H) (w.w.adicCompletionIntegers H) b)).trans
      (RingHom.congr_fun W.commutes b)

end

/-- Paper: Complete Lemma IV.1.5.1.1, p. 389. The varying-prime branch
with both kinds of points on the original test. -/
theorem Approach.compatible_distinct {U : TestOverX M} (X : Approach U ρ)
    (v : ℕ → ChartPlace H) (hv : Function.Injective (fun i ↦ (v i).p))
    (hc : ∀ i, X.over i (v i)) {P : C.Normalization} (t : P.Tail X.family) :
    ∀ᶠ i in cofinite, t.Agrees i := by
  choose W hW using fun i ↦ approach_integral X i (v i) (hc i)
  let mixed (i : ℕ) := (W i).toV (v i).π ≠ 0
  have hm (i : ℕ) (hi : mixed i) :
      ∃ V : LocalTestOverX M (v i).w, V.toTestOverX = X.family.member i := by
    obtain ⟨V, hV⟩ := local_of_uniformizer_ne_zero (W i) ((hW i).symm ▸ approach_field X i) hi
    exact ⟨V, hV.trans (hW i)⟩
  apply cofinite_two_kinds mixed
  · intro σ hσ hs
    let hco := hσ.injective.tendsto_cofinite
    let s := P.chosenTail (X.family.subfamily σ hco)
    filter_upwards [agrees_subfamily t σ hco s,
      HorizontalComparison.Normalization.Tail.distinct_mixed (v ∘ σ) (hv.comp hσ.injective)
        (fun i ↦ approach_field X (σ i)) (fun i ↦ hm (σ i) (hs i)) s] with i hi hagree
    exact hi.mpr hagree
  · intro σ hσ hs
    let hco := hσ.injective.tendsto_cofinite
    let s := P.chosenTail (X.family.subfamily σ hco)
    filter_upwards [agrees_subfamily t σ hco s,
      HorizontalComparison.Normalization.Tail.distinct_special (v ∘ σ) (hv.comp hσ.injective)
        (fun i ↦ approach_field X (σ i))
        (fun i ↦ ⟨W (σ i), hW (σ i), not_ne_iff.mp (hs i)⟩) s] with i hi hagree
    exact hi.mpr hagree

/-- Paper: Complete Lemma IV.1.5.1.1 (iv:compat), p. 388. For every
sequence on the fixed affinoid with |h| = ρ and |b| tending to one for
each nonzero b, every extension from the fixed horizontal identification
agrees with the prescription outside a finite set of original indices. -/
theorem compatible_with_family_test (P : C.Normalization) {U : TestOverX M}
    (X : Approach U ρ) (t : P.Tail X.family) :
    ∀ᶠ i in cofinite, ∃ hi : t.start ≤ i,
      t.atIndex i hi = P.prescribedAt U (X.x i) X.pos X.lt := by
  let subseq (σ : ℕ → ℕ) (hσ : Tendsto σ cofinite cofinite) : Approach U ρ :=
    ⟨X.pos, X.lt, X.unit, fun i ↦ X.x (σ i), fun i ↦ X.vertical (σ i),
      fun b hb ↦ (X.constants b hb).comp hσ⟩
  have hagree : ∀ᶠ i in cofinite, t.Agrees i := by
    apply X.cofinite_of_branches
    · intro σ hσ v hv
      let hco := hσ.injective.tendsto_cofinite
      let Y := subseq σ hco
      let s := P.chosenTail Y.family
      filter_upwards [agrees_subfamily t σ hco s, Y.compatible_fixed v hv s] with i hi h
      exact hi.mpr h
    · intro σ hσ v hv hc
      let hco := hσ.injective.tendsto_cofinite
      let Y := subseq σ hco
      let s := P.chosenTail Y.family
      filter_upwards [agrees_subfamily t σ hco s, Y.compatible_distinct v hv hc s] with i hi h
      exact hi.mpr h
  filter_upwards [hagree] with i hi
  obtain ⟨ht, _, h⟩ := hi
  exact ⟨ht, h⟩

end Masullo.PartIV.Chapter1
