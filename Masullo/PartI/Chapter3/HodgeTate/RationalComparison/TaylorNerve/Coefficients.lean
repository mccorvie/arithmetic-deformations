module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Completion
import Masullo.PartI.Chapter1.TaylorModel.Reduction
import Mathlib.LinearAlgebra.Isomorphisms

/-!
ADII v1, Theorem 10.5.1, p. 37 (`thm:hab-rat`, lines 2922–2925).
Complete, Theorem I.3.1.3.1, p. 76 (`1:thm:hab-rat`, lines 5620–5625).
Extend scalars on the two sides of the Taylor comparison at q = 1.
The ordinary Habiro envelope provides representatives on both sides.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNerve

open CategoryTheory _root_.Masullo.ADII.Affine ToricPresentation
open scoped TensorProduct Pointwise

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "H" => algebraMap S Habiro h

/-- Paper: Complete §I.3.1.3. The integral point at q = 1 is the constant
term of the Taylor expansion. -/
@[expose] def aug : Habiro →+* ℤ := completedBaseAug.comp taylor

/-- On polynomials the integral point is evaluation at one. -/
theorem aug_polynomial (s : S) : aug (algebraMap S Habiro s) = s.eval 1 := by
  rw [aug, RingHom.comp_apply, taylor_algebraMap, completedBaseAug, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (AdicCompletion.evalOneₐ (Ideal.span (Set.singleton h))).commutes s]
  rfl

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The integral point
identifies the quotient of the Habiro ring by h with ℤ. -/
theorem aug_quotient :
    Function.Surjective aug ∧ RingHom.ker aug = Ideal.span {H} := by
  have hz : aug H = 0 := by
    rw [aug_polynomial, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  refine ⟨fun z => ⟨algebraMap S Habiro (Polynomial.C z),
    (aug_polynomial _).trans Polynomial.eval_C⟩, le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hz)))⟩
  intro x hx
  obtain ⟨y, hy⟩ := (quotient_bijective isTaylorOrCyclotomic_h (le_refl 1)).2
    (Ideal.Quotient.mk _ x)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk] at hy
  obtain ⟨z, he⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy.symm)
  rw [pow_one] at he
  have hs : h ∣ s := by
    rw [h, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← aug_polynomial]
    have hh := congrArg aug he
    rw [map_sub, RingHom.mem_ker.mp hx, map_mul, hz, zero_mul, zero_sub, neg_eq_zero] at hh
    exact hh
  exact Ideal.mem_span_singleton.mpr ((sub_eq_iff_eq_add'.mp he) ▸
    dvd_add (map_dvd (algebraMap S Habiro) hs) (dvd_mul_right H z))

section ScalarExtension

variable {R : Type} [CommRing R] (φ : R →+* ℤ) (M : ModuleCat.{0} R)

/-- The quotient map on underlying integral modules. -/
@[expose] def residue : M →ₗ[ℤ] (ModuleCat.extendScalars φ).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M).hom.toAddMonoidHom.toIntLinearMap

/-- The quotient map commutes with scalar extension. -/
theorem residue_map {M N : ModuleCat.{0} R} (f : M ⟶ N) (x : M) :
    (ModuleCat.extendScalars φ).map f (residue φ M x) = residue φ N (f x) :=
  (ConcreteCategory.congr_hom ((ModuleCat.extendRestrictScalarsAdj φ).unit.naturality f) x).symm

private theorem residue_exact {r : R}
    (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {r}) :
    Function.Surjective (residue φ M) ∧
      ∀ x, residue φ M x = 0 ↔ ∃ y : M, x = r • y := by
  let := φ.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R ℤ) hφ.1
  let v := e.symm.toLinearEquiv.rTensor M ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul M _
  have hv (x : M) : v (1 ⊗ₜ[R] x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul M _ (e.symm.toLinearEquiv.rTensor M (1 ⊗ₜ[R] x)) = _
    rw [LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  refine ⟨TensorProduct.mk_surjective R M ℤ hφ.1, fun x => ?_⟩
  change (1 : ℤ) ⊗ₜ[R] x = 0 ↔ _
  rw [← v.injective.eq_iff, hv, map_zero, Submodule.Quotient.mk_eq_zero]
  change x ∈ RingHom.ker φ • (⊤ : Submodule R M) ↔ _
  rw [hφ.2, Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy.symm⟩⟩

variable {M} {N : ModuleCat.{0} R} {Z : ModuleCat.{0} ℤ} {r : R} {f : M ⟶ N}

private theorem representatives (hf : Reduction r f) (q : N →ₗ[ℤ] Z)
    (hq : Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y : N, x = r • y) :
    Function.Surjective (q.comp f.hom.toAddMonoidHom.toIntLinearMap) ∧
      ∀ x : M, q (f x) = 0 ↔ ∃ y : M, x = r • y := by
  constructor
  · intro z
    obtain ⟨y, rfl⟩ := hq.1 z
    obtain ⟨x, w, hw⟩ := hf.lift y
    have he := (hq.2 _).mpr ⟨w, hw⟩
    rw [map_sub, sub_eq_zero] at he
    exact ⟨x, he.symm⟩
  · intro x
    rw [hq.2]
    exact ⟨fun ⟨y, hy⟩ => hf.kernel x y hy,
      fun ⟨y, hy⟩ => ⟨f y, by rw [hy]; exact map_smul f.hom r y⟩⟩

private theorem identify {Y : ModuleCat.{0} ℤ} (p : M →ₗ[ℤ] Y) (q : M →ₗ[ℤ] Z)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x, p x = 0 ↔ q x = 0) :
    ∃ e : Y ≅ Z, ∀ x, e.hom (p x) = q x := by
  have hker : LinearMap.ker p ≤ LinearMap.ker q := fun x hx => (he x).mp hx
  let g := p.liftOfSurjective hp ⟨q, hker⟩
  have hg (x : M) : g (p x) = q x := LinearMap.equivOfSurjective_apply hp hker
  have hi : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := hp y
    exact (he x).mpr ((hg x).symm.trans hy)
  have hs : Function.Surjective g := fun z => by
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨p x, hg x⟩
  exact ⟨(LinearEquiv.ofBijective g ⟨hi, hs⟩).toModuleIso, hg⟩

end ScalarExtension

/-- Termwise extension of scalars on the underlying modules of a
cosimplicial algebra uses the specified integral point. -/
@[expose] def specialize {R : Type} [CommRing R] (φ : R →+* ℤ) :
    CommAlgCat.{0} R ⥤ ModuleCat.{0} ℤ :=
  forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R) ⋙
    ModuleCat.extendScalars φ

local notation "U₀" => Taylor.underlying
local notation "U₁" => Comparison.underlying
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (U : ToricPresentation e R) (ν : Enlargement)

section

private theorem taylor_exact :
    Function.Surjective (residue completedBaseAug ((U₁).obj (coefficient U))) ∧
      ∀ x : Taylor.restricted.obj (coefficient U),
        residue completedBaseAug ((U₁).obj (coefficient U)) x = 0 ↔
          ∃ y : Taylor.restricted.obj (coefficient U), x = H • y := by
  obtain ⟨hs, hk⟩ := residue_exact _ ((U₁).obj (coefficient U)) Descent.specialFibre_quotient
  refine ⟨hs, fun x => (hk x).trans ?_⟩
  change _ ↔ ∃ y : (U₁).obj (coefficient U), (show (U₁).obj (coefficient U) from x) = taylor H • y
  rw [taylor_algebraMap]

/-- The ordinary completed fractions represent every class on the enlarged
special fibre. The kernel consists of multiples of h. -/
theorem includeEnvelope_residue :
    Function.Surjective (fun x : U.habiroEnvelope =>
      residue aug ((U₀).obj (U.enlargedEnvelope ν)) (includeEnvelope U ν x)) ∧
    ∀ x : U.habiroEnvelope,
      residue aug ((U₀).obj (U.enlargedEnvelope ν)) (includeEnvelope U ν x) = 0 ↔
        ∃ y : U.habiroEnvelope, x = H • y :=
  representatives (includeEnvelope_reduction U ν) (residue aug ((U₀).obj (U.enlargedEnvelope ν)))
    (residue_exact _ _ aug_quotient)

private theorem exists_coefficientIso :
    ∃ e : (specialize aug).obj (U.enlargedEnvelope ν) ≅
        (specialize completedBaseAug).obj (coefficient U),
      ∀ x : U.habiroEnvelope,
        e.hom (residue aug ((U₀).obj (U.enlargedEnvelope ν)) (includeEnvelope U ν x)) =
          residue completedBaseAug ((U₁).obj (coefficient U)) (Taylor.map U x) := by
  let p := (residue aug ((U₀).obj (U.enlargedEnvelope ν))).comp
    ((U₀).map (includeEnvelope U ν)).hom.toAddMonoidHom.toIntLinearMap
  let q := residue completedBaseAug ((U₁).obj (coefficient U))
  have hq := representatives (Z := (specialize completedBaseAug).obj (coefficient U))
    (Taylor.reduction U) q (taylor_exact U)
  exact identify (M := (U₀).obj U.habiroEnvelope) p
    (q.comp (Taylor.map U).hom.toAddMonoidHom.toIntLinearMap) (includeEnvelope_residue U ν).1 hq.1
    (fun x => ((includeEnvelope_residue U ν).2 x).trans (hq.2 x).symm)

end

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. The integral scalar extension
of either enlarged completion is the integral scalar extension of the
ordinary §7 coefficient, at a single presentation. -/
def coefficientIso : (specialize aug).obj (U.enlargedEnvelope ν) ≅
    (specialize completedBaseAug).obj (coefficient U) :=
  (exists_coefficientIso U ν).choose

/-- The comparison takes the residue of an ordinary completed fraction
to the residue of its Taylor image. These representatives exhaust the source. -/
theorem coefficientIso_apply (x : U.habiroEnvelope) :
    (coefficientIso U ν).hom
        (residue aug ((U₀).obj (U.enlargedEnvelope ν)) (includeEnvelope U ν x)) =
      residue completedBaseAug ((U₁).obj (coefficient U)) (Taylor.map U x) :=
  (exists_coefficientIso U ν).choose_spec x

/-- Paper: Complete §I.3.1.2. The specialized square commutes whenever
the map on §7 coefficients is the completed map of the same presentation. -/
theorem coefficientIso_natural {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (d : coefficient U ⟶ coefficient V)
    (hd : d.hom.toRingHom = U.localCompletedMap V.toPresentation poly poly g) :
    (specialize aug).map (enlargedEnvelopeMap g hg ν) ≫ (coefficientIso V ν).hom =
      (coefficientIso U ν).hom ≫ (specialize completedBaseAug).map d := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (includeEnvelope_residue U ν).1 y
  have hl : (specialize aug).map (enlargedEnvelopeMap g hg ν)
      (residue aug ((U₀).obj (U.enlargedEnvelope ν)) (includeEnvelope U ν x)) =
      residue aug ((U₀).obj (V.enlargedEnvelope ν)) (includeEnvelope V ν (habiroEnvelopeMap g x)) :=
    (residue_map aug ((U₀).map (enlargedEnvelopeMap g hg ν)) (includeEnvelope U ν x)).trans
      (congrArg (residue aug ((U₀).obj (V.enlargedEnvelope ν)))
        (ConcreteCategory.congr_hom (includeEnvelope_natural ν g hg).symm x))
  have hr : (specialize completedBaseAug).map d
      (residue completedBaseAug ((U₁).obj (coefficient U)) (Taylor.map U x)) =
      residue completedBaseAug ((U₁).obj (coefficient V)) (Taylor.map V (habiroEnvelopeMap g x)) :=
    (residue_map completedBaseAug ((U₁).map d) (Taylor.map U x)).trans
      (congrArg (residue completedBaseAug ((U₁).obj (coefficient V)))
        ((RingHom.congr_fun hd (Taylor.map U x)).trans (Taylor.natural U V g x).symm))
  exact (congrArg (coefficientIso V ν).hom hl).trans
    ((coefficientIso_apply V ν _).trans (hr.symm.trans
      (congrArg ((specialize completedBaseAug).map d) (coefficientIso_apply U ν x).symm)))

end Masullo.ADII.Hab.TaylorNerve
