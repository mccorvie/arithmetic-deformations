module

public import Masullo.AppendixA.SmallEtale.Thickenings
import Masullo.AppendixA.SmallEtale.FormalLiftDescent_Imports

/-! Complete, Appendix A.

ADI v1, §3.5. Sections over affine objects given only on the closed fibre. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex
open Masullo.ADII (h jacksonComplex)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Proposition A.3.5.3, p. 498. The complete algebra of a compatible affine
étale lift. Each positive precision is étale over the matching precision of R,
and the marked first quotient is the specified affine object over the closed fibre. -/
structure FormalLift (X : AffineChart) (W : (fibre X).Etale) where
  A : CommAlgCat.{0} S
  fromRing : X.ring →ₐ[S] A
  complete : IsAdicComplete (hIdeal A) A
  regular : IsSMulRegular A (algebraMap S A h)
  level : ∀ m : ℕ, (X.ring ⧸ hIdeal X.ring ^ (m+1)) →+* (A ⧸ hIdeal A ^ (m+1))
  level_etale : ∀ m, (level m).Etale
  level_spec : ∀ m x, level m (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (fromRing x)
  reduction : (X.ring ⧸ hIdeal X.ring) →+* (A ⧸ hIdeal A)
  reduction_spec : ∀ x, reduction (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (fromRing x)
  mark : W.left ≅ Spec (CommRingCat.of (A ⧸ hIdeal A))
  mark_over : mark.hom ≫ Spec.map (CommRingCat.ofHom reduction) = W.hom

namespace FormalLift

section BaseHelpers

private theorem h_prime_P (d : ℕ) : Prime (algebraMap S (MvPolynomial (Fin d) S) h) := by
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.prime_C_iff]
  show Prime ((Polynomial.X - 1 : Polynomial ℤ))
  simpa only [Polynomial.C_1] using Polynomial.prime_X_sub_C (1 : ℤ)

private theorem mem_hIdeal_h (B : Type*) [CommRing B] [Algebra S B] :
    algebraMap S B h ∈ hIdeal B := Ideal.subset_span rfl

end BaseHelpers

section CompletionLift
/-! Private helpers: the `h`-adic completion of a Noetherian chart ring is a formal lift of the
identity étale neighbourhood of the closed fibre. -/

open scoped Pointwise in
private theorem evalKer {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  rw [← Ideal.map_pow]
  ext x
  have he : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
  have he' : AdicCompletion.evalₐ I n x = 0 ↔ AdicCompletion.eval I R n x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval I x (le_of_eq he.symm), hx, map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq he), hx, map_zero]
  rw [RingHom.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [he', ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map]
  rfl

private theorem hIdeal_completion (R : Type) [CommRing R] [Algebra S R] :
    hIdeal (AdicCompletion (hIdeal R) R) =
      (hIdeal R).map (algebraMap R (AdicCompletion (hIdeal R) R)) := by
  rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]

private theorem hIdeal_fg (R : Type) [CommRing R] [Algebra S R] : (hIdeal R).FG :=
  Submodule.fg_span_singleton _

private theorem completion_le_comap (R : Type) [CommRing R] [Algebra S R] (n : ℕ) :
    hIdeal R ^ n ≤ (hIdeal (AdicCompletion (hIdeal R) R) ^ n).comap
      (algebraMap R (AdicCompletion (hIdeal R) R)) :=
  Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow, hIdeal_completion])

private theorem completion_quot_bijective (R : Type) [CommRing R] [Algebra S R] (n : ℕ)
    {J : Ideal R} {J' : Ideal (AdicCompletion (hIdeal R) R)} (hJ : J = hIdeal R ^ n)
    (hJ' : J' = hIdeal (AdicCompletion (hIdeal R) R) ^ n)
    (H : J ≤ J'.comap (algebraMap R (AdicCompletion (hIdeal R) R))) :
    Function.Bijective (Ideal.quotientMap J' (algebraMap R (AdicCompletion (hIdeal R) R)) H) := by
  subst hJ hJ'
  have hker := evalKer (hIdeal R) (hIdeal_fg R) n
  rw [← hIdeal_completion] at hker
  refine ⟨Ideal.quotientMap_injective' fun x hx => ?_, fun y => ?_⟩
  · rw [Ideal.mem_comap, ← hker, RingHom.mem_ker] at hx
    change AdicCompletion.evalₐ (hIdeal R) n (algebraMap R _ x) = 0 at hx
    rwa [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem] at hx
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (hIdeal R) n y)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← hker, RingHom.mem_ker]
    change AdicCompletion.evalₐ (hIdeal R) n (algebraMap R _ r - y) = 0
    rw [map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, hr, sub_self]

/-- The `h`-adic completion of a Noetherian chart ring on which `h` is regular is a formal lift
of the identity étale neighbourhood, with bijective closed-fibre reduction. -/
private theorem completion_lift (X : AffineChart) [IsNoetherianRing X.ring]
    (hreg : IsSMulRegular X.ring (algebraMap S X.ring h)) :
    ∃ T : FormalLift X (Scheme.Etale.mk (𝟙 (fibre X))), Function.Bijective T.reduction := by
  let red := Ideal.quotientMap (hIdeal (AdicCompletion (hIdeal X.ring) X.ring))
    (algebraMap X.ring (AdicCompletion (hIdeal X.ring) X.ring))
    (by simpa only [pow_one] using completion_le_comap X.ring 1)
  have hred : Function.Bijective red :=
    completion_quot_bijective X.ring 1 (pow_one _).symm (pow_one _).symm _
  have : IsIso (CommRingCat.ofHom red) :=
    (RingEquiv.ofBijective red hred).toCommRingCatIso.isIso_hom
  refine ⟨{
    A := CommAlgCat.of S (AdicCompletion (hIdeal X.ring) X.ring)
    fromRing := IsScalarTower.toAlgHom S X.ring (AdicCompletion (hIdeal X.ring) X.ring)
    complete := by
      rw [hIdeal_completion]
      exact AdicCompletion.isAdicComplete_self _ (hIdeal_fg X.ring)
    regular := by
      have : IsSMulRegular (AdicCompletion (hIdeal X.ring) X.ring)
          (algebraMap X.ring (AdicCompletion (hIdeal X.ring) X.ring) (algebraMap S X.ring h)) :=
        hreg.of_flat
      rwa [← IsScalarTower.algebraMap_apply] at this
    level := fun m => Ideal.quotientMap _ (algebraMap X.ring (AdicCompletion (hIdeal X.ring) X.ring))
      (completion_le_comap X.ring (m + 1))
    level_etale := fun m => RingHom.Etale.of_bijective
      (completion_quot_bijective X.ring (m + 1) rfl rfl _)
    level_spec := fun m x => Ideal.quotientMap_mk
    reduction := red
    reduction_spec := fun x => Ideal.quotientMap_mk
    mark := (asIso (Spec.map (CommRingCat.ofHom red))).symm
    mark_over := (asIso (Spec.map (CommRingCat.ofHom red))).inv_hom_id }, hred⟩

end CompletionLift

section EtaleLiftHelpers
/-! Private helpers: étale algebras over the closed fibre lift through every thickening, via a
standard (submersive) presentation whose relations are lifted coefficientwise. -/

open MvPolynomial

/-- The Jacobian determinant of a square family of relations. -/
private noncomputable def liftJac {B : Type} [CommRing B] {ι σ : Type} [Fintype σ]
    (a : σ → ι) (F : σ → MvPolynomial ι B) : MvPolynomial ι B :=
  open scoped Classical in (Matrix.of fun i j : σ => pderiv (a i) (F j)).det

/-- The relations `F` together with `y · J - 1` inverting the Jacobian. -/
private noncomputable def liftRel {B : Type} [CommRing B] {ι σ : Type} [Fintype σ]
    (a : σ → ι) (F : σ → MvPolynomial ι B) : σ ⊕ Unit → MvPolynomial (ι ⊕ Unit) B :=
  Sum.elim (fun j => rename Sum.inl (F j))
    (fun _ => X (Sum.inr ()) * rename Sum.inl (liftJac a F) - 1)

private theorem pderiv_inr_rename {B : Type} [CommRing B] {ι : Type} (p : MvPolynomial ι B)
    (u : Unit) : pderiv (Sum.inr u : ι ⊕ Unit) (rename Sum.inl p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename _ _ hmem)
  exact Sum.inl_ne_inr hi

open scoped Classical in
/-- The lifted presentation is étale. -/
private theorem etale_liftRel {B : Type} [CommRing B] {ι σ : Type} [Fintype ι] [Fintype σ]
    (a : σ → ι) (ha : Function.Bijective a) (F : σ → MvPolynomial ι B) :
    Algebra.Etale B (MvPolynomial (ι ⊕ Unit) B ⧸ Ideal.span (Set.range (liftRel a F))) := by
  let P := Algebra.PreSubmersivePresentation.naive (v := liftRel a F) (Sum.map a id)
    (Sum.map_injective.2 ⟨ha.1, Function.injective_id⟩)
  have hmat : P.jacobiMatrix = Matrix.fromBlocks
      ((Matrix.of fun i j : σ => pderiv (a i) (F j)).map (rename Sum.inl))
      (Matrix.of fun i _ => pderiv (Sum.inl (a i)) (liftRel a F (Sum.inr ()))) 0
      (Matrix.of fun _ _ => rename Sum.inl (liftJac a F)) := by
    refine Matrix.ext fun i j => ?_
    rw [P.jacobiMatrix_apply]
    change pderiv (Sum.map a id i) (liftRel a F j) = _
    rcases i with i | i <;> rcases j with j | j
    · simp [liftRel, pderiv_rename Sum.inl_injective]
    · simp
    · simp [liftRel, pderiv_inr_rename]
    · simp [liftRel, pderiv_inr_rename, Derivation.leibniz]
  have hdet : P.jacobiMatrix.det = rename Sum.inl (liftJac a F) * rename Sum.inl (liftJac a F) := by
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (n := Unit)]
    congr 1
    rw [liftJac, AlgHom.map_det]
    rfl
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (liftRel a F)))
      (rename Sum.inl (liftJac a F))) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (X (Sum.inr ()))) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact Ideal.subset_span ⟨Sum.inr (), rfl⟩
  let P' : Algebra.SubmersivePresentation B
      (MvPolynomial (ι ⊕ Unit) B ⧸ Ideal.span (Set.range (liftRel a F))) (ι ⊕ Unit) (σ ⊕ Unit) :=
    { P with
      jacobian_isUnit := by
        rw [P.jacobian_eq_jacobiMatrix_det, hdet, map_mul]
        exact hunit.mul hunit }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 B
      (MvPolynomial (ι ⊕ Unit) B ⧸ Ideal.span (Set.range (liftRel a F))) :=
    ⟨ι ⊕ Unit, σ ⊕ Unit, inferInstance, inferInstance, P', by
      have hc : Nat.card σ = Nat.card ι := Nat.card_congr (Equiv.ofBijective a ha)
      simp only [Algebra.Presentation.dimension, Nat.card_sum, hc, Nat.sub_self]⟩
  infer_instance

/-- Reduction of an étale algebra modulo an extended ideal is étale. -/
private theorem quotientMap_etale {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (I : Ideal A) (J : Ideal B) (hJ : J = I.map (algebraMap A B))
    (H : I ≤ J.comap (algebraMap A B)) : (Ideal.quotientMap J (algebraMap A B) H).Etale := by
  subst hJ
  have : Algebra.Etale (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
  have h2 : Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) H =
      algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
    apply Ideal.Quotient.ringHom_ext
    ext x
    rfl
  rw [h2]
  exact RingHom.etale_algebraMap.2 this

/-- The chart ring is Noetherian (finite type over a polynomial ring over `ℤ[q]`). -/
private theorem isNoetherian_chart (X : AffineChart) : IsNoetherianRing X.ring := by
  let _ : Algebra (MvPolynomial (Fin X.dim) S) X.ring := X.chart.map.toRingHom.toAlgebra
  have : Algebra.FinitePresentation (MvPolynomial (Fin X.dim) S) X.ring :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 X.chart.etale).2.2
  exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin X.dim) S) X.ring

/-- `h` is regular on the chart ring (flatness over the chart polynomial ring). -/
private theorem h_regular_chart (X : AffineChart) :
    IsSMulRegular X.ring (algebraMap S X.ring h) := by
  let _ : Algebra (MvPolynomial (Fin X.dim) S) X.ring := X.chart.map.toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin X.dim) S) X.ring :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 X.chart.etale).1
  have hP : IsSMulRegular (MvPolynomial (Fin X.dim) S)
      (algebraMap S (MvPolynomial (Fin X.dim) S) h) :=
    fun a b hab => mul_left_cancel₀ (FormalLift.h_prime_P X.dim).ne_zero hab
  have : IsSMulRegular X.ring (algebraMap (MvPolynomial (Fin X.dim) S) X.ring
    (algebraMap S (MvPolynomial (Fin X.dim) S) h)) := hP.of_flat
  rwa [show algebraMap (MvPolynomial (Fin X.dim) S) X.ring (algebraMap S _ h) =
    algebraMap S X.ring h from X.chart.map.commutes h] at this

private theorem hIdeal_map_tower (R D : Type) [CommRing R] [CommRing D] [Algebra S R]
    [Algebra S D] [Algebra R D] [IsScalarTower S R D] :
    (hIdeal R).map (algebraMap R D) = hIdeal D := by
  rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]

private theorem tower_le_comap (R D : Type) [CommRing R] [CommRing D] [Algebra S R]
    [Algebra S D] [Algebra R D] [IsScalarTower S R D] (n : ℕ) :
    hIdeal R ^ n ≤ (hIdeal D ^ n).comap (algebraMap R D) :=
  Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow, hIdeal_map_tower])

private theorem tower_le_comap' (R D : Type) [CommRing R] [CommRing D] [Algebra S R]
    [Algebra S D] [Algebra R D] [IsScalarTower S R D] :
    hIdeal R ≤ (hIdeal D).comap (algebraMap R D) :=
  Ideal.map_le_iff_le_comap.1 (by rw [hIdeal_map_tower])

/-- The `h`-adic completion of an étale algebra over the chart ring, given an identification of
its closed fibre with the marked étale object, is a formal lift. -/
private theorem completion_lift_gen (X : AffineChart) (W : (fibre X).Etale) (D : Type)
    [CommRing D] [Algebra X.ring D] [Algebra S D] [IsScalarTower S X.ring D]
    [Algebra.Etale X.ring D] (e : W.left ≅ Spec (CommRingCat.of (D ⧸ hIdeal D)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.quotientMap (hIdeal D) (algebraMap X.ring D)
      (tower_le_comap' X.ring D))) = W.hom) : Nonempty (FormalLift X W) := by
  have := isNoetherian_chart X
  have : Algebra.FinitePresentation X.ring D := inferInstance
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing X.ring D
  have hreg : IsSMulRegular D (algebraMap S D h) := by
    have : IsSMulRegular D (algebraMap X.ring D (algebraMap S X.ring h)) :=
      (h_regular_chart X).of_flat
    rwa [← IsScalarTower.algebraMap_apply] at this
  let red2 := Ideal.quotientMap (hIdeal (AdicCompletion (hIdeal D) D))
    (algebraMap D (AdicCompletion (hIdeal D) D))
    (by simpa only [pow_one] using completion_le_comap D 1)
  have hred2 : Function.Bijective red2 :=
    completion_quot_bijective D 1 (pow_one _).symm (pow_one _).symm _
  have : IsIso (CommRingCat.ofHom red2) :=
    (RingEquiv.ofBijective red2 hred2).toCommRingCatIso.isIso_hom
  refine ⟨{
    A := CommAlgCat.of S (AdicCompletion (hIdeal D) D)
    fromRing := (IsScalarTower.toAlgHom S D (AdicCompletion (hIdeal D) D)).comp
      (IsScalarTower.toAlgHom S X.ring D)
    complete := by
      rw [hIdeal_completion]
      exact AdicCompletion.isAdicComplete_self _ (hIdeal_fg D)
    regular := by
      have : IsSMulRegular (AdicCompletion (hIdeal D) D)
          (algebraMap D (AdicCompletion (hIdeal D) D) (algebraMap S D h)) :=
        hreg.of_flat
      rwa [← IsScalarTower.algebraMap_apply] at this
    level := fun m => (Ideal.quotientMap _ (algebraMap D (AdicCompletion (hIdeal D) D))
      (completion_le_comap D (m + 1))).comp
      (Ideal.quotientMap _ (algebraMap X.ring D) (tower_le_comap X.ring D (m + 1)))
    level_etale := fun m => RingHom.Etale.stableUnderComposition _ _
      (quotientMap_etale _ _ (by rw [Ideal.map_pow, hIdeal_map_tower]) _)
      (RingHom.Etale.of_bijective (completion_quot_bijective D (m + 1) rfl rfl _))
    level_spec := fun m x => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
      rfl
    reduction := red2.comp (Ideal.quotientMap (hIdeal D) (algebraMap X.ring D)
      (tower_le_comap' X.ring D))
    reduction_spec := fun x => by
      simp only [red2, RingHom.comp_apply, Ideal.quotientMap_mk]
      rfl
    mark := e ≪≫ (asIso (Spec.map (CommRingCat.ofHom red2))).symm
    mark_over := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Iso.trans_hom, Iso.symm_hom, asIso_inv,
        Category.assoc, IsIso.inv_hom_id_assoc, he] }⟩

section LiftIso
open MvPolynomial

variable (X : AffineChart) {E : Type} [CommRing E] [Algebra (X.ring ⧸ hIdeal X.ring) E]
  {ι σ : Type} [Fintype ι] [Fintype σ]
  (P : Algebra.SubmersivePresentation (X.ring ⧸ hIdeal X.ring) E ι σ)

/-- Evaluation of the lifted presentation on the closed fibre: the extra variable goes to the
inverse Jacobian. -/
private noncomputable def liftEval : MvPolynomial (ι ⊕ Unit) X.ring →+* E :=
  eval₂Hom ((algebraMap (X.ring ⧸ hIdeal X.ring) E).comp (Ideal.Quotient.mk _))
    (Sum.elim P.val fun _ => ↑(P.jacobian_isUnit.unit⁻¹))

private theorem liftEval_rename (p : MvPolynomial ι X.ring) :
    liftEval X P (rename Sum.inl p) = aeval P.val (map (Ideal.Quotient.mk (hIdeal X.ring)) p) := by
  rw [liftEval, coe_eval₂Hom, eval₂_rename, aeval_def, eval₂_map]
  rfl

private theorem liftEval_inr (u : Unit) :
    liftEval X P (MvPolynomial.X (Sum.inr u)) = ↑(P.jacobian_isUnit.unit⁻¹) := by
  rw [liftEval, coe_eval₂Hom, eval₂_X]
  rfl

variable (F : σ → MvPolynomial ι X.ring)
  (hF : ∀ j, map (Ideal.Quotient.mk (hIdeal X.ring)) (F j) = P.relation j)
include hF

open scoped Classical in
private theorem aeval_map_liftJac :
    aeval P.val (map (Ideal.Quotient.mk (hIdeal X.ring)) (liftJac P.map F)) = P.jacobian := by
  rw [P.jacobian_eq_jacobiMatrix_det, Algebra.Generators.algebraMap_apply, liftJac,
    RingHom.map_det]
  congr 2
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← pderiv_map, hF,
    P.jacobiMatrix_apply]

private theorem liftEval_rel (j : σ ⊕ Unit) : liftEval X P (liftRel P.map F j) = 0 := by
  rcases j with j | u
  · rw [liftRel, Sum.elim_inl, liftEval_rename, hF]
    exact P.aeval_val_relation j
  · rw [liftRel, Sum.elim_inr, map_sub, map_mul, map_one, liftEval_rename, liftEval_inr,
      aeval_map_liftJac X P F hF, IsUnit.val_inv_mul, sub_self]

/-- The closed fibre of the lifted presentation is the given étale algebra. -/
private theorem exists_lift_iso :
    ∃ θ : (MvPolynomial (ι ⊕ Unit) X.ring ⧸ Ideal.span (Set.range (liftRel P.map F))) ⧸
        hIdeal (MvPolynomial (ι ⊕ Unit) X.ring ⧸ Ideal.span (Set.range (liftRel P.map F))) ≃+* E,
      ∀ r : X.ring, θ (Ideal.Quotient.mk _ (algebraMap X.ring _ r)) =
        algebraMap (X.ring ⧸ hIdeal X.ring) E (Ideal.Quotient.mk _ r) := by
  set I := Ideal.span (Set.range (liftRel P.map F)) with hI
  have hker : ∀ a ∈ I, liftEval X P a = 0 := by
    intro a ha
    refine (Ideal.span_le (I := RingHom.ker (liftEval X P))).2 ?_ ha
    rintro _ ⟨j, rfl⟩
    exact liftEval_rel X P F hF j
  let ψ1 := Ideal.Quotient.lift I (liftEval X P) hker
  have hψ1 : ∀ q, ψ1 (Ideal.Quotient.mk I q) = liftEval X P q := fun q =>
    Ideal.Quotient.lift_mk _ _ _
  have hC : ∀ r : X.ring, liftEval X P (MvPolynomial.C r) =
      algebraMap (X.ring ⧸ hIdeal X.ring) E (Ideal.Quotient.mk _ r) := fun r => by
    rw [liftEval, eval₂Hom_C]
    rfl
  have hkh : ∀ a ∈ hIdeal (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I), ψ1 a = 0 := by
    intro a ha
    rw [hIdeal, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, ← Ideal.Quotient.mk_algebraMap, hψ1, MvPolynomial.algebraMap_apply, hC,
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_hIdeal_h X.ring), map_zero, mul_zero]
  let ψ := Ideal.Quotient.lift _ ψ1 hkh
  have hψ : ∀ q, ψ (Ideal.Quotient.mk _ (Ideal.Quotient.mk I q)) = liftEval X P q := fun q => by
    simp only [ψ, Ideal.Quotient.lift_mk, hψ1]
  let red1 := Ideal.quotientMap (hIdeal (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I))
    (algebraMap X.ring (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I))
    (tower_le_comap' X.ring (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I))
  let χ0 : MvPolynomial ι (X.ring ⧸ hIdeal X.ring) →+*
      (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I) ⧸ hIdeal (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I) :=
    eval₂Hom red1 fun i => Ideal.Quotient.mk _ (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl i)))
  have hχ0 : ∀ p : MvPolynomial ι X.ring, χ0 (map (Ideal.Quotient.mk _) p) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk I (rename Sum.inl p)) := by
    intro p
    have : χ0.comp (map (Ideal.Quotient.mk (hIdeal X.ring))) =
        ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk I)).comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [χ0, red1, RingHom.comp_apply, map_C, eval₂Hom_C, Ideal.quotientMap_mk,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
        rfl
      · intro i
        simp only [χ0, RingHom.comp_apply, map_X, eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, rename_X]
    exact RingHom.congr_fun this p
  have hχker : RingHom.ker (aeval P.val : MvPolynomial ι (X.ring ⧸ hIdeal X.ring) →ₐ[_] E).toRingHom
      ≤ RingHom.ker χ0 := by
    intro q hq
    have hq' : q ∈ P.ker := by
      rw [Algebra.Generators.ker_eq_ker_aeval_val]; exact hq
    rw [← P.span_range_relation_eq_ker] at hq'
    refine (Ideal.span_le (I := RingHom.ker χ0)).2 ?_ hq'
    rintro _ ⟨j, rfl⟩
    have hmem : rename Sum.inl (F j) ∈ I := Ideal.subset_span ⟨Sum.inl j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hF, hχ0, Ideal.Quotient.eq_zero_iff_mem.2 hmem,
      map_zero]
  let χ := (aeval P.val : MvPolynomial ι (X.ring ⧸ hIdeal X.ring) →ₐ[_] E).toRingHom.liftOfRightInverse
    (Function.surjInv P.aeval_val_surjective) (Function.rightInverse_surjInv _) ⟨χ0, hχker⟩
  have hχ : ∀ p, χ (aeval P.val p) = χ0 p := fun p =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ p
  have hgen : ∀ p : MvPolynomial ι X.ring,
      χ (ψ (Ideal.Quotient.mk _ (Ideal.Quotient.mk I (rename Sum.inl p)))) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk I (rename Sum.inl p)) := fun p => by
    rw [hψ, liftEval_rename, hχ, hχ0]
  have hleft : Function.LeftInverse χ ψ := by
    have key : (χ.comp ψ).comp ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk I)) =
        (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk I) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have := hgen (MvPolynomial.C r)
        rwa [rename_C] at this
      · rintro (i | u)
        · have := hgen (MvPolynomial.X i)
          rwa [rename_X] at this
        · simp only [RingHom.comp_apply, hψ, liftEval_inr]
          have hz : χ ↑(P.jacobian_isUnit.unit⁻¹) *
              Ideal.Quotient.mk (hIdeal (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I))
                (Ideal.Quotient.mk I (rename Sum.inl (liftJac P.map F))) = 1 := by
            rw [← hgen, hψ, liftEval_rename, aeval_map_liftJac X P F hF, ← map_mul,
              IsUnit.val_inv_mul, map_one]
          have hx : Ideal.Quotient.mk _ (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr u))) *
              Ideal.Quotient.mk (hIdeal (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I))
                (Ideal.Quotient.mk I (rename Sum.inl (liftJac P.map F))) = 1 := by
            have h0 : Ideal.Quotient.mk I (liftRel P.map F (Sum.inr u)) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨Sum.inr u, rfl⟩)
            rw [liftRel, Sum.elim_inr, map_sub, map_mul, map_one, sub_eq_zero] at h0
            rw [← map_mul, h0, map_one]
          linear_combination
            Ideal.Quotient.mk _ (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr u))) * hz -
              χ ↑(P.jacobian_isUnit.unit⁻¹) * hx
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun key x
  have hsurj : Function.Surjective ψ := by
    intro c
    obtain ⟨p, rfl⟩ := P.aeval_val_surjective c
    obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective p
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk I (rename Sum.inl p)), by
      rw [hψ, liftEval_rename]⟩
  refine ⟨RingEquiv.ofBijective ψ ⟨hleft.injective, hsurj⟩, fun r => ?_⟩
  have e1 : (RingEquiv.ofBijective ψ ⟨hleft.injective, hsurj⟩)
      (Ideal.Quotient.mk _ (algebraMap X.ring _ r)) =
      ψ (Ideal.Quotient.mk _ (algebraMap X.ring (MvPolynomial (ι ⊕ Unit) X.ring ⧸ I) r)) := rfl
  rw [e1, ← hC, ← hψ]
  rfl

end LiftIso

end EtaleLiftHelpers

end FormalLift

/-- Paper: Complete Lemma A.3.5.2, p. 498. Every affine étale object of the special fibre
admits a tower of affine lifts represented by such a complete algebra. -/
theorem exists_formalLift (X : AffineChart) (W : (fibre X).AffineEtale) :
    Nonempty (FormalLift X ((Scheme.AffineEtale.Spec _).obj W)) := by
  let φ0 : CommRingCat.of (X.ring ⧸ hIdeal X.ring) ⟶ W.left.unop := Spec.preimage W.hom
  have key : ∀ {A B : Scheme} {f g : A ⟶ B}, f = g → Etale g → Etale f := fun h hg => h ▸ hg
  have hW : Etale (Spec.map φ0) := key (Spec.map_preimage W.hom) W.prop
  have hφ : φ0.hom.Etale := HasRingHomProperty.Spec_iff.1 hW
  let _ : Algebra (X.ring ⧸ hIdeal X.ring) W.left.unop := φ0.hom.toAlgebra
  have hE : Algebra.Etale (X.ring ⧸ hIdeal X.ring) W.left.unop := hφ
  obtain ⟨ι, σ, _, _, P, hP⟩ :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 hE).out
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  have ha : Function.Bijective P.map := P.map_inj.bijective_of_nat_card_le (by
    simp only [Algebra.Presentation.dimension] at hP; omega)
  choose F hF using fun j => MvPolynomial.map_surjective (Ideal.Quotient.mk (hIdeal X.ring))
    Ideal.Quotient.mk_surjective (P.relation j)
  have := FormalLift.etale_liftRel P.map ha F
  obtain ⟨θ, hθ⟩ := FormalLift.exists_lift_iso X P F hF
  refine FormalLift.completion_lift_gen X _
    (MvPolynomial (ι ⊕ Unit) X.ring ⧸ Ideal.span (Set.range (FormalLift.liftRel P.map F)))
    (Scheme.Spec.mapIso θ.toCommRingCatIso.op) ?_
  change Spec.map θ.toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_preimage W.hom)
  congr 1
  ext x
  exact hθ x

namespace FormalLift
variable {X : AffineChart} {W : (fibre X).Etale} (T : FormalLift X W)

section FormalLiftHelpers
/-! Private helpers: formal-étale uniqueness and existence of lifts at each h-adic level. -/

private theorem fu_ext {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    {e : R →+* B} (he : e.FormallyUnramified) (K : Ideal C) (hK : IsNilpotent K)
    {φ ψ : B →+* C} (hcomp : φ.comp e = ψ.comp e)
    (hK' : ∀ b, Ideal.Quotient.mk K (φ b) = Ideal.Quotient.mk K (ψ b)) : φ = ψ := by
  let _ := e.toAlgebra
  let _ := (φ.comp e).toAlgebra
  have : Algebra.FormallyUnramified R B := he
  let φ' : B →ₐ[R] C := { φ with commutes' := fun _ => rfl }
  let ψ' : B →ₐ[R] C := { ψ with commutes' := fun r => (RingHom.congr_fun hcomp r).symm }
  have := Algebra.FormallyUnramified.ext K hK (g₁ := φ') (g₂ := ψ') hK'
  ext b
  exact AlgHom.congr_fun this b

private theorem fs_lift {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    {e : R →+* B} (he : e.FormallySmooth) (K : Ideal C) (hK : IsNilpotent K)
    (τ : R →+* C) (g : B →+* C ⧸ K) (hg : g.comp e = (Ideal.Quotient.mk K).comp τ) :
    ∃ φ : B →+* C, φ.comp e = τ ∧ (Ideal.Quotient.mk K).comp φ = g := by
  let _ := e.toAlgebra
  let _ := τ.toAlgebra
  have : Algebra.FormallySmooth R B := he
  let g' : B →ₐ[R] C ⧸ K := { g with commutes' := fun r => RingHom.congr_fun hg r }
  refine ⟨(Algebra.FormallySmooth.lift K hK g').toRingHom, ?_, ?_⟩
  · ext r
    exact (Algebra.FormallySmooth.lift K hK g').commutes r
  · ext b
    exact Algebra.FormallySmooth.mk_lift K hK g' b

private theorem pow_kill {B C : Type*} [CommRing B] [Algebra S B] [CommRing C] (F : B →+* C)
    (m : ℕ) (hF : F (algebraMap S B h) ^ (m + 1) = 0) : ∀ a ∈ hIdeal B ^ (m + 1), F a = 0 := by
  intro a ha
  rw [hIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, map_pow, hF, mul_zero]

private theorem mk_h_pow (B : Type*) [CommRing B] [Algebra S B] (m : ℕ) :
    Ideal.Quotient.mk (hIdeal B ^ (m + 1)) (algebraMap S B h) ^ (m + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span rfl) _

private theorem nilpotent_level (B : Type*) [CommRing B] [Algebra S B] (m : ℕ) :
    IsNilpotent ((hIdeal B).map (Ideal.Quotient.mk (hIdeal B ^ (m + 1)))) := by
  refine ⟨m + 1, ?_⟩
  rw [← Ideal.map_pow, Ideal.zero_eq_bot]
  exact Ideal.map_quotient_self _

private theorem mk_level_eq {B : Type*} [CommRing B] [Algebra S B] (m : ℕ) {a b : B}
    (hab : Ideal.Quotient.mk (hIdeal B) a = Ideal.Quotient.mk (hIdeal B) b) :
    Ideal.Quotient.mk ((hIdeal B).map (Ideal.Quotient.mk (hIdeal B ^ (m + 1))))
        (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk ((hIdeal B).map (Ideal.Quotient.mk (hIdeal B ^ (m + 1))))
        (Ideal.Quotient.mk _ b) := by
  rw [Ideal.Quotient.eq] at hab ⊢
  rw [← map_sub]
  exact Ideal.mem_map_of_mem _ hab

/-- Two ring maps out of `A` into a ring where `h^{m+1}` vanishes agree when they agree on the
chart coordinates and modulo a nilpotent ideal (formal unramifiedness of chart and level `m`). -/
private theorem level_ext (m : ℕ) {C : Type*} [CommRing C] (K : Ideal C) (hK : IsNilpotent K)
    {F G : T.A →+* C} (hF : F (algebraMap S T.A h) ^ (m + 1) = 0)
    (hG : G (algebraMap S T.A h) ^ (m + 1) = 0)
    (hc : (F.comp T.fromRing.toRingHom).comp X.chart.map.toRingHom =
      (G.comp T.fromRing.toRingHom).comp X.chart.map.toRingHom)
    (hK' : ∀ a, Ideal.Quotient.mk K (F a) = Ideal.Quotient.mk K (G a)) : F = G := by
  have h1 : F.comp T.fromRing.toRingHom = G.comp T.fromRing.toRingHom :=
    fu_ext X.chart.etale.formallyUnramified K hK hc (fun r => hK' _)
  let F' := Ideal.Quotient.lift (hIdeal T.A ^ (m + 1)) F (pow_kill F m hF)
  let G' := Ideal.Quotient.lift (hIdeal T.A ^ (m + 1)) G (pow_kill G m hG)
  have h2 : F'.comp (T.level m) = G'.comp (T.level m) := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp only [RingHom.comp_apply, T.level_spec, F', G', Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun h1 r
  have h3 : F' = G' := fu_ext (T.level_etale m).formallyUnramified K hK h2 (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa only [F', G', Ideal.Quotient.lift_mk] using hK' a)
  ext a
  have := RingHom.congr_fun h3 (Ideal.Quotient.mk _ a)
  simpa only [F', G', Ideal.Quotient.lift_mk] using this

private theorem hsm : StrictMono (fun n : ℕ => n + 1) := fun _ _ hab => Nat.succ_lt_succ hab

private theorem haus_eq {a b : T.A}
    (H : ∀ m, Ideal.Quotient.mk (hIdeal T.A ^ (m + 1)) a =
      Ideal.Quotient.mk (hIdeal T.A ^ (m + 1)) b) : a = b := by
  have := T.complete
  exact congrFun (IsHausdorff.StrictMono.funext' (hIdeal T.A) hsm
    (f := fun _ : Unit => a) (g := fun _ => b) (fun n _ => H n)) ()

/-- Global uniqueness: an `S`-algebra endomorphism of the formal lift is determined by the
chart coordinates and its reduction modulo `h`. -/
private theorem alg_ext {φ ψ : T.A →ₐ[S] T.A}
    (hc : ∀ j, φ (T.fromRing (X.chart.map (MvPolynomial.X j))) =
      ψ (T.fromRing (X.chart.map (MvPolynomial.X j))))
    (hh : ∀ a, Ideal.Quotient.mk (hIdeal T.A) (φ a) = Ideal.Quotient.mk (hIdeal T.A) (ψ a)) :
    φ = ψ := by
  ext a
  refine T.haus_eq (fun m => ?_)
  have key := level_ext T m _ (nilpotent_level T.A m)
    (F := (Ideal.Quotient.mk (hIdeal T.A ^ (m + 1))).comp φ.toRingHom)
    (G := (Ideal.Quotient.mk (hIdeal T.A ^ (m + 1))).comp ψ.toRingHom)
    (by simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes]; exact mk_h_pow _ m)
    (by simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes]; exact mk_h_pow _ m)
    (by
      apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hc j])
    (fun a => mk_level_eq m (hh a))
  exact RingHom.congr_fun key a

private theorem factorPow_mem_map {B : Type*} [CommRing B] (I : Ideal B) (m : ℕ) {y : B ⧸ I ^ (m + 1 + 1)}
    (hy : y ∈ I.map (Ideal.Quotient.mk (I ^ (m + 1 + 1)))) :
    Ideal.Quotient.factorPow I (Nat.le_succ (m + 1)) y ∈ I.map (Ideal.Quotient.mk (I ^ (m + 1))) := by
  have := Ideal.mem_map_of_mem (Ideal.Quotient.factorPow I (Nat.le_succ (m + 1))) hy
  rwa [Ideal.map_map, Ideal.Quotient.factor_comp_mk] at this

/-- Level `m` lift of a map on chart coordinates congruent to the identity modulo `h`. -/
private theorem level_exists (τ : MvPolynomial (Fin X.dim) S →ₐ[S] T.A)
    (hτ : ∀ j, Ideal.Quotient.mk (hIdeal T.A) (τ (MvPolynomial.X j)) =
      Ideal.Quotient.mk (hIdeal T.A) (T.fromRing (X.chart.map (MvPolynomial.X j)))) (m : ℕ) :
    ∃ F : T.A →+* T.A ⧸ hIdeal T.A ^ (m + 1),
      (F.comp T.fromRing.toRingHom).comp X.chart.map.toRingHom =
        (Ideal.Quotient.mk _).comp τ.toRingHom ∧
      ∀ a, F a - Ideal.Quotient.mk _ a ∈ (hIdeal T.A).map (Ideal.Quotient.mk (hIdeal T.A ^ (m + 1))) := by
  have hKn := nilpotent_level T.A m
  have hg : ((Ideal.Quotient.mk ((hIdeal T.A).map (Ideal.Quotient.mk (hIdeal T.A ^ (m + 1))))).comp
      ((Ideal.Quotient.mk _).comp T.fromRing.toRingHom)).comp X.chart.map.toRingHom =
      (Ideal.Quotient.mk _).comp ((Ideal.Quotient.mk _).comp τ.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      exact (mk_level_eq m (hτ j)).symm
  obtain ⟨ρ, hρc, hρK⟩ := fs_lift ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    X.chart.etale).2.formallySmooth _ hKn _ _ hg
  have hρh : ρ (algebraMap S X.ring h) ^ (m + 1) = 0 := by
    have : ρ (algebraMap S X.ring h) = Ideal.Quotient.mk _ (algebraMap S T.A h) := by
      have := RingHom.congr_fun hρc (algebraMap S _ h)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes] at this
      exact this
    rw [this]
    exact mk_h_pow _ m
  let ρ' := Ideal.Quotient.lift (hIdeal X.ring ^ (m + 1)) ρ (pow_kill ρ m hρh)
  have hg2 : (Ideal.Quotient.mk ((hIdeal T.A).map (Ideal.Quotient.mk (hIdeal T.A ^ (m + 1))))).comp
      (T.level m) = (Ideal.Quotient.mk _).comp ρ' := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp only [RingHom.comp_apply, T.level_spec, ρ', Ideal.Quotient.lift_mk]
    exact (RingHom.congr_fun hρK r).symm
  obtain ⟨φ, hφl, hφK⟩ := fs_lift ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (T.level_etale m)).2.formallySmooth _ hKn ρ' _ hg2
  refine ⟨φ.comp (Ideal.Quotient.mk _), ?_, fun a => ?_⟩
  · rw [← hρc]
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [← T.level_spec, ← RingHom.comp_apply φ (T.level m), hφl]
    simp only [ρ', Ideal.Quotient.lift_mk]
  · rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hφK _

/-- Global existence: a map on chart coordinates congruent to them modulo `h` extends to an
`S`-algebra endomorphism of the formal lift which is the identity modulo `h`. -/
private theorem alg_exists (τ : MvPolynomial (Fin X.dim) S →ₐ[S] T.A)
    (hτ : ∀ j, Ideal.Quotient.mk (hIdeal T.A) (τ (MvPolynomial.X j)) =
      Ideal.Quotient.mk (hIdeal T.A) (T.fromRing (X.chart.map (MvPolynomial.X j)))) :
    ∃ φ : T.A →ₐ[S] T.A, (∀ j, φ (T.fromRing (X.chart.map (MvPolynomial.X j))) =
      τ (MvPolynomial.X j)) ∧
      ∀ a, Ideal.Quotient.mk (hIdeal T.A) (φ a) = Ideal.Quotient.mk (hIdeal T.A) a := by
  have := T.complete
  choose F hFc hFK using level_exists T τ hτ
  have hFp : ∀ m p, F m (T.fromRing (X.chart.map p)) = Ideal.Quotient.mk _ (τ p) := fun m p => by
    have := RingHom.congr_fun (hFc m) p
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using this
  have hFs : ∀ m s, F m (algebraMap S T.A s) = Ideal.Quotient.mk _ (algebraMap S T.A s) :=
    fun m s => by
      have := hFp m (algebraMap S _ s)
      rwa [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes] at this
  have hcompat : ∀ {m : ℕ}, (Ideal.Quotient.factorPow (hIdeal T.A)
      (hsm.monotone m.le_succ)).comp (F (m + 1)) = F m := by
    intro m
    refine level_ext T m _ (nilpotent_level T.A m) ?_ ?_ ?_ ?_
    · simp only [RingHom.comp_apply, hFs, Ideal.Quotient.factor_mk]
      exact mk_h_pow _ m
    · rw [hFs]; exact mk_h_pow _ m
    · apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hFp,
        Ideal.Quotient.factor_mk]
    · intro a
      rw [Ideal.Quotient.eq]
      have h1 := factorPow_mem_map (hIdeal T.A) m (hFK (m + 1) a)
      rw [map_sub, Ideal.Quotient.factor_mk] at h1
      have h2 := hFK m a
      have : (Ideal.Quotient.factorPow (hIdeal T.A) (hsm.monotone m.le_succ)).comp (F (m + 1)) a
          - F m a = (Ideal.Quotient.factorPow (hIdeal T.A) (Nat.le_succ (m + 1)) (F (m + 1) a)
            - Ideal.Quotient.mk _ a) - (F m a - Ideal.Quotient.mk _ a) := by
        rw [RingHom.comp_apply]; ring
      rw [this]
      exact Ideal.sub_mem _ h1 h2
  let φ0 := IsAdicComplete.StrictMono.liftRingHom (hIdeal T.A) hsm F hcompat
  have hφ0 : ∀ m a, Ideal.Quotient.mk (hIdeal T.A ^ (m + 1)) (φ0 a) = F m a := fun m a =>
    IsAdicComplete.StrictMono.mk_liftRingHom (hIdeal T.A) hsm F hcompat a
  refine ⟨{ φ0 with commutes' := fun s => T.haus_eq (fun m => by
      change Ideal.Quotient.mk _ (φ0 (algebraMap S _ s)) = _
      rw [hφ0, hFs]) }, fun j => T.haus_eq (fun m => ?_), fun a => ?_⟩
  · change Ideal.Quotient.mk _ (φ0 _) = _
    rw [hφ0, hFp]
  · change Ideal.Quotient.mk _ (φ0 a) = _
    rw [Ideal.Quotient.eq]
    have h1 := hFK 0 a
    rw [← hφ0, ← map_sub, Ideal.mem_quotient_iff_mem (by rw [zero_add, pow_one])] at h1
    exact h1

open scoped Pointwise in
private theorem quot_regular_iff {B : Type*} [CommRing B] (y x : B) :
    IsSMulRegular (QuotSMulTop y B) x ↔ ∀ z : B, x * z ∈ Ideal.span {y} → z ∈ Ideal.span {y} := by
  have hmem : ∀ z : B, z ∈ (y • (⊤ : Submodule B B)) ↔ z ∈ Ideal.span {y} := fun z => by
    rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨b, -, rfl⟩; exact ⟨b, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, Submodule.mem_top, by rw [smul_eq_mul, mul_comm]⟩
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro H z hz
    have := H (Submodule.Quotient.mk z)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      hmem, hmem, smul_eq_mul] at this
    exact this hz
  · intro H q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmem, smul_eq_mul] at hq
    rw [Submodule.Quotient.mk_eq_zero, hmem]
    exact H z hq

private theorem h_not_dvd_X {d : ℕ} (i : Fin d) :
    ¬ algebraMap S (MvPolynomial (Fin d) S) h ∣ MvPolynomial.X i := by
  rintro ⟨q, hq⟩
  have := congrArg (MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ))) hq
  rw [map_mul, MvPolynomial.map_X, MvPolynomial.algebraMap_eq, MvPolynomial.map_C] at this
  have h1 : Polynomial.evalRingHom (1 : ℤ) h = 0 := by
    show Polynomial.eval 1 (Polynomial.X - 1 : Polynomial ℤ) = 0
    simp
  rw [h1, map_zero, zero_mul] at this
  exact MvPolynomial.X_ne_zero i this

/-- The chart coordinate is regular modulo `h` on the chart ring (flatness over the chart). -/
private theorem x_regular_R (i : Fin X.dim) (r : X.ring)
    (hr : X.chart.map (MvPolynomial.X i) * r ∈ hIdeal X.ring) : r ∈ hIdeal X.ring := by
  let _ : Algebra (MvPolynomial (Fin X.dim) S) X.ring := X.chart.map.toRingHom.toAlgebra
  have hflat : Module.Flat (MvPolynomial (Fin X.dim) S) X.ring :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 X.chart.etale).1
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin X.dim) S)
      [algebraMap S (MvPolynomial (Fin X.dim) S) h, MvPolynomial.X i] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨fun a b hab => mul_left_cancel₀ (h_prime_P _).ne_zero hab, ?_⟩
    rw [quot_regular_iff]
    intro z hz
    rw [Ideal.mem_span_singleton] at hz ⊢
    exact ((h_prime_P _).dvd_or_dvd hz).resolve_left (h_not_dvd_X i)
  have : RingTheory.Sequence.IsWeaklyRegular X.ring _ := hreg.of_flat
  rw [List.map_cons, List.map_cons, List.map_nil, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff, quot_regular_iff] at this
  have h2 : algebraMap (MvPolynomial (Fin X.dim) S) X.ring (algebraMap S _ h) =
      algebraMap S X.ring h := X.chart.map.commutes h
  rw [h2] at this
  exact this.2 r hr

/-- The chart coordinate is regular modulo `h` on the formal lift (flatness of level `0`). -/
private theorem x_regular_mod_h (i : Fin X.dim) (b : T.A)
    (hb : T.fromRing (X.chart.map (MvPolynomial.X i)) * b ∈ hIdeal T.A) : b ∈ hIdeal T.A := by
  let _ : Algebra (X.ring ⧸ hIdeal X.ring ^ (0 + 1)) (T.A ⧸ hIdeal T.A ^ (0 + 1)) :=
    (T.level 0).toAlgebra
  have hflat : Module.Flat (X.ring ⧸ hIdeal X.ring ^ (0 + 1)) (T.A ⧸ hIdeal T.A ^ (0 + 1)) :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 (T.level_etale 0)).1
  have hreg : IsSMulRegular (X.ring ⧸ hIdeal X.ring ^ (0 + 1))
      (Ideal.Quotient.mk (hIdeal X.ring ^ (0 + 1)) (X.chart.map (MvPolynomial.X i))) := by
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one] at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one]
    exact x_regular_R i z hz
  have hA : IsSMulRegular (T.A ⧸ hIdeal T.A ^ (0 + 1)) (algebraMap (X.ring ⧸ hIdeal X.ring ^ (0 + 1))
      (T.A ⧸ hIdeal T.A ^ (0 + 1))
      (Ideal.Quotient.mk (hIdeal X.ring ^ (0 + 1)) (X.chart.map (MvPolynomial.X i)))) :=
    hreg.of_flat
  have h1 : algebraMap (X.ring ⧸ hIdeal X.ring ^ (0 + 1)) (T.A ⧸ hIdeal T.A ^ (0 + 1))
      (Ideal.Quotient.mk (hIdeal X.ring ^ (0 + 1)) (X.chart.map (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (T.fromRing (X.chart.map (MvPolynomial.X i))) := T.level_spec 0 _
  rw [h1] at hA
  have := hA.right_eq_zero_of_smul (x := Ideal.Quotient.mk (hIdeal T.A ^ (0 + 1)) b) (by
    rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one]
    exact hb)
  rwa [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one] at this

/-- The chart coordinate is a nonzerodivisor on the formal lift. -/
private theorem x_regular_A (i : Fin X.dim) {a : T.A}
    (ha : T.fromRing (X.chart.map (MvPolynomial.X i)) * a = 0) : a = 0 := by
  have key : ∀ n (b : T.A), T.fromRing (X.chart.map (MvPolynomial.X i)) * b = 0 →
      b ∈ hIdeal T.A ^ n := by
    intro n
    induction n with
    | zero => intro b _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro b hb
      have hb1 := T.x_regular_mod_h i b (by rw [hb]; exact Ideal.zero_mem _)
      rw [hIdeal, Ideal.mem_span_singleton'] at hb1
      obtain ⟨c, rfl⟩ := hb1
      have hc : T.fromRing (X.chart.map (MvPolynomial.X i)) * c = 0 := by
        refine T.regular.right_eq_zero_of_smul ?_
        rw [smul_eq_mul, ← hb]; ring
      rw [pow_succ]
      exact Ideal.mul_mem_mul (ih c hc) (Ideal.subset_span rfl)
  refine (T.haus_eq (b := 0) fun m => ?_)
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact key _ a ha

/-- `h · xᵢ` is a nonzerodivisor on the formal lift. -/
private theorem hx_cancel (i : Fin X.dim) {a b : T.A}
    (hab : algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * a =
      algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * b) : a = b := by
  rw [← sub_eq_zero]
  refine T.x_regular_A i (T.regular.right_eq_zero_of_smul ?_)
  rw [smul_eq_mul, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hab, sub_self]

end FormalLiftHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. On the limit of the lifted rings, scale one
parameter by q, fix all the others, and lift the identity on the closed fibre. -/
@[expose] def IsScaling (i : Fin X.dim) (α : T.A ≃ₐ[S] T.A) : Prop :=
  (∀ z, Ideal.Quotient.mk (hIdeal T.A) (α z) = Ideal.Quotient.mk _ z) ∧ ∀ j,
    let x := T.fromRing (X.chart.map (MvPolynomial.X j))
    α x = if j = i then algebraMap S T.A Polynomial.X * x else x

section ScalingHelpers

private theorem scaling_apply {i : Fin X.dim} {α : T.A ≃ₐ[S] T.A} (hα : T.IsScaling i α)
    (k : Fin X.dim) : α (T.fromRing (X.chart.map (MvPolynomial.X k))) =
      if k = i then algebraMap S T.A Polynomial.X * T.fromRing (X.chart.map (MvPolynomial.X k))
      else T.fromRing (X.chart.map (MvPolynomial.X k)) := hα.2 k


private theorem algebraMap_h_eq (B : Type*) [CommRing B] [Algebra S B] :
    algebraMap S B h = algebraMap S B Polynomial.X - 1 := by
  rw [show h = (Polynomial.X - 1 : S) from rfl, map_sub, map_one]

/-- Lift of the substitution `xᵢ ↦ u xᵢ` (other coordinates fixed) for `u ≡ 1 mod h`. -/
private theorem scaled_exists (i : Fin X.dim) (u : T.A) (hu : u - 1 ∈ hIdeal T.A) :
    ∃ φ : T.A →ₐ[S] T.A, (∀ k, φ (T.fromRing (X.chart.map (MvPolynomial.X k))) =
      if k = i then u * T.fromRing (X.chart.map (MvPolynomial.X k))
      else T.fromRing (X.chart.map (MvPolynomial.X k))) ∧
      ∀ a, Ideal.Quotient.mk (hIdeal T.A) (φ a) = Ideal.Quotient.mk (hIdeal T.A) a := by
  obtain ⟨φ, h1, h2⟩ := T.alg_exists (MvPolynomial.aeval fun k =>
    if k = i then u * T.fromRing (X.chart.map (MvPolynomial.X k))
    else T.fromRing (X.chart.map (MvPolynomial.X k))) (fun k => by
      rw [MvPolynomial.aeval_X]
      split_ifs
      · rw [Ideal.Quotient.eq, ← sub_one_mul]
        exact Ideal.mul_mem_right _ _ hu
      · rfl)
  exact ⟨φ, fun k => by rw [h1, MvPolynomial.aeval_X], h2⟩

private theorem fixes_inv {φ : T.A →ₐ[S] T.A} {v : T.A}
    (hv : v * algebraMap S T.A Polynomial.X = 1) : φ v = v := by
  have hq : IsUnit (algebraMap S T.A Polynomial.X) :=
    IsUnit.of_mul_eq_one v (by rw [mul_comm]; exact hv)
  have : φ v * algebraMap S T.A Polynomial.X = v * algebraMap S T.A Polynomial.X := by
    calc φ v * algebraMap S T.A Polynomial.X = φ v * φ (algebraMap S T.A Polynomial.X) := by
          rw [AlgHom.commutes]
      _ = 1 := by rw [← map_mul, hv, map_one]
      _ = _ := hv.symm
  exact hq.mul_left_inj.1 this

/-- Existence of the lifted scaling in direction `i`. -/
private theorem exists_scaling (i : Fin X.dim) : ∃ α, T.IsScaling i α := by
  have := T.complete
  have hunit : IsUnit (algebraMap S T.A Polynomial.X) := by
    have := (Ring.mem_jacobson_iff.1 (IsAdicComplete.le_jacobson (hIdeal T.A)
      (mem_hIdeal_h T.A))) 1
    rwa [mul_one, algebraMap_h_eq, sub_add_cancel] at this
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  obtain ⟨φ, hφ1, hφ2⟩ := T.scaled_exists i (algebraMap S T.A Polynomial.X) (by
    rw [← algebraMap_h_eq]; exact mem_hIdeal_h T.A)
  obtain ⟨ψ, hψ1, hψ2⟩ := T.scaled_exists i v (by
    have : v - 1 = -(v * algebraMap S T.A h) := by
      rw [algebraMap_h_eq, mul_sub, hv]; ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (mem_hIdeal_h T.A)))
  have e1 : φ.comp ψ = AlgHom.id S T.A := T.alg_ext (fun k => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hψ1]
      by_cases hk : k = i
      · subst hk
        simp only [↓reduceIte, map_mul, hφ1, fixes_inv T hv]
        rw [← mul_assoc, hv, one_mul]
      · simp only [hk, ↓reduceIte, hφ1])
    (fun a => by simp only [AlgHom.comp_apply, AlgHom.id_apply, hφ2, hψ2])
  have e2 : ψ.comp φ = AlgHom.id S T.A := T.alg_ext (fun k => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, hφ1]
      by_cases hk : k = i
      · subst hk
        simp only [↓reduceIte, map_mul, hψ1, AlgHom.commutes]
        rw [← mul_assoc, mul_comm _ v, hv, one_mul]
      · simp only [hk, ↓reduceIte, hψ1])
    (fun a => by simp only [AlgHom.comp_apply, AlgHom.id_apply, hφ2, hψ2])
  exact ⟨AlgEquiv.ofAlgHom φ ψ e1 e2, fun z => hφ2 z, fun k => hφ1 k⟩

private theorem x_regular_mod_pow (i : Fin X.dim) (n : ℕ) (c : T.A)
    (hc : T.fromRing (X.chart.map (MvPolynomial.X i)) * c ∈ hIdeal T.A ^ n) :
    c ∈ hIdeal T.A ^ n := by
  induction n generalizing c with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have h1 := T.x_regular_mod_h i c (Ideal.pow_le_self n.succ_ne_zero hc)
    rw [hIdeal, Ideal.mem_span_singleton'] at h1
    obtain ⟨c', rfl⟩ := h1
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hc
    obtain ⟨w, hw⟩ := hc
    have : T.fromRing (X.chart.map (MvPolynomial.X i)) * c' = w * algebraMap S T.A h ^ n := by
      refine T.regular.right_eq_zero_of_smul ?_ |> sub_eq_zero.1
      rw [smul_eq_mul, mul_sub, sub_eq_zero, pow_succ] at *
      linear_combination -hw
    have := ih c' (by
      rw [this, hIdeal, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    rw [pow_succ]
    exact Ideal.mul_mem_mul this (mem_hIdeal_h T.A)

/-- Elements lying in `xᵢ A + h^{m} A` for every `m` lie in `xᵢ A` (completeness). -/
private theorem mem_x_of_forall (i : Fin X.dim) (y : T.A)
    (hy : ∀ m, ∃ a, y - T.fromRing (X.chart.map (MvPolynomial.X i)) * a ∈ hIdeal T.A ^ (m + 1)) :
    ∃ a, y = T.fromRing (X.chart.map (MvPolynomial.X i)) * a := by
  have := T.complete
  choose a ha using hy
  let f : ℕ → T.A := fun n => match n with | 0 => 0 | n + 1 => a n
  have hf : ∀ n, y - T.fromRing (X.chart.map (MvPolynomial.X i)) * f n ∈ hIdeal T.A ^ n := by
    intro n
    cases n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n => exact ha n
  have hcau : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (hIdeal T.A ^ m • ⊤ : Submodule T.A T.A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply T.x_regular_mod_pow i
    have := Ideal.sub_mem _ (Ideal.pow_le_pow_right hmn (hf n)) (hf m)
    rw [mul_sub]
    convert this using 1
    ring
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' f hcau
  refine ⟨L, sub_eq_zero.1 (T.haus_eq (b := 0) fun m => ?_)⟩
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := hL (m + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have := Ideal.add_mem _ (hf (m + 1)) (Ideal.mul_mem_left _
    (T.fromRing (X.chart.map (MvPolynomial.X i))) h1)
  convert this using 1
  ring

/-- The lifted scaling is the identity modulo `xᵢ` up to any power of `h`. -/
private theorem scaling_mod_x {i : Fin X.dim} {α : T.A ≃ₐ[S] T.A} (hα : T.IsScaling i α)
    (b : T.A) (m : ℕ) : ∃ a, α b - b - T.fromRing (X.chart.map (MvPolynomial.X i)) * a ∈
      hIdeal T.A ^ (m + 1) := by
  set J := Ideal.span {T.fromRing (X.chart.map (MvPolynomial.X i))} ⊔ hIdeal T.A ^ (m + 1)
    with hJ
  have hxJ : T.fromRing (X.chart.map (MvPolynomial.X i)) ∈ J :=
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hhJ : hIdeal T.A ^ (m + 1) ≤ J := le_sup_right
  have hK : IsNilpotent ((hIdeal T.A).map (Ideal.Quotient.mk J)) := by
    refine ⟨m + 1, ?_⟩
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hhJ
  have hpow : (Ideal.Quotient.mk J) (algebraMap S T.A h) ^ (m + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hhJ (Ideal.pow_mem_pow (mem_hIdeal_h T.A) _)
  have key := level_ext T m _ hK (F := (Ideal.Quotient.mk J).comp (α : T.A →+* T.A))
    (G := Ideal.Quotient.mk J)
    (by simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes]; exact hpow) hpow
    (by
      apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes]
      · intro k
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, T.scaling_apply hα k]
        split_ifs with hk
        · subst hk
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hxJ, mul_zero]
        · rfl)
    (fun a => by
      rw [Ideal.Quotient.eq, RingHom.comp_apply, RingHom.coe_coe, ← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.1 (hα.1 a)))
  have hb := RingHom.congr_fun key b
  rw [RingHom.comp_apply, RingHom.coe_coe, Ideal.Quotient.eq] at hb
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hb
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨a, by rw [← hyz, mul_comm]; simpa using hz⟩

/-- Exact division by `h xᵢ`. -/
private theorem scaling_div {i : Fin X.dim} {α : T.A ≃ₐ[S] T.A} (hα : T.IsScaling i α)
    (b : T.A) : ∃ d, algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * d =
      α b - b := by
  obtain ⟨c, hc⟩ := T.mem_x_of_forall i _ (T.scaling_mod_x hα b)
  have hch : c ∈ hIdeal T.A := T.x_regular_mod_h i c (by
    rw [← hc]; exact Ideal.Quotient.eq.1 (hα.1 b))
  rw [hIdeal, Ideal.mem_span_singleton'] at hch
  obtain ⟨d, rfl⟩ := hch
  exact ⟨d, by rw [hc]; ring⟩

end ScalingHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. Unique scaling and exact division by hxᵢ on
compatible étale lifts. The divided difference respects every h-power quotient. -/
theorem exists_partial (i : Fin X.dim) :
    let x := T.fromRing (X.chart.map (MvPolynomial.X i))
    ∃! D : T.A →ₗ[S] T.A, ∃ α, T.IsScaling i α ∧
      ∀ b, algebraMap S T.A h * x * D b = α b - b := by
  intro x
  obtain ⟨α, hα⟩ := T.exists_scaling i
  choose D hD using T.scaling_div hα
  let D' : T.A →ₗ[S] T.A :=
    { toFun := D
      map_add' := fun b c => T.hx_cancel i (by rw [hD, mul_add, hD, hD, map_add]; ring)
      map_smul' := fun s b => T.hx_cancel i (by
        rw [hD, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes,
          mul_left_comm, hD]
        ring) }
  refine ⟨D', ⟨α, hα, hD⟩, ?_⟩
  rintro E ⟨β, hβ, hE⟩
  have hαβ : (β : T.A →ₐ[S] T.A) = α := T.alg_ext (fun k => by
      simp only [AlgEquiv.coe_toAlgHom, T.scaling_apply hα, T.scaling_apply hβ])
    (fun a => by simp only [AlgEquiv.coe_toAlgHom, hα.1, hβ.1])
  ext b
  refine T.hx_cancel i ?_
  rw [hE, show D' b = D b from rfl, hD]
  exact congrArg (· - b) (AlgHom.congr_fun hαβ b)

/-- Paper: Complete Proposition A.3.5.3, p. 498. The divided difference on the formal lift. -/
def partialOp (i : Fin X.dim) := (T.exists_partial i).exists.choose

section PartialHelpers

private theorem partialOp_spec (i : Fin X.dim) : ∃ α, T.IsScaling i α ∧ ∀ b,
    algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * T.partialOp i b =
      α b - b := (T.exists_partial i).exists.choose_spec

/-- Scalings in two directions commute (formal étale uniqueness). -/
private theorem scaling_comm {i j : Fin X.dim} {α β : T.A ≃ₐ[S] T.A} (hα : T.IsScaling i α)
    (hβ : T.IsScaling j β) (b : T.A) : α (β b) = β (α b) := by
  have key := T.alg_ext (φ := (α : T.A →ₐ[S] T.A).comp (β : T.A →ₐ[S] T.A))
    (ψ := (β : T.A →ₐ[S] T.A).comp (α : T.A →ₐ[S] T.A)) (fun k => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      by_cases hki : k = i
      · subst hki
        by_cases hkj : k = j
        · subst hkj
          simp only [T.scaling_apply hα, T.scaling_apply hβ, ↓reduceIte, map_mul,
            AlgEquiv.commutes]
        · simp only [T.scaling_apply hα, T.scaling_apply hβ, hkj, ↓reduceIte, map_mul,
            AlgEquiv.commutes]
      · by_cases hkj : k = j
        · subst hkj
          simp only [T.scaling_apply hα, T.scaling_apply hβ, hki, ↓reduceIte, map_mul,
            AlgEquiv.commutes]
        · simp only [T.scaling_apply hα, T.scaling_apply hβ, hki, hkj, ↓reduceIte])
    (fun a => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [hα.1, hβ.1, hβ.1, hα.1])
  exact AlgHom.congr_fun key b

/-- The double divided difference in two distinct directions. -/
private theorem double_diff {i j : Fin X.dim} (hij : i ≠ j) {α β : T.A ≃ₐ[S] T.A}
    (hα : T.IsScaling i α) (Di Dj : T.A → T.A)
    (hDi : ∀ b, algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * Di b = α b - b)
    (hDj : ∀ b, algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) * Dj b =
      β b - b) (b : T.A) :
    algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) *
      (algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) * Di (Dj b)) =
      α (β b) - α b - β b + b := by
  have hαxj : α (T.fromRing (X.chart.map (MvPolynomial.X j))) =
      T.fromRing (X.chart.map (MvPolynomial.X j)) := by
    simp only [T.scaling_apply hα, Ne.symm hij, ↓reduceIte]
  calc _ = algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) *
        (algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * Di (Dj b)) := by ring
    _ = α (algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) * Dj b) -
          algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) * Dj b := by
        rw [hDi, map_mul, map_mul, AlgEquiv.commutes, hαxj]; ring
    _ = _ := by rw [hDj, map_sub]; ring

end PartialHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. Different inherited directions commute. -/
theorem partial_commute (i j : Fin X.dim) : Function.Commute (T.partialOp i) (T.partialOp j) := by
  intro b
  by_cases hij : i = j
  · subst hij; rfl
  obtain ⟨α, hα, hDi⟩ := T.partialOp_spec i
  obtain ⟨β, hβ, hDj⟩ := T.partialOp_spec j
  refine T.hx_cancel j (T.hx_cancel i ?_)
  rw [T.double_diff hij hα _ _ hDi hDj b]
  rw [show ∀ y : T.A, algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) *
      (algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) * y) =
      algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X j)) *
      (algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * y) from fun y => by ring]
  rw [T.double_diff (Ne.symm hij) hβ _ _ hDj hDi b, T.scaling_comm hα hβ b]
  ring

/-- Paper: Complete Proposition A.3.5.3, p. 498. The inverse limit of the finite affine
Aomoto–Jackson complexes, in the basis of inherited exterior symbols. Its coefficients
are the complete ring whose reductions are the compatible étale lifts. -/
@[expose] def complex := jacksonComplex T.partialOp T.partial_commute

end FormalLift

/-- Paper: Complete Proposition A.3.5.3, p. 498. One sheaf complex computes sections on every
affine object by the inverse limit on its canonical lifts. These sections are derived
h-complete and their derived special fibre is the ordinary de Rham complex. -/
theorem formal_descent (X : AffineChart) :
    ∃ I : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ,
      I.IsKInjective ∧ ∀ (W : (fibre X).AffineEtale),
        let V := (Scheme.AffineEtale.Spec _).obj W
        ∀ T : FormalLift X V,
          Nonempty (sections I V ≅ overHat.obj T.complex) ∧
          Derived.Complete (T.complex.extend ComplexShape.embeddingUpNat) ∧
          Nonempty (((DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
            ADII.completedBaseAug).functor.obj (sections I V)) ≅
            DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex ℤ (T.A ⧸ hIdeal T.A)).extend
              ComplexShape.embeddingUpNat)) := by sorry


/-- Paper: Complete Proposition A.3.5.3, p. 498. The identity neighborhood of the special
fibre of the line lifts with nonconstant parameter and divided difference of t equal to one. -/
theorem formal_line_witness :
    let B := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S B,1,Graph.identityChart 1⟩
    let V := Scheme.Etale.mk (𝟙 (fibre X))
    ∃ (T : FormalLift X V) (i : Fin X.dim) (α : T.A ≃ₐ[S] T.A),
      T.IsScaling i α ∧ α ≠ AlgEquiv.refl ∧ T.partialOp i (T.fromRing (X.chart.map (MvPolynomial.X i))) = 1 ∧
      T.complex.d 0 1 ≠ 0 := by
  intro B X V
  have hP := FormalLift.h_prime_P 1
  have : IsNoetherianRing X.ring := (inferInstance : IsNoetherianRing B)
  obtain ⟨T, hred⟩ := FormalLift.completion_lift X
    (fun a b hab => mul_left_cancel₀ hP.ne_zero hab)
  have hR : Nontrivial (X.ring ⧸ hIdeal X.ring) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [hIdeal, Ne, Ideal.span_singleton_eq_top]
    exact hP.not_isUnit)
  have hA : (1 : T.A) ≠ 0 := fun h10 => by
    have : T.reduction 1 = T.reduction 0 := by
      rw [map_one, map_zero, ← map_one (Ideal.Quotient.mk (hIdeal T.A)), h10, map_zero]
    exact one_ne_zero (hred.1 this)
  let i : Fin X.dim := ⟨0, Nat.one_pos⟩
  obtain ⟨α, hα⟩ := T.exists_scaling i
  have hqx : algebraMap S T.A Polynomial.X * T.fromRing (X.chart.map (MvPolynomial.X i)) -
      T.fromRing (X.chart.map (MvPolynomial.X i)) =
      algebraMap S T.A h * T.fromRing (X.chart.map (MvPolynomial.X i)) * 1 := by
    rw [FormalLift.algebraMap_h_eq]; ring
  have hD : T.partialOp i (T.fromRing (X.chart.map (MvPolynomial.X i))) = 1 := by
    obtain ⟨β, hβ, hDβ⟩ := T.partialOp_spec i
    refine T.hx_cancel i ?_
    rw [hDβ, T.scaling_apply hβ i]
    simp only [↓reduceIte]
    exact hqx
  refine ⟨T, i, α, hα, fun hrefl => hA ?_, hD, fun hd => hA ?_⟩
  · have h1 := T.scaling_apply hα i
    rw [hrefl, AlgEquiv.coe_refl, id] at h1
    simp only [↓reduceIte] at h1
    refine (T.hx_cancel i ?_)
    rw [mul_zero, ← hqx, ← h1, sub_self]
  · have hdd : T.complex.d 0 1 = ModuleCat.ofHom (Masullo.ADII.jacksonDifferential T.partialOp 0) :=
      CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin X.dim) → T.A))
        (fun b => ModuleCat.ofHom (Masullo.ADII.jacksonDifferential T.partialOp b)) 0
    let I : Fin 1 ↪o Fin X.dim := OrderEmbedding.id (Fin 1)
    have key : Masullo.ADII.jacksonDifferential T.partialOp 0
        (fun _ => T.fromRing (X.chart.map (MvPolynomial.X i))) I = 0 :=
      congrArg (fun d : T.complex.X 0 ⟶ T.complex.X 1 =>
        d (fun _ => T.fromRing (X.chart.map (MvPolynomial.X i))) I) (hdd.symm.trans hd)
    simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply] at key
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul] at key
    rw [← hD]
    exact key

end Masullo.ADI.EtaleSite
