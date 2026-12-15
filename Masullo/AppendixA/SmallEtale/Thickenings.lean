module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Masullo.AppendixA.SmallEtale.Thickenings_Imports

/-! Complete, Appendix A.

ADI v1, §3.5. Nilpotent thickenings and inherited coordinates on the small étale site. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Definition A.3.5.1, p. 498. The base immersion at positive precision m+1. -/
@[expose] def base (m : ℕ) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((hIdeal S)^(m+1))))

/-- Paper: Complete Definition A.3.5.1, p. 498. X at precision m+1 is the scheme-theoretic
base change along the corresponding base immersion. Index zero gives the special fibre. -/
@[expose] def thickening {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) := pullback f (base m)

/-- Paper: Complete Lemma A.3.5.2, p. 498. The closed-fibre inclusion over X is given on scalars
by the quotient S/(h^{m+1}) → S/(h). -/
theorem exists_closed {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    let red := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))
    ∃! i : thickening f 0 ⟶ thickening f m,
      i ≫ pullback.fst f (base m) = pullback.fst f (base 0) ∧
      i ≫ pullback.snd f (base m) = pullback.snd f (base 0) ≫ Spec.map (CommRingCat.ofHom red) := by
  intro red
  have hb : Spec.map (CommRingCat.ofHom red) ≫ base m = base 0 := by
    rw [base, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have w : pullback.fst f (base 0) ≫ f =
      (pullback.snd f (base 0) ≫ Spec.map (CommRingCat.ofHom red)) ≫ base m := by
    rw [Category.assoc, hb, pullback.condition]
  refine ⟨pullback.lift _ _ w, ⟨pullback.lift_fst _ _ w, pullback.lift_snd _ _ w⟩, ?_⟩
  rintro j ⟨h1, h2⟩
  exact pullback.hom_ext (h1.trans (pullback.lift_fst _ _ w).symm)
    (h2.trans (pullback.lift_snd _ _ w).symm)

/-- Paper: Complete Lemma A.3.5.2, p. 498. The map of the closed fibre into each thickening. -/
def closed {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) := (exists_closed f m).exists.choose

section ClosedHelpers

/-- The closed-fibre map is the base change of `Spec (S/(h)) → Spec (S/(h^{m+1}))`. -/
private theorem closed_isPullback {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    IsPullback (pullback.snd f (base 0)) (closed f m)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m)))))
      (pullback.snd f (base m)) := by
  obtain ⟨hfst, hsnd⟩ := (exists_closed f m).exists.choose_spec
  have hb : Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m)))) ≫ base m = base 0 := by
    rw [base, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  refine IsPullback.of_bot ?_ hsnd.symm (IsPullback.of_hasPullback f (base m)).flip
  convert (IsPullback.of_hasPullback f (base 0)).flip using 1
  exact hfst

/-- The closed-fibre map is a closed immersion. -/
private theorem closed_isClosedImmersion {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    IsClosedImmersion (closed f m) := by
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))))
    (Ideal.Quotient.factor_surjective
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m)))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
    (closed_isPullback f m) this

/-- The closed-fibre map is surjective on points: its ideal is nilpotent. -/
private theorem closed_surjective {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (m : ℕ) :
    Function.Surjective (closed f m).base := by
  have hs : Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))))) := by
    refine ⟨Spec_map_base_surjective_of_ker_le_nilradical _
      (Ideal.Quotient.factor_surjective
        (Ideal.pow_le_pow_right (I := hIdeal S) (Nat.le_add_left 1 m))) fun x hx ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [CommRingCat.hom_ofHom, RingHom.mem_ker, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem, pow_one] at hx
    rw [mem_nilradical]
    refine ⟨m + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hx _
  exact (MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
    (closed_isPullback f m) hs).surj

end ClosedHelpers

/-- Paper: Complete Lemma A.3.5.2, p. 498. Base change induces an equivalence of the actual
categories of étale neighborhoods, giving lifts unique up to unique marked isomorphism. -/
theorem etale_equivalence {X : Scheme.{0}} (f : X ⟶ Spec (.of S)) (_hf : Smooth f) (m : ℕ) :
    ∃ e : (thickening f m).Etale ≌ (thickening f 0).Etale,
      ∃ p : ∀ W, (e.functor.obj W).left ⟶ W.left,
        (∀ W, IsPullback ((e.functor.obj W).hom) (p W) (closed f m) W.hom) ∧
        ∀ (V W) (u : V ⟶ W), (e.functor.map u).left ≫ p W = p V ≫ u.left := by
  have := closed_isClosedImmersion f m
  have : MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{0}) (closed f m) :=
    ⟨fun _ _ ↦ inferInstance⟩
  have : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{0})
      (closed f m) :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  have := Stacks.Etale.etalePullback_isEquivalence_of_surjective_isClosedImmersion (closed f m)
    (closed_surjective f m)
  let F : (thickening f m).Etale ⥤ (thickening f 0).Etale :=
    MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤ (closed f m)
  have : F.IsEquivalence := by assumption
  refine ⟨F.asEquivalence, fun W ↦ pullback.fst W.hom (closed f m), fun W ↦ ?_, fun V W u ↦ ?_⟩
  · exact (IsPullback.of_hasPullback W.hom (closed f m)).flip
  · exact pullback.lift_fst _ _ _

/-- Paper: Complete Proposition A.3.5.3, p. 498. The scheme on which the small site of an affine
chart is taken. -/
@[expose] def fibre (X : AffineChart) := Spec (CommRingCat.of (X.ring ⧸ hIdeal X.ring))

section FibreHelpers

/-- An `S`-algebra map carries the ideal `(h)` into `(h)`. -/
private theorem hIdeal_le_comap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) :
    hIdeal X.ring ≤ (hIdeal Y.ring).comap φ.toRingHom := by
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact Ideal.subset_span rfl

end FibreHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. The ring map of closed fibres induced by a
map of the original algebras is characterized on all residue classes. -/
theorem exists_fibreMap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) :
    ∃! f : (X.ring ⧸ hIdeal X.ring) →+* (Y.ring ⧸ hIdeal Y.ring), ∀ x,
      f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := by
  have hle := hIdeal_le_comap φ
  refine ⟨Ideal.quotientMap _ φ.toRingHom hle, fun x ↦ Ideal.quotientMap_mk (H := hle), ?_⟩
  intro g hg
  exact Ideal.Quotient.ringHom_ext
    (RingHom.ext fun x ↦ (hg x).trans (Ideal.quotientMap_mk (H := hle)).symm)

/-- Paper: Complete Definition A.3.5.4, p. 499. Map of special fibres for restriction. -/
def fibreMap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) : fibre Y ⟶ fibre X :=
  Spec.map (CommRingCat.ofHom ((exists_fibreMap φ).exists.choose))

/-- Paper: Complete Proposition A.3.5.3, p. 498. Derived sections on an étale object are evaluated
on a K-injective complex representing the sheaf complex. -/
@[expose] def sections {Z : Scheme.{0}} (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (W : Z.Etale) :=
  DerivedCategory.Q.obj ((((sheafSections _ _).obj (op W)).mapHomologicalComplex (.up ℤ)).obj I)

/-- Paper: Complete Definition A.3.5.4, p. 499. The morphism of affine charts is étale and
pulls back every one of the chosen parameters. -/
@[expose] def Inherited (X Y : AffineChart) (φ : X.ring →ₐ[S] Y.ring) : Prop :=
  φ.toRingHom.Etale ∧ ∃ v : X.dim = Y.dim, ∀ i,
    φ (X.chart.map (MvPolynomial.X i)) = Y.chart.map (MvPolynomial.X (Fin.cast v i))

section EtaleQuotientHelpers
open scoped TensorProduct
open Algebra.TensorProduct

/-- Reduction of an étale ring map modulo an ideal and its extension is étale
(base change along `A → A ⧸ I`). -/
private theorem etale_quotientMap_aux {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Etale) (I : Ideal A) (J : Ideal B) (hJ : I.map f = J) (hle : I ≤ J.comap f) :
    (Ideal.quotientMap J f hle).Etale := by
  algebraize [f]
  have hJ' : I.map (algebraMap A B) = J := hJ
  let e1 := (quotIdealMapEquivQuotTensor B I).symm
  let e2 := Ideal.quotEquivOfEq hJ'
  have hb : (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  have key : Ideal.quotientMap J f hle =
      (e1.toRingEquiv.trans e2).toRingHom.comp (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] B)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, Ideal.quotientMap_mk]
    rfl
  rw [key]
  exact RingHom.Etale.respectsIso.1 _ _ hb

end EtaleQuotientHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. Every affine étale arrow with the inherited
parameters defines an étale object on the special fibre. -/
theorem etale_fibreMap {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (hφ : Inherited X Y φ) :
    Etale (fibreMap φ) := by
  have hle := hIdeal_le_comap φ
  have hJ : (hIdeal X.ring).map φ.toRingHom = hIdeal Y.ring := by
    rw [hIdeal, hIdeal, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]
  have hc : (exists_fibreMap φ).exists.choose = Ideal.quotientMap _ φ.toRingHom hle :=
    (exists_fibreMap φ).unique (exists_fibreMap φ).exists.choose_spec
      fun x ↦ Ideal.quotientMap_mk (H := hle)
  have he : Etale (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ.toRingHom hle))) :=
    HasRingHomProperty.Spec_iff.mpr (etale_quotientMap_aux _ hφ.1 _ _ hJ hle)
  rw [fibreMap, hc]
  exact he

/-- Paper: Complete Proposition A.3.5.3, p. 498. A K-injective representative of the complex
on the small site has the framed affine complex as derived sections on every affine
étale neighborhood lifted over S with the inherited parameters. -/
theorem inherited_descent (X : AffineChart) :
    ∃ I : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ,
      I.IsKInjective ∧ ∀ (Y : AffineChart) (φ : X.ring →ₐ[S] Y.ring) (hφ : Inherited X Y φ),
        letI := etale_fibreMap φ hφ
        Nonempty (sections I (Scheme.Etale.mk (fibreMap φ)) ≅ Y.object) := by sorry

section AffineLineHelpers

/-- The powers of the base ideal `(h)` of `S = ℤ[q]` strictly decrease from 1 to 2. -/
private theorem hIdeal_sq_lt : (hIdeal S)^2 < (hIdeal S)^1 := by
  have hh : (Masullo.ADII.h : S) = Polynomial.X - Polynomial.C 1 := by
    rw [Masullo.ADII.h, map_one]
  have hI : hIdeal S = Ideal.span {Masullo.ADII.h} := by
    rw [hIdeal, Algebra.algebraMap_self, RingHom.id_apply]
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (by norm_num)) fun heq ↦ ?_
  have hmem : Masullo.ADII.h ∈ (hIdeal S)^2 := by
    rw [heq, pow_one, hI]
    exact Ideal.mem_span_singleton_self _
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hne : (Masullo.ADII.h : S) ≠ 0 := hh ▸ Polynomial.X_sub_C_ne_zero 1
  have h1 : Masullo.ADII.h * 1 = Masullo.ADII.h * (Masullo.ADII.h * c) := by
    rw [mul_one, ← mul_assoc, ← pow_two]
    exact hc
  have hu : IsUnit (Masullo.ADII.h : S) :=
    IsUnit.of_mul_eq_one c (mul_left_cancel₀ hne h1).symm
  exact Polynomial.not_isUnit_X_sub_C (1 : ℤ) (hh ▸ hu)

end AffineLineHelpers

/-- Paper: Complete Proposition A.3.5.3, p. 498. The polynomial line with the identity étale
arrow gives nonzero derived sections. The first two base thickenings are distinct. -/
theorem affine_line_witness :
    let B := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S B,1,Graph.identityChart 1⟩
    let φ := AlgHom.id S B
    ∃ (hφ : Inherited X X φ) (I : CochainComplex (Sheaf (fibre X).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ),
      letI := etale_fibreMap (X := X) (Y := X) φ hφ
      I.IsKInjective ∧ Nonempty (sections I (Scheme.Etale.mk (fibreMap (X := X) (Y := X) φ)) ≅ X.object) ∧
        ¬ IsZero X.object ∧ (hIdeal S)^2 < (hIdeal S)^1 := by
  intro B X φ
  have hφ : Inherited X X φ :=
    ⟨RingHom.Etale.of_bijective (f := φ.toRingHom) ⟨fun _ _ hxy ↦ hxy, fun y ↦ ⟨y, rfl⟩⟩,
      rfl, fun _ ↦ rfl⟩
  obtain ⟨I, hI, hs⟩ := inherited_descent X
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnz⟩ := FramedPresentation.permutation_witness
  exact ⟨hφ, I, hI, hs X φ hφ, hnz, hIdeal_sq_lt⟩

/-- Paper: Complete Definition A.3.5.4, p. 499. The inherited restriction acts coefficientwise by
the completed algebra map, retaining the ordered tuple of exterior indices. -/
theorem inherited_restriction {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (v : X.dim = Y.dim)
    (_he : φ.toRingHom.Etale) (_hc : ∀ i,
      φ (X.chart.map (MvPolynomial.X i)) = Y.chart.map (MvPolynomial.X (Fin.cast v i))) :
    ∃ (ρ : X.chart.complex ⟶ Y.chart.complex)
      (α : AdicCompletion (hIdeal X.ring) X.ring →ₐ[S] AdicCompletion (hIdeal Y.ring) Y.ring),
      (∀ x, α (algebraMap X.ring _ x) = algebraMap Y.ring _ (φ x)) ∧
      (∀ r x (I : Fin r ↪o Fin X.dim),
        ρ.f r x (I.trans (Fin.castOrderIso v).toOrderEmbedding) = α (x I)) ∧
      overHat.map ρ = AffineChart.map (X := X) (Y := Y) φ := by sorry

end Masullo.ADI.EtaleSite
