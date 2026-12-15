module

public import Masullo.PartI.Chapter3.QDeRham.LabelledThickenings
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageHomotopy_Stage

import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageReduction

/-!
# First-level coefficients and their divided powers

ADII v1, Theorem 8.2.1, p. 18. Keep the two quotient indices separate.
Compare specialization of the completed chart with reduction of the algebraic
chart at the *specified* positive factorial precision. In particular the PD
maps below are induced by the actual substitutions in Definition 8.1.2.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Opposite Crystalline Masullo.ADII.Affine Masullo.ADII.Affine.ClassicalCech
open scoped Pointwise
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

section Quotients

variable (D : DividedPowerRing.{0}) (n : ℕ)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The ordinary factorial quotient,
with the image of the original ideal and its descended divided powers. -/
@[expose] def quotient : DividedPowerRing.{0} :=
  .of (D ⧸ (pdSystem D.dividedPowers).level n) _ (pdProjection_dividedPowers D n).choose

/-- The quotient projection as a morphism of PD rings. -/
@[expose] def residue : D ⟶ quotient D n :=
  DividedPowers.DPMorphism.mk' (pdProjection_dividedPowers D n).choose_spec.1

/-- The factorial bound already holds on the quotient itself. -/
theorem quotient_bound : (pdSystem (quotient D n).dividedPowers).level n = ⊥ :=
  (pdProjection_dividedPowers D n).choose_spec.2.2

/-- The residue map is onto, including for the zero ring. -/
theorem residue_surjective : Function.Surjective (residue D n) :=
  Ideal.Quotient.mk_surjective

end Quotients

section Mixed

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
local notation "B" => U.toAmbient.Bf U.J
local notation "Y" => (OrderRing.localD U.toPresentation poly)
local notation "F" => (pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers)

private theorem rho_mixed (n : ℕ) :
    (Y).mixedIdeal (1, n) ≤ ((F).level n).comap (Y).rho := by
  refine sup_le ?_ ?_
  case refine_2 =>
    intro x hx
    exact (Set.ext_iff.mp ((Y).rho_image_H n) ((Y).rho x)).mp ⟨x, hx, rfl⟩
  intro x hx
  have hz : reduction (completed B) 1 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  obtain ⟨a, ha⟩ := U.localRho_factors poly
  change U.localRho poly x ∈ (F).level n
  rw [ha, RingHom.comp_apply, hz, map_zero]
  exact Ideal.zero_mem _

private theorem mixed_specialize (z : coefficient U) (n : ℕ) (b : B)
    (hb : ((CompletionPair.localPolynomial U.toPresentation poly).mixedEquiv z).val (1, n) =
      Ideal.Quotient.mk _ b) :
    (specialize U z).val n = residue U.specialEnvelope.object n
      ((OrderRing.localB U.toPresentation poly).rho b) := by
  let c := CompletionPair.localPolynomial U.toPresentation poly
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val n)
  have he := (c.exists_mixedEquiv.choose_spec z (1, n) b).mp hb
  change Ideal.Quotient.factor (show (Y).H n ≤ (Y).mixedIdeal (1, n) from le_sup_right)
    (z.val n) = _ at he
  erw [← ha, Ideal.Quotient.factor_mk] at he
  have hd : (Y).rho (a - toCompletion B b) ∈ (F).level n :=
    rho_mixed U n (Ideal.Quotient.eq.mp he)
  rw [map_sub] at hd
  let L := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (L.of.comp (algebraMap (MvPolynomial (Fin e) S) U.C)).toAlgebra
  rw [specialize_eq_specialFiberEquiv]
  exact ((Y).exists_specialFiberEquiv.choose_spec z n a ha.symm).trans (Ideal.Quotient.eq.mpr hd)

private theorem specialize_onto : Function.Surjective (specialize U) := by
  let L := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (L.of.comp (algebraMap (MvPolynomial (Fin e) S) U.C)).toAlgebra
  intro x
  obtain ⟨y, hy⟩ := (Y).specialFiberEquiv.surjective x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨z, (specialize_eq_specialFiberEquiv U z).trans hy⟩

end Mixed

section Charts

variable (t : Stage)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The ordinary finite PD thickening of
the repeated presentation, at the very same simplex and factorial index. -/
@[expose] def chart : DividedPowerRing.{0} :=
  quotient (stageRing t.A t.V t.a.len) t.n

/-- The specified identification of the mixed quotient at parameter level one. -/
def identify (hm : t.m = 1) : t.ring ≃+* chart t := (t.first_ring hm).choose

/-- Paper: Complete Eq. (I.1.4.2.3), p. 39 and Theorem 8.2.1, p. 18. First evaluating
a compatible family at the finite chart and then identifying the special
fibre agrees with first specializing the family and then taking coordinate n. -/
theorem identify_projection (hm : t.m = 1) (z : (finiteCech (stage t.A t.V)).obj t.a) :
    identify t hm (t.projection z) = (specialize t.presentation z).val t.n.val := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (t.projection z)
  have hx : ((CompletionPair.localPolynomial t.presentation.toPresentation poly).mixedEquiv z).val
      (t.m.val, t.n.val) = Ideal.Quotient.mk _ b := hb.symm
  rw [← hb]
  exact ((t.first_ring hm).choose_spec b).trans
    (mixed_specialize t.presentation z t.n.val b (by rw [hm] at hx; exact hx)).symm

/-- A labelled endpoint becomes exactly the corresponding ordinary PD variable. -/
theorem identify_variable (hm : t.m = 1) (j : Fin (t.a.len+1)) (v : t.V.val) :
    identify t hm (t.variableAt j v) =
      residue (stageRing t.A t.V t.a.len) t.n (stageVariable t.A t.V j (t.V.val.equivFin v)) := by
  erw [Stage.variableAt_def, identify_projection, specialize_polynomial]
  rfl

end Charts

section Maps

variable {t u : Stage}

private theorem specialized_substitution (f : t.Substitution u) :
    ∃ g : stageRing t.A t.V t.a.len ⟶ stageRing u.A u.V u.a.len,
      ∀ z : (finiteCech (stage t.A t.V)).obj t.a,
      completeMap g (specialize t.presentation z) =
        specialize u.presentation ((finiteCech (stage u.A u.V)).map f.θ
          (((stageMap f.base t.V u.V f.labels).app t.a) z)) := by
  obtain ⟨a, -, ha⟩ := substitution_spec (stage t.A t.V) (stage u.A u.V) _
    (labelMap f.base t.V u.V f.labels) (labelMap_eval f.base t.V u.V f.labels) t.a
  obtain ⟨g, -, hg⟩ := specialize_natural t.presentation ((stage u.A u.V).blocks t.a.len) a
  let r := stageReindex u.A u.V f.θ.toOrderHom
  refine ⟨g ≫ r, fun z => ?_⟩
  have hz : (stageMap f.base t.V u.V f.labels).app t.a z =
      t.presentation.localCompletedMap ((stage u.A u.V).blocks t.a.len).toPresentation
        poly poly a z := RingHom.congr_fun ha z
  erw [completeMap_comp g r, ConcreteCategory.comp_apply, hg z, ← hz]
  exact stageReindex_specialize u.A u.V f.θ.toOrderHom _

/-- Conjugate the specified substitution by the finite ring identifications. -/
@[expose] def chartMap (f : t.Substitution u) (ht : t.m = 1) (hu : u.m = 1) :
    chart t →+* chart u :=
  (identify u hu).toRingHom.comp
    (f.map.hom.toRingHom.comp (identify t ht).symm.toRingHom)

/-- Naturality on all sections of the mixed quotient. -/
theorem chartMap_apply (f : t.Substitution u) (ht : t.m = 1) (hu : u.m = 1) (x : t.ring) :
    chartMap f ht hu (identify t ht x) = identify u hu (f.map x) := by
  change identify u hu (f.map ((identify t ht).symm (identify t ht x))) = _
  rw [RingEquiv.symm_apply_apply]

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. A labelled substitution, including
a decrease of factorial precision, acts by a divided power morphism.
This checks the map on every residue, even in the presence of torsion. -/
theorem chartMap_pd (f : t.Substitution u) (ht : t.m = 1) (hu : u.m = 1) :
    (chart t).dividedPowers.IsDPMorphism (chart u).dividedPowers (chartMap f ht hu) := by
  let D := stageRing t.A t.V t.a.len
  let E := stageRing u.A u.V u.a.len
  obtain ⟨g, hg⟩ := specialized_substitution f
  have he : (chartMap f ht hu).comp (residue D t.n).toRingHom =
      (residue E u.n).toRingHom.comp g.toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨z, hz⟩ := specialize_onto t.presentation (toPDCompletion D x)
    have hx : identify t ht (t.projection z) = residue D t.n x :=
      (identify_projection t ht z).trans
        (congrArg (fun y : complete D => y.val t.n.val) hz)
    change chartMap f ht hu (residue D t.n x) = residue E u.n (g x)
    erw [← hx, chartMap_apply, f.map_projection z, identify_projection, ← hg z, hz]
    exact completeMap_val g _ _ x rfl
  apply DividedPowers.IsDPMorphism.of_comp _ _ _ (residue D t.n).toRingHom _
    rfl (residue D t.n).isDPMorphism
  erw [he]
  exact (residue E u.n).isDPMorphism.comp _ g.isDPMorphism

/-- The image of an endpoint is indexed by the image label and simplex operator. -/
theorem chartMap_variable (f : t.Substitution u) (ht : t.m = 1) (hu : u.m = 1)
    (j : Fin (t.a.len+1)) (v : t.V.val) :
    chartMap f ht hu (identify t ht (t.variableAt j v)) =
      identify u hu (u.variableAt (f.θ.toOrderHom j) ⟨f.base.hom.hom v.val, f.labels _ v.property⟩) := by
  rw [chartMap_apply, Stage.Substitution.map_variable]

end Maps

section Marking

variable (t : Stage)

/-- The augmentation of the ordinary chart is the given residue point. -/
@[expose] def marking (hm : t.m = 1) : chart t →+* t.A.obj :=
  t.augmentation.comp (identify t hm).symm.toRingHom

theorem marking_apply (hm : t.m = 1) (x : t.ring) :
    marking t hm (identify t hm x) = t.augmentation x := by
  change t.augmentation ((identify t hm).symm (identify t hm x)) = _
  rw [RingEquiv.symm_apply_apply]

/-- Paper: ADII 8.1.1, p. 17. The descended PD ideal is exactly the
kernel of the marked augmentation, at every positive factorial index. -/
theorem marking_ker (hm : t.m = 1) : RingHom.ker (marking t hm) = (chart t).ideal := by
  let D := stageRing t.A t.V t.a.len
  let q := (residue D t.n).toRingHom
  have hq : Function.Surjective q := residue_surjective D t.n
  have hk : RingHom.ker q ≤ D.ideal := by
    rw [← factorialLevel_one D]
    intro x hx
    exact (pdSystem D.dividedPowers).anti t.n.pos (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hcomap : (D.ideal.map q).comap q = D.ideal := by
    rw [Ideal.comap_map_of_surjective _ hq]
    exact sup_eq_left.mpr hk
  ext x
  obtain ⟨y, rfl⟩ := (identify t hm).surjective x
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  erw [RingHom.mem_ker, marking_apply, Stage.augmentation_mk, EmbeddingLike.map_eq_zero_iff]
  have he : identify t hm (Ideal.Quotient.mk _ c) = q (t.orderRing.rho c) :=
    (t.first_ring hm).choose_spec c
  rw [he]
  change _ ↔ t.orderRing.rho c ∈ (D.ideal.map q).comap q
  rw [hcomap]
  have hd : D.ideal = RingHom.ker t.presentation.specialAug := t.presentation.ker_specialAug.symm
  erw [hd, RingHom.mem_ker]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (t.presentation.specialAug (t.orderRing.rho c))
  rw [← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem, level, pow_one]

/-- All changes of labels respect the closed points, including restriction
to smaller affine opens. -/
theorem marking_natural {u : Stage} (f : t.Substitution u) (ht : t.m = 1) (hu : u.m = 1)
    (x : chart t) :
    marking u hu (chartMap f ht hu x) = f.base.hom.hom (marking t ht x) := by
  obtain ⟨y, rfl⟩ := (identify t ht).surjective x
  erw [chartMap_apply, marking_apply, marking_apply, f.map_augmentation]

end Marking

end Masullo.ADII.Site.FirstComparison
