module

public import Masullo.ArithmeticDeformations.II.Sec7f_Classical
public import Masullo.ArithmeticDeformations.II.Sec7b_PDCompletion
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.ArithmeticDeformations.II.Sec7f_ColumnRetraction_Imports

/-!
# A polynomial presentation of the distinguished factor

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
For the column calculation, replace just the last factor by a presentation
`π : P →+* A`. The quotient on ordinary PD envelopes induces an isomorphism on
residues. Smooth lifting then supplies the last copy with a prescribed image in
the completed smooth envelope. The other copies are included without lifting.

This is an alternative to choosing local étale coordinates in the column
argument. Only the ring maps are constructed here. The section is chosen for a
fixed algebra and degree. No functorial choice of smooth lifts is required.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline DividedPowers
open scoped TensorProduct PiTensorProduct

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Power(" A "," n ")" => ⨂[ℤ] (_ : Fin ((n : ℕ) + 1)), A

section Quotient

variable {R S : Type} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
  (D : DividedPowerEnvelope (botDPRing R) (RingHom.id R) I
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))
  (E : DividedPowerEnvelope (botDPRing S) (RingHom.id S) J
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))

/-- A PD map induced by a quotient hits the coefficients and all their
divided powers on the presenting ideal, which generate the target ring. -/
private theorem surjective_of_presentation (φ : R →+* S) (hφ : Function.Surjective φ)
    (h : I = J.comap φ) (p : D.object ⟶ E.object)
    (hp : p.toRingHom.comp D.algebraMap.toRingHom = E.algebraMap.toRingHom.comp φ) :
    Function.Surjective p.toRingHom := by
  have hspan : J = (⊥ : Ideal S) ⊔ Ideal.span (Set.range (fun x : J => x.val)) := by
    have hr : Set.range (fun x : J => x.val) = (J : Set S) := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [hr, Ideal.span_eq]
    exact (bot_sup_eq _).symm
  intro z
  apply RingHom.mem_range.mp
  refine PrimePowerEnvelope.envelope_generated (botDPRing S) E (fun x : J => x.val)
    hspan p.toRingHom.range ?_ ?_ z
  · intro y
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨D.algebraMap.toRingHom x, RingHom.congr_fun hp x⟩
  · rintro ⟨y, hy⟩ n
    obtain ⟨x, rfl⟩ := hφ y
    have hx : x ∈ I := h.symm ▸ Ideal.mem_comap.mpr hy
    have hx' := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
    refine ⟨D.object.dividedPowers.dpow n (D.algebraMap.toRingHom x), ?_⟩
    exact (p.isDPMorphism.map_dpow hx').trans
      (congrArg (E.object.dividedPowers.dpow n) (RingHom.congr_fun hp x))

/-- Every element of an ordinary envelope is congruent to a coefficient
modulo the PD ideal. Membership of a coefficient is detected before adjoining
divided powers. -/
private theorem residue_coefficients :
    (∀ z : D.object, ∃ x : R, z - D.algebraMap.toRingHom x ∈ D.object.ideal) ∧
    ∀ x : R, D.algebraMap.toRingHom x ∈ D.object.ideal ↔ x ∈ I := by
  obtain ⟨_, q, hq, _, _, hk, _⟩ := dividedPowerEnvelope_factorization _ _ _ _ D
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q z)
    refine ⟨x, hk.le ?_⟩
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hx.symm.trans (RingHom.congr_fun hq x).symm
  · intro x
    have hm (z : D.object) : z ∈ D.object.ideal ↔ q z = 0 := by
      rw [← hk, RingHom.mem_ker]
    rw [hm, ← RingHom.comp_apply, hq, Ideal.Quotient.eq_zero_iff_mem]

/-- Pulling back the presenting ideal also pulls back the entire PD ideal. -/
private theorem comap_of_presentation (φ : R →+* S)
    (h : I = J.comap φ) (p : D.object ⟶ E.object)
    (hp : p.toRingHom.comp D.algebraMap.toRingHom = E.algebraMap.toRingHom.comp φ) :
    E.object.ideal.comap p.toRingHom = D.object.ideal := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp p.ideal_comp)
  intro z hz
  obtain ⟨x, hx⟩ := (residue_coefficients D).1 z
  have hsub := p.ideal_comp (Ideal.mem_map_of_mem p.toRingHom hx)
  rw [map_sub, ← RingHom.comp_apply, hp, RingHom.comp_apply] at hsub
  have hm := E.object.ideal.sub_mem (Ideal.mem_comap.mp hz) hsub
  rw [sub_sub_cancel] at hm
  have hx' : x ∈ I := h.symm ▸ Ideal.mem_comap.mpr ((residue_coefficients E).2 _ |>.mp hm)
  exact (D.object.ideal.sub_mem_iff_left ((residue_coefficients D).2 x |>.mpr hx')).mp hx

end Quotient

section Completion

variable {D E : DividedPowerRing.{0}}

/-- The pullback of the PD ideal can still be tested at order one after completion. -/
private theorem completion_reflects_ideal (p : D ⟶ E)
    (h : E.ideal.comap p.toRingHom = D.ideal) (x : pdCompletion D)
    (hx : liftPD (p ≫ toPDCompletion E) x ∈ (pdCompletion E).ideal) :
    x ∈ (pdCompletion D).ideal := by
  rw [mem_pdCompletion_ideal_iff] at hx ⊢
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  have he : (liftPD (p ≫ toPDCompletion E) x).val 1 =
      Ideal.Quotient.mk ((pdSystem E.dividedPowers).level 1) (p.toRingHom a) :=
    liftPD_val (p ≫ toPDCompletion E) x 1 a ha
  rw [← ha, Ideal.Quotient.eq_zero_iff_mem, factorialLevel_one, ← h, Ideal.mem_comap]
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp (he.symm.trans hx)
  rwa [factorialLevel_one] at hm

end Completion

section Scalars

/-- Use the given integer algebra structures, including the tensor product instance. -/
private def overInt {T U : Type} [CommRing T] [CommRing U] [Algebra ℤ T] [Algebra ℤ U]
    (f : T →+* U) : T →ₐ[ℤ] U :=
  { f with commutes' := RingHom.congr_fun (RingHom.ext_int
      (f.comp (algebraMap ℤ T)) (algebraMap ℤ U)) }

end Scalars

section Factors

variable (A : SmoothZ) {n : ℕ}

/-- Inclusion in the tensor power, before forming the PD envelope. -/
@[expose] def tensorFactor (i : Fin (n+1)) : A.obj →+* Power(A.obj,n) :=
  (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin (n+1) => A.obj) i).toRingHom

/-- The original copy of `A` given by a single tensor factor in the ordinary envelope.
This spells out `ClassicalCech.vertex` using the public tensor product inclusion,
so the equation with the algebra map is available to other modules. -/
@[expose] def tensorVertex (i : Fin (n+1)) : A.obj →+* (envelope A n).object :=
  (envelope A n).algebraMap.toRingHom.comp (tensorFactor A i)

variable {A} {T : Type} [CommRing T]

private theorem power_ext (f g : Power(A.obj,n) →+* T)
    (he : ∀ i x, f (tensorFactor A i x) = g (tensorFactor A i x)) : f = g := by
  have h : overInt f = overInt g := by
    apply PiTensorProduct.algHom_ext
    exact fun i => AlgHom.ext (he i)
  exact congrArg AlgHom.toRingHom h

private theorem power_lift (f : Fin (n+1) → A.obj →+* T) :
    ∃ u : Power(A.obj,n) →+* T, ∀ i x, u (tensorFactor A i x) = f i x := by
  let m := (MultilinearMap.mkPiAlgebra ℤ (Fin (n+1)) T).compLinearMap
    (fun i => (f i).toIntAlgHom.toLinearMap)
  have hm (x : Fin (n+1) → A.obj) : m x = ∏ i, f i (x i) := rfl
  let u := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨u.toRingHom, fun i x => ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod ℤ (MonoidHom.mulSingle _ i x)) = f i x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem power_surjective (f : T →+* Power(A.obj,n))
    (hf : ∀ i x, tensorFactor A i x ∈ f.range) : Function.Surjective f := by
  obtain ⟨u, hu⟩ := power_lift (A := A) (fun i => (tensorFactor A i).codRestrict f.range (hf i))
  have h : f.range.subtype.comp u = RingHom.id _ := by
    apply power_ext (A := A)
    intro i x
    exact congrArg f.range.subtype (hu i x)
  intro x
  have hx : (u x).val = x := RingHom.congr_fun h x
  exact RingHom.mem_range.mp (hx ▸ (u x).property)

end Factors

local notation "Mixed(" A "," n "," P ")" => Power(A,n) ⊗[ℤ] P

section Presentation

variable (A : SmoothZ) (n : ℕ) {P : Type} [CommRing P] (π : P →+* A.obj)

/-- Finite polynomial presentations are available for every smooth algebra. -/
theorem exists_polynomialPresentation :
    ∃ e : ℕ, ∃ π : MvPolynomial (Fin e) ℤ →+* A.obj, Function.Surjective π := by
  have : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨e, π, hπ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ)
    (S := A.obj)).mp inferInstance
  exact ⟨e, π.toRingHom, hπ⟩

/-- The tensor product of the old copies inside the enlarged tensor power. -/
def oldFactors : Power(A.obj,n) →+* Power(A.obj,n+1) :=
  (power_lift (A := A) (fun i : Fin (n+1) => tensorFactor A i.castSucc)).choose

/-- The extra slot comes last, so old indices are embedded by `Fin.castSucc`. -/
theorem oldFactors_apply (i : Fin (n+1)) (x : A.obj) :
    oldFactors A n (tensorFactor A i x) = tensorFactor A i.castSucc x :=
  (power_lift (A := A) (fun j : Fin (n+1) => tensorFactor A j.castSucc)).choose_spec i x

/-- Apply the presentation only in the last tensor factor. -/
def presentationMap : Mixed(A.obj,n,P) →+* Power(A.obj,n+1) :=
  (Algebra.TensorProduct.productMap (overInt (oldFactors A n))
    (overInt ((tensorFactor A (Fin.last (n+1))).comp π))).toRingHom

/-- All old coefficients are left unchanged by the presentation. -/
theorem presentationMap_left (x : Power(A.obj,n)) :
    presentationMap A n π (x ⊗ₜ[ℤ] 1) = oldFactors A n x :=
  Algebra.TensorProduct.productMap_left_apply (overInt (oldFactors A n))
    (overInt ((tensorFactor A (Fin.last (n+1))).comp π)) x

/-- The distinguished polynomial coefficient evaluates at the last vertex. -/
theorem presentationMap_right (y : P) :
    presentationMap A n π (1 ⊗ₜ[ℤ] y) = tensorFactor A (Fin.last (n+1)) (π y) :=
  Algebra.TensorProduct.productMap_right_apply (overInt (oldFactors A n))
    (overInt ((tensorFactor A (Fin.last (n+1))).comp π)) y

/-- The quotient on tensor powers hits every factor, including the last one. -/
theorem presentationMap_surjective (hπ : Function.Surjective π) :
    Function.Surjective (presentationMap A n π) := by
  apply power_surjective (A := A)
  intro i x
  cases i using Fin.lastCases with
  | last =>
    obtain ⟨y, rfl⟩ := hπ x
    exact ⟨1 ⊗ₜ[ℤ] y, presentationMap_right A n π y⟩
  | cast i =>
    exact ⟨tensorFactor A i x ⊗ₜ[ℤ] 1,
      (presentationMap_left A n π _).trans (oldFactors_apply A n i x)⟩

/-- Multiply the old copies and the evaluation of the distinguished factor. -/
@[expose] def mixedDiagonal : Mixed(A.obj,n,P) →+* A.obj :=
  (diagonal A (n+1)).comp (presentationMap A n π)

/-- The ordinary PD envelope of the diagonal with the last copy presented by `P`. -/
@[expose] def mixedEnvelope :=
  ordinaryEnvelope (botDPRing (Mixed(A.obj,n,P))) (RingHom.id _)
    (RingHom.ker (mixedDiagonal A n π)) ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- The inclusion of an old vertex in the mixed envelope. -/
@[expose] def oldVertex (i : Fin (n+1)) : A.obj →+* (mixedEnvelope A n π).object :=
  (mixedEnvelope A n π).algebraMap.toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom.comp (tensorFactor A i))

/-- The distinguished polynomial vertex in the mixed envelope. -/
@[expose] def presentationVertex : P →+* (mixedEnvelope A n π).object :=
  (mixedEnvelope A n π).algebraMap.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

end Presentation

section Projection

variable (A : SmoothZ) (n : ℕ) {P : Type} [CommRing P] (π : P →+* A.obj)

private theorem exists_projection :
    ∃ p : (mixedEnvelope A n π).object ⟶ (envelope A (n+1)).object,
      p.toRingHom.comp (mixedEnvelope A n π).algebraMap.toRingHom =
        (envelope A (n+1)).algebraMap.toRingHom.comp (presentationMap A n π) := by
  apply exists_lift
  refine Ideal.map_le_iff_le_comap.mpr ?_
  intro x hx
  apply (envelope A (n+1)).algebraMap.ideal_comp
  exact Ideal.mem_map_of_mem _ (show presentationMap A n π x ∈
    RingHom.ker (diagonal A (n+1)) from hx)

/-- The PD morphism induced by the quotient of the distinguished factor. -/
def projection : (mixedEnvelope A n π).object ⟶ (envelope A (n+1)).object :=
  (exists_projection A n π).choose

/-- The projection on the presenting tensor product is the given quotient. -/
theorem projection_comp :
    (projection A n π).toRingHom.comp (mixedEnvelope A n π).algebraMap.toRingHom =
      (envelope A (n+1)).algebraMap.toRingHom.comp (presentationMap A n π) :=
  (exists_projection A n π).choose_spec

/-- The projection preserves every old vertex. -/
theorem projection_oldVertex (i : Fin (n+1)) (x : A.obj) :
    projection A n π (oldVertex A n π i x) = tensorVertex A i.castSucc x := by
  refine (RingHom.congr_fun (projection_comp A n π) (tensorFactor A i x ⊗ₜ[ℤ] 1)).trans ?_
  exact congrArg (envelope A (n+1)).algebraMap.toRingHom
    ((presentationMap_left A n π _).trans (oldFactors_apply A n i x))

/-- The projection on the polynomial vertex is the last vertex after evaluation. -/
theorem projection_presentationVertex (x : P) :
    projection A n π (presentationVertex A n π x) =
      tensorVertex A (Fin.last (n+1)) (π x) := by
  refine (RingHom.congr_fun (projection_comp A n π) (1 ⊗ₜ[ℤ] x)).trans ?_
  exact congrArg (envelope A (n+1)).algebraMap.toRingHom (presentationMap_right A n π x)

/-- Surjectivity on ordinary envelopes, before taking any limits. -/
theorem projection_surjective (hπ : Function.Surjective π) :
    Function.Surjective (projection A n π).toRingHom :=
  surjective_of_presentation (mixedEnvelope A n π) (envelope A (n+1)) (presentationMap A n π)
    (presentationMap_surjective A n π hπ) (RingHom.comap_ker _ _).symm _ (projection_comp A n π)

/-- The entire inverse image of the smooth PD ideal is the mixed PD ideal. -/
theorem comap_projection_ideal :
    (envelope A (n+1)).object.ideal.comap (projection A n π).toRingHom =
      (mixedEnvelope A n π).object.ideal :=
  comap_of_presentation (mixedEnvelope A n π) (envelope A (n+1)) (presentationMap A n π)
    (RingHom.comap_ker _ _).symm _ (projection_comp A n π)

/-- In particular, the kernel consists of elements of the PD ideal. -/
theorem ker_projection_le :
    RingHom.ker (projection A n π).toRingHom ≤ (mixedEnvelope A n π).object.ideal := by
  intro x hx
  apply (comap_projection_ideal A n π).le
  rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
  exact Ideal.zero_mem _

/-- For a surjective presentation, the image is the full smooth PD ideal. -/
theorem map_projection_ideal (hπ : Function.Surjective π) :
    (mixedEnvelope A n π).object.ideal.map (projection A n π).toRingHom =
      (envelope A (n+1)).object.ideal :=
  (congrArg (Ideal.map (projection A n π).toRingHom) (comap_projection_ideal A n π).symm).trans
    (Ideal.map_comap_of_surjective _ (projection_surjective A n π hπ) _)

/-- The quotient on completions, with the original factorial orders. -/
@[expose] def completedProjection :
    pdCompletion (mixedEnvelope A n π).object ⟶ pdCompletion (envelope A (n+1)).object :=
  pdCompletionFunctor.map (projection A n π)

/-- The completed projection restricts to the ordinary projection. -/
theorem completedProjection_of (x : (mixedEnvelope A n π).object) :
    completedProjection A n π (toPDCompletion _ x) =
      toPDCompletion _ (projection A n π x) :=
  liftPD_apply_of (projection A n π ≫ toPDCompletion _) x

/-- On the old vertices the completed projection is the original inclusion. -/
theorem completedProjection_old (i : Fin (n+1)) (x : A.obj) :
    completedProjection A n π (toPDCompletion _ (oldVertex A n π i x)) =
      toPDCompletion _ (tensorVertex A i.castSucc x) :=
  (completedProjection_of A n π _).trans
    (congrArg (toPDCompletion _).toRingHom (projection_oldVertex A n π i x))

/-- On the polynomial vertex the completed projection evaluates at the last copy. -/
theorem completedProjection_presentationVertex (x : P) :
    completedProjection A n π (toPDCompletion _ (presentationVertex A n π x)) =
      toPDCompletion _ (tensorVertex A (Fin.last (n+1)) (π x)) :=
  (completedProjection_of A n π _).trans
    (congrArg (toPDCompletion _).toRingHom (projection_presentationVertex A n π x))

/-- The completed projection is continuous for the factorial quotients. -/
theorem completedProjection_continuous : FactorialContinuous (completedProjection A n π) :=
  liftPD_continuous (projection A n π ≫ toPDCompletion _)

/-- Smooth lifting with a prescribed value in the target completion. -/
theorem exists_lift_projection (hπ : Function.Surjective π)
    (g : A.obj →+* pdCompletion (envelope A (n+1)).object) :
    ∃ s : A.obj →+* pdCompletion (mixedEnvelope A n π).object,
      (completedProjection A n π).toRingHom.comp s = g := by
  have : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨s, hs⟩ := Relative.exists_lift_pdMap (projection A n π)
    (projection_surjective A n π hπ) (map_projection_ideal A n π hπ) (ker_projection_le A n π) g
  exact ⟨s, (congrArg (fun f => RingHom.comp f s)
    (pdCompletionFunctor_map (projection A n π))).trans hs⟩

end Projection

section Extension

variable {S : Type} [CommRing S] {J : Ideal S}
  (E : DividedPowerEnvelope (botDPRing S) (RingHom.id S) J
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))
  {D : DividedPowerRing.{0}}

/-- A lift on the presentation already maps the presenting ideal into the completed
PD ideal, since the projection reflects membership there. -/
private theorem extend_presentation (p : D ⟶ E.object)
    (h : E.object.ideal.comap p.toRingHom = D.ideal)
    (u : S →+* pdCompletion D)
    (hu : (liftPD (p ≫ toPDCompletion E.object)).toRingHom.comp u =
      (toPDCompletion E.object).toRingHom.comp E.algebraMap.toRingHom) :
    ∃ t : E.object ⟶ pdCompletion D, t.toRingHom.comp E.algebraMap.toRingHom = u ∧
      t ≫ liftPD (p ≫ toPDCompletion E.object) = toPDCompletion E.object := by
  have hm : J.map u ≤ (pdCompletion D).ideal := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    apply completion_reflects_ideal p h (u x)
    have he := RingHom.congr_fun hu x
    exact he.symm ▸ (toPDCompletion E.object).ideal_comp
      (Ideal.mem_map_of_mem _ (E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)))
  obtain ⟨t, ht⟩ := exists_lift E _ u hm
  refine ⟨t, ht, lift_ext E _ _ _ ?_⟩
  exact (congrArg (RingHom.comp (liftPD (p ≫ toPDCompletion E.object)).toRingHom) ht).trans hu

end Extension

section SectionMap

variable (A : SmoothZ) (n : ℕ) {P : Type} [CommRing P] (π : P →+* A.obj)

/-- A lift of the distinguished copy, prescribing its composite at every order. -/
def lastLift (hπ : Function.Surjective π) :
    A.obj →+* pdCompletion (mixedEnvelope A n π).object :=
  (exists_lift_projection A n π hπ
    ((toPDCompletion _).toRingHom.comp (tensorVertex A (Fin.last (n+1))))).choose

/-- The lifted last inclusion has exactly the prescribed composite as a ring map. -/
theorem completedProjection_comp_lastLift (hπ : Function.Surjective π) :
    (completedProjection A n π).toRingHom.comp (lastLift A n π hπ) =
      (toPDCompletion _).toRingHom.comp (tensorVertex A (Fin.last (n+1))) :=
  (exists_lift_projection A n π hπ
    ((toPDCompletion _).toRingHom.comp (tensorVertex A (Fin.last (n+1))))).choose_spec

/-- The smooth lifting theorem gives equality in the completion, including all
orders beyond the residue ring. -/
theorem completedProjection_lastLift (hπ : Function.Surjective π) (x : A.obj) :
    completedProjection A n π (lastLift A n π hπ x) =
      toPDCompletion _ (tensorVertex A (Fin.last (n+1)) x) :=
  RingHom.congr_fun (completedProjection_comp_lastLift A n π hπ) x

private theorem exists_sectionPD (hπ : Function.Surjective π) :
    ∃ t : (envelope A (n+1)).object ⟶ pdCompletion (mixedEnvelope A n π).object,
      t ≫ completedProjection A n π = toPDCompletion _ ∧
      (∀ (i : Fin (n+1)) x, t (tensorVertex A i.castSucc x) =
        toPDCompletion _ (oldVertex A n π i x)) ∧
      ∀ x, t (tensorVertex A (Fin.last (n+1)) x) = lastLift A n π hπ x := by
  let v : Fin (n+1+1) → A.obj →+* pdCompletion (mixedEnvelope A n π).object :=
    Fin.lastCases (motive := fun _ => A.obj →+* pdCompletion (mixedEnvelope A n π).object)
      (lastLift A n π hπ) (fun i => (toPDCompletion _).toRingHom.comp (oldVertex A n π i))
  obtain ⟨u, hu⟩ := power_lift (A := A) v
  have hu' : (completedProjection A n π).toRingHom.comp u =
      (toPDCompletion _).toRingHom.comp (envelope A (n+1)).algebraMap.toRingHom := by
    apply power_ext (A := A)
    intro i x
    change completedProjection A n π (u (tensorFactor A i x)) =
      toPDCompletion _ (tensorVertex A i x)
    rw [hu]
    cases i using Fin.lastCases with
    | last =>
      simp only [v, Fin.lastCases_last]
      exact completedProjection_lastLift A n π hπ x
    | cast i =>
      simp only [v, Fin.lastCases_castSucc]
      exact completedProjection_old A n π i x
  obtain ⟨t, ht, he⟩ := extend_presentation (envelope A (n+1)) (projection A n π)
    (comap_projection_ideal A n π) u hu'
  have hv (i : Fin (n+1+1)) (x : A.obj) : t (tensorVertex A i x) = v i x :=
    (RingHom.congr_fun ht (tensorFactor A i x)).trans (hu i x)
  refine ⟨t, he, fun i x => ?_, fun x => ?_⟩
  · simpa only [v, Fin.lastCases_castSucc] using! hv i.castSucc x
  · simpa only [v, Fin.lastCases_last] using hv (Fin.last (n+1)) x

/-- The map out of the ordinary smooth envelope with the old copies fixed and
the smooth lift in the last slot. -/
def sectionPD (hπ : Function.Surjective π) :
    (envelope A (n+1)).object ⟶ pdCompletion (mixedEnvelope A n π).object :=
  (exists_sectionPD A n π hπ).choose

/-- On the ordinary smooth envelope the composite is the canonical completion map. -/
theorem sectionPD_projection (hπ : Function.Surjective π) :
    sectionPD A n π hπ ≫ completedProjection A n π = toPDCompletion _ :=
  (exists_sectionPD A n π hπ).choose_spec.1

/-- The PD map on an old coefficient is the canonical completed coefficient. -/
theorem sectionPD_old (hπ : Function.Surjective π) (i : Fin (n+1)) (x : A.obj) :
    sectionPD A n π hπ (tensorVertex A i.castSucc x) =
      toPDCompletion _ (oldVertex A n π i x) :=
  (exists_sectionPD A n π hπ).choose_spec.2.1 i x

/-- The PD map on the distinguished coefficient is the smooth lift. -/
theorem sectionPD_last (hπ : Function.Surjective π) (x : A.obj) :
    sectionPD A n π hπ (tensorVertex A (Fin.last (n+1)) x) = lastLift A n π hπ x :=
  (exists_sectionPD A n π hπ).choose_spec.2.2 x

/-- Extend across the source completion using the original factorial projections. -/
@[expose] def completedSection (hπ : Function.Surjective π) :
    pdCompletion (envelope A (n+1)).object ⟶ pdCompletion (mixedEnvelope A n π).object :=
  liftPD (sectionPD A n π hπ)

/-- The completed section is continuous for the factorial quotients. -/
theorem completedSection_continuous (hπ : Function.Surjective π) :
    FactorialContinuous (completedSection A n π hπ) :=
  liftPD_continuous (sectionPD A n π hπ)

/-- The extension agrees with the chosen PD map on the ordinary smooth envelope. -/
theorem completedSection_of (hπ : Function.Surjective π) (x : (envelope A (n+1)).object) :
    completedSection A n π hπ (toPDCompletion _ x) = sectionPD A n π hπ x :=
  liftPD_apply_of (sectionPD A n π hπ) x

/-- The section fixes every old tensor factor. -/
theorem completedSection_old (hπ : Function.Surjective π) (i : Fin (n+1)) (x : A.obj) :
    completedSection A n π hπ (toPDCompletion _ (tensorVertex A i.castSucc x)) =
      toPDCompletion _ (oldVertex A n π i x) :=
  (completedSection_of A n π hπ _).trans (sectionPD_old A n π hπ i x)

/-- The whole tensor product of old coefficients goes to the canonical left factor,
independently of the choice of smooth lift. -/
theorem completedSection_oldFactors (hπ : Function.Surjective π) (x : Power(A.obj,n)) :
    completedSection A n π hπ (toPDCompletion _
      ((envelope A (n+1)).algebraMap.toRingHom (oldFactors A n x))) =
    toPDCompletion _ ((mixedEnvelope A n π).algebraMap.toRingHom (x ⊗ₜ[ℤ] 1)) := by
  let f := (sectionPD A n π hπ).toRingHom.comp (envelope A (n+1)).algebraMap.toRingHom
  let g := (toPDCompletion _).toRingHom.comp (mixedEnvelope A n π).algebraMap.toRingHom
  have he : f.comp (oldFactors A n) = g.comp Algebra.TensorProduct.includeLeftRingHom := by
    apply power_ext (A := A)
    intro i y
    refine (congrArg f (oldFactors_apply A n i y)).trans ?_
    exact sectionPD_old A n π hπ i y
  exact (completedSection_of A n π hπ _).trans (RingHom.congr_fun he x)

/-- The section on the distinguished tensor factor is exactly the chosen smooth lift. -/
theorem completedSection_last (hπ : Function.Surjective π) (x : A.obj) :
    completedSection A n π hπ (toPDCompletion _ (tensorVertex A (Fin.last (n+1)) x)) =
      lastLift A n π hπ x :=
  (completedSection_of A n π hπ _).trans (sectionPD_last A n π hπ x)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Alternative column argument.
The completed smooth envelope is a retract of the envelope with the distinguished factor
replaced by any surjective presentation, in particular a finite polynomial one. -/
theorem completedSection_projection (hπ : Function.Surjective π) :
    completedSection A n π hπ ≫ completedProjection A n π = 𝟙 _ := by
  refine (liftPD_comp (sectionPD A n π hπ) (projection A n π ≫ toPDCompletion _)).trans ?_
  exact (congrArg liftPD (sectionPD_projection A n π hπ)).trans (liftPD_toPDCompletion _)

/-- The composite fixes every original vertex in the classical nerve. -/
theorem completedSection_projection_vertex (hπ : Function.Surjective π)
    (i : Fin (n+1+1)) (x : A.obj) :
    completedProjection A n π (completedSection A n π hπ (toPDCompletion _ (vertex A i x))) =
      toPDCompletion _ (vertex A i x) :=
  ConcreteCategory.congr_hom (completedSection_projection A n π hπ) _

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Alternative column argument.
A single finite polynomial presentation suffices in all column degrees. Both PD maps are continuous,
and the section preserves every old factor. -/
theorem exists_polynomial_retraction :
    ∃ (e : ℕ) (π : MvPolynomial (Fin e) ℤ →+* A.obj) (hπ : Function.Surjective π),
      ∀ n : ℕ, FactorialContinuous (completedProjection A n π) ∧
        FactorialContinuous (completedSection A n π hπ) ∧
        completedSection A n π hπ ≫ completedProjection A n π = 𝟙 _ ∧
        (∀ (i : Fin (n+1)) x, completedSection A n π hπ
          (toPDCompletion _ (tensorVertex A i.castSucc x)) =
            toPDCompletion _ (oldVertex A n π i x)) ∧
        ∀ x, completedSection A n π hπ (toPDCompletion _ (tensorVertex A (Fin.last (n+1)) x)) =
          lastLift A n π hπ x := by
  obtain ⟨e, π, hπ⟩ := exists_polynomialPresentation A
  exact ⟨e, π, hπ, fun n => ⟨completedProjection_continuous A n π,
    completedSection_continuous A n π hπ, completedSection_projection A n π hπ,
    completedSection_old A n π hπ, completedSection_last A n π hπ⟩⟩

end SectionMap

end Masullo.ADII.Affine.ClassicalCech.Column
