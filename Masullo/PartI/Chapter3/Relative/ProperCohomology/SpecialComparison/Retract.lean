module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Polynomial
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Lifting
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PDCompletion

/-! The last copy lifts over the joint polynomial algebra. The section
is relative to the old envelope and respects factorial precision.
This adapts ADII Sec7f_ColumnRetraction to compatible envelopes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Crystalline PDPoly
open Affine.ClassicalCech Affine.ClassicalCech.Column
open scoped PiTensorProduct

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


variable {K : Type} [CommRing K]
local notation "Z₀" => botDPRing K
variable (U : Presentation K) (n : ℕ)
local notation "D" => CompatibleTarget.object (envelope U n)
local notation "D'" => CompatibleTarget.object (envelope U (n+1))
local notation "insertOld" => substitution (refl U)
  (Fin.castSucc : Fin (n+1) → Fin (n+2))

local notation "Q(" m ")" => polynomialPD D m
local notation "c(" m ")" => polynomialCoeff D m
local notation "T" => PiTensorProduct (botDPRing K) (fun _ : Fin (n+2) => Presentation.P U)

private theorem extend {B : DividedPowerRing.{0}} (p : B ⟶ D')
    (hp : (D').ideal.comap p.toRingHom = B.ideal)
    [Algebra (botDPRing K) (pdCompletion B)]
    (v : Fin (n+2) → U.P →ₐ[Z₀] pdCompletion B)
    (hv : ∀ i x, liftPD (p ≫ toPDCompletion D') (v i x) =
      toPDCompletion D' (U.vertex i x)) :
    ∃ t : D' ⟶ pdCompletion B, t ≫ liftPD (p ≫ toPDCompletion D') = toPDCompletion D' ∧
      ∀ i x, t (U.vertex i x) = v i x := by
  obtain ⟨u, hu⟩ := U.tensorLift v
  let f := (liftPD (p ≫ toPDCompletion D')).toRingHom.comp u.toRingHom
  let g := (toPDCompletion D').toRingHom.comp (U.envelope (n+1)).map
  have he (i : Fin (n+2)) (x : U.P) : f (PiTensorProduct.singleAlgHom i x) =
      g (PiTensorProduct.singleAlgHom i x) :=
    (congrArg (liftPD (p ≫ toPDCompletion D')) (AlgHom.congr_fun (hu i) x)).trans (hv i x)
  let := (g.comp (algebraMap Z₀ T)).toAlgebra
  let a : T →ₐ[Z₀] pdCompletion D' :=
    { f with
      commutes' := fun x => by
        have e := he 0 (algebraMap Z₀ U.P x)
        rw [AlgHom.commutes] at e
        exact e }
  let b : T →ₐ[Z₀] pdCompletion D' := { g with commutes' := fun _ => rfl }
  have hab : a = b := PiTensorProduct.algHom_ext fun i => AlgHom.ext (he i)
  have hm : (RingHom.ker (AffineCris.tensorAugmentation U.base U.π (n+1)).toRingHom).map
      u.toRingHom ≤ (pdCompletion B).ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => completion_reflects_ideal p hp (u x) ?_
    change f x ∈ _
    rw [show f = g from congrArg AlgHom.toRingHom hab]
    exact (toPDCompletion D').ideal_comp
      (Ideal.mem_map_of_mem _ ((U.envelope _).carries (Ideal.mem_map_of_mem _ hx)))
  obtain ⟨t, ht, -⟩ := U.envelopeLift (pdCompletion B) u.toRingHom hm
  have h (i : Fin (n+2)) x : t (U.vertex i x) = v i x :=
    (RingHom.congr_fun ht (PiTensorProduct.singleAlgHom i x)).trans (AlgHom.congr_fun (hu i) x)
  exact ⟨t, U.vertex_ext _ _ fun i x =>
    (congrArg (liftPD (p ≫ toPDCompletion D')) (h i x)).trans (hv i x), h⟩

private theorem sectionPD {m : ℕ} (p : Q(m) ⟶ D') (hc : c(m) ≫ p = insertOld)
    (hs : Function.Surjective p.toRingHom)
    (hp : (D').ideal.comap p.toRingHom = (Q(m)).ideal) :
    ∃ t : D' ⟶ pdCompletion Q(m), t ≫ liftPD (p ≫ toPDCompletion D') = toPDCompletion D' ∧
      insertOld ≫ t = c(m) ≫ toPDCompletion Q(m) := by
  let r := liftPD (p ≫ toPDCompletion D')
  let b := c(m) ≫ toPDCompletion Q(m)
  let g := (toPDCompletion D').toRingHom.comp (U.vertex (Fin.last (n+1)))
  let l := b.toRingHom.comp ((U.vertex (0 : Fin (n+1))).comp (algebraMap Z₀ U.P))
  let := l.toAlgebra
  have he (i : Fin (n+1)) (x : U.P) : r (b (U.vertex i x)) =
      toPDCompletion D' (U.vertex i.castSucc x) :=
    (liftPD_apply_of (p ≫ toPDCompletion D') (c(m) (U.vertex i x))).trans
      (congrArg (toPDCompletion D') ((ConcreteCategory.congr_hom hc _).trans
        (substitution_vertex _ _ _ _)))
  have hb (x : Z₀) : g (algebraMap Z₀ U.P x) = pdMap p.isDPMorphism (l x) := by
    refine Eq.trans ?_ (RingHom.congr_fun (pdCompletionFunctor_map p) (l x))
    refine Eq.trans ?_ (he 0 (algebraMap Z₀ U.P x)).symm
    exact congrArg (toPDCompletion D') ((U.vertex_base _ x).trans (U.vertex_base _ x).symm)
  have hi : (Q(m)).ideal.map p.toRingHom = (D').ideal :=
    (congrArg (Ideal.map p.toRingHom) hp.symm).trans (Ideal.map_comap_of_surjective _ hs _)
  have hk : RingHom.ker p.toRingHom ≤ (Q(m)).ideal := by
    refine le_trans ?_ hp.le
    intro x hx
    exact Ideal.mem_comap.mpr (by rw [RingHom.mem_ker.mp hx]; exact Ideal.zero_mem _)
  obtain ⟨s, hs', hl⟩ := exists_lift_pdMap p hs hi hk g l hb
  let w (i : Fin (n+1)) : U.P →ₐ[Z₀] pdCompletion Q(m) :=
    { b.toRingHom.comp (U.vertex i) with
      commutes' := fun x =>
        congrArg b ((U.vertex_base i x).trans (U.vertex_base 0 x).symm) }
  let z : U.P →ₐ[Z₀] pdCompletion Q(m) := { s with commutes' := hl }
  let v := Fin.lastCases (motive := fun _ => U.P →ₐ[Z₀] pdCompletion Q(m)) z w
  have hv (i : Fin (n+2)) (x : U.P) : r (v i x) = toPDCompletion D' (U.vertex i x) := by
    cases i using Fin.lastCases with
    | last =>
      rw [show v (Fin.last (n+1)) = z from Fin.lastCases_last]
      exact (RingHom.congr_fun (pdCompletionFunctor_map p) (s x)).trans (RingHom.congr_fun hs' x)
    | cast i =>
      rw [show v i.castSucc = w i from Fin.lastCases_castSucc i]
      exact he i x
  obtain ⟨t,ht,ht'⟩ := U.extend n p hp v hv
  refine ⟨t,ht,U.vertex_ext _ _ ?_⟩
  intro i x
  rw [ConcreteCategory.comp_apply, substitution_vertex, ht']
  simp only [v, Fin.lastCases_castSucc]
  rfl

/-- The completed envelope retracts onto the smooth column, fixing the
old envelope. Both maps are continuous for factorial precision. -/
theorem joint_retract [Algebra.FiniteType (botDPRing K) U.P] :
    ∃ m : ℕ, ∃ (i : pdCompletion D' ⟶ pdCompletion Q(m))
      (r : pdCompletion Q(m) ⟶ pdCompletion D'),
      FactorialContinuous i ∧ FactorialContinuous r ∧ i ≫ r = 𝟙 _ ∧
      pdCompletionFunctor.map insertOld ≫ i = pdCompletionFunctor.map c(m) ∧
      pdCompletionFunctor.map c(m) ≫ r = pdCompletionFunctor.map insertOld := by
  obtain ⟨m,p,hc,hs,hp⟩ := U.joint_presentation n
  obtain ⟨t,ht,he⟩ := U.sectionPD n p hc hs hp
  refine ⟨m, liftPD t, pdCompletionFunctor.map p, liftPD_continuous _, liftPD_continuous _,
    (liftPD_comp t (p ≫ toPDCompletion D')).trans
      ((congrArg liftPD ht).trans (liftPD_toPDCompletion _)), ?_, ?_⟩
  · refine (liftPD_comp (insertOld ≫ toPDCompletion D') t).trans (congrArg liftPD ?_)
    rw [Category.assoc, toPDCompletion_liftPD, he]
  · exact (pdCompletionFunctor.map_comp c(m) p).symm.trans (congrArg pdCompletionFunctor.map hc)

end Masullo.ADII.Scholze.SpecialComparison.Presentation
