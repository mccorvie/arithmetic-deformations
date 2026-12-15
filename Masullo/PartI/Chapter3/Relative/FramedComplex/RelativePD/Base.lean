module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Stages
import Masullo.Foundations.Completion.Reduction

/-! Complete, proof of Proposition I.3.5.4.1, p. 106.
The reduction of the common completed polynomial base is A₀. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open Hab MvPolynomial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h

variable (d : ℕ)

private theorem shrinks : (baseSystem d).Shrinks (algebraMap S P[d] h) := by
  intro n
  refine ⟨n + 1, Nat.le_succ n, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
  have hd : h ∣ 1 - (Polynomial.X : S) ^ (n + 1) := by
    have he := sub_dvd_pow_sub_pow (1 : S) Polynomial.X (n+1)
    rw [one_pow] at he
    exact Dvd.dvd.trans ⟨-1, by rw [h]; ring⟩ he
  obtain ⟨w, hw⟩ := hd
  refine ⟨_, Ideal.mem_span_singleton.mpr ⟨algebraMap S P[d] w * z, rfl⟩, ?_⟩
  rw [hz, a_succ, hw, map_mul, map_mul]
  ac_rfl

private theorem regular_h : Function.Injective (algebraMap S P[d] h * ·) := by
  have hh : h ≠ 0 := Polynomial.X_sub_C_ne_zero (1 : ℤ)
  exact fun _ _ he => mul_left_cancel₀ (C_ne_zero.mpr hh) he

private theorem base_h :
    algebraMap Habiro (completedBase d) H =
      (baseSystem d).of (algebraMap S P[d] h) := by
  apply Subtype.ext
  funext n
  rfl

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. The completed common
base has no h-torsion. -/
theorem base_regular : IsSMulRegular (completedBase d) H := by
  intro x y he
  change H • x = H • y at he
  rw [Algebra.smul_def, Algebra.smul_def, base_h] at he
  exact (baseSystem d).regular _ (regular_h d) (shrinks d) he

/-- Lift an ordinary base polynomial as a constant in q. -/
@[expose] def baseLift : MvPolynomial (Fin d) ℤ →+* (baseSystem d).limit :=
  (baseSystem d).of.comp (MvPolynomial.map Polynomial.C)

/-- Evaluation at one is a retraction of the constant lift. -/
theorem baseAtOne_lift (t : MvPolynomial (Fin d) ℤ) : baseAtOne d (baseLift d t) = t := by
  rw [baseAtOne_apply _ (le_refl 1) (MvPolynomial.map Polynomial.C t) rfl,
    MvPolynomial.map_map]
  have he : (Polynomial.evalRingHom (1 : ℤ)).comp Polynomial.C = RingHom.id ℤ :=
    RingHom.ext_int _ _
  rw [he, MvPolynomial.map_id]

private theorem h_le_ker :
    Ideal.span {(baseSystem d).of (algebraMap S P[d] h)} ≤ RingHom.ker (baseAtOne d) := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, baseAtOne_apply _ (le_refl 1)
    (algebraMap S P[d] h) rfl, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  simp only [h, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X, sub_self, map_zero]

private theorem base_mk_lift (x : (baseSystem d).limit) :
    let π := Ideal.Quotient.mk (Ideal.span {(baseSystem d).of (algebraMap S P[d] h)})
    π (baseLift d (baseAtOne d x)) = π x := by
  intro π
  let r := (MvPolynomial.map (σ := Fin d) (Polynomial.evalRingHom (1 : ℤ)))
  have hπ : (π.comp (baseLift d)).comp r = π.comp (baseSystem d).of := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · have hh : π ((baseSystem d).of (C h)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        simp only [h, map_sub, map_one] at hh
        erw [map_sub π, map_one π, sub_eq_zero] at hh
        simp only [RingHom.comp_apply, r, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, map_one, hh]
    · intro i
      simp only [RingHom.comp_apply, r, baseLift, MvPolynomial.map_X]
  obtain ⟨z, hz⟩ := (baseSystem d).reduce_surjective _ (regular_h d) (shrinks d) (π x)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  have he : π ((baseSystem d).of t) = π x := hz
  have ht : r t = baseAtOne d x :=
    (baseAtOne_apply _ (le_refl 1) t rfl).symm.trans
      (congrArg (Ideal.Quotient.lift _ (baseAtOne d) (h_le_ker d)) he)
  rw [← ht]
  exact (RingHom.congr_fun hπ t).trans he

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106.
Reduction of the completed A₀[q] at q = 1 recovers A₀. -/
def baseReduction : (completedBase d ⧸ fibreIdeal (completedBase d)) ≃+*
    MvPolynomial (Fin d) ℤ := by
  let I : Ideal (baseSystem d).limit := fibreIdeal (completedBase d)
  have hi : I = Ideal.span {(baseSystem d).of (algebraMap S P[d] h)} := by
    dsimp only [I, fibreIdeal]
    rw [base_h]
    rfl
  let π := Ideal.Quotient.mk (Ideal.span {(baseSystem d).of (algebraMap S P[d] h)})
  exact (Ideal.quotEquivOfEq (R := (baseSystem d).limit) hi).trans
    (RingEquiv.ofRingHom (Ideal.Quotient.lift _ (baseAtOne d) (h_le_ker d)) (π.comp (baseLift d))
      (RingHom.ext (baseAtOne_lift d)) (RingHom.ext fun x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact base_mk_lift d x))

/-- The comparison on the base reads the first residue. -/
theorem baseReduction_mk (t : (baseSystem d).limit) :
    baseReduction d (Ideal.Quotient.mk (fibreIdeal (completedBase d)) t) = baseAtOne d t := by rfl

end Masullo.ADII.Scholze.RelativeNerve
