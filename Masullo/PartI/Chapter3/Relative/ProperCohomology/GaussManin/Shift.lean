module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Projection

/-! Complete I.3.5.5.2, p. 109. Base differentials are on the left. The
first step of the base filtration has the shifted differential. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)


section Exterior

variable {B : Type} [CommRing B] (n : ℕ)

private theorem d_gen (b : B) (a : Fin n → B) :
    deRhamDifferential (A := ℤ) n (b • exteriorPower.ιMulti B n (fun i => D ℤ B (a i))) =
      leftWedge n (D ℤ B b) (exteriorPower.ιMulti B n (fun i => D ℤ B (a i))) := by
  have h := deRhamDifferential_smul_ιMulti_D (A := ℤ) (B := B) n (Fin.cons b a)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [h, leftWedge_ιMulti]
  apply congrArg (exteriorPower.ιMulti B (n+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

theorem anticommute (a b : Ω[B⁄ℤ]) (z : ⋀[B]^n (Ω[B⁄ℤ])) :
    leftWedge (n+1) a (leftWedge n b z) = -leftWedge (n+1) b (leftWedge n a z) := by
  apply eq_neg_of_add_eq_zero_left
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_zero, leftWedge_coe, leftWedge_coe, leftWedge_coe,
    leftWedge_coe, ← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

private theorem d_gen_wedge (a b : B) (v : Fin n → B) :
    deRhamDifferential (A := ℤ) (n+1) (b • leftWedge n (D ℤ B a)
      (exteriorPower.ιMulti B n (fun i => D ℤ B (v i)))) =
      leftWedge (n+1) (D ℤ B b) (leftWedge n (D ℤ B a)
        (exteriorPower.ιMulti B n (fun i => D ℤ B (v i)))) := by
  have e : leftWedge n (D ℤ B a) (exteriorPower.ιMulti B n (fun i => D ℤ B (v i))) =
      exteriorPower.ιMulti B (n+1) (fun i => D ℤ B ((Fin.cons a v : Fin (n+1) → B) i)) := by
    rw [leftWedge_ιMulti]
    apply congrArg (exteriorPower.ιMulti B (n+1))
    funext i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  rw [e, d_gen]

theorem d_wedge (b : B) (z : ⋀[B]^n (Ω[B⁄ℤ])) :
    deRhamDifferential (A := ℤ) (n+1) (leftWedge n (D ℤ B b) z) =
      -leftWedge (n+1) (D ℤ B b) (deRhamDifferential (A := ℤ) n z) := by
  suffices h : deRhamDifferential (A := ℤ) (n+1) ∘ₗ (leftWedge n (D ℤ B b)).restrictScalars ℤ =
      -((leftWedge (n+1) (D ℤ B b)).restrictScalars ℤ ∘ₗ deRhamDifferential (A := ℤ) n) from
    LinearMap.congr_fun h z
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (D ℤ B) (span_range_derivation ℤ B) n) ?_
  rintro _ ⟨a,rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.neg_apply]
  rw [map_smul, d_gen_wedge, d_gen, anticommute]

end Exterior

variable (E) (n : ℕ)

/-- Base one-forms tensored with the absolute degree-n forms in the frame basis. -/
@[expose] def baseWedge : (Fin d → Ω[E,n]) →ₗ[E.obj] Ω[E,n+1] :=
  ∑ i, (dt F n E i).comp (LinearMap.proj i)

theorem baseWedge_apply (z : Fin d → Ω[E,n]) :
    baseWedge F E n z = ∑ i, dt F n E i (z i) := by
  simp only [baseWedge, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- Paper: Complete I.3.5.5.2, p. 109. The shift by minus one contributes
the negative sign when crossing a leading base differential. -/
theorem d_baseWedge (z : Fin d → Ω[E,n]) :
    deRhamDifferential (A := ℤ) (n+1) (baseWedge F E n z) =
      -baseWedge F E (n+1) (fun i => deRhamDifferential (A := ℤ) n (z i)) := by
  rw [baseWedge_apply, map_sum, baseWedge_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => d_wedge n (scalar F E (X i)) (z i)

/-- Changing the absolute lift by a one-base form alters its differential
by the boundary of the negative of the change in the shifted complex. -/
theorem change_lift (x : Ω[E,n+1]) (z : Fin d → Ω[E,n]) :
    deRhamDifferential (A := ℤ) (n+1) (x + baseWedge F E n z) =
      deRhamDifferential (A := ℤ) (n+1) x -
        baseWedge F E (n+1) (fun i => deRhamDifferential (A := ℤ) n (z i)) := by
  rw [map_add, d_baseWedge, sub_eq_add_neg]

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
