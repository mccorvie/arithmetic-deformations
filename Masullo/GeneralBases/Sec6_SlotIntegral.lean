module

public import Masullo.GeneralBases.Sec6_SlotLine
import Mathlib.LinearAlgebra.Isomorphisms

/-! Integrate one divided-power variable at doubled precision. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

open PDPoly

private theorem integral_ker (X : Cris S) {n : ℕ} (hX : Bound X n)
    (s : X.B) (hs : s ∈ X.B.ideal)
    (I : PDPoly X.B 1 →ₗ[X.B] X.B)
    (hi : ∀ k, I (lineBasis X.B k) = X.B.dividedPowers.dpow (k+1) s)
    (x : PDPoly X.B 1) (hx : x ∈ Mixed.jointLevel X.B 1 (2*(n+1))) :
    I x = 0 := by
  have hu := Mixed.jointLevel_double_le_separateLevel X.B 1 (n+1) hx
  rw [Mixed.separateLevel, show (pdSystem X.B.dividedPowers).level (n+1) = ⊥ from hX,
    Ideal.map_bot, Ideal.add_eq_sup, bot_sup_eq] at hu
  change x ∈ (((n+1).factorial : PDPoly X.B 1) • (gamma X.B 1).pdFiltration (n+1)) at hu
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  have hv : I y ∈ X.B.dividedPowers.pdFiltration (n+1) := by
    have hm : y ∈ ((gamma X.B 1).pdFiltration (n+1)).restrictScalars X.B := hy
    rw [line_pdFiltration_eq_span] at hm
    refine (show Submodule.span X.B (lineBasis X.B '' Set.Ici (n+1)) ≤
      Submodule.comap I (X.B.dividedPowers.pdFiltration (n+1)) from Submodule.span_le.mpr ?_) hm
    rintro _ ⟨k,hk,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hi]
    exact X.B.dividedPowers.pdFiltration_antitone (le_trans hk (Nat.le_succ k))
      (X.B.dividedPowers.dpow_mem_pdFiltration hs)
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul X.B]
  exact Ideal.mem_bot.mp (show _ ∈ (⊥ : Ideal X.B) from
    hX ▸ Submodule.smul_mem_pointwise_smul (I y) ((n+1).factorial : X.B)
      (X.B.dividedPowers.pdFiltration (n+1)) hv)

/-- The integral on a finite line evaluated from zero to s descends through
the joint level. No factorial inversion is needed. -/
public theorem Line.integrate {X : Cris S} {n : ℕ} (C : Line X (2*n+1))
    (hX : Bound X n) (s : X.B) (hs : s ∈ X.B.ideal) :
    letI := C.incl.hom.toRingHom.toAlgebra
    ∃ I : C.Y.B →ₗ[X.B] X.B, ∀ k, I (C.Y.B.dividedPowers.dpow k C.t) =
      X.B.dividedPowers.dpow (k+1) s := by
  let := C.incl.hom.toRingHom.toAlgebra
  let p : PDPoly X.B 1 →ₗ[X.B] C.Y.B := {
    toFun := C.quot
    map_add' := C.quot.map_add
    map_smul' := fun r x ↦ by
      rw [Algebra.smul_def, map_mul, C.coeff]; rfl }
  let I := (lineBasis X.B).constr X.B (fun k ↦ X.B.dividedPowers.dpow (k+1) s)
  have hi (k) : I (lineBasis X.B k) = X.B.dividedPowers.dpow (k+1) s :=
    Module.Basis.constr_basis ..
  have hker : LinearMap.ker p ≤ LinearMap.ker I := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply integral_ker X hX s hs I hi x
    rw [show 2*(n+1) = 2*n+1+1 by omega, ← C.ker]
    exact hx
  refine ⟨p.liftOfSurjective C.onto ⟨I,hker⟩, fun k ↦ ?_⟩
  rw [← C.basis]
  exact (LinearMap.equivOfSurjective_apply (f := p) C.onto hker).trans (hi k)

end Masullo.Slot
