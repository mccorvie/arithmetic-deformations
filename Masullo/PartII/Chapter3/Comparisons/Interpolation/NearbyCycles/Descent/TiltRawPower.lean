module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPowerCompletion

/-! Complete II.3.8.4.1. Universal property of the uncompleted tensor
powers with the rightmost slot numbered zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    {n : ℕ}

/-- A tensor power in commutative rings, with ordered legs. -/
@[expose] public def RawPower (R : Type u) [CommRing R] [Algebra R S] [Algebra R A]
    (l : Fin n → S →+* A) : Prop :=
  (∀ i, (l i).comp (algebraMap R S) = algebraMap R A) ∧
    ∀ (D : Type u) [CommRing D] (b : R →+* D)
      (t : Fin n → S →+* D), (∀ i, (t i).comp (algebraMap R S) = b) →
        ∃! u : A →+* D, u.comp (algebraMap R A) = b ∧ ∀ i, u.comp (l i) = t i

/-- Numbering from the right makes the positive summand of the
differential correspond to omitting slot zero. -/
@[expose] public def consLeg (R : Type u) [CommRing R] [Algebra R S] [Algebra R A]
    (l : Fin n → S →+* A) : Fin (n+1) → S →+* A ⊗[R] S :=
  Fin.cons (α := fun _ ↦ S →+* A ⊗[R] S) includeRight.toRingHom
    (fun j ↦ includeLeftRingHom.comp (l j))

/-- The one-fold power. -/
public theorem RawPower.one (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    RawPower R (fun _ : Fin 1 ↦ RingHom.id S) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro D inst b t ht
  exact ⟨t 0, ⟨ht 0, fun i ↦ congrArg t (Subsingleton.elim 0 i)⟩, fun _ h ↦ h.2 0⟩

/-- Adjoining a new tensor factor adds one freely specified leg. -/
public theorem RawPower.cons {l : Fin n → S →+* A} (h : RawPower R l) :
    RawPower R (consLeg R l) := by
  let u : A →+* A ⊗[R] S := includeLeftRingHom
  let v : S →+* A ⊗[R] S := includeRight.toRingHom
  have h₀ : consLeg R l 0 = v := rfl
  have h₁ (j : Fin n) : consLeg R l j.succ = u.comp (l j) := by
    rw [consLeg, Fin.cons_succ]
  refine ⟨?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [h₀]; exact includeLeftRingHom_comp_algebraMap.symm
    | succ i => rw [h₁, RingHom.comp_assoc, h.1]; rfl
  intro D inst b t ht
  obtain ⟨m, ⟨hm, hm'⟩, hun⟩ := h.2 D b (fun i ↦ t i.succ) (fun i ↦ ht i.succ)
  let := b.toAlgebra
  let L : A →ₐ[R] D := { m with commutes' := RingHom.congr_fun hm }
  let M : S →ₐ[R] D := { t 0 with commutes' := RingHom.congr_fun (ht 0) }
  let w := productMap L M
  have hl : w.toRingHom.comp u = m := RingHom.ext fun x ↦ productMap_left_apply L M x
  have hr : w.toRingHom.comp v = t 0 := RingHom.ext fun x ↦ productMap_right_apply L M x
  refine ⟨w.toRingHom, ⟨RingHom.ext fun x ↦ w.commutes x, ?_⟩, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [h₀, hr]
    | succ i => rw [h₁, ← RingHom.comp_assoc, hl, hm']
  rintro g ⟨hg, hg'⟩
  have gl : g.comp u = m := by
    refine hun _ ⟨hg, fun i ↦ ?_⟩
    rw [RingHom.comp_assoc, ← h₁, hg']
  have gr : g.comp v = t 0 := h₀ ▸ hg' 0
  exact ringHom_ext (gl.trans hl.symm) (gr.trans hr.symm)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
