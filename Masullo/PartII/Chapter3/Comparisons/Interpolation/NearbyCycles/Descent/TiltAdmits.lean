module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPatching

/-! Complete II.3.8.4.1. Reduction of the approximation problem to
a supply of compatible binary patches. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action
attribute [local instance] Row.ring

variable {p : ℕ} [hp : Fact p.Prime] {X Y Z W : Row.{u} p}
    {z : X.X.A} {t q : ℕ} {x : X.B}

open scoped TensorProduct

/-- Every requested divisibility comparison can be forced on two
charts on which the problem is still in the given class. -/
@[expose] public def Admits (P : Row.{u} p → Prop) : Prop :=
  ∀ (X : Row.{u} p), P X → ∀ c d : X.X.R,
    ∃ (Y Z W : Row.{u} p) (i : Link X Y) (j : Link X Z) (a : Link Y W) (b : Link Z W),
      P Y ∧ P Z ∧ (i.h.i c ∣ i.h.i d) ∧ (j.h.i d ∣ j.h.i c) ∧ Patch i j a b

variable {P : Row.{u} p → Prop}

include hp in
/-- Failure of descent is detected on one of the two charts. -/
public theorem Admits.detects (h : Admits P) :
    Detects (fun T ↦ ∃ Y, P Y ∧ Y.X = T) := by
  rintro _ ⟨X, hX, rfl⟩ z hz c d
  obtain ⟨Y, Z, W, i, j, a, b, hY, hZ, hi, hj, ch⟩ := h X hX c d
  by_cases hy : Approx p Y.X.d Y.X.U (i.h.g z)
  · exact ⟨Z.X, j.h, ⟨Z, hZ, rfl⟩, fun hZ' ↦ hz (ch.approx hy hZ'), Or.inr hj⟩
  · exact ⟨Y.X, i.h, ⟨Y, hY, rfl⟩, hy, Or.inl hi⟩

include hp in
/-- In any class admitting patches, the tensor cocycle congruence
gives boundaries with arbitrarily small fractional loss. -/
public theorem Admits.approx (h : Admits P) (hX : P X)
    [Module X.X.R X.B] (δ : X.B →ₗ[X.X.R] X.X.A) (hδ : ∀ y, δ y = X.δ y)
    (hc : letI := X.X.f.toAlgebra
          ∃ t : X.B ⊗[X.X.R] X.X.S, algebraMap X.X.R (X.X.A ⊗[X.X.R] X.X.S) X.X.d ^ 3 ∣
            z ⊗ₜ[X.X.R] (1 : X.X.S) - LinearMap.rTensor X.X.S δ t) :
    Approx p X.X.d X.X.U z := by
  have hi : ∀ y, δ y ∈ X.X.U := fun y ↦ (X.image _).mpr ⟨y, (hδ y).symm⟩
  exact (of_cocycle (X := X.X) δ hi hc).approx h.detects ⟨X, hX, rfl⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
