module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurExact

/-! Complete II.3.8.4.1. Exactness of the same localized
completion at the initial term of the Amitsur complex. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open scoped TensorProduct
open Algebra.TensorProduct TiltSpread

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action

variable {p : ℕ} {X Y Z W : Cover.{u} p}

attribute [local instance] Terms.ring Terms.action

variable [Fact p.Prime]

/-- The augmentation satisfies the same cubic lifting criterion as
all the higher differentials. -/
public theorem Cover.augmentation_liftable (X : Cover.{u} p)
    (hR : Powers p X.R) (hS : Powers p X.S) :
    Liftable X.d (Algebra.linearMap X.R X.S) (first X.R X.S) := by
  refine ⟨(Powers.tensor X.char hR hS hS).reduced, ?_, ?_⟩
  · intro y
    rw [Algebra.linearMap_apply, first_apply, sub_eq_zero]
    exact RingHom.congr_fun (includeLeftRingHom_comp_algebraMap
      (R := X.R) (A := X.S) (B := X.S)) y
  · intro z hz
    refine hR.unscale hS (Algebra.linearMap X.R X.S)
      (fun x k ↦ map_pow (algebraMap X.R X.S) x (p^k)) X.d 3 z ?_
    obtain ⟨k, t, ht, h⟩ := X.equalizer z hz 1
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := mem_residual.mp h
    exact ⟨k, t, y, ht, hy⟩

/-- After completion and inversion of the parameter, the two
projections have as equalizer the image of the augmentation. -/
public theorem Cover.augmentation_exact (X : Cover.{u} p)
    (hR : Powers p X.R) (hS : Powers p X.S) :
    Function.Exact (punctured X.d (Algebra.linearMap X.R X.S))
      (punctured X.d (first X.R X.S)) :=
  (X.augmentation_liftable hR hS).punctured_exact

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
