module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcIntegral
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcValuation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc

/-! Complete II.3.8.4.1. Detection of the generic fibre by rank-one valuation
rings, even when the original ring has p-torsion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u


variable {R S : Type u} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

local notation "W" => Localization.Away (p : R)
local notation "j" => algebraMap R (W)

variable [IsHausdorff (Ideal.span {(p : R)}) R]

/-- A section of the generic fibre with a numerator vanishing at every
rank-one valuation above p has zero image on the generic fibre. -/
public theorem detect
    (hc : (⊥ : Subalgebra R (W)).IsPRootClosed p)
    (hk : ∀ z : R, j z = 0 → (p : R) * z = 0)
    (x : R)
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      [Ring.KrullDimLE 1 V], (p : V) ≠ 0 → ¬ IsUnit (p : V) → ∀ φ : R →+* V, φ x = 0) :
    j x = 0 :=
  vanishes hc hk x (ArcValuation.integral p x h)

/-- The punctured ring is reduced by the same detection theorem. -/
public theorem reduced
    (hc : (⊥ : Subalgebra R (W)).IsPRootClosed p)
    (hk : ∀ z : R, j z = 0 → (p : R) * z = 0)
    : IsReduced (W) := by
  constructor
  intro z hz
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (p : R) z
  apply ((IsLocalization.Away.algebraMap_isUnit (S := W) (p : R)).pow n).mul_left_inj.mp
  rw [hx, zero_mul]
  apply detect hc hk
  intro V _ _ _ _ hV _ φ
  obtain ⟨k, hz⟩ := hz
  have hk : j x ^ k = 0 := by rw [← hx, mul_pow, hz, zero_mul]
  rw [← map_pow] at hk
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (p : R) (hk.trans (map_zero (j)).symm)
  have he := congrArg φ hm
  rw [mul_zero, map_zero, map_mul, map_pow, map_natCast, map_pow] at he
  exact IsReduced.eq_zero _ ⟨k, (mul_eq_zero.mp he).resolve_left (pow_ne_zero m hV)⟩

/-- Arc covers are injective after inverting p at the source. -/
public theorem injective
    (hc : (⊥ : Subalgebra R (W)).IsPRootClosed p)
    (hk : ∀ z : R, j z = 0 → (p : R) * z = 0)
    (f : R →+* S) (ha : IsArcAt p f)
    {D : Type u} [CommRing D] [Algebra S D]
    [IsLocalization.Away (p : S) D]
    (g : (W) →+* D) (hg : ∀ x, g (j x) = algebraMap S D (f x)) :
    Function.Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro z hz
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (p : R) z
  apply ((IsLocalization.Away.algebraMap_isUnit (S := W) (p : R)).pow n).mul_left_inj.mp
  rw [hx, zero_mul]
  have he : algebraMap S D (f x) = 0 := by rw [← hg, ← hx, map_mul, hz, zero_mul]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (p : S)
    (he.trans (map_zero (algebraMap S D)).symm)
  apply detect hc hk
  intro V _ _ _ _ hV hu φ
  obtain ⟨U, _, _, _, _, i, ψ, hi, _, hw⟩ := ha V hV hu φ
  have hU : (p : U) ≠ 0 := by rw [← map_natCast i, ← map_zero i]; exact hi.ne hV
  have e := congrArg ψ hm
  rw [mul_zero, map_zero, map_mul, map_pow, map_natCast, ← RingHom.comp_apply, hw] at e
  exact hi (((mul_eq_zero.mp e).resolve_left (pow_ne_zero m hU)).trans (map_zero i).symm)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
