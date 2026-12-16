module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltAmitsurComplete
public import Mathlib.Algebra.Module.LocalizedModule.Exact

/-! Complete II.3.8.4.1. Localization of a complex whose homology
is annihilated by the element being inverted. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


open IsLocalizedModule
variable {R : Type u} [CommRing R]
    {B A C B' A' C' : Type u} [AddCommGroup B] [AddCommGroup A] [AddCommGroup C]
    [AddCommGroup B'] [AddCommGroup A'] [AddCommGroup C']
    [Module R B] [Module R A] [Module R C] [Module R B'] [Module R A'] [Module R C']
    {f : B →ₗ[R] A} {g : A →ₗ[R] C}

/-- If a single element of the denominator monoid kills homology then
the localized maps are exact. The numerator of a localized cocycle may
first need a further multiplier before it is closed. -/
public theorem exact_of_killed (S : Submonoid R) (d : S)
    (b : B →ₗ[R] B') (a : A →ₗ[R] A') (c : C →ₗ[R] C')
    [IsLocalizedModule S b] [IsLocalizedModule S a] [IsLocalizedModule S c]
    (h : ∀ y, g (f y) = 0) (hs : ∀ z, g z = 0 → ∃ y, f y = (d : R) • z) :
    Function.Exact (IsLocalizedModule.map S b a f) (IsLocalizedModule.map S a c g) := by
  intro x
  constructor
  · obtain ⟨⟨z, s⟩, rfl⟩ := mk'_surjective S a x
    intro hz
    change IsLocalizedModule.map S a c g (mk' a z s) = 0 at hz
    rw [map_mk', mk'_eq_zero'] at hz
    obtain ⟨t, ht⟩ := hz
    have he : g ((t : R) • z) = 0 := by rw [map_smul]; exact ht
    obtain ⟨y, hy⟩ := hs _ he
    refine ⟨mk' b y (d*(t*s)), ?_⟩
    rw [map_mk', hy, ← Submonoid.smul_def, ← Submonoid.smul_def,
      mk'_cancel_left, mk'_cancel_left]
    rfl
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨w, s⟩, rfl⟩ := mk'_surjective S b y
    change IsLocalizedModule.map S a c g (IsLocalizedModule.map S b a f (mk' b w s)) = 0
    rw [map_mk', map_mk', h, mk'_zero]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
