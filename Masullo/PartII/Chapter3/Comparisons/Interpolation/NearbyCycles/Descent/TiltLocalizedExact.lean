module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltKilled

/-! Complete II.3.8.4.1. Exactness after completing the terms
and inverting the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {p : ℕ} {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A]
variable {C : Type u} [CommRing C] [Algebra R C]
    {d : R} {f : B →ₗ[R] A} {g : A →ₗ[R] C}

local notation "a" => algebraMap R A d
local notation "c" => algebraMap R C d
local notation "J" => Ideal.span (singleton d : Set R)
open AdicCompletion

variable {B' A' C' : Type u} [AddCommGroup B'] [AddCommGroup A'] [AddCommGroup C']
    [Module R B'] [Module R A'] [Module R C']

/-- Completed linear differential, viewed over the original ring.
The underlying term is the completion of the R-module. -/
@[expose] public def completed (d : R) (f : B →ₗ[R] A) :
    AdicCompletion (Ideal.span {d}) B →ₗ[R] AdicCompletion (Ideal.span {d}) A :=
  (AdicCompletion.map (Ideal.span {d}) f).restrictScalars R

/-- The chain relation passes to the completed maps. -/
public theorem completed_comp (d : R) (h : ∀ y, g (f y) = 0)
    (x : AdicCompletion (Ideal.span {d}) B) :
    completed d g (completed d f x) = 0 := by
  have he : g.comp f = 0 := LinearMap.ext h
  change AdicCompletion.map (Ideal.span {d}) g (AdicCompletion.map (Ideal.span {d}) f x) = 0
  rw [AdicCompletion.map_comp_apply, he, AdicCompletion.map_zero, LinearMap.zero_apply]

/-- Any model of the localized modules gives the same exactness
statement. In particular the model need not use formal fractions. -/
public theorem Liftable.exact (h : Liftable d f g)
    (u : AdicCompletion (J) B →ₗ[R] B') (v : AdicCompletion (J) A →ₗ[R] A')
    (w : AdicCompletion (J) C →ₗ[R] C')
    [IsLocalizedModule (Submonoid.powers d) u] [IsLocalizedModule (Submonoid.powers d) v]
    [IsLocalizedModule (Submonoid.powers d) w] :
    Function.Exact (IsLocalizedModule.map (Submonoid.powers d) u v (completed d f))
      (IsLocalizedModule.map (Submonoid.powers d) v w (completed d g)) :=
  exact_of_killed (Submonoid.powers d) ⟨d, Submonoid.mem_powers d⟩ u v w
    (completed_comp d h.complex) h.complete

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
