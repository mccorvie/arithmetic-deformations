module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltLocalizedExact

/-! Complete II.3.8.4.1. Exactness in positive degrees for the
localized completed Amitsur cochains of a perfect cover. -/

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

/-- The map of additive groups obtained by completing and inverting
the parameter on both sides of a linear map. -/
@[expose] public def punctured (d : R) (f : B →ₗ[R] A) :
    LocalizedModule (Submonoid.powers d) (AdicCompletion (Ideal.span {d}) B) →ₗ[R]
    LocalizedModule (Submonoid.powers d) (AdicCompletion (Ideal.span {d}) A) :=
  IsLocalizedModule.map (Submonoid.powers d) (LocalizedModule.mkLinearMap _ _)
    (LocalizedModule.mkLinearMap _ _) (completed d f)

/-- The canonical localized completed complex is exact at this term. -/
public theorem Liftable.punctured_exact (h : Liftable d f g) :
    Function.Exact (punctured d f) (punctured d g) :=
  h.exact (LocalizedModule.mkLinearMap (Submonoid.powers d) _)
    (LocalizedModule.mkLinearMap (Submonoid.powers d) _)
    (LocalizedModule.mkLinearMap (Submonoid.powers d) _)

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action Terms.ring Terms.action

/-- For any punctured valuative cover of perfect rings, the ordinary
Amitsur complex, completed termwise and localized at the parameter,
is exact at every positive degree n+1. The maps are the alternating
insertions of one, with the last insertion positive. -/
public theorem amitsur_exact [Fact p.Prime] (X : Cover.{u} p)
    (hR : Powers p X.R) (hS : Powers p X.S) (n : ℕ) :
    Function.Exact (punctured X.d ((amitsur p n).δ X))
      (punctured X.d (step ((amitsur p n).δ X))) :=
  (amitsur_liftable X hR hS n).punctured_exact

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
