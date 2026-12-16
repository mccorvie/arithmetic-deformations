module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowUniverse
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceFixed
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Fibre

/-! Complete II.3.8.4.1. Comparing the actual integral fixed-fibre
map after derived reduction, including the prescribed universe change. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open CategoryTheory PrimeComparison FiniteFixed ArtinSchreier
attribute [local instance] HasDerivedCategory.standard
universe u

variable (p : Nat.Primes) {X Y : CosimplicialObject CommRingCat.{u}}
    (φ : X ⟶ X) (ψ : Y ⟶ Y) (f : X ⟶ Y)

/-- A quasi-isomorphism on the alternating Artin–Schreier fibres
inverts the fixed comparison itself modulo p when both presentations
are termwise p-torsion-free and lift the absolute Frobenius. -/
public theorem invert_induced (hf : φ ≫ f = f ≫ ψ)
    (hφ : (reduced p).map φ = power p X) (hψ : (reduced p).map ψ = power p Y)
    (hx : ∀ a, IsLeftRegular (p.val : X.obj a))
    (hy : ∀ a, IsLeftRegular (p.val : Y.obj a))
    (h : QuasiIso ((alternatingFibre p).map f)) :
    IsIso ((FiniteFixed.derivedReduction p.val).map (Choices.induced φ ψ f hf)) := by
  have hs : cochains.map φ ≫ cochains.map f = cochains.map f ≫ cochains.map ψ := by
    rw [← Functor.map_comp, hf, Functor.map_comp]
  have h₁ := quasiIso_fixedToFibre p φ hφ hx
  have h₂ := quasiIso_fixedToFibre p ψ hψ hy
  have h₃ : QuasiIso (finiteMap (cochains.map φ) (cochains.map ψ) (cochains.map f) hs p.val ≫
      fixedToFibre p ψ hψ) := by
    rw [fixedToFibre_naturality p φ hφ ψ hψ f hf]
    infer_instance
  have h₄ := quasiIso_of_comp_right
    (finiteMap (cochains.map φ) (cochains.map ψ) (cochains.map f) hs p.val)
    (fixedToFibre p ψ hψ)
  rw [Choices.induced_eq φ ψ f hf hs]
  exact invert_lift p.val _ ((quasiIso_fixedMap_iff _ _ _ hs p.val).mp h₄)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
