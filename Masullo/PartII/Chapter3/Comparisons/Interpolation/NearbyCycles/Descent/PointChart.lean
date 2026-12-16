module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRestriction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestChart

/-! Complete II.3.8.4.1. The perfected diagram represents
tuples of lifts on perfect tests, compatibly with all simplex maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable {e : T}

/-- Universal property of the reflected chart. -/
@[expose] public def classify (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (Y : 𝒫) (a : SimplexCategory) :
    (Fin (a.len+1) → (vertices D).obj Y.obj) ≃ ((terms he D).obj a ⟶ Y) :=
  (represent D a Y.obj).symm.trans
    ((adjunction (p := p) R he).homEquiv ((chart D).obj a) Y).symm

/-- The classification is compatible with faces and degeneracies. -/
public theorem classify_pre (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (Y : 𝒫) {a b : SimplexCategory} (θ : a ⟶ b)
    (v : Fin (b.len+1) → (vertices D).obj Y.obj) :
    classify he D Y a (v ∘ θ.toOrderHom) = (terms he D).map θ ≫ classify he D Y b v := by
  refine (congrArg ((adjunction (p := p) R he).homEquiv ((chart D).obj a) Y).symm
    (represent_pre D θ Y.obj v).symm).trans ?_
  exact (adjunction (p := p) R he).homEquiv_naturality_left_symm ((chart D).map θ)
    ((represent D b Y.obj).symm v)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
