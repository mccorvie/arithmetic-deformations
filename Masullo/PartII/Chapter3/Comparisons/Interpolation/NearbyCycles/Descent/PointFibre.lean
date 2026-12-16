module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointLift

/-! Complete II.3.8.4.1. Residue maps into a realized point
form a representable functor on the perfect tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable {A : Type u} [CommRing A] {ρ : R →+* A} {Y : (tests p R).FullSubcategory}
  {w : (perfectResidue p R).obj Y ≃+* A}

/-- Points of a test over the specified point of R. -/
@[expose] public def Fibre (ρ : R →+* A) (X : 𝒫) :=
  {g : (perfectResidue p R).obj X →+* A // g.comp ((perfectMarking p R).app X).hom = ρ}

/-- Pull back a point along a refinement. -/
@[expose] public def pull {X Z : 𝒫} (f : X ⟶ Z) (g : Fibre ρ Z) : Fibre ρ X := by
  have hh := (perfectMarking p R).naturality f
  change 𝟙 _ ≫ _ = _ at hh
  rw [Category.id_comp] at hh
  refine ⟨g.val.comp ((perfectResidue p R).map f).hom, ?_⟩
  rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, ← hh]
  exact g.property

/-- Evaluating at the residue point gives every marked map exactly once. -/
@[expose] public def Realizes.equiv (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫) :
    (X ⟶ Y) ≃ Fibre ρ X where
  toFun f := ⟨_, h.over f⟩
  invFun g := (h.unique hp g.val g.property).choose
  left_inv f := (h.unique hp _ (h.over f)).choose_spec.2 f rfl |>.symm
  right_inv g := Subtype.ext (h.unique hp g.val g.property).choose_spec.1

/-- Under this equivalence restriction acts by precomposition. -/
public theorem Realizes.equiv_pre (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {X Z : 𝒫} (f : X ⟶ Z) (g : Z ⟶ Y) :
    h.equiv hp X (f ≫ g) = pull f (h.equiv hp Z g) := by
  apply Subtype.ext
  change w.toRingHom.comp ((perfectResidue p R).map (f ≫ g)).hom = _
  rw [Functor.map_comp]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
