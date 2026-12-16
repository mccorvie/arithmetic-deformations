module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointFibre
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointChart

/-! Complete II.3.8.4.1. The perfected residue diagram is the
nerve of the choices of a lift on integral perfectoid points. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable {A : Type u} [CommRing A] {ρ : R →+* A} {Y : (tests p R).FullSubcategory}
  {w : (perfectResidue p R).obj Y ≃+* A}
variable {e : T}

/-- A point of the residue of the reflected chart is a tuple of lifts. -/
@[expose] public def Realizes.tuples (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (a : SimplexCategory) :
    (Fin (a.len+1) → (vertices D).obj Y.obj) ≃ Fibre ρ ((terms he D).obj a) :=
  (classify he D Y a).trans (h.equiv hp _)

/-- All simplex operators simply reindex the tuple. -/
public theorem Realizes.tuples_pre (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {a b : SimplexCategory} (θ : a ⟶ b) (v : Fin (b.len+1) → (vertices D).obj Y.obj) :
    h.tuples he D hp a (v ∘ θ.toOrderHom) =
      pull ((terms he D).map θ) (h.tuples he D hp b v) := by
  refine (congrArg (h.equiv hp _) (classify_pre he D Y θ v)).trans ?_
  exact h.equiv_pre hp ((terms he D).map θ) (classify he D Y b v)

/-- A tuple of constant choices supplies a point in each simplex degree. -/
public theorem Realizes.nonempty (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (a : SimplexCategory) :
    Nonempty (Fibre ρ ((terms he D).obj a)) := by
  obtain ⟨v⟩ := nonempty_vertices D Y.obj
  exact ⟨h.tuples he D hp a (fun _ ↦ v)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
