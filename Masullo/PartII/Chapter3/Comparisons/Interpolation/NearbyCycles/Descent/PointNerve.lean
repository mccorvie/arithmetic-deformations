module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PointTuples

/-! Complete II.3.8.4.1. On points the residue diagram is the
Čech nerve of its own degree-zero term. No choices of lifts occur in
the map to vertices. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

open scoped Simplicial

variable {A : Type u} [CommRing A] {ρ : R →+* A} {Y : (tests p R).FullSubcategory}
  {w : (perfectResidue p R).obj Y ≃+* A}
variable {e : T}

/-- Restrict a residue point to all its vertices. -/
@[expose] public def toVertices (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (ρ : R →+* A) (a : SimplexCategory)
    (z : Fibre ρ ((terms he D).obj a)) :
    Fin (a.len+1) → Fibre ρ ((terms he D).obj ⦋0⦌) :=
  fun i ↦ pull ((terms he D).map (SimplexCategory.const ⦋0⦌ a i)) z

/-- The canonical map to degree-zero points is bijective. -/
public theorem Realizes.bijective (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (h : Realizes ρ Y w)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (a : SimplexCategory) :
    Function.Bijective (toVertices he D ρ a) := by
  let s := ((Equiv.funUnique (Fin 1) ((vertices D).obj Y.obj)).symm.trans
    (h.tuples he D hp ⦋0⦌))
  let u := (h.tuples he D hp a).symm.trans (Equiv.arrowCongr (Equiv.refl (Fin (a.len+1))) s)
  have eq : toVertices he D ρ a = u := by
    funext z i
    obtain ⟨v, rfl⟩ := (h.tuples he D hp a).surjective z
    change _ = s ((h.tuples he D hp a).symm (h.tuples he D hp a v) i)
    rw [Equiv.symm_apply_apply]
    exact (h.tuples_pre he D hp (SimplexCategory.const ⦋0⦌ a i) v).symm
  exact eq.symm ▸ u.bijective

/-- A simplex operator acts on the corresponding family of actual
degree-zero points by its underlying monotone map. -/
public theorem toVertices_pre (he : H = Ideal.span {e}) (D : RelativeCech p R)
    {a b : SimplexCategory} (θ : a ⟶ b)
    (z : Fibre ρ ((terms he D).obj b)) :
    toVertices he D ρ a (pull ((terms he D).map θ) z) =
      toVertices he D ρ b z ∘ θ.toOrderHom := by
  funext i
  apply Subtype.ext
  change (z.val.comp ((perfectResidue p R).map ((terms he D).map θ)).hom).comp
    ((perfectResidue p R).map ((terms he D).map (SimplexCategory.const ⦋0⦌ a i))).hom = _
  rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp,
    ← Functor.map_comp, SimplexCategory.const_comp]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
