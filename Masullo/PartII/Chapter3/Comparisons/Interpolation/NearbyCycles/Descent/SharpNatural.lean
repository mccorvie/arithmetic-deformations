module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpTests
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpClopens

/-! Complete II.3.8.4.1. The two generic ring diagrams on perfect
tests and the multiplicative square relating them. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti CategoryTheory Coherent Reflection
universe u

/-- The reduction of rings modulo p as a functor. -/
@[expose] public def modFunctor (p : ℕ) : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := CommRingCat.of (ModP A p)
  map f := CommRingCat.ofHom (modMap p f.hom)
  map_id X := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)
variable (p R)

/-- Laurent reduction of the perfect tests. -/
@[expose] public def tilt (e : T) : 𝒫 ⥤ CommRingCat.{u} :=
  (tests p R).ι ⋙ coefficients p R e ⋙ modFunctor p.val

/-- The generic rings of the same tests, after completing the residues. -/
@[expose] public def untilt : 𝒫 ⥤ CommRingCat.{u} :=
  Generic.perfectResidue p R ⋙ Big.punctured p.val

variable {p R} {e : T}

/-- The two different routes out of a Laurent reduction give the same
multiplicative map on every refinement of perfect tests. -/
public theorem test_natural (he : H = Ideal.span {e}) {X Y : 𝒫} (f : X ⟶ Y)
    (z : (tilt p R e).obj X) :
    ((untilt p R).map f).hom ((test he X).generic z) =
      (test he Y).generic (((tilt p R e).map f).hom z) := by
  apply generic_natural (test he X) (test he Y) (Completed.orbit p e X.obj.ring)
    f.hom.val.hom.toRingHom ((Generic.perfectResidue p R).map f).hom
    ((coefficients p R e).map f.hom).hom ((untilt p R).map f).hom
  · intro x
    rfl
  · intro x
    exact Choices.changeRing_loc X.obj.point Y.obj.point e f.hom.val x
  · intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((Big.toPunctured p.val).naturality ((Generic.perfectResidue p R).map f)).symm) x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
