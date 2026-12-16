module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Orbit
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ArtinSchreier

/-! Complete II.3.8.4.1. A strict comparison of the relative Laurent
diagram with the punctured completed perfection of the integral diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory TauCeti PrimeComparison ArtinSchreier

universe u
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R}
    {e : T} (E : RelativeLaurent D e)

local notation "X" => RelativeCech.rings D ⋙ perfectOpen p e

/-- The pointwise ring map is defined by localization at the entire
Frobenius orbit, with no transversality required. -/
public def compareAt (a : SimplexCategory) : (E.rings.obj a) →+* (X).obj a := by
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  exact IsLocalization.lift (M := orbit p e (D.rings.obj a)) (orbit_units p e (D.rings.obj a))

/-- Its value on sections before localization. -/
public theorem compareAt_loc (a : SimplexCategory) (x : (D.rings.obj a)) :
    compareAt E a (E.loc a x) = toOpen p e (D.rings.obj a) x := by
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  exact IsLocalization.lift_eq (S := (E.rings.obj a)) (orbit_units p e (D.rings.obj a)) x

private theorem compareAt_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    E.rings.map θ ≫ CommRingCat.ofHom (compareAt E b) =
      CommRingCat.ofHom (compareAt E a) ≫ (X).map θ := by
  let := (E.loc a).toAlgebra
  have : IsLocalization (orbit p e (D.rings.obj a)) (E.rings.obj a) := E.localizes a
  apply CommRingCat.hom_ext
  refine IsLocalization.ringHom_ext (S := (E.rings.obj a)) (orbit p e (D.rings.obj a)) (RingHom.ext fun x => ?_)
  change compareAt E b ((E.rings.map θ).hom (E.loc a x)) =
    ((perfectOpen p e).map (D.rings.map θ)).hom (compareAt E a (E.loc a x))
  rw [E.natural, compareAt_loc, compareAt_loc, toOpen_map]

/-- All simplex operators commute with the comparison before totalization. -/
public def toCompleted : E.rings ⟶ (X) where
  app a := CommRingCat.ofHom (compareAt E a)
  naturality _ _ θ := compareAt_natural E θ

/-- Components on the chosen Laurent sections. -/
public theorem toCompleted_loc (a : SimplexCategory) (x : D.rings.obj a) :
    ((toCompleted E).app a).hom (E.loc a x) = toOpen p e (D.rings.obj a) x :=
  compareAt_loc E a x

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
