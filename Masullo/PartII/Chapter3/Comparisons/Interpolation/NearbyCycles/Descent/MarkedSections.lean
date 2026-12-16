module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedEquiv
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularSections
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-! Complete II.3.8.4.1. Global sections on the marked site correspond
to evaluation at the original affine on the slice site. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

open LiftConstants
local notation "G" => forget p B
local notation "J" => testTopology p B
local notation "K" => GrothendieckTopology.over (topology (Subtype.val p)) (op (CommRingCat.of B))

/-- The restriction of the constant sheaf on the slice is the constant
sheaf on the marked site, naturally in the group of coefficients. -/
public def constant (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    constantSheaf J AddCommGrpCat.{u+1} ≅
      constantSheaf K AddCommGrpCat.{u+1} ⋙ (equiv (B := B) P hp).inverse :=
  Functor.isoWhiskerLeft (Functor.const _) (commute (B := B) P hp)

/-- The global-section functor on the marked site is identified under
the equivalence by evaluating a sheaf on the identity of the base. -/
public def sectionsIso (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    ResidueFibre.sections p B ≅ (equiv (B := B) P hp).functor ⋙
      (sheafSections K AddCommGrpCat.{u+1}).obj (op (Over.mk (𝟙 (op (CommRingCat.of B))))) :=
  (constLimAdj.comp (sheafificationAdjunction J AddCommGrpCat.{u+1})).rightAdjointUniq
    (((constantSheafAdj K AddCommGrpCat.{u+1} Over.mkIdTerminal).comp
      (equiv (B := B) P hp).symm.toAdjunction).ofNatIsoLeft (constant (B := B) P hp).symm)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
