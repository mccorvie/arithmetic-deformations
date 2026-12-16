module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedDense
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! Complete II.3.8.4.1. Identify abelian sheaves on the marked tests with
abelian sheaves on the affine arc site over the original base. -/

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

/-- The equivalence induced by restriction along the residue functor. -/
@[expose] public def equiv (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    Sheaf J AddCommGrpCat.{u+1} ≌ Sheaf K AddCommGrpCat.{u+1} := by
  have := dense (B := B) P hp
  exact Functor.IsDenseSubsite.sheafEquiv J K G AddCommGrpCat.{u+1}

/-- Sheafify after restriction or restrict after sheafification. -/
public def commute (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (G).op ⋙ presheafToSheaf J _ ≅
      presheafToSheaf K _ ⋙ (equiv (B := B) P hp).inverse := by
  have := dense (B := B) P hp
  exact Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G AddCommGrpCat.{u+1}


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
