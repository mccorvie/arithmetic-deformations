module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcModel

/-! Complete II.3.8.4.1. The canonical comparison from integral
generic cochains to derived arc sections and the square of descent maps. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open HomologicalComplex Generic Points PrimeComparison
attribute [local instance] AffineCris.cochainSigns

variable {q : ℕ} {I : CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℕ}

/-- Unit for the entire integral presheaf complex followed by the
map to the chosen injective complex. -/
@[expose] public def unit (t : sheaves q ⟶ I) :
    presheaves q ⟶ ((sheafToPresheaf _ _).mapHomologicalComplex _).obj I :=
  (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (topology q) AddCommGrpCat.{u+1}).unit _).app (presheaves q) ≫
    ((sheafToPresheaf _ _).mapHomologicalComplex _).map t

/-- Restriction of this map to each affine, natural for every ring map. -/
@[expose] public def recovery (t : sheaves q ⟶ I) : Generic.cochains q ⟶ sections I :=
  Functor.whiskerLeft (opOp _) (complexOfFunctorsToFunctorToComplex.map (unit t))

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
  {J : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- The descent square commutes before deriving or reducing. -/
public theorem square (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (t : sheaves p.val ⟶ J) :
    totalAugmentation (Generic.augmentation he D) ≫
      (totalCochains _).map (Functor.whiskerLeft (rings he D) (recovery t)) =
    (recovery t).app (CommRingCat.of R) ≫ totalAugmentation (ArcResolution.augmentation P he D J) := by
  apply totalAugmentation_naturality
  exact NatTrans.ext (funext fun a ↦ (recovery t).naturality ((marks he D).app a))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
