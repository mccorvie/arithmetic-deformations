module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.ArtinSchreier

/-! Complete II.3.8.4.1. Identification with the small étale cohomology
of the reduced Laurent open. This comparison stays in characteristic p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open AlgebraicGeometry CategoryTheory CochainComplex PrimeComparison ArtinSchreier
open EtaleCoefficients TauCeti
attribute [local instance] HasDerivedCategory.standard
universe u

/-- The ordinary Artin–Schreier complex of the reduced ring computes
its étale sections in the universe used for the affine comparison. -/
public def reducedEtaleIso (p : Nat.Primes) (S : CommRingCat.{u}) :
    value (Spec ((modPrime p).obj S)) p.val ≅
      FiniteFixed.lift.{u}.obj (artinSchreier p S) := by
  let Y := Spec ((modPrime p).obj S)
  let I := coefficientResolution Y p.val
  let t := identityTerminal Y
  let i := affineUliftIso ((modPrime p).obj S) p.property (prime_zero p S) I _ t
  have h : (singleFunctor _ 0).map
      (oneSubFrobenius ((modPrime p).obj S) p.property (prime_zero p S)) =
      𝟙 _ - singleGroup.map ((absoluteFrobenius p).app S) := by
    rw [oneSubFrobenius, Functor.map_sub, CategoryTheory.Functor.map_id]
    rfl
  rw [h] at i
  exact (modelIso I t).symm ≪≫ i

/-- The two-row model for a constant ring also computes those same
sections, by inclusion of the single column of the étale resolution. -/
public def totalEtaleIso (p : Nat.Primes) (S : CommRingCat.{u}) :
    value (Spec ((modPrime p).obj S)) p.val ≅
      DerivedCategory.Q.obj ((etaleTotal p).obj ((Functor.const _).obj S)) := by
  have := quasiIso_columnMap p S
  exact sectionColumnIso p S ≪≫ DerivedCategory.Q.mapIso ((liftedColumnIso p).app S) ≪≫
    asIso (DerivedCategory.Q.map (columnMap p S))

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For the base affine,
the mod-p fixed cohomology on every presentation equals the small étale
cohomology of Spec(E/p) with 𝔽p coefficients. -/
public def modPEtaleIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    FiniteFixed.lift.{u}.obj
      (finiteFixedPoints (cochains.obj L.rings) (cochains.map L.frob) p.val) ≅
    value (Spec (CommRingCat.of (E ⧸ Ideal.span {(p.val : E)}))) p.val :=
  modPIso P E L he hb perf ≪≫ (reducedEtaleIso p (CommRingCat.of E)).symm

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
