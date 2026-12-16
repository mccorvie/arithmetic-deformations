module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTest
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueResult

/-! Complete II.3.8.4.1. Every perfect marked test admits a single covering
refinement on which the comparison is a mod-p equivalence. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory TauCeti Reflection Generic LiftConstants PrimeComparison
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

private theorem closed_cover (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫) :
    ∃ (Y : 𝒫) (f : X ⟶ Y), IsArcAt p.val ((perfectResidue p R).map f).hom ∧
      _root_.IsAbsolutelyIntegrallyClosed
        (Localization.Away (p.val : ((perfectResidue p R).obj Y))) := by
  cases subsingleton_or_nontrivial (Localization.Away (p.val : ((perfectResidue p R).obj X))) with
  | inl h =>
    refine ⟨X, 𝟙 X, ?_, isAbsolutelyIntegrallyClosed_of_exists_root
      (fun _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩)⟩
    rw [CategoryTheory.Functor.map_id]
    exact IsArcAt.equiv p.val (RingEquiv.refl ((perfectResidue p R).obj X))
  | inr h =>
    obtain ⟨Y, f, hf, hY, _⟩ := refine_test P he hp X
    exact ⟨Y, f, hf, Acyclic.away_aic hY _⟩

/-- Check the canonical lift on a covering refinement, including the case
in which the localization away from p is the zero ring. -/
public theorem on_cover (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫) :
    ∃ (Y : 𝒫) (f : X ⟶ Y), IsArcAt p.val ((perfectResidue p R).map f).hom ∧
      QuasiIso ((FiniteFixed.reduction p.val).map
        (HomologicalComplex.extendMap ((genericLift he).app Y) ComplexShape.embeddingUpNat)) := by
  obtain ⟨Y, f, hf, hy⟩ := closed_cover P he hp X
  refine ⟨Y, f, hf, on_test he Y ?_⟩
  intro S W U i hi
  have : IsAdicComplete (Ideal.span {(p.val : S)}) S := (Sharp.test he Y).complete
  obtain ⟨w, _⟩ := Big.punctured_complete p.val S
  have ha := isAbsolutelyIntegrallyClosed_of_surjective w.toRingHom w.surjective hy
  rw [Big.punctured_obj] at ha
  exact Acyclic.value_spec ha p.val i hi.ne'


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
