module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryDerived

/-! Complete II.3.8.4.1. Reduction of the fixed side of the marked-site
comparison to recovery of individual Laurent coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology PrimeComparison
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)

open Generic HomologicalComplex DerivedCategory LiftConstants
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough

/-- The completed Laurent coefficient presheaf on all perfect marked tests. -/
@[expose] public def coefficients (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (R : CommAlgCat.{u} (T ⧸ H)) (e : T) :
    (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  laurentDiagram p R e ⋙ groups p.val

variable (I : InjectiveResolution
    ((presheafToSheaf (testTopology p R) _).obj (coefficients p R e)))

/-- The outstanding affine recovery test is on the completed additive
coefficient alone, without a Frobenius endomorphism or a totalization. -/
@[expose] public def recovers (a : SimplexCategory) : Prop :=
  QuasiIso ((ArcResolution.modCoefficients p.val).map ((recover (testTopology p R)
    (coefficients p R e) I (simplices he D)).app a))

/-- Recovering the completed Laurent coefficient modulo p on the
perfected Čech terms suffices for the right input of the presentation.
No compatibility choices are needed for the individual equivalences. -/
public theorem common (h : ∀ a, recovers he D I a) :
    Nonempty (CommonTarget p.val
      (Q.obj (completedFixed p (Reflection.action he D))) (ResidueFibre.fixed p R e)) := by
  let F := presheafToSheaf (testTopology p R) AddCommGrpCat.{u+1}
  let φ : coefficients p R e ⟶ coefficients p R e :=
    Functor.whiskerRight (testAction p R e) (groups p.val)
  let v : InjectiveResolution.Hom I I (F.map φ) :=
    ⟨InjectiveResolution.desc (F.map φ) I I,
      congrArg (fun a ↦ a.f 0) (InjectiveResolution.desc_commutes (F.map φ) I I)⟩
  obtain ⟨w⟩ := span he D (coefficients p R e) I φ v p.val p.property.ne_zero h
  let i := resolutionFibre F (ResidueFibre.sections p R) φ I v
    (integralSequence p R e).f (integralSequence p R e).zero
  exact ⟨w.post i⟩

/-- A choice of injective resolution always exists in the required universe. -/
public theorem of_recovery
    (h : ∀ (J : InjectiveResolution ((presheafToSheaf (testTopology p R) _).obj
      (coefficients p R e))) (a : SimplexCategory), recovers he D J a) :
    Nonempty (CommonTarget p.val
      (Q.obj (completedFixed p (Reflection.action he D))) (ResidueFibre.fixed p R e)) :=
  common he D (InjectiveResolution.of _) (h _)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
