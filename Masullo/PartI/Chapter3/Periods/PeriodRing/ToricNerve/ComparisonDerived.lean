module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Derived
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Regular
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Scalars
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodNormalization
import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope

/-! Complete I.3.5.3.1, p. 102. The derived completed extension of the
finite Taylor prime factors is the normalized period q-PD nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory Limits ModuleCat Hab.PeriodNormalization
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable (p : Nat.Primes)
local instance factDerived : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "I(" e ")" => Ideal.span {(p.val : Ainf), ξ(e)}
local notation "G(" e ")" => extendScalars (β(e))
local notation "K(" e ")" => Functor.mapHomologicalComplex G(e) (ComplexShape.up ℕ)
local notation "Q(" A ")" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat A)) DerivedCategory.Q
local notation "J(" e ")" => ![(p.val : Ainf), ξ(e)]

/-- Paper: Complete I.3.5.3.1, p. 102, lines 7946–7950. The comparison
of derived complexes on the prime and period nerves is natural in the
whole cosimplicial presentation. In particular this computes the
completed extension of the regular toric Čech–Alexander complexes. -/
def derivedComparison (hε : IsRootSystem p.val C ε) :
    ((primeCochains p ⋙ Q(Dp)) ⋙ (totalDerivedExtensionScalars.{0,0,0} β(hε)).functor) ⋙
        derivedCompletionFunctor Ainf J(hε) ≅
      periodCochains p C ε hε ⋙ Q(Ainf) := by
  have hf := PeriodEnvelope.padicBase_flat p C ε hε
  have : (extendScalars.{0,0,0} β(hε)).IsLeftAdjoint :=
    (extendRestrictScalarsAdj β(hε)).isLeftAdjoint
  have : PreservesBinaryBiproducts (extendScalars.{0,0,0} β(hε)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extendScalars.{0,0,0} β(hε)).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  let e := Functor.isoWhiskerLeft (primeCochains p) (nonnegativeExtensionIso β(hε) hf)
  let d := derivedTermwise (p.val : Ainf) ξ(hε) (primeCochains p ⋙ K(hε))
    (fun X n => regular_normalize _ _ G(hε) (X ⋙ prime p ⋙ modules Dp)
      (fun i => (term_regular p C ε hε (X.obj ⦋i⦌)).1) n)
    (fun X n => regular_normalize _ _ (G(hε) ⋙ complete I(hε)) (X ⋙ prime p ⋙ modules Dp)
      (fun i => (term_regular p C ε hε (X.obj ⦋i⦌)).2) n)
  exact Functor.isoWhiskerRight e (derivedCompletionFunctor Ainf J(hε)) ≪≫ d.choose ≪≫
    Functor.isoWhiskerRight (normalizedComparison p C ε hε) Q(Ainf)

end Masullo.ADII.Scholze.ToricNerve
