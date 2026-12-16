module

public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Natural
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePDTower
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Reduction

/-! Change of precision on the affine chart comparison. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalization G) (C : DiagonalChart f)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "D" n:arg => ordinaryPDAlgebra C n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (DiagonalChart.pdEnvelope C n))

open AlgebraicTopology HomologicalComplex

variable [Smooth f] {n m : ℕ}
local notation:max "s" h:arg => Ideal.Quotient.factorPow (pI S) h
local notation "L" => TensorProduct A₀ S (sections C)
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "uL" => principalCochainUnit (p.val : S) ΩL
local notation:max "F" k:arg => ModuleCat.extendScalars (red k)
local notation:max "extC" k:arg => Functor.mapHomologicalComplex (F k) (ComplexShape.up ℕ)
local notation "H" => Functor.obj (Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)) ΩL

/-- On an arbitrary divided-power class, comparison followed by reduction of
the ordinary de Rham complex is comparison applied to the reduced class. -/
public theorem affineComparison_reduction (h : n ≤ m) (i : ℕ)
    (x : (finitePDQuotientDiagram p N f m).obj (C, ⦋i⦌)) :
    letI := (ρ).toAlgebra
    (moduleExtensionStep (red m) (s h)).app ((ΩL).X i) ((affineComparison p N C m).f i x) =
      (affineComparison p N C n).f i ((pdReduction p f N h).app (C, ⦋i⦌) x) := by
  let := (ρ).toAlgebra
  have hu : IsIso ((extC n).map uL) := completed_reduction (p.val : S) n ΩL
  have hj : IsIso (((extC n).map uL).f i) := by infer_instance
  apply (ConcreteCategory.bijective_of_isIso (((extC n).map uL).f i)).1
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  erw [pdReduction_apply p f N h (C, ⦋i⦌)]
  have h₁ := ConcreteCategory.congr_hom
    ((moduleExtensionStep (red m) (s h)).naturality ((uL).f i))
    ((affineComparison p N C m).f i (Ideal.Quotient.mk _ z))
  exact h₁.symm.trans ((congrArg ((moduleExtensionStep (red m) (s h)).app ((H).X i))
    (affineComparison_apply p N C m i z)).trans
      ((moduleExtensionStep_apply (red m) (s h) ((H).X i) (completedValue p N C i z)).trans
        (affineComparison_apply p N C n i z).symm))


local notation:max "U" h:arg => ModuleCat.restrictScalars (s h)
local notation:max "rs" h:arg => Functor.mapHomologicalComplex (U h) (ComplexShape.up ℕ)

/-- Reduction on the cosimplicial PD quotient, followed by the additive
comparison between scalar restriction and the alternating complex. -/
@[expose] public def chartPDStep (h : n ≤ m) (f : X ⟶ Spec (CommRingCat.of A₀)) :
    chartPD p f N m ⟶ chartPD p f N n ⋙ rs h :=
  Functor.whiskerRight (Functor.curry.map (pdReduction p f N h)) (alternatingCofaceMapComplex _) ≫
    Functor.whiskerLeft (Functor.curry.obj (finitePDQuotientDiagram p N f n))
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso (U h)).inv

/-- Reduction on the ordinary de Rham cochains after base extension. -/
@[expose] public def chartFormsStep (h : n ≤ m) (f : X ⟶ Spec (CommRingCat.of A₀)) :
    chartForms p f m ⟶ chartForms p f n ⋙ rs h :=
  Functor.whiskerLeft (sForms p f) ((moduleExtensionStep (red m) (s h)).mapHomologicalComplex _)


/-- The comparison on the full category of affine charts commutes with
change of precision, before taking derived sections. -/
public theorem chartComparison_reduction (h : n ≤ m) :
    chartPDStep p N h f ≫ Functor.whiskerRight (chartComparison p N f n) (rs h) =
      chartComparison p N f m ≫ chartFormsStep p h f := by
  refine NatTrans.ext (funext fun E => ?_)
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  exact (affineComparison_reduction p N E h i x).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
