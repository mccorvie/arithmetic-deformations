module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Words
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Reduction

/-!
ADIV §5.3, pp. 30–31. Naturality of the finite comparison in the entire
category of affine charts, with no choice of a common system of generators.
-/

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

section Diagrams

variable (f)

/-- Rings of affine chart sections, including all refinement maps. -/
@[expose] public def chartRings : DiagonalChart f ⥤ CommAlgCat.{u} A₀ where
  obj := sections
  map {U V} g := CommAlgCat.ofHom (X := sections U) (Y := sections V) (restriction g)
  map_id U := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op U.U)) x
  map_comp {U V W} g h := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    exact ConcreteCategory.congr_hom (X.presheaf.map_comp
      (homOfLE (show U.Refines V from leOfHom g).subset).op
      (homOfLE (show V.Refines W from leOfHom h).subset).op) x

/-- De Rham cochains over the completed base ring S before scalar reduction. -/
@[expose] public def sForms : DiagonalChart f ⥤ CochainComplex (ModuleCat.{u} S) ℕ :=
  letI := (ρ).toAlgebra
  chartRings f ⋙ tensorFunctor A₀ S ⋙ formsFunctor S

variable (m : ℕ)

/-- The diagram of finite PD cochains over all charts. -/
@[expose] public def chartPD : DiagonalChart f ⥤ CochainComplex (ModuleCat.{u} (R m)) ℕ :=
  Functor.curry.obj (finitePDQuotientDiagram p N f m) ⋙ alternatingCofaceMapComplex _

/-- De Rham cochains reduced termwise over all charts. -/
@[expose] public def chartForms : DiagonalChart f ⥤ CochainComplex (ModuleCat.{u} (R m)) ℕ :=
  sForms p f ⋙ (ModuleCat.extendScalars (red m)).mapHomologicalComplex (.up ℕ)

end Diagrams

variable {C} {C' : DiagonalChart f} (g : C ⟶ C') [Smooth f] (m : ℕ)

local notation "P" => finitePDQuotientDiagram p N f m
local notation "F" => ModuleCat.extendScalars (red m)
local notation "extC" => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "L" => TensorProduct A₀ S (sections C)
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "uL" => principalCochainUnit (p.val : S) ΩL
local notation:max "mkD" n:arg => Ideal.Quotient.mk (pI (D n) ^ m)
local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj (red m))
local notation "H" => Functor.obj hat ΩL

local notation "φ" => CategoryTheory.Functor.map (sForms p f) g
local notation "Y" => Functor.obj (sForms p f) C'
local notation "Z" => Functor.obj hat Y
local notation "ψ" => CategoryTheory.Functor.map hat φ
local notation "v" => principalCochainUnit (p.val : S) Y

/-- Naturality on arbitrary divided powers before reduction. -/
public theorem completedValue_natural (n : ℕ) (x : D n) :
    completedValue p N C' n (ordinaryPDMap (leOfHom g) (𝟙 ⦋n⦌) x) =
      (ψ).f n (completedValue p N C n x) := by
  let := (ρ).toAlgebra
  have hreg (k : ℕ) (hk : k ≠ 0) : Function.Injective (fun z : (Z).X n => k • z) := by
    intro x y h
    apply (show IsSMulRegular ((Z).X n) (k : S) from
      crystallineCompletedForms_regular N (chart N C') n k hk)
    simpa only [Nat.cast_smul_eq_nsmul] using h
  refine word_ext C hreg
    (g := (completedValue p N C' n).comp
      (ordinaryPDMap (leOfHom g) (𝟙 ⦋n⦌)).toAddMonoidHom)
    (h := ((ψ).f n).hom.toAddMonoidHom.comp (completedValue p N C n)) ?_ x
  intro a
  obtain ⟨b,hb,he⟩ := restrict_word g a
  refine (congrArg (completedValue p N C' n) hb).trans ((completedValue_word p N C' b).trans ?_)
  refine Eq.trans ?_ (congrArg ((ψ).f n) (completedValue_word p N C a)).symm
  let t := fun i => (1 : S) ⊗ₜ[A₀] evaluate C (a i)
  let r : L →ₐ[S] (S ⊗[A₀] (sections C')) :=
    Algebra.TensorProduct.map (AlgHom.id S S) (restriction g)
  refine Eq.trans ?_ (AdicCompletion.map_of (pI S) ((φ).f n).hom (wedge S t)).symm
  refine congrArg (AdicCompletion.of (pI S) ((Y).X n)) (Eq.trans ?_ (formsMap_wedge r t).symm)
  exact congrArg (fun z : Fin (n+1) → S ⊗[A₀] sections C' => wedge S z) (funext fun i => congrArg
    (fun z : sections C' => (1 : S) ⊗ₜ[A₀] z) (he i))

private theorem unit_natural {U U' : CochainComplex (ModuleCat.{u} S) ℕ} (w : U ⟶ U') :
    w ≫ principalCochainUnit (p.val : S) U' =
      principalCochainUnit (p.val : S) U ≫ (hat).map w := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (AdicCompletion.map_of (pI S) (w.f n).hom x).symm

/-- Both sides of the comparison have the prescribed restriction maps. -/
public theorem affineComparison_naturality :
    (chartPD p f N m).map g ≫ affineComparison p N C' m =
      affineComparison p N C m ≫ (chartForms p f m).map g := by
  let := (ρ).toAlgebra
  have hu : IsIso ((extC).map v) := completed_reduction (p.val : S) m Y
  apply (cancel_mono ((extC).map v)).mp
  have h : (chartForms p f m).map g ≫ (extC).map v = (extC).map uL ≫ (extC).map ψ :=
    ((extC).map_comp φ v).symm.trans ((congrArg (extC).map (unit_natural p φ)).trans
      ((extC).map_comp uL ψ))
  erw [Category.assoc, Category.assoc, h]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (affineComparison_apply p N C' m n (ordinaryPDMap (leOfHom g) (𝟙 ⦋n⦌) z)).trans
    ((congrArg ((η).app ((Z).X n)) (completedValue_natural p N g n z)).trans
      (congrArg ((F).map ((ψ).f n)) (affineComparison_apply p N C m n z)).symm)

/-- The finite comparison, as a single map on the chart category. -/
@[expose] public def chartComparison (f : X ⟶ Spec (CommRingCat.of A₀)) [Smooth f] (m : ℕ) :
    chartPD p f N m ⟶ chartForms p f m where
  app U := affineComparison p N U m
  naturality _ _ h := affineComparison_naturality p N h m

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
