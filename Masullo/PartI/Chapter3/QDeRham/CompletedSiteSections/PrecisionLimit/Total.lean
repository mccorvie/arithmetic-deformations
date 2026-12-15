module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Milnor
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Core
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellNatural
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellUnit
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAssoc
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAug

/-! The integral algebra functor of ADII v1 §7.2, retaining its action on
cosimplicial diagrams of arbitrary ℐ-algebras, as needed to test coherent
cones from unbounded complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision

open CategoryTheory Weighted Masullo.ADII.Affine

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Δ" => SimplexCategory
local notation "oneI" => FintypeCat.of (Fin 1)

/-- The data from the cell construction used to resolve a tower. The last
test concerns the underlying map, so the simplex weight suffices there. -/
structure IntegralTotal where
  S : (Δ ⥤ IAlgebra) ⥤ IAlgebra
  η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ S
  weak_unit (A : IAlgebra) : weakEquivalences (η.app A)
  invariant : diagramEquivalences weakEquivalences Δ ≤ weakEquivalences.inverseImage S
  detect {X Y : Δ ⥤ IAlgebra} (f : X ⟶ Y) :
    weakEquivalences (S.map f) ↔
      QuasiIso ((total (simplexChains Sh)).map (Functor.whiskerRight f underlying))

section

-- Retain the component formula of the comparison at the singleton.
private def unitMap (E : WeightDiagram (CommRingCat.of Sh))
    (ops : E.toSimplexWeights.Operations) (hO : E.PreservesConstants ops) :
    𝟭 (ChainAlgebra (CommRingCat.of Sh)) ⟶ Functor.const Δ ⋙ E.toSimplexWeights.functor ops where
  app A := {
    app I := E.constantLevel A I
    natural u := E.constantLevel_rename A u
    unit := hO.unit A
    mul := hO.mul A }
  naturality A B f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (E.ε I)).naturality (f.app I)

private theorem of_operations (E : WeightDiagram (CommRingCat.of Sh))
    (ops : E.toSimplexWeights.Operations) (hO : E.PreservesConstants ops) :
    Nonempty IntegralTotal := by
  let e₀ : presentation.functor ⋙ Functor.const Δ ≅
      Functor.const Δ ⋙ (Functor.whiskeringRight Δ _ _).obj presentation.functor :=
    NatIso.ofComponents (fun A => (Functor.constComp Δ A presentation.functor).symm)
      (by
        intro A B f
        apply NatTrans.ext
        funext a
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let F₀ := E.toSimplexWeights.functor ops ⋙ presentation.inverse
  let e₁ := Functor.isoWhiskerRight e₀ F₀
  let η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ E.toSimplexWeights.integral ops :=
    presentation.unitIso.hom ≫ Functor.whiskerRight
      (Functor.whiskerLeft presentation.functor (unitMap E ops hO)) presentation.inverse ≫ e₁.hom
  refine ⟨⟨_, η, ?_, ?_, ?_⟩⟩
  · intro A
    let F := ChainAlgebra.evaluation (CommRingCat.of Sh)
    let f := (unitMap E ops hO).app (presentation.functor.obj A)
    change QuasiIso (underlying.map (presentation.unitIso.hom.app A ≫
      presentation.inverse.map f ≫ e₁.hom.app A))
    rw [Functor.map_comp, quasiIso_iff_comp_left, Functor.map_comp, quasiIso_iff_comp_right]
    let e := Functor.isoWhiskerRight presentation.counitIso F
    apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _)
      (e.hom.naturality f).symm)).mpr
    exact E.quasiIso_constantLevel (presentation.functor.obj A) oneI ⟨0⟩
  · intro X Y f hf
    exact (E.toSimplexWeights.integral_weak_iff ops f).mpr
      (E.toSimplexWeights.invariant _ (fun n => hf n))
  · intro X Y f
    exact (E.toSimplexWeights.integral_weak_iff ops f).trans
      (E.quasiIso_map_iff oneI ⟨0⟩ _)

private theorem of_products (E : WeightDiagram (CommRingCat.of Sh)) (P : E.Products)
    (hn : P.Compatible) (hu : P.Unital) (hc : P.Symmetric) (ha : P.Associative)
    (hK : ∀ I, (E.K I).IsStrictlyLE 0) (he : P.Augmented) :
    Nonempty IntegralTotal :=
  of_operations E _ (P.preservesConstants hn hu hc ha hK he)

end

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The augmented cell weights construct
the total functor and the singleton detection criterion simultaneously. -/
theorem integralTotal_exists : Nonempty IntegralTotal := by
  let B := CommRingCat.of Sh
  let o : Cell.Orders := fun I => by
    letI : Fintype I := FintypeCat.fintype
    exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P := Cell.products B o
  refine of_products (Cell.diagram B o) P
    (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_) (P.symmetric_iff.mpr ?_)
    (P.associative_iff.mpr ?_) (Cell.diagram_bounded B o) (P.augmented_iff.mpr ?_)
  · exact fun {_ _ _ _} => Cell.products_compatible_apply B o
  · exact Cell.products_unital_explicit B o
  · exact Cell.products_symmetric B o
  · exact Cell.products_associative B o
  · exact Cell.products_augmented B o

end Masullo.ADII.Higher.IAlgebra.Precision
