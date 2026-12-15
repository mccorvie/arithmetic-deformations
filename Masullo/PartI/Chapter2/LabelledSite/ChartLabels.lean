module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.AffineCharts
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FilteredRestriction
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FilteredAlgebra

/-! Removing finite choices of generators on affine étale charts.
The argument also applies when the chart category has parallel arrows. -/

public section
noncomputable section

namespace Masullo.ADII.Site.ChartLabels

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Affine Descent Higher Higher.IAlgebra

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. A chart in the direction of ring maps
with a finite generating set of its coordinate ring. -/
structure Label where
  chart : C
  generators : generatingSets (R.obj chart).obj

/-- Morphisms carry all the selected generators to selected generators.
The underlying arrow between charts is part of the data. -/
@[ext] structure Arrow (i j : Label R) where
  base : i.chart ⟶ j.chart
  labels : ∀ x ∈ i.generators.val, (R.map base).hom x ∈ j.generators.val

instance instCategoryLabel : SmallCategory (Label R) where
  Hom := Arrow R
  id i := ⟨𝟙 _, by rw [R.map_id]; exact fun _ h => h⟩
  comp f g := ⟨f.base ≫ g.base, by
    rw [R.map_comp]
    exact fun x h => g.labels _ (f.labels x h)⟩
  id_comp f := Arrow.ext (Category.id_comp _)
  comp_id f := Arrow.ext (Category.comp_id _)
  assoc f g h := Arrow.ext (Category.assoc _ _ _)

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. Forget the generating set. -/
@[expose] def projection : Label R ⥤ C where
  obj i := i.chart
  map f := f.base

variable {R} {U : C}

/-- The object over the chosen target with its identity arrow. -/
private def atTarget (G : generatingSets (R.obj U).obj) :
    CostructuredArrow (projection R) U :=
  CostructuredArrow.mk (S := projection R) (Y := (⟨U, G⟩ : Label R)) (T := U) (𝟙 U)

private def restrictLabels (a : CostructuredArrow (projection R) U)
    (G : generatingSets (R.obj U).obj)
    (h : ∀ x ∈ a.left.generators.val, (R.map a.hom).hom x ∈ G.val) :
    a ⟶ atTarget G :=
  CostructuredArrow.homMk (show Arrow R _ _ from ⟨a.hom, h⟩) (Category.comp_id _)

private theorem compare (a b : CostructuredArrow (projection R) U)
    (G : generatingSets (R.obj U).obj) :
    ∃ (V : generatingSets (R.obj U).obj)
      (f : a ⟶ atTarget V) (g : b ⟶ atTarget V),
        (projection R).map f.left = a.hom ∧ (projection R).map g.left = b.hom := by
  classical
  let r := (R.map a.hom).hom
  let s := (R.map b.hom).hom
  let V := G.val ∪ (a.left.generators.val.image r ∪ b.left.generators.val.image s)
  have hv : V ∈ generatingSets (R.obj U).obj :=
    top_unique (G.property.symm.trans_le
      (Algebra.adjoin_mono (show G.val ⊆ V from Finset.subset_union_left)))
  let H : generatingSets (R.obj U).obj := ⟨V, hv⟩
  refine ⟨H, restrictLabels a H ?_, restrictLabels b H ?_, rfl, rfl⟩
  · exact fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r h))
  · exact fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem s h))

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. A common enlargement at the target
compares pairs of charts. Parallel arrows are equalized there because their
composites are both the specified map to the target chart. -/
theorem filtered (R : C ⥤ smoothRings.FullSubcategory) (U : C) :
    IsFiltered (CostructuredArrow (projection R) U) := by
  obtain ⟨G⟩ := (generatingSets_filtered (R.obj U)).nonempty
  refine { nonempty := ⟨atTarget G⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro a b
    obtain ⟨V, f, g, -⟩ := compare a b G
    exact ⟨_, f, g, trivial⟩
  · intro a b f g
    obtain ⟨V, t, _, ht, _⟩ := compare b b G
    refine ⟨_, t, CostructuredArrow.hom_ext _ _ ?_⟩
    apply Arrow.ext
    change (projection R).map f.left ≫ (projection R).map t.left =
      (projection R).map g.left ≫ (projection R).map t.left
    rw [ht]
    exact f.w.trans g.w.symm

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. For any choice of diagram in the
strict algebra model, coherent cones can be computed after adding the
finite presentation labels. -/
theorem limit_iff (R : C ⥤ smoothRings.FullSubcategory) (D : C ⥤ IAlgebra) (A : IAlgebra) :
    IsHomotopyLimit weakEquivalences (projection R ⋙ D) A ↔
      IsHomotopyLimit weakEquivalences D A := by
  have : ∀ U, IsFiltered (CostructuredArrow (projection R) U) := filtered R
  have := IAlgebra.hasFilteredColimits
  have := IAlgebra.weakEquivalences_filteredColimits
  exact IsHomotopyLimit.filteredRestriction_iff (projection R) weakEquivalences D A

variable (Y : smoothSchemes.FullSubcategory)

/-- The diagram of coordinate rings in a small model of the category of
all affine étale charts over a smooth integral scheme. -/
@[expose] def etaleRings :
    SmallModel.{0} (Y.obj.AffineEtaleᵒᵖ) ⥤ smoothRings.FullSubcategory :=
  (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).inverse ⋙ chartRings Y

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The projection forgetting a choice
of finite generators is initial on affine étale charts. -/
theorem etale_initial : (projection (etaleRings Y)).Initial := by
  constructor
  intro U
  have := filtered (etaleRings Y) U
  exact IsFiltered.isConnected _

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The label-removal step applied to
the Taylor-completed algebra functor on the affine étale charts. -/
theorem etale_limit_iff {M : DiscreteModel} (T : Totalization M) (A : IAlgebra) :
    IsHomotopyLimit weakEquivalences
      (projection (etaleRings Y) ⋙ etaleRings Y ⋙ algebraFunctor T) A ↔
    IsHomotopyLimit weakEquivalences (etaleRings Y ⋙ algebraFunctor T) A :=
  limit_iff (etaleRings Y) _ A

end Masullo.ADII.Site.ChartLabels
