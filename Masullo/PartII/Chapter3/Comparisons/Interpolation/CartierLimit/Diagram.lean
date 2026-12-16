module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Cone
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Triangulated.Functor
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Detecting completion equivalences before taking a derived limit

Evaluation at all indices detects invertibility of p on the cone of a
strict map of diagrams. The cone is formed in the category of diagrams.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {A : Type u} [CommRing A] {I : Type u} [SmallCategory I] (p : ℕ)
local notation "P" => Ideal.span {(p : A)}
local notation "F" => completionFunctor P (Submodule.fg_span_singleton _)

/-- Derived evaluations together reflect isomorphisms. -/
public theorem derived_evaluation_detects {X Y : DerivedCategory (I ⥤ ModuleCat.{u} A)} (v : X ⟶ Y)
    (h : ∀ i : I, IsIso (((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategory.map v)) : IsIso v := by
  apply (DerivedCategory.isIso_iff _ v).mpr
  intro n
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro i
  exact (((evaluation I (ModuleCat.{u} A)).obj i).isIso_mapDerivedCategory_map_iff v).mp (h i) n

/-- On the cone of a map of diagrams inverted by completion at each vertex,
multiplication by p is an isomorphism in the derived category of diagrams. -/
public theorem diagram_cone_invertible {T : Triangle (DerivedCategory (I ⥤ ModuleCat.{u} A))}
    (hT : T ∈ distTriang _) (h : ∀ i : I, IsIso ((F).map (((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategory.map T.mor₁))) :
    IsIso (p • 𝟙 T.obj₃) := by
  apply derived_evaluation_detects
  intro i
  have : ((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategory.Additive := by infer_instance
  erw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact cone_invertible p (((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategory.map_distinguished _ hT) (h i)

/-- A strict arrow between module diagrams induces a completed equivalence
after evaluation of its degree-zero derived image at each index. -/
public theorem evaluate_single_completed {X Y : I ⥤ ModuleCat.{u} A} (v : X ⟶ Y)
    (h : ∀ i, IsIso ((F).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (v.app i)))) (i : I) :
    IsIso ((F).map (((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategory.map ((DerivedCategory.singleFunctor _ 0).map v))) := by
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight (((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategorySingleFunctor 0) (F)) v).mpr (h i)

/-- The cone of the strict map, formed before taking the derived limit,
is uniquely p-divisible if completion inverts every component. -/
public theorem single_cone_invertible {X Y : I ⥤ ModuleCat.{u} A} (v : X ⟶ Y)
    (hv : ∀ i, IsIso ((F).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (v.app i))))
    {Z : DerivedCategory (I ⥤ ModuleCat.{u} A)}
    {g : (DerivedCategory.singleFunctor _ 0).obj Y ⟶ Z}
    {h : Z ⟶ ((DerivedCategory.singleFunctor _ 0).obj X)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk ((DerivedCategory.singleFunctor _ 0).map v) g h ∈ distTriang _) :
    IsIso (p • 𝟙 Z) :=
  diagram_cone_invertible p ht (evaluate_single_completed p v hv)

end Masullo.ADIV.Interpolation.HodgeTateSpectral
