module

public import Masullo.AppendixA.Relative.Construction.Products
public import Masullo.AppendixA.Relative.Construction.StrictWedge

/-! Complete A.7.3.6, p. 578. Algebra identification on the special fibre. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory Masullo.ADII.Scholze RelativeTotal
attribute [local instance] HasDerivedCategory.standard
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

/-- Paper: Complete Theorem A.7.3.6, p. 578. The natural derived
comparison of this strict reduction preserves the unit and all
cohomological products, using the same singleton comparison. -/
theorem deRhamIso_products (E : (smoothAlgebras R).FullSubcategory) :
    RespectsProducts E ((reduced F).obj E) ((deRhamIso F).app E) :=
  respects_products E _ ((toDeRham F).app E) _ rfl
    (AW.comparison_unit F E) (AW.strict_wedge F E)

/-- Paper: Complete Theorem A.7.3.6, p. 578. The derived reduction of
the actual relative chain model is the relative de Rham algebra. -/
theorem deRhamAlgebra : DeRhamAlgebra (chainModel F) :=
  ⟨reduced F, reduction F, deRhamIso F, reduction_preserves F,
    fun {_ _} => reduction_natural F, reduction_adjoint F, deRhamIso_products F⟩

end Masullo.ADI.Scholze.Construction
