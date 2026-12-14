module

public import Masullo.ArithmeticDeformations.II.Sec7i_BarCovers
public import Masullo.ArithmeticDeformations.II.Sec7g_DiagonalTotal
import Masullo.ArithmeticDeformations.II.Sec7e_NormalizedProducts
import Masullo.ArithmeticDeformations.II.Sec7g_AdditiveTransport

/-!
# The additive augmentation of the global bar

Paper: ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955).

For a covered scheme, pull back scheme coefficients to each affine component
and take products in the cover direction. The resulting augmentation is
natural in the coefficients. For the normalized bar, the product comparison
identifies it with the normalization of `baseRows`. Thus the diagonal and
the additive total complex test the same descent condition.
-/

noncomputable section
namespace Masullo.ADII.Descent.BarCovers

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Affine Higher

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Cx" => CochainComplex (ModuleCat Sh : Type 1) ℕ
local notation "Δ" => SimplexCategory
local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)

attribute [local instance] cochainProducts

section Sections

/-- Paper: Theorem 7.3.1, p. 16. The cosimplicial diagram of products of
cochain complexes on the affine components of each hypercover level. -/
@[expose] public def schemeSections (G : Scheme.{0}ᵒᵖ ⥤ Cx) (X : Covered) : Δ ⥤ Cx :=
  X.cover.U.rightOp ⋙ onFamilies ((spec).rightOp ⋙ G)

variable (X : Covered) (G : Scheme.{0}ᵒᵖ ⥤ Cx)

/-- A simplex operator selects the image component and restricts its sections
along the corresponding morphism of spectra. -/
@[reassoc] public theorem schemeSections_map_π {a b : Δ} (θ : a ⟶ b)
    (i : (X.cover.U.obj (op b)).I) :
    (schemeSections G X).map θ ≫
        Pi.π (fun j => G.obj (op ((spec).obj ((X.cover.U.obj (op b)).obj j)))) i =
      Pi.π (fun j => G.obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j))))
          ((X.cover.U.map θ.op).f i) ≫ G.map ((spec).map ((X.cover.U.map θ.op).φ i)).op :=
  onFamilies_map_π ((spec).rightOp ⋙ G) (X.cover.U.map θ.op) i

/-- Every simplex operator commutes with the component maps to the base. -/
public theorem component_naturality {a b : Δ} (θ : a ⟶ b) (i : (X.cover.U.obj (op b)).I) :
    (spec).map ((X.cover.U.map θ.op).φ i) ≫ component X a ((X.cover.U.map θ.op).f i) =
      component X b i := by
  have e : realizeFamily.map (X.cover.U.map θ.op) ≫ X.cover.augmentation.app (op a) =
      X.cover.augmentation.app (op b) :=
    (X.cover.augmentation.naturality θ.op).trans (Category.comp_id _)
  erw [component, component, ← Category.assoc, ← ι_realizeFamily, Category.assoc, e]

/-- Paper: Theorem 7.3.1, p. 16. The cone of pullbacks from the base
to the products of sections on the components of the hypercover. -/
public def schemeAugmentation :
    (Functor.const Δ).obj (G.obj (op X.base.obj)) ⟶ schemeSections G X where
  app a := Pi.lift fun i => G.map (component X a i).op
  naturality a b θ := by
    refine Pi.hom_ext (f := fun j => G.obj (op ((spec).obj ((X.cover.U.obj (op b)).obj j))))
      _ _ fun i => ?_
    erw [Category.id_comp, Pi.lift_comp_π, Category.assoc, schemeSections_map_π,
      ← Category.assoc, Pi.lift_comp_π, ← G.map_comp, ← op_comp, component_naturality]

/-- The projection of the augmentation is exactly the restriction of the
coefficient complex along this component's map to the base. -/
@[reassoc] public theorem schemeAugmentation_π (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (schemeAugmentation X G).app a ≫
        Pi.π (fun j => G.obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j)))) i =
      G.map (component X a i).op :=
  Pi.lift_comp_π _ _

end Sections

section Coefficients

variable (X : Covered) {G H : Scheme.{0}ᵒᵖ ⥤ Cx} (τ : G ⟶ H)

/-- A change of scheme coefficients acts on each affine factor. -/
@[expose] public def schemeSectionsMap : schemeSections G X ⟶ schemeSections H X :=
  Functor.whiskerLeft X.cover.U.rightOp (onFamiliesMap (Functor.whiskerLeft (spec).rightOp τ))

/-- Projecting a change of coefficients gives its value on the selected spectrum. -/
@[reassoc] public theorem schemeSectionsMap_π (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (schemeSectionsMap X τ).app a ≫
        Pi.π (fun j => H.obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j)))) i =
      Pi.π (fun j => G.obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j)))) i ≫
        τ.app (op ((spec).obj ((X.cover.U.obj (op a)).obj i))) :=
  Pi.map_π (fun j => τ.app (op ((spec).obj ((X.cover.U.obj (op a)).obj j)))) i

/-- The augmentation is natural in the scheme coefficients. -/
public theorem schemeAugmentation_naturality :
    schemeAugmentation X G ≫ schemeSectionsMap X τ =
      (Functor.const Δ).map (τ.app (op X.base.obj)) ≫ schemeAugmentation X H := by
  refine NatTrans.ext (funext fun a => ?_)
  refine Pi.hom_ext (f := fun j => H.obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j))))
    _ _ fun i => ?_
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, schemeSectionsMap_π,
    ← Category.assoc, schemeAugmentation_π, Category.assoc, schemeAugmentation_π]
  exact τ.naturality (component X a i).op

/-- The same naturality square holds for the actual maps of total complexes. -/
public theorem totalAugmentation_schemeAugmentation_naturality :
    totalAugmentation (schemeAugmentation X G) ≫ (additiveTotal Sh).map (schemeSectionsMap X τ) =
      τ.app (op X.base.obj) ≫ totalAugmentation (schemeAugmentation X H) :=
  totalAugmentation_naturality _ _ _ _ (schemeAugmentation_naturality X τ)

/-- Exactness of products gives a quasi-isomorphism in every cover degree. -/
public theorem schemeSectionsMap_quasiIso (hτ : ∀ Y, QuasiIso (τ.app Y)) (a : Δ) :
    QuasiIso ((schemeSectionsMap X τ).app a) :=
  onFamiliesMap_quasiIso (Functor.whiskerLeft (spec).rightOp τ)
    (fun A => hτ ((spec).rightOp.obj A)) (X.cover.U.rightOp.obj a)

/-- Paper: Theorem 7.3.1, p. 16. An objectwise quasi-isomorphism of scheme
coefficients preserves and reflects the additive descent condition on this cover. -/
public theorem schemeAugmentation_quasiIso_iff_of_map (hτ : ∀ Y, QuasiIso (τ.app Y)) :
    QuasiIso (totalAugmentation (schemeAugmentation X G)) ↔
      QuasiIso (totalAugmentation (schemeAugmentation X H)) := by
  have := hτ (op X.base.obj)
  have := additiveTotal_map_quasiIso _ (schemeSectionsMap_quasiIso X τ hτ)
  rw [← quasiIso_iff_comp_right _ ((additiveTotal Sh).map (schemeSectionsMap X τ)),
    totalAugmentation_schemeAugmentation_naturality, quasiIso_iff_comp_left]

end Coefficients

section Bar

local notation "normalizedBar" =>
  (AffineBar.diagonal SmallCharts.U BarAffine.coefficients ⋙ normalization)

variable (X : Covered)

/-- Compare normalization of each product of bars with the product of
the normalized bars on its affine components. -/
@[expose] public def barProductComparison :
    rows.obj (op X) ⋙ normalization ⟶ schemeSections normalizedBar X :=
  Functor.whiskerLeft X.cover.U.rightOp (onFamiliesComparison affineDiagram normalization)

/-- Each projection of the comparison is the normalized algebra projection. -/
@[reassoc] public theorem barProductComparison_π (a : Δ) (i : (X.cover.U.obj (op a)).I) :
    (barProductComparison X).app a ≫
        Pi.π (fun j => (normalizedBar).obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j)))) i =
      normalization.map (Pi.π (fun j => affineDiagram.obj ((X.cover.U.obj (op a)).obj j).unop) i) :=
  piComparison_comp_π normalization
    (fun j => affineDiagram.obj ((X.cover.U.obj (op a)).obj j).unop) i

/-- Normalization preserves the products for arbitrary families of components. -/
public theorem barProductComparison_isIso : IsIso (barProductComparison X) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro a
  let V := X.cover.U.obj (op a)
  have := normalization_preservesProducts V.I fun Y i => normalizeMap_apply_val (Pi.π Y i)
  exact inferInstanceAs (IsIso (piComparison normalization
    (fun i => affineDiagram.obj (V.obj i).unop)))

/-- Under the product comparison the normalized cone is the additive cone
of the scheme coefficients given by the normalized bar. -/
public theorem normalizedBaseRows_products :
    normalizedAugmentation (baseRows X) ≫ barProductComparison X =
      schemeAugmentation X normalizedBar := by
  refine NatTrans.ext (funext fun a => ?_)
  refine Pi.hom_ext (f := fun j =>
    (normalizedBar).obj (op ((spec).obj ((X.cover.U.obj (op a)).obj j)))) _ _ fun i => ?_
  erw [NatTrans.comp_app, Category.assoc, barProductComparison_π, schemeAugmentation_π]
  exact (normalization.map_comp ((baseRows X).app a) _).symm.trans
    (congrArg normalization.map (baseRows_π X a i))

/-- The comparison carries the edge map itself to the total augmentation
for products of normalized bars. -/
public theorem totalAugmentation_baseRows_products :
    totalAugmentation (normalizedAugmentation (baseRows X)) ≫
        (additiveTotal Sh).map (barProductComparison X) =
      totalAugmentation (schemeAugmentation X normalizedBar) := by
  refine (totalAugmentation_naturality _ _ (𝟙 _) _ ?_).trans (Category.id_comp _)
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact normalizedBaseRows_products X

/-- Paper: Theorem 7.3.1, p. 16. The normalized comparison from the base is
a quasi-isomorphism exactly when the normalized scheme bar satisfies additive
descent for this cover, evaluated by products on its affine components. -/
public theorem fromBase_quasiIso_iff_additive :
    QuasiIso (normalizeMap (fromBase.app (op X))) ↔
      QuasiIso (totalAugmentation (schemeAugmentation X
        (AffineBar.diagonal SmallCharts.U BarAffine.coefficients ⋙ normalization))) := by
  refine (diagonalized_quasiIso_iff (baseRows X)).trans ?_
  have := barProductComparison_isIso X
  rw [← totalAugmentation_baseRows_products]
  exact (quasiIso_iff_comp_right _ ((additiveTotal Sh).map (barProductComparison X))).symm

end Bar

end Masullo.ADII.Descent.BarCovers
