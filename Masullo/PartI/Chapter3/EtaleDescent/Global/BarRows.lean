module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.BarBaseEdge
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmoothInjective
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Theorem I.3.2.1.4, p. 84. Étale hyperdescent for restricted sections of injectives. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.BarCovers

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII.Affine
open AffineBar.Representables SmallCharts
open scoped Simplicial

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "ModSh" => (ModuleCat Sh : Type 1)
local notation "Cx" => CochainComplex ModSh ℕ
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)
local notation "upN" => ComplexShape.up ℕ
local notation "ForAb" => (forget₂ ModSh Ab₀)
local notation "ev" => HomologicalComplex.eval ModSh upN
attribute [local instance] cochainProducts

variable (X : Covered) (G : Scheme.{0}ᵒᵖ ⥤ Cx) (q : ℕ)

private def schemeRowIso :
    ((ForAb).mapHomologicalComplex upN).obj ((additiveBicomplex (schemeSections G X)).flip.X q) ≅
      (FormalCoproduct.cochainComplexFunctor X.cover.U).obj
        ((spec).op ⋙ G ⋙ ev q ⋙ ForAb) :=
  (Stacks.CechPushforward.cochainComplexFunctorCompMapHomologicalComplexIso
    (ev q ⋙ ForAb) X.cover.U).app ((spec).op ⋙ G)

private theorem schemeRowIso_hom_f (p : ℕ) :
    (schemeRowIso X G q).hom.f p =
      piComparison (ev q ⋙ ForAb) (fun j =>
        G.obj (op ((spec).obj ((X.cover.U.obj (op ⦋p⦌)).obj j)))) :=
  Category.id_comp _

private theorem schemeRowIso_π (i : (X.cover.U.obj (op ⦋0⦌)).I) :
    (ForAb).map ((rowAugmentation (schemeAugmentation X G) q).f 0) ≫
        (schemeRowIso X G q).hom.f 0 ≫
          Pi.π (fun j => (ev q ⋙ ForAb).obj
            (G.obj (op ((spec).obj ((X.cover.U.obj (op ⦋0⦌)).obj j))))) i =
      (ev q ⋙ ForAb).map (G.map (component X ⦋0⦌ i).op) := by
  erw [rowAugmentation_f_zero, schemeRowIso_hom_f, piComparison_comp_π]
  exact ((ev q ⋙ ForAb).map_comp ((schemeAugmentation X G).app ⦋0⦌)
    (Pi.π (fun j => G.obj (op ((spec).obj ((X.cover.U.obj (op ⦋0⦌)).obj j)))) i)).symm.trans
      (congrArg (ev q ⋙ ForAb).map (schemeAugmentation_π X G ⦋0⦌ i))

variable (I : Sheaf etaleTopology Ab₀)
  (e : G ⋙ ev q ⋙ ForAb ≅ restrictedSections U I.obj)

private def baseIso :
    ((ForAb).mapHomologicalComplex upN).obj
      ((CochainComplex.single₀ _).obj ((G.obj (op X.base.obj)).X q)) ≅
      (CochainComplex.single₀ _).obj ((restrictedSections U I.obj).obj (op X.base.obj)) :=
  (HomologicalComplex.singleMapHomologicalComplex ForAb upN 0).app _ ≪≫
    (CochainComplex.single₀ _).mapIso (e.app (op X.base.obj))

private def rowsIso :
    ((ForAb).mapHomologicalComplex upN).obj ((additiveBicomplex (schemeSections G X)).flip.X q) ≅
      (FormalCoproduct.cochainComplexFunctor X.cover.U).obj
        ((spec).op ⋙ restrictedSections U I.obj) :=
  schemeRowIso X G q ≪≫ (FormalCoproduct.cochainComplexFunctor X.cover.U).mapIso
    (Functor.isoWhiskerLeft (spec).op e)

private theorem rowsIso_π (i : (X.cover.U.obj (op ⦋0⦌)).I) :
    (rowsIso X G q I e).hom.f 0 ≫
      Pi.π (fun j => (restrictedSections U I.obj).obj
        (op ((spec).obj ((X.cover.U.obj (op ⦋0⦌)).obj j)))) i =
      (schemeRowIso X G q).hom.f 0 ≫
        Pi.π (fun j => (ev q ⋙ ForAb).obj
          (G.obj (op ((spec).obj ((X.cover.U.obj (op ⦋0⦌)).obj j))))) i ≫
            e.hom.app (op ((spec).obj ((X.cover.U.obj (op ⦋0⦌)).obj i))) := by
  let P := X.cover.U.obj (op ⦋0⦌)
  change ((schemeRowIso X G q).hom.f 0 ≫
    Limits.Pi.map (fun j : P.I => e.hom.app (op ((spec).obj (P.obj j))))) ≫ _ = _
  erw [Category.assoc, Pi.map_π]
  rfl

private theorem schemeRow_square :
    ((ForAb).mapHomologicalComplex upN).map (rowAugmentation (schemeAugmentation X G) q) ≫
      (rowsIso X G q I e).hom =
    (baseIso X G q I e).hom ≫ restrictedSectionsFamilyAugmentation I X.cover := by
  apply (Iso.inv_comp_eq (baseIso X G q I e)).mp
  apply HomologicalComplex.from_single_hom_ext
  have h0 : (baseIso X G q I e).inv.f 0 = e.inv.app (op X.base.obj) := by
    exact Category.comp_id _
  erw [HomologicalComplex.comp_f, h0, HomologicalComplex.comp_f _ (rowsIso X G q I e).hom]
  refine Pi.hom_ext (f := fun j => (restrictedSections U I.obj).obj
    (op ((spec).obj ((X.cover.U.obj (op ⦋0⦌)).obj j)))) _ _ fun i => ?_
  erw [Category.assoc, Category.assoc, rowsIso_π, restrictedSectionsFamilyAugmentation_f_zero_π]
  erw [← Category.assoc ((schemeRowIso X G q).hom.f 0), ← Category.assoc _ _ (e.hom.app _)]
  erw [schemeRowIso_π X G q i, e.hom.naturality (component X ⦋0⦌ i).op, e.inv_hom_id_app_assoc]
  rfl

include e in
/-- Any row identified with the restricted sections of an injective
abelian sheaf computes sections on the base scheme. -/
theorem quasiIso_scheme_row [Injective I] :
    QuasiIso (rowAugmentation (schemeAugmentation X G) q) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ ForAb).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (baseIso X G q I e) (rowsIso X G q I e)
      (schemeRow_square X G q I e).symm)).mpr
        (quasiIso_restrictedSectionsFamilyAugmentation I X.cover)

/-- Paper: Theorem I.3.2.1.4, p. 84. A nonnegative complex of scheme
coefficients whose terms are restricted sections of injective sheaves
on the smooth site satisfies affine étale hyperdescent. -/
theorem quasiIso_scheme_of_injective_rows
    (h : ∀ n, ∃ L : Sheaf etaleTopology Ab₀, Injective L ∧
      Nonempty (G ⋙ ev n ⋙ ForAb ≅ restrictedSections U L.obj)) :
    QuasiIso (totalAugmentation (schemeAugmentation X G)) := by
  apply totalAugmentation_quasiIso
  intro n
  obtain ⟨L, hL, ⟨d⟩⟩ := h n
  exact quasiIso_scheme_row X G n L d

end Masullo.ADII.Descent.BarCovers
