module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Cone
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Tower
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Localization
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 8.2.1, p. 18, lines 1151–1154.
The homotopy limit in the two precision variables. The comparison cone
is induced by the ring projections, and remains universal in the localized
category of diagrams over all labelled opens and simplex degrees. -/

public section
noncomputable section
namespace Masullo.ADII.Site.LabelledOpen

open CategoryTheory Limits Opposite Masullo.ADII.Affine Descent Higher Higher.IAlgebra
open Higher.IAlgebra.Precision

local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "Precs" => (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ
local notation "Params" Y:max => LabelledOpen Y × SimplexCategory

variable (M : DiscreteModel)

section

local notation "Mod" => (ModuleCat Sh : Type 1)
local notation "L" => forget₂ Alg (AlgCat Sh : Type 1) ⋙ forget₂ (AlgCat Sh : Type 1) Mod
local notation "S" => HomologicalComplex.single Mod (ComplexShape.up ℤ) 0

private theorem preserves : PreservesLimitsOfShape ℕᵒᵖ (M.embed ⋙ underlying) := by
  let : PreservesLimits (forget Alg) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let : PreservesLimitsOfShape ℕᵒᵖ (L ⋙ forget Mod) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ (forget Alg))
  let : PreservesLimitsOfShape ℕᵒᵖ L :=
    preservesLimitsOfShape_of_reflects_of_preserves L (forget Mod)
  let : PreservesLimitsOfShape ℕᵒᵖ discreteModules :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ (L ⋙ S))
  exact preservesLimitsOfShape_of_natIso M.underlyingIso.symm

private theorem epi_of_surjective {A B : Alg} (f : A ⟶ B) (hf : Function.Surjective f) :
    Epi (underlying.map (M.embed.map f)) := by
  have : Epi ((L).map f) := (ModuleCat.epi_iff_surjective _).mpr hf
  have : Epi (discreteModules.map f) := by
    change Epi ((S).map ((L).map f))
    infer_instance
  have h := M.underlyingIso.inv.naturality f
  exact epi_of_epi_fac h.symm

end

variable (Y : SmSch)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The actual cone of ℐ-algebras over the
two-variable finite diagram, with its dependence on both other variables. -/
@[expose] def embeddedCone :
    Cone ((Functor.curry.obj (CategoryTheory.prod.associator _ _ _ ⋙
      assemble Y ⋙ finiteDiagram Y ⋙ M.embed)).flip) :=
  ((Functor.whiskeringRight (Params Y) _ _).obj M.embed).mapCone (precisionCone Y)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. At any fixed labelled open and simplex
the projections out of the mixed completion represent coherent cones. -/
theorem precision_limit_cone_at (i : Params Y) :
    IsHomotopyLimitCone weakEquivalences
      ((((evaluation _ _).obj i).mapCone (embeddedCone M Y)).π) := by
  have := preserves M
  apply of_restriction _ precisionAdjunction
  exact tower _ (isLimitOfPreserves (M.embed ⋙ underlying) (diagonalIsLimit i))
    (fun n => epi_of_surjective M _
      (reduction_surjective Y (precisionDiagonal.map (homOfLE (Nat.le_succ n)).op) i))

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The same projections form a homotopy
limit cone in the localized category of labelled-open and simplex diagrams. -/
theorem precision_limit_cone :
    IsHomotopyLimitCone (diagramEquivalences weakEquivalences (Params Y))
      (embeddedCone M Y).π := by
  have := preserves M
  apply of_restriction _ precisionAdjunction
  exact tower_family _ (fun i => isLimitOfPreserves (M.embed ⋙ underlying) (diagonalIsLimit i))
    (fun i n => epi_of_surjective M _
      (reduction_surjective Y (precisionDiagonal.map (homOfLE (Nat.le_succ n)).op) i))

private theorem of_cone {C J : Type*} [Category* C] [Category* J]
    (W : MorphismProperty C) {D : J ⥤ C} (s : Cone D) (h : IsHomotopyLimitCone W s.π) :
    IsHomotopyLimit W D s.pt :=
  ⟨eqToHom (Functor.congr_obj (Localization.Construction.fac _ (const_inverts W J)) s.pt) ≫
    (diagramEquivalences W J).Q.map s.π, h⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The finite rings at a given labelled open
and simplex have their embedded completed algebra as homotopy limit. -/
theorem precision_limit_at (i : Params Y) :
    IsHomotopyLimit weakEquivalences
      ((Functor.curry.obj (CategoryTheory.prod.associator _ _ _ ⋙
        assemble Y ⋙ finiteDiagram Y ⋙ M.embed)).obj i)
      (M.embed.obj (((completed Y).obj i.1).obj i.2)) :=
  of_cone weakEquivalences _ (precision_limit_cone_at M Y i)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Completing the finite diagram in its
two precision variables gives the embedded completed algebra, naturally
over the product of labelled opens and the simplex category. -/
theorem precision_limit :
    IsHomotopyLimit (diagramEquivalences weakEquivalences (Params Y))
      (Functor.curry.obj (CategoryTheory.prod.associator _ _ _ ⋙
        assemble Y ⋙ finiteDiagram Y ⋙ M.embed)).flip
      (Functor.uncurry.obj (completed Y) ⋙ M.embed) :=
  of_cone _ (embeddedCone M Y) (precision_limit_cone M Y)

end Masullo.ADII.Site.LabelledOpen
