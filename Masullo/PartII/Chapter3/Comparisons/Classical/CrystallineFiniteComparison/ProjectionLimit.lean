module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeSquare
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Limits over chart-simplex products and right Kan extension, before localization. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] openLimits
universe u
variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
local notation "P" => C × SimplexCategory
local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory
local notation "L" => lim (J := C) (C := ModuleCat R)
local notation "F" => lim (J := P) (C := ModuleCat R)
local notation "G" => lim (J := C)
local notation "U" => ModuleCat.uliftFunctor R
local notation "V" => Functor.obj (Functor.whiskeringRight C _ _) U
local notation "E" => ComplexShape.embeddingUpNat
local notation "N" => ComplexShape.up ℕ
local notation "Z" => ComplexShape.up ℤ
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H Z
local notation "π" => Functor.ran p₁ (H := ModuleCat R)
local notation "A" => Functor.mapHomologicalComplex π N

local notation "i" => NatIso.mapHomologicalComplex
  (Iso.symm (Functor.ranCompLimIso p₁ (H := ModuleCat R))) Z
local notation "j" => NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) U) Z

variable (X : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} R) ℕ)

/-- The limit of a diagram on the product, after raising the universe, is the
limit of the raised diagram obtained by extension along the first projection. -/
@[expose] def projectionLimit :
    (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj ((mc F).obj (X.extend E)) ≅
      (mc G).obj (largeDiagram ((A).obj X)).obj :=
  (mc (ModuleCat.uliftFunctor.{u+1,u} R)).mapIso ((i).app (X.extend E)) ≪≫
    (mc (ModuleCat.uliftFunctor.{u+1,u} R)).mapIso ((mc L).mapIso (mapHomologicalComplexExtendIso π X E).symm) ≪≫
    (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) (ModuleCat.uliftFunctor.{u+1,u} R)) Z).app (((A).obj X).extend E)

private theorem horizontal {B D : Type*} [Category* B] [Category* D] (H : B ⥤ D)
    {W X Y W' X' Y' : B} {W₀ W₀' : D} {w : W ⟶ W'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : W₀ ⟶ W₀'}
    {i₀ : W ⟶ X} {i₁ : W' ⟶ X'} {k₀ : X ⟶ Y} {k₁ : X' ⟶ Y'}
    {j₀ : H.obj Y ⟶ W₀} {j₁ : H.obj Y' ⟶ W₀'}
    (h : w ≫ i₁ = i₀ ≫ x) (k : x ≫ k₁ = k₀ ≫ y) (t : H.map y ≫ j₁ = j₀ ≫ z) :
    H.map w ≫ H.map i₁ ≫ H.map k₁ ≫ j₁ = (H.map i₀ ≫ H.map k₀ ≫ j₀) ≫ z := by
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    ← Category.assoc (H.map x), ← Functor.map_comp, k, Functor.map_comp, Category.assoc,
    t, Category.assoc, Category.assoc]

/-- The limits comparison is natural for cochain maps. -/
theorem projectionLimit_natural
    {Y : CochainComplex (C × SimplexCategory ⥤ ModuleCat.{u} R) ℕ} (x : X ⟶ Y) :
    (mc (ModuleCat.uliftFunctor.{u+1,u} R)).map ((mc F).map (extendMap x E)) ≫ (projectionLimit Y).hom =
      (projectionLimit X).hom ≫ (mc G).map (largeMap ((A).map x)).hom := by
  have h := (i).hom.naturality (extendMap x E)
  have t := (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) (ModuleCat.uliftFunctor.{u+1,u} R)) Z).hom.naturality (extendMap ((A).map x) E)
  have k := congrArg (mc L).map (mapHomologicalComplexExtendIso_inv_naturality π X x E)
  rw [Functor.map_comp, Functor.map_comp] at k
  exact horizontal (mc (ModuleCat.uliftFunctor.{u+1,u} R)) h k t

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
