module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive

/-! ADII v1, Theorem 7.3.1, p. 16. A common affine test for descent of two complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial
universe u v
variable {C : Type u} [Category.{0} C] {B : Type} [CommRing B]

section Evaluation

variable (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{v} B) ℕ)

/-- Evaluate a complex of presheaves on a single chart. -/
@[expose] def evalAt (X : C) : CochainComplex (ModuleCat.{v} B) ℕ :=
  (((evaluation Cᵒᵖ (ModuleCat.{v} B)).obj (op X)).mapHomologicalComplex (.up ℕ)).obj K

/-- Restriction along a map between charts in each degree. -/
@[expose] def restrictAlong {X Y : C} (f : Y ⟶ X) : evalAt K X ⟶ evalAt K Y :=
  (((evaluation Cᵒᵖ (ModuleCat.{v} B)).map f.op).mapHomologicalComplex (.up ℕ)).app K

end Evaluation

local notation "Mod" => ModuleCat B
local notation "Cx" => CochainComplex Mod ℕ
local notation "Psh" => CochainComplex (Cᵒᵖ ⥤ Mod) ℕ
attribute [local instance] cochainProducts

/-- The complex of presheaves as a diagram of cochain complexes. -/
@[expose] def sectionDiagram (K : Psh) : Cᵒᵖ ⥤ Cx where
  obj X := evalAt K X.unop
  map f := restrictAlong K f.unop
  map_id X := by
    ext n : 1
    exact (K.X n).map_id X
  map_comp f g := by
    ext n : 1
    exact (K.X n).map_comp f g

/-- An augmented family of affine charts over an object of a site. -/
structure SiteTest (X : C) where
  U : SimplicialObject (FormalCoproduct.{0} C)
  π : ∀ (a : SimplexCategory) (i : (U.obj (op a)).I), (U.obj (op a)).obj i ⟶ X
  comm : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : (U.obj (op b)).I),
    (U.map θ.op).φ i ≫ π a ((U.map θ.op).f i) = π b i

namespace SiteTest

variable {X : C} (T : SiteTest X)

/-- The augmentation factors through the given sieve at every vertex. -/
@[expose] def Refines (S : Sieve X) : Prop :=
  ∀ i, S (T.π ⦋0⦌ i)

/-- Sections on the successive families of charts. -/
@[expose] def levels (K : Psh) : SimplexCategory ⥤ Cx :=
  T.U.rightOp ⋙ (FormalCoproduct.evalOp C Cx).obj (sectionDiagram K)

/-- Descent for this particular augmented simplicial family. -/
@[expose] def Satisfies (K : Psh) : Prop :=
  ∃ a : (Functor.const SimplexCategory).obj (evalAt K X) ⟶ T.levels K,
    (∀ (p : SimplexCategory) (i : (T.U.obj (op p)).I),
      a.app p ≫ Pi.π (fun j => evalAt K ((T.U.obj (op p)).obj j)) i =
        restrictAlong K (T.π p i)) ∧ QuasiIso (totalAugmentation a)

end SiteTest

end Masullo.ADII.Descent
