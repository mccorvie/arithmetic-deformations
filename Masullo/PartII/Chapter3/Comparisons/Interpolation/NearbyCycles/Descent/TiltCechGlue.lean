module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechOverlap

/-! Complete II.3.8.4.1. Descent in degree zero for an arbitrary sheaf
on a site admitting the given Čech powers. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

open Opposite
variable {J : GrothendieckTopology Cᵒᵖ}
local notation "F(" A ")" => opOp C ⋙ A

/-- The augmentation is covering even for a noncanonical choice
of the one-fold power. -/
public theorem PowersOf.base_cover
    (hf : Sieve.ofArrows _ (fun _ : Unit ↦ f.op) ∈ J (op X)) :
    Sieve.generate (Presieve.singleton (D.base 0).op) ∈ J (op X) := by
  obtain ⟨u, ⟨hu, _⟩, _⟩ := D.universal 0 Y f (fun _ ↦ 𝟙 Y) (fun _ ↦ Category.comp_id _)
  refine J.superset_covering ?_ hf
  refine (Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr fun _ ↦ ?_)
  have h := Sieve.le_generate (Presieve.singleton (D.base 0).op) _ _ (Presieve.singleton_self _)
  have eq : u.op ≫ (D.base 0).op = f.op := congrArg Quiver.Hom.op hu
  exact eq ▸ (Sieve.generate (Presieve.singleton (D.base 0).op)).downward_closed h u.op

/-- Sections coming from the base are closed in degree zero. -/
public theorem PowersOf.base_closed (A : C ⥤ AddCommGrpCat.{u+1}) (x : A.obj X) :
    D.diff A 0 (A.map (D.base 0) x) = 0 := by
  apply (D.matches _ _).mpr
  intro Z u v h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, h]

/-- Degree-zero descent is exactly the ordinary sheaf condition
for the augmentation. -/
public theorem PowersOf.glue
    (hf : Sieve.ofArrows _ (fun _ : Unit ↦ f.op) ∈ J (op X))
    (A : Sheaf J AddCommGrpCat.{u+1}) (x : (F(A.obj)).obj (D.obj 0))
    (hx : D.diff (F(A.obj)) 0 x = 0) :
    ∃! y, (F(A.obj)).map (D.base 0) y = x := by
  have ha := A.property
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at ha
  have hs := ha.isSheafFor _ (D.base_cover hf)
  rw [Presieve.isSheafFor_singleton] at hs
  apply hs x
  intro Z p q h
  exact (D.matches _ _).mp hx Z.unop p.unop q.unop (congrArg Quiver.Hom.unop h)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
