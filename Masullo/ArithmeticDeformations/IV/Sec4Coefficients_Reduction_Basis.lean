module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Topology.Sheaves.Sheaf

/-! Extending a complex of abelian sheaves with compatible linear actions on a basis. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory Opposite TopologicalSpace
universe u

variable {X : TopCat.{u}} {ι : Type*} {B : ι → Opens X}

/-- Sections of an abelian sheaf are determined by restriction to a basis. -/
theorem basis_ext (hB : Opens.IsBasis (Set.range B)) (P : TopCat.Sheaf AddCommGrpCat.{u} X)
    {U : (Opens X)ᵒᵖ} {x y : P.obj.obj U}
    (h : ∀ i (g : U ⟶ op (B i)), P.obj.map g x = P.obj.map g y) : x = y := by
  apply TopCat.Presheaf.IsSheaf.section_ext P.property
  intro a ha
  obtain ⟨_, ⟨i, rfl⟩, hi, hle⟩ := Opens.isBasis_iff_nbhd.mp hB ha
  exact ⟨B i, hle, hi, h i _⟩

/-- Glue the binary operation on the underlying sets. Restriction to a basis
then detects all four module axioms. -/
theorem extendModule (hB : Opens.IsBasis (Set.range B)) (R : TopCat.Sheaf RingCat.{u} X)
    (P : TopCat.Sheaf AddCommGrpCat.{u} X)
    (a : ∀ i, Module (R.obj.obj (op (B i))) (P.obj.obj (op (B i))))
    (ha : ∀ i j (g : op (B i) ⟶ op (B j)) r x,
      P.obj.map g ((a i).smul r x) = (a j).smul (R.obj.map g r) (P.obj.map g x)) :
    ∃ b : ∀ U, Module (R.obj.obj U) (P.obj.obj U),
      (∀ U V (g : U ⟶ V) r x,
        P.obj.map g ((b U).smul r x) = (b V).smul (R.obj.map g r) (P.obj.map g x)) ∧
      ∀ i r x, (b (op (B i))).smul r x = (a i).smul r x := by
  let D : (Opens X)ᵒᵖ ⥤ Type u :=
    { obj := fun U => R.obj.obj U × P.obj.obj U
      map := fun g => ↾(fun x => (R.obj.map g x.1, P.obj.map g x.2))
      map_id := fun U => by
        apply ConcreteCategory.hom_ext
        intro x
        exact Prod.ext (ConcreteCategory.congr_hom (R.obj.map_id U) x.1)
          (ConcreteCategory.congr_hom (P.obj.map_id U) x.2)
      map_comp := fun g h => by
        ext x <;> simp only [Functor.map_comp] <;> rfl }
  let Q : TopCat.Sheaf (Type u) X :=
    ⟨P.obj ⋙ forget _, Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _) P.property⟩
  let α : (inducedFunctor B).op ⋙ D ⟶ (inducedFunctor B).op ⋙ Q.obj :=
    { app := fun i => ↾(fun x => (a i.unop).smul x.1 x.2)
      naturality := fun i j g => by
        ext x
        exact (ha i.unop j.unop ((inducedFunctor B).op.map g) x.1 x.2).symm }
  let act := TopCat.Sheaf.restrictHomEquivHom D Q hB α
  let sm (U : (Opens X)ᵒᵖ) (r : R.obj.obj U) (x : P.obj.obj U) : P.obj.obj U := act.app U (r,x)
  have res (U V) (g : U ⟶ V) (r : R.obj.obj U) (x : P.obj.obj U) :
      P.obj.map g (sm U r x) = sm V (R.obj.map g r) (P.obj.map g x) :=
    congrArg (fun f : D.obj U ⟶ Q.obj.obj V => f (r,x)) (act.naturality g).symm
  have basis (i : ι) (r : R.obj.obj (op (B i))) (x : P.obj.obj (op (B i))) :
      sm (op (B i)) r x = (a i).smul r x := by
    dsimp only [sm, act]
    rw [TopCat.Sheaf.extend_hom_app]
    rfl
  have localize (U) (i : ι) (g : U ⟶ op (B i)) (r : R.obj.obj U) (x : P.obj.obj U) :
      P.obj.map g (sm U r x) = (a i).smul (R.obj.map g r) (P.obj.map g x) :=
    (res U _ g r x).trans (basis i _ _)
  let b (U : (Opens X)ᵒᵖ) : Module (R.obj.obj U) (P.obj.obj U) := by
    letI : SMul (R.obj.obj U) (P.obj.obj U) := ⟨sm U⟩
    have hr (i : ι) (g : U ⟶ op (B i)) (r : R.obj.obj U) (x : P.obj.obj U) :
        P.obj.map g (r • x) = (a i).smul (R.obj.map g r) (P.obj.map g x) :=
      localize U i g r x
    refine Module.ofMinimalAxioms ?_ ?_ ?_ ?_
    all_goals
      intros
      apply basis_ext hB P
      intro i g
      let := a i
      simp only [hr, map_add, map_one, map_mul]
    · exact smul_add _ _ _
    · exact add_smul _ _ _
    · exact mul_smul _ _ _
    · exact one_smul _ _
  exact ⟨b, res, basis⟩

/-- A complex of sheaves with linear differentials on a basis lifts to
module sheaves without changing the underlying sections. -/
theorem enrichBasis (hB : Opens.IsBasis (Set.range B)) (R : TopCat.Sheaf RingCat.{u} X)
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℕ)
    (a : ∀ k i, Module (R.obj.obj (op (B i))) ((K.X k).obj.obj (op (B i))))
    (ha : ∀ k i j (g : op (B i) ⟶ op (B j)) r x,
      (K.X k).obj.map g ((a k i).smul r x) =
        (a k j).smul (R.obj.map g r) ((K.X k).obj.map g x))
    (hd : ∀ k i r x, (K.d k (k+1)).hom.app (op (B i)) ((a k i).smul r x) =
      (a (k+1) i).smul r ((K.d k (k+1)).hom.app (op (B i)) x)) :
    let V := SheafOfModules.toSheaf.{u} R
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (Ω : CochainComplex (SheafOfModules.{u} R) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ K), ∀ k i r x,
        (ψ.inv.f k).hom.app (op (B i)) ((a k i).smul r x) =
          r • (show (Ω.X k).val.obj (op (B i)) from (ψ.inv.f k).hom.app (op (B i)) x) := by
  intro V
  choose b res basis using fun k => extendModule hB R (K.X k) (a k) (ha k)
  let W (k : ℕ) : SheafOfModules.{u} R :=
    letI := b k
    ⟨PresheafOfModules.ofPresheaf (K.X k).obj (fun {U V} g => res k U V g), (K.X k).property⟩
  have lin (k l : ℕ) (U) (r : R.obj.obj U) (x : (K.X k).obj.obj U) :
      (K.d k l).hom.app U ((b k U).smul r x) =
        (b l U).smul r ((K.d k l).hom.app U x) := by
    by_cases h : (ComplexShape.up ℕ).Rel k l
    · obtain rfl : l = k + 1 := h.symm
      apply basis_ext hB (K.X (k+1))
      intro i g
      have nat (z : (K.X k).obj.obj U) :
          (K.X (k+1)).obj.map g ((K.d k (k+1)).hom.app U z) =
            (K.d k (k+1)).hom.app (op (B i)) ((K.X k).obj.map g z) :=
        ConcreteCategory.congr_hom ((K.d k (k+1)).hom.naturality g).symm z
      rw [nat, res, res, basis, basis, nat, hd]
    · rw [K.shape _ _ h]
      let := b l U
      exact (smul_zero r : r • (0 : (K.X l).obj.obj U) = 0).symm
  let d (k l : ℕ) : W k ⟶ W l :=
    ⟨PresheafOfModules.homMk (K.d k l).hom (lin k l)⟩
  let Ω : CochainComplex (SheafOfModules.{u} R) ℕ :=
    { X := W
      d := d
      shape := fun k l h => V.map_injective (K.shape k l h)
      d_comp_d' := fun i j k _ _ => V.map_injective (K.d_comp_d i j k) }
  exact ⟨Ω, Iso.refl _, fun k i r x => (basis k i r x).symm⟩

end Masullo.ADIV.CoefficientReduction
