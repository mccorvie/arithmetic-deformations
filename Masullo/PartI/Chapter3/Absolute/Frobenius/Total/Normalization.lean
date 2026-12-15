module

public import Masullo.PartI.Chapter1.DoubleComplex.NormalizedComplex
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-! The normalization in §I.1.7.1 is a split summand, including
after applying an additive functor. We use the dual Dold–Kan projector
to restrict a natural transformation between two such functors. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Limits SimplexCategory AlgebraicTopology DoldKan Opposite
open scoped Simplicial
local notation "S" => Polynomial ℤ

section Projector

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

private def proj (X : CosimplicialObject C) (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem proj_functor (X : CosimplicialObject C) (F : C ⥤ D) [F.Additive] (n : ℕ) :
    proj (X ⋙ F) n = F.map (proj X n) :=
  congrArg Quiver.Hom.unop (map_PInfty_f F.op X.op n)

private theorem proj_comm (X : CosimplicialObject C) (F G : C ⥤ D) [F.Additive] [G.Additive]
    (f : X ⋙ F ⟶ X ⋙ G) (n : ℕ) :
    F.map (proj X n) ≫ f.app ⦋n⦌ = f.app ⦋n⦌ ≫ G.map (proj X n) := by
  rw [← proj_functor, ← proj_functor]
  exact congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op f))

private theorem proj_zero (X : CosimplicialObject C) {n : ℕ} (i : Fin (n+1)) :
    proj X (n+1) ≫ X.σ i = 0 :=
  (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)

private theorem proj_fix (X : CosimplicialObject C) {Z : C} {n : ℕ} (a : Z ⟶ X.obj ⦋n⦌)
    (hvan : DegeneraciesVanish (X := X.op) (n := n) a.op) : a ≫ proj X n = a := by
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hvan
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

end Projector

variable (A : SimplexCategory ⥤ CommAlgCat.{0} S)

/-- Underlying cosimplicial S-modules. -/
@[expose] public def diagram : CosimplicialObject (ModuleCat.{0} S) :=
  A ⋙ { obj := fun B => ModuleCat.of S B
        map := fun f => ModuleCat.ofHom f.hom.toLinearMap }

/-- The inclusion of the normalized module into all coefficients. -/
@[expose] public def incl (a : ℕ) :
    ModuleCat.of S (normalizedCoeff A a) ⟶ (diagram A).obj ⦋a⦌ :=
  ModuleCat.ofHom (normalizedCoeff A a).subtype

private theorem proj_mem (a : ℕ) (x : A.obj ⦋a⦌) :
    proj (diagram A) a x ∈ normalizedCoeff A a := by
  cases a with
  | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule S (A.obj ⦋0⦌)))
  | succ a =>
    apply (mem_normalizedCoeff A a _).mpr
    intro i
    exact ConcreteCategory.congr_hom (proj_zero (diagram A) i) x

private def retr (a : ℕ) :
    (diagram A).obj ⦋a⦌ ⟶ ModuleCat.of S (normalizedCoeff A a) :=
  ModuleCat.ofHom ((proj (diagram A) a).hom.codRestrict _ (proj_mem A a))

private theorem retr_incl (a : ℕ) : retr A a ≫ incl A a = proj (diagram A) a := rfl

private theorem incl_proj (a : ℕ) : incl A a ≫ proj (diagram A) a = incl A a := by
  apply proj_fix
  cases a with
  | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
  | succ a =>
    apply (degeneraciesVanish_succ_iff _).2
    intro i
    have hz : incl A (a+1) ≫ (diagram A).σ i = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (mem_normalizedCoeff A a x.val).mp x.property i
    exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)

private theorem incl_retr (a : ℕ) : incl A a ≫ retr A a = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (ConcreteCategory.congr_hom (incl_proj A a) x)

variable {B : Type} [CommRing B] (F G : ModuleCat.{0} S ⥤ ModuleCat.{0} B)

/-- The completed inclusion still detects equality. -/
public theorem incl_injective (a : ℕ) : Function.Injective (F.map (incl A a)) := by
  intro x y hxy
  have he : F.map (incl A a) ≫ F.map (retr A a) = 𝟙 _ := by
    rw [← F.map_comp, incl_retr, F.map_id]
  exact (ConcreteCategory.congr_hom he x).symm.trans
    ((congrArg (F.map (retr A a)) hxy).trans (ConcreteCategory.congr_hom he y))

variable (f : diagram A ⋙ F ⟶ diagram A ⋙ G)

/-- Restrict a coefficient operation between two images of the diagram to
the images of the normalized terms. -/
public def onNormalized (f : diagram A ⋙ F ⟶ diagram A ⋙ G) (a : ℕ) :
    F.obj (ModuleCat.of S (normalizedCoeff A a)) ⟶ G.obj (ModuleCat.of S (normalizedCoeff A a)) :=
  F.map (incl A a) ≫ f.app ⦋a⦌ ≫ G.map (retr A a)

/-- Naturality with all simplex maps ensures the restriction has the
specified value in the ambient module. -/
public theorem onNormalized_incl [F.Additive] [G.Additive] (a : ℕ) :
    onNormalized A F G f a ≫ G.map (incl A a) = F.map (incl A a) ≫ f.app ⦋a⦌ := by
  rw [onNormalized, Category.assoc, Category.assoc, ← G.map_comp, retr_incl, ← proj_comm,
    ← Category.assoc, ← F.map_comp, incl_proj]


section Families

variable {ι : Type} (M : ModuleCat.{0} S)

/-- Read one member of a family, in particular one exterior coefficient. -/
@[expose] public def entry (i : ι) : ModuleCat.of S (ι → M) ⟶ M :=
  ModuleCat.ofHom (LinearMap.proj i)

private def put [DecidableEq ι] (i : ι) : M ⟶ ModuleCat.of S (ι → M) :=
  ModuleCat.ofHom (LinearMap.single S (fun _ : ι => (M : Type)) i)

private theorem put_entry [DecidableEq ι] (i : ι) :
    put M i ≫ entry M i = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.proj_comp_single_same S (fun _ : ι => (M : Type)) i)

private theorem put_entry_ne [DecidableEq ι] (i j : ι) (hne : i ≠ j) :
    put M i ≫ entry M j = 0 :=
  ModuleCat.hom_ext (LinearMap.proj_comp_single_ne S (fun _ : ι => (M : Type)) j i hne.symm)

private theorem sum_entry_put (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, entry M i ≫ put M i = 𝟙 _ := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact ConcreteCategory.congr_hom (put_entry M j) (x j)
  · intro i _ hi
    exact ConcreteCategory.congr_hom (put_entry_ne M i j hi) (x i)
  · exact fun hj => (hj (Finset.mem_univ _)).elim

/-- Additive functors preserve the decomposition of a finite family.
Its coordinate projections still distinguish elements. -/
public theorem entries_ext [F.Additive] [Finite ι]
    {x y : F.obj (ModuleCat.of S (ι → M))}
    (hxy : ∀ i, F.map (entry M i) x = F.map (entry M i) y) : x = y := by
  classical
  let _ := Fintype.ofFinite ι
  have he := congrArg (fun f => F.map f) (sum_entry_put M ι)
  rw [F.map_sum, F.map_id] at he
  have hsum := congrArg ModuleCat.Hom.hom he
  rw [ModuleCat.hom_sum] at hsum
  refine (LinearMap.congr_fun hsum x).symm.trans (Eq.trans ?_ (LinearMap.congr_fun hsum y))
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.map_comp]
  exact congrArg (F.map (put M i)) (hxy i)

/-- Apply a possibly different operation in each finite summand. -/
public def familyMap [Finite ι] (u : ι → (F.obj M ⟶ G.obj M)) :
    F.obj (ModuleCat.of S (ι → M)) ⟶ G.obj (ModuleCat.of S (ι → M)) := by
  classical
  let _ := Fintype.ofFinite ι
  exact ∑ i : ι, F.map (entry M i) ≫ u i ≫ G.map (put M i)

/-- The family operation acts coordinatewise. -/
public theorem familyMap_entry [Finite ι] [G.Additive] (u : ι → (F.obj M ⟶ G.obj M)) (j : ι) :
    familyMap F G M u ≫ G.map (entry M j) = F.map (entry M j) ≫ u j := by
  classical
  let _ := Fintype.ofFinite ι
  rw [familyMap, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, Category.assoc, ← G.map_comp, put_entry, G.map_id, Category.comp_id]
  · intro i _ hi
    rw [Category.assoc, Category.assoc, ← G.map_comp, put_entry_ne _ _ _ hi,
      G.map_zero, comp_zero, comp_zero]
  · exact fun hj => (hj (Finset.mem_univ _)).elim

end Families

end Masullo.ADII.Scholze.FrobeniusTotal
