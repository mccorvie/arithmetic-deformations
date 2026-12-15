module

public import Mathlib.Topology.Sheaves.Flasque
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.ExactFunctor
import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian

/-! # Surjectivity on sections with large coefficients

Adapted from Mathlib.Topology.Sheaves.Flasque and the mixed universe
proof in StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.FromCechVanishing.
Here the site is small and the coefficients live one universe higher.
-/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat TopCat.Presheaf TopCat.Sheaf
open scoped AlgebraicGeometry
universe u

@[reducible] private def lifts {X : TopCat.{u}} {U : Opens X} {F G : TopCat.Sheaf AddCommGrpCat.{u+1} X}
    (g : F ⟶ G) (s : G.obj.obj (op U)) :=
  StructuredArrow (Functor.elementsMk _ _ s) (Functor.whiskerRight g.hom
    (CategoryTheory.forget AddCommGrpCat.{u+1})).mapElements

private instance liftsCategory {X : TopCat.{u}} {U : Opens X}
    {F G : TopCat.Sheaf AddCommGrpCat.{u+1} X} (g : F ⟶ G)
    (s : G.obj.obj (op U)) : Category.{u} (lifts g s) :=
  CategoryTheory.instCategoryStructuredArrow

/-- Chains in `lifts g s` are bounded above, by gluing the sections of the chain. -/
private lemma flasque_under_chains_bounded {X : TopCat.{u}}
    {U : Opens X} {F G : TopCat.Sheaf AddCommGrpCat.{u+1} X} (g : F ⟶ G)
    [HasLimitsOfSize.{u, u} AddCommGrpCat.{u+1}]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}]
    (s : G.obj.obj (op U)) (c : Set (lifts g s))
    (hc : IsChain (fun x y ↦ Nonempty (y ⟶ x)) c) :
    ∃ ub, ∀ a ∈ c, Nonempty (ub ⟶ a) := by
  let f : c → Opens X := fun x ↦ x.val.right.obj.unop
  obtain ⟨t, ht, _⟩ : ∃! s₁, IsGluing F.obj f (fun x ↦ x.val.right.val) s₁ := by
    refine Sheaf.existsUnique_gluing F _ _ (fun i j ↦ ?_)
    obtain (rfl | h₁ | h₁) : i = j ∨ Nonempty (i.val ⟶ j.val) ∨ Nonempty (j.val ⟶ i.val) :=
      (em (i = j)).imp_right fun hij ↦ (hc i.property j.property fun he ↦ hij (Subtype.ext he)).symm
    · rfl
    all_goals
      rw [← h₁.some.right.map_val]
      dsimp
      rw [← Functor.map_comp_apply]
      rfl
  have le₁ : iSup f ≤ U := iSup_le fun j ↦ leOfHom j.val.hom.hom.unop
  have le₂ : ∀ i, i ∈ c → unop i.right.obj ≤ iSup f := fun i hi ↦ le_iSup f ⟨i, hi⟩
  use StructuredArrow.mk (Functor.Elements.homMk (homOfLE le₁).op
    (eq_app_of_locally_eq ht (fun i ↦ leOfHom i.val.hom.hom.unop)
      (fun i ↦ (i.val.hom.map_val).symm)).symm :
      Functor.elementsMk _ _ s ⟶ (Functor.whiskerRight g.hom
        (CategoryTheory.forget AddCommGrpCat.{u+1})).mapElements.obj (Functor.elementsMk _ _ t))
  exact fun i hi ↦ ⟨StructuredArrow.homMk (Functor.Elements.homMk
    (homOfLE (le₂ i hi)).op (ht ⟨i, hi⟩)) (by cat_disch)⟩

/-- Given a short exact sequence of abelian sheaves with flasque first term, sections over any
open of the third term are hit by sections of the second. -/
public theorem flasque_epi {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u+1} X)}
    [HasLimitsOfSize.{u, u} AddCommGrpCat.{u+1}]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}]
    (hS : S.ShortExact) [S.X₁.IsFlasque] (U : Opens X) :
    Epi (S.g.hom.app (op U)) := by
  have :=
    Stacks.SheafOfModules.coefficientLocallyBijective.{u, u, u+1} (Opens.grothendieckTopology X)
  refine (AddCommGrpCat.epi_iff_surjective _).mpr (fun s ↦ ?_)
  obtain ⟨t, ht⟩ := exists_maximal_of_chains_bounded
    (flasque_under_chains_bounded S.g s)
    (fun ⟨f⟩ ⟨g⟩ ↦ ⟨g ≫ f⟩)
  have tle : t.right.obj.unop ≤ U := leOfHom t.hom.hom.unop
  have tcomp : s |_ t.right.obj.unop = S.g.hom.app t.right.obj t.right.val :=
    t.hom.map_val
  have : U ≤ t.right.obj.unop := by
    intro x hx
    have hloc : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
      (CategoryTheory.Sheaf.isLocallySurjective_iff_epi'
        (J := Opens.grothendieckTopology X) (A := AddCommGrpCat.{u+1})
        (φ := S.g)).mpr hS.epi_g
    let _ : CategoryTheory.Presheaf.IsLocallySurjective
        (Opens.grothendieckTopology X) S.g.hom := hloc
    have himage := CategoryTheory.Presheaf.imageSieve_mem
      (Opens.grothendieckTopology X) S.g.hom (U := op U) s
    rw [Opens.mem_grothendieckTopology] at himage
    obtain ⟨W, a, ⟨t₁, ht₁⟩, hW⟩ := himage x hx
    have Wle := leOfHom a
    change (S.g.hom.app (op W)) t₁ = S.X₃.obj.map (homOfLE Wle).op s at ht₁
    have ht₁r : (S.g.hom.app (op W)) t₁ = s |_ W := by
      change (S.g.hom.app (op W)) t₁ = S.X₃.obj.map (homOfLE Wle).op s
      rw [show S.X₃.obj.map (homOfLE Wle).op s = s |_ W by rfl]
      exact ht₁
    let t₂ := t.right.val |_ (t.right.obj.unop ⊓ W) - t₁ |_ (t.right.obj.unop ⊓ W)
    have ht₂ : (S.g.hom.app (op (t.right.obj.unop ⊓ W))) t₂ = 0 := by
      have hA : (S.g.hom.app (op (t.right.obj.unop ⊓ W)))
          (t.right.val |_ (t.right.obj.unop ⊓ W)) = s |_ (t.right.obj.unop ⊓ W) := by
        simp [map_restrict, ← tcomp, restrict_restrict]
      have hB : (S.g.hom.app (op (t.right.obj.unop ⊓ W)))
          (t₁ |_ (t.right.obj.unop ⊓ W)) = s |_ (t.right.obj.unop ⊓ W) := by
        rw [map_restrict, ht₁r, restrict_restrict]
      dsimp [t₂]
      rw [map_sub, hA, hB]
      exact sub_self _
    let P := TopCat.Sheaf.forget (AddCommGrpCat.{u+1}) X
    have : Limits.PreservesFiniteLimits P := by
      change Limits.PreservesFiniteLimits
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u+1})
      infer_instance
    have hleft : (S.map P).Exact :=
      (((Functor.preservesFiniteLimits_tfae P).out 2 4 rfl rfl).mpr
        inferInstance S ⟨hS.exact, hS.mono_f⟩).1
    let E := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u+1}).obj
      (op (t.right.obj.unop ⊓ W))
    have : E.Additive := by unfold E; infer_instance
    have ht₃ : ∃ a : S.X₁.obj.obj (op (t.right.obj.unop ⊓ W)),
        S.f.hom.app (op (t.right.obj.unop ⊓ W)) a = t₂ :=
      (ShortComplex.ab_exact_iff ((S.map P).map E)).mp
        (((Functor.exact_tfae E).out 2 4 rfl rfl).mpr
          ⟨inferInstance, inferInstance⟩ (S.map P) hleft) _ ht₂
    obtain ⟨t₃, ht₃⟩ := ht₃
    obtain ⟨t₄, ht₄⟩ := (AddCommGrpCat.epi_iff_surjective
      (S.X₁.obj.map (homOfLE inf_le_right).op)).mp inferInstance t₃
    let f : Fin 2 → Opens X := ![t.right.obj.unop, W]
    let sf : (i : Fin 2) → S.X₂.obj.obj (op (f i))
      | 0 => t.right.val
      | 1 => t₁ + (S.f.hom.app (op W)) t₄
    have hmap : ((S.f.hom.app (op W)) t₄) |_
        (t.right.obj.unop ⊓ W) = t₂ := by
      rw [← TopCat.Presheaf.map_restrict S.f.hom inf_le_right t₄]
      change (S.f.hom.app (op (t.right.obj.unop ⊓ W)))
        ((S.X₁.obj.map (homOfLE inf_le_right).op) t₄) = t₂
      rw [ht₄, ht₃]
    have hglue : sf 0 |_ (t.right.obj.unop ⊓ W) = sf 1 |_ (t.right.obj.unop ⊓ W) := by
      dsimp [sf, f]
      rw [restrict_sum, hmap]
      dsimp [t₂]
      simp only [add_sub_cancel]
    obtain ⟨t₅, ht₅, _⟩ : ∃! t₅, IsGluing S.X₂.obj f sf t₅ := by
      apply Sheaf.existsUnique_gluing
      simp only [IsCompatible, Fin.forall_fin_two]
      have hcomm : f 1 ⊓ f 0 ≤ t.right.obj.unop ⊓ W := by
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact le_of_eq (inf_comm _ _)
      refine ⟨⟨rfl, hglue⟩, Eq.symm ?_, rfl⟩
      have e0 := TopCat.Presheaf.restrict_restrict (F := S.X₂.obj) hcomm
        (show t.right.obj.unop ⊓ W ≤ f 0 from by
          simp only [f, Matrix.cons_val_zero]; exact inf_le_left) (sf 0)
      have e1 := TopCat.Presheaf.restrict_restrict (F := S.X₂.obj) hcomm
        (show t.right.obj.unop ⊓ W ≤ f 1 from by
          simp only [f, Matrix.cons_val_one]; exact inf_le_right) (sf 1)
      exact e0.symm.trans
        ((congrArg (fun z ↦ restrictOpen z (f 1 ⊓ f 0) hcomm) hglue).trans e1)
    have hle : iSup f ≤ U := iSup_le_iff.mpr (Fin.forall_fin_two.mpr ⟨tle, Wle⟩)
    let t₆ : lifts S.g s :=
      StructuredArrow.mk (S := Functor.elementsMk _ _ s)
        (T := (Functor.whiskerRight S.g.hom
          (CategoryTheory.forget AddCommGrpCat.{u+1})).mapElements)
        (Y := Functor.elementsMk _ _ t₅) <| Functor.Elements.homMk (homOfLE hle).op (by
          refine (eq_app_of_locally_eq ht₅ (by rw [Fin.forall_fin_two]; exact ⟨tle, Wle⟩) ?_).symm
          rw [Fin.forall_fin_two]
          refine ⟨tcomp.symm, ?_⟩
          have hfg : (S.f.hom.app (op W) ≫ S.g.hom.app (op W)) = 0 := by
            let EW := sheafToPresheaf (Opens.grothendieckTopology X)
              AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op W)
            have h : EW.map S.f ≫ EW.map S.g = 0 :=
              (EW.map_comp S.f S.g).symm.trans
                ((congrArg EW.map S.zero).trans (EW.map_zero _ _))
            exact h
          have hrestr : s |_ W = S.X₃.obj.map (homOfLE Wle).op s := by rfl
          have hw : (S.g.hom.app (op W))
              (t₁ + (S.f.hom.app (op W)) t₄) =
                S.X₃.obj.map (homOfLE Wle).op s := by
            rw [map_add, ← CategoryTheory.comp_apply, hfg]
            rw [ht₁r]
            have hzero : (ConcreteCategory.hom
                (0 : S.X₁.obj.obj (op W) ⟶ S.X₃.obj.obj (op W))) t₄ = 0 := by rfl
            rw [hzero, add_zero]
            exact hrestr
          change (S.g.hom.app (op W))
            (t₁ + (S.f.hom.app (op W)) t₄) = S.X₃.obj.map (homOfLE Wle).op s
          exact hw)
    have ht₆ : Nonempty (t₆ ⟶ t) :=
      ⟨StructuredArrow.homMk (Functor.Elements.homMk (homOfLE (le_iSup f 0)).op (ht₅ 0))
        (by cat_disch)⟩
    exact leOfHom ((ht t₆) ht₆).some.right.hom.unop ((le_iSup f 1) hW)
  exact ⟨t.right.val |_ U, by simp [map_restrict, ← tcomp, restrict_restrict]⟩

/-- The quotient in a short exact sequence of abelian sheaves whose first two terms are flasque
is flasque. -/
public theorem flasque_quotient {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u+1} X)}
    [HasLimitsOfSize.{u, u} AddCommGrpCat.{u+1}]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}]
    (hS : S.ShortExact) [S.X₁.IsFlasque] [S.X₂.IsFlasque] : S.X₃.IsFlasque := by
  constructor
  intro U V i
  have h₁ : Epi (S.g.hom.app U ≫ S.X₃.obj.map i) := by
    rw [← S.g.hom.naturality i]
    exact CategoryTheory.epi_comp' inferInstance
      (flasque_epi (X := X) hS V.unop)
  exact CategoryTheory.epi_of_epi (S.g.hom.app U) (S.X₃.obj.map i)

end Masullo.ADIV.CoefficientReduction
