module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. Complete, Theorem I.3.5.5.1, p. 108.
The joint kernels defining normalization split via the dual Dold–Kan
projector. Thus additive scalar extension commutes with normalization
on the nose up to a natural isomorphism of cochain complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits AlgebraicTopology DoldKan Opposite
open scoped Simplicial

variable {B T : Type} [CommRing B] [CommRing T]
  (G : ModuleCat.{0} B ⥤ ModuleCat.{0} T) [G.Additive]
  (X : CosimplicialObject (ModuleCat.{0} B))

section

private def inc (n : ℕ) : (normalized X).X n ⟶ X.obj ⦋n⦌ :=
  ModuleCat.ofHom (term X n).subtype

private theorem inc_mono (n : ℕ) : Mono (inc X n) :=
  (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

private def proj (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem proj_mem (n : ℕ) (x : X.obj ⦋n⦌) : proj X n x ∈ term X n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (mem_term X n _).mpr
    intro i
    have he : proj X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom he x

private def pr (n : ℕ) : X.obj ⦋n⦌ ⟶ (normalized X).X n :=
  ModuleCat.ofHom ((proj X n).hom.codRestrict _ (proj_mem X n))

private theorem pr_inc (n : ℕ) : pr X n ≫ inc X n = proj X n :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem inc_pr (n : ℕ) : inc X n ≫ pr X n = 𝟙 _ := by
  have hv : DegeneraciesVanish (X := X.op) (n := n) (inc X n).op := by
    cases n with
    | zero => exact (degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).2
      intro i
      have hz : inc X (n+1) ≫ X.σ i = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun y => (mem_term X n y.val).mp y.property i)
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) (inc X n).op).mp hv
  have he := congrArg (· ≫ (inc X n).op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  have := inc_mono X n
  rw [← cancel_mono (inc X n), Category.assoc, pr_inc, Category.id_comp]
  exact congrArg Quiver.Hom.unop he

private theorem map_proj (n : ℕ) : proj (X ⋙ G) n = G.map (proj X n) :=
  congrArg Quiver.Hom.unop (map_PInfty_f G.op X.op n)

private theorem commute_inc (n : ℕ) :
    (G.map (inc X n) ≫ pr (X ⋙ G) n) ≫ inc (X ⋙ G) n = G.map (inc X n) := by
  rw [Category.assoc, pr_inc, map_proj, ← G.map_comp, ← pr_inc, ← Category.assoc,
    inc_pr, Category.id_comp]

private def commuteTerm (n : ℕ) :
    G.obj ((normalized X).X n) ≅ (normalized (X ⋙ G)).X n where
  hom := G.map (inc X n) ≫ pr (X ⋙ G) n
  inv := inc (X ⋙ G) n ≫ G.map (pr X n)
  hom_inv_id := by
    rw [← Category.assoc, commute_inc, ← G.map_comp, inc_pr, G.map_id]
  inv_hom_id := by
    rw [← Category.assoc, Category.assoc _ (G.map (pr X n)), ← G.map_comp, pr_inc, ← map_proj,
      ← pr_inc, ← Category.assoc, inc_pr, Category.id_comp, inc_pr]

private theorem commuteTerm_inc (n : ℕ) :
    (commuteTerm G X n).hom ≫ inc (X ⋙ G) n = G.map (inc X n) :=
  commute_inc G X n

private theorem inc_d (n : ℕ) :
    (normalized X).d n (n+1) ≫ inc X (n+1) = inc X n ≫ AlternatingCofaceMapComplex.objD X n := by
  rw [normalized_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem inc_map {Y : CosimplicialObject (ModuleCat.{0} B)} (f : X ⟶ Y) (n : ℕ) :
    (onCochains f).f n ≫ inc Y n = inc X n ≫ f.app ⦋n⦌ :=
  ModuleCat.hom_ext (LinearMap.ext fun x => normalization_map_val f n x)

private theorem map_d (n : ℕ) :
    G.map (AlternatingCofaceMapComplex.objD X n) = AlternatingCofaceMapComplex.objD (X ⋙ G) n := by
  simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

private def commuteComplex :
    (G.mapHomologicalComplex (.up ℕ)).obj (normalized X) ≅ normalized (X ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (commuteTerm G X) (by
    intro n m hnm
    obtain rfl : n + 1 = m := hnm
    have := inc_mono (X ⋙ G) (n+1)
    change _ = G.map ((normalized X).d n (n+1)) ≫ _
    rw [← cancel_mono (inc (X ⋙ G) (n+1)), Category.assoc, inc_d, ← Category.assoc,
      commuteTerm_inc, Category.assoc, commuteTerm_inc, ← G.map_comp, inc_d, G.map_comp, map_d])

private theorem commute_natural {Y : CosimplicialObject (ModuleCat.{0} B)} (f : X ⟶ Y) :
    (G.mapHomologicalComplex (.up ℕ)).map ((normalization B).map f) ≫ (commuteComplex G Y).hom =
      (commuteComplex G X).hom ≫ (normalization T).map (Functor.whiskerRight f G) := by
  ext n : 1
  have := inc_mono (Y ⋙ G) n
  change G.map ((onCochains f).f n) ≫ (commuteTerm G Y n).hom =
    (commuteTerm G X n).hom ≫ (onCochains (Functor.whiskerRight f G)).f n
  rw [← cancel_mono (inc (Y ⋙ G) n), Category.assoc, commuteTerm_inc, ← G.map_comp,
    inc_map, G.map_comp, Category.assoc, inc_map, ← Category.assoc, commuteTerm_inc]
  rfl

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 108. An additive functor of module
categories preserves the split normalized summands, compatibly with all
cosimplicial maps and with the alternating differential. -/
def normalizationChange :
    normalization B ⋙ G.mapHomologicalComplex (.up ℕ) ≅
      (Functor.whiskeringRight SimplexCategory _ _).obj G ⋙ normalization T :=
  NatIso.ofComponents (commuteComplex G) (fun {X _} f => commute_natural G X f)

/-- Including into all cochains after the comparison gives precisely the
image of the original inclusion. -/
theorem normalizationChange_val (n : ℕ) (x : G.obj ((normalized X).X n)) :
    (((normalizationChange G).hom.app X).f n x).val =
      G.map (((inclusion B).app X).f n) x := by
  exact (ConcreteCategory.congr_hom (commuteTerm_inc G X n) x).trans
    (ConcreteCategory.congr_hom (congrArg G.map
      (show inc X n = ((inclusion B).app X).f n from
        ModuleCat.hom_ext (LinearMap.ext fun y => (inclusion_val X n y).symm))) x)

end Masullo.ADII.Scholze.RelativeTotal
