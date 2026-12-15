module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Bar
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! Restriction of a cosimplicial replacement to finite prefixes. Products
over strings are taken before passing to underlying complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision

open CategoryTheory Limits Opposite Bar
open Descent.AffineBar (Index)
local notation "Δ" => SimplexCategory

variable {D : Type 1} [Category.{0} D] {E : Type 1} [Category.{1} E] [HasProducts.{0} E]
  (U : ℕ ⥤ D) {Y : D} (t : IsTerminal Y) (F : ℕᵒᵖ ⥤ E)

/-- Restrict the product over all chains to chains whose last index
is at most the given bound. -/
@[expose] def prefixCone : Cone (U.op ⋙ bar U F) where
  pt := (bar U F).obj (op Y)
  π := {
    app j := (bar U F).map (t.from (U.obj j.unop)).op
    naturality i j f := by
      erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, Functor.op_map,
        ← Functor.map_comp, ← op_comp, t.hom_ext (U.map f.unop ≫ _) _] }

section

variable {A : Type*} [Category* A] (L : E ⥤ A)
  [∀ I : Type, PreservesLimitsOfShape (Discrete I) L] (a : Δ)

private def projections (Z : D) :
    IsLimit (Fan.mk (L.obj (((bar U F).obj (op Z)).obj a))
      (fun s : Index U Z a => L.map (π F s)) :
      Fan (fun s : Index U Z a => L.obj (coeff F s))) :=
  isLimitOfHasProductOfPreservesLimit L (coeff F)

private lemma pull_proj {Z W : D} (f : Z ⟶ W) (s : Index U Z a) :
    L.map (((bar U F).map f.op).app a) ≫ L.map (π F s) = L.map (π F (s.post f)) := by
  rw [← L.map_comp, pullback_π]
  rfl

variable [U.Full] [U.Faithful]

/-- On each simplex degree, the full product is the limit of its prefixes.
A chain already occurs at the stage given by its last vertex. -/
def prefixLimit :
    IsLimit ((((evaluation Δ E).obj a) ⋙ L).mapCone (prefixCone U t F)) := by
  let u (s : Index U Y a) := s.chain.obj (Fin.last a.len)
  let base (s : Index U Y a) : Index U (U.obj (u s)) a := ⟨s.chain, 𝟙 _⟩
  let leg (c : Cone ((U.op ⋙ bar U F) ⋙ ((evaluation Δ E).obj a) ⋙ L)) (s : Index U Y a) :=
    c.π.app (op (u s)) ≫ L.map (π F (base s))
  refine { lift := fun c => Fan.IsLimit.lift (projections U F L a Y) (leg c)
           fac := ?_, uniq := ?_ }
  · intro c j
    apply Fan.IsLimit.hom_ext (projections U F L a (U.obj j.unop))
    intro s
    let f := t.from (U.obj j.unop)
    let k := U.preimage s.t
    have h := c.w k.op
    change c.π.app j ≫ L.map (((bar U F).map (U.map k).op).app a) =
      c.π.app (op (u (s.post f))) at h
    change (_ ≫ L.map (((bar U F).map f.op).app a)) ≫ L.map (π F s) =
      c.π.app j ≫ L.map (π F s)
    rw [Category.assoc, pull_proj]
    refine (Fan.IsLimit.fac (projections U F L a Y) (leg c) (s.post f)).trans ?_
    dsimp only [leg]
    erw [← h, Category.assoc, pull_proj, show U.map k = s.t from U.map_preimage _]
    dsimp only [base, Index.post]
    rw [Category.id_comp]
  · intro c m hm
    apply Fan.IsLimit.hom_ext (projections U F L a Y)
    intro s
    refine Eq.trans ?_ (Fan.IsLimit.fac (projections U F L a Y) (leg c) s).symm
    have h : (base s).post (t.from (U.obj (u s))) = s := by
      dsimp only [base, Index.post]
      rw [t.hom_ext (𝟙 _ ≫ _) s.t]
    change m ≫ L.map (π F s) = c.π.app (op (u s)) ≫ L.map (π F (base s))
    rw [← hm, Category.assoc]
    erw [pull_proj]
    have e := Pi.π_comp_eqToHom (coeff F) h
    erw [eqToHom_refl, Category.comp_id] at e
    rw [show π F ((base s).post (t.from _)) = π F s from e]
    rfl

/-- Restriction to a smaller prefix admits extension by zero on the
underlying products. No algebra section is required. -/
theorem prefixEpi [HasZeroMorphisms A] {i j : ℕ} (f : i ⟶ j) :
    Epi (L.map (((bar U F).map (U.map f).op).app a)) := by
  classical
  let p (s : Index U (U.obj j) a) :
      L.obj (((bar U F).obj (op (U.obj i))).obj a) ⟶ L.obj (coeff F s) :=
    if h : s.chain.obj (Fin.last a.len) ≤ i then
      L.map (π F (⟨s.chain, U.map (homOfLE h)⟩ : Index U (U.obj i) a))
    else 0
  let v := Fan.IsLimit.lift (projections U F L a (U.obj j)) p
  have hv : v ≫ L.map (((bar U F).map (U.map f).op).app a) = 𝟙 _ := by
    apply Fan.IsLimit.hom_ext (projections U F L a (U.obj i))
    intro s
    change (v ≫ _) ≫ L.map (π F s) = 𝟙 _ ≫ L.map (π F s)
    rw [Category.assoc, pull_proj, Category.id_comp]
    refine (Fan.IsLimit.fac (projections U F L a (U.obj j)) p (s.post (U.map f))).trans ?_
    dsimp only [p, Index.post]
    rw [dite_eq_left (leOfHom (U.preimage s.t))]
    have e : U.map (homOfLE (leOfHom (U.preimage s.t))) = s.t := by
      rw [Subsingleton.elim (homOfLE _) (U.preimage s.t), U.map_preimage]
    rw [e]
    rfl
  exact epi_of_epi_fac hv

end
end Masullo.ADII.Higher.IAlgebra.Precision
