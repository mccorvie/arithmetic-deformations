module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueSequence
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! Complete II.3.8.4.1. Sheafification of a sequence which is exact
on each object and surjective on a single covering refinement. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory Limits Opposite
variable {C : Type*} [Category* C]
variable (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]

private theorem detect {M N : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (g : M ⟶ N)
    (h : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      Epi (g.app (op Y))) (E : Sheaf J AddCommGrpCat.{u}) (a b : N ⟶ E.obj)
    (hab : g ≫ a = g ≫ b) : a = b := by
  apply NatTrans.ext
  funext X
  obtain ⟨Y, f, hf, hy⟩ := h X.unop
  have he : a.app (op Y) = b.app (op Y) :=
    (cancel_epi (g.app (op Y))).mp (NatTrans.congr_app hab (op Y))
  apply E.property.hom_ext_ofArrows (fun _ : Unit ↦ f) hf
  intro i
  rw [← a.naturality f.op, ← b.naturality f.op, he]

private theorem local_epi {M N : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (g : M ⟶ N)
    (h : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      Epi (g.app (op Y))) : Epi ((presheafToSheaf J _).map g) := by
  constructor
  intro E a b hab
  let adj := sheafificationAdjunction J AddCommGrpCat.{u}
  apply (adj.homEquiv N E).injective
  apply detect J g h E
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hab]

/-- A single covering refinement for each object suffices for the
epimorphism. No exactness of evaluation on sheaves is used. -/
public theorem sheaf_sequence (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}))
    (hm : ∀ X, Mono (S.f.app X))
    (he : ∀ X, (S.map ((evaluation _ _).obj X)).Exact)
    (hs : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      Epi (S.g.app (op Y))) :
    (S.map (presheafToSheaf J _)).ShortExact := by
  have hm' : Mono S.f := by
    constructor
    intro K a b h
    exact NatTrans.ext (funext fun X ↦ (cancel_mono (S.f.app X)).mp (NatTrans.congr_app h X))
  have he' : S.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ (fun X ↦ ?_)
    exact ((ShortComplex.exact_iff_isZero_homology _).mp (he X)).of_iso
      (S.mapHomologyIso ((evaluation _ _).obj X)).symm
  exact ShortComplex.ShortExact.mk' (he'.map (presheafToSheaf J _))
    (inferInstanceAs (Mono ((presheafToSheaf J AddCommGrpCat.{u}).map S.f))) (local_epi J S.g hs)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
