module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Total
public import StacksFrontier.AlgebraicTopology.ConstantCofaceMapComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. The constant row of the alternating complex,
with equivariance already on the level of complexes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory AlgebraicTopology HomologicalComplex
open Masullo.ADIV.PrimeComparison.ArtinSchreier

variable {C : Type*} [Category* C] [Abelian C]

private def augNat (X : C) :
    (CochainComplex.single₀ _).obj X ⟶ constantAlternatingCofaceMapComplex X :=
  (CochainComplex.fromSingle₀Equiv _ X).symm
    ⟨(show X ⟶ (constantAlternatingCofaceMapComplex X).X 0 from 𝟙 X), by rw [constantAlternatingCofaceMapComplex_d_zero_one, Limits.comp_zero]⟩

private theorem augNat_zero (X : C) : (augNat X).f 0 = 𝟙 X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem quasiIso_augNat (X : C) : QuasiIso (augNat X) := by
  let K := constantAlternatingCofaceMapComplex X
  have hd : K.d 0 1 = 0 := constantAlternatingCofaceMapComplex_d_zero_one X
  constructor
  intro j
  rcases j with _ | j
  · rw [CochainComplex.quasiIsoAt₀_iff]
    let q := (shortComplexFunctor' C (.up ℕ) 0 0 1).map (augNat X)
    let hq := ShortComplex.LeftHomologyMapData.ofZeros q
      (single_obj_d (.up ℕ) 0 X 0 0) (single_obj_d (.up ℕ) 0 X 0 1)
      (K.shape 0 0 (by simp)) hd
    apply hq.quasiIso_iff.mpr
    show IsIso ((augNat X).f 0)
    rw [augNat_zero]
    exact inferInstanceAs (IsIso (𝟙 X))
  · apply (quasiIsoAt_iff_exactAt (augNat X) _
      (exactAt_single_obj _ _ X _ (Nat.succ_ne_zero _))).mpr
    exact constantAlternatingCofaceMapComplex_exactAt X _ (Nat.succ_pos _)

local notation "emb" => ComplexShape.embeddingUpNat
local notation "singleZ" => single C (ComplexShape.up ℤ) 0
local notation "row" => Functor.const SimplexCategory ⋙ alternate C

private theorem naturalNat {X Y : C} (f : X ⟶ Y) :
    (single C (.up ℕ) 0).map f ≫ augNat Y =
      augNat X ≫ (alternatingCofaceMapComplex C).map ((Functor.const _).map f) := by
  apply from_single_hom_ext
  erw [comp_f, comp_f, CochainComplex.single₀_map_f_zero, augNat_zero, augNat_zero]
  change f ≫ 𝟙 Y = 𝟙 X ≫ f
  rw [Category.id_comp, Category.comp_id]

private theorem singleNatural {X Y : C} (f : X ⟶ Y) :
    extendMap ((single C (.up ℕ) 0).map f) emb ≫ (extendSingleIso emb Y 0 0 rfl).hom =
      (extendSingleIso emb X 0 0 rfl).hom ≫ (singleZ).map f := by
  apply to_single_hom_ext
  rw [comp_f, comp_f, extendMap_f _ emb (i := 0) (i' := 0) rfl]
  simp only [extendSingleIso_hom_f, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- Natural cochain augmentation from a single object in degree zero. -/
public def augmentation : singleZ ⟶ row where
  app X := (extendSingleIso emb X 0 0 rfl).inv ≫ extendMap (augNat X) emb
  naturality X Y f := by
    apply (cancel_epi (extendSingleIso emb X 0 0 rfl).hom).mp
    erw [← Category.assoc, ← singleNatural, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, Iso.hom_inv_id_assoc]
    have h := congrArg (fun t => extendMap t emb) (naturalNat f)
    simp only [extendMap_comp] at h
    exact h

/-- The augmentation remains a quasi-isomorphism after extension to ℤ. -/
public theorem quasiIso_augmentation (X : C) : QuasiIso (augmentation.app X) := by
  have : QuasiIso (extendMap (augNat X) emb) := (quasiIso_extendMap_iff _ _).mpr (quasiIso_augNat X)
  exact inferInstanceAs (QuasiIso
    ((extendSingleIso emb X 0 0 rfl).inv ≫ extendMap (augNat X) emb))

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
