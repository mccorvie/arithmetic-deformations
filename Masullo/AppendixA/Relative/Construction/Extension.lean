module

public import Masullo.AppendixA.Relative.Construction.StrictComparison

/-! Evaluation after scalar extension and extension by zero. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory HomologicalComplex
open Masullo.ADII.Scholze.RelFrame.Precision (gen map_gen)

variable {A B : Type} [CommRing A] [CommRing B] (π : A →+* B)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "L" => ModuleCat.extendScalars π
local notation "LN" => CategoryTheory.Functor.mapHomologicalComplex (L) (ComplexShape.up ℕ)

theorem read_extend {K P : CochainComplex (ModuleCat.{0} A) ℕ}
    (f : K ⟶ P) (n : ℕ) (x : (K.extend emb).X n) :
    (P.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom ((extendMap f emb).f n x) =
      f.f n ((K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom x) := by
  rw [extendMap_f _ _ (ComplexShape.embeddingUpNat_f n), ModuleCat.comp_apply, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply]

theorem extend_gen (K : CochainComplex (ModuleCat.{0} A) ℕ) (n : ℕ)
    (x : (K.extend emb).X n) :
    (((LN).obj K).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
      (((mapHomologicalComplexExtendIso (L) K emb).inv.f n) (gen π _ x)) =
      gen π (K.X n) ((K.extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom x) := by
  let e := K.extendXIso emb (ComplexShape.embeddingUpNat_f n)
  have hm : Mono ((L).map e.inv) := inferInstance
  apply (ModuleCat.mono_iff_injective ((L).map e.inv)).mp hm
  rw [map_gen, Iso.hom_inv_id_apply, ← ModuleCat.comp_apply,
    ← mapHomologicalComplexExtendIso_hom_f (L) K emb (ComplexShape.embeddingUpNat_f n)]
  exact Iso.inv_hom_id_apply ((HomologicalComplex.Hom.isoApp
    (mapHomologicalComplexExtendIso (L) K emb) n)) _

end Masullo.ADI.Scholze.Construction.AW
