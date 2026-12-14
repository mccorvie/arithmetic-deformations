module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.DimShift
public import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! The Roos complex computes the derived limit: comparison with injective resolutions. -/

public section
noncomputable section
namespace Masullo.Roos
open CategoryTheory Limits CochainComplex

universe u

section Cone

theorem quasiIso_iff_acyclic_mappingCone {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (mappingCone φ).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).trans
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

end Cone

variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

section LimQuasiIso

variable {F G : CochainComplex (J ⥤ ModuleCat.{u} B) ℤ} (φ : F ⟶ G)

theorem roAcyclic_mappingCone_X (p : ℤ) (hF : RoAcyclic (F.X (p + 1)))
    (hG : RoAcyclic (G.X p)) : RoAcyclic ((mappingCone φ).X p) :=
  roAcyclic_of_decomp ((mappingCone.fst φ).1.v p (p + 1) rfl)
    ((mappingCone.inl φ).v (p + 1) p (by lia)) ((mappingCone.snd φ).v p p (add_zero p))
    ((mappingCone.inr φ).f p) (mappingCone.id_X φ p (p + 1) rfl) hF hG

theorem isZero_mappingCone_X (p : ℤ) (hF : IsZero (F.X (p + 1))) (hG : IsZero (G.X p)) :
    IsZero ((mappingCone φ).X p) := by
  rw [IsZero.iff_id_eq_zero, ← mappingCone.id_X φ p (p + 1) rfl,
    hF.eq_of_tgt ((mappingCone.fst φ).1.v p (p + 1) rfl) 0,
    hG.eq_of_tgt ((mappingCone.snd φ).v p p (add_zero p)) 0, zero_comp, zero_comp, add_zero]

/-- The limit functor preserves quasi-isomorphisms between bounded below complexes of
Roos-acyclic diagrams. -/
theorem lim_quasiIso [QuasiIso φ] (hF0 : ∀ q < 0, IsZero (F.X q))
    (hG0 : ∀ q < 0, IsZero (G.X q)) (hF : ∀ q, RoAcyclic (F.X q))
    (hG : ∀ q, RoAcyclic (G.X q)) :
    QuasiIso ((lim.mapHomologicalComplex _).map φ) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  have hc : (mappingCone φ).Acyclic := (quasiIso_iff_acyclic_mappingCone φ).mp inferInstance
  have h := lim_acyclic (mappingCone φ) (-1)
    (fun q hq => isZero_mappingCone_X φ q (hF0 _ (by lia)) (hG0 _ (by lia))) hc
    (fun q => roAcyclic_mappingCone_X φ q (hF _) (hG _))
  intro q
  exact (h q).of_iso (mappingCone.mapHomologicalComplexIso φ lim)

end LimQuasiIso

section Extend

theorem isZero_extend_X_neg {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    (K : CochainComplex C ℕ) (q : ℤ) (hq : q < 0) :
    IsZero ((K.extend ComplexShape.embeddingUpNat).X q) :=
  K.isZero_extend_X _ q (fun i h => by
    change (i : ℤ) = q at h
    lia)

theorem roAcyclic_extend_X (K : CochainComplex (J ⥤ ModuleCat.{u} B) ℕ)
    (hK : ∀ n, RoAcyclic (K.X n)) (q : ℤ) :
    RoAcyclic ((K.extend ComplexShape.embeddingUpNat).X q) := by
  rcases lt_or_ge q 0 with hq | hq
  · exact roAcyclic_of_isZero (isZero_extend_X_neg K q hq)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact roAcyclic_of_iso (K.extendXIso _ rfl) (hK n)

end Extend

section Main

/-- The Roos complex of a diagram of modules is isomorphic, in the derived category, to the limit
of an injective resolution of the diagram. -/
theorem exists_injectiveResolution_roos_iso [HasDerivedCategory (ModuleCat.{u} B)]
    (V : J ⥤ ModuleCat.{u} B) :
    ∃ I : InjectiveResolution V,
      Nonempty (DerivedCategory.Q.obj
          ((complexFunctor.obj V).extend ComplexShape.embeddingUpNat) ≅
        DerivedCategory.Q.obj ((lim.mapHomologicalComplex _).obj
          (I.cocomplex.extend ComplexShape.embeddingUpNat))) := by
  let := HasDerivedCategory.standard (J ⥤ ModuleCat.{u} B)
  let I : InjectiveResolution V := InjectiveResolution.of V
  refine ⟨I, ?_⟩
  let e := ComplexShape.embeddingUpNat
  have h1 : QuasiIso (HomologicalComplex.extendMap (cobarι V) e) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance
  have h2 : QuasiIso (HomologicalComplex.extendMap I.ι e) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance
  let α : DerivedCategory.Q.obj ((cobar V).extend e) ⟶
      DerivedCategory.Q.obj (I.cocomplex.extend e) :=
    inv (DerivedCategory.Q.map (HomologicalComplex.extendMap (cobarι V) e)) ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap I.ι e)
  have hα : IsIso α := by dsimp only [α]; infer_instance
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj ((cobar V).extend e)) (I.cocomplex.extend e)).2
    ((DerivedCategory.quotientCompQhIso _).hom.app _ ≫ α ≫
      (DerivedCategory.quotientCompQhIso _).inv.app _)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  have hφ : QuasiIso φ := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
      ← NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _) φ]
    change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map φ))
    rw [hf]
    infer_instance
  have hlim : QuasiIso ((lim.mapHomologicalComplex _).map φ) :=
    lim_quasiIso φ (isZero_extend_X_neg _) (isZero_extend_X_neg _)
      (roAcyclic_extend_X _ fun n => roAcyclic_cbObj V n)
      (roAcyclic_extend_X _ fun n => roAcyclic_injective (I.cocomplex.X n))
  exact ⟨DerivedCategory.Q.mapIso ((e.extendFunctor _).mapIso (limCobarIso V).symm) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapExtendIso lim (cobar V) e).symm ≪≫
    asIso (DerivedCategory.Q.map ((lim.mapHomologicalComplex _).map φ))⟩

end Main

end Masullo.Roos
