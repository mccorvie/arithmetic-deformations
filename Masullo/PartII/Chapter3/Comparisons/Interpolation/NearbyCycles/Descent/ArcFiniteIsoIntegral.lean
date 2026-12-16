module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcFiniteZero

/-! Complete II.3.8.4.1. Integral arc recovery in degree zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits HomologicalComplex Opposite


local notation "N" => ComplexShape.up ℕ
variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}
local notation "J" => topology p

/-- Evaluation identifies degree-zero cohomology with integral locally constant functions. -/
public def integralConstants (p : ℕ) :
    (ArcResolution.presheaves.{u} p).homology 0 ≅
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions (ULift.{u+1} (ZMod 0))) := by
  let S := (ArcResolution.presheaves.{u} p).sc 0
  let E := evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}
  let e := Sharp.zero (ULift.{u+1} (ZMod 0)) Generic.integers
  refine NatIso.ofComponents (fun X ↦ (S.mapHomologyIso (E.obj X)).symm ≪≫
    e.app ((Big.punctured p).obj X.unop.unop)) ?_
  intro X Y f
  let g := (Big.punctured p).map f.unop.unop
  let i := S.mapHomologyIso (E.obj X)
  let j := S.mapHomologyIso (E.obj Y)
  have w : S.homology.map f ≫ j.inv = i.inv ≫
      ShortComplex.homologyMap (S.mapNatTrans (E.map f)) := by
    rw [S.homologyMap_mapNatTrans, Iso.inv_hom_id_assoc]
    rfl
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun q ↦ q ≫ e.hom.app ((Big.punctured p).obj Y.unop.unop)) w).trans
      ((Category.assoc _ _ _).trans ((congrArg (i.inv ≫ ·) (e.hom.naturality g)).trans
        (Category.assoc _ _ _).symm)))

private theorem mapped {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (S : A ⥤ B) [S.Additive] [S.PreservesHomology] {X Y : ShortComplex A} (f : X ⟶ Y) :
    ShortComplex.QuasiIso (S.mapShortComplex.map f) ↔
      IsIso (S.map (ShortComplex.homologyMap f)) := by
  rw [ShortComplex.quasiIso_iff]
  exact (MorphismProperty.isomorphisms B).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app (Arrow.mk f))

/-- The comparison on integral cohomology becomes invertible after sheafification. -/
public theorem unit_mapped (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (n : ℕ) :
    IsIso ((presheafToSheaf J _).map (homologyMap (ArcResolution.unit t) n)) := by
  let f := (shortComplexFunctor _ _ n).map (ArcResolution.unit t)
  exact (mapped (presheafToSheaf J _) f).mp
    ((quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp (ArcClopen.unit_quasi t ht) n))

private theorem detect {A B : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}} (f : A ⟶ B) (ha : Presheaf.IsSheaf J A)
    (hb : Presheaf.IsSheaf J B) (hf : IsIso ((presheafToSheaf J _).map f)) : IsIso f := by
  have := isIso_toSheafify J ha
  have := isIso_toSheafify J hb
  have : IsIso (sheafifyMap J f) := inferInstanceAs
    (IsIso ((sheafToPresheaf J _).map ((presheafToSheaf J _).map f)))
  exact IsIso.of_isIso_fac_right (toSheafify_naturality J f)

/-- Integral recovery on the presheaf of degree-zero classes. -/
public theorem unit_iso (h : ∀ (L : Type (u+1)) [AddCommGroup L], Presheaf.IsSheaf J
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L))
    (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) :
    IsIso (homologyMap (ArcResolution.unit t) 0) := by
  refine detect (p := p) _ ((Presheaf.isSheaf_of_iso_iff (integralConstants p)).mpr (h _)) ?_
    (unit_mapped t ht 0)
  let U := sheafToPresheaf J AddCommGrpCat.{u+1}
  let L := ((U).mapHomologicalComplex N).obj I
  let e := (L.isoHomologyπ _ 0 rfl (L.shape _ 0 (by simp))).symm ≪≫
    (L.sc 0).cyclesIsoKernel ≪≫ (PreservesKernel.iso U (I.d 0 ((ComplexShape.up ℕ).next 0))).symm
  exact (Presheaf.isSheaf_of_iso_iff e).mpr (kernel (I.d 0 ((ComplexShape.up ℕ).next 0))).property

/-- Integral recovery at each affine in degree zero. -/
public theorem integral_iso (h : ∀ (L : Type (u+1)) [AddCommGroup L], Presheaf.IsSheaf J
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L))
    (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (R : CommRingCat.{u}) :
    IsIso (homologyMap ((ArcResolution.recovery t).app R) 0) := by
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op R))
  let f := (shortComplexFunctor _ _ 0).map (ArcResolution.unit t)
  have : IsIso (ShortComplex.homologyMap f) := unit_iso h t ht
  exact (ShortComplex.quasiIso_iff _).mp ((mapped E f).mpr inferInstance)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
