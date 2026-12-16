module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryTransfer

/-! Complete II.3.8.4.1. Recovery of a coefficient presheaf in
degree zero by an injective resolution of its associated sheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite HomologicalComplex CochainComplex Generic ArcResolution
attribute [local instance] AffineCris.cochainSigns
universe u

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u+1}]
    (M : Cᵒᵖ ⥤ AddCommGrpCat.{u+1})
    (I : InjectiveResolution ((presheafToSheaf J _).obj M))

/-- The underlying presheaf complex of an injective resolution. -/
@[expose] public def underlying : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ :=
  ((sheafToPresheaf J _).mapHomologicalComplex _).obj I.cocomplex

/-- The sheafification unit followed by the resolution augmentation. -/
@[expose] public def unit : (single₀ _).obj M ⟶ underlying J M I :=
  (fromSingle₀Equiv _ _).symm
    ⟨(sheafificationAdjunction J _).unit.app M ≫ (I.ι.f 0).hom, by
      let U := sheafToPresheaf J AddCommGrpCat.{u+1}
      change (_ ≫ U.map (I.ι.f 0)) ≫ U.map (I.cocomplex.d 0 1) = 0
      erw [Category.assoc, ← U.map_comp, I.ι_f_zero_comp_complex_d, U.map_zero, comp_zero]⟩

/-- The only component needed to check naturality of the unit. -/
public theorem unit_zero :
    (unit J M I).f 0 = (sheafificationAdjunction J _).unit.app M ≫ (I.ι.f 0).hom :=
  fromSingle₀Equiv_symm_apply_f_zero _ _

variable (S : SimplexCategory ⥤ Cᵒᵖ)

/-- The map on each simplex with the source placed in degree zero.
The source uses the degree-zero complex of presheaves before evaluation. -/
@[expose] public def recover :=
  restrictMap S (unit J M I)

/-- The map on the corresponding total complexes. -/
public theorem recover_total (m : ℕ) (hm : m ≠ 0)
    (h : ∀ a, QuasiIso ((modCoefficients m).map ((recover J M I S).app a))) :
    QuasiIso ((modCoefficients m).map ((totalCochains _).map (recover J M I S))) := by
  have (n : ℕ) : Injective ((underlying J M I).X n) :=
    (sheafificationAdjunction J _).map_injective _ (I.injective n)
  exact transfer S m hm (unit J M I) h

/-- Underlying action of a compatible lift to the chosen resolution. -/
@[expose] public def lifted (v : I.cocomplex ⟶ I.cocomplex) :
    underlying J M I ⟶ underlying J M I :=
  ((sheafToPresheaf J _).mapHomologicalComplex _).map v

/-- Compatibility with the coefficient endomorphism is strict. -/
public theorem unit_natural (g : M ⟶ M)
    (v : InjectiveResolution.Hom I I ((presheafToSheaf J _).map g)) :
    (single₀ _).map g ≫ unit J M I = unit J M I ≫ lifted J M I v.hom := by
  apply from_single_hom_ext
  erw [comp_f, comp_f, unit_zero, single₀_map_f_zero]
  let a := sheafificationAdjunction J AddCommGrpCat.{u+1}
  have h := v.ι_f_zero_comp_hom_f_zero
  erw [single₀_map_f_zero] at h
  let U := sheafToPresheaf J AddCommGrpCat.{u+1}
  change g ≫ a.unit.app M ≫ U.map (I.ι.f 0) = (a.unit.app M ≫ U.map (I.ι.f 0)) ≫
    U.map (v.hom.f 0)
  rw [Category.assoc, ← U.map_comp, h, U.map_comp, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ U.map (I.ι.f 0)) (a.unit.naturality g)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
