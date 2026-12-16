module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePDTower.Sections
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! Scalar restriction of derived limits via the section map for the identity diagram. -/
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits DerivedCategory CoefficientReduction
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {C : Type u} [SmallCategory C] (q : R →+* S) (s : S →+* T)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "Uc" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation:max "Ud" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (U r)
local notation:max "V" r:arg => Functor.mapHomologicalComplex (Ud r) (ComplexShape.up ℤ)
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "fac" r:arg => Functor.mapDerivedCategoryFactors (U r)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "limC" => lim.mapHomologicalComplex (ComplexShape.up ℤ)
private def basePoint (_ : Type u) : Discrete PUnit.{u+1} := ⟨PUnit.unit⟩
local notation "pt" => basePoint C
local notation "π" => Functor.obj (Functor.const C) pt
local notation:max "Γ" A:arg => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ (ModuleCat A)) pt)
private def evalComparison (R : Type u) [CommRing R] :
    lim (C := ModuleCat.{u} R) ≅ (evaluation _ _).obj pt := by
  have h : IsInitial pt := IsInitial.ofUniqueHom
    (fun _ => Discrete.eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  exact NatIso.ofComponents (fun F =>
    letI : IsIso (limit.π F pt) := (limit.isLimit F).isIso_π_app_of_isInitial pt h
    asIso (limit.π F pt)) (fun g => limMap_π g pt)

private def pointComparison (R : Type u) [CommRing R] :
    lim (J := C) (C := ModuleCat.{u} R) ≅ Γ R :=
  (π).ranCompLimIso.symm ≪≫ Functor.isoWhiskerLeft (π).ran (evalComparison (C := C) R)

local notation:max "ηc" A:arg => NatIso.mapHomologicalComplex (pointComparison (C := C) A) (ComplexShape.up ℤ)
local notation:max "limRes" r:arg =>
  NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) (U r)) (ComplexShape.up ℤ)
variable {M : C ⥤ ModuleCat.{u} S}
  (J : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q)) (K : InjectiveResolution M)

private theorem restriction_limit
    (b : (V q).obj K.cochainComplex ⟶ J.cochainComplex) [QuasiIso b] :
    QuasiIso ((limC).map b) := by
  have hb := restriction_sections_quasiIso π pt (U q) K.cochainComplex b
  rw [← quasiIso_iff_comp_right _ ((ηc R).hom.app J.cochainComplex),
    (ηc R).hom.naturality]
  infer_instance

local notation "a" => NatTrans.app
  (Iso.inv (HomologicalComplex.singleMapHomologicalComplex (Ud q) (ComplexShape.up ℤ) 0)) M

private theorem resolveBase :
    ∃ (b : (V q).obj K.cochainComplex ⟶ J.cochainComplex),
      QuasiIso ((limC).map b) ∧ Nonempty (Homotopy (a ≫ (V q).map K.ι' ≫ b) J.ι') := by
  have := CochainComplex.isKInjective_of_injective J.cochainComplex 0
  obtain ⟨b, ⟨hb⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (a ≫ (V q).map K.ι') J.ι').1
  have : QuasiIso ((a ≫ (V q).map K.ι') ≫ b) := by
    rw [← isIso_Q_map_iff_quasiIso, Q_map_eq_of_homotopy _ hb]
    infer_instance
  have := (quasiIso_iff_comp_left (a ≫ (V q).map K.ι') b).mp this
  exact ⟨b, restriction_limit q J K b, ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans hb⟩⟩

private theorem sectionBase_test :
    ∃ t : (res q).obj (Q.obj ((limC).obj K.cochainComplex)) ⟶ Q.obj ((limC).obj J.cochainComplex),
      IsIso t ∧ ∀ {P : C ⥤ ModuleCat.{u} R} (f : P ⟶ M ⋙ ModuleCat.restrictScalars q)
        (I : InjectiveResolution P) (x : I.cochainComplex ⟶ J.cochainComplex),
        I.ι' ≫ x = (single).map f ≫ J.ι' →
        sectionMap q f I K ≫ t = Q.map ((limC).map x) := by
  obtain ⟨b, hb, ⟨h⟩⟩ := resolveBase q J K
  have := CochainComplex.isKInjective_of_injective J.cochainComplex 0
  refine ⟨(fac q).hom.app ((limC).obj K.cochainComplex) ≫
    Q.map ((limRes q).hom.app K.cochainComplex) ≫ Q.map ((limC).map b), inferInstance, ?_⟩
  intro P f I x hx
  apply sectionMap_fac
  rw [hx, Category.assoc]
  exact h.symm.compLeft _

/-- Restriction of an injective resolution computes the same derived
sections as a fresh resolution over the source ring. -/
public theorem sectionBase_isIso : IsIso (sectionMap q (𝟙 _) J K) := by
  obtain ⟨t, ht, h⟩ := sectionBase_test q J K
  have e := h (𝟙 _) J (𝟙 _) (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  apply (isIso_comp_right_iff _ t).mp
  rw [e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  infer_instance

/-- The section map on the identity of the restricted diagram gives the
canonical comparison of derived limits across a ring homomorphism. -/
@[expose] public def sectionBaseIso :
    Q.obj ((limC).obj J.cochainComplex) ≅ (res q).obj (Q.obj ((limC).obj K.cochainComplex)) :=
  @asIso _ _ _ _ _ (sectionBase_isIso q J K)

/-- The comparison intertwines an ordinary resolution map on the base
with the corresponding semilinear section map. -/
public theorem sectionBase_natural {P : C ⥤ ModuleCat.{u} R}
    (f : P ⟶ M ⋙ ModuleCat.restrictScalars q) (I : InjectiveResolution P)
    (x : I.cochainComplex ⟶ J.cochainComplex) (hx : I.ι' ≫ x = (single).map f ≫ J.ι') :
    Q.map ((limC).map x) ≫ (sectionBaseIso q J K).hom = sectionMap q f I K := by
  obtain ⟨t, ht, h⟩ := sectionBase_test q J K
  have e := h (𝟙 _) J (𝟙 _) (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  apply (cancel_mono t).mp
  change (Q.map ((limC).map x) ≫ sectionMap q (𝟙 _) J K) ≫ t = _
  rw [Category.assoc, e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id, h f I x hx]

end Masullo.ADIV.PrimeComparison.CrystallineTower
