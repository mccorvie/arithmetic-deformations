module

public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.RestrictCrystalDeRham07MW

/-!
Change the divided power base on the small site. On the same thickening
this enlarges the set of constants killed by the universal differential.
We use only the forward map, so no flatness or lifting of local sections
along the map of bases is needed. Compare StacksFrontier's
RestrictCrystallineDifferentials and RestrictCrysAffineConnection.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open scoped TensorProduct MonoidalCategory AlgebraicGeometry

universe u

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

/-- Change of PD bases with an open immersion on the schemes being
thickened, commuting with the closed-fibre maps. -/
structure SiteChange (S T : GlobalCrystallineSituation.{u}) where
  base : S.S ⟶ T.S
  fibre : S.X ⟶ T.X
  openImmersion : IsOpenImmersion fibre
  comm : S.toClosedFiber ≫ DividedPowerScheme.closedFiberMap base =
    fibre ≫ T.toClosedFiber

attribute [instance] SiteChange.openImmersion

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "O'" => SheafOfModules.unit (structureSheaf T)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "hO'" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf T)
local notation "P" => structurePresheaf S ⋙ forget₂ CommRingCat RingCat
local notation "P'" => structurePresheaf T ⋙ forget₂ CommRingCat RingCat
local notation "m" => PresheafOfModules.pushforward₀OfCommRingCat (j) (structurePresheaf T)
local notation:max "forms" i:arg => tensorDifferentialForms
  (SheafOfModules.val O : PresheafOfModules P) i
local notation:max "forms'" i:arg => tensorDifferentialForms
  (SheafOfModules.val O' : PresheafOfModules P') i

section Unit

open AffineConnection

variable (A : CrystallineThickening S)

local notation "B" => GlobalCrystallineSituation.crysFormRing S A.obj
local notation "Ω" => PresheafOfModules.obj (GlobalCrystallineSituation.crysDifferentials S) (op A.obj)

/-- The coefficient module is the unit. Identify the sectionwise exterior
power with the tensor presheaf using the inverse left unitor. -/
def withUnit (i : ℕ) : ↥(⋀[B]^i ↥(Ω)) ≃+ ↥((forms i).obj (op A)) :=
  (TensorProduct.lid B ↥(⋀[B]^i ↥(Ω))).symm.toAddEquiv.trans
    (tensorFormsSectionsEquiv O i A).symm

private def unitSection : (O).val.obj (op A) :=
  (1 : (SmallSite.structureSheaf S).obj.obj (op A))

private theorem withUnit_tmul (i : ℕ) (w : ⋀[B]^i ↥(Ω)) :
    tensorFormsSectionsEquiv O i A (withUnit A i w) = unitSection A ⊗ₜ[B] w :=
  (tensorFormsSectionsEquiv O i A).apply_symm_apply (unitSection A ⊗ₜ[B] w)

private theorem one_restrict {C : CrystallineThickening S} (k : C ⟶ A) :
    @Eq ((SmallSite.structureSheaf S).obj.obj (op C) : Type u)
      (crysSiteRestrict O k (1 : (SmallSite.structureSheaf S).obj.obj (op A))) 1 :=
  map_one ((SmallSite.structureSheaf S).obj.map k.op).hom

private theorem difference_one :
    connectionDifference O A (unitSection A) = 0 := by
  erw [connectionDifference_apply]
  exact sub_eq_zero.mpr ((one_restrict A (firstOrderThickeningCrysP₁ S A)).trans
    (one_restrict A (firstOrderThickeningCrysP₀ S A)).symm)

variable (V : AffineOverAffineCrystallineThickening S)

local notation "Y" => ObjectProperty.FullSubcategory.obj V
local notation "C" => GlobalCrystallineSituation.crysFormRing S (ObjectProperty.FullSubcategory.obj Y)
local notation "N" => PresheafOfModules.obj (GlobalCrystallineSituation.crysDifferentials S)
  (op (ObjectProperty.FullSubcategory.obj Y))

/-- On the unit crystal, the affine differential of 07LM is the exterior
differential. In fact the two first order pullbacks of 1 agree. -/
theorem affine_withUnit (i : ℕ) (w : ⋀[C]^i ↥(N)) :
    affineDeRhamDifferential hO i V (withUnit V.obj i w) =
      withUnit V.obj (i+1) ((crysDeRhamComplex S).differential i V.obj.obj w) := by
  have he := bijective_crysExtensionSectionsMap_affine hO V
  have hz : ringConnection V.top_le_preimage_baseOpen V.isAffineOpen_baseOpen he (unitSection V.obj) = 0 := by
    apply injective_readBack V.top_le_preimage_baseOpen V.isAffineOpen_baseOpen he
    erw [readBack_ringConnection, difference_one, map_zero]
  apply (tensorFormsSectionsEquiv O (i+1) V.obj).injective
  erw [tensorFormsSectionsEquiv_affineDeRhamDifferential, withUnit_tmul, withUnit_tmul,
    extDiff_tmul, hz, map_zero, zero_add]

end Unit

section

variable (A : CrystallineThickening S)

local notation "A'" => Functor.obj j A
local notation "B" => GlobalCrystallineSituation.crysFormRing S A.obj
local notation "B'" => GlobalCrystallineSituation.crysFormRing T (ObjectProperty.FullSubcategory.obj A')
local notation "Ω" => GlobalCrystallineSituation.crysDifferentialsObj S A.obj
local notation "Ω'" => GlobalCrystallineSituation.crysDifferentialsObj T (ObjectProperty.FullSubcategory.obj A')

private theorem constants :
    GlobalCrystallineSituation.crysBaseSections T (A').obj ⊆
      GlobalCrystallineSituation.crysBaseSections S A.obj := by
  rintro _ ⟨W, hw, a, rfl⟩
  have h' : ⊤ ≤ A.obj.toBase.hom ⁻¹ᵁ (σ.base.hom ⁻¹ᵁ W) := hw
  refine ⟨σ.base.hom ⁻¹ᵁ W, h', σ.base.hom.appLE W _ le_rfl a, ?_⟩
  exact (CommRingCat.comp_apply _ _ a).symm.trans
    (congrArg (fun φ : Γ(T.S.scheme, W) ⟶ Γ(A.obj.thickening.target.scheme, ⊤) => φ a)
      (Scheme.Hom.appLE_comp_appLE A.obj.toBase.hom σ.base.hom W (σ.base.hom ⁻¹ᵁ W) ⊤ le_rfl h'))

private theorem base_mem (c : Γ(T.S.scheme, ⊤)) :
    GlobalCrystallineSituation.crysBaseAppLE T (A').obj c ∈
      GlobalCrystallineSituation.crysBaseSections S A.obj :=
  constants σ A (appLE_mem_baseSections _ _ _ ⊤ ⊤ _ c)

/-- Change the base on the module of PD differentials of one thickening. -/
def omega : Ω' ⟶ Ω :=
  dpConstDifferentialsCongrHom _ _ _ _ _ (constants σ A) (base_mem σ A)

/-- The map sends the universal differential of a function to its differential. -/
theorem omega_d (a : B') :
    (omega σ A).hom (GlobalCrystallineSituation.crysD T (A').obj a) =
      GlobalCrystallineSituation.crysD S A.obj a :=
  dpConstDifferentialsCongrHom_d _ _ _ _ _ (constants σ A) (base_mem σ A) a

end

private theorem omega_naturality {A C : CrystallineThickening S} (i : C ⟶ A) :
    GlobalCrystallineSituation.crysDifferentialsMap T ((j).map i).hom ≫
        (ModuleCat.restrictScalars i.hom.targetHom.hom.appTop.hom).map (omega σ C) =
      omega σ A ≫ GlobalCrystallineSituation.crysDifferentialsMap S i.hom :=
  dpConstMap_dpConstDifferentialsCongrHom _ _ _ _ _ _ _ _ _ _ _
    (constants σ A) (base_mem σ A) (constants σ C) (base_mem σ C)

/-- The transformation on one-forms respects all arrows in the small site. -/
def omegaMap : (m).obj (crysDifferentials T) ⟶ crysDifferentials S where
  app X := omega σ X.unop
  naturality {_X _Y} i := omega_naturality σ i.unop

private theorem exterior_eq (i : ℕ) : (m).obj (crysDifferentialForms T i) =
    PresheafOfModules.extPow i ((m).obj (crysDifferentials T)) := rfl

private def tensorChange (F : PresheafOfModules.{u} P') (i : ℕ) :
    (m).obj (tensorDifferentialForms F i) ⟶ tensorDifferentialForms ((m).obj F) i :=
  eqToHom (PresheafOfModules.pushforward₀OfCommRingCat_obj_tensorObj (j) (structurePresheaf T)
    F (crysDifferentialForms T i)) ≫
    (m).obj F ◁ (eqToHom (exterior_eq σ i) ≫ PresheafOfModules.extPowMap i (omegaMap σ))

/-- Exterior powers of the PD differential map, with the unit crystal as
coefficients. The two structure presheaves are identical after restriction. -/
def tensorMap (i : ℕ) : (m).obj (forms' i) ⟶ forms i :=
  tensorChange σ (O').val i

/-- The presheaf morphism in the coefficient universe of the linear complex. -/
def tensorPresheafMap (i : ℕ) : (j).op ⋙ tensorFormsULift O' i ⟶ tensorFormsULift O i :=
  Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map (tensorMap σ i))
    AddCommGrpCat.uliftFunctor.{u+1,u}

section

variable (A : CrystallineThickening S)

local notation "A'" => Functor.obj j A
local notation "B" => GlobalCrystallineSituation.crysFormRing S A.obj
local notation "B'" => GlobalCrystallineSituation.crysFormRing T (ObjectProperty.FullSubcategory.obj A')
local notation "Ω" => PresheafOfModules.obj (GlobalCrystallineSituation.crysDifferentials S) (op A.obj)
local notation "Ω'" => PresheafOfModules.obj (GlobalCrystallineSituation.crysDifferentials T) (op (ObjectProperty.FullSubcategory.obj A'))

/-- The thickening has the same sections over either base. -/
@[expose] def sameRing : B' ≃+* B := RingEquiv.refl _

/-- The universal comparison over the identification of the rings. -/
def omegaLinear : ↥(Ω') →ₛₗ[(sameRing σ A).toRingHom] ↥(Ω) where
  toFun y := ((omegaMap σ).app (op A)).hom y
  map_add' := ((omegaMap σ).app (op A)).hom.map_add'
  map_smul' := ((omegaMap σ).app (op A)).hom.map_smul'

theorem omegaLinear_d (a : B') :
    omegaLinear σ A (GlobalCrystallineSituation.crysD T (A').obj a) =
      GlobalCrystallineSituation.crysD S A.obj (sameRing σ A a) :=
  omega_d σ A a

/-- Exterior powers of the universal comparison. -/
def exterior (i : ℕ) : ⋀[B']^i ↥(Ω') →ₛₗ[(sameRing σ A).toRingHom] ⋀[B]^i ↥(Ω) :=
  ExteriorAlgebra.powMapₛₗ i _ (omegaLinear σ A)

theorem exterior_wedge (i : ℕ) (v : Fin i → ↥(Ω')) :
    exterior σ A i (exteriorPower.ιMulti B' i v) =
      exteriorPower.ιMulti B i (fun k => omegaLinear σ A (v k)) :=
  ExteriorAlgebra.powMapₛₗ_ιMulti i _ _ v

private theorem base (a : Γ(T.S.scheme, ⊤)) :
    sameRing σ A (GlobalCrystallineSituation.crysBase T (A').obj a) =
      GlobalCrystallineSituation.crysBase S A.obj (σ.base.hom.appTop a) := by
  change (A.obj.toBase.hom ≫ σ.base.hom).appLE ⊤ ⊤
      (le_preimage_top (A.obj.toBase.hom ≫ σ.base.hom) ⊤) a =
    A.obj.toBase.hom.appLE ⊤ ⊤ (le_preimage_top A.obj.toBase.hom ⊤) _
  rw [appLE_top_top, appLE_top_top, Scheme.Hom.comp_appTop]
  rfl

/-- The comparison intertwines the genuine crystalline exterior
differentials. Standard generators span over global sections of the base. -/
theorem exterior_d (i : ℕ) (w : ⋀[B']^i ↥(Ω')) :
    exterior σ A (i+1) ((crysDeRhamComplex T).differential i (A').obj w) =
      (crysDeRhamComplex S).differential i A.obj (exterior σ A i w) := by
  have hw : w ∈ Submodule.span ↥Γ(T.S.scheme, ⊤) (Set.range (crysGen T (A').obj i)) := by
    rw [crysGen_span]
    exact Submodule.mem_top
  let L := (exterior σ A (i+1)).toAddMonoidHom.comp
    ((crysDeRhamComplex T).differential i (A').obj)
  let R := ((crysDeRhamComplex S).differential i A.obj).comp
    (exterior σ A i).toAddMonoidHom
  change L w = R w
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    change exterior σ A (i+1)
        ((crysDeRhamComplex T).differential i (A').obj (crysGen T (A').obj i z)) =
      (crysDeRhamComplex S).differential i A.obj (exterior σ A i (crysGen T (A').obj i z))
    rw [(crysDeRhamComplex T).differential_generator, exterior_wedge, crysGen,
      map_smulₛₗ, exterior_wedge]
    simp only [omegaLinear_d]
    exact ((crysDeRhamComplex S).differential_generator i A.obj
      (fun k => sameRing σ A (z k))).symm
  | zero => exact (map_zero L).trans (map_zero R).symm
  | add y z _ _ hy hz =>
    exact ((map_add L y z).trans (congrArg₂ (· + ·) hy hz)).trans (map_add R y z).symm
  | smul c y _ hy =>
    have hy' : exterior σ A (i+1) ((crysDeRhamComplex T).differential i (A').obj y) =
        (crysDeRhamComplex S).differential i A.obj (exterior σ A i y) := hy
    have hc : (c • y : ⋀[B']^i ↥(Ω')) =
        GlobalCrystallineSituation.crysBase T (A').obj c • y :=
      (algebraMap_smul (B') c y).symm
    change exterior σ A (i+1) ((crysDeRhamComplex T).differential i (A').obj (c • y)) =
      (crysDeRhamComplex S).differential i A.obj (exterior σ A i (c • y))
    rw [hc, (crysDeRhamComplex T).differential_base_smul, map_smulₛₗ, map_smulₛₗ, hy']
    change sameRing σ A (GlobalCrystallineSituation.crysBase T (A').obj c) • _ =
      (crysDeRhamComplex S).differential i A.obj
        (sameRing σ A (GlobalCrystallineSituation.crysBase T (A').obj c) • _)
    rw [base]
    exact ((crysDeRhamComplex S).differential_base_smul i A.obj _ _).symm

/-- The map leaves the coefficient unchanged on every pure tensor. -/
theorem tensorMap_tmul (i : ℕ) (s : (O').val.obj (op (A'))) (w : ⋀[B']^i ↥(Ω')) :
    ((tensorMap σ i).app (op A)).hom
        ((tensorFormsSectionsEquiv O' i (A')).symm (s ⊗ₜ[B'] w)) =
      (tensorFormsSectionsEquiv O i A).symm (s ⊗ₜ[B] exterior σ A i w) := by
  rfl

/-- On unit tensors the tensor presheaf comparison is the exterior power
of the universal comparison in every degree. -/
theorem tensorMap_withUnit (i : ℕ) (w : ⋀[B']^i ↥(Ω')) :
    ((tensorMap σ i).app (op A)).hom (withUnit (A') i w) =
      withUnit A i (exterior σ A i w) := by
  rfl

end

/-- Affine-over-affine objects remain so because the higher base is affine. -/
@[expose] def affineImage [IsAffine T.S.scheme] (A : AffineOverAffineCrystallineThickening S) :
    AffineOverAffineCrystallineThickening T :=
  ⟨(j).obj A.obj, A.property.1, ⟨⊤, isAffineOpen_top _, le_preimage_top _ _⟩⟩

/-- The tensor map on unit crystalline sections commutes with the two
canonical connection differentials on the dense subcategory. -/
theorem tensorMap_affine [IsAffine T.S.scheme] (i : ℕ)
    (A : AffineOverAffineCrystallineThickening S) (z : (forms' i).obj (op ((j).obj A.obj))) :
    ((tensorMap σ (i+1)).app (op A.obj)).hom
        (affineDeRhamDifferential hO' i (affineImage σ A) z) =
      affineDeRhamDifferential hO i A (((tensorMap σ i).app (op A.obj)).hom z) := by
  obtain ⟨w, rfl⟩ := (withUnit ((j).obj A.obj) i).surjective z
  refine (congrArg (((tensorMap σ (i+1)).app (op A.obj)).hom)
    (affine_withUnit (affineImage σ A) i w)).trans ?_
  refine (tensorMap_withUnit σ A.obj (i+1) _).trans ?_
  refine (congrArg (withUnit A.obj (i+1)) (exterior_d σ A.obj i w)).trans ?_
  exact (affine_withUnit A i _).symm.trans (congrArg (affineDeRhamDifferential hO i A)
    (tensorMap_withUnit σ A.obj i w).symm)

theorem tensorPresheafMap_app (i : ℕ) (A : CrystallineThickening S)
    (z : (forms' i).obj (op ((j).obj A))) :
    (tensorPresheafMap σ i).app (op A) (ULift.up z) =
      ULift.up (((tensorMap σ i).app (op A)).hom z) := by rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
