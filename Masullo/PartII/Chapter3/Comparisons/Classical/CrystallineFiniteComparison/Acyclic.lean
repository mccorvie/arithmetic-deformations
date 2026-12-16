module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Transport
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.AmbientAffineAcyclic07MW
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-!
Computing the linear ambient complex on affine opens. The comparison with
an injective resolution can be detected after forgetting scalars since the
ambient PD forms and the underlying injectives are both acyclic there.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory HomologicalComplex
open Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

universe u

attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

-- Adapt the private free-module argument in Sec5b_CrystallineLinear_Acyclic
-- to the free abelian sheaf on a representable, as in Stacks 03FD.
open CategoryTheory.Abelian
open scoped TensorProduct

section

universe w
variable (R : Type u) [CommRing R]

private def free : AddCommGrpCat.{max w u} ⥤ ModuleCat.{max w u} R where
  obj M := ModuleCat.of R (R ⊗[ℤ] M)
  map f := ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lTensor R R f.hom.toIntLinearMap)
  map_id _ := ModuleCat.hom_ext TensorProduct.AlgebraTensorModule.lTensor_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r m
    rfl

private def freeAdj : free.{u,w} R ⊣ forget₂ (ModuleCat.{max w u} R) AddCommGrpCat :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N => ModuleCat.homEquiv.trans
        ((TensorProduct.AlgebraTensorModule.lift.equiv ℤ R ℤ R M N).toEquiv.symm.trans
          ((LinearMap.ringLmapEquivSelf R ℤ (M →ₗ[ℤ] N)).toEquiv.trans
            { toFun := fun f => AddCommGrpCat.ofHom f.toAddMonoidHom
              invFun := fun f => f.hom.toIntLinearMap
              left_inv _ := rfl
              right_inv _ := rfl }))
      homEquiv_naturality_left_symm := by
        intro M M' N f g
        apply ModuleCat.hom_ext
        apply TensorProduct.AlgebraTensorModule.ext
        intro r m
        rfl
      homEquiv_naturality_right := by intros; rfl }

private theorem free_mono (S : ShortComplex AddCommGrpCat.{max w u}) (h : S.Exact)
    [Mono S.f] [Module.IsTorsionFree ℤ S.X₃] : Mono ((free.{u,w} R).map S.f) := by
  refine (ModuleCat.mono_iff_injective _).2
    (LinearMap.lTensor_injective_of_exact_of_flat S.g.hom.toIntLinearMap.rangeRestrict
      S.g.hom.toIntLinearMap.surjective_rangeRestrict S.f.hom.toIntLinearMap
      ((AddCommGrpCat.mono_iff_injective _).mp inferInstance) ?_ R)
  intro x
  change (S.g.hom.toIntLinearMap.rangeRestrict x = 0) ↔ x ∈ Set.range S.f.hom
  rw [Subtype.ext_iff]
  exact S.ab_exact_iff_function_exact.mp h x

end

section

universe t v w
variable {C : Type t} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Type u) [CommRing R]
  [HasSheafify J (ModuleCat.{max t w u} R)]
  [HasSheafify J AddCommGrpCat.{max t w u}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{max t w u} R) AddCommGrpCat.{max t w u})]

variable [HasExt.{max t w u} (Sheaf J AddCommGrpCat.{max t w u})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max t w u})]

private theorem ext_vanish (I : Sheaf J (ModuleCat.{max t w u} R)) [Injective I]
    (X : Sheaf J AddCommGrpCat.{max t w u}) (hX : ∀ U, Module.IsTorsionFree ℤ (X.obj.obj U))
    (n : ℕ) (e : Ext.{max t w u} X ((forgetAction J R).obj I) (n+1)) : e = 0 := by
  refine ModuleSheafCohomology.ext_eq_zero_of_adjunction _ _
    (Sheaf.adjunction J (freeAdj.{u,max t w} R))
    (fun F => ∀ U, Module.IsTorsionFree ℤ (F.obj.obj U))
    (fun f _ h => ModuleSheafCohomology.isTorsionFree_of_mono J f h)
    (ModuleSheafCohomology.exists_isTorsionFree_epi J) ?_ I n X hX e
  intro S hS hP
  have := hS.mono_f
  let L := free.{u,max t w} R
  have (U : Cᵒᵖ) : Mono ((Functor.whiskerRight S.f.hom L).app U) := by
    let E := sheafToPresheaf J AddCommGrpCat.{max t w u} ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{max t w u}).obj U
    obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
      inferInstance S hS
    have : Module.IsTorsionFree ℤ (S.map E).X₃ := hP U
    have : Mono (S.map E).f := hm
    exact free_mono.{u,max t w} R (S.map E) he
  have : Mono (Functor.whiskerRight S.f.hom L) := NatTrans.mono_of_mono_app _
  exact Functor.map_mono (presheafToSheaf J (ModuleCat.{max t w u} R))
    (Functor.whiskerRight S.f.hom L)

end

variable {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S)
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "J" => Opens.grothendieckTopology B.obj.thickening.target.scheme
local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "K" => explicitComplex B
local notation "U" => underlying A J
local notation "upZ" => ComplexShape.up ℤ

local instance enoughAb : EnoughInjectives (Sheaf J AddCommGrpCat.{u+1}) :=
  Sheaf.enoughInjectives_of_small.{u+1,u+1,u,u,u+2} _ _

private theorem forms_acyclic (W : B.obj.thickening.target.scheme.Opens) (hw : IsAffineOpen W)
    (n : ℤ) : ((sheafSections J AddCommGrpCat.{u+1}).obj (op W)).rightAcyclic
      ((U).obj ((K).obj.X n)) := by
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  intro i hi
  let E := (sheafSections J AddCommGrpCat.{u+1}).obj (op W)
  let e := (CrystallineThickening.abelianAmbientRestriction B).mapIso
    ((HomologicalComplex.eval _ upZ n).mapIso
      ((CochainComplex.Plus.ι _).mapIso (Model.complexForget hO)))
  exact ((crystalDeRhamSheafData hO).isZero_rightDerived_sections_abelianAmbientRestriction_complex_X
    B (isLocallyQuasiCoherent_of_isQuasicoherentOnSite O hO) W hw n i hi).of_iso
      ((E.rightDerived i).mapIso e)

private theorem resolution_acyclic (W : B.obj.thickening.target.scheme.Opens)
    (I : Sheaf J (ModuleCat.{u+1} A)) [Injective I] :
    ((sheafSections J AddCommGrpCat.{u+1}).obj (op W)).rightAcyclic ((U).obj I) := by
  have : CategoryTheory.HasExt.{u+1} (Sheaf J AddCommGrpCat.{u+1}) :=
    CategoryTheory.hasExt_of_enoughInjectives.{u+1} _
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  intro i hi
  obtain ⟨e⟩ := Stacks.Cohomology.FreeYonedaUnivLE.nonempty_extFunctorObj_iso_rightDerived_sections_of_enoughInjectives.{u+1}
    J W i
  refine IsZero.of_iso ?_ (e.app _).symm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
  let Z := (Stacks.Cohomology.FreeYonedaUnivLE.freeYoneda.{u+1} J).obj W
  have hZ : ∀ V, Module.IsTorsionFree ℤ (Z.obj.obj V) :=
    ModuleSheafCohomology.isTorsionFree_sheafify.{u,u,u+1} J _ fun V => by
      change Module.IsTorsionFree ℤ (FreeAddCommGroup (ULift.{u+1} (V.unop ⟶ W)))
      exact Module.Flat.isTorsionFree
  have : Subsingleton (Ext.{u+1} Z ((U).obj I) (n+1)) :=
    subsingleton_of_forall_eq 0 (ext_vanish.{u,u,u,u+1} J A I Z hZ n)
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Ext.{u+1} Z ((U).obj I) (n+1)))

/-- Affine evaluation of the linear ambient complex computes derived
evaluation, for any bounded-below termwise injective resolution. -/
public theorem ambient_affine (W : B.obj.thickening.target.scheme.Opens) (hw : IsAffineOpen W)
    (I : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} A)))
    (a : (K).obj ⟶ I.obj) (ha : QuasiIso a) (hi : ∀ n, Injective (I.obj.X n)) :
    QuasiIso ((((sheafSections J (ModuleCat.{u+1} A)).obj (op W)).mapHomologicalComplex upZ).map a) := by
  apply (quasiIso_map_iff_of_preservesHomology _ (ab A)).mp
  let E := (sheafSections J AddCommGrpCat.{u+1}).obj (op W)
  have : (U).PreservesHomology := by
    have := limitsAmbient B
    have := colimitsAmbient B
    infer_instance
  exact E.quasiIso_mapHomologicalComplex_of_rightAcyclic
    (((U).mapHomologicalComplex upZ).map a)
    ((U).mapCochainComplexPlus.obj K).property ((U).mapCochainComplexPlus.obj I).property
    (forms_acyclic B W hw) (fun n => resolution_acyclic B W (I.obj.X n))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
