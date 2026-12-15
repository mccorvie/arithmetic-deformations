module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Sheaves
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomologyComparison
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-!
Coefficient comparison on both sites. The 03FD argument below specializes
StacksFrontier's ExtendScalarsFromInt, ModuleSheafAcyclicity and
InjectiveModuleGlobalSections to the universes needed here. It uses the
resolving class of sectionwise torsion-free abelian sheaves.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat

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

/-- Forgetting the action on sheaves is left exact. -/
theorem limitsForget : PreservesFiniteLimits (forgetAction.{max t w u} J R) := by
  have h := (Sheaf.adjunction J (freeAdj.{u,max t w} R)).isRightAdjoint
  unfold forgetAction
  infer_instance

/-- Coextension of scalars gives right exactness of the forgetful functor. -/
theorem colimitsForget : PreservesFiniteColimits (forgetAction.{max t w u} J R) := by
  let U := forget₂ (ModuleCat.{max t w u} R) AddCommGrpCat.{max t w u}
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{max t w} (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{max t w u} ℤ) AddCommGrpCat.{max t w u}))
  let e : Sheaf.composeAndSheafify J U ≅ forgetAction J R :=
    Functor.isoWhiskerLeft (forgetAction J R)
      (asIso (sheafificationAdjunction J AddCommGrpCat.{max t w u}).counit)
  have := (ModuleCat.restrictCoextendScalarsAdj.{max t w} (Int.castRingHom R)).isRightAdjoint
  have := adj.isRightAdjoint
  have := ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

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

/-- An injective sheaf of modules has acyclic underlying abelian sheaf for Γ. -/
theorem acyclicForget [HasGlobalSectionsFunctor J AddCommGrpCat.{max t w u}]
    [(Sheaf.Γ J AddCommGrpCat.{max t w u}).Additive]
    (I : Sheaf J (ModuleCat.{max t w u} R)) [Injective I] :
    (Sheaf.Γ J AddCommGrpCat.{max t w u}).rightAcyclic ((forgetAction J R).obj I) := by
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  rintro (_ | n) h
  · exact False.elim ((lt_irrefl 0) h)
  let Z := (constantSheaf J AddCommGrpCat.{max t w u}).obj
    (AddCommGrpCat.of (ULift.{max t w u} ℤ))
  have : Subsingleton (Ext.{max t w u} Z ((forgetAction J R).obj I) (n+1)) :=
    subsingleton_of_forall_eq 0 (ext_vanish J R I Z
      (ModuleSheafCohomology.isTorsionFree_sheafify J _
        (fun _ => (Module.Flat.isTorsionFree : Module.IsTorsionFree ℤ (ULift.{max t w u} ℤ)))) n)
  have hZ : IsZero ((extFunctorObj Z (n+1)).obj ((forgetAction J R).obj I)) :=
    AddCommGrpCat.isZero_of_subsingleton
      (AddCommGrpCat.of (Ext.{max t w u} Z ((forgetAction J R).obj I) (n+1)))
  exact hZ.of_iso
    ((ModuleSheafCohomology.rightDerivedIso
      (Stacks.Cohomology.GlobalSections.globalSectionsCorepresentation.{max w u} J) (n+1)).app _ ≪≫
        (ModuleSheafCohomology.rightDerivedCoyonedaSuccIso Z n).app _)

end

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear
