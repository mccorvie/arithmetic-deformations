module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.DerivedCollapse

/-!
# Étale sections of a resolution with arbitrary module coefficients

ADII v1, Theorem 9.3.1, p. 26. The coefficient ring need not be flat over the
integers. We use the torsion-free resolution argument of Stacks, Tag 03FD,
for the free abelian sheaf on a representable. This permits the same
coefficient universe as the morphisms in the small étale site. The proof
specializes the argument of StacksFrontier's `ModuleSheafAcyclicity` to
commutative rings using Mathlib's extension of scalars from `ℤ`.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry
open ModuleSheafCohomology
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "Mod₀" R:arg => (ModuleCat R : Type 1)
local notation "forg" R:arg => forget₂ (Mod₀ R) Ab₀

section Coefficients

variable (R : Type) [CommRing R]

private def integralModules : Ab₀ ⥤ Mod₀ ℤ where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap

private def integralAdj : integralModules ⊣ forg ℤ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun A B => (forg ℤ).asEquivalence.fullyFaithfulFunctor.homEquiv
      (X := integralModules.obj A) (Y := B)
    homEquiv_naturality_left_symm := by
      intro A B C f g
      let e := (forg ℤ).asEquivalence.fullyFaithfulFunctor
      apply (forg ℤ).map_injective
      rw [Functor.map_comp]
      exact ((e.homEquiv (X := integralModules.obj A) (Y := C)).apply_symm_apply (f ≫ g)).trans
        (congrArg (f ≫ ·)
          ((e.homEquiv (X := integralModules.obj B) (Y := C)).apply_symm_apply g).symm)
    homEquiv_naturality_right := by intros; rfl }

private def extendAb : Ab₀ ⥤ Mod₀ R :=
  integralModules ⋙ ModuleCat.extendScalars (Int.castRingHom R)

private def extendAbAdj : extendAb R ⊣ forg R :=
  integralAdj.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R))

private theorem extendAb_mono (S : ShortComplex Ab₀) (hS : S.Exact)
    [Mono S.f] [Module.IsTorsionFree ℤ S.X₃] :
    Mono ((extendAb R).map S.f) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  exact lTensor_injective_of_exact_of_isTorsionFree
    S.f.hom.toIntLinearMap S.g.hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)
    (S.ab_exact_iff_function_exact.mp hS)
    ((ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R))

end Coefficients

section Acyclicity

variable {X : Scheme.{0}} (R : Type) [CommRing R]
local notation "J" => X.smallEtaleTopology

/-- Forgetting scalars preserves sheaves with small coefficients on the small étale site. -/
theorem relHasSheafCompose (X : Scheme.{0}) :
    X.smallEtaleTopology.HasSheafCompose (forg R) := by
  have : (forg R).IsRightAdjoint := (extendAbAdj R).isRightAdjoint
  exact hasSheafCompose_of_preservesLimitsOfSize _

attribute [local instance] relHasSheafCompose

local notation "U₀" => sheafCompose J (forg R)

/-- The free abelian sheaf on an étale object is sectionwise torsion free.
Thus the adjunction argument only needs tensor products to preserve a
monomorphism when the quotient is torsion free. -/
private theorem injective_underlying_H (I : Sheaf J (Mod₀ R)) [Injective I] (T : X.Etale)
    (n : ℕ) : IsZero (Sheaf.H'.{0} ((U₀).obj I) (n + 1) T) := by
  let P := yoneda.obj T ⋙ AddCommGrpCat.free
  let A := (presheafToSheaf J Ab₀).obj P
  have hA : ∀ U, Module.IsTorsionFree ℤ (A.obj.obj U) :=
    isTorsionFree_sheafify J P fun V => by
      change Module.IsTorsionFree ℤ (FreeAddCommGroup (V.unop ⟶ T))
      exact Module.Flat.isTorsionFree
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun e => ?_
  refine ext_eq_zero_of_adjunction _ _ (Sheaf.adjunction J (extendAbAdj R))
    (fun F : Sheaf J Ab₀ => ∀ U, Module.IsTorsionFree ℤ (F.obj.obj U))
    (fun f _ hG => isTorsionFree_of_mono J f hG) (exists_isTorsionFree_epi J)
    ?_ I n A hA e
  intro S hS hP
  have := hS.mono_f
  have (U : X.Etaleᵒᵖ) : Mono ((Functor.whiskerRight S.f.hom (extendAb R)).app U) := by
    let E := sheafToPresheaf J Ab₀ ⋙ (evaluation _ _).obj U
    obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
      inferInstance S hS
    have : Module.IsTorsionFree ℤ (S.map E).X₃ := hP U
    have : Mono (S.map E).f := hm
    exact extendAb_mono R (S.map E) he
  have : Mono (Functor.whiskerRight S.f.hom (extendAb R)) := NatTrans.mono_of_mono_app _
  exact Functor.map_mono (presheafToSheaf J (Mod₀ R)) (Functor.whiskerRight S.f.hom (extendAb R))

private theorem forget_left : (U₀).IsLeftAdjoint := by
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{0,0,0} (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forg ℤ))
  let e : Sheaf.composeAndSheafify J (forg R) ≅ U₀ :=
    Functor.isoWhiskerLeft U₀ (asIso (sheafificationAdjunction J Ab₀).counit)
  exact ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint

private theorem injective_underlying_acyclic (T : X.Etale)
    (I : Sheaf J (Mod₀ R)) [Injective I] :
    ((sheafSections J Ab₀).obj (op T)).rightAcyclic ((U₀).obj I) := by
  refine (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).2 ?_
  rintro (_ | n) hn
  · exact (Nat.lt_irrefl 0 hn).elim
  exact (injective_underlying_H R I T n).of_iso
    (Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
      J ((U₀).obj I) (n + 1) T).symm

variable {R}

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For arbitrary coefficients, evaluating
a nonnegative injective resolution over an étale object computes, on
forgetting scalars, the cohomology of the underlying abelian sheaf. -/
def relModuleResolutionHomologyIso {F : Sheaf J (Mod₀ R)} (I : InjectiveResolution F)
    (T : X.Etale) (n : ℕ) :
    (forg R).obj (((((sheafSections J (Mod₀ R)).obj (op T)).mapHomologicalComplex
      (.up ℕ)).obj I.cocomplex).homology n) ≅ Sheaf.H'.{0} ((U₀).obj F) n T := by
  let G := (sheafSections J (Mod₀ R)).obj (op T)
  let H := (sheafSections J Ab₀).obj (op T)
  have : (U₀).Additive := ⟨by intros; rfl⟩
  have : (U₀).IsRightAdjoint := (Sheaf.adjunction J (extendAbAdj R)).isRightAdjoint
  have : (U₀).IsLeftAdjoint := forget_left R
  have : (forg R).PreservesHomology := Functor.preservesHomologyOfExact _
  let e : G ⋙ (forg R) ≅ U₀ ⋙ H := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  exact (forg R).mapIso (I.isoRightDerivedObj G n).symm ≪≫
    ((Functor.rightDerivedCompIso G (forg R) n).symm.app F) ≪≫
    (Functor.rightDerivedIsoOfNatIso e n).app F ≪≫
    (Stacks.Cohomology.AcyclicCollapse.rightDerivedCompIsoOfAcyclic U₀ H
      (fun I _ => injective_underlying_acyclic R T I) n).app F ≪≫
    (Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections
      J ((U₀).obj F) n T).symm

end Acyclicity

end Masullo.ADII.Scholze
