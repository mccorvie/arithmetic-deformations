module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleUniverseComparison
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomologyComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
Forgetting coefficients in the finite crystalline terms of ADIV §5.3.
We derive the comparison from the small-site 03FD calculation and the exact
base change theorem on bounded below complexes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

-- Descent of preservation along a reflective localization, applied to
-- module sheafification below.
private theorem colimits_of_localization {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [IsIso adj.counit] (F : B ⥤ C)
    [HasFiniteColimits A] [PreservesFiniteColimits (L ⋙ F)] : PreservesFiniteColimits F := by
  have : L.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
  refine ⟨fun _ => ⟨fun {K} => ?_⟩⟩
  let e : (K ⋙ R) ⋙ L ≅ K := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor
  have : PreservesColimit ((K ⋙ R) ⋙ L) F :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit (K ⋙ R)))
      (isColimitOfPreserves (L ⋙ F) (colimit.isColimit (K ⋙ R)))
  exact preservesColimit_of_iso_diagram _ e

end

section Site

variable (U : GlobalCrystallineSituation.{u})
local notation "A" => toAbelianSheaf U
local notation "G" => baseModuleGlobalSections U

section

private theorem forget_colimits : PreservesFiniteColimits A := by
  let R := SmallSite.structureSheaf U
  have := preservesFiniteColimits_of_natIso
    (PresheafOfModules.sheafificationCompToSheaf.{u+1} (R := R) (𝟙 R.obj)).symm
  exact colimits_of_localization
    (PresheafOfModules.sheafificationAdjunction.{u+1} (R := R) (𝟙 R.obj)) _

-- The underlying abelian group of sections has the universal property
-- of the limit over the small crystalline site.
private def evaluationCone (M : ModuleSheaf U) : Cone ((A).obj M).obj where
  pt := (G ⋙ (forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat.{u+1})).obj M
  π :=
    { app W := AddCommGrpCat.ofHom
        { toFun := fun s : M.sections => s.eval W
          map_add' := fun _ _ => rfl
          map_zero' := rfl }
      naturality := by
        intro W Z f
        exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
          (M.val.sections_property s f).symm) }

private def evaluationLimit (M : ModuleSheaf U) : IsLimit (evaluationCone U M) where
  lift c := AddCommGrpCat.ofHom
    { toFun := fun x => M.val.sectionsMk (fun W => c.π.app W x)
        (fun _ _ f => ConcreteCategory.congr_hom (c.w f) x)
      map_add' := fun _ _ => PresheafOfModules.sections_ext _ _ fun W => (c.π.app W).hom.map_add _ _
      map_zero' := PresheafOfModules.sections_ext _ _ fun W => (c.π.app W).hom.map_zero }
  fac _ _ := rfl
  uniq _ _ he := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    PresheafOfModules.sections_ext _ _ fun W => ConcreteCategory.congr_hom (he W) x)

private def sectionsForget :
    G ⋙ forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat ≅ A ⋙ globalSections U := by
  refine NatIso.ofComponents (fun M => (evaluationLimit U M).conePointUniqueUpToIso
    (Sheaf.isLimitConeΓ ((A).obj M))) ?_
  intro M N f
  apply (Sheaf.isLimitConeΓ ((A).obj N)).hom_ext
  intro W
  let q (B : ModuleSheaf U) := Sheaf.isLimitConeΓ ((A).obj B)
  let e (B : ModuleSheaf U) := (evaluationLimit U B).conePointUniqueUpToIso (q B)
  let a := (baseModuleGlobalSections U ⋙
    forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat).map f
  have h (B : ModuleSheaf U) :
      (e B).hom ≫ Sheaf.ΓRes ((A).obj B) W = (evaluationCone U B).π.app W :=
    IsLimit.conePointUniqueUpToIso_hom_comp (evaluationLimit U B) (q B) W
  have ha : a ≫ (evaluationCone U N).π.app W =
      (evaluationCone U M).π.app W ≫ ((A).map f).hom.app W :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)
  refine ((Category.assoc a _ _).trans (congrArg (a ≫ ·) (h N))).trans (ha.trans ?_)
  symm
  refine (Category.assoc (e M).hom _ _).trans ?_
  refine (congrArg ((e M).hom ≫ ·) (Sheaf.ΓRes_naturality ((A).map f) W)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((A).map f).hom.app W) (h M))

private theorem acyclic_forget (M : ModuleSheaf U) (h : Injective M) :
    (globalSections U).rightAcyclic ((A).obj M) := by
  rw [Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived]
  rintro (_ | n) hn
  · exact False.elim ((lt_irrefl 0) hn)
  exact ((A ⋙ globalSections U).isZero_rightDerived_obj_injective_succ n M).of_iso
    ((abelianComparisonIso U (n+1)).app M).symm

end

attribute [local instance] forget_colimits

/-- Forgetting the base action after deriving module sections is naturally
isomorphic to deriving the sections of the underlying abelian sheaf. -/
def derivedSectionsForget :
    derivedModuleGlobalSections U ⋙
      (forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat).mapDerivedCategoryPlus ≅
      A ⋙ derivedGlobalSections U :=
  let e := Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso
    A (forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat) G
    (globalSections U) (sectionsForget U).symm (acyclic_forget U)
  let d : Plus.singleFunctor (ModuleSheaf U) 0 ⋙ (A).mapDerivedCategoryPlus ≅
      A ⋙ Plus.singleFunctor (Sheaf (smallTopology U) AddCommGrpCat.{u+1}) 0 :=
    (TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
      ((A).mapDerivedCategorySingleFunctor 0)
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight d _ ≪≫ Functor.associator _ _ _

/-- The module forget comparison for an arbitrary coefficient sheaf,
at the universe in which 07MW takes its input. -/
def liftedSectionsForget (F : SheafOfModules.{u} (SmallSite.structureSheaf U)) :
    (forget₂ (ModuleCat.{u+1} Γ(U.S.scheme, ⊤)) AddCommGrpCat).mapDerivedCategoryPlus.obj
      (moduleULiftDerivedGlobalSections U F) ≅
    (derivedGlobalSections U).obj (abelianSheaf F) :=
  (derivedSectionsForget U).app ((moduleULift U).obj F)

end Site

section Scalars

variable {R D : Type u} [CommRing R] [CommRing D]

/-- Restricting scalars before forgetting them has no effect in the unbounded
derived category. This also treats the transport along the Γ-Spec isomorphism. -/
def forgetRestriction (r : R →+* D) (K : DerivedCategory (ModuleCat.{u+1} D)) :
    (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars r).mapDerivedCategory.obj K) ≅
      (forget₂ (ModuleCat.{u+1} D) AddCommGrpCat).mapDerivedCategory.obj K :=
  (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars r)
    (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat)).app K

variable (p : Nat.Primes)
local instance forgetLiftFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) {Z : Scheme.{u}}
  (g : Z ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation:max "T" n:arg => finiteSite p γ g n

/-- The actual finite crystalline term over D/pⁿ⁺¹, forgotten to D(Ab),
is the image of abelian crystalline sections under the inclusion of D⁺. -/
def quotientLevelForget (n : ℕ) :
    (forget₂ (ModuleCat.{u+1} (D ⧸ P ^ (n+1))) AddCommGrpCat).mapDerivedCategory.obj
        (quotientLevel p γ g n) ≅
      Plus.ι.obj ((derivedGlobalSections (T n)).obj
        (abelianSheaf (SheafOfModules.unit (SmallSite.structureSheaf (T n))))) :=
  let F := SheafOfModules.unit (SmallSite.structureSheaf (T n))
  forgetRestriction (Scheme.ΓSpecIso (CommRingCat.of (D ⧸ P ^ (n+1)))).inv.hom
      (Plus.ι.obj (moduleULiftDerivedGlobalSections (T n) F)) ≪≫
    Plus.ι.mapIso (liftedSectionsForget (T n) F)

end Scalars

end Masullo.ADIV.PrimeComparison.CrystallineTower
