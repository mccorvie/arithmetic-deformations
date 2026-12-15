module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Acyclic
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Direct
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Transport
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Enriched
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Self
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Evaluation
import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import StacksFrontier.AlgebraicGeometry.Cohomology.InjectiveFlasqueModules
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.CategoryTheory.Sites.UniverseLiftColimits
import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.RestrictionUnivLE

/-! # The injective resolution of the enriched complex of forms -/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard CrystalSpace.smooth specialFibre_smooth
  GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  GlobalCris.inverseImage_leftAdjoint ModuleCat.hasLimitsOfSize
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts openLimits_additive lift_additive
universe u
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "σ" => Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of (A₀)))
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology B.scheme.carrier

open HomologicalComplex Stacks.Sheaves.UniverseLift
attribute [local instance] toGB_zero baseModulePresheaf_preservesZero underlying_additive
attribute [local instance 2000] ModuleCat.forget₂PreservesColimitsOfSize
private theorem sheafifyLarge (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1} :=
  Stacks.Topology.hasSheafify_opens.{u+1} X

attribute [local instance] sheafifyLarge

private theorem lift_exact (X : TopCat.{u}) :
    let U := sheafCompose (Opens.grothendieckTopology X) AddCommGrpCat.uliftFunctor.{u+1,u}
    letI : U.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    U.PreservesHomology := by
  intro U
  have : U.Additive := ⟨by intros; rfl⟩
  let J := Opens.grothendieckTopology X
  have : J.WEqualsLocallyBijective AddCommGrpCat.{u+1} :=
    Stacks.SheafOfModules.coefficientLocallyBijective.{u,u,u+1} J
  have : PreservesFiniteLimits (U ⋙ sheafToPresheaf J AddCommGrpCat.{u+1}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J AddCommGrpCat.{u} ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}))
  have : PreservesFiniteLimits U :=
    preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J AddCommGrpCat.{u+1})
  have : PreservesColimitsOfSize.{u,u} U :=
    sheafCompose_uliftFunctor_preservesColimits.{u,u,u,u+1} (J := J)
  have : PreservesFiniteColimits U := PreservesColimitsOfSize.preservesFiniteColimits U
  infer_instance

/-- Sheafification for GB base modules on the special fibre. -/
public theorem baseSheafify (B : CrystalSpace.{u}) :
    HasSheafify (Opens.grothendieckTopology B.scheme.carrier)
      (ModuleCat.{u+1} Γ((specialFibreSituation B).S.scheme, ⊤)) :=
  hasZariskiModuleSheafify (specialFibreSituation B)

attribute [local instance] baseSheafify

/-- Passing from the base-module sheaf to the GB linear complex preserves
quasi-isomorphisms. Detect them on the lifted underlying abelian sheaves. -/
public theorem toGB_quasiIso
    {K L : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) ℕ}
    (q : K ⟶ L) [QuasiIso q] : QuasiIso (((toGB B).mapHomologicalComplex _).map q) := by
  let V := _root_.SheafOfModules.toSheaf.{u} (deRhamBaseRing B.toBase)
  have : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : PreservesFiniteColimits V := PreservesColimitsOfSize.preservesFiniteColimits V
  let W := sheafCompose (JX) AddCommGrpCat.uliftFunctor.{u+1,u}
  have : W.Additive := ⟨by intros; rfl⟩
  have : W.PreservesHomology := lift_exact B.scheme.carrier
  let G := sheafCompose (JX) (forget₂ (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤)) AddCommGrpCat.{u+1})
  have : G.Additive := underlying_additive (X := B.scheme.carrier) (A := Γ((Sp).S.scheme, ⊤))
  have : G.PreservesHomology := underlying_exact (X := B.scheme.carrier) (A := Γ((Sp).S.scheme, ⊤))
  apply (quasiIso_map_iff_of_preservesHomology _ G).mp
  exact inferInstanceAs (QuasiIso ((W.mapHomologicalComplex upN).map
    ((V.mapHomologicalComplex upN).map q)))

private theorem toGB_flasque (M : _root_.SheafOfModules.{u} (deRhamBaseRing B.toBase))
    [Injective M] {U V : B.scheme.Opensᵒᵖ} (i : U ⟶ V) :
    Function.Surjective (((toGB B).obj M).obj.map i) := by
  let p := ((_root_.SheafOfModules.toSheaf.{u} (deRhamBaseRing B.toBase)).obj M).obj
  have h : TopCat.Presheaf.IsFlasque (X := B.scheme.carrier) p :=
    Stacks.Cohomology.isFlasque_of_injective_module _ _
  intro x
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (h.epi i) x.down
  exact ⟨ULift.up y, congrArg ULift.up hy⟩


private theorem transportResolutionOfForms
    (P : Sheaf (zariski (Sp)) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤)) ⥤
      Sheaf (Opens.grothendieckTopology (Sp).X.carrier) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤)))
    [P.Additive] [P.PreservesInjectiveObjects]
    (p : P ⋙ sheafToPresheaf (Opens.grothendieckTopology (Sp).X.carrier) _ ≅
      sheafToPresheaf (zariski (Sp)) _ ⋙ (closedOpen (Sp)).op.ran)
    {E : GlobalCris.Crystal Sp} {D : TensorTower (selfEmbedding (Sp))}
    (L : LinearRealization D E)
    {Ω K : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) ℕ}
    (q : Ω ⟶ K) [QuasiIso q] [∀ n, Injective (K.X n)]
    (e : DerivedCategory.Plus.ι.obj (P.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf)) ≅
          DerivedCategory.Q.obj ((((toGB B).mapHomologicalComplex _).obj Ω).extend
            ComplexShape.embeddingUpNat)) :
    let G := sheafToPresheaf (zariski (Sp)) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤))
    let U := (Functor.whiskeringRight B.scheme.Opensᵒᵖ _ _).obj (liftScalars σ)
    ∃ g : (U.mapHomologicalComplex upZ).obj
          (((baseModulePresheaf B.toBase).mapHomologicalComplex _).obj
            (K.extend ComplexShape.embeddingUpNat)) ⟶
        ((G ⋙ (closedOpen (Sp)).op.ran).mapHomologicalComplex upZ).obj
          (injectiveResolution L.sheaf).cochainComplex, QuasiIso g := by
  intro G U
  let V := toGB B
  let J := injectiveResolution L.sheaf
  let W := sheafToPresheaf (Opens.grothendieckTopology (Sp).X.carrier) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤))
  have : V.Additive := ⟨by intros; rfl⟩
  let q' := (V.mapHomologicalComplex upN).map q
  have : QuasiIso q' := toGB_quasiIso q
  let s := HomologicalComplex.extendMap q' ComplexShape.embeddingUpNat
  have : QuasiIso s := (quasiIso_extendMap_iff _ _).mpr inferInstance
  let Y : CochainComplex _ ℤ :=
    (V.mapHomologicalComplex upZ).obj (K.extend ComplexShape.embeddingUpNat)
  have : IsIso (DerivedCategory.Q.map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mpr inferInstance
  let w := asIso (DerivedCategory.Q.map s)
  let d := e ≪≫
    w ≪≫ DerivedCategory.Q.mapIso
      (mapExtendIso V K ComplexShape.embeddingUpNat).symm
  obtain ⟨f,hf⟩ := directImageMap P L.sheaf Y d
  let Z : CochainComplex _ ℤ := (P.mapHomologicalComplex upZ).obj J.cochainComplex
  have hz (n : ℤ) : Injective (Z.X n) := P.injective_obj _
  have hz' : Z.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => P.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  have hy : Y.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => V.map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0 i hi)
  have hZar : EnoughInjectives (Sheaf (JX) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤))) :=
    enoughZariskiModuleInjectives (Sp)
  have h : QuasiIso ((W.mapHomologicalComplex _).map f) :=
    @sections_quasiIso B.scheme.carrier Γ((Sp).S.scheme, ⊤) _ _ _ hZar Y Z hy hz' hz f hf
      (fun n {_ _} i => toGB_flasque ((K.extend ComplexShape.embeddingUpNat).X n) i)
  let a := (NatIso.mapHomologicalComplex p upZ).app J.cochainComplex
  exact ⟨(W.mapHomologicalComplex _).map f ≫ a.hom, (quasiIso_iff_comp_right _ a.hom).mpr h⟩

/-- Transport the enriched derived direct image to the resolution of
forms specified in the completed criterion, on the level of presheaves.
The two equations are precisely the unexposed formulas in GB Sec6. -/
public theorem resolvedFormsOfFormula (hI : InverseFormula (Sp)) (hP : PlusFormula (Sp))
    {E : GlobalCris.Crystal Sp} {D : TensorTower (selfEmbedding (Sp))}
    (L : LinearRealization D E)
    {Ω K : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) ℕ}
    (q : Ω ⟶ K) [QuasiIso q] [∀ n, Injective (K.X n)]
    (e : (inverseImage (Sp)).rightAdjoint.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj L.sheaf) ≅
          (toDerivedPlus _).obj (((toGB B).mapHomologicalComplex _).obj Ω)) :
    let G := sheafToPresheaf (zariski (Sp)) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤))
    let U := (Functor.whiskeringRight B.scheme.Opensᵒᵖ _ _).obj (liftScalars σ)
    ∃ g : (U.mapHomologicalComplex upZ).obj
          (((baseModulePresheaf B.toBase).mapHomologicalComplex _).obj
            (K.extend ComplexShape.embeddingUpNat)) ⟶
        ((G ⋙ (closedOpen (Sp)).op.ran).mapHomologicalComplex upZ).obj
          (injectiveResolution L.sheaf).cochainComplex, QuasiIso g := by
  have := directImage_injectives _ hI
  exact transportResolutionOfForms (inverseImage (Sp)).rightAdjoint (directImageIso _ hI) L q
    (DerivedCategory.Plus.ι.mapIso e ≪≫ eqToIso (hP _))

attribute [local instance] closedPush_right closedPush_inj

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Compute the direct image of the same
linear realization by the GB projection and evaluation on the self-embedding.
This gives the comparison on the specified forms resolution without any
hypothesis about the bodies of the two GB functors. -/
public theorem resolvedForms
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (T : GlobalCris.TwistedDeRham conn)
    {E : GlobalCris.Crystal Sp} {D : TensorTower (selfEmbedding (Sp))}
    (L : LinearRealization D E)
    {Ω K : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) ℕ}
    (q : Ω ⟶ K) [QuasiIso q] [∀ n, Injective (K.X n)]
    (ha : GlobalCris.Association E M conn)
    (hc : IsLinearDeRham T (((toGB B).mapHomologicalComplex _).obj Ω)) :
    let G := sheafToPresheaf (zariski (Sp)) (ModuleCat.{u+1} Γ((Sp).S.scheme, ⊤))
    let U := (Functor.whiskeringRight B.scheme.Opensᵒᵖ _ _).obj (liftScalars σ)
    ∃ g : (U.mapHomologicalComplex upZ).obj
          (((baseModulePresheaf B.toBase).mapHomologicalComplex _).obj
            (K.extend ComplexShape.embeddingUpNat)) ⟶
        ((G ⋙ (closedOpen (Sp)).op.ran).mapHomologicalComplex upZ).obj
          (injectiveResolution L.sheaf).cochainComplex, QuasiIso g := by
  have : IsAffine (Sp).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (A₀))))
  obtain ⟨a⟩ := ADIVComparison.selfDirect D E L
  obtain ⟨b⟩ := ADIVComparison.selfForms ha D L T _ hc
  exact transportResolutionOfForms (closedPush (Sp)) (closedPushIso (Sp)) L q
    (a ≪≫ DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso b))

end Masullo.ADIV.CoefficientReduction
