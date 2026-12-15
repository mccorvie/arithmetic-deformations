module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import Mathlib.CategoryTheory.Sites.Adjunction
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! The affine calculation of ADIV Lemma 3.1.4, p. 15, for the affine
schemes of §4.2. We give the argument of §3 for an arbitrary resolution
and underlying additive structure sheaf, so it applies to every smooth site. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

attribute [local instance] HasDerivedCategory.standard
namespace ChartDiagram
variable {A : Type u} [CommRing A]

open TensorProduct

private def tensorAMod (A : Type u) [CommRing A] : AddCommGrpCat.{u} ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (A ⊗[ℤ] M)
  map φ := ModuleCat.ofHom (LinearMap.baseChange A φ.hom.toIntLinearMap)
  map_id M := by
    refine ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun a m => ?_)
    rfl
  map_comp φ ψ := by
    refine ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun a m => ?_)
    rfl

private def tensorAModAdj (A : Type u) [CommRing A] :
    tensorAMod A ⊣ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := fun φ => AddCommGrpCat.ofHom
            ((φ.hom.restrictScalars ℤ).comp (TensorProduct.mk ℤ A M 1)).toAddMonoidHom
          invFun := fun ψ => ModuleCat.ofHom (LinearMap.liftBaseChange A ψ.hom.toIntLinearMap)
          left_inv := fun φ => by
            refine ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun a m => ?_)
            let φ' : A ⊗[ℤ] M →ₗ[A] N := φ.hom
            change a • φ' (1 ⊗ₜ[ℤ] m) = φ' (a ⊗ₜ[ℤ] m)
            rw [← φ'.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          right_inv := fun ψ => by
            refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => ?_)
            let x : N := ψ.hom m
            change (1 : A) • x = x
            rw [one_smul] }
      homEquiv_naturality_left_symm := fun {M₁ M₂ N} g ψ => by
        refine ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun a m => ?_)
        let x : N := ψ.hom (g.hom m)
        change a • x = a • x
        rfl
      homEquiv_naturality_right := fun {M N₁ N₂} φ g => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => ?_)
        rfl }

section
variable (S : Scheme.{u})
local notation "extendAb" => Sheaf.composeAndSheafify (Opens.grothendieckTopology S) (tensorAMod A)
local notation "adjAb" => Sheaf.adjunction (Opens.grothendieckTopology S) (tensorAModAdj A)

private theorem U_Ab_preservesEpi
    {F₁ F₂ : Sheaf (Opens.grothendieckTopology S) (ModuleCat.{u} A)}
    (φ : F₁ ⟶ F₂) [Epi φ] :
    Epi ((sheafCompose (Opens.grothendieckTopology S)
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).map φ) := by
  have : IsGrothendieckAbelian.{u}
      (Sheaf (Opens.grothendieckTopology S) (ModuleCat.{u} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} _ (ModuleCat.{u} A)
  have : IsGrothendieckAbelian.{u}
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} _ AddCommGrpCat.{u}
  have hloc : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} A) φ).2 inferInstance
  refine (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} ((sheafCompose (Opens.grothendieckTopology S)
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).map φ)).1 ?_
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff] at hloc ⊢
  refine ⟨fun {W} s p hp => ?_⟩
  let s' : F₂.obj.obj (op W) := s
  have hcov := hloc.imageSieve_mem s' p hp
  obtain ⟨V, hV, ⟨t, ht⟩, hpV⟩ := hcov
  exact ⟨V, hV, ⟨t, ht⟩, hpV⟩

private theorem ext_eq_zero_U_Ab :
    let J := Opens.grothendieckTopology S
    have : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J AddCommGrpCat.{u}
    ∀ (I : Sheaf J (ModuleCat.{u} A)) [Injective I] (k : ℕ)
      (X_tf : Sheaf J AddCommGrpCat.{u}),
      (∀ W, Module.IsTorsionFree ℤ (X_tf.obj.obj W)) →
      ∀ e : Abelian.Ext.{u} X_tf ((sheafCompose (Opens.grothendieckTopology S)
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).obj I) (k + 1), e = 0 := by
  intro J _ I hI k X_tf hX e
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J (ModuleCat.{u} A)
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) := IsGrothendieckAbelian.enoughInjectives.{u}
  refine ModuleSheafCohomology.ext_eq_zero_of_adjunction
    (extendAb) (sheafCompose (Opens.grothendieckTopology S)
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})) (adjAb)
    (fun G => ∀ W, Module.IsTorsionFree ℤ (G.obj.obj W))
    (fun {F G} g hg hG => ModuleSheafCohomology.isTorsionFree_of_mono J g hG)
    (ModuleSheafCohomology.exists_isTorsionFree_epi J)
    (fun T hT hT3 => ?_) I k X_tf hX e
  have hmonoPres : Mono (((Functor.whiskeringRight _ _ _).obj (tensorAMod A)).map T.f.hom) := by
    have happ : ∀ W, Mono ((((Functor.whiskeringRight _ _ _).obj (tensorAMod A)).map T.f.hom).app W) := by
      intro W
      have := hT3 W
      have := hT.mono_f
      let E := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj W
      have hE : (T.map E).Exact :=
        ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
          inferInstance T hT).1
      rw [ModuleCat.mono_iff_injective]
      exact ModuleSheafCohomology.lTensor_injective_of_exact_of_isTorsionFree
        (T.f.hom.app W).hom.toIntLinearMap (T.g.hom.app W).hom.toIntLinearMap
        ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)
        ((ShortComplex.ab_exact_iff_function_exact (T.map E)).mp hE) A
    exact NatTrans.mono_of_mono_app _
  have : Mono (((Functor.whiskeringRight _ _ _).obj (tensorAMod A)).map
      ((sheafToPresheaf J AddCommGrpCat.{u}).map T.f)) := hmonoPres
  exact (presheafToSheaf J (ModuleCat.{u} A)).map_mono _

end

/-- Higher cohomology of sections over the entire affine chart vanishes,
with scalars in A, if the underlying abelian sheaf is the structure sheaf. -/
public theorem affine_vanishing (R_ring : CommRingCat.{u})
    (M_i : Sheaf (Opens.grothendieckTopology (Spec R_ring)) (ModuleCat.{u} A))
    (e₀ : M_i.obj ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅
        (Spec R_ring).presheaf ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{u})
    [HasZeroObject (Sheaf (Opens.grothendieckTopology (Spec R_ring)) (ModuleCat.{u} A))]
    (R_i : InjectiveResolution M_i) (n : ℕ) :
    let F := sheafToPresheaf (Opens.grothendieckTopology (Spec R_ring)) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op ⊤)
    IsZero (((F.mapHomologicalComplex _).obj R_i.cocomplex).homology (n + 1)) := by
  intro F_mod
  let S := Spec R_ring
  let U := sheafCompose (Opens.grothendieckTopology S) (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
  let L := Sheaf.composeAndSheafify (Opens.grothendieckTopology S) (tensorAMod A)
  let adj := Sheaf.adjunction (Opens.grothendieckTopology S) (tensorAModAdj A)
  let J := Opens.grothendieckTopology S
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J (ModuleCat.{u} A)
  have : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} J AddCommGrpCat.{u}
  have : EnoughInjectives (Sheaf J (ModuleCat.{u} A)) := IsGrothendieckAbelian.enoughInjectives.{u}
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) := IsGrothendieckAbelian.enoughInjectives.{u}
  have : U.IsRightAdjoint := adj.isRightAdjoint
  have : U.Additive := U.additive_of_preserves_binary_products
  have : U.PreservesEpimorphisms := ⟨fun g _ => U_Ab_preservesEpi S g⟩
  have : U.PreservesHomology := U.preservesHomology_of_preservesEpis_and_kernels
  have : PreservesFiniteColimits U := U.preservesFiniteColimits_of_preservesHomology
  let Γ_Ab : Sheaf J AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    (sheafSections J AddCommGrpCat.{u}).obj (op ⊤)
  have : Γ_Ab.Additive := { map_add := fun {_ _ _ _} => rfl }
  have : PreservesFiniteLimits Γ_Ab :=
    preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J AddCommGrpCat.{u}).symm
  let P_top : S.Opensᵒᵖ ⥤ AddCommGrpCat.{u} := yoneda.obj (⊤ : S.Opens) ⋙ AddCommGrpCat.free
  let X_top : Sheaf J AddCommGrpCat.{u} := (presheafToSheaf J AddCommGrpCat.{u}).obj P_top
  let Y_top : Sheaf J (ModuleCat.{u} A) := L.obj X_top
  have hX_top : ∀ W, Module.IsTorsionFree ℤ (X_top.obj.obj W) :=
    ModuleSheafCohomology.isTorsionFree_sheafify J P_top
      (fun W => by
        change Module.IsTorsionFree ℤ (FreeAddCommGroup (W.unop ⟶ (⊤ : S.Opens)))
        exact Module.Flat.isTorsionFree (R := ℤ))
  have : L.Additive := adj.left_adjoint_additive
  let α : Γ_Ab ≅ preadditiveCoyoneda.obj (op X_top) :=
    ModuleSheafCohomology.evaluationRepresentation J (⊤ : S.Opens)
  let β : preadditiveCoyoneda.obj (op Y_top) ≅ U ⋙ preadditiveCoyoneda.obj (op X_top) :=
    NatIso.ofComponents
      (fun F => (adj.homAddEquiv X_top F).toAddCommGrpIso)
      (fun {F₁ F₂} g => by
        ext φ
        change (adj.homEquiv X_top F₂) (φ ≫ g) =
          (adj.homEquiv X_top F₁) φ ≫ U.map g
        exact adj.homEquiv_naturality_right φ g)
  let eComp : ((U ⋙ Γ_Ab).rightDerived (n + 1)).obj M_i ≅
      (Γ_Ab.rightDerived (n + 1)).obj (U.obj M_i) :=
    (ModuleSheafCohomology.rightDerivedIso (Functor.isoWhiskerLeft U α) (n + 1)).app M_i ≪≫
    (ModuleSheafCohomology.rightDerivedIso β.symm (n + 1)).app M_i ≪≫
    (ModuleSheafCohomology.rightDerivedCoyonedaSuccIso Y_top n).app M_i ≪≫
    (ModuleSheafCohomology.extComparisonIso U X_top Y_top
      (fun I _ k e => ext_eq_zero_U_Ab S I k X_top hX_top e) β (n + 1)).app M_i ≪≫
    (ModuleSheafCohomology.rightDerivedCoyonedaSuccIso X_top n).symm.app (U.obj M_i) ≪≫
    (ModuleSheafCohomology.rightDerivedIso α.symm (n + 1)).app (U.obj M_i)
  -- Apply affine Serre vanishing to the structure sheaf.
  have hAff : IsAffine S := by
    change IsAffine (Spec R_ring)
    infer_instance
  have hQcoh : (SheafOfModules.unit S.ringCatSheaf).IsQuasicoherent := by
    change (SheafOfModules.unit (Spec R_ring).ringCatSheaf).IsQuasicoherent
    exact (AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ
      (SheafOfModules.unit (Spec R_ring).ringCatSheaf)).2 inferInstance
  have hSerre : IsZero ((Γ_Ab.rightDerived (n + 1)).obj
      ((SheafOfModules.toSheaf S.ringCatSheaf).obj (SheafOfModules.unit S.ringCatSheaf))) :=
    (Functor.map_isZero (forget₂ (ModuleCat.{u} (S.ringCatSheaf.obj.obj (op ⊤))) AddCommGrpCat.{u})
      ((Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
          S.ringCatSheaf ⊤ (n + 1) (SheafOfModules.unit S.ringCatSheaf)).2
        (Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen
          S (SheafOfModules.unit S.ringCatSheaf) ⊤ (isAffineOpen_top S) (n + 1)
          (Nat.succ_pos n)))).of_iso
      ((Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso
          S.ringCatSheaf ⊤ (n + 1)).app (SheafOfModules.unit S.ringCatSheaf)).symm
  let e : U.obj M_i ≅ (SheafOfModules.toSheaf S.ringCatSheaf).obj (SheafOfModules.unit S.ringCatSheaf) :=
    ⟨⟨e₀.hom⟩, ⟨e₀.inv⟩, Sheaf.hom_ext e₀.hom_inv_id, Sheaf.hom_ext e₀.inv_hom_id⟩
  have hZeroAb : IsZero (((U ⋙ Γ_Ab).rightDerived (n + 1)).obj M_i) :=
    (hSerre.of_iso ((Γ_Ab.rightDerived (n + 1)).mapIso e)).of_iso eComp
  -- Compute the derived functor on the given resolution.
  have hZeroComp : IsZero ((((U ⋙ Γ_Ab).mapHomologicalComplex _).obj R_i.cocomplex).homology (n + 1)) :=
    hZeroAb.of_iso (R_i.isoRightDerivedObj (U ⋙ Γ_Ab) (n + 1)).symm
  let C_mod := (F_mod.mapHomologicalComplex _).obj R_i.cocomplex
  let C_ab := ((U ⋙ Γ_Ab).mapHomologicalComplex _).obj R_i.cocomplex
  have hExAb : (C_ab.sc' n (n + 1) (n + 2)).Exact := by
    rw [← HomologicalComplex.exactAt_iff' C_ab n (n + 1) (n + 2) (by simp) (by simp),
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact hZeroComp
  have hExMod : (C_mod.sc' n (n + 1) (n + 2)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact (ShortComplex.ab_exact_iff (C_ab.sc' n (n + 1) (n + 2))).1 hExAb x hx
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' C_mod n (n + 1) (n + 2) (by simp) (by simp)]
  exact hExMod

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
