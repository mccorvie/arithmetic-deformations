module

public import Masullo.PartI.Chapter3.QDeRham.LabelledStructureSheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory
import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules_Imports

/-! Finite projective cartesian modules on the affine thickenings and on nerves. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Descent
open scoped TensorProduct
local notation "SmSch" => smoothSchemes.FullSubcategory

section Diagrams
variable {C : Type*} [Category* C] (B : Cᵒᵖ ⥤ CommRingCat.{0})

/-- Paper: Complete §I.3.4.2. For modules on affine charts, the adjoint of the
restriction map is the base-change map. The presheaf laws encode the
composition and identity laws for transport. -/
@[expose] def Cartesian (M : PresheafOfModulesOfCommRing.{0} B) : Prop :=
  ∀ ⦃X Z : Cᵒᵖ⦄ (f : X ⟶ Z), IsIso (((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv
    (M.obj X) (M.obj Z)).symm (M.map f))

/-- Paper: Complete §I.3.4.2. A finite locally free cartesian module on an affine
diagram consists of finite projectives with invertible scalar-extension maps. -/
@[expose] def finiteCartesian : ObjectProperty (PresheafOfModulesOfCommRing.{0} B) := fun M =>
  Cartesian B M ∧ ∀ X, Module.Finite (B.obj X) (M.obj X) ∧ Module.Projective (B.obj X) (M.obj X)

end Diagrams

section CartesianHelpers
variable {C : Type*} [Category* C] (B : Cᵒᵖ ⥤ CommRingCat.{0})

/-- The base-change comparison of a module along one arrow. -/
private def sec8e_pull (M : PresheafOfModulesOfCommRing.{0} B) {X Z : Cᵒᵖ} (f : X ⟶ Z) :
    (ModuleCat.extendScalars (B.map f).hom).obj (M.obj X) ⟶ M.obj Z :=
  ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).symm (M.map f)

private theorem sec8e_pull_homEquiv (M : PresheafOfModulesOfCommRing.{0} B) {X Z : Cᵒᵖ}
    (f : X ⟶ Z) :
    (ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _ (sec8e_pull B M f) =
      M.map f :=
  ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).apply_symm_apply _

private theorem sec8e_pull_one_tmul (M : PresheafOfModulesOfCommRing.{0} B) {X Z : Cᵒᵖ}
    (f : X ⟶ Z) (x : M.obj X) :
    sec8e_pull B M f ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).unit.app _ x) =
      M.map f x := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{0} (B.map f).hom
  have h : adj.homEquiv _ _ (sec8e_pull B M f) = M.map f := sec8e_pull_homEquiv B M f
  calc
    _ = (adj.homEquiv _ _ (sec8e_pull B M f)) x := rfl
    _ = M.map f x := by rw [h]

private theorem sec8e_pull_tensor (M N : PresheafOfModulesOfCommRing.{0} B) {X Z : Cᵒᵖ}
    (f : X ⟶ Z) :
    sec8e_pull B (M ⊗ N) f =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (B.map f).hom) (M.obj X) (N.obj X) ≫
        (sec8e_pull B M f ⊗ₘ sec8e_pull B N f) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).injective
  rw [sec8e_pull_homEquiv]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hM := sec8e_pull_one_tmul B M f m
  have hN := sec8e_pull_one_tmul B N f n
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hM hN
  exact (congrArg₂ (fun a b => a ⊗ₜ b) hM hN).symm

private theorem sec8e_unit_finiteCartesian :
    finiteCartesian B (PresheafOfModulesOfCommRing.unit B) := by
  refine ⟨fun X Z g => ?_, fun X => ⟨inferInstanceAs (Module.Finite (B.obj X) (B.obj X)),
    inferInstanceAs (Module.Projective (B.obj X) (B.obj X))⟩⟩
  let φ := (B.map g).hom
  let _ := φ.toAlgebra
  let _ : Module (B.obj X) (B.obj Z) := Module.compHom (B.obj Z) φ
  let e : (ModuleCat.extendScalars φ).obj (ModuleCat.of (B.obj X) (B.obj X)) ≅
      ModuleCat.of (B.obj Z) (B.obj Z) :=
    (TensorProduct.AlgebraTensorModule.rid (B.obj X) (B.obj Z) (B.obj Z)).toModuleIso
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of (B.obj X) (B.obj X)) (ModuleCat.of (B.obj Z) (B.obj Z))
  have h : adj e.hom = (PresheafOfModules.unit (B ⋙ forget₂ _ RingCat)).map g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_one (φ x)
  have hc : sec8e_pull B (PresheafOfModulesOfCommRing.unit B) g = e.hom := by
    apply adj.injective
    rw [h]
    exact sec8e_pull_homEquiv B _ g
  change IsIso (sec8e_pull B (PresheafOfModulesOfCommRing.unit B) g)
  rw [hc]
  exact e.isIso_hom

private theorem sec8e_tensor_finiteCartesian {M N : PresheafOfModulesOfCommRing.{0} B}
    (hM : finiteCartesian B M) (hN : finiteCartesian B N) : finiteCartesian B (M ⊗ N) := by
  refine ⟨fun X Z g => ?_, fun X => ?_⟩
  · have h₁ : IsIso (sec8e_pull B M g) := hM.1 g
    have h₂ : IsIso (sec8e_pull B N g) := hN.1 g
    have h₃ : IsIso (sec8e_pull B M g ⊗ₘ sec8e_pull B N g) := inferInstance
    have hδ : IsIso (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (B.map g).hom)
        (M.obj X) (N.obj X)) := by
      rw [← Functor.Monoidal.μIso_inv]
      infer_instance
    change IsIso (sec8e_pull B (M ⊗ N) g)
    rw [sec8e_pull_tensor]
    exact IsIso.comp_isIso' hδ h₃
  · obtain ⟨h₁, h₂⟩ := hM.2 X
    obtain ⟨h₃, h₄⟩ := hN.2 X
    exact ⟨inferInstanceAs (Module.Finite (B.obj X) (M.obj X ⊗[B.obj X] N.obj X)),
      inferInstanceAs (Module.Projective (B.obj X) (M.obj X ⊗[B.obj X] N.obj X))⟩

end CartesianHelpers

section Diagrams
variable {C : Type*} [Category* C] (B : Cᵒᵖ ⥤ CommRingCat.{0})

/-- Paper: Complete §I.3.4.2. The tensor unit and the objectwise tensor of any
two finite locally free cartesian modules are finite locally free cartesian. -/
theorem tensor_closed : (finiteCartesian B).IsMonoidal where
  prop_unit := sec8e_unit_finiteCartesian B
  prop_tensor _ _ h₁ h₂ := sec8e_tensor_finiteCartesian B h₁ h₂

attribute [instance] tensor_closed

/-- Paper: Complete §I.3.4.2. The structure rings with identity transports give
a joint witness for finite projectivity and all base-change isomorphisms. -/
theorem unit_cartesian : finiteCartesian B (PresheafOfModulesOfCommRing.unit B) :=
  sec8e_unit_finiteCartesian B
end Diagrams

/-- Paper: Complete §I.3.4.2. Restriction to the entire affine thickenings of the
site. Here every morphism acts by its given finite ring substitution. -/
@[expose] def chartRings (Y : SmSch) := finiteDiagram Y ⋙ forget₂ _ CommRingCat

/-- Paper: Complete §I.3.4.2. On the full site the sheaf is tested on affine opens
for the finite projective and scalar-extension conditions. Arbitrary opens
are recovered by Zariski descent. -/
@[expose] def bundleCrystal (Y : SmSch) : ObjectProperty (PresheafOfModulesOfCommRing.{0} (rings Y)) :=
  fun M => Presheaf.IsSheaf (zariski Y) M.presheaf ∧
    (∀ X : Object Y, IsAffine X.W.toScheme → Module.Finite ((rings Y).obj (op X)) (M.obj (op X)) ∧
      Module.Projective ((rings Y).obj (op X)) (M.obj (op X))) ∧
    ∀ ⦃X Z : Object Y⦄ (f : X ⟶ Z), IsAffine X.W.toScheme → IsAffine Z.W.toScheme →
      IsIso (((ModuleCat.extendRestrictScalarsAdj ((rings Y).map f.op).hom).homEquiv
        (M.obj (op Z)) (M.obj (op X))).symm (M.map f.op))

/-- Paper: Complete §I.3.4.2. The full-site category is recovered by evaluation on
the affine thickenings. Evaluation preserves the module structures
through the canonical global-sections isomorphisms of the affine thickenings. -/
theorem crystal_affine_diagram (Y : SmSch) :
    let B := chartRings Y
    ∃ (r : (whole Y).op ⋙ rings Y ≅ B)
      (e : (bundleCrystal Y).FullSubcategory ≌ (finiteCartesian B).FullSubcategory),
      (∀ (i : Index Y) (x : i.stage.ring),
        r.inv.app (op i) x = (Scheme.Γ.map ((whole Y).obj i).W.ι.op) ((Scheme.ΓSpecIso i.stage.ring).inv x)) ∧
      Nonempty ((bundleCrystal Y).ι ⋙ PresheafOfModulesOfCommRing.pushforward₀ (whole Y) (rings Y) ≅
        e.functor ⋙ (finiteCartesian B).ι ⋙ PresheafOfModulesOfCommRing.restrictScalars r.hom) := by sorry

/-- Paper: Complete §I.3.4.2. The structure sheaf on every open is a crystal. -/
theorem structure_bundle (Y : SmSch) : bundleCrystal Y (PresheafOfModulesOfCommRing.unit (rings Y)) :=
  ⟨Presheaf.isSheaf_comp_of_isSheaf (zariski Y) (rings Y)
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) (rings_isSheaf Y),
    fun X _ => (unit_cartesian (rings Y)).2 (op X),
    fun _ _ f _ _ => (unit_cartesian (rings Y)).1 f.op⟩

/-- Paper: Complete §I.3.4.2. The rank-one crystal on a nonempty thickened line
has nonzero fibres on whole charts and on an affine principal open. -/
theorem structure_line_witness : ∃ (Y : SmSch) (X : Object Y),
    Nonempty (X.index.stage.A.obj ≃+* Polynomial ℤ) ∧ IsAffine X.W.toScheme ∧
    X.W ≠ ⊤ ∧ Nontrivial ((rings Y).obj (op X)) ∧
    bundleCrystal Y (PresheafOfModulesOfCommRing.unit (rings Y)) ∧
    finiteCartesian (chartRings Y) (PresheafOfModulesOfCommRing.unit (chartRings Y)) := by
  obtain ⟨Y, X, v, j, e, -, hW, -, htop, -, -, hnt⟩ := open_line_witness
  have haff : IsAffineOpen X.W := by
    rw [hW]
    exact IsAffineOpen.Spec_basicOpen _
  obtain ⟨iso, -⟩ := openAlgebras_spec Y
  have : Nontrivial ((openAlgebras Y ⋙ forget₂ _ CommRingCat).obj (op X)) := hnt
  exact ⟨Y, X, ⟨e⟩, haff, htop, (iso.app (op X)).commRingCatIsoToRingEquiv.symm.nontrivial,
    structure_bundle Y, unit_cartesian (chartRings Y)⟩

end Masullo.ADII.Site
