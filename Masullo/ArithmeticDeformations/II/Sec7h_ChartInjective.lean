module

public import Masullo.ArithmeticDeformations.II.Sec7h_ChartTests
import Masullo.ArithmeticDeformations.II.Sec7h_ChartInjective_Imports

/-!
# Descent of injective complexes on affine étale charts

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955).
Restriction to an étale chart preserves injectives even for module coefficients
in universe zero. We apply the injective hypercover computation on that chart
and identify its whole-level sections with products on the affine basis.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme.Etale

variable {B : Type} [CommRing B]

section Slice

open Stacks.EtaleCohomology

variable {Z S : Scheme.{0}} (j : Z ⟶ S) [Etale j]

/-- Each index of the direct sum is a morphism in the small étale site.
Thus the pointwise extension exists with the original coefficient universe. -/
private theorem hasModuleLan (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{0} B) :
    (smallEtaleCompose j).op.HasPointwiseLeftKanExtension F :=
  fun V => ⟨⟨_, isColimitExtensionByZeroCocone j F V.unop⟩⟩

attribute [local instance] hasModuleLan

private theorem ι_moduleSectionIso (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{0} B) {V : S.Etale}
    (φ : V ⟶ smallEtaleSource j) :
    Limits.Sigma.ι (extensionByZeroSummandFamily j F V) φ ≫
      (extensionByZeroPresheafSectionIso j F V).hom = extensionByZeroSummandInclusion j F φ :=
  Limits.Sigma.ι_comp_desc (fun ψ => extensionByZeroSummandInclusion j F ψ) φ

/-- On sections the extension carries a monomorphism to a direct sum of
monomorphisms, indexed by lifts to the source of the étale morphism. -/
private theorem mono_moduleLan {F G : Z.Etaleᵒᵖ ⥤ ModuleCat.{0} B} (a : F ⟶ G) [Mono a]
    (V : S.Etale) :
    Mono (((smallEtaleCompose j).op.lan.map a).app (op V)) := by
  let p := fun φ : V ⟶ smallEtaleSource j => a.app (op (sourceDescend j φ))
  have : Mono (Limits.Sigma.map p) :=
    Stacks.Sites.ExtensionByZero.mono_sigmaMap p fun _ =>
      (NatTrans.mono_iff_mono_app a).mp inferInstance _
  have h : (extensionByZeroPresheafSectionIso j F V).hom ≫
      ((smallEtaleCompose j).op.lan.map a).app (op V) =
      Limits.Sigma.map p ≫ (extensionByZeroPresheafSectionIso j G V).hom := by
    refine Limits.Sigma.hom_ext _ _ fun φ => ?_
    rw [reassoc_of% (ι_moduleSectionIso j F φ), extensionByZeroSummandInclusion_naturality,
      Limits.Sigma.ι_map_assoc, ι_moduleSectionIso]
  rw [(Iso.eq_inv_comp _).2 h]
  infer_instance

private theorem moduleLan_preservesMonos :
    Functor.PreservesMonomorphisms ((smallEtaleCompose j).op.lan :
      (Z.Etaleᵒᵖ ⥤ ModuleCat.{0} B) ⥤ (S.Etaleᵒᵖ ⥤ ModuleCat.{0} B)) where
  preserves {_ _} a ha := by
    have : ∀ V, Mono (((smallEtaleCompose j).op.lan.map a).app V) :=
      fun V => mono_moduleLan j a V.unop
    exact NatTrans.mono_of_mono_app _

/-- Paper: Theorem 7.3.1, p. 16. Restricting an injective sheaf of modules
to the small étale site of an étale object preserves injectivity. Its left
adjoint is the sheafification of the presheaf extension by zero. -/
theorem injective_restrictModules (I : Sheaf S.smallEtaleTopology (ModuleCat.{0} B))
    (hI : Injective I) :
    Injective (((smallEtaleCompose j).sheafPushforwardContinuous
      (ModuleCat.{0} B) Z.smallEtaleTopology S.smallEtaleTopology).obj I) := by
  have := moduleLan_preservesMonos (B := B) j
  have : (Functor.sheafPullbackConstruction.sheafPullback (smallEtaleCompose j)
      (ModuleCat.{0} B) Z.smallEtaleTopology S.smallEtaleTopology).PreservesMonomorphisms := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleCompose j)
    (ModuleCat.{0} B) Z.smallEtaleTopology S.smallEtaleTopology).map_injective I hI

end Slice

section Transport

attribute [local instance] cochainProducts

/-- Transport the augmentation and its total quasi-isomorphism through
isomorphisms of the base and the cosimplicial diagram. The projection
equations ensure that the transported map witnesses the specified test. -/
private theorem satisfies_of_iso {C : Type 1} [Category.{0} C] {X : C} (T : SiteTest X)
    (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ)
    {L : CochainComplex (ModuleCat.{0} B) ℕ}
    {D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    (a : (Functor.const SimplexCategory).obj L ⟶ D)
    (f : evalAt K X ≅ L) (g : D ≅ T.levels K)
    (h : ∀ p i, f.hom ≫ a.app p ≫ g.hom.app p ≫
      Pi.π (fun j => evalAt K ((T.U.obj (op p)).obj j)) i = restrictAlong K (T.π p i))
    (ha : QuasiIso (totalAugmentation a)) : T.Satisfies K := by
  let b := (Functor.const SimplexCategory).map f.hom ≫ a ≫ g.hom
  refine ⟨b, ?_, ?_⟩
  · intro p i
    dsimp only [b, NatTrans.comp_app]
    erw [Category.assoc, Category.assoc]
    exact h p i
  · have he : b ≫ g.inv = (Functor.const SimplexCategory).map f.hom ≫ a := by
      dsimp only [b]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← quasiIso_iff_comp_right _ ((additiveTotal B).map g.inv),
      totalAugmentation_naturality b a f.hom g.inv he, quasiIso_iff_comp_left]
    exact ha

end Transport

section Chart

attribute [local instance] cochainProducts
variable {Y : smoothSchemes.FullSubcategory} (X : Y.obj.AffineEtale)
    (U : AffineHypercover (Scheme.Spec.obj X.left))
    (J : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ)

/-- Degreewise restriction to the small étale site of the affine chart. -/
private def chartRestriction :
    CochainComplex (Sheaf (Scheme.Spec.obj X.left).smallEtaleTopology (ModuleCat.{0} B)) ℕ :=
  let R := (smallEtaleCompose (X := Y.obj) X.hom (hj := X.prop)).sheafPushforwardContinuous
    (ModuleCat.{0} B) (Scheme.Spec.obj X.left).smallEtaleTopology Y.obj.smallEtaleTopology
  have : R.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  (R.mapHomologicalComplex (.up ℕ)).obj J

/-- Paper: Theorem 7.3.1, p. 16. On the affine étale basis, every
nonnegative complex of injective sheaves satisfies the test associated
to any affine hypercover of any chart. -/
theorem chartTest_satisfies_injective (hJ : ∀ q, Injective (J.X q)) :
    (chartTest X U).Satisfies (((restrictCharts Y B).mapHomologicalComplex (.up ℕ)).obj J) := by
  refine satisfies_of_iso _ _ (sectionsAugmentation (chartRestriction X J) U)
    ((sectionSheaf J).obj.mapIso (chartBaseIso X).op)
    (chartEvaluationIso U (sectionSheaf (chartRestriction X J)) ≪≫
      eqToIso (chartTest_levels_restrictCharts X U J).symm) ?_ ?_
  · intro p i
    erw [Iso.trans_hom, eqToIso_refl, Category.comp_id, chartEvaluationIso_hom_π]
    exact chartTest_restrictCharts_π X U J p i
  · apply quasiIso_injective_total
    intro q
    have : Etale X.hom := X.prop
    exact injective_restrictModules X.hom (J.X q) (hJ q)

end Chart

end Masullo.ADII.Descent.EtaleNerve
