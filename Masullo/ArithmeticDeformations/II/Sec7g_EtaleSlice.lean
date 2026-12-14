module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic
import Masullo.ArithmeticDeformations.II.Sec7g_EtaleSlice_Imports

/-!
# Cohomology on an étale slice

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 951).
To use affine vanishing for one term of a complex, we compare cohomology over
an étale object with cohomology on the small étale site of its source.
The comparison works for any abelian sheaf and any étale object.

Both coefficients and `Ext` are in universe zero, as in
`AlgebraicGeometry.isZero_sheafCohomology_succ_smallEtaleAffine`.
The bundled extension by zero in StacksFrontier uses larger coefficients.
Its presheaf formula (Stacks Tag 0F4K) only needs coproducts indexed by maps
of étale objects, so we use that formula to prove preservation of injectives
at the coefficient universe here.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleSlice

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Etale

section Comparison

open Stacks.EtaleCohomology Stacks.Cohomology.FreeYonedaUnivLE

variable {Y X : Scheme.{0}} (j : Y ⟶ X) [Etale j]

/-- At `V` the direct sum over all lifts of `V` to `Y` supplies the pointwise colimit. -/
private theorem hasLan (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) :
    (smallEtaleCompose j).op.HasPointwiseLeftKanExtension F :=
  fun V ↦ ⟨⟨_, isColimitExtensionByZeroCocone j F V.unop⟩⟩

attribute [local instance] hasLan

private theorem ι_sectionIso (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) {V : X.Etale}
    (φ : V ⟶ smallEtaleSource j) :
    Limits.Sigma.ι (extensionByZeroSummandFamily j F V) φ ≫
      (extensionByZeroPresheafSectionIso j F V).hom = extensionByZeroSummandInclusion j F φ :=
  Limits.Sigma.ι_comp_desc (fun ψ ↦ extensionByZeroSummandInclusion j F ψ) φ

/-- Under the direct sum formula the induced map is a sum of monomorphisms. -/
private theorem mono_lan {F G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}} (a : F ⟶ G) [Mono a]
    (V : X.Etale) :
    Mono (((smallEtaleCompose j).op.lan.map a).app (op V)) := by
  let p := fun φ : V ⟶ smallEtaleSource j ↦ a.app (op (sourceDescend j φ))
  have : Mono (Limits.Sigma.map p) :=
    mono_sigmaMap.{0, 0} p fun φ ↦ (NatTrans.mono_iff_mono_app a).mp inferInstance _
  have h : (extensionByZeroPresheafSectionIso j F V).hom ≫
      ((smallEtaleCompose j).op.lan.map a).app (op V) =
      Limits.Sigma.map p ≫ (extensionByZeroPresheafSectionIso j G V).hom := by
    refine Limits.Sigma.hom_ext _ _ fun φ ↦ ?_
    rw [reassoc_of% (ι_sectionIso j F φ), extensionByZeroSummandInclusion_naturality,
      Limits.Sigma.ι_map_assoc, ι_sectionIso]
  rw [(Iso.eq_inv_comp _).2 h]
  infer_instance

private theorem lan_preservesMonos :
    Functor.PreservesMonomorphisms ((smallEtaleCompose j).op.lan :
      (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}) ⥤ (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0})) where
  preserves {_ _} a ha := by
    have : ∀ V, Mono (((smallEtaleCompose j).op.lan.map a).app V) :=
      fun V ↦ mono_lan j a V.unop
    exact NatTrans.mono_of_mono_app _

/-- The left adjoint to restriction is sheafified extension by zero.
Both steps preserve monomorphisms. -/
private theorem preservesInjectives :
    ((smallEtaleCompose j).sheafPushforwardContinuous
      AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology).PreservesInjectiveObjects := by
  have := lan_preservesMonos j
  have : (Functor.sheafPullbackConstruction.sheafPullback (smallEtaleCompose j)
      AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology).PreservesMonomorphisms := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleCompose j)
      AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology)

/-- Base change induces the right adjoint to restriction. -/
private theorem preservesFiniteColimits_restriction :
    PreservesFiniteColimits ((smallEtaleCompose j).sheafPushforwardContinuous
      AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology) := by
  have adj := (smallEtaleComposeBaseChangeAdj j).sheafPushforwardContinuous
    (E := AddCommGrpCat.{0}) Y.smallEtaleTopology X.smallEtaleTopology
  have := Adjunction.leftAdjoint_preservesColimits.{0, 0} adj
  exact PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- Restricting an injective resolution and then evaluating at `V` computes both groups. -/
private def compareSections (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (n : ℕ)
    (V : Y.Etale) :
    Sheaf.H'.{0} F n ((smallEtaleCompose j).obj V) ≅
      Sheaf.H'.{0} (((smallEtaleCompose j).sheafPushforwardContinuous
        AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology).obj F) n V := by
  have := preservesInjectives j
  have := preservesFiniteColimits_restriction j
  let R := (smallEtaleCompose j).sheafPushforwardContinuous
    AddCommGrpCat.{0} Y.smallEtaleTopology X.smallEtaleTopology
  have : R.Additive := ⟨by intros; rfl⟩
  let G := (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op V)
  exact sheafCohomologyIsoRightDerivedSections X.smallEtaleTopology F n
      ((smallEtaleCompose j).obj V) ≪≫
    (Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso R G n).app F ≪≫
    (sheafCohomologyIsoRightDerivedSections Y.smallEtaleTopology (R.obj F) n V).symm

end Comparison

variable {X : Scheme.{0}} (U : X.Etale)

/-- Paper: Theorem 7.3.1, p. 16. Restriction from the small étale site of `X`
to that of the source of `U`, by composition with the étale map `U.hom`. -/
@[expose] def restrict :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{0} ⥤
      Sheaf U.left.smallEtaleTopology AddCommGrpCat.{0} :=
  have : (smallEtaleCompose U.hom).IsContinuous U.left.smallEtaleTopology X.smallEtaleTopology :=
    smallEtaleCompose_isContinuous U.hom
  (smallEtaleCompose U.hom).sheafPushforwardContinuous AddCommGrpCat.{0}
    U.left.smallEtaleTopology X.smallEtaleTopology

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0})

/-- The underlying presheaf is precomposition with the functor sending
`V ⟶ U` to `V ⟶ U ⟶ X`. -/
theorem restrict_presheaf :
    ((restrict U).obj F).obj = (smallEtaleCompose U.hom).op ⋙ F.obj := rfl

/-- Paper: Theorem 7.3.1, p. 16. Sections on a test scheme are the original
sections for its composite structure morphism. -/
theorem restrict_obj (V : U.left.Etale) :
    ((restrict U).obj F).obj.obj (op V) =
      F.obj.obj (op (Scheme.Etale.mk (V.hom ≫ U.hom))) := rfl

/-- The sections formula intertwines restriction along every map over `U`. -/
theorem restrict_map {V W : U.left.Etale} (g : V ⟶ W) :
    ((restrict U).obj F).obj.map g.op =
      F.obj.map ((smallEtaleCompose U.hom).map g).op := rfl

/-- The sections formula is natural in the abelian sheaf. -/
theorem restrict_map_app {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}}
    (a : F ⟶ G) (V : U.left.Etale) :
    ((restrict U).map a).hom.app (op V) =
      a.hom.app (op (Scheme.Etale.mk (V.hom ≫ U.hom))) := rfl

/-- Paper: Theorem 7.3.1, p. 16. Cohomology over an étale object of the
slice agrees with cohomology over the corresponding object of the base. -/
def cohomologyIso (n : ℕ) (V : U.left.Etale) :
    Sheaf.H'.{0} F n (Scheme.Etale.mk (V.hom ≫ U.hom)) ≅
      Sheaf.H'.{0} ((restrict U).obj F) n V :=
  compareSections U.hom F n V

/-- Paper: Theorem 7.3.1, p. 16. Cohomology over `U` is cohomology of
the restriction over the identity of its underlying scheme. -/
def cohomologyIdIso (n : ℕ) :
    Sheaf.H'.{0} F n U ≅ Sheaf.H'.{0} ((restrict U).obj F) n (Scheme.Etale.mk (𝟙 U.left)) :=
  let e : Scheme.Etale.mk (𝟙 U.left ≫ U.hom) ≅ U :=
    MorphismProperty.Over.isoMk (Iso.refl _) rfl
  (F.cohomologyPresheaf.{0} n).mapIso e.op ≪≫ cohomologyIso U F n (Scheme.Etale.mk (𝟙 U.left))

/-- Paper: Theorem 7.3.1, p. 16. Vanishing on the small étale site of the
source of a chart implies vanishing over the chart on the original site. -/
theorem isZero_H'_of_restrict (n : ℕ)
    (h : IsZero (Sheaf.H'.{0} ((restrict U).obj F) n (Scheme.Etale.mk (𝟙 U.left)))) :
    IsZero (Sheaf.H'.{0} F n U) :=
  h.of_iso (cohomologyIdIso U F n)

/-- An identification on the slice with a sheaf whose cohomology vanishes
over the identity suffices. This allows the comparison sheaf to depend on `U`. -/
theorem isZero_H'_of_restrictIso {G : Sheaf U.left.smallEtaleTopology AddCommGrpCat.{0}}
    (e : (restrict U).obj F ≅ G) (n : ℕ)
    (h : IsZero (Sheaf.H'.{0} G n (Scheme.Etale.mk (𝟙 U.left)))) :
    IsZero (Sheaf.H'.{0} F n U) :=
  isZero_H'_of_restrict U F n (h.of_iso
    (((Sheaf.cohomologyPresheafFunctor.{0} U.left.smallEtaleTopology n).mapIso e).app
      (op (Scheme.Etale.mk (𝟙 U.left)))))

end Masullo.ADII.Descent.EtaleSlice
