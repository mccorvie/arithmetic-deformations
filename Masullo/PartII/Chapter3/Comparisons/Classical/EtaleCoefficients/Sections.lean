module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sequence
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Category.Grp.AB

/-! Derived sections on the small étale site at the coefficient universe of
ADIV Theorem 5.5.1. Both the terminal object and the resolution may vary. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Category Limits Opposite Pretriangulated
attribute [local instance] HasDerivedCategory.standard

universe u

variable (η : Scheme.{u})

/-- The identity chart is terminal on the small étale site. -/
def identityTerminal : IsTerminal (Scheme.Etale.mk (𝟙 η)) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (comp_id _) trivial)
    (fun _ a => MorphismProperty.Over.Hom.ext
      ((comp_id a.left).symm.trans (MorphismProperty.Over.w a)))

/-- Enough injectives at the universe of objects of the site. -/
theorem enoughInjectives : EnoughInjectives (Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1}) := by
  have : EssentiallySmall.{u+1} η.Etale := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall η.smallEtaleTopology AddCommGrpCat.{u+1}
  infer_instance

attribute [local instance] enoughInjectives

/-- An injective resolution of the precise coefficient sheaf in the affine formula. -/
def coefficientResolution (m : ℕ) : InjectiveResolution (coefficients η m) :=
  InjectiveResolution.of _

/-- The evaluation functor appearing in `affine_etale`. -/
@[expose] def sections (O : η.Etale) :
    Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⥤ AddCommGrpCat.{u+1} :=
  sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op O)

instance sections_additive (O : η.Etale) : (sections η O).Additive :=
  inferInstanceAs (sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
    (evaluation _ _).obj (op O)).Additive

/-- Right derived global sections on sheaves in degree zero. -/
@[expose] def derivedSections :
    Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  derivedValue (sections η (Scheme.Etale.mk (𝟙 η)))

instance derivedSections_additive : (derivedSections η).Additive := by
  unfold derivedSections derivedValue
  infer_instance

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The canonical étale side for modulus `m`. -/
@[expose] def value (m : ℕ) : DerivedCategory AddCommGrpCat.{u+1} :=
  (derivedSections η).obj (coefficients η m)

/-- Evaluate a nonnegative complex on `O`, extend by zero and localize. -/
@[expose] def sectionComplex (O : η.Etale) :
    CochainComplex (Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1}) ℕ ⥤
      DerivedCategory AddCommGrpCat.{u+1} :=
  (sections η O).mapHomologicalComplex _ ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    DerivedCategory.Q

variable {η} {F F' : Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1}} {O O' : η.Etale}

/-- The particular object in the derived category obtained from a resolution
and an étale chart by the expression on the left of `affine_etale`. -/
@[expose] def model (I : InjectiveResolution F) (O : η.Etale) : DerivedCategory AddCommGrpCat.{u+1} :=
  (sectionComplex η O).obj I.cocomplex

/-- Restriction along the unique isomorphism from the identity chart to `O`. -/
def terminalIso (hO : IsTerminal O) :
    sectionComplex η O ≅ sectionComplex η (Scheme.Etale.mk (𝟙 η)) :=
  let e : sections η O ≅ sections η (Scheme.Etale.mk (𝟙 η)) :=
    (sheafSections η.smallEtaleTopology AddCommGrpCat.{u+1}).mapIso
      ((identityTerminal η).uniqueUpToIso hO).op
  Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℕ))
    (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)

/-- Comparison with right derived sections for arbitrary choices. -/
def modelIso (I : InjectiveResolution F) (hO : IsTerminal O) :
    model I O ≅ (derivedSections η).obj F :=
  (terminalIso hO).app I.cocomplex ≪≫
    resolutionIso (sections η (Scheme.Etale.mk (𝟙 η))) I

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The witnesses in the affine formula, with
the right side of the isomorphism expressed as right derived sections. -/
theorem exists_model (η : Scheme.{u}) (m : ℕ) :
    let F := (constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))
    ∃ (I : InjectiveResolution F) (O : η.Etale), Nonempty (IsTerminal O) ∧
      let Γ := sheafToPresheaf η.smallEtaleTopology AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op O)
      Nonempty (DerivedCategory.Q.obj (((Γ.mapHomologicalComplex _).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅ value η m) :=
  ⟨coefficientResolution η m, _, ⟨identityTerminal η⟩,
    ⟨modelIso (coefficientResolution η m) (identityTerminal η)⟩⟩

/-- The specific resolution lift furnished by injectivity. -/
@[expose] def lift (I : InjectiveResolution F) (J : InjectiveResolution F') (f : F ⟶ F') :
    InjectiveResolution.Hom I J f :=
  ⟨InjectiveResolution.desc f J I, congrArg (fun a => a.f 0)
    (InjectiveResolution.desc_commutes f J I)⟩

variable {I : InjectiveResolution F} {J : InjectiveResolution F'} {f : F ⟶ F'}

/-- Apply a chosen cochain lift to sections on `O`, then change terminal chart. -/
@[expose] def modelMap (hO : IsTerminal O) (hO' : IsTerminal O')
    (φ : InjectiveResolution.Hom I J f) : model I O ⟶ model J O' :=
  (sectionComplex η O).map φ.hom ≫
    (terminalIso hO).hom.app J.cocomplex ≫ (terminalIso hO').inv.app J.cocomplex

/-- For a common terminal chart the model map is exactly the localized
cochain map of sections obtained by applying the given lift. -/
theorem modelMap_self (hO : IsTerminal O) (φ : InjectiveResolution.Hom I J f) :
    modelMap hO hO φ =
      DerivedCategory.Q.map (HomologicalComplex.extendMap
        (((sections η O).mapHomologicalComplex _).map φ.hom) ComplexShape.embeddingUpNat) := by
  have e := (terminalIso hO).hom_inv_id_app J.cocomplex
  exact (congrArg ((sectionComplex η O).map φ.hom ≫ ·) e).trans (comp_id _)

section

private theorem transport_square {C : Type*} [Category* C] {A B A' B' X Y Z : C}
    {f : A ⟶ B} {g : A' ⟶ B'} {h : X ⟶ Y}
    (i : A ≅ A') (j : B ≅ B') (k : Z ≅ B') (a : A' ≅ X) (b : B' ≅ Y)
    (h₁ : f ≫ j.hom = i.hom ≫ g) (h₂ : g ≫ b.hom = a.hom ≫ h) :
    (f ≫ j.hom ≫ k.inv) ≫ (k ≪≫ b).hom = (i ≪≫ a).hom ≫ h := by
  rw [Iso.trans_hom, Iso.trans_hom, assoc, assoc, Iso.inv_hom_id_assoc, ← assoc, h₁,
    assoc, h₂, assoc]

end

/-- Changing the terminal chart and lifting the coefficient map to resolutions
realizes exactly the functorial map of derived sections. -/
theorem modelIso_naturality (hO : IsTerminal O) (hO' : IsTerminal O')
    (φ : InjectiveResolution.Hom I J f) :
    modelMap hO hO' φ ≫ (modelIso J hO').hom =
      (modelIso I hO).hom ≫ (derivedSections η).map f := by
  let G := sections η (Scheme.Etale.mk (𝟙 η))
  exact transport_square ((terminalIso hO).app I.cocomplex) ((terminalIso hO).app J.cocomplex)
    ((terminalIso hO').app J.cocomplex) (resolutionIso G I) (resolutionIso G J)
    ((terminalIso hO).hom.naturality φ.hom) (resolutionIso_naturality G φ)

/-- The map on the localized models is independent of the lift. -/
theorem modelMap_eq (hO : IsTerminal O) (hO' : IsTerminal O')
    (φ ψ : InjectiveResolution.Hom I J f) : modelMap hO hO' φ = modelMap hO hO' ψ := by
  rw [← cancel_mono (modelIso J hO').hom, modelIso_naturality, modelIso_naturality]

/-- The isomorphism between two models is independent of the lift of the identity. -/
theorem modelMap_id (hO : IsTerminal O) (hO' : IsTerminal O') {I' : InjectiveResolution F}
    (φ : InjectiveResolution.Hom I I' (𝟙 F)) :
    modelMap hO hO' φ = (modelIso I hO ≪≫ (modelIso I' hO').symm).hom := by
  rw [← cancel_mono (modelIso I' hO').hom, modelIso_naturality, (derivedSections η).map_id,
    comp_id, Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id]

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
