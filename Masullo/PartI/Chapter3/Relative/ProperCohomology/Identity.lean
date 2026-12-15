module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Identity.Kan
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Homology.Functor

/-!
# Relative étale de Rham cohomology of the identity

ADII v1, Theorem 9.3.1, pp. 26–27 (`thm:s2-rel`), and Complete,
Theorem I.3.5.5.1, pp. 107–108 (`1:thm:s2-rel`). The verification of the
de Rham hypothesis for the identity needs no framing and works over
every commutative ring.

The constructions hidden by the module boundaries in Sec9e and Sec9e2
are written out here using their public existence theorems. In particular
the sheaf complex is the choice from `exists_relEtaleComplex`, and sections
are evaluated on the identity object after an injective replacement.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "Mod₀" R:arg => (ModuleCat R : Type 1)

section Comparison

/-- As in Sec7g, left exactness controls degree zero. Higher degrees
are covered by the vanishing assumption on the evaluated resolution. -/
private theorem quasiIso_sections {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F : C} (I : InjectiveResolution F) (G : C ⥤ D)
    [G.Additive] [PreservesFiniteLimits G]
    (h : ∀ n : ℕ, 0 < n → IsZero (((G.mapHomologicalComplex upN).obj I.cocomplex).homology n)) :
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  let s := (singleMapHomologicalComplex G upN 0).inv.app F
  let φ := s ≫ (G.mapHomologicalComplex upN).map I.ι
  have hφ : QuasiIso φ := by
    rw [quasiIso_iff]
    rintro (_ | n)
    · let K := (CochainComplex.single₀ D).obj (G.obj F)
      have : IsIso (K.iCycles 0) :=
        K.isIso_iCycles 0 1 (by simp) (single_obj_d _ _ _ _ _)
      have he : cyclesMap φ 0 = K.iCycles 0 ≫ I.toRightDerivedZero' G := by
        rw [← cancel_mono (((G.mapHomologicalComplex upN).obj I.cocomplex).iCycles 0),
          cyclesMap_i, Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles]
        simp only [φ, s, comp_f, singleMapHomologicalComplex_inv_app_self,
          CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
          Functor.mapHomologicalComplex_map_f]
        change K.iCycles 0 ≫ G.map (𝟙 F) ≫ G.map (I.ι.f 0) = _
        rw [G.map_id]
        exact congrArg (K.iCycles 0 ≫ ·) (Category.id_comp (G.map (I.ι.f 0)))
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have : IsIso (K.homologyπ 0 ≫ homologyMap φ 0) := by
        rw [homologyπ_naturality, he]
        infer_instance
      exact IsIso.of_isIso_comp_left (K.homologyπ 0) _
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n),
        exactAt_iff_isZero_homology]
      exact h (n + 1) (Nat.succ_pos _)
  exact quasiIso_of_comp_left s ((G.mapHomologicalComplex upN).map I.ι)

private def derivedSingleIso {D : Type*} [Category* D] [Abelian D]
    {F : D} {K I : CochainComplex D ℕ} (u : K ⟶ I) (hu : QuasiIso u)
    (e : K ≅ (CochainComplex.single₀ D).obj F) :
    DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj ((single D upZ 0).obj F) :=
  let j := ComplexShape.embeddingUpNat
  (asIso (DerivedCategory.Q.map (extendMap u j))).symm ≪≫
    DerivedCategory.Q.mapIso ((j.extendFunctor D).mapIso e ≪≫ extendSingleIso j F 0 0 rfl)

end Comparison

variable (R : Type) [CommRing R]
local notation "X" => Spec (CommRingCat.of R)
local notation "Sh" => Sheaf (Scheme.smallEtaleTopology X) (Mod₀ R)
local notation "H" => exists_relEtaleComplex (𝟙 X) (specifiedRelDeRham R)
local notation "Γ₀" => sheafToPresheaf (Scheme.smallEtaleTopology X) (Mod₀ R) ⋙
  Functor.obj (evaluation _ _) (op (Scheme.Etale.mk (𝟙 X)))

local notation "res" => relRestrictCharts X R

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The universal arrow followed by the
map to an injective replacement is a quasi-isomorphism on the entire
affine étale basis, with its restriction maps. -/
theorem specifiedRelResolution_onCharts (I : CochainComplex Sh ℕ) (i : (H).choose ⟶ I)
    (hi : QuasiIso i) (hI : ∀ n, Injective (I.X n)) :
    QuasiIso ((H).choose_spec.choose ≫ ((res).mapHomologicalComplex upN).map i) := by
  obtain ⟨a, ha⟩ := specifiedRelEtaleComplexIso R
  let J : InjectiveResolution (identityFunctionsSheaf R) :=
    { cocomplex := I
      injective := hI
      ι := a.inv ≫ i
      quasiIso := quasiIso_comp _ _ }
  let G := (res).mapHomologicalComplex upN
  have h : QuasiIso (G.map J.ι) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro V
    let T := (Scheme.AffineEtale.Spec X).obj V.unop
    have : IsAffine T.left := inferInstanceAs (IsAffine (Spec V.unop.left.unop))
    exact quasiIso_sections J (sheafToPresheaf (X).smallEtaleTopology (Mod₀ R) ⋙
      (evaluation _ _).obj (op T))
      (identityFunctions_isZero R J T)
  have e : (specifiedRelChartComplexIso R).hom ≫ G.map J.ι =
      (H).choose_spec.choose ≫ G.map i := by
    change (specifiedRelChartComplexIso R).hom ≫ G.map (a.inv ≫ i) = _
    rw [← ha, Category.assoc, ← G.map_comp, Iso.hom_inv_id_assoc]
  rw [← e]
  exact quasiIso_comp _ _

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For any nonnegative injective replacement
of the universal sheafification, derived sections on the identity are `R[0]`. -/
def specifiedRelResolutionIso (I : CochainComplex Sh ℕ) (i : (H).choose ⟶ I)
    (hi : QuasiIso i) (hI : ∀ n, Injective (I.X n)) :
    DerivedCategory.Q.obj ((((Γ₀).mapHomologicalComplex upN).obj I).extend
      ComplexShape.embeddingUpNat) ≅
    DerivedCategory.Q.obj ((single (Mod₀ R) upZ 0).obj (ModuleCat.of R R)) := by
  let V : (X).AffineEtale := Scheme.AffineEtale.mk (𝟙 X)
  let E := (evaluation (X).AffineEtaleᵒᵖ (Mod₀ R)).obj (op V)
  let u := (H).choose_spec.choose ≫ ((res).mapHomologicalComplex upN).map i
  have hu := (quasiIso_iff_evaluation u).mp (specifiedRelResolution_onCharts R I i hi hI) (op V)
  exact derivedSingleIso ((E.mapHomologicalComplex upN).map u) hu
    ((E.mapHomologicalComplex upN).mapIso (specifiedRelChartComplexIso R) ≪≫
      (singleMapHomologicalComplex Γ₀ upN 0).app (identityFunctionsSheaf R) ≪≫
      (CochainComplex.single₀ _).mapIso (identityFunctionsSections R))

/-- The sheafification chosen in `exists_relEtaleComplex` has a nonnegative
injective replacement of precisely the form used in Sec9e2. -/
theorem exists_specifiedRelResolution :
    ∃ (I : CochainComplex Sh ℕ) (i : (H).choose ⟶ I),
      QuasiIso i ∧ ∀ n, Injective (I.X n) := by
  let J := injectiveResolution (identityFunctionsSheaf R)
  let a := (specifiedRelEtaleComplexIso R).choose
  exact ⟨J.cocomplex, a.hom ≫ J.ι, quasiIso_comp _ _, J.injective⟩

/-- Derived étale global sections with the choices from Sec9e and Sec9e2 made explicit. -/
@[expose] def specifiedRelEtaleSections : DerivedCategory (Mod₀ R) :=
  let K := ((Γ₀).mapHomologicalComplex upN).obj (exists_specifiedRelResolution R).choose
  DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

/-- The derived calculation for the chosen replacement, valid over every base ring. -/
def specifiedRelEtaleSectionsIso :
    specifiedRelEtaleSections R ≅
      DerivedCategory.Q.obj ((single (Mod₀ R) upZ 0).obj (ModuleCat.of R R)) :=
  let h := exists_specifiedRelResolution R
  specifiedRelResolutionIso R h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

/-- The cohomology modules of the explicitly specified relative complex. -/
@[expose] def specifiedRelDeRhamCoh (i : ℤ) : Mod₀ R :=
  (DerivedCategory.homologyFunctor (Mod₀ R) i).obj (specifiedRelEtaleSections R)

private def specifiedHomology (i : ℤ) :
    specifiedRelDeRhamCoh R i ≅ ((single (Mod₀ R) upZ 0).obj (ModuleCat.of R R)).homology i :=
  (DerivedCategory.homologyFunctor (Mod₀ R) i).mapIso (specifiedRelEtaleSectionsIso R) ≪≫
    (DerivedCategory.homologyFunctorFactors (Mod₀ R) i).app _

/-- The only surviving row gives the base ring in degree zero. -/
def specifiedRelDeRhamCoh_zero : specifiedRelDeRhamCoh R 0 ≅ ModuleCat.of R R :=
  specifiedHomology R 0 ≪≫ singleObjHomologySelfIso upZ 0 _

/-- All nonzero degrees vanish, including the negative degrees of the extension to `ℤ`. -/
theorem specifiedRelDeRhamCoh_isZero (i : ℤ) (hi : i ≠ 0) :
    IsZero (specifiedRelDeRhamCoh R i) :=
  (isZero_single_obj_homology upZ 0 (ModuleCat.of R R) i hi).of_iso (specifiedHomology R i)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The identity satisfies the global
hypotheses for the explicit sheafification and resolution above. -/
theorem specifiedRelDeRhamCoh_identity :
    IsProper (𝟙 X) ∧ ∀ i : ℤ, Module.Finite R (specifiedRelDeRhamCoh R i) ∧
      Module.Projective R (specifiedRelDeRhamCoh R i) := by
  refine ⟨inferInstance, fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    let e : R ≃ₗ[R] specifiedRelDeRhamCoh R 0 := (specifiedRelDeRhamCoh_zero R).symm.toLinearEquiv
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp (specifiedRelDeRhamCoh_isZero R i hi)
    exact ⟨inferInstance, inferInstance⟩

section Interface

private theorem relDeRham_eq_specified
    (hmap : ∀ {A B : (smoothAlgebras R).FullSubcategory} (g : A ⟶ B),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose) :
    relDeRham R = specifiedRelDeRham R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun A B g => ?_)
  change relDeRhamMap g = 𝟙 _ ≫ (exists_relDeRhamMap g).exists.choose ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact hmap g

private theorem chosenResolution_eq {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (h : K = L)
    (hK : ∃ (I : CochainComplex C ℕ) (i : K ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n))
    (hL : ∃ (I : CochainComplex C ℕ) (i : L ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n)) :
    hK.choose = hL.choose := by
  subst L
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Transfer to the names of Sec9e2.
The three parameters are the defining equations of `relDeRhamMap`,
`relEtaleComplex` and `relEtaleSections` for general inputs. These bodies
are private to their defining modules. -/
theorem relDeRhamCoh_identity
    (hmap : ∀ {A B : (smoothAlgebras R).FullSubcategory} (g : A ⟶ B),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose)
    (hcomplex : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Smooth f]
      (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (Mod₀ R) ℕ),
      relEtaleComplex f G = (exists_relEtaleComplex f G).choose)
    (hsections : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Smooth f]
      (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (Mod₀ R) ℕ),
      relEtaleSections f G =
        let Yid : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance
        let Γ := sheafToPresheaf Y.smallEtaleTopology (Mod₀ R) ⋙ (evaluation _ _).obj (op Yid)
        let K := (Γ.mapHomologicalComplex upN).obj (exists_relResolution f G).choose
        DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) :
    IsProper (𝟙 X) ∧ ∀ i : ℤ, Module.Finite R (relDeRhamCoh (𝟙 X) i) ∧
      Module.Projective R (relDeRhamCoh (𝟙 X) i) := by
  have he : relEtaleSections (𝟙 X) (relDeRham R) = specifiedRelEtaleSections R := by
    rw [relDeRham_eq_specified R hmap, hsections,
      chosenResolution_eq (hcomplex (𝟙 X) (specifiedRelDeRham R))
        (exists_relResolution _ _) (exists_specifiedRelResolution R)]
    rfl
  unfold relDeRhamCoh relCoh
  rw [he]
  exact specifiedRelDeRhamCoh_identity R

end Interface

end Masullo.ADII.Scholze
