module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.CompletedComparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison.Lifts
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Masullo.PartI.Chapter3.EtaleDescent.Global.ModelPullbacks
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.EtaleComparison
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Taylor comparison for the labelled site

ADII v1, Theorem 8.2.1, p. 18, and Proposition 10.1.1, p. 33. We use the
site of Definition 8.1.2, with both precisions in the index. Compare
Complete, Proposition I.3.2.1.3, p. 84, equation (I.3.2.1.4). In that
edition the first term uses the derived completion of a sheaf on a site
with a single precision and étale charts.

We work with underlying complexes. On the site side we restrict scalars
*in the derived category* along the Taylor map. The common presentation
instead restricts the nonnegative normalized complex before extending by
zero. The first comparison below reconciles the two orders naturally.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNatural

open CategoryTheory Limits Opposite AlgebraicGeometry Descent Higher
  _root_.Masullo.ADII.Affine

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "res" => ModuleCat.restrictScalars taylor
local notation "resD" => Functor.mapDerivedCategory (res)
local notation "extSh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "extH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "Qh" => extSh ⋙ DerivedCategory.Q

section Restriction

open HomologicalComplex

private def restrictExtend :
    extSh ⋙ (res).mapHomologicalComplex (.up ℤ) ≅
      (res).mapHomologicalComplex (.up ℕ) ⋙ extH :=
  NatIso.ofComponents (fun K => (mapHomologicalComplexExtendIso (res) K
    ComplexShape.embeddingUpNat).symm)
    (fun {K _} f => mapHomologicalComplexExtendIso_inv_naturality (res) K f
      ComplexShape.embeddingUpNat)

/-- Exact restriction of the localized normalized complex agrees with the
functor used in the affine Taylor comparison, naturally on all ring maps. -/
def restrictCochainsIso : cochains ⋙ Qh ⋙ resD ≅ restrictedCochains :=
  Functor.isoWhiskerLeft cochains
    (Functor.isoWhiskerLeft (extSh) (res).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight restrictExtend DerivedCategory.Q)

end Restriction

section Quotients

private theorem projection_ext (A : Sm) (V : generatingSets A.obj) (a : SimplexCategory)
    (x y : (finiteCech (stage A V)).obj a)
    (he : ∀ m n : ℕ+, (⟨A, V, a, m, n⟩ : Site.Stage).projection x =
      (⟨A, V, a, m, n⟩ : Site.Stage).projection y) : x = y := by
  let t : Site.Stage := ⟨A, V, a, 1, 1⟩
  let c := (CompletionPair.localPolynomial t.presentation.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv
  apply c.injective
  apply Subtype.ext
  funext i
  let j : ℕ × ℕ := (i.1 + 1, i.2 + 1)
  have hj : i ≤ j := ⟨Nat.le_succ _, Nat.le_succ _⟩
  have hv : (c x).val j = (c y).val j := he ⟨_, Nat.succ_pos i.1⟩ ⟨_, Nat.succ_pos i.2⟩
  rw [← (c x).property i j hj, hv, (c y).property i j hj]

/-- Paper: Complete equation (I.3.4.3.1), p. 97. The cosimplicial substitution
used below is characterized by the actual morphisms of all mixed quotients,
with the two positive precisions allowed to vary independently. -/
theorem stageMap_iff {A B : Sm} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (u : finiteCech (stage A V) ⟶ finiteCech (stage B W)) :
    u = Affine.stageMap f V W hw ↔
      ∀ (a : SimplexCategory) (m n : ℕ+),
        let t : Site.Stage := ⟨A, V, a, m, n⟩
        let t' : Site.Stage := ⟨B, W, a, m, n⟩
        let σ : t.Substitution t' := ⟨f, hw, 𝟙 a, le_rfl, le_rfl⟩
        ∀ x, t'.projection (u.app a x) = σ.map (t.projection x) := by
  have hproj (a : SimplexCategory) (m n : ℕ+) (x : (finiteCech (stage A V)).obj a) :
      let t : Site.Stage := ⟨A, V, a, m, n⟩
      let t' : Site.Stage := ⟨B, W, a, m, n⟩
      let σ : t.Substitution t' := ⟨f, hw, 𝟙 a, le_rfl, le_rfl⟩
      t'.projection ((Affine.stageMap f V W hw).app a x) = σ.map (t.projection x) := by
    intro t t' σ
    refine Eq.trans ?_ (σ.map_projection x).symm
    rw [show σ.θ = 𝟙 a from rfl, CategoryTheory.Functor.map_id]
    rfl
  constructor
  · rintro rfl a m n
    exact hproj a m n
  · intro hu
    apply NatTrans.ext
    funext a
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact projection_ext B W a _ _ fun m n => (hu a m n x).trans (hproj a m n x).symm

end Quotients

section Presentations

variable {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
    {k l : ℕ} {A B : Sm}

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The second arrow for a finite
polynomial presentation of any smooth lift with the given special fibre. -/
def taylorLift (U : ToricPresentation k R) (A : Sm) (φ : red(R) ≃+* A.obj) :
    taylorCompletionFunctor.obj (habiroCohomology.obj A) ≅
      (resD).obj ((Qh).obj (normalize (finiteCech U))) :=
  (completedComparison ≪≫ restrictCochainsIso.symm).app A ≪≫ (resD).mapIso (liftIso U A φ).symm

/-- The map from a single presentation to the filtered colimit recovers
the original completed Taylor comparison after restriction of scalars. -/
theorem taylorLift_fac (U : ToricPresentation k R) (A : Sm) (φ : red(R) ≃+* A.obj) :
    taylorLift U A φ ≪≫ (resD).mapIso (liftIso U A φ) ≪≫ restrictCochainsIso.app A =
      completedComparison.app A := by
  rw [taylorLift, Functor.mapIso_symm, Iso.trans_assoc, Iso.symm_self_id_assoc,
    NatIso.trans_app, Iso.trans_assoc]
  exact (congrArg (completedComparison.app A ≪≫ ·)
    (Iso.symm_self_id (restrictCochainsIso.app A))).trans (Iso.trans_refl _)

/-- A compatible relabelling of the variables of two lifts induces the
normalized substitution under the Taylor identifications. -/
theorem taylorLift_naturality (f : A ⟶ B) (U : ToricPresentation k R) (V : ToricPresentation l T)
    (φ : red(R) ≃+* A.obj) (ψ : red(T) ≃+* B.obj) (s : Fin k → Fin l)
    (hs : ∀ i, (ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (s i)))) :
    taylorCompletionFunctor.map (habiroCohomology.map f) ≫ (taylorLift V B ψ).hom =
      (taylorLift U A φ).hom ≫
        (resD).map ((Qh).map (normalizeMap (Affine.substitution U V _ s hs))) := by
  let t : habiroCohomology ⋙ taylorCompletionFunctor ≅ cochains ⋙ Qh ⋙ resD :=
    completedComparison ≪≫ restrictCochainsIso.symm
  change (habiroCohomology ⋙ taylorCompletionFunctor).map f ≫ t.hom.app B ≫
    (resD).map (liftIso V B ψ).inv =
    (t.hom.app A ≫ (resD).map (liftIso U A φ).inv) ≫ _
  rw [← Category.assoc, t.hom.naturality, Category.assoc, Category.assoc]
  have he := liftIso_inv_naturality f U V φ ψ s hs
  exact congrArg (t.hom.app A ≫ ·) (((resD).map_comp _ _).symm.trans
    ((congrArg (resD).map he).trans ((resD).map_comp _ _)))

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Specialization to the normalized
complex for any finite generating subset of the smooth ℤ-algebra. -/
def taylorPresentation (A : Sm) (V : generatingSets A.obj) :
    taylorCompletionFunctor.obj (habiroCohomology.obj A) ≅
      (resD).obj ((Qh).obj (normalize (finiteCech (stage A V)))) :=
  taylorLift (stage A V) A (fiberEquiv A)

/-- Naturality for every admissible pair of finite generating sets, with
the normalized substitution on the right. -/
theorem taylorPresentation_naturality (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    taylorCompletionFunctor.map (habiroCohomology.map f) ≫ (taylorPresentation B W).hom =
      (taylorPresentation A V).hom ≫
        (resD).map ((Qh).map (normalizeMap (Affine.stageMap f V W hw))) :=
  taylorLift_naturality f (stage A V) (stage B W) (fiberEquiv A) (fiberEquiv B)
    (labelMap f V W hw) (labelMap_eval f V W hw)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84, and Proposition 10.1.1, p. 33.
Objectwise, the comparison through any one finite generating set gives
the first arrow for the labelled site. This uses an arbitrary witness of
`affine_sections`. The simultaneous choice is `siteComparison` below. -/
def viaPresentation (A : Sm) (Y : SmSch) (e : Y.obj ≅ Spec A.obj)
    (V : generatingSets A.obj) :
    (resD).obj (Site.derivedSections Y) ≅ taylorCompletionFunctor.obj (habiroCohomology.obj A) :=
  (resD).mapIso (Site.affine_sections A Y e V).some ≪≫ (taylorPresentation A V).symm

end Presentations

section AffineAgreement

/-- The usual spectrum functor with its codomain restricted to smooth
schemes. In particular the map of a homomorphism is literally Spec.map. -/
@[expose] def smoothSpec : Smᵒᵖ ⥤ SmSch :=
  smoothSchemes.lift (smoothRings.ι.op ⋙ Scheme.Spec) fun A => by
    change Smooth (specZIsTerminal.from (Spec A.unop.obj))
    rw [show specZIsTerminal.from (Spec A.unop.obj) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ A.unop.obj)) from specZIsTerminal.hom_ext _ _,
      HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact A.unop.property

variable {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)

open Higher.IAlgebra

-- The affine agreement can be supplied on any functor naturally
-- isomorphic to Spec. Lift this whole isomorphism before applying G.
private theorem affineAgreementIso :
    Nonempty (smoothSpec.rightOp ⋙ G.value ⋙ underlying ⋙ DerivedCategory.Q ≅
      cochains ⋙ Qh) := by
  obtain ⟨spec, α, W, l, r, hl, hr⟩ := G.affineAgreement
  let j : spec ≅ smoothSpec := (smoothSchemes.fullyFaithfulι.whiskeringRight Smᵒᵖ).preimageIso α
  let k : smoothSpec.rightOp ≅ spec.rightOp :=
    (Functor.leftOpRightOpEquiv Sm SmSch).functor.mapIso j.op
  let U := underlying ⋙ DerivedCategory.Q
  have hL : IsIso (Functor.whiskerRight l U) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro A
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hl A)
  have hR : IsIso (Functor.whiskerRight r U) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro A
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr A)
  exact ⟨Functor.isoWhiskerRight k (G.value ⋙ U) ≪≫
    asIso (Functor.whiskerRight l U) ≪≫ (asIso (Functor.whiskerRight r U)).symm ≪≫
    (underlying_comparison T).some⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The pullbacks of the given global
model agree with the normalized cochain maps on the entire affine category. -/
def globalCochainsIso :
    smoothSpec.rightOp ⋙ G.value ⋙ underlying ⋙ DerivedCategory.Q ≅ cochains ⋙ Qh :=
  (affineAgreementIso G).some

/-- The comparison with the common affine complex after restriction along
the Taylor homomorphism. The maps on the left are those of the global model. -/
def globalRestrictedIso :
    smoothSpec.rightOp ⋙ G.value ⋙ underlying ⋙ DerivedCategory.Q ⋙ resD ≅ restrictedCochains :=
  Functor.isoWhiskerRight (globalCochainsIso G) (resD) ≪≫ restrictCochainsIso

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The first equivalence on the global
model for sections, natural for its actual pullbacks along maps of spectra. -/
def globalTaylorIso :
    smoothSpec.rightOp ⋙ G.value ⋙ underlying ⋙ DerivedCategory.Q ⋙ resD ≅
      habiroCohomology ⋙ taylorCompletionFunctor :=
  globalRestrictedIso G ≪≫ completedComparison.symm

end AffineAgreement

section SitePullbacks

open Higher.IAlgebra

/-- Fix one of the global models of Theorem 7.3.1. No affine presentation
or Taylor comparison enters this choice. -/
def sectionModel : GlobalModel (exists_totalization exists_discreteModel.some).some :=
  (globalization _).some

/-- Identify the labelled-site sections with the chosen global model
via the two objectwise comparisons with étale sections. -/
def siteModelIso (Y : SmSch) :
    Site.derivedSections Y ≅ (sectionModel.value ⋙ underlying ⋙ DerivedCategory.Q).obj (op Y) :=
  (Site.site_etale Y).some ≪≫ (sectionModel.sections_iso Y).some.symm

/-- Paper: Complete Theorems I.3.2.1.4 and I.3.2.1.4, p. 84 and 18.
The global model's pullbacks on the objects computed by the labelled-site
resolutions. The object identifications are chosen once on all smooth
schemes. This does not construct morphisms of labelled sites. -/
@[expose] def siteSections : SmSchᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Sh) where
  obj Y := Site.derivedSections Y.unop
  map {Y Z} f := (siteModelIso Y.unop).hom ≫
    (sectionModel.value ⋙ underlying ⋙ DerivedCategory.Q).map f ≫ (siteModelIso Z.unop).inv
  map_id Y := by rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The site objects with these pullbacks present the global functor. -/
def siteSectionsIso :
    siteSections ≅ sectionModel.value ⋙ underlying ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun Y => siteModelIso Y.unop) (by
    intro Y Z f
    exact (siteModelIso Z.unop).eq_comp_inv.mp (Category.assoc _ _ _).symm)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The pullbacks used here are
computed by the actual diagonal maps on *all* augmented affine hypercovers,
including maps over a change of the base scheme. -/
def siteCoverIso :
    baseScheme.op ⋙ siteSections ≅ coverDiagram ⋙ normalization ⋙ Qh :=
  Functor.isoWhiskerLeft baseScheme.op siteSectionsIso ≪≫
    (model_cover_comparison sectionModel).some

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. First arrow for the labelled
site of ADII v1, natural in the smooth ℤ-algebra, using §7.3 pullbacks. -/
def siteTaylorIso :
    smoothSpec.rightOp ⋙ siteSections ⋙ resD ≅ habiroCohomology ⋙ taylorCompletionFunctor :=
  Functor.isoWhiskerLeft smoothSpec.rightOp
    (Functor.isoWhiskerRight siteSectionsIso (resD)) ≪≫ globalTaylorIso sectionModel

/-- The natural comparison over the completed polynomial ring, before
restriction of scalars. It uses only the global model and §7 cochains. -/
def siteCochainsIso : smoothSpec.rightOp ⋙ siteSections ≅ cochains ⋙ Qh :=
  Functor.isoWhiskerLeft smoothSpec.rightOp siteSectionsIso ≪≫ globalCochainsIso sectionModel

/-- The first arrow followed by the affine Taylor equivalence recovers
the scalar restriction of the above comparison with common cochains. -/
theorem siteTaylorIso_fac :
    siteTaylorIso ≪≫ completedComparison ≪≫ restrictCochainsIso.symm =
      Functor.isoWhiskerRight siteCochainsIso (resD) := by
  simp only [siteTaylorIso, globalTaylorIso, globalRestrictedIso, siteCochainsIso,
    Functor.isoWhiskerRight_trans, Iso.trans_assoc, Iso.symm_self_id_assoc,
    Iso.self_symm_id, Iso.trans_refl]
  rfl

/-- With the site calculation over Ŝ fixed, the first arrow is uniquely
determined by the original Taylor map on uncompleted cochains. -/
theorem siteTaylorIso_iff (i : smoothSpec.rightOp ⋙ siteSections ⋙ resD ≅
    habiroCohomology ⋙ taylorCompletionFunctor) :
    i = siteTaylorIso ↔ completedUnit ≫ i.inv ≫
      (Functor.isoWhiskerRight siteCochainsIso (resD) ≪≫ restrictCochainsIso).hom = comparison := by
  have hj : Functor.isoWhiskerRight siteCochainsIso (resD) ≪≫ restrictCochainsIso =
      siteTaylorIso ≪≫ completedComparison := by
    rw [← siteTaylorIso_fac, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [hj]
  constructor
  · rintro rfl
    rw [Iso.trans_hom, Iso.inv_hom_id_assoc, completedComparison_fac]
  · intro hi
    have hu : i.symm ≪≫ siteTaylorIso ≪≫ completedComparison = completedComparison :=
      existsUnique_completedComparison.unique hi completedComparison_fac
    have h := congrArg (fun j => i ≪≫ j ≪≫ completedComparison.symm) hu
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
      using h.symm

end SitePullbacks

section AffineSite

-- A chosen affine identification gives a map from Spec A to Y, hence a
-- map from the sections of Y to the sections over Spec A.
private def chart (A : Sm) (Y : SmSch) (e : Y.obj ≅ Spec A.obj) :
    smoothSpec.obj (op A) ≅ Y :=
  smoothSchemes.fullyFaithfulι.preimageIso e.symm

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, first arrow with the labelled
site of ADII v1. Here Y can be any smooth scheme identified with Spec A.
The scalar restriction is applied to the actual derived sections. -/
def siteComparison (A : Sm) (Y : SmSch) (e : Y.obj ≅ Spec A.obj) :
    (resD).obj (Site.derivedSections Y) ≅ taylorCompletionFunctor.obj (habiroCohomology.obj A) :=
  (siteSections ⋙ resD).mapIso (chart A Y e).op ≪≫ siteTaylorIso.app A

variable {A B : Sm} {Y Z : SmSch}

private theorem chart_naturality (f : A ⟶ B) (g : Z ⟶ Y)
    (e : Y.obj ≅ Spec A.obj) (d : Z.obj ≅ Spec B.obj)
    (h : g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom) :
    g.op ≫ (chart B Z d).op.hom = (chart A Y e).op.hom ≫ smoothSpec.rightOp.map f := by
  suffices (chart B Z d).hom ≫ g = smoothSpec.map f.op ≫ (chart A Y e).hom from
    congrArg Quiver.Hom.op this
  apply smoothSchemes.ι.map_injective
  exact d.inv_comp_eq.mpr ((e.eq_comp_inv.mpr h).trans (Category.assoc _ _ _))

private theorem onChart_naturality {D : Type*} [Category* D] (F : SmSchᵒᵖ ⥤ D)
    {K : Sm ⥤ D} (i : smoothSpec.rightOp ⋙ F ≅ K)
    (f : A ⟶ B) (g : Z ⟶ Y) (e : Y.obj ≅ Spec A.obj) (d : Z.obj ≅ Spec B.obj)
    (h : g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom) :
    F.map g.op ≫ (F.mapIso (chart B Z d).op ≪≫ i.app B).hom =
      (F.mapIso (chart A Y e).op ≪≫ i.app A).hom ≫ K.map f := by
  have hn : F.map (smoothSpec.rightOp.map f) ≫ i.hom.app B =
      i.hom.app A ≫ K.map f := i.hom.naturality f
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_hom, ← Category.assoc, ← F.map_comp, chart_naturality f g e d h,
    F.map_comp, Category.assoc, hn, Category.assoc]

/-- The first arrow commutes with every algebra map and every scheme map
representing it in the two affine identifications. -/
theorem siteComparison_naturality (f : A ⟶ B) (g : Z ⟶ Y)
    (e : Y.obj ≅ Spec A.obj) (d : Z.obj ≅ Spec B.obj)
    (h : g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom) :
    (resD).map (siteSections.map g.op) ≫ (siteComparison B Z d).hom =
      (siteComparison A Y e).hom ≫ taylorCompletionFunctor.map (habiroCohomology.map f) :=
  onChart_naturality (siteSections ⋙ resD) siteTaylorIso f g e d h

variable {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T] {k l : ℕ}

/-- Compute the site on a finite polynomial presentation of a smooth
lift. This calculation over Ŝ is independent of Taylor comparison. -/
def siteLift (U : ToricPresentation k R) (A : Sm) (φ : red(R) ≃+* A.obj)
    (Y : SmSch) (e : Y.obj ≅ Spec A.obj) :
    Site.derivedSections Y ≅ (Qh).obj (normalize (finiteCech U)) :=
  (siteSections.mapIso (chart A Y e).op ≪≫ siteCochainsIso.app A) ≪≫ (liftIso U A φ).symm

/-- For a substitution compatible on special fibres, the global pullback
is represented over Ŝ by the actual normalized map of completed envelopes. -/
theorem siteLift_naturality (f : A ⟶ B) (g : Z ⟶ Y)
    (e : Y.obj ≅ Spec A.obj) (d : Z.obj ≅ Spec B.obj)
    (h : g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom)
    (U : ToricPresentation k R) (V : ToricPresentation l T)
    (φ : red(R) ≃+* A.obj) (ψ : red(T) ≃+* B.obj) (s : Fin k → Fin l)
    (hs : ∀ i, (ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (s i)))) :
    siteSections.map g.op ≫ (siteLift V B ψ Z d).hom =
      (siteLift U A φ Y e).hom ≫ (Qh).map (normalizeMap (Affine.substitution U V _ s hs)) := by
  have hn := onChart_naturality siteSections siteCochainsIso f g e d h
  change siteSections.map g.op ≫
    (siteSections.mapIso (chart B Z d).op ≪≫ siteCochainsIso.app B).hom ≫ (liftIso V B ψ).inv =
    ((siteSections.mapIso (chart A Y e).op ≪≫ siteCochainsIso.app A).hom ≫ (liftIso U A φ).inv) ≫ _
  rw [← Category.assoc, hn, Category.assoc, liftIso_inv_naturality f U V φ ψ s hs,
    Category.assoc]

/-- Paper: Complete Proposition I.3.2.1.3, p. 84, equation (I.3.2.1.4). For every
finite lift presentation the two arrows compose to the restriction of
the affine calculation on the labelled site. -/
theorem siteComparison_lift (U : ToricPresentation k R) (A : Sm) (φ : red(R) ≃+* A.obj)
    (Y : SmSch) (e : Y.obj ≅ Spec A.obj) :
    siteComparison A Y e ≪≫ taylorLift U A φ = (resD).mapIso (siteLift U A φ Y e) := by
  have hi : siteTaylorIso.app A ≪≫ (completedComparison ≪≫ restrictCochainsIso.symm).app A =
      (resD).mapIso (siteCochainsIso.app A) :=
    congrArg (fun i => i.app A) siteTaylorIso_fac
  erw [siteComparison, taylorLift, Iso.trans_assoc, ← Iso.trans_assoc (siteTaylorIso.app A),
    hi, siteLift, Iso.trans_assoc, Functor.mapIso_trans, Functor.mapIso_trans]
  rfl

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. A simultaneous choice of the affine
calculation over Ŝ for all finite generating sets. -/
def sitePresentation (A : Sm) (Y : SmSch) (e : Y.obj ≅ Spec A.obj)
    (V : generatingSets A.obj) :
    Site.derivedSections Y ≅ (Qh).obj (normalize (finiteCech (stage A V))) :=
  siteLift (stage A V) A (fiberEquiv A) Y e

/-- Paper: Complete Proposition I.3.4.3.1, p. 98, structure sheaf case.
The global pullback on affine sections is the normalized labelled
substitution of (8.4.1) on any two compatible generating sets. -/
theorem sitePresentation_naturality (f : A ⟶ B) (g : Z ⟶ Y)
    (e : Y.obj ≅ Spec A.obj) (d : Z.obj ≅ Spec B.obj)
    (h : g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    siteSections.map g.op ≫ (sitePresentation B Z d W).hom =
      (sitePresentation A Y e V).hom ≫ (Qh).map (normalizeMap (Affine.stageMap f V W hw)) :=
  siteLift_naturality f g e d h (stage A V) (stage B W) (fiberEquiv A) (fiberEquiv B)
    (labelMap f V W hw) (labelMap_eval f V W hw)

/-- On a finite generating set the two arrows compose to the scalar
restriction of the simultaneous affine calculation. -/
theorem siteComparison_presentation (A : Sm) (Y : SmSch) (e : Y.obj ≅ Spec A.obj)
    (V : generatingSets A.obj) :
    siteComparison A Y e ≪≫ taylorPresentation A V =
      (resD).mapIso (sitePresentation A Y e V) :=
  siteComparison_lift (stage A V) A (fiberEquiv A) Y e

open Pretriangulated

/-- The site object itself realizes the derived limit of the derived
Taylor quotients of affine Habiro cohomology. -/
theorem site_isTaylorCompletion (A : Sm) (Y : SmSch) (e : Y.obj ≅ Spec A.obj) :
    IsTaylorCompletion (habiroCohomology.obj A) ((resD).obj (Site.derivedSections Y)) := by
  let i := siteComparison A Y e
  let shift := shiftFunctor (DerivedCategory (ModuleCat Habiro)) (1 : ℤ)
  obtain ⟨p, δ, hd⟩ := isTaylorCompletion_obj (habiroCohomology.obj A)
  refine ⟨i.hom ≫ p, δ ≫ shift.map i.inv,
    isomorphic_distinguished _ hd _ (Triangle.isoMk _ _ i (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact Category.comp_id _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp only [Triangle.mk_mor₃, Iso.refl_hom, Category.id_comp, Category.assoc, shift,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

end AffineSite

end Masullo.ADII.Hab.TaylorNatural
