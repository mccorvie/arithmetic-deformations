module

public import Masullo.PartII.Chapter3.Completed.TwoPrecisionSite
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §3. Derived sections on all opens of a smooth scheme. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

namespace PrismaticOpen

local notation "siteTopology" => topology f N

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The underlying module presheaf of the prismatic
structure sheaf satisfies descent for the same covering families. -/
theorem modules_isSheaf [Smooth f] :
    Presheaf.IsSheaf siteTopology ((structureSheaf f N).obj ⋙ forget₂ (CommAlgCat A) (AlgCat A) ⋙
      forget₂ (AlgCat A) (ModuleCat.{u} A)) := by
  let E : CommAlgCat.{u} A := CommAlgCat.of A (Polynomial A)
  have hE : Presieve.IsSheaf siteTopology ((structureSheaf f N).obj ⋙ coyoneda.obj (op E)) :=
    (structureSheaf f N).property E
  let e : coyoneda.obj (op E) ≅ forget (CommAlgCat.{u} A) :=
    NatIso.ofComponents
      (fun B => Equiv.toIso
        { toFun := fun φ => φ.hom Polynomial.X
          invFun := fun b => CommAlgCat.ofHom (Polynomial.aeval b)
          left_inv := fun φ => CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _))
          right_inv := fun b => Polynomial.aeval_X b })
      (fun {B₁ B₂} g => by
        ext φ
        rfl)
  have hT : Presieve.IsSheaf siteTopology
      (((structureSheaf f N).obj ⋙ forget₂ (CommAlgCat A) (AlgCat A) ⋙
        forget₂ (AlgCat A) (ModuleCat.{u} A)) ⋙ forget (ModuleCat.{u} A)) :=
    Presieve.isSheaf_iso siteTopology (Functor.isoWhiskerLeft (structureSheaf f N).obj e) hE
  exact Presheaf.isSheaf_of_isSheaf_comp siteTopology _ (forget (ModuleCat.{u} A))
    ((isSheaf_iff_isSheaf_of_type _ _).2 hT)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The structure sheaf as a sheaf of A-modules. -/
@[expose] def structureModules [Smooth f] : Sheaf siteTopology (ModuleCat.{u} A) :=
  ⟨_, modules_isSheaf f N⟩

local instance instSheafZeroSec3d [Smooth f] : HasZeroObject (Sheaf siteTopology (ModuleCat.{u} A)) :=
  hasZeroObject_of_hasTerminal_object

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. An injective resolution of the structure sheaf
in sheaves of A-modules computes its derived sections. -/
theorem resolution_exists [Smooth f] : Nonempty (InjectiveResolution (structureModules f N)) := by
  let J := siteTopology
  let K := (equivSmallModel (PrismaticOpen N f)).inverse.inducedTopology J
  have : ((equivSmallModel (PrismaticOpen N f)).functor.sheafPushforwardContinuous
      (ModuleCat.{u} A) J K).IsEquivalence := by
    change (((equivSmallModel (PrismaticOpen N f)).sheafCongr J K
      (ModuleCat.{u} A)).inverse).IsEquivalence
    infer_instance
  have : HasSheafify K (ModuleCat.{u} A) :=
    Functor.IsDenseSubsite.hasSheafify_of_isEquivalence J K
      (equivSmallModel (PrismaticOpen N f)).functor
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J (ModuleCat.{u} A)
  have : EnoughInjectives (Sheaf J (ModuleCat.{u} A)) :=
    IsGrothendieckAbelian.enoughInjectives.{u}
  exact ⟨InjectiveResolution.of (structureModules f N)⟩

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Sections over each open of X are compatible families
over the site above that open. Right Kan extension imposes these compatibilities. -/
@[expose] def sectionsOnOpens [Smooth f] : Sheaf siteTopology (ModuleCat.{u} A) ⥤ X.Opensᵒᵖ ⥤ ModuleCat.{u} A :=
  sheafToPresheaf siteTopology (ModuleCat.{u} A) ⋙ (toOpens f N).op.ran

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Taking sections over opens sends zero module maps to zero. -/
theorem sectionsOnOpens_preservesZero [Smooth f] :
    (sectionsOnOpens f N).PreservesZeroMorphisms := by
  dsimp only [sectionsOnOpens]
  infer_instance

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. A complex computing sheaf cohomology above each
open, obtained by applying sections to a resolution of the structure sheaf. -/
@[expose] def siteCochains [Smooth f] : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  letI := sectionsOnOpens_preservesZero f N
  let K := (resolution_exists f N).some.cocomplex.extend ComplexShape.embeddingUpNat
  (((sectionsOnOpens f N).mapHomologicalComplex _).obj K).asFunctor

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Derived sections of the structure sheaf with their
restriction maps. The top open gives RΓ(P(X/A), O). -/
@[expose] def derivedSections [Smooth f] : X.Opensᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  siteCochains f N ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The A-linear derived global sections of the site. -/
@[expose] def RGamma [Smooth f] : DerivedCategory (ModuleCat.{u} A) := (derivedSections f N).obj (op ⊤)

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The global unit of the structure sheaf is the
compatible family with value one on every finite chart open. -/
theorem unitSection_exists [Smooth f] :
    let O := (structureModules f N).obj
    let π := (toOpens f N).op
    ∃! z : (π.ran.obj O).obj (op ⊤), ∀ Y : PrismaticOpen N f,
      (π.ranCounit.app O).app (op Y)
        ((π.ran.obj O).map (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op z) =
          (1 : Y.sections) := by
  intro O π
  let K : X.Opensᵒᵖ ⥤ ModuleCat.{u} A := (Functor.const X.Opensᵒᵖ).obj (ModuleCat.of A A)
  let adj := π.ranAdjunction (ModuleCat.{u} A)
  let β : π ⋙ K ⟶ O :=
    { app := fun Y => ModuleCat.ofHom (Algebra.linearMap A Y.unop.sections)
      naturality := fun {Y₁ Y₂} g =>
        ModuleCat.hom_ext (LinearMap.ext fun x =>
          ((sectionsMap g.unop).hom.commutes x).symm) }
  let η : K ⟶ π.ran.obj O := (adj.homEquiv K O) β
  let z : (π.ran.obj O).obj (op ⊤) := (η.app (op ⊤)) (1 : A)
  have hz : ∀ Y : PrismaticOpen N f,
      (π.ranCounit.app O).app (op Y)
        ((π.ran.obj O).map (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op z) =
          (1 : Y.sections) := by
    intro Y
    have hnat := congrArg (fun φ => φ (1 : A))
      (η.naturality (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op)
    simp only [K, Functor.const_obj_map, ConcreteCategory.comp_apply] at hnat
    have heq : (π.ran.obj O).map (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op z =
        η.app (op Y.index.1.1.U) (1 : A) := hnat.symm
    rw [heq]
    have hsymm0 := NatTrans.congr_app ((adj.homEquiv K O).symm_apply_apply β) (op Y)
    have hsymm := congrArg (fun φ : ModuleCat.of A A ⟶ O.obj (op Y) => φ (1 : A)) hsymm0
    rw [Adjunction.homEquiv_symm_apply] at hsymm
    simp only [adj, Functor.ranAdjunction_counit, Functor.whiskeringLeft_obj_map, NatTrans.comp_app,
      Functor.whiskerLeft_app, ConcreteCategory.comp_apply, β] at hsymm
    exact hsymm.trans (map_one (algebraMap A Y.sections))
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  let η' : K ⟶ π.ran.obj O :=
    { app := fun U =>
        ModuleCat.ofHom (LinearMap.toSpanSingleton A _
          ((π.ran.obj O).map (homOfLE (le_top : U.unop ≤ ⊤)).op z'))
      naturality := fun {U V} g => by
        refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
        have hcomp : (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ g =
            (homOfLE (le_top : V.unop ≤ ⊤)).op := Subsingleton.elim _ _
        simp only [K, Functor.const_obj_map, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
        have h1 : (ModuleCat.Hom.hom (𝟙 (ModuleCat.of A A))) (1 : A) = (1 : A) := rfl
        have h2 : (LinearMap.toSpanSingleton A _
            ((π.ran.obj O).map (homOfLE (le_top : V.unop ≤ ⊤)).op z')) (1 : A) =
            (π.ran.obj O).map (homOfLE (le_top : V.unop ≤ ⊤)).op z' := one_smul A _
        rw [h1, h2]
        change ((π.ran.obj O).map (homOfLE (le_top : V.unop ≤ ⊤)).op) z' =
          ((π.ran.obj O).map g) (((π.ran.obj O).map (homOfLE (le_top : U.unop ≤ ⊤)).op) z')
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hcomp] }
  have hβ : (adj.homEquiv K O).symm η' = β := by
    ext ⟨Y⟩ : 2
    rw [Adjunction.homEquiv_symm_apply]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp only [adj, Functor.ranAdjunction_counit, Functor.whiskeringLeft_obj_map, NatTrans.comp_app,
      Functor.whiskerLeft_app, ModuleCat.hom_comp, LinearMap.comp_apply, η', β,
      ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
    change ((π.ranCounit.app O).app (op Y))
        (((π.ran.obj O).map (homOfLE (le_top : Y.index.1.1.U ≤ ⊤)).op) z') =
      algebraMap A Y.sections 1
    rw [map_one]
    exact hz' Y
  have hη_eq : η' = η :=
    (adj.homEquiv K O).symm.injective (hβ.trans ((adj.homEquiv K O).symm_apply_apply β).symm)
  have htop := congrArg (fun τ => (τ.app (op ⊤)) (1 : A)) hη_eq
  have hid : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) := rfl
  dsimp only [η'] at htop
  rw [hid, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at htop
  change (LinearMap.toSpanSingleton A _ z') (1 : A) = z at htop
  rw [LinearMap.toSpanSingleton_apply, one_smul] at htop
  exact htop

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The unit class as a map from A in degree zero.
Its defining cocycle is the image of the ordinary unit in the injective resolution. -/
theorem unitCocycle_exists [Smooth f] :
    let I := (resolution_exists f N).some
    let F := sectionsOnOpens f N
    let u := ((unitSection_exists f N).exists.choose)
    let α := (F.map ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0 ≫
      (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv)).app (op ⊤)
    let M := ModuleCat.of A A
    ∃! t : (CochainComplex.singleFunctor _ 0).obj M ⟶ (siteCochains f N).obj (op ⊤),
      (t.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (1 : A)) = α u := by
  intro I F u α M
  have : F.PreservesZeroMorphisms := sectionsOnOpens_preservesZero f N
  let K : CochainComplex (ModuleCat.{u} A) ℤ := (siteCochains f N).obj (op ⊤)
  let φ : M ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton A _ (α u))
  have hzero : ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 (structureModules f N)).inv ≫
      I.ι.f 0 ≫ (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv) ≫
      (I.cocomplex.extend ComplexShape.embeddingUpNat).d 0 1 = 0 := by
    rw [I.cocomplex.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1)
      (i' := 0) (j' := 1) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hcomm := I.ι.comm 0 1
    rw [HomologicalComplex.single_obj_d, zero_comp] at hcomm
    rw [reassoc_of% hcomm, zero_comp, comp_zero]
  have hαd : α ≫ K.d 0 1 = 0 := by
    change (F.map ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 (structureModules f N)).inv ≫
      I.ι.f 0 ≫ (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv)).app (op ⊤) ≫
      (F.map ((I.cocomplex.extend ComplexShape.embeddingUpNat).d 0 1)).app (op ⊤) = 0
    rw [← NatTrans.comp_app, ← F.map_comp, hzero, F.map_zero]
    rfl
  have hφ : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 0 k → φ ≫ K.d 0 k = 0 := by
    intro k hk
    obtain rfl : k = 1 := hk.symm.trans (zero_add 1)
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have h0 := congrArg (fun ψ => ψ u) hαd
    change (K.d 0 1) (α u) = 0 at h0
    change (K.d 0 1) ((LinearMap.toSpanSingleton A _ (α u)) (1 : A)) = 0
    rw [LinearMap.toSpanSingleton_apply, one_smul]
    exact h0
  let t : (CochainComplex.singleFunctor _ 0).obj M ⟶ K :=
    HomologicalComplex.mkHomFromSingle φ hφ
  have ht : (t.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (1 : A)) = α u := by
    rw [HomologicalComplex.mkHomFromSingle_f]
    change φ ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (1 : A))) = α u
    rw [Iso.inv_hom_id_apply]
    exact one_smul A (α u)
  refine ⟨t, ht, ?_⟩
  intro t' ht'
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (t'.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (1 : A)) =
    (t.f 0) ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv (1 : A))
  exact ht'.trans ht.symm

/-- Paper: Complete Theorem II.3.3.3.2, p. 180. The global prismatic section 1 in D(A). -/
@[expose] def unitClass [Smooth f] :
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A) ⟶ RGamma f N :=
  DerivedCategory.Q.map (unitCocycle_exists f N).exists.choose

local notation "pairs" => DiagonalChart f × SimplexCategory

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The substitution on the coefficient module for
one arrow of the product of chart pairs and the simplex category. -/
@[expose] def diagramMap [Smooth f] {i j : pairs} (g : i ⟶ j) :
    ModuleCat.of A (i.1.completedEnvelope i.2.len N) ⟶
      ModuleCat.of A (j.1.completedEnvelope j.2.len N) :=
  ModuleCat.ofHom (DiagonalChart.completedAlgMap N (leOfHom g.1) g.2).toLinearMap

section EnvelopeMapFunctorial

private theorem substitution_id (C : DiagonalChart f) (a : SimplexCategory) :
    DiagonalChart.substitution (leOfHom (𝟙 C)) (𝟙 a) = AlgHom.id A _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [DiagonalChart.substitution, MvPolynomial.rename_X, AlgHom.id_apply]
  congr 1
  ext1
  · rfl
  · refine Subtype.ext ?_
    change (X.presheaf.map (𝟙 (op C.U))) i.2.val = i.2.val
    rw [CategoryTheory.Functor.map_id]
    rfl

private theorem envelopeMap_id [Smooth f] (C : DiagonalChart f) (a : SimplexCategory) :
    DiagonalChart.envelopeMap N (leOfHom (𝟙 C)) (𝟙 a) = AlgHom.id A _ := by
  have huniq := DiagonalChart.envelopeMap_exists N (leOfHom (𝟙 C)) (𝟙 a)
  refine huniq.unique huniq.exists.choose_spec ?_
  rw [substitution_id f C a]
  rfl

private theorem substitution_comp {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g₁ : C.Refines D) (g₂ : D.Refines E) (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.substitution (g₁.trans g₂) (θ₁ ≫ θ₂) =
      (DiagonalChart.substitution g₂ θ₂).comp (DiagonalChart.substitution g₁ θ₁) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [DiagonalChart.substitution, AlgHom.comp_apply, MvPolynomial.rename_X]
  congr 1
  ext1
  · rfl
  · refine Subtype.ext ?_
    change (X.presheaf.map (homOfLE (g₁.trans g₂).subset).op) i.2.val =
      (X.presheaf.map (homOfLE g₂.subset).op) ((X.presheaf.map (homOfLE g₁.subset).op) i.2.val)
    have hle : (homOfLE (g₁.trans g₂).subset).op =
        (homOfLE g₁.subset).op ≫ (homOfLE g₂.subset).op := Subsingleton.elim _ _
    rw [hle, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

private theorem envelopeMap_comp [Smooth f] {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g₁ : C.Refines D) (g₂ : D.Refines E) (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.envelopeMap N (g₁.trans g₂) (θ₁ ≫ θ₂) =
      (DiagonalChart.envelopeMap N g₂ θ₂).comp (DiagonalChart.envelopeMap N g₁ θ₁) := by
  have h1 : (DiagonalChart.envelopeMap N g₁ θ₁).toRingHom.comp (C.polynomialMap a.len N) =
      (D.polynomialMap b.len N).comp (DiagonalChart.substitution g₁ θ₁).toRingHom :=
    (DiagonalChart.envelopeMap_exists N g₁ θ₁).exists.choose_spec
  have h2 : (DiagonalChart.envelopeMap N g₂ θ₂).toRingHom.comp (D.polynomialMap b.len N) =
      (E.polynomialMap c.len N).comp (DiagonalChart.substitution g₂ θ₂).toRingHom :=
    (DiagonalChart.envelopeMap_exists N g₂ θ₂).exists.choose_spec
  have h12 := DiagonalChart.envelopeMap_exists N (g₁.trans g₂) (θ₁ ≫ θ₂)
  refine h12.unique h12.exists.choose_spec ?_
  change ((DiagonalChart.envelopeMap N g₂ θ₂).toRingHom.comp
      (DiagonalChart.envelopeMap N g₁ θ₁).toRingHom).comp (C.polynomialMap a.len N) = _
  rw [RingHom.comp_assoc, h1, ← RingHom.comp_assoc, h2, RingHom.comp_assoc,
    substitution_comp f g₁ g₂ θ₁ θ₂]
  rfl

end EnvelopeMapFunctorial

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The identity substitution fixes completed sections. -/
theorem diagramMap_id [Smooth f] (i : pairs) : diagramMap f N (𝟙 i) = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun n => ?_))
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom (𝟙 i.1)) (𝟙 i.2)).toRingHom _
    (x.val n) = x.val n
  rw [← hr]
  refine Ideal.quotientMap_mk.trans (congrArg (Ideal.Quotient.mk _) ?_)
  change (DiagonalChart.envelopeMap N (leOfHom (𝟙 i.1)) (𝟙 i.2)) r = r
  rw [envelopeMap_id f N i.1 i.2]
  rfl
/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Successive substitutions compose on completed sections. -/
theorem diagramMap_comp [Smooth f] {i j k : pairs} (g : i ⟶ j) (h : j ⟶ k) :
    diagramMap f N (g ≫ h) = diagramMap f N g ≫ diagramMap f N h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun n => ?_))
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap _
      (DiagonalChart.envelopeMap N (leOfHom (g.1 ≫ h.1)) (g.2 ≫ h.2)).toRingHom _ (x.val n) =
    Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom h.1) h.2).toRingHom _
      (Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom g.1) g.2).toRingHom _ (x.val n))
  rw [← hr]
  calc
    Ideal.quotientMap _
        (DiagonalChart.envelopeMap N (leOfHom (g.1 ≫ h.1)) (g.2 ≫ h.2)).toRingHom _
        (Ideal.Quotient.mk _ r)
      = Ideal.Quotient.mk _
          ((DiagonalChart.envelopeMap N (leOfHom (g.1 ≫ h.1)) (g.2 ≫ h.2)) r) :=
        Ideal.quotientMap_mk
    _ = Ideal.Quotient.mk _
          ((DiagonalChart.envelopeMap N (leOfHom h.1) h.2)
            ((DiagonalChart.envelopeMap N (leOfHom g.1) g.2) r)) := by
        congr 1
        exact congrArg (fun φ => φ r)
          (envelopeMap_comp f N (leOfHom g.1) (leOfHom h.1) g.2 h.2)
    _ = Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom h.1) h.2).toRingHom _
          (Ideal.Quotient.mk _ ((DiagonalChart.envelopeMap N (leOfHom g.1) g.2) r)) :=
        Ideal.quotientMap_mk.symm
    _ = Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom h.1) h.2).toRingHom _
          (Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom g.1) g.2).toRingHom _
            (Ideal.Quotient.mk _ r)) :=
        congrArg _ Ideal.quotientMap_mk.symm

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The diagram of completed cosimplicial modules,
including restriction of charts and enlargement of generating sets. -/
@[expose] def completedDiagram [Smooth f] : pairs ⥤ ModuleCat.{u} A where
  obj i := ModuleCat.of A (i.1.completedEnvelope i.2.len N)
  map := diagramMap f N
  map_id := diagramMap_id f N
  map_comp := diagramMap_comp f N

section SiteSections

local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ

section Helpers0

private theorem sheaf_isGrothendieckAbelian
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (D : Type (u + 1)) [Category.{u} D] [Abelian D] [IsGrothendieckAbelian.{u} D]
    [HasSheafify J D] :
    IsGrothendieckAbelian.{u} (Sheaf J D) := by
  let K := (equivSmallModel C).inverse.inducedTopology J
  have : ((equivSmallModel C).functor.sheafPushforwardContinuous D J K).IsEquivalence := by
    change (((equivSmallModel C).sheafCongr J K D).inverse).IsEquivalence
    infer_instance
  have : HasSheafify K D :=
    Functor.IsDenseSubsite.hasSheafify_of_isEquivalence J K (equivSmallModel C).functor
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall J D

private def whiskeringLeftAdj {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    (Functor.whiskeringLeft D C E).obj R ⊣ (Functor.whiskeringLeft C D E).obj L :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F => Functor.whiskerRight adj.unit F
          naturality := fun {F₁ F₂} α => by
            ext c
            exact (α.naturality (adj.unit.app c)).symm }
      counit :=
        { app := fun G => Functor.whiskerRight adj.counit G
          naturality := fun {G₁ G₂} β => by
            ext d
            exact (β.naturality (adj.counit.app d)).symm }
      left_triangle := by
        ext F d
        dsimp
        rw [Category.id_comp, ← F.map_comp, adj.right_triangle_components, F.map_id]
      right_triangle := by
        ext G c
        dsimp
        rw [Category.id_comp, ← G.map_comp, adj.left_triangle_components, G.map_id] }

private def mkInjectiveResolution {E : Type*} [Category* E] [Abelian E] {Z : E}
    (K : CochainComplex E ℕ) (hInj : ∀ n, Injective (K.X n))
    (ι₀ : Z ⟶ K.X 0) (hι₀ : ι₀ ≫ K.d 0 1 = 0)
    (hKer : IsLimit (KernelFork.ofι ι₀ hι₀))
    (hEx : ∀ n : ℕ, K.ExactAt (n + 1)) :
    InjectiveResolution Z where
  cocomplex := K
  injective := hInj
  ι := HomologicalComplex.mkHomFromSingle ι₀ (fun k hk => by
    obtain rfl : k = 1 := hk.symm.trans (zero_add 1)
    exact hι₀)
  quasiIso := by
    refine ⟨fun n => ?_⟩
    cases n with
    | zero =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      let ι : (CochainComplex.single₀ E).obj Z ⟶ K :=
        HomologicalComplex.mkHomFromSingle ι₀ (fun k hk => by
          obtain rfl : k = 1 := hk.symm.trans (zero_add 1)
          exact hι₀)
      have hcyc : HomologicalComplex.cyclesMap ι 0 =
          (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).hom ≫
            (IsLimit.conePointUniqueUpToIso hKer (K.cyclesIsKernel 0 1 (by simp))).hom := by
        refine Fork.IsLimit.hom_ext (K.cyclesIsKernel 0 1 (by simp)) ?_
        change HomologicalComplex.cyclesMap ι 0 ≫ K.iCycles 0 = _
        rw [HomologicalComplex.cyclesMap_i, Category.assoc]
        have hfac := IsLimit.conePointUniqueUpToIso_hom_comp hKer
          (K.cyclesIsKernel 0 1 (by simp)) WalkingParallelPair.zero
        dsimp [KernelFork.ofι] at hfac
        change _ = _ ≫ _ ≫ K.iCycles 0
        rw [hfac]
        dsimp [ι]
        rw [HomologicalComplex.mkHomFromSingle_f]
        have hself : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).hom =
            ((CochainComplex.single₀ E).obj Z).iCycles 0 ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z).hom :=
          HomologicalComplex.singleObjCyclesSelfIso_hom (ComplexShape.up ℕ) 0 Z
        rw [hself, Category.assoc]
      have hIsoCyc : IsIso (HomologicalComplex.cyclesMap ι 0) := by
        rw [hcyc]
        infer_instance
      have hcomm := HomologicalComplex.homologyπ_naturality ι 0
      have h1 : IsIso (((CochainComplex.single₀ E).obj Z).homologyπ 0) := by
        have h := HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom (ComplexShape.up ℕ) 0 Z
        have : (((CochainComplex.single₀ E).obj Z).homologyπ 0) =
            (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).hom ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 Z).inv := by
          rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [this]
        infer_instance
      have h2 : IsIso (K.homologyπ 0) := (K.isoHomologyπ₀).isIso_hom
      have h3 : IsIso (((CochainComplex.single₀ E).obj Z).homologyπ 0 ≫
          HomologicalComplex.homologyMap ι 0) := by
        rw [hcomm]
        infer_instance
      exact IsIso.of_isIso_comp_left (((CochainComplex.single₀ E).obj Z).homologyπ 0)
        (HomologicalComplex.homologyMap ι 0)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt _ (n + 1) (CochainComplex.exactAt_succ_single_obj _ _)]
      exact hEx n

private def mapHomologicalComplexExtendIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroMorphisms C] [HasZeroObject D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ) :
    ((F.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingUpNat ≅
      (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) := by
  let e := ComplexShape.embeddingUpNat
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j hij => ?_)
  · by_cases hi : ∃ n : ℕ, e.f n = i
    · let n := hi.choose
      have hn : e.f n = i := hi.choose_spec
      exact ((F.mapHomologicalComplex _).obj K).extendXIso e hn ≪≫
        F.mapIso (K.extendXIso e hn).symm
    · exact Limits.IsZero.iso
        (HomologicalComplex.isZero_extend_X _ e i (fun n h => hi ⟨n, h⟩))
        (F.map_isZero (HomologicalComplex.isZero_extend_X K e i (fun n h => hi ⟨n, h⟩)))
  · by_cases hi : ∃ n : ℕ, e.f n = i
    · by_cases hj : ∃ m : ℕ, e.f m = j
      · simp only [dite_eq_left hi, dite_eq_left hj]
        have hni : e.f hi.choose = i := hi.choose_spec
        have hmj : e.f hj.choose = j := hj.choose_spec
        rw [((F.mapHomologicalComplex _).obj K).extend_d_eq e hni hmj]
        dsimp
        rw [K.extend_d_eq e hni hmj, F.map_comp, F.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      · exact (F.map_isZero (HomologicalComplex.isZero_extend_X K e j (fun m h => hj ⟨m, h⟩))).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_extend_X _ e i (fun n h => hi ⟨n, h⟩)).eq_of_src _ _

private theorem preservesExact_of_preservesKernels_of_preservesEpi
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    (hEpi : ∀ {X Y : C} (g : X ⟶ Y) [Epi g], Epi (F.map g))
    (S : ShortComplex C) (hS : S.Exact) : (S.map F).Exact := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  rw [ShortComplex.exact_iff_epi_kernel_lift] at hS ⊢
  have : Epi (F.map (kernel.lift S.g S.f S.zero)) := hEpi _
  have heq : kernel.lift (S.map F).g (S.map F).f (S.map F).zero =
      F.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g F := by
    refine equalizer.hom_ext ?_
    change kernel.lift (F.map S.g) (F.map S.f) (S.map F).zero ≫ kernel.ι (F.map S.g) =
      (F.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g F) ≫ kernel.ι (F.map S.g)
    rw [kernel.lift_ι, Category.assoc, kernelComparison_comp_ι, ← F.map_comp, kernel.lift_ι]
  rw [heq]
  exact epi_comp _ _

private theorem preservesFiniteColimits_of_preservesLimits_of_preservesEpi
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    (hEpi : ∀ {X Y : C} (g : X ⟶ Y) [Epi g], Epi (F.map g)) :
    PreservesFiniteColimits F := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have : ∀ {X Y : C} (g : X ⟶ Y), PreservesColimit (parallelPair g 0) F := by
    intro X Y g
    let S := ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
    have hS : S.Exact := ShortComplex.exact_cokernel g
    have hSF : (S.map F).Exact :=
      preservesExact_of_preservesKernels_of_preservesEpi F hEpi S hS
    have : Epi (S.map F).g := hEpi (cokernel.π g)
    have hcol : IsColimit (CokernelCofork.ofπ (F.map (cokernel.π g)) (S.map F).zero) :=
      hSF.gIsCokernel
    refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel g) ?_
    exact (isColimitMapCoconeCoforkEquiv' F (cokernel.condition g)).symm hSF.gIsCokernel
  exact Functor.preservesFiniteColimits_of_preservesCokernels F

private theorem functor_shortComplex_exact_of_eval
    {J D : Type*} [Category* J] [Category* D] [Abelian D]
    (S : ShortComplex (J ⥤ D))
    (h : ∀ j : J, (S.map ((evaluation J D).obj j)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have happ : ∀ j : J, Epi ((kernel.lift S.g S.f S.zero).app j) := by
    intro j
    have hj := (ShortComplex.exact_iff_epi_kernel_lift _).1 (h j)
    let E := (evaluation J D).obj j
    have heq : kernel.lift (S.map E).g (S.map E).f (S.map E).zero =
        E.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g E := by
      refine equalizer.hom_ext ?_
      change kernel.lift (E.map S.g) (E.map S.f) (S.map E).zero ≫ kernel.ι (E.map S.g) =
        (E.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g E) ≫ kernel.ι (E.map S.g)
      rw [kernel.lift_ι, Category.assoc, kernelComparison_comp_ι, ← E.map_comp, kernel.lift_ι]
    rw [heq] at hj
    have hcomp : Epi ((E.map (kernel.lift S.g S.f S.zero) ≫ kernelComparison S.g E) ≫
        inv (kernelComparison S.g E)) := epi_comp _ _
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcomp
  exact NatTrans.epi_of_epi_app _

private def mapHomologicalComplexNatIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {ι : Type*} {c : ComplexShape ι}
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (e : F ≅ G) (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).obj K ≅ (G.mapHomologicalComplex c).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun i => e.app (K.X i))
    (fun _ _ _ => (e.hom.naturality _).symm)

private def homotopyEquivOfIso {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (e : X ≅ Y) :
    HomotopyEquiv I.cocomplex J.cocomplex where
  hom := InjectiveResolution.desc e.hom J I
  inv := InjectiveResolution.desc e.inv I J
  homotopyHomInvId :=
    (InjectiveResolution.descCompHomotopy e.hom e.inv I J I).symm.trans
      ((Homotopy.ofEq (by rw [e.hom_inv_id])).trans (InjectiveResolution.descIdHomotopy X I))
  homotopyInvHomId :=
    (InjectiveResolution.descCompHomotopy e.inv e.hom J I J).symm.trans
      ((Homotopy.ofEq (by rw [e.inv_hom_id])).trans (InjectiveResolution.descIdHomotopy Y J))

end Helpers0

section Module1

private def topObj [Smooth f] : pairs × Prec ⥤ (PrismaticOpen N f)ᵒᵖ where
  obj pq := op ⟨pq, ⊤⟩
  map g := Quiver.Hom.op (⟨g, le_top⟩ : (⟨_, ⊤⟩ : PrismaticOpen N f) ⟶ ⟨_, ⊤⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private def projIndex [Smooth f] : (PrismaticOpen N f)ᵒᵖ ⥤ pairs × Prec where
  obj Y := Y.unop.index
  map g := g.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private def topObjAdj [Smooth f] : topObj f N ⊣ projIndex f N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun pq Y =>
        { toFun := fun g => g.unop.indices
          invFun := fun h => Quiver.Hom.op (⟨h, le_top⟩ : Y.unop ⟶ ⟨pq, ⊤⟩)
          left_inv := fun _ => Quiver.Hom.unop_inj ((Hom.eq_iff _ _).2 rfl)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

private def evalTop [Smooth f] :
    Sheaf (topology f N) (ModuleCat.{u} A) ⥤ (pairs × Prec ⥤ ModuleCat.{u} A) :=
  sheafToPresheaf (topology f N) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (topObj f N)

private instance evalTop_preservesZeroMorphisms [Smooth f] :
    (evalTop f N).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext i : 2
    rfl

private theorem evalTop_preservesInjectives [Smooth f] :
    (evalTop f N).PreservesInjectiveObjects := by
  let adj1 := whiskeringLeftAdj (E := ModuleCat.{u} A) (topObjAdj f N)
  let adj2 := sheafificationAdjunction (topology f N) (ModuleCat.{u} A)
  let adj := adj1.comp adj2
  have : ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (projIndex f N) ⋙
      presheafToSheaf (topology f N) (ModuleCat.{u} A)).PreservesMonomorphisms := inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

private def evalTopOfOpensIsoLim :
    (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤) ≅
      lim (J := X.Opensᵒᵖ) (C := ModuleCat.{u} A) :=
  NatIso.ofComponents
    (fun G =>
      { hom := limit.lift G
          { pt := G.obj (op ⊤)
            π :=
              { app := fun U => G.map (homOfLE (le_top : U.unop ≤ ⊤)).op
                naturality := fun {U V} g => by
                  dsimp
                  rw [Category.id_comp, ← G.map_comp]
                  congr 1 } }
        inv := limit.π G (op ⊤)
        hom_inv_id := by
          rw [limit.lift_π]
          dsimp
          exact G.map_id (op ⊤)
        inv_hom_id := by
          refine limit.hom_ext fun U => ?_
          rw [Category.assoc, limit.lift_π]
          dsimp
          exact limit.w G (homOfLE (le_top : U.unop ≤ ⊤)).op })
    (fun {G₁ G₂} α => by
      refine limit.hom_ext fun U => ?_
      dsimp
      rw [Category.assoc, limit.lift_π, Category.assoc, limMap_π]
      dsimp
      rw [limit.lift_π_assoc]
      exact (α.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op).symm)

private def evalTopLimIso [Smooth f] :
    sectionsOnOpens f N ⋙ (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤) ≅
      evalTop f N ⋙ lim (J := pairs × Prec) (C := ModuleCat.{u} A) := by
  haveI : (topObj f N).Initial := Functor.initial_of_adjunction (topObjAdj f N)
  let e1 : (toOpens f N).op.ran (H := ModuleCat.{u} A) ⋙
      (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤) ≅
      (toOpens f N).op.ran (H := ModuleCat.{u} A) ⋙ lim :=
    Functor.isoWhiskerLeft _ (evalTopOfOpensIsoLim (A := A) (X := X))
  let e2 : (toOpens f N).op.ran (H := ModuleCat.{u} A) ⋙ lim ≅
      lim (J := (PrismaticOpen N f)ᵒᵖ) (C := ModuleCat.{u} A) :=
    Functor.ranCompLimIso (toOpens f N).op
  let e3 : lim (J := (PrismaticOpen N f)ᵒᵖ) (C := ModuleCat.{u} A) ≅
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (topObj f N) ⋙
        lim (J := pairs × Prec) (C := ModuleCat.{u} A) :=
    NatIso.ofComponents
      (fun G => (Functor.Initial.limitIso (topObj f N) G).symm)
      (fun {G₁ G₂} α => by
        refine limit.hom_ext fun i => ?_
        simp [Functor.Initial.limitIso])
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf (topology f N) (ModuleCat.{u} A))
      (e1 ≪≫ e2 ≪≫ e3) ≪≫ (Functor.associator _ _ _).symm

end Module1

section Module2

private def fiberIncl [Smooth f] (i : PrecisionIndex f) :
    (i.scheme N).Opens ⥤ PrismaticOpen N f where
  obj W := ⟨i, W⟩
  map {V W} h := PrismaticOpen.inclusion ⟨i, W⟩ V (leOfHom h)
  map_id _ := (Hom.eq_iff _ _).2 rfl
  map_comp _ _ := (Hom.eq_iff _ _).2 (Category.comp_id _).symm

private theorem isSheaf_fiberIncl [Smooth f] (i : PrecisionIndex f)
    (F : Sheaf (topology f N) (ModuleCat.{u} A)) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (i.scheme N))
      ((fiberIncl f N i).op ⋙ F.obj) := by
  let P : (PrismaticOpen N f)ᵒᵖ ⥤ Type u := F.obj ⋙ forget (ModuleCat.{u} A)
  have hP : Presieve.IsSheaf (topology f N) P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ F.obj (forget (ModuleCat.{u} A)) F.property)
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{u} A))
    ((isSheaf_iff_isSheaf_of_type _ _).2 ?_)
  intro W R hR x hx
  let R' : Sieve ((fiberIncl f N i).obj W) := Sieve.functorPushforward (fiberIncl f N i) R
  have hR' : R' ∈ topology f N ((fiberIncl f N i).obj W) := by
    rw [mem_topology]
    intro p hp
    obtain ⟨V, hV, hRV, hpV⟩ := hR p hp
    exact ⟨V, leOfHom hV, hpV, ⟨V, hV, 𝟙 _, hRV, (Category.id_comp _).symm⟩⟩
  have hfactor_eq : ∀ {Z : PrismaticOpen N f} (g : Z ⟶ (fiberIncl f N i).obj W)
      {V₁ V₂ : (i.scheme N).Opens} (h₁ : V₁ ⟶ W) (h₂ : V₂ ⟶ W)
      (hR₁ : R h₁) (hR₂ : R h₂) (k₁ : Z ⟶ (fiberIncl f N i).obj V₁)
      (k₂ : Z ⟶ (fiberIncl f N i).obj V₂),
      k₁ ≫ (fiberIncl f N i).map h₁ = g → k₂ ≫ (fiberIncl f N i).map h₂ = g →
      P.map k₁.op (x h₁ hR₁) = P.map k₂.op (x h₂ hR₂) := by
    intro Z g V₁ V₂ h₁ h₂ hR₁ hR₂ k₁ k₂ hk₁ hk₂
    have hind₁ : (k₁.indices : i ⟶ Z.index) = g.indices :=
      (Category.id_comp (f := (k₁.indices : i ⟶ Z.index))).symm.trans (congrArg Hom.indices hk₁)
    have hind₂ : (k₂.indices : i ⟶ Z.index) = g.indices :=
      (Category.id_comp (f := (k₂.indices : i ⟶ Z.index))).symm.trans (congrArg Hom.indices hk₂)
    have hcar : Z.W ≤ PrecisionIndex.schemeMap N g.indices ⁻¹ᵁ (V₁ ⊓ V₂) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · have h1 := k₁.carries hx
        rwa [hind₁] at h1
      · have h2 := k₂.carries hx
        rwa [hind₂] at h2
    let m : Z ⟶ (fiberIncl f N i).obj (V₁ ⊓ V₂) := ⟨g.indices, hcar⟩
    have hm₁ : k₁ = m ≫ (fiberIncl f N i).map (homOfLE inf_le_left) :=
      (Hom.eq_iff _ _).2 (hind₁.trans (Category.id_comp (f := (g.indices : i ⟶ Z.index))).symm)
    have hm₂ : k₂ = m ≫ (fiberIncl f N i).map (homOfLE inf_le_right) :=
      (Hom.eq_iff _ _).2 (hind₂.trans (Category.id_comp (f := (g.indices : i ⟶ Z.index))).symm)
    rw [hm₁, hm₂, op_comp, op_comp, P.map_comp, P.map_comp]
    change P.map m.op (P.map ((fiberIncl f N i).map (homOfLE inf_le_left)).op (x h₁ hR₁)) =
      P.map m.op (P.map ((fiberIncl f N i).map (homOfLE inf_le_right)).op (x h₂ hR₂))
    congr 1
    exact hx (homOfLE inf_le_left) (homOfLE inf_le_right) hR₁ hR₂ (Subsingleton.elim _ _)
  let x' : Presieve.FamilyOfElements P R'.arrows := fun Z g hg =>
    P.map hg.choose_spec.choose_spec.choose.op
      (x hg.choose_spec.choose hg.choose_spec.choose_spec.choose_spec.1)
  have hx'_eq : ∀ {Z : PrismaticOpen N f} (g : Z ⟶ (fiberIncl f N i).obj W) (hg : R' g)
      {V : (i.scheme N).Opens} (h : V ⟶ W) (hRh : R h) (k : Z ⟶ (fiberIncl f N i).obj V),
      k ≫ (fiberIncl f N i).map h = g → x' g hg = P.map k.op (x h hRh) := by
    intro Z g hg V h hRh k hk
    exact hfactor_eq g _ h _ hRh _ k hg.choose_spec.choose_spec.choose_spec.2.symm hk
  have hx' : x'.Compatible := by
    intro Z₁ Z₂ Z₃ g₁ g₂ f₁ f₂ hg₁ hg₂ hcomm
    have ⟨V₁, h₁, k₁, hR₁, hk₁⟩ := hg₁
    have ⟨V₂, h₂, k₂, hR₂, hk₂⟩ := hg₂
    rw [hx'_eq f₁ hg₁ h₁ hR₁ k₁ hk₁.symm, hx'_eq f₂ hg₂ h₂ hR₂ k₂ hk₂.symm]
    change (P.map k₁.op ≫ P.map g₁.op) (x h₁ hR₁) = (P.map k₂.op ≫ P.map g₂.op) (x h₂ hR₂)
    rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
    exact hfactor_eq (g₁ ≫ f₁) h₁ h₂ hR₁ hR₂ (g₁ ≫ k₁) (g₂ ≫ k₂)
      (by rw [Category.assoc, ← hk₁]) (by rw [Category.assoc, ← hk₂, hcomm])
  obtain ⟨s, hs, huniq⟩ := hP R' hR' x' hx'
  refine ⟨s, ?_, ?_⟩
  · intro V h hRh
    have hg : R' ((fiberIncl f N i).map h) := ⟨V, h, 𝟙 _, hRh, (Category.id_comp _).symm⟩
    have h1 := hs ((fiberIncl f N i).map h) hg
    rw [hx'_eq _ hg h hRh (𝟙 ((fiberIncl f N i).obj V)) (Category.id_comp _), op_id, P.map_id] at h1
    exact h1
  · intro t ht
    refine huniq t fun Z g hg => ?_
    have ⟨V, h, k, hRh, hk⟩ := hg
    rw [hx'_eq g hg h hRh k hk.symm, ← ht h hRh]
    change P.map g.op t = (P.map ((fiberIncl f N i).map h).op ≫ P.map k.op) t
    rw [← P.map_comp, ← op_comp, ← hk]

private def resFiber [Smooth f] (i : PrecisionIndex f) :
    Sheaf (topology f N) (ModuleCat.{u} A) ⥤
      Sheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A) where
  obj F := ⟨(fiberIncl f N i).op ⋙ F.obj, isSheaf_fiberIncl f N i F⟩
  map φ := ⟨Functor.whiskerLeft (fiberIncl f N i).op φ.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private instance resFiber_preservesZeroMorphisms [Smooth f] (i : PrecisionIndex f) :
    (resFiber f N i).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext W : 3
    rfl

private theorem resFiber_preservesLimits [Smooth f] (i : PrecisionIndex f) :
    PreservesLimitsOfSize.{0, 0} (resFiber f N i) := by
  refine ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  have hc' : IsLimit ((sheafToPresheaf (topology f N) (ModuleCat.{u} A)).mapCone c) :=
    isLimitOfPreserves (sheafToPresheaf (topology f N) (ModuleCat.{u} A)) hc
  have hc'' : IsLimit (((sheafToPresheaf (Opens.grothendieckTopology (i.scheme N))
      (ModuleCat.{u} A)).mapCone ((resFiber f N i).mapCone c))) :=
    isLimitOfPreserves ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (fiberIncl f N i).op) hc'
  exact ⟨isLimitOfReflects
    (sheafToPresheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A)) hc''⟩

private theorem resFiber_preservesEpi [Smooth f] (i : PrecisionIndex f)
    {F₁ F₂ : Sheaf (topology f N) (ModuleCat.{u} A)} (φ : F₁ ⟶ F₂) [Epi φ] :
    Epi ((resFiber f N i).map φ) := by
  have : IsGrothendieckAbelian.{u} (Sheaf (topology f N) (ModuleCat.{u} A)) :=
    sheaf_isGrothendieckAbelian (topology f N) (ModuleCat.{u} A)
  have : IsGrothendieckAbelian.{u}
      (Sheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A)) :=
    sheaf_isGrothendieckAbelian _ (ModuleCat.{u} A)
  have hloc : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} A) φ).2 inferInstance
  refine (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} A) ((resFiber f N i).map φ)).1 ?_
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff] at hloc ⊢
  refine ⟨fun {W} s p hp => ?_⟩
  let s' : F₂.obj.obj (op ⟨i, W⟩) := s
  have hcov : Presheaf.imageSieve φ.hom s' ∈ topology f N ⟨i, W⟩ := hloc.imageSieve_mem s'
  rw [mem_topology] at hcov
  obtain ⟨V, hV, hpV, t, ht⟩ := hcov p hp
  exact ⟨V, homOfLE hV, ⟨t, ht⟩, hpV⟩

private theorem resFiber_preservesExact [Smooth f] (i : PrecisionIndex f)
    (S : ShortComplex (Sheaf (topology f N) (ModuleCat.{u} A))) (hS : S.Exact) :
    (S.map (resFiber f N i)).Exact := by
  have : PreservesLimitsOfSize.{0, 0} (resFiber f N i) := resFiber_preservesLimits f N i
  have : PreservesFiniteLimits (resFiber f N i) :=
    PreservesLimitsOfSize.preservesFiniteLimits (resFiber f N i)
  exact preservesExact_of_preservesKernels_of_preservesEpi (resFiber f N i)
    (fun g _ => resFiber_preservesEpi f N i g) S hS

private abbrev Fib [Smooth f] (i : PrecisionIndex f) (Y : PrismaticOpen N f) (α : i ⟶ Y.index) :
    Type u :=
  { W : (i.scheme N).Opens // Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W }ᵒᵖ

private instance instIsFilteredFib [Smooth f] (i : PrecisionIndex f)
    (Y : PrismaticOpen N f) (α : i ⟶ Y.index) :
    IsFiltered (Fib f N i Y α) :=
  { cocone_objs := fun W₁ W₂ =>
      ⟨op ⟨W₁.unop.val ⊓ W₂.unop.val, le_inf W₁.unop.property W₂.unop.property⟩,
        (homOfLE (show W₁.unop.val ⊓ W₂.unop.val ≤ W₁.unop.val from inf_le_left)).op,
        (homOfLE (show W₁.unop.val ⊓ W₂.unop.val ≤ W₂.unop.val from inf_le_right)).op, trivial⟩
    cocone_maps := fun _ _ _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
    nonempty := ⟨op ⟨⊤, le_top⟩⟩ }

private def fibProj [Smooth f] (i : PrecisionIndex f) (Y : PrismaticOpen N f) (α : i ⟶ Y.index) :
    Fib f N i Y α ⥤ (i.scheme N).Opensᵒᵖ where
  obj W := op W.unop.val
  map h := (homOfLE (leOfHom h.unop)).op
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev fiberLanTerm [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f) (α : i ⟶ Y.index) :
    ModuleCat.{u} A :=
  colimit (fibProj f N i Y α ⋙ P)

private abbrev fiberLanObj [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f) :
    ModuleCat.{u} A :=
  ∐ fun α : i ⟶ Y.index => fiberLanTerm f N i P Y α

private def fiberLanIota [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f)
    (α : i ⟶ Y.index) (W : (i.scheme N).Opens)
    (hW : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W) :
    P.obj (op W) ⟶ fiberLanObj f N i P Y :=
  colimit.ι (fibProj f N i Y α ⋙ P) (op ⟨W, hW⟩) ≫
    Sigma.ι (fun β : i ⟶ Y.index => fiberLanTerm f N i P Y β) α

private theorem fiberLan_hom_ext [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f) {M : ModuleCat.{u} A}
    {u v : fiberLanObj f N i P Y ⟶ M}
    (h : ∀ (α : i ⟶ Y.index) (W : (i.scheme N).Opens)
      (hW : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W),
      fiberLanIota f N i P Y α W hW ≫ u = fiberLanIota f N i P Y α W hW ≫ v) :
    u = v := by
  refine Sigma.hom_ext _ _ fun α => ?_
  refine colimit.hom_ext fun W => ?_
  have h' := h α W.unop.val W.unop.property
  dsimp only [fiberLanIota] at h'
  exact (Category.assoc _ _ _).symm.trans (h'.trans (Category.assoc _ _ _))

private def fiberLanDesc [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f) {M : ModuleCat.{u} A}
    (t : ∀ (α : i ⟶ Y.index) (W : (i.scheme N).Opens),
      Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W → (P.obj (op W) ⟶ M))
    (ht : ∀ (α : i ⟶ Y.index) {W₁ W₂ : (i.scheme N).Opens} (hle : W₂ ≤ W₁)
      (hW₁ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₁)
      (hW₂ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₂),
      P.map (homOfLE hle).op ≫ t α W₂ hW₂ = t α W₁ hW₁) :
    fiberLanObj f N i P Y ⟶ M :=
  Limits.Sigma.desc fun α =>
    colimit.desc (fibProj f N i Y α ⋙ P)
      { pt := M
        ι :=
          { app := fun W => t α W.unop.val W.unop.property
            naturality := fun {W₁ W₂} h => by
              change P.map (homOfLE (leOfHom h.unop)).op ≫ t α W₂.unop.val W₂.unop.property =
                t α W₁.unop.val W₁.unop.property ≫ 𝟙 M
              rw [Category.comp_id]
              exact ht α (leOfHom h.unop) W₁.unop.property W₂.unop.property } }

private theorem fiberLanIota_desc [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f) {M : ModuleCat.{u} A}
    (t : ∀ (α : i ⟶ Y.index) (W : (i.scheme N).Opens),
      Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W → (P.obj (op W) ⟶ M))
    (ht : ∀ (α : i ⟶ Y.index) {W₁ W₂ : (i.scheme N).Opens} (hle : W₂ ≤ W₁)
      (hW₁ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₁)
      (hW₂ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₂),
      P.map (homOfLE hle).op ≫ t α W₂ hW₂ = t α W₁ hW₁)
    (α : i ⟶ Y.index) (W : (i.scheme N).Opens)
    (hW : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W) :
    fiberLanIota f N i P Y α W hW ≫ fiberLanDesc f N i P Y t ht = t α W hW := by
  dsimp only [fiberLanIota, fiberLanDesc]
  change (colimit.ι (fibProj f N i Y α ⋙ P) (op ⟨W, hW⟩) ≫
      Sigma.ι (fun β : i ⟶ Y.index => fiberLanTerm f N i P Y β) α) ≫
      Limits.Sigma.desc _ = t α W hW
  rw [Category.assoc, Limits.Sigma.ι_comp_desc, colimit.ι_desc]

private theorem fiberLanIota_w [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f)
    (α : i ⟶ Y.index) {W₁ W₂ : (i.scheme N).Opens} (hle : W₂ ≤ W₁)
    (hW₁ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₁)
    (hW₂ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₂) :
    P.map (homOfLE hle).op ≫ fiberLanIota f N i P Y α W₂ hW₂ =
      fiberLanIota f N i P Y α W₁ hW₁ := by
  dsimp only [fiberLanIota]
  change (fibProj f N i Y α ⋙ P).map
      (show (op ⟨W₁, hW₁⟩ : Fib f N i Y α) ⟶ op ⟨W₂, hW₂⟩ from (homOfLE hle).op) ≫
      colimit.ι (fibProj f N i Y α ⋙ P) (op ⟨W₂, hW₂⟩) ≫ _ = _
  rw [← Category.assoc, colimit.w]
  rfl

private theorem fiberLanIota_cast [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : PrismaticOpen N f)
    (W : (i.scheme N).Opens) {β₁ β₂ : i ⟶ Y.index} (hβ : β₁ = β₂)
    (hW₁ : Y.W ≤ PrecisionIndex.schemeMap N β₁ ⁻¹ᵁ W)
    (hW₂ : Y.W ≤ PrecisionIndex.schemeMap N β₂ ⁻¹ᵁ W) :
    fiberLanIota f N i P Y β₁ W hW₁ = fiberLanIota f N i P Y β₂ W hW₂ := by
  subst hβ
  rfl

private theorem fibCarries_comp [Smooth f] (i : PrecisionIndex f) {Y Z : PrismaticOpen N f}
    (g : Y ⟶ Z) (α : i ⟶ Z.index) (W : (i.scheme N).Opens)
    (hW : Z.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W) :
    Y.W ≤ PrecisionIndex.schemeMap N (α ≫ g.indices) ⁻¹ᵁ W := by
  rw [PrecisionIndex.schemeMap_comp]
  exact g.carries.trans ((TopologicalSpace.Opens.map _).monotone hW)

private def fiberLanMap [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) {Z Y : (PrismaticOpen N f)ᵒᵖ} (g : Z ⟶ Y) :
    fiberLanObj f N i P Z.unop ⟶ fiberLanObj f N i P Y.unop :=
  fiberLanDesc f N i P Z.unop
    (fun α W hW => fiberLanIota f N i P Y.unop (α ≫ g.unop.indices) W
      (fibCarries_comp f N i g.unop α W hW))
    (fun α {_ _} hle _ _ => fiberLanIota_w f N i P Y.unop (α ≫ g.unop.indices) hle _ _)

private theorem fiberLanMap_ι [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) {Z Y : (PrismaticOpen N f)ᵒᵖ} (g : Z ⟶ Y)
    (α : i ⟶ Z.unop.index) (W : (i.scheme N).Opens)
    (hW : Z.unop.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W) :
    fiberLanIota f N i P Z.unop α W hW ≫ fiberLanMap f N i P g =
    fiberLanIota f N i P Y.unop (α ≫ g.unop.indices) W
      (fibCarries_comp f N i g.unop α W hW) :=
  fiberLanIota_desc f N i P Z.unop _ _ α W hW

private theorem fiberLanMap_id [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) (Y : (PrismaticOpen N f)ᵒᵖ) :
    fiberLanMap f N i P (𝟙 Y) = 𝟙 _ := by
  refine fiberLan_hom_ext f N i P Y.unop fun α W hW => ?_
  rw [fiberLanMap_ι, Category.comp_id]
  exact fiberLanIota_cast f N i P Y.unop W (Category.comp_id α) _ hW

private theorem fiberLanMap_comp [Smooth f] (i : PrecisionIndex f)
    (P : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) {T Z Y : (PrismaticOpen N f)ᵒᵖ}
    (g : T ⟶ Z) (h : Z ⟶ Y) :
    fiberLanMap f N i P (g ≫ h) = fiberLanMap f N i P g ≫ fiberLanMap f N i P h := by
  refine fiberLan_hom_ext f N i P T.unop fun α W hW => ?_
  rw [fiberLanMap_ι, ← Category.assoc, fiberLanMap_ι, fiberLanMap_ι]
  exact fiberLanIota_cast f N i P Y.unop W (Category.assoc α g.unop.indices h.unop.indices).symm _ _

private def fiberLanNat [Smooth f] (i : PrecisionIndex f)
    {P Q : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A} (φ : P ⟶ Q) (Y : (PrismaticOpen N f)ᵒᵖ) :
    fiberLanObj f N i P Y.unop ⟶ fiberLanObj f N i Q Y.unop :=
  Limits.Sigma.map fun α => colimMap (Functor.whiskerLeft (fibProj f N i Y.unop α) φ)

private theorem fiberLanNat_ι [Smooth f] (i : PrecisionIndex f)
    {P Q : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A} (φ : P ⟶ Q) (Y : (PrismaticOpen N f)ᵒᵖ)
    (α : i ⟶ Y.unop.index) (W : (i.scheme N).Opens)
    (hW : Y.unop.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W) :
    fiberLanIota f N i P Y.unop α W hW ≫ fiberLanNat f N i φ Y =
    φ.app (op W) ≫ fiberLanIota f N i Q Y.unop α W hW := by
  dsimp only [fiberLanIota, fiberLanNat]
  change (colimit.ι (fibProj f N i Y.unop α ⋙ P) (op ⟨W, hW⟩) ≫
      Sigma.ι (fun β : i ⟶ Y.unop.index => fiberLanTerm f N i P Y.unop β) α) ≫
      Limits.Sigma.map _ = _
  rw [Category.assoc, Limits.Sigma.ι_map, ← Category.assoc, ι_colimMap]
  rfl

private theorem fiberLanNat_naturality [Smooth f] (i : PrecisionIndex f)
    {P Q : (i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A} (φ : P ⟶ Q) {Z Y : (PrismaticOpen N f)ᵒᵖ}
    (g : Z ⟶ Y) :
    fiberLanMap f N i P g ≫ fiberLanNat f N i φ Y =
      fiberLanNat f N i φ Z ≫ fiberLanMap f N i Q g := by
  refine fiberLan_hom_ext f N i P Z.unop fun α W hW => ?_
  rw [← Category.assoc, fiberLanMap_ι, fiberLanNat_ι,
    ← Category.assoc, fiberLanNat_ι, Category.assoc, fiberLanMap_ι]

private def fiberLan [Smooth f] (i : PrecisionIndex f) :
    ((i.scheme N).Opensᵒᵖ ⥤ ModuleCat.{u} A) ⥤ ((PrismaticOpen N f)ᵒᵖ ⥤ ModuleCat.{u} A) where
  obj P :=
    { obj := fun Y => fiberLanObj f N i P Y.unop
      map := fun g => fiberLanMap f N i P g
      map_id := fun Y => fiberLanMap_id f N i P Y
      map_comp := fun g h => fiberLanMap_comp f N i P g h }
  map φ :=
    { app := fun Y => fiberLanNat f N i φ Y
      naturality := fun {_ _} g => fiberLanNat_naturality f N i φ g }
  map_id P := by
    ext Y : 2
    refine fiberLan_hom_ext f N i P Y.unop fun α W hW => ?_
    change fiberLanIota f N i P Y.unop α W hW ≫ fiberLanNat f N i (𝟙 P) Y =
      fiberLanIota f N i P Y.unop α W hW ≫ 𝟙 _
    rw [fiberLanNat_ι, Category.comp_id]
    exact Category.id_comp _
  map_comp φ ψ := by
    ext Y : 2
    refine fiberLan_hom_ext f N i _ Y.unop fun α W hW => ?_
    change fiberLanIota f N i _ Y.unop α W hW ≫ fiberLanNat f N i (φ ≫ ψ) Y =
      fiberLanIota f N i _ Y.unop α W hW ≫ fiberLanNat f N i φ Y ≫ fiberLanNat f N i ψ Y
    rw [fiberLanNat_ι, ← Category.assoc, fiberLanNat_ι, Category.assoc, fiberLanNat_ι,
      ← Category.assoc]
    rfl

private def fiberHom [Smooth f] (i : PrecisionIndex f) {Y : PrismaticOpen N f}
    (α : i ⟶ Y.index) (W : (i.scheme N).Opens)
    (hW : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W) :
    Y ⟶ (fiberIncl f N i).obj W :=
  ⟨α, hW⟩

private theorem fiberHom_comp_incl [Smooth f] (i : PrecisionIndex f) {Y : PrismaticOpen N f}
    (α : i ⟶ Y.index) {W₁ W₂ : (i.scheme N).Opens} (hle : W₂ ≤ W₁)
    (hW₁ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₁)
    (hW₂ : Y.W ≤ PrecisionIndex.schemeMap N α ⁻¹ᵁ W₂) :
    fiberHom f N i α W₂ hW₂ ≫ (fiberIncl f N i).map (homOfLE hle) =
      fiberHom f N i α W₁ hW₁ :=
  (Hom.eq_iff _ _).2 (Category.id_comp α)

private def fiberLanAdj [Smooth f] (i : PrecisionIndex f) :
    fiberLan f N i ⊣ (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (fiberIncl f N i).op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q =>
        { toFun := fun ψ =>
            { app := fun W =>
                fiberLanIota f N i P ⟨i, W.unop⟩ (𝟙 i) W.unop (carries_id ⟨i, W.unop⟩) ≫
                  (ψ.app (op ((fiberIncl f N i).obj W.unop)) :
                    fiberLanObj f N i P ⟨i, W.unop⟩ ⟶ Q.obj (op ((fiberIncl f N i).obj W.unop)))
              naturality := fun {W₁ W₂} h => by
                let ψapp : ∀ (U : (i.scheme N).Opensᵒᵖ),
                    fiberLanObj f N i P ⟨i, U.unop⟩ ⟶ Q.obj (op ((fiberIncl f N i).obj U.unop)) :=
                  fun U => ψ.app (op ((fiberIncl f N i).obj U.unop))
                let inc : (⟨i, W₂.unop⟩ : PrismaticOpen N f) ⟶ ⟨i, W₁.unop⟩ :=
                  PrismaticOpen.inclusion ⟨i, W₁.unop⟩ W₂.unop (leOfHom h.unop)
                have hnat : fiberLanMap f N i P inc.op ≫ ψapp W₂ =
                    ψapp W₁ ≫ Q.map ((fiberIncl f N i).map h.unop).op :=
                  NatTrans.naturality ψ ((fiberIncl f N i).map h.unop).op
                change P.map h ≫ fiberLanIota f N i P ⟨i, W₂.unop⟩ (𝟙 i) W₂.unop (carries_id ⟨i, W₂.unop⟩) ≫ ψapp W₂ =
                  (fiberLanIota f N i P ⟨i, W₁.unop⟩ (𝟙 i) W₁.unop (carries_id ⟨i, W₁.unop⟩) ≫ ψapp W₁) ≫
                    Q.map ((fiberIncl f N i).map h.unop).op
                rw [Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc]
                congr 1
                rw [fiberLanMap_ι]
                have hw := fiberLanIota_w f N i P ⟨i, W₂.unop⟩ (𝟙 i) (leOfHom h.unop)
                  ((leOfHom h.unop).trans (carries_id ⟨i, W₁.unop⟩)) (carries_id ⟨i, W₂.unop⟩)
                exact hw.trans (fiberLanIota_cast f N i P ⟨i, W₂.unop⟩ W₁.unop (Category.comp_id (𝟙 i)).symm _ _) }
          invFun := fun η =>
            { app := fun Y =>
                fiberLanDesc f N i P Y.unop
                  (fun α W hW => η.app (op W) ≫ Q.map (fiberHom f N i α W hW).op)
                  (fun α {W₁ W₂} hle hW₁ hW₂ => by
                    rw [← Category.assoc]
                    have hnat : P.map (homOfLE hle).op ≫ η.app (op W₂) =
                        η.app (op W₁) ≫ Q.map ((fiberIncl f N i).map (homOfLE hle)).op :=
                      η.naturality (homOfLE hle).op
                    rw [hnat, Category.assoc, ← Q.map_comp, ← op_comp,
                      fiberHom_comp_incl f N i α hle hW₁ hW₂])
              naturality := fun {Z Y} g => by
                refine fiberLan_hom_ext f N i P Z.unop fun α W hW => ?_
                change fiberLanIota f N i P Z.unop α W hW ≫ fiberLanMap f N i P g ≫ fiberLanDesc f N i P Y.unop _ _ =
                  fiberLanIota f N i P Z.unop α W hW ≫ fiberLanDesc f N i P Z.unop _ _ ≫ Q.map g
                rw [← Category.assoc, fiberLanMap_ι, fiberLanIota_desc,
                  ← Category.assoc, fiberLanIota_desc, Category.assoc, ← Q.map_comp,
                  ← Quiver.Hom.op_unop g, ← op_comp]
                congr 3 }
          left_inv := fun ψ => by
            ext Y : 2
            refine fiberLan_hom_ext f N i P Y.unop fun α W hW => ?_
            let ψY : fiberLanObj f N i P Y.unop ⟶ Q.obj Y := ψ.app Y
            let ψW : fiberLanObj f N i P ⟨i, W⟩ ⟶ Q.obj (op ((fiberIncl f N i).obj W)) :=
              ψ.app (op ((fiberIncl f N i).obj W))
            dsimp only [NatTrans.comp_app]
            change fiberLanIota f N i P Y.unop α W hW ≫ fiberLanDesc f N i P Y.unop _ _ =
              fiberLanIota f N i P Y.unop α W hW ≫ ψY
            rw [fiberLanIota_desc]
            let g : Y.unop ⟶ ⟨i, W⟩ := ⟨α, hW⟩
            have hnat : fiberLanMap f N i P g.op ≫ ψY = ψW ≫ Q.map (fiberHom f N i α W hW).op :=
              NatTrans.naturality ψ (fiberHom f N i α W hW).op
            change (fiberLanIota f N i P ⟨i, W⟩ (𝟙 i) W (carries_id ⟨i, W⟩) ≫ ψW) ≫
                Q.map (fiberHom f N i α W hW).op = _
            rw [Category.assoc, ← hnat, ← Category.assoc, fiberLanMap_ι]
            congr 1
            exact fiberLanIota_cast f N i P Y.unop W (Category.id_comp α) _ hW
          right_inv := fun η => by
            ext W : 2
            cases W with | op W =>
            dsimp only [fiberIncl]
            change fiberLanIota f N i P ⟨i, W⟩ (𝟙 i) W (carries_id ⟨i, W⟩) ≫
                fiberLanDesc f N i P ⟨i, W⟩
                  (fun α W_1 hW => η.app (op W_1) ≫ Q.map (fiberHom f N i α W_1 hW).op) _ = η.app (op W)
            rw [fiberLanIota_desc]
            have hid : fiberHom f N i (Y := (fiberIncl f N i).obj W) (𝟙 i) W
                (carries_id ⟨i, W⟩) = 𝟙 _ :=
              (Hom.eq_iff _ _).2 rfl
            change η.app (op W) ≫
                Q.map (fiberHom f N i (Y := (fiberIncl f N i).obj W) (𝟙 i) W
                  (carries_id ⟨i, W⟩)).op = η.app (op W)
            rw [hid, op_id]
            exact (congrArg (η.app (op W) ≫ ·) (Q.map_id (op ((fiberIncl f N i).obj W)))).trans
              (Category.comp_id _) }
      homEquiv_naturality_left_symm := fun {P₁ P₂ Q} φ η => by
        ext Y : 2
        refine fiberLan_hom_ext f N i P₁ Y.unop fun α W hW => ?_
        dsimp only [Equiv.coe_fn_symm_mk, NatTrans.comp_app]
        change fiberLanIota f N i P₁ Y.unop α W hW ≫ fiberLanDesc f N i P₁ Y.unop _ _ =
          fiberLanIota f N i P₁ Y.unop α W hW ≫ fiberLanNat f N i φ Y ≫ fiberLanDesc f N i P₂ Y.unop _ _
        rw [fiberLanIota_desc, ← Category.assoc, fiberLanNat_ι]
        conv_rhs => rw [Category.assoc, fiberLanIota_desc]
        rfl
      homEquiv_naturality_right := fun {P Q₁ Q₂} η ψ => by
        ext W : 2
        let ηW : fiberLanObj f N i P ⟨i, W.unop⟩ ⟶ Q₁.obj (op ((fiberIncl f N i).obj W.unop)) :=
          η.app (op ((fiberIncl f N i).obj W.unop))
        exact (Category.assoc (fiberLanIota f N i P ⟨i, W.unop⟩ (𝟙 i) W.unop (carries_id ⟨i, W.unop⟩))
          ηW (ψ.app (op ((fiberIncl f N i).obj W.unop)))).symm }

private theorem fiberLan_preservesMono [Smooth f] (i : PrecisionIndex f) :
    (fiberLan f N i).PreservesMonomorphisms where
  preserves {P Q} φ hφ := by
    have happ : ∀ Y, Mono (((fiberLan f N i).map φ).app Y) := by
      intro Y
      have hcomp : ∀ α : i ⟶ Y.unop.index,
          Mono (colimMap (Functor.whiskerLeft (fibProj f N i Y.unop α) φ)) := by
        intro α
        have : ∀ W, Mono ((Functor.whiskerLeft (fibProj f N i Y.unop α) φ).app W) :=
          fun W => Functor.map_mono ((evaluation _ _).obj ((fibProj f N i Y.unop α).obj W)) φ
        have : Mono (Functor.whiskerLeft (fibProj f N i Y.unop α) φ) :=
          NatTrans.mono_of_mono_app _
        exact (colim (J := Fib f N i Y.unop α) (C := ModuleCat.{u} A)).map_mono _
      let η : (Discrete.functor fun α : i ⟶ Y.unop.index => fiberLanTerm f N i P Y.unop α) ⟶
          (Discrete.functor fun α : i ⟶ Y.unop.index => fiberLanTerm f N i Q Y.unop α) :=
        Discrete.natTrans fun j => colimMap (Functor.whiskerLeft (fibProj f N i Y.unop j.as) φ)
      have : ∀ j : Discrete (i ⟶ Y.unop.index), Mono (η.app j) := fun j => hcomp j.as
      have : Mono η := NatTrans.mono_of_mono_app η
      exact Limits.colim.map_mono' η
        (colimit.isColimit (Discrete.functor fun α : i ⟶ Y.unop.index =>
          fiberLanTerm f N i P Y.unop α))
        (colimit.isColimit (Discrete.functor fun α : i ⟶ Y.unop.index =>
          fiberLanTerm f N i Q Y.unop α))
        (fiberLanNat f N i φ Y)
        (fun j => by
          cases j with | mk α =>
          exact Limits.Sigma.ι_map _ α)
    exact NatTrans.mono_of_mono_app _

private theorem resFiber_preservesInjectives [Smooth f] (i : PrecisionIndex f) :
    (resFiber f N i).PreservesInjectiveObjects := by
  let L := sheafToPresheaf (Opens.grothendieckTopology (i.scheme N))
      (ModuleCat.{u} A) ⋙
    fiberLan f N i ⋙ presheafToSheaf (topology f N) (ModuleCat.{u} A)
  have : (fiberLan f N i).PreservesMonomorphisms := fiberLan_preservesMono f N i
  have : L.PreservesMonomorphisms := inferInstance
  let adj : L ⊣ resFiber f N i :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun G F =>
          ((sheafificationAdjunction (topology f N) (ModuleCat.{u} A)).homEquiv _ F).trans
            (((fiberLanAdj f N i).homEquiv G.obj F.obj).trans
              { toFun := fun η => ⟨η⟩
                invFun := fun η => η.hom
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl })
        homEquiv_naturality_left_symm := fun {G₁ G₂ F} g h => by
          let h' : G₂.obj ⟶ ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
              (fiberIncl f N i).op).obj F.obj := h.hom
          change ((sheafificationAdjunction (topology f N) (ModuleCat.{u} A)).homEquiv _ F).symm
              (((fiberLanAdj f N i).homEquiv G₁.obj F.obj).symm (g.hom ≫ h')) =
            (presheafToSheaf (topology f N) (ModuleCat.{u} A)).map ((fiberLan f N i).map g.hom) ≫
              ((sheafificationAdjunction (topology f N) (ModuleCat.{u} A)).homEquiv _ F).symm
                (((fiberLanAdj f N i).homEquiv G₂.obj F.obj).symm h')
          rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
        homEquiv_naturality_right := fun {G F₁ F₂} g h => by
          ext : 1
          change ((fiberLanAdj f N i).homEquiv G.obj F₂.obj)
              (((sheafificationAdjunction (topology f N) (ModuleCat.{u} A)).homEquiv _ F₂) (g ≫ h)) =
            ((fiberLanAdj f N i).homEquiv G.obj F₁.obj)
              (((sheafificationAdjunction (topology f N) (ModuleCat.{u} A)).homEquiv _ F₁) g) ≫
              Functor.whiskerLeft (fiberIncl f N i).op h.hom
          rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
          rfl }
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

end Module2

section Module3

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

private def whiskeringRightAdj {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R) :
    (Functor.whiskeringRight C D E).obj L ⊣ (Functor.whiskeringRight C E D).obj R :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F => Functor.whiskerLeft F adj.unit
          naturality := fun {F₁ F₂} α => by
            ext c
            exact adj.unit.naturality (α.app c) }
      counit :=
        { app := fun G => Functor.whiskerLeft G adj.counit
          naturality := fun {G₁ G₂} β => by
            ext c
            exact adj.counit.naturality (β.app c) }
      left_triangle := by
        ext F c
        dsimp
        rw [Category.id_comp]
        exact adj.left_triangle_components (F.obj c)
      right_triangle := by
        ext G c
        dsimp
        rw [Category.id_comp]
        exact adj.right_triangle_components (G.obj c) }

private abbrev U_Ab [Smooth f] (i : PrecisionIndex f) :
    Sheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A) ⥤
      Sheaf (Opens.grothendieckTopology (i.scheme N)) AddCommGrpCat.{u} :=
  sheafCompose (Opens.grothendieckTopology (i.scheme N))
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})

private theorem U_Ab_preservesLimits [Smooth f] (i : PrecisionIndex f) :
    PreservesLimitsOfSize.{0, 0} (U_Ab f N i) := by
  refine ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  have hc' : IsLimit ((sheafToPresheaf _ (ModuleCat.{u} A)).mapCone c) :=
    isLimitOfPreserves (sheafToPresheaf _ (ModuleCat.{u} A)) hc
  have hc'' : IsLimit ((sheafToPresheaf (Opens.grothendieckTopology (i.scheme N))
      AddCommGrpCat.{u}).mapCone ((U_Ab f N i).mapCone c)) :=
    isLimitOfPreserves ((Functor.whiskeringRight _ _ _).obj
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})) hc'
  exact ⟨isLimitOfReflects
    (sheafToPresheaf (Opens.grothendieckTopology (i.scheme N)) AddCommGrpCat.{u}) hc''⟩

private theorem U_Ab_preservesEpi [Smooth f] (i : PrecisionIndex f)
    {F₁ F₂ : Sheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A)}
    (φ : F₁ ⟶ F₂) [Epi φ] :
    Epi ((U_Ab f N i).map φ) := by
  have : IsGrothendieckAbelian.{u}
      (Sheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A)) :=
    sheaf_isGrothendieckAbelian _ (ModuleCat.{u} A)
  have : IsGrothendieckAbelian.{u}
      (Sheaf (Opens.grothendieckTopology (i.scheme N)) AddCommGrpCat.{u}) :=
    sheaf_isGrothendieckAbelian _ AddCommGrpCat.{u}
  have hloc : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} A) φ).2 inferInstance
  refine (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} ((U_Ab f N i).map φ)).1 ?_
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff] at hloc ⊢
  refine ⟨fun {W} s p hp => ?_⟩
  let s' : F₂.obj.obj (op W) := s
  have hcov := hloc.imageSieve_mem s' p hp
  obtain ⟨V, hV, ⟨t, ht⟩, hpV⟩ := hcov
  exact ⟨V, hV, ⟨t, ht⟩, hpV⟩

private abbrev L_ext [Smooth f] (i : PrecisionIndex f) :
    Sheaf (Opens.grothendieckTopology (i.scheme N)) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A) :=
  sheafToPresheaf (Opens.grothendieckTopology (i.scheme N)) AddCommGrpCat.{u} ⋙
    (Functor.whiskeringRight _ _ _).obj (tensorAMod A) ⋙
    presheafToSheaf (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A)

private def L_ext_adj [Smooth f] (i : PrecisionIndex f) : L_ext f N i ⊣ U_Ab f N i := by
  let adj1 := whiskeringRightAdj (C := (i.scheme N).Opensᵒᵖ) (tensorAModAdj A)
  let adj2 := sheafificationAdjunction (Opens.grothendieckTopology (i.scheme N)) (ModuleCat.{u} A)
  exact Adjunction.mkOfHomEquiv
    { homEquiv := fun G F =>
        (adj2.homEquiv _ F).trans
          ((adj1.homEquiv G.obj F.obj).trans
            { toFun := fun η => ⟨η⟩
              invFun := fun η => η.hom
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl })
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} g h => by
        let h' : G₂.obj ⟶ ((Functor.whiskeringRight _ _ _).obj
            (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).obj F.obj := h.hom
        change (adj2.homEquiv _ F).symm ((adj1.homEquiv G₁.obj F.obj).symm (g.hom ≫ h')) =
          (presheafToSheaf _ (ModuleCat.{u} A)).map
            (((Functor.whiskeringRight _ _ _).obj (tensorAMod A)).map g.hom) ≫
            (adj2.homEquiv _ F).symm ((adj1.homEquiv G₂.obj F.obj).symm h')
        rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := fun {G F₁ F₂} g h => by
        ext : 1
        change (adj1.homEquiv G.obj F₂.obj) ((adj2.homEquiv _ F₂) (g ≫ h)) =
          (adj1.homEquiv G.obj F₁.obj) ((adj2.homEquiv _ F₁) g) ≫
            Functor.whiskerRight h.hom (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
        rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
        rfl }

private def resFiberStructureToAbIso [Smooth f] (i : PrecisionIndex f) :
    (U_Ab f N i).obj ((resFiber f N i).obj (structureModules f N)) ≅
      (SheafOfModules.toSheaf (i.scheme N).ringCatSheaf).obj
        (SheafOfModules.unit (i.scheme N).ringCatSheaf) := by
  let e : ((U_Ab f N i).obj ((resFiber f N i).obj (structureModules f N))).obj ≅
      ((SheafOfModules.toSheaf (i.scheme N).ringCatSheaf).obj
        (SheafOfModules.unit (i.scheme N).ringCatSheaf)).obj :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun {W₁ W₂} h => by
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
      change ((PrecisionIndex.schemeMap N (𝟙 i)).appLE W₁.unop W₂.unop _).hom x =
        ((i.scheme N).presheaf.map h).hom x
      have hid : PrecisionIndex.schemeMap N (𝟙 i) = 𝟙 (i.scheme N) :=
        PrecisionIndex.schemeMap_id N i
      have happ : ∀ (φ : i.scheme N ⟶ i.scheme N) (hφ : φ = 𝟙 (i.scheme N))
          (hle : W₂.unop ≤ φ ⁻¹ᵁ W₁.unop),
          (φ.appLE W₁.unop W₂.unop hle).hom x = ((i.scheme N).presheaf.map h).hom x := by
        rintro _ rfl _
        simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
        rfl
      exact happ _ hid _)
  exact
    { hom := ⟨e.hom⟩
      inv := ⟨e.inv⟩
      hom_inv_id := Sheaf.hom_ext e.hom_inv_id
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id }

private theorem ext_eq_zero_U_Ab [Smooth f] (i : PrecisionIndex f) :
    let J := Opens.grothendieckTopology (i.scheme N)
    have : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) :=
      sheaf_isGrothendieckAbelian J AddCommGrpCat.{u}
    ∀ (I : Sheaf J (ModuleCat.{u} A)) [Injective I] (k : ℕ)
      (X_tf : Sheaf J AddCommGrpCat.{u}),
      (∀ W, Module.IsTorsionFree ℤ (X_tf.obj.obj W)) →
      ∀ e : Abelian.Ext.{u} X_tf ((U_Ab f N i).obj I) (k + 1), e = 0 := by
  intro J _ I hI k X_tf hX e
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    sheaf_isGrothendieckAbelian J (ModuleCat.{u} A)
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) := IsGrothendieckAbelian.enoughInjectives.{u}
  refine ModuleSheafCohomology.ext_eq_zero_of_adjunction
    (L_ext f N i) (U_Ab f N i) (L_ext_adj f N i)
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

private theorem isZero_evalTop_homology [Smooth f] (pq : pairs × Prec) (n : ℕ) :
    let I₀ := (resolution_exists f N).some
    IsZero ((((evalTop f N ⋙ (evaluation (pairs × Prec) (ModuleCat.{u} A)).obj pq).mapHomologicalComplex _).obj
      I₀.cocomplex).homology (n + 1)) := by
  intro I₀
  let i : PrecisionIndex f := pq
  let R_ring : CommRingCat.{u} := CommRingCat.of (i.1.1.coefficient i.1.2.len N i.2.1 i.2.2)
  let S : Scheme.{u} := i.scheme N
  let J := Opens.grothendieckTopology S
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    sheaf_isGrothendieckAbelian J (ModuleCat.{u} A)
  have : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) :=
    sheaf_isGrothendieckAbelian J AddCommGrpCat.{u}
  have : EnoughInjectives (Sheaf J (ModuleCat.{u} A)) := IsGrothendieckAbelian.enoughInjectives.{u}
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) := IsGrothendieckAbelian.enoughInjectives.{u}
  have : PreservesLimitsOfSize.{0, 0} (U_Ab f N i) := U_Ab_preservesLimits f N i
  have : PreservesFiniteLimits (U_Ab f N i) :=
    PreservesLimitsOfSize.preservesFiniteLimits (U_Ab f N i)
  have : (U_Ab f N i).Additive := Functor.additive_of_preserves_binary_products (U_Ab f N i)
  have : PreservesFiniteColimits (U_Ab f N i) :=
    preservesFiniteColimits_of_preservesLimits_of_preservesEpi (U_Ab f N i)
      (fun g _ => U_Ab_preservesEpi f N i g)
  let Γ_Ab : Sheaf J AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    (sheafSections J AddCommGrpCat.{u}).obj (op ⊤)
  have : Γ_Ab.Additive := { map_add := fun {_ _ _ _} => rfl }
  have : PreservesFiniteLimits Γ_Ab :=
    preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J AddCommGrpCat.{u}).symm
  -- Step 1: resFiber i (I₀) is an injective resolution of M_i
  let M_i := (resFiber f N i).obj (structureModules f N)
  have : PreservesLimitsOfSize.{0, 0} (resFiber f N i) := resFiber_preservesLimits f N i
  have : PreservesFiniteLimits (resFiber f N i) :=
    PreservesLimitsOfSize.preservesFiniteLimits (resFiber f N i)
  have : (resFiber f N i).Additive := Functor.additive_of_preserves_binary_products (resFiber f N i)
  have : (resFiber f N i).PreservesInjectiveObjects := resFiber_preservesInjectives f N i
  let K_i : CochainComplex (Sheaf J (ModuleCat.{u} A)) ℕ :=
    ((resFiber f N i).mapHomologicalComplex _).obj I₀.cocomplex
  have hι₀ : (resFiber f N i).map (I₀.ι.f 0) ≫ K_i.d 0 1 = 0 := by
    change (resFiber f N i).map (I₀.ι.f 0) ≫ (resFiber f N i).map (I₀.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, I₀.ι_f_zero_comp_complex_d, Functor.map_zero]
  have hKer_i : IsLimit (KernelFork.ofι ((resFiber f N i).map (I₀.ι.f 0)) hι₀) :=
    isLimitForkMapOfIsLimit' (resFiber f N i) I₀.ι_f_zero_comp_complex_d I₀.isLimitKernelFork
  let R_i : InjectiveResolution M_i :=
    mkInjectiveResolution K_i
      (fun m => Functor.PreservesInjectiveObjects.injective_obj (F := resFiber f N i) (I₀.injective m))
      ((resFiber f N i).map (I₀.ι.f 0)) hι₀ hKer_i
      (fun m => by
        rw [HomologicalComplex.exactAt_iff' K_i m (m + 1) (m + 2) (by simp) (by simp)]
        exact resFiber_preservesExact f N i _ (I₀.exact_succ m))
  -- Step 2: Corepresentation & Ext comparison for Γ_Ab
  let P_top : S.Opensᵒᵖ ⥤ AddCommGrpCat.{u} := yoneda.obj (⊤ : S.Opens) ⋙ AddCommGrpCat.free
  let X_top : Sheaf J AddCommGrpCat.{u} := (presheafToSheaf J AddCommGrpCat.{u}).obj P_top
  let Y_top : Sheaf J (ModuleCat.{u} A) := (L_ext f N i).obj X_top
  have hX_top : ∀ W, Module.IsTorsionFree ℤ (X_top.obj.obj W) :=
    ModuleSheafCohomology.isTorsionFree_sheafify J P_top
      (fun W => by
        change Module.IsTorsionFree ℤ (FreeAddCommGroup (W.unop ⟶ (⊤ : S.Opens)))
        exact Module.Flat.isTorsionFree (R := ℤ))
  have : (L_ext f N i).Additive := (L_ext_adj f N i).left_adjoint_additive
  let α : Γ_Ab ≅ preadditiveCoyoneda.obj (op X_top) :=
    ModuleSheafCohomology.evaluationRepresentation J (⊤ : S.Opens)
  let β : preadditiveCoyoneda.obj (op Y_top) ≅ U_Ab f N i ⋙ preadditiveCoyoneda.obj (op X_top) :=
    NatIso.ofComponents
      (fun F => ((L_ext_adj f N i).homAddEquiv X_top F).toAddCommGrpIso)
      (fun {F₁ F₂} g => by
        ext φ
        change ((L_ext_adj f N i).homEquiv X_top F₂) (φ ≫ g) =
          ((L_ext_adj f N i).homEquiv X_top F₁) φ ≫ (U_Ab f N i).map g
        exact (L_ext_adj f N i).homEquiv_naturality_right φ g)
  let eComp : ((U_Ab f N i ⋙ Γ_Ab).rightDerived (n + 1)).obj M_i ≅
      (Γ_Ab.rightDerived (n + 1)).obj ((U_Ab f N i).obj M_i) :=
    (ModuleSheafCohomology.rightDerivedIso (Functor.isoWhiskerLeft (U_Ab f N i) α) (n + 1)).app M_i ≪≫
    (ModuleSheafCohomology.rightDerivedIso β.symm (n + 1)).app M_i ≪≫
    (ModuleSheafCohomology.rightDerivedCoyonedaSuccIso Y_top n).app M_i ≪≫
    (ModuleSheafCohomology.extComparisonIso (U_Ab f N i) X_top Y_top
      (fun I _ k e => ext_eq_zero_U_Ab f N i I k X_top hX_top e) β (n + 1)).app M_i ≪≫
    (ModuleSheafCohomology.rightDerivedCoyonedaSuccIso X_top n).symm.app ((U_Ab f N i).obj M_i) ≪≫
    (ModuleSheafCohomology.rightDerivedIso α.symm (n + 1)).app ((U_Ab f N i).obj M_i)
  -- Step 3: Affine Serre vanishing for O_{Spec B_i}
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
  have hZeroAb : IsZero (((U_Ab f N i ⋙ Γ_Ab).rightDerived (n + 1)).obj M_i) :=
    (hSerre.of_iso ((Γ_Ab.rightDerived (n + 1)).mapIso (resFiberStructureToAbIso f N i))).of_iso eComp
  -- Step 4: Transfer from rightDerived via R_i and forget₂
  have hZeroComp : IsZero ((((U_Ab f N i ⋙ Γ_Ab).mapHomologicalComplex _).obj R_i.cocomplex).homology (n + 1)) :=
    hZeroAb.of_iso (R_i.isoRightDerivedObj (U_Ab f N i ⋙ Γ_Ab) (n + 1)).symm
  let F_mod : Sheaf (topology f N) (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
    evalTop f N ⋙ (evaluation (pairs × Prec) (ModuleCat.{u} A)).obj pq
  let C_mod := (F_mod.mapHomologicalComplex _).obj I₀.cocomplex
  let C_ab := ((U_Ab f N i ⋙ Γ_Ab).mapHomologicalComplex _).obj R_i.cocomplex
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

private def evalTopResolution [Smooth f] :
    InjectiveResolution ((evalTop f N).obj (structureModules f N)) := by
  let I₀ := (resolution_exists f N).some
  let K : CochainComplex (pairs × Prec ⥤ ModuleCat.{u} A) ℕ :=
    ((evalTop f N).mapHomologicalComplex _).obj I₀.cocomplex
  have : (evalTop f N).PreservesInjectiveObjects := evalTop_preservesInjectives f N
  have hInj : ∀ m, Injective (K.X m) :=
    fun m => Functor.PreservesInjectiveObjects.injective_obj (F := evalTop f N) (I₀.injective m)
  have hι₀ : (evalTop f N).map (I₀.ι.f 0) ≫ K.d 0 1 = 0 := by
    change (evalTop f N).map (I₀.ι.f 0) ≫ (evalTop f N).map (I₀.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, I₀.ι_f_zero_comp_complex_d, Functor.map_zero]
  let adj := (whiskeringLeftAdj (E := ModuleCat.{u} A) (topObjAdj f N)).comp
    (sheafificationAdjunction (topology f N) (ModuleCat.{u} A))
  have : PreservesLimitsOfSize.{0, 0} (evalTop f N) := adj.rightAdjoint_preservesLimits
  have hKer : IsLimit (KernelFork.ofι ((evalTop f N).map (I₀.ι.f 0)) hι₀) :=
    isLimitForkMapOfIsLimit' (evalTop f N) I₀.ι_f_zero_comp_complex_d I₀.isLimitKernelFork
  refine mkInjectiveResolution K hInj ((evalTop f N).map (I₀.ι.f 0)) hι₀ hKer (fun n => ?_)
  rw [HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp)]
  refine functor_shortComplex_exact_of_eval (K.sc' n (n + 1) (n + 2)) fun pq => ?_
  let C_pq := ((evalTop f N ⋙ (evaluation (pairs × Prec) (ModuleCat.{u} A)).obj pq).mapHomologicalComplex _).obj I₀.cocomplex
  change (C_pq.sc' n (n + 1) (n + 2)).Exact
  rw [← HomologicalComplex.exactAt_iff' C_pq n (n + 1) (n + 2) (by simp) (by simp),
    HomologicalComplex.exactAt_iff_isZero_homology]
  exact isZero_evalTop_homology f N pq n

end Module3

section Module4

private def L_prec [Smooth f] :
    (pairs × Prec ⥤ ModuleCat.{u} A) ⥤ (pairs ⥤ ModuleCat.{u} A) :=
  (Functor.curry : (pairs × Prec ⥤ ModuleCat.{u} A) ⥤ _) ⋙
    (Functor.whiskeringRight pairs _ _).obj (lim (J := Prec) (C := ModuleCat.{u} A))

private instance L_prec_preservesZeroMorphisms [Smooth f] :
    (L_prec f).PreservesZeroMorphisms where
  map_zero F G := by
    ext p : 2
    change limMap ((Functor.curry.map (0 : F ⟶ G)).app p) = 0
    refine limit.hom_ext fun q => ?_
    rw [limMap_π, zero_comp]
    change limit.π _ q ≫ 0 = 0
    exact comp_zero

private def constPrec [Smooth f] :
    (pairs ⥤ ModuleCat.{u} A) ⥤ (pairs × Prec ⥤ ModuleCat.{u} A) :=
  (Functor.whiskeringLeft (pairs × Prec) pairs (ModuleCat.{u} A)).obj
    (CategoryTheory.Prod.fst pairs Prec)

private theorem constPrec_preservesMono [Smooth f] :
    (constPrec f).PreservesMonomorphisms where
  preserves {_ _} φ _ := by
    have : ∀ pq : pairs × Prec, Mono (((constPrec f).map φ).app pq) := fun pq =>
      Functor.map_mono ((evaluation pairs (ModuleCat.{u} A)).obj pq.1) φ
    exact NatTrans.mono_of_mono_app _

private def constPrecAdj [Smooth f] : constPrec f ⊣ L_prec f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F =>
        { toFun := fun η =>
            { app := fun p => limit.lift ((Functor.curry.obj F).obj p)
                { pt := G.obj p
                  π :=
                    { app := fun q => (η.app (p, q) : G.obj p ⟶ F.obj (p, q))
                      naturality := fun {q₁ q₂} h => by
                        have hnat := η.naturality (show ((p, q₁) : pairs × Prec) ⟶ (p, q₂) from
                          (𝟙 p, h))
                        dsimp only [constPrec, Functor.whiskeringLeft_obj_obj, Functor.comp_obj,
                          Functor.comp_map, CategoryTheory.Prod.fst_obj, CategoryTheory.Prod.fst_map,
                          Functor.curry_obj_obj_map] at hnat ⊢
                        rw [G.map_id, Category.id_comp] at hnat
                        exact (Category.id_comp _).trans hnat } }
              naturality := fun {p₁ p₂} g => by
                dsimp only [L_prec, Functor.comp_obj, Functor.comp_map,
                  Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map, lim_obj, lim_map]
                refine limit.hom_ext fun q => ?_
                rw [Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc]
                exact η.naturality (show ((p₁, q) : pairs × Prec) ⟶ (p₂, q) from (g, 𝟙 q)) }
          invFun := fun θ =>
            { app := fun pq =>
                (θ.app pq.1 : G.obj pq.1 ⟶ limit ((Functor.curry.obj F).obj pq.1)) ≫
                  limit.π ((Functor.curry.obj F).obj pq.1) pq.2
              naturality := fun {pq₁ pq₂} gh => by
                let θ₁ : G.obj pq₁.1 ⟶ limit ((Functor.curry.obj F).obj pq₁.1) := θ.app pq₁.1
                let θ₂ : G.obj pq₂.1 ⟶ limit ((Functor.curry.obj F).obj pq₂.1) := θ.app pq₂.1
                have hnat : G.map gh.1 ≫ θ₂ = θ₁ ≫ limMap ((Functor.curry.obj F).map gh.1) :=
                  θ.naturality gh.1
                change G.map gh.1 ≫ θ₂ ≫ limit.π ((Functor.curry.obj F).obj pq₂.1) pq₂.2 =
                  (θ₁ ≫ limit.π ((Functor.curry.obj F).obj pq₁.1) pq₁.2) ≫ F.map gh
                rw [← Category.assoc, hnat, Category.assoc, limMap_π]
                have hw : limit.π ((Functor.curry.obj F).obj pq₂.1) pq₁.2 ≫
                    F.map (show ((pq₂.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₂.2) from (𝟙 pq₂.1, gh.2)) =
                    limit.π ((Functor.curry.obj F).obj pq₂.1) pq₂.2 :=
                  limit.w ((Functor.curry.obj F).obj pq₂.1) gh.2
                have hcomp : F.map (show ((pq₁.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₁.2) from (gh.1, 𝟙 pq₁.2)) ≫
                    F.map (show ((pq₂.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₂.2) from (𝟙 pq₂.1, gh.2)) =
                    F.map gh := by
                  rw [← F.map_comp]
                  congr 1
                  exact Prod.ext (Category.comp_id gh.1) (Category.id_comp gh.2)
                have hnat2 : limit.π ((Functor.curry.obj F).obj pq₁.1) pq₁.2 ≫
                    F.map (show ((pq₁.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₁.2) from (gh.1, 𝟙 pq₁.2)) =
                    limMap ((Functor.curry.obj F).map gh.1) ≫
                      limit.π ((Functor.curry.obj F).obj pq₂.1) pq₁.2 :=
                  (limMap_π ((Functor.curry.obj F).map gh.1) pq₁.2).symm
                calc
                  θ₁ ≫ limit.π ((Functor.curry.obj F).obj pq₁.1) pq₂.2 ≫
                      ((Functor.curry.obj F).map gh.1).app pq₂.2
                    = θ₁ ≫ limMap ((Functor.curry.obj F).map gh.1) ≫
                        limit.π ((Functor.curry.obj F).obj pq₂.1) pq₂.2 := by
                      rw [limMap_π]
                  _ = θ₁ ≫ (limMap ((Functor.curry.obj F).map gh.1) ≫
                        limit.π ((Functor.curry.obj F).obj pq₂.1) pq₁.2) ≫
                        F.map (show ((pq₂.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₂.2) from (𝟙 pq₂.1, gh.2)) := by
                      rw [Category.assoc, hw]
                  _ = θ₁ ≫ (limit.π ((Functor.curry.obj F).obj pq₁.1) pq₁.2 ≫
                        F.map (show ((pq₁.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₁.2) from (gh.1, 𝟙 pq₁.2))) ≫
                        F.map (show ((pq₂.1, pq₁.2) : pairs × Prec) ⟶ (pq₂.1, pq₂.2) from (𝟙 pq₂.1, gh.2)) := by
                      rw [← hnat2]
                  _ = (θ₁ ≫ limit.π ((Functor.curry.obj F).obj pq₁.1) pq₁.2) ≫ F.map gh := by
                      rw [Category.assoc, Category.assoc, hcomp, ← Category.assoc] }
          left_inv := fun η => by
            ext pq : 2
            exact limit.lift_π _ pq.2
          right_inv := fun θ => by
            ext p : 2
            dsimp only [L_prec, Functor.comp_obj, Functor.whiskeringRight_obj_obj, lim_obj]
            refine limit.hom_ext fun q => ?_
            exact limit.lift_π _ q }
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} φ θ => by
        ext pq : 2
        dsimp only [Equiv.coe_fn_symm_mk, NatTrans.comp_app]
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {G F₁ F₂} η ψ => by
        ext p : 2
        dsimp only [Equiv.coe_fn_mk]
        dsimp only [L_prec, Functor.comp_obj, Functor.comp_map,
          Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map, lim_obj, lim_map]
        refine limit.hom_ext fun q => ?_
        rw [limit.lift_π]
        dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, lim_map]
        rw [Category.assoc, limMap_π, limit.lift_π_assoc]
        rfl }

private theorem L_prec_preservesInjectives [Smooth f] :
    (L_prec f).PreservesInjectiveObjects := by
  have : (constPrec f).PreservesMonomorphisms := constPrec_preservesMono f
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (constPrecAdj f)

private def fubiniLimIso [Smooth f] :
    lim (J := pairs × Prec) (C := ModuleCat.{u} A) ≅
      L_prec f ⋙ lim (J := pairs) (C := ModuleCat.{u} A) :=
  NatIso.ofComponents
    (fun F => limitIsoLimitCurryCompLim F)
    (fun {F₁ F₂} α => by
      dsimp only [Functor.comp_obj, Functor.comp_map, lim_obj, lim_map, L_prec,
        Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map]
      refine limit.hom_ext fun p => ?_
      refine limit.hom_ext fun q => ?_
      calc
        (limMap α ≫ (limitIsoLimitCurryCompLim F₂).hom) ≫
            limit.π (Functor.curry.obj F₂ ⋙ lim) p ≫ limit.π ((Functor.curry.obj F₂).obj p) q
          = limMap α ≫ limit.π F₂ (p, q) := by
            rw [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π]
        _ = limit.π F₁ (p, q) ≫ α.app (p, q) := limMap_π α (p, q)
        _ = ((limitIsoLimitCurryCompLim F₁).hom ≫
              limit.π (Functor.curry.obj F₁ ⋙ lim) p ≫ limit.π ((Functor.curry.obj F₁).obj p) q) ≫
              ((Functor.curry.map α).app p).app q := by
            rw [limitIsoLimitCurryCompLim_hom_π_π]
            rfl
        _ = (limitIsoLimitCurryCompLim F₁).hom ≫
              limit.π (Functor.curry.obj F₁ ⋙ lim) p ≫
              limMap ((Functor.curry.map α).app p) ≫ limit.π ((Functor.curry.obj F₂).obj p) q := by
            rw [limMap_π, Category.assoc, Category.assoc]
        _ = ((limitIsoLimitCurryCompLim F₁).hom ≫
              limMap (Functor.whiskerRight (Functor.curry.map α) lim)) ≫
              limit.π (Functor.curry.obj F₂ ⋙ lim) p ≫ limit.π ((Functor.curry.obj F₂).obj p) q := by
            have h1 : limMap (Functor.whiskerRight (Functor.curry.map α) lim) ≫
                  limit.π (Functor.curry.obj F₂ ⋙ lim) p =
                limit.π (Functor.curry.obj F₁ ⋙ lim) p ≫
                  limMap ((Functor.curry.map α).app p) :=
              limMap_π _ p
            have h1' := congrArg (fun φ => (limitIsoLimitCurryCompLim F₁).hom ≫ φ ≫
              limit.π ((Functor.curry.obj F₂).obj p) q) h1
            simpa only [Category.assoc] using h1'.symm)

private def sectPair [Smooth f] (p : pairs) : Prec ⥤ pairs × Prec where
  obj q := (p, q)
  map h := (𝟙 p, h)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (Category.id_comp _).symm rfl

private def evPair [Smooth f] (p : pairs) :
    (pairs × Prec ⥤ ModuleCat.{u} A) ⥤ (Prec ⥤ ModuleCat.{u} A) :=
  (Functor.whiskeringLeft Prec (pairs × Prec) (ModuleCat.{u} A)).obj (sectPair f p)

private def evPLPrecIso [Smooth f] (p : pairs) :
    L_prec f ⋙ (evaluation pairs (ModuleCat.{u} A)).obj p ≅
      evPair f p ⋙ lim (J := Prec) (C := ModuleCat.{u} A) :=
  NatIso.ofComponents
    (fun F => HasLimit.isoOfNatIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} _ => by
        dsimp only [Functor.curry_obj_obj_obj, Functor.curry_obj_obj_map, evPair,
          Functor.whiskeringLeft_obj_obj, Functor.comp_obj, Functor.comp_map, sectPair,
          Iso.refl_hom]
        rw [Category.id_comp, Category.comp_id])))
    (fun {F₁ F₂} α => by
      dsimp only [L_prec, Functor.comp_obj, Functor.comp_map,
        Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map,
        evaluation_obj_obj, evaluation_obj_map, lim_obj, lim_map]
      refine limit.hom_ext fun q => ?_
      rw [Category.assoc, HasLimit.isoOfNatIso_hom_π, Category.assoc, limMap_π,
        HasLimit.isoOfNatIso_hom_π_assoc]
      change limMap ((Functor.curry.map α).app p) ≫ limit.π ((Functor.curry.obj F₂).obj p) q ≫ 𝟙 _ =
        limit.π ((Functor.curry.obj F₁).obj p) q ≫ 𝟙 _ ≫ α.app (p, q)
      rw [Category.comp_id, Category.id_comp, limMap_π]
      rfl)

private abbrev lanPairObj [Smooth f] (p : pairs) (G : Prec ⥤ ModuleCat.{u} A)
    (pq : pairs × Prec) : ModuleCat.{u} A :=
  ∐ fun _ : p ⟶ pq.1 => G.obj pq.2

private def lanPair [Smooth f] (p : pairs) :
    (Prec ⥤ ModuleCat.{u} A) ⥤ (pairs × Prec ⥤ ModuleCat.{u} A) where
  obj G :=
    { obj := fun pq => lanPairObj f p G pq
      map := fun {pq₁ pq₂} gh =>
        Limits.Sigma.desc fun α =>
          G.map gh.2 ≫ Sigma.ι (fun _ : p ⟶ pq₂.1 => G.obj pq₂.2) (α ≫ gh.1)
      map_id := fun pq => by
        refine Sigma.hom_ext _ _ fun α => ?_
        rw [Limits.Sigma.ι_comp_desc, Category.comp_id]
        change G.map (𝟙 pq.2) ≫ Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) (α ≫ 𝟙 pq.1) =
          Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) α
        rw [G.map_id, Category.id_comp, Category.comp_id]
      map_comp := fun {pq₁ pq₂ pq₃} g h => by
        refine Sigma.hom_ext _ _ fun α => ?_
        rw [Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc_assoc, Category.assoc,
          Limits.Sigma.ι_comp_desc, ← Category.assoc]
        change G.map (g.2 ≫ h.2) ≫ Sigma.ι (fun _ : p ⟶ pq₃.1 => G.obj pq₃.2) (α ≫ g.1 ≫ h.1) =
          (G.map g.2 ≫ G.map h.2) ≫ Sigma.ι (fun _ : p ⟶ pq₃.1 => G.obj pq₃.2) ((α ≫ g.1) ≫ h.1)
        simp only [G.map_comp, Category.assoc] }
  map {G₁ G₂} φ :=
    { app := fun pq => Limits.Sigma.map fun _ : p ⟶ pq.1 => φ.app pq.2
      naturality := fun {pq₁ pq₂} gh => by
        refine Sigma.hom_ext _ _ fun α => ?_
        rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
          Category.assoc, Limits.Sigma.ι_map, ← Category.assoc, ← Category.assoc, φ.naturality] }
  map_id G := by
    ext pq : 2
    refine Sigma.hom_ext _ _ fun α => ?_
    change Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) α ≫
        Limits.Sigma.map (fun _ : p ⟶ pq.1 => 𝟙 (G.obj pq.2)) =
      Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) α ≫ 𝟙 _
    rw [Limits.Sigma.ι_map, Category.id_comp, Category.comp_id]
  map_comp φ ψ := by
    ext pq : 2
    refine Sigma.hom_ext _ _ fun α => ?_
    change Sigma.ι (fun _ : p ⟶ pq.1 => _) α ≫
        Limits.Sigma.map (fun _ : p ⟶ pq.1 => φ.app pq.2 ≫ ψ.app pq.2) =
      Sigma.ι (fun _ : p ⟶ pq.1 => _) α ≫
        Limits.Sigma.map (fun _ : p ⟶ pq.1 => φ.app pq.2) ≫
        Limits.Sigma.map (fun _ : p ⟶ pq.1 => ψ.app pq.2)
    rw [Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Category.assoc]

private def sectHom [Smooth f] {p : pairs} {pq : pairs × Prec} (α : p ⟶ pq.1) :
    (sectPair f p).obj pq.2 ⟶ pq :=
  (α, 𝟙 pq.2)

private def lanPairAdj [Smooth f] (p : pairs) : lanPair f p ⊣ evPair f p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F =>
        { toFun := fun ψ =>
            { app := fun q =>
                Sigma.ι (fun _ : p ⟶ p => G.obj q) (𝟙 p) ≫
                  (ψ.app (p, q) : (∐ fun _ : p ⟶ p => G.obj q) ⟶ F.obj (p, q))
              naturality := fun {q₁ q₂} h => by
                let ψ1 : (∐ fun _ : p ⟶ p => G.obj q₁) ⟶ F.obj (p, q₁) := ψ.app (p, q₁)
                let ψ2 : (∐ fun _ : p ⟶ p => G.obj q₂) ⟶ F.obj (p, q₂) := ψ.app (p, q₂)
                have hnat : (Limits.Sigma.desc fun α : p ⟶ p =>
                      G.map h ≫ Sigma.ι (fun _ : p ⟶ p => G.obj q₂) (α ≫ 𝟙 p)) ≫ ψ2 =
                    ψ1 ≫ F.map (show ((p, q₁) : pairs × Prec) ⟶ (p, q₂) from (𝟙 p, h)) :=
                  ψ.naturality (show ((p, q₁) : pairs × Prec) ⟶ (p, q₂) from (𝟙 p, h))
                change G.map h ≫ Sigma.ι (fun _ : p ⟶ p => G.obj q₂) (𝟙 p) ≫ ψ2 =
                  (Sigma.ι (fun _ : p ⟶ p => G.obj q₁) (𝟙 p) ≫ ψ1) ≫
                    F.map (show ((p, q₁) : pairs × Prec) ⟶ (p, q₂) from (𝟙 p, h))
                rw [Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc]
                congr 1
                rw [Limits.Sigma.ι_comp_desc]
                congr 1 }
          invFun := fun η =>
            let η' : G ⟶ sectPair f p ⋙ F := η
            { app := fun pq =>
                Limits.Sigma.desc fun α : p ⟶ pq.1 =>
                  η'.app pq.2 ≫ F.map (sectHom f α)
              naturality := fun {pq₁ pq₂} gh => by
                dsimp only [lanPair]
                refine Sigma.hom_ext _ _ fun α => ?_
                rw [Limits.Sigma.ι_comp_desc_assoc, Category.assoc, Limits.Sigma.ι_comp_desc,
                  Limits.Sigma.ι_comp_desc_assoc, ← Category.assoc]
                have hη : G.map gh.2 ≫ η'.app pq₂.2 =
                    η'.app pq₁.2 ≫ F.map ((sectPair f p).map gh.2) := η'.naturality gh.2
                rw [hη, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
                congr 2 }
          left_inv := fun ψ => by
            ext pq : 2
            let ψ1 : (∐ fun _ : p ⟶ p => G.obj pq.2) ⟶ F.obj (p, pq.2) := ψ.app (p, pq.2)
            let ψ2 : (∐ fun _ : p ⟶ pq.1 => G.obj pq.2) ⟶ F.obj pq := ψ.app pq
            refine Sigma.hom_ext _ _ fun α => ?_
            have hnat : (Limits.Sigma.desc fun β : p ⟶ p =>
                  G.map (𝟙 pq.2) ≫ Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) (β ≫ α)) ≫ ψ2 =
                ψ1 ≫ F.map (sectHom f α) := ψ.naturality (sectHom f α)
            change Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) α ≫
                (Limits.Sigma.desc fun β : p ⟶ pq.1 =>
                  (Sigma.ι (fun _ : p ⟶ p => G.obj pq.2) (𝟙 p) ≫ ψ1) ≫ F.map (sectHom f β)) =
              Sigma.ι (fun _ : p ⟶ pq.1 => G.obj pq.2) α ≫ ψ2
            rw [Limits.Sigma.ι_comp_desc, Category.assoc, ← hnat, ← Category.assoc]
            congr 1
            rw [Limits.Sigma.ι_comp_desc, G.map_id, Category.id_comp]
            congr 1
            exact Category.id_comp α
          right_inv := fun η => by
            let η' : G ⟶ sectPair f p ⋙ F := η
            ext q : 2
            change Sigma.ι (fun _ : p ⟶ p => G.obj q) (𝟙 p) ≫
                (Limits.Sigma.desc fun α : p ⟶ p => η'.app q ≫ F.map (sectHom f α)) = η'.app q
            rw [Limits.Sigma.ι_comp_desc]
            change η'.app q ≫ F.map (𝟙 ((sectPair f p).obj q)) = η'.app q
            rw [F.map_id]
            exact Category.comp_id (η'.app q) }
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} φ η => by
        ext pq : 2
        dsimp only [Equiv.coe_fn_symm_mk]
        dsimp only [lanPair, NatTrans.comp_app]
        refine Sigma.hom_ext _ _ fun α => ?_
        rw [Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
          ← Category.assoc]
        rfl
      homEquiv_naturality_right := fun {G F₁ F₂} η ψ => by
        ext q : 2
        dsimp only [Equiv.coe_fn_mk, NatTrans.comp_app]
        exact (Category.assoc _ _ _).symm }

private theorem lanPair_preservesMono [Smooth f] (p : pairs) :
    (lanPair f p).PreservesMonomorphisms where
  preserves {G₁ G₂} φ hφ := by
    have happ : ∀ pq, Mono (((lanPair f p).map φ).app pq) := by
      intro pq
      have hφq : Mono (φ.app pq.2) := Functor.map_mono ((evaluation _ _).obj pq.2) φ
      let η : (Discrete.functor fun _ : p ⟶ pq.1 => G₁.obj pq.2) ⟶
          (Discrete.functor fun _ : p ⟶ pq.1 => G₂.obj pq.2) :=
        Discrete.natTrans fun _ => φ.app pq.2
      have : ∀ j : Discrete (p ⟶ pq.1), Mono (η.app j) := fun _ => hφq
      have : Mono η := NatTrans.mono_of_mono_app η
      exact Limits.colim.map_mono' η
        (colimit.isColimit (Discrete.functor fun _ : p ⟶ pq.1 => G₁.obj pq.2))
        (colimit.isColimit (Discrete.functor fun _ : p ⟶ pq.1 => G₂.obj pq.2))
        (((lanPair f p).map φ).app pq)
        (fun j => by
          cases j with | mk α =>
          exact Limits.Sigma.ι_map (fun _ : p ⟶ pq.1 => φ.app pq.2) α)
    exact NatTrans.mono_of_mono_app _

private theorem evPair_preservesInjectives [Smooth f] (p : pairs) :
    (evPair f p).PreservesInjectiveObjects := by
  have : (lanPair f p).PreservesMonomorphisms := lanPair_preservesMono f p
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (lanPairAdj f p)

private def diagPrec : ℕᵒᵈ ⥤ Prec where
  obj n := OrderDual.toDual ((OrderDual.ofDual n).succPNat, (OrderDual.ofDual n).succPNat)
  map {m n} h := homOfLE ⟨show (OrderDual.ofDual n).succPNat.val ≤ (OrderDual.ofDual m).succPNat.val from
      Nat.succ_le_succ (leOfHom h),
    show (OrderDual.ofDual n).succPNat.val ≤ (OrderDual.ofDual m).succPNat.val from
      Nat.succ_le_succ (leOfHom h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def maxDiagPrec : Prec ⥤ ℕᵒᵈ where
  obj q := OrderDual.toDual (max (OrderDual.ofDual q).1.natPred (OrderDual.ofDual q).2.natPred)
  map {_ _} h := homOfLE (max_le_max
    (Nat.sub_le_sub_right (leOfHom h).1 1) (Nat.sub_le_sub_right (leOfHom h).2 1))
  map_id _ := rfl
  map_comp _ _ := rfl

private def diagPrecAdj : diagPrec ⊣ maxDiagPrec :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n q =>
        { toFun := fun h => homOfLE (by
            have hle : (OrderDual.ofDual q).1 ≤ (OrderDual.ofDual n).succPNat ∧
                (OrderDual.ofDual q).2 ≤ (OrderDual.ofDual n).succPNat := leOfHom h
            have h1 : (OrderDual.ofDual q).1.natPred ≤ OrderDual.ofDual n := by
              have hval : (OrderDual.ofDual q).1.val ≤ (OrderDual.ofDual n) + 1 := hle.1
              have hpos := (OrderDual.ofDual q).1.pos
              dsimp only [PNat.natPred]
              omega
            have h2 : (OrderDual.ofDual q).2.natPred ≤ OrderDual.ofDual n := by
              have hval : (OrderDual.ofDual q).2.val ≤ (OrderDual.ofDual n) + 1 := hle.2
              have hpos := (OrderDual.ofDual q).2.pos
              dsimp only [PNat.natPred]
              omega
            exact max_le h1 h2)
          invFun := fun h => homOfLE (by
            have hle : max (OrderDual.ofDual q).1.natPred (OrderDual.ofDual q).2.natPred ≤
                OrderDual.ofDual n := leOfHom h
            constructor
            · change (OrderDual.ofDual q).1.val ≤ (OrderDual.ofDual n) + 1
              have h1 := le_trans (le_max_left _ _) hle
              dsimp only [PNat.natPred] at h1
              omega
            · change (OrderDual.ofDual q).2.val ≤ (OrderDual.ofDual n) + 1
              have h2 := le_trans (le_max_right _ _) hle
              dsimp only [PNat.natPred] at h2
              omega)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private theorem diagPrec_initial : diagPrec.Initial :=
  Functor.initial_of_adjunction diagPrecAdj

private theorem whiskerDiagPrec_preservesInjectives :
    ((Functor.whiskeringLeft ℕᵒᵈ Prec (ModuleCat.{u} A)).obj diagPrec).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (whiskeringLeftAdj (E := ModuleCat.{u} A) diagPrecAdj)

private def limPrecIsoLimNat :
    lim (J := Prec) (C := ModuleCat.{u} A) ≅
      (Functor.whiskeringLeft ℕᵒᵈ Prec (ModuleCat.{u} A)).obj diagPrec ⋙
        lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A) := by
  have : diagPrec.Initial := diagPrec_initial
  exact NatIso.ofComponents
    (fun G => (Functor.Initial.limitIso diagPrec G).symm)
    (fun {G₁ G₂} α => by
      refine limit.hom_ext fun n => ?_
      simp [Functor.Initial.limitIso])

end Module4

section Module5

private def F_tower [Smooth f] (p : pairs) :
    (pairs × Prec ⥤ ModuleCat.{u} A) ⥤ (ℕᵒᵈ ⥤ ModuleCat.{u} A) :=
  evPair f p ⋙ (Functor.whiskeringLeft ℕᵒᵈ Prec (ModuleCat.{u} A)).obj diagPrec

private def gammaSpecDiagIso [Smooth f] (p : pairs) (k : ℕᵒᵈ) :
    ((F_tower f p).obj ((evalTop f N).obj (structureModules f N))).obj k ≅
      ModuleCat.of A (p.1.envelope p.2.len N ⧸
        (p.1.precisionSystem p.2.len N).level (OrderDual.ofDual k)) := by
  let i : PrecisionIndex f := (p, diagPrec.obj k)
  let R_q := p.1.envelope p.2.len N ⧸ (p.1.precisionSystem p.2.len N).level (OrderDual.ofDual k)
  let isoR : Γ(i.scheme N, ⊤) ≅ CommRingCat.of R_q := Scheme.ΓSpecIso (CommRingCat.of R_q)
  have hres : isoR.inv ≫
      (i.scheme N).presheaf.map (homOfLE (le_top : (⊤ : (i.scheme N).Opens) ≤ ⊤)).op = isoR.inv := by
    change isoR.inv ≫ (i.scheme N).presheaf.map (𝟙 (op ⊤)) = isoR.inv
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  let φ : ((F_tower f p).obj ((evalTop f N).obj (structureModules f N))).obj k →ₗ[A] R_q :=
    { toFun := isoR.hom.hom
      map_add' := map_add isoR.hom.hom
      map_smul' := fun a x => by
        let x' : Γ(i.scheme N, ⊤) := x
        change isoR.hom.hom (((isoR.inv ≫ (i.scheme N).presheaf.map (homOfLE (le_top : (⊤ : (i.scheme N).Opens) ≤ ⊤)).op).hom
          (algebraMap A R_q a)) * x') = algebraMap A R_q a * isoR.hom.hom x'
        rw [hres, map_mul]
        congr 1
        change (isoR.inv ≫ isoR.hom).hom (algebraMap A R_q a) = algebraMap A R_q a
        rw [Iso.inv_hom_id]
        rfl }
  let ψ : R_q →ₗ[A] ((F_tower f p).obj ((evalTop f N).obj (structureModules f N))).obj k :=
    { toFun := isoR.inv.hom
      map_add' := map_add isoR.inv.hom
      map_smul' := fun a b => by
        change isoR.inv.hom (algebraMap A R_q a * b) =
          ((isoR.inv ≫ (i.scheme N).presheaf.map (homOfLE (le_top : (⊤ : (i.scheme N).Opens) ≤ ⊤)).op).hom
            (algebraMap A R_q a)) * isoR.inv.hom b
        rw [hres, map_mul] }
  exact
    { hom := ModuleCat.ofHom φ
      inv := ModuleCat.ofHom ψ
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => by
        change (isoR.hom ≫ isoR.inv).hom x = x
        rw [Iso.hom_inv_id]
        rfl)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun b => by
        change (isoR.inv ≫ isoR.hom).hom b = b
        rw [Iso.inv_hom_id]
        rfl) }

private theorem gammaSpecDiagIso_naturality [Smooth f] (p : pairs) {k₁ k₂ : ℕᵒᵈ} (h : k₁ ⟶ k₂) :
    ((F_tower f p).obj ((evalTop f N).obj (structureModules f N))).map h ≫
        (gammaSpecDiagIso f N p k₂).hom =
      (gammaSpecDiagIso f N p k₁).hom ≫
        ModuleCat.ofHom (Ideal.Quotient.factorₐ A
          ((p.1.precisionSystem p.2.len N).anti
            (show OrderDual.ofDual k₂ ≤ OrderDual.ofDual k₁ from leOfHom h))).toLinearMap := by
  let R₁ := CommRingCat.of (p.1.envelope p.2.len N ⧸
    (p.1.precisionSystem p.2.len N).level (OrderDual.ofDual k₁))
  let R₂ := CommRingCat.of (p.1.envelope p.2.len N ⧸
    (p.1.precisionSystem p.2.len N).level (OrderDual.ofDual k₂))
  have hle : (OrderDual.ofDual k₂).succPNat ≤ (OrderDual.ofDual k₁).succPNat :=
    Nat.succPNat_mono (show OrderDual.ofDual k₂ ≤ OrderDual.ofDual k₁ from leOfHom h)
  let φ_ring : R₁ ⟶ R₂ :=
    CommRingCat.ofHom (Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom (𝟙 p.1)) (𝟙 p.2)).toRingHom
      (DiagonalChart.precision_map N (leOfHom (𝟙 p.1)) (𝟙 p.2) hle hle))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hspec : (Scheme.ΓSpecIso R₂).hom.hom (((Spec.map φ_ring).appLE ⊤ ⊤ le_top).hom x) =
      φ_ring.hom ((Scheme.ΓSpecIso R₁).hom.hom x) := by
    have happ : (Spec.map φ_ring).appLE ⊤ ⊤ (le_top : (⊤ : (Spec R₂).Opens) ≤ _) =
        (Spec.map φ_ring).appTop :=
      Scheme.Hom.appLE_eq_app (Spec.map φ_ring) (U := ⊤)
    rw [happ]
    exact congrArg (fun k => k.hom x) (Scheme.ΓSpecIso_naturality φ_ring)
  refine hspec.trans ?_
  change φ_ring.hom ((Scheme.ΓSpecIso R₁).hom.hom x) =
    Ideal.Quotient.factor ((p.1.precisionSystem p.2.len N).anti
      (show OrderDual.ofDual k₂ ≤ OrderDual.ofDual k₁ from leOfHom h))
      ((Scheme.ΓSpecIso R₁).hom.hom x)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((Scheme.ΓSpecIso R₁).hom.hom x)
  rw [← hr]
  have hfac : Ideal.Quotient.factor ((p.1.precisionSystem p.2.len N).anti
      (show OrderDual.ofDual k₂ ≤ OrderDual.ofDual k₁ from leOfHom h))
      (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r :=
    Ideal.Quotient.factor_mk _ r
  refine Eq.trans ?_ hfac.symm
  change Ideal.quotientMap
      (p.1.precisionIdeal p.2.len N (OrderDual.ofDual k₂).succPNat (OrderDual.ofDual k₂).succPNat)
      (DiagonalChart.envelopeMap N (leOfHom (𝟙 p.1)) (𝟙 p.2)).toRingHom
      (DiagonalChart.precision_map N (leOfHom (𝟙 p.1)) (𝟙 p.2) hle hle)
      (Ideal.Quotient.mk
        (p.1.precisionIdeal p.2.len N (OrderDual.ofDual k₁).succPNat (OrderDual.ofDual k₁).succPNat) r) =
    Ideal.Quotient.mk
      (p.1.precisionIdeal p.2.len N (OrderDual.ofDual k₂).succPNat (OrderDual.ofDual k₂).succPNat) r
  rw [Ideal.quotientMap_mk]
  congr 1
  exact congrArg (fun φ => φ r) (envelopeMap_id f N p.1 p.2)

private def diagCoeffLinearMap [Smooth f] {p₁ p₂ : pairs} (g : p₁ ⟶ p₂) (k : ℕᵒᵈ) :
    (p₁.1.envelope p₁.2.len N ⧸ (p₁.1.precisionSystem p₁.2.len N).level (OrderDual.ofDual k)) →ₗ[A]
      (p₂.1.envelope p₂.2.len N ⧸ (p₂.1.precisionSystem p₂.2.len N).level (OrderDual.ofDual k)) :=
  let f_ring :
      (p₁.1.envelope p₁.2.len N ⧸ (p₁.1.precisionSystem p₁.2.len N).level (OrderDual.ofDual k)) →+*
      (p₂.1.envelope p₂.2.len N ⧸ (p₂.1.precisionSystem p₂.2.len N).level (OrderDual.ofDual k)) :=
    Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom g.1) g.2).toRingHom
      (DiagonalChart.precision_map N (leOfHom g.1) g.2 le_rfl le_rfl)
  { toFun := f_ring
    map_add' := map_add f_ring
    map_smul' := fun a x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      dsimp only [RingHom.id_apply]
      change f_ring (Ideal.Quotient.mk _ (algebraMap A _ a) * Ideal.Quotient.mk _ r) =
        Ideal.Quotient.mk _ (algebraMap A _ a) * f_ring (Ideal.Quotient.mk _ r)
      rw [map_mul]
      congr 1
      change Ideal.quotientMap
          (p₂.1.precisionIdeal p₂.2.len N (OrderDual.ofDual k).succPNat (OrderDual.ofDual k).succPNat)
          (DiagonalChart.envelopeMap N (leOfHom g.1) g.2).toRingHom
          (DiagonalChart.precision_map N (leOfHom g.1) g.2 le_rfl le_rfl)
          (Ideal.Quotient.mk
            (p₁.1.precisionIdeal p₁.2.len N (OrderDual.ofDual k).succPNat (OrderDual.ofDual k).succPNat)
            (algebraMap A _ a)) =
        Ideal.Quotient.mk
          (p₂.1.precisionIdeal p₂.2.len N (OrderDual.ofDual k).succPNat (OrderDual.ofDual k).succPNat)
          (algebraMap A _ a)
      rw [Ideal.quotientMap_mk]
      exact congrArg (Ideal.Quotient.mk _)
        ((DiagonalChart.envelopeMap N (leOfHom g.1) g.2).commutes a) }

private def towerMap [Smooth f] {p₁ p₂ : pairs} (g : p₁ ⟶ p₂)
    (F : pairs × Prec ⥤ ModuleCat.{u} A) (k : ℕᵒᵈ) :
    ((F_tower f p₁).obj F).obj k ⟶ ((F_tower f p₂).obj F).obj k :=
  F.map (show ((p₁, diagPrec.obj k) : pairs × Prec) ⟶ (p₂, diagPrec.obj k) from
    (g, 𝟙 (diagPrec.obj k)))

private theorem gammaSpecDiagIso_naturality_pair [Smooth f] {p₁ p₂ : pairs} (g : p₁ ⟶ p₂) (k : ℕᵒᵈ) :
    towerMap f g ((evalTop f N).obj (structureModules f N)) k ≫ (gammaSpecDiagIso f N p₂ k).hom =
      (gammaSpecDiagIso f N p₁ k).hom ≫ ModuleCat.ofHom (diagCoeffLinearMap f N g k) := by
  let R₁ := CommRingCat.of (p₁.1.envelope p₁.2.len N ⧸
    (p₁.1.precisionSystem p₁.2.len N).level (OrderDual.ofDual k))
  let R₂ := CommRingCat.of (p₂.1.envelope p₂.2.len N ⧸
    (p₂.1.precisionSystem p₂.2.len N).level (OrderDual.ofDual k))
  let φ_ring : R₁ ⟶ R₂ :=
    CommRingCat.ofHom (Ideal.quotientMap _ (DiagonalChart.envelopeMap N (leOfHom g.1) g.2).toRingHom
      (DiagonalChart.precision_map N (leOfHom g.1) g.2 le_rfl le_rfl))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (Scheme.ΓSpecIso R₂).hom.hom (((Spec.map φ_ring).appLE ⊤ ⊤ le_top).hom x) =
    φ_ring.hom ((Scheme.ΓSpecIso R₁).hom.hom x)
  have happ : (Spec.map φ_ring).appLE ⊤ ⊤ (le_top : (⊤ : (Spec R₂).Opens) ≤ _) =
      (Spec.map φ_ring).appTop :=
    Scheme.Hom.appLE_eq_app (Spec.map φ_ring) (U := ⊤)
  rw [happ]
  exact congrArg (fun h => h.hom x) (Scheme.ΓSpecIso_naturality φ_ring)

private def completedEval [Smooth f] (p : pairs) (k : ℕᵒᵈ) :
    (completedDiagram f N).obj p ⟶
      ModuleCat.of A (p.1.envelope p.2.len N ⧸
        (p.1.precisionSystem p.2.len N).level (OrderDual.ofDual k)) :=
  ModuleCat.ofHom
    { toFun := fun x => (x : (p.1.precisionSystem p.2.len N).limit).val (OrderDual.ofDual k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def homotopyEquivExtend {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
    {K L : CochainComplex C ℕ} (he : HomotopyEquiv K L) :
    HomotopyEquiv (K.extend ComplexShape.embeddingUpNat) (L.extend ComplexShape.embeddingUpNat) where
  hom := HomologicalComplex.extendMap he.hom ComplexShape.embeddingUpNat
  inv := HomologicalComplex.extendMap he.inv ComplexShape.embeddingUpNat
  homotopyHomInvId :=
    (Homotopy.ofEq (HomologicalComplex.extendMap_comp _ _ _).symm).trans
      ((he.homotopyHomInvId.extend ComplexShape.embeddingUpNat).trans
        (Homotopy.ofEq (HomologicalComplex.extendMap_id _ _)))
  homotopyInvHomId :=
    (Homotopy.ofEq (HomologicalComplex.extendMap_comp _ _ _).symm).trans
      ((he.homotopyInvHomId.extend ComplexShape.embeddingUpNat).trans
        (Homotopy.ofEq (HomologicalComplex.extendMap_id _ _)))

private def derivedIsoOfHomotopyEquiv {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (he : HomotopyEquiv K L) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L :=
  (DerivedCategory.quotientCompQhIso C).symm.app K ≪≫
    DerivedCategory.Qh.mapIso (HomotopyCategory.isoOfHomotopyEquiv he) ≪≫
    (DerivedCategory.quotientCompQhIso C).app L

private theorem L_prec_evalTop_exactAt [Smooth f] (n : ℕ) :
    (((L_prec f).mapHomologicalComplex _).obj (evalTopResolution f N).cocomplex).ExactAt (n + 1) := by
  let J_all := evalTopResolution f N
  let B_diag := (evalTop f N).obj (structureModules f N)
  let K_L := ((L_prec f).mapHomologicalComplex _).obj J_all.cocomplex
  rw [HomologicalComplex.exactAt_iff' K_L n (n + 1) (n + 2) (by simp) (by simp)]
  refine functor_shortComplex_exact_of_eval (K_L.sc' n (n + 1) (n + 2)) fun p => ?_
  let C := p.1
  let a := p.2
  -- Extract the precision_derived_limit tower for p = (C, a)
  obtain ⟨T, eT, heT, J_T, ⟨hDerIso⟩⟩ := C.precision_derived_limit a.len N
  -- Restrict J_all along F_tower f p
  have : (evPair f p).PreservesInjectiveObjects := evPair_preservesInjectives f p
  have : ((Functor.whiskeringLeft ℕᵒᵈ Prec (ModuleCat.{u} A)).obj diagPrec).PreservesInjectiveObjects :=
    whiskerDiagPrec_preservesInjectives
  have : (F_tower f p).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_comp _ _
  have : PreservesLimitsOfSize.{0, 0} (F_tower f p) :=
    ((whiskeringLeftAdj (E := ModuleCat.{u} A) diagPrecAdj).comp (lanPairAdj f p)).rightAdjoint_preservesLimits
  have : (F_tower f p).PreservesZeroMorphisms := { map_zero := fun _ _ => rfl }
  let K_p := ((F_tower f p).mapHomologicalComplex _).obj J_all.cocomplex
  have hι_p : (F_tower f p).map (J_all.ι.f 0) ≫ K_p.d 0 1 = 0 := by
    change (F_tower f p).map (J_all.ι.f 0) ≫ (F_tower f p).map (J_all.cocomplex.d 0 1) = 0
    rw [← Functor.map_comp, J_all.ι_f_zero_comp_complex_d, Functor.map_zero]
  have hKer_p : IsLimit (KernelFork.ofι ((F_tower f p).map (J_all.ι.f 0)) hι_p) :=
    isLimitForkMapOfIsLimit' (F_tower f p) J_all.ι_f_zero_comp_complex_d J_all.isLimitKernelFork
  let J_p : InjectiveResolution ((F_tower f p).obj B_diag) :=
    mkInjectiveResolution K_p
      (fun m => Functor.PreservesInjectiveObjects.injective_obj (F := F_tower f p) (J_all.injective m))
      ((F_tower f p).map (J_all.ι.f 0)) hι_p hKer_p
      (fun m => by
        rw [HomologicalComplex.exactAt_iff' K_p m (m + 1) (m + 2) (by simp) (by simp)]
        refine functor_shortComplex_exact_of_eval (K_p.sc' m (m + 1) (m + 2)) fun k => ?_
        have hJex := J_all.exact_succ m
        let ev_pk := (evaluation (pairs × Prec) (ModuleCat.{u} A)).obj (p, diagPrec.obj k)
        have : ev_pk.PreservesZeroMorphisms := { map_zero := fun _ _ => rfl }
        exact ShortComplex.Exact.map hJex ev_pk)
  -- Natural isomorphism isoT : (F_tower f p).obj B_diag ≅ T
  let isoT : (F_tower f p).obj B_diag ≅ T :=
    NatIso.ofComponents
      (fun k => gammaSpecDiagIso f N p k ≪≫ (eT k).symm)
      (fun {k₁ k₂} h => by
        dsimp only [Iso.trans_hom]
        rw [← Category.assoc, gammaSpecDiagIso_naturality f N p h, Category.assoc, Category.assoc]
        congr 1
        refine (cancel_mono (eT k₂).hom).1 ?_
        rw [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, heT h]
        exact (Iso.inv_hom_id_assoc (eT k₁) _).symm)
  -- Homotopy equivalence J_p ≃ J_T, extend, apply lim, pass to DerivedCategory
  let he : HomotopyEquiv J_p.cocomplex J_T.cocomplex := homotopyEquivOfIso J_p J_T isoT
  let heZ := homotopyEquivExtend he
  have : (lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  let heLim := (lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).mapHomotopyEquiv heZ
  let isoDer : DerivedCategory.Q.obj
        (((lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
          (J_p.cocomplex.extend ComplexShape.embeddingUpNat)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (C.completedEnvelope a.len N)) :=
    derivedIsoOfHomotopyEquiv heLim ≪≫ hDerIso.symm
  -- Homology at (n + 1 : ℤ) vanishes on singleFunctor 0
  have hZeroSingle : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) ((n + 1 : ℕ) : ℤ)).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (C.completedEnvelope a.len N)))) := by
    have hIsoS : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) ((n + 1 : ℕ) : ℤ)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (C.completedEnvelope a.len N))) ≅
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (C.completedEnvelope a.len N))).homology ((n + 1 : ℕ) : ℤ) :=
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) ((n + 1 : ℕ) : ℤ)).app _
    refine (Limits.IsZero.of_iso ?_ hIsoS)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0
      (ModuleCat.of A (C.completedEnvelope a.len N)) ((n + 1 : ℕ) : ℤ) (by omega)
  have hZeroLimZ : IsZero ((((lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
      (J_p.cocomplex.extend ComplexShape.embeddingUpNat)).homology ((n + 1 : ℕ) : ℤ)) :=
    (hZeroSingle.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) ((n + 1 : ℕ) : ℤ)).mapIso isoDer)).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) ((n + 1 : ℕ) : ℤ)).symm.app _)
  -- Transport across mapHomologicalComplexExtendIso and extendHomologyIso
  let C_limNat := ((lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj J_p.cocomplex
  have hZeroExt : IsZero ((C_limNat.extend ComplexShape.embeddingUpNat).homology ((n + 1 : ℕ) : ℤ)) :=
    hZeroLimZ.of_iso ((HomologicalComplex.homologyFunctor _ _ _).mapIso
      (mapHomologicalComplexExtendIso (lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A)) J_p.cocomplex))
  have hExNat : C_limNat.ExactAt (n + 1) := by
    rw [← HomologicalComplex.extend_exactAt_iff C_limNat ComplexShape.embeddingUpNat (j := n + 1) rfl,
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact hZeroExt
  -- Identify C_limNat ≅ (K_L evaluated at p) via evPLPrecIso and limPrecIsoLimNat
  let evP := (evaluation pairs (ModuleCat.{u} A)).obj p
  have : evP.PreservesZeroMorphisms := { map_zero := fun _ _ => rfl }
  have : (evPair f p).PreservesZeroMorphisms := { map_zero := fun _ _ => rfl }
  let C_evalP := ((L_prec f ⋙ evP).mapHomologicalComplex _).obj J_all.cocomplex
  let eFunctor : L_prec f ⋙ evP ≅ F_tower f p ⋙ lim (J := ℕᵒᵈ) (C := ModuleCat.{u} A) :=
    evPLPrecIso f p ≪≫ Functor.isoWhiskerLeft (evPair f p) limPrecIsoLimNat ≪≫
      (Functor.associator _ _ _).symm
  let hIsoPrecNat : C_evalP ≅ C_limNat :=
    mapHomologicalComplexNatIso eFunctor J_all.cocomplex
  have hExEval : C_evalP.ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 hExNat).of_iso
      ((HomologicalComplex.homologyFunctor _ _ _).mapIso hIsoPrecNat)
  change (C_evalP.sc' n (n + 1) (n + 2)).Exact
  rwa [← HomologicalComplex.exactAt_iff' C_evalP n (n + 1) (n + 2) (by simp) (by simp)]

private def completedCone [Smooth f] (p : pairs) :
    Cone ((F_tower f p).obj ((evalTop f N).obj (structureModules f N))) where
  pt := (completedDiagram f N).obj p
  π :=
    { app := fun k => completedEval f N p k ≫ (gammaSpecDiagIso f N p k).inv
      naturality := fun {k₁ k₂} h => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.id_comp]
        rw [← cancel_mono (gammaSpecDiagIso f N p k₂).hom,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          gammaSpecDiagIso_naturality f N p h, Category.assoc, Iso.inv_hom_id_assoc]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact ((p.1.precisionSystem p.2.len N).compat
          (x : (p.1.precisionSystem p.2.len N).limit)
          (show OrderDual.ofDual k₂ ≤ OrderDual.ofDual k₁ from leOfHom h)).symm }

private def completedConeIsLimit [Smooth f] (p : pairs) :
    IsLimit (completedCone f N p) := by
  refine IsLimit.mk
    (fun s =>
      ModuleCat.ofHom
        { toFun := fun y =>
            let f_seq : ∀ n : ℕ, p.1.envelope p.2.len N ⧸
                (p.1.precisionSystem p.2.len N).level n := fun k =>
              (s.π.app (OrderDual.toDual k) ≫
                (gammaSpecDiagIso f N p (OrderDual.toDual k)).hom) y
            let y_lim : (p.1.precisionSystem p.2.len N).limit :=
              ⟨f_seq, by
                unfold Masullo.System.limit
                rw [TauCeti.mem_ringTowerLimit]
                intro k
                let step : (OrderDual.toDual (k + 1) : ℕᵒᵈ) ⟶ OrderDual.toDual k :=
                  homOfLE (Nat.le_succ k)
                have hcomp : s.π.app (OrderDual.toDual (k + 1)) ≫
                      (gammaSpecDiagIso f N p (OrderDual.toDual (k + 1))).hom ≫
                      ModuleCat.ofHom (Ideal.Quotient.factorₐ A
                        ((p.1.precisionSystem p.2.len N).anti (Nat.le_succ k))).toLinearMap =
                    s.π.app (OrderDual.toDual k) ≫
                      (gammaSpecDiagIso f N p (OrderDual.toDual k)).hom :=
                  (congrArg (s.π.app (OrderDual.toDual (k + 1)) ≫ ·)
                      (gammaSpecDiagIso_naturality f N p step).symm).trans
                    ((Category.assoc _ _ _).symm.trans
                      (congrArg (· ≫ (gammaSpecDiagIso f N p (OrderDual.toDual k)).hom)
                        (s.w step)))
                exact congrArg (fun ψ => ψ y) hcomp⟩
            (y_lim : p.1.completedEnvelope p.2.len N)
          map_add' := fun y₁ y₂ => Subtype.ext (funext fun k => map_add _ y₁ y₂)
          map_smul' := fun r y => Subtype.ext (funext fun k => map_smul _ r y) })
    (fun s k => by
      refine (cancel_mono (gammaSpecDiagIso f N p k).hom).1 ?_
      change (_ ≫ completedEval f N p k ≫ (gammaSpecDiagIso f N p k).inv) ≫
          (gammaSpecDiagIso f N p k).hom = s.π.app k ≫ (gammaSpecDiagIso f N p k).hom
      refine (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))).trans ?_
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      rfl)
    (fun s m hm => by
      let m' : s.pt ⟶ (completedDiagram f N).obj p := m
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      change (m' y : (p.1.precisionSystem p.2.len N).limit) = _
      refine Subtype.ext (funext fun k => ?_)
      have hmk : m' ≫ completedEval f N p (OrderDual.toDual k) ≫
          (gammaSpecDiagIso f N p (OrderDual.toDual k)).inv = s.π.app (OrderDual.toDual k) :=
        hm (OrderDual.toDual k)
      have hcomp : m' ≫ completedEval f N p (OrderDual.toDual k) =
          s.π.app (OrderDual.toDual k) ≫ (gammaSpecDiagIso f N p (OrderDual.toDual k)).hom := by
        have h1 := congrArg (· ≫ (gammaSpecDiagIso f N p (OrderDual.toDual k)).hom) hmk
        rwa [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
      exact congrArg (fun ψ => ψ y) hcomp)

private def curryDiagIsoTower [Smooth f] (p : pairs) (F : pairs × Prec ⥤ ModuleCat.{u} A) :
    diagPrec ⋙ (Functor.curry.obj F).obj p ≅ (F_tower f p).obj F :=
  NatIso.ofComponents
    (fun k =>
      { hom := 𝟙 (F.obj (p, diagPrec.obj k))
        inv := 𝟙 (F.obj (p, diagPrec.obj k))
        hom_inv_id := Category.comp_id _
        inv_hom_id := Category.comp_id _ })
    (fun {_ _} _ => (Category.comp_id _).trans (Category.id_comp _).symm)

private def limitCurryIsoTower [Smooth f] (p : pairs) (F : pairs × Prec ⥤ ModuleCat.{u} A) :
    ((L_prec f).obj F).obj p ≅ limit ((F_tower f p).obj F) := by
  have : diagPrec.Initial := diagPrec_initial
  exact (Functor.Initial.limitIso diagPrec ((Functor.curry.obj F).obj p)).symm ≪≫
    HasLimit.isoOfNatIso (curryDiagIsoTower f p F)

private theorem limitCurryIsoTower_hom_π [Smooth f] (p : pairs)
    (F : pairs × Prec ⥤ ModuleCat.{u} A) (k : ℕᵒᵈ) :
    (limitCurryIsoTower f p F).hom ≫ limit.π ((F_tower f p).obj F) k =
      (limit.π ((Functor.curry.obj F).obj p) (diagPrec.obj k) :
        ((L_prec f).obj F).obj p ⟶ ((F_tower f p).obj F).obj k) := by
  have : diagPrec.Initial := diagPrec_initial
  have h1 : (HasLimit.isoOfNatIso (curryDiagIsoTower f p F)).hom ≫
        limit.π ((F_tower f p).obj F) k =
      limit.π (diagPrec ⋙ (Functor.curry.obj F).obj p) k ≫
        (curryDiagIsoTower f p F).hom.app k :=
    HasLimit.isoOfNatIso_hom_π (curryDiagIsoTower f p F) k
  have h2 : limit.π (diagPrec ⋙ (Functor.curry.obj F).obj p) k ≫
        (curryDiagIsoTower f p F).hom.app k =
      (limit.π (diagPrec ⋙ (Functor.curry.obj F).obj p) k :
        limit (diagPrec ⋙ (Functor.curry.obj F).obj p) ⟶ ((F_tower f p).obj F).obj k) :=
    Category.comp_id _
  have h3 : (Functor.Initial.limitIso diagPrec ((Functor.curry.obj F).obj p)).inv ≫
        limit.π (diagPrec ⋙ (Functor.curry.obj F).obj p) k =
      limit.π ((Functor.curry.obj F).obj p) (diagPrec.obj k) := by
    rw [Functor.Initial.limitIso_inv, limit.pre_π]
  exact (Category.assoc _ _ _).trans <|
    (congrArg ((Functor.Initial.limitIso diagPrec ((Functor.curry.obj F).obj p)).inv ≫ ·)
      (h1.trans h2)).trans h3

private theorem L_prec_map_comp_limitCurryIsoTower_hom_π [Smooth f]
    {p₁ p₂ : pairs} (g : p₁ ⟶ p₂) (F : pairs × Prec ⥤ ModuleCat.{u} A) (k : ℕᵒᵈ) :
    ((L_prec f).obj F).map g ≫ (limitCurryIsoTower f p₂ F).hom ≫
        limit.π ((F_tower f p₂).obj F) k =
      (limitCurryIsoTower f p₁ F).hom ≫ limit.π ((F_tower f p₁).obj F) k ≫
        towerMap f g F k := by
  have h2 := limitCurryIsoTower_hom_π f p₂ F k
  have h1 := limitCurryIsoTower_hom_π f p₁ F k
  have hlim : ((L_prec f).obj F).map g ≫
        (limit.π ((Functor.curry.obj F).obj p₂) (diagPrec.obj k) :
          ((L_prec f).obj F).obj p₂ ⟶ ((F_tower f p₂).obj F).obj k) =
      (limit.π ((Functor.curry.obj F).obj p₁) (diagPrec.obj k) :
        ((L_prec f).obj F).obj p₁ ⟶ ((F_tower f p₁).obj F).obj k) ≫
      towerMap f g F k :=
    limMap_π ((Functor.curry.obj F).map g) (diagPrec.obj k)
  exact (congrArg (((L_prec f).obj F).map g ≫ ·) h2).trans <|
    hlim.trans <|
    (congrArg (· ≫ towerMap f g F k) h1.symm).trans (Category.assoc _ _ _)

private def completedDiagramIsoL_prec [Smooth f] :
    completedDiagram f N ≅ (L_prec f).obj ((evalTop f N).obj (structureModules f N)) := by
  let B_diag := (evalTop f N).obj (structureModules f N)
  let isoTower : ∀ p : pairs, (completedDiagram f N).obj p ≅ limit ((F_tower f p).obj B_diag) :=
    fun p => IsLimit.conePointUniqueUpToIso (completedConeIsLimit f N p) (limit.isLimit _)
  let isoAt : ∀ p : pairs, (completedDiagram f N).obj p ≅ ((L_prec f).obj B_diag).obj p :=
    fun p => isoTower p ≪≫ (limitCurryIsoTower f p B_diag).symm
  refine NatIso.ofComponents isoAt fun {p₁ p₂} g => ?_
  refine (cancel_mono (limitCurryIsoTower f p₂ B_diag).hom).1 ?_
  refine limit.hom_ext fun k => ?_
  have h1 : (isoAt p₂).hom ≫ (limitCurryIsoTower f p₂ B_diag).hom = (isoTower p₂).hom := by
    dsimp only [isoAt, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : (isoAt p₁).hom ≫ (limitCurryIsoTower f p₁ B_diag).hom = (isoTower p₁).hom := by
    dsimp only [isoAt, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hpi : ∀ p : pairs, (isoTower p).hom ≫ limit.π ((F_tower f p).obj B_diag) k =
      completedEval f N p k ≫ (gammaSpecDiagIso f N p k).inv :=
    fun p => IsLimit.conePointUniqueUpToIso_hom_comp (completedConeIsLimit f N p) (limit.isLimit _) k
  have hLHS : ((completedDiagram f N).map g ≫ (isoAt p₂).hom) ≫
        (limitCurryIsoTower f p₂ B_diag).hom ≫ limit.π ((F_tower f p₂).obj B_diag) k =
      (completedDiagram f N).map g ≫ completedEval f N p₂ k ≫
        (gammaSpecDiagIso f N p₂ k).inv := by
    rw [Category.assoc, ← Category.assoc (isoAt p₂).hom, h1, hpi p₂]
  have hRHS : ((isoAt p₁).hom ≫ ((L_prec f).obj B_diag).map g) ≫
        (limitCurryIsoTower f p₂ B_diag).hom ≫ limit.π ((F_tower f p₂).obj B_diag) k =
      completedEval f N p₁ k ≫ (gammaSpecDiagIso f N p₁ k).inv ≫
        towerMap f g B_diag k := by
    rw [Category.assoc, L_prec_map_comp_limitCurryIsoTower_hom_π f g B_diag k,
      ← Category.assoc, h2, ← Category.assoc, hpi p₁, Category.assoc]
  have hMid : (completedDiagram f N).map g ≫ completedEval f N p₂ k ≫
        (gammaSpecDiagIso f N p₂ k).inv =
      completedEval f N p₁ k ≫ (gammaSpecDiagIso f N p₁ k).inv ≫
        towerMap f g B_diag k := by
    rw [← cancel_mono (gammaSpecDiagIso f N p₂ k).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [gammaSpecDiagIso_naturality_pair f N g k, Iso.inv_hom_id_assoc]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rfl
  exact ((Category.assoc _ _ _).trans hLHS).trans
    (hMid.trans ((Category.assoc _ _ _).trans hRHS).symm)

private def completedResolution [Smooth f] : InjectiveResolution (completedDiagram f N) := by
  let J_all := evalTopResolution f N
  let K : CochainComplex (pairs ⥤ ModuleCat.{u} A) ℕ :=
    ((L_prec f).mapHomologicalComplex _).obj J_all.cocomplex
  have : (L_prec f).PreservesInjectiveObjects := L_prec_preservesInjectives f
  have hInj : ∀ m, Injective (K.X m) :=
    fun m => Functor.PreservesInjectiveObjects.injective_obj (F := L_prec f) (J_all.injective m)
  let ι₀ := (completedDiagramIsoL_prec f N).hom ≫ (L_prec f).map (J_all.ι.f 0)
  have hι_L : (L_prec f).map (J_all.ι.f 0) ≫ (L_prec f).map (J_all.cocomplex.d 0 1) = 0 := by
    rw [← (L_prec f).map_comp, J_all.ι_f_zero_comp_complex_d, Functor.map_zero]
  have hι₀ : ι₀ ≫ K.d 0 1 = 0 := by
    dsimp only [ι₀]
    rw [Category.assoc]
    change (completedDiagramIsoL_prec f N).hom ≫
      ((L_prec f).map (J_all.ι.f 0) ≫ (L_prec f).map (J_all.cocomplex.d 0 1)) = 0
    rw [hι_L, comp_zero]
  have : PreservesLimitsOfSize.{0, 0} (L_prec f) := (constPrecAdj f).rightAdjoint_preservesLimits
  have hKer1 : IsLimit (KernelFork.ofι ((L_prec f).map (J_all.ι.f 0)) hι_L) :=
    isLimitForkMapOfIsLimit' (L_prec f) J_all.ι_f_zero_comp_complex_d J_all.isLimitKernelFork
  have hKer : IsLimit (KernelFork.ofι ι₀ hι₀) :=
    IsLimit.ofIsoLimit hKer1 (Fork.ext (completedDiagramIsoL_prec f N).symm (by
      change (completedDiagramIsoL_prec f N).inv ≫ (completedDiagramIsoL_prec f N).hom ≫ _ = _
      rw [Iso.inv_hom_id_assoc]
      rfl))
  exact mkInjectiveResolution K hInj ι₀ hι₀ hKer (L_prec_evalTop_exactAt f N)

end Module5

section CompletedResolution

/-- At degree zero the extension comparison uses the canonical identification
with the original degree-zero term on both sides. -/
private theorem extendIso_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroMorphisms C] [HasZeroObject D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ) :
    (mapHomologicalComplexExtendIso F K).inv.f 0 =
      F.map (K.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom ≫
        (((F.mapHomologicalComplex _).obj K).extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).inv := by
  let e := ComplexShape.embeddingUpNat
  have h : ∃ n : ℕ, e.f n = 0 := ⟨0, rfl⟩
  dsimp only [mapHomologicalComplexExtendIso, HomologicalComplex.Hom.isoOfComponents]
  rw [dite_eq_left h]
  suffices ∀ (n : ℕ) (hn : e.f n = 0),
      ((((F.mapHomologicalComplex _).obj K).extendXIso e hn) ≪≫ F.mapIso (K.extendXIso e hn).symm).inv =
        F.map (K.extendXIso e (i := 0) rfl).hom ≫
          (((F.mapHomologicalComplex _).obj K).extendXIso e (i := 0) rfl).inv from this _ h.choose_spec
  intro n hn
  obtain rfl : n = 0 := e.injective_f hn
  rfl

/-- The two maps into the precision limit coincide on the coefficient 1.
It suffices to compare their projections to the diagonal precision tower. -/
private theorem completed_coeff [Smooth f]
    (b : (Functor.const (PrismaticOpen N f)ᵒᵖ).obj (ModuleCat.of A A) ⟶ (structureModules f N).obj)
    (hb : ∀ Y : PrismaticOpen N f, b.app (op Y) (1 : A) = (1 : Y.sections))
    (c : (Functor.const pairs).obj (ModuleCat.of A A) ⟶ completedDiagram f N)
    (hc : ∀ p : pairs, c.app p (1 : A) = (1 : p.1.completedEnvelope p.2.len N)) :
    (((constPrecAdj f).comp (whiskeringLeftAdj (E := ModuleCat.{u} A) (topObjAdj f N))).homEquiv
      ((Functor.const pairs).obj (ModuleCat.of A A)) (structureModules f N).obj) b =
      c ≫ (completedDiagramIsoL_prec f N).hom := by
  let F := (evalTop f N).obj (structureModules f N)
  let U := (Functor.const pairs).obj (ModuleCat.of A A)
  let β : (constPrec f).obj U ⟶ F :=
    ((whiskeringLeftAdj (E := ModuleCat.{u} A) (topObjAdj f N)).homEquiv _ _ b)
  have hβ (pq : pairs × Prec) : β.app pq = b.app ((topObj f N).obj pq) := by
    change 𝟙 (ModuleCat.of A A) ≫ b.app ((topObj f N).obj pq) = _
    exact Category.id_comp _
  rw [Adjunction.comp_homEquiv]
  change (constPrecAdj f).homEquiv U F β = _
  ext p : 2
  let e := limitCurryIsoTower f p F
  refine (cancel_mono e.hom).mp (limit.hom_ext fun k => ?_)
  have hπ : (completedDiagramIsoL_prec f N).hom.app p ≫ e.hom ≫
      limit.π ((F_tower f p).obj F) k = completedEval f N p k ≫ (gammaSpecDiagIso f N p k).inv := by
    let i := IsLimit.conePointUniqueUpToIso (completedConeIsLimit f N p) (limit.isLimit _)
    change (i.hom ≫ e.inv) ≫ e.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact IsLimit.conePointUniqueUpToIso_hom_comp (completedConeIsLimit f N p) (limit.isLimit _) k
  change (((constPrecAdj f).homEquiv U F β).app p ≫ e.hom) ≫ _ =
    ((c.app p ≫ (completedDiagramIsoL_prec f N).hom.app p) ≫ e.hom) ≫ _
  rw [Category.assoc, Category.assoc, Category.assoc, hπ, limitCurryIsoTower_hom_π]
  have hβπ : ((constPrecAdj f).homEquiv U F β).app p ≫
      limit.π ((Functor.curry.obj F).obj p) (diagPrec.obj k) = β.app (p, diagPrec.obj k) := by
    exact NatTrans.congr_app (((constPrecAdj f).homEquiv U F).symm_apply_apply β) (p, diagPrec.obj k)
  refine hβπ.trans ((hβ _).trans ?_)
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change b.app (op ⟨(p, diagPrec.obj k), ⊤⟩) (1 : A) =
    (gammaSpecDiagIso f N p k).inv (completedEval f N p k (c.app p (1 : A)))
  rw [hc, hb ⟨(p, diagPrec.obj k), ⊤⟩]
  exact (map_one (Scheme.ΓSpecIso (CommRingCat.of (p.1.envelope p.2.len N ⧸
    (p.1.precisionSystem p.2.len N).level (OrderDual.ofDual k)))).inv.hom).symm

/-- The constructed resolution has the prescribed augmentation in degree zero. -/
private theorem mkInjectiveResolution_zero {E : Type*} [Category* E] [Abelian E] {Z : E}
    (K : CochainComplex E ℕ) (hInj : ∀ n, Injective (K.X n))
    (ι₀ : Z ⟶ K.X 0) (hι₀ : ι₀ ≫ K.d 0 1 = 0)
    (hKer : IsLimit (KernelFork.ofι ι₀ hι₀))
    (hEx : ∀ n : ℕ, K.ExactAt (n + 1)) :
    (mkInjectiveResolution K hInj ι₀ hι₀ hKer hEx).ι.f 0 = ι₀ := by
  dsimp only [mkInjectiveResolution]
  rw [HomologicalComplex.mkHomFromSingle_f, CochainComplex.single₀ObjXSelf, Iso.refl_hom,
    Category.id_comp]

/-- The augmentation of the completed resolution comes from the site augmentation. -/
private theorem completedResolution_zero [Smooth f] :
    (completedResolution f N).ι.f 0 = (completedDiagramIsoL_prec f N).hom ≫
      (evalTop f N ⋙ L_prec f).map ((resolution_exists f N).some.ι.f 0) := by
  have h : (evalTopResolution f N).ι.f 0 = (evalTop f N).map ((resolution_exists f N).some.ι.f 0) := by
    dsimp only [evalTopResolution]
    erw [mkInjectiveResolution_zero (Z := (evalTop f N).obj (structureModules f N))]
  dsimp only [completedResolution]
  erw [mkInjectiveResolution_zero (Z := completedDiagram f N)]
  exact congrArg (fun g => (completedDiagramIsoL_prec f N).hom ≫ (L_prec f).map g) h

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. Evaluating the site resolution on the whole
finite charts and taking the precision limit gives a resolution of the completed
diagram. The adjunction identifies the two coefficient families in degree zero. -/
theorem completedResolution_exists [Smooth f]
    (b : (Functor.const (PrismaticOpen N f)ᵒᵖ).obj (ModuleCat.of A A) ⟶ (structureModules f N).obj)
    (hb : ∀ Y : PrismaticOpen N f, b.app (op Y) (1 : A) = (1 : Y.sections))
    (c : (Functor.const pairs).obj (ModuleCat.of A A) ⟶ completedDiagram f N)
    (hc : ∀ p : pairs, c.app p (1 : A) = (1 : p.1.completedEnvelope p.2.len N)) :
    let P : (PrismaticOpen N f)ᵒᵖ ⥤ pairs :=
      { obj := fun Y => Y.unop.index.1
        map := fun g => g.unop.indices.1 }
    let U := sheafToPresheaf (topology f N) (ModuleCat.{u} A)
    let I := (resolution_exists f N).some
    let e := ComplexShape.embeddingUpNat
    ∃ (R : ((PrismaticOpen N f)ᵒᵖ ⥤ ModuleCat.{u} A) ⥤ pairs ⥤ ModuleCat.{u} A)
      (adj : (Functor.whiskeringLeft _ _ _).obj P ⊣ R) (_ : (U ⋙ R).PreservesZeroMorphisms)
      (J : InjectiveResolution (completedDiagram f N))
      (w : ((U ⋙ R).mapHomologicalComplex (.up ℤ)).obj (I.cocomplex.extend e) ≅ J.cocomplex.extend e),
      adj.homEquiv ((Functor.const pairs).obj (ModuleCat.of A A)) _ b ≫
        (U ⋙ R).map (I.ι.f 0 ≫ (I.cocomplex.extendXIso e (i := 0) rfl).inv) ≫ w.hom.f 0 =
        c ≫ J.ι.f 0 ≫ (J.cocomplex.extendXIso e (i := 0) rfl).inv := by
  intro P U I e
  let F := evalTop f N ⋙ L_prec f
  let adj := (constPrecAdj f).comp (whiskeringLeftAdj (E := ModuleCat.{u} A) (topObjAdj f N))
  refine ⟨_, adj, inferInstanceAs F.PreservesZeroMorphisms, completedResolution f N,
    (mapHomologicalComplexExtendIso F I.cocomplex).symm, ?_⟩
  let i := completedDiagramIsoL_prec f N
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let t := I.cocomplex.extendXIso e (i := 0) rfl
  let s := K.extendXIso e (i := 0) rfl
  change adj.homEquiv ((Functor.const pairs).obj (ModuleCat.of A A)) _ b ≫ F.map (I.ι.f 0 ≫ t.inv) ≫
      (mapHomologicalComplexExtendIso F I.cocomplex).inv.f 0 =
    c ≫ (completedResolution f N).ι.f 0 ≫ s.inv
  rw [extendIso_zero, completed_coeff f N b hb c hc, completedResolution_zero]
  change (c ≫ i.hom) ≫ F.map (I.ι.f 0 ≫ t.inv) ≫ F.map t.hom ≫ s.inv =
    c ≫ (i.hom ≫ F.map (I.ι.f 0)) ≫ s.inv
  rw [← F.map_comp_assoc, Category.assoc (I.ι.f 0), Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc]

end CompletedResolution

end SiteSections

/-- Paper: Complete Lemma II.3.3.3.1, p. 179. The iterated derived limit over pairs and the
cosimplicial index is equivalently the derived limit on the product category. -/
theorem site_sections [Smooth f] :
    ∃ I : InjectiveResolution (completedDiagram f N), Nonempty (RGamma f N ≅ DerivedCategory.Q.obj
      (((lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat))) := by
  let I₀ := (resolution_exists f N).some
  let I := completedResolution f N
  refine ⟨I, ⟨?_⟩⟩
  have : (sectionsOnOpens f N).PreservesZeroMorphisms := sectionsOnOpens_preservesZero f N
  let e_ev : (siteCochains f N).obj (op ⊤) ≅
      (((sectionsOnOpens f N ⋙ (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)).mapHomologicalComplex _).obj
        (I₀.cocomplex.extend ComplexShape.embeddingUpNat)) := Iso.refl _
  let e1 : (((sectionsOnOpens f N ⋙ (evaluation X.Opensᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)).mapHomologicalComplex _).obj
        (I₀.cocomplex.extend ComplexShape.embeddingUpNat)) ≅
      (((evalTop f N ⋙ lim (J := pairs × (ℕ+ × ℕ+)ᵒᵈ) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (I₀.cocomplex.extend ComplexShape.embeddingUpNat)) :=
    mapHomologicalComplexNatIso (evalTopLimIso f N) _
  let e2 : (((evalTop f N ⋙ lim (J := pairs × (ℕ+ × ℕ+)ᵒᵈ) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (I₀.cocomplex.extend ComplexShape.embeddingUpNat)) ≅
      (((evalTop f N ⋙ L_prec f ⋙ lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (I₀.cocomplex.extend ComplexShape.embeddingUpNat)) :=
    mapHomologicalComplexNatIso (Functor.isoWhiskerLeft (evalTop f N) (fubiniLimIso f)) _
  let e3 : (((evalTop f N ⋙ L_prec f ⋙ lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (I₀.cocomplex.extend ComplexShape.embeddingUpNat)) ≅
      (((lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (((evalTop f N ⋙ L_prec f).mapHomologicalComplex _).obj
          (I₀.cocomplex.extend ComplexShape.embeddingUpNat))) := Iso.refl _
  let e4 : (((lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (((evalTop f N ⋙ L_prec f).mapHomologicalComplex _).obj
          (I₀.cocomplex.extend ComplexShape.embeddingUpNat))) ≅
      (((lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) :=
    ((lim (J := pairs) (C := ModuleCat.{u} A)).mapHomologicalComplex _).mapIso
      (mapHomologicalComplexExtendIso (evalTop f N ⋙ L_prec f) I₀.cocomplex).symm
  exact DerivedCategory.Q.mapIso (e_ev ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4)

end PrismaticOpen

end Masullo.ADIV
