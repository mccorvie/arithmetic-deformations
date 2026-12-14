module

public import Masullo.ArithmeticDeformations.II.Sec7g_HyperYoneda
import Masullo.ArithmeticDeformations.II.Sec7g_HyperEdge_Imports

/-!
# Ordinary sections of an injective sheaf on an affine étale hypercover

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 947 and 951).
This is the injective coefficient calculation for the hypercover spectral sequence.
The cochains take sections on each entire represented level. Their augmentation
is restriction along the structure map in degree zero.

For abelian sheaves, Yoneda identifies the lifted augmentation with the free
abelian sheaf calculation. For module sheaves over any small commutative ring,
embed the underlying abelian sheaf into an injective and pass to the adjoint
map into its coextension. This map splits for injective module sheaves.
Coextension preserves the abelian augmentation because it is a homotopy
equivalence between injective resolutions of an injective group of sections.
This argument needs no flatness of the coefficient ring over the integers.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

local notation "upN" => ComplexShape.up ℕ

variable {X : Scheme.{0}}

section Sections

variable (U : AffineHypercover X) (A : Type*) [Category* A] [Abelian A]

/-- Paper: Theorem 7.3.1, p. 16. The ordinary alternating cochain complex of
sections on the represented levels, in the original coefficient category. -/
@[expose] def sectionCochains : Sheaf X.smallEtaleTopology A ⥤ CochainComplex A ℕ :=
  sheafToPresheaf X.smallEtaleTopology A ⋙
    (Functor.whiskeringLeft _ _ _).obj (levels U).rightOp ⋙
    alternatingCofaceMapComplex A

variable {A}

/-- The cochains of a sheaf use its value on the whole level in each degree. -/
theorem sectionCochains_obj (F : Sheaf X.smallEtaleTopology A) :
    (sectionCochains U A).obj F =
      (alternatingCofaceMapComplex A).obj ((levels U).rightOp ⋙ F.obj) := rfl

/-- A coefficient morphism acts by its components on the levels. -/
theorem sectionCochains_map_f {F G : Sheaf X.smallEtaleTopology A} (a : F ⟶ G) (n : ℕ) :
    ((sectionCochains U A).map a).f n = a.hom.app (op ((levels U) _⦋n⦌)) := rfl

/-- Additivity allows application to a complex of coefficient sheaves. -/
instance sectionCochains_additive : (sectionCochains U A).Additive where
  map_add {_ _ _ _} := HomologicalComplex.hom_ext _ _ fun _ => rfl

private def toBase (T : X.Etale) : T ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk T.hom (Category.comp_id _)

private theorem restriction_comp (F : Sheaf X.smallEtaleTopology A)
    {T : X.Etale} (g : T ⟶ (levels U) _⦋0⦌) :
    F.obj.map (levelZeroToBase U).op ≫ F.obj.map g.op = F.obj.map (toBase T).op := by
  have e : g ≫ levelZeroToBase U = toBase T :=
    MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w g)
  rw [← F.obj.map_comp, ← op_comp, e]

open Preadditive in
private theorem closed_of_cofaces (D : CosimplicialObject A)
    {M : A} (a : M ⟶ D.obj ⦋0⦌) (b : M ⟶ D.obj ⦋1⦌)
    (e : ∀ i : Fin 2, a ≫ D.map (SimplexCategory.δ i) = b) :
    a ≫ ((alternatingCofaceMapComplex A).obj D).d 0 1 = 0 := by
  erw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d D 0,
    AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [CosimplicialObject.δ, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul]
  erw [comp_add, comp_neg, e 0, e 1, add_neg_cancel]

private theorem restriction_closed (F : Sheaf X.smallEtaleTopology A) :
    F.obj.map (levelZeroToBase U).op ≫ ((sectionCochains U A).obj F).d 0 1 = 0 :=
  closed_of_cofaces ((levels U).rightOp ⋙ F.obj) (F.obj.map (levelZeroToBase U).op)
    (F.obj.map (toBase ((levels U) _⦋1⦌)).op)
    (fun i => restriction_comp U F ((levels U).map (SimplexCategory.δ i).op))

/-- Paper: Theorem 7.3.1, p. 16. The augmentation from ordinary sections over
the identity étale object to the cochains of the hypercover. -/
def sectionAugmentation (F : Sheaf X.smallEtaleTopology A) :
    (CochainComplex.single₀ A).obj (F.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) ⟶
      (sectionCochains U A).obj F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨F.obj.map (levelZeroToBase U).op, restriction_closed U F⟩

/-- In degree zero the augmentation is restriction along the original structure map. -/
theorem sectionAugmentation_f_zero (F : Sheaf X.smallEtaleTopology A) :
    (sectionAugmentation U F).f 0 = F.obj.map (levelZeroToBase U).op :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- Every component in positive degree vanishes. -/
theorem sectionAugmentation_f_succ (F : Sheaf X.smallEtaleTopology A) (n : ℕ) :
    (sectionAugmentation U F).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X upN 0 _ _ (Nat.succ_ne_zero n)).eq_of_src _ _

/-- Change of coefficients commutes with the augmentation. -/
theorem sectionAugmentation_naturality {F G : Sheaf X.smallEtaleTopology A} (a : F ⟶ G) :
    (CochainComplex.single₀ A).map (a.hom.app (op (Scheme.Etale.mk (𝟙 X)))) ≫
      sectionAugmentation U G = sectionAugmentation U F ≫ (sectionCochains U A).map a := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    sectionAugmentation_f_zero, sectionAugmentation_f_zero, sectionCochains_map_f]
  exact (a.hom.naturality (levelZeroToBase U).op).symm

/-- The augmentation as a natural transformation in the sheaf. -/
@[expose] def sectionAugmentationNat (A : Type*) [Category* A] [Abelian A] :
    sheafToPresheaf X.smallEtaleTopology A ⋙
      (evaluation _ _).obj (op (Scheme.Etale.mk (𝟙 X))) ⋙ CochainComplex.single₀ A ⟶
    sectionCochains U A where
  app F := sectionAugmentation U F
  naturality _ _ a := sectionAugmentation_naturality U a

variable {U V : AffineHypercover X}

/-- A simplicial map over the base acts by pullback on cochains of sections. -/
@[expose] def sectionCochainsPrecomp (g : levels U ⟶ levels V)
    (F : Sheaf X.smallEtaleTopology A) :
    (sectionCochains V A).obj F ⟶ (sectionCochains U A).obj F :=
  (alternatingCofaceMapComplex A).map (Functor.whiskerRight g.rightOp F.obj)

/-- Pullback on cochains is the given restriction in every degree. -/
theorem sectionCochainsPrecomp_f (g : levels U ⟶ levels V)
    (F : Sheaf X.smallEtaleTopology A) (n : ℕ) :
    (sectionCochainsPrecomp g F).f n = F.obj.map (g.app (op ⦋n⦌)).op := rfl

/-- Pullback commutes with morphisms of coefficient sheaves. -/
theorem sectionCochainsPrecomp_naturality (g : levels U ⟶ levels V)
    {F G : Sheaf X.smallEtaleTopology A} (a : F ⟶ G) :
    (sectionCochains V A).map a ≫ sectionCochainsPrecomp g G =
      sectionCochainsPrecomp g F ≫ (sectionCochains U A).map a :=
  HomologicalComplex.hom_ext _ _ fun n => (a.hom.naturality (g.app (op ⦋n⦌)).op).symm

/-- The augmentation commutes with every level pullback, including the map
`levelsMap f hf` attached to a refinement of affine families. -/
theorem sectionAugmentation_precomp (g : levels U ⟶ levels V)
    (F : Sheaf X.smallEtaleTopology A) :
    sectionAugmentation V F ≫ sectionCochainsPrecomp g F = sectionAugmentation U F := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, sectionAugmentation_f_zero, sectionCochainsPrecomp_f,
    sectionAugmentation_f_zero]
  exact restriction_comp V F (g.app (op ⦋0⦌))

end Sections

section Comparison

variable (U : AffineHypercover X)

private theorem single_map_inv_zero {A D : Type*} [Category* A] [Category* D]
    [Abelian A] [Abelian D] (G : A ⥤ D) [G.Additive] (M : A) :
    ((HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app M).f 0 = 𝟙 (G.obj M) :=
  rfl

/-- The comparison with the Hom complex carries its augmentation to the
ordinary cochain map, after lifting the small groups of sections. -/
theorem freeAbelianSheafEpsNat_sectionAugmentation
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) :
    freeAbelianSheafEpsNat X.smallEtaleTopology (augmented U) F ≫
        (freeAbelianSheafHomCxIso U).hom.app F =
      (CochainComplex.single₀ _).map ((freeAbelianSheafSectionsIso U).hom.app F) ≫
        (HomologicalComplex.singleMapHomologicalComplex
          AddCommGrpCat.uliftFunctor.{1, 0} upN 0).inv.app
          (F.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) ≫
          (AddCommGrpCat.uliftFunctor.{1, 0}.mapHomologicalComplex upN).map
            (sectionAugmentation U F) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, freeAbelianSheafEpsNat_restriction, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero, single_map_inv_zero,
    Functor.mapHomologicalComplex_map_f, sectionAugmentation_f_zero,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom]
  erw [Category.id_comp]

/-- Paper: Theorem 7.3.1, p. 16. The augmentation for an injective abelian
sheaf is a quasi-isomorphism in the original universe of sections. -/
theorem quasiIso_sectionAugmentation_ab (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0})
    [Injective F] : QuasiIso (sectionAugmentation U F) := by
  have := quasiIso_freeAbelianSheafEpsNat U F
  have h : QuasiIso (freeAbelianSheafEpsNat X.smallEtaleTopology (augmented U) F ≫
      (freeAbelianSheafHomCxIso U).hom.app F) := by infer_instance
  erw [freeAbelianSheafEpsNat_sectionAugmentation, quasiIso_iff_comp_left,
    quasiIso_iff_comp_left] at h
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    AddCommGrpCat.uliftFunctor.{1, 0}).mp h

end Comparison

section Transfer

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{0}]

/-- Sheafification preserves monomorphisms, as does the left adjoint to
evaluation, which takes coproducts indexed by the small hom sets. -/
private theorem injective_sections (I : Sheaf J AddCommGrpCat.{0}) [Injective I]
    (T : Cᵒᵖ) : Injective (I.obj.obj T) := by
  have h : Injective I.obj :=
    (sheafificationAdjunction J AddCommGrpCat.{0}).map_injective I inferInstance
  have : (evaluationLeftAdjoint AddCommGrpCat.{0} T).PreservesMonomorphisms := by
    constructor
    intro A B f hf
    have (Y : Cᵒᵖ) : Mono (((evaluationLeftAdjoint AddCommGrpCat.{0} T).map f).app Y) := by
      let D := Discrete (T ⟶ Y)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := AddCommGrpCat.{0})).map g))
    exact NatTrans.mono_of_mono_app _
  exact (evaluationAdjunctionRight _ T).map_injective I.obj h

variable {A : Type*} [Category* A] [Abelian A]

/-- Compare with the trivial injective resolution. The resulting homotopy
equivalence survives application of any additive functor. -/
private theorem map_resolution {M : AddCommGrpCat.{0}} [Injective M]
    {K : CochainComplex AddCommGrpCat.{0} ℕ}
    (f : (CochainComplex.single₀ _).obj M ⟶ K) (hf : QuasiIso f)
    (hK : ∀ n, Injective (K.X n)) (G : AddCommGrpCat.{0} ⥤ A) [G.Additive] :
    QuasiIso ((G.mapHomologicalComplex upN).map f) := by
  let I : InjectiveResolution M := { cocomplex := K, ι := f, quasiIso := hf, injective := hK }
  have e := InjectiveResolution.homotopyEquiv_hom_ι (InjectiveResolution.self M) I
  erw [InjectiveResolution.self_ι, Category.id_comp] at e
  change QuasiIso ((G.mapHomologicalComplex upN).map I.ι)
  rw [← e]
  exact (G.mapHomotopyEquiv ((InjectiveResolution.self M).homotopyEquiv I)).quasiIso_hom

/-- The adjoint of the embedding into an injective abelian sheaf is monic
because the left adjoint is faithful. Injectivity of `F` then gives a splitting. -/
private theorem retract_coinduced [EnoughInjectives (Sheaf J AddCommGrpCat.{0})]
    {L : A ⥤ AddCommGrpCat.{0}} {G : AddCommGrpCat.{0} ⥤ A} (adj : L ⊣ G)
    [L.Faithful] [J.HasSheafCompose L] [J.HasSheafCompose G]
    (F : Sheaf J A) [Injective F] :
    ∃ I : Sheaf J AddCommGrpCat.{0}, Injective I ∧
      Nonempty (Retract F ((sheafCompose J G).obj I)) := by
  let P := (sheafCompose J L).obj F
  let I := Injective.under P
  let t : F.obj ⋙ L ⟶ I.obj := (Injective.ι P).hom
  have : Mono t := inferInstanceAs (Mono ((sheafToPresheaf J _).map (Injective.ι P)))
  let u : F ⟶ (sheafCompose J G).obj I :=
    ⟨(adj.whiskerRight Cᵒᵖ).homEquiv F.obj I.obj t⟩
  have : Mono u := by
    apply (sheafToPresheaf J A).mono_of_mono_map
    exact inferInstanceAs (Mono ((adj.whiskerRight Cᵒᵖ).homEquiv F.obj I.obj t))
  exact ⟨I, inferInstance, ⟨⟨u, Injective.factorThru (𝟙 F) u, Injective.comp_factorThru _ _⟩⟩⟩

end Transfer

section Postcompose

variable {A : Type*} [Category* A] [Abelian A] (G : AddCommGrpCat.{0} ⥤ A) [G.Additive]

variable (U : AffineHypercover X) (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{0})
    [X.smallEtaleTopology.HasSheafCompose G]

/-- Coextension commutes with alternating cochains by additivity. The components
of the comparison are identities, so it preserves the restriction map. -/
private def sectionCochainsIso :
    (G.mapHomologicalComplex upN).obj ((sectionCochains U AddCommGrpCat.{0}).obj I) ≅
      (sectionCochains U A).obj ((sheafCompose X.smallEtaleTopology G).obj I) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso G).app
    ((levels U).rightOp ⋙ I.obj)

private theorem sectionAugmentation_compose :
    sectionAugmentation U ((sheafCompose X.smallEtaleTopology G).obj I) =
      (HomologicalComplex.singleMapHomologicalComplex G upN 0).inv.app
          (I.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) ≫
        (G.mapHomologicalComplex upN).map (sectionAugmentation U I) ≫
          (sectionCochainsIso G U I).hom := by
  apply HomologicalComplex.from_single_hom_ext
  rw [sectionAugmentation_f_zero, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    single_map_inv_zero, Functor.mapHomologicalComplex_map_f, sectionAugmentation_f_zero]
  change G.map (I.obj.map (levelZeroToBase U).op) =
    𝟙 _ ≫ G.map (I.obj.map (levelZeroToBase U).op) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem quasiIso_sectionAugmentation_compose [Injective I] :
    QuasiIso (sectionAugmentation U ((sheafCompose X.smallEtaleTopology G).obj I)) := by
  have := injective_sections I (op (Scheme.Etale.mk (𝟙 X)))
  have h := map_resolution (sectionAugmentation U I) (quasiIso_sectionAugmentation_ab U I)
    (fun n => injective_sections I (op ((levels U) _⦋n⦌))) G
  erw [sectionAugmentation_compose, quasiIso_iff_comp_left, quasiIso_iff_comp_right]
  exact h

end Postcompose

section Modules

private theorem quasiIso_of_adjunction {A : Type*} [Category* A] [Abelian A]
    {L : A ⥤ AddCommGrpCat.{0}} {G : AddCommGrpCat.{0} ⥤ A} (adj : L ⊣ G)
    [L.Faithful] [X.smallEtaleTopology.HasSheafCompose L]
    [X.smallEtaleTopology.HasSheafCompose G]
    (U : AffineHypercover X) (F : Sheaf X.smallEtaleTopology A) [Injective F] :
    QuasiIso (sectionAugmentation U F) := by
  obtain ⟨I, hI, ⟨r⟩⟩ := retract_coinduced adj F
  have := adj.isRightAdjoint
  have := Functor.additive_of_preserves_binary_products G
  have : QuasiIso ((sectionAugmentationNat U A).app ((sheafCompose X.smallEtaleTopology G).obj I)) :=
    quasiIso_sectionAugmentation_compose G U I
  exact quasiIso_of_retractArrow ((sectionAugmentationNat U A).retractArrowApp r)

variable {B : Type} [CommRing B]

/-- Paper: Theorem 7.3.1, p. 16. For any small commutative coefficient ring,
the augmentation from sections over the base to ordinary alternating cochains
on the represented hypercover is a quasi-isomorphism on injective sheaves. -/
theorem quasiIso_sectionAugmentation (U : AffineHypercover X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) [Injective F] :
    QuasiIso (sectionAugmentation U F) := by
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{0} (algebraMap ℤ B)).comp
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence.toAdjunction
  exact quasiIso_of_adjunction adj U F

/-- Pullback along every map of levels over the base is a quasi-isomorphism
for injective coefficients. -/
theorem quasiIso_sectionCochainsPrecomp {U V : AffineHypercover X} (g : levels U ⟶ levels V)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) [Injective F] :
    QuasiIso (sectionCochainsPrecomp g F) := by
  have := quasiIso_sectionAugmentation V F
  rw [← quasiIso_iff_comp_left (sectionAugmentation V F), sectionAugmentation_precomp]
  exact quasiIso_sectionAugmentation U F

end Modules

end Masullo.ADII.Descent.EtaleNerve
