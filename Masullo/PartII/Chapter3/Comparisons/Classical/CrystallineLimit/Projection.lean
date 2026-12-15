module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
public import StacksFrontier.Homology.Perfect.Defs
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Perfect scalar extension and a single derived limit

ADIV v1, Theorem 5.3.1, pp. 30–31. Complete II.3.8.2.1, p. 208.
We use the tensor model and the section calculation of §4. To keep track of
the morphism, test its adjoint against maps into injective diagrams. This
also permits a second change of scalars which need not itself be perfect.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.DiagramLimit

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CochainComplex.DerivedExtensionScalars CoefficientReduction
attribute [local instance] HasDerivedCategory.standard
universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  (q : R →+* S)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "Uc" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation:max "Ec" r:arg => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars r) (ComplexShape.up ℤ)
local notation:max "adj" r:arg => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj r) (ComplexShape.up ℤ)

section

private def extensionAdj : scalarExtension q ⊣ (U q).mapDerivedCategory :=
  (totalDerivedExtensionScalars.{u,u,0} q).adjunction

private def transpose (X : CochainComplex (ModuleCat.{u} R) ℤ) (Y : CochainComplex (ModuleCat.{u} S) ℤ) :
    ((scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y) ≃ (Q.obj X ⟶ Q.obj ((Uc q).obj Y)) :=
  ((extensionAdj q).homEquiv _ _).trans ((U q).mapDerivedCategoryFactors.app Y).homToEquiv

variable {X Z : CochainComplex (ModuleCat.{u} R) ℤ} {Y : CochainComplex (ModuleCat.{u} S) ℤ}

private theorem transpose_left (p : Z ⟶ X) (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y) :
    transpose q Z Y ((scalarExtension q).map (Q.map p) ≫ g) =
      Q.map p ≫ transpose q X Y g := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]

private theorem transpose_right {Y' : CochainComplex (ModuleCat.{u} S) ℤ} (m : Y ⟶ Y')
    (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y) :
    transpose q X Y' (g ≫ Q.map m) = transpose q X Y g ≫ Q.map ((Uc q).map m) := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc]
  exact congrArg ((extensionAdj q).homEquiv _ _ g ≫ ·) ((U q).mapDerivedCategoryFactors.hom.naturality m)

private theorem transpose_comparison (m : (Ec q).obj X ⟶ Y) :
    transpose q X Y ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app X ≫ Q.map m) =
      Q.map ((adj q).homEquiv _ _ m) := by
  erw [transpose_right q m, Adjunction.homEquiv_unit, Q.map_comp]
  suffices transpose q X _ ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app X) =
      Q.map ((adj q).unit.app X) by
    erw [this]
  let L := totalDerivedExtensionScalars.{u,u,0} q
  have h := @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ _ _ _
    L.functor L.comparison L.isLeftDerived X
  change (L.adjunction.unit.app _ ≫ (U q).mapDerivedCategory.map (L.comparison.app X)) ≫
    (U q).mapDerivedCategoryFactors.hom.app _ = _
  erw [h, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end

variable {C : Type u} [SmallCategory C]

local notation:max "Ud" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (U r)
local notation:max "V" r:arg => Functor.mapHomologicalComplex (Ud r) (ComplexShape.up ℤ)

-- Sections for the projection to one point compute a single total limit.
private def point (_ : Type u) : Discrete PUnit.{u+1} := ⟨PUnit.unit⟩
local notation "pt" => point C
local notation "π" => Functor.obj (Functor.const C) pt
local notation:max "Γ" A:arg => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ (ModuleCat A)) pt)
local notation:max "L" A:arg => Functor.mapHomologicalComplex (Γ A) (ComplexShape.up ℤ)
local notation:max "ρ" r:arg => sectionRestriction π pt (U r)

section

private def limIso (A : Type u) [CommRing A] (J : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ) :
    (lim.mapHomologicalComplex (.up ℤ)).obj J ≅ (L A).obj J := by
  have h : IsInitial pt := IsInitial.ofUniqueHom
    (fun _ => Discrete.eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  let e : lim (C := ModuleCat.{u} A) ≅ (evaluation _ _).obj pt :=
    NatIso.ofComponents (fun F =>
      letI : IsIso (limit.π F pt) := (limit.isLimit F).isIso_π_app_of_isInitial pt h
      asIso (limit.π F pt)) (fun g => limMap_π g pt)
  exact (NatIso.mapHomologicalComplex
    ((π).ranCompLimIso.symm ≪≫ Functor.isoWhiskerLeft (π).ran e) (.up ℤ)).app J

private theorem replacement (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    [K.IsStrictlyGE 0] [∀ n, Injective (K.X n)] :
    ∃ (I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) (_ : I.IsKInjective) (b : (V q).obj K ⟶ I),
      QuasiIso b ∧ QuasiIso ((ρ q K).hom ≫ (L R).map b) := by
  let := diagram_injectives C R
  have : CochainComplex.IsStrictlyGE ((V q).obj K) 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (Ud q).map_isZero (K.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨I, b, hb, hi, hge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective ((V q).obj K) 0
  have := restriction_sections_quasiIso π pt (U q) K b
  exact ⟨I, CochainComplex.isKInjective_of_injective I 0, b, hb, quasiIso_comp _ _⟩

end

section

variable {X J : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
  {K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
  (u : X ⟶ J)
  (w : X ⟶ (((Functor.whiskeringRight C _ _).obj (ModuleCat.restrictScalars q)).mapHomologicalComplex
    (.up ℤ)).obj K)

/-- The adjoint comparison is induced by the span of augmented complexes
`J ← X → UK`. A test map out of UK need not be a quasi-isomorphism. -/
private def Induced (g : (scalarExtension q).obj (Q.obj ((L R).obj J)) ⟶ Q.obj ((L S).obj K)) :
    Prop :=
  ∀ {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} [I.IsKInjective]
    (a : J ⟶ I) (b : (V q).obj K ⟶ I), Homotopy (u ≫ a) (w ≫ b) →
      transpose q _ _ g ≫ Q.map ((ρ q K).hom ≫ (L R).map b) = Q.map ((L R).map a)

variable [K.IsStrictlyGE 0] [∀ n, Injective (K.X n)] [QuasiIso u]

private theorem induced_exists :
    ∃ g, Induced q u w g := by
  obtain ⟨I, hi, b, hb, hb'⟩ := replacement q K
  obtain ⟨a, ⟨ha⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso u (w ≫ b)).1
  let t := (ρ q K).hom ≫ (L R).map b
  refine ⟨(transpose q _ _).symm (Q.map ((L R).map a) ≫ inv (Q.map t)), ?_⟩
  intro M hM c d h
  obtain ⟨j, ⟨hj⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso b d).1
  have e : Homotopy (u ≫ a ≫ j) (u ≫ c) := by
    rw [← Category.assoc]
    exact (ha.compRight j).trans ((Homotopy.ofEq (Category.assoc w b j)).trans
      ((hj.compLeft w).trans h.symm))
  obtain ⟨hc⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso u e
  let := (Γ R).additive_of_preserves_binary_products
  have hd := Q_map_eq_of_homotopy _ ((Γ R).mapHomotopy hj)
  have he := Q_map_eq_of_homotopy _ ((Γ R).mapHomotopy hc)
  have ht : Q.map ((ρ q K).hom ≫ (L R).map d) = Q.map t ≫ Q.map ((L R).map j) := by
    rw [Q.map_comp, ← hd, ← Q.map_comp, ← Q.map_comp, (L R).map_comp, ← Category.assoc]
  rw [Equiv.apply_symm_apply, ht, Category.assoc, IsIso.inv_hom_id_assoc,
    ← Q.map_comp, ← (L R).map_comp, he]

private def inducedMap (u : X ⟶ J) [QuasiIso u] (w : X ⟶ (V q).obj K) :
    (scalarExtension q).obj (Q.obj ((L R).obj J)) ⟶ Q.obj ((L S).obj K) :=
  (induced_exists q u w).choose

private theorem inducedMap_spec : Induced q u w (inducedMap q u w) :=
  (induced_exists q u w).choose_spec

private theorem induced_unique
    {g g' : (scalarExtension q).obj (Q.obj ((L R).obj J)) ⟶ Q.obj ((L S).obj K)}
    (hg : Induced q u w g) (hg' : Induced q u w g') : g = g' := by
  obtain ⟨I, hi, b, hb, hb'⟩ := replacement q K
  obtain ⟨a, ⟨ha⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso u (w ≫ b)).1
  apply (transpose q _ _).injective
  exact (cancel_mono (Q.map ((ρ q K).hom ≫ (L R).map b))).mp
    ((hg a b ha).trans (hg' a b ha).symm)

end

section

-- Localizing F allows us to transport equations in D(R), including
-- equalities represented by homotopies on the chosen resolutions.
private theorem map_eq {A : Type*} [Category* A] [Abelian A]
    (F : CochainComplex A ℤ ⥤ CochainComplex A ℤ)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X Y : CochainComplex A ℤ} {a b : X ⟶ Y} (h : Q.map a = Q.map b) :
    Q.map (F.map a) = Q.map (F.map b) := by
  have hinv : (HomologicalComplex.quasiIso A (.up ℤ)).IsInvertedBy (F ⋙ Q) :=
    fun _ _ g hg => (isIso_Q_map_iff_quasiIso _ _).mpr (hf g hg)
  exact ((areEqualizedByLocalization_iff Q _ _ _).mpr h).map_eq_of_isInvertedBy _ hinv

variable {F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ}
  (θ : F ⟶ Ec q ⋙ Uc q)

private def action : Uc q ⋙ F ⟶ Uc q :=
  Functor.whiskerLeft (Uc q) θ ≫ Functor.whiskerRight (adj q).counit (Uc q)

private theorem action_mate {X : CochainComplex (ModuleCat.{u} R) ℤ}
    {Y : CochainComplex (ModuleCat.{u} S) ℤ} (m : (Ec q).obj X ⟶ Y) :
    F.map ((adj q).homEquiv _ _ m) ≫ (action q θ).app Y = θ.app X ≫ (Uc q).map m := by
  change _ ≫ θ.app _ ≫ _ = _
  rw [θ.naturality_assoc]
  change _ ≫ (Uc q).map ((Ec q).map _) ≫ (Uc q).map _ = _
  erw [← (Uc q).map_comp, ← (adj q).homEquiv_counit]
  exact congrArg (fun l => θ.app X ≫ (Uc q).map l) (((adj q).homEquiv _ _).symm_apply_apply m)

-- Detect isomorphisms by taking a K-flat representative of the adjoint.
-- Restriction reflects quasi-isomorphisms, and θ identifies the two
-- computations of extension on that representative.
private theorem tensor_test
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X I : CochainComplex (ModuleCat.{u} R) ℤ} {Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (a : X ⟶ I) (b : (Uc q).obj Y ⟶ I) [QuasiIso b] [QuasiIso (F.map b)]
    (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y)
    (hg : transpose q X Y g ≫ Q.map b = Q.map a)
    (ht : IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((action q θ).app Y))) :
    IsIso g := by
  obtain ⟨W, s, hs, r, hr⟩ := right_fac (transpose q X Y g)
  obtain ⟨Z, t, hz, _, ht', _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} W
  let p := t ≫ s
  let m := ((adj q).homEquiv Z Y).symm (t ≫ r)
  have hm : Q.map p ≫ transpose q X Y g = Q.map ((adj q).homEquiv Z Y m) := by
    unfold p m
    rw [Equiv.apply_symm_apply, Q.map_comp, hr, Category.assoc, IsIso.hom_inv_id_assoc, Q.map_comp]
  have := (isIso_Q_map_iff_quasiIso _ _).mp hs
  have hp : QuasiIso p := quasiIso_comp _ _
  have hsq := map_eq F hf (a := p ≫ a) (b := (adj q).homEquiv Z Y m ≫ b)
    (by rw [Q.map_comp, ← hg, ← Category.assoc, hm, Q.map_comp])
  have hpre := hf p hp
  have he := hθ Z hz
  have hi := (isIso_comp_left_iff (Q.map (F.map p)) _).mpr ht
  rw [← Category.assoc, ← Q.map_comp, ← F.map_comp, hsq, F.map_comp, Q.map_comp,
    Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, action_mate, Q.map_comp,
    isIso_comp_left_iff, isIso_Q_map_iff_quasiIso,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology] at hi
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have hfac : (scalarExtension q).map (Q.map p) ≫ g = D.comparison.app Z ≫ Q.map m := by
    apply (transpose q _ _).injective
    rw [transpose_left, hm]
    exact (transpose_comparison q m).symm
  have hδ := D.comparison_isIso_of_kFlat Z hz
  apply (isIso_comp_left_iff ((scalarExtension q).map (Q.map p)) _).mp
  rw [hfac]
  exact IsIso.comp_isIso' hδ ((isIso_Q_map_iff_quasiIso _ _).mpr hi)

end

section

variable {F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ}
  (θ : F ⟶ Ec q ⋙ Uc q)

private theorem model_at
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (hi : IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app X)) :
    QuasiIso (θ.app X) := by
  obtain ⟨Z, p, hz, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} X
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have := D.comparison_isIso_of_kFlat Z hz
  have he : IsIso (Q.map ((Ec q).map p)) := by
    apply (isIso_comp_left_iff (D.comparison.app Z) _).mp
    exact (D.comparison.naturality p) ▸
      (inferInstanceAs (IsIso (D.functor.map (Q.map p) ≫ D.comparison.app X)))
  have := (isIso_Q_map_iff_quasiIso _ _).mp he
  have := hθ Z hz
  have := hf p hp
  rw [← quasiIso_iff_comp_left (F.map p)]
  rw [θ.naturality]
  exact quasiIso_comp _ ((Uc q).map ((Ec q).map p))

private theorem vertex
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X J I : CochainComplex (ModuleCat.{u} R) ℤ} {K : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : X ⟶ J) [QuasiIso u] (v : (Ec q).obj X ⟶ K) [QuasiIso v]
    (a : J ⟶ I) (b : (Uc q).obj K ⟶ I) [QuasiIso b]
    (ha : Homotopy (u ≫ a) ((adj q).homEquiv X K v ≫ b))
    (hX : QuasiIso (θ.app X)) (φ : F.obj I ⟶ I)
    (hφ : Homotopy (F.map b ≫ φ) ((action q θ).app K ≫ b)) :
    QuasiIso (F.map a ≫ φ) := by
  have := hf u inferInstance
  have e := map_eq F hf (Q_map_eq_of_homotopy _ ha)
  rw [F.map_comp, F.map_comp] at e
  rw [← quasiIso_iff_comp_left (F.map u)]
  rw [← isIso_Q_map_iff_quasiIso, ← Category.assoc, Q.map_comp, e, ← Q.map_comp,
    Category.assoc, Q.map_comp, Q_map_eq_of_homotopy _ hφ, ← Q.map_comp, ← Category.assoc,
    action_mate]
  infer_instance

end

local notation:max "E" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (ModuleCat.extendScalars r)
local notation:max "Ed" r:arg => Functor.mapHomologicalComplex (E r) (ComplexShape.up ℤ)
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

section

private def unit (X : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    X ⟶ (V q).obj ((Ed q).obj X) :=
  (((ModuleCat.extendRestrictScalarsAdj q).whiskerRight C).mapHomologicalComplex
    (.up ℤ)).unit.app X

private theorem induced_iso
    (hp : letI := q.toModule; StacksDraft.Perfect.IsPerfectModule (R := R) S)
    {X J : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    {K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)] [K.IsStrictlyGE 0] [∀ n, Injective (K.X n)]
    (u : X ⟶ J) [QuasiIso u] (v : (Ed q).obj X ⟶ K) [QuasiIso v]
    (hi : ∀ i, IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app (X.asFunctor.obj i))) :
    IsIso (inducedMap q u (unit q X ≫ (V q).map v)) := by
  obtain ⟨F, θ, hf, hθ, hl, hj⟩ := perfect_tensor_model q hp
  obtain ⟨I, hI, b, hb, hb'⟩ := replacement q K
  let w := unit q X ≫ (V q).map v
  obtain ⟨a, ⟨ha⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso u (w ≫ b)).1
  have := hf _ hb'
  apply tensor_test q θ hf hθ _ _ _ (inducedMap_spec q u w a b ha)
  have := hl (StructuredArrow pt π)
  have := hj J
  refine section_action_iso F (U q) π pt (action q θ) hf K a b ?_
  intro i φ hφ
  have hu : QuasiIso (((asD).map u).app i) := (HomologicalComplex.quasiIso_iff_evaluation u).mp inferInstance i
  have hv : QuasiIso (((asD).map v).app i) := (HomologicalComplex.quasiIso_iff_evaluation v).mp inferInstance i
  have hbi : QuasiIso (((asD).map b).app i) := (HomologicalComplex.quasiIso_iff_evaluation b).mp hb i
  exact @vertex R S _ _ q F θ hf (X.asFunctor.obj i) (J.asFunctor.obj i)
    (I.asFunctor.obj i) (K.asFunctor.obj i) (((asD).map u).app i) hu
    (((asD).map v).app i) hv (((asD).map a).app i) (((asD).map b).app i) hbi
    (((evaluation _ _).obj i).mapHomotopy ha) (model_at q θ hf hθ _ (hi i)) φ hφ

end

section

variable (P : C ⥤ ModuleCat.{u} R) (J : InjectiveResolution P)
  (K : InjectiveResolution (P ⋙ ModuleCat.extendScalars q))

private def augmentation :
    (Ed q).obj ((CochainComplex.singleFunctor _ 0).obj P) ⟶ K.cochainComplex :=
  (HomologicalComplex.singleMapHomologicalComplex (E q) (.up ℤ) 0).hom.app P ≫ K.ι'

private theorem augmentation_quasi : QuasiIso (augmentation q P K) := by
  unfold augmentation
  infer_instance

/-- Extension of scalars on the derived limit, induced by the ordinary
unit on the diagram. Both derived limits use the supplied resolutions. -/
public def comparison :
    (scalarExtension q).obj (Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex)) ⟶
      Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex) :=
  (scalarExtension q).map (Q.map (limIso R J.cochainComplex).hom) ≫
    inducedMap q J.ι' (unit q _ ≫ (V q).map (augmentation q P K)) ≫
      Q.map (limIso S K.cochainComplex).inv

/-- A perfect algebra commutes with this derived limit if derived extension
agrees with ordinary extension at every vertex of the diagram. -/
public theorem comparison_isIso
    (hp : letI := q.toModule; StacksDraft.Perfect.IsPerfectModule (R := R) S)
    (hi : ∀ i, IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (P.obj i)))) :
    IsIso (comparison q P J K) := by
  have := augmentation_quasi q P K
  have h := induced_iso q hp J.ι' (augmentation q P K) (fun i => by
    let H := (evaluation C (ModuleCat.{u} R)).obj i
    let e := (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).app P
    exact (NatTrans.isIso_app_iff_of_iso (totalDerivedExtensionScalars.{u,u,0} q).comparison e).mpr
      (hi i))
  unfold comparison
  infer_instance

end

section Transitivity

-- Identify the transpose of a composite with the composite of the
-- transposes under the very transitivity isomorphism used for the source.

variable (s : S →+* T)

-- Work with actual complexes at both ends of the derived morphisms.
-- Restricting twice is then strictly functorial on chain maps.
private def restrict {Y Z : CochainComplex (ModuleCat.{u} S) ℤ} (g : Q.obj Y ⟶ Q.obj Z) :
    Q.obj ((Uc q).obj Y) ⟶ Q.obj ((Uc q).obj Z) :=
  (U q).mapDerivedCategoryFactors.inv.app Y ≫ (U q).mapDerivedCategory.map g ≫
    (U q).mapDerivedCategoryFactors.hom.app Z

private theorem restrict_comp {X Y Z : CochainComplex (ModuleCat.{u} S) ℤ}
    (g : Q.obj X ⟶ Q.obj Y) (h : Q.obj Y ⟶ Q.obj Z) :
    restrict q (g ≫ h) = restrict q g ≫ restrict q h := by
  unfold restrict
  rw [Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem restrict_map {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (m : X ⟶ Y) :
    restrict q (Q.map m) = Q.map ((Uc q).map m) := by
  unfold restrict
  erw [(U q).mapDerivedCategoryFactors.hom.naturality m, Iso.inv_hom_id_app_assoc]
  rfl

private theorem restrict_twice {X Y : CochainComplex (ModuleCat.{u} T) ℤ}
    (g : Q.obj X ⟶ Q.obj Y) :
    restrict (s.comp q) g = restrict q (restrict s g) := by
  obtain ⟨Z, p, hp, m, h⟩ := right_fac g
  have := (isIso_Q_map_iff_quasiIso _ _).mp hp
  have hm : Q.map p ≫ g = Q.map m := by rw [h, IsIso.hom_inv_id_assoc]
  have e (A : Type u) [CommRing A] (r : A →+* T) :
      Q.map ((Uc r).map p) ≫ restrict r g = Q.map ((Uc r).map m) := by
    rw [← restrict_map, ← restrict_comp, hm, restrict_map]
  apply (cancel_epi (Q.map ((Uc (s.comp q)).map p))).mp
  rw [e]
  change Q.map ((Uc q).map ((Uc s).map m)) =
    Q.map ((Uc q).map ((Uc s).map p)) ≫ restrict q (restrict s g)
  rw [← restrict_map q ((Uc s).map p), ← restrict_comp, e, restrict_map]

private theorem transpose_post {X : CochainComplex (ModuleCat.{u} R) ℤ}
    {Y Z : CochainComplex (ModuleCat.{u} S) ℤ}
    (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y) (h : Q.obj Y ⟶ Q.obj Z) :
    transpose q X Z (g ≫ h) = transpose q X Y g ≫ restrict q h := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk, restrict]
  rw [Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc]
  erw [Iso.hom_inv_id_app_assoc (U q).mapDerivedCategoryFactors Y]
  rfl

private theorem transpose_pre {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    {Z : CochainComplex (ModuleCat.{u} S) ℤ}
    (g : Q.obj X ⟶ Q.obj Y) (h : (scalarExtension q).obj (Q.obj Y) ⟶ Q.obj Z) :
    transpose q X Z ((scalarExtension q).map g ≫ h) = g ≫ transpose q Y Z h := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]

private def δ (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (scalarExtension q).obj (Q.obj X) ⟶ Q.obj ((Ec q).obj X) :=
  (totalDerivedExtensionScalars.{u,u,0} q).comparison.app X

private def compIso : scalarExtension q ⋙ scalarExtension s ≅ scalarExtension (s.comp q) :=
  totalDerivedExtensionScalarsComp.{u,0} q s

private theorem transpose_delta (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    transpose q X _ (δ q X) = Q.map ((adj q).unit.app X) := by
  have h := transpose_comparison q (X := X) (𝟙 _)
  erw [Q.map_id, Category.comp_id, Adjunction.homEquiv_unit, (Uc q).map_id, Category.comp_id] at h
  exact h

private theorem transpose_split (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    transpose (s.comp q) X _ ((compIso q s).inv.app (Q.obj X) ≫
      (scalarExtension s).map (δ q X) ≫ δ s ((Ec q).obj X)) =
    Q.map ((adj q).unit.app X) ≫ Q.map ((Uc q).map ((adj s).unit.app ((Ec q).obj X))) := by
  let e := (NatIso.mapHomologicalComplex
    (ModuleCat.extendScalarsComp.{u,u} q s) (.up ℤ)).app X
  have h : (scalarExtension s).map (δ q X) ≫ δ s ((Ec q).obj X) ≫ Q.map e.inv =
      (compIso q s).hom.app (Q.obj X) ≫ δ (s.comp q) X :=
    totalDerivedExtensionScalarsComp_comparison.{u,0} q s X
  have he : (compIso q s).inv.app (Q.obj X) ≫ (scalarExtension s).map (δ q X) ≫ δ s ((Ec q).obj X) =
      δ (s.comp q) X ≫ Q.map e.hom := by
    apply (cancel_mono (Q.map e.inv)).mp
    rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_app_assoc,
      Category.assoc, ← Q.map_comp, Iso.hom_inv_id, Q.map_id, Category.comp_id]
  rw [he, transpose_post, transpose_delta, restrict_map, ← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  ext i : 1
  exact ModuleCat.homEquiv_extendScalarsComp q s (X.X i)

variable {X : CochainComplex (ModuleCat.{u} R) ℤ} {Y : CochainComplex (ModuleCat.{u} S) ℤ}
  {Z : CochainComplex (ModuleCat.{u} T) ℤ}

private theorem transpose_flat (hX : CochainComplex.KFlat.{u,u} X)
    (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y)
    (h : (scalarExtension s).obj (Q.obj Y) ⟶ Q.obj Z) :
    transpose (s.comp q) X Z ((compIso q s).inv.app (Q.obj X) ≫ (scalarExtension s).map g ≫ h) =
      transpose q X Y g ≫ restrict q (transpose s Y Z h) := by
  have hq : IsIso (δ q X) :=
    (totalDerivedExtensionScalars.{u,u,0} q).comparison_isIso_of_kFlat X hX
  have hs : IsIso (δ s ((Ec q).obj X)) :=
    (totalDerivedExtensionScalars.{u,u,0} s).comparison_isIso_of_kFlat _
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u,u,0} q X hX)
  obtain ⟨r, rfl⟩ : ∃ r, g = δ q X ≫ r := ⟨inv (δ q X) ≫ g, (IsIso.hom_inv_id_assoc _ _).symm⟩
  obtain ⟨t, ht⟩ : ∃ t, (scalarExtension s).map r ≫ h = δ s ((Ec q).obj X) ≫ t :=
    ⟨inv (δ s ((Ec q).obj X)) ≫ _, (IsIso.hom_inv_id_assoc _ _).symm⟩
  rw [transpose_post q, transpose_delta, Category.assoc (Q.map _), ← restrict_comp,
    ← transpose_pre s, (scalarExtension s).map_comp, Category.assoc _ _ h, ht,
    ← Category.assoc _ _ t, ← Category.assoc _ _ t, transpose_post (s.comp q), transpose_split,
    transpose_post s, transpose_delta, restrict_comp, restrict_map, restrict_twice]
  exact Category.assoc _ _ _

private theorem transpose_comp
    (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y)
    (h : (scalarExtension s).obj (Q.obj Y) ⟶ Q.obj Z) :
    transpose (s.comp q) X Z ((compIso q s).inv.app (Q.obj X) ≫ (scalarExtension s).map g ≫ h) =
      transpose q X Y g ≫ restrict q (transpose s Y Z h) := by
  obtain ⟨W, p, hw, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} X
  apply (cancel_epi (Q.map p)).mp
  rw [← transpose_left, ← Category.assoc, (compIso q s).inv.naturality, Category.assoc]
  erw [← Category.assoc (Q.map p) (transpose q X Y g), ← transpose_left q p]
  dsimp only [Functor.comp_map]
  rw [← Category.assoc ((scalarExtension s).map _), ← (scalarExtension s).map_comp]
  exact transpose_flat q s hw _ h

end Transitivity

section Restriction

variable (s : S →+* T)

private theorem restriction_natural {K K' : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    (a : K ⟶ K') :
    (Uc q).map ((L S).map a) ≫ (ρ q K').hom = (ρ q K).hom ≫ (L R).map ((V q).map a) := by
  ext n : 1
  exact NatTrans.congr_app ((Functor.ranCompIsoOfPreserves (U q) π).hom.naturality (a.f n)) pt

private theorem restriction_comp (M : C ⥤ ModuleCat.{u} T) :
    (Functor.ranCompIsoOfPreserves (U (s.comp q)) π).hom.app M =
      Functor.whiskerRight ((Functor.ranCompIsoOfPreserves (U s) π).hom.app M) (U q) ≫
        (Functor.ranCompIsoOfPreserves (U q) π).hom.app (M ⋙ U s) := by
  apply Functor.hom_ext_of_isRightKanExtension
    ((π).rightKanExtension (M ⋙ U (s.comp q))) ((π).rightKanExtensionCounit (M ⋙ U (s.comp q)))
  refine NatTrans.ext (funext fun i => ?_)
  simp only [NatTrans.comp_app]
  erw [Category.assoc, Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U (s.comp q)) M π,
    Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U q) (M ⋙ U s) π]
  exact congrArg (U q).map
    (Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U s) M π i).symm

private theorem restriction_twice (H : CochainComplex (C ⥤ ModuleCat.{u} T) ℤ) :
    (ρ (s.comp q) H).hom =
      (Uc q).map (ρ s H).hom ≫ (ρ q ((V s).obj H)).hom := by
  ext n : 1
  exact NatTrans.congr_app (restriction_comp q s (H.X n)) pt

end Restriction

section Composition

variable (s : S →+* T)
  {X J I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
  {Y K M : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
  {H : CochainComplex (C ⥤ ModuleCat.{u} T) ℤ}

private theorem restriction_factor (a : K ⟶ M) (c : (V q).obj M ⟶ I) :
    Q.map ((ρ q K).hom ≫ (L R).map ((V q).map a ≫ c)) =
      restrict q (Q.map ((L S).map a)) ≫ Q.map ((ρ q M).hom ≫ (L R).map c) := by
  rw [restrict_map, ← Q.map_comp, ← Category.assoc, restriction_natural q a,
    Category.assoc, (L R).map_comp]

-- Factor the test against a restricted injective replacement at the
-- intermediate stage. Restriction of scalars and the sections comparison
-- are compatible with this factorization.
private theorem test_comp (a : K ⟶ M) (b : (V s).obj H ⟶ M) (c : (V q).obj M ⟶ I)
    (d : (V (s.comp q)).obj H ⟶ I) (hc : Homotopy ((V q).map b ≫ c) d)
    (g : Q.obj ((L S).obj K) ⟶ Q.obj ((Uc s).obj ((L T).obj H)))
    (hg : g ≫ Q.map ((ρ s H).hom ≫ (L S).map b) = Q.map ((L S).map a)) :
    restrict q g ≫ Q.map ((ρ (s.comp q) H).hom ≫ (L R).map d) =
      Q.map ((ρ q K).hom ≫ (L R).map ((V q).map a ≫ c)) := by
  let := (Γ R).additive_of_preserves_binary_products
  have e := Q_map_eq_of_homotopy _ ((Γ R).mapHomotopy hc)
  have eq : Q.map ((ρ (s.comp q) H).hom ≫ (L R).map d) =
      restrict q (Q.map ((ρ s H).hom ≫ (L S).map b)) ≫ Q.map ((ρ q M).hom ≫ (L R).map c) := by
    erw [Q.map_comp, ← e, restriction_twice q s, Q.map_comp, Category.assoc,
      ← Q.map_comp (ρ q _).hom, restriction_factor q b c,
      ← restrict_map q (ρ s H).hom, ← Category.assoc, ← restrict_comp, ← Q.map_comp]
    rfl
  erw [eq, ← Category.assoc, ← restrict_comp, hg, restriction_factor q a c]

private def test_homotopy (u : X ⟶ J) (v : Y ⟶ K)
    (w : X ⟶ (V q).obj Y) (z : Y ⟶ (V s).obj H)
    (a : K ⟶ M) (b : (V s).obj H ⟶ M) (c : (V q).obj M ⟶ I)
    (d : (V (s.comp q)).obj H ⟶ I) (j : J ⟶ I)
    (ha : Homotopy (v ≫ a) (z ≫ b)) (hc : Homotopy ((V q).map b ≫ c) d)
    (hj : Homotopy (u ≫ j) ((w ≫ (V q).map z) ≫ d)) :
    Homotopy (u ≫ j) ((w ≫ (V q).map v) ≫ (V q).map a ≫ c) := by
  refine hj.trans (Homotopy.symm ?_)
  have h := (Ud q).mapHomotopy ha
  rw [(V q).map_comp, (V q).map_comp] at h
  erw [Category.assoc, ← Category.assoc ((V q).map v), Category.assoc w ((V q).map z)]
  exact ((h.compRight c).trans ((Homotopy.ofEq (Category.assoc _ _ _)).trans
    (hc.compLeft ((V q).map z)))).compLeft w

private theorem induced_comp [K.IsStrictlyGE 0] [∀ n, Injective (K.X n)]
    [H.IsStrictlyGE 0] [∀ n, Injective (H.X n)]
    (u : X ⟶ J) [QuasiIso u] (v : Y ⟶ K) [QuasiIso v]
    (w : X ⟶ (V q).obj Y) (z : Y ⟶ (V s).obj H) :
    (scalarExtension s).map (inducedMap q u (w ≫ (V q).map v)) ≫ inducedMap s v z =
      (compIso q s).hom.app (Q.obj ((L R).obj J)) ≫
        inducedMap (s.comp q) u (K := H) (w ≫ (V q).map z) := by
  apply (cancel_epi ((compIso q s).inv.app (Q.obj ((L R).obj J)))).mp
  erw [Iso.inv_hom_id_app_assoc]
  refine induced_unique (s.comp q) u _ ?_ (inducedMap_spec _ _ _)
  intro I hI j d hj
  obtain ⟨M, hM, b, hb, _⟩ := replacement s H
  obtain ⟨a, ⟨ha⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso v (z ≫ b)).1
  have hbr : QuasiIso ((V q).map b) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    have hi := (HomologicalComplex.quasiIso_iff_evaluation b).mp hb i
    exact inferInstanceAs (QuasiIso ((Uc q).map
      ((((evaluation _ _).obj i).mapHomologicalComplex _).map b)))
  obtain ⟨c, ⟨hc⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso ((V q).map b) d).1
  have he := test_comp q s a b c d hc _ (inducedMap_spec s v z a b ha)
  erw [transpose_comp q s, Category.assoc, he]
  exact inducedMap_spec q u _ j _ (test_homotopy q s u v w z a b c d j ha hc hj)

end Composition

section

private theorem transport {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {F : A ⥤ B} {G : B ⥤ D} {L' : A ⥤ D} (e : F ⋙ G ≅ L')
    {X X' : A} {Y Y' : B} {Z Z' : D}
    (x : X' ⟶ X) (y : Y' ≅ Y) (z : Z ⟶ Z')
    (g : F.obj X ⟶ Y) (h : G.obj Y ⟶ Z) (k : L'.obj X ⟶ Z)
    (he : G.map g ≫ h = e.hom.app X ≫ k) :
    G.map (F.map x ≫ g ≫ y.inv) ≫ G.map y.hom ≫ h ≫ z =
      e.hom.app X' ≫ L'.map x ≫ k ≫ z := by
  rw [G.map_comp, G.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (G.map y.inv), ← G.map_comp, Iso.inv_hom_id, G.map_id,
    Category.id_comp, ← Category.assoc _ h z, he, Category.assoc]
  exact e.hom.naturality_assoc x _

end

section Transition

variable (s : S →+* T)
  (P : C ⥤ ModuleCat.{u} R) (J : InjectiveResolution P)
  (K : InjectiveResolution (P ⋙ ModuleCat.extendScalars q))
  (H : InjectiveResolution (P ⋙ ModuleCat.extendScalars (s.comp q)))

-- Transpose the composite unit under q. On ordinary modules this sends
-- a tensor x ⊗ y to s(x) ⊗ y.
private def changeMap :
    (Ed q).obj ((CochainComplex.singleFunctor _ 0).obj P) ⟶ (V s).obj H.cochainComplex :=
  let a := ((ModuleCat.extendRestrictScalarsAdj q).whiskerRight C).mapHomologicalComplex (.up ℤ)
  (a.homEquiv _ _).symm (unit (s.comp q) _ ≫ (V (s.comp q)).map (augmentation (s.comp q) P H))

private theorem unit_changeMap :
    unit q _ ≫ (V q).map (changeMap q s P H) =
      unit (s.comp q) _ ≫ (V (s.comp q)).map (augmentation (s.comp q) P H) := by
  let a := ((ModuleCat.extendRestrictScalarsAdj q).whiskerRight C).mapHomologicalComplex (.up ℤ)
  exact (a.homEquiv _ ((V s).obj H.cochainComplex)).apply_symm_apply _

/-- Further derived scalar extension on limits, induced by the ordinary
change of coefficients on the diagram. It is defined without perfectness
or a choice of resolution over the original ring. -/
public def transition :
    (scalarExtension s).obj (Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex)) ⟶
      Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj H.cochainComplex) :=
  letI := augmentation_quasi q P K
  (scalarExtension s).map (Q.map (limIso S K.cochainComplex).hom) ≫
    inducedMap s (augmentation q P K) (changeMap q s P H) ≫
      Q.map (limIso T H.cochainComplex).inv

/-- The canonical maps on ordinary diagram models commute with derived
transitivity, for any three resolutions and any two ring homomorphisms. -/
public theorem comparison_transition :
    (scalarExtension s).map (comparison q P J K) ≫ transition q s P K H =
      (totalDerivedExtensionScalarsComp.{u,0} q s).hom.app
        (Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj J.cochainComplex)) ≫
      comparison (s.comp q) P J H := by
  have := augmentation_quasi q P K
  have h := induced_comp q s J.ι' (augmentation q P K) (unit q _) (changeMap q s P H)
  let e := compIso q s
  let y := Q.mapIso (limIso S K.cochainComplex)
  let k := inducedMap (s.comp q) J.ι' (K := H.cochainComplex)
  have eq := congrArg k (unit_changeMap q s P H)
  exact transport e (Q.map (limIso R J.cochainComplex).hom) y
    (Q.map (limIso T H.cochainComplex).inv) _ _ _ (h.trans (congrArg (_ ≫ ·) eq))

end Transition

end Masullo.ADIV.PrimeComparison.DiagramLimit
