module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels.Transitions
public import StacksFrontier.Homology.Perfect.Defs
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Semilinear maps on sections of diagrams

ADIV v1, Theorem 5.3.1, pp. 30–31. Complete II.3.8.2.1, p. 208.
A quotient of PD envelopes gives a map of diagrams over a change of
rings. We need its map on derived sections even when the quotient ring
is not perfect over the preceding one. We resolve the restricted diagram
again, using acyclicity from §4, and compose these maps before passing
to the adjoint. The resulting transition needs no presentation of the
diagram as an extension of scalars.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits DerivedCategory CoefficientReduction
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {C : Type u} [SmallCategory C] (q : R →+* S) (s : S →+* T)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "Uc" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation:max "Ud" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (U r)
local notation:max "V" r:arg => Functor.mapHomologicalComplex (Ud r) (ComplexShape.up ℤ)
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "fac" r:arg => Functor.mapDerivedCategoryFactors (U r)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "limC" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

-- Compute the limit by the right Kan extension to a point, so that the
-- acyclicity and action lemmas for sections over opens apply directly.
private def basePoint (_ : Type u) : Discrete PUnit.{u+1} := ⟨PUnit.unit⟩
local notation "pt" => basePoint C
local notation "π" => Functor.obj (Functor.const C) pt
local notation:max "Γ" A:arg => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ (ModuleCat A)) pt)
local notation:max "L" A:arg => Functor.mapHomologicalComplex (Γ A) (ComplexShape.up ℤ)
local notation:max "ρ" r:arg => sectionRestriction π pt (U r)

section Resolutions

variable {P : C ⥤ ModuleCat.{u} R} {M : C ⥤ ModuleCat.{u} S} {N : C ⥤ ModuleCat.{u} T}
  (f : P ⟶ M ⋙ ModuleCat.restrictScalars q)
  (J : InjectiveResolution P) (K : InjectiveResolution M)

private def onSingle :
    (single).obj P ⟶ (V q).obj ((single).obj M) :=
  (single).map f ≫ (HomologicalComplex.singleMapHomologicalComplex (Ud q) (.up ℤ) 0).inv.app M

private def augment : (single).obj P ⟶ (V q).obj K.cochainComplex :=
  onSingle q f ≫ (V q).map K.ι'

private theorem augment_comp (g : M ⟶ N ⋙ U s) (H : InjectiveResolution N) :
    augment (s.comp q) (f ≫ Functor.whiskerRight g (U q)) H =
      onSingle q f ≫ (V q).map (augment s g H) := by
  let e := HomologicalComplex.singleMapHomologicalComplex (Ud q) (.up ℤ) 0
  have h := e.inv.naturality g
  dsimp only [Functor.comp_map] at h
  have h' := HomologicalComplex.singleMapHomologicalComplex_comp_inv_app
    (Ud s) (Ud q) (.up ℤ) 0 N
  unfold augment onSingle
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% h, reassoc_of% h', Functor.map_comp, Category.assoc]

private def test {Y : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (b : (V q).obj Y ⟶ I) :
    (Uc q).obj ((L S).obj Y) ⟶ (L R).obj I :=
  (ρ q Y).hom ≫ (L R).map b

private theorem resolveRestriction (Y : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    [Y.IsStrictlyGE 0] [∀ n, Injective (Y.X n)] :
    ∃ (I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) (_ : I.IsStrictlyGE 0) (_ : ∀ i, Injective (I.X i))
      (b : (V q).obj Y ⟶ I), QuasiIso b ∧ QuasiIso (test q b) := by
  let := diagram_injectives C R
  have : CochainComplex.IsStrictlyGE ((V q).obj Y) 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (Ud q).map_isZero (Y.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨I, b, hb, hi, hge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective ((V q).obj Y) 0
  have := restriction_sections_quasiIso π pt (U q) Y b
  exact ⟨I, hge, hi, b, hb, quasiIso_comp (ρ q Y).hom ((L R).map b)⟩

-- A roof computing the map on sections. Only the restricted target needs
-- another resolution. This permits the two endpoint resolutions to be arbitrary.
private theorem roof :
    ∃ (I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) (_ : I.IsKInjective)
      (a : J.cochainComplex ⟶ I) (b : (V q).obj K.cochainComplex ⟶ I),
      QuasiIso b ∧ QuasiIso (test q b) ∧
      Nonempty (Homotopy (J.ι' ≫ a) (augment q f K ≫ b)) := by
  obtain ⟨I, hge, hi, b, hb, hb'⟩ := resolveRestriction q K.cochainComplex
  have hI := CochainComplex.isKInjective_of_injective I 0
  obtain ⟨a, ha⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso J.ι' (augment q f K ≫ b)).1
  exact ⟨I, hI, a, b, hb, hb', ha⟩

private def Represents (t : Q.obj ((L R).obj J.cochainComplex) ⟶
    Q.obj ((Uc q).obj ((L S).obj K.cochainComplex))) : Prop :=
  ∀ {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} [I.IsKInjective]
    (a : J.cochainComplex ⟶ I) (b : (V q).obj K.cochainComplex ⟶ I),
    Homotopy (J.ι' ≫ a) (augment q f K ≫ b) →
      t ≫ Q.map (test q b) = Q.map ((L R).map a)

-- Test against any map into a K-injective complex, including maps
-- obtained by restricting a second change of coefficients.
private theorem exists_map : ∃ t, Represents q f J K t := by
  obtain ⟨_, _, c, t, ht, ht', ⟨hc⟩⟩ := roof q f J K
  refine ⟨Q.map ((L R).map c) ≫ inv (Q.map (test q t)), ?_⟩
  intro I hI a b h
  obtain ⟨j, ⟨hj⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso t b).1
  have he : Homotopy (J.ι' ≫ c ≫ j) (J.ι' ≫ a) := by
    rw [← Category.assoc]
    exact (hc.compRight j).trans ((Homotopy.ofEq (Category.assoc _ _ _)).trans
      ((hj.compLeft _).trans h.symm))
  obtain ⟨ha⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso J.ι' he
  let := (Γ R).additive_of_preserves_binary_products
  have eq : Q.map (test q b) =
      Q.map (test q t) ≫ Q.map ((L R).map j) := by
    unfold test
    rw [Q.map_comp, ← Q_map_eq_of_homotopy _ ((Γ R).mapHomotopy hj), (L R).map_comp,
      Q.map_comp, Q.map_comp, Category.assoc]
  rw [eq, Category.assoc, IsIso.inv_hom_id_assoc, ← Q.map_comp, ← (L R).map_comp]
  exact Q_map_eq_of_homotopy _ ((Γ R).mapHomotopy ha)

private def onSections :
    Q.obj ((L R).obj J.cochainComplex) ⟶ Q.obj ((Uc q).obj ((L S).obj K.cochainComplex)) :=
  (exists_map q f J K).choose

private theorem onSections_fac : Represents q f J K (onSections q f J K) :=
  (exists_map q f J K).choose_spec

end Resolutions

section Composition

-- Work with actual complexes at the endpoints. This makes the two
-- restrictions along a composite agree degreewise.
private def resMap {X Y : CochainComplex (ModuleCat.{u} S) ℤ} (g : Q.obj X ⟶ Q.obj Y) :
    Q.obj ((Uc q).obj X) ⟶ Q.obj ((Uc q).obj Y) :=
  (fac q).inv.app X ≫ (res q).map g ≫ (fac q).hom.app Y

private theorem resMap_cancel {X Y Z : CochainComplex (ModuleCat.{u} S) ℤ}
    (g : Q.obj X ⟶ Q.obj Y) (t : Y ⟶ Z) (a : X ⟶ Z) (h : g ≫ Q.map t = Q.map a) :
    resMap q g ≫ Q.map ((Uc q).map t) = Q.map ((Uc q).map a) := by
  unfold resMap
  erw [Category.assoc, Category.assoc, ← (fac q).hom.naturality t, ← Functor.map_comp_assoc,
    h, (fac q).hom.naturality a, Iso.inv_hom_id_app_assoc]
  rfl

private theorem restriction_naturality {Y Z : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    (a : Y ⟶ Z) :
    (Uc q).map ((L S).map a) ≫ (ρ q Z).hom = (ρ q Y).hom ≫ (L R).map ((V q).map a) := by
  ext n : 1
  exact NatTrans.congr_app ((Functor.ranCompIsoOfPreserves (U q) π).hom.naturality (a.f n)) pt

private theorem restriction_trans (Y : CochainComplex (C ⥤ ModuleCat.{u} T) ℤ) :
    (ρ (s.comp q) Y).hom = (Uc q).map (ρ s Y).hom ≫ (ρ q ((V s).obj Y)).hom := by
  ext n : 1
  suffices h : (Functor.ranCompIsoOfPreserves (U (s.comp q)) π).hom.app (Y.X n) =
      Functor.whiskerRight ((Functor.ranCompIsoOfPreserves (U s) π).hom.app (Y.X n)) (U q) ≫
        (Functor.ranCompIsoOfPreserves (U q) π).hom.app (Y.X n ⋙ U s) from NatTrans.congr_app h pt
  apply Functor.hom_ext_of_isRightKanExtension
    ((π).rightKanExtension (Y.X n ⋙ U (s.comp q))) ((π).rightKanExtensionCounit (Y.X n ⋙ U (s.comp q)))
  refine NatTrans.ext (funext fun i => ?_)
  simp only [NatTrans.comp_app]
  erw [Category.assoc, Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U (s.comp q))
    (Y.X n) π, Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U q) (Y.X n ⋙ U s) π]
  exact congrArg (U q).map
    (Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U s) (Y.X n) π i).symm

private theorem test_pre {Y Z : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (a : Y ⟶ Z) (d : (V q).obj Z ⟶ I) :
    (Uc q).map ((L S).map a) ≫ test q d = test q ((V q).map a ≫ d) := by
  unfold test
  rw [← Category.assoc, restriction_naturality q a, Category.assoc, (L R).map_comp]

private theorem test_comp {Y : CochainComplex (C ⥤ ModuleCat.{u} T) ℤ}
    {B : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ} {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (b : (V s).obj Y ⟶ B) (d : (V q).obj B ⟶ I) :
    (Uc q).map (test s b) ≫ test q d = test (s.comp q) (Y := Y) ((V q).map b ≫ d) := by
  have h := test_pre q b d
  unfold test at h ⊢
  erw [(Uc q).map_comp, Category.assoc, h, restriction_trans q s Y, Category.assoc]
  rfl

variable {P : C ⥤ ModuleCat.{u} R} {M : C ⥤ ModuleCat.{u} S} {N : C ⥤ ModuleCat.{u} T}
  (f : P ⟶ M ⋙ ModuleCat.restrictScalars q) (g : M ⟶ N ⋙ ModuleCat.restrictScalars s)
  (J : InjectiveResolution P) (K : InjectiveResolution M) (H : InjectiveResolution N)

private def composeHomotopy {B : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ}
    {D : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (a : K.cochainComplex ⟶ B) (b : (V s).obj H.cochainComplex ⟶ B)
    (d : (V q).obj B ⟶ D) (ha : Homotopy (K.ι' ≫ a) (augment s g H ≫ b)) :
    Homotopy (augment q f K ≫ (V q).map a ≫ d)
      (augment (s.comp q) (f ≫ Functor.whiskerRight g (U q)) H ≫ (V q).map b ≫ d) := by
  have ht := ((Ud q).mapHomotopy ha).compRight d
  rw [(V q).map_comp, (V q).map_comp, Category.assoc, Category.assoc] at ht
  refine (Homotopy.ofEq (Category.assoc (onSingle q f) ((V q).map K.ι') _)).trans
    ((ht.compLeft (onSingle q f)).trans (Homotopy.ofEq ?_))
  exact (Category.assoc (onSingle q f) ((V q).map (augment s g H)) _).symm.trans
    (congrArg (· ≫ (V q).map b ≫ d) (augment_comp q s f g H).symm)

private theorem onSections_comp :
    onSections q f J K ≫ resMap q (onSections s g K H) =
      onSections (s.comp q) (f ≫ Functor.whiskerRight g (U q)) J H := by
  obtain ⟨B, hB, iB, b, hb, hb'⟩ := resolveRestriction s H.cochainComplex
  have := CochainComplex.isKInjective_of_injective B 0
  obtain ⟨a, ⟨ha⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso K.ι' (augment s g H ≫ b)).1
  obtain ⟨D, hD, iD, d, hd, hd'⟩ := resolveRestriction q B
  have := CochainComplex.isKInjective_of_injective D 0
  let c := (V q).map a ≫ d
  obtain ⟨j, ⟨hj⟩⟩ :=
    (CochainComplex.IsKInjective.exists_factorization_of_quasiIso J.ι' (augment q f K ≫ c)).1
  have he := hj.trans (composeHomotopy q s f g K H a b d ha)
  have hc := resMap_cancel q _ _ _ (onSections_fac s g K H a b ha)
  apply (cancel_mono (Q.map ((Uc q).map (test s b)) ≫ Q.map (test q d))).mp
  erw [Category.assoc, ← Category.assoc (resMap q _), hc, ← Q.map_comp, test_pre q a d,
    onSections_fac q f J K j c hj, ← Q.map_comp, test_comp q s b d]
  exact (onSections_fac (s.comp q) _ J H j _ he).symm

end Composition

section Limit

private theorem resMap_step {X : CochainComplex (ModuleCat.{u} S) ℤ}
    {Y : CochainComplex (ModuleCat.{u} T) ℤ}
    (g : Q.obj X ⟶ Q.obj ((Uc s).obj Y)) :
    (fac q).inv.app X ≫ restrictStep q s (g ≫ (fac s).inv.app Y) =
      resMap q g ≫ (fac (s.comp q)).inv.app Y := by
  have e : (derivedRestrictScalarsCompIso.{u,0} q s).hom.app (Q.obj Y) =
      (res q).map ((fac s).hom.app Y) ≫ (fac q).hom.app ((Uc s).obj Y) ≫
        (fac (s.comp q)).inv.app Y := by
    have h : (Functor.mapHomologicalComplexCompIso (ModuleCat.restrictScalarsComp.{u} q s).symm
        (ComplexShape.up ℤ)).hom.app Y = 𝟙 ((Uc q).obj ((Uc s).obj Y)) := by
      ext n : 1
      rfl
    simp [derivedRestrictScalarsCompIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    erw [h, Q.map_id, Category.id_comp]
  erw [restrictStep, e, (res q).map_comp, Category.assoc,
    ← Functor.map_comp_assoc (res q) ((fac s).inv.app Y), Iso.inv_hom_id_app,
    (res q).map_id, Category.id_comp, resMap, Category.assoc, Category.assoc]

variable {P : C ⥤ ModuleCat.{u} R} {M : C ⥤ ModuleCat.{u} S} {N : C ⥤ ModuleCat.{u} T}
  (f : P ⟶ M ⋙ ModuleCat.restrictScalars q) (g : M ⟶ N ⋙ ModuleCat.restrictScalars s)
  (J : InjectiveResolution P) (K : InjectiveResolution M) (H : InjectiveResolution N)

private def pointMap :
    Q.obj ((L R).obj J.cochainComplex) ⟶ (res q).obj (Q.obj ((L S).obj K.cochainComplex)) :=
  onSections q f J K ≫ (fac q).inv.app _

private theorem pointMap_comp :
    pointMap q f J K ≫ restrictStep q s (pointMap s g K H) =
      pointMap (s.comp q) (f ≫ Functor.whiskerRight g (U q)) J H := by
  unfold pointMap
  erw [Category.assoc, resMap_step, ← Category.assoc, onSections_comp]
  rfl

private def evalComparison (R : Type u) [CommRing R] :
    lim (C := ModuleCat.{u} R) ≅ (evaluation _ _).obj pt := by
  have h : IsInitial pt := IsInitial.ofUniqueHom
    (fun _ => Discrete.eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  exact NatIso.ofComponents (fun F =>
    letI : IsIso (limit.π F pt) := (limit.isLimit F).isIso_π_app_of_isInitial pt h
    asIso (limit.π F pt)) (fun g => limMap_π g pt)

private def pointComparison (R : Type u) [CommRing R] :
    lim (J := C) (C := ModuleCat.{u} R) ≅ Γ R :=
  (π).ranCompLimIso.symm ≪≫ Functor.isoWhiskerLeft (π).ran (evalComparison (C := C) R)

local notation:max "ηc" A:arg => NatIso.mapHomologicalComplex (pointComparison (C := C) A) (ComplexShape.up ℤ)
local notation:max "limRes" r:arg =>
  NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) (U r)) (ComplexShape.up ℤ)

private theorem pointComparison_π (X : C ⥤ ModuleCat.{u} R) (i : C) :
    (pointComparison (C := C) R).inv.app X ≫ limit.π X i = ((π).ranCounit.app X).app i := by
  let j := (evalComparison (C := C) R).app ((π).ran.obj X)
  apply (cancel_epi j.hom).mp
  change j.hom ≫ (j.inv ≫ (π).ranCompLimIso.hom.app X) ≫ limit.π X i = _
  rw [Category.assoc j.inv, Iso.hom_inv_id_assoc]
  exact Functor.limitIsoOfIsRightKanExtension_hom_π ((π).ran.obj X) ((π).ranCounit.app X) i

private theorem restriction_compare (Y : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) :
    (Uc q).map ((ηc S).inv.app Y) ≫ (limRes q).hom.app Y =
      (ρ q Y).hom ≫ (ηc R).inv.app ((V q).obj Y) := by
  ext n : 1
  let X := Y.X n
  let e := (Functor.ranCompIsoOfPreserves (U q) π).hom.app X
  change (U q).map ((pointComparison (C := C) S).inv.app X) ≫ (preservesLimitIso (U q) X).hom =
    e.app pt ≫ (pointComparison (C := C) R).inv.app (X ⋙ U q)
  apply limit.hom_ext
  intro i
  erw [Category.assoc, preservesLimitIso_hom_π, ← Functor.map_comp, pointComparison_π,
    Category.assoc, pointComparison_π]
  exact (Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app (U q) X π i).symm

private def pointIso (J : InjectiveResolution P) :
    Q.obj ((limC).obj J.cochainComplex) ≅ Q.obj ((L R).obj J.cochainComplex) :=
  Q.mapIso ((ηc R).app J.cochainComplex)

/-- The morphism of derived limits induced by the semilinear map of diagrams
`f`. Both injective resolutions are arbitrary. Restriction of scalars is on
the output, so this construction requires no flatness of the ring map. -/
public def sectionMap :
    Q.obj ((limC).obj J.cochainComplex) ⟶ (res q).obj (Q.obj ((limC).obj K.cochainComplex)) :=
  (pointIso J).hom ≫ pointMap q f J K ≫ (res q).map (pointIso K).inv

/-- Compute the induced morphism using any K-injective target and
maps extending the given diagram morphism up to homotopy. The only
change of coefficients on limits is the canonical preservation map
of the right adjoint. -/
public theorem sectionMap_fac
    {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} [I.IsKInjective]
    (a : J.cochainComplex ⟶ I) (b : (V q).obj K.cochainComplex ⟶ I)
    (h : Homotopy (J.ι' ≫ a)
      (((single).map f ≫ (HomologicalComplex.singleMapHomologicalComplex (Ud q) (.up ℤ) 0).inv.app M) ≫
        (V q).map K.ι' ≫ b)) :
    sectionMap q f J K ≫ (fac q).hom.app ((limC).obj K.cochainComplex) ≫
        Q.map ((limRes q).hom.app K.cochainComplex) ≫ Q.map ((limC).map b) =
      Q.map ((limC).map a) := by
  have h' : Homotopy (J.ι' ≫ a) (augment q f K ≫ b) := by
    rw [augment, Category.assoc]
    exact h
  have ht := onSections_fac q f J K a b h'
  let d := (ηc S).inv.app K.cochainComplex
  have he : (Uc q).map d ≫ (limRes q).hom.app K.cochainComplex ≫ (limC).map b =
      test q b ≫ (ηc R).inv.app I := by
    erw [← Category.assoc, restriction_compare, Category.assoc, ← (ηc R).inv.naturality b]
    rfl
  have hfac : (fac q).inv.app ((L S).obj K.cochainComplex) ≫
      (res q).map (Q.map d) ≫ (fac q).hom.app ((limC).obj K.cochainComplex) =
      Q.map ((Uc q).map d) :=
    (congrArg ((fac q).inv.app _ ≫ ·) ((fac q).hom.naturality d)).trans
      ((fac q).inv_hom_id_app_assoc _ _)
  unfold sectionMap pointMap pointIso
  erw [Functor.mapIso_inv, Iso.app_inv, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% hfac, ← Q.map_comp, ← Q.map_comp, he, Q.map_comp, ← Category.assoc (onSections q f J K),
    ht, Functor.mapIso_hom, Iso.app_hom, ← Q.map_comp, ← Q.map_comp,
    ← (ηc R).hom.naturality_assoc a, (ηc R).hom_inv_id_app, Category.comp_id]

/-- Semilinear maps compose on derived sections, with the canonical merge
of the two restrictions. The middle resolution can be chosen freely. -/
public theorem sectionMap_comp :
    sectionMap q f J K ≫ restrictStep q s (sectionMap s g K H) =
      sectionMap (s.comp q) (f ≫ Functor.whiskerRight g (U q)) J H := by
  have e := restrictStep_comm q s (pointMap s g K H) (sectionMap s g K H)
    (pointIso K).inv (pointIso H).inv (by rw [sectionMap, Iso.inv_hom_id_assoc])
  unfold sectionMap at e ⊢
  rw [Category.assoc, Category.assoc, ← e, ← Category.assoc (pointMap q f J K),
    pointMap_comp]

end Limit

section ScalarAction

local notation:max "E" r:arg => ModuleCat.extendScalars r
local notation:max "Ec" r:arg => Functor.mapHomologicalComplex (E r) (ComplexShape.up ℤ)
local notation:max "adj" r:arg => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj r) (ComplexShape.up ℤ)

variable {F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ}
  (θ : F ⟶ Ec q ⋙ Uc q)

-- The same test works both on sections and on the individual terms of
-- a diagram. The map into the restricted target is a right fraction a/b.
private def act : Uc q ⋙ F ⟶ Uc q :=
  Functor.whiskerLeft (Uc q) θ ≫ Functor.whiskerRight (adj q).counit (Uc q)

private theorem action_formula {X : CochainComplex (ModuleCat.{u} R) ℤ}
    {Y : CochainComplex (ModuleCat.{u} S) ℤ} (m : (Ec q).obj X ⟶ Y) :
    F.map ((adj q).homEquiv _ _ m) ≫ (act q θ).app Y = θ.app X ≫ (Uc q).map m := by
  change _ ≫ θ.app _ ≫ _ = _
  rw [θ.naturality_assoc]
  change _ ≫ (Uc q).map ((Ec q).map _) ≫ (Uc q).map _ = _
  erw [← (Uc q).map_comp, ← (adj q).homEquiv_counit, Equiv.symm_apply_apply]

private theorem localized_square (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤
      CochainComplex (ModuleCat.{u} R) ℤ)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X Y Z I : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : Z ⟶ X) (a : X ⟶ I) (r : Z ⟶ Y) (b : Y ⟶ I)
    (h : Q.map p ≫ Q.map a = Q.map r ≫ Q.map b) :
    Q.map (F.map p) ≫ Q.map (F.map a) = Q.map (F.map r) ≫ Q.map (F.map b) := by
  have hi : (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)).IsInvertedBy (F ⋙ Q) :=
    fun _ _ g hg => (isIso_Q_map_iff_quasiIso _ _).mpr (hf g hg)
  rw [← Q.map_comp, ← Q.map_comp] at h
  rw [← Q.map_comp, ← Q.map_comp, ← F.map_comp, ← F.map_comp]
  exact ((areEqualizedByLocalization_iff Q _ _ _).mpr h).map_eq_of_isInvertedBy _ hi

private theorem mate_comparison {X : CochainComplex (ModuleCat.{u} R) ℤ}
    {Y : CochainComplex (ModuleCat.{u} S) ℤ} (m : (Ec q).obj X ⟶ Y) :
    (totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _
        ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app X ≫ Q.map m) ≫
        (fac q).hom.app Y = Q.map ((adj q).homEquiv _ _ m) := by
  let D' := totalDerivedExtensionScalars.{u,u,0} q
  have h := @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ q _ _
    D'.functor D'.comparison D'.isLeftDerived X
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Q.map_comp]
  erw [Functor.map_comp, Category.assoc, Category.assoc, (fac q).hom.naturality m,
    ← Category.assoc, h, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

-- Clear a single denominator using a K-flat representative of the
-- adjoint. This also gives the converse, used on each vertex.
private theorem action_iff
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X I : CochainComplex (ModuleCat.{u} R) ℤ} {Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (a : X ⟶ I) (b : (Uc q).obj Y ⟶ I) [QuasiIso (F.map b)]
    (g : (scalarExtension q).obj (Q.obj X) ⟶ Q.obj Y)
    (hg : (totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _ g ≫
      (fac q).hom.app Y ≫ Q.map b = Q.map a) :
    IsIso g ↔ IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((act q θ).app Y)) := by
  let v := (totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _ g ≫ (fac q).hom.app Y
  obtain ⟨W, l, hl, r, hr⟩ := right_fac v
  have := (isIso_Q_map_iff_quasiIso _ _).mp hl
  obtain ⟨Z, t, hz, _, ht, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} W
  let p := t ≫ l
  let m := ((adj q).homEquiv Z Y).symm (t ≫ r)
  have hp : QuasiIso p := quasiIso_comp _ _
  have hm : Q.map p ≫ v = Q.map ((adj q).homEquiv Z Y m) := by
    unfold p m
    rw [hr, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply, Q.map_comp]
  have hfac : (scalarExtension q).map (Q.map p) ≫ g =
      (totalDerivedExtensionScalars.{u,u,0} q).comparison.app Z ≫ Q.map m := by
    apply ((totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _).injective
    apply (cancel_mono ((fac q).hom.app Y)).mp
    erw [mate_comparison, Adjunction.homEquiv_naturality_left, Category.assoc]
    exact hm
  have he := localized_square F hf p a ((adj q).homEquiv _ _ m) b (by
    rw [← hg, ← Category.assoc ((totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _ g),
      ← Category.assoc, hm])
  have := hf p hp
  have := hθ Z hz
  have := (totalDerivedExtensionScalars.{u,u,0} q).comparison_isIso_of_kFlat Z hz
  erw [← isIso_comp_left_iff ((scalarExtension q).map (Q.map p)), hfac,
    isIso_comp_left_iff ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app Z) (Q.map m),
    ← isIso_comp_left_iff (Q.map (F.map p)) (Q.map (F.map a) ≫ _),
    ← Category.assoc, he, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp,
    action_formula, Q.map_comp (θ.app Z), isIso_comp_left_iff (Q.map (θ.app Z)), isIso_Q_map_iff_quasiIso,
    isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

private theorem vertex_action
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X J I : CochainComplex (ModuleCat.{u} R) ℤ} {K : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : X ⟶ J) [QuasiIso u] (w : (Ec q).obj X ⟶ K) [QuasiIso w]
    (a : J ⟶ I) (b : (Uc q).obj K ⟶ I) [QuasiIso b]
    (ha : Homotopy (u ≫ a) ((adj q).homEquiv X K w ≫ b))
    (hi : IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app X))
    (φ : F.obj I ⟶ I) (hφ : Homotopy (F.map b ≫ φ) ((act q θ).app K ≫ b)) :
    QuasiIso (F.map a ≫ φ) := by
  have := hf b inferInstance
  have := hf u inferInstance
  have h := (action_iff q θ hf hθ (u ≫ a) b
    ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app X ≫ Q.map w)
    (by erw [← Category.assoc, mate_comparison q w, ← Q.map_comp, Q_map_eq_of_homotopy _ ha])).mp
      (IsIso.comp_isIso' hi (inferInstanceAs (IsIso (Q.map w))))
  rw [← isIso_comp_right_iff _ (Q.map b), Category.assoc, Category.assoc, ← Q.map_comp _ b,
    ← Q_map_eq_of_homotopy _ hφ, Q.map_comp, IsIso.inv_hom_id_assoc, F.map_comp, Q.map_comp,
    Category.assoc, isIso_comp_left_iff, ← Q.map_comp, isIso_Q_map_iff_quasiIso] at h
  exact h

local notation:max "Ed" r:arg => Functor.obj (Functor.whiskeringRight C _ _) (E r)
local notation:max "Edc" r:arg => Functor.mapHomologicalComplex (Ed r) (ComplexShape.up ℤ)
local notation:max "ad" r:arg => Adjunction.whiskerRight C (ModuleCat.extendRestrictScalarsAdj r)
local notation:max "ac" r:arg => Adjunction.mapHomologicalComplex (ad r) (ComplexShape.up ℤ)

variable {P : C ⥤ ModuleCat.{u} R} {M : C ⥤ ModuleCat.{u} S}
  (e : P ⋙ ModuleCat.extendScalars q ≅ M) (J : InjectiveResolution P) (K : InjectiveResolution M)

private def fromExtension : (Edc q).obj ((single).obj P) ⟶ K.cochainComplex :=
  (HomologicalComplex.singleMapHomologicalComplex (Ed q) (.up ℤ) 0).hom.app P ≫
    (single).map e.hom ≫ K.ι'

private theorem single_mate {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
    {F₁ : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F₁.Additive] [G.Additive] (d : F₁ ⊣ G)
    {X : C₁} {Y : C₂} (k : F₁.obj X ⟶ Y) :
    (CochainComplex.singleFunctor C₁ 0).map (d.homEquiv X Y k) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app Y =
      (d.mapHomologicalComplex (.up ℤ)).homEquiv _ _
        ((HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) 0).hom.app X ≫
          (CochainComplex.singleFunctor C₂ 0).map k) := by
  let Z := (CochainComplex.singleFunctor C₁ 0).obj X
  let m := (HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) 0).hom.app X ≫
    (CochainComplex.singleFunctor C₂ 0).map k
  symm
  apply HomologicalComplex.from_single_hom_ext
  change d.unit.app (Z.X 0) ≫ G.map (m.f 0) = _
  simp only [m, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.map_comp, Adjunction.homEquiv_unit]
  erw [← Category.assoc, ← d.unit.naturality, CategoryTheory.Functor.id_map, Category.assoc]

private theorem fromExtension_mate :
    augment q ((ad q).homEquiv P M e.hom) K =
      (ac q).homEquiv _ _ (fromExtension q e K) := by
  unfold augment onSingle fromExtension
  erw [← Category.assoc _ _ K.ι', Adjunction.homEquiv_naturality_right,
    single_mate (ad q) e.hom]

local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

private theorem pointMap_isIso
    (hp : letI := q.toModule; StacksDraft.Perfect.IsPerfectModule (R := R) S)
    (hi : ∀ i, IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (P.obj i)))) :
    IsIso (((totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _).symm
      (pointMap q ((ad q).homEquiv P M e.hom) J K)) := by
  let f := (ad q).homEquiv P M e.hom
  obtain ⟨I, hI, a, b, hb, hb', ⟨ha⟩⟩ := roof q f J K
  obtain ⟨F, η, hf, hη, hl, hj⟩ := perfect_tensor_model q hp
  have htest := hf (test q b) hb'
  have htest' := hb'
  unfold test at htest' htest
  have hadj : (totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _
        (((totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _).symm
          (pointMap q f J K)) ≫ (fac q).hom.app _ ≫ Q.map (test q b) = Q.map ((L R).map a) := by
    erw [Equiv.apply_symm_apply, pointMap, Category.assoc, Iso.inv_hom_id_app_assoc]
    exact onSections_fac q f J K a b ha
  unfold test at hadj
  apply (action_iff q η hf hη _ _ _ hadj).mpr
  · have := hl (StructuredArrow pt π)
    have := hj J.cochainComplex
    have hv : QuasiIso (fromExtension q e K) := by
      unfold fromExtension
      infer_instance
    refine section_action_iso F (U q) π pt (act q η) hf K.cochainComplex a b ?_
    intro i φ hφ
    have hu := (HomologicalComplex.quasiIso_iff_evaluation J.ι').mp inferInstance i
    have hw := (HomologicalComplex.quasiIso_iff_evaluation _).mp hv i
    have hbi := (HomologicalComplex.quasiIso_iff_evaluation _).mp hb i
    let X := (single).obj P
    have hi' : IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app (X.asFunctor.obj i)) :=
      (NatTrans.isIso_app_iff_of_iso (totalDerivedExtensionScalars.{u,u,0} q).comparison
        ((HomologicalComplex.singleMapHomologicalComplex ((evaluation C _).obj i) (.up ℤ) 0).app P)).mpr
          (hi i)
    refine @vertex_action R S _ _ q F η hf hη (X.asFunctor.obj i)
      (J.cochainComplex.asFunctor.obj i) (I.asFunctor.obj i) (K.cochainComplex.asFunctor.obj i)
      (((asD).map J.ι').app i) hu (((asD).map (fromExtension q e K)).app i) hw
      (((asD).map a).app i) (((asD).map b).app i) hbi ?_ hi' φ hφ
    unfold f at ha
    rw [fromExtension_mate] at ha
    exact ((evaluation _ _).obj i).mapHomotopy ha

/-- If a semilinear map identifies the target with ordinary scalar extension,
its adjoint on derived sections is an isomorphism provided the coefficient
algebra is perfect and ordinary extension computes derived extension at
each vertex. This applies to any presentation of the target diagram. -/
public theorem sectionMap_isIso
    (hp : letI := q.toModule; StacksDraft.Perfect.IsPerfectModule (R := R) S)
    (hi : ∀ i, IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (P.obj i)))) :
    IsIso (((totalDerivedExtensionScalars.{u,u,0} q).adjunction.homEquiv _ _).symm
      (sectionMap q ((ad q).homEquiv P M e.hom) J K)) := by
  have := pointMap_isIso q e J K hp hi
  erw [sectionMap, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm]
  infer_instance

end ScalarAction

end Masullo.ADIV.PrimeComparison.CrystallineTower
