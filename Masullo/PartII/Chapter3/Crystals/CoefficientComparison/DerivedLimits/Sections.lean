module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Tensor
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.RightDerivedEdgeIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
# Restriction and the scalar action on derived sections

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
The right Kan extension along π computes limits over indices above each
object W. We adapt the argument in §3 to arbitrary π and arbitrary
coefficient diagrams, with no choice of a unit class.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {A : Type u} [CommRing A]

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem discreteProjective {S : Type u} (D : Discrete S ⥤ ModuleCat.{u} A)
    (h : ∀ i, Projective (D.obj i)) : Projective D where
  factors {X Y} f p hp := by
    let g : D ⟶ X :=
      { app := fun i => Projective.factorThru (f.app i) (p.app i)
        naturality := by
          intro i j m
          obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom m)
          rw [Subsingleton.elim m (𝟙 _), D.map_id, X.map_id, Category.comp_id, Category.id_comp] }
    exact ⟨g, NatTrans.ext (funext fun i => Projective.factorThru_comp _ _)⟩

/-- Right Kan extension along a functor from a discrete category is exact.
After evaluation its left adjoint takes a projective to a family of
coproducts of that projective. -/
private theorem exactCoinduced {S : Type u} {C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (A : Type u) [CommRing A]
    {R : (Discrete S ⥤ ModuleCat.{u} A) ⥤ (C ⥤ ModuleCat.{u} A)}
    (a : (Functor.whiskeringLeft _ _ _).obj d ⊣ R) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  have : R.PreservesEpimorphisms := by
    constructor
    intro X Y p hp
    rw [NatTrans.epi_iff_epi_app']
    intro W
    let L := evaluationLeftAdjoint (ModuleCat.{u} A) W ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj d
    have : L.PreservesProjectiveObjects := by
      constructor
      intro P hP
      apply discreteProjective
      intro i
      exact inferInstanceAs (Projective (∐ fun _ : W ⟶ d.obj i => P))
    let h := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      ((evaluationAdjunctionRight (ModuleCat.{u} A) W).comp a)
    exact h.preserves p
  have := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

/-- A coinduced diagram is acyclic for sections over any object. Both
right Kan extensions together are still coinduction from a discrete category. -/
private theorem coinduced_acyclic {S : Type u} {C D : Type u} [SmallCategory C] [SmallCategory D]
    (d : Discrete S ⥤ C) (π : C ⥤ D) (W : D) (M : Discrete S ⥤ ModuleCat.{u} A) :
    letI := diagram_injectives C A
    let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
    letI := T.additive_of_preserves_binary_products
    T.rightAcyclic (d.ran.obj M) := by
  intro T
  let := diagram_injectives C A
  let := T.additive_of_preserves_binary_products
  let := diagram_injectives (Discrete S) A
  let a := d.ranAdjunction (ModuleCat.{u} A)
  let b := π.ranAdjunction (ModuleCat.{u} A)
  let R : (Discrete S ⥤ ModuleCat.{u} A) ⥤ _ := d.ran
  have : R.Additive := a.right_adjoint_additive
  have : PreservesFiniteColimits R := exactCoinduced d A a
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  have : PreservesFiniteColimits (R ⋙ π.ran) := exactCoinduced (d ⋙ π) A (b.comp a)
  have : PreservesFiniteColimits (R ⋙ T) := inferInstanceAs
    (PreservesFiniteColimits ((R ⋙ π.ran) ⋙ (evaluation _ (ModuleCat.{u} A)).obj W))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T (R.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app R T M n
    (fun q hq _ => R.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((R ⋙ T).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge R T n).app M))

/-- Split the unit of coinduction on an injective diagram. A right adjoint
commutes with coinduction, so the image is a retract of an acyclic object. -/
private theorem restriction_acyclic {C D : Type u} [SmallCategory C] [SmallCategory D]
    {S : Type u} [CommRing S] (U : ModuleCat.{u} S ⥤ ModuleCat.{u} A) [U.IsRightAdjoint]
    (π : C ⥤ D) (W : D) (M : C ⥤ ModuleCat.{u} S) [Injective M] :
    letI := diagram_injectives C A
    let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
    letI := T.additive_of_preserves_binary_products
    T.rightAcyclic (M ⋙ U) := by
  intro T
  let := diagram_injectives C A
  let := T.additive_of_preserves_binary_products
  let d : Discrete C ⥤ C := Discrete.functor id
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} S)).obj d
  have : F.Faithful := ⟨fun eq => NatTrans.ext (funext fun i =>
    NatTrans.congr_app eq (Discrete.mk i))⟩
  let a := d.ranAdjunction (ModuleCat.{u} S)
  have : Mono (a.unit.app M) := a.unit_mono_of_L_faithful M
  let V := (Functor.whiskeringRight C _ _).obj U
  let e := (Functor.ranCompIsoOfPreserves U d).app (d ⋙ M)
  have ha : T.rightAcyclic (V.obj (d.ran.obj (d ⋙ M))) :=
    T.rightAcyclic.prop_of_iso e.symm (coinduced_acyclic d π W ((d ⋙ M) ⋙ U))
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mpr
  intro n hn
  let L := V ⋙ T.rightDerived n
  have hm : Mono (L.map (a.unit.app M)) := mono_of_mono_fac
    (show L.map (a.unit.app M) ≫ L.map (Injective.factorThru (𝟙 M) (a.unit.app M)) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map (a.unit.app M))
    ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T _).mp ha n hn)

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {S : Type u} [CommRing S]
  (π : C ⥤ D) (W : D) (U : ModuleCat.{u} S ⥤ ModuleCat.{u} A) [U.Additive] [U.IsRightAdjoint]
local notation "V" => Functor.obj (Functor.whiskeringRight C _ _) U

/-- A bounded below resolution of a restricted injective diagram still
gives a quasi-isomorphism after taking the limit above W. The restriction
functor need only be a right adjoint. -/
theorem restriction_sections_quasiIso
    (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) [K.IsStrictlyGE 0] [∀ n, Injective (K.X n)]
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (b : ((V).mapHomologicalComplex _).obj K ⟶ I) [QuasiIso b] :
    QuasiIso (((π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W).mapHomologicalComplex _).map b) := by
  let := diagram_injectives C A
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
  let := T.additive_of_preserves_binary_products
  have hb : CochainComplex.plus _ (((V).mapHomologicalComplex (.up ℤ)).obj K) :=
    ⟨0, by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun i hi => (V).map_isZero (K.isZero_of_isStrictlyGE 0 i hi)⟩
  exact T.quasiIso_mapHomologicalComplex_of_rightAcyclic b hb ⟨0, inferInstance⟩
    (fun n => restriction_acyclic U π W (K.X n))
    (fun n => T.rightAcyclic_of_injective (I.X n))

end

section

open HomologicalComplex

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {R S : Type u} [CommRing R] [CommRing S]

private def diagramComplexMap {K L : C ⥤ CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) :
    diagramComplex K ⟶ diagramComplex L where
  f n := Functor.whiskerRight g (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun c => (g.app c).comm i j)

variable (π : C ⥤ D) (W : D)
local notation "Γc" => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ _) W)
local notation "ΓK" => Functor.mapHomologicalComplex Γc (ComplexShape.up ℤ)

private def ranProjection (j : StructuredArrow W π) :
    (π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj W) ⟶ (evaluation _ _).obj j.right where
  app M := (π.ran.obj M).map j.hom ≫ (π.ranCounit.app M).app j.right
  naturality {M N} a := by
    change (π.ran.map a).app W ≫ _ ≫ _ = (_ ≫ _) ≫ a.app _
    rw [← NatTrans.naturality_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (NatTrans.congr_app (π.ranCounit.naturality a) j.right)

private def sectionCone (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    Cone (StructuredArrow.proj W π ⋙ K.asFunctor) where
  pt := (ΓK).obj K
  π :=
    { app := fun j => (NatTrans.mapHomologicalComplex (ranProjection π W j) (.up ℤ)).app K
      naturality := by
        intro i j g
        erw [Functor.const_obj_map, Category.id_comp]
        ext n : 1
        exact ((Functor.RightExtension.mk _ (π.ranCounit.app (K.X n))).coneAt W).w g |>.symm }

private def sectionLimit (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    IsLimit (sectionCone π W K) :=
  HomologicalComplex.isLimitOfEval _ _ (fun n =>
    π.isPointwiseRightKanExtensionRanCounit (K.X n) W)

variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)

/-- The comparison with the pointwise right Kan extension, characterized
by the projections to charts lying in the given open. -/
private def sectionComparison (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    F.obj ((ΓK).obj K) ⟶ (ΓK).obj (diagramComplex (K.asFunctor ⋙ F)) :=
  (sectionLimit π W (diagramComplex (K.asFunctor ⋙ F))).lift (F.mapCone (sectionCone π W K))

private theorem sectionComparison_iso
    [PreservesLimitsOfShape (StructuredArrow W π) F]
    (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ) :
    IsIso (sectionComparison π W F K) :=
  (show IsIso ((isLimitOfPreserves F (sectionLimit π W K)).conePointUniqueUpToIso
    (sectionLimit π W (diagramComplex (K.asFunctor ⋙ F)))).hom from inferInstance)

local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

private theorem sectionProjection_naturality {K L : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (g : K ⟶ L) (j : StructuredArrow W π) :
    (ΓK).map g ≫ (sectionCone π W L).π.app j =
      (sectionCone π W K).π.app j ≫ ((asD).map g).app j.right := by
  ext n : 1
  exact (ranProjection π W j).naturality (g.f n)

private theorem sectionComparison_fac (K : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ)
    (j : StructuredArrow W π) :
    sectionComparison π W F K ≫ (sectionCone π W (diagramComplex (K.asFunctor ⋙ F))).π.app j =
      F.map ((sectionCone π W K).π.app j) :=
  (sectionLimit π W (diagramComplex (K.asFunctor ⋙ F))).fac (F.mapCone (sectionCone π W K)) j

private theorem sectionComparison_naturality {K L : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ}
    (g : K ⟶ L) :
    F.map ((ΓK).map g) ≫ sectionComparison π W F L = sectionComparison π W F K ≫
      (ΓK).map (diagramComplexMap (Functor.whiskerRight ((asD).map g) F)) := by
  apply (sectionLimit π W (diagramComplex (L.asFunctor ⋙ F))).hom_ext
  intro j
  erw [Category.assoc, Category.assoc, sectionComparison_fac, sectionProjection_naturality,
    ← Category.assoc (sectionComparison _ _ _ _), sectionComparison_fac, ← F.map_comp,
    sectionProjection_naturality, F.map_comp]
  rfl

variable (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)
local notation "Bd" => Functor.obj (Functor.whiskeringRight C _ _) B
local notation "Bdc" => Functor.mapHomologicalComplex Bd (ComplexShape.up ℤ)

/-- Restriction of scalars commutes with sections, and the comparison agrees
with restriction at every projection of the limiting cone. -/
@[expose] def sectionRestriction [B.IsRightAdjoint] (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) :
    (Bc).obj ((ΓK).obj K) ≅ (ΓK).obj ((Bdc).obj K) :=
  (HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso
    ((NatIso.mapHomologicalComplex (Functor.ranCompIsoOfPreserves B π) (.up ℤ)).app K)).app W

private theorem sectionRestriction_fac [B.IsRightAdjoint]
    (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) (j : StructuredArrow W π) :
    (sectionRestriction π W B K).hom ≫ (sectionCone π W ((Bdc).obj K)).π.app j =
      (Bc).map ((sectionCone π W K).π.app j) := by
  ext n : 1
  let e := (Functor.ranCompIsoOfPreserves B π).hom.app (K.X n)
  change e.app W ≫ (π.ran.obj ((Bdc).obj K |>.X n)).map j.hom ≫
      (π.ranCounit.app ((Bdc).obj K |>.X n)).app j.right =
    B.map ((π.ran.obj (K.X n)).map j.hom ≫ (π.ranCounit.app (K.X n)).app j.right)
  erw [← e.naturality_assoc, B.map_comp]
  exact congrArg (B.map ((π.ran.obj (K.X n)).map j.hom) ≫ ·)
    (Functor.rightKanExtensionCompIsoOfPreserves_hom_fac_app B (K.X n) π j.right)

private theorem sectionAction [B.IsRightAdjoint]
    (t : Bc ⋙ F ⟶ Bc) (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ) :
    let e := (sectionRestriction π W B K).hom
    F.map e ≫ sectionComparison π W F ((Bdc).obj K) ≫
      (ΓK).map (diagramComplexMap (Functor.whiskerLeft K.asFunctor t)) =
        t.app ((ΓK).obj K) ≫ e := by
  intro e
  apply (sectionLimit π W ((Bdc).obj K)).hom_ext
  intro j
  erw [Category.assoc, Category.assoc, Category.assoc, sectionProjection_naturality,
    ← Category.assoc (sectionComparison _ _ _ _), sectionComparison_fac,
    ← Category.assoc, ← F.map_comp, sectionRestriction_fac]
  exact t.naturality ((sectionCone π W K).π.app j)

end

section
open HomologicalComplex DerivedCategory
variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {R S : Type u} [CommRing R] [CommRing S]

variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
  (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)
local notation "Bd" => Functor.obj (Functor.whiskeringRight C _ _) B
local notation "Bdc" => Functor.mapHomologicalComplex Bd (ComplexShape.up ℤ)
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

/-- Transport the action along the quasi-isomorphism to a K-injective
diagram. A single homotopy on diagrams witnesses compatibility on all charts. -/
private theorem diagram_action (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {J I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    [I.IsKInjective] (a : J ⟶ I) (b : (Bdc).obj K ⟶ I) [QuasiIso b]
    (h : ∀ i (φ : F.obj (I.asFunctor.obj i) ⟶ I.asFunctor.obj i),
      Homotopy (F.map (((asD).map b).app i) ≫ φ) (t.app (K.asFunctor.obj i) ≫ ((asD).map b).app i) →
        QuasiIso (F.map (((asD).map a).app i) ≫ φ)) :
    ∃ φ : diagramComplex (I.asFunctor ⋙ F) ⟶ I,
      QuasiIso (diagramComplexMap (Functor.whiskerRight ((asD).map a) F) ≫ φ) ∧
      Nonempty (Homotopy (diagramComplexMap (Functor.whiskerRight ((asD).map b) F) ≫ φ)
        (diagramComplexMap (Functor.whiskerLeft K.asFunctor t) ≫ b)) := by
  let ψ := diagramComplexMap (Functor.whiskerRight ((asD).map b) F)
  have hψ : QuasiIso ψ := (quasiIso_iff_evaluation _).mpr fun i =>
    hf (((asD).map b).app i) ((quasiIso_iff_evaluation b).mp inferInstance i)
  obtain ⟨φ, ⟨hφ⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso ψ
    (diagramComplexMap (Functor.whiskerLeft K.asFunctor t) ≫ b)).1
  refine ⟨φ, (quasiIso_iff_evaluation _).mpr fun i => ?_, ⟨hφ⟩⟩
  exact h i (((asD).map φ).app i) (((evaluation _ _).obj i).mapHomotopy hφ)

variable (π : C ⥤ D) (W : D)
local notation "Γc" => Functor.comp (Functor.ran π) (Functor.obj (evaluation _ _) W)
local notation "ΓK" => Functor.mapHomologicalComplex Γc (ComplexShape.up ℤ)

private def map_comp_homotopy {E V : Type*} [Category* E] [Category* V]
    [Preadditive E] [Preadditive V] (T : E ⥤ V) [T.Additive]
    {L M N O : CochainComplex E ℤ} {a : L ⟶ M} {b : M ⟶ O} {c : L ⟶ N} {d : N ⟶ O}
    (h : Homotopy (a ≫ b) (c ≫ d)) :
    Homotopy ((T.mapHomologicalComplex _).map a ≫ (T.mapHomologicalComplex _).map b)
      ((T.mapHomologicalComplex _).map c ≫ (T.mapHomologicalComplex _).map d) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact T.mapHomotopy h

private theorem section_action_aux {E : Type*} [Category* E] [Abelian E]
    {L M N O P R Z : CochainComplex E ℤ}
    (e : L ⟶ M) (b : M ⟶ N) (c : Z ⟶ P) (d : P ⟶ R)
    (w : N ⟶ O) (v : M ⟶ Z) (k : L ⟶ P) (a : O ⟶ R) (b₀ : Z ⟶ O)
    (h : b ≫ w = v ≫ b₀) (h' : e ≫ v ≫ c = k) (h'' : Homotopy (b₀ ≫ a) (c ≫ d)) :
    Q.map (e ≫ b) ≫ Q.map w ≫ Q.map a = Q.map k ≫ Q.map d := by
  rw [← Q.map_comp, ← Q.map_comp, Category.assoc, ← Category.assoc b, h,
    Category.assoc, Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ h'', ← h',
    ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, Category.assoc, Category.assoc]

private theorem section_action_eq [B.IsRightAdjoint] (t : Bc ⋙ F ⟶ Bc)
    {I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    (b : (Bdc).obj K ⟶ I) (φ : diagramComplex (I.asFunctor ⋙ F) ⟶ I)
    (hφ : Homotopy (diagramComplexMap (Functor.whiskerRight ((asD).map b) F) ≫ φ)
      (diagramComplexMap (Functor.whiskerLeft K.asFunctor t) ≫ b)) :
    let b' := (sectionRestriction π W B K).hom ≫ (ΓK).map b
    Q.map (F.map b') ≫ Q.map (sectionComparison π W F I) ≫ Q.map ((ΓK).map φ) =
      Q.map (t.app ((ΓK).obj K)) ≫ Q.map b' := by
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj W
  let := T.additive_of_preserves_binary_products
  dsimp only
  rw [F.map_comp, ← Q.map_comp (t.app _), ← Category.assoc (t.app _), Q.map_comp (_ ≫ _)]
  exact section_action_aux _ _ ((ΓK).map (diagramComplexMap (Functor.whiskerLeft K.asFunctor t)))
    _ _ _ _ _ _ (sectionComparison_naturality π W F b) (sectionAction π W F B t K)
    (map_comp_homotopy T hφ)

/-- The quasi-isomorphism between the two K-injective diagrams is a
homotopy equivalence. Sections preserve it, and the action square identifies
the resulting isomorphism with the prescribed fraction. -/
theorem section_action_iso [B.IsRightAdjoint] (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    [PreservesLimitsOfShape (StructuredArrow W π) F]
    {J I : CochainComplex (C ⥤ ModuleCat.{u} R) ℤ} (K : CochainComplex (C ⥤ ModuleCat.{u} S) ℤ)
    [I.IsKInjective] [(diagramComplex (J.asFunctor ⋙ F)).IsKInjective]
    (a : J ⟶ I) (b : (Bdc).obj K ⟶ I) [QuasiIso b]
    (h : ∀ i (φ : F.obj (I.asFunctor.obj i) ⟶ I.asFunctor.obj i),
      Homotopy (F.map (((asD).map b).app i) ≫ φ) (t.app (K.asFunctor.obj i) ≫ ((asD).map b).app i) →
        QuasiIso (F.map (((asD).map a).app i) ≫ φ))
    [QuasiIso ((sectionRestriction π W B K).hom ≫ (ΓK).map b)]
    [QuasiIso (F.map ((sectionRestriction π W B K).hom ≫ (ΓK).map b))] :
    IsIso (Q.map (F.map ((ΓK).map a)) ≫
      inv (Q.map (F.map ((sectionRestriction π W B K).hom ≫ (ΓK).map b))) ≫
      Q.map (t.app ((ΓK).obj K))) := by
  obtain ⟨φ, hq, ⟨hφ⟩⟩ := diagram_action F B t hf K a b h
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} R)).obj W
  let := T.additive_of_preserves_binary_products
  let ψ : diagramComplex (J.asFunctor ⋙ F) ⟶ diagramComplex (I.asFunctor ⋙ F) :=
    diagramComplexMap (Functor.whiskerRight ((asD).map a) F)
  have hq' : QuasiIso ((ΓK).map (ψ ≫ φ)) := homotopyEquivalences_le_quasiIso _ _ _
    (T.homotopyEquivalences_mapHomologicalComplex_map _ ((CochainComplex.IsKInjective.quasiIso_iff (ψ ≫ φ)).mp hq))
  have := sectionComparison_iso π W F J
  erw [← isIso_comp_right_iff _ (Q.map ((sectionRestriction π W B K).hom ≫ (ΓK).map b)),
    Category.assoc, Category.assoc, ← section_action_eq F B π W t K b φ hφ,
    IsIso.inv_hom_id_assoc, ← Category.assoc, ← Q.map_comp, sectionComparison_naturality,
    Q.map_comp, Category.assoc, ← Q.map_comp, ← (T.mapHomologicalComplex _).map_comp]
  exact inferInstanceAs (IsIso (Q.map (sectionComparison π W F J) ≫ Q.map ((ΓK).map (ψ ≫ φ))))

end

end Masullo.ADIV.CoefficientReduction
