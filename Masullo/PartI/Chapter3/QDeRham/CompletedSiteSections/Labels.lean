module

public import Masullo.PartI.Chapter3.QDeRham.LabelledSite
import Masullo.PartI.Chapter3.EtaleDescent.Global.Fubini
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FilteredAlgebra
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FilteredRestriction

/-! Forgetting the finite generators in the site comparison of ADII, Theorem 8.2.1. -/

public section
noncomputable section

namespace Masullo.ADII.Site

open AlgebraicGeometry CategoryTheory Opposite Masullo.ADII.Affine Descent

local notation "SmSch" => smoothSchemes.FullSubcategory

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. An affine open with a choice of generators.
Arrows follow the direction of the restriction homomorphisms of rings. -/
structure LabelledOpen (Y : SmSch) where
  U : Y.obj.affineOpens
  V : generatingSets Γ(Y.obj, U.val)

namespace LabelledOpen

variable {Y : SmSch}

/-- A smaller open must contain the restrictions of all the original labels
among its chosen generators. -/
structure Restricts (i j : LabelledOpen Y) : Prop where
  inc : j.U.val ≤ i.U.val
  labels : ∀ v ∈ i.V.val, (Y.obj.presheaf.map (homOfLE inc).op) v ∈ j.V.val

instance instPreorderLabels : Preorder (LabelledOpen Y) where
  le := Restricts
  le_refl i := by
    refine ⟨le_rfl, ?_⟩
    exact Index.labels_id ⟨i.U, i.V, SimplexCategory.mk 0, 1, 1⟩
  le_trans i j k h₁ h₂ := by
    refine ⟨h₂.inc.trans h₁.inc, ?_⟩
    exact Index.labels_comp (i := ⟨k.U, k.V, SimplexCategory.mk 0, 1, 1⟩)
      (j := ⟨j.U, j.V, SimplexCategory.mk 0, 1, 1⟩) (k := ⟨i.U, i.V, SimplexCategory.mk 0, 1, 1⟩)
      ⟨h₂.inc, h₂.labels, 𝟙 _, le_rfl, le_rfl⟩
      ⟨h₁.inc, h₁.labels, 𝟙 _, le_rfl, le_rfl⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Forget the choice of generators in the
diagram of coefficient rings. -/
@[expose] def forgetLabels (Y : SmSch) : LabelledOpen Y ⥤ (Y.obj.affineOpens)ᵒᵖ where
  obj i := op i.U
  map f := (homOfLE (show _ ≤ _ from (show Restricts _ _ from leOfHom f).inc)).op

private theorem generators (U : Y.obj.affineOpens) :
    Nonempty (generatingSets Γ(Y.obj, U.val)) := by
  have := generatingSets_filtered ⟨_, smooth_open Y U⟩
  exact this.nonempty

private theorem common (U : Y.obj.affineOpens) (i j : LabelledOpen Y)
    (hi : U.val ≤ i.U.val) (hj : U.val ≤ j.U.val) :
    ∃ V : generatingSets Γ(Y.obj, U.val),
      i ≤ (⟨U, V⟩ : LabelledOpen Y) ∧ j ≤ (⟨U, V⟩ : LabelledOpen Y) := by
  classical
  obtain ⟨W⟩ := generators (Y := Y) U
  let r := Y.obj.presheaf.map (homOfLE hi).op
  let s := Y.obj.presheaf.map (homOfLE hj).op
  let V := W.val ∪ (i.V.val.image r ∪ j.V.val.image s)
  have hw : W.val ⊆ V := Finset.subset_union_left
  have hv : V ∈ generatingSets Γ(Y.obj, U.val) :=
    top_unique (W.property.symm.trans_le (Algebra.adjoin_mono hw))
  refine ⟨⟨V, hv⟩, ⟨hi, fun v h => ?_⟩, ⟨hj, fun v h => ?_⟩⟩
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r h))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem s h))

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The whole comma category over an affine open
is filtered. To compare two choices, first restrict both to the target open,
then enlarge one generating set there by both finite sets of restrictions. -/
theorem filtered_over (Y : SmSch) (U : (Y.obj.affineOpens)ᵒᵖ) :
    IsFiltered (CostructuredArrow (forgetLabels Y) U) := by
  refine { nonempty := ?_, cocone_objs := ?_, cocone_maps := ?_ }
  · intro a b
    obtain ⟨V, hi, hj⟩ := common U.unop a.left b.left
      (leOfHom a.hom.unop) (leOfHom b.hom.unop)
    refine ⟨CostructuredArrow.mk (S := forgetLabels Y) (Y := (⟨U.unop, V⟩ : LabelledOpen Y)) (T := U) (𝟙 U), ?_, ?_, trivial⟩
    · exact CostructuredArrow.homMk (homOfLE hi) (Subsingleton.elim _ _)
    · exact CostructuredArrow.homMk (homOfLE hj) (Subsingleton.elim _ _)
  · intro a b f g
    exact ⟨b, 𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  · obtain ⟨V⟩ := generators (Y := Y) U.unop
    exact ⟨CostructuredArrow.mk (S := forgetLabels Y) (Y := (⟨U.unop, V⟩ : LabelledOpen Y)) (T := U) (𝟙 U)⟩

/-- The projection can therefore be used to compute ordinary limits. -/
theorem initial (Y : SmSch) : (forgetLabels Y).Initial := by
  constructor
  intro U
  let := filtered_over Y U
  exact IsFiltered.isConnected _

local notation "Factors" Y:max => LabelledOpen Y × SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Separate the generators, simplex and
precisions. The opposite of the geometric index is the ring direction. -/
@[expose] def factors (Y : SmSch) : (Index Y)ᵒᵖ ⥤ Factors Y where
  obj i := (⟨i.unop.U, i.unop.V⟩, i.unop.a, op i.unop.m, op i.unop.n)
  map f := ⟨homOfLE (show Restricts _ _ from ⟨f.unop.inc, f.unop.labels⟩),
    f.unop.θ, (homOfLE f.unop.parameterLE).op, (homOfLE f.unop.factorialLE).op⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reassemble a labelled affine chart at the given simplex and precisions. -/
@[expose] def assemble (Y : SmSch) : Factors Y ⥤ (Index Y)ᵒᵖ where
  obj a := op ⟨a.1.U, a.1.V, a.2.1, a.2.2.1.unop, a.2.2.2.unop⟩
  map {a b} f :=
    let h : Restricts a.1 b.1 := leOfHom f.1
    Quiver.Hom.op (show Index.Hom _ _ from
      ⟨h.inc, h.labels, f.2.1, leOfHom f.2.2.1.unop, leOfHom f.2.2.2.unop⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The site index splits as the product
used in the successive limits. This uses all label and precision maps. -/
@[expose] def indexEquivalence (Y : SmSch) : (Index Y)ᵒᵖ ≌ Factors Y :=
  CategoryTheory.Equivalence.mk (factors Y) (assemble Y) (Iso.refl _) (Iso.refl _)

open Limits Higher Higher.IAlgebra

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

/-- The smooth ring of an affine open, contravariantly in the open. -/
@[expose] def affineRings (Y : SmSch) :
    (Y.obj.affineOpens)ᵒᵖ ⥤ smoothRings.FullSubcategory where
  obj U := ⟨_, smooth_open Y U.unop⟩
  map f := ObjectProperty.homMk
    (Y.obj.presheaf.map (homOfLE (show _ ≤ _ from (leOfHom f.unop : _ ≤ _))).op)
  map_id U := by
    apply ObjectProperty.hom_ext
    exact Y.obj.presheaf.map_id (op U.unop.val)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact Y.obj.presheaf.map_comp _ _

/-- The algebra map of an inclusion of labelled opens respects the chosen labels. -/
theorem restricts_labels {i j : LabelledOpen Y} (f : i ⟶ j) :
    ∀ x ∈ i.V.val, ((forgetLabels Y ⋙ affineRings Y).map f).hom.hom x ∈ j.V.val :=
  (show Restricts i j from leOfHom f).labels

/-- Relabelling depends only on the underlying map of smooth rings. -/
theorem labelStage_congr {A B : smoothRings.FullSubcategory} {f g : A ⟶ B}
    (h : f = g) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hf : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (hg : ∀ x ∈ V.val, g.hom.hom x ∈ W.val) :
    stageMap f V W hf = stageMap g V W hg := by
  subst h
  rfl

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The completed cosimplicial stage at each
labelled affine, with the substitution maps for simultaneous restrictions
of opens and enlargements of the chosen generators. -/
@[expose] def completed (Y : SmSch) :
    LabelledOpen Y ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh where
  obj i := finiteCech (stage ((forgetLabels Y ⋙ affineRings Y).obj i) i.V)
  map {i j} f := stageMap ((forgetLabels Y ⋙ affineRings Y).map f) i.V j.V (restricts_labels f)
  map_id i := (labelStage_congr ((forgetLabels Y ⋙ affineRings Y).map_id i) i.V i.V
    (restricts_labels (𝟙 i)) (fun _ h => h)).trans (stageMap_id (A := (forgetLabels Y ⋙ affineRings Y).obj i) i.V)
  map_comp {i j k} f g := by
    refine Eq.trans ?_ (stageMap_comp ((forgetLabels Y ⋙ affineRings Y).map f)
      ((forgetLabels Y ⋙ affineRings Y).map g) i.V j.V k.V
      (restricts_labels f) (restricts_labels g)).symm
    exact labelStage_congr ((forgetLabels Y ⋙ affineRings Y).map_comp f g) i.V k.V _ _

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The stage inclusions into the common
cosimplicial algebra are natural on the entire category of presentations. -/
@[expose] def toCommon (Y : SmSch) :
    completed Y ⟶ forgetLabels Y ⋙ affineRings Y ⋙ commonFunctor where
  app i := colimit.ι (stages ((forgetLabels Y ⋙ affineRings Y).obj i)) i.V
  naturality i j f := (ι_commonMap ((forgetLabels Y ⋙ affineRings Y).map f)
    i.V j.V (restricts_labels f)).symm

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. After algebra totalization this comparison
is a weak equivalence of diagrams, simultaneously on all the labelled opens. -/
theorem toCommon_weak (Y : SmSch) {M : DiscreteModel} (T : Totalization M) :
    diagramEquivalences weakEquivalences (LabelledOpen Y)
      (Functor.whiskerRight (toCommon Y) T.total) := by
  intro i
  exact (total_weak_iff T ((toCommon Y).app i)).mpr
    (quasiIso_stage ((forgetLabels Y ⋙ affineRings Y).obj i) i.V)

section

variable {C J : Type*} [Category* C] [Category* J]

private theorem transfer_point {W : MorphismProperty C} {A B : C} {X : J ⥤ C}
    (h : IsHomotopyLimit W X A) (f : A ⟶ B) (hf : W f) :
    IsHomotopyLimit W X B := by
  obtain ⟨c, h⟩ := h
  let := W.Q_inverts f hf
  let e := asIso (W.Q.map f)
  refine ⟨(derivedConst W J).map e.inv ≫ c, fun T => ?_⟩
  have key (g : W.Q.obj T ⟶ W.Q.obj B) :
      (derivedConst W J).map g ≫ (derivedConst W J).map e.inv ≫ c =
        (derivedConst W J).map (g ≫ e.inv) ≫ c := by
    rw [Functor.map_comp, Category.assoc]
  rw [funext key]
  exact (h T).comp e.symm.homToEquiv.bijective

end

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Simultaneously on the labelled opens,
taking the homotopy limit in the simplex variable recovers the restriction
of the affine algebra functor. The cone represents maps in the localization
of the whole category of diagrams. -/
theorem simplex_limit (Y : SmSch) {M : DiscreteModel} (T : Totalization M) :
    IsHomotopyLimit (diagramEquivalences weakEquivalences (LabelledOpen Y))
      ((completed Y ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip)
      (forgetLabels Y ⋙ affineRings Y ⋙ algebraFunctor T) := by
  exact transfer_point (totalization_limit_small T (LabelledOpen Y) (completed Y))
    (Functor.whiskerRight (toCommon Y) T.total) (toCommon_weak Y T)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Forgetting the presentation labels induces
an equivalence of the two homotopy-limit predicates, for any diagram of
strict algebras on the affine opens and any proposed value. -/
theorem limit_iff (Y : SmSch) (D : (Y.obj.affineOpens)ᵒᵖ ⥤ IAlgebra) (A : IAlgebra) :
    IsHomotopyLimit weakEquivalences (forgetLabels Y ⋙ D) A ↔
      IsHomotopyLimit weakEquivalences D A := by
  have : ∀ U, IsFiltered (CostructuredArrow (forgetLabels Y) U) := filtered_over Y
  have := IAlgebra.hasFilteredColimits
  have := IAlgebra.weakEquivalences_filteredColimits
  exact IsHomotopyLimit.filteredRestriction_iff (forgetLabels Y) weakEquivalences D A

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The simplex step and removal of generators
in the calculation of sections. The first limit is taken in the localization
of diagrams on the labelled opens. The second compares coherent cones over
those opens and over all affine opens, without compatible choices of labels. -/
theorem successive_limits (Y : SmSch) {M : DiscreteModel} (T : Totalization M) (A : IAlgebra) :
    ∃ B : LabelledOpen Y ⥤ IAlgebra,
      IsHomotopyLimit (diagramEquivalences weakEquivalences (LabelledOpen Y))
        ((completed Y ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip) B ∧
      (IsHomotopyLimit weakEquivalences B A ↔
        IsHomotopyLimit weakEquivalences (affineRings Y ⋙ algebraFunctor T) A) :=
  ⟨_, simplex_limit Y T, limit_iff Y (affineRings Y ⋙ algebraFunctor T) A⟩

end LabelledOpen
end Masullo.ADII.Site
