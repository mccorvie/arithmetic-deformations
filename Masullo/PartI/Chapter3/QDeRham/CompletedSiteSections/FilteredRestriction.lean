module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Localization.Adjunction

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 8.2.1, p. 18 (`thm:s2-site`, TeX lines 1162–1181).

We use the direction of restriction of rings. For the projection forgetting
generators, each pointwise left Kan extension is computed over a filtered
category. This lets the adjunction descend to the localizations of the
diagram categories. Its counit on constants gives the comparison of
coherent cones. -/

public section

namespace Masullo.ADII.Higher.IAlgebra

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Localization.Construction

namespace FilteredRestriction

section Adjunction

variable {B E : Type*} [Category* B] [Category* E] {L : B ⥤ E} {R : E ⥤ B}

/-- At a source where the counit is invertible, the right adjoint induces
a bijection on maps to any target. -/
theorem map_bijective_of_counit (adj : L ⊣ R) (X Y : E) [IsIso (adj.counit.app X)] :
    Function.Bijective (fun f : X ⟶ Y => R.map f) := by
  have eq (f : X ⟶ Y) :
      R.map f = adj.homEquiv (R.obj X) Y (adj.counit.app X ≫ f) := by
    rw [adj.homEquiv_apply, R.map_comp, ← Category.assoc, adj.right_triangle_components,
      Category.id_comp]
  rw [funext eq]
  exact (adj.homEquiv _ _).bijective.comp (asIso (adj.counit.app X)).symm.homFromEquiv.bijective

/-- The same bijection holds after localization if both adjoints descend.
Only the counit at the given source needs to be invertible. -/
theorem localized_map_bijective (adj : L ⊣ R) (U : MorphismProperty B) (V : MorphismProperty E)
    (hL : U.IsInvertedBy (L ⋙ V.Q)) (hR : V.IsInvertedBy (R ⋙ U.Q))
    (X Y : E) [IsIso (adj.counit.app X)] :
    Function.Bijective (fun f : V.Q.obj X ⟶ V.Q.obj Y => (lift _ hR).map f) := by
  let L' := lift _ hL
  let R' := lift _ hR
  let : CatCommSq L U.Q V.Q L' := ⟨(eqToIso (fac _ hL)).symm⟩
  let : CatCommSq R V.Q U.Q R' := ⟨(eqToIso (fac _ hR)).symm⟩
  have : IsIso ((adj.localization U.Q U V.Q V L' R').counit.app (V.Q.obj X)) := by
    rw [adj.localization_counit_app]
    infer_instance
  exact map_bijective_of_counit (adj.localization U.Q U V.Q V L' R') _ _

end Adjunction

section KanExtension

variable {J K : Type} [SmallCategory J] [SmallCategory K] (b : J ⥤ K)
  [∀ k, IsFiltered (CostructuredArrow b k)]
  {C : Type*} [Category* C] [HasFilteredColimitsOfSize.{0,0} C]

/-- The constant diagram is its own pointwise left Kan extension along
`b`, since each comma category is nonempty and connected. -/
theorem lan_counit_const_isIso (A : C) :
    IsIso ((b.lanAdjunction C).counit.app ((Functor.const K).obj A)) := by
  rw [b.isIso_lanAdjunction_counit_app_iff]
  let F := (Functor.const K).obj A
  let E := Functor.LeftExtension.mk F (𝟙 (b ⋙ F))
  suffices h : E.IsPointwiseLeftKanExtension from h.isLeftKanExtension
  intro k
  have := IsFiltered.isConnected (CostructuredArrow b k)
  exact IsColimit.ofIsoColimit (isColimitConstCocone (CostructuredArrow b k) A)
    (Cocone.ext (Iso.refl A) (fun _ => rfl))

/-- Apply stability under filtered colimits to the two pointwise Kan
extension cocones. The comparison on their vertices is the Kan extension
of the given transformation evaluated at the chosen object. -/
theorem lan_preserves (W : MorphismProperty C) [W.IsStableUnderFilteredColimits.{0,0}] :
    diagramEquivalences W J ≤ (diagramEquivalences W K).inverseImage b.lan := by
  intro F G f hf k
  let E (X : J ⥤ C) := Functor.LeftExtension.mk (b.lan.obj X) (b.lanUnit.app X)
  have hE (X : J ⥤ C) : IsColimit ((E X).coconeAt k) :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ (b.lanUnit.app X) k
  refine MorphismProperty.IsStableUnderColimitsOfShape.condition (W := W)
    _ _ _ _ (hE F) (hE G) (Functor.whiskerLeft (CostructuredArrow.proj b k) f)
    (fun i => hf i.left) ((b.lan.map f).app k) ?_
  intro i
  have eq : f.app i.left ≫ (b.lanUnit.app G).app i.left =
      (b.lanUnit.app F).app i.left ≫ (b.lan.map f).app (b.obj i.left) :=
    congr_app (b.lanUnit.naturality f) i.left
  change ((b.lanUnit.app F).app i.left ≫ (b.lan.obj F).map i.hom) ≫ (b.lan.map f).app k =
    f.app i.left ≫ (b.lanUnit.app G).app i.left ≫ (b.lan.obj G).map i.hom
  rw [Category.assoc, (b.lan.map f).naturality, ← Category.assoc, ← eq, Category.assoc]

end KanExtension

section Restriction

variable {J K : Type} [SmallCategory J] [SmallCategory K] (b : J ⥤ K)
  {C : Type*} [Category* C] (W : MorphismProperty C)

/-- Restriction respects objectwise weak equivalences and hence induces
a functor between the localizations of diagram categories. -/
theorem restriction_inverts :
    (diagramEquivalences W K).IsInvertedBy
      ((Functor.whiskeringLeft J K C).obj b ⋙ (diagramEquivalences W J).Q) :=
  fun _ _ _ hf => (diagramEquivalences W J).Q_inverts _ (fun j => hf (b.obj j))

/-- Localized restriction commutes with the derived constant functors,
including their action on all morphisms in the localization. -/
theorem derivedConst_restriction :
    derivedConst W K ⋙ lift _ (restriction_inverts b W) = derivedConst W J := by
  apply uniq
  have hK : W.Q ⋙ derivedConst W K = Functor.const K ⋙ (diagramEquivalences W K).Q :=
    fac _ (const_inverts W K)
  have hJ : W.Q ⋙ derivedConst W J = Functor.const J ⋙ (diagramEquivalences W J).Q :=
    fac _ (const_inverts W J)
  rw [← Functor.assoc, hK, Functor.assoc, fac, hJ]
  rfl

variable [∀ k, IsFiltered (CostructuredArrow b k)]
  [HasFilteredColimitsOfSize.{0,0} C] [W.IsStableUnderFilteredColimits.{0,0}]

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Restricting along the projection is
bijective on coherent cones from every test object. -/
theorem restriction_bijective (D : K ⥤ C) (T : C) :
    Function.Bijective (fun f : (derivedConst W K).obj (W.Q.obj T) ⟶
      (diagramEquivalences W K).Q.obj D => (lift _ (restriction_inverts b W)).map f) := by
  have hL : (diagramEquivalences W J).IsInvertedBy (b.lan ⋙ (diagramEquivalences W K).Q) :=
    fun _ _ f hf => (diagramEquivalences W K).Q_inverts _ (lan_preserves b W f hf)
  have := lan_counit_const_isIso b T
  have hT : (derivedConst W K).obj (W.Q.obj T) =
      (diagramEquivalences W K).Q.obj ((Functor.const K).obj T) :=
    Functor.congr_obj (fac _ (const_inverts W K)) T
  rw [hT]
  exact localized_map_bijective (b.lanAdjunction C) _ _ hL (restriction_inverts b W) _ _

end Restriction

end FilteredRestriction

open FilteredRestriction

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Forgetting the finite generating sets
does not change the homotopy limit. In general it suffices that the
costructured arrow categories be filtered and that small filtered
colimits preserve objectwise weak equivalences. -/
theorem IsHomotopyLimit.filteredRestriction_iff {J K : Type} [SmallCategory J] [SmallCategory K]
    (b : J ⥤ K) [∀ k, IsFiltered (CostructuredArrow b k)]
    {C : Type*} [Category* C] (W : MorphismProperty C) [HasFilteredColimitsOfSize.{0,0} C]
    [W.IsStableUnderFilteredColimits.{0,0}] (D : K ⥤ C) (A : C) :
    IsHomotopyLimit W (b ⋙ D) A ↔ IsHomotopyLimit W D A := by
  let R := lift _ (restriction_inverts b W)
  have hD : R.obj ((diagramEquivalences W K).Q.obj D) =
      (diagramEquivalences W J).Q.obj (b ⋙ D) :=
    Functor.congr_obj (fac _ (restriction_inverts b W)) D
  unfold IsHomotopyLimit
  rw [← derivedConst_restriction b W, ← hD]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := (restriction_bijective b W D A).surjective c
    refine ⟨d, fun T => ?_⟩
    apply (Function.Bijective.of_comp_iff' (restriction_bijective b W D T) _).mp
    simpa only [Function.comp_def, Functor.map_comp, Functor.comp_map] using hc T
  · rintro ⟨c, hc⟩
    refine ⟨R.map c, fun T => ?_⟩
    simpa only [R, Function.comp_def, Functor.map_comp, Functor.comp_map] using
      (restriction_bijective b W D T).comp (hc T)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. For the integral algebra model it suffices
to check the map of the chosen colimits. Singleton quasi-isomorphisms
are invariant under changing either colimit by an isomorphism. -/
theorem IsHomotopyLimit.weakEquivalences_filteredRestriction_iff
    {J K : Type} [SmallCategory J] [SmallCategory K]
    (b : J ⥤ K) [∀ k, IsFiltered (CostructuredArrow b k)]
    (has : HasFilteredColimitsOfSize.{0,0} IAlgebra)
    (hcolim : ∀ (I : Type) [SmallCategory I] [IsFiltered I] {F G : I ⥤ IAlgebra} (f : F ⟶ G),
      (∀ i, weakEquivalences (f.app i)) → weakEquivalences (colimMap f))
    (D : K ⥤ IAlgebra) (A : IAlgebra) :
    IsHomotopyLimit weakEquivalences (b ⋙ D) A ↔ IsHomotopyLimit weakEquivalences D A := by
  have : weakEquivalences.RespectsIso := by
    change ((HomologicalComplex.quasiIso _ _).inverseImage underlying).RespectsIso
    infer_instance
  have : weakEquivalences.IsStableUnderFilteredColimits.{0,0} := by
    constructor
    intro I _ _
    constructor
    intro F G c d hc hd f hf φ hφ
    refine (weakEquivalences.arrow_mk_iso_iff (f := colimMap f) (g := φ) ?_).mp (hcolim I f hf)
    refine Arrow.isoMk ((colimit.isColimit F).coconePointUniqueUpToIso hc)
      ((colimit.isColimit G).coconePointUniqueUpToIso hd) ?_
    apply colimit.hom_ext
    intro i
    erw [colimit.comp_coconePointUniqueUpToIso_hom_assoc, ι_colimMap_assoc,
      colimit.comp_coconePointUniqueUpToIso_hom, hφ]
  exact filteredRestriction_iff b weakEquivalences D A

end Masullo.ADII.Higher.IAlgebra
