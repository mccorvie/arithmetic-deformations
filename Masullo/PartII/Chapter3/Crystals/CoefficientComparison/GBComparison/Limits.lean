module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.GuitartExact.KanExtension
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.AcyclicQuasiIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-! # Comparison over all opens, including higher limits -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {I O : Type u} [SmallCategory I] [SmallCategory O] [Quiver.IsThin O]
  {D : Type (u+1)} [Category.{u} D] (R : I ⥤ D) (π : I ⥤ O) (r : D ⥤ O)
  {A : Type*} [Category* A]

private theorem square_exact (w : TwoSquare π R (𝟭 O) r)
    (h : ∀ W t, (W ⟶ r.obj t) → ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
      Zigzag (𝟭 _) ((Functor.const _).obj o)) : w.GuitartExact := by
  rw [TwoSquare.guitartExact_iff_isConnected_downwards]
  intro W t g
  let C := CostructuredArrow (StructuredArrow.proj W π ⋙ R) t
  let F : C ⥤ w.CostructuredArrowDownwards g :=
    { obj := fun x => TwoSquare.CostructuredArrowDownwards.mk w g x.left.right x.left.hom
        x.hom (Subsingleton.elim _ _)
      map := fun p => CostructuredArrow.homMk p.left (by
        ext
        exact CostructuredArrow.w p)
      map_id := fun _ => by ext; rfl
      map_comp := fun _ _ => by ext; rfl }
  have hs : Function.Surjective F.obj := by
    intro y
    obtain ⟨i,a,b,_,rfl⟩ := TwoSquare.CostructuredArrowDownwards.mk_surjective y
    exact ⟨CostructuredArrow.mk (Y := StructuredArrow.mk a) b, rfl⟩
  obtain ⟨o,ho⟩ := h W t g
  have : Nonempty (w.CostructuredArrowDownwards g) := ⟨F.obj o⟩
  apply zigzag_isConnected
  intro x y
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  apply zigzag_obj_of_zigzag F
  exact (zigzag_obj_of_zigzag ((evaluation C C).obj a) ho).trans
    (zigzag_obj_of_zigzag ((evaluation C C).obj b) ho).symm

/-- Ordinary sections agree naturally in the open and in the presheaf. -/
def chartRanIso [HasLimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u+1} A]
    (e : R ⋙ r ≅ π)
    (h : ∀ W t, (W ⟶ r.obj t) → ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
      Zigzag (𝟭 _) ((Functor.const _).obj o)) :
    r.ran ≅ (Functor.whiskeringLeft _ _ A).obj R ⋙ π.ran := by
  let w : TwoSquare π R (𝟭 O) r := e.inv
  have : w.GuitartExact := square_exact R π r w h
  exact asIso (w.ranBaseChange (D := A))

variable [Abelian A] [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]

private theorem lan_mono_of_closed {C J : Type u} [SmallCategory C] [SmallCategory J] (L : C ⥤ J) [L.Full] [L.Faithful]
    (h : ∀ {i : C} {j : J}, (L.obj i ⟶ j) → ∃ k, L.obj k = j) :
    (L.lan (H := A)).PreservesMonomorphisms := by
  constructor
  intro M M' a ha
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro j
  by_cases t : Nonempty (CostructuredArrow L j)
  · obtain ⟨g⟩ := t
    obtain ⟨i, rfl⟩ := h g.hom
    have e := congr_app (L.lanUnit.naturality a) i
    change a.app i ≫ (L.lanUnit.app M').app i =
      (L.lanUnit.app M).app i ≫ (L.lan.map a).app (L.obj i) at e
    rw [← IsIso.inv_comp_eq] at e
    rw [← e]
    infer_instance
  · have hz : IsZero ((L.lan.obj M).obj j) := by
      rw [IsZero.iff_id_eq_zero]
      apply (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit M j).hom_ext
      intro g
      exact (t ⟨g⟩).elim
    exact ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩

private theorem open_inj (W : O) :
    ((Functor.whiskeringLeft _ _ A).obj (StructuredArrow.proj W π)).PreservesInjectiveObjects := by
  let L := StructuredArrow.proj W π
  have : L.Full := ⟨fun g => ⟨StructuredArrow.homMk g (Subsingleton.elim _ _), rfl⟩⟩
  have : (L.lan (H := A)).PreservesMonomorphisms :=
    lan_mono_of_closed L (fun {i j} g => ⟨StructuredArrow.mk (i.hom ≫ π.map g), rfl⟩)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (L.lanAdjunction (A))

private def ranAt (W : O) :
    π.ran ⋙ (evaluation _ A).obj W ≅
      (Functor.whiskeringLeft _ _ A).obj (StructuredArrow.proj W π) ⋙ lim :=
  NatIso.ofComponents (fun M => π.ranObjObjIsoLimit M W) (by
      intro M M' α
      apply limit.hom_ext
      intro i
      change ((π.ran.map α).app W ≫ (π.ranObjObjIsoLimit M' W).hom) ≫ _ =
        ((π.ranObjObjIsoLimit M W).hom ≫ lim.map (Functor.whiskerLeft _ α)) ≫ _
      erw [Category.assoc, π.ranObjObjIsoLimit_hom_π, Category.assoc, limit.map_π,
        π.ranObjObjIsoLimit_hom_π_assoc]
      rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
      exact _ ≫= NatTrans.congr_app (π.ranCounit.naturality α) i.right)

variable [EnoughInjectives A] [HasLimitsOfSize.{u+1,u+1} A]
    [∀ S : Type u, HasExactLimitsOfShape (Discrete S) A]
    [∀ S : Type (u+1), HasExactLimitsOfShape (Discrete S) A]

private theorem chartAcyclic (e : R ⋙ r ≅ π)
    (h : ∀ W t, (W ⟶ r.obj t) → ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
      Zigzag (𝟭 _) ((Functor.const _).obj o))
    (W : O) (Y : D ⥤ A) [Injective Y] :
    letI : EnoughInjectives (I ⥤ A) := enoughDiagrams
    (π.ran ⋙ (evaluation _ A).obj W).rightAcyclic (R ⋙ Y) := by
  let : EnoughInjectives (I ⥤ A) := enoughDiagrams
  let : EnoughInjectives (StructuredArrow W π ⥤ A) := enoughDiagrams
  let U := (Functor.whiskeringLeft _ _ A).obj (StructuredArrow.proj W π)
  have : U.PreservesInjectiveObjects := open_inj π W
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  have hh (t : D) (s : Nonempty (CostructuredArrow (StructuredArrow.proj W π ⋙ R) t)) :=
    h W t (s.some.left.hom ≫ e.inv.app _ ≫ r.map s.some.hom)
  exact IsZero.of_iso (restriction_zero _ hh Y n hn)
    ((Functor.rightDerivedIsoOfNatIso (ranAt π W) n).app (R ⋙ Y) ≪≫
      Functor.rightDerivedCompIsoOfPreservesInjectiveObjects U lim (R ⋙ Y) n)

/-- The restriction of a resolution of presheaves can be compared to
an injective diagram resolution before taking sections on all opens. -/
theorem chartRan_quasiIso (e : R ⋙ r ≅ π)
    (h : ∀ W t, (W ⟶ r.obj t) → ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
      Zigzag (𝟭 _) ((Functor.const _).obj o))
    {Y : CochainComplex (D ⥤ A) ℤ} [Y.IsStrictlyGE 0] [∀ n, Injective (Y.X n)]
    {J : CochainComplex (I ⥤ A) ℤ} [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)]
    (f : (((Functor.whiskeringLeft _ _ A).obj R).mapHomologicalComplex _).obj Y ⟶ J)
    [QuasiIso f] : QuasiIso ((π.ran.mapHomologicalComplex _).map f) := by
  let : EnoughInjectives (I ⥤ A) := enoughDiagrams
  apply (quasiIso_iff_evaluation _).mpr
  intro W
  let T := π.ran ⋙ (evaluation _ A).obj W
  let P := (Functor.whiskeringLeft _ _ A).obj R
  have hp : CochainComplex.plus _ ((P.mapHomologicalComplex _).obj Y) :=
    ⟨0, by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun i hi => P.map_isZero (Y.isZero_of_isStrictlyGE 0 i hi)⟩
  exact T.quasiIso_mapHomologicalComplex_of_rightAcyclic f hp ⟨0, inferInstance⟩
    (fun n => chartAcyclic R π r e h W (Y.X n)) (fun n => T.rightAcyclic_of_injective _)

end Masullo.ADIV.CoefficientReduction
