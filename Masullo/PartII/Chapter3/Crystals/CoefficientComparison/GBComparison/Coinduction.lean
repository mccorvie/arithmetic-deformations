module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Contraction
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Coinduction along the projection from a category of arrows

Over each object the extension is a product indexed by the arrows
out of its image. This makes it exact on modules. Applied to a constant
diagram, it gives the restriction of the right adjoint of evaluation.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u v w
section
variable {I : Type u} [Category.{v} I] {D : Type*} [Category.{w} D]
    (F : I ⥤ D) (T : D) {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape I A] [HasLimitsOfShape (CostructuredArrow F T) A]
    [∀ i j : D, HasProductsOfShape (i ⟶ j) A]
local notation "P" => CostructuredArrow.proj F T
local notation "E" => CostructuredArrow F T
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

variable [∀ Y : CostructuredArrow F T ⥤ A, (CostructuredArrow.proj F T).HasPointwiseRightKanExtension Y]

@[reducible] private def fibre (Y : E ⥤ A) (i : I) (g : F.obj i ⟶ T) :=
  Y.obj (CostructuredArrow.mk g)

private def fibreFan (Y : E ⥤ A) (i : I) : Fan (fibre F T Y i) :=
  Fan.mk (((P).ran.obj Y).obj i) fun g => ((P).ranCounit.app Y).app (CostructuredArrow.mk g)

private def fibreLeg (Y : E ⥤ A) (i : I) (s : Fan (fibre F T Y i))
    (a : StructuredArrow i P) : s.pt ⟶ Y.obj a.right :=
  s.proj (F.map a.hom ≫ a.right.hom) ≫ Y.map (CostructuredArrow.homMk a.hom rfl)

private theorem leg_eq (Y : E ⥤ A) (i : I) (s : Fan (fibre F T Y i))
    {g g' : F.obj i ⟶ T} {b : E} (f : CostructuredArrow.mk g ⟶ b)
    (f' : CostructuredArrow.mk g' ⟶ b) (h : f.left = f'.left) :
    s.proj g ≫ Y.map f = s.proj g' ≫ Y.map f' := by
  have hg : g = g' := (CostructuredArrow.w f).symm.trans
    ((congrArg (fun x => F.map x ≫ b.hom) h).trans (CostructuredArrow.w f'))
  subst g'
  rw [CostructuredArrow.hom_ext f f' h]

private theorem fibreLeg_nat (Y : E ⥤ A) (i : I) (s : Fan (fibre F T Y i))
    {a b : StructuredArrow i P} (f : a ⟶ b) :
    fibreLeg F T Y i s a ≫ Y.map f.right = fibreLeg F T Y i s b := by
  have hb : a.hom ≫ f.right.left = b.hom := StructuredArrow.w f
  unfold fibreLeg
  erw [Category.assoc, ← Y.map_comp]
  exact leg_eq F T Y i s _ _ hb

private def fibreIsLimit (Y : E ⥤ A) (i : I) : IsLimit (fibreFan F T Y i) := by
  let l := (P).isPointwiseRightKanExtensionRanCounit Y i
  let c (s : Fan (fibre F T Y i)) : Cone (StructuredArrow.proj i P ⋙ Y) :=
    { pt := s.pt
      π := { app := fibreLeg F T Y i s
             naturality := fun _ _ f => (Category.id_comp _).trans (fibreLeg_nat F T Y i s f).symm } }
  refine Fan.IsLimit.mk _ (fun s => l.lift (c s)) ?_ ?_
  · intro s g
    let a : StructuredArrow i P := StructuredArrow.mk (Y := CostructuredArrow.mk g) (𝟙 i)
    have h := l.fac (c s) a
    change l.lift (c s) ≫ ((P).ran.obj Y).map (𝟙 i) ≫ _ = fibreLeg F T Y i s a at h
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    refine h.trans ?_
    exact (leg_eq F T Y i s (g := F.map (𝟙 i) ≫ g) (b := CostructuredArrow.mk g)
      (CostructuredArrow.homMk (𝟙 i) rfl) (𝟙 (CostructuredArrow.mk g)) rfl).trans
      (by rw [Y.map_id, Category.comp_id])
  · intro s m hm
    apply l.hom_ext
    intro a
    rw [l.fac]
    let b : E := CostructuredArrow.mk (F.map a.hom ≫ a.right.hom)
    let f : b ⟶ a.right := CostructuredArrow.homMk a.hom rfl
    change m ≫ ((P).ran.obj Y).map a.hom ≫ ((P).ranCounit.app Y).app a.right = _
    have h : ((P).ran.obj Y).map a.hom ≫ ((P).ranCounit.app Y).app a.right =
        ((P).ranCounit.app Y).app b ≫ Y.map f := ((P).ranCounit.app Y).naturality f
    erw [h, ← Category.assoc]
    exact (hm (F.map a.hom ≫ a.right.hom)) =≫ Y.map f

private def fibreIso (Y : E ⥤ A) (i : I) :
    ((P).ran.obj Y).obj i ≅ ∏ᶜ (fibre F T Y i) :=
  (fibreIsLimit F T Y i).conePointUniqueUpToIso (productIsProduct _)

private theorem fibreIso_π (Y : E ⥤ A) (i : I) (g : F.obj i ⟶ T) :
    (fibreIso F T Y i).hom ≫ Pi.π _ g = ((P).ranCounit.app Y).app (CostructuredArrow.mk g) :=
  (fibreIsLimit F T Y i).conePointUniqueUpToIso_hom_comp (productIsProduct _) (Discrete.mk g)

private theorem fibre_exact [∀ i j : D, HasExactLimitsOfShape (Discrete (i ⟶ j)) A] :
    ((P).ran (H := A)).PreservesHomology := by
  have : ((P).ran (H := A)).PreservesEpimorphisms := by
    constructor
    intro Y Z f hf
    rw [NatTrans.epi_iff_epi_app]
    intro i
    let α : Discrete.functor (fibre F T Y i) ⟶ Discrete.functor (fibre F T Z i) :=
      Discrete.natTrans fun g => f.app (CostructuredArrow.mk g.as)
    have (g : Discrete (F.obj i ⟶ T)) : Epi (α.app g) :=
      inferInstanceAs (Epi (f.app (CostructuredArrow.mk g.as)))
    have : Epi α := NatTrans.epi_of_epi_app α
    have e : ((P).ran.map f).app i ≫ (fibreIso F T Z i).hom =
        (fibreIso F T Y i).hom ≫ lim.map α := by
      apply Pi.hom_ext
      intro g
      erw [Category.assoc, fibreIso_π, Category.assoc, limit.map_π _ (Discrete.mk g),
        ← Category.assoc, fibreIso_π]
      exact NatTrans.congr_app ((P).ranCounit.naturality f) (CostructuredArrow.mk g)
    rw [← Iso.eq_comp_inv] at e
    rw [e]
    infer_instance
  exact CategoryTheory.Functor.preservesHomology_of_preservesEpis_and_kernels _

private def coinducedIso (M : A) :
    (P).ran.obj ((Functor.const E).obj M) ≅ F ⋙ (evaluationRightAdjoint A T).obj M := by
  let Y := (Functor.const E).obj M
  refine NatIso.ofComponents (fun i => fibreIso F T Y i) ?_
  intro i j f
  apply Pi.hom_ext
  intro g
  let a : E := CostructuredArrow.mk (F.map f ≫ g)
  let b : E := CostructuredArrow.mk g
  let t : a ⟶ b := CostructuredArrow.homMk f rfl
  have e : ((P).ran.obj Y).map f ≫ ((P).ranCounit.app Y).app b =
      ((P).ranCounit.app Y).app a ≫ 𝟙 _ := ((P).ranCounit.app Y).naturality t
  erw [Category.assoc, fibreIso_π, Category.assoc, Pi.lift_comp_π, fibreIso_π]
  exact e.trans (Category.comp_id _)

/-- A coinduced diagram restricts to a limit-acyclic diagram when the
category of arrows to the inducing object admits a contraction or is empty. -/
theorem coinduced_zero
    [∀ i j : D, HasExactLimitsOfShape (Discrete (i ⟶ j)) A]
    [EnoughInjectives (I ⥤ A)] [EnoughInjectives (CostructuredArrow F T ⥤ A)]
    (h : Nonempty (E) → ∃ o : E, Zigzag (𝟭 (E)) ((Functor.const E).obj o))
    (M : A) (n : ℕ) (hn : 0 < n) :
    IsZero ((lim.rightDerived n).obj (F ⋙ (evaluationRightAdjoint A T).obj M)) := by
  let Y := (Functor.const E).obj M
  let R := (P).ran (H := A)
  let L := lim (J := I) (C := A)
  have : R.PreservesHomology := fibre_exact F T
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms ((P).ranAdjunction A)
  have e := (Functor.rightDerivedIsoOfNatIso ((P).ranCompLimIso (H := A)) n).app Y
  refine IsZero.of_iso ?_
    ((L.rightDerived n).mapIso (coinducedIso F T M).symm ≪≫
      (Functor.rightDerivedCompIsoOfPreservesInjectiveObjects R L Y n).symm ≪≫ e ≪≫
      (InjectiveResolution.of Y).isoRightDerivedObj lim n)
  cases isEmpty_or_nonempty (E) with
  | inl hem =>
    apply (exactAt_iff_isZero_homology _ _).mp
    apply ExactAt.of_isZero
    rw [IsZero.iff_id_eq_zero]
    apply limit.hom_ext
    exact fun i => isEmptyElim i
  | inr hne =>
    obtain ⟨o, ho⟩ := h hne
    exact contracted_limit o ho M (InjectiveResolution.of Y) n hn

end
end Masullo.ADIV.CoefficientReduction
