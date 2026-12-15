module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Resolution
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Taking the two precision limits simultaneously

ADIV v1, Corollary 4.1.5, p. 21 and Complete, Corollary II.3.4.1.4, p. 184.
The same finite-diagram resolution works for all charts and all simplex
degrees. We take the two precision limits before restricting to any open.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
universe u
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ

section
variable (C : Type u) [SmallCategory C] (A : Type u) [CommRing A]

/-- Take a limit over both precisions at each fixed index of C. -/
@[expose] def precisionLimit :
    (C × Prec ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight C _ _).obj lim

/-- Taking the two limits is right adjoint to ignoring the precision indices. -/
def precisionAdjunction :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.fst C Prec) ⊣
      precisionLimit C A := by
  let a := (constLimAdj (J := Prec) (C := ModuleCat.{u} A)).whiskerRight C
  let b : (Functor.uncurry : (C ⥤ Prec ⥤ ModuleCat.{u} A) ⥤ _) ⊣ Functor.curry :=
    Functor.currying.toAdjunction
  refine (a.comp b).ofNatIsoLeft (NatIso.ofComponents (fun M =>
    NatIso.ofComponents (fun i => Iso.refl (M.obj i.1)) ?_) ?_)
  · intro i j g
    exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · intro M M' g
    ext i : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Under the precision adjunction the counit is the projection onto
the indicated finite module. -/
theorem precisionAdjunction_counit (M : C × Prec ⥤ ModuleCat.{u} A) (p : C) (r : Prec) :
    ((precisionAdjunction C A).counit.app M).app (p, r) =
      limit.π ((Functor.curry.obj M).obj p) r := by
  simp [precisionAdjunction, Adjunction.ofNatIsoLeft, constLimAdj]
  rfl

/-- Limits in the precision directions are additive. -/
theorem precisionLimit_additive : (precisionLimit C A).Additive :=
  (precisionAdjunction C A).right_adjoint_additive

/-- The precision limit preserves injectives in the category of diagrams. -/
theorem precisionLimit_injectives : (precisionLimit C A).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (precisionAdjunction C A)

private theorem eval_injectives (c : C) :
    ((evaluation C (Prec ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (Prec ⥤ ModuleCat.{u} A) c).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint (Prec ⥤ ModuleCat.{u} A) c).map g).app j) := by
      let D := Discrete (c ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := Prec ⥤ ModuleCat.{u} A)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ c)

/-- A global injective diagram restricts to an injective tower at each
chart and simplex. This is evaluation in a category of tower-valued functors. -/
theorem precisionTower_injectives (c : C) :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (CategoryTheory.Prod.sectR c Prec)).PreservesInjectiveObjects := by
  have : (Functor.curry : (C × Prec ⥤ ModuleCat.{u} A) ⥤ _).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      Functor.currying.toAdjunction
  have := eval_injectives C A c
  exact inferInstanceAs (((Functor.curry : (C × Prec ⥤ ModuleCat.{u} A) ⥤ _) ⋙
    (evaluation C (Prec ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects)

end

section
attribute [local instance] precisionLimit_additive precisionLimit_injectives precisionTower_injectives
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}
  (H : CoefficientSheaf F) (I : InjectiveResolution (finiteDiagram H))
local notation "Pairs" => DiagonalChart f × SimplexCategory

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The coefficient diagram after taking
the limits over the adic and factorial precisions, still over A. -/
@[expose] def completedDiagram : Pairs ⥤ ModuleCat.{u} A :=
  (precisionLimit Pairs A).obj (finiteDiagram H)

/-- The modules in the completed diagram are the ordinary limits of the
actual coefficient towers. -/
theorem completedDiagram_obj (p : Pairs) :
    (completedDiagram H).obj p = limit (coefficientTower H p.1 p.2) := rfl

/-- The completed restrictions commute with every finite projection. -/
theorem completedDiagram_map {p q : Pairs} (g : p ⟶ q) (r : Prec) :
    (completedDiagram H).map g ≫ limit.π (coefficientTower H q.1 q.2) r =
      limit.π (coefficientTower H p.1 p.2) r ≫ (finiteDiagram H).map (g, 𝟙 r) := by
  let M : Pairs × Prec ⥤ ModuleCat.{u} A := finiteDiagram H
  exact limit.map_π ((Functor.curry.obj M).map g) r

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The augmentation of the objectwise
precision limit is a quasi-isomorphism of full chart and simplex diagrams.
The surjectivity argument applies to the restrictions of I itself. -/
theorem precisionLimit_quasiIso :
    QuasiIso (((precisionLimit Pairs A).mapHomologicalComplex (.up ℕ)).map I.ι) := by
  rw [quasiIso_iff_evaluation]
  intro p
  let E := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.sectR p Prec)
  let L := lim (J := Prec) (C := ModuleCat.{u} A)
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  exact quasiIso_after_exact E L I ((coefficient_precision_derived_limit H p.1 p.2).2
    (E.mapInjectiveResolution I))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On taking both precision limits the
given finite-diagram resolution resolves the completed diagram. -/
@[expose] def completedResolution : InjectiveResolution (completedDiagram H) where
  cocomplex := ((precisionLimit Pairs A).mapHomologicalComplex _).obj I.cocomplex
  injective n := (precisionLimit Pairs A).injective_obj_of_injective (I.injective n)
  ι := Stacks.RightDerivedComp.mapι (precisionLimit Pairs A) I
  quasiIso := (quasiIso_mapι_iff _ _).mpr (precisionLimit_quasiIso H I)

/-- The augmentation on the completed modules restricts at every finite
level to the original augmentation. -/
theorem completedResolution_zero (p : Pairs) (r : Prec) :
    ((completedResolution H I).ι.f 0).app p ≫
        limit.π ((Functor.curry.obj (I.cocomplex.X 0)).obj p) r =
      limit.π (coefficientTower H p.1 p.2) r ≫ (I.ι.f 0).app (p, r) := by
  have e := NatTrans.congr_app (Stacks.RightDerivedComp.mapι_f_zero (precisionLimit Pairs A) I) p
  exact (congrArg (· ≫ limit.π ((Functor.curry.obj (I.cocomplex.X 0)).obj p) r) e).trans
    (limit.map_π ((Functor.curry.map (I.ι.f 0)).app p) r)

end
end Masullo.ADIV.CoefficientReduction
