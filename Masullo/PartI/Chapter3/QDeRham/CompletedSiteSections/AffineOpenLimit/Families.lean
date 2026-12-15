module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Fubini
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellNatural
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellUnit
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAssoc
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAug
import Masullo.PartI.Chapter1.TaylorModel.Totalization.OrdinalContractions
import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonHomotopy
import Masullo.PartI.Chapter1.TaylorModel.Weights.TotalSwap
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Simultaneous comparison of coherent algebra cones

ADII v1, Theorem 8.2.1, p. 18. For the cosimplicial replacement over the
affine basis the coefficients have already been totalized. We use the
integral weights of §7.2 on these algebras. The ordinal sum criterion
applies pointwise in the parameter category, including a walking arrow.
-/

noncomputable section
namespace Masullo.ADII.Site.OpenLimit
open CategoryTheory Limits Masullo.ADII.Affine Higher Higher.IAlgebra Higher.Weighted Descent
local notation "Δ" => SimplexCategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "W" => weakEquivalences
local notation:max "V[" J "]" => diagramEquivalences weakEquivalences J

private theorem multiplicative : (W).IsMultiplicative :=
  inferInstanceAs
    (((HomologicalComplex.quasiIso (ModuleCat Sh) (ComplexShape.up ℤ)).inverseImage
      underlying).IsMultiplicative)

private structure Integral where
  F : (Δ ⥤ IAlgebra) ⥤ IAlgebra
  weak : ∀ {X Y} (f : X ⟶ Y), V[Δ] f → W (F.map f)
  unit : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ F
  unit_weak : ∀ A, W (unit.app A)
  front : ∀ X m, W (F.map (frontRow X m))
  back : ∀ X m, W (F.map (backColumn X m))
  swap : ∀ {X Y : Δ ⥤ Δ ⥤ IAlgebra} (f : X ⟶ Y),
    W (F.map (Functor.whiskerRight ((flipFunctor _ _ _).map f) F)) →
    W (F.map (Functor.whiskerRight f F))

section
variable (E : WeightDiagram (CommRingCat.of Sh)) (ops : E.toSimplexWeights.Operations)
local notation "T" => E.toSimplexWeights.integral ops
local notation "L" => E.toSimplexWeights.total oneI

private theorem iterated {X Y : Δ ⥤ Δ ⥤ IAlgebra} (f : X ⟶ Y) :
    W ((T).map (Functor.whiskerRight f T)) ↔
      QuasiIso ((L).map (Functor.whiskerRight
        (Functor.whiskerRight f ((Functor.whiskeringRight Δ _ _).obj underlying)) L)) := by
  rw [SimplexWeights.integral_weak_iff]
  let e := E.toSimplexWeights.integralUnderlying ops
  let i := (Functor.whiskeringRight Δ _ _).mapIso e
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((L).mapIso (i.app X)) ((L).mapIso (i.app Y))
      (by
        have h := congrArg (L).map (i.hom.naturality f).symm
        rw [Functor.map_comp, Functor.map_comp] at h
        exact h))

private def unitMap (hO : E.PreservesConstants ops) :
    𝟭 (ChainAlgebra (CommRingCat.of Sh)) ⟶ Functor.const Δ ⋙ E.toSimplexWeights.functor ops where
  app A := {
    app I := E.constantLevel A I
    natural u := E.constantLevel_rename A u
    unit := hO.unit A
    mul := hO.mul A }
  naturality A B f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (E.ε I)).naturality (f.app I)

private theorem integralOfWeights (hO : E.PreservesConstants ops) : Nonempty Integral := by
  let e₀ : presentation.functor ⋙ Functor.const Δ ≅
      Functor.const Δ ⋙ (Functor.whiskeringRight Δ _ _).obj presentation.functor :=
    NatIso.ofComponents (fun A => (Functor.constComp Δ A presentation.functor).symm)
      (fun _ => NatTrans.ext (funext fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
  let e₁ := Functor.isoWhiskerRight e₀ (E.toSimplexWeights.functor ops ⋙ presentation.inverse)
  let η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ (T) :=
    presentation.unitIso.hom ≫ Functor.whiskerRight
      (Functor.whiskerLeft presentation.functor (unitMap E ops hO)) presentation.inverse ≫ e₁.hom
  refine ⟨⟨T, fun f hf => (E.toSimplexWeights.integral_weak_iff ops f).mpr
    (E.toSimplexWeights.invariant _ (fun n => hf n)), η, ?_, ?_, ?_, ?_⟩⟩
  · intro A
    let F := ChainAlgebra.evaluation (CommRingCat.of Sh)
    let f := (unitMap E ops hO).app (presentation.functor.obj A)
    change QuasiIso (underlying.map (presentation.unitIso.hom.app A ≫
      presentation.inverse.map f ≫ e₁.hom.app A))
    rw [Functor.map_comp, quasiIso_iff_comp_left, Functor.map_comp, quasiIso_iff_comp_right]
    let e := Functor.isoWhiskerRight presentation.counitIso F
    apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _)
      (e.hom.naturality f).symm)).mpr
    exact E.quasiIso_constantLevel (presentation.functor.obj A) oneI ⟨0⟩
  · intro X m
    rw [SimplexWeights.integral_weak_iff, E.quasiIso_map_iff oneI ⟨0⟩]
    have he : Functor.whiskerRight (frontRow X m) underlying =
        (Functor.constComp Δ (X.obj m) underlying).hom ≫ frontRow (X ⋙ underlying) m :=
      by
      ext n : 2
      simp only [Functor.whiskerRight_app, NatTrans.comp_app, Functor.constComp_hom_app,
        frontRow_app, Functor.comp_map, Category.id_comp]
    rw [he, Functor.map_comp, quasiIso_iff_comp_left]
    exact quasiIso_total_map_of_alternatingHomotopy (frontRow (X ⋙ underlying) m)
      (frontRowRetraction (X ⋙ underlying) m)
      (Homotopy.ofEq (frontRow_retraction_alternating _ _)) (frontRowHomotopy _ _)
  · intro X m
    rw [SimplexWeights.integral_weak_iff, E.quasiIso_map_iff oneI ⟨0⟩]
    have he : Functor.whiskerRight (backColumn X m) underlying =
        (Functor.constComp Δ (X.obj m) underlying).hom ≫ backColumn (X ⋙ underlying) m :=
      by
      ext n : 2
      simp only [Functor.whiskerRight_app, NatTrans.comp_app, Functor.constComp_hom_app,
        backColumn_app, Functor.comp_map, Category.id_comp]
    rw [he, Functor.map_comp, quasiIso_iff_comp_left]
    exact quasiIso_total_map_of_alternatingHomotopy (backColumn (X ⋙ underlying) m)
      (backColumnRetraction (X ⋙ underlying) m)
      (Homotopy.ofEq (backColumn_retraction_alternating _ _)) (backColumnHomotopy _ _)
  · intro X Y f hf
    apply (iterated E ops f).mpr
    apply E.swap (fun g => quasiIso_total_of_flip _ g)
    exact (iterated E ops ((flipFunctor _ _ _).map f)).mp hf

end

private theorem integralExists : Nonempty Integral := by
  let B := CommRingCat.of Sh
  let o : Weighted.Cell.Orders := fun I => by
    letI : Fintype I := FintypeCat.fintype
    exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P := Weighted.Cell.products B o
  apply integralOfWeights (Weighted.Cell.diagram B o)
    (P.operations (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_) (P.symmetric_iff.mpr ?_)
      (P.associative_iff.mpr ?_))
  · exact P.preservesConstants _ _ _ _ (Weighted.Cell.diagram_bounded B o)
      (P.augmented_iff.mpr (Weighted.Cell.products_augmented B o))
  · exact fun {_ _ _ _} => Weighted.Cell.products_compatible_apply B o
  · exact Weighted.Cell.products_unital_explicit B o
  · exact Weighted.Cell.products_symmetric B o
  · exact Weighted.Cell.products_associative B o

attribute [local instance] multiplicative

section
variable {J : Type} [SmallCategory J] (P : Integral)
local notation "VJ" => diagramEquivalences weakEquivalences J
local notation "I" => Fin 2

private def onFamilies : (Δ ⥤ J ⥤ IAlgebra) ⥤ J ⥤ IAlgebra :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight J _ _).obj P.F

private theorem familyLimit (X : I ⥤ Δ ⥤ J ⥤ IAlgebra) :
    IsHomotopyLimit (diagramEquivalences (VJ) I) X.flip (X ⋙ onFamilies P) := by
  let : (VJ).IsMultiplicative := {
    id_mem := fun _ _ => (W).id_mem _
    comp_mem := fun _ _ h k j => (W).comp_mem _ _ (h j) (k j) }
  let u : 𝟭 (J ⥤ IAlgebra) ⟶ Functor.const Δ ⋙ onFamilies P :=
    { app := fun D => Functor.whiskerLeft D P.unit
      naturality := fun _ _ f => NatTrans.ext (funext fun j => P.unit.naturality (f.app j)) }
  refine limit_family_of_ordinalSum (onFamilies P) (VJ) ?_ u
    (fun _ _ => P.unit_weak _) ?_ ?_ ?_ X
  · exact fun f hf j => P.weak (((flipFunctor _ _ _).map f).app j) (fun i => hf i j)
  · intro D m j
    have eq : ((flipFunctor _ _ _).map (frontRow D m)).app j = frontRow (D.flip.obj j) m := by
      ext n : 2
      change ((frontRow D m).app n).app j = _
      rw [frontRow_app, frontRow_app]
      rfl
    change W (P.F.map (((flipFunctor _ _ _).map (frontRow D m)).app j))
    rw [eq]
    exact P.front _ _
  · intro D m j
    have eq : ((flipFunctor _ _ _).map (backColumn D m)).app j = backColumn (D.flip.obj j) m := by
      ext n : 2
      change ((backColumn D m).app n).app j = _
      rw [backColumn_app, backColumn_app]
      rfl
    change W (P.F.map (((flipFunctor _ _ _).map (backColumn D m)).app j))
    rw [eq]
    exact P.back _ _
  · intro D E f hf j
    exact P.swap (Functor.whiskerRight f
      ((Functor.whiskeringRight Δ _ _).obj ((evaluation J IAlgebra).obj j))) (hf j)

attribute [local instance] HasDerivedCategory.standard

private lemma detects {X Y : IAlgebra} (f : X ⟶ Y) (h : ∀ B : IAlgebra, Function.Bijective
    (fun g : (W).Q.obj B ⟶ (W).Q.obj X => g ≫ (W).Q.map f)) : W f := by
  let m := (W).Q.map f
  obtain ⟨n, hn⟩ := (h Y).surjective (𝟙 _)
  change n ≫ m = 𝟙 _ at hn
  have hm : IsIso m := by
    refine ⟨n, (h X).injective ?_, hn⟩
    change (m ≫ n) ≫ m = 𝟙 _ ≫ m
    rw [Category.assoc, hn, Category.id_comp, Category.comp_id]
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  have hu : (W).IsInvertedBy (underlying ⋙ Q) :=
    fun _ _ g hg => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  let L := Localization.Construction.lift _ hu
  change QuasiIso (underlying.map f)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((underlying ⋙ Q).map _)
  rw [← Localization.Construction.fac _ hu]
  exact inferInstanceAs (IsIso (L.map m))

private theorem familyOfWeak (M : DiscreteModel)
    {X Y : Δ ⥤ J ⥤ IAlgebra} (f : X ⟶ Y)
    (hf : ∀ j, W (P.F.map (((flipFunctor _ _ _).map f).app j))) :
    ConeEquivalence (VJ) f := by
  let := hasInitial_algebra M
  have hw : VJ ((onFamilies P).map f) := hf
  have := (VJ).Q_inverts _ hw
  intro B
  apply (Coherent.arrow_limit_iff (VJ) initialIsInitial (fun _ => (W).id_mem _)
    (familyLimit P (ComposableArrows.mk₁ f)) B).mp
  exact (asIso ((VJ).Q.map ((onFamilies P).map f))).homToEquiv.bijective

/-- Bijections on coherent cones for single cosimplicial algebras hold
simultaneously for the family, in the localization of the diagram category. -/
public theorem family (M : DiscreteModel) {X Y : Δ ⥤ J ⥤ IAlgebra} (f : X ⟶ Y)
    (hf : ∀ j, ConeEquivalence (W) (((flipFunctor _ _ _).map f).app j)) :
    ConeEquivalence (VJ) f := by
  obtain ⟨P⟩ := integralExists
  let := hasInitial_algebra M
  apply familyOfWeak P M
  intro j
  let g := ((flipFunctor _ _ _).map f).app j
  have h := limit_family_of_ordinalSum P.F (W) P.weak P.unit P.unit_weak P.front P.back
    P.swap (ComposableArrows.mk₁ g)
  exact detects _ fun B => (Coherent.arrow_limit_iff (W) initialIsInitial ((W).id_mem _)
    h B).mpr (hf j B)

/-- The second block of the ordinal sum preserves coherent cones for
arbitrary cosimplicial algebras, including products of totalized algebras. -/
public theorem back (M : DiscreteModel) (D : Δ ⥤ IAlgebra) (j : Δ) :
    ConeEquivalence (W) (backColumn D j) := by
  obtain ⟨P⟩ := integralExists
  let := hasInitial_algebra M
  have := (W).Q_inverts _ (P.back D j)
  have h := limit_family_of_ordinalSum P.F (W) P.weak P.unit P.unit_weak P.front P.back
    P.swap (ComposableArrows.mk₁ (backColumn D j))
  exact fun B => (Coherent.arrow_limit_iff (W) initialIsInitial ((W).id_mem _)
    h B).mp (asIso ((W).Q.map (P.F.map (backColumn D j)))).homToEquiv.bijective

end
end Masullo.ADII.Site.OpenLimit
