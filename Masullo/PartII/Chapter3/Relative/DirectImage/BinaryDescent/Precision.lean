module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Limits
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedAffine
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Precision
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The iterated calculation of
Sec4c_GeneratorChange_Precision, simultaneously on all charts.
This retains the whole square as a diagram of complexes. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open Stacks.RightDerivedComp
attribute [local instance] charts fibreLimit_zero
universe u v w
local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

section
variable {B : Type*} [Category* B] [Abelian B]
    {C : Type v} [Category.{w} C] [HasCoproducts.{w} B]
    [∀ (i : Type w), HasExactColimitsOfShape (Discrete i) B]

/-- With exact coproducts, evaluation takes injective diagrams to injectives. -/
public theorem evaluation_preserves (x : C) :
    ((evaluation C B).obj x).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint B x).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint B x).map g).app j) := by
      let t := (Functor.const (Discrete (x ⟶ j))).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := Discrete (x ⟶ j)) (C := B)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight B x)

end

variable {A : Type u} [CommRing A]

section
variable {C : Type (u+1)} [Category.{u} C]

/-- Take the simplex limit at each test, keeping the whole chart diagram. -/
@[expose] public def simplexLimit (C : Type (u+1)) [Category.{u} C] (A : Type u) [CommRing A] :
    (C ⥤ Δ ⥤ ModuleCat.{u} A) ⥤ (C ⥤ ModuleCat.{u} A) :=
  (Functor.whiskeringRight C _ _).obj (lim (J := Δ) (C := ModuleCat.{u} A))

/-- The simplex limit is additive. -/
public theorem simplex_add : (simplexLimit C A).Additive := by
  have : (lim (J := Δ) (C := ModuleCat.{u} A)).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨fun {_ _} f g => NatTrans.ext (funext fun i =>
    Functor.map_add (lim (J := Δ) (C := ModuleCat.{u} A)) (f := f.app i) (g := g.app i))⟩

attribute [local instance] simplex_add

/-- Taking the simplex limit of an injective gives an injective diagram. -/
public theorem simplex_injective (X : C ⥤ Δ ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective ((simplexLimit C A).obj X) :=
  ((constLimAdj (J := Δ) (C := ModuleCat.{u} A)).whiskerRight C).map_injective _ hX

private theorem curry_equiv {B : Type v} [Category.{w} B] {D : Type} [SmallCategory D] :
    (Functor.curry : (B × D ⥤ ModuleCat.{u} A) ⥤ _).IsEquivalence :=
  Functor.currying.isEquivalence_inverse

attribute [local instance] curry_equiv

private def partialLimit (C : Type (u+1)) [Category.{u} C] (A : Type u) [CommRing A] :
    (C × Orders ⥤ ModuleCat.{u} A) ⥤ (C ⥤ Δ ⥤ ModuleCat.{u} A) :=
  Functor.curry ⋙ (Functor.whiskeringRight C _ _).obj (fibreLimit Δ (Prec) A)

private theorem partial_add : (partialLimit C A).Additive := by
  have : (lim (J := Prec) (C := ModuleCat.{u} A)).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨fun {_ _} f g => NatTrans.ext (funext fun i => NatTrans.ext (funext fun j =>
    Functor.map_add (lim (J := Prec) (C := ModuleCat.{u} A))
      (f := (Functor.curry.map ((Functor.curry.map f).app i)).app j)
      (g := (Functor.curry.map ((Functor.curry.map g).app i)).app j)))⟩

attribute [local instance] partial_add

private theorem partial_injective (M : C × Orders ⥤ ModuleCat.{u} A) (h : Injective M) :
    Injective ((partialLimit C A).obj M) := by
  let U := (Functor.whiskeringRight C _ _).obj
    (Functor.curry : (Orders ⥤ ModuleCat.{u} A) ⥤ Δ ⥤ Prec ⥤ ModuleCat.{u} A)
  have : U.IsEquivalence :=
    ((Functor.currying (C := Δ) (D := Prec) (E := ModuleCat.{u} A)).congrRight (E := C)).isEquivalence_inverse
  have hi : Injective (Functor.curry.obj M) := Functor.curry.injective_obj_of_injective h
  have hj := U.injective_obj_of_injective hi
  exact (((constLimAdj (J := Prec) (C := ModuleCat.{u} A)).whiskerRight Δ).whiskerRight C).map_injective _ hj

variable {M : C × Orders ⥤ ModuleCat.{u} A} (I : InjectiveResolution M)

private def atTower (x : C) (i : Δ) :
    InjectiveResolution ((Functor.curry.obj ((Functor.curry.obj M).obj x)).obj i) := by
  let E := (evaluation C (Orders ⥤ ModuleCat.{u} A)).obj x
  let D := (evaluation Δ (Prec ⥤ ModuleCat.{u} A)).obj i
  let V := (Functor.curry : (C × Orders ⥤ ModuleCat.{u} A) ⥤ _) ⋙ E ⋙ Functor.curry ⋙ D
  have : E.PreservesInjectiveObjects := evaluation_preserves x
  have : D.PreservesInjectiveObjects := evaluation_preserves i
  have : V.Additive := ⟨by intros; rfl⟩
  exact
    { cocomplex := (V.mapHomologicalComplex _).obj I.cocomplex
      ι := (singleMapHomologicalComplex V (.up ℕ) 0).inv.app M ≫ (V.mapHomologicalComplex _).map I.ι
      injective := fun n => V.injective_obj_of_injective (I.injective n) }

private theorem tower_zero (x : C) (i : Δ) :
    (atTower I x i).ι.f 0 = (Functor.curry.map ((Functor.curry.map (I.ι.f 0)).app x)).app i := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

private theorem partial_quasi [IsAddTorsionFree A]
    (hs : ∀ (x : C) (i : Δ) {p q : Prec} (d : p ⟶ q),
      Function.Surjective (M.map (X := (x,i,p)) (Y := (x,i,q)) (𝟙 x, 𝟙 i, d))) :
    QuasiIso (mapι (partialLimit C A) I) := by
  rw [quasiIso_iff_evaluation]
  intro x
  rw [quasiIso_iff_evaluation]
  intro i
  let L := lim (J := Prec) (C := ModuleCat.{u} A)
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := CoefficientReduction.precision_injectives A
  let J := atTower I x i
  have hq : QuasiIso (mapι L J) := quasiIso_mapι L J
    (CoefficientReduction.precision_acyclic _ (hs x i))
  let E := (evaluation C (Δ ⥤ ModuleCat.{u} A)).obj x
  let D := (evaluation Δ (ModuleCat.{u} A)).obj i
  let φ := (E.mapHomologicalComplex _).map (mapι (partialLimit C A) I)
  let ψ := (D.mapHomologicalComplex _).map φ
  let t := (singleMapHomologicalComplex D (.up ℕ) 0).inv.app _
    ≫ (D.mapHomologicalComplex _).map
      ((singleMapHomologicalComplex E (.up ℕ) 0).inv.app ((partialLimit C A).obj M))
  have e : mapι L J = t ≫ ψ := by
    apply from_single_hom_ext
    rw [mapι_f_zero, comp_f]
    dsimp only [t, ψ, φ, J, comp_f, Functor.mapHomologicalComplex_map_f]
    rw [mapι_f_zero, tower_zero]
    change _ = ((𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ _
    erw [Category.id_comp]
    rfl
  rw [e] at hq
  exact quasiIso_of_comp_left (hφφ' := hq) t ψ

private def iterated :
    lim (J := Orders) (C := ModuleCat.{u} A) ≅ fibreLimit Δ (Prec) A ⋙ lim := by
  refine NatIso.ofComponents (fun M => limitIsoLimitCurryCompLim M) ?_
  intro M M' α
  refine limit.hom_ext fun p => ?_
  refine limit.hom_ext fun q => ?_
  let β := Functor.whiskerRight (Functor.curry.map α) (lim (J := Prec) (C := ModuleCat.{u} A))
  change ((limMap α ≫ (limitIsoLimitCurryCompLim M').hom) ≫
      limit.π (Functor.curry.obj M' ⋙ lim) p) ≫ limit.π ((Functor.curry.obj M').obj p) q =
    (((limitIsoLimitCurryCompLim M).hom ≫ limMap β) ≫
      limit.π (Functor.curry.obj M' ⋙ lim) p) ≫ limit.π ((Functor.curry.obj M').obj p) q
  simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limMap_π]
  change _ = _ ≫ _ ≫ limMap ((Functor.curry.map α).app p) ≫ limit.π _ q
  rw [limMap_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
  rfl

private def iteration : fibreLimit C (Orders) A ≅ partialLimit C A ⋙ simplexLimit C A := by
  refine NatIso.ofComponents (fun M => Functor.isoWhiskerLeft (Functor.curry.obj M) iterated) ?_
  intro M N α
  apply NatTrans.ext
  funext x
  exact iterated.hom.naturality ((Functor.curry.map α).app x)

private theorem iterate_resolution [IsAddTorsionFree A]
    (hs : ∀ (x : C) (i : Δ) {p q : Prec} (d : p ⟶ q),
      Function.Surjective (M.map (X := (x,i,p)) (Y := (x,i,q)) (𝟙 x, 𝟙 i, d))) :
    ∃ J : InjectiveResolution ((partialLimit C A).obj M),
      Nonempty ((((fibreLimit C (Orders) A).mapHomologicalComplex _).obj I.cocomplex) ≅
        (((simplexLimit C A).mapHomologicalComplex _).obj J.cocomplex)) := by
  let J : InjectiveResolution ((partialLimit C A).obj M) :=
    { cocomplex := ((partialLimit C A).mapHomologicalComplex _).obj I.cocomplex
      ι := mapι (partialLimit C A) I
      injective := fun n => partial_injective _ (I.injective n)
      quasiIso := partial_quasi I hs }
  exact ⟨J, ⟨(NatIso.mapHomologicalComplex iteration (.up ℕ)).app I.cocomplex⟩⟩

end

variable {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

attribute [local instance] simplex_add

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The actual chart totals are isomorphic
as a complex of diagrams to the simplex limit on an injective resolution
of the completed coefficients. In particular the isomorphisms of complexes
commute with both paths of the binary restriction square. -/
public theorem totals_iso (T : SmoothSite g N) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    ∃ J : InjectiveResolution (levels T),
      Nonempty (totals T I ≅
        ((simplexLimit (SmoothChart g) A).mapHomologicalComplex _).obj J.cocomplex) := by
  let := T.category
  intro z O I
  obtain ⟨L, hL⟩ := whole_resolution T I
  have : IsAddTorsionFree A := CoefficientReduction.normalized_torsion_free N
  obtain ⟨J, hJ⟩ := iterate_resolution L (precision_surjective T)
  rw [hL] at hJ
  exact ⟨J, hJ⟩

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
