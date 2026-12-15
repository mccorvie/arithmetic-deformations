module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Reduction
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFubini
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Precision
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Naturality of the iterated limit
calculation on a map of injective resolutions. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open Stacks.RightDerivedComp
attribute [local instance] HasDerivedCategory.standard fibreLimit_zero
universe u v w

namespace Substitution

section
variable {B : Type*} [Category* B] [Abelian B]
    {C : Type v} [Category.{w} C] [HasCoproducts.{w} B]
    [∀ (i : Type w), HasExactColimitsOfShape (Discrete i) B]

private theorem evaluation_preserves (x : C) :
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
variable {C : Type v} [Category.{w} C] {D : Type} [SmallCategory D]
    [HasCoproducts.{w} (D ⥤ ModuleCat.{u} A)]
    [∀ (i : Type w), HasExactColimitsOfShape (Discrete i) (D ⥤ ModuleCat.{u} A)]
    {M : C × D ⥤ ModuleCat.{u} A} (I : InjectiveResolution M)

private theorem curry_equiv :
    (Functor.curry : (C × D ⥤ ModuleCat.{u} A) ⥤ _).IsEquivalence :=
  Functor.currying.isEquivalence_inverse

attribute [local instance] curry_equiv

private def atIndex (x : C) : InjectiveResolution ((Functor.curry.obj M).obj x) := by
  let E := (evaluation C (D ⥤ ModuleCat.{u} A)).obj x
  let V := (Functor.curry : (C × D ⥤ ModuleCat.{u} A) ⥤ _) ⋙ E
  have : E.PreservesInjectiveObjects := evaluation_preserves x
  have : V.Additive := ⟨by intros; rfl⟩
  let s := (singleMapHomologicalComplex V (.up ℕ) 0).inv.app M
  exact
    { cocomplex := (V.mapHomologicalComplex _).obj I.cocomplex
      ι := s ≫ (V.mapHomologicalComplex _).map I.ι
      injective := fun n => V.injective_obj_of_injective (I.injective n) }

private theorem atIndex_zero (x : C) :
    (atIndex I x).ι.f 0 = (Functor.curry.map (I.ι.f 0)).app x := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

private def atArrow {x y : C} (a : x ⟶ y) :
    (atIndex I x).Hom (atIndex I y) ((Functor.curry.obj M).map a) where
  hom :=
    { f n := (Functor.curry.obj (I.cocomplex.X n)).map a
      comm' n m _ := ((Functor.curry.map (I.cocomplex.d n m)).naturality a) }
  ι_f_zero_comp_hom_f_zero := by
    rw [atIndex_zero, atIndex_zero]
    exact ((Functor.curry.map (I.ι.f 0)).naturality a).symm

private theorem fibre_injective (n : ℕ) :
    Injective ((fibreLimit C D A).obj (I.cocomplex.X n)) := by
  have : Injective (Functor.curry.obj (I.cocomplex.X n)) :=
    Functor.curry.injective_obj_of_injective (I.injective n)
  exact ((constLimAdj (J := D) (C := ModuleCat.{u} A)).whiskerRight C).map_injective _ this

end

local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

section
variable {M M' : Orders ⥤ ModuleCat.{u} A} (I : InjectiveResolution M)

private theorem fibre_add : (fibreLimit Δ (Prec) A).Additive := by
  have : (lim (J := Prec) (C := ModuleCat.{u} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact ⟨fun {_ _} a b => NatTrans.ext (funext fun i =>
    Functor.map_add (lim (J := Prec) (C := ModuleCat.{u} A))
      (f := (Functor.curry.map a).app i) (g := (Functor.curry.map b).app i))⟩

attribute [local instance] fibre_add

private theorem precision_quasi [IsAddTorsionFree A]
    (hs : ∀ (j : Δ) {p q : Prec} (k : p ⟶ q),
      Function.Surjective (M.map (X := (j, p)) (Y := (j, q)) (𝟙 j, k))) :
    QuasiIso (mapι (fibreLimit Δ (Prec) A) I) := by
  rw [quasiIso_iff_evaluation]
  intro j
  let L := lim (J := Prec) (C := ModuleCat.{u} A)
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have : EnoughInjectives (Prec ⥤ ModuleCat.{u} A) := CoefficientReduction.precision_injectives A
  let J := atIndex I j
  have hq : QuasiIso (mapι L J) := quasiIso_mapι L J
    (CoefficientReduction.precision_acyclic _ (hs j))
  let E := (evaluation Δ (ModuleCat.{u} A)).obj j
  let φ := (E.mapHomologicalComplex _).map (mapι (fibreLimit Δ (Prec) A) I)
  have e : mapι L J =
      (singleMapHomologicalComplex E (.up ℕ) 0).inv.app _ ≫ φ := by
    apply from_single_hom_ext
    rw [mapι_f_zero, comp_f, singleMapHomologicalComplex_inv_app_self]
    dsimp only [φ, J, Functor.mapHomologicalComplex_map_f]
    rw [mapι_f_zero, atIndex_zero]
    change _ = (𝟙 _ ≫ 𝟙 _) ≫ _
    erw [Category.id_comp]
    rfl
  rw [e] at hq
  exact quasiIso_of_comp_left (hφφ' := hq) ((singleMapHomologicalComplex E (.up ℕ) 0).inv.app
    ((fibreLimit Δ (Prec) A).obj M)) φ

private def onPrecision [IsAddTorsionFree A] {P : Δ ⥤ ModuleCat.{u} A}
    (e : P ≅ (fibreLimit Δ (Prec) A).obj M)
    (hs : ∀ (j : Δ) {p q : Prec} (k : p ⟶ q),
      Function.Surjective (M.map (X := (j, p)) (Y := (j, q)) (𝟙 j, k))) :
    InjectiveResolution P where
  cocomplex := ((fibreLimit Δ (Prec) A).mapHomologicalComplex _).obj I.cocomplex
  ι := (CochainComplex.single₀ _).map e.hom ≫ mapι (fibreLimit Δ (Prec) A) I
  injective := fibre_injective I
  quasiIso := by
    have := precision_quasi I hs
    infer_instance

private def onPrecisionMap [IsAddTorsionFree A] {P Q : Δ ⥤ ModuleCat.{u} A}
    {J : InjectiveResolution M'} {a : M ⟶ M'} (φ : I.Hom J a)
    (e : P ≅ (fibreLimit Δ (Prec) A).obj M) (e' : Q ≅ (fibreLimit Δ (Prec) A).obj M')
    (hs : ∀ (j : Δ) {p q : Prec} (k : p ⟶ q), Function.Surjective (M.map (X := (j, p)) (Y := (j, q)) (𝟙 j, k)))
    (hs' : ∀ (j : Δ) {p q : Prec} (k : p ⟶ q), Function.Surjective (M'.map (X := (j, p)) (Y := (j, q)) (𝟙 j, k)))
    (b : P ⟶ Q) (hb : b ≫ e'.hom = e.hom ≫ (fibreLimit Δ (Prec) A).map a) :
    (onPrecision I e hs).Hom (onPrecision J e' hs') b where
  hom := ((fibreLimit Δ (Prec) A).mapHomologicalComplex _).map φ.hom
  ι_f_zero_comp_hom_f_zero := by
    let L := fibreLimit Δ (Prec) A
    have h : I.ι.f 0 ≫ φ.hom.f 0 = a ≫ J.ι.f 0 := φ.ι_f_zero_comp_hom_f_zero
    change (e.hom ≫ (mapι L I).f 0) ≫ L.map _ = b ≫ e'.hom ≫ (mapι L J).f 0
    rw [mapι_f_zero, mapι_f_zero, Category.assoc, ← L.map_comp, h, L.map_comp,
      ← Category.assoc b, hb, Category.assoc]

end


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

section
variable {G : GlobalPrism A} {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    [Smooth f] {C D : DiagonalChart f} {B : Type v} [Category.{u} B]
    {M : B × Orders ⥤ ModuleCat.{u} A} {x y : B}

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On an arrow of diagrams of finite
coefficients, identify the two ordinary precision limits and their map
with the completed change of generators. Surjective transitions suffice
for the iterated computation on the chosen injective resolution. -/
public theorem precision_change (N : Normalization G) (hc : G.IsICrystalline)
    (h : C.Refines D) (hu : C.U ≤ D.U) (I : InjectiveResolution M) (a : x ⟶ y)
    (e : completed N C ≅ (fibreLimit Δ (Prec) A).obj ((Functor.curry.obj M).obj x))
    (e' : completed N D ≅ (fibreLimit Δ (Prec) A).obj ((Functor.curry.obj M).obj y))
    (hs : ∀ (j : Δ) {p q : Prec} (k : p ⟶ q), Function.Surjective
      (((Functor.curry.obj M).obj x).map (X := (j, p)) (Y := (j, q)) (𝟙 j, k)))
    (hs' : ∀ (j : Δ) {p q : Prec} (k : p ⟶ q), Function.Surjective
      (((Functor.curry.obj M).obj y).map (X := (j, p)) (Y := (j, q)) (𝟙 j, k)))
    (hb : changeMap N h ≫ e'.hom =
      e.hom ≫ (fibreLimit Δ (Prec) A).map ((Functor.curry.obj M).map a)) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    IsIso (F.map (((((fibreLimit B (Orders) A).mapHomologicalComplex _).obj
      I.cocomplex).asFunctor).map a)) := by
  intro F
  have : IsAddTorsionFree A := CoefficientReduction.normalized_torsion_free N
  let φ := atArrow I a
  let ψ := onPrecisionMap _ φ e e' hs hs' (changeMap N h) hb
  let s := NatIso.mapHomologicalComplex (iterated (A := A)) (.up ℕ)
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight s F) φ.hom).mpr
    (completed_change N hc h hu ψ)

end
end Substitution
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
