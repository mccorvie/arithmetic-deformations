module

public import Masullo.AppendixA.CoordinateChange.ParameterLifts
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.AppendixA.CoordinateChange.AffineChartFunctor_Imports

/-! Complete, Appendix A.

ADI v1, §§3.4–3.5. The category of affine charts has all underlying
algebra maps, including identity maps between different charts. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory CochainComplex
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace FramedPresentation
variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    {d e : ℕ} {g : Chart S R d} {g' : Chart S R' e}
    (T : FramedPresentation g) (U : FramedPresentation g') (φ : R →ₐ[S] R')

/-- Paper: Complete Lemma A.3.4.5, p. 487. Fresh parameters lift all source variables, also
for the compatible lifts of Definition 3.4.17 (p. 32). With the optional last variable the appended list ends in U−1. Omitting it
gives the graph presentation of Definition 3.4.7. -/
theorem adjoin_lift (a : Fin T.vars → P[U.vars])
    (_ha : ∀ j, U.data.ε (a j) = φ (T.data.ε (MvPolynomial.X j))) (extra : Bool) :
    let n := T.vars + extra.toNat
    let ins := Graph.left U.vars n
    let fresh := fun j : Fin T.vars ↦ Fin.natAdd U.vars (Fin.castAdd extra.toNat j)
    let added := List.ofFn fun j ↦ MvPolynomial.X (fresh j) - ins (a j)
    let last := List.ofFn fun j : Fin extra.toNat ↦
      MvPolynomial.X (Fin.natAdd U.vars (Fin.natAdd T.vars j)) - 1
    ∃ (W : Presentation P[U.vars+n] R') (t : ∀ i : Fin (U.vars+n), W.lambda.IsLine (MvPolynomial.X i))
      (V : FramedPresentation g') (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ)
      (u : ParameterLift U.toPolynomialPresentation V.toPolynomialPresentation (AlgHom.id S R')),
      W.ε.comp ins = U.data.ε ∧ List.ofFn W.equation = (List.ofFn U.data.equation).map ins ++ added ++ last ∧
      V.toPolynomialPresentation = ⟨U.vars+n,W,t⟩ ∧
      (∀ j, (l.vars j).val = (fresh j).val) ∧ (∀ i, (u.vars i).val = i.val) ∧
      (∀ i, (V.coord i).val = (U.coord i).val) := by sorry

end FramedPresentation

/-- Paper: Complete Proposition A.3.4.19, p. 496. A smooth affine algebra together with a chosen chart. -/
structure AffineChart where
  ring : CommAlgCat.{0} S
  dim : ℕ
  chart : Chart S ring dim

namespace AffineChart
/-- Paper: Complete Proposition A.3.4.19, p. 496. Every S-algebra map is a morphism, regardless of its
effect on the chosen coordinates. -/
instance instCategoryAffineChart : Category AffineChart where
  Hom X Y := X.ring →ₐ[S] Y.ring
  id X := AlgHom.id S X.ring
  comp f g := g.comp f

/-- Paper: Complete Proposition A.3.4.3, p. 486. The object in D(Ŝ) represented by the chart's
completed Aomoto–Jackson complex. -/
@[expose] def object (X : AffineChart) := overHat.obj X.chart.complex

section SweepHelpers

private theorem sw_adic_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [Subsingleton M] : Subsingleton (AdicCompletion I M) :=
  ⟨fun _ _ ↦ AdicCompletion.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- A chart on the zero ring has zero completed complex. -/
private theorem sw_object_isZero (X : AffineChart) [Subsingleton X.ring] :
    Limits.IsZero X.object := by
  have hc : Limits.IsZero X.chart.complex := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i x
    have : Subsingleton (AdicCompletion (hIdeal X.ring) X.ring) := sw_adic_subsingleton _
    exact funext fun _ ↦ Subsingleton.elim _ _
  have : overHat.PreservesZeroMorphisms :=
    inferInstanceAs (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).PreservesZeroMorphisms)
  exact overHat.map_isZero hc

/-- Every framed presentation of the source lifts along `φ` into some framed
presentation of a nonzero target (Lemma 3.4.5 with no extra variable). -/
private theorem sw_exists_lift {X Y : AffineChart} [Nontrivial Y.ring] (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) : ∃ V : FramedPresentation Y.chart,
      Nonempty (ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ) := by
  obtain ⟨U, -⟩ := FramedPresentation.exists_of_chart Y.chart
  choose a ha using fun j : Fin T.vars ↦ U.data.onto (φ (T.data.ε (MvPolynomial.X j)))
  obtain ⟨-, -, V, l, -⟩ := FramedPresentation.adjoin_lift T U φ a ha false
  exact ⟨V, ⟨l⟩⟩

private theorem sw_exists_triple {X Y : AffineChart} [Nontrivial Y.ring] (φ : X.ring →ₐ[S] Y.ring) :
    ∃ (T : FramedPresentation X.chart) (V : FramedPresentation Y.chart),
      Nonempty (ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ) := by
  have : Nontrivial X.ring := φ.toRingHom.domain_nontrivial
  obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart X.chart
  exact ⟨T, sw_exists_lift φ T⟩

/-- The translation `X₀ ↦ X₀ + 1` is an S-algebra automorphism of the line. -/
private theorem sw_translation_equiv :
    ∃ σ : P[1] ≃ₐ[S] P[1], σ (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + 1)
    (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 - 1) ?_ ?_, ?_⟩
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one, MvPolynomial.aeval_X,
      AlgHom.id_apply, Fin.fin_one_eq_zero i, add_sub_cancel_right]
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one, MvPolynomial.aeval_X,
      AlgHom.id_apply, Fin.fin_one_eq_zero i, sub_add_cancel]
  · exact MvPolynomial.aeval_X _ _

private theorem sw_object_eq (X : AffineChart) : X.object = overHat.obj X.chart.complex := rfl

private theorem sw_line_complex :
    (⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩ : AffineChart).chart.complex =
      (Graph.identityChart 1).complex := rfl

end SweepHelpers

/-- Paper: Complete Lemma A.3.4.16, p. 495. The affine pullback is characterized by the formula for
every independently chosen pair of presentations and parameter lift. -/
theorem existsUnique_map {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) :
    ∃! f : X.object ⟶ Y.object, ∀ (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
      (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ), f = T.pullback U l := by
  rcases subsingleton_or_nontrivial Y.ring with _ | _
  · have hz := sw_object_isZero Y
    exact ⟨0, fun _ _ _ ↦ hz.eq_of_tgt _ _, fun _ _ ↦ hz.eq_of_tgt _ _⟩
  · obtain ⟨T, V, ⟨l⟩⟩ := sw_exists_triple φ
    exact ⟨T.pullback V l, fun T' U' l' ↦ T.pullback_eq V T' U' l l', fun _ hf ↦ hf T V l⟩

/-- Paper: Complete Proposition A.3.4.19, p. 496. The pullback for an arbitrary map of algebras. -/
def map {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) : X.object ⟶ Y.object :=
  (existsUnique_map φ).exists.choose

/-- Paper: Complete Proposition A.3.4.6, p. 488. Evaluation of the chart map by any chosen parameter lift. -/
theorem map_of_lift {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (T : FramedPresentation X.chart)
    (U : FramedPresentation Y.chart) (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    map φ = T.pullback U l :=
  (existsUnique_map φ).exists.choose_spec T U l

/-- Paper: Complete Proposition A.3.4.19, p. 496. Identity in the chosen chart. -/
theorem map_id (X : AffineChart) : map (X := X) (Y := X) (AlgHom.id S X.ring) = 𝟙 X.object := by
  rcases subsingleton_or_nontrivial X.ring with _ | _
  · exact (sw_object_isZero X).eq_of_src _ _
  · obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart X.chart
    obtain ⟨V, ⟨l⟩⟩ := sw_exists_lift (X := X) (AlgHom.id S X.ring) T
    rw [map_of_lift _ T V l]
    exact T.pullback_id V l

/-- Paper: Complete Proposition A.3.4.19, p. 496. Covariance in the S-algebra maps. -/
theorem map_comp {X Y Z : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (ψ : Y.ring →ₐ[S] Z.ring) :
    map (X := X) (Y := Z) (ψ.comp φ) = map (X := X) (Y := Y) φ ≫ map (X := Y) (Y := Z) ψ := by
  rcases subsingleton_or_nontrivial Z.ring with _ | _
  · exact (sw_object_isZero Z).eq_of_tgt _ _
  · have : Nontrivial Y.ring := ψ.toRingHom.domain_nontrivial
    obtain ⟨T, U, ⟨l⟩⟩ := sw_exists_triple φ
    obtain ⟨V, ⟨m⟩⟩ := sw_exists_lift ψ U
    rw [map_of_lift _ T U l, map_of_lift _ U V m, map_of_lift _ T V (l.comp m)]
    exact T.pullback_comp U V l m

/-- Paper: Complete Proposition A.3.4.19, p. 496. Affine functor to the derived category over the completed base. -/
@[expose] def functor : AffineChart ⥤ DerivedCategory (ModuleCat.{0} Sh) where
  obj := object
  map {X Y} f := map (X := X) (Y := Y) f
  map_id := map_id
  map_comp {X Y Z} f g := map_comp (X := X) (Y := Y) (Z := Z) f g

/-- Paper: Complete Proposition A.3.4.3, p. 486. Coordinate transport is the pullback of the identity
of the underlying algebra, with different charts at its two ends. -/
@[expose] def change {R : CommAlgCat.{0} S} {d e : ℕ} (g : Chart S R d) (g' : Chart S R e) :=
  map (X := ⟨R,d,g⟩) (Y := ⟨R,e,g'⟩) (AlgHom.id S R)

/-- Paper: Complete Proposition A.3.4.3, p. 486. Coordinate transport is invertible in D(Ŝ). -/
theorem change_isIso {R : CommAlgCat.{0} S} {d e : ℕ} (g : Chart S R d) (g' : Chart S R e) :
    IsIso (change g g') :=
  ⟨⟨change g' g,
    (map_comp (X := ⟨R,d,g⟩) (Y := ⟨R,e,g'⟩) (Z := ⟨R,d,g⟩)
      (AlgHom.id S R) (AlgHom.id S R)).symm.trans
      (map_id ⟨R,d,g⟩),
    (map_comp (X := ⟨R,e,g'⟩) (Y := ⟨R,d,g⟩) (Z := ⟨R,e,g'⟩)
      (AlgHom.id S R) (AlgHom.id S R)).symm.trans
      (map_id ⟨R,e,g'⟩)⟩⟩

/-- Paper: Complete Proposition A.3.3.21, p. 482. Transport through a third chart agrees with direct transport. -/
theorem change_cocycle {R : CommAlgCat.{0} S} {a b c : ℕ}
    (g : Chart S R a) (g' : Chart S R b) (g'' : Chart S R c) :
    change g g' ≫ change g' g'' = change g g'' :=
  (map_comp (X := ⟨R,a,g⟩) (Y := ⟨R,b,g'⟩) (Z := ⟨R,c,g''⟩) (AlgHom.id S R) (AlgHom.id S R)).symm

/-- Paper: Complete Proposition A.3.4.10, p. 489. Independent changes of coordinates on the source
and target commute with pullback. -/
theorem change_natural {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') {a b c d : ℕ}
    (g : Chart S R a) (g' : Chart S R b) (k : Chart S R' c) (k' : Chart S R' d) :
    map (X := ⟨R,a,g⟩) (Y := ⟨R',c,k⟩) φ ≫ change k k' =
      change g g' ≫ map (X := ⟨R,b,g'⟩) (Y := ⟨R',d,k'⟩) φ := by
  have h₁ := map_comp (X := ⟨R,a,g⟩) (Y := ⟨R',c,k⟩) (Z := ⟨R',d,k'⟩) φ (AlgHom.id S R')
  have h₂ := map_comp (X := ⟨R,a,g⟩) (Y := ⟨R,b,g'⟩) (Z := ⟨R',d,k'⟩) (AlgHom.id S R) φ
  rw [AlgHom.id_comp] at h₁
  rw [AlgHom.comp_id] at h₂
  exact h₁.symm.trans h₂

/-- Paper: Complete Proposition A.3.4.6, p. 488. Derived reduction of the affine functor at q=1
identifies with the ordinary de Rham diagram. The ordinary cochain map is specified on
all polynomial differential generators, for the reduction of the given algebra map. -/
theorem special_fibre_natural :
    let F := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).functor
    let dr := fun X : AffineChart ↦ KaehlerDifferential.deRhamComplex ℤ (X.ring ⧸ hIdeal X.ring)
    let emb := ComplexShape.embeddingUpNat
    ∃ e : ∀ X : AffineChart, F.obj X.object ≅ DerivedCategory.Q.obj ((dr X).extend emb),
      ∀ (X Y : AffineChart) (φ : X.ring →ₐ[S] Y.ring), ∃ p : dr X ⟶ dr Y,
        F.map (map (X := X) (Y := Y) φ) ≫ (e Y).hom =
          (e X).hom ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap p emb) ∧
        ∀ r (b : X.ring) (a : Fin r → X.ring),
          let red := Ideal.Quotient.mk (hIdeal X.ring)
          let red' := Ideal.Quotient.mk (hIdeal Y.ring)
          p.f r (red b • exteriorPower.ιMulti (X.ring ⧸ hIdeal X.ring) r (fun j ↦ KaehlerDifferential.D ℤ _ (red (a j)))) =
            red' (φ b) • exteriorPower.ιMulti (Y.ring ⧸ hIdeal Y.ring) r (fun j ↦ KaehlerDifferential.D ℤ _ (red' (φ (a j)))) :=
  by sorry

/-- Paper: Complete Proposition A.3.4.3, p. 486. Two polynomial frames on the line, differing by a
translation, give a nonzero transport and a nonzero functor value. -/
theorem translation_witness :
    let B := CommAlgCat.of S P[1]
    ∃ (g g' : Chart S B 1), g.map = AlgHom.id S B ∧ g'.map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      IsIso (change g g') ∧ change g g' ≠ 0 ∧ ¬ Limits.IsZero (functor.obj ⟨B,1,g⟩) := by
  intro B
  obtain ⟨σ, hσ⟩ := sw_translation_equiv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnz⟩ := FramedPresentation.permutation_witness
  let g : Chart S B 1 := Graph.identityChart 1
  let g' : Chart S B 1 :=
    { tower := g.tower, flatBase := g.flatBase, smooth := g.smooth, map := σ.toAlgHom
      etale := RingHom.Etale.of_bijective σ.bijective }
  -- Two cheap kernel steps; the direct defeq check takes several seconds.
  have e : functor.obj ⟨B,1,g⟩ = overHat.obj (Graph.identityChart 1).complex :=
    (sw_object_eq _).trans (congrArg overHat.obj sw_line_complex)
  have hnz' : ¬ Limits.IsZero (functor.obj ⟨B,1,g⟩) :=
    (congrArg (fun Z ↦ ¬ Limits.IsZero Z) e).mpr hnz
  have hiso := change_isIso g g'
  refine ⟨g, g', Graph.identityChart_map 1, hσ, hiso, fun h0 ↦ hnz' ?_, hnz'⟩
  exact (Limits.IsZero.iff_id_eq_zero _).mpr ((IsIso.hom_inv_id (change g g')).symm.trans
    ((congrArg (· ≫ inv (change g g')) h0).trans Limits.zero_comp))

end AffineChart
end Masullo.ADI
