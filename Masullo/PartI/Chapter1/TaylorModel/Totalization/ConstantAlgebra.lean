module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightDiagrams
public import Masullo.PartI.Chapter1.TaylorModel.Weights.ConstWeight
public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightedPairing
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Additive

/-! Theorem I.1.6.4.3, p. 46. Coefficient pairings and the
comparison on constant algebras induced by augmented simplex weights. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory IAlgebra Masullo.ADII.Affine
local notation "Δ" => SimplexCategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "coeff" => SimplexWeights.coefficients

variable {R : CommRingCat.{0}}

/-- External multiplication of a cosimplicial algebra, viewed as a pairing
on the corresponding three complexes of cosimplicial modules. -/
@[expose] def coefficientPairing (X : Δ ⥤ ChainAlgebra R) (I J : FintypeCat.{0}) :
    Pairing ((transpose R).obj (X ⋙ coeff I)) ((transpose R).obj (X ⋙ coeff J))
      ((transpose R).obj (X ⋙ coeff sumI(I,J))) where
  mul a p q := (X.obj a).mul I J p q
  natural f p q x y := (X.map f).mul I J p q x y
  leibniz a p q x y := by
    rw [transpose_obj_d_app, transpose_obj_d_app, transpose_obj_d_app,
      transpose_XIsoOfEq_app, transpose_XIsoOfEq_app, negOnePow_smul_eq]
    exact (X.obj a).laws.leibniz I J p q x y

namespace WeightDiagram

variable (D : WeightDiagram R)

/-- The canonical comparison in each finite level, without any choice
of a homotopy inverse to the augmentation. -/
@[expose] def constantLevel (A : ChainAlgebra R) (I : FintypeCat.{0}) :
    A.level I ⟶ (D.toSimplexWeights.level I).obj ((Functor.const Δ).obj A) :=
  (constComparison (D.ε I)).app (A.level I)

theorem constantLevel_rename (A : ChainAlgebra R) {I J : FintypeCat.{0}} (u : I ↪ J) :
    A.rename u ≫ D.constantLevel A J =
      D.constantLevel A I ≫ (D.toSimplexWeights.rename u).app ((Functor.const Δ).obj A) := by
  change A.rename u ≫ (constComparison (D.ε J)).app (A.level J) =
    (constComparison (D.ε I)).app (A.level I) ≫
      (total (D.K I)).map ((Functor.const Δ).map (A.rename u)) ≫
        (precomp (D.pull u)).app ((Functor.const Δ).obj (A.level J))
  rw [← D.pull_ε u, constComparison_precomp, ← Category.assoc]
  exact congrArg (· ≫ (precomp (D.pull u)).app ((Functor.const Δ).obj (A.level J)))
    ((constComparison (D.ε I)).naturality (A.rename u))

theorem quasiIso_constantLevel (A : ChainAlgebra R) (I : FintypeCat.{0}) (hI : Nonempty I) :
    QuasiIso (D.constantLevel A I) := by
  have := D.isKProjective I hI
  exact quasiIso_constComparison_app (D.ε I) (A.level I) (D.quasiIso_ε I hI)

variable (O : D.toSimplexWeights.Operations)

/-- The two equations on constant inputs required by the algebra comparison. -/
structure PreservesConstants : Prop where
  unit (A : ChainAlgebra R) :
    (D.constantLevel A emptyI).f 0 A.unit = O.unit ((Functor.const Δ).obj A)
  mul (A : ChainAlgebra R) (I J : FintypeCat.{0}) (p q : ℤ)
      (x : (A.level I).X p) (y : (A.level J).X q) :
    (D.constantLevel A sumI(I,J)).f _ (A.mul I J p q x y) =
      O.mul ((Functor.const Δ).obj A) I J p q
        ((D.constantLevel A I).f p x) ((D.constantLevel A J).f q y)

/-- Under these equations the augmentation gives a natural algebra map. -/
def comparison (hO : D.PreservesConstants O) :
    𝟭 (ChainAlgebra R) ⟶ Functor.const Δ ⋙ D.toSimplexWeights.functor O where
  app A := {
    app I := D.constantLevel A I
    natural u := D.constantLevel_rename A u
    unit := hO.unit A
    mul := hO.mul A }
  naturality A B f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (D.ε I)).naturality (f.app I)

section CompletedBase

variable (E : WeightDiagram (CommRingCat.of Sh)) (ops : E.toSimplexWeights.Operations)

/-- Paper: Theorem I.1.6.4.3, p. 46. A multiplicative structure compatible
with the augmentation of a projective weight diagram suffices. -/
theorem totalization_of_constant_laws (hO : E.PreservesConstants ops) (M : DiscreteModel) :
    Nonempty (Totalization M) := by
  let e₀ : presentation.functor ⋙ Functor.const Δ ≅
      Functor.const Δ ⋙ (Functor.whiskeringRight Δ _ _).obj presentation.functor :=
    NatIso.ofComponents (fun A => (Functor.constComp Δ A presentation.functor).symm)
      (by
        intro A B f
        apply NatTrans.ext
        funext a
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let F₀ := E.toSimplexWeights.functor ops ⋙ presentation.inverse
  let e₁ := Functor.isoWhiskerRight e₀ F₀
  let η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ E.toSimplexWeights.integral ops :=
    presentation.unitIso.hom ≫ Functor.whiskerRight
      (Functor.whiskerLeft presentation.functor (E.comparison ops hO)) presentation.inverse ≫ e₁.hom
  refine E.totalization_of_operations ops η ?_ M
  intro A
  let F := ChainAlgebra.evaluation (CommRingCat.of Sh)
  let f := (E.comparison ops hO).app (presentation.functor.obj A)
  change QuasiIso (underlying.map (presentation.unitIso.hom.app A ≫
    presentation.inverse.map f ≫ e₁.hom.app A))
  rw [Functor.map_comp, quasiIso_iff_comp_left, Functor.map_comp, quasiIso_iff_comp_right]
  let e := Functor.isoWhiskerRight presentation.counitIso F
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _)
    (e.hom.naturality f).symm)).mpr
  exact E.quasiIso_constantLevel (presentation.functor.obj A) oneI ⟨0⟩

end CompletedBase
end WeightDiagram
end Masullo.ADII.Higher.Weighted
