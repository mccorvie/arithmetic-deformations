module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Envelope
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Reduction
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
ADIV §5.3, pp. 30–31 and Complete II.3.8.2, pp. 207–208.
The ordered comparison on the finite quotients of an actual affine chart.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory AlgebraicGeometry Crystalline
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalization G) (C : DiagonalChart f)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "D" n:arg => ordinaryPDAlgebra C n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (DiagonalChart.pdEnvelope C n))

open AlgebraicTopology HomologicalComplex
variable (m : ℕ)
/-- The completed cosimplicial S-algebra attached to the same coordinates. -/
@[expose] public def chartDiagram [Smooth f] : CosimplicialObject (CommAlgCat.{u} S) :=
  CrystallineFibre.diagram N (fibre p N C) (chart N C)

local notation "V" => chart N C
local notation "W" => fibre p N C
local notation "s₀" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W V
local notation "hf" => CrystallineFibre.presentation_surjective N W V
local notation "ΔC" => chartDiagram p N C
local notation:max "T" n:arg => pAdicCompletedTensorPowerEnvelope s₀ ε hf n
local notation:max "J" n:arg => tensorPowerEnvelopeMap s₀ ε hf n


local notation "P" => finitePDQuotientDiagram p N f m
local notation "F" => ModuleCat.extendScalars (red m)
local notation "extC" => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation "L" => TensorProduct A₀ S (sections C)
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "K" => Functor.obj (affineCochains S) ΔC
local notation "uL" => principalCochainUnit (p.val : S) ΩL
local notation:max "mkD" n:arg => Ideal.Quotient.mk (pI (D n) ^ m)
local notation:max "incl" n:arg => toEnvelope p N C n
local notation "forgetC" => forget₂ (CommAlgCat S) (AlgCat S) ⋙ forget₂ (AlgCat S) (ModuleCat S)


/-- The simplex cochains of the literal quotient diagram at an affine chart. -/
@[expose] public def pdCochains : CochainComplex (ModuleCat.{u} (R m)) ℕ :=
  (alternatingCofaceMapComplex _).obj ((Functor.curry.obj P).obj C)

/-- Scalar extension to S/pᵐ of the de Rham complex of the smooth S-lift. -/
@[expose] public def reducedForms : CochainComplex (ModuleCat.{u} (R m)) ℕ :=
  letI := (ρ).toAlgebra
  (extC).obj ΩL

variable [Smooth f]

private theorem term_iso (n : ℕ) :
    ∃ b : (P).obj (C, ⦋n⦌) ≅ (F).obj ((K).X n),
      ∀ x : D n, b.hom (mkD n x) = (ModuleCat.extendRestrictScalarsAdj (red m)).unit.app
        ((K).X n) (incl n x) := by
  let Y := (ΔC).obj ⦋n⦌
  let I := pI S ^ m
  let M := I.map (algebraMap S Y)
  have hM : pI Y ^ m = M := by
    dsimp only [M,I]
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]
  let e : (D n ⧸ pI (D n) ^ m) ≃+* (Y ⧸ pI Y ^ m) := (quotient_equiv p N C n m).choose
  have he (x : D n) : e (mkD n x) = Ideal.Quotient.mk (pI Y ^ m) (incl n x) :=
    (quotient_equiv p N C n m).choose_spec x
  let c := e.trans (Ideal.quotEquivOfEq hM)
  have hc (x : D n) : c (mkD n x) = Ideal.Quotient.mk M (incl n x) :=
    (congrArg (Ideal.quotEquivOfEq hM) (he x)).trans (Ideal.quotEquivOfEq_mk _ _)
  let := (finitePDQuotientScalars p N m (D n)).toAlgebra
  let d : (D n ⧸ pI (D n) ^ m) ≃ₐ[R m] (Y ⧸ M) :=
    AlgEquiv.ofCommutes c (by
      intro s
      obtain ⟨t, rfl⟩ := (crystallineBaseModEquiv p N m).surjective s
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [crystallineBaseModEquiv_mk]
      exact (congrArg c (finitePDQuotientScalars_apply p N m (D n) x)).trans
        ((hc _).trans (congrArg (Ideal.Quotient.mk M) (toEnvelope_scalar p N C n x))))
  let k := Algebra.TensorProduct.quotIdealMapEquivQuotTensor Y I
  exact ⟨(d.trans k).toLinearEquiv.toModuleIso, fun x =>
    (congrArg k (hc x)).trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk ..)⟩

private def isoTerms :
    (Functor.curry.obj P).obj C ≅ ((ΔC) ⋙ (forgetC)) ⋙ F :=
  NatIso.ofComponents (fun a => (term_iso p N C m a.len).choose) (by
    intro a b θ
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((term_iso p N C m b.len).choose_spec
      (ordinaryPDMap (leOfHom (𝟙 C)) θ z)).trans
        ((congrArg ((ModuleCat.extendRestrictScalarsAdj (red m)).unit.app ((K).X b.len))
          (toEnvelope_simplex p N C θ z)).trans
            (congrArg ((F).map (((ΔC) ⋙ (forgetC)).map θ))
              ((term_iso p N C m a.len).choose_spec z).symm)))

/-- The alternating coface complex of the finite PD quotients is the
ordinary scalar reduction of the completed crystalline cochains. -/
public def cochainIso :
    pdCochains p N C m ≅ (extC).obj K := by
  let E := ModuleCat.extendScalars.{u,u,u} (red m)
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj (red m)).left_adjoint_additive
  exact (alternatingCofaceMapComplex _).mapIso (isoTerms p N C m) ≪≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso E).symm.app
      ((ΔC) ⋙ (forgetC))

/-- On a representative x, the map is the reduction of its image in the
completed crystalline envelope. -/
public theorem cochainIso_apply (n : ℕ) (x : D n) :
    (cochainIso p N C m).hom.f n (mkD n x) = (ModuleCat.extendRestrictScalarsAdj (red m)).unit.app
        ((K).X n) (incl n x) :=
  (term_iso p N C m n).choose_spec x

/-- Paper: ADIV §5.3, p. 30. Comparison on a single chart, linear over
S/pᵐ. Reduce the ordered map and undo termwise completion on the forms. -/
public def affineComparison : pdCochains p N C m ⟶ reducedForms p C m := by
  let := (ρ).toAlgebra
  have hu : IsIso ((extC).map uL) := completed_reduction (p.val : S) m ΩL
  exact (cochainIso p N C m).hom ≫ (extC).map (crystallineForms N W V) ≫
    (@asIso _ _ _ _ _ hu).inv

private theorem conjugate {Z : Type u} [CommRing Z] {K₁ K₂ K₃ K₄ : CochainComplex (ModuleCat.{u} Z) ℕ}
    (a : K₁ ≅ K₂) (b : K₃ ≅ K₄) (g : K₂ ⟶ K₄) (h : QuasiIso g) :
    QuasiIso (a.hom ≫ g ≫ b.inv) :=
  (quasiIso_iff_comp_left _ _).mpr ((quasiIso_iff_comp_right _ _).mpr h)

/-- Paper: ADIV §5.3, p. 30. The finite comparison is a quasi-isomorphism
in the category of modules over S/pᵐ. Both source and target of the completed
comparison are p-regular in every degree. -/
public theorem affineComparison_quasiIso : QuasiIso (affineComparison p N C m) := by
  let := (ρ).toAlgebra
  have hu : IsIso ((extC).map uL) := completed_reduction (p.val : S) m ΩL
  have hq : QuasiIso (crystallineForms N W V) := crystallineForms_quasiIso N W V
  have h := quasiIso_reduction (p.val : S) m (crystallineForms N W V)
    (fun n => (terms p N C ⦋n⦌).2)
    (fun n => crystallineCompletedForms_regular N V n p.val p.property.ne_zero)
  change QuasiIso ((cochainIso p N C m).hom ≫ (extC).map (crystallineForms N W V) ≫ (@asIso _ _ _ _ _ hu).inv)
  exact conjugate (cochainIso p N C m) (@asIso _ _ _ _ _ hu) _ h

local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj (red m))
local notation "H" => Functor.obj hat ΩL

/-- The value before reduction on any element of an ordinary PD diagonal.
We use the additive structure here to test identities on polynomial words. -/
@[expose] public def completedValue (n : ℕ) :
    letI := (ρ).toAlgebra
    D n →+ (H).X n := by
  let := (ρ).toAlgebra
  exact ((crystallineForms N W V).f n).hom.toAddMonoidHom.comp (incl n).toAddMonoidHom

/-- The representative formula after identifying the two reductions of forms.
This holds for arbitrary divided powers, including those of order at least p. -/
public theorem affineComparison_apply (n : ℕ) (x : D n) :
    letI := (ρ).toAlgebra
    ((extC).map uL).f n ((affineComparison p N C m).f n (mkD n x)) =
      (η).app ((H).X n) (completedValue p N C n x) := by
  let := (ρ).toAlgebra
  have hu : IsIso ((extC).map uL) := completed_reduction (p.val : S) m ΩL
  let i := @asIso _ _ _ _ _ hu
  let g : (K) ⟶ H := crystallineForms N W V
  have h : affineComparison p N C m ≫ i.hom =
      (cochainIso p N C m).hom ≫ (extC).map g := by
    change ((cochainIso p N C m).hom ≫ (extC).map g ≫ i.inv) ≫ i.hom = _
    rw [Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
  exact (ConcreteCategory.congr_hom (congrArg (fun t => t.f n) h) (mkD n x)).trans
    (congrArg ((F).map (g.f n)) (cochainIso_apply p N C m n x))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
