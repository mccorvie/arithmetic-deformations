module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit.Descent

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

Reduction of the full normalization statement to a calculation in the
cohomology of one specialized alternating complex at a time. No colimit
comparison or compatibility of the fixed-stage equivalences is assumed.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory SymbolColimit
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. A comparison with the
specified polynomial products at each finite presentation containing one
makes the actual map on forms bijective in this degree. -/
theorem symbolFormMap_bijective_of_stage (ν : Enlargement) (A : SmoothZ)
    {m : ℕ} [NeZero m] (hm : 1 < m) (n : ℕ)
    (h : ∀ W : generatingSets A.obj, 1 ∈ W.val → StageCalculation ν A W m n) :
    Function.Bijective (symbolFormMap ν A hm n) :=
  ⟨injective_of_labels ν A hm n (fun W hW => StageCalculation.labels ν A W m n (h W hW)),
    surjective_of_span ν A hm n (fun W hW => StageCalculation.span A W m n ν hW (h W hW))⟩

/-- The same conclusion directly from the calculation on the chart, using
power descent. The input is independent of the choice of enlargement. -/
theorem symbolFormMap_bijective_of_chart (ν : Enlargement) (A : SmoothZ)
    {m : ℕ} [NeZero m] (hm : 1 < m) (n : ℕ)
    (h : ∀ W : generatingSets A.obj, 1 ∈ W.val → ChartCalculation A W m n) :
    Function.Bijective (symbolFormMap ν A hm n) :=
  symbolFormMap_bijective_of_stage ν A hm n fun W hW =>
    stageCalculation_of_chart ν A W hm n (h W hW)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Theorem 10.5.1, pp. 37–38 (Complete, Theorem I.3.1.3.1,
pp. 76–78). The conclusion of `beta_normalization` conditional only on the
fixed-stage calculations. The representative condition in the conclusion
holds for every stage and both prescribed exponent branches. -/
theorem beta_normalization_of_stage (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m)
    (h : ∀ W : generatingSets A.obj, 1 ∈ W.val → ∀ n : ℕ, StageCalculation ν A W m n) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro (cycl m)
    let D := deRhamComplexOver k A
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := bockstein t E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl m))
    let R := G.obj E[ν,A]
    ∃ θ : D.extend ComplexShape.embeddingUpNat ≅ G.obj W,
      (∀ C, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
        Nonempty (DerivedCategory.Q.obj R ≅ derivedBaseChange (zetaHom m) C)) ∧
      (∀ i, ∃ ρ : (G.obj W).X i ≅ R.homology i,
        ∀ x : decalageCycles t E[ν,A] i, ∃ z : R.cycles i,
          R.iCycles i z = (1 : k) ⊗ₜ[Habiro,zetaHom m] x.val ∧
          ρ.hom ((1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] i) x)) =
            R.homologyπ i z) ∧
      ∀ (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ),
        ((e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) →
        let a := fun i => (1 : k) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
        let α : D.X n := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
          (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (a i.succ))
        let Y := labelPower ν A V n e
        let U := (stage A V).blocks n
        ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
          (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
            Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) ∧
          x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) ∧
          θ.hom.f n ((D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv α) =
            (1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) x) := by
  exact (beta_normalization_iff_symbolFormMap_bijective ν A hm).mpr
    fun n => symbolFormMap_bijective_of_stage ν A hm n (fun W hW => h W hW n)

end Masullo.ADII.Hab
