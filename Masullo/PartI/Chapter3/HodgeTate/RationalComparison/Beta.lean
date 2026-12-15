module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison_Imports
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.ChartAssembly

/-! Complete, Part I, Chapter 3.

ADII 10.5.1. The normalized pointwise Bockstein comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits

section RationalNatural

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings Simplicial
open _root_.Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "DR[" T "," A "]" => (deRhamComplexOver T A)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Theorem I.3.1.3.1, p. 76 (ADII TeX lines 2906–2920, 3060–3117). For `m > 1`, the
normalization of `β_{t_m}`: there is an isomorphism of complexes
`θ : Ω^•_{(A ⊗ k_m)/k_m} ≅ (H^•(E_ν(A)/t_m), β_{t_m}) ⊗_ℋ k_m` such that
* the raw fibre `E_ν(A) ⊗_ℋ k_m` computes `C_ν(A) ⊗ᴸ_ℋ k_m` for every choice of `C_ν(A)`;
* in each degree `i` the Bockstein term is identified with `H^i` of the raw fibre by the
  map sending the class of a representative `x` to the homology class of `1 ⊗ x`;
* `θ` sends the form `a₀ da₁ ∧ … ∧ daₙ` (labels `aⱼ` of a generating set `V`) to the class of
  the explicit cochain `X^e_{0,a₀} ∏ᵢ uᵢ` with `t_m uᵢ = X^e_{i,aᵢ} − X^e_{i−1,aᵢ}` (the
  divided differences), where `e = m` for prime powers or for `ν = Ad`, and `e = 1` for
  `ν = ord` and `m` not a prime power.
On the line at `m = 2` this pins `β_{t₂}[X²] = +[u₀₁]` (with `X₁² − X₀² = t₂ u₀₁`), which
the divisibility statements alone never test. -/
theorem beta_normalization (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro (cycl m)
    let D := DR[k,A]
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
  exact beta_normalization_of_stage ν A hm fun W _ n =>
    SymbolColimit.stageCalculation_of_chart ν A W hm n
      (SymbolColimit.chartCalculation A W m n)

end RationalNatural

end Masullo.ADII.Hab
