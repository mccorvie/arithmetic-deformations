module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.ChartClasses
import Mathlib.Algebra.Homology.ConcreteCategory

/-! Complete I.3.1.3.1. The chart comparison with polynomial coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.SymbolColimit

open CategoryTheory AlgebraicTopology HomologicalComplex
open PowerDescent PowerDescent.NormalCone
open _root_.Masullo.ADII.Affine
open TangentNerve (cotangentLabel label)
open scoped Simplicial TensorProduct ChangeOfRings

attribute [local instance] rootPrime
attribute [local instance high] Ring.toIntAlgebra

private theorem represents_class {k : Type} [CommRing k]
    (C : CochainComplex (ModuleCat.{0} k) ℕ) (n : ℕ) (z : C.X n)
    (hz : C.d n (n+1) z = 0) : Represents C n z (Coface.cls C n z hz) := by
  refine ⟨C.cyclesMk z (n+1) (by simp) hz, C.i_cyclesMk z (n+1) (by simp) hz, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι n)).mp inferInstance
  rw [Coface.ι_cls, ← ModuleCat.comp_apply, homology_π_ι, ModuleCat.comp_apply]
  exact congrArg (C.pOpcycles n) (C.i_cyclesMk z (n+1) (by simp) hz)

private def scalarEquiv {k U M : Type} [CommRing k] [CommRing U] [Algebra k U]
    [AddCommGroup M] [Module U M] [Module k M] [IsScalarTower k U M]
    {N : ModuleCat.{0} U} (e : M ≃ₗ[U] N) :
    M ≃ₗ[k] (ModuleCat.restrictScalars (algebraMap k U)).obj N where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_smul' r x := (congrArg e (IsScalarTower.algebraMap_smul U r x).symm).trans (e.map_smul _ _)

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m]
local notation "S" => _root_.Polynomial ℤ
local notation "F" => FractionRing S
local notation "V" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "t" => (algebraMap S V (cycl m))
local notation "s" => (algebraMap S F (cycl m))
local notation "L" => (CyclotomicField m ℚ)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "D" => (chart V A W s)
local notation "J[" n "]" => (Ideal.span {algebraMap V (PolynomialNerve.ring D n) t})
local notation "red[" n "]" => (Ideal.Quotient.mk J[n])
local notation "labels" => Fin (Finset.card (Subtype.val W))

private theorem red_initial (n : ℕ) (l : List labels) :
    red[n] (l.map (initial A W m n)).prod = stageBase A W m n (l.map (label L A W)).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, map_one]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    exact congrArg (· * _) (stageBase_label A W m (n := n) 0 i).symm

private theorem red_symbol (n : ℕ) (j : Fin (n+1) → labels) :
    red[n] (chartSymbol A W m n j) = reducedSymbol A W m n j := by
  unfold reducedSymbol
  apply congrArg (red[n])
  apply Subtype.ext
  simp only [chartSymbol_val, Subalgebra.coe_mul]
  apply congrArg (_ * ·)
  let u (i : Fin n) : (D).ring n :=
    ⟨divided s (MvPolynomial.X (finProdFinEquiv (i.succ, j i.succ)) -
        MvPolynomial.X (finProdFinEquiv (i.castSucc, j i.succ))),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W i.castSucc i.succ (j i.succ), rfl⟩)⟩
  exact (map_prod ((D).ring n).val u Finset.univ).symm

private theorem red_product (n : ℕ) (j : Fin (n+1) → labels) (l : List labels) :
    red[n] (chartProduct A W m n j l) = reducedWedge A W m n
      ((l.map (label L A W)).prod * label L A W (j 0)) (fun a : Fin n => j a.succ) := by
  rw [chartProduct, map_mul, red_initial, red_symbol, reducedSymbol_eq]
  simp only [reducedWedge, map_mul, mul_assoc]

/-- Paper: Complete, Theorem I.3.1.3.1, pp. 77–78. The chart computation
carries every monomial multiple of a labelled wedge to the corresponding
product of consecutive divided differences, including in degree zero. -/
theorem chartCalculation (n : ℕ) : ChartCalculation A W m n := by
  let e := scalarEquiv (k := L) (M := ⋀[K]^n Ω[K⁄L]) (chartFormsEquiv A W m n)
  refine ⟨e.trans (chartResidueEquiv A W m n), ?_⟩
  intro j l
  let c := (l.map (label L A W)).prod * label L A W (j 0)
  let i := fun a : Fin n => j a.succ
  have h := red_product A W m n j l
  have hz := (reducedWedge_cycle A W m c i).2
  have hx := (congrArg (reducedCoboundary A W m n) h).trans hz
  obtain ⟨hy, he⟩ := chartResidueEquiv_mk A W m _ hx
  have hc : chartFormsEquiv A W m n (weightedForm A W m n j l) =
      reducedClass A W m _ hx := by
    have hform : weightedForm A W m n j l = c • labelWedge A W m n i :=
      smul_smul (l.map (label L A W)).prod (label L A W (j 0)) (labelWedge A W m n i)
    rw [hform]
    refine (chartFormsEquiv_wedge A W m c i).trans ?_
    exact (show ∀ z (q : reducedCoboundary A W m n z = 0),
        z = reducedWedge A W m n c i →
        reducedClass A W m _ hz = reducedClass A W m _ q from by
      intro z q hz'
      subst z
      rfl) _ hx h
  have key : (e.trans (chartResidueEquiv A W m n)) (weightedForm A W m n j l) =
      Coface.cls (chartFibre A W m) n _ hy :=
    (congrArg (chartResidueEquiv A W m n) hc).trans he
  obtain ⟨z, h₁, h₂⟩ := represents_class (chartFibre A W m) n _ hy
  exact ⟨z, h₁, h₂.trans key.symm⟩

end Masullo.ADII.Hab.SymbolColimit
