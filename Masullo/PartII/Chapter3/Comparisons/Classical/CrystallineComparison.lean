module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SectionTower

/-! The crystalline comparison via compatible quotient diagrams. -/
public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory TauCeti
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory MvPolynomial.gradedAlgebra HasExt.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I
variable (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "pIdeal" T => Ideal.span {(p.val : T)}
local notation "pComp" T => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)
attribute [local instance] instPrimeSec5b
open CrystallineTower CrystallineTower.Finite
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For arbitrary smooth X the specialization
of Kₚ to S computes the crystalline cohomology of the ordinary fibre Xₖ.
The divided powers on pS are the canonical ones. The prismatic residue
square above records the Frobenius pullback on the intermediate scheme. -/
theorem crystalline_comparison {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] (N : Normalization G) :
    let ρ : A₀ →+* S := Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
    let k := S ⧸ pIdeal S
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := CategoryTheory.Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    ∃ γ : DividedPowers (pIdeal S),
      (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
        ((scalarExtension (Ideal.Quotient.mk IB)).obj K) ≅
        crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  intro ρ k κ fibre K
  let := crystallineBaseAlgebra p N
  let J := pdResolution p f N
  obtain ⟨e, _⟩ := comparison_of_pdTower p f N (crystallineBasePowers p N) fibre J
    (pdSectionCrystallineIso p f N J)
  exact (crystalline_comparison_iff_canonical p f N).mpr ⟨e⟩

end Masullo.ADIV.PrimeComparison
