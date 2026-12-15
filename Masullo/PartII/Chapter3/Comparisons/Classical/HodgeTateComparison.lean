module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRepresentatives
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateRootRetract
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSmoothCartier

/-! Complete II.3.8.3.1, p. 209. Hodge–Tate comparison on a smooth affine chart.

On the closed fibre the coordinates present the smooth algebra as a retract
of a root algebra. Cartier integration there gives spanning by differential
symbols. The PD comparison transports this calculation back to the chart.
Independence follows from the residue pairing with tangent vectors. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HodgeTateCup
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem smooth_cartier_spans {k T W : Type u} [CommRing k] [CommRing T]
    [Algebra k T] [Algebra.Smooth k T] [Finite W] {q : ℕ} [Fact q.Prime]
    {x : W → T} (hp : (q : k) = 0) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (n : ℕ) : CartierSpans k q x n := by
  obtain ⟨Z, _, _, y, ⟨P⟩⟩ := HodgeTateCartier.exists_root_retract k q x hp hx
  intro ω hω
  exact HodgeTateSmoothCartier.spans_succ_of_root_retract q x y hp P.generate
    P.r P.s P.r_s P.r_X n ω hω

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable (p : Nat.Primes)
variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "pIdeal" T => Ideal.span {(p.val : T)}

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. On the Adams diagonal the
cup product of the degree-one classes gives the comparison in every degree. -/
public theorem HodgeTateCup.comparison_bijective (D : MarkedDiagram N V p)
    (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD n) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := (completedResidue G p).toAlgebra
  refine comparison_bijective_of_pd D hD (fun Z h hI i => ⟨?_, pdIndependent D Z hD h hI (i+1)⟩) n
  let ρ : A₀ →+* B ⧸ Ideal.map (toCompletedBase G p) G.I :=
    Ideal.quotientMap _ (toCompletedBase G p) Ideal.le_comap_map
  let := ρ.toAlgebra
  obtain ⟨hp, hs, hx⟩ := cartierFibre_coordinates p V
  exact pdSpans_of_cartier N Z V (i+1) (smooth_cartier_spans hp hx (i+1))

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, p. 31. Sections of the Hodge–Tate cohomology
sheaves on a smooth formal affine, with the dual conormal in degree j.
Continuous forms are the completed base change of the algebraic forms. -/
public theorem affine_hodgeTate (D : MarkedDiagram (G := G) (R := R) N V p) (_hD : D.IsAdamsDiagonal) (j : ℕ) :
    let K := affineComplex (@MarkedDiagram.algebras A _ G R rRing rAlgebra N V p D)
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let Ωj : Type u := TensorProduct A₀ C (⋀[R]^j (KaehlerDifferential A₀ R))
    let L := linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(j : ℤ))
    Nonempty (((AdicCompletion (pIdeal C) Ωj) ⊗[C] L) ≃ₗ[C]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (j : ℤ)).obj ((scalarExtension π).obj K) : ModuleCat.{u} C)) := by
  let := (completedResidue G p).toAlgebra
  exact ⟨LinearEquiv.ofBijective (HodgeTateCup.comparison D _hD j)
    (HodgeTateCup.comparison_bijective p D _hD j)⟩

end Masullo.ADIV.PrimeComparison
