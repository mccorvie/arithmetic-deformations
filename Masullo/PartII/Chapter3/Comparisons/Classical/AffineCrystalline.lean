module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare

/-! Complete II.3.8.2.1, p. 208. Affine crystalline specialization of the Adams diagonal. -/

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
section Affine
variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R] {N : Normalization G} {V : Chart G R}

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. The affine crystalline specialization,
computed by the completed de Rham resolution of the smooth lift over S.
Its geometric crystalline argument is the ordinary special fibre of R. -/
theorem affine_crystalline (D : MarkedDiagram (G := G) (R := R) N V p) (_hD : D.IsAdamsDiagonal) :
    let K := affineComplex (@MarkedDiagram.algebras A _ G R rRing rAlgebra N V p D)
    let ρ : A₀ →+* S := Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
    letI := ρ.toAlgebra
    let lift : Type u := TensorProduct A₀ S R
    Nonempty ((scalarExtension (Ideal.Quotient.mk IB)).obj K ≅
      (pComp S).obj (DerivedCategory.Q.obj
        ((KaehlerDifferential.deRhamComplex S lift).extend ComplexShape.embeddingUpNat))) := by
  exact affine_crystalline_poincare D _hD

end Affine
end Masullo.ADIV.PrimeComparison
