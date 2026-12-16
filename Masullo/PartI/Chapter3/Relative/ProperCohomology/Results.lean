module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison

/-!
# Relative cohomology and its connection

The definitions of the relative model and proper projectivity are in `FramedComplex` and
`ProperCohomology`. The constructions use both definitions. This module assembles their
conclusions under the original theorem names.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Higher
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
attribute [local instance] HasDerivedCategory.standard

/-- Paper: ADII Theorem 9.3.1 (Conjectures 7.1 and 7.2), p. 26, with (9.3.1), p. 27. With an
étale framing `F` of `R` fixed, there is a functor `K` from smooth `R`-algebras to
commutative ℐ-chain algebras over `R⟦h⟧` with derived special fibre `Ω^•_{E/R}`, computed
by the relative Aomoto–Jackson complex of every étale system of parameters over `F`, and
satisfying (9.3.1) compatibly in `m` (`IsRelativeComplex`). This is also the
non-vacuity witness for `IsRelativeComplex`. The global part of Theorem 9.3.1 is
`exists_relativeComplex_proper` below. -/
theorem exists_relativeComplex {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)),
      IsRelativeComplex F K :=
  RelativeTotal.exists_relativeComplex F

/-- Paper: ADII Theorem 9.3.1 (Conjectures 7.1 and 7.2), p. 26. With an étale framing `F` of
`R` fixed, the relative complex (`exists_relativeComplex`) can be chosen so that, for `X`
proper smooth over `R` with every `Pⁱ = Hⁱ_dR(X/R)` finite projective over `R`, every
`Hⁱ(𝒦_{X/R})` of derived global sections is finite projective over `R⟦h⟧` with reduction
`Pⁱ` (`ProperProjective`). This is also the non-vacuity witness for
`IsRelativeComplexModel` and `ProperProjective`. -/
theorem exists_relativeComplex_proper {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤
        CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ),
      IsRelativeComplexModel F K Knat ∧ ProperProjective Knat :=
  RelativeTotal.exists_relativeComplex_proper F

/-- Paper: Complete Corollary I.3.5.5.2 (the connection on relative cohomology), p. 109. With the base
framing `F` of Theorem 9.3.1, for `X` proper smooth over `R` each `Hʲ(𝒦_{X/R})` carries a
`q`-connection in the base directions: commuting operators `Dᵢ`, `i ≤ d`, with
`Dᵢ(rv) = ∂_{q,i}(r)v + γᵢ(r)Dᵢ(v)` for `r ∈ R⟦h⟧`, where `γᵢ` and `∂_{q,i}` are the
dilation and Jackson derivative of the base frame (`QConnection F`). The relative complex
is the one of Theorem 9.3.1, including its global part.
Deviation: the connection is asserted to exist; that it is induced by the base-direction
operators of the cosimplicial model (proof, p. 27; on a relative frame,
`RelFrame.basePartial_commute` and `RelFrame.basePartial_leibniz`) is not recorded. -/
theorem exists_relativeComplex_connection {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
      (Knat : (smoothAlgebras R).FullSubcategory ⥤
        CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ),
      IsRelativeComplexModel F K Knat ∧ ProperProjective Knat ∧
        ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] (j : ℤ),
          Nonempty (QConnection F (relCoh f Knat j)) :=
  RelativeTotal.exists_relativeComplex_connection F

/-- Paper: Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107, 109. Joint witness for the relative
model and its connection on the one-variable base (applicable to `ZFrame.polynomial 1`):
for `X = Spec R` and `j = 0` there are a model `(K, L)` of the relative complex with the
global property, proper `f` with finite projective de Rham cohomology, a nonzero
`H⁰(𝒦_{X/R})` (no fibre variables, so `H⁰ = R⟦h⟧`), and a `q`-connection on it whose
operator `D₀` is nonzero (`∂_q(x) = 1`). -/
theorem relative_joint_witness {R : Type} [CommRing R] [Nontrivial R] (F : ZFrame 1 R) :
    let f := 𝟙 (Spec (CommRingCat.of R))
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of hat(S ⊗[ℤ] R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} hat(S ⊗[ℤ] R)) ℕ)
      (C : QConnection F (relCoh (R := R) f L 0)),
      IsRelativeComplexModel F K L ∧ ProperProjective L ∧
      IsProper f ∧ (∀ i : ℤ, Module.Finite R (relDeRhamCoh f i) ∧
        Module.Projective R (relDeRhamCoh f i)) ∧ Nontrivial (relCoh (R := R) f L 0) ∧
      C.D 0 ≠ 0 :=
  RelativeTotal.relative_joint_witness F

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Joint witness on the polynomial line `R = ℤ[x]`
with a positive-dimensional fibre: there are a model `(K, L)` of the relative complex
with the global property, a smooth `R`-algebra `E` and a relative frame `U` over the base
frame with one fibre variable, such that the relative differential `U.relDifferential 0`
is nonzero (on `R[y]` the `dy` coefficient of `d(y)` is `1`), the relative de Rham
functor is nonzero on `𝟙 E`, and `H⁰(L(E))` is nonzero (constants survive). -/
theorem relative_line_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    ∃ (K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R)))
      (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
      (E : (smoothAlgebras R).FullSubcategory) (U : RelFrame 1 1 R E.obj),
      IsRelativeComplexModel F K L ∧ ProperProjective L ∧
      U.base = F ∧ U.relDifferential 0 ≠ 0 ∧
      (relDeRham R).map (𝟙 E) ≠ 0 ∧
      ¬ Limits.IsZero ((L.obj E).homology 0) :=
  RelativeTotal.relative_line_witness

end Masullo.ADII.Scholze
