module

public import Masullo.AppendixA.Relative.ProjectivityCore
import Masullo.AppendixA.Relative.Projectivity_Imports
import Masullo.AppendixA.Relative.Construction.Complete

/-! Complete A.7.3.6–A.7.3.8, pp. 578–579. The construction and its
projectivity assertion use the same strict relative chain model.
Conventions and the precise comparison predicates are in ProjectivityCore. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame RelFrame smoothAlgebras relDeRham relCoh relDeRhamCoh constIncl
  constAug IsRelativeComplex IsRelativeComplexModel ProperProjective QConnection)
open Masullo.ADII.Higher (ChainAlgebra)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars totalDerivedExtensionScalarsComp)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Loc(" R "," m ")" => Localization.Away ((Nat.factorial m : ℕ) : Am(R, m))
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Theorem 7.3.6: the relative construction -/

section Construction

/-- Paper: Complete Theorem A.7.3.6, p. 578, with Lemmas 7.3.3 and 7.3.5 (p. 91: "At `m = 1` the comparison is
integral"; `1! = 1`). There is a relative construction for every base with étale coordinates. -/
theorem scholze_relative_construction (F : ZFrame d R) :
    ∃ K, IsRelConstruction F K := by
  exact ⟨_, Construction.isRelConstruction F⟩

/-- Paper: Complete Theorem A.7.3.6, p. 578. Non-vacuity of the coefficients: for `R = ℤ` and every `m ≥ 1`,
`B_m[1/m!] = (ℤ[h]/hᵐ)[1/m!]` is a nonzero ring. -/
theorem factPrec_nontrivial (m : ℕ) (_hm : 1 ≤ m) : Nontrivial Loc(ℤ, m) := by
  obtain ⟨e, he, _⟩ := relBase_powerSeries ℤ
  let g : Ah(ℤ) →+* ℚ := (Int.castRingHom ℚ).comp (PowerSeries.constantCoeff.comp e.toRingHom)
  have hh : g (algebraMap S Ah(ℤ) h) = 0 := by
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he,
      PowerSeries.constantCoeff_X, map_zero]
  have hg : ∀ a ∈ (hIdeal(Ah(ℤ))) ^ m, g a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp
      (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp _hm) ha)
    rw [map_mul, hh, mul_zero]
  let φ : Am(ℤ, m) →+* ℚ := Ideal.Quotient.lift _ g hg
  have hfac : IsUnit (φ ((Nat.factorial m : ℕ) : Am(ℤ, m))) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact (IsLocalization.Away.lift ((Nat.factorial m : ℕ) : Am(ℤ, m)) hfac :
    Loc(ℤ, m) →+* ℚ).domain_nontrivial

end Construction

section Projectivity

/-- Paper: Complete Lemma A.7.3.7 and Proposition A.7.3.8, p. 579, `prop:scholze-relative-projectivity`. For the
relative complex of Theorem 7.3.6 (with a nonnegative model `Knat` as in ADII Theorem 9.3.1 whose
termwise reductions compute the derived ones), for `X/R` proper smooth with every
`Pⁱ = Hⁱ_dR(X/R)` finite projective over `R`, the sequences (7.3.4) are exact (`LayerSequences`),
and `H_qⁱ(X/R)` is finite projective over `B` and reduces to `Pⁱ` (`ProperProjective`). -/
theorem scholze_relative_projectivity (F : ZFrame d R) :
    ∃ K Knat, IsRelConstruction F K ∧ IsRelativeComplexModel F K Knat ∧ ComputesPrec Knat ∧
      LayerSequences Knat ∧ ProperProjective Knat := by
  exact ⟨_, _, Construction.relative_projectivity F⟩

end Projectivity

end Masullo.ADI.Scholze
