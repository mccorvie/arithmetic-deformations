module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Coefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Bockstein

/-!
# Integral étale sections and their derived reductions

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1816–1838).
Complete, Theorem II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17500–17507).

The calculation on the left of the affine formula works on any small
étale site. All coefficients are lifted to the universe of the site.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Limits FiniteFixed
attribute [local instance] HasDerivedCategory.standard enoughInjectives

universe u

variable (η : Scheme.{u})

/-- Right derived étale sections of the constant sheaf of lifted integers,
the integral object of the Bockstein triangle `integral_triangle`. -/
@[expose] def integralSections : DerivedCategory AddCommGrpCat.{u+1} :=
  integralValue η

section

private def constantCoefficients :
    AddCommGrpCat.{0} ⥤ Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1} :=
  AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙ constantSheaf η.smallEtaleTopology _

private instance constantCoefficients_additive : (constantCoefficients η).Additive :=
  inferInstanceAs (AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙
    constantSheaf η.smallEtaleTopology _).Additive

private instance constantCoefficients_limits : PreservesFiniteLimits (constantCoefficients η) :=
  inferInstanceAs (PreservesFiniteLimits (AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙
    Functor.const _ ⋙ presheafToSheaf η.smallEtaleTopology _))

private instance constantCoefficients_colimits : PreservesFiniteColimits (constantCoefficients η) :=
  inferInstanceAs (PreservesFiniteColimits (AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙
    Functor.const _ ⋙ presheafToSheaf η.smallEtaleTopology _))

private def integralResolution :
    InjectiveResolution ((constantCoefficients η).obj (AddCommGrpCat.of ℤ)) :=
  InjectiveResolution.of _

end

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The finite coefficients on the left of
the affine formula are the derived reduction of integral étale sections.
This holds for every nonzero modulus, without a flatness hypothesis. -/
def integralReductionIso (m : ℕ) [NeZero m] :
    (derivedReduction m).obj (integralSections η) ≅ value η m :=
  coefficientReductionIso (constantCoefficients η) (sections η (Scheme.Etale.mk (𝟙 η)))
    (integralResolution η) m

/-- Compatibility with maps on coefficients given by a square of the
two-term free resolutions. -/
theorem integralReductionIso_naturality {m n a b : ℕ} [NeZero m] [NeZero n]
    (h : m * b = a * n) (f : AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of (ZMod n))
    (hf : ∀ z : ℤ, f (z : ZMod m) = (((b : ℤ) * z : ℤ) : ZMod n)) :
    (derivedCoefficientMap h).app (integralSections η) ≫ (integralReductionIso η n).hom =
      (integralReductionIso η m).hom ≫ (derivedSections η).map
        ((constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).map
          (AddCommGrpCat.uliftFunctor.{u+1, 0}.map f)) :=
  coefficientReductionIso_naturality (constantCoefficients η)
    (sections η (Scheme.Etale.mk (𝟙 η))) (integralResolution η) h f hf

variable (p : ℕ) [NeZero p]

/-- Reduction from exponent `s` to `r` acts by `p^(s-r)` and the identity
on the two terms, and agrees with the actual transition of étale sections. -/
theorem integralReductionIso_transition {r s : ℕ} (h : r ≤ s) :
    (derivedCoefficientMap (show p ^ s * 1 = p ^ (s - r) * p ^ r by
      rw [mul_one, ← pow_add, Nat.sub_add_cancel h])).app (integralSections η) ≫
        (integralReductionIso η (p ^ r)).hom =
      (integralReductionIso η (p ^ s)).hom ≫ transitionMap η p h :=
  integralReductionIso_naturality η (by rw [mul_one, ← pow_add, Nat.sub_add_cancel h])
    (reducePower p h) (fun z => by rw [reducePower_intCast, Nat.cast_one, one_mul])

/-- The inclusion on étale sections uses the identity in degree −1 and
multiplication by `p` in degree zero. -/
theorem integralReductionIso_includeMap (r : ℕ) :
    (derivedCoefficientMap (show p ^ r * p = 1 * p ^ (r + 1) by
      rw [one_mul, pow_succ])).app (integralSections η) ≫
        (integralReductionIso η (p ^ (r + 1))).hom =
      (integralReductionIso η (p ^ r)).hom ≫ includeMap η p r :=
  integralReductionIso_naturality η (by rw [one_mul, pow_succ]) (inclusion p r)
    (inclusion_intCast p r)

/-- The quotient map to coefficients modulo `p` is the corresponding
projection of derived reductions. -/
theorem integralReductionIso_reduceMap (r : ℕ) :
    (derivedCoefficientMap (show p ^ (r + 1) * 1 = p ^ r * p by
      rw [mul_one, pow_succ])).app (integralSections η) ≫ (integralReductionIso η p).hom =
      (integralReductionIso η (p ^ (r + 1))).hom ≫ reduceMap η p r :=
  integralReductionIso_naturality η (by rw [mul_one, pow_succ]) (reduction p r)
    (fun z => by rw [reduction_intCast, Nat.cast_one, one_mul])

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
