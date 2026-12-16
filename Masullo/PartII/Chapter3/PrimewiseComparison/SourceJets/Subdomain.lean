module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Regular
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-! Flatness over the smaller polynomial fibre after extension of the ground domain. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.FibreCriterion

open MvPolynomial
open scoped nonZeroDivisors

universe u v

section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Cancel localization of the domain of a flat map. -/
public theorem flat_of_loc (D : Submonoid R) [Algebra R S] [IsLocalization D S]
    (g : S →+* T) (h : (g.comp (algebraMap R S)).Flat) : g.Flat := by
  let := g.toAlgebra
  let := (g.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.flat_iff_of_isLocalization S D T).mpr h

end

section

variable (σ : Type v) {A B K : Type u} [CommRing A] [CommRing B] [Field K]

private theorem flat_field [IsDomain A] (f : A →+* K) (hf : Function.Injective f) :
    f.Flat := by
  let i := algebraMap A (FractionRing A)
  let g := IsFractionRing.lift (K := FractionRing A) hf
  have e : g.comp i = f := RingHom.ext (IsFractionRing.lift_algebraMap hf)
  let := g.toAlgebra
  have h : g.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  rw [← e]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (FractionRing A) A⁰)) h

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem flat_map (f : A →+* B) (hf : f.Flat) :
    (MvPolynomial.map (σ := σ) f).Flat := by
  let := f.toAlgebra
  change (MvPolynomial.map (σ := σ) (algebraMap A B)).Flat
  rw [← MvPolynomial.algebraMap_def]
  have : Module.Flat A B := hf
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv
    (Algebra.IsPushout.equiv A (MvPolynomial σ A) B (MvPolynomial σ B)).symm.toLinearEquiv)

/-- Let a flat algebra over a polynomial ring over a domain invert
the nonzero coefficients. It is flat over the corresponding polynomial
ring over every subdomain, even for a nonflat extension of domains. -/
public theorem flat_subdomain [IsDomain A] [IsDomain B]
    {T : Type*} [CommRing T] (i : A →+* B) (hi : Function.Injective i)
    (g : MvPolynomial σ B →+* T) (hg : g.Flat)
    (h : ∀ b : B, b ≠ 0 → IsUnit (g (C b))) :
    (g.comp (MvPolynomial.map i)).Flat := by
  let l := algebraMap B (FractionRing B)
  let D := B⁰.map (C (σ := σ))
  have hu : ∀ x : D, IsUnit (g x) := by
    rintro ⟨_, b, hb, rfl⟩
    exact h b (nonZeroDivisors.ne_zero hb)
  let k : MvPolynomial σ (FractionRing B) →+* T := IsLocalization.lift hu
  have he : k.comp (algebraMap _ _) = g :=
    RingHom.ext (IsLocalization.lift_eq hu)
  have hk := flat_of_loc D k (he.symm ▸ hg)
  have hf := flat_field (l.comp i) ((IsFractionRing.injective B (FractionRing B)).comp hi)
  have e : k.comp (MvPolynomial.map (l.comp i)) = g.comp (MvPolynomial.map i) := by
    rw [MvPolynomial.algebraMap_def] at he
    refine RingHom.ext fun z => ?_
    rw [RingHom.comp_apply, ← MvPolynomial.map_map]
    exact DFunLike.congr_fun he _
  rw [← e]
  exact RingHom.Flat.comp (flat_map σ _ hf) hk

end
end Masullo.ADIV.PrimeComparison.FibreCriterion
