module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Local
import Mathlib.RingTheory.Localization.BaseChange

/-!
Complete, Theorem I.3.1.3.1, p. 76, lines 5646–5660.
ADII v1, Theorem 10.5.1, p. 37, lines 2951–2967.

The prime-power comparison with the original and the single-prime
fractional algebras. Both maps to the enlargement are the genuine
inclusions after tensoring with the cyclotomic local ring.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open MvPolynomial
open scoped TensorProduct

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "Q[" r "]" => Localization (commonDenominators r)
local notation "base(" C "," r ")" => RingHom.toAlgebra (RingHom.comp (algebraMap P[r] C) (algebraMap S P[r]))

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)
  (ν : Enlargement) {m : ℕ} [NeZero m]

private theorem tensor_injective {C H : Type} [CommRing C] [CommRing H] [Algebra S C]
    [Algebra S H] (m : ℕ) [NeZero m] (f : C →ₐ[S] H) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) f :
      V[m] ⊗[S] C →ₐ[V[m]] V[m] ⊗[S] H) := by
  let _ : Algebra C (V[m] ⊗[S] C) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra H (V[m] ⊗[S] H) := Algebra.TensorProduct.rightAlgebra
  let M := (RingHom.ker (evalZeta m)).primeCompl
  have : IsLocalization (Algebra.algebraMapSubmonoid C M) (V[m] ⊗[S] C) :=
    IsLocalization.tensorRight _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid H M) (V[m] ⊗[S] H) :=
    IsLocalization.tensorRight _ _
  let F : V[m] ⊗[S] C →ₐ[V[m]] V[m] ⊗[S] H :=
    Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) f
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Algebra.algebraMapSubmonoid C M) F.toRingHom).mpr
  intro a b
  refine ⟨congrArg _, fun h => ?_⟩
  change algebraMap H (V[m] ⊗[S] H) (f a) = algebraMap H (V[m] ⊗[S] H) (f b) at h
  rw [IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid H M)] at h
  obtain ⟨⟨_, c, hc, rfl⟩, h⟩ := h
  apply (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid C M) _).mpr
  refine ⟨⟨_, c, hc, rfl⟩, hf ?_⟩
  simpa only [map_mul, f.commutes] using h

variable {C : Type} [CommRing C] [Algebra P[r] C]

private def includeAlg (ι : C →ₐ[P[r]] U.toAmbient.Bf U.J) :
    letI := base(C,r)
    C →ₐ[S] U.enlarged ν := by
  let _ := base(C,r)
  refine { (U.toEnlarged ν).comp ι.toRingHom with commutes' := ?_ }
  intro a
  apply Subtype.ext
  change U.toCommon (ι (algebraMap P[r] C (algebraMap S P[r] a))) = algebraMap S Q[r] a
  rw [ι.commutes, U.toCommon.commutes, ← IsScalarTower.algebraMap_apply]

private theorem localized_bijective (hm : IsPrimePow m) (ι : C →ₐ[P[r]] U.toAmbient.Bf U.J)
    (hi : Function.Injective ι)
    (hj : ∀ x ∈ U.J, ∃ y, U.toCommon (ι y) = frac (U.toAmbient.lambda.adams m x) hm.one_lt) :
    letI := base(C,r)
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) (includeAlg U ν ι) :
      V[m] ⊗[S] C →ₐ[V[m]] V[m] ⊗[S] U.enlarged ν) := by
  let _ := base(C,r)
  let F : V[m] ⊗[S] C →ₐ[V[m]] V[m] ⊗[S] U.enlarged ν :=
    Algebra.TensorProduct.map (AlgHom.id V[m] V[m]) (includeAlg U ν ι)
  let G := (localMap U ν m).comp F
  have hG (x : C) : G (1 ⊗ₜ[S] x) = realize r (U.toCommon (ι x)) :=
    (localMap_tmul U ν (1 : V[m]) (includeAlg U ν ι x)).trans (one_smul _ _)
  refine ⟨tensor_injective m _ (fun _ _ h => hi (U.toCommon_injective (congrArg Subtype.val h))), ?_⟩
  have sub : (localMap U ν m).range ≤ G.range := by
    refine localMap_le U ν hm.one_lt (.inl ⟨rfl, .inl hm⟩) G.range ?_ ?_
    · intro i
      refine ⟨1 ⊗ₜ[S] algebraMap P[r] C (X i), ?_⟩
      change G (1 ⊗ₜ[S] algebraMap P[r] C (X i)) = X i
      rw [hG, ι.commutes, U.toCommon.commutes, realize_poly, map_X]
    · intro x hx
      obtain ⟨y, hy⟩ := hj x hx
      exact ⟨_, (hG y).trans (congrArg (realize r) hy)⟩
  intro z
  obtain ⟨y, hy⟩ := sub (show localMap U ν m z ∈ (localMap U ν m).range from ⟨z, rfl⟩)
  exact ⟨y, localMap_injective U ν m hy⟩


private theorem factor_injective (p : Nat.Primes) :
    Function.Injective (U.toAmbient.includeFraction U.J p) := by
  have hinj : Function.Injective (U.factorToCommon p) := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (U.toAmbient.denoms p)]
    have h (x : P[r]) : U.factorToCommon p (algebraMap P[r] _ x) = algebraMap P[r] Q[r] x :=
      IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := commonDenominators r)
        («S» := Localization (U.toAmbient.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
        (fun {_} hx => U.denoms_le_common p hx) x
    intro a b
    refine ⟨congrArg _, fun he => ?_⟩
    rw [h, h] at he
    have ha := congrArg (realize r) he
    rw [realize_poly, realize_poly] at ha
    exact congrArg _ (MvPolynomial.map_injective _ (IsFractionRing.injective S K) ha)
  intro x y h
  apply Subtype.ext
  apply hinj
  rw [← U.toCommon_includeFraction, h, U.toCommon_includeFraction]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76. The original
unenlarged algebra and either enlargement agree over the local ring at
every prime power. -/
def originalEquiv (hm : IsPrimePow m) :
    letI := base(U.toAmbient.Bf U.J,r)
    V[m] ⊗[S] U.toAmbient.Bf U.J ≃ₐ[V[m]] V[m] ⊗[S] U.enlarged ν := by
  let _ := base(U.toAmbient.Bf U.J,r)
  exact AlgEquiv.ofBijective _ (localized_bijective U ν hm (AlgHom.id _ _)
    Function.injective_id (fun _ hx => U.adams_frac_mem_range hx hm))

/-- The isomorphism is scalar extension of `toEnlarged`. -/
theorem originalEquiv_tmul (hm : IsPrimePow m) (v : V[m]) (x : U.toAmbient.Bf U.J) :
    letI := base(U.toAmbient.Bf U.J,r)
    originalEquiv U ν hm (v ⊗ₜ[S] x) = v ⊗ₜ[S] U.toEnlarged ν x := by rfl

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76. The individual
prime factor already gives the full localized algebra at the indicated power. -/
def singlePrimeEquiv (p : Nat.Primes) (j : ℕ) (hm : m = p.val ^ (j+1)) :
    letI := base(U.toAmbient.Ef U.J p,r)
    V[m] ⊗[S] U.toAmbient.Ef U.J p ≃ₐ[V[m]] V[m] ⊗[S] U.enlarged ν := by
  subst m
  let _ := base(U.toAmbient.Ef U.J p,r)
  exact AlgEquiv.ofBijective _
    (localized_bijective U ν (p.property.isPrimePow.pow (Nat.succ_ne_zero j))
      (U.toAmbient.includeFraction U.J p) (factor_injective U p) (primePower_factor U p j))

/-- This is the composite of the two canonical maps of the paper. -/
theorem singlePrimeEquiv_tmul (p : Nat.Primes) (j : ℕ) (hm : m = p.val ^ (j+1)) (v : V[m])
    (x : U.toAmbient.Ef U.J p) :
    letI := base(U.toAmbient.Ef U.J p,r)
    singlePrimeEquiv U ν p j hm (v ⊗ₜ[S] x) =
      v ⊗ₜ[S] U.toEnlarged ν (U.toAmbient.includeFraction U.J p x) := by
  subst m
  rfl

end Masullo.ADII.Hab.PowerDescent
