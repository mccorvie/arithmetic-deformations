module

public import Masullo.AppendixA.Relative.Construction.IntegralAmbient

/-! Complete A.7.3.6. Integrality for the full tensor product
of prime envelopes. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ

variable {P B D : Type} [CommRing P] [Algebra S P] [CommRing B] [CommRing D] [Algebra ℚ D]
  (L : Ambient P) (J : Ideal P)
local notation "ι" => algebraMap S P

private theorem orbit_unit (p : Nat.Primes) (f : P →+* D)
    (hf : IsNilpotent (f (ι h))) (j : ℕ) :
    IsUnit (f ((L.lambda.adams p.val)^[j] (ι (qInt p.val)))) := by
  induction j generalizing f with
  | zero =>
    let q := f (ι Polynomial.X)
    have hd : q - 1 ∣ f (ι (qInt p.val)) - p.val := by
      rw [qInt_eq_sum, map_sum, map_sum, ← nsmul_one, ← Finset.card_range p.val,
        ← Finset.sum_const, Finset.card_range, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [map_pow, map_pow]
      exact sub_one_dvd_pow_sub_one _ _
    obtain ⟨a,ha⟩ := hd
    rw [h, map_sub, map_one, map_sub, map_one] at hf
    have hu : IsUnit (p.val : D) := by
      simpa only [map_natCast] using
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℚ) ≠ 0)).map
          (algebraMap ℚ D)
    have hn : IsNilpotent (f (ι (qInt p.val)) - p.val) := by
      rw [ha]
      exact (Commute.all _ _).isNilpotent_mul_right hf
    simpa only [sub_add_cancel, Function.iterate_zero_apply] using hn.isUnit_add_right_of_commute hu (Commute.all _ _)
  | succ j ih =>
    let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
    have he : (φ : P → P) = L.lambda.adams p.val :=
      L.special.coe_adamsRingHom p.property.ne_zero
    rw [Function.iterate_succ_apply', ← he]
    rw [← he] at ih
    refine ih (f.comp φ) ?_
    rw [RingHom.comp_apply, h, map_sub, map_one, map_sub, map_one,
      show φ (ι Polynomial.X) = ι Polynomial.X ^ p.val from
        (congrFun he _).trans (L.adams_q _ p.property.ne_zero), map_sub, map_one, map_pow]
    rw [h, map_sub, map_one, map_sub, map_one] at hf
    obtain ⟨a,ha⟩ := sub_one_dvd_pow_sub_one (f (ι Polynomial.X)) p.val
    rw [ha]
    exact (Commute.all _ _).isNilpotent_mul_right hf

private theorem units (p : Nat.Primes) (f : P →+* D)
    (hf : IsNilpotent (f (ι h))) : ∀ d : L.denoms p, IsUnit (f d.val) := by
  have hu : L.denoms p ≤ (IsUnit.submonoid D).comap f.toMonoidHom := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      change IsUnit (f (z : P))
      have hz' : IsUnit (z : ℚ) := isUnit_iff_ne_zero.mpr
        (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz))
      simpa only [map_intCast] using hz'.map (algebraMap ℚ D)
    · rintro _ ⟨j,rfl⟩
      exact orbit_unit L p f hf j
  exact fun d => hu d.property

variable {m : ℕ} (f : L.Bf J →+* D) (g : B →+* D) (k : P →+* B)
local notation "jP" => algebraMap P (L.Bf J)

private theorem on_factor (he : ∀ z, f (jP z) = g (k z))
    (hs : IsUnit (m.factorial : B)) (hm : k (ι h) ^ m = 0)
    (hj : ∀ x ∈ J, k x ∈ increments B) (p : Nat.Primes) (y : L.Ef J p) :
    f (L.includeFraction J p y) ∈ g.range := by
  let v := g.comp k
  have hn : IsNilpotent (v (ι h)) := ⟨m, by rw [RingHom.comp_apply, ← map_pow, hm, map_zero]⟩
  let u : Localization (L.denoms p) →+* D := IsLocalization.lift (units L p v hn)
  have hu (z : P) : u (algebraMap P _ z) = v z := IsLocalization.lift_eq _ z
  have hxy : f (L.includeFraction J p y) = u y.val := by
    obtain ⟨⟨a,s⟩,hs'⟩ := IsLocalization.surj (L.denoms p) y.val
    have hc : y * algebraMap P (L.Ef J p) s.val = algebraMap P _ a := Subtype.ext hs'
    apply (units L p v hn s).mul_right_cancel
    have hh := congrArg (fun z => f (L.includeFraction J p z)) hc
    simp only [map_mul, AlgHom.commutes, he] at hh
    have ht := congrArg u hs'
    rw [map_mul, hu, hu] at ht
    exact hh.trans ht.symm
  rw [hxy]
  exact prime_integral L p u g k J hu hs hm hj y

/-- Every element of the actual pre-completion tensor envelope
has integral value in such a jet. -/
theorem envelope (he : ∀ z, f (jP z) = g (k z))
    (hs : IsUnit (m.factorial : B)) (hm : k (ι h) ^ m = 0)
    (hj : ∀ x ∈ J, k x ∈ increments B) (x : L.Bf J) : f x ∈ g.range := by
  let v (a : Σ p : Nat.Primes, L.Ef J p) : L.Bf J := L.includeFraction J a.1 a.2
  let C := Algebra.adjoin P (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict C
    (fun y => Algebra.subset_adjoin ⟨⟨p, y⟩, rfl⟩)
  let l := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  have hl : CommAlgCat.ofHom (C.val.comp l.hom) = 𝟙 (L.Bf J) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro y
    have hy := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc
      (fun p => CommAlgCat.ofHom (i p)) p)) y
    exact congrArg Subtype.val hy
  have hx : (l.hom x : L.Bf J) = x := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hl) x
  rw [← hx]
  refine Algebra.adjoin_induction (p := fun y _ => f y ∈ g.range) ?_
    (fun z => ⟨k z,(he z).symm⟩) ?_ ?_ (l.hom x).property
  · rintro _ ⟨⟨p,y⟩,rfl⟩
    exact on_factor L J f g k he hs hm hj p y
  · intro a b _ _ ha hb
    rw [map_add]
    exact g.range.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact g.range.mul_mem ha hb

end Masullo.ADI.Scholze.Construction.IntegralOrbit
