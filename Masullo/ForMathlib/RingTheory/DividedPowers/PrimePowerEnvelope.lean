module

public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.PolynomialPresentation
import StacksFrontier.RingTheory.DividedPowers.PrimeOperation.Coefficients

/-! Generation of an ordinary divided power envelope by iterated prime-power divisions. -/

public section
noncomputable section
namespace Masullo.PrimePowerEnvelope
universe u

section
open DividedPowers Crystalline
open scoped TensorProduct

section
variable {A L : Type*} [CommRing A] [CommRing L] {I : Ideal A}

/-- The recursive sequence of integral divided powers, starting at x. -/
@[expose] def pdTower (δ : DividedPowers I) (p : ℕ) (x : A) : ℕ → A
  | 0 => x
  | n+1 => ((p-1).factorial : A) * δ.dpow p (pdTower δ p x n)

private theorem pdTower_mem (δ : DividedPowers I) {p : ℕ} (hp : p ≠ 0)
    {x : A} (hx : x ∈ I) (n : ℕ) : pdTower δ p x n ∈ I := by
  induction n with
  | zero => exact hx
  | succ n ih => exact I.mul_mem_left _ (δ.dpow_mem hp ih)

/-- Consecutive terms are related by division of a p-th power by p. -/
theorem pdTower_pow (δ : DividedPowers I) {p : ℕ} (hp : 0 < p)
    {x : A} (hx : x ∈ I) (n : ℕ) :
    pdTower δ p x n ^ p = (p : A) * pdTower δ p x (n+1) := by
  have hfac : p.factorial = p * (p-1).factorial := by
    cases p with
    | zero => omega
    | succ p => exact Nat.factorial_succ _
  rw [← δ.factorial_mul_dpow_eq_pow (pdTower_mem δ hp.ne' hx n), hfac, Nat.cast_mul, mul_assoc]
  rfl

/-- The prime-to-p coefficients in the divided power identities recover every
divided power from repeated p-th divisions. -/
theorem dpow_mem_of_tower (δ : DividedPowers I) (p : Nat.Primes) (g : A →+* L)
    (S' : Subring L) (hc : ∀ k : ℕ, ¬ p.val ∣ k → ∀ y : L, (k : L) * y ∈ S' → y ∈ S')
    {x : A} (hx : x ∈ I) (ht : ∀ j, g (pdTower δ p.val x j) ∈ S') (n : ℕ) :
    ∀ j, g (δ.dpow n (pdTower δ p.val x j)) ∈ S' := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j
    let v := pdTower δ p.val x j
    have hv : v ∈ I := pdTower_mem δ p.property.ne_zero hx j
    change g (δ.dpow n v) ∈ S'
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simpa only [δ.dpow_zero hv, map_one] using S'.one_mem
    by_cases hd : p.val ∣ n
    · obtain ⟨m, hm⟩ := hd
      have hm' : m < n := by nlinarith [p.property.one_lt]
      let c := (p.val-1).factorial
      have hc' : ¬ p.val ∣ c := by
        rw [Nat.Prime.dvd_factorial p.property]
        have := p.property.pos
        omega
      have hbell : ¬ p.val ∣ c ^ m * Nat.uniformBell m p.val :=
        fun hh => (p.property.dvd_mul.mp hh).elim
          (fun h => hc' (p.property.dvd_of_dvd_pow h))
          (uniformBell_not_dvd p.property)
      apply hc _ hbell
      have h := ih m hm' (j+1)
      change g (δ.dpow m ((c : A) * δ.dpow p.val v)) ∈ S' at h
      rw [δ.dpow_mul (δ.dpow_mem p.property.ne_zero hv), δ.dpow_comp p.property.ne_zero hv] at h
      simpa only [hm, mul_comm m p.val, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
        map_natCast, mul_assoc] using h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      apply hc _ hd
      have h := δ.mul_dpow (m := 1) (n := k) hv
      rw [δ.dpow_one hv, add_comm 1 k, Nat.choose_one_right] at h
      rw [← map_natCast g (k+1), ← map_mul, ← h, map_mul]
      exact S'.mul_mem (ht j) (ih k (Nat.lt_succ_self k) j)

end

section
variable {A : Type u} [CommRing A] {ι : Type} {J : Ideal A}

/-- The coefficients and divided powers of the generators generate the ordinary
envelope as a ring. -/
theorem envelope_generated (B : DividedPowerRing.{u}) {K : Ideal B}
    {hK : B.ideal.map (RingHom.id B) ≤ K} (D : DividedPowerEnvelope B (RingHom.id B) K hK)
    (x : ι → B) (hx : K = B.ideal ⊔ Ideal.span (Set.range x)) (S' : Subring D.object)
    (hcoeff : ∀ a : B, D.algebraMap.toRingHom a ∈ S')
    (hgen : ∀ s n, D.object.dividedPowers.dpow n (D.algebraMap.toRingHom (x s)) ∈ S') :
    ∀ z : D.object, z ∈ S' := by
  classical
  obtain ⟨φ, hφ, hvar, hsurj⟩ := surjectiveDividedPowerPolynomialMap B ι K hK x hx D
  have hc (a : B) : φ (algebraMap B _ a) = D.algebraMap.toRingHom a := by
    exact (DFunLike.congr_fun (congrArg DPMorphism.toRingHom hφ) a).trans
      (DFunLike.congr_fun D.algebraMap_comp a).symm
  intro z
  obtain ⟨y, rfl⟩ := hsurj z
  change φ.toRingHom y ∈ S'
  have hy : y ∈ Submodule.span B (Set.range (dividedPowerPolynomialMonomial B (ι := ι))) := by
    rw [monomial_span_eq_top]
    trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    change φ.toRingHom (∏ i ∈ n.support, dividedPowerPolynomialVariableMonomial B i (n i)) ∈ S'
    rw [map_prod]
    apply S'.prod_mem
    intro i _
    rw [← setIndexedDividedPowerPolynomialDividedPowers_dpow_variable,
      ← φ.dpow_comp _ (variable_mem_polynomialIdeal B i)]
    change D.object.dividedPowers.dpow (n i) (φ (dividedPowerPolynomialVariable B i)) ∈ S'
    rw [hvar]
    exact hgen _ _
  | zero => rw [map_zero]; exact S'.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact S'.add_mem ha hb
  | smul a b _ hb =>
    rw [Algebra.smul_def, map_mul]
    exact S'.mul_mem ((hc a).symm ▸ hcoeff a) hb

/-- The canonical rational coefficient map extends to the envelope over the zero PD ideal. -/
theorem envelope_rational_map {hb : (botDPRing A).ideal.map (RingHom.id A) ≤ J} (D : DividedPowerEnvelope (botDPRing A) (RingHom.id A) J hb) :
    ∃ f : D.object →+* ℚ ⊗[ℤ] A, f.comp D.algebraMap.toRingHom = Algebra.TensorProduct.includeRight.toRingHom := by
  classical
  let Q := ℚ ⊗[ℤ] A
  let T := DividedPowerRing.of Q ⊤ (RatAlgebra.dividedPowers ⊤)
  let c : A →+* Q := Algebra.TensorProduct.includeRight.toRingHom
  let d : DPMorphism (botDPRing A).dividedPowers T.dividedPowers :=
    DPMorphism.mk' (f := c) (IsDPMorphism.on_span _ _ (I := (botDPRing A).ideal)
      (show (botDPRing A).ideal = Ideal.span ∅ from Ideal.span_empty.symm)
      (fun _ hx => (Set.notMem_empty _ hx).elim) (fun _ hx => (Set.notMem_empty _ hx).elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) c le_top
  have ht : IdealPair.Hom.comp t (IdealPair.Hom.ofRingHom (RingHom.id A) hb) =
      IdealPair.Hom.ofDPMorphism d := IdealPair.Hom.ext_toRingHom _ _ (RingHom.comp_id _)
  let f := (D.homEquiv T d).symm ⟨t, ht⟩
  have he := congrArg Subtype.val ((D.homEquiv T d).apply_symm_apply ⟨t, ht⟩)
  exact ⟨f.val.toRingHom, congrArg IdealPair.Hom.toRingHom ((D.homEquiv_apply T d f).symm.trans he)⟩

end
end

end Masullo.PrimePowerEnvelope
