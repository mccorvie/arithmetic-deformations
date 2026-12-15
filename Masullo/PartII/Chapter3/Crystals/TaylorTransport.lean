module

public import Masullo.GeneralBases.Sec3
import Masullo.PartII.Chapter3.Crystals.TaylorTransport_Imports

/-! Taylor transport of the special-fibre crystalline coefficient, ADIV (4.1.1). -/

public section
noncomputable section
namespace Masullo.ADIV

open CategoryTheory Crystalline
open scoped TensorProduct
universe u

section TaylorCoefficients

/-- Accumulate exponents in the coefficient index while composing the operators from the right. -/
private theorem fold_coefficients {V W : Type*} {d : ℕ}
    (θ : Fin d → V → V) (D : (Fin d →₀ ℕ) → V → W)
    (hD : ∀ k j n x, D (k + Finsupp.single j n) x = D k ((θ j)^[n] x))
    (k : Fin d →₀ ℕ) (x : V) :
    D k x = D 0 (((List.ofFn fun j ↦ (θ j)^[k j]).foldr Function.comp id) x) := by
  have h (l : List (Fin d)) (a : Fin d →₀ ℕ) :
      D (a + (l.map fun j ↦ Finsupp.single j (k j)).sum) x =
        D a (((l.map fun j ↦ (θ j)^[k j]).foldr Function.comp id) x) := by
    induction l generalizing a with
    | nil => rw [List.map_nil, List.sum_nil, add_zero]; rfl
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, ← add_assoc, ih, hD]
      rfl
  specialize h (List.finRange d) 0
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finsupp.univ_sum_single, zero_add,
    ← List.ofFn_eq_map] at h
  exact h

/-- Transport the finite support and the sum along an equivalence of index types. -/
private theorem reindex_coefficients {ι κ V : Type*} [AddCommMonoid V] (e : ι ≃ κ)
    (f : ι → V) (g : κ → V) (x : V) (hf : Function.HasFiniteSupport f)
    (hs : x = ∑ᶠ i, f i) (h : ∀ i, f i = g (e i)) :
    ∃ s : Finset κ, (∀ j ∉ s, g j = 0) ∧ x = ∑ j ∈ s, g j := by
  classical
  let s := hf.toFinset
  have he (i) : i ∈ s ↔ f i ≠ 0 := hf.mem_toFinset
  refine ⟨s.map e.toEmbedding, fun j hj ↦ ?_, ?_⟩
  · rw [Finset.mem_map_equiv, he, h, e.apply_symm_apply] at hj
    exact not_not.mp hj
  · rw [Finset.sum_map, hs, finsum_eq_sum_of_support_subset f (s := s) (fun i hi ↦ (he i).mpr hi)]
    exact Finset.sum_congr rfl fun i _ ↦ h i

private theorem smooth_chart {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {d : ℕ} (t : Fin d → B)
    (het : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
           Algebra.Etale (MvPolynomial (Fin d) A) B) : Algebra.Smooth A B := by
  let := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) B :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval (R := A) t).comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin d) A) B := het
  have : Algebra.Smooth A (MvPolynomial (Fin d) A) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp A (MvPolynomial (Fin d) A) B

end TaylorCoefficients

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. On an étale coordinate chart of the special fibre,
evaluate the Taylor transport at two lifts into any GB thickening. In its common
module the value at the second lift is the sum of the divided displacements
times the iterated connection operators at the first lift. At each factorially
bounded target only finitely many summands survive. -/
theorem crystalline_taylor {R : Type u} [CommRing R] {S : CrisBase (botDPRing R)}
    [Algebra.FiniteType (botDPRing R) S.R] (E : Crystal S)
    (O : Cris S) (hO : Function.Bijective O.augmentation)
    {d : ℕ} (t : Fin d → O.B)
    (het : letI := (MvPolynomial.aeval (R := botDPRing R) t).toRingHom.toAlgebra
           Algebra.Etale (MvPolynomial (Fin d) (botDPRing R)) O.B)
    (θ : Fin d → E.value O →+ E.value O)
    (hθ : ∀ x, E.connection O x = ∑ j, θ j x ⊗ₜ[O.B] O.d (t j))
    (T : Cris S) (p₀ p₁ : O ⟶ T) (x : E.value O) :
    let term := fun α : Fin d → ℕ =>
      let op := (List.ofFn fun j : Fin d => ((θ j : E.value O → E.value O)^[α j])).foldr
        Function.comp id
      let ξ := fun j => p₁.hom (t j) - p₀.hom (t j)
      (∏ j, T.B.dividedPowers.dpow (α j) (ξ j)) •
        (show E.value T from E.obj.map p₀.op.op (op x))
    ∃ support : Finset (Fin d → ℕ),
      (∀ α ∉ support, term α = 0) ∧ E.obj.map p₁.op.op x = ∑ α ∈ support, term α := by
  intro term
  have : Algebra.Smooth (botDPRing R) O.B := smooth_chart (A := botDPRing R) t het
  have hI : O.B.ideal = ⊥ :=
    O.ker_eq.symm.trans ((RingHom.injective_iff_ker_eq_bot O.augmentation.toRingHom).mp hO.1)
  obtain ⟨D, h₀, hD, hs⟩ :=
    CrystalTransport.exists_taylor_coefficients E O hI t het θ hθ p₀ p₁
  obtain ⟨hf, he⟩ := hs x
  refine reindex_coefficients Finsupp.equivFunOnFinite _ term _ hf he fun k ↦ ?_
  rw [fold_coefficients (fun j ↦ θ j) D hD k x, h₀]
  rfl

section TaylorLine

/-! Witnesses for `crystalline_taylor_line`: the base `ℤ[X]` over `botDPRing ℤ`, the trivial
thickening `O = ℤ[X]` and the thickening `T = ℤ[X][ε₁, ε₂]/(ε₁², ε₂²)` augmented by
`εᵢ ↦ 0`, whose augmentation ideal has the divided powers `xⁿ/n!` (`T` is torsion free and
`x² = 2 · w x` on the ideal). The two lifts send `X` to `X` and `X + ε₁ + ε₂`. -/

open Polynomial TrivSqZeroExt

namespace TaylorLine

local notation "A" => Crystalline.botDPRing ℤ
local notation "P" => Polynomial A
local notation "D" => TrivSqZeroExt P P
local notation "BB" => TrivSqZeroExt D D

private def aug : BB →ₐ[A] P := (fstHom A P P).comp (fstHom A D D)

private theorem aug_apply (x : BB) : aug x = x.fst.fst := rfl

private theorem mem_ker_aug {x : BB} : x ∈ RingHom.ker aug.toRingHom ↔ x.fst.fst = 0 := by
  rw [RingHom.mem_ker]; rfl

private theorem triple {x y z : BB} (hx : x.fst.fst = 0) (hy : y.fst.fst = 0) (hz : z.fst.fst = 0) :
    x * y * z = 0 := by
  ext1 <;> ext1 <;> simp [hx, hy, hz]

private def w (x : BB) : BB := inr (inr (x.fst.snd * x.snd.fst))

private theorem sq_eq {x : BB} (hx : x.fst.fst = 0) : x ^ 2 = ((2 : ℕ) : BB) * w x := by
  rw [Nat.cast_ofNat, two_mul]
  ext1 <;> ext1 <;> simp [w, hx, pow_two]; ring


private theorem w_fst {x : BB} : (w x).fst.fst = 0 := rfl

private theorem pow_eq_zero_of_three_le {x : BB} (hx : x.fst.fst = 0) {n : ℕ} (hn : 3 ≤ n) :
    x ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, show x ^ 3 = x * x * x by ring, triple hx hx hx, zero_mul]

private theorem reg (n : ℕ) : IsSMulRegular BB (n.factorial : BB) := by
  have : IsDomain A := inferInstanceAs (IsDomain ℤ)
  have : CharZero A := inferInstanceAs (CharZero ℤ)
  intro a b hab
  simp only [smul_eq_mul, ← nsmul_eq_mul] at hab
  have hinj := smul_right_injective P (Nat.factorial_ne_zero n)
  have h : ∀ f : BB → P, (∀ z, f (n.factorial • z) = n.factorial • f z) → f a = f b :=
    fun f hf => hinj (show n.factorial • f a = n.factorial • f b by rw [← hf, ← hf, hab])
  ext1 <;> ext1
  · exact h (fun z => z.fst.fst) (fun z => by simp)
  · exact h (fun z => z.fst.snd) (fun z => by simp)
  · exact h (fun z => z.snd.fst) (fun z => by simp)
  · exact h (fun z => z.snd.snd) (fun z => by simp)

private def I : Ideal BB := RingHom.ker aug.toRingHom

private theorem hI : ∀ x ∈ I, ∀ n ≠ 0, ∃ y ∈ I, (n.factorial : BB) * y = x ^ n := by
  intro x hx n hn
  have hx' : x.fst.fst = 0 := mem_ker_aug.mp hx
  rcases n with _ | _ | _ | n
  · exact absurd rfl hn
  · exact ⟨x, hx, by simp⟩
  · exact ⟨w x, mem_ker_aug.mpr w_fst, by rw [sq_eq hx']; rfl⟩
  · exact ⟨0, I.zero_mem, by rw [mul_zero, pow_eq_zero_of_three_le hx' (by omega)]⟩

private def dp : DividedPowers I := DividedPowers.ofIsSMulRegularFactorial reg hI

private theorem dp_two {x : BB} (hx : x ∈ I) : dp.dpow 2 x = w x :=
  (DividedPowers.ofIsSMulRegularFactorial_dpow_eq_iff reg hI hx).mpr
    (by rw [sq_eq (mem_ker_aug.mp hx)]; rfl)

private theorem dp_three {x : BB} (hx : x ∈ I) {m : ℕ} (hm : 3 ≤ m) : dp.dpow m x = 0 :=
  (DividedPowers.ofIsSMulRegularFactorial_dpow_eq_iff reg hI hx).mpr
    (by rw [mul_zero, pow_eq_zero_of_three_le (mem_ker_aug.mp hx) hm])

private theorem I_cube : I ^ 3 = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [pow_succ, pow_two, Ideal.mul_le]
  intro r hr s hs
  refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun r₁ r₂ h₁ h₂ => ?_)
  · rw [Ideal.mem_bot]
    exact triple (mem_ker_aug.mp ha) (mem_ker_aug.mp hb) (mem_ker_aug.mp hs)
  · rw [Ideal.mem_bot] at h₁ h₂ ⊢
    rw [add_mul, h₁, h₂, add_zero]

private theorem w_mem_sq {x : BB} : w x ∈ I ^ 2 := by
  have : w x = inl (inr x.fst.snd) * inr (inl x.snd.fst) := by
    ext1 <;> ext1 <;> simp [w]
  rw [this, pow_two]
  exact Ideal.mul_mem_mul (mem_ker_aug.mpr rfl) (mem_ker_aug.mpr rfl)

private theorem pdFil_three : dp.pdFiltration 3 = ⊥ := by
  rw [DividedPowers.pdFiltration_eq_pow_of_dpow_mem_pow dp ?_ 3, I_cube]
  intro m hm x hx
  rcases Nat.lt_or_ge m 3 with h | h
  · obtain rfl : m = 2 := by omega
    rw [dp_two hx]; exact w_mem_sq
  · rw [dp_three hx h]; exact zero_mem _


private theorem isCompatible_bot {R : Type} [CommRing R] (S : DividedPowerRing.{0})
    (f : R →+* S) : Crystalline.DividedPowerRing.IsCompatible (Crystalline.botDPRing R) S f := by
  have hbot : (Crystalline.botDPRing R).dividedPowers.IsDPMorphism S.dividedPowers f := by
    refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
    · exact fun _ hx ↦ (Set.notMem_empty _ hx).elim
    · intro n x hx
      exact (Set.notMem_empty x hx).elim
  have hm : (Crystalline.botDPRing R).ideal.map f = (⊥ : Ideal S) :=
    Ideal.map_bot (f := f)
  have he : S.ideal + (Crystalline.botDPRing R).ideal.map f = S.ideal :=
    (congrArg (fun I : Ideal S ↦ S.ideal + I) hm).trans (add_zero _)
  exact (by rw [he]; exact ⟨S.dividedPowers, hbot, (DividedPowers.DPMorphism.id _).isDPMorphism⟩ :
    ∃ ε : DividedPowers (S.ideal + (Crystalline.botDPRing R).ideal.map f),
      (Crystalline.botDPRing R).dividedPowers.IsDPMorphism ε f ∧
      S.dividedPowers.IsDPMorphism ε (RingHom.id S))

private theorem pdMap_of_bot {B C : DividedPowerRing.{0}} (g : B →+* C)
    (h : B.ideal = ⊥) : B.dividedPowers.IsDPMorphism C.dividedPowers g := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem extends_bot : (A).dividedPowers.Extends (algebraMap A P) := by
  have hm : (A).ideal.map (algebraMap A P) = ⊥ := Ideal.map_bot
  have hbot := pdMap_of_bot (B := A) (C := DividedPowerRing.of P ⊥ (dividedPowersBot P))
    (algebraMap A P) rfl
  exact (by rw [hm]; exact ⟨_, hbot⟩ : ∃ δ : DividedPowers ((A).ideal.map (algebraMap A P)),
    (A).dividedPowers.IsDPMorphism δ (algebraMap A P))

private def base : CrisBase A where
  R := P
  extends_pd := extends_bot

private def objO : Cris base where
  B := DividedPowerRing.of P ⊥ (dividedPowersBot P)
  alg := (inferInstance : Algebra A P)
  compatible := isCompatible_bot _ _
  augmentation := AlgHom.id A P
  surjective := Function.surjective_id
  ker_eq := RingHom.ker_coe_equiv (RingEquiv.refl P)
  bounded := ⟨1, 1, by
    rw [PNat.one_coe, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]⟩

private def objT : Cris base where
  B := DividedPowerRing.of BB I dp
  alg := (inferInstance : Algebra A BB)
  compatible := isCompatible_bot _ _
  augmentation := aug
  surjective := fun p => ⟨inl (inl p), rfl⟩
  ker_eq := rfl
  bounded := ⟨1, 3, by
    rw [show ((3 : ℕ+) : ℕ) = 3 from rfl, PNat.one_coe, Nat.cast_one, one_smul]
    exact pdFil_three⟩


private theorem objT_dpow (n : ℕ) (x : BB) : objT.B.dividedPowers.dpow n x = dp.dpow n x := rfl
private theorem objT_ideal : objT.B.ideal = I := rfl

private def ξ₀ : BB := inl (inr 1) + inr (inl 1)

private theorem ξ₀_mem : ξ₀ ∈ I := mem_ker_aug.mpr (by simp [ξ₀])

private def bT : objT.B := (inl (inl X) : BB)
private def tO : objO.B := (X : P)
private def xR : base.R := (X : P)
private def ξT : objT.B := ξ₀

private def lift (b : objT.B) (hb : objT.augmentation b = xR) : objO ⟶ objT where
  hom := Polynomial.aeval b
  pd := pdMap_of_bot _ rfl
  over := by
    apply Polynomial.algHom_ext
    exact (congrArg objT.augmentation (Polynomial.aeval_X b)).trans hb

private theorem lift_hom_X (b : objT.B) (hb : objT.augmentation b = xR) : (lift b hb).hom tO = b :=
  Polynomial.aeval_X b

private theorem hb₀ : objT.augmentation bT = xR := rfl
private theorem hb₁ : objT.augmentation (bT + ξT) = xR := by
  rw [map_add, hb₀, add_eq_left]
  exact (RingHom.mem_ker).mp ξ₀_mem

private def isoZ : P ≃ₐ[ℤ] Polynomial ℤ :=
  AlgEquiv.ofCommutes (RingEquiv.refl P : P ≃+* Polynomial ℤ) (fun _ => rfl)

private theorem taylor_sq {B : DividedPowerRing.{0}} (u ξ : B) (hξ : ξ ∈ B.ideal) :
    (u + ξ) ^ 2 = u ^ 2 + 2 * u * ξ + 2 * B.dividedPowers.dpow 2 ξ := by
  have h := B.dividedPowers.factorial_mul_dpow_eq_pow (n := 2) hξ
  rw [Nat.factorial_two, Nat.cast_ofNat] at h
  rw [h]; ring

private theorem two_w_ne : (2 : BB) * dp.dpow 2 ξ₀ ≠ 0 := by
  have : CharZero A := inferInstanceAs (CharZero ℤ)
  rw [dp_two ξ₀_mem]
  intro h
  rw [← one_add_one_eq_two, add_mul, one_mul] at h
  have h' : (1 : P) + 1 = 0 := by
    simpa only [w, ξ₀, snd_add, snd_inr, fst_add, fst_inl, fst_inr, snd_inl, mul_one,
      add_zero, zero_add, snd_zero] using congrArg (fun z : BB => z.snd.snd) h
  rw [one_add_one_eq_two] at h'
  exact two_ne_zero h'

end TaylorLine

end TaylorLine

/-- Paper: Complete Example II.3.4.2.2, p. 185. On the integral affine line the unit
crystal has a Taylor evaluation of T² with a nonzero second divided-power
term. The two lifts have the same augmentation. -/
theorem crystalline_taylor_line :
    ∃ (S : CrisBase (botDPRing ℤ)) (hS : Algebra.FiniteType (botDPRing ℤ) S.R),
      letI := hS
      ∃ (iso : S.R ≃ₐ[ℤ] Polynomial ℤ) (O T : Cris S) (p₀ p₁ : O ⟶ T) (t : O.B),
        Function.Bijective O.augmentation ∧ iso (O.augmentation t) = Polynomial.X ∧
        let ξ := p₁.hom t - p₀.hom t
        ξ ∈ T.B.ideal ∧ 2 * T.B.dividedPowers.dpow 2 ξ ≠ 0 ∧
          p₁.hom (t^2) = (p₀.hom t)^2 + 2 * p₀.hom t * ξ + 2 * T.B.dividedPowers.dpow 2 ξ := by
  open TaylorLine in
  refine ⟨base, (inferInstance : Algebra.FiniteType (botDPRing ℤ) (Polynomial (botDPRing ℤ))),
    isoZ, objO, objT, lift bT hb₀, lift (bT + ξT) hb₁, tO, Function.bijective_id, rfl, ?_⟩
  dsimp only
  rw [map_pow, lift_hom_X, lift_hom_X, add_sub_cancel_left]
  exact ⟨ξ₀_mem, two_w_ne, taylor_sq (B := objT.B) _ _ ξ₀_mem⟩

end Masullo.ADIV
