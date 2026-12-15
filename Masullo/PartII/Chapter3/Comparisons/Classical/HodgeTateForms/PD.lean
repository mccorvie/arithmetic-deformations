module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Paths
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.Nat.Choose.Dvd

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Evaluation at a pair of
infinitesimally close points. On a toric generator the divided difference
of p-th powers evaluates to the inverse Cartier form. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Crystalline MvPolynomial TrivSqZeroExt HodgeTateZero

universe u

section Difference

variable {T U : Type u} [CommRing T] [CommRing U] (p : ℕ) [hp : Fact p.Prime]

private theorem remainder (a b : T) :
    ∃ z : T, (a+b)^p - b^p = a^p + p * (b^(p-1)*a + a^2*z) := by
  obtain ⟨n, hn⟩ : ∃ n, p = n+2 := ⟨p-2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
  let f (i : ℕ) := a^i * b^(p-i) * (p.choose i : T)
  have h : ∑ i ∈ Finset.range (p+1), f i =
      (∑ i ∈ Finset.range n, f (i+2)) + f 1 + f 0 + f p := by
    rw [Finset.sum_range_succ, hn, Finset.sum_range_succ', Finset.sum_range_succ']
  have hd : (p : T) * a^2 ∣ ∑ i ∈ Finset.range n, f (i+2) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' : i+2 < p := hn.symm ▸ Nat.add_lt_add_right (Finset.mem_range.mp hi) _
    have hch : (p : T) ∣ (p.choose (i+2) : T) :=
      Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hi')
    rw [mul_comm (p : T)]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow a (by omega)) _) hch
  obtain ⟨z,hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [add_pow, h, hz]
  simp only [f, pow_one, Nat.choose_one_right, pow_zero, Nat.sub_zero, Nat.choose_zero_right,
    Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
  ring

/-- Divide before passing to the dual numbers. In particular, the term
in γₚ of the difference is killed by the square-zero PD structure,
including at p = 2. -/
theorem divided_difference {H : Ideal T} (γ : DividedPowers H) (x y : T) (h : x-y ∈ H)
    (f : T →+* DualNumber U) (hf : f (γ.dpow p (x-y)) = 0)
    (a : DualNumber U) (hx : f x = a) (hy : f y = inlHom U U a.fst) :
    ∃ z : T, x ^ p - y ^ p = p * z ∧ (f z).snd = a.fst ^ (p-1) * a.snd := by
  obtain ⟨w, hw⟩ := remainder p (x-y) y
  rw [sub_add_cancel, ← γ.factorial_mul_dpow_eq_pow h] at hw
  have he : p.factorial = p * (p-1).factorial := by
    have e := Nat.factorial_succ (p-1)
    rwa [Nat.sub_add_cancel hp.out.pos] at e
  rw [he, Nat.cast_mul, mul_assoc, ← mul_add] at hw
  refine ⟨_, hw, ?_⟩
  have hd : f (x-y) = inr a.snd := by
    rw [map_sub, hx, hy, inlHom_apply]
    apply TrivSqZeroExt.ext <;> simp
  rw [map_add, map_mul, hf, mul_zero, zero_add, map_add, map_mul, map_mul, map_pow,
    map_pow, hd, pow_two, inr_mul_inr, zero_mul, add_zero, hy, DualNumber.snd_mul,
    fst_pow, inlHom_apply, fst_inl, snd_inr, fst_inr, mul_zero, add_zero]

end Difference

section Pair

variable {S : DividedPowerRing.{u}} {V T U : Type u} [CommRing T] [CommRing U]
  (s : S →+* T) (v : V → T)
local notation "aug" n:arg => (eval₂Hom s (fun i : Fin (n+1) × V => v (Prod.snd i)))
variable {I : Ideal (MvPolynomial (Fin 1 × V) S)} {J : Ideal (MvPolynomial (Fin 2 × V) S)}

local notation "j" => inlHom U U
local notation "π" => AlgHom.toRingHom (fstHom U U U)

/-- The two evaluations on the double PD envelope simultaneously compute
the cofaces on every element and the divided difference on each generator. -/
theorem evaluate_pair (p : ℕ) [Fact p.Prime] {hI : S.ideal.map C ≤ I} {hJ : S.ideal.map C ≤ J}
    (E : DividedPowerEnvelope S C I hI) (F : DividedPowerEnvelope S C J hJ)
    (h' : J = RingHom.ker (aug 1))
    (d : Fin 2 → E.object →+* F.object)
    (hd : ∀ i, E.object.dividedPowers.IsDPMorphism F.object.dividedPowers (d i))
    (hc : ∀ i, (d i).comp E.structureMap.toRingHom = F.structureMap.toRingHom)
    (hx : ∀ i t, d i (E.algebraMap.toRingHom (X (0,t))) = F.algebraMap.toRingHom (X (i,t)))
    (ε : E.object →+* T) (hk : RingHom.ker ε = E.object.ideal)
    (he : ε.comp E.algebraMap.toRingHom = aug 0) (hb : ε.comp E.structureMap.toRingHom = s)
    (f : T →+* DualNumber U) (hf : ∀ a, f (s a) = j (f (s a)).fst) :
    ∃ g : F.object →+* DualNumber U,
      (∀ z, g (d 0 z) = j (f (ε z)).fst) ∧ (∀ z, g (d 1 z) = f (ε z)) ∧
      ∀ t, let x := E.algebraMap.toRingHom (X (0,t));
            ∃ z : F.object, (d 1 x)^p - (d 0 x)^p = p * z ∧
              (g z).snd = (f (v t)).fst ^ (p-1) * (f (v t)).snd := by
  classical
  let γ := DividedPowers.OfSquareZero.dividedPowers (I := kerIdeal U U) (kerIdeal_sq U U)
  let M := DividedPowerRing.of (DualNumber U) (kerIdeal U U) γ
  let u (i : Fin 2) := if i = 0 then (j).comp ((π).comp f) else f
  have ub (i) (z) : u i (s z) = f (s z) := by
    unfold u
    split
    · exact (hf _).symm
    rfl
  have uf (i) (t) : (u i t).fst = (f t).fst := by unfold u; split <;> rfl
  let b := eval₂Hom (f.comp s) (fun i : Fin 2 × V => u i.1 (v i.2))
  have be : (π).comp b = ((π).comp f).comp (aug 1) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [b, RingHom.comp_apply, eval₂Hom_C]
    · intro i
      simp only [b, RingHom.comp_apply, eval₂Hom_X']
      exact uf _ _
  have bm : J.map b ≤ M.ideal := by
    rw [h', Ideal.map_le_iff_le_comap]
    intro z hz
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun be z).trans
      ((congrArg ((π).comp f) (RingHom.mem_ker.mp hz)).trans (map_zero _)))
  have ep (l : T →+* M) : E.object.dividedPowers.IsDPMorphism M.dividedPowers (l.comp ε) := by
    apply pd_vanish
    rw [← hk]
    exact fun _ hz => RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp hz)).trans (map_zero _))
  have bc : b.comp C = (f.comp ε).comp E.structureMap.toRingHom := by
    rw [RingHom.comp_assoc, hb]
    exact RingHom.ext (eval₂Hom_C _ _)
  obtain ⟨g, hg, gd⟩ := AffineCharts.envelope_exists F M b bm
    (by rw [bc]; exact (ep f).comp _ E.structureMap.isDPMorphism)
  have gc : g.comp F.structureMap.toRingHom = f.comp s := by
    rw [← F.algebraMap_comp, ← RingHom.comp_assoc, hg, bc, RingHom.comp_assoc, hb]
  have eq (i) : g.comp (d i) = (u i).comp ε := by
    have es : (g.comp (d i)).comp E.structureMap.toRingHom = ((u i).comp ε).comp
        E.structureMap.toRingHom := by
      rw [RingHom.comp_assoc, hc, gc, RingHom.comp_assoc, hb]
      exact RingHom.ext fun a => (ub i a).symm
    refine congrArg DividedPowers.DPMorphism.toRingHom
      (envelopeHom_ext E M (.mk' (gd.comp _ (hd i))) (.mk' (ep (u i))) ?_ ?_)
    · apply DividedPowers.DPMorphism.ext
      exact funext (RingHom.congr_fun es)
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [← E.algebraMap_comp] at es
      exact RingHom.congr_fun es z
    · rintro ⟨l,t⟩
      obtain rfl : l = 0 := Fin.eq_zero l
      change g (d i (E.algebraMap.toRingHom (X (0,t)))) = _
      rw [hx, ← RingHom.comp_apply, hg]
      exact (eval₂Hom_X' _ _ _).trans (congrArg (u i) ((RingHom.congr_fun he (X (0,t))).trans
        (eval₂Hom_X' _ _ _)).symm)
  refine ⟨g, RingHom.congr_fun (eq 0), RingHom.congr_fun (eq 1), fun t => ?_⟩
  let x := E.algebraMap.toRingHom (X (0,t))
  have hm : d 1 x - d 0 x ∈ F.object.ideal := by
    unfold x
    rw [hx, hx, ← map_sub]
    apply F.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    rw [h', RingHom.mem_ker, map_sub, eval₂Hom_X', eval₂Hom_X', sub_self]
  have he' : ε x = v t := (RingHom.congr_fun he _).trans (eval₂Hom_X' _ _ _)
  refine divided_difference p F.object.dividedPowers _ _ hm g ?_ (f (v t)) ?_ ?_
  · rw [gd.map_dpow hm]
    exact DividedPowers.OfSquareZero.dpow_of_two_le (kerIdeal_sq U U) (Fact.out : p.Prime).two_le _
  · exact (RingHom.congr_fun (eq 1) x).trans (congrArg f he')
  · exact (RingHom.congr_fun (eq 0) x).trans (congrArg (u 0) he')

end Pair

end Masullo.ADIV.PrimeComparison.HodgeTateForms
