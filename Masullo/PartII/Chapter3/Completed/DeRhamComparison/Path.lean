module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Primitive
public import Masullo.Foundations.Completion.Colon

/-! Continuous evaluation and integration for paths in the completed PD envelope. -/
noncomputable section
namespace Masullo.ADIV.PDCoordinate
open Crystalline DividedPowers
open scoped Classical Pointwise
attribute [local instance] dpMorphismRingHomClass
universe u

section
variable {T : Type u} [CommRing T] {J : Ideal T} (γ : DividedPowers J)
local notation "F" => pdSystem γ
local notation "δ" => completedDividedPowers γ

private def proj (n : ℕ) : (F).limit →+* T ⧸ (F).level n :=
  (Pi.evalRingHom (fun k => T ⧸ (F).level k) n).comp (F).limit.subtype

private theorem proj_ext {x y : (F).limit} (h : ∀ n, proj γ n x = proj γ n y) : x = y :=
  Subtype.ext (funext h)

private theorem proj_word (n : ℕ) (l : List (ℕ × (F).limit))
    (hl : ∀ p ∈ l, p.2 ∈ completedPDIdeal γ) :
    proj γ n (l.map fun p => (δ).dpow p.1 p.2).prod ∈
      (γ.pdFiltration (l.map Prod.fst).sum).map (Ideal.Quotient.mk ((F).level n)) := by
  induction l with
  | nil => simp [Ideal.map_top]
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨y,hy,he⟩ := (mem_completedPDIdeal_iff γ _).mp hp n
    obtain ⟨z,hz,hze⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (ih fun a ha => hl _ (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
    refine (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mpr
      ⟨γ.dpow p.1 y * z, γ.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul
        (γ.dpow_mem_pdFiltration hy) hz), ?_⟩
    rw [map_mul, hze]
    exact congrArg (· * _) (completedDividedPowers_apply γ _ _ hp n y hy he).symm

private theorem proj_level (n : ℕ) (x : (F).limit) (hx : x ∈ (pdSystem (δ)).level n) :
    proj γ n x = 0 := by
  obtain ⟨y,hy,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have h : proj γ n y ∈ (γ.pdFiltration n).map (Ideal.Quotient.mk ((F).level n)) := by
    obtain ⟨k,c,l,hl,hn,rfl⟩ := (δ).mem_pdFiltration_iff.mp hy
    rw [map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.map_mono (γ.pdFiltration_antitone (hn i))
      (proj_word γ n _ (hl i)))
  obtain ⟨z,hz,he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← he, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem,
    ← Nat.cast_smul_eq_nsmul T]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,hz,rfl⟩

private theorem extend (t : T →+ (F).limit)
    (ht : ∀ n x, x ∈ (F).level n → t x ∈ (pdSystem (δ)).level n) :
    ∃ g : (F).limit →+ (F).limit, ∀ x n a,
      x.val n = Ideal.Quotient.mk _ a → proj γ n (g x) = proj γ n (t a) := by
  choose a ha using fun (x : (F).limit) n => Ideal.Quotient.mk_surjective (x.val n)
  let b (x) (n) := proj γ n (t (a x n))
  have hb (x : (F).limit) (n) (z) (h : x.val n = Ideal.Quotient.mk _ z) :
      b x n = proj γ n (t z) := by
    have he := proj_level γ n _ (ht n _ (Ideal.Quotient.eq.mp ((ha x n).trans h)))
    rw [map_sub, map_sub, sub_eq_zero] at he
    exact he
  have hc (x : (F).limit) : b x ∈ (F).limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    rw [hb x n (a x (n+1)) (by rw [← (F).compat x (Nat.le_succ n), ← ha x (n+1),
      Ideal.Quotient.factor_mk])]
    exact (F).compat _ (Nat.le_succ n)
  refine ⟨{ toFun := fun x => ⟨b x,hc x⟩
            map_zero' := ?_
            map_add' := ?_ }, hb⟩
  · apply Subtype.ext
    funext n
    exact (hb 0 n 0 (map_zero _).symm).trans (by rw [map_zero, map_zero]; rfl)
  · intro x y
    apply Subtype.ext
    funext n
    refine (hb (x+y) n (a x n + a y n) (by rw [map_add, ha, ha]; rfl)).trans ?_
    rw [map_add, map_add]
    rfl
end

variable {A : DividedPowerRing.{u}} {ι : Type u} [Fintype ι] {J : Ideal (MvPolynomial ι A)}
  {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
  (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ)
local notation "γ" => E.object.dividedPowers
local notation "F" => pdSystem (γ)
local notation "δ" => completedDividedPowers (γ)
local notation "targetPD" => DividedPowerRing.of (System.limit (pdSystem E.object.dividedPowers)) (completedPDIdeal E.object.dividedPowers) (completedDividedPowers E.object.dividedPowers)
local notation "inc" => DPMorphism.mk' (isDPMorphism_completedDividedPowers (γ))

/-- The completed partial derivative satisfies the Leibniz rule. -/
public theorem deriv_mul (i : ι) (x y : (F).limit) :
    deriv E i (x*y) = x * deriv E i y + y * deriv E i x := by
  obtain ⟨D,hD,-⟩ := delta_spec E i
  apply Subtype.ext
  funext n
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
  have h (z : (F).limit) (c) (hc : Ideal.Quotient.mk _ c = z.val (n+1)) :
      Ideal.Quotient.mk ((F).level n) c = z.val n := by
    rw [← (F).compat z (Nat.le_succ n), ← hc, Ideal.Quotient.factor_mk]
  rw [deriv_val E i _ n (a*b) (by rw [map_mul, ha, hb]; rfl), ← hD, D.leibniz, smul_eq_mul,
    smul_eq_mul, hD, hD, map_add, map_mul, map_mul, h x a ha, h y b hb,
    ← deriv_val E i y n b hb.symm, ← deriv_val E i x n a ha.symm]
  rfl

private theorem deriv_dpow (i : ι) (k : ℕ) (hk : 0 < k) (x : (F).limit)
    (hx : x ∈ completedPDIdeal (γ)) :
    deriv E i ((δ).dpow k x) = (δ).dpow (k-1) x * deriv E i x := by
  obtain ⟨D,hD,-⟩ := delta_spec E i
  apply Subtype.ext
  funext n
  obtain ⟨a,ha,he⟩ := (mem_completedPDIdeal_iff _ _).mp hx (n+1)
  have he' : Ideal.Quotient.mk ((F).level n) a = x.val n := by
    rw [← (F).compat x (Nat.le_succ n), ← he, Ideal.Quotient.factor_mk]
  rw [deriv_val E i _ n _ (completedDividedPowers_apply _ _ _ hx _ a ha he),
    ← hD, D.map_dpow k hk a ha, smul_eq_mul, hD, map_mul,
    ← completedDividedPowers_apply _ _ _ hx _ a ha he', ← deriv_val E i x n a he.symm]
  rfl

private theorem completed_derivation (i : ι) (q : DPMorphism (γ) (δ))
    (hq : q.comp E.structureMap = (inc).comp E.structureMap) :
    ∃ D : DividedPowerDerivation A (targetPD) (q.comp E.structureMap).toRingHom (targetPD),
      ∀ x, D x = deriv E i x := by
  have he : deriv E i 1 = 0 := by
    have h := deriv_mul E i 1 1
    rw [mul_one, one_mul, eq_comm, add_eq_left] at h
    exact h
  refine ⟨{ toFun := deriv E i
            map_add' := map_add _
            map_smul' := map_zsmul _
            map_one_eq_zero' := he
            leibniz' := deriv_mul E i
            map_dpow' := deriv_dpow E i
            map_ringHom' := ?_ }, fun _ => rfl⟩
  intro r
  change deriv E i ((q.comp E.structureMap) r) = 0
  rw [hq]
  change deriv E i ((F).of (E.structureMap r)) = 0
  simpa only [mul_one, he, mul_zero] using deriv_scalar E i r 1

private theorem extend_move (i : ι) (q r : DPMorphism (γ) (δ))
    (hq : q.comp E.structureMap = (inc).comp E.structureMap)
    (hr : r.comp E.structureMap = (inc).comp E.structureMap)
    (hv : ∀ j, j ≠ i → r (envelopeCoord E j) = q (envelopeCoord E j))
    (hm : ∀ j, r (envelopeCoord E j) - q (envelopeCoord E j) ∈ completedPDIdeal (γ))
    (t u : (F).limit →+ (F).limit)
    (ht : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (t x) = proj (γ) n (q a))
    (hu : ∀ x n a, x.val n = Ideal.Quotient.mk _ a → proj (γ) n (u x) = proj (γ) n (r a)) :
    ∃ I : (F).limit →+ (F).limit,
      (∀ a x, I ((F).of (E.structureMap a) * x) = (F).of (E.structureMap a) * I x) ∧
      (∀ x, I (deriv E i x) = u x - t x) ∧
      ∀ x k, deriv E k (I x) =
        (∑ j, I (deriv E j x) * deriv E k (q (envelopeCoord E j))) +
          u x * deriv E k (r (envelopeCoord E i) - q (envelopeCoord E i)) := by
  obtain ⟨L,hL,ha,he,hd⟩ := integral_data E i (B := targetPD) q r (hr.trans hq.symm) hv hm
  obtain ⟨I,hI⟩ := extend (γ) L hL
  refine ⟨I, ?_, ?_, ?_⟩
  · intro a x
    apply proj_ext (γ)
    intro n
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
    have h : q (E.structureMap a) = (F).of (E.structureMap a) := DFunLike.congr_fun hq a
    rw [hI _ _ (E.structureMap a * b) (by rw [map_mul, hb]; rfl), ha, h, map_mul, map_mul,
      hI x n b hb.symm]
  · intro x
    apply proj_ext (γ)
    intro n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    have h : x.val n = Ideal.Quotient.mk _ a := by
      rw [← (F).compat x (Nat.le_succ n), ← ha, Ideal.Quotient.factor_mk]
    rw [hI _ _ _ (deriv_val E i x n a ha.symm), map_sub, ht _ _ a h, hu _ _ a h, he, map_add,
      add_sub_cancel_left]
  · intro x k
    apply proj_ext (γ)
    intro n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    have h : x.val n = Ideal.Quotient.mk _ a := by
      rw [← (F).compat x (Nat.le_succ n), ← ha, Ideal.Quotient.factor_mk]
    obtain ⟨D,hD⟩ := completed_derivation E k q hq
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective ((L a).val (n+1))
    have hi : (I x).val (n+1) = Ideal.Quotient.mk _ b := (hI x _ a ha.symm).trans hb.symm
    have he' : proj (γ) n (deriv E k (I x)) = proj (γ) n (D (L a)) :=
      (deriv_val E k _ n b hi).trans ((deriv_val E k _ n b hb.symm).symm.trans
        (congrArg (proj (γ) n) (hD _).symm))
    rw [he', hd, map_add, map_add, map_sum, map_sum, map_mul, map_mul, hu _ _ a h, hD]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_mul, hD, hI _ _ _ (deriv_val E j x n a ha.symm)]

private theorem of_eq (x : (F).limit) (a : E.object)
    (h : x.val 1 = Ideal.Quotient.mk _ a) : x - (F).of a ∈ completedPDIdeal (γ) := by
  rw [mem_completedPDIdeal_iff]
  intro n
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have he : (F).level 1 = E.object.ideal := by
    change (Nat.factorial 1 : E.object) • (γ).pdFiltration 1 = _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, (γ).pdFiltration_one]
  refine ⟨b-a, ?_, ?_⟩
  · rw [← he, ← Ideal.Quotient.eq, ← h, ← (F).compat x (Nat.succ_pos n), ← hb,
      Ideal.Quotient.factor_mk]
  rw [map_sub, show Ideal.Quotient.mk ((F).level n) b = x.val n by
    rw [← (F).compat x (Nat.le_succ n), ← hb, Ideal.Quotient.factor_mk]]
  rfl

private theorem killed_dp (U : (F).limit →+* (F).limit)
    (hk : ∀ x ∈ completedPDIdeal (γ), U x = 0) :
    (δ).IsDPMorphism (δ) U := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_), fun k h x hx => ?_⟩
  · rw [Ideal.mem_comap, hk _ hx]; exact Ideal.zero_mem _
  rw [hk _ hx, (δ).dpow_eval_zero h, hk _ ((δ).dpow_mem h hx)]

/-- Partial substitutions by the images of the generators under a retraction
annihilating the PD ideal. Adjacent substitutions differ by a Taylor integral. -/
public theorem paths (U : (F).limit →+* (F).limit)
    (ha : ∀ a, U ((F).of (E.structureMap a)) = (F).of (E.structureMap a))
    (hk : ∀ x ∈ completedPDIdeal (γ), U x = 0)
    (hm : ∀ x, U x - x ∈ completedPDIdeal (γ)) :
    let Y := fun j => (F).of (envelopeCoord E j)
    let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
    ∃ T : Finset ι → (F).limit → (F).limit, (∀ x, T ∅ x = x) ∧ (∀ x, T Finset.univ x = U x) ∧
      ∀ S i, i ∉ S → ∃ I : (F).limit →+ (F).limit,
        (∀ a x, I ((F).of (E.structureMap a) * x) = (F).of (E.structureMap a) * I x) ∧
        (∀ x, I (deriv E i x) = T (insert i S) x - T S x) ∧
        ∀ x k, deriv E k (I x) = (∑ j, I (deriv E j x) * deriv E k (z S j)) +
          T (insert i S) x * deriv E k (z (insert i S) i - z S i) := by
  intro Y z
  have hz (S : Finset ι) (j) : z S j - Y j ∈ completedPDIdeal (γ) := by
    unfold z
    split
    · exact hm _
    · rw [sub_self]; exact Ideal.zero_mem _
  choose q hq hv using fun S => exists_envelope_dpMorphism E (targetPD) ((inc).comp E.structureMap)
    (z S) (envelope_eval₂Hom_map_le_of_sub_mem E (targetPD) (inc) (z S) (hz S))
  choose T hT using fun S => extend (γ) (q S).toRingHom.toAddMonoidHom
    (fun n _ hx => pd_le (q S).isDPMorphism n hx)
  have ht (S) (x : (F).limit) (n a) (h : x.val n = Ideal.Quotient.mk _ a) :
      proj (γ) n (T S x) = proj (γ) n (q S a) := hT S x n a h
  refine ⟨fun S => T S, ?_, ?_, ?_⟩
  · have he : q ∅ = (inc) := by
      apply envelope_dpMorphism_ext E _ _ (hq ∅)
      intro j
      rw [hv]
      exact ite_eq_right (Finset.notMem_empty _)
    intro x
    apply Subtype.ext
    funext n
    obtain ⟨a,h⟩ := Ideal.Quotient.mk_surjective (x.val n)
    exact (ht ∅ x n a h.symm).trans ((congrArg (fun t : DPMorphism (γ) (δ) =>
      proj (γ) n (t a)) he).trans h)
  · let u := DPMorphism.mk' (killed_dp E U hk)
    have he : q Finset.univ = u.comp (inc) := by
      apply envelope_dpMorphism_ext E
      · refine (hq _).trans ?_
        ext a n
        exact congrArg (fun x : (F).limit => x.val n) (ha a).symm
      intro j
      rw [hv]
      exact ite_eq_left (Finset.mem_univ _)
    intro x
    apply Subtype.ext
    funext n
    obtain ⟨a,h⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    have h' : x.val n = Ideal.Quotient.mk _ a := by
      rw [← (F).compat x (Nat.le_succ n), ← h, Ideal.Quotient.factor_mk]
    have he' := hk _ (of_eq E x a (by rw [← (F).compat x (Nat.succ_pos n), ← h,
      Ideal.Quotient.factor_mk]))
    rw [map_sub, sub_eq_zero] at he'
    refine (ht Finset.univ x n a h').trans ?_
    rw [he, he']
    rfl
  · intro S i _
    have he (j) (hj : j ≠ i) : q (insert i S) (envelopeCoord E j) = q S (envelopeCoord E j) := by
      rw [hv, hv]
      simp only [z, Finset.mem_insert, hj, false_or]
    have hs (j) : q (insert i S) (envelopeCoord E j) - q S (envelopeCoord E j) ∈
        completedPDIdeal (γ) := by
      rw [hv, hv, ← sub_sub_sub_cancel_right _ _ (Y j)]
      exact Ideal.sub_mem _ (hz _ _) (hz _ _)
    obtain ⟨I,hl,hI,hg⟩ := extend_move E i _ _ (hq S) (hq (insert i S)) he hs
      (T S) (T (insert i S)) (ht S) (ht (insert i S))
    exact ⟨I,hl,hI,fun x k => by simpa only [hv] using hg x k⟩
end Masullo.ADIV.PDCoordinate
