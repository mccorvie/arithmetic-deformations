module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Alternating

/-! Integration in one coordinate of a factorially completed PD envelope. -/
noncomputable section
namespace Masullo.ADIV.PDCoordinate
open Crystalline DividedPowers Filter
open scoped Classical Pointwise
attribute [local instance] dpMorphismRingHomClass
universe u
variable {A : DividedPowerRing.{u}} {ι : Type u} [Fintype ι] {J : Ideal (MvPolynomial ι A)}
  {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
  (E : DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ)
  (i : ι)

local notation "F" => pdSystem E.object.dividedPowers
local notation "γ" => E.object.dividedPowers
local notation "θ" k:arg => presentationTaylorCoeff E (Finsupp.single i k)

private theorem next_coeff (k : ℕ) (x : E.object) :
    (θ (k+1)) x = (θ k) (envelopeDelta E i x) := by
  rw [Finsupp.single_add, presentationTaylorCoeff_add]
  rfl

private theorem coeff_comm (j : ι) (k : ℕ) (x : E.object) :
    envelopeDelta E j ((θ k) x) = (θ k) (envelopeDelta E j x) :=
  congrFun (show ⇑(envelopeDelta E j) ∘ ⇑(θ k) = ⇑(θ k) ∘ ⇑(envelopeDelta E j) by
    rw [envelopeDelta, ← presentationTaylorCoeff_add, ← presentationTaylorCoeff_add, add_comm]) x

private theorem coeff_zero (x : E.object) : (θ 0) x = x := by
  rw [Finsupp.single_zero, presentationTaylorCoeff_zero]
  rfl

private theorem support_bound (x : E.object) :
    ∀ᶠ m : ℕ in atTop, ∀ K ∈ envelopeTaylorSupport E x, K i < m := by
  obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range ((envelopeTaylorSupport E x).image (· i))
  exact (eventually_ge_atTop m).mono fun _ h K hK =>
    lt_of_lt_of_le (Finset.mem_range.mp (hm (Finset.mem_image_of_mem _ hK))) h

private theorem coeff_scalar (k : ℕ) (r : A) (x : E.object) :
    (θ k) (E.structureMap r * x) = E.structureMap r * (θ k) x := by
  induction k generalizing x with
  | zero => rw [coeff_zero, coeff_zero]
  | succ k ih =>
    obtain ⟨D,hD,-⟩ := delta_spec E i
    have hr : D (E.structureMap r) = 0 := D.map_ringHom r
    rw [next_coeff, next_coeff, ← hD, D.leibniz, hr, smul_zero, add_zero, smul_eq_mul, hD]
    exact ih _

private theorem coeff_weight (k n : ℕ) (x : E.object) (hx : x ∈ (γ).pdFiltration n) :
    (θ k) x ∈ (γ).pdFiltration (n-k) := by
  induction k generalizing n x with
  | zero => rwa [coeff_zero, Nat.sub_zero]
  | succ k ih =>
    rw [next_coeff, Nat.add_comm k, ← Nat.sub_sub]
    apply ih
    obtain ⟨D,hD,hd⟩ := delta_spec E i
    cases n with
    | zero => simp
    | succ n => rw [← hD]; exact hd n _ hx


section
variable {B : DividedPowerRing.{u}} (q : DPMorphism E.object.dividedPowers B.dividedPowers)
local notation "δ" => B.dividedPowers

private theorem integral_exists (s : B) (x : E.object) :
    ∃ y : B, ∀ᶠ m : ℕ in atTop, y =
      ∑ k ∈ Finset.range m, q ((θ k) x) * (δ).dpow (k+1) s := by
  obtain ⟨m, hm⟩ := (support_bound E i x).exists
  refine ⟨∑ k ∈ Finset.range m, q ((θ k) x) * (δ).dpow (k+1) s,
    (eventually_ge_atTop m).mono fun n hn => Finset.sum_subset (Finset.range_mono hn) ?_⟩
  intro k _ hk
  rw [presentationTaylorCoeff_eq_zero_of_notMem E fun h =>
    hk (Finset.mem_range.mpr (by simpa only [Finsupp.single_eq_same] using hm _ h)), map_zero, zero_mul]

private def integral (s : B) : E.object →+ B where
  toFun x := (integral_exists E i q s x).choose
  map_zero' := by
    obtain ⟨m, hm⟩ := (integral_exists E i q s 0).choose_spec.exists
    refine hm.trans ?_
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
  map_add' x y := by
    obtain ⟨m, ha, hb, hc⟩ := ((integral_exists E i q s (x+y)).choose_spec.and
      ((integral_exists E i q s x).choose_spec.and (integral_exists E i q s y).choose_spec)).exists
    refine ha.trans ?_
    simp only [hb, hc, map_add, add_mul, Finset.sum_add_distrib]

private theorem integral_eq (s : B) (x : E.object) :
    ∀ᶠ m : ℕ in atTop, integral E i q s x =
      ∑ k ∈ Finset.range m, q ((θ k) x) * (δ).dpow (k+1) s :=
  (integral_exists E i q s x).choose_spec

private theorem integral_scalar (s : B) (r : A) (x : E.object) :
    integral E i q s (E.structureMap r * x) = q (E.structureMap r) * integral E i q s x := by
  obtain ⟨m, ha, hb⟩ := ((integral_eq E i q s (E.structureMap r * x)).and
    (integral_eq E i q s x)).exists
  simp only [ha, hb, coeff_scalar, map_mul, Finset.mul_sum, mul_assoc]


private theorem derivative_integral (s : B) (hs : s ∈ B.ideal)
    (D : DividedPowerDerivation A B (q.comp E.structureMap).toRingHom B) (x : E.object) :
    D (integral E i q s x) =
      (∑ j, integral E i q s (envelopeDelta E j x) * D (q (envelopeCoord E j))) +
      (q x + integral E i q s (envelopeDelta E i x)) * D s := by
  obtain ⟨m, ha, hb, hm⟩ := ((integral_eq E i q s x).and
    ((eventually_all.mpr fun j => integral_eq E i q s (envelopeDelta E j x)).and
      (support_bound E i x))).exists
  have hz : (θ m) x = 0 := presentationTaylorCoeff_eq_zero_of_notMem E fun h =>
    lt_irrefl m (by simpa only [Finsupp.single_eq_same] using hm _ h)
  have he : ∑ k ∈ Finset.range m, q ((θ k) x) * (δ).dpow k s =
      q x + integral E i q s (envelopeDelta E i x) := by
    have h := Finset.sum_range_succ' (fun k => q ((θ k) x) * (δ).dpow k s) m
    rw [Finset.sum_range_succ, hz, map_zero, zero_mul, add_zero, coeff_zero, (δ).dpow_zero hs,
      mul_one, add_comm] at h
    rw [hb]
    exact h.trans (congrArg (q x + ·) (Finset.sum_congr rfl fun k _ => by rw [next_coeff]))
  rw [ha, ← he, map_sum]
  simp only [hb, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [D.leibniz, D.map_dpow _ (Nat.succ_pos k) _ hs, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Nat.succ_sub_one, ← mul_assoc, add_comm, envelopeTaylor_derivation E B q B D,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_comm, smul_eq_mul]
  ring

private theorem taylor_single (s : ι → B) (hs : s i ∈ B.ideal)
    (h : ∀ j, j ≠ i → s j = 0) (x : E.object) :
    ∑ K ∈ envelopeTaylorSupport E x, q (presentationTaylorCoeff E K x) * taylorMonomial B s K =
      q x + integral E i q (s i) (envelopeDelta E i x) := by
  obtain ⟨m, hm, hi⟩ := ((support_bound E i x).and
    (integral_eq E i q (s i) (envelopeDelta E i x))).exists
  let g (K : ι →₀ ℕ) := q (presentationTaylorCoeff E K x) * taylorMonomial B s K
  let S := envelopeTaylorSupport E x
  let T := Finset.range (m+1)
  let e : ℕ ↪ (ι →₀ ℕ) := ⟨Finsupp.single i, Finsupp.single_injective i⟩
  have hsum : ∑ K ∈ S, g K = ∑ k ∈ T, g (e k) := by
    refine (Finset.sum_subset (Finset.subset_union_left (s₁ := S) (s₂ := T.map e)) ?_).trans ?_
    · intro K _ hK
      simp only [g, presentationTaylorCoeff_eq_zero_of_notMem E hK, map_zero, zero_mul]
    symm
    refine Finset.sum_of_injOn e e.injective.injOn
      (fun k hk => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k,hk,rfl⟩)) ?_ (fun _ _ => rfl)
    intro K hK hne
    have hk : K ∈ S := (Finset.mem_union.mp hK).resolve_right fun hm' =>
      hne (Finset.mem_map.mp hm')
    have hn : ¬ K.support ⊆ {i} := fun H => hne
      ⟨K i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (hm K hk)),
        (Finsupp.support_subset_singleton.mp H).symm⟩
    obtain ⟨j,hj,hji⟩ := Finset.not_subset.mp hn
    refine mul_eq_zero_of_right _ ?_
    exact Finset.prod_eq_zero hj (by rw [h j (by simpa using hji),
      (δ).dpow_eval_zero (Finsupp.mem_support_iff.mp hj)])
  have he (k : ℕ) : g (e k) = q ((θ k) x) * (δ).dpow k (s i) := by
    unfold g
    refine congrArg (q ((θ k) x) * ·) ?_
    change taylorMonomial B s (Finsupp.single i k) = _
    by_cases hk : k = 0
    · rw [hk, Finsupp.single_zero, taylorMonomial_zero, (δ).dpow_zero hs]
    rw [taylorMonomial, Finsupp.support_single _ hk, Finset.prod_singleton, Finsupp.single_eq_same]
  refine hsum.trans ?_
  simp only [T, he, Finset.sum_range_succ', coeff_zero, (δ).dpow_zero hs, mul_one, next_coeff, hi]
  rw [add_comm]

private theorem integral_level (s : B) (hs : s ∈ B.ideal) (n : ℕ)
    (x : E.object) (hx : x ∈ (F).level n) :
    integral E i q s x ∈ (pdSystem (δ)).level n := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul B]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, ?_, rfl⟩
  obtain ⟨m, hm⟩ := (integral_eq E i q s y).exists
  rw [hm]
  apply Ideal.sum_mem
  intro k _
  exact (δ).pdFiltration_antitone (show n ≤ n-k+(k+1) by omega)
    ((δ).pdFiltration_mul_le _ _ (Ideal.mul_mem_mul (q.isDPMorphism.map_pdFiltration_le _
      (Ideal.mem_map_of_mem _ (coeff_weight E i k n y hy)))
      ((δ).dpow_mem_pdFiltration hs)))


/-- The finite Taylor integral between two evaluations differing only at i.
It preserves factorial levels and differentiating it gives the moving endpoint term. -/
public theorem integral_data (r : DPMorphism E.object.dividedPowers B.dividedPowers)
    (ha : r.comp E.structureMap = q.comp E.structureMap)
    (hv : ∀ j, j ≠ i → r (envelopeCoord E j) = q (envelopeCoord E j))
    (hm : ∀ j, r (envelopeCoord E j) - q (envelopeCoord E j) ∈ B.ideal) :
    ∃ I : E.object →+ B,
      (∀ n x, x ∈ (F).level n → I x ∈ (pdSystem (δ)).level n) ∧
      (∀ a x, I (E.structureMap a * x) = q (E.structureMap a) * I x) ∧
      (∀ x, r x = q x + I (envelopeDelta E i x)) ∧
      ∀ (D : DividedPowerDerivation A B (q.comp E.structureMap).toRingHom B) x,
        D (I x) = (∑ j, I (envelopeDelta E j x) * D (q (envelopeCoord E j))) +
          r x * D (r (envelopeCoord E i) - q (envelopeCoord E i)) := by
  let s j := r (envelopeCoord E j) - q (envelopeCoord E j)
  have he (x) : r x = q x + integral E i q (s i) (envelopeDelta E i x) :=
    (envelopeTaylor_formula E B r q ha hm x).trans
      (taylor_single E i q s (hm i) (fun j hj => sub_eq_zero.mpr (hv j hj)) x)
  refine ⟨_, integral_level E i q (s i) (hm i), integral_scalar E i q (s i), he, fun D x => ?_⟩
  rw [derivative_integral E i q (s i) (hm i) D, ← he]
end

private theorem delta_integral (s : E.object) (hs : s ∈ E.object.ideal) (j : ι) (x : E.object) :
    envelopeDelta E j (integral E i (.id _) s x) =
      integral E i (.id _) s (envelopeDelta E j x) +
      (x + integral E i (.id _) s (envelopeDelta E i x)) * envelopeDelta E j s := by
  obtain ⟨D,hD,-⟩ := delta_spec E j
  have h := derivative_integral E i (.id _) s hs D x
  have hj (k) : D ((DPMorphism.id (γ)) (envelopeCoord E k)) =
      if j = k then 1 else 0 := (hD _).trans (envelopeDelta_coord E j k)
  simpa only [hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hD, show (DPMorphism.id (γ)) x = x from rfl]
    using h

private theorem lift_integral (s : E.object) (hs : s ∈ E.object.ideal) (x : (F).limit) :
    ∃ y : (F).limit, ∀ (n : ℕ) (a : E.object), x.val n = Ideal.Quotient.mk _ a →
      y.val n = Ideal.Quotient.mk _ (integral E i (.id _) s a) := by
  choose a ha using fun n => Ideal.Quotient.mk_surjective (x.val n)
  have hc (n : ℕ) (z : E.object) (h : x.val n = Ideal.Quotient.mk _ z) :
      Ideal.Quotient.mk ((F).level n) (integral E i (.id _) s (a n)) =
        Ideal.Quotient.mk _ (integral E i (.id _) s z) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact integral_level E i (.id _) s hs n _ (Ideal.Quotient.eq.mp ((ha n).trans h))
  refine ⟨⟨fun n => Ideal.Quotient.mk _ (integral E i (.id _) s (a n)), ?_⟩, hc⟩
  unfold System.limit
  rw [TauCeti.mem_ringTowerLimit]
  intro n
  exact (hc n (a (n+1)) (by rw [← (F).compat x (Nat.le_succ n), ← ha (n+1),
    Ideal.Quotient.factor_mk])).symm

private def liftInt (s : E.object) (hs : s ∈ E.object.ideal) : (F).limit →+ (F).limit where
  toFun x := (lift_integral E i s hs x).choose
  map_zero' := by
    apply Subtype.ext
    funext n
    refine ((lift_integral E i s hs 0).choose_spec n 0 (map_zero _).symm).trans ?_
    rw [map_zero, map_zero]
    rfl
  map_add' x y := by
    apply Subtype.ext
    funext n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (y.val n)
    refine ((lift_integral E i s hs (x+y)).choose_spec n (a+b) (by rw [map_add, ha, hb]; rfl)).trans ?_
    rw [map_add, map_add, ← (lift_integral E i s hs x).choose_spec n a ha.symm,
      ← (lift_integral E i s hs y).choose_spec n b hb.symm]
    rfl

private theorem liftInt_val (s : E.object) (hs : s ∈ E.object.ideal) (x : (F).limit)
    (n : ℕ) (a : E.object) (ha : x.val n = Ideal.Quotient.mk _ a) :
    (liftInt E i s hs x).val n = Ideal.Quotient.mk _ (integral E i (.id _) s a) :=
  (lift_integral E i s hs x).choose_spec n a ha

private theorem deriv_liftInt (s : E.object) (hs : s ∈ E.object.ideal) (j : ι) (x : (F).limit) :
    deriv E j (liftInt E i s hs x) = liftInt E i s hs (deriv E j x) +
      (x + liftInt E i s hs (deriv E i x)) * (F).of (envelopeDelta E j s) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have h : x.val n = Ideal.Quotient.mk _ a := by
    rw [← (F).compat x (Nat.le_succ n), ← ha, Ideal.Quotient.factor_mk]
  rw [deriv_val E j _ n _ (liftInt_val E i s hs x _ _ ha.symm), delta_integral E i s hs j a,
    map_add, map_mul, map_add, ← h, ← liftInt_val E i s hs _ n _ (deriv_val E i _ n a ha.symm),
    ← liftInt_val E i s hs _ n _ (deriv_val E j _ n a ha.symm)]
  rfl

/-- A primitive in coordinate i, with lower endpoint obtained by adding s
to that coordinate. In particular it commutes with derivatives fixing s. -/
public theorem primitive (s : E.object) (hs : s ∈ E.object.ideal) (hi : envelopeDelta E i s = -1) :
    ∃ H : (F).limit →+ (F).limit,
      (∀ (r : A) x, H ((F).of (E.structureMap r) * x) = (F).of (E.structureMap r) * H x) ∧
      (∀ x, deriv E i (H x) = x) ∧
      ∀ j, envelopeDelta E j s = 0 → ∀ x, deriv E j (H x) = H (deriv E j x) := by
  refine ⟨-liftInt E i s hs, ?_, ?_, ?_⟩
  · intro r x
    simp only [AddMonoidHom.neg_apply, mul_neg]
    apply congrArg Neg.neg
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    have h : ((F).of (E.structureMap r) * x).val n = Ideal.Quotient.mk _ (E.structureMap r * a) :=
      by rw [map_mul, ha]; rfl
    rw [liftInt_val E i s hs _ n _ h, integral_scalar, map_mul, ← liftInt_val E i s hs x n a ha.symm]
    rfl
  · intro x
    simp only [AddMonoidHom.neg_apply, map_neg, deriv_liftInt, hi, map_one, mul_neg, mul_one]
    abel
  · intro j hj x
    simp only [AddMonoidHom.neg_apply, map_neg, deriv_liftInt, hj, map_zero, mul_zero, add_zero]

private theorem fixed_one (q : DPMorphism (γ) (γ)) (ha : q.comp E.structureMap = E.structureMap)
    (hv : ∀ j, j ≠ i → q (envelopeCoord E j) = envelopeCoord E j)
    (hs : q (envelopeCoord E i) - envelopeCoord E i ∈ E.object.ideal)
    (x : (F).limit) (hx : deriv E i x = 0) : pdMap q.isDPMorphism x = x := by
  let s (j : ι) := q (envelopeCoord E j) - envelopeCoord E j
  have hj (j : ι) (h : j ≠ i) : s j = 0 := sub_eq_zero.mpr (hv j h)
  have hm (j : ι) : s j ∈ E.object.ideal := by
    by_cases h : j = i
    · subst j; exact hs
    rw [hj j h]
    exact Ideal.zero_mem _
  apply Subtype.ext
  funext n
  obtain ⟨a,hu⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have h : x.val n = Ideal.Quotient.mk _ a := by
    rw [← (F).compat x (Nat.le_succ n), ← hu, Ideal.Quotient.factor_mk]
  have he : q a = a + integral E i (.id _) (s i) (envelopeDelta E i a) :=
    (envelopeTaylor_formula E E.object q (.id _) ha hm a).trans (taylor_single E i (.id _) s hs hj a)
  change Ideal.quotientMap ((F).level n) q.toRingHom (pd_le q.isDPMorphism n) (x.val n) = _
  rw [h, Ideal.quotientMap_mk]
  change Ideal.Quotient.mk _ (q a) = _
  rw [he, map_add, ← liftInt_val E i (s i) hs _ n _ (deriv_val E i x n a hu.symm), hx, map_zero]
  exact add_zero _

/-- A completed element annihilated by the partial derivatives in a set of
coordinates is invariant under simultaneous substitution in those coordinates.
Each replacement lies outside the moving set and differs by an element of the PD ideal. -/
public theorem fixed (S : Finset ι) (q : DPMorphism (γ) (γ))
    (ha : q.comp E.structureMap = E.structureMap)
    (hv : ∀ j, j ∉ S → q (envelopeCoord E j) = envelopeCoord E j)
    (ht : ∀ j ∈ S, ∃ k ∉ S, q (envelopeCoord E j) = envelopeCoord E k)
    (hs : ∀ j, q (envelopeCoord E j) - envelopeCoord E j ∈ E.object.ideal)
    (x : (F).limit) (hx : ∀ j ∈ S, deriv E j x = 0) : pdMap q.isDPMorphism x = x := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    have he : q = .id _ := envelope_dpMorphism_ext E q _ ha fun j => hv j (Finset.notMem_empty j)
    subst q
    apply Subtype.ext
    funext n
    change Ideal.quotientMap ((F).level n) _ _ (x.val n) = _
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    rw [← ha, Ideal.quotientMap_mk]
    rfl
  | @insert j S hj ih =>
    let v (k : ι) := if k = j then envelopeCoord E k else q (envelopeCoord E k)
    have hm (k : ι) : v k - envelopeCoord E k ∈ E.object.ideal := by
      unfold v
      split
      · rw [sub_self]; exact Ideal.zero_mem _
      · exact hs _
    obtain ⟨p,hp,hv'⟩ := exists_envelope_dpMorphism E E.object E.structureMap v
      (envelope_eval₂Hom_map_le_of_sub_mem E _ (.id _) v hm)
    have hpv (k : ι) (hk : k ∉ S) : p (envelopeCoord E k) = envelopeCoord E k := by
      rw [hv']; unfold v; split
      · rfl
      next h => exact hv k (by simp only [Finset.mem_insert, h, hk, or_self, not_false_eq_true])
    have hp' : pdMap p.isDPMorphism x = x := by
      apply ih p hp hpv _ (fun k => (hv' k).symm ▸ hm k)
        (fun k hk => hx k (Finset.mem_insert_of_mem hk))
      intro k hk
      obtain ⟨l,hl,he⟩ := ht k (Finset.mem_insert_of_mem hk)
      have hkj : k ≠ j := fun e => hj (e ▸ hk)
      exact ⟨l, fun h => hl (Finset.mem_insert_of_mem h),
        (hv' k).trans ((ite_eq_right hkj).trans he)⟩
    let w (k : ι) := if k = j then q (envelopeCoord E k) else envelopeCoord E k
    have hw (k : ι) : w k - envelopeCoord E k ∈ E.object.ideal := by
      unfold w
      split
      · exact hs _
      · rw [sub_self]; exact Ideal.zero_mem _
    obtain ⟨r,hr,hw'⟩ := exists_envelope_dpMorphism E E.object E.structureMap w
      (envelope_eval₂Hom_map_le_of_sub_mem E _ (.id _) w hw)
    have hr' : pdMap r.isDPMorphism x = x := fixed_one E j r hr
      (fun k hk => (hw' k).trans (ite_eq_right hk)) (by rw [hw']; exact hw j) x
      (hx j (Finset.mem_insert_self _ _))
    have he : q = p.comp r := by
      apply envelope_dpMorphism_ext E
      · exact ha.trans ((congrArg (p.comp ·) hr).trans hp).symm
      intro k
      change _ = p (r _)
      rw [hw']
      by_cases hk : k = j
      · -- The replacement is constant under p when it is outside the moving set.
        subst k
        simp only [w, ite_true]
        obtain ⟨l,hl,hl'⟩ := ht j (Finset.mem_insert_self _ _)
        rw [hl', hpv l (fun h => hl (Finset.mem_insert_of_mem h))]
      rw [show w k = envelopeCoord E k from ite_eq_right hk, hv']
      exact (ite_eq_right hk).symm
    subst q
    refine Eq.trans ?_ ((congrArg (pdMap p.isDPMorphism) hr').trans hp')
    apply Subtype.ext
    funext n
    change Ideal.quotientMap ((F).level n) _ _ (x.val n) =
      Ideal.quotientMap ((F).level n) _ _ (Ideal.quotientMap ((F).level n) _ _ (x.val n))
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
    rfl
end Masullo.ADIV.PDCoordinate
