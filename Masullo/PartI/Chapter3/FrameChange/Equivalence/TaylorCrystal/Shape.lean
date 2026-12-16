module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Variables

/-! Complete I.3.5.7, p. 112. On the residue fibre the defining
relations become triangular with monic leading terms. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {ι B L : Type} {p : ℕ} [Fact p.Prime] [CommRing B] [DeltaRing p B] [CommRing L]
local notation "P" => MvPolynomial (ι × ℕ) B

private theorem correction (p : ℕ) (D : Subring L) {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    addCorrection p x y ∈ D := by
  rw [addCorrection_def]
  exact D.neg_mem (D.sum_mem fun i _ =>
    D.mul_mem (D.mul_mem (D.pow_mem hx _) (D.pow_mem hy _)) (natCast_mem D _))

private def low (B : Type) [CommRing B] (i : ι) : Subring (MvPolynomial (ι × ℕ) B) :=
  Subring.closure (Set.range C ∪ {X (i, 0)})

private theorem low_delta (hp : IsRegular (p : B)) (i : ι) :
    letI := structureMap ι hp
    ∀ x ∈ low B i, delta p x ∈ low B i := by
  let := structureMap ι hp
  let D := low B i
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x h =>
    rcases h with (⟨x, rfl⟩ | h)
    · rw [← (coeff ι hp).map_delta]
      exact Subring.subset_closure (Or.inl (Set.mem_range_self _))
    · rw [Set.mem_singleton_iff] at h
      rw [h, variable_delta ι hp, next, ite_eq_left rfl]
      exact D.zero_mem
  | zero => rw [delta_zero]; exact D.zero_mem
  | one => rw [delta_one]; exact D.zero_mem
  | add x y hx hy dx dy =>
    rw [delta_add]
    exact D.add_mem (D.add_mem dx dy) (correction p D hx hy)
  | neg x hx dx =>
    rw [delta_neg]
    exact D.sub_mem (D.neg_mem dx) (correction p D hx (D.neg_mem hx))
  | mul x y hx hy dx dy =>
    rw [delta_mul]
    exact D.add_mem (D.add_mem (D.mul_mem (D.pow_mem hx _) dy)
      (D.mul_mem (D.pow_mem hy _) dx)) (D.mul_mem (D.mul_mem (natCast_mem D _) dx) dy)

private theorem specialize {A : Type} [CommRing A] [DeltaRing p A] (q : A)
    (hq : delta p q = 0) (g : A →+* L) (hg : g q = 1) (x y : A) (n : ℕ) :
    g ((delta p)^[n] (QCrys.qInteger q p * x - y)) =
      g ((delta p)^[n] ((p : A) * x - y)) := by
  let I := Ideal.span {q - 1}
  have hs : ∀ z ∈ I, delta p z ∈ I := by
    apply forall_delta_mem_span_iff.mpr
    rintro _ ⟨⟩
    have h : delta p (q-1+1) = 0 := by rw [sub_add_cancel, hq]
    rw [delta_add, delta_one, add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact I.neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self _))
  have h₀ : I ≤ RingHom.ker g := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, hg, map_one, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h₀
  induction n with
  | zero =>
    have he : Ideal.Quotient.mk I q = 1 :=
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
    apply Ideal.Quotient.eq.mp
    simp only [Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
      he, QCrys.qInteger_one_left, map_natCast]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact delta_sub_delta_mem hs ih

/-- The initial equation is a p-th power of the difference of coordinates,
with the sign determined by [p]Y − φ(x−c). -/
theorem relation_zero (hp : IsRegular (p : B)) (q : B) (c : ι → B) (i : ι)
    (g : P →+* L) (hg : g (C q) = 1) (hpL : (p : L) = 0) :
    g (relation ι hp q c i 0) = -(g (X (i, 0)) - g (C (c i))) ^ p := by
  let := structureMap ι hp
  rw [relation, Function.iterate_zero_apply, DeltaRing.frobenius_apply]
  simp only [map_sub,
    map_mul, QCrys.map_qInteger, hg, QCrys.qInteger_one_left, hpL, zero_mul, map_add,
    map_pow, map_natCast, add_zero, zero_sub]

/-- At positive levels the equation is monic of degree p in the
current variable. Its coefficients use only earlier levels for this
coordinate. The statement allows arbitrary further base change. -/
theorem relation_succ (hp : IsRegular (p : B)) (q : B) (hq : delta p q = 0)
    (c : ι → B) (i : ι) (n : ℕ) (g : P →+* L) (hg : g (C q) = 1)
    (hpL : (p : L) = 0) (K : Subring L) (hC : ∀ b, g (C b) ∈ K)
    (hX : ∀ j ≤ n, g (X (i, j)) ∈ K) :
    ∃ a ∈ K, ∃ b ∈ K, g (relation ι hp q c i (n+1)) =
      g (X (i,n+1)) ^ p + a * g (X (i,n+1)) + b := by
  let := structureMap ι hp
  let D := low B i
  let u := fun n : ℕ => (X (i,n+1) : P)
  have hu : ∀ j, delta p (u j) = u (j+1) := by
    intro j
    rw [show u j = X (i,j+1) from rfl, variable_delta ι hp, next, ite_eq_right (Nat.succ_ne_zero j)]
  let z : P := X (i, 0) - C (c i)
  have hz : z ∈ D := D.sub_mem (Subring.subset_closure (Or.inr rfl))
    (Subring.subset_closure (Or.inl (Set.mem_range_self _)))
  have hf : DeltaRing.frobenius p P z ∈ D := by
    rw [DeltaRing.frobenius_apply]
    exact D.add_mem (D.pow_mem hz _) (D.mul_mem (natCast_mem D _) (low_delta hp i _ hz))
  have hD : D ≤ K.comap g := by
    apply Subring.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | h)
    · exact hC a
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact hX 0 (Nat.zero_le _)
  have hqt : delta p (C q : P) = 0 := ((coeff ι hp).map_delta _).symm.trans (by rw [hq, map_zero])
  rw [relation, specialize _ hqt g hg]
  exact jet_relation_monic D (low_delta hp i) u hu hf g hpL n K
    (fun _ h => hD h) (fun j hj => hX (j+1) hj)

end Masullo.ADII.Scholze.TaylorCrystal.Relative
