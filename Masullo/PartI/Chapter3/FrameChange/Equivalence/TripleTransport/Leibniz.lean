module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TripleTransport.Products

/-! Complete (2026-12-13), §I.3.5.7, p. 112. Recover every ordered
derivative of a tensor from the product law of the Newton basis. This
finite calculation applies after reduction at each adic precision. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PDNewton

open TauCeti QCrys Finset

variable {d : ℕ} {B W : Type} [CommRing B] [AddCommGroup W] [Module B W]
local notation "I" => Fin d → ℕ
local notation "J" => (I) × (I)
local notation "δ(" i ")" => (Pi.single i 1 : I)

namespace Leibniz

private theorem coord_le (i : Fin d) (μ : I) : δ(i) ≤ μ ↔ μ i ≠ 0 := by
  constructor
  · intro h
    exact Nat.one_le_iff_ne_zero.mp (by simpa only [Pi.single_eq_same] using h i)
  · intro h j
    by_cases hj : j = i
    · subst j; rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr h
    · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _

private def down (α : J) (f : (J) → B) (e : J) : B := if α ≤ e then f (e-α) else 0

private def coeff (r : B) (x : Fin d → B) (ν : I) (e : J) : B :=
  ∏ i, productCoeff r (x i) (e.1 i) (e.2 i) (ν i)

private theorem scalar_step (r x : B) (n a b : ℕ) :
    productCoeff r x a b (n+1) =
      (if a ≠ 0 then productCoeff r x (a-1) b n else 0) +
      (if b ≠ 0 then productCoeff r x a (b-1) n else 0) +
      (r-1) * (r^n * x * (if a ≠ 0 ∧ b ≠ 0 then productCoeff r x (a-1) (b-1) n else 0) +
        qInteger r n * (if a ≠ 0 ∧ b ≠ 0 then productCoeff r x (a-1) (b-1) (n-1) else 0)) := by
  cases a with
  | zero => cases b <;> simp [productCoeff]
  | succ a =>
    cases b with
    | zero => cases a <;> simp [productCoeff]
    | succ b => rw [productCoeff]; simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true,
        ite_true, and_self, Nat.add_sub_cancel]

private theorem factor (r : B) (x : Fin d → B) (ν : I) (e : J) (i : Fin d)
    (μ : I) (z : J) (h : ∀ j, j ≠ i → μ j = ν j ∧ z.1 j = e.1 j ∧ z.2 j = e.2 j) :
    coeff r x μ z = productCoeff r (x i) (z.1 i) (z.2 i) (μ i) *
      ∏ j ∈ univ.erase i, productCoeff r (x j) (e.1 j) (e.2 j) (ν j) := by
  rw [coeff, ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨a,b,c⟩ := h j (mem_erase.mp hj).1
  rw [a, b, c]

private theorem step (r : B) (x : Fin d → B) (ν : I) (i : Fin d) (e : J) :
    coeff r x (ν + δ(i)) e =
      down (δ(i),0) (coeff r x ν) e + down (0,δ(i)) (coeff r x ν) e +
      (r-1) * (r^(ν i) * x i * down (δ(i),δ(i)) (coeff r x ν) e +
        qInteger r (ν i) * down (δ(i),δ(i)) (coeff r x (ν-δ(i))) e) := by
  have h := factor r x ν e i
  unfold down
  rw [h, h ν (e-(δ(i),0)), h ν (e-(0,δ(i))), h ν (e-(δ(i),δ(i))), h (ν-δ(i))]
  · simp only [Prod.le_def, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      Pi.single_eq_same, Pi.zero_apply, tsub_zero, coord_le, show ∀ u : I, 0 ≤ u from
        fun _ _ => Nat.zero_le _, true_and, and_true, scalar_step, add_mul, mul_assoc, ite_mul, zero_mul]
  all_goals intro j hj; simp [Pi.single_eq_of_ne hj]

private theorem zero_coeff (r : B) (x : Fin d → B) (e : J) :
    coeff r x 0 e = if e = 0 then 1 else 0 := by
  split
  · subst e; simp [coeff, productCoeff]
  · rename_i he
    obtain ⟨i, hi⟩ : ∃ i, e.1 i ≠ 0 ∨ e.2 i ≠ 0 := by
      by_contra! h
      exact he (Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2))
    refine prod_eq_zero (mem_univ i) ?_
    cases h : e.1 i <;> cases k : e.2 i <;> simp_all [productCoeff]

private theorem lower_sum (s : Finset (J)) (α : J) (f : (J) → B) (Z Y : (J) → W) (y : W)
    (hs : ∀ e ∉ s, Z e = 0) (he : ∀ e, Y e = Z (e+α))
    (hy : ∀ t : Finset (J), (∀ e ∉ t, Y e = 0) → y = ∑ e ∈ t, f e • Y e) :
    ∑ e ∈ s, down α f e • Z e = y := by
  let g := fun e : J => e + α
  have hi : Function.Injective g := fun _ _ => add_right_cancel
  let t := s.preimage g hi.injOn
  rw [hy t (fun e h => by rw [he, hs _ (fun k => h (mem_preimage.mpr k))])]
  symm
  refine sum_of_injOn g hi.injOn (fun _ h => mem_preimage.mp h) ?_ ?_
  · intro e he hn
    have h : ¬ α ≤ e := by
      intro hk
      have hg : g (e-α) = e := Prod.ext
        (funext fun i => Nat.sub_add_cancel (hk.1 i)) (funext fun i => Nat.sub_add_cancel (hk.2 i))
      exact hn ⟨_, mem_preimage.mpr (hg.symm ▸ he), hg⟩
    rw [down, ite_eq_right h, zero_smul]
  · intro e _
    have h : α ≤ g e := ⟨fun _ => Nat.le_add_left .., fun _ => Nat.le_add_left ..⟩
    have hg : g e - α = e := Prod.ext (funext fun i => Nat.add_sub_cancel ..)
      (funext fun i => Nat.add_sub_cancel ..)
    rw [he, down, ite_eq_left h, hg]

end Leibniz

open Leibniz

/-- A tensor derivative with the q-Leibniz recurrence is determined by the
products of the two sets of individual iterates. At any given precision it
suffices to sum over a finite support of these products. -/
private theorem tensor_expansion {V V' : Type} (r : B) (x : Fin d → B)
    (D : Fin d → V → V) (E : Fin d → V' → V')
    (Z : V → V' → (J) → W) (H : V → V' → (I) → W)
    (hD : ∀ i v w e, Z (D i v) w e = Z v w (e + (δ(i),0)))
    (hE : ∀ i v w e, Z v (E i w) e = Z v w (e + (0,δ(i))))
    (h0 : ∀ v w, H v w 0 = Z v w 0)
    (hs : ∀ i v w ν, H v w (ν + δ(i)) =
      H (D i v) w ν + H v (E i w) ν +
      (r-1) • ((r^(ν i) * x i) • H (D i v) (E i w) ν +
        qInteger r (ν i) • H (D i v) (E i w) (ν - δ(i))))
    (v : V) (w : V') (ν : I) (s : Finset (J)) (hz : ∀ e ∉ s, Z v w e = 0) :
    H v w ν = ∑ e ∈ s, (∏ i, productCoeff r (x i) (e.1 i) (e.2 i) (ν i)) • Z v w e := by
  change H v w ν = ∑ e ∈ s, coeff r x ν e • Z v w e
  induction ν using (measure (fun μ : I => ∑ i, μ i)).wf.induction generalizing v w s with
  | h ν ih =>
    by_cases hν : ν = 0
    · subst ν
      simp only [zero_coeff, ite_smul, one_smul, zero_smul, sum_ite_eq', h0]
      split
      · rfl
      · exact hz 0 (by assumption)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
    have hle := (coord_le i ν).mpr hi
    obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + δ(i) :=
      ⟨ν - δ(i), funext fun j => (Nat.sub_add_cancel (hle j)).symm⟩
    have hμ : (∑ j, μ j) < ∑ j, (μ + δ(i)) j := by
      simp [sum_add_distrib]
    have hm : (∑ j, (μ - δ(i)) j) < ∑ j, (μ + δ(i)) j :=
      lt_of_le_of_lt (sum_le_sum fun _ _ => Nat.sub_le ..) hμ
    have hDE (e : J) : Z (D i v) (E i w) e = Z v w (e + (δ(i),δ(i))) := by
      rw [hD, hE, add_assoc, show ((δ(i),0) : J) + (0,δ(i)) = (δ(i),δ(i)) from
        Prod.ext (add_zero _) (zero_add _)]
    rw [hs]
    simp only [Leibniz.step r x μ i, add_smul, mul_smul, sum_add_distrib, ← smul_sum]
    rw [lower_sum s _ _ _ _ _ hz (hD i v w) (ih μ hμ (D i v) w),
      lower_sum s _ _ _ _ _ hz (hE i v w) (ih μ hμ v (E i w)),
      lower_sum s _ _ _ _ _ hz hDE (ih μ hμ (D i v) (E i w)),
      lower_sum s _ _ _ _ _ hz hDE (ih (μ-δ(i)) hm (D i v) (E i w))]

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "dirs" => Finset.toList (Finset.univ : Finset (Fin d))

variable {R : Type} [CommRing R] {F : ZFrame d R}

namespace Leibniz

section Operators

variable (X : QObj F)
local notation "qA" => algebraMap S Ah(R) Polynomial.X
local notation "t(" i ")" => EtaleFrame.t (ZFrame.lift F) i

private def ordered (ν : Fin d → ℕ) (l : List (Fin d)) (v : X.M) :=
  l.foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v

private theorem scalar_D (i : Fin d) (s : S) (v : X.M) :
    X.conn.D i (algebraMap S Ah(R) s • v) = algebraMap S Ah(R) s • X.conn.D i v := by
  have h0 : F.lift.partialOp i (algebraMap S Ah(R) s) = 0 := by
    apply F.lift.ht_regular i
    beta_reduce
    rw [F.lift.partial_difference, AlgHom.commutes, sub_self, mul_zero]
  rw [X.conn.leibniz, h0, zero_smul, zero_add, AlgHom.commutes]

private theorem ordered_scalar (ν : Fin d → ℕ) (l : List (Fin d)) (s : S) (v : X.M) :
    ordered X ν l (algebraMap S Ah(R) s • v) = algebraMap S Ah(R) s • ordered X ν l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hc : Function.Commute (X.conn.D i) (fun w : X.M => algebraMap S Ah(R) s • w) :=
      scalar_D X i s
    change (⇑(X.conn.D i))^[ν i] (ordered X ν l _) = _
    rw [ih]
    exact hc.iterate_left (ν i) _

private theorem D_other {j i : Fin d} (hji : j ≠ i) (v : X.M) :
    X.conn.D j (t(i) • v) = t(i) • X.conn.D j v := by
  have h0 : F.lift.partialOp j t(i) = 0 := by
    apply F.lift.ht_regular j
    beta_reduce
    rw [F.lift.partial_difference, F.lift.shift_t, ite_eq_right (Ne.symm hji), sub_self, mul_zero]
  rw [X.conn.leibniz, h0, zero_smul, zero_add, F.lift.shift_t, ite_eq_right (Ne.symm hji)]

private theorem D_self (i : Fin d) (v : X.M) :
    X.conn.D i (t(i) • v) = v + (qA * t(i)) • X.conn.D i v := by
  have h1 : F.lift.partialOp i t(i) = 1 := by
    apply F.lift.ht_regular i
    beta_reduce
    rw [F.lift.partial_difference, F.lift.shift_t, ite_eq_left rfl, mul_one,
      show algebraMap S Ah(R) h = qA - 1 from
        (congrArg (algebraMap S Ah(R)) (show h = Polynomial.X - 1 from rfl)).trans
          (by rw [map_sub, map_one]), sub_mul, one_mul]
  rw [X.conn.leibniz, h1, one_smul, F.lift.shift_t, ite_eq_left rfl]

private theorem D_pow (i : Fin d) (n : ℕ) (v : X.M) :
    (⇑(X.conn.D i))^[n+1] (t(i) • v) =
      (qA^(n+1) * t(i)) • (⇑(X.conn.D i))^[n+1] v +
      QCrys.qInteger qA (n+1) • (⇑(X.conn.D i))^[n] v := by
  induction n with
  | zero =>
    rw [Nat.zero_add, pow_one, Function.iterate_one, Function.iterate_zero_apply,
      QCrys.qInteger_eq_sum, Finset.sum_range_one, pow_zero, one_smul, D_self, add_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1), ih, map_add, mul_smul, ← map_pow,
      ← QCrys.map_qInteger, scalar_D, scalar_D, D_self, map_pow, QCrys.map_qInteger, smul_add,
      ← mul_smul, ← mul_assoc, ← pow_succ, QCrys.qInteger_succ _ (n+1), add_smul,
      Function.iterate_succ_apply' _ (n+1), Function.iterate_succ_apply' _ n]
    abel

private theorem ordered_D (i : Fin d) (ν : Fin d → ℕ) (l : List (Fin d)) (v : X.M) :
    X.conn.D i (ordered X ν l v) = ordered X ν l (X.conn.D i v) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : Function.Commute (X.conn.D i) (X.conn.D j) := X.conn.comm i j
    exact (h.iterate_right (ν j) _).trans (congrArg (⇑(X.conn.D j))^[ν j] ih)

private theorem ordered_off (i : Fin d) (ν : Fin d → ℕ) (l : List (Fin d))
    (h : i ∉ l) (v : X.M) : ordered X (ν + Pi.single i 1) l v = ordered X ν l v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [ordered, List.foldr_cons, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h.1), add_zero]
    exact congrArg (⇑(X.conn.D j))^[ν j] (ih h.2)

private theorem ordered_on (i : Fin d) (ν : Fin d → ℕ) (l : List (Fin d))
    (hn : l.Nodup) (h : i ∈ l) (v : X.M) :
    ordered X (ν + Pi.single i 1) l v = ordered X ν l (X.conn.D i v) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons j l ih =>
    obtain ⟨hjl, hn⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst j
      change (⇑(X.conn.D i))^[(ν + Pi.single i 1 : Fin d → ℕ) i] (ordered X _ l v) = _
      rw [ordered_off X i ν l hjl, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply,
        ordered_D]
      rfl
    · change (⇑(X.conn.D j))^[(ν + Pi.single i 1 : Fin d → ℕ) j] (ordered X _ l v) = _
      rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, ih hn ((List.mem_cons.mp h).resolve_left
        (Ne.symm hji))]
      rfl

private theorem ordered_mul_zero (i : Fin d) (ν : Fin d → ℕ) (l : List (Fin d))
    (h : i ∈ l → ν i = 0) (v : X.M) :
    ordered X ν l (t(i) • v) = t(i) • ordered X ν l v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change (⇑(X.conn.D j))^[ν j] (ordered X ν l _) =
      t(i) • (⇑(X.conn.D j))^[ν j] (ordered X ν l _)
    rw [ih (fun hj => h (List.mem_cons_of_mem _ hj))]
    by_cases hji : j = i
    · subst j; rw [h (List.mem_cons_self ..)]; rfl
    · have hc : Function.Commute (X.conn.D j) (fun w : X.M => t(i) • w) := D_other X hji
      exact hc.iterate_left _ _

private theorem ordered_mul_succ (i : Fin d) (ν : Fin d → ℕ) (l : List (Fin d))
    (hn : l.Nodup) (h : i ∈ l) (v : X.M) :
    ordered X (ν + Pi.single i 1) l (t(i) • v) =
      (qA^(ν i+1)*t(i)) • ordered X (ν + Pi.single i 1) l v +
      QCrys.qInteger qA (ν i+1) • ordered X ν l v := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons j l ih =>
    obtain ⟨hjl, hn⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst j
      let μ : Fin d → ℕ := ν + Pi.single i 1
      change (⇑(X.conn.D i))^[μ i] (ordered X μ l _) =
        _ • (⇑(X.conn.D i))^[μ i] (ordered X μ l _) + _ • (⇑(X.conn.D i))^[ν i] (ordered X ν l _)
      rw [show μ i = ν i+1 by simp [μ], ordered_mul_zero X i μ l (fun e => (hjl e).elim),
        ordered_off X i ν l hjl, D_pow]
    · let μ : Fin d → ℕ := ν + Pi.single i 1
      change (⇑(X.conn.D j))^[μ j] (ordered X μ l _) =
        _ • (⇑(X.conn.D j))^[μ j] (ordered X μ l _) + _ • (⇑(X.conn.D j))^[ν j] (ordered X ν l _)
      rw [ih hn ((List.mem_cons.mp h).resolve_left (Ne.symm hji)),
        show μ j = ν j by simp [μ, hji]]
      generalize ν j = k
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [Function.iterate_succ_apply', hk, map_add, mul_smul, ← map_pow,
          ← QCrys.map_qInteger, scalar_D, scalar_D, D_other X hji, map_pow, QCrys.map_qInteger,
          mul_smul, Function.iterate_succ_apply', Function.iterate_succ_apply' _ k]

private theorem ordered_coord (i : Fin d) (ν : I) (v : X.M) :
    ordered X ν dirs (t(i) • v) = (qA^(ν i) * t(i)) • ordered X ν dirs v +
      qInteger qA (ν i) • ordered X (ν - δ(i)) dirs v := by
  by_cases h : ν i = 0
  · rw [ordered_mul_zero X i ν dirs (fun _ => h), h, qInteger_zero, zero_smul,
      add_zero, pow_zero, one_mul]
  have hle := (coord_le i ν).mpr h
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + δ(i) :=
    ⟨ν - δ(i), funext fun j => (Nat.sub_add_cancel (hle j)).symm⟩
  rw [ordered_mul_succ X i μ dirs (nodup_toList _) (mem_toList.mpr (mem_univ _)),
    Pi.add_apply, Pi.single_eq_same, show μ + δ(i) - δ(i) = μ from funext fun j => Nat.add_sub_cancel ..]

private theorem ordered_zero (l : List (Fin d)) (v : X.M) : ordered X 0 l v = v := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

private theorem ordered_add (ν : I) (l : List (Fin d)) (v w : X.M) :
    ordered X ν l (v+w) = ordered X ν l v + ordered X ν l w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (⇑(X.conn.D i))^[ν i] (ordered X ν l _) =
      (⇑(X.conn.D i))^[ν i] (ordered X ν l v) + (⇑(X.conn.D i))^[ν i] (ordered X ν l w)
    rw [ih]
    generalize ν i = k
    induction k with
    | zero => rfl
    | succ k hk => simp only [Function.iterate_succ_apply', hk, map_add]

private theorem ordered_succ (i : Fin d) (ν : I) (v : X.M) :
    ordered X (ν + δ(i)) dirs v = ordered X ν dirs (X.conn.D i v) :=
  ordered_on X i ν dirs (nodup_toList _) (mem_toList.mpr (mem_univ _)) v

private theorem tensor_step (Y : QObj F) (i : Fin d) (ν : I) (v : X.M) (w : Y.M) :
    let L := fun μ (z : X.M ⊗[Ah(R)] Y.M) => ordered (X.tensor Y) μ dirs z
    let z := X.conn.D i v ⊗ₜ[Ah(R)] Y.conn.D i w
    L (ν + δ(i)) (v ⊗ₜ w) =
      L ν (X.conn.D i v ⊗ₜ w) + L ν (v ⊗ₜ Y.conn.D i w) +
      algebraMap S Ah(R) h • ((qA^(ν i) * t(i)) • L ν z +
        qInteger qA (ν i) • L (ν - δ(i)) z) := by
  have hd : (X.tensor Y).conn.D i (v ⊗ₜ[Ah(R)] w) =
      X.conn.D i v ⊗ₜ[Ah(R)] w + v ⊗ₜ[Ah(R)] Y.conn.D i w +
        (algebraMap S Ah(R) h * t(i)) • (X.conn.D i v ⊗ₜ[Ah(R)] Y.conn.D i w) :=
    tensorD_tmul X.conn Y.conn i v w
  dsimp only
  erw [ordered_succ, hd, ordered_add, ordered_add, mul_smul, ordered_scalar, ordered_coord]

end Operators

end Leibniz

/-- The ordered q-Leibniz formula after a semilinear evaluation. The
support hypothesis only concerns the products of the individual derivatives,
so the same finite set works for all total orders. -/
theorem ordered_tensor_expansion (a : Ah(R) →+* B) (X Y : QObj F)
    (f : (X.tensor Y).M →+ W) (hf : ∀ r : Ah(R), ∀ z, f (r • z) = a r • f z)
    (v : X.M) (w : Y.M) (ν : I) (s : Finset (J)) :
    let D := fun (M : QObj F) (μ : I) (z : M.M) =>
      (dirs).foldr (fun i y => (⇑(M.conn.D i))^[μ i] y) z
    let Z := fun e : J => f (D X e.1 v ⊗ₜ[Ah(R)] D Y e.2 w)
    (∀ e ∉ s, Z e = 0) →
      f (D (X.tensor Y) ν (v ⊗ₜ[Ah(R)] w)) =
        ∑ e ∈ s, (∏ i, productCoeff (a (algebraMap S Ah(R) Polynomial.X))
          (a (F.lift.t i)) (e.1 i) (e.2 i) (ν i)) • Z e := by
  intro _ _ hz
  let Z := fun (v : X.M) (w : Y.M) (e : J) =>
    f (ordered X e.1 dirs v ⊗ₜ[Ah(R)] ordered Y e.2 dirs w)
  let H := fun (v : X.M) (w : Y.M) (ν : I) =>
    f (ordered (X.tensor Y) ν dirs (v ⊗ₜ[Ah(R)] w))
  refine tensor_expansion (a (algebraMap S Ah(R) Polynomial.X)) (fun i => a (F.lift.t i))
    (fun i => X.conn.D i) (fun i => Y.conn.D i) Z H ?_ ?_ ?_ ?_ v w ν s hz
  · intro i v w e
    simp only [Z, Prod.fst_add, Prod.snd_add, add_zero, ordered_succ]
  · intro i v w e
    simp only [Z, Prod.fst_add, Prod.snd_add, add_zero, ordered_succ]
  · intro v w
    simp only [Z, H, Prod.fst_zero, Prod.snd_zero, ordered_zero]
    exact congrArg f (ordered_zero (X.tensor Y) dirs _)
  · intro i v w ν
    have hh : a (algebraMap S Ah(R) h) = a (algebraMap S Ah(R) Polynomial.X) - 1 := by
      change a (algebraMap S Ah(R) (Polynomial.X - 1)) = _
      rw [map_sub, map_one, map_sub, map_one]
    unfold H
    refine (congrArg f (tensor_step X Y i ν v w)).trans ?_
    simp only [map_add, hf, map_mul, map_pow, map_qInteger, hh]

end Masullo.ADII.Scholze.PDNewton
