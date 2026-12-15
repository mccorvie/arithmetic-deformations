module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Taylor

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Coordinate multiplication and dilation
on the convergent Taylor sum. The estimates are those of Sec9h_Taylor.
Reindexing takes place on finite subsets at a fixed adic precision. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b : Ah(R) →+* T.B}

section Reindex

variable {B V : Type} [CommRing B] [AddCommGroup V] [Module B V]
variable {P : Submodule B V} {f g : (Fin d → ℕ) → V} {y z : V}

private def Approx (P : Submodule B V) (f : (Fin d → ℕ) → V) (y : V) :=
  ∃ s : Finset (Fin d → ℕ), ∀ t : Finset (Fin d → ℕ), s ⊆ t →
    (∑ ν ∈ t, f ν) ≡ y [SMOD P]

private theorem Approx.sub (hf : Approx P f y) (hg : Approx P g z) :
    Approx P (fun ν => f ν - g ν) (y-z) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun u hu => ?_⟩
  rw [Finset.sum_sub_distrib]
  exact (hs u (Finset.subset_union_left.trans hu)).sub (ht u (Finset.subset_union_right.trans hu))

private theorem Approx.add (hf : Approx P f y) (hg : Approx P g z) :
    Approx P (fun ν => f ν + g ν) (y+z) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun u hu => ?_⟩
  rw [Finset.sum_add_distrib]
  exact (hs u (Finset.subset_union_left.trans hu)).add (ht u (Finset.subset_union_right.trans hu))

private theorem Approx.smul (hf : Approx P f y) (c : B) :
    Approx P (fun ν => c • f ν) (c • y) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun u hu => ?_⟩
  rw [← Finset.smul_sum]
  exact (hs u hu).smul c

private theorem Approx.reindex (hf : Approx P f y) (i : Fin d)
    (h0 : ∀ ν, ν i = 0 → g ν = 0) (he : ∀ ν, f ν = g (ν + Pi.single i 1)) :
    Approx P g y := by
  let e := fun ν : Fin d → ℕ => ν + Pi.single i 1
  have hi : Function.Injective e := fun _ _ => add_right_cancel
  obtain ⟨s, hs⟩ := hf
  refine ⟨s.image e, fun t ht => ?_⟩
  let u := t.preimage e hi.injOn
  have hu : s ⊆ u := fun _ h => Finset.mem_preimage.mpr (ht (Finset.mem_image_of_mem e h))
  have hsum : ∑ ν ∈ u, f ν = ∑ ν ∈ t, g ν := by
    refine Finset.sum_of_injOn e hi.injOn (fun _ h => Finset.mem_preimage.mp h) ?_
      (fun ν _ => he ν)
    intro ν hν h
    apply h0 ν
    by_contra hn
    have hle : (Pi.single i 1 : Fin d → ℕ) ≤ ν := by
      intro j
      by_cases hji : j = i
      · subst j; rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr hn
      · rw [Pi.single_eq_of_ne hji]; exact Nat.zero_le _
    have hv : e (ν - Pi.single i 1) = ν :=
      funext fun j => Nat.sub_add_cancel (hle j)
    exact h ⟨_, Finset.mem_preimage.mpr (by rw [hv]; exact hν), hv⟩
  rw [← hsum]
  exact hs u hu

end Reindex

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

end Operators

section Sums

local notation "lev(" V "," n ")" =>
  Ideal.span {((p : ℕ) : T.B), T.q - 1} ^ n • (⊤ : Submodule T.B V)
local notation "allDirs" => Finset.toList (Finset.univ : Finset (Fin d))
local notation "qA" => algebraMap S Ah(R) Polynomial.X

private def unitAdd (a : Ah(R) →+* T.B) (X : QObj F) : X.M →+ ((ModuleCat.extendScalars a).obj X.M) :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M).hom.toAddMonoidHom

private theorem unit_smul (a : Ah(R) →+* T.B) (X : QObj F) (s : Ah(R)) (v : X.M) :
    unitAdd a X (s • v) = a s • unitAdd a X v :=
  ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} a).unit.app X.M).hom.map_smul s v

private def term (a : Ah(R) →+* T.B) (X : QObj F) (Γ : (Fin d → ℕ) → T.B)
    (v : X.M) (ν : Fin d → ℕ) : ((ModuleCat.extendScalars a).obj X.M) :=
  Γ ν • unitAdd a X (ordered X ν allDirs v)

private theorem approx_sum (X : QObj F) (ha : a qA = T.q)
    (Γ : (Fin d → ℕ) → T.B) (v : X.M) (n : ℕ) :
    Approx (lev(((ModuleCat.extendScalars a).obj X.M),n)) (term a X Γ v) (testTaylorSum X T a ha Γ v) :=
  testTaylorSum_spec X ha Γ v n

private theorem sum_unique (X : QObj F) (ha : a qA = T.q)
    (Γ : (Fin d → ℕ) → T.B) (v : X.M) (y : ((ModuleCat.extendScalars a).obj X.M))
    (hy : ∀ n : ℕ, Approx (lev(((ModuleCat.extendScalars a).obj X.M),n)) (term a X Γ v) y) :
    testTaylorSum X T a ha Γ v = y :=
  (existsUnique_test_taylor_sum X v T a ha Γ).unique (testTaylorSum_spec X ha Γ v) hy

/-- The Taylor sum is linear over the base polynomial ring. -/
theorem pdTaylorSum_base (c : Endpoints T F F a b) (X : QObj F) (s : S) (v : X.M) :
    testTaylorSum X T a c.first (pdTaylorCoeff T a b c) (algebraMap S Ah(R) s • v) =
      b (algebraMap S Ah(R) s) • testTaylorSum X T a c.first (pdTaylorCoeff T a b c) v := by
  have e : a.comp (algebraMap S Ah(R)) = b.comp (algebraMap S Ah(R)) := by
    apply Polynomial.ringHom_ext
    · intro i; simp
    · exact c.first.trans c.second.symm
  apply sum_unique
  intro n
  convert (approx_sum X c.first (pdTaylorCoeff T a b c) v n).smul (b (algebraMap S Ah(R) s))
    using 1
  funext ν
  rw [term, term, ordered_scalar, unit_smul,
    show a (algebraMap S Ah(R) s) = b (algebraMap S Ah(R) s) from RingHom.congr_fun e s,
    smul_comm]

private theorem term_shift (c : Endpoints T F F a b) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom))
    (X : QObj F) (v : X.M) (ν : Fin d → ℕ) :
    ((T.q-1)*b (F.lift.t i)) • term a X (pdTaylorCoeff T a b c) (X.conn.D i v) ν =
      term a X (pdTaylorCoeff T a _ c') v (ν + Pi.single i 1) -
        term a X (pdTaylorCoeff T a b c) v (ν + Pi.single i 1) := by
  simp only [term, ordered_on X i ν allDirs (Finset.nodup_toList _)
    (Finset.mem_toList.mpr (Finset.mem_univ i)), pdTaylorCoeff_dilation_succ c i c',
    add_smul, add_sub_cancel_left, mul_smul]

private theorem sum_shift (c : Endpoints T F F a b) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom))
    (X : QObj F) (v : X.M) :
    testTaylorSum X T a c.first (pdTaylorCoeff T a _ c') v =
      testTaylorSum X T a c.first (pdTaylorCoeff T a b c) v +
      ((T.q-1)*b (F.lift.t i)) • testTaylorSum X T a c.first (pdTaylorCoeff T a b c)
        (X.conn.D i v) := by
  apply sum_unique
  intro n
  let g := term a X (pdTaylorCoeff T a b c) v
  let g' := term a X (pdTaylorCoeff T a _ c') v
  have H := ((approx_sum X c.first (pdTaylorCoeff T a b c) (X.conn.D i v) n).smul
    ((T.q-1)*b (F.lift.t i))).reindex (g := fun ν => g' ν - g ν) i
    (fun ν hν => by simp only [g', g, term, pdTaylorCoeff_dilation_zero c i c' ν hν, sub_self])
    (term_shift c i c' X v)
  convert (approx_sum X c.first (pdTaylorCoeff T a b c) v n).add H using 1
  funext ν
  exact (add_sub_cancel _ _).symm

private def mainCoeff (c : Endpoints T F F a b) (i : Fin d) (ν : Fin d → ℕ) :=
  pdTaylorCoeff T a b c ν * (T.q^(ν i) * a (F.lift.t i))

private theorem main_zero (c : Endpoints T F F a b) (X : QObj F) (i : Fin d)
    (v : X.M) (ν : Fin d → ℕ) (h : ν i = 0) :
    term a X (pdTaylorCoeff T a b c) (F.lift.t i • v) ν -
      term a X (mainCoeff c i) v ν = 0 := by
  rw [term, term, ordered_mul_zero X i ν allDirs (fun _ => h), unit_smul,
    mainCoeff, h, pow_zero, one_mul, mul_smul, sub_self]

private theorem main_succ (c : Endpoints T F F a b) (X : QObj F) (i : Fin d)
    (v : X.M) (ν : Fin d → ℕ) :
    b (F.lift.t i) • term a X (pdTaylorCoeff T a b c) v ν - term a X (mainCoeff c i) v ν =
      term a X (pdTaylorCoeff T a b c) (F.lift.t i • v) (ν + Pi.single i 1) -
        term a X (mainCoeff c i) v (ν + Pi.single i 1) := by
  simp only [term, mainCoeff, ordered_mul_succ X i ν allDirs (Finset.nodup_toList _)
    (Finset.mem_toList.mpr (Finset.mem_univ i)), map_add, unit_smul, map_mul, map_pow,
    c.first, QCrys.map_qInteger, Pi.add_apply, Pi.single_eq_same, smul_add, smul_smul]
  rw [add_sub_cancel_left, mul_comm _ (QCrys.qInteger T.q _), pdTaylorCoeff_succ,
    ← sub_smul, sub_mul, mul_comm (pdTaylorCoeff _ _ _ c ν)]

/-- Multiplication by a lifted coordinate on the input acts through the
second endpoint on the convergent series. -/
theorem pdTaylorSum_coord (c : Endpoints T F F a b) (X : QObj F) (i : Fin d) (v : X.M) :
    testTaylorSum X T a c.first (pdTaylorCoeff T a b c) (F.lift.t i • v) =
      b (F.lift.t i) • testTaylorSum X T a c.first (pdTaylorCoeff T a b c) v := by
  apply sum_unique
  intro n
  let g := term a X (pdTaylorCoeff T a b c) (F.lift.t i • v)
  let m := term a X (mainCoeff c i) v
  have hm := approx_sum X c.first (mainCoeff c i) v n
  have h := (((approx_sum X c.first (pdTaylorCoeff T a b c) v n).smul
    (b (F.lift.t i))).sub hm).reindex (g := fun ν => g ν - m ν) i
      (main_zero c X i v) (main_succ c X i v)
  simpa only [g, m, sub_add_cancel] using h.add hm

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The Taylor sum on generators
intertwines the second endpoint dilation with the connection dilation. -/
theorem pdTaylorSum_dilation (c : Endpoints T F F a b) (X : QObj F) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom)) (v : X.M) :
    testTaylorSum X T a c'.first (pdTaylorCoeff T a _ c') v =
      testTaylorSum X T a c.first (pdTaylorCoeff T a b c) (X.conn.dilation i v) := by
  have hh : b (algebraMap S Ah(R) h) = T.q - 1 := by
    change b (algebraMap S Ah(R) (Polynomial.X - 1)) = _
    rw [map_sub, map_one, map_sub, map_one, c.second]
  have he : X.conn.dilation i v =
      v + (algebraMap S Ah(R) h * F.lift.t i) • X.conn.D i v := rfl
  rw [he, map_add, mul_smul, pdTaylorSum_base, pdTaylorSum_coord, hh, ← mul_smul]
  exact sum_shift c i c' X v

end Sums

end Masullo.ADII.Scholze
