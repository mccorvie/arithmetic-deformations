module

public import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.CharP.Lemmas

/-! Complete, Part I, Chapter 3.

ADII v1, Lemma 9.4.3, p. 29. Operator estimates for the proof of
quasi-nilpotence at a prime (Complete, Lemma I.3.5.6.2, pp. 110–111). -/

noncomputable section
namespace Masullo.ADII.Scholze.QN

section Leibniz

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Paper: Complete proof of Lemma I.3.5.6.2, p. 110. Modulo `(p,z)`, the `p`-fold iterate
obeys the Leibniz rule for the `p`-fold scalar derivative. On the scalar
action viewed as a function of two arguments, differentiating the first
argument commutes with differentiating the second. -/
public theorem prime_leibniz (p : ℕ) (hp : p.Prime) (z : A) (δ : A → A) (D : M →+ M)
    (hz : ∀ v, D (z • v) = z • D v)
    (hD : ∀ f v, ∃ w, D (f • v) = δ f • v + f • D v + z • w) (f : A) (v : M) :
    (⇑D)^[p] (f • v) - (δ^[p] f • v + f • (⇑D)^[p] v) ∈
      Ideal.span {(p : A), z} • (⊤ : Submodule A M) := by
  let μ : A → M → M := fun a x => a • x
  let L : AddMonoid.End (A → M → M) :=
    AddMonoidHom.mk' (fun u a x => u (δ a) x) (fun _ _ => rfl)
  let T : AddMonoid.End (A → M → M) :=
    AddMonoidHom.mk' (fun u a x => u a (D x)) (fun _ _ => rfl)
  have hc : Commute L T := DFunLike.ext _ _ fun _ => rfl
  have hL (n : ℕ) (a : A) : (L ^ n) μ a v = δ^[n] a • v := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ_apply]; exact ih _
  have hT (n : ℕ) (x : M) : (T ^ n) μ f x = f • (⇑D)^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ_apply]; exact ih _
  have hs : Function.Commute D (fun x => z • x) := hz
  have he (n : ℕ) (a : A) (x : M) :
      ∃ y, (⇑D)^[n] (a • x) = ((L + T) ^ n) μ a x + z • y := by
    induction n generalizing a x with
    | zero => exact ⟨0, by rw [smul_zero, add_zero, pow_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := hD a x
      obtain ⟨u, hu⟩ := ih (δ a) x
      obtain ⟨t, ht⟩ := ih a (D x)
      refine ⟨u + t + (⇑D)^[n] w, ?_⟩
      rw [Function.iterate_succ_apply, hw, iterate_map_add, iterate_map_add, hu, ht,
        hs.iterate_left n w, add_add_add_comm, add_assoc, ← smul_add, ← smul_add, pow_succ']
      rfl
  obtain ⟨w, hw⟩ := he p f v
  obtain ⟨r, hr⟩ := hc.exists_add_pow_prime_eq hp
  rw [hr] at hw
  have heq : (⇑D)^[p] (f • v) =
      (L ^ p) μ f v + (T ^ p) μ f v + p • (L (T (r μ)) f v) + z • w := hw
  rw [heq, hL, hT, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul A]
  exact Submodule.add_mem _
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert _ _)) Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) Submodule.mem_top)

end Leibniz

section Bounds

variable {B A M : Type*} [CommRing B] [CommRing A] [AddCommGroup M]
  [Module B M] [Module A M]

/-- Every multiple of a linear iterate is linear modulo a stable submodule. -/
private theorem multiple_linear (D : M →ₗ[B] M) (N : Submodule A M) (p : ℕ)
    (hst : ∀ v ∈ N, (⇑D)^[p] v ∈ N)
    (hlin : ∀ f : A, ∀ v, (⇑D)^[p] (f • v) - f • (⇑D)^[p] v ∈ N)
    (n : ℕ) (f : A) (v : M) :
    (⇑D)^[p * n] (f • v) - f • (⇑D)^[p * n] v ∈ N := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Function.iterate_zero_apply, Function.iterate_zero_apply, sub_self]
    exact N.zero_mem
  | succ n ih =>
    have ht := hst _ ih
    rw [iterate_map_sub] at ht
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply]
    have h := N.add_mem ht (hlin f ((⇑D)^[p * n] v))
    rwa [sub_add_sub_cancel] at h

/-- Take a common threshold on a finite spanning set, then round up to a
positive multiple of `p`. This works also for the empty generating set. -/
private theorem uniform_multiple (D : M →ₗ[B] M) (N : Submodule A M)
    (hfin : Module.Finite A M) (p : ℕ) (hp : 0 < p)
    (hst : ∀ v ∈ N, (⇑D)^[p] v ∈ N)
    (hlin : ∀ f : A, ∀ v, (⇑D)^[p] (f • v) - f • (⇑D)^[p] v ∈ N)
    (hq : ∀ v, ∃ K, ∀ k ≥ K, (⇑D)^[k] v ∈ N) :
    ∃ e : ℕ, 0 < e ∧ p ∣ e ∧ ∀ v, (⇑D)^[e] v ∈ N := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose K hK using hq
  let n := s.sup K + 1
  refine ⟨p * n, Nat.mul_pos hp (Nat.succ_pos _), dvd_mul_right p n, fun v => ?_⟩
  have hv : v ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    exact hK x _ ((Finset.le_sup (f := K) hx).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left n hp)))
  | zero => rw [iterate_map_zero]; exact N.zero_mem
  | add x y _ _ hx hy => rw [iterate_map_add]; exact N.add_mem hx hy
  | smul f x _ hx =>
    have h := N.add_mem (multiple_linear D N p hst hlin n f x) (N.smul_mem f hx)
    rwa [sub_add_cancel] at h

/-- A linear operator taking the whole module into `I M` raises the
`I`-adic order of every section by at least one. -/
private theorem iterate_bound (D : Module.End B M) (I : Ideal B) (e : ℕ)
    (he : ∀ v, (⇑D)^[e] v ∈ I • (⊤ : Submodule B M)) (a : ℕ) (v : M) :
    (⇑D)^[a * e] v ∈ I ^ a • (⊤ : Submodule B M) := by
  induction a with
  | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  | succ a ih =>
    have h : Submodule.map (D ^ e) ⊤ ≤ I • (⊤ : Submodule B M) := by
      rw [Submodule.map_le_iff_le_comap]
      intro w _
      rw [Submodule.mem_comap, pow_apply_eq_iterate]
      exact he w
    have hx := Submodule.mem_map_of_mem (f := D ^ e) ih
    rw [Submodule.map_smul'', pow_apply_eq_iterate] at hx
    rw [Nat.succ_mul, Nat.add_comm (a * e) e, Function.iterate_add_apply, pow_succ,
      Submodule.mul_smul]
    exact smul_mono_right (I ^ a) h hx

variable [Algebra B A] [IsScalarTower B A M]

/-- Paper: Complete proof of Lemma I.3.5.6.2, p. 110. Suppose `D` is linear over the
base and its `p`-th iterate is linear over the chart modulo an extended
ideal. Eventual vanishing on each section gives a uniform bound for all powers. -/
public theorem uniform_bound (I : Ideal B) (J : Ideal A) (hJ : I.map (algebraMap B A) = J)
    (D : Module.End B M) (hfin : Module.Finite A M) (p : ℕ) (hp : 0 < p)
    (hlin : ∀ f : A, ∀ v, (⇑D)^[p] (f • v) - f • (⇑D)^[p] v ∈ J • (⊤ : Submodule A M))
    (hq : ∀ v, ∃ K, ∀ k ≥ K, (⇑D)^[k] v ∈ J • (⊤ : Submodule A M)) :
    ∃ e : ℕ, 0 < e ∧ p ∣ e ∧ ∀ a v, (⇑D)^[a * e] v ∈ J ^ a • (⊤ : Submodule A M) := by
  subst J
  have hst (v : M) (hv : v ∈ I.map (algebraMap B A) • (⊤ : Submodule A M)) :
      (⇑D)^[p] v ∈ I.map (algebraMap B A) • (⊤ : Submodule A M) := by
    rw [← Submodule.restrictScalars_mem B, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top] at hv ⊢
    rw [← pow_apply_eq_iterate]
    exact Submodule.smul_top_le_comap_smul_top I (D ^ p) hv
  obtain ⟨e, hpos, hdvd, he⟩ := uniform_multiple D _ hfin p hp hst hlin hq
  refine ⟨e, hpos, hdvd, fun a v => ?_⟩
  rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem B, Ideal.smul_restrictScalars,
    Submodule.restrictScalars_top]
  refine iterate_bound D I e (fun x => ?_) a v
  have hx := he x
  rwa [← Submodule.restrictScalars_mem B, Ideal.smul_restrictScalars,
    Submodule.restrictScalars_top] at hx

/-- Paper: Complete proof of Lemma I.3.5.6.2, p. 110. Reduce a section of the completion at
order `a` and apply the bound to a representative. Finite generation of the
ideal identifies the kernel of reduction with the actual ideal power. -/
public theorem completion_bound (I : Ideal B) (hI : I.FG) (J : Ideal A)
    (hJ : I.map (algebraMap B A) = J) (D : Module.End B M) (a n : ℕ)
    (hD : ∀ v, (⇑D)^[n] v ∈ J ^ a • (⊤ : Submodule A M)) (v : AdicCompletion I M) :
    (⇑(AdicCompletion.map I D))^[n] v ∈ I ^ a • (⊤ : Submodule B (AdicCompletion I M)) := by
  let N := I ^ a • (⊤ : Submodule B M)
  have he : Function.Semiconj (AdicCompletion.eval I M a) (AdicCompletion.map I D)
      (D.reduceModIdeal (I ^ a)) := fun _ => rfl
  have hm : Function.Semiconj N.mkQ D (D.reduceModIdeal (I ^ a)) := fun _ => rfl
  obtain ⟨x, hx⟩ := N.mkQ_surjective (AdicCompletion.eval I M a v)
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker,
    he.iterate_right n v, ← hx, ← hm.iterate_right n x,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h := hD x
  rwa [← hJ, ← Ideal.map_pow, ← Submodule.restrictScalars_mem B, Ideal.smul_restrictScalars,
    Submodule.restrictScalars_top] at h

end Bounds

end Masullo.ADII.Scholze.QN
