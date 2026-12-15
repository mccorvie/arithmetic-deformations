module

public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Masullo.PartI.Chapter1.Completion.HabiroEnvelope_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §10.1, pp. 32–33 (TeX lines 2435–2481). Habiro's ring, the Taylor
homomorphism, the factorial completion `𝒟_ℋ(P,J)` of (10.1.1) and its maps.

The cosimplicial nerve (10.1.2) and Proposition 10.1.1 are in `Sec10b`, together with
`EnvelopeData`: the nerve is written for an arbitrary assignment of `ℋ`-algebras
and maps to finite toric presentations, because §10.4 repeats it for the two
enlargements `B̂^ord` and `B̂^Ad`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Habiro's ring and the Taylor homomorphism -/

/-- Paper: Complete §I.3.2.1. The scalar `a_r = ∏_{j=1}^r (1 − q^j)`. -/
@[expose] def a (r : ℕ) : S := ∏ j ∈ Finset.range r, (1 - Polynomial.X ^ (j + 1))

/-- Paper: Complete §I.3.2.1. The recursion `a_{r+1} = a_r (1 − q^{r+1})`. -/
theorem a_succ (r : ℕ) : a (r + 1) = a r * (1 - Polynomial.X ^ (r + 1)) :=
  Finset.prod_range_succ _ _

/-- Paper: Complete §I.3.2.1. The identity `a_r = (−h)^r d_r`. -/
theorem a_eq (r : ℕ) : a r = (-h) ^ r * d r := by
  have hc : (-h) ^ r = ∏ _j ∈ Finset.range r, (-h) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [a, d_eq_prod, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [qInt_eq_sum, h, neg_sub, mul_comm, geom_sum_mul_neg]

/-- Paper: Complete §I.3.2.1. The decreasing ideals `(a_r)` of `S`. -/
@[expose] def habiroSystem : Masullo.System S where
  level r := Ideal.span {a r}
  anti := antitone_nat_of_succ_le fun r =>
    Ideal.span_singleton_le_span_singleton.mpr ⟨_, a_succ r⟩

/-- Paper: Complete §I.3.2.1. Habiro's ring `ℋ = lim_r S/(a_r)` [Hab], as the ring of
compatible residues. -/
@[expose] def Habiro : Type := habiroSystem.limit

/-- Paper: Complete §I.3.2.1. The ring structure of `ℋ`. -/
instance instCommRingHabiro : CommRing Habiro := inferInstanceAs (CommRing habiroSystem.limit)

/-- Paper: Complete §I.3.2.1. The canonical map `S → ℋ`. -/
@[expose] def ofS : S →+* Habiro := habiroSystem.of

/-- Paper: Complete §I.3.2.1. `ℋ` is an `S`-algebra through the canonical map. -/
instance instAlgebraHabiro : Algebra S Habiro := ofS.toAlgebra

/-- Paper: Complete §I.3.2.1. The projection `ℋ → S/(a_n)`. -/
def proj (n : ℕ) : Habiro →+* S ⧸ habiroSystem.level n :=
  (Pi.evalRingHom (fun n => S ⧸ habiroSystem.level n) n).comp habiroSystem.limit.subtype

/-- Paper: Complete §I.3.2.1. The `n`-th projection reads the `n`-th coordinate of a
compatible sequence. -/
theorem proj_apply (n : ℕ) (x : Habiro) : proj n x = x.val n := by rfl

/-- Paper: Complete §I.3.2.1. On `S`, the `n`-th projection is the canonical quotient map
`S → S/(a_n)`. -/
theorem proj_ofS (n : ℕ) (s : S) : proj n (ofS s) = Ideal.Quotient.mk _ s := by rfl

/-- Paper: Complete §I.3.2.1. The projections are compatible with the transition maps. -/
theorem proj_compat (x : Habiro) {m n : ℕ} (hle : m ≤ n) :
    Ideal.Quotient.factor (habiroSystem.anti hle) (proj n x) = proj m x :=
  habiroSystem.compat x hle

/-- Paper: Complete §I.3.2.1. Since `a_r = (−h)^r d_r`, the scalar `a_r` lies in `(h)^r`. -/
theorem a_mem_pow (r : ℕ) : a r ∈ Ideal.span (Set.singleton h) ^ r := by
  show _ ∈ Ideal.span {h} ^ r
  rw [a_eq, Ideal.span_singleton_pow, neg_pow, mul_comm ((-1 : S) ^ r), mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Paper: Complete §I.3.2.1. The Taylor homomorphism at finite precision `n`,
`ℋ → S/(a_n) → S/(h)^n`. -/
@[expose] def taylorLevel (n : ℕ) : Habiro →+* S ⧸ Ideal.span (Set.singleton h) ^ n :=
  (Ideal.Quotient.factor (show habiroSystem.level n ≤ Ideal.span (Set.singleton h) ^ n from
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_pow n)))).comp (proj n)

/-- Paper: Complete §I.3.2.1. The finite Taylor homomorphisms are compatible. -/
theorem taylorLevel_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow _ hle).comp (taylorLevel n) = taylorLevel m := by
  ext x
  simp only [taylorLevel, RingHom.comp_apply]
  rw [← proj_compat x hle]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (proj n x)
  rw [← hy]
  rfl

/-- Paper: Complete §I.3.2.1. The Taylor homomorphism at `q = 1`, with target
`Ŝ = ℤ⟦q − 1⟧`, the `h`-adic completion of `S`. -/
@[expose] def taylor : Habiro →+* Sh :=
  AdicCompletion.liftRingHom _ taylorLevel taylorLevel_compat

/-- Paper: Complete §I.3.2.1. The Taylor homomorphism is a map of `S`-algebras. -/
theorem taylor_algebraMap (s : S) :
    taylor (algebraMap S Habiro s) = algebraMap S Sh s := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [taylor, AdicCompletion.evalₐ_liftRingHom, AlgHom.commutes]
  rfl

/-! ### The scalar facts in the proof of Proposition 10.1.1 -/

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The scalars for which the proof
records the two scalar facts: `t = h` or `t = Φ_m(q)` with `m > 1`. -/
@[expose] def IsTaylorOrCyclotomic (t : S) : Prop :=
  t = h ∨ ∃ m : ℕ, 1 < m ∧ t = Polynomial.cyclotomic m ℤ

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. Non-vacuity: `h` is such a scalar. -/
theorem isTaylorOrCyclotomic_h : IsTaylorOrCyclotomic h := Or.inl rfl

section ScalarHelpers

/-! Private helpers for the scalar facts: a scalar `t` is *good* when for every `n` some
`a_M`, `M ≥ n`, is divisible by `t a_n`. The scalars `1 − q^k`, their divisors and their
products are good, and a good scalar is regular in `ℋ` with `ℋ = S + tℋ`. -/

private theorem hab_a_dvd {i j : ℕ} (hij : i ≤ j) : a i ∣ a j :=
  Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti hij)

private theorem hab_a_ne_zero (r : ℕ) : a r ≠ 0 := by
  intro h0
  have h1 : Polynomial.eval 0 (a r) = 1 := by
    rw [a, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero j), sub_zero]
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

private theorem hab_mk_eq_iff (n : ℕ) (u v : S) :
    Ideal.Quotient.mk (habiroSystem.level n) u = Ideal.Quotient.mk (habiroSystem.level n) v ↔
      a n ∣ u - v :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem u v).trans Ideal.mem_span_singleton

private theorem hab_ext {x y : Habiro} (hxy : ∀ n, proj n x = proj n y) : x = y :=
  Subtype.ext (funext hxy)

private theorem hab_proj_algebraMap (n : ℕ) (s : S) :
    proj n (algebraMap S Habiro s) = Ideal.Quotient.mk (habiroSystem.level n) s := rfl

private theorem hab_lift (x : Habiro) :
    ∃ X : ℕ → S, (∀ n, proj n x = Ideal.Quotient.mk (habiroSystem.level n) (X n)) ∧
      ∀ i j, i ≤ j → a i ∣ X j - X i := by
  choose X hX using fun n => Ideal.Quotient.mk_surjective (proj n x)
  refine ⟨X, fun n => (hX n).symm, fun i j hij => ?_⟩
  rw [← hab_mk_eq_iff, hX i, ← proj_compat x hij, ← hX j, Ideal.Quotient.factor_mk]

private def HabGood (t : S) : Prop := ∀ n, ∃ M, n ≤ M ∧ t * a n ∣ a M

private theorem HabGood.ne_zero {t : S} (ht : HabGood t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨M, -, hM⟩ := ht 0
  rw [zero_mul] at hM
  exact hab_a_ne_zero M (zero_dvd_iff.mp hM)

private theorem HabGood.of_dvd {t u : S} (ht : HabGood t) (hu : u ∣ t) : HabGood u := fun n => by
  obtain ⟨M, hM, hd⟩ := ht n
  exact ⟨M, hM, (mul_dvd_mul_right hu _).trans hd⟩

private theorem HabGood.mul {t u : S} (ht : HabGood t) (hu : HabGood u) : HabGood (t * u) :=
  fun n => by
  obtain ⟨M, hM, hd⟩ := ht n
  obtain ⟨M', hM', hd'⟩ := hu M
  refine ⟨M', hM.trans hM', ?_⟩
  have e : t * u * a n = u * (t * a n) := by ring
  rw [e]
  exact (mul_dvd_mul_left u hd).trans hd'

private theorem habGood_one : HabGood 1 := fun n => ⟨n, le_rfl, by rw [one_mul]⟩

private theorem HabGood.pow {t : S} (ht : HabGood t) (s : ℕ) : HabGood (t ^ s) := by
  induction s with
  | zero => rw [pow_zero]; exact habGood_one
  | succ s ih => rw [pow_succ]; exact ih.mul ht

private theorem habGood_one_sub_pow {k : ℕ} (hk : 0 < k) : HabGood (1 - Polynomial.X ^ k) :=
  fun n => by
  obtain ⟨j, hj⟩ : ∃ j, k * (n / k + 1) = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hk.ne' (Nat.succ_ne_zero (n / k)))
  have hn : n ≤ j := by
    have hlt := Nat.lt_mul_div_succ n hk
    rw [hj] at hlt
    exact Nat.lt_succ_iff.mp hlt
  refine ⟨j + 1, hn.trans (Nat.le_succ j), ?_⟩
  rw [a_succ, mul_comm (1 - Polynomial.X ^ k) (a n)]
  refine mul_dvd_mul (hab_a_dvd hn) ?_
  rw [← hj, pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

private theorem habGood_of_isTaylorOrCyclotomic {t : S} (ht : IsTaylorOrCyclotomic t) :
    HabGood t := by
  rcases ht with rfl | ⟨m, hm, rfl⟩
  · refine (habGood_one_sub_pow Nat.one_pos).of_dvd ⟨-1, ?_⟩
    rw [h]
    ring
  · refine (habGood_one_sub_pow (Nat.zero_lt_one.trans hm)).of_dvd ?_
    exact (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ).trans ⟨-1, by ring⟩

private theorem habGood_a (r : ℕ) : HabGood (a r) := by
  induction r with
  | zero => rw [a, Finset.prod_range_zero]; exact habGood_one
  | succ r ih => rw [a_succ]; exact ih.mul (habGood_one_sub_pow (Nat.succ_pos r))

private theorem HabGood.isRegular {t : S} (ht : HabGood t) :
    IsRegular (algebraMap S Habiro t) := by
  refine (Commute.isRegular_iff fun b => Commute.all _ b).mpr
    (isLeftRegular_of_non_zero_divisor _ fun w hw => ?_)
  obtain ⟨W, hW, hc⟩ := hab_lift w
  apply hab_ext
  intro n
  obtain ⟨M, hM, hd⟩ := ht n
  have h1 : a M ∣ t * W M := by
    have h2 := congrArg (proj M) hw
    rw [map_mul, map_zero, hW M, hab_proj_algebraMap, ← map_mul] at h2
    simpa only [sub_zero] using (hab_mk_eq_iff M _ 0).mp (h2.trans (map_zero _).symm)
  have h3 : a n ∣ W M := (mul_dvd_mul_iff_left ht.ne_zero).mp (hd.trans h1)
  have h4 : a n ∣ W n - 0 := by
    have h5 := dvd_sub h3 (hc n M hM)
    rwa [sub_sub_cancel, ← sub_zero (W n)] at h5
  rw [map_zero, hW n]
  exact ((hab_mk_eq_iff n _ _).mpr h4).trans (map_zero _)

private theorem HabGood.decomp {t : S} (ht : HabGood t) (x : Habiro) :
    ∃ (y : S) (w : Habiro), x = algebraMap S Habiro y + algebraMap S Habiro t * w := by
  have ht0 := ht.ne_zero
  obtain ⟨X, hX, hc⟩ := hab_lift x
  choose M hM hd using ht
  have htN : t ∣ a (M 0) := (Dvd.intro _ rfl).trans (hd 0)
  obtain ⟨K, hK0, hKn, hKs⟩ : ∃ K : ℕ → ℕ, (∀ n, M 0 ≤ K n) ∧ (∀ n, M n ≤ K n) ∧
      ∀ n, K n ≤ K (n + 1) :=
    ⟨fun n => ∑ i ∈ Finset.range (n + 1), M i,
      fun n => Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos n)),
      fun n => Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ n),
      fun n => (Nat.le_add_right _ _).trans (Finset.sum_range_succ M (n + 1)).symm.le⟩
  choose W hW using fun n => htN.trans (hc (M 0) (K n) (hK0 n))
  have hstep : ∀ n, a n ∣ W (n + 1) - W n := fun n => by
    apply (mul_dvd_mul_iff_left ht0).mp
    have e : t * (W (n + 1) - W n) =
        (X (K (n + 1)) - X (M n)) - (X (K n) - X (M n)) := by
      rw [mul_sub, ← hW, ← hW]
      ring
    rw [e]
    exact dvd_sub ((hd n).trans (hc (M n) _ ((hKn n).trans (hKs n))))
      ((hd n).trans (hc (M n) _ (hKn n)))
  let w : Habiro := ⟨fun n => Ideal.Quotient.mk (habiroSystem.level n) (W n), by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    exact (Ideal.Quotient.factor_mk _ _).trans ((hab_mk_eq_iff n _ _).mpr (hstep n))⟩
  have hw (n : ℕ) : proj n w = Ideal.Quotient.mk (habiroSystem.level n) (W n) := rfl
  refine ⟨X (M 0), w, hab_ext fun n => ?_⟩
  rw [map_add, map_mul, hX n, hab_proj_algebraMap, hab_proj_algebraMap, hw, ← map_mul, ← map_add,
    hab_mk_eq_iff, ← hW]
  have e : X n - (X (M 0) + (X (K n) - X (M 0))) = -(X (K n) - X n) := by ring
  rw [e]
  exact (dvd_neg).mpr (hc n (K n) ((hM n).trans (hKn n)))

end ScalarHelpers

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. For `t = h` or `t = Φ_m(q)`,
`m > 1`, and `s ≥ 1`, the natural map `S/(t^s) → ℋ/(t^s)` is bijective. -/
theorem quotient_bijective {t : S} (ht : IsTaylorOrCyclotomic t) {s : ℕ} (hs : 1 ≤ s) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {algebraMap S Habiro (t ^ s)})
      (algebraMap S Habiro) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))) :
        Ideal.span {t ^ s} ≤ (Ideal.span {algebraMap S Habiro (t ^ s)}).comap
          (algebraMap S Habiro))) := by
  have hg : HabGood (t ^ s) := (habGood_of_isTaylorOrCyclotomic ht).pow s
  have _ := hs
  constructor
  · apply Ideal.quotientMap_injective'
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨W, hW, -⟩ := hab_lift w
    obtain ⟨M, -, hd⟩ := hg 0
    have hd' : t ^ s ∣ a M := (Dvd.intro _ rfl).trans hd
    have h1 := congrArg (proj M) hw
    rw [map_mul, hW M, hab_proj_algebraMap, hab_proj_algebraMap, ← map_mul, hab_mk_eq_iff] at h1
    rw [Ideal.mem_span_singleton]
    have h2 := dvd_add (hd'.trans h1) (Dvd.intro (W M) rfl)
    rwa [sub_add_cancel] at h2
  · intro x'
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    obtain ⟨y, w, rfl⟩ := hg.decomp x
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [Ideal.quotientMap_mk]
    apply Ideal.Quotient.eq.mpr
    rw [sub_add_cancel_left]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. For `t = h` or `t = Φ_m(q)`,
`m > 1`, the element `t` is regular in `ℋ`. -/
theorem isRegular_of_isTaylorOrCyclotomic {t : S} (ht : IsTaylorOrCyclotomic t) :
    IsRegular (algebraMap S Habiro t) :=
  (habGood_of_isTaylorOrCyclotomic ht).isRegular

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. In particular every `a_r` is regular
in `ℋ`. -/
theorem a_isRegular (r : ℕ) : IsRegular (algebraMap S Habiro (a r)) :=
  (habGood_a r).isRegular

/-! ### The factorial completion (10.1.1) -/

section EnvelopeHelpers

private theorem hab_comp_mk_eq_zero {P T : Type*} [CommRing P] [Semiring T] (I : Ideal P)
    (f : P ⧸ I →+* T) {x : P} (hx : x ∈ I) : f.comp (Ideal.Quotient.mk I) x = 0 := by
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

end EnvelopeHelpers

section Envelope

universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]
variable {U : Presentation P R} {A : CommAlgCat.{u} P}

/-- Paper: Complete §I.3.2.1. The parameter `h` has rational order at least `r`, so
`h^r B ⊂ F^r B`, for every coefficient ring of §3. -/
theorem h_pow_mem_F (X : OrderRing U A) (r : ℕ) :
    algebraMap P A (algebraMap S P h) ^ r ∈ X.F r := by
  cases r with
  | zero => exact Submodule.mem_top
  | succ k =>
    have hmem : algebraMap S P (h ^ (k + 1)) ∈ U.a ^ (k + 1) := by
      rw [map_pow]
      exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _
    show _ ∈ RingHom.ker (X.tau ⟨k + 1, Nat.succ_pos k⟩)
    rw [RingHom.mem_ker, ← map_pow, ← map_pow]
    have hz : U.toT (k + 1) (algebraMap S P (h ^ (k + 1))) = 0 :=
      hab_comp_mk_eq_zero (U.a ^ (k + 1)) _ hmem
    exact (X.tau_coeff ⟨k + 1, Nat.succ_pos k⟩ _).trans hz

/-- Paper: Complete §I.3.2.1. Since `h^r B ⊂ F^r B`, we have `a_r B ⊂ G_r B`. -/
theorem a_mem_G (X : OrderRing U A) (r : ℕ) :
    algebraMap P A (algebraMap S P (a r)) ∈ X.G r := by
  cases r with
  | zero => exact Submodule.mem_top
  | succ n =>
    have e : d (n + 1) * ((-1) ^ (n + 1) * h ^ (n + 1)) = a (n + 1) := by
      rw [a_eq, neg_pow]
      ring
    show _ ∈ algebraMap P A (algebraMap S P (d (n + 1))) • X.F (n + 1)
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨algebraMap P A (algebraMap S P ((-1) ^ (n + 1) * h ^ (n + 1))), ?_, ?_⟩
    · simp only [map_mul, map_pow]
      exact Ideal.mul_mem_left _ _ (h_pow_mem_F X (n + 1))
    · rw [smul_eq_mul, ← map_mul, ← map_mul, e]

/-- Paper: Complete §I.3.2.1. Consequently `a_r B ⊂ H_r B`, since `G_r ⊂ H_r`. -/
theorem a_mem_H (X : OrderRing U A) (r : ℕ) :
    algebraMap P A (algebraMap S P (a r)) ∈ X.H r :=
  X.G_le_H r (a_mem_G X r)

/-- Paper: Complete §I.3.2.1. The maps `S/(a_r) → B/H_r B` on compatible residues. -/
@[expose] def toHLimit (X : OrderRing U A) : Habiro →+* X.HSystem.limit := by
  exact habiroSystem.map X.HSystem ((algebraMap P A).comp (algebraMap S P)) id monotone_id
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H X r)))

end Envelope

end Masullo.ADII.Hab

namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: Complete §I.3.2.1. The actual primewise fractional algebra `B = qD(P,J)` of
Proposition 2.2.1, before any completion, as an order ring of §3. -/
@[expose] def fractional (U : ToricPresentation e R) :
    OrderRing U.toPresentation (U.toAmbient.Bf U.J) :=
  OrderRing.localB U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. The factorial completion
`𝒟_ℋ(P,J) = lim_r B/G_r B = lim_r B/H_r B`, written with the second system, as an
`ℋ`-algebra through the maps `S/(a_r) → B/H_r B`. The first equality is
`OrderRing.GHEquiv` (Theorem 3.3.2). -/
@[expose] def habiroEnvelope (U : ToricPresentation e R) : CommAlgCat.{0} Habiro :=
  letI := (toHLimit U.fractional).toAlgebra
  CommAlgCat.of Habiro U.fractional.HSystem.limit

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. The residue of an element of `B` in the
factorial completion. -/
@[expose] def toHabiroEnvelope (U : ToricPresentation e R) :
    U.toAmbient.Bf U.J →+* U.habiroEnvelope :=
  U.fractional.HSystem.of

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. Every residue `B/H_r B` of the factorial
completion is the residue of an element of `B`, compatibly with the `ℋ`-structure:
the image of a scalar `s ∈ S` is its residue. -/
theorem toHabiroEnvelope_algebraMap (U : ToricPresentation e R) (s : S) :
    U.toHabiroEnvelope (algebraMap P[e] _ (algebraMap S P[e] s)) =
      algebraMap Habiro U.habiroEnvelope (algebraMap S Habiro s) := by
  have key : algebraMap Habiro U.habiroEnvelope = toHLimit U.fractional := rfl
  rw [key]
  exact (habiroSystem.map_of U.fractional.HSystem
    ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])) id monotone_id
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H U.fractional r))) s).symm

/-- Paper: Complete §I.3.2.1. A map of presentations, in particular a substitution
`T_v ↦ T_{f(v)}`, acts on the actual fractional algebras by applying the ambient
map to fractions (Theorem 3.3.2, `Presentation.local_map_H_B`). -/
@[expose] def fractionalMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.toAmbient.Bf U.J →+* V.toAmbient.Bf V.J :=
  (U.toPresentation.local_map_H_B V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g).choose

/-- Paper: Complete §I.3.2.1. The map of fractional algebras preserves the factorial
filtration. -/
theorem fractionalMap_H {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    U.fractional.H n ≤ (V.fractional.H n).comap (fractionalMap g) :=
  (U.toPresentation.local_map_H_B V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g).choose_spec.2 n

/-- Paper: Complete §I.3.2.1. The map of fractional algebras applies the ambient map to
fractions: on the `p`-primary fractional factor it sends `includeFraction p x` to
`includeFraction p` of the localized image of `x`. -/
theorem fractionalMap_includeFraction {U : ToricPresentation e R}
    {V : ToricPresentation k R'} (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (p : Nat.Primes) (x : U.toAmbient.Ef U.J p) :
    fractionalMap g (U.toAmbient.includeFraction U.J p x) =
      V.toAmbient.includeFraction V.J p ⟨g.localized p x, g.maps_fraction p x⟩ :=
  (U.toPresentation.local_map_H_B V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g).choose_spec.1 p x

section FractionalHelpers

open CategoryTheory.Limits TauCeti

/-! Private helpers: ring maps out of the fractional algebra are determined on the prime
factors, so `fractionalMap` is functorial, and `System.map` at the identity reindexing is
functorial in the ring map. -/

private theorem hab_fraction_ext {Q : Type} [CommRing Q] [Algebra S Q] {L : Ambient Q}
    {J : Ideal Q} {A : Type*} [CommRing A] {f g : L.Bf J →+* A}
    (hfg : ∀ p (x : L.Ef J p), f (L.includeFraction J p x) = g (L.includeFraction J p x)) :
    f = g := by
  have hg (a : Q) : g (algebraMap Q (L.Bf J) a) = f (algebraMap Q (L.Bf J) a) := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    simpa only [AlgHom.commutes] using (hfg p (algebraMap Q (L.Ef J p) a)).symm
  let v (a : Σ p : Nat.Primes, L.Ef J p) : L.Bf J := L.includeFraction J a.1 a.2
  let C := Algebra.adjoin Q (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict C
    (fun x => Algebra.subset_adjoin ⟨⟨p, x⟩, rfl⟩)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of Q (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  have hk : CommAlgCat.ofHom (C.val.comp k.hom) = 𝟙 (L.Bf J) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have he := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc
      (fun p => CommAlgCat.ofHom (i p)) p)) x
    exact congrArg Subtype.val he
  apply RingHom.ext
  intro x
  have hx : (k.hom x : L.Bf J) = x := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hk) x
  rw [← hx]
  refine Algebra.adjoin_induction (p := fun y _ => f y = g y) ?_ (fun a => (hg a).symm)
    (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) (k.hom x).property
  rintro _ ⟨⟨p, y⟩, rfl⟩
  exact hfg p y

private theorem hab_localized_coeff {Q Q' : Type} [CommRing Q] [Algebra S Q] [CommRing Q']
    [Algebra S Q'] {L : Ambient Q} {J : Ideal Q} {L' : Ambient Q'} {J' : Ideal Q'}
    (f : PresentationMap L J L' J') (p : Nat.Primes) (x : Q) :
    f.localized p (algebraMap Q (Localization (L.denoms p)) x) =
      algebraMap Q' (Localization (L'.denoms p)) (f.toRingHom x) :=
  IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) x

private theorem hab_localized_id {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q)
    (J : Ideal Q) (p : Nat.Primes) : (PresentationMap.id L J).localized p = RingHom.id _ := by
  have hf (a : Q) : (PresentationMap.id L J).toRingHom a = a := by
    change (PreLambdaHom.id L.lambda).toRingHom a = a
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]
  apply IsLocalization.ringHom_ext (L.denoms p)
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, RingHom.id_apply, hab_localized_coeff, hf]

private theorem hab_localized_comp {Q Q' Q'' : Type} [CommRing Q] [Algebra S Q] [CommRing Q']
    [Algebra S Q'] [CommRing Q''] [Algebra S Q''] {L : Ambient Q} {J : Ideal Q}
    {L' : Ambient Q'} {J' : Ideal Q'} {L'' : Ambient Q''} {J'' : Ideal Q''}
    (g : PresentationMap L' J' L'' J'') (f : PresentationMap L J L' J') (p : Nat.Primes) :
    (g.comp f).localized p = (g.localized p).comp (f.localized p) := by
  have hcomp (a : Q) : (g.comp f).toRingHom a = g.toRingHom (f.toRingHom a) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom a = _
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]
  apply IsLocalization.ringHom_ext (L.denoms p)
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, hab_localized_coeff, hcomp]

private theorem hab_fractionalMap_coeff {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    fractionalMap g (algebraMap P[e] (U.toAmbient.Bf U.J) x) =
      algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x, fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  exact congrArg (V.toAmbient.includeFraction V.J p)
    (Subtype.ext (hab_localized_coeff g p x))

private theorem hab_fractionalMap_id (U : ToricPresentation e R) :
    fractionalMap (PresentationMap.id U.toAmbient U.J) = RingHom.id _ := by
  apply hab_fraction_ext
  intro p x
  rw [fractionalMap_includeFraction, RingHom.id_apply]
  exact congrArg (U.toAmbient.includeFraction U.J p)
    (Subtype.ext (RingHom.congr_fun (hab_localized_id _ _ p) x.val))

private theorem hab_fractionalMap_comp {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {W : ToricPresentation l R''} (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    fractionalMap (g.comp f) = (fractionalMap g).comp (fractionalMap f) := by
  apply hab_fraction_ext
  intro p x
  rw [RingHom.comp_apply, fractionalMap_includeFraction, fractionalMap_includeFraction,
    fractionalMap_includeFraction]
  exact congrArg (W.toAmbient.includeFraction W.J p)
    (Subtype.ext (RingHom.congr_fun (hab_localized_comp g f p) x.val))

private theorem hab_sys_map_id {A : Type*} [CommRing A] (F : Masullo.System A) (f : A →+* A)
    (hf : f = RingHom.id A) (hF : ∀ n, F.level (id n) ≤ (F.level n).comap f) (x : F.limit) :
    F.map F f id monotone_id hF x = x := by
  subst hf
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  show Ideal.quotientMap (F.level n) (RingHom.id A)
    (show F.level n ≤ (F.level n).comap (RingHom.id A) from hF n) (x.val n) = x.val n
  rw [← hb, Ideal.quotientMap_mk, RingHom.id_apply]

private theorem hab_sys_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (F : Masullo.System A) (G : Masullo.System B) (H : Masullo.System C) (f : A →+* B)
    (g : B →+* C) (c : A →+* C) (hc : c = g.comp f)
    (hf : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hg : ∀ n, G.level (id n) ≤ (H.level n).comap g)
    (hc' : ∀ n, F.level (id n) ≤ (H.level n).comap c) (x : F.limit) :
    F.map H c id monotone_id hc' x =
      G.map H g id monotone_id hg (F.map G f id monotone_id hf x) := by
  subst hc
  apply Subtype.ext
  funext n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val n)
  show Ideal.quotientMap (H.level n) (g.comp f)
      (show F.level n ≤ (H.level n).comap (g.comp f) from hc' n) (x.val n) =
    Ideal.quotientMap (H.level n) g (show G.level n ≤ (H.level n).comap g from hg n)
      (Ideal.quotientMap (G.level n) f (show F.level n ≤ (G.level n).comap f from hf n)
        (x.val n))
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, RingHom.comp_apply]

end FractionalHelpers

/-- Paper: Complete §I.3.2.1. The induced ring map of factorial completions. -/
@[expose] def habiroEnvelopeRingHom {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.habiroEnvelope →+* V.habiroEnvelope :=
  U.fractional.HSystem.map V.fractional.HSystem (fractionalMap g) id monotone_id
    (fractionalMap_H g)

/-- Paper: Complete §I.3.2.1. The induced map of factorial completions is `ℋ`-linear. -/
theorem habiroEnvelopeRingHom_commutes {U : ToricPresentation e R}
    {V : ToricPresentation k R'} (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : Habiro) :
    habiroEnvelopeRingHom g (algebraMap Habiro U.habiroEnvelope x) =
      algebraMap Habiro V.habiroEnvelope x := by
  have hc : (algebraMap P[k] (V.toAmbient.Bf V.J)).comp (algebraMap S P[k]) =
      (fractionalMap g).comp ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])) :=
    RingHom.ext fun s => ((hab_fractionalMap_coeff g _).trans (congrArg _ (g.over s))).symm
  show habiroEnvelopeRingHom g (toHLimit U.fractional x) = toHLimit V.fractional x
  exact (hab_sys_map_comp habiroSystem U.fractional.HSystem V.fractional.HSystem _ _ _ hc
    _ _ _ x).symm

/-- Paper: Complete §I.3.2.1. A map of presentations induces a map of `ℋ`-algebras
`𝒟_ℋ(P,J) → 𝒟_ℋ(P',J')`. -/
@[expose] def habiroEnvelopeMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    U.habiroEnvelope ⟶ V.habiroEnvelope :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.habiroEnvelope : Type))
    (Y := (V.habiroEnvelope : Type))
    (show U.habiroEnvelope →ₐ[Habiro] V.habiroEnvelope from
      { habiroEnvelopeRingHom g with commutes' := habiroEnvelopeRingHom_commutes g })

/-- Paper: Complete §I.3.2.1. On residues of `B` the induced map applies the map of
fractional algebras. -/
theorem habiroEnvelopeMap_apply {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : U.toAmbient.Bf U.J) :
    habiroEnvelopeMap g (U.toHabiroEnvelope x) = V.toHabiroEnvelope (fractionalMap g x) :=
  U.fractional.HSystem.map_of V.fractional.HSystem _ id monotone_id (fractionalMap_H g) x

/-- Paper: Complete §I.3.2.1. The identity map of presentations acts as the identity. -/
theorem habiroEnvelopeMap_id (U : ToricPresentation e R) :
    habiroEnvelopeMap (PresentationMap.id U.toAmbient U.J) = 𝟙 U.habiroEnvelope := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  exact hab_sys_map_id U.fractional.HSystem _ (hab_fractionalMap_id U) _ z

/-- Paper: Complete §I.3.2.1. Composition of maps of presentations. -/
theorem habiroEnvelopeMap_comp {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {W : ToricPresentation l R''} (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    habiroEnvelopeMap (g.comp f) = habiroEnvelopeMap f ≫ habiroEnvelopeMap g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  exact hab_sys_map_comp U.fractional.HSystem V.fractional.HSystem W.fractional.HSystem _ _ _
    (hab_fractionalMap_comp f g) _ _ _ z

section EmptyPresentation

open CategoryTheory.Limits TauCeti
open scoped TensorProduct Pointwise

private theorem empty_J_eq_bot (U : ToricPresentation 0 S) : U.J = ⊥ := by
  have hc : Function.Surjective (algebraMap S P[0]) := MvPolynomial.C_surjective _
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨s, rfl⟩ := hc x
  have hs : U.ε (algebraMap S P[0] s) = 0 := hx
  rw [AlgHom.commutes, Algebra.algebraMap_self_apply] at hs
  rw [hs, map_zero]
  exact Ideal.zero_mem _

-- With zero presenting ideal all the iterated fractions vanish.
private theorem empty_Ef_eq_bot {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q)
    (p : Nat.Primes) : L.Ef ⊥ p = ⊥ := by
  apply eq_bot_iff.mpr
  apply Algebra.adjoin_le
  rintro _ ⟨x, hx, j, rfl⟩
  rw [Ideal.mem_bot.mp hx, Ambient.fractionIterate, Ambient.fraction, map_zero,
    Localization.mk_zero,
    Function.iterate_fixed (@DeltaRing.delta_zero _ _ _ (L.localizationDelta p))]
  exact zero_mem _

-- Each prime factor lands in the scalar subalgebra, hence so does the coproduct.
private theorem empty_Bf_surjective {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q) :
    Function.Surjective (algebraMap Q (L.Bf ⊥)) := by
  let C : Subalgebra Q (L.Bf ⊥) := ⊥
  have hC (p : Nat.Primes) (x : L.Ef ⊥ p) : L.includeFraction ⊥ p x ∈ C := by
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp ((empty_Ef_eq_bot L p).le x.property)
    have he : algebraMap Q (L.Ef ⊥ p) q = x := Subtype.ext hq
    rw [← he, AlgHom.commutes]
    exact C.algebraMap_mem _
  let i (p : Nat.Primes) := (L.includeFraction ⊥ p).codRestrict C (hC p)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of Q (L.Ef ⊥ p))
    (fun p => CommAlgCat.ofHom (i p))
  have hk : (C.val.comp k.hom).toRingHom = RingHom.id (L.Bf ⊥) := by
    apply hab_fraction_ext
    intro p x
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (Sigma.ι_comp_desc (fun p => CommAlgCat.ofHom (i p)) p)) x)
  intro x
  have hx : (k.hom x : L.Bf ⊥) = x := RingHom.congr_fun hk x
  rw [← hx]
  exact Algebra.mem_bot.mp (k.hom x).property

-- Clear a positive integer denominator in the rational quotient.
private theorem hab_mem_of_rational_zero {Q : Type} [CommRing Q] (I : Ideal Q) (x : Q)
    (hx : Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk I x) = 0) :
    ∃ n : ℤ, 0 < n ∧ (n : Q) * x ∈ I := by
  let K := Q ⧸ I
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight _ _
  obtain ⟨⟨_, n, hn, rfl⟩, he⟩ :=
    (IsLocalization.map_eq_zero_iff M (ℚ ⊗[ℤ] K) (Ideal.Quotient.mk I x)).mp hx
  refine ⟨n, hn, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_intCast]
  exact he

-- Applying ε gives hʳ ∣ n s in ℤ[q]. Evaluation at 1 rules out h ∣ n.
private theorem empty_toT_dvd (U : ToricPresentation 0 S) (r : ℕ) (s : S)
    (hs : U.toT r (algebraMap S P[0] s) = 0) : h ^ r ∣ s := by
  obtain ⟨n, hn, hmem⟩ :=
    hab_mem_of_rational_zero (U.a ^ r) (algebraMap S P[0] s) hs
  rw [Presentation.a, empty_J_eq_bot, bot_sup_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hmem
  have hd := map_dvd U.ε hmem
  simp only [map_pow, map_mul, map_intCast, AlgHom.commutes, Algebra.algebraMap_self_apply] at hd
  have hp : Prime h := by simpa only [h, Polynomial.C_1] using Polynomial.prime_X_sub_C (1 : ℤ)
  refine hp.pow_dvd_of_dvd_mul_left r ?_ hd
  rw [h, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
    Polynomial.eval_intCast, Int.cast_id]
  exact hn.ne'

private def emptyCoeff (U : ToricPresentation 0 S) : S →+* U.toAmbient.Bf U.J :=
  (algebraMap P[0] _).comp (algebraMap S P[0])

private theorem empty_F_dvd (U : ToricPresentation 0 S) (r : ℕ) (s : S)
    (hs : emptyCoeff U s ∈ U.fractional.F r) : h ^ r ∣ s := by
  cases r with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k =>
    exact empty_toT_dvd U (k + 1) s
      ((U.fractional.tau_coeff ⟨k + 1, Nat.succ_pos k⟩ (algebraMap S P[0] s)).symm.trans hs)

private theorem emptyCoeff_bijective (U : ToricPresentation 0 S) :
    Function.Bijective (emptyCoeff U) := by
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot _).mpr
    refine eq_bot_iff.mpr fun s hs => Ideal.mem_bot.mpr ?_
    have hz : emptyCoeff U s = 0 := hs
    by_contra hne
    -- A nonzero kernel element would have rational order higher than its degree.
    have hd := empty_F_dvd U (s.natDegree + 1) s (by rw [hz]; exact Ideal.zero_mem _)
    have hdeg : h.natDegree = 1 := by
      simpa only [h, Polynomial.C_1] using Polynomial.natDegree_X_sub_C (1 : ℤ)
    have hle := Polynomial.natDegree_le_of_dvd hd hne
    rw [Polynomial.natDegree_pow, hdeg, mul_one] at hle
    exact Nat.not_succ_le_self _ hle
  · have hB : Function.Surjective (algebraMap P[0] (U.toAmbient.Bf U.J)) := by
      rw [empty_J_eq_bot]
      exact empty_Bf_surjective _
    exact hB.comp (MvPolynomial.C_surjective (Fin 0))

-- On scalars, the factorial filtration contracts to the Habiro ideals.
private theorem empty_G_dvd (U : ToricPresentation 0 S) (r : ℕ) (s : S)
    (hs : emptyCoeff U s ∈ U.fractional.G r) : a r ∣ s := by
  cases r with
  | zero => rw [a_eq, pow_zero, d_zero, one_mul]; exact one_dvd _
  | succ k =>
    obtain ⟨y, hy, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hs
    obtain ⟨t, rfl⟩ := (emptyCoeff_bijective U).surjective y
    have hst : d (k + 1) * t = s := (emptyCoeff_bijective U).injective (by rw [map_mul]; exact he)
    rw [← hst, a_eq, mul_comm _ (d (k + 1))]
    exact mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd (dvd_refl h).neg_left _).trans
      (empty_F_dvd U (k + 1) t hy))

-- Inverse coefficient maps preserving each level induce inverse maps of limits.
private theorem hab_sys_leftInverse {A B : Type*} [CommRing A] [CommRing B]
    (F : Masullo.System A) (G : Masullo.System B) (f : A →+* B) (g : B →+* A)
    (hgf : Function.LeftInverse g f)
    (hf : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hg : ∀ n, G.level (id n) ≤ (F.level n).comap g) :
    Function.LeftInverse (G.map F g id monotone_id hg) (F.map G f id monotone_id hf) := by
  intro x
  have hid : RingHom.id A = g.comp f := RingHom.ext fun a => (hgf a).symm
  exact (hab_sys_map_comp F G F f g _ hid hf hg (fun _ => le_rfl) x).symm.trans
    (hab_sys_map_id F _ rfl _ x)

private theorem hab_sys_map_bijective {A B : Type*} [CommRing A] [CommRing B]
    (F : Masullo.System A) (G : Masullo.System B) (f : A →+* B) (hbij : Function.Bijective f)
    (hf : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hback : ∀ n, (G.level n).comap f ≤ F.level n) :
    Function.Bijective (F.map G f id monotone_id hf) := by
  let e := RingEquiv.ofBijective f hbij
  let g := e.symm.toRingHom
  have hfg : Function.LeftInverse f g := e.apply_symm_apply
  have hg : ∀ n, G.level (id n) ≤ (F.level n).comap g := by
    intro n y hy
    apply hback n
    rw [Ideal.mem_comap, hfg y]
    exact hy
  exact ⟨(hab_sys_leftInverse F G f g e.symm_apply_apply hf hg).injective,
    (hab_sys_leftInverse G F g f hfg hg hf).surjective⟩

end EmptyPresentation

/-- Paper: Complete §I.3.2.1. For the empty presentation `(P,J) = (S,0)` the algebra
(10.1.1) is `ℋ` itself: its structure map is bijective. -/
theorem habiroEnvelope_empty (U : ToricPresentation 0 S) :
    Function.Bijective (algebraMap Habiro U.habiroEnvelope) := by
  let X := U.fractional
  have hf : ∀ r, habiroSystem.level (id r) ≤ (X.GSystem.level r).comap (emptyCoeff U) :=
    fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_G X r))
  have hbij := hab_sys_map_bijective habiroSystem X.GSystem (emptyCoeff U)
    (emptyCoeff_bijective U) hf (fun r s hs => Ideal.mem_span_singleton.mpr (empty_G_dvd U r s hs))
  -- The structure map to the H-limit factors through the G-limit as in (10.1.1).
  have he : ⇑(algebraMap Habiro U.habiroEnvelope) =
      X.GHEquiv ∘ habiroSystem.map X.GSystem (emptyCoeff U) id monotone_id hf := by
    funext x
    exact hab_sys_map_comp habiroSystem X.GSystem X.HSystem (emptyCoeff U) (RingHom.id _)
      (emptyCoeff U) rfl hf X.G_le_H
      (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H X r))) x
  rw [he]
  exact X.GHEquiv.bijective.comp hbij

/-- Paper: Complete §I.3.2.1. Non-vacuity witness for `habiroEnvelope_empty`: the empty
toric presentation of `S` exists. -/
theorem exists_empty : Nonempty (ToricPresentation 0 S) := by
  obtain ⟨U, -⟩ := ToricPresentation.exists_of_eval (e := 0) (R := S) inferInstance
    (MvPolynomial.aeval (fun i : Fin 0 => i.elim0))
    (fun s => ⟨MvPolynomial.C s, by simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]⟩)
  exact ⟨U⟩

end Masullo.ADII.ToricPresentation
