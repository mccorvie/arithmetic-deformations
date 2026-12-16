module

public import Masullo.PartI.Chapter1.Envelopes.TensorEnvelope
import Masullo.ForMathlib.RingTheory.DividedPowers.PrimePowerPresentation
import Masullo.Foundations.Algebra.RegularSeq
import StacksFrontier.RingTheory.Koszul.Localization
import StacksFrontier.RingTheory.Koszul.H1RegularRingEquiv
import StacksFrontier.RingTheory.Koszul.FlatBaseChange
import StacksFrontier.RingTheory.Koszul.Relations
import Mathlib.RingTheory.Polynomial.Quotient

/-! Complete, Part I, Chapter 1.

ADII v1, §§2.1.3–2.1.4. Regularity on finite prefixes of the joint presentation.

In a prime fibre the order-zero equations at that prime are powers of the
regular coefficients. Higher equations are monic in the previous symbol. At
other primes the coefficient of the newest symbol is a unit. Treating that
symbol as a polynomial variable proves successive regularity in the quotient
by the earlier equations. -/

public section
noncomputable section
namespace Masullo.ADII
open TauCeti CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct
local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

section
variable {A : Type*} [CommRing A] {ι : Type*}

/-- A cofinal supply of finite relation lists that are regular modulo t preserves
t-injectivity in the quotient by all the relations. -/
private theorem regular_span_of_prefixes {t : A} (ht : Function.Injective (t * ·))
    (r : ι → A) (hp : ∀ F : Finset A, (↑F : Set A) ⊆ Set.range r →
      ∃ fs : List A, (↑F : Set A) ⊆ {x | x ∈ fs} ∧ (∀ x ∈ fs, x ∈ Set.range r) ∧
        RingTheory.Sequence.IsWeaklyRegular (A ⧸ Ideal.span {t})
          (fs.map (Ideal.Quotient.mk (Ideal.span {t})))) :
    Function.Injective (Ideal.Quotient.mk (Ideal.span (Set.range r)) t * ·) := by
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.span (Set.range r)) t).mpr
  intro b hb
  obtain ⟨F, hF, hbF⟩ := Submodule.mem_span_finite_of_mem_span hb
  obtain ⟨fs, hfs, hR, hreg⟩ := hp F hF
  have hf := mul_injective_quotient_ofList fs ht hreg
  have hb' := (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.ofList fs) t).mp hf b
  exact Ideal.span_mono (show {a | a ∈ fs} ⊆ Set.range r from hR)
    (hb' (Ideal.span_mono hfs hbF))

private theorem delta_span_eq {p : ℕ} [DeltaRing p A] (r : ι → A) :
    DeltaRing.deltaStabilization p (Ideal.span (Set.range r)) =
      Ideal.span (Set.range (fun j : ι × ℕ => (DeltaRing.delta p)^[j.2] (r j.1))) := by
  let I := Ideal.span (Set.range (fun j : ι × ℕ => (DeltaRing.delta p)^[j.2] (r j.1)))
  have hstab : (DeltaRing.deltaStabilization p).IsClosed I := by
    apply DeltaRing.isClosed_deltaStabilization_iff.mpr
    apply DeltaRing.forall_delta_mem_span_iff.mpr
    rintro _ ⟨⟨i, n⟩, rfl⟩
    exact Ideal.subset_span ⟨(i, n+1), Function.iterate_succ_apply' _ _ _⟩
  refine le_antisymm (hstab.closure_le_iff.mpr (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨(i, 0), rfl⟩
  · rintro _ ⟨⟨i, n⟩, rfl⟩
    exact DeltaRing.iterate_delta_mem_deltaStabilization (Ideal.subset_span (s := Set.range r) ⟨i, rfl⟩) n
end

section
/-- Paper: Complete Definition I.1.2.1.2, p. 31. The iterated defining equations in the polynomial
ring on the symbols for all primes. -/
def allRelations (U : Setup P R) (j : Nat.Primes × U.indices × ℕ) :
    MvPolynomial (Nat.Primes × U.indices × ℕ) P :=
  let p := j.1
  let := U.freeDelta p
  MvPolynomial.rename (Prod.mk p) ((DeltaRing.delta p.val)^[j.2.2]
    (C (algebraMap S P (qInt p.val)) * X (j.2.1, 0) - C (U.lambda.adams p.val (U.x j.2.1))))

end
section
/-- The coproduct embeds over P in the joint polynomial presentation. Each prime
factor maps to the quotient by its own stabilized relations. The coproduct map
has a left inverse given by evaluation in the canonical inclusions. -/
theorem exists_joint_presentation_map (U : Setup P R) :
    let W := MvPolynomial (Nat.Primes × U.indices × ℕ) P
    let I := Ideal.span (Set.range (allRelations U))
    ∃ H : U.B →ₐ[P] (W ⧸ I), Function.Injective H := by
  let W := MvPolynomial (Nat.Primes × U.indices × ℕ) P
  let I := Ideal.span (Set.range (allRelations U))
  let V := W ⧸ I
  let q := Ideal.Quotient.mk I
  let fam := fun p : Nat.Primes => CommAlgCat.of P (U.E p)
  let ι (p : Nat.Primes) : U.E p →ₐ[P] U.B := (Sigma.ι fam p).hom
  let inc (p : Nat.Primes) := rename (R := P) (fun j : U.indices × ℕ => (p, j))
  let mk (p : Nat.Primes) := Ideal.Quotient.mk (U.deltaRelations p)
  let g : W →ₐ[P] U.B := aeval (fun j : Nat.Primes × U.indices × ℕ => ι j.1 (mk j.1 (X j.2)))
  have hinc (p : Nat.Primes) : g.toRingHom.comp (inc p).toRingHom = (ι p).toRingHom.comp (mk p) := by
    apply ringHom_ext
    · intro z
      change g (rename _ (C z)) = _
      rw [rename_C]
      exact (g.commutes z).trans (AlgHom.commutes (ι p) z).symm
    · intro j
      change g (rename _ (X j)) = _
      rw [rename_X]
      exact aeval_X ..
  let raw (p : Nat.Primes) (s : U.indices) : MvPolynomial (U.indices × ℕ) P :=
    C (algebraMap S P (qInt p.val)) * X (s, 0) - C (U.lambda.adams p.val (U.x s))
  let rel (p : Nat.Primes) (j : U.indices × ℕ) :=
    let := U.freeDelta p
    (DeltaRing.delta p.val)^[j.2] (raw p j.1)
  have hid (p : Nat.Primes) : U.deltaRelations p = Ideal.span (Set.range (rel p)) := by
    let := U.freeDelta p
    exact delta_span_eq (raw p)
  have hI : I ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨p, j⟩, rfl⟩
    change g (inc p (rel p j)) = 0
    rw [show g (inc p (rel p j)) = ι p (mk p (rel p j)) from RingHom.congr_fun (hinc p) _]
    have e : mk p (rel p j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hid p ▸ Ideal.subset_span ⟨j, rfl⟩)
    exact (congrArg (ι p) e).trans (map_zero _)
  let back := Ideal.Quotient.lift I g.toRingHom hI
  let toV (p : Nat.Primes) : U.E p →+* V := Ideal.Quotient.lift _ (q.comp (inc p).toRingHom)
    (by
      intro y hy
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [hid] at hy
      have hs : Ideal.span (Set.range (rel p)) ≤ I.comap (inc p).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span ⟨(p, j), rfl⟩
      exact hs hy)
  let maps (p : Nat.Primes) : fam p ⟶ CommAlgCat.of P V :=
    CommAlgCat.ofHom { (toV p) with
      commutes' := fun a => by
        change q (rename _ (C a)) = _
        rw [rename_C]
        rfl }
  let H : U.B →ₐ[P] V := (Sigma.desc maps).hom
  have hb : back.comp H.toRingHom = RingHom.id U.B := by
    let backA : V →ₐ[P] U.B := { back with commutes' := fun a => g.commutes a }
    let bmap : CommAlgCat.of P V ⟶ U.B := CommAlgCat.ofHom backA
    have eq : Sigma.desc maps ≫ bmap = 𝟙 U.B := by
      apply Sigma.hom_ext
      intro p
      rw [← Category.assoc, Sigma.ι_comp_desc]
      change maps p ≫ bmap = Sigma.ι fam p ≫ 𝟙 (∐ fam)
      rw [Category.comp_id]
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := U.deltaRelations p) z
      exact RingHom.congr_fun (hinc p) y
    exact congrArg (fun e => (CommAlgCat.Hom.hom e).toRingHom) eq
  exact ⟨H, (show Function.LeftInverse back H from RingHom.congr_fun hb).injective⟩

end

open DeltaRing

section
variable {A L : Type*} [CommRing A] [CommRing L] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

omit [Fact p.Prime] [DeltaRing p A] in
private theorem correction_mem_subring (B : Subring A) {a b : A}
    (ha : a ∈ B) (hb : b ∈ B) : addCorrection p a b ∈ B := by
  rw [addCorrection_def]
  apply B.neg_mem
  exact B.sum_mem fun i _ => B.mul_mem (B.mul_mem (B.pow_mem ha _) (B.pow_mem hb _)) (natCast_mem B _)

private def jetLow (B : Subring A) (u : ℕ → A) (n : ℕ) : Subring A :=
  Subring.closure ((B : Set A) ∪ (u '' Set.Iio n))

private theorem jetLow_mono (B : Subring A) (u : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    jetLow B u m ≤ jetLow B u n :=
  Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio h)))

private theorem jetLow_delta (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) (n : ℕ)
    {z : A} (hz : z ∈ jetLow B u n) : delta p z ∈ jetLow B u (n+1) := by
  let K := jetLow B u (n+1)
  have hle : jetLow B u n ≤ K := jetLow_mono B u (Nat.le_succ _)
  induction hz using Subring.closure_induction with
  | mem a ha =>
    rcases ha with h | ⟨i, hi, rfl⟩
    · exact Subring.subset_closure (Or.inl (hB _ h))
    · exact hu i ▸ Subring.subset_closure (Or.inr ⟨i+1, Nat.succ_lt_succ hi, rfl⟩)
  | zero => rw [delta_zero]; exact K.zero_mem
  | one => rw [delta_one]; exact K.zero_mem
  | add x y hx hy dx dy =>
    rw [delta_add]
    exact K.add_mem (K.add_mem dx dy) (correction_mem_subring K (hle hx) (hle hy))
  | neg x hx dx =>
    rw [delta_neg]
    exact K.sub_mem (K.neg_mem dx) (correction_mem_subring K (hle hx) (K.neg_mem (hle hx)))
  | mul x y hx hy dx dy =>
    rw [delta_mul]
    exact K.add_mem (K.add_mem (K.mul_mem (K.pow_mem (hle hx) _) dy)
      (K.mul_mem (K.pow_mem (hle hy) _) dx)) (K.mul_mem (K.mul_mem (natCast_mem K _) dx) dy)

private theorem jet_relation_lower (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) {b : A} (hb : b ∈ B) (n : ℕ) :
    ∃ z ∈ jetLow B u n, (delta p)^[n] ((p : A)*u 0 - b) = (p : A)*u n + z := by
  induction n with
  | zero =>
    exact ⟨-b, Subring.subset_closure (Or.inl (B.neg_mem hb)), sub_eq_add_neg ..⟩
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := ih
    let K := jetLow B u (n+1)
    have hn : u n ∈ K := Subring.subset_closure (Or.inr ⟨n, Nat.lt_succ_self _, rfl⟩)
    have hz' : z ∈ K := jetLow_mono B u (Nat.le_succ _) hz
    refine ⟨(1-(p:A)^(p-1))*(u n)^p + delta p z + addCorrection p ((p:A)*u n) z,
      K.add_mem (K.add_mem (K.mul_mem (K.sub_mem K.one_mem (K.pow_mem (natCast_mem K _) _))
        (K.pow_mem hn _)) (jetLow_delta B hB u hu _ hz))
        (correction_mem_subring K (K.mul_mem (natCast_mem K _) hn) hz'), ?_⟩
    rw [Function.iterate_succ_apply', he, delta_add, delta_mul, delta_natCast_self, hu]
    have he' : (p:A)^p = (p:A)^(p-1)*p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [he']
    ring

private theorem jetLow_image (g : A →+* L) (B : Subring A) (u : ℕ → A) (n : ℕ)
    (K : Subring L) (hc : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K) :
    jetLow B u n ≤ K.comap g := by
  apply Subring.closure_le.mpr
  rintro a (ha|⟨i, hi, rfl⟩)
  · exact hc _ ha
  · exact hx i hi

/-- Modulo p the derivative of a lower-order polynomial has degree at most one
in the next symbol. This also covers p = 2. -/
private theorem jetLow_delta_affine (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) (n : ℕ)
    (g : A →+* L) (hpL : (p:L) = 0) (K : Subring L)
    (hc : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K)
    {z : A} (hz : z ∈ jetLow B u n) :
    ∃ a ∈ K, ∃ b ∈ K, g (delta p z) = a * g (u n) + b := by
  have hlo := jetLow_image g B u n K hc hx
  have const {y : L} (hy : y ∈ K) : ∃ a ∈ K, ∃ b ∈ K, y = a*g (u n)+b :=
    ⟨0, K.zero_mem, y, hy, by rw [zero_mul, zero_add]⟩
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with h | ⟨i, hi, rfl⟩
    · exact const (hc _ (hB _ h))
    · rw [hu]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h|h
      · exact const (hx _ h)
      · exact ⟨1, K.one_mem, 0, K.zero_mem, by rw [one_mul, add_zero]; exact congrArg (g ∘ u) h⟩
  | zero => rw [delta_zero, map_zero]; exact const K.zero_mem
  | one => rw [delta_one, map_zero]; exact const K.zero_mem
  | add x y hx hy dx dy =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    obtain ⟨c, hc, d, hd, f⟩ := dy
    refine ⟨a+c, K.add_mem ha hc, b+d+addCorrection p (g x) (g y), K.add_mem (K.add_mem hb hd)
      (correction_mem_subring K (hlo hx) (hlo hy)), ?_⟩
    rw [delta_add, map_add, map_add, map_addCorrection, e, f]
    ring
  | neg x hx dx =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    refine ⟨-a, K.neg_mem ha, -b-addCorrection p (g x) (-g x), K.sub_mem (K.neg_mem hb)
      (correction_mem_subring K (hlo hx) (K.neg_mem (hlo hx))), ?_⟩
    rw [delta_neg, map_sub, map_neg, map_addCorrection, map_neg, e]
    ring
  | mul x y hx hy dx dy =>
    obtain ⟨a, ha, b, hb, e⟩ := dx
    obtain ⟨c, hc, d, hd, f⟩ := dy
    have xl := K.pow_mem (hlo hx) p
    have yl := K.pow_mem (hlo hy) p
    refine ⟨g x ^p*c + g y ^p*a, K.add_mem (K.mul_mem xl hc) (K.mul_mem yl ha),
      g x ^p*d + g y ^p*b, K.add_mem (K.mul_mem xl hd) (K.mul_mem yl hb), ?_⟩
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hpL, zero_mul, add_zero, e, f]
    ring

/-- Successive relations of a free δ-generator are monic with affine
tail in the preceding symbol after reduction modulo p. -/
theorem jet_relation_monic (B : Subring A) (hB : ∀ a ∈ B, delta p a ∈ B)
    (u : ℕ → A) (hu : ∀ n, delta p (u n) = u (n+1)) {c : A} (hc : c ∈ B)
    (g : A →+* L) (hpL : (p:L) = 0) (n : ℕ) (K : Subring L)
    (hB' : ∀ a ∈ B, g a ∈ K) (hx : ∀ i < n, g (u i) ∈ K) :
    ∃ a ∈ K, ∃ b ∈ K, g ((delta p)^[n+1] ((p:A)*u 0-c)) =
      g (u n)^p + a * g (u n) + b := by
  obtain ⟨z, hz, he⟩ := jet_relation_lower B hB u hu hc n
  obtain ⟨a, ha, b, hb, hd⟩ := jetLow_delta_affine B hB u hu n g hpL K hB' hx hz
  refine ⟨a, ha, b, hb, ?_⟩
  rw [Function.iterate_succ_apply', he, delta_add, delta_mul, delta_natCast_self]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one, hpL, zero_pow hp.out.ne_zero,
    zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero, zero_mul, mul_one, add_zero,
    zero_add, map_addCorrection, addCorrection_zero_left, hd]
  ring

end

section
open MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

-- Replace one symbol by the indeterminate in a univariate polynomial ring.
-- Evaluating at its original value recovers the quotient map.
private def variableProbe [DecidableEq ι] (q : MvPolynomial ι A →+* B) (k : ι) :
    MvPolynomial ι A →+* Polynomial B :=
  eval₂Hom (Polynomial.C.comp (q.comp C))
    (fun i => if i = k then Polynomial.X else Polynomial.C (q (X i)))

private theorem probe_eval [DecidableEq ι] (q : MvPolynomial ι A →+* B) (k : ι) :
    (Polynomial.evalRingHom (q (X k))).comp (variableProbe q k) = q := by
  apply ringHom_ext
  · intro a
    change Polynomial.eval _ (eval₂Hom _ _ (C a)) = _
    rw [eval₂Hom_C]
    exact Polynomial.eval_C
  · intro i
    change Polynomial.eval _ (eval₂Hom _ _ (X i)) = _
    rw [eval₂Hom_X']
    split_ifs with h
    · subst i; exact Polynomial.eval_X
    · exact Polynomial.eval_C

private theorem regular_quotient_of_probe [DecidableEq ι] (I : Ideal (MvPolynomial ι A))
    (k : ι) (r : MvPolynomial ι A)
    (hc : ∀ z ∈ I, variableProbe (Ideal.Quotient.mk I) k z = 0)
    (hr : IsRegular (variableProbe (Ideal.Quotient.mk I) k r)) : IsRegular (Ideal.Quotient.mk I r) := by
  let q := Ideal.Quotient.mk I
  let F := variableProbe q k
  let G := Ideal.Quotient.lift I F hc
  have hG : Function.Injective G := by
    apply Function.LeftInverse.injective (g := Polynomial.eval (q (X k)))
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    exact RingHom.congr_fun (probe_eval q k) x
  apply isLeftRegular_iff_isRegular.mp
  intro y z hyz
  apply hG
  apply hr.left
  exact (map_mul G _ y).symm.trans ((congrArg G hyz).trans (map_mul G _ z))

private theorem probe_kills_span {D : Type*} [DecidableEq ι] (r : D → MvPolynomial ι A)
    (F : Set D) (k : ι) :
    let I := Ideal.span (r '' F)
    let q := Ideal.Quotient.mk I
    (∀ i ∈ F, variableProbe q k (r i) ∈ (Polynomial.C : _ →+* _).range) →
    ∀ z ∈ I, variableProbe q k z = 0 := by
  intro I q hh
  change I ≤ RingHom.ker (variableProbe q k)
  apply Ideal.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨a, ha⟩ := hh i hi
  have hz := RingHom.congr_fun (probe_eval q k) (r i)
  change Polynomial.eval (q (X k)) (variableProbe q k (r i)) = q (r i) at hz
  rw [← ha, Polynomial.eval_C] at hz
  change variableProbe q k (r i) = 0
  rw [← ha, hz, show q (r i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩), map_zero]

private theorem linear_regular {a b : A} (ha : IsRegular a) :
    IsRegular (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  cases subsingleton_or_nontrivial A with
  | inl _ => exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ _ _ => Subsingleton.elim ..⟩
  | inr h =>
    apply isRegular_iff_mem_nonZeroDivisors.mpr
    apply Polynomial.mem_nonZeroDivisors_of_leadingCoeff
    rw [Polynomial.leadingCoeff_linear ha.ne_zero]
    exact isRegular_iff_mem_nonZeroDivisors.mp ha

private theorem monic_with_affine_tail (k : ℕ) (hk : 1 < k) (a b : A) :
    IsRegular ((Polynomial.X : Polynomial A) ^ k + Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  rw [add_assoc]
  apply Polynomial.Monic.isRegular
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt (Polynomial.degree_linear_le) (by exact_mod_cast hk)
end

section
local instance scalarPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
/-- Paper: Complete Lemma I.1.2.3.1, p. 32. The ideal of the special fibre is stable under the
ambient prime derivation. -/
theorem special_h_delta_mem (U : Setup P R) (p : Nat.Primes) :
    letI := U.toAmbient.deltaRing p
    delta p.val (algebraMap S P h) ∈ Ideal.span {algebraMap S P h} := by
  let := U.toAmbient.deltaRing p
  let q := algebraMap S P Polynomial.X
  let t := algebraMap S P h
  have hqt : q = t + 1 := by dsimp [q, t, h]; rw [map_sub, map_one, sub_add_cancel]
  have hf : frobenius p.val P q = q ^ p.val :=
    (U.toAmbient.frobenius_deltaRing p q).trans (U.adams_q _ p.property.ne_zero)
  have hd : delta p.val q = 0 := (U.toAmbient.prime_regular p).left
    (by change (p.val : P) * delta p.val q = (p.val : P) * 0
        rw [mul_zero, ← frobenius_sub_pow, hf, sub_self])
  rw [hqt, delta_add, delta_one, add_zero] at hd
  change delta p.val t ∈ Ideal.span {t}
  rw [eq_neg_of_add_eq_zero_left hd]
  exact (Ideal.span {t}).neg_mem (addCorrection_mem_of_mem_left 1
    (Ideal.mem_span_singleton_self t))

/-- Specializing q to one sends a q-integer to its usual integer. -/
theorem qInt_special {A : Type*} [CommRing A] (f : S →+* A) (hf : f h = 0) (m : ℕ) :
    f (qInt m) = (m : A) := by
  have hx : f Polynomial.X = 1 := sub_eq_zero.mp (by simpa only [h, map_sub, map_one] using hf)
  simp [qInt_eq_sum, map_sum, map_pow, hx]

/-- Flatness of the ambient algebra over the toric base gives integral flatness
on specializing q to one. -/
theorem special_coefficient_flat (U : Setup P R) :
    Module.Flat ℤ (trunc (CommAlgCat.of P P) 1) := by
  let I : Ideal S := Ideal.span {h}
  have he : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by dsimp only [I, h]; rw [map_one]
  let e := (Ideal.quotEquivOfEq he).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : Module.Flat ℤ (S ⧸ I) := Module.Flat.of_linearEquiv e.toIntAlgEquiv.toLinearEquiv
  have : Module.Flat S P := U.flat
  have : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] P) := Module.Flat.baseChange S (S ⧸ I) P
  have : Module.Flat ℤ ((S ⧸ I) ⊗[S] P) := Module.Flat.trans ℤ (S ⧸ I) _
  have he' : level (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1 =
      I.map (algebraMap S P) := by
    dsimp only [I]
    rw [level, pow_one, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton]
  let e' := (Ideal.quotEquivOfEq he').trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor P I).toRingEquiv
  exact Module.Flat.of_linearEquiv e'.toIntAlgEquiv.toLinearEquiv

end

section
open MvPolynomial DeltaRing
local instance primeFactShape (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

private theorem modified_relation {L : Type*} [CommRing L] (U : Setup P R) (p : Nat.Primes)
    (s : U.indices) (n : ℕ) (g : MvPolynomial (U.indices × ℕ) P →+* L)
    (hg : g (C (algebraMap S P h)) = 0) :
    let := U.freeDelta p
    let b := C (σ := U.indices × ℕ) (U.lambda.adams p.val (U.x s))
    g ((delta p.val)^[n] (C (algebraMap S P (qInt p.val)) * X (s, 0) - b)) =
      g ((delta p.val)^[n] ((p.val : MvPolynomial _ P) * X (s, 0) - b)) := by
  let := U.freeDelta p
  let := U.toAmbient.deltaRing p
  let t := algebraMap S P h
  let C' := C (σ := U.indices × ℕ) (R := P)
  let I := Ideal.span {C' t}
  let q := Ideal.Quotient.mk I
  have hs : ∀ z ∈ I, delta p.val z ∈ I := by
    apply forall_delta_mem_span_iff.mpr
    rintro _ ⟨⟩
    rw [show delta p.val (C' t) = C' (delta p.val t) from ((U.freeCoeff_isDeltaMap p).map_delta t).symm]
    have h := Ideal.mem_map_of_mem C' (special_h_delta_mem U p)
    simpa only [Ideal.map_span, Set.image_singleton] using h
  have h0 : q (C' t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let f := (q.comp C').comp (algebraMap S P)
  have he := qInt_special f h0 p.val
  have hx {a b : MvPolynomial (U.indices × ℕ) P} (hab : q a = q b) :
      q ((delta p.val)^[n] a) = q ((delta p.val)^[n] b) := by
    induction n with
    | zero => exact hab
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Ideal.Quotient.eq.mpr (delta_sub_delta_mem hs (Ideal.Quotient.eq.mp ih))
  let b := C' (U.lambda.adams p.val (U.x s))
  change g _ = g _
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (show I ≤ RingHom.ker g from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
  apply Ideal.Quotient.eq.mp
  apply hx
  simp only [map_sub, map_mul, map_natCast]
  change f (qInt p.val) * _ - _ = _
  rw [he]

private def reducedRel {A : Type*} [CommRing A] (U : Setup P R) (a : P →+* A)
    (j : Nat.Primes × U.indices × ℕ) : MvPolynomial (Nat.Primes × U.indices × ℕ) A :=
  MvPolynomial.map a (allRelations U j)

private theorem relation_shapes {A L : Type*} [CommRing A] [CommRing L] (U : Setup P R)
    (a : P →+* A) (ha : a (algebraMap S P h) = 0) (g : MvPolynomial (Nat.Primes × U.indices × ℕ) A →+* L)
    (p : Nat.Primes) (s : U.indices) (n : ℕ) (K : Subring L)
    (hb : ∀ z : P, g (C (a z)) ∈ K)
    (hlo : ∀ i < n, g (X (p, s, i)) ∈ K) :
    (∃ b ∈ K, g (reducedRel U a (p, s, n)) = (p.val:L)*g (X (p, s, n)) + b) ∧
    ((p.val:L) = 0 → ∃ b ∈ K, ∃ c ∈ K, g (reducedRel U a (p, s, n+1)) =
      g (X (p, s, n))^p.val + b*g (X (p, s, n)) + c) := by
  let := U.freeDelta p
  let := U.toAmbient.deltaRing p
  let C' := C (σ := U.indices × ℕ) (R := P)
  let u (i : ℕ) := (X (s, i) : MvPolynomial (U.indices × ℕ) P)
  let b := C' (U.lambda.adams p.val (U.x s))
  let f := (g.comp (MvPolynomial.map a)).comp (rename (R := P) (Prod.mk p)).toRingHom
  have fC (y : P) : f (C' y) = g (C (a y)) := by simp only [f, C', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, map_C]
  have fX (i : ℕ) : f (u i) = g (X (p, s, i)) := by simp only [f, u, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, map_X]
  have hfh : f (C' (algebraMap S P h)) = 0 := by rw [fC, ha, map_zero, map_zero]
  have hrel (j : ℕ) : g (reducedRel U a (p, s, j)) = f ((delta p.val)^[j] ((p.val : MvPolynomial _ P)*u 0-b)) :=
    modified_relation U p s j f hfh
  have hd : ∀ z ∈ C'.range, delta p.val z ∈ C'.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (U.freeCoeff_isDeltaMap p).map_delta y⟩
  have hu (i : ℕ) : delta p.val (u i) = u (i+1) := U.freeDelta_X p s i
  have hK : ∀ z ∈ C'.range, f z ∈ K := by
    rintro _ ⟨y, rfl⟩
    exact (fC y).symm ▸ hb y
  have hU (i : ℕ) (hi : i<n) : f (u i) ∈ K := (fX i).symm ▸ hlo i hi
  constructor
  · obtain ⟨z, hz, he⟩ := jet_relation_lower C'.range hd u hu (C'.mem_range_self _) n (b := b)
    exact ⟨f z, jetLow_image f C'.range u n K hK hU hz, by rw [hrel, he, map_add, map_mul, map_natCast, fX]⟩
  · intro hpL
    rw [hrel, ← fX]
    exact jet_relation_monic C'.range hd u hu (C'.mem_range_self _) f hpL n K hK hU (c := b)

private theorem reducedRel_zero {A : Type*} [CommRing A] (U : Setup P R) (a : P →+* A)
    (ha : a (algebraMap S P h) = 0) (p : Nat.Primes) (hpA : (p.val : A) = 0) (s : U.indices) :
    reducedRel U a (p, s, 0) = -(C (a (U.x s)) ^ p.val) := by
  let := U.toAmbient.deltaRing p
  have he := qInt_special (a.comp (algebraMap S P)) ha p.val
  change a (algebraMap S P (qInt p.val)) = _ at he
  have hφ : a (U.lambda.adams p.val (U.x s)) = a (U.x s) ^ p.val := by
    rw [← U.toAmbient.frobenius_deltaRing, frobenius_apply, map_add, map_mul, map_pow, map_natCast, hpA, zero_mul, add_zero]
  change MvPolynomial.map a (rename _ (C _ * X _ - C _)) = _
  simp only [map_sub, map_mul, rename_C, rename_X, map_C, map_X, he, hpA, map_zero, zero_mul, zero_sub, hφ, map_pow]
end

section
open MvPolynomial
variable {D : Set ℕ}
-- The pairing is increasing in the equation index at order zero and in the
-- operation order for each fixed equation. Every finite support fits in a prefix.
private def relationRank (j : Nat.Primes × D × ℕ) : ℕ :=
  Nat.pair j.1.val (Nat.pair j.2.1.val j.2.2)

private theorem relationRank_injective : Function.Injective (relationRank (D := D)) := by
  rintro ⟨p, s, i⟩ ⟨l, t, j⟩ h
  have he := Nat.pair_eq_pair.mp h
  have he' := Nat.pair_eq_pair.mp he.2
  exact Prod.ext (Subtype.ext he.1) (Prod.ext (Subtype.ext he'.1) he'.2)

private theorem relationRank_lt (p : Nat.Primes) (s : D) {i j : ℕ} (h : i < j) :
    relationRank (p, s, i) < relationRank (p, s, j) :=
  Nat.pair_lt_pair_right _ (Nat.pair_lt_pair_right _ h)

private theorem probe_coeff {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} [DecidableEq ι]
    (q : MvPolynomial ι A →+* B) (k : ι) (a : A) :
    variableProbe q k (C a) ∈ (Polynomial.C : B →+* _).range :=
  ⟨q (C a), by rw [variableProbe, eval₂Hom_C]; rfl⟩

private theorem probe_variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} [DecidableEq ι]
    (q : MvPolynomial ι A →+* B) {i k : ι} (h : i ≠ k) :
    variableProbe q k (X i) ∈ (Polynomial.C : B →+* _).range :=
  ⟨q (X i), by rw [variableProbe, eval₂Hom_X', ite_eq_right_iff.mpr (fun h' => (h h').elim)]⟩

private theorem probe_self {A B : Type*} [CommRing A] [CommRing B] {ι : Type*} [DecidableEq ι]
    (q : MvPolynomial ι A →+* B) (k : ι) : variableProbe q k (X k) = Polynomial.X :=
  by simp only [variableProbe, eval₂Hom_X', ↓reduceIte]

/-- For a polynomial presentation, move one variable to an indeterminate
over the quotient. If this preserves the relations and the tested element
becomes regular, the element was regular in the quotient. -/
theorem isRegular_of_variable_probe {A ι : Type*} [CommRing A]
    (I : Ideal (MvPolynomial ι A)) (k : ι) (r : MvPolynomial ι A)
    (h :
      let T := MvPolynomial ι A ⧸ I
      let q := Ideal.Quotient.mk I
      ∀ g : MvPolynomial ι A →+* Polynomial T,
        (∀ a, g (C a) = Polynomial.C (q (C a))) →
        (∀ i, i ≠ k → g (X i) ∈ (Polynomial.C : T →+* _).range) →
        g (X k) = Polynomial.X →
        (∀ z, Polynomial.eval (q (X k)) (g z) = q z) →
        I ≤ RingHom.ker g ∧ IsRegular (g r)) :
    IsRegular (Ideal.Quotient.mk I r) := by
  classical
  let q := Ideal.Quotient.mk I
  obtain ⟨hk, hr⟩ := h (variableProbe q k)
    (fun a => by rw [variableProbe, eval₂Hom_C]; rfl)
    (fun _ hi => probe_variable q hi) (probe_self q k) (RingHom.congr_fun (probe_eval q k))
  exact regular_quotient_of_probe I k r (fun _ hz => hk hz) hr

private theorem previous_probe_constant {A B : Type*} [CommRing A] [CommRing B]
    (U : Setup P R) (a : P →+* A) (ha : a (algebraMap S P h) = 0)
    (q : MvPolynomial (Nat.Primes × U.indices × ℕ) A →+* B)
    (j k : Nat.Primes × U.indices × ℕ)
    (hlow : ∀ i < j.2.2, (j.1, j.2.1, i) ≠ k)
    (htop : j ≠ k ∨ (j.1.val : B) = 0) :
    variableProbe q k (reducedRel U a j) ∈ (Polynomial.C : B →+* _).range := by
  let K := (Polynomial.C : B →+* _).range
  let g := variableProbe q k
  obtain ⟨b, hb, he⟩ := (relation_shapes U a ha g j.1 j.2.1 j.2.2 K
    (fun y => probe_coeff q k (a y)) (fun i hi => probe_variable q (hlow i hi))).1
  change g (reducedRel U a j) ∈ K
  rw [he]
  apply K.add_mem _ hb
  rcases htop with hh|hh
  · exact K.mul_mem (natCast_mem _ _) (probe_variable q hh)
  · rw [← map_natCast (Polynomial.C : B →+* _) j.1.val, hh, map_zero, zero_mul]
    exact K.zero_mem

private theorem new_linear_relation {A : Type*} [CommRing A] (U : Setup P R)
    (a : P →+* A) (ha : a (algebraMap S P h) = 0)
    (j : Nat.Primes × U.indices × ℕ) (F : Set (Nat.Primes × U.indices × ℕ))
    (hlo : ∀ i ∈ F, ∀ m ≤ i.2.2, (i.1, i.2.1, m) ≠ j) :
    let f := reducedRel U a
    let I := Ideal.span (f '' F)
    IsRegular (j.1.val : MvPolynomial _ A ⧸ I) → IsRegular (Ideal.Quotient.mk I (f j)) := by
  intro f I hu
  let q := Ideal.Quotient.mk I
  let T := MvPolynomial (Nat.Primes × U.indices × ℕ) A ⧸ I
  let K := (Polynomial.C : T →+* _).range
  let g := variableProbe q j
  apply regular_quotient_of_probe I j
  · apply probe_kills_span f F j
    intro i hi
    exact previous_probe_constant U a ha q i j (fun _ hm => hlo i hi _ hm.le)
      (Or.inl (hlo i hi i.2.2 le_rfl))
  · obtain ⟨b, ⟨c, hc⟩, he⟩ := (relation_shapes U a ha g j.1 j.2.1 j.2.2 K
      (fun y => probe_coeff q j _) (fun i hi => probe_variable q
        (fun h => (Nat.ne_of_lt hi) (congrArg (fun t : Nat.Primes × U.indices × ℕ => t.2.2) h)))).1
    change IsRegular (g (reducedRel U a j))
    rw [he, show g (X (j.1, j.2.1, j.2.2)) = Polynomial.X from probe_self q j, ← hc,
      ← map_natCast (Polynomial.C : T →+* Polynomial T) j.1.val]
    exact linear_regular hu

private theorem new_monic_relation {A : Type*} [CommRing A] (U : Setup P R)
    (a : P →+* A) (ha : a (algebraMap S P h) = 0) (p : Nat.Primes) (hpA : (p.val:A)=0)
    (s : U.indices) (n : ℕ) (F : Set (Nat.Primes × U.indices × ℕ))
    (hprev : ∀ j ∈ F, ∀ i < j.2.2, (j.1, j.2.1, i) ≠ (p, s, n)) :
    let f := reducedRel U a
    let I := Ideal.span (f '' F)
    IsRegular (Ideal.Quotient.mk I (f (p, s, n+1))) := by
  intro f I
  let q := Ideal.Quotient.mk I
  let T := MvPolynomial (Nat.Primes × U.indices × ℕ) A ⧸ I
  let K := (Polynomial.C : T →+* _).range
  let k := (p, s, n)
  let g := variableProbe q k
  have hpT : (p.val:T) = 0 := by
    rw [← map_natCast q, ← map_natCast (C : A →+* MvPolynomial _ A), hpA, map_zero, map_zero]
  apply regular_quotient_of_probe I k
  · apply probe_kills_span f F k
    intro j hj
    apply previous_probe_constant U a ha q j k (hprev j hj)
    by_cases he : j = k
    · exact Or.inr (he ▸ hpT)
    · exact Or.inl he
  · obtain ⟨b, ⟨c, hc⟩, d, ⟨e, he⟩, h⟩ := (relation_shapes U a ha g p s n K
      (fun y => probe_coeff q k _) (fun i hi => probe_variable q
        (fun h => (Nat.ne_of_lt hi) (congrArg (fun j : Nat.Primes × U.indices × ℕ => j.2.2) h)))).2
      (by rw [← map_natCast (Polynomial.C : T →+* Polynomial T), hpT, map_zero])
    change IsRegular (g (reducedRel U a (p, s, n+1)))
    rw [h, show g (X (p, s, n)) = Polynomial.X from probe_self q k, ← hc, ← he]
    exact monic_with_affine_tail p.val p.property.one_lt c e
end

section
open MvPolynomial
private theorem build_prefix {ι : Type*} (rank : ι → ℕ) (hr : Function.Injective rank)
    (seed : Set ι) (d : ℕ) (Q : Set ι → Prop) (h0 : Q seed)
    (hs : ∀ m < d, ∀ j : ι, rank j = m → j ∉ seed →
      Q (seed ∪ {i | rank i < m}) → Q (insert j (seed ∪ {i | rank i < m}))) :
    Q (seed ∪ {i | rank i < d}) := by
  suffices h : ∀ m ≤ d, Q (seed ∪ {i | rank i < m}) from h _ le_rfl
  intro m
  induction m with
  | zero => simpa using fun _ : 0 ≤ d => h0
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    by_cases he : ∃ j, rank j = m ∧ j ∉ seed
    · obtain ⟨j, hj, hj'⟩ := he
      have eq : seed ∪ {i | rank i < m+1} = insert j (seed ∪ {i | rank i < m}) := by
        ext i
        change (i ∈ seed ∨ rank i < m+1) ↔ i=j ∨ i∈seed ∨ rank i<m
        constructor
        · rintro (hi|hi)
          · exact Or.inr (Or.inl hi)
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
            · exact Or.inr (Or.inr h')
            · exact Or.inl (hr (h'.trans hj.symm))
        · rintro (rfl|hi|hi)
          · exact Or.inr (hj ▸ Nat.lt_succ_self _)
          · exact Or.inl hi
          · exact Or.inr (Nat.lt_succ_of_lt hi)
      exact eq ▸ hs m (by omega) j hj hj' h
    · have eq : seed ∪ {i | rank i < m+1} = seed ∪ {i | rank i < m} := by
        ext i
        change (i∈seed ∨ rank i<m+1) ↔ i∈seed ∨ rank i<m
        by_cases hi : i ∈ seed
        · simp [hi]
        · have hn : rank i ≠ m := fun hh => he ⟨i, hh, hi⟩
          simp only [hi, false_or]; omega
      exact eq ▸ h

private theorem zero_prefix (U : Setup P R) (p : Nat.Primes) (d : ℕ) :
    ∃ n : ℕ, (∀ i : Fin n, i.val ∈ U.indices) ∧
      ∀ s : U.indices, relationRank (p, s, 0) < d ↔ s.val < n := by
  classical
  let good (i : ℕ) := ∃ hi : i ∈ U.indices, relationRank (p, ⟨i, hi⟩, 0) < d
  have down {i j : ℕ} (hij : i < j) (hj : good j) : good i := by
    obtain ⟨hm, hr⟩ := hj
    exact ⟨U.lower hij.le hm, (Nat.pair_lt_pair_right _ (Nat.pair_lt_pair_left 0 hij)).trans hr⟩
  have miss : ∃ i, ¬ good i := by
    refine ⟨d, ?_⟩
    rintro ⟨hm, hr⟩
    exact (Nat.not_lt_of_ge ((Nat.left_le_pair d 0).trans (Nat.right_le_pair p.val _))) hr
  refine ⟨Nat.find miss, fun i => (not_not.mp (Nat.find_min miss i.isLt)).choose, ?_⟩
  intro s
  constructor
  · intro hh
    by_contra hn
    have hg : good s.val := ⟨s.property, hh⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hn) with hl|he
    · exact Nat.find_spec miss (down hl hg)
    · exact Nat.find_spec miss (he ▸ hg)
  · intro hh
    exact (not_not.mp (Nat.find_min miss hh)).choose_spec

private theorem h1_singleton {A : Type*} [CommRing A] (a : A) (ha : IsRegular a) :
    Koszul.IsH1Regular (fun _ : Fin 1 => a) := by
  apply (Koszul.isH1Regular_iff_forall _).mpr
  intro c hc
  have hz : c 0 * a = 0 := by simpa only [Fin.sum_univ_one] using hc
  have he : c = 0 := funext fun i => by
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact ha.right (hz.trans (zero_mul a).symm)
  rw [he]
  exact Submodule.zero_mem _

private theorem span_append_one {A : Type*} [CommRing A] {n : ℕ} (f : Fin n → A) (a : A) :
    Ideal.span (Set.range (Fin.append f (fun _ : Fin 1 => a))) =
      Ideal.span (Set.range f) ⊔ Ideal.span {a} := by
  rw [← Ideal.span_union]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j, (Fin.append_left ..).symm⟩
    · exact Or.inr (Fin.append_right ..)
  · rintro (⟨j, rfl⟩|hz)
    · exact ⟨Fin.castAdd 1 j, Fin.append_left ..⟩
    · exact ⟨Fin.natAdd n (0 : Fin 1), (Fin.append_right ..).trans (Set.mem_singleton_iff.mp hz).symm⟩

private theorem reducedRel_map {A B : Type*} [CommRing A] [CommRing B]
    (U : Setup P R) (a : P →+* A) (b : A →+* B) (j : Nat.Primes × U.indices × ℕ) :
    map b (reducedRel U a j) = reducedRel U (b.comp a) j :=
  map_map _ _ _

/-- On reduction modulo p, put the order-zero p-relations first. Their coefficients
form a Koszul-regular family of p-th powers. Append the remaining relations using
monicity for p and linear elimination for every other prime. -/
private theorem prime_prefix_generators {A : Type u} [CommRing A] (U : Setup P R)
    (a : P →+* A) (ha : a (algebraMap S P h) = 0) (p : Nat.Primes) (d : ℕ)
    (hcoeff : ∀ n (hn : ∀ i : Fin n, i.val ∈ U.indices),
      Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (a (U.x ⟨i.val, hn i⟩)))) :
    let W := MvPolynomial (Nat.Primes × U.indices × ℕ) A
    let π := map (σ := Nat.Primes × U.indices × ℕ) (Ideal.Quotient.mk (Ideal.span {(p.val : A)}))
    ∃ (n : ℕ) (f : Fin n → W), Ideal.span (Set.range f) = Ideal.span (reducedRel U a '' {i | relationRank i < d}) ∧
      Koszul.IsH1Regular (π ∘ f) := by
  classical
  let A' := A ⧸ Ideal.span {(p.val : A)}
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
  let π := map (σ := Nat.Primes × U.indices × ℕ) q
  let a' := q.comp a
  have ha' : a' (algebraMap S P h) = 0 := by rw [RingHom.comp_apply, ha, map_zero]
  have hp' : (p.val:A') = 0 := by rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  let r := reducedRel U a
  let r' := reducedRel U a'
  have hπ (j) : π (r j) = r' j := reducedRel_map U a q j
  let W := MvPolynomial (Nat.Primes × U.indices × ℕ) A
  let D₀ : Set (Nat.Primes × U.indices × ℕ) := {j | j.1 = p ∧ j.2.2 = 0 ∧ relationRank j < d}
  let Q (F : Set (Nat.Primes × U.indices × ℕ)) := ∃ (n : ℕ) (f : Fin n → W),
    Ideal.span (Set.range f) = Ideal.span (r '' F) ∧ Koszul.IsH1Regular (π ∘ f)
  have hbase : Q D₀ := by
    obtain ⟨n, hn, hbound⟩ := zero_prefix U p d
    let j (i : Fin n) := (p, (⟨i.val, hn i⟩ : U.indices), 0)
    have hj : Set.range j = D₀ := by
      ext k
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨rfl, rfl, (hbound _).mpr i.isLt⟩
      · rcases k with ⟨l, s, m⟩
        rintro ⟨rfl, rfl, hi⟩
        exact ⟨⟨s.val, (hbound s).mp hi⟩, rfl⟩
    let f (i : Fin n) := -r (j i)
    refine ⟨n, f, ?_, ?_⟩
    · rw [← hj, ← Set.range_comp]
      apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ ⟨i, rfl⟩
      · exact (Ideal.span (Set.range (r ∘ j))).neg_mem (Ideal.subset_span ⟨i, rfl⟩)
      · change r (j i) ∈ Ideal.span (Set.range f)
        exact (Submodule.neg_mem_iff _).mp (Ideal.subset_span ⟨i, rfl⟩)
    · let x := fun i : Fin n => a' (U.x ⟨i.val, hn i⟩)
      have hx := PrimePowerPresentation.reg_powers x (hcoeff n hn) p.val p.property.pos
      have hy := (Koszul.isKoszulRegular_map_of_flat («S» := MvPolynomial (Nat.Primes × U.indices × ℕ) A')
        (fun i => x i ^ p.val) hx).isH1Regular
      convert hy using 1
      funext i
      change π (-r (j i)) = C (x i^p.val)
      rw [map_neg, hπ, show r' (j i) = -(C (x i)^p.val) from reducedRel_zero U a' ha' p hp' _, neg_neg, map_pow]
  have hstep (m : ℕ) (hm : m < d) (j : Nat.Primes × U.indices × ℕ) (hj : relationRank j = m)
      (hj' : j ∉ D₀) (hQ : Q (D₀ ∪ {i | relationRank i < m})) :
      Q (insert j (D₀ ∪ {i | relationRank i < m})) := by
    let F := D₀ ∪ {i | relationRank i < m}
    obtain ⟨n, f, hf, h1⟩ := hQ
    let I := Ideal.span (r' '' F)
    have hI : Ideal.span (Set.range (π ∘ f)) = I := by
      rw [Set.range_comp, ← Ideal.map_span, hf, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun i _ => hπ i)
    have hr : IsRegular (Ideal.Quotient.mk I (r' j)) := by
      rcases j with ⟨l, s, t⟩
      by_cases hl : l = p
      · subst l
        cases t with
        | zero => exact False.elim (hj' ⟨rfl, rfl, hj ▸ hm⟩)
        | succ t =>
          apply new_monic_relation U a' ha' p hp' s t F
          rintro ⟨l, y, b⟩ (hi|hi) e he hEq
          · have hb : b = 0 := hi.2.1
            change e < b at he
            omega
          · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq |>.imp_right Prod.mk.inj
            have hh : relationRank (l, y, b) < m := hi
            have hle : relationRank (l, y, e+1) ≤ relationRank (l, y, b) :=
              (show StrictMono (fun n => relationRank (l, y, n)) from fun _ _ => relationRank_lt l y).monotone (Nat.succ_le_of_lt he)
            exact (Nat.not_lt_of_ge (hj ▸ hle)) hh
      · apply new_linear_relation U a' ha' (l, s, t) F ?_
        · let T := MvPolynomial (Nat.Primes × U.indices × ℕ) A' ⧸ I
          let coeff := (Ideal.Quotient.mk I).comp (C : A' →+* MvPolynomial _ A')
          have hpt : (p.val:T) = 0 := by rw [← map_natCast coeff, hp', map_zero]
          let k := ZMod.castHom (show ringChar T ∣ p.val from ringChar.dvd hpt) T
          have hu := ((ZMod.isUnit_iff_coprime l.val p.val).mpr ((Nat.coprime_primes l.property p.property).mpr
            (fun he => hl (Subtype.ext he)))).map k
          simpa only [map_natCast] using hu.isRegular
        · rintro ⟨b, y, v⟩ (hi|hi) k hk hEq
          · exact hl ((congrArg Prod.fst hEq).symm.trans hi.1)
          · have hle := (show StrictMono (fun n => relationRank (b, y, n)) from fun _ _ => relationRank_lt b y).monotone hk
            have hr := congrArg relationRank hEq
            have hh : relationRank (b, y, v) < m := hi
            exact (Nat.not_lt_of_ge ((hr.trans hj) ▸ hle)) hh
    let f' := Fin.append f (fun _ : Fin 1 => r j)
    refine ⟨n+1, f', ?_, ?_⟩
    · rw [span_append_one, hf, Set.image_insert_eq, Ideal.span_insert, sup_comm]
    · have he : π ∘ f' = Fin.append (π ∘ f) (fun _ : Fin 1 => π (r j)) := by
        funext i
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp only [Function.comp_def, f', Fin.append_left, Fin.append_right]
      rw [he]
      apply Koszul.isH1Regular_append _ _ h1
      apply h1_singleton
      rw [hI, hπ]
      exact hr
  have H := build_prefix relationRank relationRank_injective D₀ d Q hbase hstep
  have he : D₀ ∪ {i | relationRank i < d} = {i | relationRank i < d} := Set.union_eq_right.mpr fun _ hi => hi.2.2
  exact he ▸ H
end

section
open MvPolynomial
private theorem polynomial_quotient_coefficients {A : Type*} [CommRing A] {ι : Type*}
    (I : Ideal A) (t : MvPolynomial ι A) (hI : I.map C = Ideal.span {t}) :
    ∃ e : MvPolynomial ι (A ⧸ I) ≃+* (MvPolynomial ι A ⧸ Ideal.span {t}),
      ∀ y, e (map (Ideal.Quotient.mk I) y) = Ideal.Quotient.mk _ y := by
  let E := quotientEquivQuotientMvPolynomial (σ := ι) I
  have he : E.toRingEquiv.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk I)) =
      Ideal.Quotient.mk (I.map C) := by
    apply ringHom_ext
    · intro y
      change E (map _ (C y)) = _
      rw [map_C]
      exact eval₂Hom_C ..
    · intro i
      change E (map _ (X i)) = _
      rw [map_X]
      exact eval₂Hom_X' ..
  refine ⟨E.toRingEquiv.trans (Ideal.quotEquivOfEq hI), fun y => ?_⟩
  exact (congrArg (Ideal.quotEquivOfEq hI) (RingHom.congr_fun he y)).trans (Ideal.quotEquivOfEq_mk hI y)

private theorem p_regular_prefix {A : Type u} [CommRing A] (U : Setup P R)
    (a : P →+* A) (ha : a (algebraMap S P h) = 0) (p : Nat.Primes) (d : ℕ)
    (hpA : IsRegular (p.val : A)) (hcoeff : ∀ n (hn : ∀ i : Fin n, i.val ∈ U.indices),
      Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (a (U.x ⟨i.val, hn i⟩)))) :
    let W := MvPolynomial (Nat.Primes × U.indices × ℕ) A
    let I := Ideal.span (reducedRel U a '' {j | relationRank j < d})
    IsRegular (p.val : W ⧸ I) := by
  let W := MvPolynomial (Nat.Primes × U.indices × ℕ) A
  let I := Ideal.span (reducedRel U a '' {j | relationRank j < d})
  let J := Ideal.span {(p.val:A)}
  obtain ⟨fN, f, hf, hh⟩ := prime_prefix_generators U a ha p d hcoeff
  obtain ⟨e, he⟩ := polynomial_quotient_coefficients (ι := Nat.Primes × U.indices × ℕ) J (p.val:W)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  have hH := isH1Regular_map_ringEquiv e _ hh
  have hH' : Koszul.IsH1Regular (fun i => Ideal.Quotient.mk (Ideal.span {(p.val:W)}) (f i)) := by
    convert hH using 1
    exact funext fun i => (he (f i)).symm
  have hr : IsRegular (p.val : W) := by rw [← map_natCast (C : A →+* W), C_apply]; exact hpA.monomial
  apply isLeftRegular_iff_isRegular.mp
  change IsSMulRegular (W ⧸ I) (p.val:W)
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem I (p.val:W)).mpr
  intro z hz
  change _ ∈ Ideal.span _ at hz ⊢
  rw [← hf] at hz ⊢
  exact PrimePowerPresentation.cancel_mod_span hr f hH' hz

/-- In the preceding quotient the prime multiplying the newest variable is
regular. A linear polynomial with that leading coefficient is regular as well. -/
private theorem finite_special_regular {A : Type u} [CommRing A] (U : Setup P R)
    (a : P →+* A) (ha : a (algebraMap S P h) = 0) (d : ℕ)
    (hpA : ∀ p : Nat.Primes, IsRegular (p.val:A)) (hcoeff : ∀ (p : Nat.Primes) n
      (hn : ∀ i : Fin n, i.val ∈ U.indices), Koszul.IsKoszulRegular
      (fun i => Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (a (U.x ⟨i.val, hn i⟩)))) :
    let W := MvPolynomial (Nat.Primes × U.indices × ℕ) A
    ∃ fs : List (Nat.Primes × U.indices × ℕ), {k | k ∈ fs} = {k | relationRank k < d} ∧
      RingTheory.Sequence.IsWeaklyRegular W (fs.map (reducedRel U a)) := by
  let W := MvPolynomial (Nat.Primes × U.indices × ℕ) A
  let r := reducedRel U a
  let Q (F : Set (Nat.Primes × U.indices × ℕ)) := ∃ fs : List (Nat.Primes × U.indices × ℕ),
    {k | k ∈ fs} = F ∧ RingTheory.Sequence.IsWeaklyRegular W (fs.map r)
  have h0 : Q ∅ := ⟨[], by ext; simp, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  have hstep (m : ℕ) (hm : m < d) (j : Nat.Primes × U.indices × ℕ) (hj : relationRank j = m)
      (_ : j ∉ (∅ : Set _)) (hQ : Q (∅ ∪ {i | relationRank i < m})) :
      Q (insert j (∅ ∪ {i | relationRank i < m})) := by
    rw [Set.empty_union] at hQ ⊢
    obtain ⟨fs, hfs, hreg⟩ := hQ
    let F := {i : Nat.Primes × U.indices × ℕ | relationRank i < m}
    have hp := p_regular_prefix U a ha j.1 m (hpA _) (hcoeff _)
    have hr := new_linear_relation U a ha j F (fun i hi k hk he => by
      have hle := (show StrictMono (fun n => relationRank (i.1, i.2.1, n)) from fun _ _ h => relationRank_lt i.1 i.2.1 h).monotone hk
      have he' := congrArg relationRank he
      change relationRank i < m at hi
      exact (Nat.not_lt_of_ge ((he'.trans hj) ▸ hle)) hi) hp
    have heq : Ideal.ofList (fs.map r) = Ideal.span (r '' F) := by
      apply congrArg Ideal.span
      change _ = r '' {i | relationRank i < m}
      rw [← hfs]
      ext y
      simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    refine ⟨fs ++ [j], ?_, ?_⟩
    · rw [← hfs]
      ext k
      simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff]
      exact or_comm
    · rw [List.map_append, List.map_singleton, RingTheory.Sequence.isWeaklyRegular_append_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      refine ⟨hreg, ?_⟩
      rw [Ideal.smul_eq_mul, Ideal.mul_top, heq]
      exact hr.left
  have h := build_prefix relationRank relationRank_injective ∅ d Q h0 hstep
  rwa [Set.empty_union] at h

private theorem prefix_bound {A ι : Type*} (rank : ι → ℕ) (f : ι → A)
    (F : Finset A) (hF : (F : Set A) ⊆ Set.range f) :
    ∃ d : ℕ, (F : Set A) ⊆ f '' {i | rank i < d} := by
  classical
  choose i hi using fun z : F => hF z.property
  refine ⟨F.attach.sup (fun z => rank (i z)) + 1, ?_⟩
  intro z hz
  let a : F := ⟨z, hz⟩
  exact ⟨i a, Nat.lt_succ_of_le (Finset.le_sup (f := fun z => rank (i z)) (F.mem_attach a)), hi a⟩

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Every finite set of equations is contained
in a list regular modulo h, so h cancels in the joint presentation. -/
theorem joint_presentation_h_regular (U : Setup P R) :
    let W := MvPolynomial (Nat.Primes × U.indices × ℕ) P
    let t : W := C (algebraMap S P h)
    Function.Injective (Ideal.Quotient.mk (Ideal.span (Set.range (allRelations U))) t * ·) := by
  let W := MvPolynomial (Nat.Primes × U.indices × ℕ) P
  let t : W := C (algebraMap S P h)
  have : Module.Flat S P := U.flat
  have ht₀ : IsRegular h := IsRegular.of_ne_zero (by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
  have htP := Module.Flat.isSMulRegular_of_isRegular (M := P) ht₀
  have ht : Function.Injective (t * ·) := by
    have hr : IsRegular (algebraMap S P h) := isLeftRegular_iff_isRegular.mp
      (by simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using htP)
    exact hr.monomial.left
  apply regular_span_of_prefixes ht
  let t₀ := algebraMap S P h
  let J := level (algebraMap P (CommAlgCat.of P P) t₀) 1
  let A := trunc (CommAlgCat.of P P) 1
  let a : P →+* A := algebraMap P A
  have hJ : J = Ideal.span {t₀} := by dsimp only [J]; rw [level, pow_one, Algebra.algebraMap_self_apply]
  have ha : a t₀ = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr
    rw [hJ]
    exact Ideal.mem_span_singleton_self _
  have : Module.Flat ℤ A := special_coefficient_flat U
  have hr (p : Nat.Primes) : IsRegular (p.val:A) := by
    apply isLeftRegular_iff_isRegular.mp
    have h := Module.Flat.isSMulRegular_of_isRegular (M := A)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℤ) ≠ 0))
    simpa only [IsLeftRegular, IsSMulRegular, zsmul_eq_mul, Int.cast_natCast] using h
  let f := allRelations U
  obtain ⟨e, he⟩ := polynomial_quotient_coefficients J (C t₀ : W)
    (by rw [hJ, Ideal.map_span, Set.image_singleton])
  intro F hF
  obtain ⟨d, hd⟩ := prefix_bound relationRank f F hF
  obtain ⟨fs, hfs, hreg⟩ := finite_special_regular U a ha d hr (U.koszul_mod_h_prime)
  refine ⟨fs.map f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := hd hz
    exact List.mem_map.mpr ⟨j, show j ∈ ({k | k ∈ fs} : Set _) from hfs ▸ hj, rfl⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨j, rfl⟩
  · have hh := (Koszul.isWeaklyRegular_ringEquiv e (fs.map (reducedRel U a))).mp hreg
    simp only [List.map_map] at hh ⊢
    convert hh using 1
    apply List.map_congr_left
    intro j _
    exact (he (f j)).symm
end

end Masullo.ADII
