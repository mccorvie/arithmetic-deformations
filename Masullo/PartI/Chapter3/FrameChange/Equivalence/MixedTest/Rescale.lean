module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Ambient
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.DeltaRing.Subring
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Complete, Part I, Chapter 3.

ADII Lemma 9.5.1, pp. 29–30, Complete I.3.5.7.1, pp. 112–113.

An auxiliary rescaled test. Work inside P[1/p][t] and close the integral
algebra under x ↦ x^p/p on the ideal mapping to p times the target lattice.
This contains the ordinary diagonal ideal and t. This choice lets us bound
evaluation without computing a basis of the ordinary PD envelope. The
Frobenius substitution is φ(t) = t [p]_(1+pt). -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₀(" p "," R ")" => pc(p, R ⊗[ℤ] R)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

namespace MixedTest

section Arithmetic

variable {A : Type} [CommRing A]

/-- The integral quotient of the rescaled q-integer by p is 1 modulo t. -/
private theorem qInteger_factor (p : ℕ) (t : A) :
    ∃ u : A, QCrys.qInteger (1 + p * t) p = p * (1 + t * u) := by
  let q := 1 + p * t
  refine ⟨∑ j ∈ Finset.range p, QCrys.qInteger q j, ?_⟩
  have he (j : ℕ) : q ^ j = 1 + p * (t * QCrys.qInteger q j) := by
    have hq : q - 1 = p * t := add_sub_cancel_left _ _
    have h := QCrys.qInteger_mul_sub_one q j
    rw [hq] at h
    linear_combination -h
  change QCrys.qInteger q p = _
  rw [QCrys.qInteger_eq_sum]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add]

private theorem pow_divided (p : ℕ) [Fact p.Prime] (x : A) :
    ∃ y : A, (p * x) ^ p = p * (p * y) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  refine ⟨(p : A) ^ r * x ^ p, ?_⟩
  rw [mul_pow, show (p : A) ^ p = (p : A) ^ 2 * (p : A) ^ r by
    rw [← pow_add, ← hr], pow_two]
  simp only [mul_assoc]

private theorem factor_unit [IsAdicComplete (pI(p, A)) A] {t : A}
    (ht : (p : A) ∣ t ^ p) (u : A) : IsUnit (1 + t * u) := by
  have hj : t ∈ Ring.jacobson A := by
    have hr : (Ring.jacobson A).IsRadical := by
      rw [← Ideal.jacobson_bot]
      exact Ideal.isRadical_jacobson _
    exact hr ⟨p, IsAdicComplete.le_jacobson (pI(p, A)) (Ideal.mem_span_singleton.mpr ht)⟩
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ hj

private theorem gamma_mem [DeltaRing p A] (J : Ideal A) (hp : IsRegular (p : A))
    {t u q : A} (ht : t ∈ J) (hu : IsUnit (1 + t * u))
    (hq : QCrys.qInteger q p = p * (1 + t * u)) (hr : IsRegular (QCrys.qInteger q p))
    {x : A} (hx : x ∈ J) (hy : ∃ y ∈ J, x ^ p = p * y) :
    x ∈ QCrys.gammaIdeal hr J := by
  obtain ⟨y, hy, he⟩ := hy
  have hpre : x ∈ QCrys.frobeniusPreimageIdeal p q := by
    rw [QCrys.mem_frobeniusPreimageIdeal, DeltaRing.frobenius_apply, he, hq, ← mul_add]
    exact mul_dvd_mul (dvd_refl _) (hu.dvd)
  refine (QCrys.mem_gammaIdeal hr).mpr ⟨hx, hpre, ?_⟩
  have h := QCrys.pAnalog_mul_gamma hpre
  rw [hq, DeltaRing.frobenius_apply, he, ← mul_add, mul_assoc] at h
  have hh := hp.left h
  change (1 + t * u) * (QCrys.gamma p q x + DeltaRing.delta p x) = y + DeltaRing.delta p x at hh
  rw [add_mul, one_mul, add_right_comm, add_left_inj] at hh
  rw [eq_sub_of_add_eq hh]
  exact J.sub_mem hy (J.mul_mem_right _ (J.mul_mem_right _ ht))

end Arithmetic

section Completion

variable {D B : Type} [CommRing D] [DeltaRing p D] [CommRing B]

private theorem completeTest (hp : IsRegular (p : D)) (J : Ideal D)
    (hJ : ∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y)
    {t : D} (ht : t ∈ J) (hq : DeltaRing.delta p (1 + p * t) = 0)
    [IsAdicComplete (pI(p, B)) B] (v : D →+* B) :
    ∃ (T : PDTest p) (j : D →+* T.B) (g : T.B →+* B),
      DeltaRing.IsDeltaMap p j ∧ J ≤ T.J.comap j ∧ g.comp j = v ∧
      T.q = j (1 + p * t) := by
  let A := pc(p, D)
  let j := algebraMap D A
  let : DeltaRing p A := DeltaRing.adicCompletion (Ideal.mem_span_singleton_self (p : D))
  have hj : DeltaRing.IsDeltaMap p j :=
    ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap
      (Ideal.mem_span_singleton_self (p : D)) x).symm⟩
  have hpa := regular_p p hp
  have hc := complete_p p D
  let K := pI(p, A) ⊔ J.map j
  let q := j (1 + p * t)
  have hq' : q = 1 + p * j t := by rw [show q = j (1 + p * t) from rfl, map_add, map_mul, map_one, map_natCast]
  have hI : Ideal.span {(p : A), q - 1} = pI(p, A) := by
    rw [hq', add_sub_cancel_left, Ideal.span_insert, sup_eq_left]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have hjt : j t ∈ K := Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ht)
  have ht' (x) (hx : x ∈ J) : ∃ y ∈ K, j x ^ p = p * y := by
    obtain ⟨y, hy, he⟩ := hJ x hx
    exact ⟨j y, Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hy), by
      rw [← map_pow, he, map_mul, map_natCast]⟩
  obtain ⟨u, hu⟩ := qInteger_factor p (j t)
  rw [← hq'] at hu
  have hunit := factor_unit (p := p) (t := j t)
    (by obtain ⟨z, _, hz⟩ := ht' t ht; exact ⟨z, hz⟩) u
  have hr : IsRegular (QCrys.qInteger q p) := hu.symm ▸ hpa.mul hunit.isRegular
  have hK : K ≤ QCrys.gammaIdeal hr K := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · have hpk : (p : A) ∈ K := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      apply gamma_mem K hpa hjt hunit hu hr hpk
      obtain ⟨z, hz⟩ := pow_divided p (1 : A)
      rw [mul_one] at hz
      exact ⟨_, K.mul_mem_right z hpk, hz⟩
    · intro x hx
      exact gamma_mem K hpa hjt hunit hu hr (Ideal.mem_sup_right (Ideal.mem_map_of_mem j hx))
        (ht' x hx)
  let T : PDTest p :=
    { B := A
      q := q
      J := K
      toric := (hj.map_delta _).symm.trans (by rw [hq, map_zero])
      base := by rw [hq', add_sub_cancel_left]; exact K.mul_mem_left _ hjt
      complete := hI.symm ▸ hc
      closed := by
        rw [hI]
        refine le_antisymm ((iInf_le _ 1).trans ?_) (le_iInf fun _ => le_sup_left)
        rw [pow_one]
        exact sup_le le_rfl le_sup_left
      preg := hpa
      regular := hr
      pre := hK.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal hr K)
      gamma := fun _ hx => ((QCrys.mem_gammaIdeal hr).mp (hK hx)).2.2 }
  have hm : (pI(p, D)).map v ≤ pI(p, B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨T, j, AdicCompletion.liftOfComplete v hm, hj,
    fun _ hx => Ideal.mem_sup_right (Ideal.mem_map_of_mem j hx),
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap v hm), rfl⟩

end Completion


section Rescaled

variable {P A B K : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing K]

/-- Integral subring in the rational ambient ring, closed under the p-th
divided power wherever the evaluation is divisible by p in the lattice. -/
private inductive Integral (p : ℕ) (i : P →+* A) (t : A) (η : A →+* K) (l : B →+* K) :
    A → Prop where
  | coeff (x : P) : Integral p i t η l (i x)
  | var : Integral p i t η l t
  | add {x y : A} : Integral p i t η l x → Integral p i t η l y → Integral p i t η l (x + y)
  | mul {x y : A} : Integral p i t η l x → Integral p i t η l y → Integral p i t η l (x * y)
  | div {x y : A} : Integral p i t η l x → (∃ z : B, η x = l (p * z)) →
      x ^ p = p * y → Integral p i t η l y

private def integralRing (p : ℕ) (i : P →+* A) (t : A) (η : A →+* K) (l : B →+* K) :
    Subring A where
  carrier := {x | Integral p i t η l x}
  zero_mem' := (map_zero i) ▸ Integral.coeff 0
  one_mem' := (map_one i) ▸ Integral.coeff 1
  add_mem' := Integral.add
  mul_mem' := Integral.mul
  neg_mem' := by
    intro x hx
    have hm : Integral p i t η l (i (-1) * x) := .mul (.coeff _) hx
    rwa [map_neg, map_one, neg_one_mul] at hm

private theorem div_eval (p : ℕ) [Fact p.Prime] {η : A →+* K} {l : B →+* K}
    (hp : IsUnit (p : K)) {x y : A} (hz : ∃ z : B, η x = l (p * z)) (he : x ^ p = p * y) :
    ∃ z : B, η y = l (p * z) := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨w, hw⟩ := pow_divided p z
  refine ⟨w, hp.mul_left_cancel ?_⟩
  calc
    _ = η (p * y) := by rw [map_mul, map_natCast]
    _ = l ((p * z) ^ p) := by rw [← he, map_pow, hz, map_pow]
    _ = _ := by rw [hw, map_mul, map_natCast]

private theorem eval_mem (i : P →+* A) (t : A) (η : A →+* K) (l : B →+* K)
    (hp : IsUnit (p : K)) (hi : ∀ x, η (i x) ∈ l.range) (ht : η t ∈ l.range)
    {x : A} (hx : Integral p i t η l x) : η x ∈ l.range := by
  induction hx with
  | coeff x => exact hi x
  | var => exact ht
  | add _ _ ha hb => rw [map_add]; exact l.range.add_mem ha hb
  | mul _ _ ha hb => rw [map_mul]; exact l.range.mul_mem ha hb
  | div _ hz he _ =>
    obtain ⟨z, hz⟩ := div_eval p hp hz he
    exact ⟨_, hz.symm⟩

private theorem restrict_eval {D : Subring A} (η : A →+* K) (l : B →+* K)
    (hl : Function.Injective l) (he : ∀ x ∈ D, η x ∈ l.range) :
    ∃ v : D →+* B, ∀ x : D, l (v x) = η x := by
  choose f hf using fun x : D => RingHom.mem_range.mp (he x x.property)
  exact ⟨{ toFun := f
           map_one' := hl (by rw [hf, map_one]; exact map_one _)
           map_zero' := hl (by rw [hf, map_zero]; exact map_zero _)
           map_add' := fun x y => hl (by rw [hf, map_add l, hf, hf]; exact map_add η _ _)
           map_mul' := fun x y => hl (by rw [hf, map_mul l, hf, hf]; exact map_mul η _ _) }, hf⟩

private theorem correction_mem (D : Subring A) {x y : A} (hx : x ∈ D) (hy : y ∈ D) :
    DeltaRing.addCorrection p x y ∈ D := by
  rw [← show D.subtype (DeltaRing.addCorrection p (⟨x, hx⟩ : D) ⟨y, hy⟩) =
      DeltaRing.addCorrection p x y from DeltaRing.map_addCorrection _ _ _]
  exact Subtype.property _


private theorem divided_mem {i : P →+* A} {t : A} {η : A →+* K} {l : B →+* K}
    (hp : IsUnit (p : A)) {x : A} (hx : Integral p i t η l x)
    (hz : ∃ z : B, η x = l (p * z)) :
    ∃ y ∈ integralRing p i t η l, x ^ p = p * y := by
  obtain ⟨y, he⟩ := hp.dvd (a := x ^ p)
  exact ⟨y, Integral.div hx hz he, he⟩

private theorem divided_frob [DeltaRing p A] (D : Subring A) (hp : IsUnit (p : A))
    {x y : A} (he : x ^ p = p * y) (hy : y ∈ D) (hd : DeltaRing.delta p x ∈ D) :
    ∃ z ∈ D, DeltaRing.frobenius p A y = p * z := by
  have hx : DeltaRing.frobenius p A x = p * (y + DeltaRing.delta p x) := by
    rw [DeltaRing.frobenius_apply, he, mul_add]
  obtain ⟨z, hz⟩ := pow_divided p (⟨y + DeltaRing.delta p x, D.add_mem hy hd⟩ : D)
  have h := congrArg (DeltaRing.frobenius p A) he
  rw [map_pow, map_mul, map_natCast, hx] at h
  refine ⟨z, z.property, hp.mul_left_cancel (h.symm.trans ?_)⟩
  simpa only [map_pow, map_mul, map_natCast, Subring.coe_subtype, Subtype.coe_mk] using
    congrArg D.subtype hz

private theorem delta_mem [DeltaRing p P] [DeltaRing p A]
    (i : P →+* A) (t : A) (η : A →+* K) (l : B →+* K)
    (hp : IsUnit (p : A)) (hk : IsUnit (p : K)) (hi : DeltaRing.IsDeltaMap p i)
    (ht : DeltaRing.frobenius p A t = t * QCrys.qInteger (1 + p * t) p)
    (hz : ∃ z : B, η t = l (p * z)) :
    ∀ x ∈ integralRing p i t η l, DeltaRing.delta p x ∈ integralRing p i t η l := by
  let D := integralRing p i t η l
  have hδ {x : A} (hf : ∃ z ∈ D, DeltaRing.frobenius p A x = p * z)
      (hx : ∃ z ∈ D, x ^ p = p * z) : DeltaRing.delta p x ∈ D := by
    obtain ⟨u, hu, hf⟩ := hf
    obtain ⟨v, hv, hx⟩ := hx
    have he := DeltaRing.frobenius_sub_pow (p := p) x
    rw [hf, hx, ← mul_sub] at he
    rw [← hp.mul_left_cancel he]
    exact D.sub_mem hu hv
  intro x hx
  change Integral p i t η l x at hx
  induction hx with
  | coeff x =>
    rw [← hi.map_delta]
    exact Integral.coeff _
  | var =>
    apply hδ _ (divided_mem hp Integral.var hz)
    obtain ⟨u, hu⟩ := qInteger_factor p (⟨t, Integral.var⟩ : D)
    have he := congrArg D.subtype hu
    simp only [QCrys.map_qInteger, map_add, map_mul, map_one, map_natCast,
      Subring.coe_subtype] at he
    exact ⟨t * (1 + t * u), D.mul_mem Integral.var
      (D.add_mem D.one_mem (D.mul_mem Integral.var u.property)), by rw [ht, he, mul_left_comm]⟩
  | add hx hy dx dy =>
    rw [DeltaRing.delta_add]
    exact D.add_mem (D.add_mem dx dy) (correction_mem D hx hy)
  | mul hx hy dx dy =>
    rw [DeltaRing.delta_mul]
    exact D.add_mem (D.add_mem (D.mul_mem (D.pow_mem hx _) dy) (D.mul_mem (D.pow_mem hy _) dx))
      (D.mul_mem (D.mul_mem (natCast_mem D p) dx) dy)
  | div hx hz he dx =>
    have hy := Integral.div hx hz he
    exact hδ (divided_frob D hp he hy dx) (divided_mem hp hy (div_eval p hk hz he))

private theorem rescale_aux [DeltaRing p P] [DeltaRing p A] [IsAdicComplete (pI(p, B)) B]
    (i : P →+* A) (t : A) (η : A →+* K) (l : B →+* K) (a : P →+* B) (z : B)
    (hp : IsUnit (p : A)) (hk : IsUnit (p : K)) (hl : Function.Injective l)
    (hi : DeltaRing.IsDeltaMap p i)
    (ht : DeltaRing.frobenius p A t = t * QCrys.qInteger (1 + p * t) p)
    (hc : ∀ x, η (i x) = l (a x)) (hz : η t = l (p * z)) :
    ∃ (T : PDTest p) (f : P →+* T.B) (v : T.B →+* B),
      DeltaRing.IsDeltaMap p f ∧ (∀ x, a x ∈ pI(p, B) → f x ∈ T.J) ∧ v.comp f = a ∧
      v T.q = 1 + p * (p * z) := by
  let D := integralRing p i t η l
  let j := i.codRestrict D (fun x => Integral.coeff x)
  let s : D := ⟨t, Integral.var⟩
  have hd := delta_mem i t η l hp hk hi ht ⟨z, hz⟩
  let : DeltaRing p D := DeltaRing.subring D hd
  have hj : DeltaRing.IsDeltaMap p j := hi.codRestrict D hd _
  obtain ⟨u, hu⟩ := restrict_eval (D := D) η l hl (fun _ hx =>
    eval_mem i t η l hk (fun x => ⟨_, (hc x).symm⟩) ⟨_, hz.symm⟩ hx)
  let J := (pI(p, B)).comap u
  have hJ (x : D) (hx : x ∈ J) : ∃ y ∈ J, x ^ p = p * y := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (show u x ∈ pI(p, B) from hx)
    have hv : ∃ z : B, η (x : A) = l (p * z) := ⟨w, by rw [← hu, hw]⟩
    obtain ⟨y, hy, he⟩ := divided_mem hp (show Integral p i t η l x.val from x.property) hv
    obtain ⟨r, hr⟩ := div_eval p hk hv he
    refine ⟨⟨y, hy⟩, Ideal.mem_span_singleton.mpr ⟨r, hl ((hu _).trans hr)⟩, ?_⟩
    apply Subtype.ext
    simpa only [Subring.coe_pow, Subring.coe_mul, Subring.coe_natCast] using he
  have hps : IsRegular (p : D) := by
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro x y hxy
    apply Subtype.ext
    apply hp.mul_left_cancel
    simpa only [Subring.coe_mul, Subring.coe_natCast] using congrArg Subtype.val hxy
  have hq : DeltaRing.delta p (1 + p * s) = 0 := by
    apply Subtype.ext
    rw [DeltaRing.coe_delta_subring D hd, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast,
      Subring.coe_one, Subring.coe_zero]
    apply hp.mul_left_cancel
    rw [← DeltaRing.frobenius_sub_pow, mul_zero, sub_eq_zero, map_add, map_one, map_mul, map_natCast]
    change 1 + p * DeltaRing.frobenius p A t = (1 + p * t) ^ p
    rw [ht]
    have he := QCrys.qInteger_mul_sub_one (1 + p * t) p
    rw [add_sub_cancel_left] at he
    linear_combination he
  have hs : u s = p * z := hl ((hu s).trans hz)
  have hc' (x) : u (j x) = a x := hl ((hu (j x)).trans (hc x))
  obtain ⟨T, k, v, hδ, hK, hv, he⟩ := completeTest hps J hJ
    (show s ∈ J from Ideal.mem_span_singleton.mpr ⟨z, hs⟩) hq u
  refine ⟨T, k.comp j, v, hδ.comp hj, fun x hx => hK (show j x ∈ J from
    (Ideal.mem_comap.mpr (by rw [hc']; exact hx))), ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hv]
    exact RingHom.ext hc'
  · rw [he, ← RingHom.comp_apply, hv, map_add, map_one, map_mul, map_natCast, hs]


/-- Paper: Complete Lemma I.3.5.7.1, p. 112. For h = pt and t evaluated at a multiple
of p, construct an integral complete q-PD test with a map into the given
p-adic ring. The q-PD ideal contains every coefficient vanishing modulo p
under the prescribed evaluation. -/
public theorem rescaled_test [DeltaRing p P] [IsAdicComplete (pI(p, B)) B]
    (hb : IsRegular (p : B)) (a : P →+* B) (z : B) :
    ∃ (T : PDTest p) (f : P →+* T.B) (v : T.B →+* B),
      DeltaRing.IsDeltaMap p f ∧ (∀ x, a x ∈ pI(p, B) → f x ∈ T.J) ∧ v.comp f = a ∧
      v T.q = 1 + p * (p * z) := by
  let L := Localization.Away (p : P)
  let A := Polynomial L
  let C : L →+* A := Polynomial.C
  let i := C.comp (algebraMap P L)
  let t : A := Polynomial.X
  let K := Localization.Away (p : B)
  let l := algebraMap B K
  have hk : IsUnit (p : K) := by
    rw [← map_natCast l]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hp : IsUnit (p : A) := by
    rw [← map_natCast C, ← map_natCast (algebraMap P L)]
    exact (IsLocalization.Away.algebraMap_isUnit (p : P)).map C
  have hl : Function.Injective l :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hb))
  let g := i.comp (DeltaRing.frobenius p P)
  have hg : IsUnit (g (p : P)) := by rw [map_natCast]; exact hp
  let σ : L →+* A := IsLocalization.Away.lift (p : P) hg
  let φ : A →+* A := Polynomial.eval₂RingHom σ (t * QCrys.qInteger (1 + p * t) p)
  have hφ : DeltaRing.IsFrobeniusLift p φ := ⟨fun _ => hp.dvd⟩
  let : DeltaRing p A := DeltaRing.ofFrobeniusLift hp.isRegular φ hφ
  have hi : DeltaRing.IsDeltaMap p i := by
    rw [DeltaRing.isDeltaMap_iff_comp_frobenius hp.isRegular, DeltaRing.frobenius_ofFrobeniusLift]
    apply RingHom.ext
    intro x
    change g x = (Polynomial.eval₂RingHom _ _) (Polynomial.C (algebraMap P L x))
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (IsLocalization.Away.lift_eq («S» := L) _ hg x).symm
  have ht : DeltaRing.frobenius p A t = t * QCrys.qInteger (1 + p * t) p := by
    rw [DeltaRing.frobenius_ofFrobeniusLift]
    exact Polynomial.eval₂_X _ _
  have ha : IsUnit ((l.comp a) (p : P)) := by rw [map_natCast]; exact hk
  let b : L →+* K := IsLocalization.Away.lift (p : P) ha
  let η : A →+* K := Polynomial.eval₂RingHom b (l (p * z))
  refine rescale_aux i t η l a z hp hk hl hi ht (fun x => ?_) (Polynomial.eval₂_X _ _)
  change (Polynomial.eval₂RingHom b _) (Polynomial.C (algebraMap P L x)) = _
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  exact IsLocalization.Away.lift_eq («S» := L) _ ha x

end Rescaled
end MixedTest
end Masullo.ADII.Scholze
