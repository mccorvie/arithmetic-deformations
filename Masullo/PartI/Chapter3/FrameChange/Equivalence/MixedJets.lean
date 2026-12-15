module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Ambient
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Fractions

/-!
# Ordinary diagonal evaluation for mixed frames

ADII v1, Lemma 9.5.1, pp. 29–30, and Complete, Lemma I.3.5.7.1, pp. 112–113.
The targets are the very rings of the bounded diagonal clause in `MixedTransport`.
The two ordinary ambient maps are independent of the Frobenius lifts on the two
factors. The parameter maps to `pt` before passage to the overlap. At good primes
one can instead keep it unscaled in the integral augmentation.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedJets

open Crystalline TauCeti
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "pI(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "padic(" p "," R ")" => AdicCompletion (pI(p, R)) R
local notation "P₀(" p "," R ")" => padic(p, R ⊗[ℤ] R)
local notation "hA(" R ")" => algebraMap S Ah(R) h
local notation "coeff(" R "," x ")" => algebraMap (S ⊗[ℤ] R) Ah(R) ((1 : S) ⊗ₜ[ℤ] x)

variable {d : ℕ} {R : Type} [CommRing R] {A : DividedPowerRing.{0}}

section Scaled

local notation "PI(" p "," R ")" => Ideal.span {(Polynomial.X : Polynomial (P₀(p, R)))} ⊔
  Ideal.map Polynomial.C (RingHom.ker (diagonal p R))

/-- Paper: ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, p. 112.
The diagonal specialization on the completed ordinary envelope of `(t,I)`.
The map sends `pt` to h, kills I, and has denominator exponent `2(m-1)`
on the whole source. In particular the exponent is zero at precision one. -/
public theorem exists_diagonal_eval (F : ZFrame d R) (p m : ℕ)
    {f : A →+* Polynomial (P₀(p, R))} {hf : A.ideal.map f ≤ PI(p, R)}
    (D : DividedPowerEnvelope A f _ hf) :
    let B := padic(p, D.object)
    let i := (algebraMap D.object B).comp D.algebraMap.toRingHom
    let j := i.comp Polynomial.C
    let L := padic(p, Am(R, m))
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    let r := ι.comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
    ∃ g : B →+* C, g (p * i Polynomial.X) = r (hA(R)) ∧
      RingHom.ker (diagonal p R) ≤ RingHom.ker (g.comp j) ∧
      (∀ x y : R, g (j (algebraMap (R ⊗[ℤ] R) _ (x ⊗ₜ[ℤ] y))) = r (coeff(R, x * y))) ∧
      ∀ z, ∃ y, (p : C) ^ (m - 1 + (m - 1)) * g z = ι y := by
  intro B i j L C ι r
  have : IsNoetherianRing L := lattice_noetherian F p m
  have : IsAdicComplete (pI(p, L)) L := padic_complete p _
  have hp : IsUnit (p : C) := by
    rw [← map_natCast ι]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨a, ha, hc⟩ := exists_coefficients R p m
  have hs : (RingHom.ker (diagonal p R)).map a ^ (0 + 1) = ⊥ := by
    rw [zero_add, pow_one, Ideal.map_eq_bot_iff_le_ker]
    exact ha
  obtain ⟨g, hg, ht, hb⟩ := exists_rescaled_eval hp _ D a (lattice_nilpotent R p m) hs
  refine ⟨g, ?_, ?_, fun x y => ?_, fun z => ?_⟩
  · rw [map_mul, map_natCast]
    exact ht
  · intro x hx
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun hg x).trans
      ((congrArg ι (RingHom.mem_ker.mp (ha hx))).trans (map_zero ι)))
  · exact (RingHom.congr_fun hg _).trans (congrArg ι (hc x y))
  · simpa only [add_zero] using power_bound (m := m) (s := 0) (hb z)

/-- Paper: ADII Theorem 9.4.1, pp. 30–32, (9.5.2), Complete Theorem I.3.5.6.1.
The two ordinary ambient maps and the maps `g,k` of the overlap, with the
boundedness clause of `MixedTransport`. The endpoint assertions here concern
ring maps. They do not impose a choice of δ-structure or crystal transport. -/
public theorem exists_bounded_diagonal (F : ZFrame d R) (p m : ℕ)
    {f : A →+* Polynomial (P₀(p, R))} {hf : A.ideal.map f ≤ PI(p, R)}
    (D : DividedPowerEnvelope A f _ hf) :
    let B := padic(p, D.object)
    let i := (algebraMap D.object B).comp D.algebraMap.toRingHom
    let j := (i.comp Polynomial.C).comp (algebraMap (R ⊗[ℤ] R) _)
    let v := (p : B) * i Polynomial.X
    let L := padic(p, Am(R, m))
    let C := Localization.Away (p : L)
    let ι := algebraMap L C
    let r := ι.comp ((algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _))
    ∃ (a b : Ah(R) →+* B) (g : B →+* C) (k : Bm(R, m) →+* C),
      a (hA(R)) = v ∧ b (hA(R)) = v ∧
      (∀ x : R, a (coeff(R, x)) = j (x ⊗ₜ[ℤ] 1)) ∧
      (∀ x : R, b (coeff(R, x)) = j (1 ⊗ₜ[ℤ] x)) ∧
      g.comp a = r ∧ g.comp b = r ∧ k.comp (precMap R m) = r ∧
      (∃ N : ℕ, ∀ z, ∃ y, (p : C) ^ N * g z = ι y) ∧
      (m = 1 → ∀ z, ∃ y, g z = ι y) := by
  intro B i j v L C ι r
  have : IsAdicComplete (pI(p, B)) B := padic_complete p _
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := exists_slots p (i.comp Polynomial.C) v
    (Or.inl (dvd_mul_right _ _))
  obtain ⟨g, hv, _, hc, hbound⟩ := exists_diagonal_eval F p m D
  obtain ⟨k, hk⟩ := exists_open_map R p m
  have hm : r (hA(R)) ^ m = 0 := by
    rw [RingHom.comp_apply, ← map_pow, lattice_nilpotent, map_zero]
  obtain ⟨ea, eb⟩ := slot_identities r hm j g hv hc ha hb ha' hb'
  refine ⟨a, b, g, k, ha, hb, ha', hb', ea, eb, hk, ⟨_, hbound⟩, fun h1 z => ?_⟩
  simpa only [h1, Nat.sub_self, add_zero, pow_zero, one_mul] using hbound z

end Scaled

section Unscaled

local notation "cut(" P "," m ")" => Polynomial P ⧸ Ideal.span {(Polynomial.X : Polynomial P) ^ m}
local notation "trunc(" P "," m ")" =>
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial P) ^ m})

/-- On the unscaled presentation first evaluate h integrally and then
annihilate the ideal of the ordinary diagonal. -/
private theorem truncated_eval {P L : Type} [CommRing P] [CommRing L] {m : ℕ}
    (a : P →+* L) {I : Ideal P} (ha : I ≤ RingHom.ker a) {H : L} (hm : H ^ m = 0) :
    let σ := trunc(P, m)
    ∃ b : cut(P, m) →+* L, I.map (σ.comp Polynomial.C) ≤ RingHom.ker b ∧
      (b.comp σ).comp Polynomial.C = a ∧ b (σ Polynomial.X) = H := by
  intro σ
  let v := Polynomial.eval₂RingHom a H
  have hX : v Polynomial.X = H := Polynomial.eval₂_X _ _
  have hv : Ideal.span {(Polynomial.X : Polynomial P) ^ m} ≤ RingHom.ker v := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, hX, hm]
  let b := Ideal.Quotient.lift _ v hv
  have hb : b.comp σ = v := RingHom.ext fun _ => Ideal.Quotient.lift_mk _ v hv
  have he : (b.comp σ).comp Polynomial.C = a := by
    rw [hb]
    exact Polynomial.eval₂RingHom_comp_C _ _
  refine ⟨b, ?_, he, (RingHom.congr_fun hb _).trans hX⟩
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← RingHom.comp_assoc, he]
  exact ha

local notation "UI(" p "," R "," m ")" => Ideal.map
  (RingHom.comp (trunc(P₀(p, R), m)) Polynomial.C) (RingHom.ker (diagonal p R))

/-- Paper: ADII Lemma 9.5.1, p. 30, Complete Lemma I.3.5.7.1, p. 113.
At `m=1` or `p>m+1` use h itself in the p-completed ordinary PD envelope
of I over `P⁰[h]/h^m`. Both ambient slots evaluate into L, the PD ideal
has zero augmentation, and the q-integer is p times a unit on the source.
In particular the integral augmentation applies to every q-fraction and
its iterates in this envelope. -/
public theorem exists_integral_diagonal (R : Type) [CommRing R] (p m : ℕ) [hp : Fact p.Prime]
    (hm : m = 1 ∨ m + 1 < p)
    {f : A →+* cut(P₀(p, R), m)} {hf : A.ideal.map f ≤ UI(p, R, m)}
    (D : DividedPowerEnvelope A f _ hf) :
    let B := padic(p, D.object)
    let ι := algebraMap D.object B
    let i := (ι.comp D.algebraMap.toRingHom).comp (trunc(P₀(p, R), m))
    let j := (i.comp Polynomial.C).comp (algebraMap (R ⊗[ℤ] R) _)
    let v := i Polynomial.X
    let L := padic(p, Am(R, m))
    let r := (algebraMap Am(R, m) L).comp (Ideal.Quotient.mk _)
    ∃ (a b : Ah(R) →+* B) (g : B →+* L),
      a (hA(R)) = v ∧ b (hA(R)) = v ∧
      (∀ x : R, a (coeff(R, x)) = j (x ⊗ₜ[ℤ] 1)) ∧
      (∀ x : R, b (coeff(R, x)) = j (1 ⊗ₜ[ℤ] x)) ∧
      g.comp a = r ∧ g.comp b = r ∧ D.object.ideal ≤ RingHom.ker (g.comp ι) ∧
      (∃ u : B, IsUnit u ∧ QCrys.qInteger (1 + v) p = p * u) ∧
      ∀ (φ : B →+* B), DeltaRing.IsFrobeniusLift p φ →
        ∀ z ∈ D.object.ideal, QCrys.qInteger (1 + v) p ∣ φ (ι z) := by
  intro B ι i j v L r
  have : IsAdicComplete (pI(p, B)) B := padic_complete p _
  have : IsAdicComplete (pI(p, L)) L := padic_complete p _
  have hv : v ^ m = 0 := by
    change i Polynomial.X ^ m = 0
    rw [← map_pow, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have hu := unscaled_unit hp.out v hv (by have := hp.out.two_le; omega)
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := exists_slots p (i.comp Polynomial.C) v
    (Or.inr ⟨m, hv⟩)
  obtain ⟨c, hc, hxy⟩ := exists_coefficients R p m
  obtain ⟨e, he, hec, heX⟩ := truncated_eval c hc (lattice_nilpotent R p m)
  obtain ⟨g, hg, hker⟩ := exists_unscaled_eval D p e he
  have hgX : g v = r (hA(R)) := (RingHom.congr_fun hg _).trans heX
  have hgj (x y : R) : g (j (x ⊗ₜ[ℤ] y)) = r (coeff(R, x * y)) :=
    (RingHom.congr_fun hg _).trans ((RingHom.congr_fun hec _).trans (hxy x y))
  obtain ⟨ea, eb⟩ := slot_identities r (lattice_nilpotent R p m) j g hgX hgj ha hb ha' hb'
  exact ⟨a, b, g, ha, hb, ha', hb', ea, eb, hker, hu,
    fun _ hφ => fraction_dvd D.object.dividedPowers ι hu hφ⟩

end Unscaled

end Masullo.ADII.Scholze.MixedJets
