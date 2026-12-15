module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Jets
public import StacksFrontier.AlgebraicGeometry.Crystalline.Cosimplicial.Envelope
import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeFunctoriality
import StacksFrontier.RingTheory.DividedPowers.Ring.Colimits

/-! Complete, Part II, Chapter 3.

ADIV 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
Evaluation of ordinary PD envelopes on independent first-order displacements. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open Crystalline DividedPowers MvPolynomial TauCeti

universe u

section Denominators

variable {A : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {c : A →+* P} {I : Ideal P} {hc : A.ideal.map c ≤ I}
    (E : DividedPowerEnvelope A c I hc)

private theorem envelope_lift (B : DividedPowerRing.{u}) (b : P →+* B)
    (hb : I.map b ≤ B.ideal)
    (ha : A.dividedPowers.IsDPMorphism B.dividedPowers (b.comp c)) :
    ∃ g : DPMorphism E.object.dividedPowers B.dividedPowers,
      g.toRingHom.comp E.algebraMap.toRingHom = b := by
  let a := DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom c hc) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv B a).symm t
  refine ⟨q.val, ?_⟩
  have h := congrArg Subtype.val ((E.homEquiv B a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem envelope_generated (U : Subring E.object)
    (h : ∀ x, E.algebraMap.toRingHom x ∈ U)
    (hu : ∀ n x, x ∈ U → x ∈ E.object.ideal → E.object.dividedPowers.dpow n x ∈ U)
    (z : E.object) : z ∈ U := by
  let γ := E.object.dividedPowers
  let δ := DividedPowerRing.restrictDividedPowers E.object.ideal γ U hu
  let B := DividedPowerRing.of U (E.object.ideal.comap U.subtype) δ
  let inc : DPMorphism B.dividedPowers γ :=
    { toRingHom := U.subtype
      ideal_comp := Ideal.map_comap_le
      dpow_comp := fun {n} x hx => by
        show γ.dpow n x.val = (δ.dpow n x).val
        dsimp only [δ, DividedPowerRing.restrictDividedPowers]
        rw [dite_eq_left hx] }
  let b := E.algebraMap.toRingHom.codRestrict U h
  have hb : I.map b ≤ B.ideal := Ideal.map_le_iff_le_comap.mpr
    fun x hx => E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
  have ha : A.dividedPowers.IsDPMorphism B.dividedPowers (b.comp c) := by
    have hbc : A.ideal.map (b.comp c) ≤ B.ideal := by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono hc).trans hb
    refine ⟨hbc, fun {n} x hx => Subtype.ext ?_⟩
    change inc (δ.dpow n ((b.comp c) x)) = inc ((b.comp c) _)
    refine (inc.dpow_comp _ (hbc (Ideal.mem_map_of_mem _ hx))).symm.trans ?_
    change γ.dpow n ((E.algebraMap.toRingHom.comp c) x) = (E.algebraMap.toRingHom.comp c) _
    rw [E.algebraMap_comp]
    exact E.structureMap.dpow_comp x hx
  obtain ⟨g, hg⟩ := envelope_lift E B b hb ha
  have he : (inc.comp g).toRingHom.comp E.algebraMap.toRingHom = E.algebraMap.toRingHom := by
    rw [DPMorphism.comp_toRingHom, RingHom.comp_assoc, hg]
    rfl
  have hi : inc.comp g = DPMorphism.id γ := by
    apply envelopeHom_ext E E.object
    · apply DPMorphism.ext
      funext x
      change (inc.comp g).toRingHom (E.structureMap.toRingHom x) = E.structureMap.toRingHom x
      rw [← E.algebraMap_comp]
      exact RingHom.congr_fun he (c x)
    · exact he
  have hz : (g z).val = z := congrArg (fun m : DPMorphism γ γ => m.toRingHom z) hi
  rw [← hz]
  exact (g z).property

private def fractions {T : Type u} [CommRing T] (U : Subring T) : Subring T where
  carrier := {x | ∃ m : ℕ, m ≠ 0 ∧ (m : T) * x ∈ U}
  zero_mem' := ⟨1, one_ne_zero, by rw [mul_zero]; exact U.zero_mem⟩
  one_mem' := ⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]; exact U.one_mem⟩
  neg_mem' := by
    rintro x ⟨m, hm, h⟩
    exact ⟨m, hm, by rw [mul_neg]; exact U.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
    rw [Nat.cast_mul, mul_add, mul_assoc, mul_assoc, mul_left_comm _ _ x]
    exact U.add_mem (U.mul_mem (natCast_mem U _) hx) (U.mul_mem (natCast_mem U _) hy)
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact U.mul_mem hx hy

/-- Each element of an ordinary relative PD envelope has a nonzero
natural multiple in the presenting ring's image. No regularity assumption
on the envelope is needed. -/
theorem crystallineEnvelope_multiple (z : E.object) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ a : P, E.algebraMap.toRingHom a = m • z := by
  let U := E.algebraMap.toRingHom.range
  have h (x : P) : E.algebraMap.toRingHom x ∈ fractions U :=
    ⟨1, one_ne_zero, x, by rw [Nat.cast_one, one_mul]⟩
  have hu (n : ℕ) (x : E.object) (hx : x ∈ fractions U) (hi : x ∈ E.object.ideal) :
      E.object.dividedPowers.dpow n x ∈ fractions U := by
    obtain ⟨m, hm, hx⟩ := hx
    refine ⟨m^n * n.factorial, mul_ne_zero (pow_ne_zero _ hm) (Nat.factorial_ne_zero _), ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, E.object.dividedPowers.factorial_mul_dpow_eq_pow hi,
      ← mul_pow]
    exact U.pow_mem hx _
  obtain ⟨m, hm, a, ha⟩ := envelope_generated E (fractions U) h hu z
  exact ⟨m, hm, a, by rw [nsmul_eq_mul]; exact ha⟩

end Denominators

section Evaluation

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u}
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)
    {L : Type u} [CommRing L] [Algebra s.A L]

attribute [local instance] tensorPowerEnvelopeAlgebra

local notation "S" => DividedPowerRing.carrier s.A
local notation "P" => MvPolynomial ι S
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "j" n:arg => IdealPair.Hom.toRingHom
  (DividedPowerEnvelope.algebraMap (E n))
local notation "Ω" => KaehlerDifferential S L
local notation "D" => KaehlerDifferential.D S L

/-- The product of the given polynomial representatives, one at each
vertex, as an element of the ordinary tensor-power PD envelope. -/
@[expose] def crystallineWord {n : ℕ} (a : Fin (n+1) → P) : (E n).object :=
  ∏ i, j n (mvPolynomialCoprojection S i (a i))

/-- Lift all the vertices simultaneously, using the largest ideal with
divided powers in the factorial-regular target. -/
private theorem evaluate_vertices {T : Type u} [CommRing T] [Algebra S T] [Algebra L T]
    [IsScalarTower S L T] (e : L →ₐ[S] s.C)
    (he : RingHom.ker e.toRingHom ≤ factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (ht : ∀ k : ℕ, IsSMulRegular T (k.factorial : T)) {n : ℕ}
    (v : Fin (n+1) → L →ₐ[S] T)
    (hv : ∀ i z, v i z - algebraMap L T z ∈ factorialDvdPowIdeal T) :
    ∃ g : (E n).object →ₐ[S] T, ∀ i : Fin (n+1), ∀ a : P,
      g (j n (mvPolynomialCoprojection S i a)) = v i (aeval x a) := by
  let F := factorialDvdPowIdeal T
  let q := Ideal.Quotient.mkₐ S F
  let w := IsScalarTower.toAlgHom S L T
  let b := aeval (R := S) (fun t : Fin (n+1) × ι => v t.1 (x t.2))
  have hb : q.comp b = (q.comp w).comp
      ((aeval x).comp (rename (Prod.snd : Fin (n+1) × ι → ι))) := by
    ext i
    simp only [AlgHom.comp_apply, b, aeval_X, rename_X]
    exact Ideal.Quotient.eq.mpr (hv _ _)
  have hk : (RingHom.ker (tensorPowerPresentation s f n).toRingHom).map b.toRingHom ≤ F := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change b z ∈ F
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (q.comp b) z = 0
    rw [hb]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply factorialDvdPowIdeal_le_comap (algebraMap L T)
    apply he
    rw [hx] at hz
    exact hz
  let B := DividedPowerRing.of T F (dividedPowersFactorialDvdPowIdeal ht)
  obtain ⟨g, hg⟩ := envelope_lift (E n) B b.toRingHom hk
    (DividedPowers.isDPMorphism_dividedPowersFactorialDvdPowIdeal _ _ _)
  have ha (r : S) : g.toRingHom (algebraMap S (E n).object r) = algebraMap S T r := by
    change g.toRingHom ((E n).structureMap.toRingHom r) = _
    rw [← (E n).algebraMap_comp]
    exact (RingHom.congr_fun hg (C r)).trans (b.commutes r)
  refine ⟨{ g.toRingHom with commutes' := ha }, fun i a => ?_⟩
  have h : b.comp (mvPolynomialCoprojection S i) = (v i).comp (aeval x) := by
    ext t
    simp only [AlgHom.comp_apply, mvPolynomialCoprojection, rename_X, b, aeval_X]
  exact (RingHom.congr_fun hg _).trans (DFunLike.congr_fun h a)

/-- Evaluate the ordinary PD envelope in any degree. On a product of
vertex polynomials this gives the value at vertex zero times the wedge
of the differentials at the remaining vertices in increasing order. -/
theorem crystallineEnvelopeForms [Algebra.Smooth S L] (e : L →ₐ[S] s.C)
    (he : RingHom.ker e.toRingHom ≤ factorialDvdPowIdeal L)
    (x : ι → L) (hx : f = e.comp (aeval x))
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S)) (n : ℕ) :
    ∃ b : (E n).object →ₗ[S] ⋀[L]^n Ω, ∀ a : Fin (n+1) → P,
      b (crystallineWord s f a) =
        aeval x (a 0) • exteriorPower.ιMulti L n (fun i => D (aeval x (a i.succ))) := by
  obtain ⟨T, _, _, _, _, v, l, ht, hv, hl⟩ := crystallineJets S L hr n
  let w : Fin (n+1) → L →ₐ[S] T := Fin.cons (IsScalarTower.toAlgHom S L T) v
  have hw (i : Fin (n+1)) (z : L) : w i z - algebraMap L T z ∈ factorialDvdPowIdeal T := by
    cases i using Fin.cases with
    | zero =>
      change algebraMap L T z - algebraMap L T z ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    | succ i => exact hv i z
  obtain ⟨g, hg⟩ := evaluate_vertices s f e he x hx ht w hw
  refine ⟨(l.restrictScalars S).comp g.toLinearMap, fun a => ?_⟩
  change l (g (∏ i, j n (mvPolynomialCoprojection S i (a i)))) = _
  simp only [map_prod, hg]
  rw [Fin.prod_univ_succ]
  change l (algebraMap L T (aeval x (a 0)) * ∏ i, v i (aeval x (a i.succ))) = _
  rw [← Algebra.smul_def, map_smul, hl (fun i => aeval x (a i.succ))]

end Evaluation

end Masullo.ADIV.PrimeComparison
