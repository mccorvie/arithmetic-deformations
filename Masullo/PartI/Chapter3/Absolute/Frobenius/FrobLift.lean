module

public import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Smooth.AdicCompletion
import StacksFrontier.RingTheory.AdicCompletion.EvalFactorPow
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.PowLift

/-! Proposition I.3.5.2.2, p. 101. The framed Frobenius in degree zero.

First lift on the étale algebra into the iterated completion. To extend over the
inner completion, work at each finite precision of the outer one. The quotients
are finite modules over a complete Noetherian ring. The same argument gives
uniqueness for maps with a prescribed reduction, including the composites with
a dilation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.FrobLift

local notation "S" => Polynomial ℤ
local notation "P[" d "]" => MvPolynomial (Fin d) S
local notation "ip(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (ip(p, A)) A

section Chart

variable {d : ℕ} {R B : Type} [CommRing R] [Algebra S R] [CommRing B]

/-- A frame makes the underlying ring Noetherian by finite type over a polynomial ring. -/
theorem noetherian (E : EtaleFrame d R) : IsNoetherianRing R := by
  let : Algebra P[d] R := E.g.toRingHom.toAlgebra
  have : Algebra.Etale P[d] R := E.etale
  exact Algebra.FiniteType.isNoetherianRing P[d] R

/-- Ring maps on the chart are determined by the parameter and the coordinates. -/
theorem polynomial_ext {f g : P[d] →+* B}
    (hq : f (MvPolynomial.C Polynomial.X) = g (MvPolynomial.C Polynomial.X))
    (ht : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  refine MvPolynomial.ringHom_ext (fun s => ?_) ht
  have he : f.comp MvPolynomial.C = g.comp MvPolynomial.C := by
    refine Polynomial.ringHom_ext (fun z => ?_) hq
    rw [show (Polynomial.C z : S) = (z : S) from map_intCast Polynomial.C z,
      map_intCast, map_intCast]
  exact RingHom.congr_fun he s

/-- Over a separated target, maps agreeing on the chart and on the reduction coincide.
The common map on the polynomial ring supplies the target algebra structure. -/
theorem chart_ext (E : EtaleFrame d R) (J : Ideal B) [IsHausdorff J B]
    {f g : R →+* B} (hq : f (algebraMap S R Polynomial.X) = g (algebraMap S R Polynomial.X))
    (ht : ∀ i, f (E.g (MvPolynomial.X i)) = g (E.g (MvPolynomial.X i)))
    (hred : ∀ x, f x - g x ∈ J) : f = g := by
  have he : f.comp E.g.toRingHom = g.comp E.g.toRingHom := by
    refine polynomial_ext ?_ ht
    change f (E.g (algebraMap S P[d] Polynomial.X)) = g (E.g (algebraMap S P[d] Polynomial.X))
    rwa [E.g.commutes]
  let : Algebra P[d] R := E.g.toRingHom.toAlgebra
  let : Algebra P[d] B := (g.comp E.g.toRingHom).toAlgebra
  have : Algebra.Etale P[d] R := E.etale
  let u : R →ₐ[P[d]] B := { f with commutes' := RingHom.congr_fun he }
  let v : R →ₐ[P[d]] B := { g with commutes' := fun _ => rfl }
  have hsep : (⨅ n : ℕ, J ^ n) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := J) (M := B) inferInstance)
  have huv : u = v := Algebra.FormallyUnramified.ext_of_iInf J hsep
    (fun x => Ideal.Quotient.eq.mpr (hred x))
  exact congrArg AlgHom.toRingHom huv

/-- Lift the absolute Frobenius on the reduction along the étale chart, using the
toric substitution as the polynomial algebra structure on the target. -/
theorem chart_lift (p : ℕ) [Fact p.Prime] (E : EtaleFrame d R) (a : R →+* B) :
    ∃ f : R →+* pc(p, B),
      (∀ i, f (E.g (MvPolynomial.X i)) =
        algebraMap B _ (a (E.g (MvPolynomial.X i))) ^ p) ∧
      f (algebraMap S R Polynomial.X) = algebraMap B _ (a (algebraMap S R Polynomial.X)) ^ p ∧
      ∀ x, AdicCompletion.evalOneₐ (ip(p, B)) (f x) = Ideal.Quotient.mk _ (a x ^ p) := by
  let q := algebraMap S R Polynomial.X
  let c : S →+* B := (Polynomial.aeval (a q ^ p)).toRingHom
  let b : P[d] →+* B := MvPolynomial.eval₂Hom c fun i => a (E.g (MvPolynomial.X i)) ^ p
  have bq : b (MvPolynomial.C Polynomial.X) = a q ^ p :=
    (MvPolynomial.eval₂Hom_C _ _ _).trans (Polynomial.aeval_X _)
  have bt (i) : b (MvPolynomial.X i) = a (E.g (MvPolynomial.X i)) ^ p :=
    MvPolynomial.eval₂Hom_X' _ _ _
  let π := Ideal.Quotient.mk (ip(p, B))
  let r := (Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : B))).comp a
  have hr (x) : r x = π (a x ^ p) := Ideal.Quotient.powMk_apply _ _ _
  have he : r.comp E.g.toRingHom = π.comp b := by
    refine polynomial_ext ?_ (fun i => (hr _).trans (congrArg π (bt i).symm))
    change r (E.g (algebraMap S P[d] Polynomial.X)) = π (b (MvPolynomial.C Polynomial.X))
    rw [E.g.commutes, bq]
    exact hr q
  let : Algebra P[d] R := E.g.toRingHom.toAlgebra
  let : Algebra P[d] B := b.toAlgebra
  have : Algebra.Etale P[d] R := E.etale
  let s : R →ₐ[P[d]] B ⧸ ip(p, B) := { r with commutes' := RingHom.congr_fun he }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq s
  have hb (z) : f (E.g z) = algebraMap B (pc(p, B)) (b z) := f.commutes z
  refine ⟨f.toRingHom, fun i => ?_, ?_, fun x => (AlgHom.congr_fun hf x).trans (hr x)⟩
  · exact (hb _).trans (by rw [bt, map_pow])
  · have hq := hb (MvPolynomial.C Polynomial.X)
    rw [bq, map_pow, show E.g (MvPolynomial.C Polynomial.X) = q from E.g.commutes _] at hq
    exact hq

end Chart

section Completion

variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

local notation "A" => AdicCompletion I R
local notation "ι" => algebraMap R A

/-- Each quotient of the inner completion is complete for the image of the inner ideal.
Thus a map to it that preserves this ideal extends uniquely over the inner completion. -/
theorem extend_quotient (hI : I.FG) (K : Ideal A) (s : R →+* A ⧸ K)
    (hs : ∀ x ∈ I, s x ∈ (I.map ι).map (Ideal.Quotient.mk K)) :
    ∃! g : A →+* A ⧸ K, ∀ x, g (ι x) = s x := by
  obtain ⟨hnoeth, hc⟩ := completion_noetherian R I inferInstance hI
  let L := (I.map ι).map (Ideal.Quotient.mk K)
  have : IsAdicComplete L (A ⧸ K) :=
    (IsAdicComplete.map_algebraMap_iff («S» := A ⧸ K) (I.map ι) _).mpr
      (IsAdicComplete.of_finite (I.map ι) _)
  have hle : I.map s ≤ L := Ideal.map_le_iff_le_comap.mpr hs
  refine ⟨AdicCompletion.liftOfComplete s hle, AdicCompletion.liftOfComplete_algebraMap s hle,
    fun g hg => ?_⟩
  apply AdicCompletion.liftOfComplete_unique hI s hle _ (RingHom.ext hg)
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, show g.comp ι = s from RingHom.ext hg]
  exact hle

/-- Extend through the inner completion by lifting into each quotient at finite
outer precision. Uniqueness at each level supplies both compatibility and uniqueness
of the resulting map to the limit. -/
theorem extend_limit (hI : I.FG) (J : Ideal A) (s : R →+* AdicCompletion J A)
    (hs : ∀ x ∈ I, s x ∈ (I.map ι).map (algebraMap A (AdicCompletion J A))) :
    ∃! g : A →+* AdicCompletion J A, ∀ x, g (ι x) = s x := by
  have lift (n : ℕ) : ∃! g : A →+* A ⧸ J ^ n,
      ∀ x, g (ι x) = AdicCompletion.evalₐ J n (s x) := by
    let e := (AdicCompletion.evalₐ J n).toRingHom
    apply extend_quotient I hI (J ^ n) (e.comp s)
    intro x hx
    have hm := Ideal.mem_map_of_mem e (hs x hx)
    have he : e.comp (algebraMap A (AdicCompletion J A)) = Ideal.Quotient.mk (J ^ n) :=
      RingHom.ext (AdicCompletion.evalₐ_of J n)
    rw [Ideal.map_map, he] at hm
    exact hm
  choose g hg using fun n => (lift n).exists
  have hcompat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorPow J hmn).comp (g n) = g m := by
    apply (lift m).unique _ (hg m)
    intro x
    rw [RingHom.comp_apply, hg n, AdicCompletion.factorPow_evalₐ]
  refine ⟨AdicCompletion.liftRingHom J g hcompat, fun x => ?_, fun u hu => ?_⟩
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    rw [AdicCompletion.evalₐ_liftRingHom, hg]
  · refine RingHom.ext fun y => AdicCompletion.ext_evalₐ fun n => ?_
    rw [AdicCompletion.evalₐ_liftRingHom]
    have he : (AdicCompletion.evalₐ J n).toRingHom.comp u = g n :=
      (lift n).unique (fun x => congrArg (AdicCompletion.evalₐ J n) (hu x)) (hg n)
    exact RingHom.congr_fun he y

/-- The outer completion at an integer needs no extra continuity condition on a
ring homomorphism, since every ring homomorphism preserves that integer. -/
theorem extend_twice (hI : I.FG) (p : ℕ) (s : R →+* pc(p, A))
    (hs : ∀ x ∈ I, s x ∈ (I.map ι).map (algebraMap A (pc(p, A)))) :
    ∃! f : pc(p, A) →+* pc(p, A), ∀ x, f (algebraMap A _ (ι x)) = s x := by
  let J := ip(p, A)
  let j := algebraMap A (pc(p, A))
  have hc : IsAdicComplete (J.map j) (pc(p, A)) :=
    AdicCompletion.isAdicComplete_self J (Submodule.fg_span_singleton _)
  obtain ⟨g, hg, huniq⟩ := extend_limit I hI J s hs
  have hle : J.map g ≤ J.map j := by
    rw [Ideal.map_span_natCast, Ideal.map_span_natCast]
  refine ⟨AdicCompletion.liftOfComplete g hle, fun x =>
    (AdicCompletion.liftOfComplete_algebraMap g hle _).trans (hg x), fun f hf => ?_⟩
  apply AdicCompletion.liftOfComplete_unique (Submodule.fg_span_singleton _) g hle _
    (huniq (f.comp j) hf)
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span_natCast, Ideal.map_span_natCast]

/-- Reduction on the dense chart suffices. First identify the reduction on the
inner completion by uniqueness of the extension to its quotient. Then use the
kernel of the first projection of the outer completion. -/
theorem reduction (hI : I.FG) (p : ℕ) [Fact p.Prime] (f : pc(p, A) →+* pc(p, A))
    (hf : ∀ x, AdicCompletion.evalOneₐ (ip(p, A)) (f (algebraMap A _ (ι x))) =
      Ideal.Quotient.mk _ (ι x ^ p)) :
    ∀ y, f y - y ^ p ∈ ip(p, pc(p, A)) := by
  let J := ip(p, A)
  let π := Ideal.Quotient.mk J
  let j := algebraMap A (pc(p, A))
  let e := (AdicCompletion.evalOneₐ J).toRingHom
  let F := Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : A))
  have hF (x) : F x = π (x ^ p) := Ideal.Quotient.powMk_apply _ _ _
  have hs (x) (hx : x ∈ I) : (F.comp ι) x ∈ (I.map ι).map π := by
    rw [RingHom.comp_apply, hF]
    exact Ideal.mem_map_of_mem π
      (Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem ι hx) p (Fact.out : p.Prime).pos)
  have hres : (e.comp f).comp j = F :=
    (extend_quotient I hI J _ hs).unique (fun x => (hf x).trans (hF _).symm) (fun _ => rfl)
  have hker : RingHom.ker e = ip(p, pc(p, A)) :=
    (AdicCompletion.ker_evalOneₐ_eq_map J (Submodule.fg_span_singleton _)).trans
      (Ideal.map_span_natCast j p)
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e y)
  have hy : y - j z ∈ RingHom.ker e := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hz.symm
  have hm := Ideal.mem_map_of_mem f hy
  rw [hker, Ideal.map_span_natCast, ← hker, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hm
  rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero, hm, map_pow]
  exact (RingHom.congr_fun hres z).trans ((hF z).trans
    ((map_pow π z p).trans (congrArg (· ^ p) hz)))

end Completion

section Framed

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R]

local notation "I" => Ideal.span {algebraMap S R h}
local notation "A" => AdicCompletion I R
local notation "ι" => algebraMap R A

/-- The substitution on the parameter automatically respects the inner ideal,
since `q - 1` divides `q ^ n - 1`. -/
theorem map_h {B : Type} [CommRing B] {s a : R →+* B} (n : ℕ)
    (hq : s (algebraMap S R Polynomial.X) = a (algebraMap S R Polynomial.X) ^ n) :
    ∀ x ∈ I, s x ∈ (I).map a := by
  suffices I ≤ ((I).map a).comap s from this
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  simp only [h, map_sub, map_one, hq]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (a (algebraMap S R Polynomial.X)) 1 n

variable (p : ℕ)
local notation "T" => pc(p, A)
local notation "j" => algebraMap A T
local notation "q" => algebraMap S A Polynomial.X

/-- Uniqueness with prescribed reduction. The common reduction and the common
coordinate values may be arbitrary. The parameter condition gives continuity
in the inner ideal, and continuity in the outer ideal is automatic. -/
theorem lift_ext (E : EtaleFrame d R) {f g : T →+* T}
    (hf : f (j q) = j q ^ p) (hg : g (j q) = j q ^ p)
    (ht : ∀ i, f (j (E.t i)) = g (j (E.t i))) (hred : ∀ x, f x - g x ∈ ip(p, T)) :
    f = g := by
  have : IsNoetherianRing R := noetherian E
  have : IsAdicComplete (ip(p, T)) T := by
    rw [← Ideal.map_span_natCast j p]
    exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)
  let a := (j).comp ι
  have he : f.comp a = g.comp a :=
    chart_ext E (ip(p, T)) (hf.trans hg.symm) ht (fun x => hred (a x))
  have hs : ∀ x ∈ I, (f.comp a) x ∈ ((I).map ι).map j := by
    rw [Ideal.map_map]
    exact map_h (a := a) p hf
  exact (extend_twice I (Submodule.fg_span_singleton _) p (f.comp a) hs).unique
    (fun _ => rfl) (RingHom.congr_fun he.symm)

/-- Extend the étale lift and check its toric values and its reduction on
the entire iterated completion. -/
theorem exists_lift [Fact p.Prime] (E : EtaleFrame d R) :
    ∃ f : T →+* T, (∀ i, f (j (E.t i)) = j (E.t i) ^ p) ∧
      f (j q) = j q ^ p ∧ ∀ x, f x - x ^ p ∈ ip(p, T) := by
  have : IsNoetherianRing R := noetherian E
  obtain ⟨s, ht, hq, hs⟩ := chart_lift p E ι
  have hm : ∀ x ∈ I, s x ∈ ((I).map ι).map j := by
    rw [Ideal.map_map]
    exact map_h (a := (j).comp ι) p hq
  obtain ⟨f, hf, -⟩ := extend_twice I (Submodule.fg_span_singleton _) p s hm
  refine ⟨f, fun i => (hf _).trans (ht i), (hf _).trans hq, ?_⟩
  apply reduction I (Submodule.fg_span_singleton _)
  intro x
  rw [hf]
  exact hs x

end Framed

end Masullo.ADII.Scholze.FrobLift
