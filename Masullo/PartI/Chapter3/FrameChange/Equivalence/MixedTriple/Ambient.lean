module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Formal
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.Quotient.PowLift
import Mathlib.RingTheory.Flat.TorsionFree

/-! ADII v1 §9.5, p. 29, Complete §I.3.5.7, p. 111.
The triple coefficient ring and its three independent toric lifts.
No compatibility with multiplication is required of Frobenius.
-/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}
local notation "D(" p "," P ")" =>
  AdicCompletion (ph(p, Polynomial P, Polynomial.X)) (Polynomial P)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

namespace MixedTriple

variable {B : Type} [CommRing B]

/-- The first factor in the p-completed triple tensor product. -/
@[expose] public def first (p : ℕ) (R : Type) [CommRing R] : R →+* P₃(p, R) :=
  (algebraMap ((R ⊗[ℤ] R) ⊗[ℤ] R) P₃(p, R)).comp
    (Algebra.TensorProduct.includeLeftRingHom.comp Algebra.TensorProduct.includeLeftRingHom)

/-- The middle factor. -/
@[expose] public def second (p : ℕ) (R : Type) [CommRing R] : R →+* P₃(p, R) :=
  (algebraMap ((R ⊗[ℤ] R) ⊗[ℤ] R) P₃(p, R)).comp
    (Algebra.TensorProduct.includeLeftRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)

/-- The last factor. -/
@[expose] public def third (p : ℕ) (R : Type) [CommRing R] : R →+* P₃(p, R) :=
  (algebraMap ((R ⊗[ℤ] R) ⊗[ℤ] R) P₃(p, R)).comp Algebra.TensorProduct.includeRight.toRingHom

section Join

variable (p : ℕ) [IsAdicComplete (pI(p, B)) B] (a b c : R →+* B)

private def tensorMap : (R ⊗[ℤ] R) ⊗[ℤ] R →+* B :=
  (Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift a.toIntAlgHom b.toIntAlgHom (fun _ _ => Commute.all _ _))
    c.toIntAlgHom (fun _ _ => Commute.all _ _)).toRingHom

/-- The map determined by three substitutions. -/
public def join : P₃(p, R) →+* B :=
  AdicCompletion.liftOfComplete (J := pI(p, B)) (tensorMap a b c)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

/-- The first substitution. -/
public theorem join_first (x : R) : join p a b c (first p R x) = a x := by
  rw [first, RingHom.comp_apply, join, AdicCompletion.liftOfComplete_algebraMap]
  change Algebra.TensorProduct.lift _ _ _ ((x ⊗ₜ[ℤ] (1 : R)) ⊗ₜ[ℤ] (1 : R)) = _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
    mul_one, mul_one]
  rfl

/-- The middle substitution. -/
public theorem join_second (x : R) : join p a b c (second p R x) = b x := by
  rw [second, RingHom.comp_apply, join, AdicCompletion.liftOfComplete_algebraMap]
  change Algebra.TensorProduct.lift _ _ _ (((1 : R) ⊗ₜ[ℤ] x) ⊗ₜ[ℤ] (1 : R)) = _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
    one_mul, mul_one]
  rfl

/-- The last substitution. -/
public theorem join_third (x : R) : join p a b c (third p R x) = c x := by
  rw [third, RingHom.comp_apply, join, AdicCompletion.liftOfComplete_algebraMap]
  change Algebra.TensorProduct.lift _ _ _ ((1 : R ⊗[ℤ] R) ⊗ₜ[ℤ] x) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end Join

/-- Equality on all slots detects equality on the completed coefficients. -/
public theorem joint_ext (p : ℕ) [IsHausdorff (pI(p, B)) B] {f g : P₃(p, R) →+* B}
    (ha : ∀ x, f (first p R x) = g (first p R x))
    (hb : ∀ x, f (second p R x) = g (second p R x))
    (hc : ∀ x, f (third p R x) = g (third p R x)) : f = g := by
  apply AdicCompletion.ringHom_ext (J := pI(p, B)) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  exact Algebra.TensorProduct.ringHom_ext
    (Algebra.TensorProduct.ringHom_ext (RingHom.ext ha) (RingHom.ext hb)) (RingHom.ext hc)

/-- Multiplication on three factors. -/
public def multiply (p : ℕ) (R : Type) [CommRing R] : P₃(p, R) →+* pc(p, R) :=
  have := MixedTest.complete_p p R
  join p (algebraMap R _) (algebraMap R _) (algebraMap R _)

/-- Multiplication on each slot is the ordinary map to the completion. -/
public theorem multiply_spec (p : ℕ) (x : R) :
    multiply p R (first p R x) = algebraMap R pc(p, R) x ∧
    multiply p R (second p R x) = algebraMap R pc(p, R) x ∧
    multiply p R (third p R x) = algebraMap R pc(p, R) x := by
  have := MixedTest.complete_p p R
  exact ⟨join_first p _ _ _ x, join_second p _ _ _ x, join_third p _ _ _ x⟩

/-- The triple coefficients have no p-torsion. -/
public theorem joint_regular (F : ZFrame d R) (p : ℕ) [Fact p.Prime] :
    IsRegular (p : P₃(p, R)) := by
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  have : Module.Flat ℤ R := Module.Flat.trans ℤ (MvPolynomial (Fin d) ℤ) R
  have : Module.Flat ℤ (R ⊗[ℤ] R) := Module.Flat.trans ℤ R _
  let A := (R ⊗[ℤ] R) ⊗[ℤ] R
  have : Module.Flat ℤ A := Module.Flat.trans ℤ (R ⊗[ℤ] R) _
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht := Module.Flat.isSMulRegular_of_isRegular (M := A) (IsRegular.of_ne_zero hp)
  apply MixedTest.regular_p
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro x y he
  apply ht
  simpa only [Algebra.smul_def, map_natCast] using he

section Frobenius

/-- Use the repeated pair only to furnish Frobenius on one factor.
This also supplies naturality for arbitrary toric endpoint maps. -/
private theorem slot_frob (p : ℕ) [Fact p.Prime] [IsAdicComplete (pI(p, B)) B]
    (F : ZFrame d R) (a : R →+* B) :
    ∃ u : R →+* B,
      (∀ x, (p : B) ∣ u x - a x ^ p) ∧
      (∀ i, u (F.x (MvPolynomial.X i)) = a (F.x (MvPolynomial.X i)) ^ p) ∧
      ∀ (T : PDTest p) (f : B →+* T.B) (l : Ah(R) →+* T.B),
        Endpoints T F F l l → f.comp a = l.comp (constIncl R) →
        ∀ x, f (u x) = DeltaRing.frobenius p T.B (f (a x)) := by
  obtain ⟨δ, h₁, h₂⟩ := MixedTest.joint_delta F F p
  let j := MixedTest.join p a a
  let P := pc(p, R ⊗[ℤ] R)
  let φ := DeltaRing.frobenius p P
  have hj (x : R) : j (MixedTest.first p R x) = a x := MixedTest.join_first p a a x
  refine ⟨(j.comp φ).comp (MixedTest.first p R), ?_, ?_, ?_⟩
  · intro x
    have h := map_dvd j ((DeltaRing.isFrobeniusLift_frobenius p P).dvd_sub_pow
      (MixedTest.first p R x))
    simpa only [map_natCast, map_sub, map_pow, hj, RingHom.comp_apply, φ] using h
  · intro i
    rw [RingHom.comp_apply, RingHom.comp_apply,
      show φ _ = _ from DeltaRing.frobenius_apply_of_delta_eq_zero (h₁ i), map_pow, hj]
  intro T f l hl he x
  have := MixedTest.test_complete_p T
  have hd : DeltaRing.IsDeltaMap p (f.comp j) := by
    have eq : f.comp j = MixedTest.join p (l.comp (constIncl R)) (l.comp (constIncl R)) := by
      apply MixedTest.joint_ext p
      · intro y
        rw [RingHom.comp_apply, hj, MixedTest.join_first]
        exact RingHom.congr_fun he y
      · intro y
        rw [RingHom.comp_apply, show j (MixedTest.second p R y) = a y from
          MixedTest.join_second _ _ _ _, MixedTest.join_second]
        exact RingHom.congr_fun he y
    rw [eq]
    exact MixedTest.joint_isDeltaMap F F h₁ h₂ hl
  exact (hd.map_frobenius (MixedTest.first p R x)).trans (by rw [RingHom.comp_apply, hj])

/-- Paper: ADII §9.5, p. 29. Independent toric lifts on the three slots.
All toric specializations to a common test respect the resulting δ-ring. -/
public theorem joint_delta (F : ZFrame d R) (G : ZFrame e R) (H : ZFrame k R) (p : ℕ)
    [Fact p.Prime] :
    ∃ _ : DeltaRing p P₃(p, R),
      (∀ i, DeltaRing.delta p (first p R (F.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (second p R (G.x (MvPolynomial.X i))) = 0) ∧
      (∀ i, DeltaRing.delta p (third p R (H.x (MvPolynomial.X i))) = 0) ∧
      ∀ (T : PDTest p) (a b c : Ah(R) →+* T.B),
        Endpoints T F G a b → Endpoints T G H b c →
        letI := MixedTest.test_complete_p T
        DeltaRing.IsDeltaMap p (join p (a.comp (constIncl R)) (b.comp (constIncl R))
          (c.comp (constIncl R))) := by
  let A := P₃(p, R)
  have := MixedTest.complete_p p ((R ⊗[ℤ] R) ⊗[ℤ] R)
  obtain ⟨u, hu, hu', hfu⟩ := slot_frob p F (first p R)
  obtain ⟨v, hv, hv', hfv⟩ := slot_frob p G (second p R)
  obtain ⟨w, hw, hw', hfw⟩ := slot_frob p H (third p R)
  let φ := join p u v w
  have h₁ := join_first p u v w
  have h₂ := join_second p u v w
  have h₃ := join_third p u v w
  let π := Ideal.Quotient.mk (pI(p, A))
  let ψ := Ideal.Quotient.powMk p (Ideal.mem_span_singleton_self (p : A))
  have hπ : IsHausdorff (pI(p, A ⧸ pI(p, A))) (A ⧸ pI(p, A)) := by
    have hzero : (p : A ⧸ pI(p, A)) = 0 := by
      rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [hzero, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  have hφ : π.comp φ = ψ := by
    apply joint_ext p
    · intro x
      rw [RingHom.comp_apply, show φ _ = _ from h₁ x, Ideal.Quotient.powMk_apply]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hu x))
    · intro x
      rw [RingHom.comp_apply, show φ _ = _ from h₂ x, Ideal.Quotient.powMk_apply]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hv x))
    · intro x
      rw [RingHom.comp_apply, show φ _ = _ from h₃ x, Ideal.Quotient.powMk_apply]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hw x))
  have hl : DeltaRing.IsFrobeniusLift p φ := (DeltaRing.isFrobeniusLift_iff_mk_eq _).mpr
    fun x => (RingHom.congr_fun hφ x).trans (Ideal.Quotient.powMk_apply _ _ _)
  have hp := joint_regular F p
  let δ := DeltaRing.ofFrobeniusLift hp φ hl
  have hz (x : A) (he : φ x = x ^ p) : DeltaRing.delta p x = 0 := by
    apply hp.left
    exact (DeltaRing.natCast_mul_delta_ofFrobeniusLift hp φ hl x).trans
      ((sub_eq_zero.mpr he).trans (mul_zero _).symm)
  refine ⟨δ, fun i => hz _ ((h₁ _).trans (hu' i)), fun i => hz _ ((h₂ _).trans (hv' i)),
    fun i => hz _ ((h₃ _).trans (hw' i)), ?_⟩
  intro T a b c ab bc
  have := MixedTest.test_complete_p T
  let f := join p (a.comp (constIncl R)) (b.comp (constIncl R)) (c.comp (constIncl R))
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius T.preg, DeltaRing.frobenius_ofFrobeniusLift]
  apply joint_ext p
  · intro x
    rw [RingHom.comp_apply, show φ _ = _ from h₁ x]
    exact hfu T f a ⟨ab.first, ab.first, fun y => by rw [sub_self]; exact T.J.zero_mem,
      ab.x, ab.x⟩ (RingHom.ext (join_first _ _ _ _)) x
  · intro x
    rw [RingHom.comp_apply, show φ _ = _ from h₂ x]
    exact hfv T f b ⟨ab.second, ab.second, fun y => by rw [sub_self]; exact T.J.zero_mem,
      ab.y, ab.y⟩ (RingHom.ext (join_second _ _ _ _)) x
  · intro x
    rw [RingHom.comp_apply, show φ _ = _ from h₃ x]
    exact hfw T f c ⟨bc.second, bc.second, fun y => by rw [sub_self]; exact T.J.zero_mem,
      bc.y, bc.y⟩ (RingHom.ext (join_third _ _ _ _)) x

end Frobenius
end MixedTriple
end Masullo.ADII.Scholze
