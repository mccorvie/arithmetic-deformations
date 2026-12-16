module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RelativeMap

/-! Complete I.3.5.7, p. 112. Comparison from the relative presentation
to the mixed cover at each joint precision. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {d e k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  (F : ZFrame d R) {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "P(" L ")" => MvPolynomial (Fin d × ℕ) L

/-- Relative equations for adjoining an F-point to a (G,H)-pair. -/
@[expose] def equations (n : ℕ) : Ideal P(A.test.B ⧸ I(A.test) ^ n) :=
  Ideal.span (Set.range (reduced A.test.preg A.test.q
    (fun i => A.left (F.lift.t i)) (Ideal.Quotient.mk (I(A.test) ^ n))))

theorem flat_equations (n : ℕ) :
    Module.Flat (A.test.B ⧸ I(A.test) ^ n)
      (P(A.test.B ⧸ I(A.test) ^ n) ⧸ equations F A n) := by
  apply flat_thick _ _ A.test.toric
  refine ⟨n, ?_⟩
  have h := Ideal.map_quotient_self (I(A.test) ^ n)
  rw [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one] at h
  exact h

variable {F} (E : MixedTriple F G H p)

/-- Evaluate the variables in the universal mixed triple. -/
@[expose] def tripleEval : P(A.test.B) →+* E.test.B :=
  evaluate (A.toTest E.bc) (fun i => A.left (F.lift.t i)) (fun i => E.left (F.lift.t i))

private theorem triple_kill (i : Fin d × ℕ) :
    tripleEval A E (relation (Fin d) A.test.preg A.test.q
      (fun j => A.left (F.lift.t j)) i.1 i.2) = 0 := by
  apply evaluate_relation _ _ _ (A.toTest_spec E.bc).1
    (show A.toTest E.bc A.test.q = E.test.q from (includePair A E).toric) E.ab.x
  intro j
  rw [← RingHom.comp_apply, (A.toTest_spec E.bc).2.2.1]
  exact E.ab.agree _

private def finiteEval (n : ℕ) : P(A.test.B ⧸ I(A.test) ^ n) →+* E.test.B ⧸ I(E.test) ^ n :=
  eval₂Hom (reduction A E n) (fun i => Ideal.Quotient.mk _ (tripleEval A E (X i)))

private theorem finite_comp (n : ℕ) :
    (finiteEval A E n).comp (MvPolynomial.map (Ideal.Quotient.mk (I(A.test) ^ n))) =
      (Ideal.Quotient.mk (I(E.test) ^ n)).comp (tripleEval A E) := by
  apply ringHom_ext
  · intro b
    rw [RingHom.comp_apply, map_C, finiteEval, eval₂Hom_C, RingHom.comp_apply, tripleEval,
      evaluate_coeff]
    rfl
  · intro i
    rw [RingHom.comp_apply, map_X, finiteEval, eval₂Hom_X']
    rfl

/-- Natural comparison to the actual mixed cover modulo (p,h)^n. -/
def specialize (n : ℕ) :
    (P(A.test.B ⧸ I(A.test) ^ n) ⧸ equations F A n) →+* E.test.B ⧸ I(E.test) ^ n :=
  Ideal.Quotient.lift _ (finiteEval A E n) (by
    change equations F A n ≤ RingHom.ker (finiteEval A E n)
    unfold equations
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [reduced, ← RingHom.comp_apply, finite_comp, RingHom.comp_apply, triple_kill, map_zero])

theorem specialize_coeff (n : ℕ) (b : A.test.B ⧸ I(A.test) ^ n) :
    specialize A E n (Ideal.Quotient.mk _ (C b)) = reduction A E n b := by
  rw [specialize, Ideal.Quotient.lift_mk, finiteEval, eval₂Hom_C]

/-- The presentation comparison suffices to give faithful flatness,
since the actual map already lifts every geometric point. -/
theorem faithfullyFlat_of_specialize_bijective (n : ℕ)
    (h : Function.Bijective (specialize A E n)) : (reduction A E n).FaithfullyFlat := by
  apply (reduction_faithfullyFlat_iff A E n).mpr
  let a := algebraMap (A.test.B ⧸ I(A.test) ^ n)
    (P(A.test.B ⧸ I(A.test) ^ n) ⧸ equations F A n)
  have he : reduction A E n = (specialize A E n).comp a :=
    RingHom.ext fun b => (specialize_coeff A E n b).symm
  rw [he]
  have ha : a.Flat := RingHom.flat_algebraMap_iff.mpr (flat_equations F A n)
  exact ha.comp (RingHom.Flat.of_bijective h)

/-- The finite comparison on an integral polynomial representative. -/
theorem specialize_poly (n : ℕ) (z : P(A.test.B)) :
    specialize A E n (Ideal.Quotient.mk _ (MvPolynomial.map
      (Ideal.Quotient.mk (I(A.test) ^ n)) z)) =
        Ideal.Quotient.mk _ (tripleEval A E z) := by
  rw [specialize, Ideal.Quotient.lift_mk]
  exact RingHom.congr_fun (finite_comp A E n) z

end Masullo.ADII.Scholze.TaylorCrystal.Relative
