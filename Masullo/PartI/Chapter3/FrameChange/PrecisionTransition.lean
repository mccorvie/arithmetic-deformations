module

public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm
import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §9.4, p. 28 (TeX lines 1925–2109). Transition between the finite precision
rings of Lemma 9.4.2 and Theorem 9.4.1.

The precision rings `B_m = A_m[1/(m+1)!]` do not form an inverse system: the reduction
`A_{m+1} → A_m` does not in general extend to `B_{m+1} → B_m`, since `m + 2` need not be
invertible in `B_m` (for `R = ℤ[x]` and `m = 1`, `3` is not a unit in
`B_1 = R[1/2] = ℤ[1/2, x]`). Both `B_{m+1}` and `B_m` map canonically to
`B̃_m = A_m[1/(m+2)!]`; the change of precision `m + 1 → m` of objects over `B_{m+1}` and
`B_m` is compared there (`IsLogFrameChange`, `Sec9h`). The paper's compatibility argument
for the passage from `m + 1` to `m` is on p. 31 (TeX lines 2351–2359). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))

/-- Paper: Complete Theorem I.3.5.6.1, p. 110 (compatibility with change of precision). The image of
`(m+2)!` under the reduction `A_{m+1} → A_m → A_m[1/(m+2)!]` is a unit. -/
theorem precNext_isUnit (R : Type) [CommRing R] (m : ℕ) :
    IsUnit (((IsScalarTower.toAlgHom Ah(R) Am(R, m) Bt(R, m)).comp
      (Ideal.Quotient.factorₐ Ah(R) (Ideal.pow_le_pow_right (Nat.le_succ m))))
        (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m + 1))) := by
  have hu : IsUnit (algebraMap Am(R, m) Bt(R, m) (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_natCast] at hu ⊢
  exact hu

/-- Paper: Complete Theorem I.3.5.6.1, p. 110 (compatibility with change of precision). The reduction
`B_{m+1} = A_{m+1}[1/(m+2)!] → A_m[1/(m+2)!]`, an `A`-algebra map. -/
@[expose] def precNext (R : Type) [CommRing R] (m : ℕ) : Bm(R, m + 1) →ₐ[Ah(R)] Bt(R, m) :=
  IsLocalization.Away.liftAlgHom (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m + 1))
    (precNext_isUnit R m)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110 (compatibility with change of precision). `(m+1)!`
divides `(m+2)!`, hence is a unit in `A_m[1/(m+2)!]`. -/
theorem precWiden_isUnit (R : Type) [CommRing R] (m : ℕ) :
    IsUnit ((IsScalarTower.toAlgHom Ah(R) Am(R, m) Bt(R, m))
        (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))) := by
  exact IsLocalization.Away.isUnit_of_dvd _
    (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (Nat.le_succ (m + 1))))

/-- Paper: Complete Theorem I.3.5.6.1, p. 110 (compatibility with change of precision). The further
localization `B_m = A_m[1/(m+1)!] → A_m[1/(m+2)!]`, an `A`-algebra map. -/
@[expose] def precWiden (R : Type) [CommRing R] (m : ℕ) : Bm(R, m) →ₐ[Ah(R)] Bt(R, m) :=
  IsLocalization.Away.liftAlgHom (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
    (precWiden_isUnit R m)

section Sec9g2HelpersA

/-- Both maps into `A_m[1/(m+2)!]` send the image of `a` to the class of `a`. -/
private theorem sec9g2_precNext_apply (R : Type) [CommRing R] (m : ℕ) (a : Ah(R)) :
    precNext R m (precMap R (m + 1) a) =
      algebraMap Am(R, m) Bt(R, m) (Ideal.Quotient.mk _ a) := by
  rw [precNext, IsLocalization.Away.liftAlgHom_apply, precMap, RingHom.comp_apply,
    IsLocalization.Away.lift_eq]
  rfl

private theorem sec9g2_precWiden_apply (R : Type) [CommRing R] (m : ℕ) (a : Ah(R)) :
    precWiden R m (precMap R m a) =
      algebraMap Am(R, m) Bt(R, m) (Ideal.Quotient.mk _ a) := by
  rw [precWiden, IsLocalization.Away.liftAlgHom_apply, precMap, RingHom.comp_apply,
    IsLocalization.Away.lift_eq]
  rfl

end Sec9g2HelpersA

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Characterizing lemma: on the image of `A`, the two maps
into `A_m[1/(m+2)!]` agree. -/
theorem precNext_precMap (R : Type) [CommRing R] (m : ℕ) (a : Ah(R)) :
    precNext R m (precMap R (m + 1) a) = precWiden R m (precMap R m a) := by
  rw [sec9g2_precNext_apply, sec9g2_precWiden_apply]

section Sec9g2HelpersB

/-- The augmentation `q ↦ 1`, `x ↦ 1` on the polynomial model, with values in `ℚ`. -/
private def sec9g2_augPoly : S ⊗[ℤ] MvPolynomial (Fin 1) ℤ →+* ℚ :=
  (Algebra.TensorProduct.lift (Polynomial.aeval (1 : ℚ))
    (MvPolynomial.aeval (fun _ : Fin 1 => (1 : ℚ))) (fun _ _ => Commute.all _ _)).toRingHom

private theorem sec9g2_augPoly_h :
    sec9g2_augPoly (algebraMap S (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) h) = 0 := by
  simp only [sec9g2_augPoly, h, Algebra.TensorProduct.algebraMap_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
    Algebra.algebraMap_self, RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one, mul_one,
    sub_self]

private theorem sec9g2_augPoly_X :
    sec9g2_augPoly ((1 : S) ⊗ₜ[ℤ] (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)) = 1 := by
  simp only [sec9g2_augPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul, map_one, MvPolynomial.aeval_X, mul_one]

/-- The augmentation on the completed ring. -/
private def sec9g2_aug : Ah(MvPolynomial (Fin 1) ℤ) →+* ℚ :=
  (Ideal.Quotient.lift (hIdeal(S ⊗[ℤ] MvPolynomial (Fin 1) ℤ)) sec9g2_augPoly (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, sec9g2_augPoly_h, mul_zero])).comp (AdicCompletion.evalOneₐ _).toRingHom

private theorem sec9g2_aug_of (a : S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) :
    sec9g2_aug (algebraMap (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) Ah(MvPolynomial (Fin 1) ℤ) a) =
      sec9g2_augPoly a :=
  rfl

private theorem sec9g2_aug_h :
    sec9g2_aug (algebraMap S Ah(MvPolynomial (Fin 1) ℤ) h) = 0 := by
  rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ)
    Ah(MvPolynomial (Fin 1) ℤ), sec9g2_aug_of, sec9g2_augPoly_h]

/-- The augmentation on `A_1`. -/
private def sec9g2_augQuot : Am(MvPolynomial (Fin 1) ℤ, 1) →+* ℚ :=
  Ideal.Quotient.lift _ sec9g2_aug (fun a ha => by
    rw [pow_one] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, sec9g2_aug_h, mul_zero])

private theorem sec9g2_augQuot_isUnit :
    IsUnit (sec9g2_augQuot (((Nat.factorial (1 + 1 + 1) : ℕ)) : Am(MvPolynomial (Fin 1) ℤ, 1))) := by
  rw [map_natCast]
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit

/-- The augmentation on `A_1[1/6]`. -/
private def sec9g2_augLoc : Bt(MvPolynomial (Fin 1) ℤ, 1) →+* ℚ :=
  IsLocalization.Away.lift (((Nat.factorial (1 + 1 + 1) : ℕ)) : Am(MvPolynomial (Fin 1) ℤ, 1))
    sec9g2_augQuot_isUnit

private theorem sec9g2_augLoc_mk (a : Ah(MvPolynomial (Fin 1) ℤ)) :
    sec9g2_augLoc (algebraMap Am(MvPolynomial (Fin 1) ℤ, 1) Bt(MvPolynomial (Fin 1) ℤ, 1)
      (Ideal.Quotient.mk _ a)) = sec9g2_aug a := by
  rw [sec9g2_augLoc, IsLocalization.Away.lift_eq]
  rfl

end Sec9g2HelpersB

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Non-vacuity witness: for `R = ℤ[x]` and `m = 1` the
comparison ring `A_1[1/6] = ℤ[x][1/6]` is nonzero, and the reduction from `B_2` does not
kill the coordinate `x`. -/
theorem precNext_witness :
    Nontrivial Bt(MvPolynomial (Fin 1) ℤ, 1) ∧
      precNext (MvPolynomial (Fin 1) ℤ) 1
        (precMap (MvPolynomial (Fin 1) ℤ) 2 (constIncl _ (MvPolynomial.X 0))) ≠ 0 := by
  refine ⟨sec9g2_augLoc.domain_nontrivial, fun h0 => ?_⟩
  have h1 : sec9g2_aug (constIncl _ (MvPolynomial.X 0)) = 0 :=
    (sec9g2_augLoc_mk _).symm.trans
      ((congrArg sec9g2_augLoc (sec9g2_precNext_apply _ 1 _)).symm.trans
        ((congrArg sec9g2_augLoc h0).trans (map_zero _)))
  have h2 : sec9g2_aug (constIncl _ (MvPolynomial.X 0)) = 1 :=
    (sec9g2_aug_of _).trans sec9g2_augPoly_X
  exact one_ne_zero (h2.symm.trans h1)

/-! ### Complete `q`-PD tests for the mixed comparison (proof of Theorem 9.4.1, (9.5.1)–(9.5.2)) -/

section Mixed
open TauCeti

/-- Paper: Complete proof of Theorem I.3.5.6.1 and (I.3.5.7.5)–(I.3.5.7.7), pp. 110, 113, 114. A complete `q`-PD test
at the prime `p`: a δ-ring `B` with a toric element `q` (`δ(q) = 0`) and an ideal
`J ∋ q - 1` that is closed for the `(p, q-1)`-adic topology, `B` being
`(p, q-1)`-adically complete, `p` and `[p]_q` regular, `J` contained in the Frobenius
preimage of `([p]_q)` and stable under the `q`-divided power `γ`. These are the
targets on which a crystal is evaluated in the mixed completed comparison. -/
structure PDTest (p : ℕ) [Fact p.Prime] where
  /-- The test ring. -/
  B : Type
  /-- It is commutative. -/
  [ring : CommRing B]
  /-- Its δ-structure. -/
  [delta : DeltaRing p B]
  /-- The image of `q`. -/
  q : B
  /-- The PD ideal. -/
  J : Ideal B
  /-- `q` is toric: `δ(q) = 0`. -/
  toric : DeltaRing.delta p q = 0
  /-- `q - 1 ∈ J`. -/
  base : q - 1 ∈ J
  /-- `B` is `(p, q-1)`-adically complete. -/
  complete : IsAdicComplete (Ideal.span {(p : B), q - 1}) B
  /-- `J` is `(p, q-1)`-adically closed. -/
  closed : (⨅ n : ℕ, J ⊔ Ideal.span {(p : B), q - 1} ^ n) = J
  /-- `p` is regular on `B`. -/
  preg : IsRegular (p : B)
  /-- `[p]_q` is regular on `B`. -/
  regular : IsRegular (QCrys.qInteger q p)
  /-- `J` lies in the Frobenius preimage of `([p]_q)`. -/
  pre : J ≤ QCrys.frobeniusPreimageIdeal p q
  /-- `J` is stable under the `q`-divided power. -/
  gamma : ∀ z ∈ J, QCrys.gamma p q z ∈ J

attribute [instance] PDTest.ring PDTest.delta

/-- Paper: Complete proof of Theorem I.3.5.6.1, p. 110. Non-vacuity witness for `PDTest`: complete
`q`-PD tests exist at every prime (e.g. `ℤ_p` with its δ-structure `φ = id`, `q = 1` and
`J = 0`). `Endpoints` and `MixedTransport` are witnessed jointly through
`nonempty_canonicalFrameChange_self` (`Sec9h`), whose `mixed` field produces tests with
endpoints. -/
theorem nonempty_pdTest (p : ℕ) [Fact p.Prime] : Nonempty (PDTest p) := by
  have hp : IsRegular ((p : ℕ) : ℤ_[p]) := PadicInt.isRegular_natCast_p
  have hq : IsRegular (QCrys.qInteger (1 : ℤ_[p]) p) := by
    rw [QCrys.qInteger_one_left]
    exact hp
  have hI : Ideal.span {((p : ℕ) : ℤ_[p]), (1 : ℤ_[p]) - 1} = IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [sub_self, PadicInt.maximalIdeal_eq_span_p, Set.pair_comm, Ideal.span_insert_zero]
  refine ⟨{ B := ℤ_[p], q := 1, J := ⊥, toric := DeltaRing.delta_one, base := ?_, complete := ?_,
            closed := ?_, preg := hp, regular := hq, pre := bot_le, gamma := ?_ }⟩
  · rw [sub_self]; exact Ideal.zero_mem _
  · rw [hI]; infer_instance
  · rw [hI]
    simp only [bot_sup_eq]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  · intro z hz
    rw [Ideal.mem_bot] at hz ⊢
    rw [hz]
    exact QCrys.gamma_zero hq

variable {d d' : ℕ} {R : Type} [CommRing R]

/-- Paper: Complete proof of Theorem I.3.5.6.1 and (I.3.5.7.5)–(I.3.5.7.7), pp. 110, 113, 114. Two evaluations
`a, b : R⟦h⟧ → B` of the completed frame rings into a complete `q`-PD test `T` which
agree modulo `J`, send `q` to the test's `q`, and send the frame coordinates
`x` (via `a`) and `y` (via `b`) to δ-constant (toric) elements. -/
structure Endpoints {p : ℕ} [Fact p.Prime] (T : PDTest p)
    (F : ZFrame d R) (G : ZFrame d' R) (a b : Ah(R) →+* T.B) : Prop where
  /-- `a` sends `q` to the test's `q`. -/
  first : a (algebraMap S Ah(R) Polynomial.X) = T.q
  /-- `b` sends `q` to the test's `q`. -/
  second : b (algebraMap S Ah(R) Polynomial.X) = T.q
  /-- `a` and `b` agree modulo `J`. -/
  agree : ∀ r, a r - b r ∈ T.J
  /-- The coordinates of `F` are toric under `a`. -/
  x : ∀ i, DeltaRing.delta p (a (F.lift.t i)) = 0
  /-- The coordinates of `G` are toric under `b`. -/
  y : ∀ i, DeltaRing.delta p (b (G.lift.t i)) = 0

end Mixed

end Masullo.ADII.Scholze
