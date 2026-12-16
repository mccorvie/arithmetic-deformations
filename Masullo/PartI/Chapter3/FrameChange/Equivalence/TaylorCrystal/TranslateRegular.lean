module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonEvaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairCoordinate
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairAverage
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Complete I.3.5.7. The Frobenius translates of the prism generator
are regular on the charts and on their relative presentations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing Relative MixedTest
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R} {T U : PDTest p}
local notation "S" => Polynomial ℤ
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "B(" p "," R ")" => AdicCompletion (Ideal.span {(p : D(R)),algebraMap S D(R) h}) D(R)

theorem regular_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) {a : A}
    (ha : IsRegular a) : IsRegular (e a) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  dsimp only at h
  rw [← map_mul,← map_mul] at h
  exact congrArg e (ha.left (e.injective h))

private theorem scalar_regular {A : Type} [CommRing A] [Algebra S A]
    (E : EtaleFrame d A) (I : Ideal A) {s : S} (hs : s ≠ 0) :
    IsRegular (algebraMap A (AdicCompletion I A) (algebraMap S A s)) := by
  let : Algebra (MvPolynomial (Fin d) S) A := E.g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) S) A := E.etale
  have : IsNoetherianRing A := sec9h_chart_noetherian E
  have hp : algebraMap S (MvPolynomial (Fin d) S) s ≠ 0 :=
    fun h0 => hs (MvPolynomial.C_injective (Fin d) S (h0.trans (map_zero _).symm))
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := A) (IsRegular.of_ne_zero hp)
  change IsLeftRegular (E.g (algebraMap S _ s)) at hr
  rw [E.g.commutes] at hr
  exact isLeftRegular_iff_isRegular.mp
    (Module.Flat.isSMulRegular_of_isRegular (M := AdicCompletion I A)
      (isLeftRegular_iff_isRegular.mp hr))

theorem translate_eq (T : PDTest p) (n : ℕ) :
    (DeltaRing.frobenius p _)^[n] (QCrys.qInteger T.q p) =
      QCrys.qInteger (T.q ^ (p^n)) p := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,pow_zero,pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,QCrys.map_qInteger,map_pow,
      DeltaRing.frobenius_apply_of_delta_eq_zero T.toric,← pow_mul,← pow_succ']

theorem Chart.translates (C : Chart F p) : RegularTranslates C.T := by
  intro n
  rw [translate_eq]
  have ht : C.ring (algebraMap D(R) B(p,R) (algebraMap S D(R) Polynomial.X)) = C.T.q := by
    rw [← C.coeff,← IsScalarTower.algebraMap_apply]
    exact C.point.first
  have hn : QCrys.qInteger ((Polynomial.X : S) ^ (p^n)) p ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.evalRingHom (1 : ℤ)) h
    rw [QCrys.map_qInteger,map_pow,show Polynomial.evalRingHom (1 : ℤ) Polynomial.X = 1 from Polynomial.eval_X,one_pow,
      QCrys.qInteger_one_left,map_zero] at e
    exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.mp e)
  rw [← ht,← map_pow,← QCrys.map_qInteger]
  apply regular_equiv
  rw [← map_pow,← QCrys.map_qInteger,← map_pow,← QCrys.map_qInteger]
  exact scalar_regular F.lift _ hn

theorem RegularTranslates.transfer (h : RegularTranslates T) (f : T.B →+* U.B)
    (hq : f T.q = U.q) (hf : ∀ x, IsRegular x → IsRegular (f x)) :
    RegularTranslates U := by
  intro n
  have hs := h n
  rw [translate_eq] at hs ⊢
  rw [← hq,← map_pow,← QCrys.map_qInteger]
  exact hf _ hs

theorem pair_translates (A : MixedTest F G p) : RegularTranslates A.test := by
  obtain ⟨C⟩ := chart_exists (p := p) G
  obtain ⟨f,hf,hfa⟩ := C.exists_map A.right A.endpoints.second A.endpoints.y
  apply C.translates.transfer f (C.right_q A hfa)
  intro x hx
  obtain ⟨e,he⟩ := C.pair_iso A f hf hfa
  let c := fun i => C.a (F.lift.t i)
  have h : e (base C.T c x) = f x :=
    (RingHom.congr_fun he (MvPolynomial.C x)).trans (evaluate_coeff _ _ _ _)
  rw [← h]
  exact regular_equiv _ (regular_base C.T c x hx)

end Masullo.ADII.Scholze.TaylorCrystal
