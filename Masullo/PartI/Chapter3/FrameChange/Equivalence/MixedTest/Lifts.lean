module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Rescale
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Flat.TorsionFree

/-! Complete, Part I, Chapter 3.

ADII Lemma 9.5.1, pp. 29–30. Construct the two maps from the h-completion
and use initiality to evaluate the mixed envelope in a rescaled lattice. -/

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

local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X

variable {B : Type} [CommRing B]

/-- Give the test its flat scalar map from the p-adic integers. -/
public theorem exists_flat_map (T : PDTest p) : ∃ f : ℤ_[p] →+* T.B, f.Flat := by
  have := test_complete_p T
  let e (n : ℕ) : ℤ ⧸ pI(p, ℤ) ^ n ≃+* ZMod (p ^ n) :=
    (Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_pow, Nat.cast_pow])).trans
      (Int.quotientSpanNatEquivZMod (p ^ n))
  let u (n : ℕ) : ℤ_[p] →+* ℤ ⧸ pI(p, ℤ) ^ n :=
    ((e n).symm : ZMod (p ^ n) →+* _).comp
      (PadicInt.toZModPow n)
  have hu {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorPow (pI(p, ℤ)) h).comp (u n) = u m := by
    unfold u
    rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
    exact congrArg (fun g : ZMod (p ^ n) →+* _ => g.comp (PadicInt.toZModPow n))
      (Subsingleton.elim _ _)
  let f := AdicCompletion.liftRingHom (pI(p, ℤ)) u hu
  have hm : (pI(p, ℤ)).map (Int.castRingHom T.B) ≤ pI(p, T.B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨_, padic_flat T ((AdicCompletion.liftOfComplete _ hm).comp f)⟩

private theorem map_h (a : Ah(R) →+* B) (I : Ideal B) (ha : a Q(R) - 1 ∈ I) :
    (hIdeal(S ⊗[ℤ] R)).map (algebraMap (S ⊗[ℤ] R) Ah(R)) ≤ I.comap a := by
  rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  change a (algebraMap S Ah(R) (Polynomial.X - 1)) ∈ I
  rw [map_sub, map_one, map_sub, map_one]
  exact ha

/-- Uniqueness of substitution in the completed constant lift. -/
public theorem lift_ext (I : Ideal B) [IsHausdorff I B] {a b : Ah(R) →+* B}
    (ha : a Q(R) - 1 ∈ I) (hq : a Q(R) = b Q(R))
    (hc : ∀ x, a (constIncl R x) = b (constIncl R x)) : a = b := by
  refine AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (map_h a I ha)
    (map_h b I (hq ▸ ha)) (Algebra.TensorProduct.ringHom_ext ?_ (RingHom.ext hc))
  apply Polynomial.ringHom_ext
  · intro n
    rw [show (Polynomial.C n : S) = (n : S) from map_intCast Polynomial.C n,
      map_intCast, map_intCast]
  · rw [IsScalarTower.algebraMap_apply S (S ⊗[ℤ] R) Ah(R)] at hq
    exact hq

/-- Substitution in the h-completion into a complete target. -/
public theorem lift_exists (I : Ideal B) [IsAdicComplete I B] (a : R →+* B) (q : B)
    (hq : q - 1 ∈ I) :
    ∃ f : Ah(R) →+* B, f Q(R) = q ∧ ∀ x, f (constIncl R x) = a x := by
  let D := S ⊗[ℤ] R
  let g : D →+* B :=
    (Algebra.TensorProduct.lift (Polynomial.aeval q) a.toIntAlgHom
      (fun _ _ => Commute.all _ _)).toRingHom
  have hg : g (algebraMap S D Polynomial.X) = q := by
    change Algebra.TensorProduct.lift _ _ _ (Polynomial.X ⊗ₜ[ℤ] (1 : R)) = _
    rw [Algebra.TensorProduct.lift_tmul, Polynomial.aeval_X, map_one, mul_one]
  have hmap : (hIdeal(D)).map g ≤ I := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, h,
      map_sub, map_one, map_sub, map_one, hg]
    exact hq
  refine ⟨AdicCompletion.liftOfComplete g hmap, ?_, fun x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S D Ah(R), AdicCompletion.liftOfComplete_algebraMap, hg]
  · rw [constIncl, RingHom.comp_apply, AdicCompletion.liftOfComplete_algebraMap]
    change Algebra.TensorProduct.lift _ _ _ ((1 : S) ⊗ₜ[ℤ] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

/-- Build both endpoints directly from the two constant maps of a test. -/
public theorem endpoints_of_constants (T : PDTest p) (F : ZFrame d R) (G : ZFrame e R)
    (a b : R →+* T.B) (hab : ∀ x, a x - b x ∈ T.J)
    (ha : ∀ i, DeltaRing.delta p (a (F.x (MvPolynomial.X i))) = 0)
    (hb : ∀ i, DeltaRing.delta p (b (G.x (MvPolynomial.X i))) = 0) :
    ∃ f g : Ah(R) →+* T.B, Endpoints T F G f g ∧
      (∀ x, f (constIncl R x) = a x) ∧ (∀ x, g (constIncl R x) = b x) := by
  let I := Ideal.span {(p : T.B), T.q - 1}
  have := T.complete
  have hq : T.q - 1 ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨f, hf, hfa⟩ := lift_exists I a T.q hq
  obtain ⟨g, hg, hgb⟩ := lift_exists I b T.q hq
  refine ⟨f, g, ⟨hf, hg, ?_, ?_, ?_⟩, hfa, hgb⟩
  · let π := Ideal.Quotient.mk T.J
    have he : π.comp f = π.comp g := by
      apply lift_ext ⊥
      · rw [RingHom.comp_apply, hf, ← map_one π, ← map_sub, Ideal.mem_bot,
          Ideal.Quotient.eq_zero_iff_mem]
        exact T.base
      · rw [RingHom.comp_apply, RingHom.comp_apply, hf, hg]
      · intro x
        rw [RingHom.comp_apply, RingHom.comp_apply, hfa, hgb]
        exact Ideal.Quotient.eq.mpr (hab x)
    exact fun x => Ideal.Quotient.eq.mp (RingHom.congr_fun he x)
  · intro i
    have he : F.lift.t i = constIncl R (F.x (MvPolynomial.X i)) := by
      rw [EtaleFrame.t, F.lift_g_X]
      rfl
    rw [he, hfa]
    exact ha i
  · intro i
    have he : G.lift.t i = constIncl R (G.x (MvPolynomial.X i)) := by
      rw [EtaleFrame.t, G.lift_g_X]
      rfl
    rw [he, hgb]
    exact hb i


variable {F : ZFrame d R} {G : ZFrame e R}

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. On a lattice where the parameter is p²z,
the two ordinary substitutions extend through the universal mixed envelope. -/
public theorem evaluate_rescaled (E : MixedTest F G p) [IsAdicComplete (pI(p, B)) B]
    (hp : IsRegular (p : B)) (r : Ah(R) →+* B) (z : B)
    (hz : r Q(R) = 1 + p * (p * z)) :
    ∃ g : E.test.B →+* B, g.comp E.left = r ∧ g.comp E.right = r := by
  let a := r.comp (constIncl R)
  let m := join p a a
  obtain ⟨δ, hF, hG⟩ := joint_delta F G p
  obtain ⟨T, f, v, hf, hJ, hv, hq⟩ := rescaled_test hp m z
  let u := f.comp (first p R)
  let w := f.comp (second p R)
  have hag (x) : u x - w x ∈ T.J := by
    change f _ - f _ ∈ _
    rw [← map_sub]
    apply hJ
    rw [map_sub, show m (first p R x) = a x from join_first _ _ _ _,
      show m (second p R x) = a x from join_second _ _ _ _, sub_self]
    exact Ideal.zero_mem _
  obtain ⟨l, k, c, hl, hk⟩ := endpoints_of_constants T F G u w hag
    (fun i => (hf.map_delta _).symm.trans (by rw [hF, map_zero]))
    (fun i => (hf.map_delta _).symm.trans (by rw [hG, map_zero]))
  obtain ⟨s, ⟨_, _, hs, hs'⟩, _⟩ := E.universal T l k c
  have hmem : r Q(R) - 1 ∈ pI(p, B) := by
    rw [hz, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  refine ⟨v.comp s, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hs]
    symm
    refine lift_ext _ hmem ?_ (fun x => ?_)
    · rw [RingHom.comp_apply, c.first, hq, hz]
    · rw [RingHom.comp_apply, hl]
      exact ((RingHom.congr_fun hv (first p R x)).trans (join_first p a a x)).symm
  · rw [RingHom.comp_assoc, hs']
    symm
    refine lift_ext _ hmem ?_ (fun x => ?_)
    · rw [RingHom.comp_apply, c.second, hq, hz]
    · rw [RingHom.comp_apply, hk]
      exact ((RingHom.congr_fun hv (second p R x)).trans (join_second p a a x)).symm

/-- Paper: Complete §I.3.5.7. At h = 0 the mixed test admits the ordinary
augmentation to the p-completion of R, even for different frames. -/
public theorem augmentation (E : MixedTest F G p) :
    ∃ g : E.test.B →+* pc(p, R), g E.test.q = 1 ∧
      (∀ x, g (E.left (constIncl R x)) = algebraMap R pc(p, R) x) ∧
      (∀ x, g (E.right (constIncl R x)) = algebraMap R pc(p, R) x) := by
  have := complete_p p R
  have hp := frame_regular F p
  obtain ⟨r, hr, hc⟩ := lift_exists (pI(p, pc(p, R))) (algebraMap R pc(p, R)) 1
    (by rw [sub_self]; exact Ideal.zero_mem _)
  obtain ⟨g, hl, hk⟩ := E.evaluate_rescaled (regular_p p hp) r 0 (by rw [hr, mul_zero, mul_zero, add_zero])
  exact ⟨g, (congrArg g E.endpoints.first).symm.trans ((RingHom.congr_fun hl _).trans hr),
    fun x => (RingHom.congr_fun hl _).trans (hc x), fun x => (RingHom.congr_fun hk _).trans (hc x)⟩

/-- The mixed test is nonzero whenever the completed special fibre is nonzero. -/
public theorem nontrivial (E : MixedTest F G p) [Nontrivial pc(p, R)] : Nontrivial E.test.B :=
  E.augmentation.choose.domain_nontrivial

end MixedTest
end Masullo.ADII.Scholze
