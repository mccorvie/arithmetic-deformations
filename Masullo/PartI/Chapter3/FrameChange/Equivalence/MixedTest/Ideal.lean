module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Coproduct
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Complete, Part I, Chapter 3.

ADII v1 §9.5, p. 29, Complete I.3.5.7, p. 111.
The test ideal is generated as a closed q-PD ideal by the diagonal and h.
Its quotient admits the ordinary special-fibre augmentation. -/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTest
open TauCeti
open scoped TensorProduct

local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}

/-- Every nonzero complete test is faithfully flat over the p-adic integers. -/
public theorem padic_faithfullyFlat (T : PDTest p) [Nontrivial T.B] (f : ℤ_[p] →+* T.B) :
    f.FaithfullyFlat := by
  let := f.toAlgebra
  have : Module.Flat ℤ_[p] T.B := padic_flat T f
  have := test_complete_p T
  refine (show Module.FaithfullyFlat ℤ_[p] T.B from ⟨fun m hm => ?_⟩)
  rw [Ideal.smul_top_eq_map, IsLocalRing.eq_maximalIdeal hm, PadicInt.maximalIdeal_eq_span_p,
    Ideal.map_span, Set.image_singleton, map_natCast, Ne, Submodule.restrictScalars_eq_top_iff]
  intro htop
  have h := IsAdicComplete.le_jacobson (pI(p, T.B))
  rw [htop, top_le_iff, ← Ideal.jacobson_bot, Ideal.jacobson_eq_top_iff] at h
  exact bot_ne_top h

/-- Paper: Complete §I.3.5.7. The ideal of the universal test is the least
closed ideal containing the diagonal and h and stable under the q-divided
power wherever it is needed on the test ideal. -/
public theorem ideal_le (E : MixedTest F G p) (K : Ideal E.test.B)
    (hh : E.test.q - 1 ∈ K) (hi : RingHom.ker (multiply p R) ≤ K.comap E.ambient)
    (hg : ∀ z ∈ E.test.J, z ∈ K → QCrys.gamma p E.test.q z ∈ K)
    (hc : (⨅ n : ℕ, K ⊔ ph(p, E.test.B, E.test.q) ^ n) ≤ K) : E.test.J ≤ K := by
  let J := E.test.J ⊓ K
  have hj : (⨅ n : ℕ, J ⊔ ph(p, E.test.B, E.test.q) ^ n) = J := by
    refine le_antisymm (le_inf ?_ ?_) (le_iInf fun _ => le_sup_left)
    · exact (iInf_mono fun _ => sup_le_sup_right (show J ≤ E.test.J from inf_le_left) _).trans
        E.test.closed.le
    · exact (iInf_mono fun _ => sup_le_sup_right (show J ≤ K from inf_le_right) _).trans hc
  let U : PDTest p :=
    { E.test with
      J := J
      base := ⟨E.test.base, hh⟩
      closed := hj
      pre := inf_le_left.trans E.test.pre
      gamma := fun z hz => ⟨E.test.gamma z hz.1, hg z hz.1 hz.2⟩ }
  obtain ⟨δ, hF, hG, ha⟩ := E.ambient_delta
  have hU : RingHom.ker (multiply p R) ≤ U.J.comap E.ambient :=
    fun _ hx => ⟨E.diagonal_le hx, hi hx⟩
  obtain ⟨f, ⟨hf, hJ, hq, hfa⟩, _⟩ := E.universal_ambient hF hG U E.ambient ha hU
  have he : f = RingHom.id E.test.B :=
    (E.universal_ambient hF hG E.test E.ambient ha E.diagonal_le).unique
      ⟨hf, fun _ hx => (hJ hx).1, hq, hfa⟩ ⟨⟨fun _ => rfl⟩, le_rfl, rfl, rfl⟩
  intro x hx
  have h : f x ∈ K := (hJ hx).2
  rwa [he, RingHom.id_apply] at h

section Augmentation

variable {B : Type} [CommRing B]

private theorem closed_ker {A : Type} [CommRing A] [IsHausdorff (pI(p, B)) B]
    {q : A} {g : A →+* B} (hq : g q = 1) :
    (⨅ n : ℕ, RingHom.ker g ⊔ ph(p, A, q) ^ n) ≤ RingHom.ker g := by
  have hm : ph(p, A, q) ≤ (pI(p, B)).comap g := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      map_natCast, map_sub, hq, map_one, sub_self, Set.pair_comm, Ideal.span_insert_zero]
  intro x hx
  rw [RingHom.mem_ker]
  apply IsHausdorff.haus (I := pI(p, B)) inferInstance
  intro n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx n)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, map_add, RingHom.mem_ker.mp ha, zero_add]
  exact Ideal.map_mem_pow_of_le_comap g hm hb

/-- Any ordinary special-fibre specialization killing the diagonal kills
the whole q-PD ideal. The specialization need not be a δ-map. -/
public theorem ideal_le_ker (E : MixedTest F G p) [IsHausdorff (pI(p, B)) B]
    (hp : IsRegular (p : B)) (g : E.test.B →+* B) (hq : g E.test.q = 1)
    (hi : RingHom.ker (multiply p R) ≤ RingHom.ker (g.comp E.ambient)) :
    E.test.J ≤ RingHom.ker g := by
  refine E.ideal_le _ ?_ hi ?_ (closed_ker hq)
  · rw [RingHom.mem_ker, map_sub, map_one, hq, sub_self]
  intro z hz hz'
  have he := congrArg g (QCrys.pAnalog_mul_gamma (E.test.pre hz))
  rw [map_mul, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, map_add,
    DeltaRing.frobenius_apply, map_add, map_pow, RingHom.mem_ker.mp hz',
    zero_pow (Fact.out : p.Prime).ne_zero, zero_add, map_mul, map_natCast,
    mul_add, add_eq_right] at he
  exact hp.left (he.trans (mul_zero _).symm)

/-- Paper: ADII Lemma 9.4.3, p. 29, Complete I.3.5.6.2, p. 111.
The ordinary augmentation realizes completed multiplication on coefficients
and factors through the quotient by the full q-PD ideal. -/
public theorem special_augmentation (E : MixedTest F G p) :
    ∃ g : E.test.B →+* pc(p, R), g.comp E.ambient = multiply p R ∧ E.test.J ≤ RingHom.ker g := by
  have := complete_p p R
  obtain ⟨g, hq, hl, hr⟩ := E.augmentation
  have he : g.comp E.ambient = multiply p R := by
    apply joint_ext p
    · intro x
      rw [RingHom.comp_apply, E.ambient_first, hl, multiply_first]
    · intro x
      rw [RingHom.comp_apply, E.ambient_second, hr, multiply_second]
  exact ⟨g, he, E.ideal_le_ker (regular_p p (frame_regular F p)) g hq (by rw [he])⟩

end Augmentation

/-- The special fibre Rₚ is a retract of the quotient by the test ideal.
In particular this ideal is proper whenever Rₚ is nonzero. -/
public theorem special_retraction (E : MixedTest F G p) :
    ∃ (i : pc(p, R) →+* E.test.B ⧸ E.test.J) (r : E.test.B ⧸ E.test.J →+* pc(p, R)),
      r.comp i = RingHom.id _ := by
  have := complete_p p R
  have := test_complete_p E.test
  obtain ⟨g, he, hj⟩ := E.special_augmentation
  let a := E.ambient.comp (first p R)
  have hm : (pI(p, R)).map a ≤ pI(p, E.test.B) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let f := AdicCompletion.liftOfComplete a hm
  let π := Ideal.Quotient.mk E.test.J
  refine ⟨π.comp f, Ideal.Quotient.lift _ g hj, ?_⟩
  apply AdicCompletion.ringHom_ext (J := pI(p, pc(p, R))) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  refine RingHom.ext fun x => ?_
  change g (f (algebraMap R pc(p, R) x)) = algebraMap R pc(p, R) x
  rw [show f (algebraMap R _ x) = a x from AdicCompletion.liftOfComplete_algebraMap a hm x]
  exact (RingHom.congr_fun he (first p R x)).trans (multiply_first p x)

end Masullo.ADII.Scholze.MixedTest
