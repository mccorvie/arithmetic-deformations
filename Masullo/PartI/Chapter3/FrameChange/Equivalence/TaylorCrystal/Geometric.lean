module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.WittTest
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cover
import Mathlib.RingTheory.Smooth.AdicCompletion
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts

/-! Complete I.3.5.7, p. 112. The mixed cover lifts every perfect
geometric point of the closed fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest
open scoped TensorProduct
attribute [local instance] wittDelta
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
variable {d e k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {K : Type} [Field K] [CharP K p] [PerfectRing K p]
local notation "W" => WittVector p K
local notation "I" => Ideal.span {(p : W)}

/-- The closed fibre of any test has the same geometric points as
the quotient by the PD ideal and p. -/
theorem vanishes (T : PDTest p) (a : T.B →+* K) (ha : a T.q = 1)
    (z : T.B) (hz : z ∈ T.J) : a z = 0 := by
  obtain ⟨y, hy⟩ := QCrys.mem_frobeniusPreimageIdeal.mp (T.pre hz)
  have h := congrArg a hy
  rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, CharP.cast_eq_zero,
    zero_mul, add_zero, map_mul, QCrys.map_qInteger, ha, QCrys.qInteger_one_left,
    CharP.cast_eq_zero, zero_mul] at h
  exact eq_zero_of_pow_eq_zero h

private theorem lift_label (F : ZFrame d R) (b : R →+* W) :
    ∃ f : R →+* W, (∀ i, delta p (f (F.x (MvPolynomial.X i))) = 0) ∧
      ∀ x, Ideal.Quotient.mk I (f x) = Ideal.Quotient.mk I (b x) := by
  let P := MvPolynomial (Fin d) ℤ
  let t : Fin d → W := fun i => WittVector.teichmuller p ((b (F.x (MvPolynomial.X i))).coeff 0)
  let c : P →+* W := (MvPolynomial.aeval t).toRingHom
  let π := Ideal.Quotient.mk I
  have he : π.comp c = (π.comp b).comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n
      rw [show (MvPolynomial.C n : P) = (n : P) from map_intCast MvPolynomial.C n,
        map_intCast, map_intCast]
    · intro i
      change π (MvPolynomial.aeval t (MvPolynomial.X i)) = π (b (F.x (MvPolynomial.X i)))
      rw [MvPolynomial.aeval_X]
      apply Ideal.Quotient.eq.mpr
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact WittVector.teichmuller_coeff_zero p _
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P W := c.toAlgebra
  have : Algebra.Etale P R := F.etale
  let s : R →ₐ[P] W ⧸ I := { π.comp b with commutes' := fun z => (RingHom.congr_fun he z).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  refine ⟨f.toRingHom, fun i => ?_, fun x => AlgHom.congr_fun hf x⟩
  exact (congrArg (delta p) ((f.commutes (MvPolynomial.X i)).trans (MvPolynomial.aeval_X t i))).trans
    (delta_teichmuller p K _)

private theorem toric_lift (F : ZFrame d R) (b : Ah(R) →+* W)
    (hb : b (algebraMap S Ah(R) Polynomial.X) = 1) :
    ∃ l : Ah(R) →+* W, l (algebraMap S Ah(R) Polynomial.X) = 1 ∧
      (∀ i, delta p (l (F.lift.t i)) = 0) ∧ ∀ x, b x - l x ∈ I := by
  obtain ⟨c, hc, hπ⟩ := lift_label F (b.comp (constIncl R))
  obtain ⟨l, hl, he⟩ := lift_exists I c 1 (by rw [sub_self]; exact Ideal.zero_mem _)
  refine ⟨l, hl, fun i => ?_, ?_⟩
  · have ht : F.lift.t i = constIncl R (F.x (MvPolynomial.X i)) :=
      congrArg (algebraMap (S ⊗[ℤ] R) Ah(R)) (F.lift_g_X i)
    rw [ht, he]
    exact hc i
  · let π := Ideal.Quotient.mk I
    have eq : π.comp b = π.comp l := by
      apply lift_ext (⊥ : Ideal (W ⧸ I))
      · rw [RingHom.comp_apply, hb, map_one, sub_self]; exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, RingHom.comp_apply, hb, hl]
      · intro x
        rw [RingHom.comp_apply, RingHom.comp_apply, he]
        exact (hπ x).symm
    exact fun x => Ideal.Quotient.eq.mp (RingHom.congr_fun eq x)

/-- A perfect geometric point of any test factors through a
source-frame test with underlying ring W(K). -/
theorem factor_geometric (F : ZFrame d R) (X : PDChart R p)
    (a : X.test.B →+* K) (ha : a X.test.q = 1) :
    ∃ (Y : (framed F p).FullSubcategory) (f : X ⟶ Y.obj) (r : Y.obj.test.B →+* K),
      r.comp f.map = a := by
  obtain ⟨b, hb, hφ, ht⟩ := exists_witt_lift X.test.preg a
  have hq : b X.test.q = 1 := by rw [ht _ X.test.toric, ha, map_one]
  have hd : IsDeltaMap p b := by
    rw [isDeltaMap_iff_comp_frobenius (witt_regular p K), show
      DeltaRing.frobenius p W = WittVector.frobenius from
        DeltaRing.frobenius_ofFrobeniusLift _ _ _]
    exact RingHom.ext hφ
  have hi : X.test.J ≤ (I).comap b := by
    intro z hz
    rw [Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, hb]
    exact vanishes X.test a ha z hz
  obtain ⟨l, hl, hδ, he⟩ := toric_lift F (b.comp X.lift) (by rw [RingHom.comp_apply, X.base, hq])
  let Y : (framed F p).FullSubcategory := ⟨⟨wittTest p K, l, hl⟩, hδ⟩
  exact ⟨Y, ⟨b, hd, hi, hq, he⟩, WittVector.constantCoeff, RingHom.ext hb⟩

/-- Every perfect geometric point on the closed fibre of a mixed pair
extends across the actual map from the pair to the triple. -/
theorem lift_pair (F : ZFrame d R) {G : ZFrame e R} {H : ZFrame k R}
    (A : MixedTest G H p) (E : MixedTriple F G H p)
    (a : A.test.B →+* K) (ha : a A.test.q = 1) :
    ∃ b : E.test.B →+* K, b.comp (A.toTest E.bc) = a := by
  obtain ⟨Y, f, r, he⟩ := factor_geometric F (pair A) a ha
  obtain ⟨u, ⟨hu, _⟩, _⟩ := factor A E f
  exact ⟨r.comp u.hom.map, (congrArg (fun z => r.comp (PDChart.Hom.map z)) hu).trans he⟩

end Masullo.ADII.Scholze.TaylorCrystal
