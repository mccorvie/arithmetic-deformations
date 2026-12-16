module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CompletedTest
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7, pp. 111–112. Extension of evaluation to the
completed relative presentation and uniqueness on generators. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {d p : ℕ} [Fact p.Prime] (T : PDTest p) (c : Fin d → T.B)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "Q(" T "," c ")" => P(T) ⧸ L(T,c)
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem poly_ext {B : Type} [CommRing B] (I : Ideal B) [IsHausdorff I B]
    {g h : D(T,c) →+* B} (hg : g (base T c T.q) - 1 ∈ I)
    (hh : h (base T c T.q) - 1 ∈ I) (hp : (p : B) ∈ I)
    (he : g.comp (poly T c) = h.comp (poly T c)) : g = h := by
  have aux (f : D(T,c) →+* B) (hf : f (base T c T.q) - 1 ∈ I) :
      (joint T c).map (algebraMap _ (D(T,c))) ≤ I.comap f := by
    rw [map_joint, ← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_pair,
      map_natCast, map_sub, map_one, Ideal.span_le, Set.pair_subset_iff]
    exact ⟨hp,hf⟩
  apply AdicCompletion.ringHom_ext (joint_fg T c) (aux g hg) (aux h hh)
  apply Ideal.Quotient.ringHom_ext
  exact he

variable {T} {U : PDTest p}

private theorem eval_delta_complete (f : T.B →+* U.B) (x : Fin d → U.B)
    (hf : IsDeltaMap p f) (hq : f T.q = U.q) (hx : ∀ i, delta p (x i) = 0)
    (g : D(T,c) →+* U.B) (he : g.comp (poly T c) = evaluate f c x) :
    letI := completedDelta T c
    IsDeltaMap p g := by
  let := structureMap (Fin d) T.preg
  let := completedDelta T c
  let := U.complete
  have hg : g (base T c T.q) = U.q :=
    (RingHom.congr_fun he (C T.q)).trans ((evaluate_coeff f c x _).trans hq)
  have hu : DeltaRing.frobenius p U.B U.q - 1 ∈ I(U) := by
    rw [← map_one (DeltaRing.frobenius p U.B), ← map_sub,
      QCrys.frobenius_sub_one_of_delta_eq_zero U.toric, map_one]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  apply (isDeltaMap_iff_comp_frobenius U.preg _).mpr
  apply poly_ext T c (I(U)) _ _ (Ideal.subset_span (Set.mem_insert ..))
  · rw [RingHom.comp_assoc, ← (poly_delta T c).comp_frobenius,
      ← RingHom.comp_assoc, he, RingHom.comp_assoc, he]
    exact (evaluate_delta f c x hf hx).comp_frobenius
  · rw [RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero (base_toric T c),
      map_pow, hg, ← DeltaRing.frobenius_apply_of_delta_eq_zero U.toric]
    exact hu
  · rw [RingHom.comp_apply,hg]
    exact hu

/-- Evaluate at a prescribed toric point of a target test. -/
theorem extension (f : T.B →+* U.B) (x : Fin d → U.B)
    (hf : IsDeltaMap p f) (hq : f T.q = U.q) (hx : ∀ i, delta p (x i) = 0)
    (hc : ∀ i, x i - f (c i) ∈ U.J) :
    letI := completedDelta T c
    ∃ g : D(T,c) →+* U.B, IsDeltaMap p g ∧ g.comp (poly T c) = evaluate f c x := by
  let := U.complete
  have hk : L(T,c) ≤ RingHom.ker (evaluate f c x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [reduced,MvPolynomial.map_id]
    exact evaluate_relation f c x hf hq hx hc i n
  let a := Ideal.Quotient.lift _ (evaluate f c x) (fun _ hy => hk hy)
  have hm : (joint T c).map a ≤ I(U) := by
    rw [joint, Ideal.map_map, Ideal.map_map]
    have ha : (a.comp ((Ideal.Quotient.mk (L(T,c))).comp C)) = f :=
      RingHom.ext (evaluate_coeff f c x)
    rw [RingHom.comp_assoc,ha,Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one,hq]
  let g := AdicCompletion.liftOfComplete a hm
  have he : g.comp (poly T c) = evaluate f c x := by
    apply RingHom.ext
    intro z
    exact AdicCompletion.liftOfComplete_algebraMap a hm (Ideal.Quotient.mk _ z)
  exact ⟨g,eval_delta_complete c f x hf hq hx g he,he⟩

/-- A δ-endomorphism fixing coefficients and the new toric coordinates
fixes the divided Frobenius variables by cancellation of [p]. -/
theorem endo_eq (T : PDTest p) (c : Fin d → T.B) (g : D(T,c) →+* D(T,c))
    (hg : letI := completedDelta T c; IsDeltaMap p g)
    (hb : ∀ b, g (base T c b) = base T c b)
    (hx : ∀ i, g (poly T c (X (i,0))) = poly T c (X (i,0))) :
    g = RingHom.id _ := by
  let := structureMap (Fin d) T.preg
  let := completedDelta T c
  let := complete T c
  apply poly_ext T c (Ideal.span {(p : D(T,c)), base T c T.q - 1})
  · rw [hb]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · exact Ideal.subset_span (Set.mem_insert ..)
  apply MvPolynomial.ringHom_ext
  · exact hb
  · rintro ⟨i,_|n⟩
    · exact hx i
    change g (poly T c (X (i,n+1))) = poly T c (X (i,n+1))
    induction n with
    | zero =>
      have h := congrArg g (new_relation T c i)
      rw [map_mul, QCrys.map_qInteger, hb, hg.map_frobenius, map_sub, hx, hb,
        ← new_relation T c i] at h
      exact (regular_qInteger T c).left h
    | succ n ih =>
      have h : delta p (poly T c (X (i,n+1))) = poly T c (X (i,n+2)) := by
        rw [← (poly_delta T c).map_delta, variable_delta _ T.preg, next]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← h,hg.map_delta,ih]

end Masullo.ADII.Scholze.TaylorCrystal.Relative
