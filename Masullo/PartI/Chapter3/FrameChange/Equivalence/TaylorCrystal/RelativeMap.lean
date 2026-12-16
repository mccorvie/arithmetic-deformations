module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RelativeFlat
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Surjection

/-! Complete I.3.5.7, p. 112. Evaluation of the relative δ-presentation
in the actual mixed triple. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MvPolynomial
variable {ι : Type} {p : ℕ} [Fact p.Prime] {T U : PDTest p}
  (f : T.B →+* U.B) (c : ι → T.B) (x : ι → U.B)

private def quotientValue (U : PDTest p) (z : U.B) :=
  QCrys.gamma p U.q z + delta p z

/-- Evaluate the new variables in a test with the prescribed source point. -/
def evaluate : MvPolynomial (ι × ℕ) T.B →+* U.B :=
  eval₂Hom f fun i => match i.2 with
    | 0 => x i.1
    | n+1 => (delta p)^[n] (quotientValue U (x i.1 - f (c i.1)))

@[simp] theorem evaluate_coeff (b : T.B) : evaluate f c x (C b) = f b := by
  rw [evaluate, eval₂Hom_C]

@[simp] theorem evaluate_zero (i : ι) : evaluate f c x (X (i,0)) = x i := by
  rw [evaluate, eval₂Hom_X']

private theorem evaluate_pos (i : ι) (n : ℕ) :
    evaluate f c x (X (i,n+1)) = (delta p)^[n] (quotientValue U (x i - f (c i))) := by
  rw [evaluate, eval₂Hom_X']

theorem evaluate_delta (hf : IsDeltaMap p f) (hx : ∀ i, delta p (x i) = 0) :
    letI := structureMap ι T.preg
    IsDeltaMap p (evaluate f c x) := by
  let := structureMap ι T.preg
  apply (isDeltaMap_iff_comp_frobenius U.preg _).mpr
  apply ringHom_ext
  · intro b
    rw [RingHom.comp_apply, RingHom.comp_apply, ← (coeff ι T.preg).map_frobenius,
      evaluate_coeff, evaluate_coeff, hf.map_frobenius]
  · intro j
    have he : evaluate f c x (next ι T.B j) = delta p (evaluate f c x (X j)) := by
      rcases j with ⟨i,_|n⟩
      · rw [next, ite_eq_left rfl, map_zero, evaluate_zero, hx]
      · simp only [next, Nat.succ_ne_zero, ↓reduceIte, evaluate_pos, Function.iterate_succ_apply']
    rw [RingHom.comp_apply, RingHom.comp_apply, DeltaRing.frobenius_apply, map_add, map_pow,
      map_mul, map_natCast, variable_delta ι T.preg, he, DeltaRing.frobenius_apply]

/-- All the equations hold integrally, before any finite reduction. -/
theorem evaluate_relation (hf : IsDeltaMap p f) (hq : f T.q = U.q)
    (hx : ∀ i, delta p (x i) = 0) (hc : ∀ i, x i - f (c i) ∈ U.J) (i : ι) (n : ℕ) :
    evaluate f c x (relation ι T.preg T.q c i n) = 0 := by
  let := structureMap ι T.preg
  have hd := evaluate_delta f c x hf hx
  induction n with
  | zero =>
    rw [relation, Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
      evaluate_coeff, hq, evaluate_pos, Function.iterate_zero_apply, hd.map_frobenius,
      map_sub, evaluate_zero, evaluate_coeff]
    exact sub_eq_zero.mpr (QCrys.pAnalog_mul_gamma (U.pre (hc i)))
  | succ n ih =>
    rw [relation, Function.iterate_succ_apply', hd.map_delta,
      show evaluate f c x ((delta p)^[n] _) = 0 from ih, delta_zero]

end Masullo.ADII.Scholze.TaylorCrystal.Relative
