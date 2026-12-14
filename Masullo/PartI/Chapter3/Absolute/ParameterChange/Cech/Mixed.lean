module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Chain

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`), lines 7844–7848.
Pass the cleared identity through scalar fractions and the mixed limit. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open Masullo.ADII.Affine Parameter
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
local notation "T" => U.coeff
local notation "pair" => CompletionPair.localPolynomial U.toPresentation poly

private theorem subst_zero (b : ℤ) (s : IntegralOp U (qPow b)) (a : ℕ × ℕ) (x : T)
    (hx : proj U a x = 0) : proj U a (s.s x) = 0 := s.continuous a x hx

private theorem proj_zero {a c : ℕ × ℕ} (hac : a ≤ c) (x : T) (hx : proj U c x = 0) :
    proj U a x = 0 := by
  have he := ((pair).mixedEquiv x).property a c hac
  exact he.symm.trans ((congrArg (Ideal.Quotient.factorₐ P[e] ((OrderRing.localB U.toPresentation poly).mixedIdeal_antitone hac))
    hx).trans (map_zero _))

-- The proof of the mixed estimate in §I.3.2.3 works for every presentation.
private theorem jackson_mixed_zero (i : Fin e) (ar : ℕ × ℕ)
    (z : U.coeff) :
    let c := CompletionPair.localPolynomial U.toPresentation
      ⟨e, ⟨AlgEquiv.refl⟩⟩
    (c.mixedEquiv z).val (ar.1, 3 * (ar.2 + 1)) = 0 →
    (c.mixedEquiv (U.partialOp i z)).val ar = 0 := by
  let B := U.toAmbient.Bf U.J
  let X := OrderRing.localB U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let c : CompletionPair X Y := CompletionPair.localPolynomial _ _
  let D := c.jacksonD U.toric i
  let : Algebra S (completed B) := jacksonBase (completed B)
  let m := 3 * (ar.2 + 1)
  dsimp only
  intro hz
  have spec := (c.exists_jacksonCcD U.toric i).exists.choose_spec
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val m)
  have hbm : b ∈ Y.mixedIdeal (ar.1, m) := by
    have hh := (c.exists_mixedEquiv.choose_spec z (ar.1, m) 0).mp
      (hz.trans (map_zero (Ideal.Quotient.mk (X.mixedIdeal (ar.1, m)))).symm)
    have hle : Y.HSystem.level m ≤ Y.mixedIdeal (ar.1, m) := le_sup_right
    have hh' : Ideal.Quotient.mk (Y.mixedIdeal (ar.1, m)) b = 0 :=
      (Ideal.Quotient.factor_mk hle b).symm.trans
        ((congrArg (Ideal.Quotient.factor hle) hb).trans
          (hh.trans ((congrArg (Ideal.Quotient.mk _) (map_zero (toCompletion B))).trans
            (map_zero (Ideal.Quotient.mk _)))))
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh'
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hbm
  have hDv : D v ∈ Y.H ar.2 := by
    have hv' : (0 : Y.HLimit).val m = Ideal.Quotient.mk (Y.HSystem.level m) v :=
      (Ideal.Quotient.eq_zero_iff_mem.mpr hv).symm
    have e := spec 0 ar.2 v hv'
    rw [map_zero] at e
    exact Ideal.Quotient.eq_zero_iff_mem.mp e.symm
  have hDu : D u ∈ level (parameter (completed B)) ar.1 := by
    change u ∈ Ideal.span {parameter (completed B)} ^ ar.1 at hu
    rw [Ideal.span_singleton_pow] at hu
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hu
    have hx' : u = h ^ ar.1 • x := by
      rw [hx, Algebra.smul_def, map_pow]
      rfl
    change D u ∈ Ideal.span {parameter (completed B)} ^ ar.1
    rw [hx', map_smul, Ideal.span_singleton_pow]
    refine Ideal.mem_span_singleton.mpr ⟨D x, ?_⟩
    rw [Algebra.smul_def, map_pow]
    rfl
  have hDb : D b ∈ Y.mixedIdeal ar := by
    rw [← huv, map_add]
    exact Submodule.mem_sup.mpr ⟨D u, hDu, D v, hDv, rfl⟩
  change (c.mixedEquiv (c.jacksonCcD U.toric i z)).val ar = 0
  rw [← map_zero (Ideal.Quotient.mk (X.mixedIdeal ar))]
  apply (c.exists_mixedEquiv.choose_spec _ ar 0).mpr
  have hle : Y.HSystem.level ar.2 ≤ Y.mixedIdeal ar := le_sup_right
  exact (congrArg (Ideal.Quotient.factor hle) (spec z ar.2 b hb.symm)).trans
    ((Ideal.Quotient.factor_mk hle (D b)).trans
      ((Ideal.Quotient.eq_zero_iff_mem.mpr hDb).trans
        ((congrArg (Ideal.Quotient.mk _) (map_zero (toCompletion B))).trans
          (map_zero (Ideal.Quotient.mk _))).symm))

private def ContinuousAtZero (f : T → T) : Prop :=
  ∀ a, ∃ c, ∀ x, proj U c x = 0 → proj U a (f x) = 0

private theorem combine {f g : T → T} (hf : ContinuousAtZero U f) (hg : ContinuousAtZero U g)
    (a : ℕ × ℕ) :
    ∃ c, ∀ x, proj U c x = 0 → proj U a (f x) = 0 ∧ proj U a (g x) = 0 := by
  obtain ⟨j, hj⟩ := hf a
  obtain ⟨k, hk⟩ := hg a
  exact ⟨j ⊔ k, fun x hx => ⟨hj _ (proj_zero U le_sup_left x hx),
    hk _ (proj_zero U le_sup_right x hx)⟩⟩

variable (i : Fin e)

private theorem partial_cont : ContinuousAtZero U (U.partialOp i) :=
  fun a => ⟨(a.1, 3 * (a.2 + 1)), jackson_mixed_zero U i a⟩

private theorem pow_cont (m : ℕ) : ContinuousAtZero U (⇑(shift U i ^ m)) := by
  induction m with
  | zero => rw [pow_zero]; exact fun a => ⟨a, fun _ hx => hx⟩
  | succ m ih =>
    intro a
    obtain ⟨j, hj⟩ := partial_cont U i a
    obtain ⟨k, hk⟩ := ih (a ⊔ j)
    refine ⟨k, fun x hx => ?_⟩
    have hz := hk x hx
    have h₁ := proj_zero U (show a ≤ a ⊔ j from le_sup_left) _ hz
    have h₂ := hj _ (proj_zero U le_sup_right _ hz)
    rw [pow_succ', mul_apply_eq_comp, shift_apply, Algebra.smul_def, map_add,
      map_mul, map_mul, h₁, h₂, mul_zero, mul_zero, add_zero]

private theorem geom_cont (m : ℕ) : ContinuousAtZero U (geometric m (shift U i)) := by
  induction m with
  | zero =>
    intro a
    refine ⟨a, fun x _ => ?_⟩
    rw [geometric, Finset.range_zero, Finset.sum_empty, LinearMap.zero_apply, map_zero]
  | succ m ih =>
    intro a
    obtain ⟨c, hc⟩ := combine U ih (pow_cont U i m) a
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := hc x hx
    rw [geometric, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.smul_apply,
      Algebra.smul_def, map_add, map_mul, h₂, mul_zero, add_zero]
    exact h₁

variable (b : ℤ) (s : IntegralOp U (qPow b))

private theorem defect_cont : ContinuousAtZero U (defect U i b s) := by
  intro a
  obtain ⟨j, hj⟩ := geom_cont U i b.natAbs a
  obtain ⟨k, hk⟩ := partial_cont U i j
  obtain ⟨l, hl⟩ := pow_cont U i (-b).toNat a
  obtain ⟨r, hr⟩ := partial_cont U i l
  refine ⟨k ⊔ r, fun x hx => ?_⟩
  have h₁ := hj _ (hk _ (subst_zero U b s k x (proj_zero U le_sup_left x hx)))
  have h₂ := hl _ (subst_zero U b s l _ (hr x (proj_zero U le_sup_right x hx)))
  rw [defect_apply, map_sub, h₁, denominator, LinearMap.smul_apply, Algebra.smul_def,
    map_mul, h₂, mul_zero, sub_zero]

/-- Paper: Proposition I.3.5.2.2, p. 101. The signed Jackson chain rule
on the actual toric ring after passing through both mixed indices. -/
theorem chain_rule (hu : IsUnit (b : T)) (x : T) :
    U.partialOp i (s.s x) = inverse U b hu i (s.s (U.partialOp i x)) := by
  have hd : defect U i b s x = 0 := by
    refine vanish U _ (s.s.toRingHom.comp (algebraMap S T)) ?_
      (defect_scalar U i b s) (defect_cont U i b s) (defect_polynomial U i b s) x
    exact (dvd_sub_left (dvd_refl _)).mp (s.mod_h _)
  apply (geometric_bijective U b hu i).injective
  rw [inverse_spec]
  exact sub_eq_zero.mp ((defect_apply U i b s x).symm.trans hd)

end Masullo.ADII.Scholze.QPowerCech
