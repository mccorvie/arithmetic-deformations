module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Scalars
import Masullo.Foundations.Completion.Colon

/-! Compatibility on the completed common block of Complete, Proposition
hRQ.3.5.4.1, p. 106. Shrink the levels by m before dividing by hᵐ. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

local notation "hp" => algebraMap S P[d] h
local notation "hRQ" => Ideal.span {algebraMap S (RQ) h}

private theorem shifted_dvd (r m : ℕ) : h ^ m * a r ∣ a (r + m) := by
  induction m with
  | zero => rw [pow_zero, one_mul, add_zero]
  | succ m ih =>
    rw [pow_succ, mul_right_comm, ← Nat.add_assoc, a_succ]
    exact mul_dvd_mul ih (Dvd.dvd.trans
      (show h ∣ 1 - Polynomial.X from ⟨-1, by rw [h]; ring⟩)
      (one_sub_dvd_one_sub_pow _ _))

private theorem level_le (d m : ℕ) :
    (baseSystem d).level m ≤ Ideal.span {(algebraMap S P[d] h) ^ m} := by
  apply Ideal.span_singleton_le_span_singleton.mpr
  have hd := (dvd_mul_right (h ^ m) (a 0)).trans (shifted_dvd 0 m)
  rw [zero_add] at hd
  rw [← map_pow]
  exact map_dvd (algebraMap S P[d]) hd

private theorem baseColon (d m : ℕ) :
    (baseSystem d).ColonShrinks ((algebraMap S P[d] h) ^ m) := by
  have hh : algebraMap S P[d] h ≠ 0 := by
    intro hz
    have hz' : h = 0 :=
      MvPolynomial.C_injective (Fin d) S (hz.trans (map_zero (algebraMap S P[d])).symm)
    exact (Polynomial.X_sub_C_ne_zero (1 : ℤ)) hz'
  intro r
  refine ⟨r + m, Nat.le_add_right _ _, fun x hx => ?_⟩
  have hd := map_dvd (algebraMap S P[d]) (shifted_dvd r m)
  rw [map_mul, map_pow] at hd
  exact Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left (pow_ne_zero m hh)).mp
    (hd.trans (Ideal.mem_span_singleton.mp hx)))

/-- Polynomial representatives modulo every power of h in the completion
of the common block. This also holds at precision zero. -/
theorem base_polynomial_rep (m : ℕ) (x : (baseSystem d).limit) :
    ∃ (p : P[d]) (y : (baseSystem d).limit),
      x = (baseSystem d).of (hp ^ m) * y + (baseSystem d).of p := by
  let K := Ideal.span {hp ^ m}
  let G := (baseSystem d).addIdeal K
  let z := (baseSystem d).addIdealMap K x
  obtain ⟨p, hp'⟩ := Ideal.Quotient.mk_surjective (z.val m)
  refine ⟨p, ?_⟩
  suffices x - (baseSystem d).of p ∈ Ideal.span {(baseSystem d).of (hp ^ m)} by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp this
    exact ⟨y, sub_eq_iff_eq_add.mp hy⟩
  rw [← (baseSystem d).ker_addIdealMap_span _ (baseColon d m), RingHom.mem_ker,
    map_sub, sub_eq_zero, Masullo.System.addIdealMap_of]
  apply Subtype.ext
  funext n
  change z.val n = Ideal.Quotient.mk (G.level n) p
  rcases le_total n m with hnm | hmn
  · rw [← G.compat z hnm, ← hp', Ideal.Quotient.factor_mk]
  · obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (z.val n)
    have he := G.compat z hmn
    rw [← hq, ← hp', Ideal.Quotient.factor_mk] at he
    rw [← hq, Ideal.Quotient.eq]
    have le : G.level m ≤ G.level n :=
      (show G.level m ≤ K from sup_le (level_le d m) le_rfl).trans le_sup_right
    exact le (Ideal.Quotient.eq.mp he)

private theorem level_lift (m : ℕ) :
    (baseSystem d).level m ≤ (hRQ ^ m).comap F.liftMap.toRingHom := by
  refine (level_le d m).trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  change F.liftMap (hp ^ m) ∈ hRQ ^ m
  rw [map_pow, F.liftMap.commutes, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

private def baseLevel (m : ℕ) : (baseSystem d).limit →+* (RQ) ⧸ hRQ ^ m :=
  (Ideal.quotientMap _ F.liftMap.toRingHom (level_lift F m)).comp
    ((Pi.evalRingHom _ m).comp (baseSystem d).limit.subtype)

private theorem baseLevel_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (hRQ) hmn).comp (baseLevel F n) = baseLevel F m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow (hRQ) hmn
      (Ideal.quotientMap _ _ (level_lift F n) (x.val n)) =
    Ideal.quotientMap _ _ (level_lift F m) (x.val m)
  obtain ⟨p, hp'⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← (baseSystem d).compat x hmn, ← hp', Ideal.Quotient.factor_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

/-- The common cyclotomic polynomial block maps to R⟦h⟧ via the fixed frame. -/
def baseTaylor : (baseSystem d).limit →+* (A) :=
  AdicCompletion.liftRingHom (hRQ) (baseLevel F) (baseLevel_compat F)

theorem baseTaylor_of (p : P[d]) :
    baseTaylor F ((baseSystem d).of p) = algebraMap (RQ) (A) (F.liftMap p) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [baseTaylor, AdicCompletion.evalₐ_liftRingHom]
  exact (AdicCompletion.evalₐ_of (hRQ) n (F.liftMap p)).symm

private theorem base_ext {B : Type} [CommRing B] [Algebra Habiro B]
    [IsHausdorff (Ideal.span {H}) B] (f g : (baseSystem d).limit →+* B)
    (he : ∀ p, f ((baseSystem d).of p) = g ((baseSystem d).of p))
    (hu : f ((baseSystem d).of hp) = algebraMap Habiro B H) (x : (baseSystem d).limit) :
    f x = g x := by
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {H})]
  intro m
  obtain ⟨p, y, hy⟩ := base_polynomial_rep m x
  rw [hy, map_add, map_add, he p, SModEq.sub_mem, add_sub_add_right_eq_sub, map_mul, map_mul,
    ← he (hp ^ m), ← mul_sub, map_pow, map_pow, hu, ← map_pow, ← Algebra.smul_def,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact ⟨_, Submodule.mem_top, rfl⟩

/-- The lift via formal étaleness extends even the completed polynomial
action on each term of the expanded nerve. -/
theorem scalars_base (E : Sm) (a : SimplexCategory) (x : (baseSystem d).limit) :
    scalars F E a (baseTaylor F x) = expand.app ((nerve F E).obj a) (nerveBase F E a x) := by
  let B := ((expandedNerve F).obj E).obj a
  have : IsAdicComplete (Ideal.span {H}) B := completeAlgebra_complete ((nerve F E).obj a)
  apply base_ext ((scalars F E a).comp (baseTaylor F))
    ((expand.app ((nerve F E).obj a)).hom.toRingHom.comp (nerveBase F E a)) _ _ x
  · intro p
    rw [RingHom.comp_apply, baseTaylor_of]
    exact scalars_polynomial F E a p
  · rw [RingHom.comp_apply, baseTaylor_of, F.liftMap.commutes, scalars_parameter]

/-- The comparison on normalized terms is linear for the completed block. -/
theorem strictUnit_base_linear (r : (baseSystem d).limit) :
    (cochainScalars F r).asHom ≫ strictUnit F =
      strictUnit F ≫ (strictScalars F (baseTaylor F r)).asHom :=
  strictUnit_linear_of F _ _ (fun E a => scalars_base F E a r)

end Masullo.ADII.Scholze.RelativeTotal
