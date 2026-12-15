module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Base
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Scalars
import Masullo.Foundations.Completion.Colon

/-! Compatibility of the two scalar actions. The map from the completed
polynomial block to each Taylor term factors through the constant étale lift.
We compare on polynomials and prove density by a colon calculation in the
base. This avoids a separation assumption on the original colimit. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "T" => S ⊗[ℤ] R
local notation "I" => Ideal.span {algebraMap S T h}
local notation "N(" E "," a ")" => (Functor.obj (nerve F E) a : CommAlgCat Habiro)
local notation "unitH(" A ")" => algebraMap A (AdicCompletion (taylorIdeal A) A)

section

private theorem expansion_level (m : ℕ) :
    (baseSystem d).level m ≤ (I ^ m).comap F.liftMap := by
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change F.liftMap (algebraMap S P[d] (Hab.a m)) ∈ I ^ m
  rw [AlgHom.commutes]
  have ha := Ideal.mem_map_of_mem (algebraMap S T) (a_mem_pow m)
  erw [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at ha
  exact ha

private def expansionAt (m : ℕ) : (baseSystem d).limit →+* T ⧸ I ^ m :=
  (Ideal.quotientMap _ F.liftMap.toRingHom (expansion_level F m)).comp
    ((Pi.evalRingHom _ m).comp (baseSystem d).limit.subtype)

private theorem expansionAt_eval (m : ℕ) (x : (baseSystem d).limit) (p : P[d])
    (hp : x.val m = Ideal.Quotient.mk _ p) :
    expansionAt F m x = Ideal.Quotient.mk _ (F.liftMap p) := by
  change Ideal.quotientMap _ F.liftMap.toRingHom (expansion_level F m) (x.val m) = _
  rw [hp]
  rfl

private theorem expansionAt_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp (expansionAt F n) = expansionAt F m := by
  apply RingHom.ext
  intro x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [RingHom.comp_apply, expansionAt_eval F n x p hp.symm,
    expansionAt_eval F m x p (Residue.lower _ hmn hp.symm)]
  rfl

end

/-- Taylor expansion from the completed common block to the étale lift,
induced by the given framing, via (aₘ) ⊆ (hᵐ). -/
def baseExpansion : (baseSystem d).limit →+* Ah(R) :=
  AdicCompletion.liftRingHom I (expansionAt F) (expansionAt_compat F)

/-- In precision m it suffices to evaluate one polynomial representative. -/
theorem baseExpansion_eval (m : ℕ) (x : (baseSystem d).limit) (p : P[d])
    (hp : x.val m = Ideal.Quotient.mk _ p) :
    AdicCompletion.evalₐ I m (baseExpansion F x) = Ideal.Quotient.mk _ (F.liftMap p) := by
  rw [baseExpansion, AdicCompletion.evalₐ_liftRingHom, expansionAt_eval F m x p hp]

/-- Taylor expansion on the polynomial subring. -/
theorem baseExpansion_of (p : P[d]) :
    baseExpansion F ((baseSystem d).of p) = algebraMap T Ah(R) (F.liftMap p) := by
  apply AdicCompletion.ext_evalₐ
  intro m
  exact baseExpansion_eval F m _ p rfl

section

private theorem section_polynomial (V : generators F (baseObject R)) (a : SimplexCategory)
    (p : P[d]) : stageSection F V a (algebraMap T Ah(R) (F.liftMap p)) =
      unitH((toric F V a).habiroEnvelope) (coefficient F V a (basePolynomial F V a p)) := by
  let U := basePresentation F V a
  let g : P[d + (a.len + 1) * V.val.card] →ₐ[S] U.presentation.coeff :=
    { U.presentation.polynomial with commutes' := fun _ => rfl }
  have he : (U.fromAdic.comp U.sectionMap).comp U.g =
      g.comp (basePolynomial F V a) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, basePolynomial,
      MvPolynomial.rename_X]
    erw [U.exists_section.exists.choose_spec.1, U.exists_fromAdic.exists.choose_spec.1]
    rfl
  have hq : U.sectionQ (algebraMap T Ah(R) (F.liftMap p)) =
      U.presentation.polynomial (basePolynomial F V a p) :=
    (U.exists_sectionQ.exists.choose_spec _).trans (AlgHom.congr_fun he p)
  exact (congrArg (coefficientEquiv U.presentation) hq).trans (coefficientEquiv_polynomial _ _)

end

/-- The original scalar map extends the common polynomial embedding. -/
theorem scalar_polynomial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (p : P[d]) :
    scalar F E a (algebraMap T Ah(R) (F.liftMap p)) =
      unitH(N(E,a)) (nervePolynomial F E a p) := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  erw [scalar, RingHom.comp_apply, baseSection_apply F V, section_polynomial,
    adicMap_of, adicMap_of, ← nerveBase_of, nerveMap_nerveBase]
  rfl

section

private theorem base_colon (m : ℕ) :
    (baseSystem d).ColonShrinks ((MvPolynomial.C h : P[d]) ^ m) := by
  intro r
  refine ⟨r + m, Nat.le_add_right r m, fun x hx => ?_⟩
  have hd : Masullo.ADII.d r ∣ Masullo.ADII.d (r + m) := by
    rw [d_eq_prod, d_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun k => qInt (k + 1))
      (Finset.range_mono (Nat.le_add_right _ _))
  have hdiv : h ^ m * Hab.a r ∣ Hab.a (r + m) := by
    obtain ⟨c, hc⟩ := hd
    refine ⟨(-1 : S)^m * c, ?_⟩
    rw [a_eq, a_eq, pow_add, neg_pow h m, hc]
    ring
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hm : (MvPolynomial.C h : P[d]) ^ m * algebraMap S P[d] (Hab.a r) ∣
      (MvPolynomial.C h : P[d]) ^ m * x := by
    have hm := map_dvd (algebraMap S P[d]) hdiv
    rw [map_mul, map_pow] at hm
    exact hm.trans (Ideal.mem_span_singleton.mp hx)
  exact Ideal.mem_span_singleton.mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero _ (MvPolynomial.C_ne_zero.mpr hh))).mp hm)

/-- Polynomials are dense for h-powers in the completed polynomial base.
This statement concerns divisibility in the limit itself. -/
theorem completedBase_dense (x : (baseSystem d).limit) (m : ℕ) :
    ∃ p : P[d], ((baseSystem d).of (MvPolynomial.C h)) ^ m ∣ x - (baseSystem d).of p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val m)
  let t : P[d] := MvPolynomial.C h ^ m
  let J := Ideal.span {t}
  have hle : (baseSystem d).level m ≤ J := by
    apply Ideal.span_singleton_le_span_singleton.mpr
    have ha : h ^ m ∣ Hab.a m := by
      have hm := a_mem_pow m
      erw [Ideal.span_singleton_pow] at hm
      exact Ideal.mem_span_singleton.mp hm
    have hq := map_dvd (algebraMap S P[d]) ha
    rw [map_pow] at hq
    exact hq
  refine ⟨p, ?_⟩
  rw [← map_pow, ← Ideal.mem_span_singleton, ← (baseSystem d).ker_addIdealMap_span _ (base_colon m),
    RingHom.mem_ker, map_sub, sub_eq_zero, Masullo.System.addIdealMap_of]
  apply Subtype.ext
  funext r
  rw [Masullo.System.addIdealMap_apply]
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (x.val (max r m))
  have hqp : q - p ∈ (baseSystem d).level m := Ideal.Quotient.eq.mp
    ((Residue.lower _ (le_max_right r m) hq.symm).symm.trans hp.symm)
  rw [Residue.lower _ (le_max_left r m) hq.symm, Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (hle hqp))

private theorem expansion_ext {A : Type} [CommRing A] (t : A)
    (u v : (baseSystem d).limit →+* AdicCompletion (Ideal.span {t}) A)
    (he : ∀ p : P[d], u ((baseSystem d).of p) = v ((baseSystem d).of p))
    (hh : v ((baseSystem d).of (MvPolynomial.C h)) = algebraMap A _ t)
    (x : (baseSystem d).limit) : u x = v x := by
  apply AdicCompletion.ext_evalₐ
  intro m
  let π := AdicCompletion.evalₐ (Ideal.span {t}) m
  have hz : π (v ((baseSystem d).of (MvPolynomial.C h))) ^ m = 0 := by
    rw [hh]
    change Ideal.Quotient.mk (Ideal.span {t} ^ m) t ^ m = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨p, z, hz'⟩ := completedBase_dense x m
  rw [sub_eq_iff_eq_add.mp hz']
  change π (u _) = π (v _)
  simp only [map_add, map_mul, map_pow, he, hz, zero_mul]

end

/-- The square of scalar actions commutes on all completed base scalars,
including those without a polynomial representative in the inverse limit. -/
theorem scalar_expansion (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (x : (baseSystem d).limit) :
    scalar F E a (baseExpansion F x) = unitH(N(E,a)) (nerveBase F E a x) := by
  let A := N(E,a)
  let u := (scalar F E a).comp (baseExpansion F)
  let v := (unitH(A)).comp (nerveBase F E a)
  have he (p : P[d]) : u ((baseSystem d).of p) = v ((baseSystem d).of p) := by
    rw [RingHom.comp_apply, baseExpansion_of]
    exact scalar_polynomial F E a p
  have hh : v ((baseSystem d).of (MvPolynomial.C h)) =
      unitH(A) (algebraMap Habiro A (algebraMap S Habiro h)) := by
    have hh' : habiroBase d (algebraMap S Habiro h) = (baseSystem d).of (MvPolynomial.C h) :=
      habiroSystem.map_of (baseSystem d) (algebraMap S P[d]) id monotone_id _ h
    rw [← hh', RingHom.comp_apply, nerveBase_habiro]
  exact expansion_ext (algebraMap Habiro A (algebraMap S Habiro h)) u v he hh x

section

private theorem shift_polynomial (i : Fin d) (p : P[d]) :
    F.lift.shift i (algebraMap T Ah(R) (F.liftMap p)) =
      algebraMap T Ah(R) (F.liftMap (jacksonShift i p)) := by
  let g := (IsScalarTower.toAlgHom S T Ah(R)).comp F.liftMap
  have he : (F.lift.shift i).comp g = g.comp (jacksonShift i) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change F.lift.shift i (F.lift.t j) = g (jacksonShift i (MvPolynomial.X j))
    rw [EtaleFrame.shift_t, jacksonShift, MvPolynomial.aeval_X, apply_ite g, map_mul,
      show g (MvPolynomial.C Polynomial.X) = algebraMap S Ah(R) Polynomial.X from g.commutes _]
    rfl
  exact AlgHom.congr_fun he p

private theorem completedShift_of (i : Fin d) (p : P[d]) :
    completedShift i ((baseSystem d).of p) = (baseSystem d).of (jacksonShift i p) := by
  have hd : completedPartial i ((baseSystem d).of p) = (baseSystem d).of (jacksonPolynomial i p) :=
    (completedPartial_residue i).of p
  rw [completedShift_apply, hd, ← map_mul, jacksonPolynomial_difference, map_sub, add_sub_cancel]

end

/-- Taylor expansion intertwines the completed polynomial and étale dilations. -/
theorem baseExpansion_shift (i : Fin d) (x : (baseSystem d).limit) :
    F.lift.shift i (baseExpansion F x) = baseExpansion F (completedShift i x) := by
  refine expansion_ext (algebraMap S T h) ((F.lift.shift i).toRingHom.comp (baseExpansion F))
    ((baseExpansion F).comp (completedShift i)) ?_ ?_ x
  · intro p
    rw [RingHom.comp_apply, RingHom.comp_apply, completedShift_of, baseExpansion_of, baseExpansion_of]
    exact shift_polynomial F i p
  · rw [RingHom.comp_apply, completedShift_of, baseExpansion_of,
      show jacksonShift i (MvPolynomial.C h) = MvPolynomial.C h from (jacksonShift i).commutes h]
    exact congrArg (algebraMap T Ah(R)) (F.liftMap.commutes h)

/-- Taylor expansion intertwines the completed polynomial and étale Jackson
derivatives. Regularity is used only in the étale lift. -/
theorem baseExpansion_partial (i : Fin d) (x : (baseSystem d).limit) :
    F.lift.partialOp i (baseExpansion F x) = baseExpansion F (completedPartial i x) := by
  have ht : baseExpansion F ((baseSystem d).of (MvPolynomial.C h * MvPolynomial.X i)) =
      algebraMap S Ah(R) h * F.lift.t i := by
    rw [baseExpansion_of, map_mul, map_mul,
      show F.liftMap (MvPolynomial.C h) = algebraMap S T h from F.liftMap.commutes h]
    rfl
  apply F.lift.ht_regular i
  dsimp only
  rw [EtaleFrame.partial_difference, baseExpansion_shift, completedShift_apply, map_add,
    map_mul, ht, add_sub_cancel_left]

end Masullo.ADII.Scholze.RelativeNerve
