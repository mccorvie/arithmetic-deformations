module

public import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).

Write `m = |b|`, `r = max(-b,0)`. Clearing the Laurent powers in
`[b]_{qγ}/[b]_q` gives the quotient of `[m]_{qγ}` by `[m]_q γ^r`.
Both are linear automorphisms of the completed coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.JacksonAction

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span {(h : S)}
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A

section Lifting

variable {R : Type} [CommRing R] [Algebra S R]
local notation "T" => hat(R)
local notation "red" => AdicCompletion.evalOneₐ (hIdeal(R))

private theorem complete : IsAdicComplete Ih T := by
  have hI : (Ih).map (algebraMap S R) = hIdeal(R) := by
    rw [Ideal.map_span, Set.image_singleton]
  apply (IsAdicComplete.map_algebraMap_iff («S» := R) Ih T).mp
  rw [hI]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem red_eq {x y : T} (he : red x = red y) :
    x - y ∈ Ih • (⊤ : Submodule S T) := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    IsScalarTower.algebraMap_eq S R T, ← Ideal.map_map, Ideal.map_span, Set.image_singleton,
    ← AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _), RingHom.mem_ker]
  exact (map_sub red x y).trans (sub_eq_zero.mpr he)

/-- A linear operator reducing to multiplication by a unit is invertible.
For injectivity, the error on an element of order n has order at least n+1. -/
private theorem bijective_of_red (f : Module.End S T) (a : T) (ha : IsUnit a)
    (hf : ∀ x, red (f x) = red (a * x)) : Function.Bijective f := by
  have hc : IsAdicComplete Ih T := complete
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  have huf (x : T) : x - u * f x ∈ Ih • (⊤ : Submodule S T) := by
    apply red_eq
    rw [map_mul, hf, ← map_mul, ← mul_assoc, mul_comm u a, hu, one_mul]
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply IsHausdorff.haus hc.toIsHausdorff
    intro n
    rw [SModEq.zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    induction n with
    | zero => exact ⟨x, Submodule.mem_top, by rw [pow_zero]; exact one_smul S x⟩
    | succ n ih =>
      obtain ⟨y, -, hy⟩ := ih
      have he := huf y
      rw [Submodule.ideal_span_singleton_smul] at he
      obtain ⟨z, -, hz⟩ := he
      refine ⟨z, Submodule.mem_top, ?_⟩
      change h ^ n • y = x at hy
      change h • z = y - u * f y at hz
      change h ^ (n + 1) • z = x
      rw [pow_succ, mul_smul, hz, smul_sub, ← mul_smul_comm, ← map_smul, hy, hx,
        mul_zero, sub_zero]
  · apply surjective_of_mkQ_comp_surjective (I := Ih)
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨u * x, SModEq.sub_mem.mpr (red_eq (x := f (u * x)) (y := x) ?_)⟩
    rw [hf, ← mul_assoc, hu, one_mul]

end Lifting

section Operators

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R] (E : EtaleFrame d R)
local notation "T" => hat(R)
local notation "red" => AdicCompletion.evalOneₐ (hIdeal(R))
local notation "q" => algebraMap S T Polynomial.X

/-- Paper: Proposition I.3.5.2.2, p. 101. The finite geometric sum in the operator qγᵢ. -/
def geometric (m : ℕ) (i : Fin d) : Module.End S T :=
  ∑ j ∈ Finset.range m, (Polynomial.X ^ j : S) • (E.shift i).toLinearMap ^ j

/-- Paper: Proposition I.3.5.2.2, p. 101. The denominator after clearing negative powers. -/
def denominator (b : ℤ) (i : Fin d) : Module.End S T :=
  qInt b.natAbs • (E.shift i).toLinearMap ^ (-b).toNat

/-- Each term of the numerator is an iterate weighted by the same power of q. -/
theorem geometric_apply (m : ℕ) (i : Fin d) (x : T) :
    geometric E m i x = ∑ j ∈ Finset.range m, q ^ j * (⇑(E.shift i))^[j] x := by
  rw [geometric, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, pow_apply_eq_iterate, Algebra.smul_def, map_pow]
  rfl

/-- The extra dilation in the denominator occurs precisely for negative b. -/
theorem denominator_apply (b : ℤ) (i : Fin d) (x : T) :
    denominator E b i x = algebraMap S T (qInt b.natAbs) * (⇑(E.shift i))^[(-b).toNat] x := by
  rw [denominator, LinearMap.smul_apply, pow_apply_eq_iterate, Algebra.smul_def]
  rfl

private theorem red_q : red q = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one red, ← map_sub, ← map_one (algebraMap S T), ← map_sub]
  change red (algebraMap S T h) = 0
  rw [IsScalarTower.algebraMap_apply S R T]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private theorem red_iterate (i : Fin d) (x : T) (j : ℕ) :
    red ((⇑(E.shift i))^[j] x) = red x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', E.shift_mod_h, ih]

private theorem red_geometric (m : ℕ) (i : Fin d) (x : T) :
    red (geometric E m i x) = red ((m : T) * x) := by
  simp only [geometric_apply, map_sum, map_mul, map_pow, red_q, one_pow, one_mul, red_iterate,
    Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul]

private theorem red_denominator (b : ℤ) (i : Fin d) (x : T) :
    red (denominator E b i x) = red ((b.natAbs : T) * x) := by
  simp only [denominator_apply, map_mul, red_iterate, qInt_eq_sum, map_sum, map_pow,
    red_q, one_pow, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul, mul_one]

private theorem abs_unit {B : Type} [CommRing B] (b : ℤ) (hb : IsUnit (b : B)) :
    IsUnit (b.natAbs : B) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 b with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Int.cast_neg]
    exact hb.neg

/-- Paper: Proposition I.3.5.2.2, p. 101. The linear automorphism Uᵢ of Complete,
denoted by Lᵢ. Its inverse acts on coefficients of forms containing i. -/
def factor (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d) : T ≃ₗ[S] T :=
  (LinearEquiv.ofBijective (geometric E b.natAbs i)
    (bijective_of_red _ _ (abs_unit b hb) (red_geometric E _ i))).trans
  (LinearEquiv.ofBijective (denominator E b i)
    (bijective_of_red _ _ (abs_unit b hb) (red_denominator E b i))).symm

/-- Clearing the denominator of Uᵢ. -/
theorem factor_spec (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d) (x : T) :
    denominator E b i (factor E b hb i x) = geometric E b.natAbs i x := by
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (denominator E b i)
    (bijective_of_red _ _ (abs_unit b hb) (red_denominator E b i))) _

/-- Paper: Proposition I.3.5.2.2, p. 101. The normalized operator is the identity modulo h. -/
theorem factor_mod_h (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d) (x : T) :
    red (factor E b hb i x) = red x := by
  have he := congrArg red (factor_spec E b hb i x)
  rw [red_denominator, red_geometric, map_mul, map_mul] at he
  exact ((abs_unit b hb).map red).mul_left_cancel he

/-- The inverse factor as a linear endomorphism for use in exterior products. -/
def inverse (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d) : Module.End S T :=
  (factor E b hb i).symm.toLinearMap

/-- The endomorphism in the product is the inverse of the normalized factor. -/
theorem inverse_apply (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d) (x : T) :
    inverse E b hb i x = (factor E b hb i).symm x := by
  rfl

/-- The defining equality for the inverse after clearing the numerator. -/
theorem inverse_spec (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d) (x : T) :
    geometric E b.natAbs i (inverse E b hb i x) = denominator E b i x := by
  rw [← factor_spec E b hb, inverse_apply, LinearEquiv.apply_symm_apply]

/-- Each linear map commuting with a dilation commutes with the corresponding
inverse change of parameter, by the two finite polynomial formulas. -/
theorem commute_inverse (b : ℤ) (hb : IsUnit (b : T)) (i : Fin d)
    (f : Module.End S T) (hf : Commute f (E.shift i).toLinearMap) :
    Commute f (inverse E b hb i) := by
  have hg : Commute f (geometric E b.natAbs i) :=
    Commute.sum_right _ _ _ fun j _ => (hf.pow_right j).smul_right _
  have hd : Commute f (denominator E b i) := (hf.pow_right _).smul_right _
  apply LinearMap.ext
  intro x
  apply (bijective_of_red _ _ (abs_unit b hb) (red_geometric E _ i)).injective
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp, ← hg.eq,
    mul_apply_eq_comp, inverse_spec, inverse_spec]
  exact LinearMap.congr_fun hd.eq x

/-- Distinct inverse factors can be reordered, since the underlying étale
dilations commute on every completed coefficient. -/
theorem inverse_commute (b : ℤ) (hb : IsUnit (b : T)) (i j : Fin d) :
    Commute (inverse E b hb i) (inverse E b hb j) := by
  apply commute_inverse
  exact (commute_inverse E b hb i (E.shift j).toLinearMap
    (LinearMap.ext (fun x => E.shift_commute j i x))).symm

/-- The Jackson derivative commutes with factors in the other variables. -/
theorem partial_inverse_commute (b : ℤ) (hb : IsUnit (b : T)) {i j : Fin d} (hij : i ≠ j) :
    Commute (E.partialOp i) (inverse E b hb j) := by
  apply commute_inverse
  apply LinearMap.ext
  intro x
  change E.partialOp i (E.shift j x) = E.shift j (E.partialOp i x)
  apply E.ht_regular i
  have he := congrArg (E.shift j) (E.partial_difference i x)
  rw [map_mul, map_mul, AlgHom.commutes, E.shift_t, ite_eq_right hij, map_sub,
    ← E.shift_commute i j x, ← E.partial_difference] at he
  exact he.symm

private theorem iterate_t (i : Fin d) (j : ℕ) :
    (⇑(E.shift i))^[j] (E.t i) = q ^ j * E.t i := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, AlgHom.commutes, E.shift_t,
      ite_eq_left rfl, pow_succ, mul_assoc]

private theorem iterate_t_sub (i : Fin d) (m : ℕ) :
    (⇑(E.shift i))^[m] (E.t i) - E.t i =
      algebraMap S T h * E.t i * algebraMap S T (qInt m) := by
  have he : h * qInt m = Polynomial.X ^ m - 1 := by
    rw [qInt_eq_sum, mul_comm]
    exact geom_sum_mul Polynomial.X m
  rw [iterate_t, mul_right_comm, ← map_mul, he, map_sub, map_pow, map_one, sub_mul, one_mul]

/-- Paper: Proposition I.3.5.2.2, p. 101. Telescoping the dilations puts the
geometric sum in qγᵢ, since each iterate also scales tᵢ. -/
theorem geometric_partial (i : Fin d) (m : ℕ) (x : T) :
    algebraMap S T h * E.t i * geometric E m i (E.partialOp i x) =
      (⇑(E.shift i))^[m] x - x := by
  rw [geometric_apply, Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range m, ((⇑(E.shift i))^[j+1] x - (⇑(E.shift i))^[j] x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.iterate_succ_apply, ← iterate_map_sub, ← E.partial_difference,
        iterate_map_mul, iterate_map_mul, Function.iterate_fixed ((E.shift i).commutes h),
        iterate_t]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := Finset.sum_range_sub (fun j => (⇑(E.shift i))^[j] x) m

private theorem unsigned_difference {B : Type} [CommRing B] (b : ℤ) (x t : ℕ → B) (y : B)
    (he : x b.toNat - x (-b).toNat = (t b.toNat - t (-b).toNat) * y) :
    x b.natAbs - x 0 = (t b.natAbs - t 0) * y := by
  cases b with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.toNat_natCast, Int.toNat_neg_natCast] at he
    exact he
  | negSucc n =>
    change x 0 - x (n+1) = (t 0 - t (n+1)) * y at he
    rw [← neg_inj, neg_sub, ← neg_mul, neg_sub]
    exact he

/-- Paper: Proposition I.3.5.2.2, p. 101. For a substitution intertwining the
dilations, the chain rule follows by applying that same intertwining to tᵢ.
Clearing the two negative iterates reverses both differences when b is negative. -/
theorem chain_rule (b : ℤ) (hb : IsUnit (b : T)) (s : T →+* T) (i : Fin d)
    (ht : s (E.t i) = E.t i)
    (hs : ∀ x, (⇑(E.shift i))^[(-b).toNat] (s (E.shift i x)) =
      (⇑(E.shift i))^[b.toNat] (s x)) (x : T) :
    E.partialOp i (s x) = inverse E b hb i (s (E.partialOp i x)) := by
  have htx : E.shift i x - x = (E.shift i (E.t i) - E.t i) * E.partialOp i x := by
    rw [E.shift_t, ite_eq_left rfl, ← E.partial_difference i x,
      show algebraMap S T h = q - algebraMap S T 1 from map_sub _ Polynomial.X 1,
      map_one, sub_mul, one_mul]
  have he := congrArg (fun y => (⇑(E.shift i))^[(-b).toNat] (s y)) htx
  rw [map_sub, map_mul, map_sub, iterate_map_sub, iterate_map_mul, iterate_map_sub,
    hs, hs, ht] at he
  have hu := unsigned_difference b (fun j => (⇑(E.shift i))^[j] (s x))
    (fun j => (⇑(E.shift i))^[j] (E.t i)) _ he
  apply (bijective_of_red _ _ (abs_unit b hb) (red_geometric E _ i)).injective
  rw [inverse_spec, denominator_apply]
  apply E.ht_regular i
  dsimp only
  rw [geometric_partial, ← mul_assoc, ← iterate_t_sub]
  exact hu

end Operators

section Exterior

variable {d n : ℕ} {R : Type} [CommRing R] [Algebra S R] (E : EtaleFrame d R)
local notation "T" => hat(R)
local notation "W(" n ")" => (Fin n ↪o Fin d)

private theorem omit_indices (J : W(n+1)) (j : Fin (n+1)) :
    Finset.univ.image J =
      insert (J j) (Finset.univ.image (j.succAboveOrderEmb.trans J)) := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hkj : k = j
    · exact Or.inl (congrArg J hkj)
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
    exact Or.inr ⟨l, rfl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨j, rfl⟩
    · exact ⟨j.succAbove l, rfl⟩

private theorem not_mem_omit (J : W(n+1)) (j : Fin (n+1)) :
    J j ∉ Finset.univ.image (j.succAboveOrderEmb.trans J) := by
  intro he
  obtain ⟨l, -, hl⟩ := Finset.mem_image.mp he
  exact Fin.succAbove_ne j l (J.injective hl)

/-- Paper: Proposition I.3.5.2.2, p. 101. The product of the inverse factors on
an exterior symbol. The multiplication is composition of endomorphisms. -/
def weight (b : ℤ) (hb : IsUnit (b : T)) (J : W(n)) : Module.End S T :=
  (Finset.univ.image J).noncommProd (inverse E b hb)
    (fun i _ j _ _ => inverse_commute E b hb i j)

/-- In degree zero the product is empty. -/
theorem weight_zero (b : ℤ) (hb : IsUnit (b : T)) (J : W(0)) :
    weight E b hb J = 1 := by
  simp only [weight, Finset.univ_eq_empty, Finset.image_empty, Finset.noncommProd_empty]

/-- Split off any specified coordinate, placing its operator on the right. -/
theorem weight_omit (b : ℤ) (hb : IsUnit (b : T)) (J : W(n+1)) (j : Fin (n+1)) :
    weight E b hb J =
      weight E b hb (j.succAboveOrderEmb.trans J) * inverse E b hb (J j) := by
  rw [weight, omit_indices J j]
  exact Finset.noncommProd_insert_of_notMem' _ _ (inverse E b hb)
    (fun i _ k _ _ => inverse_commute E b hb i k) (not_mem_omit J j)

/-- Each exterior product acts bijectively, including in degree zero. -/
theorem weight_bijective (b : ℤ) (hb : IsUnit (b : T)) (J : W(n)) :
    Function.Bijective (weight E b hb J) := by
  induction n with
  | zero =>
    rw [weight_zero]
    exact Function.bijective_id
  | succ n ih =>
    rw [weight_omit E b hb J 0]
    have hi : Function.Bijective (inverse E b hb (J 0)) := by
      exact (factor E b hb (J 0)).symm.bijective
    exact (ih _).comp hi

/-- The derivative at the omitted coordinate passes through the remaining product. -/
theorem partial_weight (b : ℤ) (hb : IsUnit (b : T)) (J : W(n+1)) (j : Fin (n+1)) :
    Commute (E.partialOp (J j)) (weight E b hb (j.succAboveOrderEmb.trans J)) := by
  apply Finset.noncommProd_commute
  intro i hi
  apply partial_inverse_commute
  exact fun he => not_mem_omit J j (he.symm ▸ hi)

/-- Paper: Proposition I.3.5.2.2, p. 101. The Jackson differential law on one
summand, before taking the alternating sum over omitted coordinates. -/
theorem derivative_omit (b : ℤ) (hb : IsUnit (b : T)) (s : T →+* T)
    (ht : ∀ i, s (E.t i) = E.t i)
    (hs : ∀ i x, (⇑(E.shift i))^[(-b).toNat] (s (E.shift i x)) =
      (⇑(E.shift i))^[b.toNat] (s x)) (J : W(n+1)) (j : Fin (n+1)) (x : T) :
    E.partialOp (J j) (weight E b hb (j.succAboveOrderEmb.trans J) (s x)) =
      weight E b hb J (s (E.partialOp (J j) x)) := by
  rw [← mul_apply_eq_comp, (partial_weight E b hb J j).eq, mul_apply_eq_comp,
    chain_rule E b hb s _ (ht _) (hs _), weight_omit E b hb J j, mul_apply_eq_comp]

end Exterior

end Masullo.ADII.Scholze.JacksonAction
