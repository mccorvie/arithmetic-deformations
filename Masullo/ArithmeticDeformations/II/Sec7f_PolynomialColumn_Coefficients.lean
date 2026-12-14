module

public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialColumn_Relative
public import Masullo.ArithmeticDeformations.II.Sec7b_PDCompletion

/-!
# Coefficients in the factorial-completed relative PD polynomial ring

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX line 916).
Use the two cofinal filtrations of `PDPoly.Mixed`. At separated order r,
degrees below r are read modulo the old factorial level and all other
degrees modulo r!. Thus each coefficient lives in the old completion and,
modulo each factorial, only finitely many coefficients can be nonzero.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory PDPoly PDPoly.Mixed
open scoped Pointwise

namespace Series

variable (D : DividedPowerRing.{0}) {d : ℕ}

local notation "W" => PDPoly D d
local notation "b" => PDPoly.basis D d
local notation "old" => pdSystem D.dividedPowers
local notation "joint" => pdSystem (R := W) (jointPowers D d)
local notation "index" => Fin d →₀ ℕ

/-- Precision of one coefficient at separated order r. -/
@[expose] def level (r : ℕ) (α : index) : Ideal D :=
  if α.degree < r then (old).level r else Ideal.span {(r.factorial : D)}

section

private theorem old_le_factorial (r : ℕ) :
    (old).level r ≤ Ideal.span {(r.factorial : D)} := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

private theorem old_le (r : ℕ) (α : index) : (old).level r ≤ level D r α := by
  unfold level
  split
  · exact le_rfl
  · exact old_le_factorial D r

private theorem level_anti (α : index) {r s : ℕ} (h : r ≤ s) : level D s α ≤ level D r α := by
  by_cases hs : α.degree < s
  · rw [level, ite_eq_left hs]
    exact ((old).anti h).trans (old_le D r α)
  rw [level, ite_eq_right hs, level, ite_eq_right (fun hr => hs (lt_of_lt_of_le hr h))]
  exact (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)))

private theorem mem_extended {I : Ideal D} {p : W}
    (hp : p ∈ I.map (algebraMap D W)) (α : index) : (b).repr p α ∈ I := by
  have hm : p ∈ I • (⊤ : Submodule D W) := by
    rw [Ideal.smul_top_eq_map]
    exact hp
  refine Submodule.smul_induction_on hm (fun r hr x _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  · rw [map_add, Finsupp.add_apply]
    exact I.add_mem hx hy

private theorem mem_variable_level {r : ℕ} {p : W}
    (hp : p ∈ (pdSystem (gamma D d)).level r) (α : index) :
    (b).repr p α ∈ level D r α := by
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hp
  rw [smul_eq_mul, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, level]
  split
  · rename_i h
    have hspan : x ∈ ((gamma D d).pdFiltration r).restrictScalars D := hx
    rw [pdFiltration_eq_span, Module.Basis.mem_span_image] at hspan
    have hz : (b).repr x α = 0 := by
      by_contra hn
      exact Nat.not_le_of_lt h (hspan (Finsupp.mem_support_iff.mpr hn))
    rw [hz, mul_zero]
    exact Ideal.zero_mem _
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

private theorem monomial_mem (α : index) {r : ℕ} {x : D} (hx : x ∈ level D r α) :
    x • (b) α ∈ separateLevel D d r := by
  rw [level] at hx
  split at hx
  · apply Ideal.mem_sup_left
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)
  · rename_i h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hmem : (b) α ∈ ((gamma D d).pdFiltration r).restrictScalars D := by
      rw [pdFiltration_eq_span]
      exact Submodule.subset_span ⟨α, Nat.le_of_not_gt h, rfl⟩
    apply Ideal.mem_sup_right
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨y • (b) α, Submodule.smul_of_tower_mem _ _ hmem, ?_⟩
    rw [mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end

/-- A coefficientwise test at finite separated order, including over rings
with factorial torsion. -/
theorem mem_separateLevel_iff (r : ℕ) (p : W) :
    p ∈ separateLevel D d r ↔ ∀ α, (b).repr p α ∈ level D r α := by
  constructor
  · intro hp α
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, Finsupp.add_apply]
    exact (level D r α).add_mem (old_le D r α (mem_extended D hx α))
      (mem_variable_level D hy α)
  · intro h
    rw [← (b).linearCombination_repr p, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun α _ => monomial_mem D α (h α)

local notation "hat" => pdCompletion (polynomialPD D d)

section

open Ideal.Quotient

/-- A representative at a higher joint order also represents every lower one. -/
private theorem representative_lower (x : hat) {r s : ℕ} (h : r ≤ s) {p : W}
    (hp : mk ((joint).level s) p = x.val s) : mk ((joint).level r) p = x.val r := by
  rw [← (joint).compat x h, ← hp]
  exact (factor_mk ((joint).anti h) p).symm

private def rep (x : hat) (r : ℕ) : W := (mk_surjective (x.val r)).choose

private theorem rep_spec (x : hat) (r : ℕ) : mk ((joint).level r) (rep D x r) = x.val r :=
  (mk_surjective (x.val r)).choose_spec

private theorem agree (x : hat) {r : ℕ} (α : index) {p q : W}
    (hp : mk ((joint).level (2*r)) p = x.val (2*r))
    (hq : mk ((joint).level (2*r)) q = x.val (2*r)) :
    mk (level D r α) ((b).repr p α) = mk _ ((b).repr q α) := by
  have h := (mem_separateLevel_iff D r (p - q)).mp
    (jointLevel_double_le_separateLevel D d r (Ideal.Quotient.eq.mp (hp.trans hq.symm))) α
  rw [map_sub, Finsupp.sub_apply] at h
  exact Ideal.Quotient.eq.mpr h

private def read (x : hat) (α : index) (r : ℕ) : D ⧸ (old).level r :=
  mk _ ((b).repr (rep D x (2 * (r + α.degree + 1))) α)

private theorem read_eq (x : hat) (α : index) (r : ℕ) {p : W}
    (hp : mk ((joint).level (2 * (r + α.degree + 1))) p = x.val (2 * (r + α.degree + 1))) :
    read D x α r = mk _ ((b).repr p α) := by
  have h := Ideal.Quotient.eq.mp (agree D x α (rep_spec D x _) hp)
  rw [level, ite_eq_left (show α.degree < r + α.degree + 1 by omega)] at h
  exact Ideal.Quotient.eq.mpr ((old).anti (by omega : r ≤ r + α.degree + 1) h)

private theorem read_compat (x : hat) (α : index) (r : ℕ) :
    (old).step r (read D x α (r+1)) = read D x α r := by
  have h := rep_spec D x (2 * (r+1 + α.degree + 1))
  rw [read_eq D x α (r+1) h, read_eq D x α r (representative_lower D x (by omega) h)]
  exact factor_mk _ _

end

/-- The coefficient of a divided monomial in the joint factorial completion,
valued in the factorial completion of the coefficient ring. -/
def coefficient (x : hat) (α : index) : pdCompletion D :=
  ⟨read D x α, TauCeti.mem_ringTowerLimit.mpr (read_compat D x α)⟩

/-- A joint polynomial representative at order 2(r + |α| + 1) computes
the coefficient of α to old order r. -/
theorem coefficient_val (x : hat) (α : index) (r : ℕ) {p : W}
    (hp : Ideal.Quotient.mk ((joint).level (2 * (r + α.degree + 1))) p =
      x.val (2 * (r + α.degree + 1))) :
    (coefficient D x α).val r = Ideal.Quotient.mk _ ((b).repr p α) :=
  read_eq D x α r hp

theorem coefficient_of (p : W) (α : index) :
    coefficient D (toPDCompletion (polynomialPD D d) p) α = toPDCompletion D ((b).repr p α) :=
  Subtype.ext (funext fun r => coefficient_val D _ α r (p := p) rfl)

/-- Reduction of a completed coefficient modulo r!. This is defined on the
old order-r quotient since that level consists of factorial multiples. -/
def factorialResidue (r : ℕ) (x : pdCompletion D) : D ⧸ Ideal.span {(r.factorial : D)} :=
  Ideal.Quotient.factor (old_le_factorial D r) (x.val r)

/-- Every representative at the specified old order gives the same
reduction modulo the factorial of that order. -/
theorem factorialResidue_val (r : ℕ) (x : pdCompletion D) (a : D)
    (ha : Ideal.Quotient.mk ((old).level r) a = x.val r) :
    factorialResidue D r x = Ideal.Quotient.mk _ a := by
  rw [factorialResidue, ← ha, Ideal.Quotient.factor_mk]

/-- Modulo each factorial the coefficients have finite support. -/
@[expose] def Decays (c : (index) → pdCompletion D) : Prop :=
  ∀ r : ℕ, {α | factorialResidue D r (c α) ≠ 0}.Finite

section

open Ideal.Quotient

private def residue (r : ℕ) (α : index) (x : pdCompletion D) : D ⧸ level D r α :=
  factor (old_le D r α) (x.val r)

private theorem residue_high {r : ℕ} (α : index) (h : r ≤ α.degree) (x : pdCompletion D) :
    residue D r α x = 0 ↔ factorialResidue D r x = 0 := by
  obtain ⟨z, hz⟩ := mk_surjective (x.val r)
  unfold residue factorialResidue
  rw [← hz, factor_mk, factor_mk, eq_zero_iff_mem, eq_zero_iff_mem, level,
    ite_eq_right (Nat.not_lt.mpr h)]

private theorem residue_low {r : ℕ} (α : index) (h : α.degree < r)
    {x y : pdCompletion D} (he : residue D r α x = residue D r α y) :
    x.val r = y.val r := by
  obtain ⟨z, hz⟩ := mk_surjective (x.val r)
  obtain ⟨w, hw⟩ := mk_surjective (y.val r)
  unfold residue at he
  rw [← hz, ← hw, factor_mk, factor_mk, Ideal.Quotient.eq, level, ite_eq_left h] at he
  exact hz.symm.trans ((Ideal.Quotient.eq.mpr he).trans hw)

private def Approximates (c : (index) → pdCompletion D) (r : ℕ) (p : W) : Prop :=
  ∀ α, mk (level D r α) ((b).repr p α) = residue D r α (c α)

private theorem approximates_lower {c : (index) → pdCompletion D} {r s : ℕ} {p : W}
    (h : r ≤ s) (hp : Approximates D c s p) : Approximates D c r p := by
  intro α
  have he := congrArg (factor (level_anti D α h)) (hp α)
  unfold residue at he ⊢
  rw [factor_mk, factor_comp_apply] at he
  rw [← (old).compat (c α) h, factor_comp_apply]
  exact he

private theorem approximates_rep (x : hat) {r : ℕ} {p : W}
    (hp : mk ((joint).level (2*r)) p = x.val (2*r)) :
    Approximates D (coefficient D x) r p := by
  intro α
  have h := rep_spec D x (2 * (r + α.degree + 1))
  unfold residue
  rw [coefficient_val D x α r h, factor_mk]
  exact agree D x α hp (representative_lower D x (by omega) h)

private theorem approximates_unique {c : (index) → pdCompletion D} {r : ℕ} {p q : W}
    (hp : Approximates D c r p) (hq : Approximates D c r q) :
    mk ((joint).level r) p = mk ((joint).level r) q := by
  apply Ideal.Quotient.eq.mpr
  apply separateLevel_le_jointLevel D d r
  apply (mem_separateLevel_iff D r _).mpr
  intro α
  rw [map_sub, Finsupp.sub_apply]
  exact Ideal.Quotient.eq.mp ((hp α).trans (hq α).symm)

end

/-- Each individual polynomial representative controls every coefficient at
the corresponding separated precision. -/
theorem coefficient_decays (x : hat) : Decays D (coefficient D x) := by
  intro r
  let p := rep D x (2*r)
  have hp : Approximates D (coefficient D x) r p := approximates_rep D x (rep_spec D x _)
  refine ((Finsupp.finite_of_degree_lt (σ := Fin d) r).union
    (Finset.finite_toSet ((b).repr p).support)).subset ?_
  intro α hα
  by_cases h : α.degree < r
  · exact Or.inl h
  refine Or.inr (Finsupp.mem_support_iff.mpr (fun hz => hα ?_))
  apply (residue_high D α (Nat.le_of_not_gt h) _).mp
  rw [← hp α, hz, map_zero]

/-- Coefficientwise equality detects equality in the joint completion. -/
theorem coefficient_injective : Function.Injective (coefficient D (d := d)) := by
  intro x y h
  apply Subtype.ext
  funext r
  have hx := rep_spec D x (2*r)
  have hy := rep_spec D y (2*r)
  have hp := approximates_rep D x hx
  rw [h] at hp
  have he := approximates_unique D hp (approximates_rep D y hy)
  exact (representative_lower D x (by omega : r ≤ 2*r) hx).symm.trans
    (he.trans (representative_lower D y (by omega) hy))

section

private theorem exists_approximation {c : (index) → pdCompletion D} (hc : Decays D c) (r : ℕ) :
    ∃ p : W, Approximates D c r p := by
  classical
  let S := (Finsupp.finite_of_degree_lt (σ := Fin d) r).union (hc r)
  let a (α : index) : D := (Ideal.Quotient.mk_surjective (residue D r α (c α))).choose
  let z := Finsupp.indicator S.toFinset (fun α _ => a α)
  refine ⟨(b).repr.symm z, fun α => ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  by_cases h : α ∈ S.toFinset
  · rw [show z α = a α from Finsupp.indicator_of_mem h _]
    exact (Ideal.Quotient.mk_surjective _).choose_spec
  · rw [show z α = 0 from Finsupp.indicator_of_notMem h _, map_zero]
    have hn := mt S.mem_toFinset.mpr h
    have hdeg : r ≤ α.degree := Nat.le_of_not_gt fun hlt => hn (Or.inl hlt)
    exact ((residue_high D α hdeg _).mpr (by_contra fun hne => hn (Or.inr hne))).symm

end

/-- Conversely a family supported on finitely many indices modulo each
factorial determines compatible ordinary joint quotients. -/
theorem exists_of_decays {c : (index) → pdCompletion D} (hc : Decays D c) :
    ∃ x : hat, coefficient D x = c := by
  choose p hp using exists_approximation D hc
  have hstep (r : ℕ) : (joint).step r (Ideal.Quotient.mk _ (p (r+1))) =
      Ideal.Quotient.mk _ (p r) :=
    (Ideal.Quotient.factor_mk ((joint).anti (Nat.le_succ r)) (p (r+1))).trans
      (approximates_unique D (approximates_lower D (Nat.le_succ r) (hp (r+1))) (hp r))
  let x : hat := ⟨fun r => Ideal.Quotient.mk ((joint).level r) (p r),
    TauCeti.mem_ringTowerLimit.mpr hstep⟩
  refine ⟨x, funext fun α => Subtype.ext (funext fun r => ?_)⟩
  let s := r + α.degree + 1
  have hs : α.degree < s := by omega
  have hx : Approximates D (coefficient D x) s (p (2*s)) := approximates_rep D x rfl
  have hc' := approximates_lower D (show s ≤ 2*s by omega) (hp (2*s))
  have he := residue_low D α hs ((hx α).symm.trans (hc' α))
  have hrs : r ≤ s := by omega
  exact ((old).compat (coefficient D x α) hrs).symm.trans
    ((congrArg (Ideal.Quotient.factor ((old).anti hrs)) he).trans ((old).compat (c α) hrs))

/-- Coefficients identify the joint factorial completion with the families
of completed old coefficients of finite support modulo each factorial. -/
def equiv (d : ℕ) :
    pdCompletion (polynomialPD D d) ≃ {c : (Fin d →₀ ℕ) → pdCompletion D // Decays D c} :=
  Equiv.ofBijective (fun x => ⟨coefficient D x, coefficient_decays D x⟩)
    ⟨fun _ _ h => coefficient_injective D (congrArg Subtype.val h), by
      rintro ⟨c, hc⟩
      obtain ⟨x, hx⟩ := exists_of_decays D hc
      exact ⟨x, Subtype.ext hx⟩⟩

theorem equiv_apply (x : hat) : (equiv D d x).val = coefficient D x := by rfl

theorem coefficient_add (x y : hat) (α : index) :
    coefficient D (x + y) α = coefficient D x α + coefficient D y α := by
  apply Subtype.ext
  funext r
  let s := 2 * (r + α.degree + 1)
  have hx := rep_spec D x s
  have hy := rep_spec D y s
  have hxy : Ideal.Quotient.mk ((joint).level s) (rep D x s + rep D y s) = (x + y).val s :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  change (coefficient D (x + y) α).val r = (coefficient D x α).val r + (coefficient D y α).val r
  rw [coefficient_val D _ _ _ hxy, coefficient_val D _ _ _ hx, coefficient_val D _ _ _ hy,
    map_add, Finsupp.add_apply, map_add]

/-- Inclusion of the completed coefficient ring into the completed PD polynomials. -/
@[expose] def completedCoeff (d : ℕ) :
    pdCompletion D ⟶ pdCompletion (polynomialPD D d) :=
  pdCompletionFunctor.map (polynomialCoeff D d)

/-- Multiplication by an arbitrary completed old coefficient is pointwise. -/
theorem coefficient_mul (x : pdCompletion D) (y : hat) (α : index) :
    coefficient D (completedCoeff D d x * y) α =
      x * coefficient D y α := by
  apply Subtype.ext
  funext r
  let s := 2 * (r + α.degree + 1)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val s)
  have hx : Ideal.Quotient.mk ((joint).level s) (algebraMap D W a) =
      (completedCoeff D d x).val s := by
    have e := liftPD_val (polynomialCoeff D d ≫ toPDCompletion (polynomialPD D d)) x s a ha
    exact (congrArg (fun z : W => Ideal.Quotient.mk ((joint).level s) z)
      (polynomialCoeff_apply D d a).symm).trans e.symm
  have hy := rep_spec D y s
  have hxy : Ideal.Quotient.mk ((joint).level s) (a • rep D y s) =
      (completedCoeff D d x * y).val s := by
    rw [Algebra.smul_def]
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) hx hy)
  have hr : Ideal.Quotient.mk ((old).level r) a = x.val r := by
    rw [← (old).compat x (show r ≤ s by omega), ← ha, Ideal.Quotient.factor_mk]
  change (coefficient D _ α).val r = x.val r * (coefficient D y α).val r
  rw [coefficient_val D _ _ _ hxy, coefficient_val D _ _ _ hy,
    map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hr]

end Series

end Masullo.ADII.Affine.ClassicalCech.Column
