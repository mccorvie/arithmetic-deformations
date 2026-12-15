module

public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks

/-! Proposition I.3.5.2.2. Substituting on the actual fractional algebras.

We work first with scalar denominators whose values at one are nonzero units in A.
The comparison ring W allows every scalar denominator nonzero at one, so that the
Frobenius identity determines δ there. The quotient rule puts the iterates back in
the smaller localization of each prime factor. This gives an integral map on the
coproduct before forming any limits. -/

noncomputable section
namespace Masullo.ADII.Scholze.Parameter
open TauCeti CategoryTheory Limits
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable (A : Type) [CommRing A]

/-- Invert scalars whose value at one is nonzero and invertible on the special fibre. -/
@[expose] public def scalars : Submonoid S where
  carrier := {s | Polynomial.eval 1 s ≠ 0 ∧ IsUnit ((Polynomial.eval 1 s : ℤ) : A)}
  one_mem' := by
    change Polynomial.eval (1 : ℤ) 1 ≠ 0 ∧ IsUnit _
    rw [Polynomial.eval_one, Int.cast_one]
    exact ⟨one_ne_zero, isUnit_one⟩
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Int.cast_mul] at *
    exact ⟨mul_ne_zero hx.1 hy.1, hx.2.mul hy.2⟩

/-- The scalar denominators viewed in an algebra via the given map. -/
@[expose] public def invert {T : Type} [CommRing T] (i : S →+* T) : Submonoid T :=
  (scalars A).map i

variable {e : ℕ}
local notation "M" => invert A (algebraMap S P[e])
local notation "R" => Localization M
local notation "j" => algebraMap P[e] R
local notation "c" => algebraMap S P[e]

private theorem regular : M ≤ nonZeroDivisors P[e] := by
  rintro _ ⟨s, hs, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  exact MvPolynomial.C_ne_zero.mpr (fun he => hs.1 (he ▸ Polynomial.eval_zero))

public theorem unit_q : IsUnit (j (c Polynomial.X)) :=
  IsLocalization.map_units R (⟨_, Polynomial.X, by
    change Polynomial.eval (1 : ℤ) Polynomial.X ≠ 0 ∧ IsUnit _
    rw [Polynomial.eval_X, Int.cast_one]
    exact ⟨one_ne_zero, isUnit_one⟩, rfl⟩ : M)

private theorem zstep {T : Type} [CommRing T] (u : Tˣ) (b : ℤ)
    (hu : IsUnit (∑ k ∈ Finset.range b.natAbs, (u : T) ^ k)) :
    ∃ v : Tˣ, ((u ^ b : Tˣ) : T) - 1 = ((u : T) - 1) * (v : T) := by
  cases b with
  | ofNat n =>
    refine ⟨hu.unit, ?_⟩
    rw [hu.unit_spec, mul_comm]
    simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using
      (geom_sum_mul (u : T) n).symm
  | negSucc n =>
    refine ⟨-(hu.unit * (u ^ (n + 1))⁻¹), ?_⟩
    rw [Units.val_neg, Units.val_mul, hu.unit_spec, zpow_negSucc]
    have he := geom_sum_mul (u : T) (n+1)
    have hx := Units.mul_inv (u ^ (n+1))
    rw [Units.val_pow_eq_pow_val] at hx
    change _ = _ * -((∑ k ∈ Finset.range (n+1), (u : T) ^ k) * _)
    linear_combination (↑((u ^ (n+1))⁻¹) : T) * he + hx

private theorem zstep_pow (b : ℤ) (hb : b ≠ 0) (hu : IsUnit (b : A)) (a : ℕ) :
    let q := (unit_q A (e := e)).unit
    ∃ v : Rˣ, (((q ^ a) ^ b : Rˣ) : R) - 1 = ((q : R) ^ a - 1) * (v : R) := by
  intro q
  rw [← Units.val_pow_eq_pow_val]
  apply zstep
  let s : S := ∑ k ∈ Finset.range b.natAbs, (Polynomial.X ^ a) ^ k
  have hs : s ∈ scalars A := by
    change Polynomial.eval 1 s ≠ 0 ∧ IsUnit ((Polynomial.eval 1 s : ℤ) : A)
    simp only [s, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Finset.sum_const, Finset.card_range, nsmul_one, Int.natCast_natAbs]
    refine ⟨abs_ne_zero.mpr hb, ?_⟩
    rcases le_total 0 b with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Int.cast_neg]
      exact hu.neg
  have hunit : IsUnit (j (c s)) := IsLocalization.map_units R (⟨_, s, hs, rfl⟩ : M)
  simpa only [s, map_sum, map_pow, Units.val_pow_eq_pow_val, q, IsUnit.unit_spec] using hunit

/-- Paper: Proposition I.3.5.2.2, p. 101. The toric variables stay fixed, including
for negative powers of q. -/
public def subst (b : ℤ) : P[e] →+* R :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom R)
    (((unit_q A).unit ^ b : Rˣ) : R)) (fun i => j (MvPolynomial.X i))

public theorem subst_X (b : ℤ) (i : Fin e) :
    subst A b (MvPolynomial.X i) = j (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' (Polynomial.eval₂RingHom (Int.castRingHom R)
    (((unit_q A).unit ^ b : Rˣ) : R)) (fun k : Fin e => j (MvPolynomial.X k)) i

public theorem subst_q (b : ℤ) :
    subst A b (c Polynomial.X) = (((unit_q A).unit ^ b : Rˣ) : R) :=
  (MvPolynomial.eval₂Hom_C _ _ Polynomial.X).trans (Polynomial.eval₂_X _ _)

public theorem subst_h (b : ℤ) (hb : b ≠ 0) (hu : IsUnit (b : A)) :
    ∃ v : Rˣ, subst A b (c h) = j (c h) * v := by
  obtain ⟨v, hv⟩ := zstep_pow A (e := e) b hb hu 1
  refine ⟨v, ?_⟩
  rw [show h = Polynomial.X - 1 from rfl, map_sub, map_one, map_sub, map_one, map_sub,
    map_one, subst_q]
  simpa only [pow_one, IsUnit.unit_spec] using hv

/-- Paper: Proposition I.3.5.2.2, p. 101. The two geometric sums give a unit
relating the q-integers before and after substitution. -/
private theorem subst_qInt (b : ℤ) (hb : b ≠ 0) (hu : IsUnit (b : A)) (a : ℕ) :
    ∃ v : Rˣ, subst A b (c (qInt a)) = j (c (qInt a)) * v := by
  let := IsLocalization.isDomain_localization (regular A (e := e))
  have hh : j (c h) ≠ 0 := by
    apply (map_ne_zero_iff _ (IsLocalization.injective R (regular A))).mpr
    apply MvPolynomial.C_ne_zero.mpr
    change (Polynomial.X - 1 : S) ≠ 0
    simpa only [Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  obtain ⟨v, hv⟩ := subst_h A (e := e) b hb hu
  obtain ⟨w, hw⟩ := zstep_pow A (e := e) b hb hu a
  refine ⟨w * v⁻¹, ?_⟩
  have hi : qInt a * h = Polynomial.X ^ a - (1 : S) := by
    rw [qInt_eq_sum]
    exact geom_sum_mul _ _
  have h1 := congrArg ((subst A b).comp c) hi
  have h2 := congrArg ((j).comp c) hi
  simp only [RingHom.comp_apply, map_mul, map_sub, map_pow, map_one, subst_q, hv] at h1 h2
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hw
  apply mul_right_cancel₀ (mul_ne_zero hh v.ne_zero)
  rw [h1, Units.val_mul]
  calc
    _ = _ := hw
    _ = _ := by
      rw [← h2]
      linear_combination -(j (c (qInt a)) * j (c h) * (w : R)) * (Units.inv_mul v)

public theorem toric_ext {T : Type} [CommRing T] {f g : P[e] →+* T}
    (hq : f (c Polynomial.X) = g (c Polynomial.X))
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  apply MvPolynomial.ringHom_ext' _ hx
  exact Polynomial.ringHom_ext
    (RingHom.congr_fun (RingHom.ext_int ((f.comp c).comp Polynomial.C)
      ((g.comp c).comp Polynomial.C))) hq

public theorem subst_sub (b : ℤ) (hb : b ≠ 0) (hu : IsUnit (b : A)) (x : P[e]) :
    j (c h) ∣ subst A b x - j x := by
  let π := Ideal.Quotient.mk (Ideal.span {j (c h)})
  have hz : π (j (c h)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : π.comp (subst A b) = π.comp j := by
    apply toric_ext
    · have hX : c Polynomial.X = c h + 1 := by
        rw [show h = Polynomial.X - 1 from rfl, map_sub, map_one, sub_add_cancel]
      obtain ⟨v, hv⟩ := subst_h A (e := e) b hb hu
      rw [hX]
      simp only [RingHom.comp_apply, map_add, map_one, hv, map_mul, hz, zero_mul]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, subst_X]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (RingHom.congr_fun he x))

/-- Paper: Proposition I.3.5.2.2, p. 101. The q-factorials change by units. -/
public theorem subst_d (b : ℤ) (hb : b ≠ 0) (hu : IsUnit (b : A)) (a : ℕ) :
    j (c (d a)) ∣ subst A b (c (d a)) := by
  simp only [d_eq_prod, map_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  obtain ⟨v, hv⟩ := subst_qInt A (e := e) b hb hu (i+1)
  exact ⟨v, hv⟩

variable (L : Ambient P[e]) (p : Nat.Primes)
local notation "φ" => L.special.adamsRingHom p.property.ne_zero

private theorem adams (x : P[e]) : φ x = L.lambda.adams p.val x :=
  congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x

private theorem adams_q : φ (c Polynomial.X) = c Polynomial.X ^ p.val :=
  (adams L p _).trans (L.adams_q _ p.property.ne_zero)

private theorem stable (x : P[e]) (hx : x ∈ M) : φ x ∈ M := by
  obtain ⟨s, hs, rfl⟩ := hx
  let f := Polynomial.eval₂RingHom (Int.castRingHom S) (Polynomial.X ^ p.val)
  have he : (φ).comp c = (c).comp f := by
    apply Polynomial.ringHom_ext
    · intro n; rw [eq_intCast Polynomial.C, map_intCast, map_intCast]
    · change φ (c Polynomial.X) = c (f Polynomial.X)
      rw [adams_q, show f Polynomial.X = Polynomial.X ^ p.val from Polynomial.eval₂_X _ _, map_pow]
  have he' : (Polynomial.evalRingHom (1 : ℤ)).comp f = Polynomial.evalRingHom (1 : ℤ) := by
    apply Polynomial.ringHom_ext
    · intro n; rw [eq_intCast Polynomial.C, map_intCast, map_intCast]
    · change Polynomial.eval 1 (f Polynomial.X) = Polynomial.eval 1 Polynomial.X
      rw [show f Polynomial.X = Polynomial.X ^ p.val from Polynomial.eval₂_X _ _,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow]
  refine ⟨f s, ?_, (RingHom.congr_fun he s).symm⟩
  have hs' : Polynomial.eval 1 (f s) = Polynomial.eval 1 s := RingHom.congr_fun he' s
  change Polynomial.eval 1 (f s) ≠ 0 ∧ IsUnit ((Polynomial.eval 1 (f s) : ℤ) : A)
  rw [hs']
  exact hs

private theorem denoms_le : L.denoms p ≤ invert ℚ c := by
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    have hn' := nonZeroDivisors.ne_zero hn
    refine ⟨Polynomial.C n, ?_, ?_⟩
    · change Polynomial.eval 1 (Polynomial.C n) ≠ 0 ∧ IsUnit _
      rw [Polynomial.eval_C]
      exact ⟨hn', isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn')⟩
    · rw [eq_intCast Polynomial.C, map_intCast]
      rfl
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero =>
      refine ⟨qInt p.val, ?_, rfl⟩
      change Polynomial.eval 1 (qInt p.val) ≠ 0 ∧ IsUnit _
      simp only [qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_one, Int.cast_natCast]
      exact ⟨Nat.cast_ne_zero.mpr p.property.ne_zero,
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)⟩
    | succ n ih =>
      dsimp only
      rw [Function.iterate_succ_apply', ← adams L p]
      exact stable ℚ L p _ ih

private theorem small_le : M ≤ invert ℚ c := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, ⟨hs.1, isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hs.1)⟩, rfl⟩

local notation "W" => Localization (invert ℚ c)
local notation "iP" => algebraMap P[e] W
local notation "Q" => Localization (L.denoms p)
local notation "iQ" => algebraMap P[e] Q

private theorem adams_comm (ht : L.IsToric) (b : ℤ)
    (l : R →+* W) (hl : ∀ x, l (j x) = iP x)
    (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x)) :
    (l.comp (subst A b)).comp φ = F.comp (l.comp (subst A b)) := by
  apply toric_ext
  · simp only [RingHom.comp_apply, adams_q, map_pow, subst_q]
    let u := (unit_q A (e := e)).unit
    have he : Units.map F.toMonoidHom (Units.map l.toMonoidHom u) =
        (Units.map l.toMonoidHom u) ^ p.val := by
      apply Units.ext
      change F (l (j (c Polynomial.X))) = (l (j (c Polynomial.X))) ^ p.val
      rw [hl, hF, adams_q, map_pow]
    change ((Units.map l.toMonoidHom (u ^ b) : Wˣ) : W) ^ p.val =
      ↑(Units.map F.toMonoidHom (Units.map l.toMonoidHom (u ^ b)))
    rw [map_zpow, map_zpow, he, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]
  · intro k
    simp only [RingHom.comp_apply, adams, ht p, map_pow, subst_X, hl, hF]

private theorem extend_Q (t : P[e] →+* W) (F : W →+* W)
    (hF : t.comp φ = F.comp t) (ht : IsUnit (t (c (qInt p.val)))) :
    ∃ f : Q →+* W, (∀ x, f (iQ x) = t x) ∧
      ∀ x, F (f x) = f (L.localizationFrobenius p x) := by
  have hu : L.denoms p ≤ (IsUnit.submonoid W).comap t := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨n, hn, rfl⟩
      change IsUnit (t (n : P[e]))
      rw [map_intCast, ← map_intCast iP]
      exact IsLocalization.map_units W (⟨_, denoms_le L p
        ((le_sup_left : _ ≤ L.denoms p) ⟨n, hn, rfl⟩)⟩ : invert ℚ c)
    · rintro _ ⟨n, rfl⟩
      change IsUnit (t ((L.lambda.adams p.val)^[n] (c (qInt p.val))))
      induction n with
      | zero => exact ht
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← adams L p, ← RingHom.comp_apply, hF]
        exact ih.map F
  let f : Q →+* W := IsLocalization.lift (g := t) (fun x : L.denoms p => hu x.property)
  have hf (x : P[e]) : f (iQ x) = t x := IsLocalization.lift_eq _ _
  have hcomm : F.comp f = f.comp (L.localizationFrobenius p) := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro x
    have hφ : L.localizationFrobenius p (iQ x) = iQ (φ x) := by
      have : Fact p.val.Prime := ⟨p.property⟩
      let := L.deltaRing p
      exact (IsLocalization.map_eq («M» := L.denoms p) (T := L.denoms p)
        («S» := Q) («Q» := Q) (g := DeltaRing.frobenius p.val P[e])
        (fun {_} hx => L.denoms_stable p _ hx) x).trans
        (congrArg iQ ((L.frobenius_deltaRing p x).trans (adams L p x).symm))
    simp only [RingHom.comp_apply, hφ, hf]
    exact (RingHom.congr_fun hF x).symm
  exact ⟨f, hf, RingHom.congr_fun hcomm⟩
end

section Range
variable {D E T : Type} [CommRing D] [CommRing E] [CommRing T]

private theorem in_range_of_mul (f : E →+* T) {x : T} {s : E}
    (hs : IsUnit s) (hx : f s * x ∈ f.range) : x ∈ f.range := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨↑hs.unit⁻¹ * a, ?_⟩
  rw [map_mul, ha, ← mul_assoc, ← map_mul]
  change f ((↑hs.unit⁻¹ : E) * hs.unit) * x = x
  rw [Units.inv_mul, map_one, one_mul]

-- The quotient rule for δ, after clearing a scalar denominator in the factor.
private theorem range_delta (p : ℕ) (M : Submonoid D) [Algebra D E] [IsLocalization M E]
    (f : E →+* T) (F : T →+* T) (hp : IsUnit (p : T))
    (hd : ∀ y : D, ∃ z : D, F (f (algebraMap D E y)) =
      f (algebraMap D E y) ^ p + p * f (algebraMap D E z))
    (hu : ∀ s : M, ∃ v : E, IsUnit v ∧ F (f (algebraMap D E s)) = f v)
    {x dx : T} (he : F x = x ^ p + p * dx) (hx : x ∈ f.range) : dx ∈ f.range := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalization.surj M a
  change a * algebraMap D E s = algebraMap D E y at hs
  obtain ⟨z, hz⟩ := hd y
  obtain ⟨w, hw⟩ := hd s
  obtain ⟨v, hv, hfv⟩ := hu s
  rw [← hs, map_mul, ha, map_mul, he, mul_pow] at hz
  apply in_range_of_mul f hv
  refine ⟨algebraMap D E z - a ^ p * algebraMap D E w, ?_⟩
  rw [map_sub, map_mul, map_pow, ha, ← hfv]
  apply hp.mul_right_inj.mp
  linear_combination -hz + x ^ p * hw

private theorem factor_range (f : E →+* T) (hf : Function.Injective f)
    (g : D →+* T) (hg : ∀ x, g x ∈ f.range) : ∃ k : D →+* E, ∀ x, f (k x) = g x := by
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf)
  exact ⟨e.symm.toRingHom.comp (g.codRestrict f.range hg),
    fun x => congrArg Subtype.val (e.apply_symm_apply ⟨g x, hg x⟩)⟩
end Range

section Fractions
variable (A : Type) [CommRing A] {e : ℕ} (L : Ambient P[e]) (J : Ideal P[e]) (p : Nat.Primes)
local notation "c" => algebraMap S P[e]
local notation "M" => invert A c
local notation "R" => Localization M
local notation "j" => algebraMap P[e] R
local notation "W" => Localization (invert ℚ c)
local notation "iP" => algebraMap P[e] W
local notation "Q" => Localization (L.denoms p)
local notation "iQ" => algebraMap P[e] Q
local notation "E" => L.Ef J p
local notation "mE" => Submonoid.map (algebraMap P[e] E) M
local notation "LE" => Localization mE
local notation "jE" => algebraMap E LE
local notation "φ" => L.special.adamsRingHom p.property.ne_zero

private theorem frac_eq (x : P[e]) :
    iQ (c (qInt p.val)) * L.fraction p x = iQ (φ x) := by
  rw [adams, Ambient.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' Q _ _

private theorem delta_eq (F : W →+* W) (f : Q →+* W)
    (hf : ∀ x, F (f x) = f (L.localizationFrobenius p x)) (x : Q) :
    F (f x) = (f x) ^ p.val + p.val * f ((L.localizationDelta p).delta x) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := L.localizationDelta p
  have hφ : L.localizationFrobenius p = DeltaRing.frobenius p.val Q :=
    (DeltaRing.frobenius_ofFrobeniusLift _ _ _).symm
  rw [hf, hφ, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]

private theorem iter_range (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x))
    (f g : Q →+* W) (hf : ∀ x, F (f x) = f (L.localizationFrobenius p x))
    (hg : ∀ x, F (g x) = g (L.localizationFrobenius p x))
    (u : LE →+* W) (hu : ∀ y : E, u (jE y) = f y)
    (huP : ∀ x, u (jE (algebraMap P[e] E x)) = iP x) (x : P[e])
    (h0 : g (L.fraction p x) ∈ u.range) (n : ℕ) :
    g (L.fractionIterate p x n) ∈ u.range := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Ambient.fractionIterate, Function.iterate_succ_apply']
    have hp : IsUnit (p.val : W) := by
      rw [← map_natCast iP]
      exact IsLocalization.map_units W (⟨_, denoms_le L p
        ((le_sup_left : _ ≤ L.denoms p) ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero
          (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩)⟩ : invert ℚ c)
    refine range_delta p.val mE u F hp ?_ ?_ (delta_eq L p F g hg _) ih
    · intro y
      refine ⟨⟨_, L.delta_mem_Ef J p y y.property⟩, ?_⟩
      rw [hu, hu]
      exact delta_eq L p F f hf y
    · rintro ⟨_, s, hs, rfl⟩
      refine ⟨jE (algebraMap P[e] E (φ s)),
        IsLocalization.map_units LE (⟨_, _, stable A L p s hs, rfl⟩ : mE), ?_⟩
      change F (u (jE (algebraMap P[e] E s))) = _
      rw [huP, hF, huP]

-- For x in J the difference between its substitution and x is divisible
-- by h. Adjoining h to J leaves the fractional algebra unchanged.
private theorem first_range (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x))
    (l : R →+* W) (hl : ∀ x, l (j x) = iP x)
    (hcomm : (l.comp (subst A b)).comp φ = F.comp (l.comp (subst A b)))
    (f g : Q →+* W) (hf : ∀ x, f (iQ x) = iP x) (hg : ∀ x, g (iQ x) = l (subst A b x))
    (u : LE →+* W) (hu : ∀ y : E, u (jE y) = f y)
    (k : R →+* LE) (hk : ∀ x, u (k x) = l x)
    (x : P[e]) (hx : x ∈ J) : g (L.fraction p x) ∈ u.range := by
  obtain ⟨v, hv⟩ := subst_qInt A (e := e) b hb ha p.val
  obtain ⟨y, hy⟩ := subst_sub A b hb ha x
  let r : R →+* R := IsLocalization.map («M» := M) (T := M) R φ (fun {_} => stable A L p _)
  have hr : F.comp l = l.comp r := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro z
    have he : r (j z) = j (φ z) :=
      IsLocalization.map_eq («M» := M) (T := M) (g := φ) (fun {_} => stable A L p _) z
    simp only [RingHom.comp_apply, hl, he, hF]
  have he : F (l (subst A b x)) = iP (φ x) + iP (φ (c h)) * l (r y) := by
    rw [sub_eq_iff_eq_add'.mp hy, map_add, map_mul, hl, hl, map_add, map_mul, hF, hF]
    exact congrArg (fun t => iP (φ x) + iP (φ (c h)) * t) (RingHom.congr_fun hr y)
  have hx' : f (L.fraction p x) ∈ u.range :=
    ⟨jE (L.fractionGenerator J p x hx 0), hu _⟩
  have hh' : f (L.fraction p (c h)) ∈ u.range := by
    have hh : L.fraction p (c h) ∈ E := by
      rw [← fractional_add_h L J p]
      exact Algebra.subset_adjoin ⟨_, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _), 0, rfl⟩
    exact ⟨jE ⟨_, hh⟩, hu _⟩
  apply in_range_of_mul u (v.isUnit.map k)
  rw [hk]
  have hunit : IsUnit (iP (c (qInt p.val))) :=
    IsLocalization.map_units W (⟨_, denoms_le L p ((le_sup_right : _ ≤ L.denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩))⟩ : invert ℚ c)
  have heq : l v * g (L.fraction p x) =
      f (L.fraction p x) + f (L.fraction p (c h)) * l (r y) := by
    apply hunit.mul_right_inj.mp
    have h1 := congrArg g (frac_eq L p x)
    have h2 := congrArg f (frac_eq L p x)
    have h3 := congrArg f (frac_eq L p (c h))
    rw [map_mul, hg, hv, map_mul, hl, hg,
      show l (subst A b (φ x)) = F (l (subst A b x)) from RingHom.congr_fun hcomm x, he] at h1
    simp only [map_mul, hf] at h2 h3
    rw [← mul_assoc, h1, mul_add, ← mul_assoc, h2, h3]
  rw [heq]
  exact u.range.add_mem hx' (u.range.mul_mem hh' ⟨_, hk _⟩)


private theorem loc_inj {D T : Type} [CommRing D] [CommRing T] {N : Submonoid D}
    (f : Localization N →+* T) (hf : Function.Injective (f.comp (algebraMap D _))) :
    Function.Injective f := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq N f).mpr
  intro x y
  exact ⟨congrArg f, fun hxy => congrArg _ (hf hxy)⟩

/-- Substitution on one prime's actual algebra, with scalar denominators cleared. -/
private theorem exists_E (ht : L.IsToric) (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LE) (hk : ∀ x, k (j x) = jE (algebraMap P[e] E x)) :
    ∃ v : E →+* LE, ∀ x, v (algebraMap P[e] E x) = k (subst A b x) := by
  let F := IsLocalization.map («M» := invert ℚ c) («S» := W) (T := invert ℚ c)
    W φ (fun {_} => stable ℚ L p _)
  have hF (x) : F (iP x) = iP (φ x) :=
    IsLocalization.map_eq («M» := invert ℚ c) (T := invert ℚ c) (g := φ) (fun {_} => stable ℚ L p _) x
  let l : R →+* W := IsLocalization.lift (g := iP)
    (fun s : M => IsLocalization.map_units W (⟨_, small_le A s.property⟩ : invert ℚ c))
  have hl (x) : l (j x) = iP x := IsLocalization.lift_eq _ _
  have hcomm := adams_comm A L p ht b l hl F hF
  have hq : IsUnit (iP (c (qInt p.val))) :=
    IsLocalization.map_units W (⟨_, denoms_le L p ((le_sup_right : _ ≤ L.denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩))⟩ : invert ℚ c)
  obtain ⟨f, hf, hf'⟩ := extend_Q L p iP F (RingHom.ext fun x => (hF x).symm) hq
  have hq' : IsUnit ((l.comp (subst A b)) (c (qInt p.val))) := by
    obtain ⟨v, hv⟩ := subst_qInt A (e := e) b hb ha p.val
    rw [RingHom.comp_apply, hv, map_mul, hl]
    exact hq.mul (v.isUnit.map l)
  obtain ⟨g, hg, hg'⟩ := extend_Q L p _ F hcomm hq'
  let fE := f.comp (E).val.toRingHom
  have hunit : ∀ s : mE, IsUnit (fE s) := by
    rintro ⟨_, x, hx, rfl⟩
    change IsUnit (f (iQ x))
    rw [hf]
    exact IsLocalization.map_units W (⟨_, small_le A hx⟩ : invert ℚ c)
  let u : LE →+* W := IsLocalization.lift hunit
  have hu (y : E) : u (jE y) = f y := IsLocalization.lift_eq _ _
  have huP (x) : u (jE (algebraMap P[e] E x)) = iP x := (hu _).trans (hf x)
  have hul : u.comp k = l := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hk, huP, hl]
  have hfi : Function.Injective f := loc_inj f (by
    rw [show f.comp iQ = iP from RingHom.ext hf]
    exact IsLocalization.injective W (regular ℚ))
  have hui : Function.Injective u := loc_inj u (by
    rw [show u.comp jE = fE from RingHom.ext hu]
    exact hfi.comp (fun _ _ h => Subtype.ext h))
  have hr (x : E) : g x ∈ u.range := by
    refine Algebra.adjoin_induction (p := fun z _ => g z ∈ u.range) ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨y, hy, n, rfl⟩
      exact iter_range A L J p F hF f g hf' hg' u hu huP y
        (first_range A L J p b hb ha F hF l hl hcomm f g hf hg u hu k
          (RingHom.congr_fun hul) y hy) n
    · intro a
      exact ⟨k (subst A b a), (RingHom.congr_fun hul _).trans (hg a).symm⟩
    · intro y z _ _ hy hz
      rw [map_add]
      exact u.range.add_mem hy hz
    · intro y z _ _ hy hz
      rw [map_mul]
      exact u.range.mul_mem hy hz
  obtain ⟨v, hv⟩ := factor_range u hui (g.comp (E).val.toRingHom) hr
  exact ⟨v, fun x => hui ((hv _).trans ((hg x).trans (RingHom.congr_fun hul _).symm))⟩
end Fractions


section Tensor
variable (A : Type) [CommRing A] {e : ℕ} (L : Ambient P[e]) (J : Ideal P[e])
local notation "c" => algebraMap S P[e]
local notation "M" => invert A c
local notation "R" => Localization M
local notation "j" => algebraMap P[e] R
local notation "B" => L.Bf J
local notation "iB" => algebraMap P[e] B
local notation "mB" => Submonoid.map iB M
local notation "LB" => Localization mB
local notation "jB" => algebraMap B LB

/-- Paper: Proposition I.3.5.2.2, p. 101. The maps on the separate prime factors
agree on the toric polynomial ring, hence define a single map out of the coproduct. -/
public theorem exists_B (ht : L.IsToric) (b : ℤ) (hb : b ≠ 0) (ha : IsUnit (b : A))
    (k : R →+* LB) (hk : ∀ x, k (j x) = jB (iB x)) :
    ∃ v : B →+* LB, ∀ x, v (iB x) = k (subst A b x) := by
  have hfactor (p : Nat.Primes) :
      ∃ v : L.Ef J p →+* LB, ∀ x, v (algebraMap P[e] _ x) = k (subst A b x) := by
    let D := L.Ef J p
    let N := (M).map (algebraMap P[e] D)
    let T := Localization N
    let r : R →+* T := IsLocalization.map («M» := M) (T := N) T (algebraMap P[e] D)
      (fun x hx => ⟨x, hx, rfl⟩)
    have hr (x) : r (j x) = algebraMap D T (algebraMap P[e] D x) :=
      IsLocalization.map_eq («M» := M) (T := N) (g := algebraMap P[e] D)
        (fun x hx => ⟨x, hx, rfl⟩) x
    obtain ⟨v, hv⟩ := exists_E A L J p ht b hb ha r hr
    let i := L.includeFraction J p
    have hle : N ≤ (mB).comap i.toRingHom := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (i.commutes x).symm⟩
    let w : T →+* LB := IsLocalization.map LB i.toRingHom hle
    have hw (x : D) : w (algebraMap D T x) = jB (i x) :=
      IsLocalization.map_eq («M» := N) (T := mB) hle x
    have hw' : w.comp r = k := by
      apply IsLocalization.ringHom_ext M
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, hr, hw, hk]
      exact congrArg jB (i.commutes x)
    exact ⟨w.comp v, fun x => (congrArg w (hv x)).trans (RingHom.congr_fun hw' _)⟩
  choose v hv using hfactor
  let : Algebra P[e] LB := (k.comp (subst A b)).toAlgebra
  let f (p : Nat.Primes) : L.Ef J p →ₐ[P[e]] LB := { v p with commutes' := hv p }
  let w := Sigma.desc (f := fun p => CommAlgCat.of P[e] (L.Ef J p))
    (fun p => CommAlgCat.ofHom (f p))
  exact ⟨w.hom.toRingHom, w.hom.commutes⟩

/-- Clearing only scalar denominators which remain nonzero at one suffices
for every element of the infinite tensor product. -/
public theorem clear_B (z : B) :
    ∃ s ∈ scalars ℚ, ∃ x : P[e], iB (c s) * z = iB x := by
  let v (a : Σ p : Nat.Primes, L.Ef J p) : B := L.includeFraction J a.1 a.2
  let C := Algebra.adjoin P[e] (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict C
    (fun x => Algebra.subset_adjoin ⟨⟨p, x⟩, rfl⟩)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of P[e] (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  have hk : CommAlgCat.ofHom (C.val.comp k.hom) = 𝟙 (L.Bf J) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have he := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc
      (fun p => CommAlgCat.ofHom (i p)) p)) x
    exact congrArg Subtype.val he
  have hz : (k.hom z : B) = z := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hk) z
  rw [← hz]
  refine Algebra.adjoin_induction (p := fun y _ => ∃ s ∈ scalars ℚ, ∃ x : P[e],
    iB (c s) * y = iB x) ?_ ?_ ?_ ?_ (k.hom z).property
  · rintro _ ⟨⟨p, y⟩, rfl⟩
    obtain ⟨⟨x, t⟩, he⟩ := IsLocalization.surj (L.denoms p) y.val
    obtain ⟨s, hs, hts⟩ := denoms_le L p t.property
    refine ⟨s, hs, x, ?_⟩
    let l := L.includeFraction J p
    change iB (c s) * l y = _
    rw [← l.commutes, ← l.commutes, ← map_mul]
    apply congrArg l
    apply Subtype.ext
    change algebraMap P[e] _ (c s) * y.val = algebraMap P[e] _ x
    rw [show c s = t.val from hts, mul_comm]
    exact he
  · intro x
    exact ⟨1, one_mem _, x, by rw [map_one, map_one, one_mul]⟩
  · rintro x y _ _ ⟨s, hs, a, ha⟩ ⟨t, ht, d, hd⟩
    refine ⟨s*t, mul_mem hs ht, c t * a + c s * d, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, map_mul, ← ha, ← hd]
    ring
  · rintro x y _ _ ⟨s, hs, a, ha⟩ ⟨t, ht, d, hd⟩
    refine ⟨s*t, mul_mem hs ht, a*d, ?_⟩
    rw [map_mul, map_mul, map_mul, ← ha, ← hd]
    ring
end Tensor

end Masullo.ADII.Scholze.Parameter
