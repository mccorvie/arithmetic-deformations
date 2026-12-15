module

public import Masullo.PartI.Chapter1.Envelopes.LocalEquations

/-! Proposition I.3.5.2.2. Away from the chosen prime the fractional
factors contribute only units in the denominators at finite precision. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open CategoryTheory Limits TauCeti
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ
variable {P : Type} [CommRing P] [Algebra S P]

section Denominators

variable (L : Ambient P) (l : Nat.Primes)

/-- Denominators sufficient to perform every δ-iteration for this prime. -/
private def poles : Submonoid P :=
  Submonoid.powers (l.val : P) ⊔ Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams l.val)^[j] (algebraMap S P (qInt l.val)))

private theorem poles_le : poles L l ≤ L.denoms l := by
  refine sup_le (Submonoid.powers_le.mpr ?_) le_sup_right
  apply (le_sup_left : _ ≤ L.denoms l)
  exact ⟨(l.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr l.property.ne_zero),
    Int.cast_natCast _⟩

private theorem poles_stable :
    poles L l ≤ (poles L l).comap (L.special.adamsRingHom l.property.ne_zero) := by
  rw [poles, sup_le_iff, Submonoid.powers_le, Submonoid.closure_le]
  constructor
  · change L.special.adamsRingHom _ (l.val : P) ∈ poles L l
    rw [map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ poles L l) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    apply (le_sup_right : Submonoid.closure _ ≤ poles L l)
    exact Submonoid.subset_closure ⟨j + 1, (Function.iterate_succ_apply' _ j _).trans
      (congrFun (L.special.coe_adamsRingHom l.property.ne_zero) _).symm⟩

private def comparison : Localization (poles L l) →ₐ[P] Localization (L.denoms l) :=
  let hl : poles L l ≤ (L.denoms l).comap (RingHom.id P) := poles_le L l
  { IsLocalization.map _ (RingHom.id P) hl with
    commutes' a := IsLocalization.map_eq (M := poles L l) (T := L.denoms l) hl a }

private theorem local_frob_coeff (x : P) :
    let := L.localizationDelta l
    let := Fact.mk l.property
    DeltaRing.frobenius l.val _ (algebraMap P (Localization (L.denoms l)) x) =
      algebraMap P _ (L.lambda.adams l.val x) := by
  let := L.deltaRing l
  let := L.localizationDelta l
  let := Fact.mk l.property
  refine ((L.localizationCoeff_isDeltaMap l).map_frobenius x).symm.trans ?_
  exact congrArg (algebraMap P _) (L.frobenius_deltaRing l x)

private theorem comparison_frob :
    let := L.localizationDelta l
    let := Fact.mk l.property
    let A := Localization (poles L l)
    let φ := L.special.adamsRingHom l.property.ne_zero
    (comparison L l).toRingHom.comp (IsLocalization.map A φ (poles_stable L l)) =
      (DeltaRing.frobenius l.val _).comp (comparison L l).toRingHom := by
  let := L.localizationDelta l
  let := Fact.mk l.property
  let i := comparison L l
  let A := Localization (poles L l)
  let φ := L.special.adamsRingHom l.property.ne_zero
  let ψ : A →+* A := IsLocalization.map _ φ (poles_stable L l)
  apply IsLocalization.ringHom_ext (poles L l)
  refine RingHom.ext fun x => ?_
  change i (ψ (algebraMap P A x)) = DeltaRing.frobenius l.val _ (i (algebraMap P A x))
  have hx : ψ (algebraMap P A x) = algebraMap P A (φ x) :=
    IsLocalization.map_eq (M := poles L l) (T := poles L l) (poles_stable L l) x
  rw [hx, i.commutes, i.commutes, local_frob_coeff]
  exact congrArg (algebraMap P _) (congrFun (L.special.coe_adamsRingHom l.property.ne_zero) x)

private theorem fractions_le (J : Ideal P) : L.Ef J l ≤ (comparison L l).range := by
  let A := Localization (poles L l)
  let i := comparison L l
  let φ := L.special.adamsRingHom l.property.ne_zero
  let ψ : A →+* A := IsLocalization.map _ φ (poles_stable L l)
  let := L.localizationDelta l
  let := Fact.mk l.property
  have hu : IsUnit (l.val : A) := by
    simpa only [map_natCast] using IsLocalization.map_units A
      (⟨(l.val : P), (le_sup_left : Submonoid.powers _ ≤ poles L l)
        (Submonoid.mem_powers _)⟩ : poles L l)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, _, n, rfl⟩
  change (DeltaRing.delta l.val)^[n] (L.fraction l x) ∈ i.range
  induction n with
  | zero =>
    let b : poles L l := ⟨algebraMap S P (qInt l.val),
      (le_sup_right : Submonoid.closure _ ≤ poles L l) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    have hm : poles L l ≤ (L.denoms l).comap (RingHom.id P) := poles_le L l
    refine ⟨IsLocalization.mk' A (L.lambda.adams l.val x) b, ?_⟩
    exact (IsLocalization.map_mk' (M := poles L l) (T := L.denoms l) hm _ b).trans
      (Localization.mk_eq_mk'_apply _ _).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, ha⟩ := ih
    rw [← ha]
    obtain ⟨b, hb⟩ := (show (l.val : A) ∣ ψ a - a ^ l.val from hu.dvd)
    have hu' := hu.map i
    rw [map_natCast] at hu'
    refine ⟨b, hu'.mul_right_injective ?_⟩
    have hf : i (ψ a) = DeltaRing.frobenius l.val _ (i a) := RingHom.congr_fun (comparison_frob L l) a
    have he := congrArg i hb
    rw [map_sub, map_pow, map_mul, map_natCast, hf, DeltaRing.frobenius_sub_pow] at he
    exact he.symm

private theorem orbit_mod_h {T : Type} [CommRing T] (f : P →+* T)
    (hq : f (algebraMap S P Polynomial.X) = 1) (j : ℕ) :
    f ((L.lambda.adams l.val)^[j] (algebraMap S P (qInt l.val))) = (l.val : T) := by
  induction j generalizing f with
  | zero =>
    let g := f.comp (algebraMap S P)
    have hx : g Polynomial.X = 1 := hq
    change g (qInt l.val) = _
    simp only [qInt_eq_sum, map_sum, map_pow, hx, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_one]
  | succ j ih =>
    let φ := L.special.adamsRingHom l.property.ne_zero
    have he (x : P) : φ x = L.lambda.adams l.val x :=
      congrFun (L.special.coe_adamsRingHom l.property.ne_zero) _
    rw [Function.iterate_succ_apply', ← he]
    exact ih (f.comp φ) (by
      rw [RingHom.comp_apply, he, L.adams_q _ l.property.ne_zero, map_pow, hq, one_pow])

private theorem no_zero [IsDomain P] [CharZero P] (e : P →+* ℤ)
    (he : e (algebraMap S P Polynomial.X) = 1) : (0 : P) ∉ L.denoms l := by
  have hle : L.denoms l ≤ nonZeroDivisors P := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz))
    · rintro _ ⟨j, rfl⟩
      apply mem_nonZeroDivisors_of_ne_zero
      intro hz
      have h := orbit_mod_h L l e he j
      dsimp only at hz
      rw [hz, map_zero] at h
      exact (Nat.cast_ne_zero.mpr l.property.ne_zero) h.symm
  exact fun h => nonZeroDivisors.ne_zero (hle h) rfl

private theorem units {T : Type} [CommRing T] (f : P →+* T) (hl : IsUnit (l.val : T))
    (hh : IsNilpotent (f (algebraMap S P h))) : ∀ b : poles L l, IsUnit (f b) := by
  suffices hle : poles L l ≤ (IsUnit.submonoid T).comap f from fun b => hle b.property
  rw [poles, sup_le_iff, Submonoid.powers_le, Submonoid.closure_le]
  refine ⟨by simpa only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, map_natCast] using hl, ?_⟩
  rintro _ ⟨j, rfl⟩
  let π := Ideal.Quotient.mk (Ideal.span {f (algebraMap S P h)})
  have hq : (π.comp f) (algebraMap S P Polynomial.X) = 1 := by
    have he : π (f (algebraMap S P h)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    let g := (π.comp f).comp (algebraMap S P)
    have h' : g Polynomial.X - g 1 = 0 := (map_sub g Polynomial.X 1).symm.trans he
    rw [map_one, sub_eq_zero] at h'
    exact h'
  have hm := orbit_mod_h L l (π.comp f) hq j
  rw [RingHom.comp_apply, ← map_natCast π, ← sub_eq_zero, ← map_sub] at hm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  change IsUnit (f _)
  rw [eq_add_of_sub_eq ha]
  exact ((Commute.all _ a).isNilpotent_mul_right hh).isUnit_add_right_of_commute hl (.all _ _)

private theorem other_factor {T : Type} [CommRing T] [Algebra P T] [IsDomain P]
    (hn : (0 : P) ∉ L.denoms l) (J : Ideal P) (hl : IsUnit (l.val : T))
    (hh : IsNilpotent (algebraMap P T (algebraMap S P h))) :
    ∃! _ : L.Ef J l →ₐ[P] T, True := by
  let i := comparison L l
  have hi : Function.Injective i :=
    IsLocalization.map_injective_of_injective' (poles L l) P _ (f := RingHom.id P)
      (Rₘ := Localization (poles L l)) (N := L.denoms l) (poles_le L l) hn Function.injective_id
  have hu := units L l (algebraMap P T) hl hh
  let F : Localization (poles L l) →ₐ[P] T :=
    { IsLocalization.lift hu with commutes' a := IsLocalization.lift_eq hu a }
  let g := F.comp ((AlgEquiv.ofInjective i hi).symm.toAlgHom.comp
    (Subalgebra.inclusion (fractions_le L l J)))
  refine ⟨g, trivial, fun k _ => AlgHom.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := fractions_le L l J x.property
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (poles L l) y
  have hx : x * algebraMap P (L.Ef J l) b = algebraMap P (L.Ef J l) a := by
    apply Subtype.ext
    have hr := congrArg i hab
    rw [map_mul, i.commutes, i.commutes, show i y = x.val from hy] at hr
    exact hr
  apply (hu b).mul_right_cancel
  rw [← k.commutes, ← map_mul, hx, k.commutes, k.commutes, ← g.commutes (b : P), ← map_mul, hx, g.commutes]

end Denominators

section Coproduct

variable [IsDomain P] [CharZero P] {T : Type} [CommRing T]
variable (L : Ambient P) (J : Ideal P) (p : Nat.Primes)

private theorem fraction_lift [Algebra P T] (e : P →+* ℤ)
    (he : e (algebraMap S P Polynomial.X) = 1) (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (algebraMap P T (algebraMap S P h))) (f : L.Ef J p →ₐ[P] T) :
    ∃! g : L.Bf J →ₐ[P] T, ∀ x, g (L.includeFraction J p x) = f x := by
  classical
  have other (l : Nat.Primes) (hl : l ≠ p) : ∃! _ : L.Ef J l →ₐ[P] T, True := by
    have hc : Nat.Coprime l.val p.val :=
      (Nat.coprime_primes l.property p.property).mpr (fun h => hl (Subtype.ext h))
    obtain ⟨n, hn⟩ := hp
    have hu : IsUnit (l.val : T) := isCoprime_zero_right.mp (hn ▸
      (show IsCoprime (l.val : T) ((p.val : T) ^ n) from hc.cast.pow_right))
    exact other_factor L l (no_zero L l e he) J hu hh
  let F (l : Nat.Primes) : L.Ef J l →ₐ[P] T := if hl : l = p then hl ▸ f else
    (other l hl).exists.choose
  let g := Sigma.desc (f := fun l => CommAlgCat.of P (L.Ef J l))
    (fun l => CommAlgCat.ofHom (F l))
  have hg (l) (x : L.Ef J l) : g.hom (L.includeFraction J l x) = F l x :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (Sigma.ι_comp_desc (fun l => CommAlgCat.ofHom (F l)) l)) x
  have hgp (x) : g.hom (L.includeFraction J p x) = f x := by
    rw [hg]
    simp only [F, dite_eq_left rfl]
  refine ⟨g.hom, hgp, fun k hk => ?_⟩
  suffices H : CommAlgCat.ofHom k = g by exact congrArg CommAlgCat.Hom.hom H
  apply colimit.hom_ext
  rintro ⟨l⟩
  apply CommAlgCat.hom_ext
  by_cases hl : l = p
  · subst l
    exact AlgHom.ext fun x => (hk x).trans (hgp x).symm
  · exact (other l hl).unique trivial trivial

/-- Paper: Proposition I.3.5.2.2, p. 101. Maps out of the p-factor extend to the
coproduct when p and the image of h are nilpotent. -/
public theorem extend_fraction (e : P →+* ℤ) (he : e (algebraMap S P Polynomial.X) = 1)
    (f : L.Ef J p →+* T) (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (f (algebraMap P _ (algebraMap S P h)))) :
    ∃ g : L.Bf J →+* T, ∀ x, g (L.includeFraction J p x) = f x := by
  let _ := (f.comp (algebraMap P _)).toAlgebra
  let a : L.Ef J p →ₐ[P] T := { f with commutes' := fun _ => rfl }
  obtain ⟨g, hg⟩ := (fraction_lift L J p e he hp hh a).exists
  exact ⟨g.toRingHom, hg⟩

/-- Paper: Proposition I.3.5.2.2, p. 101. At every finite (p,h)-adic precision
the image of the coproduct is already the image of the single p-factor. -/
public theorem fraction_image (e : P →+* ℤ) (he : e (algebraMap S P Polynomial.X) = 1)
    (f : L.Bf J →+* T) (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (f (algebraMap P _ (algebraMap S P h)))) (b : L.Bf J) :
    ∃ x, f (L.includeFraction J p x) = f b := by
  let _ := (f.comp (algebraMap P _)).toAlgebra
  let a : L.Bf J →ₐ[P] T := { f with commutes' := fun _ => rfl }
  let v := a.comp (L.includeFraction J p)
  have hp' : IsNilpotent (p.val : v.range) := by
    obtain ⟨n, hn⟩ := hp
    refine ⟨n, Subtype.ext ?_⟩
    change v.range.val ((p.val : v.range) ^ n) = v.range.val 0
    rw [map_pow, map_natCast, hn, map_zero]
  have hh' : IsNilpotent (algebraMap P v.range (algebraMap S P h)) := by
    obtain ⟨n, hn⟩ := hh
    refine ⟨n, Subtype.ext ?_⟩
    change v.range.val (_ ^ n) = v.range.val 0
    rw [map_pow, AlgHom.commutes, map_zero]
    exact hn
  obtain ⟨g, hg⟩ := (fraction_lift L J p e he hp' hh' v.rangeRestrict).exists
  have hga : v.range.val.comp g = a := (fraction_lift L J p e he hp hh v).unique
    (fun x => congrArg v.range.val (hg x)) (fun _ => rfl)
  have hm := (g b).property
  have hb : (g b : T) = f b := DFunLike.congr_fun hga b
  rw [hb] at hm
  exact hm

end Coproduct

section Operations

variable {P' : Type} [CommRing P'] [Algebra S P'] {L : Ambient P} {L' : Ambient P'}
variable {J : Ideal P} {J' : Ideal P'}

/-- Paper: Proposition I.3.5.2.2, p. 101. Frobenius on the actual fractional p-factor. -/
public def action (L : Ambient P) (J : Ideal P) (p : Nat.Primes) : L.Ef J p →+* L.Ef J p :=
  letI := Fact.mk p.property
  DeltaRing.frobenius p.val _

/-- Paper: Proposition I.3.5.2.2, p. 101. The action lifts the p-th power. -/
public theorem action_sub (p : Nat.Primes) (x : L.Ef J p) :
    (p.val : L.Ef J p) ∣ action L J p x - x ^ p.val := by
  let := Fact.mk p.property
  exact DeltaRing.natCast_dvd_frobenius_sub_pow x

private theorem action_val (p : Nat.Primes) (x : L.Ef J p) :
    let := L.localizationDelta p
    let := Fact.mk p.property
    (action L J p x).val = DeltaRing.frobenius p.val _ x.val := by
  let := L.localizationDelta p
  let := Fact.mk p.property
  have hδ : DeltaRing.IsDeltaMap p.val (L.Ef J p).val.toRingHom :=
    DeltaRing.isDeltaMap_subtype_subring (L.Ef J p).toSubring (L.delta_mem_Ef J p)
  exact hδ.map_frobenius x

/-- Paper: Proposition I.3.5.2.2, p. 101. The action raises q to its p-th power. -/
public theorem action_q (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    let q := algebraMap P (L.Ef J p) (algebraMap S P Polynomial.X)
    action L J p q = q ^ p.val := by
  let := L.localizationDelta p
  let := Fact.mk p.property
  intro q
  apply Subtype.ext
  rw [action_val]
  exact (local_frob_coeff L p _).trans ((congrArg (algebraMap P (Localization (L.denoms p)))
    (L.adams_q _ p.property.ne_zero)).trans (map_pow _ _ _))

/-- Paper: Proposition I.3.5.2.2, p. 101. The Frobenius on the p-factor commutes with
each map of presentations, by the same identity in the ambient localizations. -/
public theorem action_map (g : PresentationMap L J L' J') (p : Nat.Primes) (x : L.Ef J p) :
    action L' J' p ⟨g.localized p x, g.maps_fraction p x⟩ =
      ⟨g.localized p (action L J p x), g.maps_fraction p _⟩ := by
  let := L.localizationDelta p
  let := L'.localizationDelta p
  let := Fact.mk p.property
  have hc : (DeltaRing.frobenius p.val _).comp (g.localized p) =
      (g.localized p).comp (DeltaRing.frobenius p.val _) := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    have hg (a : P) : g.localized p (algebraMap P _ a) = algebraMap P' _ (g.toRingHom a) :=
      IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (g.maps_denoms p) a
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, hg, local_frob_coeff]
    exact congrArg (algebraMap P' _) (g.toPreLambdaHom.map_adams p.val a).symm
  apply Subtype.ext
  rw [action_val]
  change _ = g.localized p (action L J p x).val
  rw [action_val]
  exact RingHom.congr_fun hc x.val

end Operations
end Masullo.ADII.Scholze.PrimeAction
