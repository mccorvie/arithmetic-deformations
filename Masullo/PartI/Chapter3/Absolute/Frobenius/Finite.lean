module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions
import Masullo.PartI.Chapter3.Absolute.Frobenius.Fractions

/-! Proposition I.3.5.2.2. The actual fractional p-factor controls
the finite (p,h)-adic quotients of each toric coefficient algebra. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open CategoryTheory Masullo.ADII.Affine
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

section FinitePrecision

variable {T : Type} [CommRing T]

/-- Every block of p successive q-integers contributes a factor in (p,h). -/
private theorem factorial_mem (p : Nat.Primes) (g : S →+* T) (n : ℕ) :
    g (d (n * p.val)) ∈ (Ideal.span {(p.val : T)} ⊔ Ideal.span {g h}) ^ n := by
  let I : Ideal T := Ideal.span {(p.val : T)} ⊔ Ideal.span {g h}
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    let π := Ideal.Quotient.mk I
    have hp : π (p.val : T) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have hq : (π.comp g) Polynomial.X = 1 := by
      have hm : (π.comp g) Polynomial.X - (π.comp g) 1 = 0 :=
        (map_sub _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (g h))))
      rwa [map_one, sub_eq_zero] at hm
    have hlast : g (qInt ((n+1) * p.val)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change (π.comp g) (qInt _) = 0
      rw [map_natCast] at hp
      simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_one, Nat.cast_mul, hp, mul_zero]
    have hl : n * p.val < (n+1) * p.val := by
      rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right p.property.pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hl))
    rw [hk] at hlast hl ⊢
    have hd : d (n * p.val) ∣ d k := by
      rw [d_eq_prod, d_eq_prod]
      exact Finset.prod_dvd_prod_of_subset _ _ (fun i => qInt (i + 1))
        (Finset.range_mono (Nat.le_of_lt_succ hl))
    have hd' : d (k+1) = d k * qInt (k+1) := by rw [d_eq_prod, d_eq_prod, Finset.prod_range_succ]
    rw [hd', map_mul, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mem_of_dvd _ (map_dvd g hd) ih) hlast

private theorem factorial_zero (p : Nat.Primes) (g : S →+* T)
    (hp : IsNilpotent (p.val : T)) (ht : IsNilpotent (g h)) :
    ∃ r, g (d (r+1)) = 0 := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨m, hm⟩ := ht
  have hm' : g h ^ (m+1) = 0 := pow_eq_zero_of_le (Nat.le_succ _) hm
  have hx := Ideal.sup_pow_add_le_pow_sup_pow (n := k) (m := m+1)
    (factorial_mem p g (k + (m+1)))
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, hk, hm', Ideal.span_singleton_eq_bot.mpr rfl,
    sup_bot_eq, Submodule.mem_bot] at hx
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.mul_pos (Nat.add_pos_right k (Nat.succ_pos m)) p.property.pos))
  rw [hr] at hx
  exact ⟨r, hx⟩

private theorem mixed_extend {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R]
    [Algebra S R] {U : Presentation P R} {B : CommAlgCat.{0} P}
    {X : OrderRing U B} {Y : OrderRing U (completed B)} (c : CompletionPair X Y)
    (p : Nat.Primes) (f : B →+* T) (hp : IsNilpotent (p.val : T)) (hh : IsNilpotent (f (parameter B))) :
    ∃ g : Y.HLimit →+* T, ∀ b : B, g (Y.HSystem.of (toCompletion B b)) = f b := by
  let s := (f.comp (algebraMap P B)).comp (algebraMap S P)
  obtain ⟨r, hr⟩ := factorial_zero p s hp hh
  obtain ⟨m, hm⟩ := hh
  let i := (m, 3 * (r+1))
  have hk : X.mixedIdeal i ≤ RingHom.ker f := by
    refine sup_le ?_ ((X.H_three_le_G (r+1)).trans ?_)
    · rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
      exact hm
    intro x hx
    rw [OrderRing.G] at hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [RingHom.mem_ker, smul_eq_mul, map_mul, show f (algebraMap P B (algebraMap S P
      (d (r+1)))) = 0 from hr, zero_mul]
  let π : X.mixedLimit →+* B ⧸ X.mixedIdeal i :=
    (Pi.evalRingHom _ i).comp X.mixedLimit.val.toRingHom
  let g := Ideal.Quotient.lift (X.mixedIdeal i) f (fun _ hx => RingHom.mem_ker.mp (hk hx))
  refine ⟨g.comp (π.comp c.mixedEquiv.toRingHom), fun b => ?_⟩
  have he : π (c.mixedEquiv (Y.HSystem.of (toCompletion B b))) = Ideal.Quotient.mk _ b :=
    (c.exists_mixedEquiv.choose_spec _ i b).mpr rfl
  exact congrArg g he

end FinitePrecision

section Toric

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R') (p : Nat.Primes)

private def includeAll : U.Bf U.J →+* coefficient U :=
  let Y := OrderRing.localD U.toPresentation poly
  Y.HSystem.of.comp (toCompletion (U.Bf U.J)).toRingHom

/-- The map from the actual p-factor through the coproduct to the completed coefficient. -/
public def includeAt : U.Ef U.J p →+* coefficient U :=
  (includeAll U).comp (U.includeFraction U.J p).toRingHom

private theorem scalar (s : S) :
    algebraMap Sh (coefficient U) (algebraMap S Sh s) =
      includeAll U (algebraMap P[e] _ (algebraMap S P[e] s)) := by
  let Y := OrderRing.localD U.toPresentation poly
  change Y.completedBaseMap (AdicCompletion.of _ S s) = _
  exact congrArg Y.HSystem.of ((AdicCompletion.mapₐ_of _ _ s).trans
    ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ s)))

/-- The image of every polynomial scalar in the p-factor is the completed base scalar. -/
public theorem includeAt_scalar (s : S) :
    includeAt U p (algebraMap P[e] _ (algebraMap S P[e] s)) =
      algebraMap Sh (coefficient U) (algebraMap S Sh s) := by
  rw [scalar]
  exact congrArg (includeAll U) ((U.includeFraction U.J p).commutes _)

/-- Maps of presentations intertwine the maps from both p-factors. -/
public theorem includeAt_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : U.Ef U.J p) :
    U.localCompletedMap V.toPresentation poly poly g (includeAt U p x) =
      includeAt V p ⟨g.localized p x, g.maps_fraction p x⟩ := by
  let X := OrderRing.localD U.toPresentation poly
  let Y := OrderRing.localD V.toPresentation poly
  exact (X.HSystem.map_of Y.HSystem g.completedMap id monotone_id
    (U.local_map_H V.toPresentation poly poly g) _).trans
    (congrArg Y.HSystem.of (g.completedMap_apply p x))

private def atOne (e : ℕ) : P[e] →+* ℤ :=
  (Polynomial.evalRingHom (1 : ℤ)).comp (MvPolynomial.aeval (fun _ : Fin e => (0 : S))).toRingHom

private theorem atOne_q (e : ℕ) : atOne e (algebraMap S P[e] Polynomial.X) = 1 := by
  rw [atOne, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    Algebra.algebraMap_self_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]

/-- A map at finite precision extends from the p-factor to the completed coefficient. -/
public theorem extendAt {T : Type} [CommRing T] (f : U.Ef U.J p →+* T)
    (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (f (algebraMap P[e] _ (algebraMap S P[e] h)))) :
    ∃ g : coefficient U →+* T, ∀ x, g (includeAt U p x) = f x := by
  obtain ⟨g, hg⟩ := extend_fraction U.toAmbient U.J p (atOne e) (atOne_q e) f hp hh
  have hgt : IsNilpotent (g (parameter (U.Bf U.J))) := by
    rw [parameter, ← (U.includeFraction U.J p).commutes, hg]
    exact hh
  obtain ⟨k, hk⟩ := mixed_extend (CompletionPair.localPolynomial U.toPresentation poly) p g hp hgt
  exact ⟨k, fun x => (hk _).trans (hg x)⟩

private theorem rho_surj (z : U.C) :
    ∃ b, U.localRho poly (toCompletion (U.Bf U.J) b) = z := by
  obtain ⟨a, ha⟩ := U.toPresentation.localRho_factors poly
  obtain ⟨y, rfl⟩ := a.surjective z
  obtain ⟨w, rfl⟩ := (local_completion_trunc U.toPresentation poly 0).2 y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact ⟨b, RingHom.congr_fun ha _⟩

private theorem residue_data :
    let B := coefficient U
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    ∃ π : B →+* F.limit, Function.Surjective π ∧
      (∀ x, π x = 0 ↔ parameter B ∣ x) ∧
      (∀ b, π (includeAll U b) = F.of (U.localRho poly (toCompletion (U.Bf U.J) b))) := by
  intro B F
  let Y := OrderRing.localD U.toPresentation poly
  let _ := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  let a : (Y.HLimit ⧸ Ideal.span {parameter Y.HLimit}) ≃+* F.limit := Y.specialFiberEquiv.toRingEquiv
  let π := a.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {parameter Y.HLimit}))
  have hπ : Function.Surjective π := a.surjective.comp Ideal.Quotient.mk_surjective
  refine ⟨π, hπ,
    fun x => ?_, fun b => ?_⟩
  · have ht : parameter B = parameter Y.HLimit := (scalar U h).trans
      (congrArg Y.HSystem.of ((toCompletion (U.Bf U.J)).commutes _))
    rw [ht]
    exact (map_eq_zero_iff a a.injective).trans
      (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
  · apply Subtype.ext
    funext n
    exact Y.exists_specialFiberEquiv.choose_spec (includeAll U b) n (toCompletion (U.Bf U.J) b) rfl

/-- Cancellation of p modulo h on each completed coefficient. -/
public theorem cancel_mod (x y : coefficient U)
    (hx : (p.val : coefficient U) * x = parameter (coefficient U) * y) :
    parameter (coefficient U) ∣ x := by
  obtain ⟨π, _, hk, _⟩ := residue_data U
  have ht := (hk _).mpr (dvd_refl _)
  have hπ := congrArg π hx
  rw [map_mul, map_mul, ht, zero_mul, map_natCast] at hπ
  let Y := OrderRing.localD U.toPresentation poly
  have hr := (pd_reduction U.specialEnvelope.object.dividedPowers p.val p.property
    (U.toPresentation.prime_regular_C Y p)).1
  rw [map_natCast] at hr
  exact (hk _).mp (hr (hπ.trans (mul_zero _).symm))

/-- The p-factor already supplies all residues modulo (p,h). -/
public theorem represent (x : coefficient U) :
    ∃ b, x - includeAt U p b ∈ primeIdeal p (coefficient U) := by
  let B := coefficient U
  let Y := OrderRing.localD U.toPresentation poly
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  obtain ⟨π, hπ, hk, hρ⟩ := residue_data U
  have hr := (pd_reduction U.specialEnvelope.object.dividedPowers p.val p.property
    (U.toPresentation.prime_regular_C Y p)).2 1
  rw [pow_one] at hr
  obtain ⟨a, ha⟩ := hr.2 (Ideal.Quotient.mk _ (π x))
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := rho_surj U z
  have he : Ideal.Quotient.mk (Ideal.span {F.of (p.val : U.C)}) (π x) =
      Ideal.Quotient.mk _ (π (includeAll U b)) := by rw [hρ]; exact ha.symm
  rw [map_natCast] at he
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  obtain ⟨y, rfl⟩ := hπ w
  have ht : parameter B ∣ x - includeAll U b - p.val * y := by
    apply (hk _).mp
    rw [map_sub, map_sub, map_mul, map_natCast, hw, sub_self]
  let I := primeIdeal p B
  let q := Ideal.Quotient.mk I
  have hp : q (p.val : B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hh : q (parameter B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨v, hv⟩ := ht
  have hq := congrArg q hv
  rw [map_sub, map_sub, map_mul, map_mul, hp, hh, zero_mul, zero_mul, sub_zero, sub_eq_zero] at hq
  have hp' : IsNilpotent (p.val : B ⧸ I) := ⟨1, by rw [pow_one, ← map_natCast q, hp]⟩
  have hh' : IsNilpotent ((q.comp (includeAll U)) (algebraMap P[e] _ (algebraMap S P[e] h))) :=
    ⟨1, by rw [pow_one, RingHom.comp_apply, ← scalar]; exact hh⟩
  obtain ⟨a, ha⟩ := fraction_image U.toAmbient U.J p (atOne e) (atOne_q e)
    (q.comp (includeAll U)) hp' hh' b
  exact ⟨a, Ideal.Quotient.eq.mp (hq.trans ha.symm)⟩

end Toric
end Masullo.ADII.Scholze.PrimeAction
