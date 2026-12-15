module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import TauCeti.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Laurent coefficients modulo prime powers

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, line 1837).
Complete, Theorem II.3.8.4.1, p. 211 (`2:thm:p-etale`, lines 17509–17513).

In a ring where p is nilpotent, inverting e suffices to invert the whole
forward orbit. We apply this to the quotient of the integral localization.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory TauCeti

universe u

section Orbit

variable {S C E : Type*} [CommRing S] [CommRing C] [CommRing E]
    {p : ℕ} [Fact p.Prime] [DeltaRing p S]

local notation "φ" => DeltaRing.frobenius p S

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. If e maps to a unit and p is nilpotent
in the target, then every forward Frobenius iterate of e maps to a unit. -/
theorem isUnit_iterate (f : S →+* E) (hp : IsNilpotent (p : E)) {e : S} (he : IsUnit (f e))
    (n : ℕ) : IsUnit (f (φ^[n] e)) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply', DeltaRing.frobenius_apply, map_add, map_mul,
      map_natCast, map_pow]
    exact ((Commute.all _ _).isNilpotent_mul_right hp).isUnit_add_left_of_commute
      (ih.pow p) (Commute.all _ _)

local notation:max "orbit" f:arg e:arg =>
  Submonoid.closure (Set.range (fun n : ℕ => f (φ^[n] e)))

private theorem map_orbit_units (f : S →+* C) (e : S) (g : C →+* E)
    (hp : IsNilpotent (p : E)) (he : IsUnit (g (f e))) :
    orbit f e ≤ (IsUnit.submonoid E).comap g := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  exact isUnit_iterate (g.comp f) hp he n

private theorem away_orbit_mod (f : S →+* C) (e : S) (q : C →+* E)
    (hp : IsNilpotent (p : E)) :
    IsLocalization ((orbit f e).map q) (Localization.Away (q (f e))) := by
  let W := Localization.Away (q (f e))
  let j := algebraMap E W
  apply IsLocalization.of_le (Submonoid.powers (q (f e)))
  · exact Submonoid.powers_le.mpr
      ⟨f e, Submonoid.subset_closure ⟨0, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hp' : IsNilpotent (p : W) := by simpa only [map_natCast] using hp.map j
    exact map_orbit_units f e (j.comp q) hp' (IsLocalization.Away.algebraMap_isUnit (S := W) (q (f e))) hx

local notation:max "modI" X:arg n:arg => Ideal.span {((n : ℕ) : X)}

private theorem quotient_away (f : S →+* C) (e : S) (g : C →+* E)
    (hg : letI := g.toAlgebra
          IsLocalization (orbit f e) E) (r : ℕ) :
    letI := (Ideal.quotientMap (modI E (p^r)) g Ideal.span_natCast_le_comap
      (I := modI C (p^r))).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (modI C (p^r)) (f e)) (E ⧸ modI E (p^r)) := by
  let q := Ideal.Quotient.mk (modI C (p^r))
  let w := Ideal.Quotient.mk (modI E (p^r))
  let := g.toAlgebra
  let := (Ideal.quotientMap (modI E (p^r)) g Ideal.span_natCast_le_comap (I := modI C (p^r))).toAlgebra
  have : IsLocalization (orbit f e) E := hg
  have hp : IsNilpotent (p : C ⧸ modI C (p^r)) := by
    refine ⟨r, ?_⟩
    rw [← map_natCast q, ← map_pow, ← Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have := away_orbit_mod f e q hp
  apply (IsLocalization.isLocalization_iff_of_isLocalization ((orbit f e).map q)
    (Submonoid.powers (q (f e))) (Localization.Away (q (f e)))).mp
  apply IsLocalization.of_surjective (orbit f e) E q Ideal.Quotient.mk_surjective
    w Ideal.Quotient.mk_surjective rfl
  simp only [q, w, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]

/-- Clearing a denominator and lifting its inverse modulo m. -/
private theorem inverse_mod (m : ℕ) (s : C) (h : IsUnit (Ideal.Quotient.mk (modI C m) s)) :
    ∃ w z : C, s * w = 1 + (m : C) * z := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (modI C m))] at hu
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hu)
  exact ⟨w, z, by rw [← hz]; ring⟩

private theorem localization_exact (M : Submonoid C) [Algebra C E] [IsLocalization M E]
    (m : ℕ) (h : ∀ s : M, IsUnit (Ideal.Quotient.mk (modI C m) (s : C))) :
    let g := algebraMap C E
    (∀ y : E, ∃ (b : C) (z : E), y = g b + m • z) ∧
    (∀ (b : C) (x : E), g b + m • x = 0 → ∃ s : C, m • s = -b ∧ g s = x) ∧
    (∀ b : C, m • b = 0 → g b = 0 → b = 0) := by
  intro g
  simp only [nsmul_eq_mul]
  refine ⟨fun y => ?_, fun b x hx => ?_, fun b hb hgb => ?_⟩
  · obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj M y
    change y * g s = g a at ha
    obtain ⟨w, z, hw⟩ := inverse_mod m _ (h s)
    refine ⟨a * w, -(y * g z), ?_⟩
    rw [map_mul, ← ha, mul_assoc, ← map_mul, hw, map_add, map_mul, map_one, map_natCast]
    ring
  · obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj M x
    change x * g s = g a at ha
    have hzero : g (b * s + (m : C) * a) = 0 := by
      rw [map_add, map_mul, map_mul, map_natCast, ← ha, ← mul_assoc, ← add_mul, hx, zero_mul]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M E _).mp hzero
    obtain ⟨w, z, hw⟩ := inverse_mod m _ (h (t * s))
    change (t : C) * s * w = 1 + (m : C) * z at hw
    refine ⟨t * a * w + z * b, ?_, ?_⟩
    · linear_combination w * ht - b * hw
    · rw [map_add, map_mul, map_mul, map_mul, ← ha, eq_neg_of_add_eq_zero_left hx]
      have he := congrArg g hw
      simp only [map_mul, map_add, map_one, map_natCast] at he
      linear_combination x * he
  · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff M E b).mp hgb
    obtain ⟨w, z, hw⟩ := inverse_mod m _ (h s)
    linear_combination w * hs - b * hw - z * hb

end Orbit

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D) (a : SimplexCategory)
local instance laurentReductionPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "C" => L.charts.obj a
local notation "E" => L.laurent.obj a
local notation "d" => algebraMap B' C T.e
local notation:max "modI" X:arg n:arg => Ideal.span {((n : ℕ) : X)}
local notation:max "q" X:arg r:arg => Ideal.Quotient.mk (modI X (p.val ^ r))
local notation:max "locMod" r:arg => Ideal.quotientMap (modI E (p.val ^ r)) (L.loc a)
  Ideal.span_natCast_le_comap
local notation:max "W" r:arg => Localization.Away (q C r d)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The actual quotient of a Laurent
chart in degree a, with the map induced by its localization, is already
the localization of the corresponding quotient away from e alone. -/
theorem localizesAway_modPow (r : ℕ) :
    letI := (locMod r).toAlgebra
    IsLocalization.Away (q C r d) (E ⧸ modI E (p.val ^ r)) := by
  let := T.delta
  exact quotient_away (algebraMap B' C) T.e (L.loc a) (L.localizes a) r

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The canonical comparison from
reduction followed by inversion of e to reduction of the Laurent ring. -/
def reductionEquiv (r : ℕ) : W r ≃+* (E ⧸ modI E (p.val ^ r)) :=
  letI := (locMod r).toAlgebra
  letI : IsLocalization.Away (q C r d) (E ⧸ modI E (p.val ^ r)) :=
    L.localizesAway_modPow a r
  (IsLocalization.algEquiv (Submonoid.powers (q C r d)) (W r)
    (E ⧸ modI E (p.val ^ r))).toRingEquiv

/-- The comparison carries every reduced chart element to its actual
image under localization and reduction. -/
theorem reductionEquiv_apply (r : ℕ) (x : C) :
    L.reductionEquiv a r (algebraMap _ (W r) (q C r x)) = q E r (L.loc a x) := by
  let := (locMod r).toAlgebra
  have : IsLocalization.Away (q C r d) (E ⧸ modI E (p.val ^ r)) :=
    L.localizesAway_modPow a r
  exact (IsLocalization.algEquiv (Submonoid.powers (q C r d)) (W r)
    (E ⧸ modI E (p.val ^ r))).commutes _

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The Frobenius on the integral Laurent
diagram reduces modulo p to the p-th power map, including on fractions. -/
theorem frob_mod (x : E) :
    Ideal.Quotient.mk (modI E p.val) ((L.frob.app a).hom x) =
      Ideal.Quotient.mk (modI E p.val) x ^ p.val := by
  let π := Ideal.Quotient.mk (modI E p.val)
  let ψ := (L.frob.app a).hom
  have hp : (p.val : E ⧸ modI E p.val) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let := (L.stage a).delta
  have h (y : C) : π (ψ (L.loc a y)) = π (L.loc a y) ^ p.val := by
    rw [L.frob_loc, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast,
      map_add, map_pow, map_mul, map_natCast, hp, zero_mul, add_zero]
  let φ := @DeltaRing.frobenius p.val B' _ _ T.delta
  let M := Submonoid.closure (Set.range (fun n : ℕ => algebraMap B' C (φ^[n] T.e)))
  let := (L.loc a).toAlgebra
  have : IsLocalization M E := L.localizes a
  obtain ⟨⟨y, s⟩, he⟩ := IsLocalization.surj M x
  change x * L.loc a s = L.loc a y at he
  have hs : IsUnit (π (L.loc a s)) := (IsLocalization.map_units E s).map π
  apply (hs.pow p.val).mul_right_cancel
  change π (ψ x) * π (L.loc a s) ^ p.val = π x ^ p.val * π (L.loc a s) ^ p.val
  rw [← h s, ← map_mul, ← map_mul, he, h y, h s, ← mul_pow, ← map_mul, he]

section Away

local notation "U" => Localization.Away d
local notation "φ" => @DeltaRing.frobenius p.val B' _ _ T.delta
local notation "M" => Submonoid.closure (Set.range (fun n : ℕ => algebraMap B' C (φ^[n] T.e)))

private theorem unit_generator : IsUnit (L.loc a d) := by
  let := (L.loc a).toAlgebra
  have : IsLocalization M E := L.localizes a
  exact IsLocalization.map_units E (⟨d, Submonoid.subset_closure ⟨0, rfl⟩⟩ : M)

/-- The integral comparison from inversion of e alone to the Laurent
chart. There is no assertion of integral invertibility of this map. -/
def awayToLaurent : U →+* E :=
  IsLocalization.Away.lift d (unit_generator L a)

/-- The comparison commutes with the chart maps. -/
theorem awayToLaurent_apply (x : C) :
    L.awayToLaurent a (algebraMap C U x) = L.loc a x :=
  IsLocalization.Away.lift_eq d (unit_generator L a) x

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. Exactness of the square of multiplication
by pʳ on the two localizations in all three degrees of the total complex.
In particular the comparison captures the torsion term of derived reduction. -/
theorem awayToLaurent_exact (r : ℕ) :
    let g := L.awayToLaurent a
    let m := p.val ^ r
    (∀ y : E, ∃ (b : U) (z : E), y = g b + m • z) ∧
    (∀ (b : U) (x : E), g b + m • x = 0 → ∃ s : U, m • s = -b ∧ g s = x) ∧
    (∀ b : U, m • b = 0 → g b = 0 → b = 0) := by
  let := T.delta
  let := (L.loc a).toAlgebra
  let := (L.awayToLaurent a).toAlgebra
  have : IsLocalization M E := L.localizes a
  have : IsScalarTower C U E :=
    IsScalarTower.of_algebraMap_eq fun x => (L.awayToLaurent_apply a x).symm
  have := IsLocalization.isLocalization_of_submonoid_le U E (Submonoid.powers d) M
    (Submonoid.powers_le.mpr (Submonoid.subset_closure ⟨0, rfl⟩))
  refine localization_exact (Submonoid.map (algebraMap C U) M) (p.val ^ r) ?_
  rintro ⟨_, x, hx, rfl⟩
  have hp : IsNilpotent (p.val : U ⧸ modI U (p.val ^ r)) := by
    refine ⟨r, ?_⟩
    rw [← map_natCast (q U r), ← map_pow, ← Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hd : IsUnit (algebraMap C U d) := IsLocalization.Away.algebraMap_isUnit _
  exact map_orbit_units (algebraMap B' C) T.e ((q U r).comp (algebraMap C U)) hp (hd.map (q U r)) hx

end Away

end Masullo.ADIV.PrimeComparison.LaurentChart
