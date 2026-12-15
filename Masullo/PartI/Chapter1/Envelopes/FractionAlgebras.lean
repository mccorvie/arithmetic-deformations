module

public import Masullo.PartI.Chapter1.Envelopes.TensorEnvelope
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.DeltaRing.Subring
import Masullo.PartI.Chapter1.Envelopes.FractionAlgebras_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §2.2. Actual fractions and the comparison map from the adjunction. -/

public section
noncomputable section
namespace Masullo.ADII

open TauCeti CategoryTheory.Limits
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

local instance instPrimeFactSec2d (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Rationalize P and invert all the Frobenius
iterates of [p]q. Both localizations are taken in one step. -/
@[expose] def Ambient.denoms (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ⊔
    Submonoid.closure (Set.range fun j : ℕ =>
      (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

section

private theorem ambientFrobenius_apply (L : Ambient P) (p : Nat.Primes) (x : P) :
    letI := L.deltaRing p
    DeltaRing.frobenius p.val P x = L.lambda.adams p.val x := by
  let := L.deltaRing p
  exact (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift
    (L.prime_regular p) (L.special.adamsRingHom p.property.ne_zero) _) x).trans
    (congrFun (L.special.coe_adamsRingHom (n := p.val) p.property.ne_zero) x)

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The orbit of denominators is stable under
the Frobenius lift, so its localization has a canonical p-derivation. -/
theorem Ambient.denoms_stable (L : Ambient P) (p : Nat.Primes) :
    letI := L.deltaRing p
    ∀ x ∈ L.denoms p, DeltaRing.frobenius p.val P x ∈ L.denoms p := by
  let := L.deltaRing p
  let φ := DeltaRing.frobenius p.val P
  refine show L.denoms p ≤ (L.denoms p).comap φ.toMonoidHom from ?_
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    change φ (n : P) ∈ L.denoms p
    rw [map_intCast]
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤
      L.denoms p)
    exact ⟨n, hn, rfl⟩
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
    apply Submonoid.subset_closure
    refine ⟨j + 1, ?_⟩
    let f : P → P := L.lambda.adams p.val
    let q := algebraMap S P (qInt p.val)
    change f^[j + 1] q = φ (f^[j] q)
    exact (Function.iterate_succ_apply' f j q).trans (ambientFrobenius_apply L p _).symm

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The fraction with numerator φₚ(x) and
denominator [p]q, represented by a pair in the indicated localization. -/
@[expose] def Ambient.fraction (L : Ambient P) (p : Nat.Primes) (x : P) : Localization (L.denoms p) :=
  Localization.mk (L.lambda.adams p.val x)
    ⟨algebraMap S P (qInt p.val), by
      apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
      exact Submonoid.subset_closure ⟨0, rfl⟩⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The ambient Frobenius acts on the rational
localization by applying it to both entries of a fraction. -/
@[expose] def Ambient.localizationFrobenius (L : Ambient P) (p : Nat.Primes) :
    Localization (L.denoms p) →+* Localization (L.denoms p) :=
  letI := L.deltaRing p
  IsLocalization.map (M := L.denoms p) (T := L.denoms p) _ (DeltaRing.frobenius p.val P)
    (fun {s} hs => L.denoms_stable p s hs)

section

private theorem localizationFrobenius_coeff (L : Ambient P) (p : Nat.Primes) (a : P) :
    let inc := algebraMap P (Localization (L.denoms p))
    L.localizationFrobenius p (inc a) = inc (L.lambda.adams p.val a) := by
  let := L.deltaRing p
  let φ := DeltaRing.frobenius p.val P
  have he := IsLocalization.map_eq (M := L.denoms p) (T := L.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L.denoms p))
    (g := φ) (fun {_} hx => L.denoms_stable p _ hx) a
  exact he.trans (congrArg (algebraMap P (Localization (L.denoms p)))
    (ambientFrobenius_apply L p a))

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Agreement with the ambient Frobenius on P
determines its extension to the localization uniquely. -/
theorem Ambient.localizationFrobenius_unique (L : Ambient P) (p : Nat.Primes)
    (f : Localization (L.denoms p) →+* Localization (L.denoms p))
    (hf : ∀ a : P, f (algebraMap P _ a) = algebraMap P _ (L.lambda.adams p.val a)) :
    f = L.localizationFrobenius p := by
  apply IsLocalization.ringHom_ext (L.denoms p)
  exact RingHom.ext fun a => (hf a).trans (localizationFrobenius_coeff L p a).symm

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The δₚ-structure on the rational localization
is the canonical extension along the localization map. The integer denominators
make p a unit, giving both regularity and divisibility by p. -/
@[expose, instance_reducible] def Ambient.localizationDelta (L : Ambient P) (p : Nat.Primes) :
    DeltaRing p.val (Localization (L.denoms p)) :=
  have hp : (p.val : P) ∈ L.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ L.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
      Int.cast_natCast _⟩
  have hu : IsUnit (p.val : Localization (L.denoms p)) := by
    simpa only [map_natCast] using IsLocalization.map_units (Localization (L.denoms p))
      (⟨(p.val : P), hp⟩ : L.denoms p)
  DeltaRing.ofFrobeniusLift hu.isRegular (L.localizationFrobenius p) ⟨fun _ => hu.dvd⟩

section

private theorem localizationFrobenius_eq (L : Ambient P) (p : Nat.Primes) :
    letI := L.localizationDelta p
    DeltaRing.frobenius p.val (Localization (L.denoms p)) = L.localizationFrobenius p :=
  DeltaRing.frobenius_ofFrobeniusLift _ _ _

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The Frobenius of the localized δₚ-structure
sends a/s to φₚ(a)/φₚ(s), with φₚ(s) a member of the same denominator monoid. -/
theorem Ambient.frobenius_localizationDelta_mk (L : Ambient P) (p : Nat.Primes)
    (a : P) (s : L.denoms p) :
    letI := L.deltaRing p
    letI := L.localizationDelta p
    DeltaRing.frobenius p.val _ (Localization.mk a s) =
      Localization.mk (DeltaRing.frobenius p.val P a)
        ⟨DeltaRing.frobenius p.val P s, L.denoms_stable p s s.property⟩ := by
  let := L.deltaRing p
  let := L.localizationDelta p
  have he := IsLocalization.map_mk' (M := L.denoms p) (T := L.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L.denoms p))
    (g := DeltaRing.frobenius p.val P) (fun {_} hx => L.denoms_stable p _ hx) a s
  exact (RingHom.congr_fun (localizationFrobenius_eq L p) _).trans
    ((congrArg (L.localizationFrobenius p) (Localization.mk_eq_mk'_apply a s)).trans
      (he.trans (Localization.mk_eq_mk'_apply _ _).symm))

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The coefficient map to the localization preserves δₚ. -/
theorem Ambient.localizationCoeff_isDeltaMap (L : Ambient P) (p : Nat.Primes) :
    letI := L.deltaRing p
    letI := L.localizationDelta p
    DeltaRing.IsDeltaMap p.val (algebraMap P (Localization (L.denoms p))) := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let Q := Localization (L.denoms p)
  have hp : (p.val : P) ∈ L.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ L.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
      Int.cast_natCast _⟩
  have hu : IsUnit (p.val : Q) := by
    simpa only [map_natCast] using IsLocalization.map_units Q (⟨_, hp⟩ : L.denoms p)
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular (algebraMap P Q)).mpr
  exact RingHom.ext fun x =>
    (congrArg (algebraMap P Q) (ambientFrobenius_apply L p x)).trans
      ((localizationFrobenius_coeff L p x).symm.trans
        (RingHom.congr_fun (localizationFrobenius_eq L p) _).symm)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The jth δₚ-iterate of the actual fraction. -/
@[expose] def Ambient.fractionIterate (L : Ambient P) (p : Nat.Primes) (x : P) (j : ℕ) :
    Localization (L.denoms p) :=
  ((L.localizationDelta p).delta)^[j] (L.fraction p x)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The P-subalgebra generated by the fractions
for all elements of J and by all their δₚ-iterates. -/
@[expose] def Ambient.Ef (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    Subalgebra P (Localization (L.denoms p)) :=
  Algebra.adjoin P {z | ∃ x ∈ J, ∃ j, L.fractionIterate p x j = z}

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The subalgebra generated by the iterates
is closed under the localized p-derivation. -/
theorem Ambient.delta_mem_Ef (L : Ambient P) (J : Ideal P) (p : Nat.Primes)
    (x : Localization (L.denoms p)) (hx : x ∈ L.Ef J p) :
    (L.localizationDelta p).delta x ∈ L.Ef J p := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let A := L.Ef J p
  refine Algebra.adjoin_induction (p := fun z _ => DeltaRing.delta p.val z ∈ A)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, j, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨y, hy, j + 1, Function.iterate_succ_apply' _ _ _⟩
  · intro r
    rw [← (L.localizationCoeff_isDeltaMap p).map_delta r]
    exact A.algebraMap_mem _
  · intro y z hy hz hdy hdz
    have hcor : DeltaRing.addCorrection p.val y z ∈ A := by
      have he : A.val (DeltaRing.addCorrection p.val ⟨y, hy⟩ ⟨z, hz⟩) =
          DeltaRing.addCorrection p.val y z :=
        DeltaRing.map_addCorrection (p := p.val) A.val _ _
      rw [← he]
      exact Subtype.property _
    rw [DeltaRing.delta_add]
    exact A.add_mem (A.add_mem hdy hdz) hcor
  · intro y z hy hz hdy hdz
    rw [DeltaRing.delta_mul]
    exact A.add_mem (A.add_mem (A.mul_mem (A.pow_mem hy _) hdz)
      (A.mul_mem (A.pow_mem hz _) hdy)) (A.mul_mem (A.mul_mem (A.natCast_mem _) hdy) hdz)

instance instDeltaRingEfSec2 (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    DeltaRing p.val (L.Ef J p) :=
  letI := L.localizationDelta p
  DeltaRing.subring (L.Ef J p).toSubring (L.delta_mem_Ef J p)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The distinguished fractional elements
actually belong to the generated P-subalgebra. -/
@[expose] def Ambient.fractionGenerator (L : Ambient P) (J : Ideal P) (p : Nat.Primes)
    (x : P) (hx : x ∈ J) (j : ℕ) : L.Ef J p :=
  ⟨L.fractionIterate p x j, Algebra.subset_adjoin ⟨x, hx, j, rfl⟩⟩

section

private theorem qInt_mem_denoms (L : Ambient P) (p : Nat.Primes) :
    algebraMap S P (qInt p.val) ∈ L.denoms p := by
  apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
  exact Submonoid.subset_closure ⟨0, rfl⟩

private theorem mul_fraction (L : Ambient P) (p : Nat.Primes) (x : P) :
    algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) * L.fraction p x =
      algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val x) := by
  let d : L.denoms p := ⟨_, qInt_mem_denoms L p⟩
  exact (congrArg (algebraMap P (Localization (L.denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
      (IsLocalization.mk'_spec' _ _ d)

private theorem fraction_mem_span (L : Ambient P) (p : Nat.Primes)
    (A : Subalgebra P (Localization (L.denoms p))) {s : Set P}
    (hs : ∀ x ∈ s, L.fraction p x ∈ A) {x : P} (hx : x ∈ Ideal.span s) :
    L.fraction p x ∈ A := by
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  let inc := algebraMap P (Localization (L.denoms p))
  have hadams (a : P) : L.lambda.adams p.val a = φ a :=
    (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a).symm
  have hunit := IsLocalization.map_units (Localization (L.denoms p))
    (⟨_, qInt_mem_denoms L p⟩ : L.denoms p)
  have hmul (a) : inc (algebraMap S P (qInt p.val)) * L.fraction p a = inc (φ a) :=
    (mul_fraction L p a).trans (congrArg inc (hadams a))
  induction hx using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero =>
    have hz : L.fraction p 0 = 0 := hunit.mul_left_cancel (by rw [hmul, map_zero, map_zero, mul_zero])
    rw [hz]
    exact A.zero_mem
  | add a b _ _ ha hb =>
    have hab : L.fraction p (a + b) = L.fraction p a + L.fraction p b :=
      hunit.mul_left_cancel (by rw [hmul, mul_add, hmul, hmul, map_add, map_add])
    rw [hab]
    exact A.add_mem ha hb
  | smul a b _ hb =>
    have hab : L.fraction p (a * b) = inc (φ a) * L.fraction p b :=
      hunit.mul_left_cancel (by rw [hmul, mul_left_comm, hmul, map_mul, map_mul])
    simpa only [smul_eq_mul, hab] using A.mul_mem (A.algebraMap_mem (φ a)) hb

private theorem adams_h (L : Ambient P) (p : Nat.Primes) :
    L.lambda.adams p.val (algebraMap S P h) =
      algebraMap S P (h * qInt p.val) := by
  have he : h * qInt p.val = Polynomial.X ^ p.val - 1 := by
    rw [h, qInt_eq_sum, mul_geom_sum]
  let inc := algebraMap S P
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hφ (x : P) : φ x = L.lambda.adams p.val x :=
    congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x
  calc
    _ = φ (inc (Polynomial.X - 1)) := (hφ _).symm
    _ = inc Polynomial.X ^ p.val - 1 := by
      rw [map_sub inc, map_one inc, map_sub φ, map_one φ, hφ, L.adams_q _ p.property.ne_zero]
    _ = inc (Polynomial.X ^ p.val - 1) := by rw [map_sub inc, map_pow inc, map_one inc]
    _ = _ := congrArg inc he.symm

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Adding h to the ideal leaves the same
subalgebra of the same localization, before completion. -/
theorem fractional_add_h (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    L.Ef (J ⊔ Ideal.span {algebraMap S P h}) p = L.Ef J p := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨x, hx, j, rfl⟩
    have hfrac : L.fraction p (algebraMap S P h) =
        algebraMap P (Localization (L.denoms p)) (algebraMap S P h) := by
      let d : L.denoms p := ⟨_, qInt_mem_denoms L p⟩
      refine (IsLocalization.map_units (Localization (L.denoms p)) d).mul_left_cancel ?_
      change _ * L.fraction p (algebraMap S P h) = _ * _
      rw [mul_fraction, adams_h, map_mul, map_mul, mul_comm]
    have hm : L.fraction p x ∈ L.Ef J p := by
      have hx' : x ∈ Ideal.span ((J : Set P) ∪ {algebraMap S P h}) := by
        rw [Ideal.span_union, Ideal.span_eq]
        exact hx
      apply fraction_mem_span L p (L.Ef J p) _ hx'
      rintro y (hy | hy)
      · exact (L.fractionGenerator J p y hy 0).property
      · rw [Set.mem_singleton_iff.mp hy, hfrac]
        exact (L.Ef J p).algebraMap_mem _
    induction j with
    | zero => exact hm
    | succ j ih =>
      change ((L.localizationDelta p).delta)^[j + 1] (L.fraction p x) ∈ _
      rw [Function.iterate_succ_apply']
      exact L.delta_mem_Ef J p _ ih
  · apply Algebra.adjoin_mono
    rintro z ⟨x, hx, j, rfl⟩
    exact ⟨x, Ideal.mem_sup_left hx, j, rfl⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Ordinary tensor product of the actual
fractional subalgebras. This uses no global list of equations. -/
@[expose] def Ambient.Bf (L : Ambient P) (J : Ideal P) : CommAlgCat.{u} P :=
  ∐ fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The map from one actual factor to the tensor product. -/
@[expose] def Ambient.includeFraction (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    L.Ef J p →ₐ[P] L.Bf J :=
  (Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P (L.Ef J l)) p).hom

section

private theorem exists_deltaFactorComparison (U : Setup P R) (p : Nat.Primes) :
    ∃ f : U.E p →ₐ[P] U.toAmbient.Ef U.toPresentation.J p,
      DeltaRing.IsDeltaMap p.val f.toRingHom ∧
      ∀ s : U.indices, (f (U.generator p s)).val = U.toAmbient.fraction p (U.x s) := by
  let L := U.toAmbient
  let J := U.toPresentation.J
  let A := L.Ef J p
  let := L.deltaRing p
  let := L.localizationDelta p
  have hx (s : U.indices) : U.x s ∈ J := by
    rw [show J = Ideal.span (Set.range U.x) from U.generates.symm]
    exact Ideal.subset_span ⟨s, rfl⟩
  let u (s : U.indices) : A := L.fractionGenerator J p (U.x s) (hx s) 0
  have hc : DeltaRing.IsDeltaMap p.val (algebraMap P A) :=
    (L.localizationCoeff_isDeltaMap p).codRestrict A.toSubring
      (L.delta_mem_Ef J p) (fun x => A.algebraMap_mem x)
  obtain ⟨f, ⟨hf, hfu⟩, _⟩ := U.existsUnique_deltaLift p A hc u fun s =>
    Subtype.ext (mul_fraction L p (U.x s))
  exact ⟨f, hf, fun s => congrArg Subtype.val (hfu s)⟩

private theorem factorComparison_iterate (U : Setup P R) (p : Nat.Primes)
    (f : U.E p →ₐ[P] U.toAmbient.Ef U.toPresentation.J p)
    (hf : DeltaRing.IsDeltaMap p.val f.toRingHom)
    (hs : ∀ s : U.indices, (f (U.generator p s)).val = U.toAmbient.fraction p (U.x s))
    (s : U.indices) (j : ℕ) :
    (f ((DeltaRing.delta p.val)^[j] (U.generator p s))).val =
      U.toAmbient.fractionIterate p (U.x s) j := by
  let L := U.toAmbient
  let J := U.toPresentation.J
  let := L.localizationDelta p
  let inc := (L.Ef J p).val.toRingHom
  have hinc : DeltaRing.IsDeltaMap p.val inc :=
    DeltaRing.isDeltaMap_subtype_subring (L.Ef J p).toSubring (L.delta_mem_Ef J p)
  have hcomm : Function.Semiconj (inc.comp f.toRingHom) (DeltaRing.delta p.val)
      (DeltaRing.delta p.val) := (hinc.comp hf).map_delta
  exact (hcomm.iterate_right j (U.generator p s)).trans
    (congrArg ((L.localizationDelta p).delta^[j]) (hs s))

private theorem quotient_X_eq_iterate (U : Setup P R) (p : Nat.Primes)
    (s : U.indices) (j : ℕ) :
    Ideal.Quotient.mk (U.deltaRelations p) (MvPolynomial.X (s, j)) =
      (DeltaRing.delta p.val)^[j] (U.generator p s) := by
  let := U.freeDelta p
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact (congrArg (Ideal.Quotient.mk (U.deltaRelations p)) (U.freeDelta_X p s j)).symm.trans
      (DeltaRing.delta_mk_deltaStabilization (p := p.val) (U.relations p)
        (MvPolynomial.X (s, j))).symm

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The generator map from a free factor to
the actual fractions is specified on every operation order. -/
theorem Setup.exists_factorComparison (U : Setup P R) (p : Nat.Primes) :
    ∃! f : U.E p →ₐ[P] U.toAmbient.Ef U.toPresentation.J p,
      ∀ (s : U.indices) (j : ℕ), (f ((DeltaRing.delta p.val)^[j] (U.generator p s))).val =
        U.toAmbient.fractionIterate p (U.x s) j := by
  obtain ⟨f, hf, hs⟩ := exists_deltaFactorComparison U p
  have hspec := factorComparison_iterate U p f hf hs
  refine ⟨f, hspec, ?_⟩
  intro g hg
  let π : MvPolynomial (U.indices × ℕ) P →ₐ[P] U.E p := Ideal.Quotient.mkₐ P _
  have he : g.comp π = f.comp π := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, j⟩
    exact Subtype.ext ((congrArg (fun x => (g x).val) (quotient_X_eq_iterate U p s j)).trans
      ((hg s j).trans ((hspec s j).symm.trans
        (congrArg (fun x => (f x).val) (quotient_X_eq_iterate U p s j)).symm)))
  exact AlgHom.ext fun x => by
    obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := U.deltaRelations p)) x
    exact DFunLike.congr_fun he y

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The canonical map from B to the ordinary
tensor product of the fractional factors. -/
@[expose] def Setup.fractionComparison (U : Setup P R) : U.B →ₐ[P] U.toAmbient.Bf U.toPresentation.J :=
  (Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of P (U.E p)) fun p =>
    CommAlgCat.ofHom ((U.toAmbient.includeFraction U.toPresentation.J p).comp
      (U.exists_factorComparison p).exists.choose)).hom

section

private theorem factorComparison_surjective (U : Setup P R) (p : Nat.Primes) :
    Function.Surjective (U.exists_factorComparison p).exists.choose := by
  let L := U.toAmbient
  let J := U.toPresentation.J
  let A := L.Ef J p
  obtain ⟨f, hf, hs⟩ := exists_deltaFactorComparison U p
  have he : f = (U.exists_factorComparison p).exists.choose :=
    (U.exists_factorComparison p).unique (factorComparison_iterate U p f hf hs)
      (U.exists_factorComparison p).exists.choose_spec
  rw [← he]
  let g := A.val.comp f
  have hle : A ≤ g.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, j, rfl⟩
    have hm : L.fraction p x ∈ g.range := by
      apply fraction_mem_span L p g.range _
        (show x ∈ Ideal.span (Set.range U.x) from U.generates.symm ▸ hx)
      rintro _ ⟨s, rfl⟩
      exact ⟨U.generator p s, hs s⟩
    let := L.localizationDelta p
    have hinc : DeltaRing.IsDeltaMap p.val A.val.toRingHom :=
      DeltaRing.isDeltaMap_subtype_subring A.toSubring (L.delta_mem_Ef J p)
    have hg : DeltaRing.IsDeltaMap p.val g.toRingHom := hinc.comp hf
    induction j with
    | zero => exact hm
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨DeltaRing.delta p.val y, ?_⟩
      exact (hg.map_delta y).trans
        ((congrArg (DeltaRing.delta p.val) hy).trans (Function.iterate_succ_apply' _ _ _).symm)
  intro x
  obtain ⟨y, hy⟩ := hle x.property
  exact ⟨y, Subtype.ext hy⟩

open CategoryTheory in
private theorem fractionComparison_surjective (U : Setup P R) :
    Function.Surjective U.fractionComparison := by
  let Bf := U.toAmbient.Bf U.toPresentation.J
  let F (p : Nat.Primes) := CommAlgCat.of P (U.toAmbient.Ef U.toPresentation.J p)
  let A := U.fractionComparison.range
  have hmem (p : Nat.Primes) (x : F p) : (Sigma.ι F p).hom x ∈ A := by
    obtain ⟨y, hy⟩ := factorComparison_surjective U p x
    let G (p : Nat.Primes) := CommAlgCat.of P (U.E p)
    refine ⟨(Sigma.ι G p).hom y, ?_⟩
    have he := congrArg (fun f : G p ⟶ Bf => f.hom y)
      (Sigma.ι_comp_desc (f := G) (fun p => CommAlgCat.ofHom
        ((U.toAmbient.includeFraction U.toPresentation.J p).comp
          (U.exists_factorComparison p).exists.choose)) p)
    exact he.trans (congrArg (Sigma.ι F p).hom hy)
  let ι (p : Nat.Primes) : F p ⟶ CommAlgCat.of P A :=
    CommAlgCat.ofHom ((Sigma.ι F p).hom.codRestrict A (hmem p))
  let i : CommAlgCat.of P A ⟶ Bf := CommAlgCat.ofHom A.val
  have he : Sigma.desc ι ≫ i = 𝟙 Bf := by
    apply Sigma.hom_ext
    intro p
    rw [← CategoryTheory.Category.assoc, Sigma.ι_comp_desc]
    exact (show ι p ≫ i = Sigma.ι F p from rfl).trans
      (CategoryTheory.Category.comp_id (Sigma.ι F p)).symm
  intro x
  have hx := congrArg (fun f : Bf ⟶ Bf => f.hom x) he
  change ((Sigma.desc ι).hom x).val = x at hx
  obtain ⟨y, hy⟩ := ((Sigma.desc ι).hom x).property
  exact ⟨y, hy.trans hx⟩

end

section

private theorem orbit_qInt_eq_sum (L : Ambient P) (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P Polynomial.X) ^ (p.val ^ j)) ^ i := by
  let q := algebraMap S P Polynomial.X
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val :=
    L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ q = q ^ p.val :=
    (congrFun hφ q).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change φ ((q ^ (p.val ^ j)) ^ i) = (q ^ (p.val ^ (j + 1))) ^ i
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem rational_natCast_isUnit {Q : Type*} [CommRing Q] [Algebra ℚ Q]
    (p : Nat.Primes) : IsUnit (p.val : Q) := by
  have hp : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hp).map (algebraMap ℚ Q)

private theorem denoms_le_comap_units {Q : Type*} [CommRing Q] [Algebra ℚ Q]
    (L : Ambient P) (p : Nat.Primes) (f : P →+* Q)
    (hq : f (algebraMap S P Polynomial.X) = 1) :
    L.denoms p ≤ (IsUnit.submonoid Q).comap f := by
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
    change IsUnit (f (n : P))
    rw [map_intCast]
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hn').map (algebraMap ℚ Q)
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    change IsUnit (f ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))))
    rw [orbit_qInt_eq_sum, map_sum]
    simp only [map_pow, hq, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    exact rational_natCast_isUnit p

open scoped TensorProduct in
private theorem specialFiber_injective (U : Setup P R)
    (f : trunc U.B 1 →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1)
    (hf : ∀ x : P, f (algebraMap P (trunc U.B 1) x) =
      Algebra.TensorProduct.includeRight (algebraMap P (trunc (CommAlgCat.of P P) 1) x)) :
    Function.Injective f := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let B₀ := trunc U.B 1
  let Q := ℚ ⊗[ℤ] P₀
  let : Algebra P₀ Q := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid P₀ (nonZeroDivisors ℤ)
  have : IsLocalization M Q := IsLocalization.tensorRight ℚ (nonZeroDivisors ℤ)
  have hsurj : Function.Surjective (algebraMap P P₀) := Ideal.Quotient.mk_surjective
  obtain ⟨e⟩ := integral_fiber U
  obtain ⟨g, hg, hgc⟩ := integral_fiber_embedding U
  let j : B₀ →+* Q := g.comp e.toRingHom
  have hj : Function.Injective j := hg.comp e.injective
  have hjc (x : P) : j (algebraMap P B₀ x) = algebraMap P₀ Q (algebraMap P P₀ x) :=
    (congrArg g (e.commutes x)).trans (RingHom.congr_fun hgc x)
  have he (x : B₀) : f x = j x := by
    obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj M (j x)
    obtain ⟨a', ha⟩ := hsurj a
    obtain ⟨m', hm'⟩ := hsurj m.val
    have hx : x * algebraMap P B₀ m' = algebraMap P B₀ a' := hj (by
      rw [map_mul, hjc, hjc, ha, hm']
      exact hm)
    have hfc (r : P) : f (algebraMap P B₀ r) = algebraMap P₀ Q (algebraMap P P₀ r) :=
      hf r
    have hfx := congrArg f hx
    rw [map_mul f, hfc, hfc, ha, hm'] at hfx
    exact (IsLocalization.map_units Q m).mul_right_cancel (hfx.trans hm.symm)
  exact fun x y hxy => hj ((he x).symm.trans (hxy.trans (he y)))

end

section

open scoped TensorProduct in
private theorem fractionComparison_target (U : Setup P R) :
    ∃ A : CommAlgCat.{u} P, ∃ g : U.toAmbient.Bf U.toPresentation.J →ₐ[P] A,
      IsRegular (algebraMap P A (algebraMap S P h)) ∧
      ∀ x : U.B, g (U.fractionComparison x) = 0 →
        x ∈ Ideal.span {algebraMap P U.B (algebraMap S P h)} := by
  let L := U.toAmbient
  let Bf := L.Bf U.toPresentation.J
  let P₀ := trunc (CommAlgCat.of P P) 1
  let Q := ℚ ⊗[ℤ] P₀
  let inc : P₀ →+* Q := Algebra.TensorProduct.includeRight.toRingHom
  let c := inc.comp (algebraMap P P₀)
  have hc : c (algebraMap S P h) = 0 := by
    have hz : algebraMap P P₀ (algebraMap S P h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [level, pow_one, Algebra.algebraMap_self_apply]; exact Ideal.subset_span rfl)
    rw [RingHom.comp_apply, hz, map_zero]
  have hq : c (algebraMap S P Polynomial.X) = 1 := by
    have he : c (algebraMap S P Polynomial.X) - 1 = 0 := by
      simpa only [h, map_sub, map_one] using hc
    exact sub_eq_zero.mp he
  let M := (IsUnit.submonoid Q).comap c
  let A := CommAlgCat.of P (Localization M)
  let extend (p : Nat.Primes) : Localization (L.denoms p) →ₐ[P] A :=
    IsLocalization.liftAlgHom (M := L.denoms p) (f := Algebra.ofId P A) fun s =>
      IsLocalization.map_units (Localization M)
        (⟨s.val, denoms_le_comap_units L p c hq s.property⟩ : M)
  let g : Bf →ₐ[P] A := (Sigma.desc (f := fun p => CommAlgCat.of P (L.Ef U.toPresentation.J p))
    fun p => CommAlgCat.ofHom ((extend p).comp (L.Ef U.toPresentation.J p).val)).hom
  let k : A →+* Q := IsLocalization.lift (M := M) (g := c) fun s => s.property
  let gB := k.comp (g.comp U.fractionComparison).toRingHom
  have hgc (r : P) : gB (algebraMap P U.B r) = c r :=
    (congrArg k ((g.comp U.fractionComparison).commutes r)).trans
      (IsLocalization.lift_eq (M := M) (g := c) (fun s => s.property) r)
  have hg0 (x : U.B) (hx : x ∈ level (algebraMap P U.B (algebraMap S P h)) 1) :
      gB x = 0 := by
    rw [level, pow_one, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul gB, hgc, hc, zero_mul]
  let g₀ : trunc U.B 1 →+* Q := Ideal.Quotient.lift _ gB hg0
  have hgi : Function.Injective g₀ := specialFiber_injective U g₀ hgc
  have hr : IsRegular h := IsRegular.of_ne_zero (by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
  let : Module.Flat S P := L.flat
  have hrP : IsRegular (algebraMap S P h) := isLeftRegular_iff_isRegular.mp
    (fun _ _ he => Module.Flat.isSMulRegular_of_isRegular (M := P) hr
      (by simpa only [Algebra.smul_def] using he))
  refine ⟨A, g, isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.map_nonZeroDivisors_le M (Localization M)
      (show _ ∈ (nonZeroDivisors P).map (algebraMap P (Localization M)) from
        ⟨_, hrP.mem_nonZeroDivisors, rfl⟩)), ?_⟩
  intro x hx
  have hz : g₀ (reduction U.B 1 x) = 0 := by
    change k (g (U.fractionComparison x)) = 0
    rw [hx, map_zero]
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp (hgi (hz.trans (map_zero g₀).symm))
  simpa only [level, pow_one] using hm

private theorem kernel_le_level {T A : CommAlgCat.{u} P} (f : T →ₐ[P] A)
    (hreg : IsRegular (algebraMap P A (algebraMap S P h)))
    (hbase : ∀ x, f x = 0 → x ∈ Ideal.span {algebraMap P T (algebraMap S P h)})
    (n : ℕ) (x : T) (hx : f x = 0) :
    x ∈ level (algebraMap P T (algebraMap S P h)) n := by
  let t := algebraMap P T (algebraMap S P h)
  induction n generalizing x with
  | zero => rw [level, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hbase x hx)
    have hy : f y = 0 := hreg.left (by simpa only [← f.commutes, ← map_mul, mul_zero] using hx)
    simpa only [level, pow_succ', Ideal.span_singleton_mul_span_singleton] using
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton t)) (ih y hy)

private theorem truncMap_reduction {T T' : CommAlgCat.{u} P}
    (f : T →ₐ[P] T') (n : ℕ) (x : T) :
    truncMap f n (reduction T n x) = reduction T' n (f x) := rfl

private theorem truncMap_bijective_of_kernel {T T' : CommAlgCat.{u} P}
    (f : T →ₐ[P] T') (hf : Function.Surjective f) (n : ℕ)
    (hk : ∀ x, f x = 0 → x ∈ level (algebraMap P T (algebraMap S P h)) n) :
    Function.Bijective (truncMap f n) := by
  let t := algebraMap P T (algebraMap S P h)
  let t' := algebraMap P T' (algebraMap S P h)
  constructor
  · apply (injective_iff_map_eq_zero (truncMap f n)).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level t n)) z
    have hx : f x ∈ level t' n :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((truncMap_reduction f n x).symm.trans hz)
    rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨w, rfl⟩ := hf y
    have hft : f t = t' := f.commutes _
    have hkill : f (x - t ^ n * w) = 0 := by
      simpa only [map_sub f, map_mul f, map_pow f, hft, sub_eq_zero] using hy
    have hw : t ^ n * w ∈ level t n := by
      rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((sub_add_cancel x (t ^ n * w)) ▸ Ideal.add_mem _ (hk _ hkill) hw)
  · intro z
    obtain ⟨x, rfl⟩ := (Ideal.Quotient.mk_surjective (I := level t' n)) z
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨reduction T n y, truncMap_reduction f n y⟩

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The canonical comparison is an isomorphism
at every positive finite precision. -/
theorem fractional_trunc (U : Setup P R) (a : ℕ) :
    Function.Bijective (truncMap U.fractionComparison (a+1)) := by
  obtain ⟨A, g, hreg, hbase⟩ := fractionComparison_target U
  apply truncMap_bijective_of_kernel _ (fractionComparison_surjective U)
  intro x hx
  exact kernel_le_level (g.comp U.fractionComparison) hreg hbase (a + 1) x
    ((congrArg g hx).trans (map_zero g))

section

private theorem trunc_zero_subsingleton (T : CommAlgCat.{u} P) :
    Subsingleton (trunc T 0) := by
  change Subsingleton (T ⧸ level _ 0)
  rw [level, pow_zero, Ideal.one_eq_top]
  infer_instance

private def truncTransition (T : CommAlgCat.{u} P) {m n : ℕ} (hmn : m ≤ n) :
    trunc T n →ₐ[P] trunc T m :=
  Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn)

private def completionEval (T : CommAlgCat.{u} P) (n : ℕ) :
    completed T →ₐ[P] trunc T n :=
  (AdicCompletion.evalₐ (Ideal.span {algebraMap P T (algebraMap S P h)}) n).restrictScalars P

private theorem completionEval_transition (T : CommAlgCat.{u} P) {m n : ℕ}
    (hmn : m ≤ n) (x : completed T) :
    truncTransition T hmn (completionEval T n x) = completionEval T m x := by
  let I : Ideal T := Ideal.span {algebraMap P T (algebraMap S P h)}
  have hi (k : ℕ) : (I ^ k • ⊤ : Ideal T) ≤ I ^ k := Ideal.mul_le_left
  have he : Ideal.Quotient.factor (Submodule.pow_smul_top_le I T hmn)
      (AdicCompletion.eval I T n x) = AdicCompletion.eval I T m x :=
    AdicCompletion.transitionMap_comp_eval_apply I T hmn x
  have hf (k : ℕ) : AdicCompletion.evalₐ I k x =
      Ideal.Quotient.factor (hi k) (AdicCompletion.eval I T k x) :=
    (AdicCompletion.factor_eval_eq_evalₐ I x (hi k)).symm
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
    (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x
  rw [hf n, hf m, Ideal.Quotient.factor_comp_apply]
  exact (Ideal.Quotient.factor_comp_apply (Submodule.pow_smul_top_le I T hmn)
    (hi m) (AdicCompletion.eval I T n x)).symm.trans
      (congrArg (Ideal.Quotient.factor (hi m)) he)

private theorem exists_completionMap {T T' : CommAlgCat.{u} P}
    (F : ∀ n : ℕ, trunc T n →ₐ[P] trunc T' n)
    (hf : ∀ {m n} (hmn : m ≤ n) (x : trunc T n),
      truncTransition T' hmn (F n x) = F m (truncTransition T hmn x)) :
    ∃ g : completed T →ₐ[P] completed T',
      ∀ n x, completionEval T' n (g x) = F n (completionEval T n x) := by
  let I : Ideal T' := Ideal.span {algebraMap P T' (algebraMap S P h)}
  have hc {m n} (hmn : m ≤ n) :
      (truncTransition T' hmn).comp ((F n).comp (completionEval T n)) =
        (F m).comp (completionEval T m) :=
    AlgHom.ext fun x => (hf hmn _).trans (congrArg (F m) (completionEval_transition T hmn x))
  exact ⟨AdicCompletion.liftAlgHom I (fun n => (F n).comp (completionEval T n)) hc,
    fun n x => AdicCompletion.evalₐ_liftAlgHom I _ hc n x⟩

private theorem completionEval_ext (T : CommAlgCat.{u} P) {x y : completed T}
    (H : ∀ n, completionEval T n x = completionEval T n y) : x = y :=
  AdicCompletion.ext_evalₐ H

private theorem completionEval_of (T : CommAlgCat.{u} P) (n : ℕ) (x : T) :
    completionEval T n (toCompletion T x) = reduction T n x :=
  AdicCompletion.evalₐ_of _ _ _

private theorem truncMap_transition {T T' : CommAlgCat.{u} P} (f : T →ₐ[P] T')
    {m n : ℕ} (hmn : m ≤ n) (x : trunc T n) :
    truncTransition T' hmn (truncMap f n x) = truncMap f m (truncTransition T hmn x) := by
  obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective
    (I := level (algebraMap P T (algebraMap S P h)) n)) x
  rfl

end

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The resulting isomorphism of completions
extends the map sending each free generator to its actual fraction. -/
theorem fractional_completion (U : Setup P R) :
    ∃ e : U.D ≃ₐ[P] completed (U.toAmbient.Bf U.toPresentation.J),
      e.toAlgHom.comp (toCompletion U.B) =
        (toCompletion _).comp U.fractionComparison := by
  let T := U.B
  let T' := U.toAmbient.Bf U.toPresentation.J
  let f := U.fractionComparison
  have hbij : ∀ n, Function.Bijective (truncMap f n)
    | 0 => by
      have := trunc_zero_subsingleton T
      have := trunc_zero_subsingleton T'
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩
    | n + 1 => fractional_trunc U n
  let e (n : ℕ) := AlgEquiv.ofBijective (truncMap f n) (hbij n)
  obtain ⟨g, hg⟩ := exists_completionMap (fun n => (e n).toAlgHom)
    (fun hmn x => truncMap_transition f hmn x)
  obtain ⟨k, hk⟩ := exists_completionMap (fun n => (e n).symm.toAlgHom) (by
    intro m n hmn x
    apply (e m).injective
    exact ((truncMap_transition f hmn ((e n).symm x)).symm.trans
      (congrArg (truncTransition T' hmn) ((e n).apply_symm_apply x))).trans
      ((e m).apply_symm_apply _).symm)
  have hkg (x : completed T) : k (g x) = x := by
    apply completionEval_ext T
    intro n
    rw [hk, hg]
    exact (e n).symm_apply_apply _
  have hgk (x : completed T') : g (k x) = x := by
    apply completionEval_ext T'
    intro n
    rw [hg, hk]
    exact (e n).apply_symm_apply _
  refine ⟨AlgEquiv.ofBijective g ⟨Function.LeftInverse.injective hkg,
    Function.RightInverse.surjective hgk⟩, AlgHom.ext fun x => ?_⟩
  apply completionEval_ext T'
  intro n
  change completionEval T' n (g (toCompletion T x)) =
    completionEval T' n (toCompletion T' (f x))
  rw [hg, completionEval_of, completionEval_of]
  exact truncMap_reduction f n x

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The comparison used to transport maps to D. -/
def Setup.fractionEquiv (U : Setup P R) :
    U.D ≃ₐ[P] completed (U.toAmbient.Bf U.toPresentation.J) :=
  (fractional_completion U).choose

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. On B the comparison sends the symbols to fractions. -/
theorem Setup.fractionEquiv_spec (U : Setup P R) :
    U.fractionEquiv.toAlgHom.comp (toCompletion U.B) =
        (toCompletion _).comp U.fractionComparison :=
  (fractional_completion U).choose_spec

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. For the toric equation T+1 at 2 the
actual fraction varies with T, even after all the specified inversions. -/
theorem minus_fraction_nonconstant (U : Setup (Polynomial S) S)
    (ht : U.lambda.adams 2 Polynomial.X = Polynomial.X ^ 2) :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∀ c : S, U.toAmbient.fraction p (Polynomial.X + 1) ≠
      algebraMap (Polynomial S) (Localization (U.toAmbient.denoms p)) (Polynomial.C c) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let L := U.toAmbient
  let ev : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let f : Polynomial S →+* Polynomial ℚ := Polynomial.mapRingHom ev
  have hq : f (algebraMap S (Polynomial S) Polynomial.X) = 1 := by
    change (Polynomial.C Polynomial.X).map ev = 1
    rw [Polynomial.map_C, show ev Polynomial.X = 1 from Polynomial.eval₂_X _ _, Polynomial.C_1]
  let g : Localization (L.denoms p) →+* Polynomial ℚ :=
    IsLocalization.lift (M := L.denoms p) (g := f) fun s =>
      denoms_le_comap_units L p f hq s.property
  have hg (x : Polynomial S) : g (algebraMap (Polynomial S) (Localization (L.denoms p)) x) = f x :=
    IsLocalization.lift_eq (M := L.denoms p) (g := f) (fun s =>
      denoms_le_comap_units L p f hq s.property) x
  have hφ : L.lambda.adams p.val (Polynomial.X + 1) = Polynomial.X ^ 2 + 1 := by
    change U.lambda.adams 2 (Polynomial.X + 1) = _
    rw [map_add, ht, U.special.adams_apply_one (by decide)]
  change ∀ c : S, L.fraction p (Polynomial.X + 1) ≠
    algebraMap (Polynomial S) (Localization (L.denoms p)) (Polynomial.C c)
  intro c he
  have hm := mul_fraction L p (Polynomial.X + 1)
  rw [he, ← map_mul, hφ] at hm
  have hf := congrArg g hm
  rw [hg, hg] at hf
  change (Polynomial.C (qInt 2) * Polynomial.C c).map ev =
    (Polynomial.X ^ 2 + 1 : Polynomial S).map ev at hf
  have hd := congrArg (fun F : Polynomial ℚ => F.coeff 2) hf
  have hn : (0 : ℚ) = 1 := by
    simpa only [← Polynomial.C_mul, Polynomial.map_C, Polynomial.coeff_C, reduceCtorEq, ite_false,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_one, add_zero] using hd
  exact zero_ne_one hn

/-- Paper: Complete Example I.1.2.4.2, p. 34. At p = 2 the free algebra maps to the localized
δ-ring of the toric presentation. The symbol for T + 1 maps to a nonconstant fraction. -/
theorem toric_free_fraction_witness :
    ∃ U : Setup (Polynomial S) S, U.indices = Set.Iio 1 ∧ U.ε Polynomial.X = -1 ∧
      (∀ n : ℕ, n ≠ 0 → U.lambda.adams n Polynomial.X = Polynomial.X ^ n) ∧
      ∃ s : U.indices, U.x s = Polynomial.X + 1 ∧
        let p : Nat.Primes := ⟨2, Nat.prime_two⟩
        let T := Localization (U.toAmbient.denoms p)
        letI := U.toAmbient.deltaRing p
        letI := U.freeDelta p
        letI := U.toAmbient.localizationDelta p
        DeltaRing.IsDeltaMap p.val (algebraMap (Polynomial S) T) ∧
          ∃ f : MvPolynomial (U.indices × ℕ) (Polynomial S) →ₐ[Polynomial S] T,
            DeltaRing.IsDeltaMap p.val f.toRingHom ∧
            f (MvPolynomial.X (s, 0)) = U.toAmbient.fraction p (U.x s) ∧
            ∀ c : S, f (MvPolynomial.X (s, 0)) ≠
              algebraMap (Polynomial S) T (Polynomial.C c) := by
  obtain ⟨U, hindices, hε, hx, ht⟩ := toric_minus_setup
  have hzero : 0 ∈ U.indices := by rw [hindices]; exact Nat.zero_lt_one
  let s : U.indices := ⟨0, hzero⟩
  refine ⟨U, hindices, hε, ht, s, hx s, ?_⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let L := U.toAmbient
  let T := Localization (L.denoms p)
  let := L.deltaRing p
  let := U.freeDelta p
  let := L.localizationDelta p
  have hc := L.localizationCoeff_isDeltaMap p
  obtain ⟨f, ⟨hf, hfs⟩, _⟩ := U.existsUnique_freeDeltaLift p T hc
    (fun s => L.fraction p (U.x s))
  refine ⟨hc, f, hf, hfs s, ?_⟩
  intro c he
  exact minus_fraction_nonconstant U (ht 2 (by decide)) c
    ((congrArg (L.fraction p) (hx s)).symm.trans ((hfs s).symm.trans he))

end Masullo.ADII
