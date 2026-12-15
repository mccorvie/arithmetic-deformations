module

public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Masullo.PartII.Chapter1.Adams.Fractions_Imports

/-! Complete, Part II, Chapter 1.

ADIV v1, §2.1. Normalized denominators and the actual fraction algebra. -/

public section
noncomputable section
namespace Masullo.ADIV

open TauCeti
open scoped nonZeroDivisors

universe u v w
variable {A : Type u} [CommRing A] {G : GlobalPrism A}

/-- Paper: Complete Definition II.1.3.2.1, p. 143. The boundedness, classical completeness and
orientation conditions (i)–(ii) on the base, independent of any presentation. -/
structure Normalization (G : GlobalPrism A) where
  bounded : G.Bounded
  noetherian : IsNoetherianRing A
  complete : IsAdicComplete G.I A
  principal : G.I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ G.I = Ideal.span {h}
  torsionFree : IsAddTorsionFree (A ⧸ G.I)
  adams_I : ∀ (n : ℕ) (hn : n ≠ 0), G.I.map (G.special.adamsRingHom hn) ≤ G.I
  d : Nat.Primes → A
  generates (p) : Ideal.span {d p} = G.J p
  residue (p) : Ideal.Quotient.mk G.I (d p) = (p.val : A ⧸ G.I)

/-- Paper: Complete Definition II.1.3.2.1, p. 143. On a fixed global prism the orientation
family is the only data in a normalization. -/
theorem Normalization.eq_iff (N N' : Normalization G) : N = N' ↔ N.d = N'.d := by
  constructor
  · exact congrArg Normalization.d
  · cases N
    cases N'
    intro h
    cases h
    rfl

variable (P : Type v) [CommRing P] [Algebra A P]

/-- Paper: Complete Definition II.1.3.2.1, p. 143. Exterior powers on the presenting algebra
extend the given exterior powers on the base, also in the presence of torsion. -/
structure LambdaAlgebra (G : GlobalPrism A) (P : Type v) [CommRing P] [Algebra A P] where
  lambda : PreLambdaStructure P
  special : lambda.IsSpecial
  map_lambda (n : ℕ) (a : A) :
    lambda.lambda n (algebraMap A P a) = algebraMap A P (G.lambda.lambda n a)

/-- Paper: Complete Definition II.1.3.2.1, p. 143. On a fixed A-algebra the exterior powers
determine the full compatible λ-algebra structure. -/
theorem LambdaAlgebra.eq_iff (L L' : LambdaAlgebra G P) : L = L' ↔ L.lambda = L'.lambda := by
  constructor
  · exact congrArg LambdaAlgebra.lambda
  · cases L
    cases L'
    intro h
    cases h
    rfl

/-- Paper: Complete Definition II.1.3.2.1, p. 143. Test the ordered equations in each local
ring at a common zero in the residue-field fibre above V(p,I). -/
@[expose] def FibreRegular (G : GlobalPrism A) (xs : List P) : Prop :=
  ∀ (p : Nat.Primes) (a : PrimeSpectrum A), (p.val : A) ∈ a.asIdeal → G.I ≤ a.asIdeal →
    let fibre := a.asIdeal.Fiber P
    let inc : P →+* fibre := Algebra.TensorProduct.includeRight.toRingHom
    ∀ z : PrimeSpectrum fibre, (∀ x ∈ xs, inc x ∈ z.asIdeal) →
      RingTheory.Sequence.IsRegular (Localization.AtPrime z.asIdeal)
        (xs.map fun x => algebraMap fibre (Localization.AtPrime z.asIdeal) (inc x))

variable {P} (R : Type w) [CommRing R] [Algebra A R]

/-- Paper: Complete Definition II.1.3.2.1, p. 143. Condition (iii) on the ordinary surjection.
The ordered list can be empty. Only P is required to carry exterior powers. -/
structure AdamsPresentation (L : LambdaAlgebra G P) (R : Type w) [CommRing R] [Algebra A R] where
  flat : Module.Flat A P
  finiteType : Algebra.FiniteType A P
  ε : P →ₐ[A] R
  onto : Function.Surjective ε
  equations : List P
  kernel : RingHom.ker ε.toRingHom = G.I.map (algebraMap A P) ⊔ Ideal.span {x | x ∈ equations}
  regular : FibreRegular P G equations

/-- Paper: Complete Definition II.1.3.2.1, p. 143. For a fixed ambient λ-algebra and target,
the ordinary map and the ordered list specify the presentation. -/
theorem AdamsPresentation.eq_iff {L : LambdaAlgebra G P} (U U' : AdamsPresentation L R) :
    U = U' ↔ U.ε = U'.ε ∧ U.equations = U'.equations := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · cases U
    cases U'
    rintro ⟨hε, heq⟩
    cases hε
    cases heq
    rfl

namespace Normalization

variable (N : Normalization G)

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. The jth Frobenius iterate of the oriented generator. -/
@[expose] def denom (p : Nat.Primes) (j : ℕ) : A := (G.phi p)^[j] (N.d p)

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Sum of the extended Adams images at prime divisors of n. -/
@[expose] def orderIdeal (G : GlobalPrism A) (n : ℕ) (hn : 1 < n) : Ideal A :=
  ⨆ (p : Nat.Primes) (hp : p.val ∣ n), (G.J p).map (G.special.adamsRingHom
    (Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hp) p.property.pos).ne')

section

private theorem iterate_phi_eq_adams (p : Nat.Primes) (j : ℕ) (x : A) :
    (G.phi p)^[j] x = G.lambda.adams (p.val ^ j) x := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, PreLambdaStructure.adams_one,
      AddMonoidHom.id_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, GlobalPrism.phi, G.special.coe_adamsRingHom,
      G.special.adams_adams, pow_succ']

end

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. At order p^(j+1) the denominator ideal is
principal with its specified generator. -/
theorem orderIdeal_primePower (p : Nat.Primes) (j : ℕ) :
    orderIdeal G (p.val ^ (j+1)) (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero j)) =
      Ideal.span {N.denom p j} := by
  have hp : p.val ∣ p.val ^ (j + 1) := dvd_pow_self _ (Nat.succ_ne_zero j)
  have hdiv : p.val ^ (j + 1) / p.val = p.val ^ j := by
    rw [pow_succ, Nat.mul_div_cancel _ p.property.pos]
  have hterm (h : p.val ∣ p.val ^ (j + 1)) :
      (G.J p).map (G.special.adamsRingHom
        (Nat.div_pos (Nat.le_of_dvd (pow_pos p.property.pos _) h) p.property.pos).ne') =
        Ideal.span {N.denom p j} := by
    simp only [← N.generates p, Ideal.map_span, Set.image_singleton,
      G.special.coe_adamsRingHom, hdiv, denom, iterate_phi_eq_adams]
  rw [orderIdeal]
  refine le_antisymm (iSup₂_le fun q hq => ?_) ?_
  · have hqp : q = p := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp (q.property.dvd_of_dvd_pow hq))
    subst q
    exact (hterm hq).le
  · rw [← hterm hp]
    exact le_iSup₂ (f := fun q h => (G.J q).map (G.special.adamsRingHom
      (Nat.div_pos (Nat.le_of_dvd (pow_pos p.property.pos _) h) q.property.pos).ne')) p hp

section

private theorem adams_residue (N : Normalization G) {n m : ℕ} (hn : n ≠ 0) {x : A}
    (hx : Ideal.Quotient.mk G.I x = (m : A ⧸ G.I)) :
    Ideal.Quotient.mk G.I (G.special.adamsRingHom hn x) = (m : A ⧸ G.I) := by
  let f := G.special.adamsRingHom hn
  have hx' : x - (m : A) ∈ G.I :=
    Ideal.Quotient.eq.mp (hx.trans (map_natCast (Ideal.Quotient.mk G.I) m).symm)
  have hf := Ideal.map_le_iff_le_comap.mp (N.adams_I n hn) hx'
  rw [← map_natCast (Ideal.Quotient.mk G.I) m, ← map_natCast f m, Ideal.Quotient.eq,
    ← map_sub]
  exact hf

private theorem denom_residue (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A ⧸ G.I) := by
  rw [denom, iterate_phi_eq_adams, ← G.special.coe_adamsRingHom
    (pow_ne_zero j p.property.ne_zero)]
  exact adams_residue N _ (N.residue p)

end

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Each prime-power generator is a nonzerodivisor,
so the corresponding principal ideal is Cartier. -/
theorem denom_regular (p : Nat.Primes) (j : ℕ) : IsLeftRegular (N.denom p j) := by
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have hdetect (x : A) (hx : N.denom p j * x = 0) : x ∈ G.I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hn : p.val • Ideal.Quotient.mk G.I x = 0 := by
      rw [nsmul_eq_mul, ← denom_residue N p j, ← map_mul, hx, map_zero]
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp hn
  refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx => ?_
  rcases N.principal with hI | ⟨h, hh, hI⟩
  · exact Ideal.mem_bot.mp (hI ▸ hdetect x hx)
  apply N.complete.toIsHausdorff.haus x
  have hs (n : ℕ) : x ∈ G.I ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ih ⊢
      rcases ih with ⟨y, rfl⟩
      have hy : N.denom p j * y = 0 := by
        apply (hh.pow n).mul_left_eq_zero_iff.mp
        rwa [← mul_assoc, mul_comm (h ^ n), mul_assoc]
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hI ▸ hdetect y hy)
      exact ⟨z, by rw [pow_succ, mul_assoc]⟩
  intro n
  simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hs n

section

private theorem prime_cast_isCoprime (B : Type*) [CommRing B] (p ℓ : Nat.Primes) (hne : p ≠ ℓ) :
    IsCoprime (p.val : B) (ℓ.val : B) := by
  have hc := (Nat.coprime_primes p.property ℓ.property).mpr (fun h => hne (Subtype.ext h))
  simpa only [map_natCast] using hc.isCoprime.map (Int.castRingHom B)

end

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Two distinct prime divisors give the unit ideal. -/
theorem orderIdeal_mixed (_N : Normalization G) (n : ℕ+) (p ℓ : Nat.Primes)
    (hne : p ≠ ℓ) (hp : p.val ∣ n.val) (hℓ : ℓ.val ∣ n.val) :
    orderIdeal G n.val (p.property.one_lt.trans_le (Nat.le_of_dvd n.property hp)) = ⊤ := by
  let C := orderIdeal G n.val (p.property.one_lt.trans_le (Nat.le_of_dvd n.property hp))
  let f (q : Nat.Primes) (hq : q.val ∣ n.val) :=
    G.special.adamsRingHom (Nat.div_pos (Nat.le_of_dvd n.property hq) q.property.pos).ne'
  have hmem (q : Nat.Primes) (hq : q.val ∣ n.val) : f q hq (_N.d q) ∈ C := by
    have hle : (G.J q).map (f q hq) ≤ C :=
      le_iSup₂ (f := fun q hq => (G.J q).map (f q hq)) q hq
    apply hle (Ideal.mem_map_of_mem _ ?_)
    rw [← _N.generates q]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hres (q : Nat.Primes) (hq : q.val ∣ n.val) :
      Ideal.Quotient.mk G.I (f q hq (_N.d q)) = (q.val : A ⧸ G.I) :=
    adams_residue _N _ (_N.residue q)
  obtain ⟨a, b, hab⟩ := prime_cast_isCoprime (A ⧸ G.I) p ℓ hne
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  let c := a * f p hp (_N.d p) + b * f ℓ hℓ (_N.d ℓ)
  have hc : c ∈ C := C.add_mem (C.mul_mem_left a (hmem p hp)) (C.mul_mem_left b (hmem ℓ hℓ))
  have hq : Ideal.Quotient.mk G.I c = Ideal.Quotient.mk G.I 1 := by
    simpa only [c, map_add, map_mul, map_one, hres] using hab
  have : IsAdicComplete G.I A := _N.complete
  exact Ideal.eq_top_of_isUnit_mem C hc
    (Ideal.isUnit_of_sub_one_mem_jacobson c
      (IsAdicComplete.le_jacobson G.I (Ideal.Quotient.eq.mp hq)))

section

private theorem prime_unit_residue (p ℓ : Nat.Primes) (hne : p ≠ ℓ) :
    IsUnit (ℓ.val : A ⧸ (Ideal.span {(p.val : A)} ⊔ G.I)) := by
  let H : Ideal A := Ideal.span {(p.val : A)} ⊔ G.I
  have hp : (p.val : A ⧸ H) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk H), Ideal.Quotient.eq_zero_iff_mem]
    exact (le_sup_left : Ideal.span {(p.val : A)} ≤ H)
      (Ideal.subset_span (Set.mem_singleton _))
  have hc := prime_cast_isCoprime (A ⧸ H) p ℓ hne
  rw [hp] at hc
  obtain ⟨a, c, hc⟩ := hc
  exact IsUnit.of_mul_eq_one c (by simpa only [mul_zero, zero_add, mul_comm c] using hc)

end

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Another rational prime is a unit at each positive precision. -/
theorem prime_unit_mod (_N : Normalization G) (p ℓ : Nat.Primes) (hne : p ≠ ℓ) (b : ℕ+) :
    IsUnit (ℓ.val : A ⧸ (Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val) := by
  let H : Ideal A := Ideal.span {(p.val : A)} ⊔ G.I
  rw [← map_natCast (Ideal.Quotient.mk (H ^ b.val))]
  apply (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk H b.property.ne').mpr
  rw [map_natCast]
  exact prime_unit_residue (G := G) p ℓ hne

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. The iterated denominator at another prime is
also a unit at each positive precision. -/
theorem denom_unit_mod (p ℓ : Nat.Primes) (hne : p ≠ ℓ) (j : ℕ) (b : ℕ+) :
    IsUnit (Ideal.Quotient.mk ((Ideal.span {(p.val : A)} ⊔ G.I) ^ b.val) (N.denom ℓ j)) := by
  let H : Ideal A := Ideal.span {(p.val : A)} ⊔ G.I
  apply (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk H b.property.ne').mpr
  have he : Ideal.Quotient.mk H (N.denom ℓ j) = (ℓ.val : A ⧸ H) := by
    rw [← map_natCast (Ideal.Quotient.mk H), Ideal.Quotient.eq]
    exact (le_sup_right : G.I ≤ H) (Ideal.Quotient.eq.mp
      ((denom_residue N ℓ j).trans (map_natCast (Ideal.Quotient.mk G.I) ℓ.val).symm))
  rw [he]
  exact prime_unit_residue (G := G) p ℓ hne

/-- Paper: ADIV Definition 2.1.3, p. 8. At p invert p and all the p-denominators. -/
@[expose] def primeDenoms (P : Type v) [CommRing P] [Algebra A P] (p : Nat.Primes) : Submonoid P :=
  Submonoid.powers (p.val : P) ⊔
    Submonoid.closure (Set.range fun j => algebraMap A P (N.denom p j))

/-- Paper: ADIV Definition 2.1.3, p. 8. The simultaneous multiplicative set in A. -/
@[expose] def denoms : Submonoid A :=
  (nonZeroDivisors ℤ).map (Int.castRingHom A).toMonoidHom ⊔
    Submonoid.closure (Set.range fun i : Nat.Primes × ℕ => N.denom i.1 i.2)

/-- Paper: ADIV Definition 2.1.3, p. 8. The common ambient localization uses the
image of S in the presenting algebra. -/
@[expose] def allDenoms (P : Type v) [CommRing P] [Algebra A P] : Submonoid P :=
  N.denoms.map (algebraMap A P).toMonoidHom

section

private theorem denom_mem_primeDenoms (p : Nat.Primes) (j : ℕ) :
    algebraMap A P (N.denom p j) ∈ N.primeDenoms P p :=
  (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P p)
    (Submonoid.subset_closure ⟨j, rfl⟩)

private theorem denom_mem_allDenoms (p : Nat.Primes) (j : ℕ) :
    algebraMap A P (N.denom p j) ∈ N.allDenoms P :=
  ⟨N.denom p j, (le_sup_right : Submonoid.closure _ ≤ N.denoms)
    (Submonoid.subset_closure ⟨(p, j), rfl⟩), rfl⟩

end

/-- Paper: ADIV Definition 2.1.3, p. 8. All primewise denominators belong to S. -/
theorem primeDenoms_le (p : Nat.Primes) : N.primeDenoms P p ≤ N.allDenoms P := by
  rw [primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · refine ⟨(p.val : A), ?_, map_natCast (algebraMap A P) p.val⟩
    refine (le_sup_left : _ ≤ N.denoms) ⟨(p.val : ℤ), ?_, Int.cast_natCast _⟩
    exact mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero)
  · rintro _ ⟨j, rfl⟩
    exact denom_mem_allDenoms N p j

/-- Paper: ADIV Definition 2.1.3, p. 8. The canonical map between the two localizations. -/
@[expose] def includeLocalization (p : Nat.Primes) :
    Localization (N.primeDenoms P p) →+* Localization (N.allDenoms P) :=
  IsLocalization.map (M := N.primeDenoms P p) (T := N.allDenoms P) _
    (RingHom.id P) (N.primeDenoms_le p)

variable (L : LambdaAlgebra G P)
local instance instFactPrimeSec2a (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section

private theorem adams_algebraMap (n : ℕ) (a : A) :
    L.lambda.adams n (algebraMap A P a) = algebraMap A P (G.lambda.adams n a) := by
  simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly]
  rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
  simp only [RingHom.toIntAlgHom_coe, L.map_lambda]

private theorem adams_preserves_primeDenoms (p : Nat.Primes) :
    N.primeDenoms P p ≤ (N.primeDenoms P p).comap (L.special.adamsRingHom p.property.ne_zero) := by
  conv_lhs => rw [primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.mem_comap, map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    have hstep : G.special.adamsRingHom p.property.ne_zero (N.denom p j) =
        N.denom p (j + 1) := by
      simp only [denom, Function.iterate_succ_apply', GlobalPrism.phi]
    simp only [SetLike.mem_coe, Submonoid.mem_comap, L.special.coe_adamsRingHom, adams_algebraMap,
      ← G.special.coe_adamsRingHom p.property.ne_zero, hstep]
    exact denom_mem_primeDenoms N p (j + 1)

private theorem prime_local_cast_isUnit (p : Nat.Primes) :
    IsUnit (p.val : Localization (N.primeDenoms P p)) := by
  rw [← map_natCast (algebraMap P (Localization (N.primeDenoms P p)))]
  exact IsLocalization.map_units (M := N.primeDenoms P p) _
    ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p) (Submonoid.mem_powers _)⟩

end

/-- Paper: ADIV Definition 2.1.3, p. 8. On the localization the p-derivation is
uniquely specified by the coefficient Adams map and invertibility of p. -/
theorem existsUnique_localizedDelta (p : Nat.Primes) :
    ∃! δ : DeltaRing p.val (Localization (N.primeDenoms P p)), ∀ x : P,
      let inc := algebraMap P (Localization (N.primeDenoms P p))
      inc (L.lambda.adams p.val x) = inc x ^ p.val + p.val * δ.delta (inc x) := by
  let M := N.primeDenoms P p
  let S := Localization M
  let f := L.special.adamsRingHom p.property.ne_zero
  let φ : S →+* S := IsLocalization.map S f (adams_preserves_primeDenoms N L p)
  have hp := prime_local_cast_isUnit (P := P) N p
  have hφ : DeltaRing.IsFrobeniusLift p.val φ :=
    ⟨fun z => isUnit_iff_dvd_one.mp hp |>.trans (one_dvd _)⟩
  let D := DeltaRing.ofFrobeniusLift hp.isRegular φ hφ
  have hD : ∀ x : P, (algebraMap P S) (L.lambda.adams p.val x) =
      (algebraMap P S) x ^ p.val + p.val * D.delta ((algebraMap P S) x) := by
    intro x
    rw [← L.special.coe_adamsRingHom p.property.ne_zero]
    calc
      _ = φ ((algebraMap P S) x) :=
        (IsLocalization.map_eq (adams_preserves_primeDenoms N L p) x).symm
      _ = _ := by
        rw [← DeltaRing.frobenius_ofFrobeniusLift hp.isRegular φ hφ, DeltaRing.frobenius_apply]
  refine ⟨D, hD, fun D' hD' => ?_⟩
  apply DeltaRing.ext_of_frobenius hp.isRegular
  have hF : @DeltaRing.frobenius p.val S _ _ D' = @DeltaRing.frobenius p.val S _ _ D := by
    apply IsLocalization.ringHom_ext M
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, DeltaRing.frobenius_apply]
    exact (hD' x).symm.trans (hD x)
  exact RingHom.congr_fun hF

/-- Paper: ADIV Definition 2.1.3, p. 8. The induced p-derivation on the prime localization. -/
@[expose, instance_reducible] def localizedDelta (p : Nat.Primes) : DeltaRing p.val (Localization (N.primeDenoms P p)) :=
  (N.existsUnique_localizedDelta L p).exists.choose

/-- Paper: ADIV Definition 2.1.3, p. 8. The actual fraction φₚ(x)/dₚ. -/
@[expose] def fraction (p : Nat.Primes) (x : P) : Localization (N.primeDenoms P p) :=
  Localization.mk (L.lambda.adams p.val x)
    ⟨algebraMap A P (N.d p), (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩

/-- Paper: ADIV Definition 2.1.3, p. 8. The smallest δₚ-stable P-subalgebra
containing the actual fractions for all equations in K. -/
@[expose] def primeFractions (K : Ideal P) (p : Nat.Primes) :
    Subalgebra P (Localization (N.primeDenoms P p)) :=
  sInf {B | (∀ x ∈ K, N.fraction L p x ∈ B) ∧
    ∀ z ∈ B, (N.localizedDelta L p).delta z ∈ B}

/-- Paper: ADIV Definition 2.1.3, p. 8. Generate F inside the common localization
from the images of all of the primewise algebras. -/
@[expose] def fractions (K : Ideal P) : Subalgebra P (Localization (N.allDenoms P)) :=
  Algebra.adjoin P (⋃ p : Nat.Primes, N.includeLocalization p '' (N.primeFractions L K p : Set _))

section

private theorem denom_dvd (N' : Normalization G) (p : Nat.Primes) (j : ℕ) :
    N.denom p j ∣ N'.denom p j := by
  induction j with
  | zero =>
    simp only [denom, Function.iterate_zero_apply]
    apply Ideal.mem_span_singleton.mp
    rw [N.generates p, ← N'.generates p]
    exact Ideal.subset_span (Set.mem_singleton _)
  | succ j ih =>
    simp only [denom, Function.iterate_succ_apply'] at ih ⊢
    exact map_dvd (G.phi p) ih

private theorem primeDenoms_units (N' : Normalization G) (p : Nat.Primes) :
    N.primeDenoms P p ≤ (IsUnit.submonoid (Localization (N'.primeDenoms P p))).comap
      (algebraMap P (Localization (N'.primeDenoms P p))) := by
  conv_lhs => rw [primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · simpa only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, map_natCast] using
      prime_local_cast_isUnit (P := P) N' p
  · rintro _ ⟨j, rfl⟩
    exact isUnit_of_dvd_unit (map_dvd _ (map_dvd (algebraMap A P) (denom_dvd N N' p j)))
      (IsLocalization.map_units (M := N'.primeDenoms P p) _
        ⟨_, denom_mem_primeDenoms N' p j⟩)

private theorem allDenoms_units (N' : Normalization G) :
    N.allDenoms P ≤ (IsUnit.submonoid (Localization (N'.allDenoms P))).comap
      (algebraMap P (Localization (N'.allDenoms P))) := by
  rw [allDenoms, Submonoid.map_le_iff_le_comap]
  conv_lhs => rw [denoms]
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · intro a ha
    exact IsLocalization.map_units (M := N'.allDenoms P) _
      ⟨algebraMap A P a, a, (le_sup_left : _ ≤ N'.denoms) ha, rfl⟩
  · rintro _ ⟨⟨p, j⟩, rfl⟩
    exact isUnit_of_dvd_unit (map_dvd _ (map_dvd (algebraMap A P) (denom_dvd N N' p j)))
      (IsLocalization.map_units (M := N'.allDenoms P) _ ⟨_, denom_mem_allDenoms N' p j⟩)

private def localizationEquivOfUnits (M M' : Submonoid P)
    (h : M ≤ (IsUnit.submonoid (Localization M')).comap (algebraMap P (Localization M')))
    (h' : M' ≤ (IsUnit.submonoid (Localization M)).comap (algebraMap P (Localization M))) :
    Localization M ≃ₐ[P] Localization M' := by
  have self (U : Submonoid P) :
      U ≤ (IsUnit.submonoid (Localization U)).comap (algebraMap P (Localization U)) :=
    fun x hx => IsLocalization.map_units (M := U) _ ⟨x, hx⟩
  have : IsLocalization (M ⊔ M') (Localization M) :=
    IsLocalization.of_le M _ le_sup_left (fun _ hx => sup_le (self M) h' hx)
  have : IsLocalization (M ⊔ M') (Localization M') :=
    IsLocalization.of_le M' _ le_sup_right (fun _ hx => sup_le h (self M') hx)
  exact IsLocalization.algEquiv (M ⊔ M') _ _

private theorem localizedDelta_map (N' : Normalization G) (p : Nat.Primes)
    (f : Localization (N.primeDenoms P p) →ₐ[P] Localization (N'.primeDenoms P p)) (z) :
    f ((N.localizedDelta L p).delta z) = (N'.localizedDelta L p).delta (f z) := by
  let δ := N.localizedDelta L p
  let δ' := N'.localizedDelta L p
  have hcoeff (U : Normalization G) (x : P) :
      @DeltaRing.frobenius p.val (Localization (U.primeDenoms P p)) _ _
          (U.localizedDelta L p) (algebraMap P _ x) =
        algebraMap P _ (L.lambda.adams p.val x) := by
    simp only [DeltaRing.frobenius_apply]
    exact ((U.existsUnique_localizedDelta L p).exists.choose_spec x).symm
  have hf := (DeltaRing.isDeltaMap_iff_comp_frobenius
    (prime_local_cast_isUnit (P := P) N' p).isRegular f.toRingHom).mpr (by
      apply IsLocalization.ringHom_ext (N.primeDenoms P p)
      refine RingHom.ext fun x => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hcoeff, AlgHom.commutes])
  exact hf.map_delta z

private theorem fraction_mul_denom (p : Nat.Primes) (x : P) :
    N.fraction L p x * algebraMap P _ (algebraMap A P (N.d p)) =
      (algebraMap P (Localization (N.primeDenoms P p))) (L.lambda.adams p.val x) := by
  rw [fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

private theorem fraction_map (N' : Normalization G) (p : Nat.Primes)
    (f : Localization (N.primeDenoms P p) →ₐ[P] Localization (N'.primeDenoms P p))
    (x : P) : ∃ a : A, f (N.fraction L p x) =
      N'.fraction L p x * algebraMap P _ (algebraMap A P a) := by
  obtain ⟨a, ha⟩ : N.d p ∣ N'.d p := denom_dvd N N' p 0
  refine ⟨a, ?_⟩
  have hu : IsUnit (algebraMap P (Localization (N'.primeDenoms P p)) (algebraMap A P (N.d p))) :=
    primeDenoms_units N N' p (denom_mem_primeDenoms N p 0)
  apply hu.isRegular.right
  dsimp only
  have h := congrArg f (fraction_mul_denom N L p x)
  simp only [map_mul, AlgHom.commutes] at h
  rw [h, mul_assoc, mul_comm (algebraMap P _ (algebraMap A P a)),
    ← map_mul, ← map_mul, ← ha, fraction_mul_denom]

private theorem primeFractions_map_le (N' : Normalization G) (K : Ideal P) (p : Nat.Primes)
    (f : Localization (N.primeDenoms P p) →ₐ[P] Localization (N'.primeDenoms P p)) :
    (N.primeFractions L K p).map f ≤ N'.primeFractions L K p := by
  conv_rhs => rw [primeFractions]
  refine le_sInf ?_
  rintro B ⟨hfrac, hdelta⟩
  rw [Subalgebra.map_le, primeFractions]
  refine sInf_le ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := fraction_map N L N' p f x
    rw [Subalgebra.mem_comap, ha]
    exact B.mul_mem (hfrac x hx) (B.algebraMap_mem (algebraMap A P a))
  · intro y hy
    rw [Subalgebra.mem_comap, localizedDelta_map N L N' p f]
    exact hdelta (f y) hy

private theorem includeLocalization_algebraMap (p : Nat.Primes) (x : P) :
    N.includeLocalization p (algebraMap P (Localization (N.primeDenoms P p)) x) =
      algebraMap P (Localization (N.allDenoms P)) x := by
  exact IsLocalization.map_eq (g := RingHom.id P) (N.primeDenoms_le p) x

private theorem fractions_map_le (N' : Normalization G) (K : Ideal P)
    (e : Localization (N.allDenoms P) →ₐ[P] Localization (N'.allDenoms P)) :
    (N.fractions L K).map e ≤ N'.fractions L K := by
  rw [fractions, fractions, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
  let f := (localizationEquivOfUnits (N.primeDenoms P p) (N'.primeDenoms P p)
    (primeDenoms_units N N' p) (primeDenoms_units N' N p)).toAlgHom
  have hcomm : e.toRingHom.comp (N.includeLocalization p) =
      (N'.includeLocalization p).comp f.toRingHom := by
    apply IsLocalization.ringHom_ext (N.primeDenoms P p)
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, includeLocalization_algebraMap,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  have hfz := primeFractions_map_le N L N' K p f (Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩)
  have he : e (N.includeLocalization p z) = N'.includeLocalization p (f z) :=
    RingHom.congr_fun hcomm z
  rw [he]
  exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, f z, hfz, rfl⟩)

end

/-- Paper: ADIV Definition 2.1.3, p. 8. Changing normalized generators preserves
the actual fraction algebra under the canonical P-algebra identification
of its ambient localizations. -/
theorem fractions_changeOrientation (N' : Normalization G) (K : Ideal P) :
    ∃ e : Localization (N.allDenoms P) ≃ₐ[P] Localization (N'.allDenoms P),
      (N.fractions L K).map e.toAlgHom = N'.fractions L K := by
  let e := localizationEquivOfUnits (N.allDenoms P) (N'.allDenoms P)
    (allDenoms_units N N') (allDenoms_units N' N)
  refine ⟨e, le_antisymm (fractions_map_le N L N' K e.toAlgHom) ?_⟩
  intro z hz
  have hz' := fractions_map_le N' L N K e.symm.toAlgHom
    (Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩)
  exact Subalgebra.mem_map.mpr ⟨e.symm z, hz', e.apply_symm_apply z⟩

/-- Paper: ADIV Definition 2.1.3, p. 8. The extended ideal IF in the actual fraction algebra. -/
@[expose] def fractionIdeal (K : Ideal P) : Ideal (N.fractions L K) :=
  (G.I.map (algebraMap A P)).map (algebraMap P (N.fractions L K))

/-- Paper: ADIV Definition 2.1.3, p. 8. The I-adic completion of F, bundled with
the canonical map from P. Its construction also applies to locally regular ideals. -/
@[expose] def envelope (K : Ideal P) : CommAlgCat.{v} P :=
  CommAlgCat.of P (AdicCompletion (N.fractionIdeal L K) (N.fractions L K))

/-- Paper: ADIV Definition 2.1.3, p. 8. The map sending a fraction to its compatible
family of residues in the Adams envelope. -/
@[expose] def toEnvelope (K : Ideal P) : N.fractions L K →ₐ[P] N.envelope L K :=
  IsScalarTower.toAlgHom P (N.fractions L K) (AdicCompletion (N.fractionIdeal L K) (N.fractions L K))

end Normalization
end Masullo.ADIV
