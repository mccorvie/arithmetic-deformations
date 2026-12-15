module

public import Masullo.PartI.Chapter3.HodgeTate.AdamsEnlargements

/-!
ADII v1, Theorem 10.5.1, p. 37, lines 2951–2962.
Complete, Theorem I.3.1.3.1, p. 76, lines 5663–5672.

To control the image of the primewise tensor product in a rational subring
it suffices to test the Frobenius orbits of the original fractions. This
direction uses the actual δ-generated algebras of §2. The converse inclusion
of prime-power fractions is `ToricPresentation.adams_frac_mem_range`.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open TauCeti CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "Q[" r "]" => Localization (commonDenominators r)

section Orbit

private theorem delta_iterates {A B : Type} [CommRing A] [CommRing B]
    (p : ℕ) [Fact p.Prime] [DeltaRing p A] (f : A →+* B) (E : Subring B)
    (hdiv : ∀ z, (p : B) * z ∈ E → z ∈ E) (x : A)
    (horbit : ∀ i : ℕ, f ((DeltaRing.frobenius p A)^[i] x) ∈ E) (n : ℕ) :
    f ((DeltaRing.delta p)^[n] x) ∈ E := by
  let F := DeltaRing.frobenius p A
  have he (z : A) (i : ℕ) :
      F^[i+1] z = (F^[i] z)^p + p * F^[i] (DeltaRing.delta p z) := by
    induction i with
    | zero => exact DeltaRing.frobenius_apply z
    | succ i ih =>
      rw [Function.iterate_succ_apply' F (i+1)]
      conv_lhs => rw [ih, map_add, map_pow, map_mul, map_natCast]
      rw [Function.iterate_succ_apply' F i z, Function.iterate_succ_apply' F i]
  suffices ∀ i : ℕ, f (F^[i] ((DeltaRing.delta p)^[n] x)) ∈ E from this 0
  induction n with
  | zero => exact horbit
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    apply hdiv
    have h := ih (i+1)
    rw [he, map_add, map_mul, map_natCast, map_pow] at h
    have hd := E.sub_mem h (E.pow_mem (ih i) p)
    rwa [add_sub_cancel_left] at hd

private theorem orbit_qInt {P : Type} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      algebraMap S P (cycl (p.val ^ (j + 1))) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ p.val :=
    (congrFun hφ _).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ, cycl, Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum]
  simp only [map_pow]
  induction j with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem orbit_mk {P : Type} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) [Fact p.val.Prime] (x : P) (j : ℕ) :
    letI := L.localizationDelta p
    (DeltaRing.frobenius p.val (Localization (L.denoms p)))^[j] (L.fraction p x) =
      Localization.mk ((L.lambda.adams p.val)^[j+1] x)
        ⟨(L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)),
          (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
            (Submonoid.subset_closure ⟨j, rfl⟩)⟩ := by
  let := L.deltaRing p
  let := L.localizationDelta p
  have hf (a : P) : DeltaRing.frobenius p.val P a = L.lambda.adams p.val a :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) a).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    refine (L.frobenius_localizationDelta_mk p _ _).trans ?_
    congr 1
    · exact (hf _).trans (Function.iterate_succ_apply' _ _ _).symm
    · exact Subtype.ext ((hf _).trans (Function.iterate_succ_apply' _ _ _).symm)

end Orbit

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

private theorem factor_orbit (p : Nat.Primes) [Fact p.val.Prime] (x : P[r]) (j : ℕ) :
    letI := U.toAmbient.localizationDelta p
    U.factorToCommon p ((DeltaRing.frobenius p.val _)^[j] (U.toAmbient.fraction p x)) =
      frac (U.toAmbient.lambda.adams (p.val ^ (j+1)) x)
        (Nat.one_lt_pow (Nat.succ_ne_zero j) p.property.one_lt) := by
  let := U.toAmbient.localizationDelta p
  let L := U.toAmbient
  have hn : (L.lambda.adams p.val)^[j+1] x = L.lambda.adams (p.val ^ (j+1)) x := by
    induction j with
    | zero => rw [zero_add, pow_one, Function.iterate_one]
    | succ j ih => rw [Function.iterate_succ_apply', ih, L.special.adams_adams, ← pow_succ']
  have hmk (a : P[r]) (s : L.denoms p) :
      U.factorToCommon p (Localization.mk a s) =
        Localization.mk a ⟨s, U.denoms_le_common p s.property⟩ := by
    rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply]
    exact IsLocalization.map_mk' (M := L.denoms p) (T := commonDenominators r)
      («S» := Localization (L.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
      (fun {_} hx => U.denoms_le_common p hx) a s
  erw [orbit_mk, hmk, frac]
  exact congrArg₂ Localization.mk hn (Subtype.ext (orbit_qInt L p j))

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76. At order `p^(j+1)`
the selected fraction already belongs to the single prime factor at `p`. -/
theorem primePower_factor (p : Nat.Primes) (j : ℕ) (x : P[r]) (hx : x ∈ U.J) :
    ∃ y : U.toAmbient.Ef U.J p, U.toCommon (U.toAmbient.includeFraction U.J p y) =
      frac (U.toAmbient.lambda.adams (p.val ^ (j+1)) x)
        (Nat.one_lt_pow (Nat.succ_ne_zero j) p.property.one_lt) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let L := U.toAmbient
  let := L.localizationDelta p
  have h (i : ℕ) : (DeltaRing.frobenius p.val (Localization (L.denoms p)))^[i]
      (L.fraction p x) ∈ L.Ef U.J p := by
    induction i with
    | zero => exact Algebra.subset_adjoin ⟨x, hx, 0, rfl⟩
    | succ i hi =>
      rw [Function.iterate_succ_apply', DeltaRing.frobenius_apply]
      exact add_mem (pow_mem hi _) (mul_mem (natCast_mem _ _) (L.delta_mem_Ef U.J p _ hi))
  refine ⟨⟨_, h j⟩, ?_⟩
  rw [U.toCommon_includeFraction]
  exact factor_orbit U p x j

private theorem factor_mem (E : Subring Q[r])
    (hP : ∀ x : P[r], algebraMap P[r] Q[r] x ∈ E)
    (hdiv : ∀ (p : Nat.Primes) z, (p.val : Q[r]) * z ∈ E → z ∈ E)
    (hψ : ∀ (x : P[r]), x ∈ U.J → ∀ j, ∀ hj : IsPrimePow j,
      frac (U.toAmbient.lambda.adams j x) hj.one_lt ∈ E)
    (p : Nat.Primes) (x : U.toAmbient.Ef U.J p) :
    U.factorToCommon p x ∈ E := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := U.toAmbient.localizationDelta p
  let f := U.factorToCommon p
  refine Algebra.adjoin_induction (p := fun z _ => f z ∈ E) ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨y, hy, j, rfl⟩
    refine delta_iterates p.val f E (hdiv p) _ ?_ j
    intro k
    rw [show f = U.factorToCommon p from rfl, factor_orbit]
    exact hψ y hy _ (p.property.isPrimePow.pow (Nat.succ_ne_zero k))
  · intro a
    have he : f (algebraMap P[r] _ a) = algebraMap P[r] Q[r] a :=
      IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := commonDenominators r)
        («S» := Localization (U.toAmbient.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
        (fun {_} hx => U.denoms_le_common p hx) a
    rw [he]
    exact hP a
  · intro a b _ _ ha hb
    rw [map_add]
    exact E.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact E.mul_mem ha hb

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. A rational subring containing
the polynomials and all prime-power Adams fractions contains the entire image
of the primewise tensor product. -/
theorem primewise_mem (E : Subring Q[r])
    (hP : ∀ x : P[r], algebraMap P[r] Q[r] x ∈ E)
    (hdiv : ∀ (p : Nat.Primes) z, (p.val : Q[r]) * z ∈ E → z ∈ E)
    (hψ : ∀ (x : P[r]), x ∈ U.J → ∀ j, ∀ hj : IsPrimePow j,
      frac (U.toAmbient.lambda.adams j x) hj.one_lt ∈ E)
    (b : U.toAmbient.Bf U.J) : U.toCommon b ∈ E := by
  let L := U.toAmbient
  let J := U.J
  let D : Subalgebra P[r] (L.Bf J) :=
    { (E.comap U.toCommon.toRingHom).toSubsemiring with
      algebraMap_mem' := fun x => by
        change U.toCommon (algebraMap P[r] _ x) ∈ E
        rw [U.toCommon.commutes]
        exact hP x }
  have hD (p : Nat.Primes) (x : L.Ef J p) : L.includeFraction J p x ∈ D := by
    change U.toCommon _ ∈ E
    rw [U.toCommon_includeFraction]
    exact factor_mem U E hP hdiv hψ p x
  let ψ := fun p : Nat.Primes => (L.includeFraction J p).codRestrict D (hD p)
  let Φ : L.Bf J ⟶ CommAlgCat.of P[r] D := Limits.Sigma.desc fun p => CommAlgCat.ofHom (ψ p)
  have he : ∀ p, Limits.Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P[r] (L.Ef J l)) p ≫ Φ =
      CommAlgCat.ofHom (ψ p) := fun p => Limits.Sigma.ι_comp_desc _ p
  have hid : Φ ≫ CommAlgCat.ofHom D.val = 𝟙 (L.Bf J) :=
    Limits.Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      congrArg D.val (congrArg (fun f => f.hom x) (he p)))
  have hb : D.val (Φ.hom b) = b := congrArg (fun f => f.hom b) hid
  rw [← hb]
  exact (Φ.hom b).property

end Masullo.ADII.Hab.PowerDescent
