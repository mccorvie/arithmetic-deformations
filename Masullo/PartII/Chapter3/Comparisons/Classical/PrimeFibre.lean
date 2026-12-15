module

public import Masullo.PartII.Chapter3.Completed.ChartSubstitutions
import Masullo.PartII.Chapter3.Comparisons.Classical.PrimeColon
import Masullo.Foundations.Completion.Cofinal
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.Pair

/-! Complete, Part II, Chapter 3.

ADIV v1, Lemma 5.1.1 and Theorem 5.3.1, pp. 28, 30–31.
Complete, Lemma II.3.7.1.1 and Theorem II.3.8.2.1, pp. 201–202, 208.

Reduce the factorial completion of a diagonal chart first modulo a prime power.
The factorial transition estimate works before reduction and gives both the
colon bound and cofinality with the powers of the extended base ideal afterwards.
The quotient is already complete, since prime powers cancel at every base
precision. Thus the same computation identifies both simultaneous quotients
by the maps from the uncompleted envelope, without a crystallinity assumption.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeFibre

open AlgebraicGeometry CategoryTheory

universe u

section Regular

open RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

private theorem regular_pair (I : Ideal R) [IsAddTorsionFree (R ⧸ I)]
    (p : Nat.Primes) (h : R) (hh : IsLeftRegular h) (hI : I = Ideal.span {h}) :
    IsWeaklyRegular S [algebraMap R S h, (p.val : S)] := by
  subst I
  have hp : IsSMulRegular (R ⧸ Ideal.span {h}) (p.val : R) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
  have hr : IsWeaklyRegular R [h, (p.val : R)] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hh.isSMulRegular, ((QuotSMulTop.equivQuotSpanSingleton h).isSMulRegular_congr _).mpr hp⟩
  simpa only [List.map_cons, List.map_nil, map_natCast] using hr.of_flat (S := S)

private theorem cancel_at_power (I : Ideal R) [IsAddTorsionFree (R ⧸ I)]
    (hI : I = ⊥ ∨ ∃ h : R, IsLeftRegular h ∧ I = Ideal.span {h})
    (p : Nat.Primes) (m n : ℕ) (x : S)
    (hx : (p.val : S) ^ m * x ∈ (I.map (algebraMap R S)) ^ n) :
    x ∈ (I.map (algebraMap R S)) ^ n := by
  rcases hI with rfl | ⟨h, hh, hI⟩
  · cases n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n =>
      have hp : IsLeftRegular (p.val : R) := by
        apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
        intro y hy
        apply Ideal.mem_bot.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply (nsmul_eq_zero_iff_right p.property.ne_zero).mp
        rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (⊥ : Ideal R)),
          ← map_mul, hy, map_zero]
      have hs : IsSMulRegular S (p.val : S) := by
        simpa only [map_natCast] using hp.isSMulRegular.of_flat (S := S)
      rw [Ideal.map_bot, Ideal.bot_pow (Nat.succ_ne_zero _), Ideal.mem_bot] at hx ⊢
      exact (hs.pow m) (hx.trans (mul_zero _).symm)
  · have hr := (regular_pair (S := S) I p h hh hI).isSMulRegular_quotSMulTop_pow n m
    rw [hI, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at hx ⊢
    have hr' : IsSMulRegular (S ⧸ Ideal.span {algebraMap R S h ^ n}) ((p.val : S) ^ m) :=
      ((QuotSMulTop.equivQuotSpanSingleton _).isSMulRegular_congr _).mp hr
    exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hr' x hx

private theorem regular_after_prime_power (I : Ideal R) [IsAddTorsionFree (R ⧸ I)]
    (p : Nat.Primes) (m : ℕ) (h : R) (hh : IsLeftRegular h) (hI : I = Ideal.span {h}) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {(p.val : S) ^ m}) (algebraMap R S h)) := by
  have hr := (regular_pair (S := S) I p h hh hI).isSMulRegular_quotient_pow_smul_top m
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at hr
  exact hr

end Regular

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    (C : DiagonalChart f) (a : ℕ) (N : Normalization G) (p : Nat.Primes) (m : ℕ)

local notation "E" => C.envelope a N
local notation "Ê" => C.completedEnvelope a N
local notation "F" => C.precisionSystem a N
local notation "J" => G.I.map (algebraMap A E)
local notation "z" => (p.val : E) ^ m
local notation "K" => Ideal.span {z}
local notation "Khat" => Ideal.span {(p.val : Ê) ^ m}
local notation "Jhat" => G.I.map (algebraMap A Ê)

section Chart

private theorem envelope_complete : IsAdicComplete J E := by
  let D := N.fractions (C.polynomialLambda a N) (C.kernel a)
  let L := N.fractionIdeal (C.polynomialLambda a N) (C.kernel a)
  let P := MvPolynomial (Fin (a + 1) × C.V) A
  have hL : L.map (algebraMap D (AdicCompletion L D)) = J := by
    change ((G.I.map (algebraMap A P)).map (algebraMap P D)).map _ = _
    rw [Ideal.map_map (algebraMap P D) _, ← IsScalarTower.algebraMap_eq P D (AdicCompletion L D),
      Ideal.map_map]
    rfl
  have hc : IsAdicComplete (L.map (algebraMap D (AdicCompletion L D))) (AdicCompletion L D) :=
    (IsAdicComplete.map_algebraMap_iff L _).mpr
      (AdicCompletion.isAdicComplete ((G.locallyPrincipal.fg.map _).map _))
  exact Eq.mp (congrArg (fun I : Ideal E => IsAdicComplete I E) hL) hc

private theorem power_le_precision (n : ℕ) : J ^ (n + 1) ≤ (F).level n :=
  (Ideal.map_pow (algebraMap A E) G.I _).symm.le.trans le_sup_left

end Chart

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. Modulo a prime power, the precision
ideals and the powers of the extended base ideal give the same filtration
up to monotone reindexing. The reverse inclusion holds at every level. -/
theorem precision_cofinal (hm : 0 < m) :
    (∀ n : ℕ, J ^ (n + 1) ⊔ K ≤ ((F).addIdeal K).level n) ∧
    ∃ u : ℕ → ℕ, Monotone u ∧ ∀ n, n ≤ u n ∧
      ((F).addIdeal K).level (u n) ≤ J ^ (n + 1) ⊔ K := by
  refine ⟨fun n => sup_le_sup_right (power_le_precision C a N n) K,
    (fun n => n + p.val * (n + 1 + m)), fun n k h =>
      Nat.add_le_add h (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.succ_le_succ h) _)),
    fun n => ⟨Nat.le_add_right _ _, ?_⟩⟩
  have e := C.precisionSystem_level_le_primePow a N p m hm n
  rw [Ideal.map_pow, ← Submodule.ideal_span_singleton_smul, smul_eq_mul, sup_comm] at e
  exact sup_le (e.trans (sup_le_sup_left Ideal.mul_le_left _)) le_sup_right

section Smooth

variable [Smooth f]

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. A prime power cancels at every
finite base precision on the uncompleted diagonal. -/
theorem cancel_primePow (n : ℕ) (x : E) (hx : z * x ∈ J ^ n) : x ∈ J ^ n := by
  have := N.torsionFree
  have := C.envelope_flat a N
  exact cancel_at_power G.I N.principal p m n x hx

end Smooth

section Limits

variable {R S : Type*} [CommRing R] [CommRing S]

private def powers (I : Ideal R) : Masullo.System R where
  level n := I ^ n • ⊤
  anti _ _ h := by
    simp only [smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right h

private theorem powers_level (I : Ideal R) (n : ℕ) : (powers I).level n = I ^ n := by
  change I ^ n • ⊤ = _
  rw [smul_eq_mul, Ideal.mul_top]

private def powersEquiv (I : Ideal R) : (powers I).limit ≃+* AdicCompletion I R := by
  have step {i j : ℕ} (h : i ≤ j) (x : R ⧸ (powers I).level j) :
      AdicCompletion.transitionMap I R h x = Ideal.Quotient.factor ((powers I).anti h) x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  exact
    { toFun := fun x => ⟨x.val, fun h => (step h _).trans ((powers I).compat x h)⟩
      invFun := fun y => ⟨y.val, TauCeti.mem_ringTowerLimit.mpr fun n =>
        (step (Nat.le_succ n) _).symm.trans (y.property (Nat.le_succ n))⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => AdicCompletion.ext fun _ => rfl
      map_add' := fun _ _ => AdicCompletion.ext fun _ => rfl
      map_mul' := fun _ _ => AdicCompletion.ext fun _ => rfl }

/-- A surjection inducing isomorphisms at every level induces one on
compatible families. -/
private theorem limit_map_bijective (T : Masullo.System R) (U : Masullo.System S)
    (q : R →+* S) (hq : Function.Surjective q)
    (e : ∀ i, T.level i = (U.level i).comap q) :
    Function.Bijective (T.map U q id monotone_id (fun i => (e i).le)) := by
  let g (i : ℕ) := Ideal.quotientMap (U.level i) q (e i).le
  have hg (i : ℕ) : Function.Injective (g i) := Ideal.quotientMap_injective' (e i).ge
  constructor
  · intro x y h
    exact Subtype.ext (funext fun i => hg i (congrArg (fun b : U.limit => b.val i) h))
  · intro y
    choose x hx using fun i => (show Function.Surjective (g i) from
      Ideal.quotientMap_surjective hq) (y.val i)
    have hx' : x ∈ T.limit := by
      apply TauCeti.mem_ringTowerLimit.mpr
      intro i
      apply hg i
      rw [hx, ← U.compat y (Nat.le_succ i), ← hx]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x (i+1))
      rw [← hb]
      rfl
    exact ⟨⟨x, hx'⟩, Subtype.ext (funext hx)⟩

/-- Passing from R/(Iⁿ + L) to (R/L)/(I·(R/L))ⁿ levelwise preserves
the constant families coming from R. -/
private theorem shifted_powers (I L : Ideal R) :
    ∃ e : ((powers I).addIdeal L).limit ≃+*
        AdicCompletion (I.map (Ideal.Quotient.mk L)) (R ⧸ L),
      ∀ x : R, e (((powers I).addIdeal L).of x) =
        AdicCompletion.of _ _ (Ideal.Quotient.mk L x) := by
  let q := Ideal.Quotient.mk L
  let T := (powers I).addIdeal L
  let U := powers (I.map q)
  have h (i : ℕ) : T.level i = (U.level i).comap q := by
    rw [show T.level i = (powers I).level i ⊔ L from rfl, powers_level,
      show U.level i = (I.map q) ^ i from powers_level _ _, ← Ideal.map_pow]
    exact Ideal.ext fun _ => Ideal.mem_quotient_iff_mem_sup.symm
  let e := RingEquiv.ofBijective _ (limit_map_bijective T U q Ideal.Quotient.mk_surjective h)
  refine ⟨e.trans (powersEquiv _), fun x => ?_⟩
  have he : e (T.of x) = U.of (q x) := T.map_of U q id monotone_id _ x
  rw [RingEquiv.trans_apply, he]
  rfl

/-- The base-adic completion already equals the ring. Reducing this identity by
the scalar gives completeness of its quotient if cancellation holds at each level. -/
private theorem quotient_complete (I : Ideal R) [IsAdicComplete I R] (d : R)
    (hc : ∀ n x, d * x ∈ I ^ n → x ∈ I ^ n) :
    IsAdicComplete (I.map (Ideal.Quotient.mk (Ideal.span {d}))) (R ⧸ Ideal.span {d}) := by
  let T := powers I
  have h : T.ColonShrinks d := fun i => ⟨i, le_rfl, by
    rw [powers_level]
    exact hc i⟩
  have ht : Function.Bijective T.of :=
    (Function.Bijective.of_comp_iff' (powersEquiv I).bijective T.of).mp
      (AdicCompletion.of_bijective I R)
  let e := RingEquiv.ofBijective T.of ht
  let e₀ := Ideal.quotientEquiv (Ideal.span {d}) (Ideal.span {T.of d}) e
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  obtain ⟨e₁, he₁⟩ := shifted_powers I (Ideal.span {d})
  let g := (e₀.trans (T.quotientAddIdealEquiv d h)).trans e₁
  apply AdicCompletion.of_bijective_iff.mp
  suffices (⇑(AdicCompletion.of (I.map (Ideal.Quotient.mk (Ideal.span {d})))
      (R ⧸ Ideal.span {d}))) = ⇑g by rw [this]; exact g.bijective
  funext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  change _ = e₁ (T.quotientAddIdealEquiv d h (Ideal.Quotient.mk _ (T.of x)))
  rw [T.quotientAddIdealEquiv_mk, T.addIdealMap_of, he₁]

private theorem adic_equiv_exists (T : Masullo.System R) (I : Ideal R) (d : R)
    (L : Ideal T.limit) (hL : L = Ideal.span {T.of d}) (hc : T.ColonShrinks d)
    (hb : ∀ n : ℕ, I ^ (n + 1) ⊔ Ideal.span {d} ≤ (T.addIdeal (Ideal.span {d})).level n)
    (hu : ∃ u : ℕ → ℕ, Monotone u ∧ ∀ n, n ≤ u n ∧
      (T.addIdeal (Ideal.span {d})).level (u n) ≤ I ^ (n + 1) ⊔ Ideal.span {d}) :
    ∃ e : (T.limit ⧸ L) ≃+*
        AdicCompletion (I.map (Ideal.Quotient.mk (Ideal.span {d}))) (R ⧸ Ideal.span {d}),
      ∀ x : R, e (Ideal.Quotient.mk _ (T.of x)) =
        AdicCompletion.of _ _ (Ideal.Quotient.mk (Ideal.span {d}) x) := by
  subst L
  let V := Ideal.span {d}
  let U := T.addIdeal V
  let W := (powers I).addIdeal V
  obtain ⟨u, hmono, hle⟩ := hu
  have h₁ (n : ℕ) : U.level (u n) ≤ W.level n := by
    rw [(powers I).addIdeal_level, powers_level]
    exact (hle n).2.trans (sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ _)) _)
  have h₂ (n : ℕ) : W.level (n + 1) ≤ U.level n := by
    rw [(powers I).addIdeal_level, powers_level]
    exact hb n
  let e := U.cofinal W u Nat.succ hmono (fun _ _ h => Nat.succ_le_succ h)
    h₁ h₂ (fun n => (hle n).1) Nat.le_succ
  obtain ⟨g, hg⟩ := shifted_powers I V
  refine ⟨((T.quotientAddIdealEquiv d hc).trans e).trans g, fun x => ?_⟩
  have he : e (U.of x) = W.of x := U.map_of W (RingHom.id R) u hmono h₁ x
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, T.quotientAddIdealEquiv_mk,
    T.addIdealMap_of, he, hg]

end Limits

section Fibre

variable [Smooth f]

local notation "Jbar" => Ideal.map (Ideal.Quotient.mk K) J

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. Before factorial completion, the
prime-power quotient is already complete for the extended base ideal. -/
theorem modPrimePow_complete : IsAdicComplete Jbar (E ⧸ K) := by
  have := envelope_complete C a N
  exact quotient_complete J z (cancel_primePow C a N p m)

private theorem adic_comparison (hm : 0 < m) :
    ∃ e : (Ê ⧸ Khat) ≃+* AdicCompletion Jbar (E ⧸ K),
      ∀ x : E, e (Ideal.Quotient.mk Khat ((F).of x)) =
        AdicCompletion.of _ _ (Ideal.Quotient.mk K x) := by
  obtain ⟨hb, hu⟩ := precision_cofinal C a N p m hm
  exact adic_equiv_exists F J z Khat (by rw [map_pow, map_natCast]; rfl)
    (C.precisionSystem_colonShrinks_primePow a N p m hm) hb hu

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. Reducing the completed chart modulo
a prime power computes the ordinary I-adic completion of the reduced chart. -/
def adicEquiv (hm : 0 < m) : (Ê ⧸ Khat) ≃+* AdicCompletion Jbar (E ⧸ K) :=
  (adic_comparison C a N p m hm).choose

/-- On the envelope the comparison takes the constant family of residues. -/
theorem adicEquiv_mk_of (hm : 0 < m) (x : E) :
    adicEquiv C a N p m hm (Ideal.Quotient.mk Khat ((F).of x)) =
      AdicCompletion.of _ _ (Ideal.Quotient.mk K x) :=
  (adic_comparison C a N p m hm).choose_spec x

private theorem prime_comparison (hm : 0 < m) :
    ∃ e : (Ê ⧸ Khat) ≃+* (E ⧸ K),
      ∀ x : E, e (Ideal.Quotient.mk Khat ((F).of x)) = Ideal.Quotient.mk K x := by
  have := modPrimePow_complete C a N p m
  refine ⟨(adicEquiv C a N p m hm).trans (AdicCompletion.ofAlgEquiv Jbar).symm.toRingEquiv,
    fun x => ?_⟩
  rw [RingEquiv.trans_apply, adicEquiv_mk_of]
  exact AdicCompletion.ofAlgEquiv_symm_of _ _

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The inverse of the map on prime-power
quotients induced by the factorial completion of the diagonal. -/
def primeEquiv (hm : 0 < m) : (Ê ⧸ Khat) ≃ₐ[A] (E ⧸ K) :=
  AlgEquiv.ofCommutes (prime_comparison C a N p m hm).choose
    fun r => (prime_comparison C a N p m hm).choose_spec (algebraMap A E r)

/-- The prime-power equivalence undoes completion on representatives from E. -/
theorem primeEquiv_mk_of (hm : 0 < m) (x : E) :
    primeEquiv C a N p m hm (Ideal.Quotient.mk Khat ((F).of x)) = Ideal.Quotient.mk K x :=
  (prime_comparison C a N p m hm).choose_spec x

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The differential of the principal
resolution remains injective on the completed chart reduced modulo a prime power. -/
theorem parameter_regular (hm : 0 < m) (h : A) (hh : IsLeftRegular h)
    (hI : G.I = Ideal.span {h}) : IsLeftRegular (algebraMap A (Ê ⧸ Khat) h) := by
  have := N.torsionFree
  have := C.envelope_flat a N
  have hr : IsSMulRegular (E ⧸ K) h := (isSMulRegular_algebraMap_iff (E ⧸ K)).mp
    (regular_after_prime_power (S := E) G.I p m h hh hI)
  exact (isSMulRegular_algebraMap_iff (Ê ⧸ Khat)).mpr
    (((primeEquiv C a N p m hm).toLinearEquiv.isSMulRegular_congr h).mpr hr)

end Fibre

section BaseQuotient

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]

private def joinEquiv (I : Ideal A) (L : Ideal R) :
    ((R ⧸ L) ⧸ I.map (algebraMap A (R ⧸ L))) ≃ₐ[A] R ⧸ (L ⊔ I.map (algebraMap A R)) :=
  (Ideal.quotientEquivAlgOfEq A (show I.map (algebraMap A (R ⧸ L)) =
      (I.map (algebraMap A R)).map (Ideal.Quotient.mkₐ A L) from
    (Ideal.map_map (algebraMap A R) (Ideal.Quotient.mk L)).symm)).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ A L (I.map (algebraMap A R)))

private theorem joinEquiv_mk (I : Ideal A) (L : Ideal R) (x : R) :
    joinEquiv I L (Ideal.Quotient.mk _ (Ideal.Quotient.mk L x)) =
      Ideal.Quotient.mk (L ⊔ I.map (algebraMap A R)) x := rfl

private def baseQuotEquiv (I : Ideal A) (e : R ≃ₐ[A] S) :
    (R ⧸ I.map (algebraMap A R)) ≃ₐ[A] (S ⧸ I.map (algebraMap A S)) :=
  Ideal.quotientEquivAlg _ _ e (by
    rw [Ideal.map_map]
    exact congrArg I.map (RingHom.ext fun r => (e.commutes r).symm))

private theorem baseQuotEquiv_mk (I : Ideal A) (e : R ≃ₐ[A] S) (x : R) :
    baseQuotEquiv I e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x) := rfl

end BaseQuotient

section Simultaneous

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reducing the completed chart first
modulo a prime power and then modulo I recovers the corresponding quotient of
the uncompleted envelope. This includes the zero ideal. -/
def iteratedEquiv (hm : 0 < m) :
    ((Ê ⧸ Khat) ⧸ G.I.map (algebraMap A (Ê ⧸ Khat))) ≃ₐ[A] E ⧸ (K ⊔ J) :=
  (baseQuotEquiv G.I (primeEquiv C a N p m hm)).trans (joinEquiv G.I K)

/-- On the initial envelope the iterated quotient map is the single reduction. -/
theorem iteratedEquiv_mk_of (hm : 0 < m) (x : E) :
    iteratedEquiv C a N p m hm
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk Khat ((F).of x))) =
        Ideal.Quotient.mk (K ⊔ J) x := by
  rw [iteratedEquiv, AlgEquiv.trans_apply, baseQuotEquiv_mk, primeEquiv_mk_of, joinEquiv_mk]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Simultaneous reduction modulo a
prime power and the extended base ideal is unchanged by factorial completion. -/
def simultaneousEquiv (hm : 0 < m) : (Ê ⧸ (Khat ⊔ Jhat)) ≃ₐ[A] E ⧸ (K ⊔ J) :=
  (joinEquiv G.I Khat).symm.trans (iteratedEquiv C a N p m hm)

/-- The simultaneous quotient equivalence identifies the two maps out of E. -/
theorem simultaneousEquiv_mk_of (hm : 0 < m) (x : E) :
    simultaneousEquiv C a N p m hm (Ideal.Quotient.mk (Khat ⊔ Jhat) ((F).of x)) =
      Ideal.Quotient.mk (K ⊔ J) x := by
  have he := (joinEquiv G.I Khat).symm_apply_eq.mpr (joinEquiv_mk G.I Khat ((F).of x)).symm
  exact (congrArg (iteratedEquiv C a N p m hm) he).trans (iteratedEquiv_mk_of C a N p m hm x)

/-- The inverse comparison is induced by the canonical map to the factorial
completion, expressed as an equality of homomorphisms from the envelope. -/
theorem simultaneousEquiv_symm_comp (hm : 0 < m) :
    (simultaneousEquiv C a N p m hm).symm.toRingEquiv.toRingHom.comp
      (Ideal.Quotient.mk (K ⊔ J)) =
        (Ideal.Quotient.mk (Khat ⊔ Jhat)).comp (F).of := by
  exact RingHom.ext fun x => (simultaneousEquiv C a N p m hm).symm_apply_eq.mpr
    (simultaneousEquiv_mk_of C a N p m hm x).symm

end Simultaneous

section Naturality

/-- Chart substitutions and decreases in prime-power precision act on the
simultaneous quotient through the given algebra map. -/
@[expose] def simultaneousMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S]
    (I : Ideal A) (p : Nat.Primes) {m n : ℕ} (hnm : n ≤ m) (g : R →ₐ[A] S) :
    (R ⧸ (Ideal.span {(p.val : R) ^ m} ⊔ I.map (algebraMap A R))) →ₐ[A]
      S ⧸ (Ideal.span {(p.val : S) ^ n} ⊔ I.map (algebraMap A S)) :=
  Ideal.quotientMapₐ _ g (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      map_pow, map_natCast]
    refine sup_le_sup (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hnm)) ?_
    exact ((Ideal.map_map (I := I) (algebraMap A R) g.toRingHom).trans
      (congrArg I.map g.comp_algebraMap)).le)

open DiagonalChart

/-- Paper: Complete Lemma II.3.7.1.1, p. 201, and Theorem 5.3.1, pp. 30–31.
The simultaneous identification commutes with chart refinements, all
cosimplicial operators and the transition from precision m to precision n. -/
theorem simultaneousEquiv_natural [Smooth f] {C D : DiagonalChart f}
    {i j : SimplexCategory} (g : C.Refines D) (θ : i ⟶ j)
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (simultaneousEquiv D j.len N p n hn).toAlgHom.comp
        (simultaneousMap G.I p hnm (completedAlgMap N g θ)) =
      (simultaneousMap G.I p hnm (envelopeMap N g θ)).comp
        (simultaneousEquiv C i.len N p m (hn.trans_le hnm)).toAlgHom := by
  let e := simultaneousEquiv C i.len N p m (hn.trans_le hnm)
  apply AlgHom.ext
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e y)
  have hy := e.injective ((simultaneousEquiv_mk_of C i.len N p m (hn.trans_le hnm) x).trans hx)
  rw [← hy, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom, simultaneousEquiv_mk_of]
  exact simultaneousEquiv_mk_of D j.len N p n hn (envelopeMap N g θ x)

end Naturality

end Masullo.ADIV.PrimeFibre
