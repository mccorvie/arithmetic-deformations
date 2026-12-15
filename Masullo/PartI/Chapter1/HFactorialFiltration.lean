module

public import Masullo.PartI.Chapter1.Envelopes.LocalEquations
public import Masullo.Foundations.DividedPowers.Factorial
public import Masullo.GeneralBases.PDPoly
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.RingTheory.Ideal.Colon
import Masullo.PartI.Chapter1.HFactorialFiltration_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §3. Rational orders, uniform denominators, and the factorial filtration. -/

public section
noncomputable section
namespace Masullo.ADII

open scoped TensorProduct Pointwise
local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete §I.1.3.1. The ideal (h,J) cuts out Spec R₀ in Spec P. -/
@[expose] def Presentation.a (U : Presentation P R) : Ideal P :=
  U.J ⊔ Ideal.span {algebraMap S P h}

/-- Paper: Complete §I.1.3.1. The rational coefficient ring at order r along (h,J). -/
@[expose] def Presentation.T (U : Presentation P R) (r : ℕ) : CommAlgCat.{u} ℚ :=
  CommAlgCat.of ℚ (ℚ ⊗[ℤ] (P ⧸ U.a ^ r))

/-- Paper: Complete §I.1.3.1. The coefficient map sends an integral representative to its rational class. -/
@[expose] def Presentation.toT (U : Presentation P R) (r : ℕ) : P →+* U.T r :=
  Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _)

/-- Paper: Complete §I.1.3.1. Reduction modulo hʳ, the inverse rational comparison of §2,
and the quotient by (h,J)ʳ give the finite-order projection. -/
@[expose] def Presentation.orderProjection (U : Presentation P R) (A : CommAlgCat.{u} P) (r : ℕ)
    (bij : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := A)
      (Algebra.ofId _ _) r).toRingHom)) : A →+* U.T r :=
  let e := AlgEquiv.ofBijective _ bij
  let quotient : trunc (CommAlgCat.of P P) r →+* P ⧸ U.a ^ r :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  (rationalMap quotient).toRingHom.comp (e.symm.toRingHom.comp
    (Algebra.TensorProduct.includeRight.toRingHom.comp (reduction A r)))

/-- Paper: Complete §I.1.3.1. The coefficient ring A is B or D for a
regular list, or the fractional tensor product or its completion in the finite
polynomial case of Proposition 2.2.1. The indices retain the actual ring and presentation. -/
inductive OrderRing : Presentation P R → CommAlgCat.{u} P → Type (max u v)
  | onD (U : Setup P R) : OrderRing U.toPresentation U.D
  | onB (U : Setup P R) : OrderRing U.toPresentation U.B
  | localD (U : Presentation P R) (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
      OrderRing U (completed (U.toAmbient.Bf U.J))
  | localB (U : Presentation P R) (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
      OrderRing U (U.toAmbient.Bf U.J)

variable {U : Presentation P R} {A : CommAlgCat.{u} P}

/-- Paper: Complete §I.1.3.1. At positive order r the map on D uses Proposition 2.1.4.
The map on B is its composite with the completion map. -/
@[expose] def OrderRing.tau (X : OrderRing U A) : (r : ℕ+) → A →+* U.T r
  | ⟨k + 1, _⟩ => match X with
    | .onD V => V.toPresentation.orderProjection V.D (k+1) (rational_trunc V k)
    | .onB V => (V.toPresentation.orderProjection V.D (k+1) (rational_trunc V k)).comp
        (toCompletion V.B).toRingHom
    | .localD V poly => V.orderProjection _ (k+1) (local_rational_trunc V poly k)
    | .localB V poly => (V.orderProjection _ (k+1) (local_rational_trunc V poly k)).comp
        (toCompletion (V.toAmbient.Bf V.J)).toRingHom

section

private theorem rationalMap_includeRight {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : K) :
    rationalMap f (Algebra.TensorProduct.includeRight x) =
      Algebra.TensorProduct.includeRight (f x) := by
  exact Algebra.TensorProduct.map_tmul _ _ _ _

private theorem orderProjection_coeff (V : Presentation P R) (T : CommAlgCat.{u} P) (r : ℕ)
    (bij : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := T)
      (Algebra.ofId _ _) r).toRingHom)) (x : P) :
    V.orderProjection T r bij (algebraMap P T x) = V.toT r x := by
  let f := rationalMap (truncMap (T := CommAlgCat.of P P) (T' := T)
    (Algebra.ofId _ _) r).toRingHom
  let e := AlgEquiv.ofBijective f bij
  have he : e.symm (Algebra.TensorProduct.includeRight (reduction T r (algebraMap P T x))) =
      Algebra.TensorProduct.includeRight (reduction (CommAlgCat.of P P) r x) := by
    apply e.injective
    calc
      _ = Algebra.TensorProduct.includeRight (reduction T r (algebraMap P T x)) :=
        e.apply_symm_apply _
      _ = f (Algebra.TensorProduct.includeRight (reduction (CommAlgCat.of P P) r x)) :=
        (rationalMap_includeRight _ _).symm
      _ = _ := rfl
  let q : trunc (CommAlgCat.of P P) r →+* P ⧸ V.a ^ r :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  exact (congrArg (rationalMap q) he).trans (rationalMap_includeRight q _)

private theorem orderProjection_comp_coeff (V : Presentation P R)
    {T T' : CommAlgCat.{u} P} (g : T →ₐ[P] T') (r : ℕ)
    (bij : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := T')
      (Algebra.ofId _ _) r).toRingHom)) (x : P) :
    ((V.orderProjection T' r bij).comp g.toRingHom) (algebraMap P T x) = V.toT r x := by
  rw [RingHom.comp_apply, show g.toRingHom (algebraMap P T x) = algebraMap P T' x
    from g.commutes x]
  exact orderProjection_coeff V T' r bij x

end

/-- Paper: Complete §I.1.3.1. The order map on a coefficient agrees with the rational quotient map. -/
theorem OrderRing.tau_coeff (X : OrderRing U A) (r : ℕ+) (x : P) :
    X.tau r (algebraMap P A x) = U.toT r x := by
  obtain ⟨_ | k, hk⟩ := r
  · exact (Nat.lt_irrefl 0 hk).elim
  cases X with
  | onD V => exact orderProjection_coeff V.toPresentation V.D (k+1) (rational_trunc V k) x
  | onB V =>
      exact orderProjection_comp_coeff V.toPresentation (toCompletion V.B)
        (k+1) (rational_trunc V k) x
  | localD V poly =>
      exact orderProjection_coeff U (completed (U.toAmbient.Bf U.J))
        (k+1) (local_rational_trunc U poly k) x
  | localB V poly =>
      exact orderProjection_comp_coeff U (toCompletion (U.toAmbient.Bf U.J))
        (k+1) (local_rational_trunc U poly k) x

/-- Paper: Complete §I.1.3.1. The zero-order ideal is the whole ring. At positive order
it is the kernel of the map to the rational quotient. -/
@[expose] def OrderRing.F (X : OrderRing U A) : ℕ → Ideal A
  | 0 => ⊤
  | k + 1 => RingHom.ker (X.tau ⟨k+1, Nat.succ_pos k⟩)

/-- Paper: Complete §I.1.3.1. Reduction to the integral PD envelope, via completion on B. -/
@[expose] def OrderRing.rho (X : OrderRing U A) : A →+* U.C :=
  match X with
  | .onD V => V.rho
  | .onB V => V.rho.comp (toCompletion V.B).toRingHom
  | .localD V poly => V.localRho poly
  | .localB V poly => (V.localRho poly).comp (toCompletion (V.toAmbient.Bf V.J)).toRingHom

section

private theorem rationalMap_comp {K L M : Type*} [CommRing K] [CommRing L] [CommRing M]
    (g : L →+* M) (f : K →+* L) :
    (rationalMap (g.comp f)).toRingHom =
      (rationalMap g).toRingHom.comp (rationalMap f).toRingHom := by
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_id_comp («S» := ℚ) (A := ℚ) g.toIntAlgHom f.toIntAlgHom)

private theorem rationalMap_ker {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (hf : Function.Surjective f) :
    RingHom.ker (rationalMap f).toRingHom =
      (RingHom.ker f).map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom := by
  exact Algebra.TensorProduct.lTensor_ker f.toIntAlgHom hf

private theorem rationalMap_surjective {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (hf : Function.Surjective f) : Function.Surjective (rationalMap f) :=
  Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hf

private theorem map_ker_comp {K L M : Type*} [CommRing K] [CommRing L] [CommRing M]
    (g : L →+* M) (f : K →+* L) (hf : Function.Surjective f) :
    (RingHom.ker (g.comp f)).map f = RingHom.ker g := by
  rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective _ hf]

private theorem augmentation_coeff (V : Presentation P R) (T : CommAlgCat.{u} P)
    (e : trunc T 1 ≃ₐ[P] V.C) (ρ : T →+* V.C)
    (he : ρ = e.toRingHom.comp (reduction T 1)) :
    (V.specialAug.comp ρ).comp (algebraMap P T) =
      V.reducedEpsilon.comp (reduction (CommAlgCat.of P P) 1) := by
  ext x
  have hρ : ρ (algebraMap P T x) = algebraMap P V.C x := by
    rw [he, RingHom.comp_apply]
    exact e.commutes x
  rw [RingHom.comp_apply, RingHom.comp_apply, hρ]
  exact RingHom.congr_fun V.specialAug_spec.1 x

private theorem a_eq_ker (V : Presentation P R) :
    V.a = RingHom.ker (V.reducedEpsilon.comp (reduction (CommAlgCat.of P P) 1)) := by
  let q := reduction (CommAlgCat.of P P) 1
  have hker : RingHom.ker q = Ideal.span {algebraMap S P h} := by
    exact Ideal.mk_ker.trans (by
      simp only [level, pow_one, Algebra.algebraMap_self_apply])
  rw [← RingHom.comap_ker, ← V.map_J_eq_ker_reducedEpsilon]
  change V.a = (V.J.map q).comap q
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  rw [Ideal.comap_map_of_surjective q hq, ← RingHom.ker_eq_comap_bot, hker, Presentation.a]

private theorem intrinsic_quotient {K L M N O Q : Type*}
    [CommRing K] [CommRing L] [CommRing M] [CommRing N] [CommRing O] [CommRing Q]
    (p : K →+* L) (g : M →+* N) (e : L ≃+* N) (b : N →+* O) (q : L →+* Q)
    (hp : Function.Surjective p) (hg : Function.Surjective g)
    (r : ℕ) (hq : RingHom.ker (q.comp p) = RingHom.ker (b.comp (e.toRingHom.comp p)) ^ r)
    (hk : RingHom.ker g ≤ RingHom.ker (b.comp g) ^ r) (z : M) :
    q (e.symm (g z)) = 0 ↔ z ∈ RingHom.ker (b.comp g) ^ r := by
  have hb : RingHom.ker q = RingHom.ker (b.comp e.toRingHom) ^ r := by
    rw [← map_ker_comp q p hp, hq, Ideal.map_pow, ← RingHom.comp_assoc, map_ker_comp _ _ hp]
  have he : (RingHom.ker q).map e.toRingHom = RingHom.ker b ^ r := by
    rw [hb, Ideal.map_pow, map_ker_comp _ _ e.surjective]
  have hmem : (RingHom.ker q).comap e.symm.toRingHom = RingHom.ker b ^ r := by
    exact (Ideal.map_comap_of_equiv (I := RingHom.ker q) e).symm.trans he
  have hpower : (RingHom.ker b ^ r).comap g = RingHom.ker (b.comp g) ^ r := by
    rw [← map_ker_comp b g hg, ← Ideal.map_pow, Ideal.comap_map_of_surjective _ hg, sup_eq_left]
    exact hk
  exact (RingHom.mem_ker (f := q)).symm.trans
    (show z ∈ ((RingHom.ker q).comap e.symm.toRingHom).comap g ↔ _ by rw [hmem, hpower])

private theorem intrinsic_order (V : Presentation P R) (T : CommAlgCat.{u} P) (r : ℕ) (hr : 0 < r)
    (bij : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := T)
      (Algebra.ofId _ _) r).toRingHom))
    (α : T →+* R ⧸ level (algebraMap S R h) 1)
    (hα : α.comp (algebraMap P T) = V.reducedEpsilon.comp (reduction (CommAlgCat.of P P) 1)) :
    RingHom.ker (V.orderProjection T r bij) =
      (((RingHom.ker α).map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ r).comap
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom := by
  let P' := CommAlgCat.of P P
  let f := (truncMap (T := P') (T' := T) (Algebra.ofId _ _) r).toRingHom
  let e := AlgEquiv.ofBijective (rationalMap f) bij
  let q : trunc P' r →+* P ⧸ V.a ^ r :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  have ht : algebraMap P T (algebraMap S P h) ∈ RingHom.ker α := by
    have hm : algebraMap S P h ∈ V.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    rwa [a_eq_ker, ← hα] at hm
  have hk : level (algebraMap P T (algebraMap S P h)) r ≤ RingHom.ker α ^ r :=
    Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).2 ht) r
  let b : trunc T r →+* R ⧸ level (algebraMap S R h) 1 :=
    Ideal.Quotient.lift _ α (fun x hx => RingHom.mem_ker.mp
      ((Ideal.pow_le_self (Nat.ne_of_gt hr)) (hk hx)))
  have hb : b.comp (reduction T r) = α := Ideal.Quotient.lift_comp_mk _ _ _
  have hf : f.comp (reduction P' r) = (reduction T r).comp (algebraMap P T) :=
    RingHom.ext fun _ => rfl
  have hcoeff : b.comp (f.comp (reduction P' r)) =
      V.reducedEpsilon.comp (reduction P' 1) := by
    rw [hf, ← RingHom.comp_assoc, hb, hα]
  have hαsurj : Function.Surjective α := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := V.onto z
    exact ⟨algebraMap P T x, RingHom.congr_fun hα x⟩
  have hq : q.comp (reduction P' r) = Ideal.Quotient.mk (V.a ^ r) :=
    Ideal.Quotient.factor_comp_mk _
  have hqker :
      RingHom.ker ((rationalMap q).toRingHom.comp (rationalMap (reduction P' r)).toRingHom) =
        RingHom.ker ((rationalMap b).toRingHom.comp
          (e.toRingHom.comp (rationalMap (reduction P' r)).toRingHom)) ^ r := by
    have he : e.toRingHom = (rationalMap f).toRingHom := rfl
    rw [he, ← rationalMap_comp, ← rationalMap_comp, hq, ← rationalMap_comp, hcoeff,
      rationalMap_ker _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, Ideal.map_pow,
      rationalMap_ker _ (by exact (show Function.Surjective
        (Ideal.Quotient.mk (level (algebraMap S R h) 1)) from Ideal.Quotient.mk_surjective).comp V.onto),
      ← a_eq_ker]
  have hαker : RingHom.ker ((rationalMap b).toRingHom.comp
      (rationalMap (reduction T r)).toRingHom) =
      (RingHom.ker α).map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom := by
    rw [← rationalMap_comp, hb, rationalMap_ker _ hαsurj]
  have hgker : RingHom.ker (rationalMap (reduction T r)).toRingHom ≤
      RingHom.ker ((rationalMap b).toRingHom.comp (rationalMap (reduction T r)).toRingHom) ^ r := by
    rw [hαker, rationalMap_ker (reduction T r) Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    exact Ideal.map_mono (by exact Ideal.mk_ker.le.trans hk)
  ext x
  have hm := intrinsic_quotient (rationalMap (reduction P' r)).toRingHom
    (rationalMap (reduction T r)).toRingHom e.toRingEquiv (rationalMap b).toRingHom
    (rationalMap q).toRingHom (rationalMap_surjective _ Ideal.Quotient.mk_surjective)
    (rationalMap_surjective _ Ideal.Quotient.mk_surjective) r hqker hgker
    (Algebra.TensorProduct.includeRight x)
  have hred : (rationalMap (reduction T r)).toRingHom (Algebra.TensorProduct.includeRight x) =
      Algebra.TensorProduct.includeRight (reduction T r x) :=
    rationalMap_includeRight _ _
  rw [hαker, hred] at hm
  exact RingHom.mem_ker.trans hm

end

/-- Paper: Complete Equation (I.1.3.1.2), p. 36. Rational order on D is contraction of the
r-th ordinary power of the extended augmentation ideal in the rationalization of D. -/
theorem rationalOrder (V : Setup P R) (r : ℕ) :
    let ι : V.D →+* ℚ ⊗[ℤ] V.D := Algebra.TensorProduct.includeRight.toRingHom
    (OrderRing.onD V).F r = (((RingHom.ker V.augmentation).map ι) ^ r).comap ι := by
  cases r with
  | zero => simp only [OrderRing.F, pow_zero, Ideal.one_eq_top, Ideal.comap_top]
  | succ k =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact intrinsic_order V.toPresentation V.D (k+1) (Nat.succ_pos k) (rational_trunc V k)
        V.augmentation (augmentation_coeff V.toPresentation V.D e V.rho he)

/-- Paper: Complete Equation (I.1.3.1.2), p. 36. The same intrinsic description on the
completed fractional algebra for a finite polynomial presentation. -/
theorem local_rationalOrder (V : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (r : ℕ) :
    let D := completed (V.toAmbient.Bf V.J)
    let ι : D →+* ℚ ⊗[ℤ] D := Algebra.TensorProduct.includeRight.toRingHom
    (OrderRing.localD V poly).F r =
      (((RingHom.ker (V.localAugmentation poly)).map ι) ^ r).comap ι := by
  cases r with
  | zero => simp only [OrderRing.F, pow_zero, Ideal.one_eq_top, Ideal.comap_top]
  | succ k =>
      let D := completed (V.toAmbient.Bf V.J)
      obtain ⟨e, he⟩ := V.localRho_factors poly
      exact intrinsic_order V D (k+1) (Nat.succ_pos k) (local_rational_trunc V poly k)
        (V.localAugmentation poly) (augmentation_coeff V D e (V.localRho poly) he)

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. The divided order in C uses the distinguished
divided powers of the ordinary envelope of J₀. -/
@[expose] def Presentation.barOrder (V : Presentation P R) (r : ℕ) : Ideal V.C :=
  V.specialEnvelope.object.dividedPowers.pdFiltration r

section

open RingTheory.Sequence Stacks.RingTheory.QuasiRegular

/-- A nonzerodivisor on the quotient by a Koszul-regular sequence acts
injectively modulo each power, by freeness of the successive graded pieces. -/
private theorem cancel_regular_power {K : Type*} [CommRing K] {m : ℕ}
    (f : Fin m → K) (hf : Koszul.IsKoszulRegular f) (t : K)
    (ht : ∀ b : K, t * b ∈ Jid f → b ∈ Jid f) (n : ℕ) :
    ∀ b : K, t * b ∈ Jid f ^ n → b ∈ Jid f ^ n := by
  have hq := Koszul.isQuasiRegular_of_isH1RegularOn
    ((Koszul.isH1RegularOn_self_iff f).mpr hf.isH1Regular)
  have hbij := bijective_associatedGradedMap_of_isQuasiRegular f hq
  have htq : IsRegular (Ideal.Quotient.mk (Jid f) t) :=
    isLeftRegular_iff_isRegular.mp ((isSMulRegular_quotient_iff_mem_of_smul_mem _ t).mpr ht)
  induction n with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, implies_true]
  | succ n ih =>
    intro b hb
    have : Module.Free (qrRbar f) (Tcomp K f n) := free_Tcomp f hbij n
    have hg := Module.Flat.isSMulRegular_of_isRegular (M := Tcomp K f n) htq
    have hb' := ih b (Ideal.pow_le_pow_right (Nat.le_succ n) hb)
    let z : JpowM K f n := ⟨b, by simpa only [JpowM, Ideal.smul_eq_mul, Ideal.mul_top] using hb'⟩
    have he : (Tsub K f n).mkQ (t • z) = 0 :=
      (mkQ_Tsub_eq_zero_iff f n _).mpr (by
        change t * b ∈ JpowM K f (n+1)
        simpa only [JpowM, Ideal.smul_eq_mul, Ideal.mul_top] using hb)
    have he' : Ideal.Quotient.mk (Jid f) t • (Tsub K f n).mkQ z = 0 := by
      exact (map_smul (Tsub K f n).mkQ t z).symm.trans he
    have := (mkQ_Tsub_eq_zero_iff f n z).mp (hg.right_eq_zero_of_smul he')
    simpa only [JpowM, Ideal.smul_eq_mul, Ideal.mul_top] using this

private theorem pow_directed_union {K ι : Type*} [CommRing K] [LinearOrder ι] [Nonempty ι]
    (I : ι → Ideal K) (hm : Monotone I) (n : ℕ) :
    (⨆ i, I i) ^ n = ⨆ i, I i ^ n := by
  apply le_antisymm _ (iSup_le fun i => Ideal.pow_right_mono (le_iSup I i) n)
  induction n with
  | zero => simp only [pow_zero, ciSup_const, le_refl]
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Ideal.mul_iSup]
    refine iSup_le fun j => le_iSup_of_le (max i j) ?_
    rw [pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono (hm (le_max_left ..)) _) (hm (le_max_right ..))

private theorem cancel_prefix_power {K : Type*} [CommRing K] {D : Set ℕ} (hl : IsLowerSet D)
    (x : D → K) (t : K) (n : ℕ)
    (hc : ∀ m (hm : ∀ i : Fin m, i.val ∈ D) (b : K),
      let f := fun i : Fin m => x ⟨i.val, hm i⟩
      t * b ∈ Jid f ^ n → b ∈ Jid f ^ n) (b : K)
    (hb : t * b ∈ Ideal.span (Set.range x) ^ n) : b ∈ Ideal.span (Set.range x) ^ n := by
  let L := {m : ℕ // ∀ i : Fin m, i.val ∈ D}
  have : Nonempty L := ⟨⟨0, fun i => i.elim0⟩⟩
  let I (m : L) := Jid (fun i : Fin m.val => x ⟨i.val, m.property i⟩)
  have hm : Monotone I := by
    intro i j hij
    apply Ideal.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨Fin.castLE hij k, rfl⟩
  have he : Ideal.span (Set.range x) = ⨆ m, I m := by
    apply le_antisymm (Ideal.span_le.mpr ?_) (iSup_le fun m => Ideal.span_mono ?_)
    · rintro _ ⟨k, rfl⟩
      let m : L := ⟨k.val+1, fun i => hl (Nat.le_of_lt_succ i.isLt) k.property⟩
      exact le_iSup I m (Ideal.subset_span ⟨⟨k.val, Nat.lt_succ_self _⟩, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      exact Set.mem_range_self _
  rw [he, pow_directed_union I hm] at hb ⊢
  have hd : Monotone (fun m => I m ^ n) := fun i j hij => Ideal.pow_right_mono (hm hij) _
  obtain ⟨m, h⟩ := (Submodule.mem_iSup_of_directed _ hd.directed_le).mp hb
  exact le_iSup (fun j => I j ^ n) m (hc m.val m.property b h)

private theorem quotient_torsionFree_of_prime_cancel {K : Type*} [CommRing K] (I : Ideal K)
    (hc : ∀ p : Nat.Primes, ∀ b : K, (p.val : K) * b ∈ I → b ∈ I) :
    IsAddTorsionFree (K ⧸ I) := by
  have hp (p : Nat.Primes) : IsSMulRegular (K ⧸ I) p.val := by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr (hc p b _)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_mul, map_natCast, nsmul_eq_mul] using hx
  have : HasUniqueDiv (K ⧸ I) := hasUniqueDiv_iff_isSMulRegular.mpr (induction_on_primes
    (motive := fun m => m ≠ 0 → IsSMulRegular (K ⧸ I) m) (by simp)
    (fun _ x y hxy => by simpa only [one_smul] using hxy)
    (fun p m hprime ih hpm x y hxy => ih (right_ne_zero_of_mul hpm)
      (hp ⟨p, hprime⟩ (by simpa only [mul_smul] using hxy))))
  infer_instance

private theorem ordinary_setup (V : Setup P R) (r : ℕ) :
    IsAddTorsionFree ((trunc (CommAlgCat.of P P) 1) ⧸ (RingHom.ker V.reducedEpsilon) ^ r) := by
  let K := trunc (CommAlgCat.of P P) 1
  let x := fun i => algebraMap P K (V.x i)
  have hJ : RingHom.ker V.reducedEpsilon = Ideal.span (Set.range x) := by
    rw [← V.map_J_eq_ker_reducedEpsilon, Presentation.J, ← V.generates, Ideal.map_span,
      ← Set.range_comp]
    rfl
  rw [hJ]
  apply quotient_torsionFree_of_prime_cancel
  intro p
  apply cancel_prefix_power V.lower x (p.val : K) r
  intro m hm
  let f := fun i : Fin m => x ⟨i.val, hm i⟩
  have : Module.Flat ℤ K := special_coefficient_flat V
  have hp : IsRegular (p.val : K) := isLeftRegular_iff_isRegular.mp (by
    have h := Module.Flat.isSMulRegular_of_isRegular (M := K)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℤ) ≠ 0))
    simpa only [IsLeftRegular, IsSMulRegular, zsmul_eq_mul, Int.cast_natCast] using h)
  exact cancel_regular_power f (V.koszul_mod_h m hm) _ (fun _ =>
    PrimePowerPresentation.cancel_mod_span hp f (V.koszul_mod_h_prime p m hm).isH1Regular) r

/-- Flatness passes up one stage of the filtration from the quotient and the graded piece. -/
private theorem flat_quotient_step {B K : Type*} [CommRing B] [CommRing K] [Algebra B K]
    (I J : Ideal K) (hJI : J ≤ I) [Module.Flat B (K ⧸ I)]
    [Module.Flat B (I ⧸ Submodule.comap I.subtype J)] : Module.Flat B (K ⧸ J) := by
  let i := (Submodule.comap I.subtype J).mapQ J I.subtype (fun _ hx => hx)
  let g := Submodule.factor hJI
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot]
    change (Submodule.mapQ _ _ I.subtype _).ker = ⊥
    rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]
  have hex : Function.Exact i g := by
    rw [LinearMap.exact_iff]
    change (Submodule.mapQ _ _ LinearMap.id _).ker = (Submodule.mapQ _ _ I.subtype _).range
    rw [Submodule.ker_mapQ, Submodule.range_mapQ, Submodule.range_subtype]
    simp
  exact flat_of_flat_of_flat (i.restrictScalars B) (g.restrictScalars B) hi hex
    (Submodule.factor_surjective hJI)

private theorem flat_regular_powers {B K : Type*} [CommRing B] [CommRing K] [Algebra B K]
    {m : ℕ} (f : Fin m → K) (hf : Koszul.IsKoszulRegular f)
    [Module.Flat B (K ⧸ Jid f)] (r : ℕ) : Module.Flat B (K ⧸ Jid f ^ r) := by
  have hq := Koszul.isQuasiRegular_of_isH1RegularOn
    ((Koszul.isH1RegularOn_self_iff f).mpr hf.isH1Regular)
  have hbij := bijective_associatedGradedMap_of_isQuasiRegular f hq
  have hpow (n : ℕ) : JpowM K f n = Jid f ^ n := by
    rw [JpowM, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [← hpow r]
  induction r with
  | zero => rw [hpow, pow_zero, Ideal.one_eq_top]; infer_instance
  | succ r ih =>
    have : Module.Free (qrRbar f) (Tcomp K f r) := free_Tcomp f hbij r
    have ht := Module.Flat.trans B (qrRbar f) (Tcomp K f r)
    change Module.Flat B ((JpowM K f r) ⧸ Submodule.comap (JpowM K f r).subtype (JpowM K f (r+1))) at ht
    apply flat_quotient_step (JpowM K f r)
    rw [hpow, hpow]
    exact Ideal.pow_le_pow_right (Nat.le_succ r)

private theorem flat_quotient_from_stalks {B K : Type*} [CommRing B] [CommRing K] [Algebra B K]
    (I : Ideal K) (hs : ∀ (m : Ideal K) [m.IsMaximal],
      Module.Flat B (Localization.AtPrime m ⧸ I.map (algebraMap K (Localization.AtPrime m)))) :
    Module.Flat B (K ⧸ I) := by
  let N (m : Ideal K) [m.IsMaximal] :=
    Localization.AtPrime m ⧸ I.localized' (Localization.AtPrime m) m.primeCompl
      (Algebra.linearMap K (Localization.AtPrime m))
  apply Module.flat_of_isLocalized_maximal K (K ⧸ I) N
    (fun m hm => I.toLocalizedQuotient' (Localization.AtPrime m) m.primeCompl
      (Algebra.linearMap K (Localization.AtPrime m)))
  intro m hm
  have he : I.localized' (Localization.AtPrime m) m.primeCompl (Algebra.linearMap K _) =
      I.map (algebraMap K (Localization.AtPrime m)) := by
    rw [Submodule.localized'_eq_span]
    rfl
  change Module.Flat B (_ ⧸ _)
  rw [he]
  exact hs m

private theorem local_flat_powers (V : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (r : ℕ) :
    Module.Flat S (P ⧸ V.J ^ r) := by
  apply flat_quotient_from_stalks
  intro m hm
  let K := Localization.AtPrime m
  rw [Ideal.map_pow]
  by_cases hJ : V.J ≤ m
  · obtain ⟨g, hg, xs, hxs, hreg⟩ := polynomial_local_equations V poly ⟨m, inferInstance⟩ hJ
    let L := Localization.Away g
    have hg' : Submonoid.powers g ≤ m.primeCompl := Submonoid.powers_le.mpr hg
    let : Algebra L K := IsLocalization.localizationAlgebraOfSubmonoidLe L K _ _ hg'
    let : IsScalarTower P L K := IsLocalization.localization_isScalarTower_of_submonoid_le L K _ _ hg'
    have : IsLocalization (m.primeCompl.map (algebraMap P L)) K :=
      IsLocalization.isLocalization_of_submonoid_le L K _ _ hg'
    have : Module.Flat L K := IsLocalization.flat K (m.primeCompl.map (algebraMap P L))
    let f := fun i : Fin xs.length => xs.get i
    have hf : Koszul.IsKoszulRegular f := by
      apply (Koszul.isKoszulRegularOn_self_iff f).mp
      apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := L)).1
      simpa only [f, List.ofFn_get] using hreg.1
    let f' := fun i => algebraMap L K (f i)
    have hf' : Koszul.IsKoszulRegular f' := Koszul.isKoszulRegular_map_of_flat f hf
    have he : Jid f' = V.J.map (algebraMap P K) := by
      rw [Jid, show Set.range f' = (algebraMap L K) '' Set.range f from Set.range_comp ..,
        ← Ideal.map_span, show Ideal.span (Set.range f) = Ideal.ofList xs by
          exact (congrArg Ideal.span (Set.ext (List.mem_ofFn' f))).symm.trans
            (congrArg Ideal.ofList (List.ofFn_get xs)), hxs, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    have : Algebra.Smooth S R := V.smooth
    have : Module.Flat S (P ⧸ V.J) := Module.Flat.of_linearEquiv
      (Ideal.quotientKerAlgEquivOfSurjective V.onto).toLinearEquiv
    have : Module.Flat (P ⧸ V.J) ((P ⧸ V.J) ⊗[P] K) := Module.Flat.baseChange P _ K
    have : Module.Flat (P ⧸ V.J) (K ⧸ V.J.map (algebraMap P K)) := Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor K V.J).toLinearEquiv
    have : IsScalarTower S (P ⧸ V.J) (K ⧸ V.J.map (algebraMap P K)) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        change Ideal.Quotient.mk _ (algebraMap S K x) = _
        rw [IsScalarTower.algebraMap_apply S P K]
        rfl
    have hflat : Module.Flat S (K ⧸ V.J.map (algebraMap P K)) :=
      Module.Flat.trans S (P ⧸ V.J) _
    rw [← he] at hflat ⊢
    exact flat_regular_powers f' hf' r
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le _ hJ, Ideal.top_pow]
    infer_instance

private theorem flat_specialization (K : Type*) [CommRing K] [Algebra S K] [Module.Flat S K] :
    Module.Flat ℤ (K ⧸ level (algebraMap S K h) 1) := by
  let I : Ideal S := Ideal.span {h}
  have he : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    dsimp only [I, h]; rw [map_one]
  let e := (Ideal.quotEquivOfEq he).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : Module.Flat ℤ (S ⧸ I) := Module.Flat.of_linearEquiv e.toIntAlgEquiv.toLinearEquiv
  have : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] K) := Module.Flat.baseChange S _ K
  have : Module.Flat ℤ ((S ⧸ I) ⊗[S] K) := Module.Flat.trans ℤ (S ⧸ I) _
  have he' : level (algebraMap S K h) 1 = I.map (algebraMap S K) := by
    simp only [level, pow_one, I, Ideal.map_span, Set.image_singleton]
  let e' := (Ideal.quotEquivOfEq he').trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor K I).toRingEquiv
  exact Module.Flat.of_linearEquiv e'.toIntAlgEquiv.toLinearEquiv

private theorem ordinary_polynomial (V : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (r : ℕ) :
    IsAddTorsionFree ((trunc (CommAlgCat.of P P) 1) ⧸ (RingHom.ker V.reducedEpsilon) ^ r) := by
  let H := level (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1
  let K := P ⧸ V.J ^ r
  have : Module.Flat S K := local_flat_powers V poly r
  have : Module.Flat ℤ (K ⧸ level (algebraMap S K h) 1) := flat_specialization K
  have hH : H.map (Ideal.Quotient.mk (V.J ^ r)) = level (algebraMap S K h) 1 := by
    simp only [H, level, pow_one, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton]
    rfl
  let e' := (DoubleQuot.quotQuotEquivComm H (V.J ^ r)).trans (Ideal.quotEquivOfEq hH)
  rw [← V.map_J_eq_ker_reducedEpsilon, ← Ideal.map_pow]
  have := Module.Flat.of_linearEquiv e'.toIntAlgEquiv.toLinearEquiv
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (Module.Flat.isTorsionFree (R := ℤ)
    (M := (P ⧸ H) ⧸ (V.J ^ r).map (Ideal.Quotient.mk H)))
  exact inferInstanceAs (IsAddTorsionFree ((P ⧸ H) ⧸ (V.J ^ r).map (Ideal.Quotient.mk H)))

end

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. The additive group of P₀/J₀ʳ is torsion-free. -/
theorem OrderRing.ordinary_quotient_torsionFree (X : OrderRing U A) (r : ℕ) :
    IsAddTorsionFree ((trunc (CommAlgCat.of P P) 1) ⧸ (RingHom.ker U.reducedEpsilon) ^ r) := by
  cases X with
  | onD V | onB V => exact ordinary_setup V r
  | localD V poly | localB V poly => exact ordinary_polynomial U poly r

section

private theorem specialAug_surjective (V : Presentation P R) : Function.Surjective V.specialAug := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := V.onto y
  exact ⟨algebraMap P V.C x, RingHom.congr_fun V.specialAug_spec.1 x⟩

private theorem pdPoly_coeff_order (K : Type*) [CommRing K] (d q : ℕ) (b : PDPoly K d) :
    b ∈ (PDPoly.gamma K d).pdFiltration q ↔
      ∀ a : Fin d →₀ ℕ, a.degree < q → (PDPoly.basis K d).repr b a = 0 := by
  have e := congrArg (fun W : Submodule K (PDPoly K d) => b ∈ W)
    (PDPoly.pdFiltration_eq_span K d q)
  refine (Iff.of_eq e).trans ((PDPoly.basis K d).mem_span_image.trans
    (Finsupp.support_subset_iff.trans ?_))
  simp only [Set.mem_ofPred_eq, not_le]

/-- In divided polynomial coordinates, the filtration is saturated because membership
is the vanishing of the coefficients below the specified degree. -/
private theorem pdPoly_filtration_saturated (K : Type*) [CommRing K] [IsAddTorsionFree K]
    (d n k : ℕ) (hk : k ≠ 0) (b : PDPoly K d)
    (hb : k • b ∈ (PDPoly.gamma K d).pdFiltration n) :
    b ∈ (PDPoly.gamma K d).pdFiltration n := by
  apply (pdPoly_coeff_order K d n b).mpr
  intro a ha
  apply (nsmul_eq_zero_iff_right hk).mp
  simpa only [map_nsmul, Finsupp.smul_apply] using (pdPoly_coeff_order K d n _).mp hb a ha

private theorem pdPoly_component_regular (K : Type*) [CommRing K] [IsAddTorsionFree K]
    (d n k : ℕ) (hk : k ≠ 0) :
    let E := (PDPoly.gamma K d).pdFiltration
    IsSMulRegular ((E n) ⧸ Submodule.comap (E n).subtype (E (n+1))) k := by
  intro E
  let N := Submodule.comap (E n).subtype (E (n+1))
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨b, rfl⟩ := N.mkQ_surjective z
  have hm := (map_nsmul N.mkQ k b).trans hz
  have hb := (Submodule.Quotient.mk_eq_zero N).mp hm
  exact (Submodule.Quotient.mk_eq_zero N).mpr
    (show b.val ∈ E (n+1) from pdPoly_filtration_saturated K d (n+1) k hk b.val hb)

/-- Higher Tor vanishing for the coordinate augmentation after substituting the equations.
The lift of ℤ puts the two algebras in the same universe for the Koszul comparison. -/
private def equationsTorIndependent {K : Type u} [CommRing K] {d : ℕ} (x : Fin d → K) : Prop :=
  let Z := ULift.{u} ℤ
  let T := MvPolynomial (Fin d) Z
  let e : T →+* K := MvPolynomial.eval₂Hom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) x
  letI := e.toAlgebra
  RingTheory.TorIndependence.TorIndependent T (T ⧸ Ideal.span (Set.range (MvPolynomial.X : Fin d → T))) K

section

private theorem variablesKoszul (Z : Type*) [CommRing Z] [IsDomain Z] (d : ℕ) :
    Koszul.IsKoszulRegular (MvPolynomial.X : Fin d → MvPolynomial (Fin d) Z) := by
  let f := (MvPolynomial.X : Fin d → MvPolynomial (Fin d) Z)
  apply (Koszul.isKoszulRegularOn_self_iff f).mp
  apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := MvPolynomial (Fin d) Z)).1
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro j hj
  have hj' : j < d := by simpa only [List.length_ofFn] using hj
  let s := {i : Fin d | i.val < j}
  have he : Ideal.ofList ((List.ofFn f).take j) = Ideal.span (f '' s) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hj'.le]
    apply congrArg Ideal.span
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact ⟨Fin.castLE hj'.le i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact List.mem_ofFn.mpr ⟨⟨i.val, hi⟩, rfl⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, he, List.getElem_ofFn]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro b hb
  have hprime := MvPolynomial.span_X_image_isPrime (R := Z) s
  apply (hprime.mem_or_mem hb).resolve_left
  intro hm
  obtain ⟨i, hi, hpow⟩ := MvPolynomial.mem_ideal_span_X_image.mp hm
    (Finsupp.single ⟨j, hj'⟩ 1) (by simp [f, MvPolynomial.support_X])
  exact hpow (Finsupp.single_eq_of_ne (fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h)))

end

private theorem equationsTorIndependent_of_regular {K : Type u} [CommRing K] {d : ℕ}
    (x : Fin d → K) (hx : Koszul.IsKoszulRegular x) : equationsTorIndependent x := by
  let Z := ULift.{u} ℤ
  let T := MvPolynomial (Fin d) Z
  let e : T →+* K := MvPolynomial.eval₂Hom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) x
  let := e.toAlgebra
  let f : Fin d → T := MvPolynomial.X
  let I := Ideal.span (Set.range f)
  change RingTheory.TorIndependence.TorIndependent T (T ⧸ I) K
  apply Koszul.torIndependent_of_isKoszulRegular_map (C := T ⧸ I) («S» := K)
    Ideal.Quotient.mk_surjective f (variablesKoszul Z d) (Ideal.mk_ker (I := I))
  have he : (fun i => algebraMap T K (f i)) = x :=
    funext (fun i => MvPolynomial.eval₂Hom_X' _ _ i)
  exact he.symm ▸ hx

/-- The two sources of equation coordinates for the special PD envelope. A chosen
family gives Tor-independent finite prefixes on P₀. A local presentation gives
relatively regular equations on a principal open around each point of V(J). -/
private def dividedEquationCharts (V : Presentation P R) : Prop :=
  (let P₀ := trunc (CommAlgCat.of P P) 1
   ∃ (D : Set ℕ) (_ : IsLowerSet D) (x : D → P₀), Ideal.span (Set.range x) = RingHom.ker V.reducedEpsilon ∧
     ∀ d (hd : ∀ i : Fin d, i.val ∈ D), equationsTorIndependent (fun i : Fin d => x ⟨i.val, hd i⟩)) ∨
  ∀ (t : PrimeSpectrum P), V.J ≤ t.asIdeal → ∃ g ∉ t.asIdeal, ∃ xs : List (Localization.Away g),
    Ideal.ofList xs = V.J.map (algebraMap P (Localization.Away g)) ∧
    RelativelyRegular (Localization.Away g) xs ∧ equationsTorIndependent (fun i => xs.get i)

private theorem dividedEquationCharts_setup (W : Setup P R) : dividedEquationCharts W.toPresentation := by
  left
  let P₀ := trunc (CommAlgCat.of P P) 1
  let x := fun i => algebraMap P P₀ (W.x i)
  refine ⟨W.indices, W.lower, x, ?_, fun d hd => equationsTorIndependent_of_regular _ (W.koszul_mod_h d hd)⟩
  rw [← W.map_J_eq_ker_reducedEpsilon, Presentation.J, ← W.generates, Ideal.map_span, ← Set.range_comp]
  rfl

private theorem dividedEquationCharts_order (X : OrderRing U A) : dividedEquationCharts U := by
  cases X with
  | onB W | onD W => exact dividedEquationCharts_setup W
  | localB V poly | localD V poly =>
    right
    intro t ht
    obtain ⟨g, hg, xs, hxs, hreg⟩ := polynomial_local_equations U poly t ht
    refine ⟨g, hg, xs, hxs, hreg, equationsTorIndependent_of_regular _ ?_⟩
    apply (Koszul.isKoszulRegularOn_self_iff _).mp
    apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := Localization.Away g)).1
    simpa only [List.ofFn_get] using hreg.1

section

/-- Taking the coefficients of exact degree q identifies the graded piece. -/
private def pdPolyGradeCoeffs (K : Type*) [CommRing K] (d q : ℕ) :
    let E := (PDPoly.gamma K d).pdFiltration
    (E q ⧸ Submodule.comap (E q).subtype (E (q+1))) ≃+
      ({a : Fin d →₀ ℕ // a.degree = q} →₀ K) := by
  classical
  intro E
  let T := {a : Fin d →₀ ℕ | a.degree = q}
  let b := PDPoly.basis K d
  let c : E q →ₗ[K] (T →₀ K) :=
    (Finsupp.lsubtypeDomain T).comp
      (b.repr.toLinearMap.comp ((E q).restrictScalars K).subtype)
  have hc (x : E q) (a : T) : c x a = b.repr (x : PDPoly K d) a := rfl
  have hs : Function.Surjective c := by
    intro v
    let y := b.repr.symm v.extendDomain
    have hy : y ∈ E q := (pdPoly_coeff_order ..).mpr fun a ha => by
      rw [show (PDPoly.basis K d).repr y = v.extendDomain from b.repr.apply_symm_apply _]
      exact Finsupp.notMem_support_iff.mp fun hm =>
        (Nat.ne_of_lt ha) (Finsupp.support_extendDomain_subset v hm)
    refine ⟨⟨y, hy⟩, ?_⟩
    change Finsupp.subtypeDomain (fun a => a ∈ T) (b.repr y) = v
    rw [show b.repr y = v.extendDomain from b.repr.apply_symm_apply _,
      Finsupp.subtypeDomain_extendDomain]
  let N := Submodule.comap (E q).subtype (E (q+1))
  have hk : N.restrictScalars K = c.ker := by
    ext x
    change (x : PDPoly K d) ∈ E (q+1) ↔ c x = 0
    rw [pdPoly_coeff_order]
    constructor
    · intro h
      exact Finsupp.ext fun a => (hc x a).trans (h a (a.property ▸ Nat.lt_succ_self _))
    · intro h a ha
      by_cases he : a.degree = q
      · exact (hc x ⟨a, he⟩).symm.trans (DFunLike.congr_fun h ⟨a, he⟩)
      · exact (pdPoly_coeff_order ..).mp x.property a (by omega)
  exact ((Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective c hs)).toAddEquiv

/-- A homogeneous vector uses only the finite union of the supports of its monomials. -/
private theorem finiteCoordinates {ι K G : Type*} [CommRing K] [AddCommGroup G] (q : ℕ)
    (e : ({a : ι →₀ ℕ // a.degree = q} →₀ K) ≃+ G) (z : G) :
    ∃ d : ℕ, let E := (PDPoly.gamma K d).pdFiltration
             ∃ i : (E q ⧸ Submodule.comap (E q).subtype (E (q+1))) →+ G,
               Function.Injective i ∧ z ∈ i.range := by
  classical
  let w := e.symm z
  let s := w.support.biUnion fun a => a.val.support
  let j : Fin s.card ↪ ι := (s.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  let k : {a : Fin s.card →₀ ℕ // a.degree = q} ↪ {a : ι →₀ ℕ // a.degree = q} :=
    ⟨fun a => ⟨a.val.mapDomain j, (Finsupp.degree_mapDomain _ _).trans a.property⟩,
      fun a b h => Subtype.ext (Finsupp.mapDomain_injective j.injective (congrArg Subtype.val h))⟩
  let l := Finsupp.lmapDomain K K k
  have h : w ∈ Set.range l := by
    apply (Finsupp.mem_range_mapDomain_iff _ k.injective _).mpr
    intro a ha
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    apply ha
    have hs : (a.val.support : Set ι) ⊆ Set.range j := by
      intro v hv
      let i : s := ⟨v, Finset.mem_biUnion.mpr ⟨a, hmem, hv⟩⟩
      exact ⟨s.equivFin i, congrArg Subtype.val (s.equivFin.symm_apply_apply i)⟩
    obtain ⟨b, hb⟩ := (Finsupp.mem_range_embDomain_iff j _).mpr hs
    rw [Finsupp.embDomain_eq_mapDomain] at hb
    exact ⟨⟨b, (Finsupp.degree_mapDomain j b).symm.trans ((congrArg Finsupp.degree hb).trans a.property)⟩,
      Subtype.ext hb⟩
  let c := pdPolyGradeCoeffs K s.card q
  refine ⟨s.card, e.toAddMonoidHom.comp (l.toAddMonoidHom.comp c.toAddMonoidHom),
    e.injective.comp ((Finsupp.mapDomain_injective k.injective).comp c.injective), ?_⟩
  obtain ⟨b, hb⟩ := h
  exact ⟨c.symm b, (congrArg (fun x => e (l x)) (c.apply_symm_apply b)).trans
    ((congrArg e hb).trans (e.apply_symm_apply z))⟩

end

section

variable {L ι : Type*} [CommRing L] {I : Ideal L} (δ : DividedPowers I) (x : ι → I)

private def dividedMonomial (a : ι →₀ ℕ) : L :=
  a.prod fun i n => δ.dpow n (x i)

private theorem dividedMonomial_mem {q : ℕ} {a : ι →₀ ℕ} (ha : q ≤ a.degree) :
    dividedMonomial δ x a ∈ δ.pdFiltration q := by
  apply δ.prod_dpow_mem_pdFiltration (fun i _ => (x i).property)
  simpa only [Finsupp.degree_apply, Finsupp.sum] using ha

private theorem dividedMonomial_mul (a b : ι →₀ ℕ) :
    ∃ c : L, dividedMonomial δ x a * dividedMonomial δ x b =
      c * dividedMonomial δ x (a+b) := by
  classical
  let s := a.support ∪ b.support
  have hm (v : ι →₀ ℕ) (hv : v.support ⊆ s) : dividedMonomial δ x v =
      ∏ i ∈ s, δ.dpow (v i) (x i) :=
    v.prod_of_support_subset hv _ (fun i _ => δ.dpow_zero (x i).property)
  refine ⟨∏ i ∈ s, ((a i + b i).choose (a i) : L), ?_⟩
  rw [hm a Finset.subset_union_left, hm b Finset.subset_union_right, hm _ Finsupp.support_add,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => δ.mul_dpow (x i).property

private theorem dividedWord_monomial (l : List (ℕ × L))
    (hl : ∀ p ∈ l, ∃ i m, m ≠ 0 ∧ p.2 = δ.dpow m (x i)) :
    ∃ (a : ι →₀ ℕ) (c : L), (l.map Prod.fst).sum ≤ a.degree ∧
      (l.map fun p => δ.dpow p.1 p.2).prod = c * dividedMonomial δ x a := by
  classical
  induction l with
  | nil => exact ⟨0, 1, Nat.zero_le _, (one_mul _).symm.trans (by simp [dividedMonomial])⟩
  | cons p l ih =>
    obtain ⟨i, m, hm, he⟩ := hl p List.mem_cons_self
    obtain ⟨a, c, hc, hv⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    let b := Finsupp.single i (p.1 * m)
    have hb : dividedMonomial δ x b = δ.dpow (p.1 * m) (x i) :=
      Finsupp.prod_single_index (δ.dpow_zero (x i).property)
    obtain ⟨k, hk⟩ := dividedMonomial_mul δ x b a
    refine ⟨b+a, (Nat.uniformBell p.1 m : L) * c * k, ?_, ?_⟩
    · simpa only [List.map_cons, List.sum_cons, map_add, b, Finsupp.degree_single] using
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)) hc
    · simp only [List.map_cons, List.prod_cons, he, δ.dpow_comp hm (x i).property, hv, ← hb]
      rw [mul_mul_mul_comm, hk, ← mul_assoc]

/-- The positive divided powers of the equations generate the augmentation ideal.
Their weighted products give the filtration in every degree. -/
private theorem filtration_span_dividedMonomials
    (hI : I = Ideal.span {y | ∃ i m, m ≠ 0 ∧ y = δ.dpow m (x i)}) (q : ℕ) :
    δ.pdFiltration q =
      Ideal.span (dividedMonomial δ x '' {a : ι →₀ ℕ | q ≤ a.degree}) := by
  refine le_antisymm ((δ.pdFiltration_le_iff_of_eq_span hI).mpr ?_) (Ideal.span_le.mpr ?_)
  · intro l hl hq
    obtain ⟨a, c, ha, hv⟩ := dividedWord_monomial δ x l hl
    exact hv ▸ Ideal.mul_mem_left _ c (Ideal.subset_span ⟨a, hq.trans ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    exact dividedMonomial_mem δ x ha

end

section

open Crystalline
variable {B L : Type u} [CommRing B] [CommRing L] {J : Ideal B}
  {hb : (botDPRing B).ideal.map (RingHom.id B) ≤ J}
  (D : DividedPowerEnvelope (botDPRing B) (RingHom.id B) J hb)
  {I : Ideal L} (δ : DividedPowers I)

private theorem envelopeLift (f : B →+* L) (hf : J.map f ≤ I) :
    ∃ g : D.object →+* L, g.comp D.algebraMap.toRingHom = f ∧
      D.object.dividedPowers.IsDPMorphism δ g := by
  let T := DividedPowerRing.of L I δ
  let d : DividedPowers.DPMorphism (botDPRing B).dividedPowers T.dividedPowers :=
    .mk' (f := f) (DividedPowers.IsDPMorphism.on_span _ _ (I := (botDPRing B).ideal)
      (show (botDPRing B).ideal = Ideal.span ∅ from Ideal.span_empty.symm)
      (fun _ hx => (Set.notMem_empty _ hx).elim) (fun _ hx => (Set.notMem_empty _ hx).elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) f hf
  have ht : IdealPair.Hom.comp t (IdealPair.Hom.ofRingHom (RingHom.id B) hb) =
      IdealPair.Hom.ofDPMorphism d := IdealPair.Hom.ext_toRingHom _ _ (RingHom.comp_id f)
  let lift := (D.homEquiv T d).symm ⟨t, ht⟩
  have he := congrArg Subtype.val ((D.homEquiv T d).apply_symm_apply ⟨t, ht⟩)
  exact ⟨lift.val.toRingHom, congrArg IdealPair.Hom.toRingHom
    ((D.homEquiv_apply T d lift).symm.trans he), lift.val.isDPMorphism⟩

private theorem envelopeLift_ext {g g' : D.object →+* L}
    (hg : D.object.dividedPowers.IsDPMorphism δ g)
    (hg' : D.object.dividedPowers.IsDPMorphism δ g')
    (he : g.comp D.algebraMap.toRingHom = g'.comp D.algebraMap.toRingHom) : g = g' := by
  let T := DividedPowerRing.of L I δ
  apply congrArg DividedPowers.DPMorphism.toRingHom (envelopeHom_ext D T (.mk' hg) (.mk' hg') _ he)
  apply DividedPowers.DPMorphism.ext
  funext a
  change g (D.structureMap.toRingHom a) = g' (D.structureMap.toRingHom a)
  rw [← D.algebraMap_comp]
  exact RingHom.congr_fun he a

/-- After localization the images of the equations still generate the distinguished PD ideal. -/
private theorem envelopeIdeal_span_dpow {ι : Type*} (x : ι → I) (g : D.object →+* L)
    (hg : D.object.dividedPowers.IsDPMorphism δ g) (hI : D.object.ideal.map g = I)
    (hx : J.map (g.comp D.algebraMap.toRingHom) ≤ Ideal.span (Set.range fun i => (x i : L))) :
    I = Ideal.span {y | ∃ i m, m ≠ 0 ∧ y = δ.dpow m (x i)} := by
  classical
  let H := DividedPowers.SubDPIdeal.span δ (Set.range fun i => (x i : L))
  have hH : H.carrier = Ideal.span {y | ∃ i m, m ≠ 0 ∧ y = δ.dpow m (x i)} := by
    rw [DividedPowers.SubDPIdeal.span_carrier_eq_dpow_span δ
      (show Set.range (fun i => (x i : L)) ⊆ I from Set.range_subset_iff.mpr fun i => (x i).property)]
    congr 1
    ext y
    constructor
    · rintro ⟨m, hm, _, ⟨i, rfl⟩, h⟩
      exact ⟨i, m, hm, h⟩
    · rintro ⟨i, m, hm, h⟩
      exact ⟨m, hm, x i, ⟨i, rfl⟩, h⟩
  rw [← hH]
  refine le_antisymm ?_ H.isSubideal
  have hc : J.map (g.comp D.algebraMap.toRingHom) ≤ H.carrier := hx.trans (Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    rw [hH]
    exact Ideal.subset_span ⟨i, 1, one_ne_zero, (δ.dpow_one (x i).property).symm⟩))
  obtain ⟨f, hf, hfδ⟩ := envelopeLift D (H.toIsSubDPIdeal.dividedPowers δ) _ hc
  have he : f = g := envelopeLift_ext D δ
    (by simpa only [RingHom.id_comp] using (H.toIsSubDPIdeal.isDPMorphism δ).comp _ hfδ) hg hf
  exact hI ▸ he ▸ hfδ.ideal_comp

end

section

variable {L ι : Type*} [CommRing L] {I : Ideal L} (δ : DividedPowers I) (x : ι → I)

/-- Divided monomials of exact degree span the quotient between successive orders.
Their only coefficient relations are computed by reduction modulo the augmentation ideal. -/
private def gradeCoordsOfIndependent (hI : I = Ideal.span {y | ∃ i m, m ≠ 0 ∧ y = δ.dpow m (x i)})
    (q : ℕ)
    (hi : ∀ (s : {a : ι →₀ ℕ // a.degree = q} →₀ L),
      s.sum (fun a c => c * dividedMonomial δ x a.val) ∈ δ.pdFiltration (q+1) →
      ∀ a, s a ∈ I) :
    let E := δ.pdFiltration
    ({a : ι →₀ ℕ // a.degree = q} →₀ L ⧸ I) ≃+
      (E q ⧸ Submodule.comap (E q).subtype (E (q+1))) := by
  classical
  intro E
  let H := {a : ι →₀ ℕ // a.degree = q}
  let b (a : H) : E q := ⟨dividedMonomial δ x a.val, dividedMonomial_mem δ x a.property.ge⟩
  let N := Submodule.comap (E q).subtype (E (q+1))
  let v := Finsupp.linearCombination L b
  let f := N.mkQ.comp v
  let g := Finsupp.mapRange.linearMap (α := H) I.mkQ
  have hf (s : H →₀ L) : (v s : L) = s.sum (fun a c => c * dividedMonomial δ x a.val) := by
    simp only [v, Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, smul_eq_mul, b]
  have hgs : Function.Surjective g := Finsupp.mapRange_surjective I.mkQ I.mkQ.map_zero I.mkQ_surjective
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := N.mkQ_surjective z
    let W := (LinearMap.range f).comap N.mkQ
    have hle : E q ≤ W.map (E q).subtype := by
      apply (filtration_span_dividedMonomials δ x hI q).le.trans
      apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      use ⟨dividedMonomial δ x a, dividedMonomial_mem δ x ha⟩
      refine ⟨?_, rfl⟩
      by_cases h : a.degree = q
      · use Finsupp.single (⟨a, h⟩ : H) 1
        exact congrArg N.mkQ (by simp only [v, Finsupp.linearCombination_single, one_smul]; rfl)
      · have hz : (⟨dividedMonomial δ x a, dividedMonomial_mem δ x ha⟩ : E q) ∈ N :=
          dividedMonomial_mem δ x (by change q ≤ a.degree at ha; omega)
        change N.mkQ _ ∈ LinearMap.range f
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hz]
        exact (LinearMap.range f).zero_mem
    obtain ⟨w, hw, he⟩ := hle y.property
    exact (Subtype.ext he : w = y) ▸ hw
  have hker : g.ker = f.ker := by
    ext s
    change g s = 0 ↔ N.mkQ (v s) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change g s = 0 ↔ (v s : L) ∈ E (q+1)
    rw [hf]
    constructor
    · intro hg
      apply Submodule.sum_mem
      intro a _
      have ha := (Submodule.Quotient.mk_eq_zero I).mp (DFunLike.congr_fun hg a)
      have hmem := Ideal.mul_mem_mul ha (b a).property
      rw [← δ.pdFiltration_one] at hmem
      exact (Nat.add_comm 1 q) ▸ δ.pdFiltration_mul_le 1 q hmem
    · intro hs
      exact Finsupp.ext fun a => (Submodule.Quotient.mk_eq_zero I).mpr (hi s hs a)
  exact ((g.quotKerEquivOfSurjective hgs).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hfs))).toAddEquiv

end

section

variable {C L F ι : Type*} [CommRing C] [CommRing L] [CommRing F]
  [Algebra ℚ F]
private def ordinaryMonomial (x : ι → F) (a : ι →₀ ℕ) : F := a.prod (fun i n => x i ^ n)

private def independentOrdinaryMonomials (J : Ideal F) (x : ι → F) (q : ℕ) : Prop :=
  ∀ (T : Finset {a : ι →₀ ℕ // a.degree = q}) (c : {a : ι →₀ ℕ // a.degree = q} → F),
    (∑ a ∈ T, c a * ordinaryMonomial x a.val) ∈ J ^ (q+1) → ∀ a ∈ T, c a ∈ J

private theorem rationalMonomial {I : Ideal C} (δ : DividedPowers I) (x : ι → I)
    (φ : C →+* F) (a : ι →₀ ℕ) :
    ∃ u : Fˣ, φ (dividedMonomial δ x a) = u * ordinaryMonomial (fun i => φ (x i)) a := by
  let t (i : ι) : Fˣ := ((IsUnit.map (algebraMap ℚ F) (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i)) : ((a i).factorial : ℚ) ≠ 0))).unit)⁻¹
  have ht (i : ι) : ↑(t i)⁻¹ = ((a i).factorial : F) := by
    simp only [t, inv_inv, IsUnit.unit_spec, map_natCast]
  use ∏ i ∈ a.support, t i
  simp only [dividedMonomial, ordinaryMonomial, Finsupp.prod, map_prod, Units.coe_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply (Units.inv_mul_eq_iff_eq_mul _).mp
  rw [ht, ← map_natCast φ, ← map_mul, δ.factorial_mul_dpow_eq_pow (x i).property, map_pow]

open scoped Classical in
/-- Clear the denominators of a homogeneous relation at the stalk. In the rational
ordinary graded piece the divided monomials differ from ordinary monomials by units,
so independence there detects every coefficient modulo the localized augmentation ideal. -/
private theorem localized_divided_independence {I : Ideal C} (δ : DividedPowers I)
    (x : ι → I) (M : Submonoid C) [Algebra C L] [IsLocalization M L]
    {J : Ideal F} (φ : C →+* F) (hφ : δ.IsDPMorphism (DividedPowers.RatAlgebra.dividedPowers J) φ)
    (detect : ∀ b, φ b ∈ J → algebraMap C L b ∈ I.map (algebraMap C L)) (q : ℕ)
    (hi : independentOrdinaryMonomials J (fun i => φ (x i)) q)
    (s : {a : ι →₀ ℕ // a.degree = q} →₀ L)
    (hs : s.sum (fun a c => c * algebraMap C L (dividedMonomial δ x a.val)) ∈
      (δ.pdFiltration (q+1)).map (algebraMap C L)) :
    ∀ a, s a ∈ I.map (algebraMap C L) := by
  classical
  let T := s.support
  obtain ⟨den, hden⟩ := IsLocalization.exist_integer_multiples M T s
  let coeff (a : {a : ι →₀ ℕ // a.degree = q}) :=
    if h : a ∈ T then (hden a h).choose else 0
  have hcoeff (a) (ha : a ∈ T) : algebraMap C L (coeff a) = algebraMap C L den * s a := by
    rw [show coeff a = (hden a ha).choose from dite_eq_left ha]
    exact (hden a ha).choose_spec.trans (Algebra.smul_def _ _)
  let y := ∑ a ∈ T, coeff a * dividedMonomial δ x a.val
  have hy : algebraMap C L y ∈ (δ.pdFiltration (q+1)).map (algebraMap C L) := by
    have he : algebraMap C L y = algebraMap C L den *
        s.sum (fun a c => c * algebraMap C L (dividedMonomial δ x a.val)) := by
      simp only [y, Finsupp.sum, map_sum, Finset.mul_sum, map_mul]
      exact Finset.sum_congr rfl fun a ha => by rw [hcoeff a ha, mul_assoc]
    exact he ▸ Ideal.mul_mem_left _ _ hs
  obtain ⟨v, hv, hvy⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M L _ y).mp hy
  choose u hu using (fun a : {a : ι →₀ ℕ // a.degree = q} => rationalMonomial δ x φ a.val)
  have hrel := hφ.map_pdFiltration_le (q+1) (Ideal.mem_map_of_mem φ hvy)
  rw [DividedPowers.pdFiltration_eq_pow] at hrel
  have he : φ (v * y) = ∑ a ∈ T, (φ (v * coeff a) * u a) *
      ordinaryMonomial (fun i => φ (x i)) a.val := by
    simp only [y, map_mul, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hu]; ring
  rw [he] at hrel
  intro a
  by_cases ha : a ∈ T
  · have hc := hi T _ hrel a ha
    have hc' := detect (v * coeff a) ((J.mul_unit_mem_iff_mem (u a).isUnit).mp hc)
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units L ⟨v, hv⟩),
      hcoeff a ha, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units L den)] at hc'
    exact hc'
  · rw [Finsupp.notMem_support_iff.mp ha]
    exact Ideal.zero_mem _

end

section

open Stacks.RingTheory.QuasiRegular

/-- A single finite Koszul-regular subfamily can test a homogeneous relation if it
contains the variables of its monomials and witnesses membership in the next ordinary power. -/
private theorem finite_test_independent {F ι : Type*} [CommRing F]
    (x : ι → F) (q : ℕ) (J : Ideal F)
    (test : ∀ (s : Finset ι) (b : F), b ∈ J ^ (q+1) →
      ∃ (d : ℕ) (j : Fin d ↪ ι), (s : Set ι) ⊆ Set.range j ∧
        Koszul.IsKoszulRegular (x ∘ j) ∧ b ∈ Jid (x ∘ j) ^ (q+1) ∧ Jid (x ∘ j) ≤ J) :
    independentOrdinaryMonomials J x q := by
  classical
  intro T c hrel k hk
  let s := T.biUnion (fun a => a.val.support)
  obtain ⟨d, j, hj, hreg, hb, hJ⟩ := test s _ hrel
  let f := x ∘ j
  let p (a : {a : ι →₀ ℕ // a.degree = q}) := a.val.comapDomain j (Set.injOn_of_injective j.injective)
  have hp (a) (ha : a ∈ T) : Finsupp.embDomain j (p a) = a.val :=
    Finsupp.embDomain_comapDomain fun i hi => hj (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
  have hd (a) (ha : a ∈ T) : qrMdeg (p a) = q := by
    rw [qrMdeg_eq_degree, ← Finsupp.degree_mapDomain j (p a), ← Finsupp.embDomain_eq_mapDomain,
      hp a ha, a.property]
  have hv (a) (ha : a ∈ T) : fpow f (p a) = ordinaryMonomial x a.val := by
    change (∏ i, x (j i) ^ (p a) i) = a.val.prod (fun i n => x i ^ n)
    rw [← hp a ha, Finsupp.prod_embDomain]
    exact ((p a).prod_fintype _ (fun _ => pow_zero _)).symm
  have hqr := Koszul.isQuasiRegular_of_isH1RegularOn
    ((Koszul.isH1RegularOn_self_iff f).mpr hreg.isH1Regular)
  have hinj := (Stacks.RingTheory.RegularIdealSheaf.bijective_associatedGradedMap_iff f).mp
    (bijective_associatedGradedMap_of_isQuasiRegular f hqr)
  have hr : ∑ a ∈ T, fpow f (p a) • c a ∈ JpowM F f (q+1) := by
    simp only [JpowM, smul_eq_mul, Ideal.mul_top]
    rwa [Finset.sum_congr rfl fun i hi => (congrArg (· * c i) (hv i hi)).trans (mul_comm _ _)]
  apply hJ
  have h := mem_of_sum_fpow_smul_mem_of_unique hinj.injective q T p c hd hr k hk (by
    intro a ha h
    exact Subtype.ext ((hp a ha).symm.trans ((congrArg (Finsupp.embDomain j) h).trans (hp k hk))))
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using h

end

section

open Koszul CategoryTheory CategoryTheory.Limits

/-- Read the chain comparison of `Koszul.isKoszulRegularOn_of_isKoszulRegular_map`
in the reverse direction, using that restriction of scalars detects zero homology. -/
private theorem regularMapOfRegularOn {T K : Type u} [CommRing T] [CommRing K] [Algebra T K]
    {r : ℕ} (f : Fin r → T) (h : IsKoszulRegularOn f K) :
    IsKoszulRegular (fun i => algebraMap T K (f i)) := by
  classical
  choose β hβ using fun n => KoszulC.extPow_baseChange_natEquiv (R := T) («S» := K) (r := r) n
  let F := ModuleCat.restrictScalars (algebraMap T K)
  let D := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (seqComplex (fun i => algebraMap T K (f i)))
  let e : seqComplexTensor f K ≅ D :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => ((TensorProduct.comm T _ K).trans ((β n).restrictScalars T)).toModuleIso)
      (by
        intro i j hij
        obtain rfl : j + 1 = i := hij
        change _ ≫ F.map ((seqComplex (fun k => algebraMap T K (f k))).d (j + 1) j) = _
        rw [seqComplex_d, seqComplexTensor_d]
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro x s
        symm
        change β j (s ⊗ₜ[T] Koszul.d (seqDual f) j x) =
          Koszul.d (seqDual (fun k => algebraMap T K (f k))) j (β (j + 1) (s ⊗ₜ[T] x))
        have ht {n : ℕ} (y : ⋀[T]^n (Fin r → T)) : s ⊗ₜ[T] y = s • (1 ⊗ₜ[T] y) := by
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [ht, ht, map_smul, map_smul, map_smul, KoszulC.d_baseChange_comm f β hβ])
  intro i hi
  have hz := (h i hi).of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso e).symm
  have hz' := hz.of_iso (((seqComplex (fun k => algebraMap T K (f k))).sc i).mapHomologyIso F).symm
  have hs := ModuleCat.isZero_iff_subsingleton.mp hz'
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

/-- The Koszul resolution of the coordinate origin computes the higher Tor groups
of an equation chart. Vanishing gives Koszul-regularity after substitution. -/
private theorem regularOfEquationsTor {K : Type u} [CommRing K] {d : ℕ}
    (x : Fin d → K) (hx : equationsTorIndependent x) : IsKoszulRegular x := by
  let Z := ULift.{u} ℤ
  let T := MvPolynomial (Fin d) Z
  let e : T →+* K := MvPolynomial.eval₂Hom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom) x
  let := e.toAlgebra
  let f : Fin d → T := MvPolynomial.X
  let I := Ideal.span (Set.range f)
  change RingTheory.TorIndependence.TorIndependent T (T ⧸ I) K at hx
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor] at hx
  have hf : IsKoszulRegularOn f K := (isKoszulRegularOn_iff_isZero_tor f (variablesKoszul Z d) K).mpr
    (fun i hi => (hx i (Nat.pos_of_ne_zero hi)).of_iso
      ((((Tor_iso_Tor' T i).app (ModuleCat.of T (T ⧸ I))).app (ModuleCat.of T K)).symm))
  have he : (fun i => algebraMap T K (f i)) = x := funext fun i => MvPolynomial.eval₂Hom_X' _ _ i
  exact he ▸ regularMapOfRegularOn f hf

end

section

open Stacks.RingTheory.QuasiRegular

/-- A finite relation and its membership in the next ideal power are both witnessed
in one finite prefix, including for an unbounded list of equations. -/
private theorem prefix_independent {K : Type*} [CommRing K] {D : Set ℕ} (hl : IsLowerSet D)
    (x : D → K) (hx : ∀ d (hd : ∀ i : Fin d, i.val ∈ D),
      Koszul.IsKoszulRegular (fun i => x ⟨i.val, hd i⟩)) (q : ℕ) :
    independentOrdinaryMonomials (Ideal.span (Set.range x)) x q := by
  classical
  apply finite_test_independent
  intro s b hb
  let Λ := {d : ℕ // ∀ i : Fin d, i.val ∈ D}
  have : Nonempty Λ := ⟨⟨0, fun i => i.elim0⟩⟩
  let j (d : Λ) : Fin d.val ↪ D := ⟨fun i => ⟨i.val, d.property i⟩, fun _ _ h => Fin.ext (congrArg Subtype.val h)⟩
  let I (d : Λ) := Jid (x ∘ j d)
  have hmono : Monotone I := by
    intro d e hde
    apply Ideal.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hde i, rfl⟩
  have hi (d : Λ) : I d ≤ Ideal.span (Set.range x) :=
    Ideal.span_mono (Set.range_comp_subset_range ..)
  have hsup : Ideal.span (Set.range x) = ⨆ d, I d := by
    apply le_antisymm (Ideal.span_le.mpr ?_) (iSup_le hi)
    rintro _ ⟨k, rfl⟩
    let d : Λ := ⟨k.val+1, fun i => hl (Nat.le_of_lt_succ i.isLt) k.property⟩
    exact le_iSup I d (Ideal.subset_span ⟨⟨k.val, Nat.lt_succ_self _⟩, rfl⟩)
  rw [hsup, pow_directed_union I hmono] at hb
  have hmono' : Monotone (fun d => I d ^ (q+1)) := fun _ _ h => Ideal.pow_right_mono (hmono h) _
  obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed _ hmono'.directed_le).mp hb
  let bound (k : D) : Λ := ⟨k.val+1, fun i => hl (Nat.le_of_lt_succ i.isLt) k.property⟩
  let e := (insert d (s.image bound)).max' (Finset.insert_nonempty ..)
  have hde : d ≤ e := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  refine ⟨e.val, j e, ?_, hx _ _, Ideal.pow_right_mono (hmono hde) _ hd, hi e⟩
  intro k hk
  have hbnd : bound k ≤ e := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
  exact ⟨⟨k.val, show k.val+1 ≤ e.val from hbnd⟩, rfl⟩

end

section

open Crystalline

private def coveredByCoordinates (K : Type*) [CommRing K] {L : Type*} [CommRing L]
    (I J : Ideal L) (q : ℕ) : Prop :=
  ∀ z : I ⧸ Submodule.comap I.subtype J,
    ∃ d : ℕ, let E := (PDPoly.gamma K d).pdFiltration
             ∃ i : (E q ⧸ Submodule.comap (E q).subtype (E (q+1))) →+
               (I ⧸ Submodule.comap I.subtype J), Function.Injective i ∧ z ∈ i.range

/-- The rational ordinary associated graded detects relations among the integral
divided monomials. The envelope universal property supplies their spanning property. -/
private theorem local_coordinate_comparison {ι : Type*} {F : Type u} [CommRing F] [Algebra ℚ F]
    (V : Presentation P R) (m : Ideal V.C) [m.IsPrime] (n : ℕ)
    (w : ι → RingHom.ker V.reducedEpsilon)
    (f : trunc (CommAlgCat.of P P) 1 →+* F) (J : Ideal F)
    (hf : (RingHom.ker V.reducedEpsilon).map f ≤ J)
    (span : let a := (algebraMap V.C (Localization.AtPrime m)).comp V.specialEnvelope.algebraMap.toRingHom
      (RingHom.ker V.reducedEpsilon).map a ≤ Ideal.span (Set.range (fun i => a (w i).val)))
    (detect : ∀ b, f b ∈ J → algebraMap V.C (Localization.AtPrime m) (V.specialEnvelope.algebraMap.toRingHom b) ∈
      V.specialEnvelope.object.ideal.map (algebraMap V.C (Localization.AtPrime m)))
    (hind : independentOrdinaryMonomials J (fun i => f (w i)) (n+1)) :
    let g := algebraMap V.C (Localization.AtPrime m)
    coveredByCoordinates (_ ⧸ V.specialEnvelope.object.ideal.map g)
      ((V.barOrder (n+1)).map g) ((V.barOrder (n+2)).map g) (n+1) := by
  classical
  let L := Localization.AtPrime m
  let env := V.specialEnvelope
  let I : Ideal V.C := env.object.ideal
  let c : trunc (CommAlgCat.of P P) 1 →+* V.C := env.algebraMap.toRingHom
  let g := algebraMap V.C L
  let δ : DividedPowers I := env.object.dividedPowers
  have hflat : g.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L m.primeCompl)
  obtain ⟨δL, hg⟩ :=
    DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat
      env.object g (Or.inr (Or.inr hflat))
  let y (i : ι) : I := ⟨c (w i).val, env.algebraMap.ideal_comp (Ideal.mem_map_of_mem _
    (V.map_J_eq_ker_reducedEpsilon.symm ▸ (w i).property))⟩
  let x (i : ι) : I.map g := ⟨g (y i).val, Ideal.mem_map_of_mem _ (y i).property⟩
  have hx := envelopeIdeal_span_dpow env δL x g hg rfl (by
    apply (Ideal.map_mono V.map_J_eq_ker_reducedEpsilon.le).trans
    exact span)
  let δF := DividedPowers.RatAlgebra.dividedPowers J
  obtain ⟨φ, hφc, hφ⟩ := envelopeLift env δF f (V.map_J_eq_ker_reducedEpsilon.symm ▸ hf)
  have hd (b : V.C) (hb : φ b ∈ J) : g b ∈ I.map g := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (V.specialAug b)
    obtain ⟨t, ht⟩ := V.onto r
    let u' := algebraMap P (trunc (CommAlgCat.of P P) 1) t
    have ht' : b - c u' ∈ I := by
      rw [show I = RingHom.ker V.specialAug from V.ker_specialAug.symm, RingHom.mem_ker, map_sub,
        sub_eq_zero]
      exact hr.symm.trans ((congrArg (Ideal.Quotient.mk _) ht).symm.trans
        (RingHom.congr_fun V.specialAug_spec.1 t).symm)
    have he := hφ.ideal_comp (Ideal.mem_map_of_mem φ ht')
    let φ' : V.C →+* F := φ
    rw [show φ (b - c u') = φ b - φ (c u') from map_sub φ' b (c u')] at he
    have hu : f u' ∈ J := (RingHom.congr_fun hφc u') ▸ ((J.sub_mem_iff_right hb).mp he)
    have ht'' := Ideal.mem_map_of_mem g ht'
    rw [map_sub] at ht''
    exact ((I.map g).sub_mem_iff_left (detect u' hu)).mp ht''
  have hF : (fun i => φ (y i).val) = (fun i => f (w i)) := funext (fun i => RingHom.congr_fun hφc (w i))
  have hlevels (r : ℕ) : (V.barOrder r).map g = δL.pdFiltration r := hg.map_pdFiltration_eq rfl r
  have hm (a : ι →₀ ℕ) : g (dividedMonomial δ y a) = dividedMonomial δL x a := by
    simp only [dividedMonomial, Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => hg.map_dpow (y i).property
  have hi := localized_divided_independence δ y m.primeCompl φ hφ hd (n+1) (hF ▸ hind)
  have hi' (s : {a : ι →₀ ℕ // a.degree = n+1} →₀ L)
      (hs : s.sum (fun a c => c * dividedMonomial δL x a.val) ∈ δL.pdFiltration (n+2)) := hi s (by
    change s.sum (fun a c => c * g (dividedMonomial δ y a.val)) ∈ (V.barOrder (n+2)).map g
    simpa only [hm, hlevels] using hs)
  let e := gradeCoordsOfIndependent δL x hx (n+1) hi'
  change coveredByCoordinates (L ⧸ I.map g) ((V.barOrder (n+1)).map g) ((V.barOrder (n+2)).map g) (n+1)
  rw [hlevels, hlevels]
  exact finiteCoordinates (n+1) e

end

section
private theorem rational_ideal_contraction {B : Type*} [CommRing B] (I : Ideal B)
    [Module.Flat ℤ (B ⧸ I)] (b : B) :
    let f : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
    f b ∈ I.map f → b ∈ I := by
  intro f hb
  let q := Ideal.Quotient.mk I
  let r := (rationalMap q).toRingHom
  have hle : I.map f ≤ RingHom.ker r := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    exact RingHom.mem_ker.mpr ((rationalMap_includeRight q y).trans (by
      rw [show q y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]))
  have hz := (rationalMap_includeRight q b).symm.trans (RingHom.mem_ker.mp (hle hb))
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff _
    (Module.Flat.tensorProduct_mk_injective ℤ (B ⧸ I) ℚ)).mp hz)

private theorem specialAugQuotient_flat (V : Presentation P R) :
    Module.Flat ℤ ((trunc (CommAlgCat.of P P) 1) ⧸ RingHom.ker V.reducedEpsilon) := by
  have : Algebra.Smooth S R := V.smooth
  have := flat_specialization R
  have hs : Function.Surjective V.reducedEpsilon := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := V.onto r
    exact ⟨algebraMap P (trunc (CommAlgCat.of P P) 1) p, rfl⟩
  exact Module.Flat.of_linearEquiv (RingHom.quotientKerEquivOfSurjective hs).toIntAlgEquiv.toLinearEquiv

private theorem prefix_coordinate_comparison (V : Presentation P R) (m : Ideal V.C) [m.IsPrime]
    (n : ℕ) (D : Set ℕ) (hl : IsLowerSet D) (x : D → trunc (CommAlgCat.of P P) 1)
    (hx : Ideal.span (Set.range x) = RingHom.ker V.reducedEpsilon)
    (hr : ∀ d (hd : ∀ i : Fin d, i.val ∈ D), equationsTorIndependent (fun i => x ⟨i.val, hd i⟩)) :
    let g := algebraMap V.C (Localization.AtPrime m)
    coveredByCoordinates (_ ⧸ V.specialEnvelope.object.ideal.map g)
      ((V.barOrder (n+1)).map g) ((V.barOrder (n+2)).map g) (n+1) := by
  let B := trunc (CommAlgCat.of P P) 1
  let F := ℚ ⊗[ℤ] B
  let J := RingHom.ker V.reducedEpsilon
  let w (i : D) : J := ⟨x i, hx.le (Ideal.subset_span ⟨i, rfl⟩)⟩
  let f : B →+* F := Algebra.TensorProduct.includeRight.toRingHom
  let : Algebra B F := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid B (Submonoid.pos ℤ)
  have : IsLocalization M F := IsLocalization.tensorRight _ _
  have : Module.Flat B F := IsLocalization.flat F M
  have : Module.Flat ℤ (B ⧸ J) := specialAugQuotient_flat V
  apply local_coordinate_comparison V m n w f (J.map f) le_rfl
  · intro a
    let a' : B →+* Localization.AtPrime m := a
    change J.map a' ≤ Ideal.span (Set.range (a' ∘ x))
    exact (Ideal.map_mono hx.ge).trans (by rw [Ideal.map_span, Set.range_comp])
  · intro b hb
    exact Ideal.mem_map_of_mem _ (V.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _
      (V.map_J_eq_ker_reducedEpsilon.symm ▸ rational_ideal_contraction J b hb)))
  · have he : J.map f = Ideal.span (Set.range (fun i => f (x i))) := by
      change (RingHom.ker V.reducedEpsilon).map f = _
      rw [← hx, Ideal.map_span, ← Set.range_comp]
      rfl
    rw [he]
    apply prefix_independent hl (fun i => f (x i))
    intro d hd
    exact Koszul.isKoszulRegular_map_of_flat _ (regularOfEquationsTor _ (hr d hd))

end

section

open RingTheory.Sequence Stacks.RingTheory.QuasiRegular

private theorem ofList_range {B : Type*} [CommRing B] {d : ℕ} (x : Fin d → B) :
    Ideal.ofList (List.ofFn x) = Ideal.span (Set.range x) :=
  congrArg Ideal.span (Set.ext (List.mem_ofFn' x))

/-- Append the parameter to the regular equations, move it to the front using
invariance of Koszul-regularity, then take the quotient by that first term. -/
private theorem koszul_regular_mod_parameter {B : Type*} [CommRing B] {d : ℕ}
    (x : Fin d → B) (t : B) (hx : IsWeaklyRegular B (List.ofFn x))
    (ht : IsSMulRegular B t) (ht' : IsSMulRegular (B ⧸ Jid x) t) :
    Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk (Ideal.span {t}) (x i)) := by
  let g := fun _ : Fin 1 => t
  have hg : List.ofFn g = [t] := by simp [g, List.ofFn_succ]
  have hwr (a : Fin (d+1) → B) (ha : List.ofFn a = List.ofFn x ++ [t]) :
      Koszul.IsKoszulRegular a := by
    apply (Koszul.isKoszulRegularOn_self_iff _).mp
    apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := B)).1
    rw [ha, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
      Ideal.smul_eq_mul, Ideal.mul_top, ofList_range]
    exact ⟨hx, ht'⟩
  have hperm {e e' : ℕ} (he : e = e') (a : Fin e → B) (b : Fin e' → B)
      (hspan : Ideal.span (Set.range a) = Ideal.span (Set.range b))
      (hreg : Koszul.IsKoszulRegular b) : Koszul.IsKoszulRegular a := by
    subst e'
    exact (Koszul.regularity_of_generators_of_eq_span_range _ _ hspan).2.2 ⟨b, rfl, hreg⟩
  have hspan : Ideal.span (Set.range (Fin.append g x)) =
      Ideal.span (Set.range (Fin.append x g)) := by
    rw [← ofList_range, ← ofList_range, List.ofFn_fin_append, List.ofFn_fin_append,
      Ideal.ofList_append, Ideal.ofList_append, sup_comm]
  have htot := hperm (Nat.add_comm 1 d) _ _ hspan (hwr _ (by rw [List.ofFn_fin_append, hg]))
  have hsingle : Koszul.IsKoszulRegular g := by
    apply (Koszul.isKoszulRegularOn_self_iff _).mp
    apply (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := B)).1
    rwa [hg, isWeaklyRegular_singleton_iff]
  have h := Koszul.koszulRegular_quotient_of_koszulRegular_append g x hsingle htot
  rwa [show Set.range g = {t} from Set.range_const] at h

end

section

open Stacks.RingTheory.QuasiRegular

private theorem finite_coordinate_comparison {B : Type u} [CommRing B] {d : ℕ}
    (V : Presentation P R) (m : Ideal V.C) [m.IsPrime] (n : ℕ)
    (w : Fin d → RingHom.ker V.reducedEpsilon)
    (f : trunc (CommAlgCat.of P P) 1 →+* B) (l : B →+* Localization.AtPrime m)
    (hl : l.comp f = (algebraMap V.C _).comp V.specialEnvelope.algebraMap.toRingHom)
    (J : Ideal B) (hJ : (RingHom.ker V.reducedEpsilon).map f = J)
    (hw : Jid (fun i => f (w i)) = J) (hr : Koszul.IsKoszulRegular (fun i => f (w i)))
    [Module.Flat ℤ (B ⧸ J)] :
    let g := algebraMap V.C (Localization.AtPrime m)
    coveredByCoordinates (_ ⧸ V.specialEnvelope.object.ideal.map g)
      ((V.barOrder (n+1)).map g) ((V.barOrder (n+2)).map g) (n+1) := by
  let g := algebraMap V.C (Localization.AtPrime m)
  let c : trunc (CommAlgCat.of P P) 1 →+* V.C := V.specialEnvelope.algebraMap.toRingHom
  let a := g.comp c
  let F := ℚ ⊗[ℤ] B
  let r : B →+* F := Algebra.TensorProduct.includeRight.toRingHom
  let : Algebra B F := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid B (Submonoid.pos ℤ)
  have : IsLocalization M F := IsLocalization.tensorRight _ _
  have : Module.Flat B F := IsLocalization.flat F M
  let x := fun i => f (w i)
  have hJL : J.map l = (RingHom.ker V.reducedEpsilon).map a := by
    rw [← hJ, Ideal.map_map]
    exact congrArg (fun u => (RingHom.ker V.reducedEpsilon).map u) hl
  have hL : J.map l ≤ V.specialEnvelope.object.ideal.map g := by
    rw [hJL, ← V.map_J_eq_ker_reducedEpsilon, ← Ideal.map_map]
    exact Ideal.map_mono V.specialEnvelope.algebraMap.ideal_comp
  have eqmap (p : trunc (CommAlgCat.of P P) 1) : l (f p) = a p := RingHom.congr_fun hl p
  apply local_coordinate_comparison V m n w (r.comp f) (J.map r)
  · rw [← Ideal.map_map, hJ]
  · change (RingHom.ker V.reducedEpsilon).map a ≤ _
    rw [← hJL, ← hw, Jid, Ideal.map_span, ← Set.range_comp]
    exact Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, (eqmap (w i)).symm⟩)
  · intro b hb
    exact eqmap b ▸ hL (Ideal.mem_map_of_mem l (rational_ideal_contraction J (f b) hb))
  · have he : Jid (r ∘ x) = J.map r := by
      simpa only [Jid, Set.range_comp, ← Ideal.map_span] using congrArg (Ideal.map r) hw
    apply finite_test_independent
    intro s b hb
    exact ⟨d, Function.Embedding.refl _, fun i _ => ⟨i, rfl⟩,
      Koszul.isKoszulRegular_map_of_flat («S» := F) x hr, (he.symm ▸ hb), he.le⟩

end

section

open Stacks.RingTheory.QuasiRegular RingTheory.Sequence

private theorem away_lift_equations {B : Type*} [CommRing B] (J : Ideal B) (g : B) {d : ℕ}
    (x : Fin d → Localization.Away g) (hx : Jid x = J.map (algebraMap B _)) :
    ∃ w : Fin d → J, Jid (fun i => algebraMap B (Localization.Away g) (w i)) = Jid x := by
  classical
  let A := Localization.Away g
  let c := algebraMap B A
  have hm (i) : x i ∈ J.map c := hx.le (Ideal.subset_span ⟨i, rfl⟩)
  choose v hv using fun i => (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) A).mp (hm i)
  refine ⟨fun i => (v i).1, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ ⟨i, rfl⟩
    exact hx.ge (Ideal.mem_map_of_mem _ (v i).1.property)
  · rintro _ ⟨i, rfl⟩
    apply (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A (v i).2)).mp
    rw [hv]
    exact Ideal.subset_span ⟨i, rfl⟩

private theorem flat_away_aug (V : Presentation P R) (g : P) :
    let B := Localization.Away g
    Module.Flat S (B ⧸ V.J.map (algebraMap P B)) := by
  let B := Localization.Away g
  let J := V.J.map (algebraMap P B)
  have : Algebra.Smooth S R := V.smooth
  have : Module.Flat S (P ⧸ V.J) := Module.Flat.of_linearEquiv
    (Ideal.quotientKerAlgEquivOfSurjective V.onto).toLinearEquiv
  have : Module.Flat (P ⧸ V.J) ((P ⧸ V.J) ⊗[P] B) := Module.Flat.baseChange P _ B
  have : Module.Flat (P ⧸ V.J) (B ⧸ J) := Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B V.J).toLinearEquiv
  have : IsScalarTower S (P ⧸ V.J) (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun x => by
    change Ideal.Quotient.mk _ (algebraMap S B x) = _
    rw [IsScalarTower.algebraMap_apply S P B]
    rfl
  exact Module.Flat.trans S (P ⧸ V.J) _

private theorem h_regular_base : IsRegular h := IsRegular.of_ne_zero (by
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))

private theorem parameter_regular (B : Type*) [CommRing B] [Algebra S B] [Module.Flat S B] :
    IsSMulRegular B (algebraMap S B h) := by
  simpa only [IsSMulRegular, smul_eq_mul, Algebra.smul_def, Algebra.algebraMap_self_apply] using
    (Module.Flat.isSMulRegular_of_isRegular (M := B) h_regular_base)

private theorem flat_reduced_quotient (B : Type*) [CommRing B] [Algebra S B]
    (J : Ideal B) [Module.Flat S (B ⧸ J)] :
    let H := Ideal.span {algebraMap S B h}
    Module.Flat ℤ ((B ⧸ H) ⧸ J.map (Ideal.Quotient.mk H)) := by
  let H := Ideal.span {algebraMap S B h}
  have := flat_specialization (B ⧸ J)
  have he : H.map (Ideal.Quotient.mk J) = level (algebraMap S (B ⧸ J) h) 1 := by
    rw [level, pow_one, Ideal.map_span, Set.image_singleton]
    rfl
  let e := (DoubleQuot.quotQuotEquivComm H J).trans (Ideal.quotEquivOfEq he)
  exact Module.Flat.of_linearEquiv e.toIntAlgEquiv.toLinearEquiv

end

section

open Stacks.RingTheory.QuasiRegular RingTheory.Sequence

/-- On a principal equation chart, clearing powers of the inverted element gives
generators from the original ideal. Reduce the chart modulo the parameter and test its
graded pieces after rationalization. -/
private theorem away_coordinate_comparison (V : Presentation P R) (m : Ideal V.C) [m.IsPrime]
    (n : ℕ) (g : P) (hg : algebraMap P V.C g ∉ m) (xs : List (Localization.Away g))
    (hgen : Ideal.ofList xs = V.J.map (algebraMap P (Localization.Away g)))
    (hreg : RelativelyRegular (Localization.Away g) xs) :
    let e := algebraMap V.C (Localization.AtPrime m)
    coveredByCoordinates (_ ⧸ V.specialEnvelope.object.ideal.map e)
      ((V.barOrder (n+1)).map e) ((V.barOrder (n+2)).map e) (n+1) := by
  let B := Localization.Away g
  let L := Localization.AtPrime m
  let B₀ := trunc (CommAlgCat.of P P) 1
  let p := algebraMap P B₀
  let c : B₀ →+* V.C := V.specialEnvelope.algebraMap.toRingHom
  let e := algebraMap V.C L
  let ag := algebraMap P B
  let t := algebraMap S B h
  let H := Ideal.span {t}
  let q := Ideal.Quotient.mk H
  let J := V.J.map ag
  let x := fun i : Fin xs.length => xs.get i
  have hx : Jid x = J := (ofList_range x).symm.trans ((congrArg Ideal.ofList (List.ofFn_get xs)).trans hgen)
  obtain ⟨w, hw⟩ := away_lift_equations V.J g x hx
  let w₀ (i : Fin xs.length) : RingHom.ker V.reducedEpsilon := ⟨p (w i),
    V.map_J_eq_ker_reducedEpsilon.le (Ideal.mem_map_of_mem p (w i).property)⟩
  let M := level (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1
  have ht : ag (algebraMap S P h) = t := (IsScalarTower.algebraMap_apply S P B h).symm
  have hmap : M.map ag ≤ H := by
    simp only [M, level, pow_one, Algebra.algebraMap_self_apply, Ideal.map_span, Set.image_singleton, ht, H, le_refl]
  let f : B₀ →+* B ⧸ H := Ideal.quotientMap H ag (Ideal.map_le_iff_le_comap.mp hmap)
  have hfp : f.comp p = q.comp ag := Ideal.quotientMap_comp_mk _
  let a := e.comp (algebraMap P V.C)
  have hunit : IsUnit (a g) := IsLocalization.map_units L (⟨algebraMap P V.C g, hg⟩ : m.primeCompl)
  let b : B →+* L := IsLocalization.Away.lift g hunit
  have hba : b.comp ag = a := IsLocalization.Away.lift_comp g hunit
  have hp0 : p (algebraMap S P h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    simpa only [M, level, pow_one, Algebra.algebraMap_self_apply] using (Ideal.mem_span_singleton_self (algebraMap S P h)))
  have hb0 : b t = 0 := by
    rw [← ht, ← RingHom.comp_apply, hba]
    change e (c (p (algebraMap S P h))) = 0
    rw [hp0, map_zero, map_zero]
  let l : (B ⧸ H) →+* L := Ideal.Quotient.lift H b (fun z hz => RingHom.mem_ker.mp
    ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hb0) hz))
  have hlf : l.comp f = e.comp c := by
    apply RingHom.ext
    intro z
    obtain ⟨y, rfl⟩ := (show Function.Surjective p from Ideal.Quotient.mk_surjective) z
    exact RingHom.congr_fun hba y
  have hJ : (RingHom.ker V.reducedEpsilon).map f = J.map q := by
    change (RingHom.ker V.reducedEpsilon).map f = (V.J.map ag).map q
    rw [← V.map_J_eq_ker_reducedEpsilon, Ideal.map_map, Ideal.map_map]
    exact congrArg (fun k => V.J.map k) hfp
  let x₀ := fun i => q (x i)
  have hx₀ : Jid x₀ = J.map q := by
    change Jid (q ∘ x) = _
    simpa only [Jid, Set.range_comp, ← Ideal.map_span] using congrArg (Ideal.map q) hx
  have hw₀ : Jid (fun i => f (w₀ i)) = J.map q := by
    have hfval : (fun i => f (w₀ i)) = q ∘ (fun i => ag (w i)) :=
      funext fun i => RingHom.congr_fun hfp (w i)
    rw [hfval]
    have hwq : (Jid (fun i => ag (w i))).map q = J.map q := congrArg (Ideal.map q) (hw.trans hx)
    simpa only [Ideal.map_span, ← Set.range_comp, Jid, RingHom.comp_apply] using hwq
  have : Module.Flat S P := V.flat
  have : Module.Flat S B := Module.Flat.trans S P B
  have : Module.Flat S (B ⧸ J) := flat_away_aug V g
  have : Module.Flat ℤ ((B ⧸ H) ⧸ J.map q) := flat_reduced_quotient B J
  have htq : IsSMulRegular (B ⧸ Jid x) t := by
    rw [hx]
    have hz := parameter_regular (B ⧸ J)
    change Function.Injective (fun z : B ⧸ J => t • z)
    change Function.Injective (fun z : B ⧸ J => (algebraMap B (B ⧸ J) t) * z)
    exact hz
  have hr₀ : Koszul.IsKoszulRegular x₀ := koszul_regular_mod_parameter x t
    (by simpa only [x, List.ofFn_get] using hreg.1) (parameter_regular B) htq
  exact finite_coordinate_comparison V m n w₀ f l hlf (J.map q) hJ hw₀
    ((Koszul.regularity_of_generators_of_eq_span_range _ _ hw₀).2.2 ⟨x₀, hx₀, hr₀⟩)

end

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. At a closed point of the augmentation locus,
a class of positive homogeneous degree is supported on finitely many divided
monomials in local equations. Their degree component embeds over the localized
augmentation quotient. For an infinite list one takes a finite initial segment. -/
private theorem local_divided_monomial_component (charts : dividedEquationCharts U)
    (m : Ideal U.C) [m.IsMaximal]
    (hm : U.specialEnvelope.object.ideal ≤ m) (n : ℕ) :
    let L := Localization.AtPrime m
    let D := fun i => (U.barOrder i).map (algebraMap U.C L)
    let K := L ⧸ U.specialEnvelope.object.ideal.map (algebraMap U.C L)
    ∀ z : D (n+1) ⧸ Submodule.comap (D (n+1)).subtype (D (n+2)),
      ∃ d : ℕ, let E := (PDPoly.gamma K d).pdFiltration
               ∃ i : (E (n+1) ⧸ Submodule.comap (E (n+1)).subtype (E (n+2))) →+
                 (D (n+1) ⧸ Submodule.comap (D (n+1)).subtype (D (n+2))),
                 Function.Injective i ∧ z ∈ i.range := by
  rcases charts with ⟨D, hl, x, hgen, hr⟩ | charts
  · exact prefix_coordinate_comparison U m n D hl x hgen hr
  · let t : PrimeSpectrum P := ⟨m.comap (algebraMap P U.C), inferInstance⟩
    have ht : U.J ≤ t.asIdeal := by
      intro a ha
      apply hm
      exact U.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _
        (Ideal.mem_map_of_mem (algebraMap P (trunc (CommAlgCat.of P P) 1)) ha))
    obtain ⟨g, hg, xs, hgen, hreg, _⟩ := charts t ht
    exact away_coordinate_comparison U m n g hg xs hgen hreg

private theorem flat_quotient_ker_int {K L : Type*} [CommRing K] [CommRing L] [Module.Flat ℤ L]
    (f : K →+* L) (hf : Function.Surjective f) : Module.Flat ℤ (K ⧸ RingHom.ker f) :=
  Module.Flat.of_linearEquiv (RingHom.quotientKerEquivOfSurjective hf).toIntAlgEquiv.toLinearEquiv

private theorem flat_specialAug_quotient (V : Presentation P R) :
    Module.Flat ℤ (V.C ⧸ V.specialEnvelope.object.ideal) := by
  have : Algebra.Smooth S R := V.smooth
  have : Module.Flat ℤ (R ⧸ level (algebraMap S R h) 1) := flat_specialization R
  rw [← V.ker_specialAug]
  exact flat_quotient_ker_int (K := V.C) V.specialAug (specialAug_surjective V)

private theorem divided_prime_cancel (X : OrderRing U A) (r : ℕ) (p : Nat.Primes) (b : U.C)
    (hb : (p.val : U.C) * b ∈ U.barOrder r) : b ∈ U.barOrder r := by
  apply Ideal.mem_of_localization_maximal
  intro m hm
  let L := Localization.AtPrime m
  let J : Ideal U.C := U.specialEnvelope.object.ideal
  let Jm := J.map (algebraMap U.C L)
  let D (n : ℕ) := (U.barOrder n).map (algebraMap U.C L)
  let y := algebraMap U.C L b
  have hy : p.val • y ∈ D r := by
    simpa only [nsmul_eq_mul, map_mul, map_natCast] using
      (Ideal.mem_map_of_mem (algebraMap U.C L) hb)
  change y ∈ D r
  by_cases hJ : J ≤ m
  · let K := L ⧸ Jm
    have : Module.Flat ℤ (U.C ⧸ J) := flat_specialAug_quotient U
    have : Module.Flat (U.C ⧸ J) ((U.C ⧸ J) ⊗[U.C] L) := Module.Flat.baseChange U.C _ L
    have : Module.Flat (U.C ⧸ J) K := Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor L J).toLinearEquiv
    have : Module.Flat ℤ K := Module.Flat.trans ℤ (U.C ⧸ J) K
    have : HasUniqueDiv K := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    clear hb
    induction r with
    | zero =>
      rw [show D 0 = ⊤ from (congrArg (Ideal.map (algebraMap U.C L))
        U.specialEnvelope.object.dividedPowers.pdFiltration_zero).trans (Ideal.map_top _)]
      exact Submodule.mem_top
    | succ r ih =>
      cases r with
      | zero =>
        have hone : D 1 = Jm := congrArg (Ideal.map (algebraMap U.C L))
          U.specialEnvelope.object.dividedPowers.pdFiltration_one
        rw [hone] at hy ⊢
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply (nsmul_eq_zero_iff_right p.property.ne_zero).mp
        exact (map_nsmul (Ideal.Quotient.mk Jm) p.val y).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
      | succ n =>
        have hle : D (n+2) ≤ D (n+1) :=
          Ideal.map_mono (U.specialEnvelope.object.dividedPowers.pdFiltration_antitone (Nat.le_succ _))
        let G := D (n+1) ⧸ Submodule.comap (D (n+1)).subtype (D (n+2))
        have hregular : IsSMulRegular G p.val := by
          apply IsSMulRegular.of_right_eq_zero_of_smul
          intro z hz
          obtain ⟨d, i, hi, w, rfl⟩ :=
            local_divided_monomial_component (dividedEquationCharts_order X) m hJ n z
          have hw : p.val • w = 0 := hi (by simpa only [map_nsmul, map_zero] using hz)
          have hw' := (pdPoly_component_regular K d (n+1) p.val p.property.ne_zero).right_eq_zero_of_smul hw
          exact (congrArg i hw').trans i.map_zero
        let N := Submodule.comap (D (n+1)).subtype (D (n+2))
        let w : D (n+1) := ⟨y, ih (hle hy)⟩
        have hw : p.val • N.mkQ w = 0 := (map_nsmul N.mkQ p.val w).symm.trans
          ((Submodule.Quotient.mk_eq_zero N).mpr (show p.val • w ∈ N from hy))
        exact (Submodule.Quotient.mk_eq_zero N).mp (hregular.right_eq_zero_of_smul hw)
  · have htop : Jm = ⊤ := IsLocalization.AtPrime.map_eq_top_of_not_le _ hJ
    have hle : Jm ^ r ≤ D r := by
      dsimp only [Jm]
      rw [← Ideal.map_pow]
      exact Ideal.map_mono (U.specialEnvelope.object.dividedPowers.pow_le_pdFiltration r)
    rw [htop, Ideal.top_pow] at hle
    rw [top_unique hle]
    exact Submodule.mem_top

end

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. The additive group of C modulo divided order r is torsion-free. -/
theorem OrderRing.divided_quotient_torsionFree (X : OrderRing U A) (r : ℕ) :
    IsAddTorsionFree (U.C ⧸ U.barOrder r) := by
  exact quotient_torsionFree_of_prime_cancel _ (divided_prime_cancel X r)

section

private theorem rational_includeRight_injective (K : Type*) [CommRing K] [IsAddTorsionFree K] :
    Function.Injective (Algebra.TensorProduct.includeRight : K →ₐ[ℤ] ℚ ⊗[ℤ] K) := by
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight _ _
  refine IsLocalization.injective (ℚ ⊗[ℤ] K) (M := M) ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (ne_of_gt hn)).mp (by
    simpa only [zsmul_eq_mul, eq_intCast, mul_comm, mul_zero] using hx)

private theorem rational_lift_includeRight {K L : Type*} [CommRing K] [CommRing L] [Algebra ℚ L]
    (e : K →+* L) (x : K) :
    (AlgHom.liftEquiv ℤ ℚ K L e.toIntAlgHom) (Algebra.TensorProduct.includeRight x) = e x := by
  rw [Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul]
  rfl

private theorem rational_lift_injective {K L : Type*} [CommRing K] [CommRing L] [Algebra ℚ L]
    (e : K →+* L) (he : Function.Injective e) :
    Function.Injective (AlgHom.liftEquiv ℤ ℚ K L e.toIntAlgHom) := by
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight _ _
  let f := AlgHom.liftEquiv ℤ ℚ K L e.toIntAlgHom
  refine (IsLocalization.injective_iff_map_algebraMap_eq M f.toRingHom).mpr fun x y =>
    ⟨congrArg f, fun h => congrArg (algebraMap K (ℚ ⊗[ℤ] K)) (he ?_)⟩
  exact (rational_lift_includeRight e x).symm.trans (h.trans (rational_lift_includeRight e y))

private theorem special_lift_section (V : Presentation P R)
    (e : V.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1)
    (hc : e.comp (algebraMap P V.C) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P (trunc (CommAlgCat.of P P) 1))) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    (AlgHom.liftEquiv ℤ ℚ V.C (ℚ ⊗[ℤ] P₀) e.toIntAlgHom).comp
      (rationalMap V.specialEnvelope.algebraMap.toRingHom) = AlgHom.id ℚ (ℚ ⊗[ℤ] P₀) := by
  intro P₀
  let c : P₀ →+* V.C := V.specialEnvelope.algebraMap.toRingHom
  let f := AlgHom.liftEquiv ℤ ℚ V.C (ℚ ⊗[ℤ] P₀) e.toIntAlgHom
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (show Function.Surjective (algebraMap P P₀) from Ideal.Quotient.mk_surjective) x
  exact (congrArg f (rationalMap_includeRight c (algebraMap P P₀ y))).trans
    ((rational_lift_includeRight e (c (algebraMap P P₀ y))).trans (RingHom.congr_fun hc y))

private theorem rational_specialAug (V : Presentation P R)
    (e : V.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1) (he : Function.Injective e)
    (hc : e.comp (algebraMap P V.C) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P (trunc (CommAlgCat.of P P) 1))) :
    (RingHom.ker V.specialAug).map e =
      (RingHom.ker V.reducedEpsilon).map
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let c : P₀ →+* V.C := V.specialEnvelope.algebraMap.toRingHom
  let f := AlgHom.liftEquiv ℤ ℚ V.C (ℚ ⊗[ℤ] P₀) e.toIntAlgHom
  have hfc : f.comp (rationalMap c) = AlgHom.id ℚ (ℚ ⊗[ℤ] P₀) :=
    special_lift_section V e hc
  have hcf : (rationalMap c).comp f = AlgHom.id ℚ (ℚ ⊗[ℤ] V.C) := by
    apply AlgHom.ext
    intro x
    apply rational_lift_injective e he
    exact DFunLike.congr_fun hfc (f x)
  have hsurj : Function.Surjective f := fun x => ⟨rationalMap c x, DFunLike.congr_fun hfc x⟩
  have hβ : V.specialAug.comp c = V.reducedEpsilon := by
    ext x
    obtain ⟨y, rfl⟩ := (show Function.Surjective (algebraMap P P₀) from Ideal.Quotient.mk_surjective) x
    exact RingHom.congr_fun V.specialAug_spec.1 y
  have hcomp : (rationalMap V.reducedEpsilon).toRingHom.comp f.toRingHom =
      (rationalMap V.specialAug).toRingHom := by
    rw [← hβ, rationalMap_comp, RingHom.comp_assoc]
    exact congrArg ((rationalMap V.specialAug).toRingHom.comp ·)
      (congrArg AlgHom.toRingHom hcf)
  have h := map_ker_comp (rationalMap V.reducedEpsilon).toRingHom f.toRingHom hsurj
  have hε : Function.Surjective V.reducedEpsilon := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := V.onto y
    exact ⟨algebraMap P P₀ x, rfl⟩
  rw [hcomp, rationalMap_ker _ (specialAug_surjective V), Ideal.map_map,
    rationalMap_ker _ hε] at h
  rwa [show f.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = e from
    RingHom.ext (rational_lift_includeRight e)] at h

end

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. Contracting the r-th power of the rationalized J₀
along the coefficient-preserving embedding of C into rational P₀ gives divided order r in C. -/
theorem OrderRing.rational_intersection (X : OrderRing U A) (r : ℕ) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    let ι : P₀ →+* ℚ ⊗[ℤ] P₀ := Algebra.TensorProduct.includeRight.toRingHom
    ∀ e : U.C →+* ℚ ⊗[ℤ] P₀, Function.Injective e →
      e.comp (algebraMap P U.C) = ι.comp (algebraMap P P₀) →
      (((RingHom.ker U.reducedEpsilon).map ι) ^ r).comap e = U.barOrder r := by
  classical
  intro P₀ ι e he hc
  let J := (RingHom.ker U.reducedEpsilon).map ι
  let γ := U.specialEnvelope.object.dividedPowers
  let δ := DividedPowers.RatAlgebra.dividedPowers J
  have hJ : U.specialEnvelope.object.ideal.map e = J :=
    U.ker_specialAug ▸ rational_specialAug U e he hc
  have hdp : γ.IsDPMorphism δ e :=
    DividedPowers.isDPMorphism_of_isSMulRegular_factorial γ δ hJ.le fun n => by
      have hunit : IsUnit (n.factorial : ℚ) := isUnit_iff_ne_zero.mpr
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      have hu := hunit.map (algebraMap ℚ (ℚ ⊗[ℤ] P₀))
      rw [map_natCast] at hu
      exact hu.isSMulRegular (ℚ ⊗[ℤ] P₀)
  have hmap : (U.barOrder r).map e = J ^ r :=
    (hdp.map_pdFiltration_eq hJ r).trans (δ.pdFiltration_eq_pow r)
  let I := U.barOrder r
  let f := AlgHom.liftEquiv ℤ ℚ U.C (ℚ ⊗[ℤ] P₀) e.toIntAlgHom
  let q := Ideal.Quotient.mk I
  have hf : Function.Injective f := rational_lift_injective e he
  have hfc := special_lift_section U e hc
  have hsurj : Function.Surjective f := fun x => ⟨_, DFunLike.congr_fun hfc x⟩
  have he' : f.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = e :=
    RingHom.ext (rational_lift_includeRight e)
  have hker : RingHom.ker (rationalMap q).toRingHom = I.map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom :=
    (rationalMap_ker q Ideal.Quotient.mk_surjective).trans (congrArg (Ideal.map _) Ideal.mk_ker)
  have := X.divided_quotient_torsionFree r
  have hi := rational_includeRight_injective (U.C ⧸ I)
  rw [← hmap]
  have hmap' : I.map e = (RingHom.ker (rationalMap q).toRingHom).map f.toRingHom := by
    rw [hker, Ideal.map_map, he']
  have hcon := Ideal.comap_map_of_bijective f.toRingHom ⟨hf, hsurj⟩
    (I := RingHom.ker (rationalMap q).toRingHom)
  rw [hmap', ← he', ← Ideal.comap_comap, hcon]
  ext x
  exact RingHom.mem_ker.trans ((congrArg (· = 0) (rationalMap_includeRight q x)).to_iff.trans
    ((map_eq_zero_iff _ hi).trans Ideal.Quotient.eq_zero_iff_mem))

section

open RingTheory.Sequence

private theorem h_cancel_setup (V : Setup P R) (r : ℕ) (b : P)
    (hb : algebraMap S P h * b ∈ V.J ^ r) : b ∈ V.J ^ r := by
  have hJ : V.J = Ideal.span (Set.range V.x) := V.generates.symm
  rw [hJ] at hb ⊢
  apply cancel_prefix_power V.lower V.x _ r _ b hb
  intro m hm
  let f := fun i : Fin m => V.x ⟨i.val, hm i⟩
  have hf := (Koszul.isKoszulRegularOn_self_iff f).mp
    ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := P)).1 (V.regular m hm).1)
  have : Module.Flat S P := V.flat
  have ht : IsRegular (algebraMap S P h) := isLeftRegular_iff_isRegular.mp (by
    simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using
      (Module.Flat.isSMulRegular_of_isRegular (M := P) h_regular_base))
  have hI : level (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1 =
      Ideal.span {algebraMap S P h} := by rw [level, pow_one, Algebra.algebraMap_self_apply]
  have hf₀ := V.koszul_mod_h m hm
  change Koszul.IsKoszulRegular (fun i => Ideal.Quotient.mk _ (f i)) at hf₀
  rw [hI] at hf₀
  exact cancel_regular_power f hf _ (fun _ =>
    PrimePowerPresentation.cancel_mod_span ht f hf₀.isH1Regular) r

private theorem h_cancel_power {V : Presentation P R} {T : CommAlgCat.{u} P}
    (X : OrderRing V T) (r : ℕ) (b : P) (hb : algebraMap S P h * b ∈ V.J ^ r) :
    b ∈ V.J ^ r := by
  cases X with
  | onD W | onB W => exact h_cancel_setup W r b hb
  | localD W poly | localB W poly =>
    have := local_flat_powers V poly r
    have ht := Module.Flat.isSMulRegular_of_isRegular (M := P ⧸ V.J ^ r) h_regular_base
    apply Ideal.Quotient.eq_zero_iff_mem.mp (ht.right_eq_zero_of_smul (x := Ideal.Quotient.mk _ b) _)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [Algebra.smul_def] using hb)

private theorem sup_power_le {K : Type*} [CommRing K] (I H : Ideal K) (n : ℕ) :
    (I ⊔ H) ^ (n+1) ≤ I ^ (n+1) ⊔ H * (I ⊔ H) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (I ⊔ H) (n+1), Ideal.mul_sup]
    apply sup_le _ (by rw [mul_comm]; exact le_sup_right)
    refine (Ideal.mul_mono_left (K := I) ih).trans ?_
    rw [Ideal.sup_mul, ← pow_succ, mul_assoc]
    exact sup_le_sup_left (Ideal.mul_mono_right (by
      rw [pow_succ]; exact Ideal.mul_mono_right le_sup_left)) _

private theorem h_cancel_order {V : Presentation P R} {T : CommAlgCat.{u} P}
    (X : OrderRing V T) (r : ℕ) (b : P) :
    algebraMap S P h * b ∈ V.a ^ (r+1) ↔ b ∈ V.a ^ r := by
  let t := algebraMap S P h
  have ht : t ∈ V.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  constructor
  · intro hb
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
      (sup_power_le V.J (Ideal.span {t}) r hb)
    obtain ⟨c, hc, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    have hsub : t * (b - c) ∈ V.J ^ (r+1) := by
      rw [mul_sub, ← hxy, add_sub_cancel_right]; exact hx
    have hbc := h_cancel_power X (r+1) _ hsub
    have hc' : b - c ∈ V.a ^ r := (Ideal.pow_le_pow_right (Nat.le_succ r))
      (Ideal.pow_right_mono (le_sup_left : V.J ≤ V.a) _ hbc)
    simpa only [sub_add_cancel] using (V.a ^ r).add_mem hc' hc
  · intro hb
    rw [pow_succ']
    exact Ideal.mul_mem_mul ht hb

private theorem rational_cancel_order (V : Presentation P R) {T : CommAlgCat.{u} P}
    (X : OrderRing V T) (r : ℕ) (w : V.T (r+1)) :
    V.toT (r+1) (algebraMap S P h) * w = 0 ↔
      rationalMap (Ideal.Quotient.factorPow V.a (Nat.le_succ r)) w = 0 := by
  let t := algebraMap S P h
  let I := V.a ^ r
  let J := V.a ^ (r+1)
  let g := J.mkQ.comp (LinearMap.lsmul P P t)
  have hg : I = g.ker := by
    ext b
    exact ((h_cancel_order X r b).symm.trans (Submodule.Quotient.mk_eq_zero _).symm)
  let μ := (I.liftQ g hg.le).restrictScalars ℤ
  have hμ : Function.Injective μ :=
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hg) : Function.Injective (I.liftQ g hg.le))
  let π := Ideal.Quotient.factorPow V.a (Nat.le_succ r)
  have he : ∀ w : ℚ ⊗[ℤ] (P ⧸ J), (μ.lTensor ℚ) (rationalMap π w) =
      ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk J t) * w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      change a ⊗ₜ[ℤ] (Ideal.Quotient.mk J (t * b)) =
        (1 ⊗ₜ[ℤ] Ideal.Quotient.mk J t) * (a ⊗ₜ[ℤ] Ideal.Quotient.mk J b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
  exact (congrArg (· = 0) (he w)).to_iff.symm.trans
    (map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap μ hμ))

private theorem rational_trunc_before_completion (T : CommAlgCat.{u} P) (r : ℕ)
    (h₁ : Function.Bijective (truncMap (toCompletion T) r))
    (h₂ : Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := completed T) (Algebra.ofId _ _) r).toRingHom)) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := T) (Algebra.ofId _ _) r).toRingHom) := by
  let b := truncMap (toCompletion T) r
  let c := truncMap (T := CommAlgCat.of P P) (T' := T) (Algebra.ofId _ _) r
  have hcomp : (truncMap (T := CommAlgCat.of P P) (T' := completed T) (Algebra.ofId _ _) r).toRingHom =
      b.toRingHom.comp c.toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (reduction (completed T) r) ((toCompletion T).commutes y).symm
  have heq := (congrArg (fun g => (rationalMap g).toRingHom) hcomp).trans
    (rationalMap_comp b.toRingHom c.toRingHom)
  have h₂' : Function.Bijective
      ((rationalMap b.toRingHom).toRingHom.comp (rationalMap c.toRingHom).toRingHom) := heq ▸ h₂
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    ((AlgEquiv.ofBijective b h₁).restrictScalars ℤ)
  have he : Function.Bijective (rationalMap b.toRingHom) := e.bijective
  refine ⟨fun x y h => h₂'.injective (congrArg (rationalMap b.toRingHom) h), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := h₂'.surjective (rationalMap b.toRingHom y)
  exact ⟨x, he.injective hx⟩

private theorem order_rational_trunc (X : OrderRing U A) (k : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P) (T' := A)
      (Algebra.ofId _ _) (k+1)).toRingHom) := by
  cases X with
  | onD V => exact rational_trunc V k
  | onB V => exact rational_trunc_before_completion V.B _ (completion_trunc V k) (rational_trunc V k)
  | localD V poly => exact local_rational_trunc U poly k
  | localB V poly =>
      exact rational_trunc_before_completion (U.toAmbient.Bf U.J) (k+1)
        (local_completion_trunc U poly k) (local_rational_trunc U poly k)

private theorem order_hom_ext {B : Type*} [CommRing B] [Algebra ℚ B]
    (X : OrderRing U A) (k : ℕ) (f g : A →+* B)
    (hf : f (algebraMap P A (algebraMap S P h)) ^ (k+1) = 0)
    (hg : g (algebraMap P A (algebraMap S P h)) ^ (k+1) = 0)
    (hfg : f.comp (algebraMap P A) = g.comp (algebraMap P A)) : f = g := by
  let r := k+1
  let I := level (algebraMap P A (algebraMap S P h)) r
  let q := reduction A r
  have hkill (a : A →+* B) (ha : a (algebraMap P A (algebraMap S P h)) ^ r = 0) :
      ∀ x ∈ I, a x = 0 := by
    have hI : I ≤ RingHom.ker a := by
      rw [show I = Ideal.span {(algebraMap P A (algebraMap S P h)) ^ r} from
        Ideal.span_singleton_pow _ _]
      exact (Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.mpr ((map_pow a _ _).trans ha))
    exact fun _ hx => RingHom.mem_ker.mp (hI hx)
  let f₀ : trunc A r →+* B := Ideal.Quotient.lift I f (hkill f hf)
  let g₀ : trunc A r →+* B := Ideal.Quotient.lift I g (hkill g hg)
  let f₁ := AlgHom.liftEquiv ℤ ℚ (trunc A r) B f₀.toIntAlgHom
  let g₁ := AlgHom.liftEquiv ℤ ℚ (trunc A r) B g₀.toIntAlgHom
  let c := (truncMap (T := CommAlgCat.of P P) (T' := A) (Algebra.ofId _ _) r).toRingHom
  have h : f₁ = g₁ := by
    apply (AlgHom.cancel_right (order_rational_trunc X k).surjective).mp
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmap₁ (a : trunc A r →+* B) :
        (AlgHom.liftEquiv ℤ ℚ (trunc A r) B a.toIntAlgHom)
          (rationalMap c (Algebra.TensorProduct.includeRight (reduction (CommAlgCat.of P P) r y))) =
          a (q (algebraMap P A y)) :=
      (congrArg _ (rationalMap_includeRight c _)).trans (rational_lift_includeRight a _)
    exact (hmap₁ f₀).trans ((RingHom.congr_fun hfg y).trans (hmap₁ g₀).symm)
  exact RingHom.ext fun x =>
    (rational_lift_includeRight f₀ (q x)).symm.trans
      ((DFunLike.congr_fun h (Algebra.TensorProduct.includeRight (q x))).trans
        (rational_lift_includeRight g₀ (q x)))

private theorem tau_transition (X : OrderRing U A) (k : ℕ) :
    let r : ℕ+ := ⟨k+1, Nat.succ_pos _⟩
    let s : ℕ+ := ⟨k+2, Nat.succ_pos _⟩
    (rationalMap (Ideal.Quotient.factorPow U.a (Nat.le_succ (k+1)))).toRingHom.comp
      (X.tau s) = X.tau r := by
  intro r s
  let π := Ideal.Quotient.factorPow U.a (Nat.le_succ (k+1))
  let g := (rationalMap π).toRingHom.comp (X.tau s)
  have hc (b : P) : g (algebraMap P A b) = X.tau r (algebraMap P A b) := by
    rw [X.tau_coeff]
    change rationalMap π (X.tau s (algebraMap P A b)) = _
    rw [X.tau_coeff]
    exact rationalMap_includeRight π _
  let t := algebraMap S P h
  have ht : t ∈ U.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hz : X.tau r (algebraMap P A t) ^ (k+1) = 0 := by
    rw [X.tau_coeff, ← map_pow]
    change Algebra.TensorProduct.includeRight (A := ℚ) (R := ℤ) (Ideal.Quotient.mk (U.a ^ (k+1)) (t ^ (k+1))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ht _), map_zero]
  exact order_hom_ext X k g (X.tau r) (by rw [hc]; exact hz) hz (RingHom.ext hc)

end

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. Taking the colon by h lowers rational order by one. -/
theorem OrderRing.F_colon_h (X : OrderRing U A) (r : ℕ) :
    (X.F (r+1)).colon {algebraMap P A (algebraMap S P h)} = X.F r := by
  ext z
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  cases r with
  | zero =>
    let r : ℕ+ := ⟨1, Nat.one_pos⟩
    change X.tau r (algebraMap P A (algebraMap S P h) * z) = 0 ↔ True
    rw [map_mul, X.tau_coeff]
    have ht : algebraMap S P h ∈ U.a ^ 1 := by
      rw [pow_one]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hz : U.toT 1 (algebraMap S P h) = 0 :=
      (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
        (Ideal.Quotient.eq_zero_iff_mem.mpr ht)).trans (map_zero _)
    exact iff_true_intro ((congrArg (· * X.tau r z) hz).trans (zero_mul _))
  | succ k =>
    let r : ℕ+ := ⟨k+1, Nat.succ_pos _⟩
    let s : ℕ+ := ⟨k+2, Nat.succ_pos _⟩
    change X.tau s (algebraMap P A (algebraMap S P h) * z) = 0 ↔ X.tau r z = 0
    rw [map_mul, X.tau_coeff]
    exact (rational_cancel_order U X (k+1) (X.tau s z)).trans
      (congrArg (· = 0) (RingHom.congr_fun (tau_transition X k) z)).to_iff

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. The uniform denominator at positive order r is (2r−2)!. -/
@[expose] def orderDenominator (r : ℕ+) : ℕ := (2 * (r : ℕ) - 2).factorial

section

/-- The denominator of an ordinary divided monomial of total degree j times the
kth divided power of z = h^(p-1)/p. -/
private def monomialDenominator (p j k : ℕ) : ℕ := j.factorial * p ^ k * k.factorial

/-- Local monomial terms in the truncated ring. The numerator lies in the
prescribed ordinary order and u clears the prime-to-p coefficient denominator. -/
private def localOrderTerms (V : Presentation P R) (r : ℕ+) (p : Nat.Primes) : Set (V.T r) :=
  {y | ∃ j k u : ℕ, ¬ p.val ∣ u ∧ ∃ b ∈ V.a ^ (j + (p.val-1)*k),
    (u * monomialDenominator p.val j k) • y = V.toT r b}

private theorem coeff_mem_localOrderTerms (V : Presentation P R) (r : ℕ+)
    (p : Nat.Primes) (b : P) : V.toT r b ∈ localOrderTerms V r p := by
  refine ⟨0, 0, 1, p.property.not_dvd_one, b, ?_, ?_⟩
  · simp
  · simp [monomialDenominator]

private theorem localOrderTerms_mul (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    {y y' : V.T r} (hy : y ∈ localOrderTerms V r p) (hy' : y' ∈ localOrderTerms V r p) :
    y * y' ∈ localOrderTerms V r p := by
  obtain ⟨j, k, u, hu, b, hb, he⟩ := hy
  obtain ⟨j', k', u', hu', b', hb', he'⟩ := hy'
  let D := monomialDenominator p.val
  have hdiv : D j k * D j' k' ∣ D (j+j') (k+k') := by
    dsimp only [D, monomialDenominator]
    rw [pow_add]
    have hd := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add j j')
      (dvd_refl (p.val ^ k * p.val ^ k'))) (Nat.factorial_mul_factorial_dvd_factorial_add k k')
    convert hd using 1
    ring
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨j+j', k+k', u*u', fun h => (p.property.dvd_mul.mp h).elim hu hu',
    c • (b*b'), ?_, ?_⟩
  · rw [show j+j'+(p.val-1)*(k+k') = (j+(p.val-1)*k)+(j'+(p.val-1)*k') by ring, pow_add]
    exact (V.a ^ (j+(p.val-1)*k) * V.a ^ (j'+(p.val-1)*k')).nsmul_mem (Ideal.mul_mem_mul hb hb') _
  · change ((u*u') * D (j+j') (k+k')) • (y*y') = _
    rw [map_nsmul, map_mul, ← he, ← he', hc]
    simp only [nsmul_eq_mul, Nat.cast_mul, D]
    ring

private theorem localOrderSpan_mul (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    {y z : V.T r} (hy : y ∈ Submodule.span ℤ (localOrderTerms V r p))
    (hz : z ∈ Submodule.span ℤ (localOrderTerms V r p)) :
    y * z ∈ Submodule.span ℤ (localOrderTerms V r p) := by
  have h := Submodule.mul_mem_mul hy hz
  rw [Submodule.span_mul_span] at h
  apply Submodule.span_mono _ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact localOrderTerms_mul V r p ha hb

open TauCeti in
/-- Clearing the denominator of a δ-iterate only uses elements specializing to a power of l. -/
private theorem fractionIterate_clear (L : Ambient P) (l : Nat.Primes) (x : P) (j : ℕ) :
    let I : Ideal P := Ideal.span {algebraMap S P h}
    ∃ (b a : P) (e : ℕ), Ideal.Quotient.mk I b = (l.val : P ⧸ I) ^ e ∧
      algebraMap P _ b * L.fractionIterate l x j = algebraMap P _ a := by
  intro I
  let π := Ideal.Quotient.mk I
  let t := algebraMap S P h
  have ht : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  let : Fact l.val.Prime := ⟨l.property⟩
  let := L.deltaRing l
  let := L.localizationDelta l
  let φ := DeltaRing.frobenius l.val P
  let F := Localization (L.denoms l)
  let c := algebraMap P F
  have htφ : π (φ t) = 0 := by
    let q := algebraMap S P Polynomial.X
    have htq : t = q - 1 := by simp only [t, q, h, map_sub, map_one]
    have hq : π q = 1 := sub_eq_zero.mp (by simpa only [htq, map_sub, map_one] using ht)
    have hφq := (L.frobenius_deltaRing l q).trans (L.adams_q _ l.property.ne_zero)
    change φ q = q ^ l.val at hφq
    rw [htq, map_sub, map_one, hφq, map_sub, map_one, map_pow, hq, one_pow, sub_self]
  have hφb (b : P) (e : ℕ) (hb : π b = (l.val : P ⧸ I) ^ e) :
      π (φ b) = (l.val : P ⧸ I) ^ e := by
    have hle : I ≤ RingHom.ker (π.comp φ) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htφ)
    have hm : b - (l.val : P) ^ e ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa only [map_sub, map_pow, map_natCast, sub_eq_zero] using hb)
    have hzero : π (φ (b - (l.val : P) ^ e)) = 0 := hle hm
    simpa only [map_sub, map_pow, map_natCast, sub_eq_zero] using hzero
  induction j with
  | zero =>
    let b := algebraMap S P (qInt l.val)
    have hb : b ∈ L.denoms l := (le_sup_right : Submonoid.closure _ ≤ L.denoms l)
      (Submonoid.subset_closure ⟨0, rfl⟩)
    refine ⟨b, L.lambda.adams l.val x, 1, ?_, ?_⟩
    · rw [pow_one]
      exact qInt_special (π.comp (algebraMap S P)) ht _
    · change c b * Localization.mk _ ⟨b,hb⟩ = _
      rw [Localization.mk_eq_mk'_apply]
      exact IsLocalization.mk'_spec' F _ _
  | succ j ih =>
    obtain ⟨b, a, e, hb, he⟩ := ih
    let y := L.fractionIterate l x j
    let δ := DeltaRing.delta l.val (A := P)
    let δF := DeltaRing.delta l.val (A := F)
    have hd := congrArg δF he
    change δF (c b * y) = δF (c a) at hd
    have hδ : c (φ b) * δF y + c (δ b) * y ^ l.val = c (δ a) := by
      rw [show φ b = b ^ l.val + (l.val : P) * δ b from DeltaRing.frobenius_apply b,
        map_add, map_pow, map_mul, map_natCast, (L.localizationCoeff_isDeltaMap l).map_delta]
      dsimp only [δF, δ] at hd ⊢
      rw [DeltaRing.delta_mul] at hd
      rw [(L.localizationCoeff_isDeltaMap l).map_delta]
      linear_combination hd
    refine ⟨φ b * b ^ l.val, b ^ l.val * δ a - δ b * a ^ l.val,
      e + e*l.val, ?_, ?_⟩
    · change π (φ b * b ^ l.val) = _
      rw [map_mul, map_pow, hφb b e hb, hb, pow_add, pow_mul]
    · have hpow : c b ^ l.val * y ^ l.val = c a ^ l.val := by
        rw [← mul_pow]; exact congrArg (· ^ l.val) he
      change c (φ b * b ^ l.val) * ((L.localizationDelta l).delta)^[j+1] (L.fraction l x) = _
      rw [Function.iterate_succ_apply']
      change c (φ b * b ^ l.val) * δF y = c _
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, ← hδ, ← hpow]
      ring

/-- Away from the prime of the fraction, a power of that prime clears the
value of every δ-iterate in the truncated ring. -/
private theorem other_prime_fraction_term (V : Presentation P R) (r : ℕ+) {p l : Nat.Primes}
    (hl : p ≠ l) (f : V.toAmbient.Ef V.J l →+* V.T r)
    (hf : f.comp (algebraMap P _) = V.toT r) (x : P) (hx : x ∈ V.J) (j : ℕ) :
    f (V.toAmbient.fractionGenerator V.J l x hx j) ∈ localOrderTerms V r p := by
  let y := V.toAmbient.fractionGenerator V.J l x hx j
  obtain ⟨b, a, e, hb, he⟩ := fractionIterate_clear V.toAmbient l x j
  let c := l.val ^ e
  have hbc : (c : P) - b ∈ V.a := by
    apply Ideal.mem_sup_right
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_natCast, hb, Nat.cast_pow, sub_self]
  have H : V.toT r (((c : P) - b) ^ (r : ℕ)) = 0 :=
    (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hbc (r : ℕ)))).trans (map_zero _)
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow (c : P) ((c : P) - b) (r : ℕ)
  rw [sub_sub_cancel] at hv
  have hclear : algebraMap P _ b * y = algebraMap P _ a := Subtype.ext he
  have hf' (b : P) : f (algebraMap P _ b) = V.toT r b := RingHom.congr_fun hf b
  have he' := congrArg f hclear
  rw [map_mul, hf', hf'] at he'
  have hv' := congrArg (V.toT r) hv
  rw [map_sub, H, sub_zero, map_pow, map_natCast, map_mul] at hv'
  have hcop : ¬ p.val ∣ l.val := fun h => hl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp h))
  refine ⟨0, 0, c ^ (r : ℕ), fun h => hcop
    (p.property.dvd_of_dvd_pow (p.property.dvd_of_dvd_pow h)), v*a, by simp, ?_⟩
  change (c ^ (r : ℕ) * monomialDenominator p.val 0 0) • f y = V.toT r (v*a)
  simp only [monomialDenominator, Nat.factorial_zero, pow_zero, mul_one, nsmul_eq_mul, Nat.cast_pow, map_mul]
  change (c : V.T r) ^ (r : ℕ) * f y = _
  rw [hv', mul_comm (V.toT r b), mul_assoc, he']

private theorem prime_mul_factorial_pow_dvd (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    p * m.factorial ^ p ∣ (p * m).factorial := by
  have hind (k : ℕ) : (m - 1).factorial * m.factorial ^ k ∣ (m - 1 + k * m).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.add_mul, one_mul, ← add_assoc]
      exact (Nat.mul_dvd_mul_right ih m.factorial).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h1 := Nat.mul_dvd_mul_left (p * m) (hind (p - 1))
  have hpm : p * m - 1 = m - 1 + (p - 1) * m := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_mul]
    omega
  have hLHS : p * m * ((m - 1).factorial * m.factorial ^ (p - 1)) = p * m.factorial ^ p := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.succ_sub_one, mul_assoc p'.succ m, ← mul_assoc m, Nat.mul_factorial_pred hm.ne',
      pow_succ']
  have hRHS : p * m * (m - 1 + (p - 1) * m).factorial = (p * m).factorial := by
    rw [← hpm, Nat.mul_factorial_pred (Nat.mul_pos hp hm).ne']
  rwa [hLHS, hRHS] at h1

private theorem padicValNat_factorial_le_pred {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    padicValNat p m.factorial ≤ m - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact Nat.le_sub_one_of_lt (multiplicity_factorial_lt_of_ne_zero p hm.ne')

private theorem qInt_expansion (p : Nat.Primes) :
    ∃ c : Fin (p.val - 2) → ℕ,
      qInt p.val = (p.val : S) * (1 + ∑ j : Fin (p.val - 2), (c j : S) * h ^ (j.val + 1)) +
        h ^ (p.val - 1) := by
  have hp2 : 2 ≤ p.val := p.property.two_le
  have hX : (Polynomial.X : S) = h + 1 := by simp only [h, sub_add_cancel]
  have hmul : h * qInt p.val = h * ∑ k ∈ Finset.range p.val, (p.val.choose (k + 1) : S) * h ^ k := by
    calc h * qInt p.val = Polynomial.X ^ p.val - 1 := by rw [h, qInt_eq_sum, mul_geom_sum]
      _ = (h + 1) ^ p.val - 1 := by rw [hX]
      _ = (∑ k ∈ Finset.range (p.val + 1), h ^ k * (1 : S) ^ (p.val - k) * (p.val.choose k : S)) - 1 := by
        rw [add_pow]
      _ = (∑ k ∈ Finset.range p.val, h ^ (k + 1) * (p.val.choose (k + 1) : S)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
      _ = h * ∑ k ∈ Finset.range p.val, (p.val.choose (k + 1) : S) * h ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
        ring
  have hsum : qInt p.val = ∑ k ∈ Finset.range p.val, (p.val.choose (k + 1) : S) * h ^ k :=
    mul_left_cancel₀ (h_regular_base.ne_zero) hmul
  have hp_eq : p.val = (p.val - 2) + 2 := by omega
  have hsplit : ∑ k ∈ Finset.range p.val, (p.val.choose (k + 1) : S) * h ^ k =
      (p.val : S) + (∑ j ∈ Finset.range (p.val - 2),
        (p.val.choose (j + 2) : S) * h ^ (j + 1)) + h ^ (p.val - 1) := by
    conv_lhs => arg 1; rw [hp_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : p.val.choose (p.val - 2 + 1 + 1) = 1 := by
      rw [show p.val - 2 + 1 + 1 = p.val by omega, Nat.choose_self]
    have hexp : p.val - 2 + 1 = p.val - 1 := by omega
    rw [hlast, hexp, Nat.choose_one_right, pow_zero, mul_one, Nat.cast_one, one_mul]
    ring
  refine ⟨fun j => p.val.choose (j.val + 2) / p.val, ?_⟩
  rw [hsum, hsplit, mul_add, mul_one, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnot_dvd_fac (k : ℕ) (hk : k < p.val) : ¬ p.val ∣ k.factorial := by
    induction k with
    | zero => exact p.property.not_dvd_one
    | succ k ih =>
      intro hd
      rw [Nat.factorial_succ] at hd
      rcases p.property.dvd_mul.mp hd with h1 | h2
      · exact Nat.not_le_of_gt hk (Nat.le_of_dvd (Nat.succ_pos k) h1)
      · exact ih (Nat.lt_of_succ_lt hk) h2
  have hdvd : p.val ∣ p.val.choose (j.val + 2) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show j.val + 2 ≤ p.val by omega)
    have hpf : p.val ∣ p.val.factorial := Nat.dvd_factorial p.property.pos le_rfl
    rw [← hmul] at hpf
    rcases p.property.dvd_mul.mp hpf with h1 | h2
    · rcases p.property.dvd_mul.mp h1 with hc | hk
      · exact hc
      · exact (hnot_dvd_fac (j.val + 2) (by omega) hk).elim
    · exact (hnot_dvd_fac (p.val - (j.val + 2)) (by omega) h2).elim
  have hmulc : (p.val : S) * ((p.val.choose (j.val + 2) / p.val : ℕ) : S) =
      (p.val.choose (j.val + 2) : S) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [← mul_assoc, hmulc]

private theorem orbit_qInt_sum (L : Ambient P) (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P Polynomial.X) ^ (p.val ^ j)) ^ i := by
  let q := algebraMap S P Polynomial.X
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ q = q ^ p.val := (congrFun hφ q).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change φ ((q ^ (p.val ^ j)) ^ i) = (q ^ (p.val ^ (j + 1))) ^ i
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem toT_denoms_isUnit (V : Presentation P R) (r : ℕ+) (p : Nat.Primes) :
    V.toAmbient.denoms p ≤ (IsUnit.submonoid (V.T r)).comap (V.toT r) := by
  apply sup_le
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
    change IsUnit (V.toT r (n : P))
    rw [map_intCast]
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hn').map (algebraMap ℚ (V.T r))
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    change IsUnit (V.toT r ((V.toAmbient.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))))
    rw [orbit_qInt_sum]
    let q := algebraMap S P Polynomial.X
    have hq1 : q - 1 ∈ V.a := by
      have : q - 1 = algebraMap S P h := by simp only [q, h, map_sub, map_one]
      rw [this]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hdiff : (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) - (p.val : P) ∈ V.a := by
      have hp_sum : (p.val : P) = ∑ _i ∈ Finset.range p.val, (1 : P) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_one]
      rw [hp_sum, ← Finset.sum_sub_distrib]
      refine V.a.sum_mem fun i _ => ?_
      rw [← pow_mul]
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow q 1 (p.val ^ j * i)
      rw [one_pow] at hc
      rw [hc]
      exact V.a.mul_mem_right c hq1
    let η : V.T r := V.toT r (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) - (p.val : V.T r)
    have hnil : η ^ (r : ℕ) = 0 := by
      dsimp only [η]
      rw [← map_natCast (V.toT r) p.val, ← map_sub, ← map_pow]
      change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (Ideal.Quotient.mk (V.a ^ (r : ℕ)) _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hdiff (r : ℕ)), map_zero]
    have hpu : IsUnit (p.val : V.T r) := by
      have hp' : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hp').map (algebraMap ℚ (V.T r))
    let pinv : V.T r := ↑(hpu.unit⁻¹)
    have hpinv : (p.val : V.T r) * pinv = 1 := hpu.mul_val_inv
    let ξ : V.T r := -(pinv * η)
    have hξ : ξ ^ (r : ℕ) = 0 := by
      dsimp only [ξ]
      rw [neg_pow, mul_pow, hnil, mul_zero, mul_zero]
    refine isUnit_iff_exists_inv.mpr ⟨pinv * ∑ i ∈ Finset.range (r : ℕ), ξ ^ i, ?_⟩
    have h1 : V.toT r (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) * pinv = 1 - ξ := by
      have : V.toT r (∑ i ∈ Finset.range p.val, (q ^ (p.val ^ j)) ^ i) = (p.val : V.T r) + η := by
        dsimp only [η]; ring
      rw [this, add_mul, hpinv]
      dsimp only [ξ]; ring
    rw [← mul_assoc, h1, mul_comm, geom_sum_mul_neg, hξ, sub_zero]

private theorem ef_hom_eq_localization_lift (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    (f : V.toAmbient.Ef V.J p →+* V.T r) (hf : f.comp (algebraMap P _) = V.toT r)
    (y : V.toAmbient.Ef V.J p) :
    let g : Localization (V.toAmbient.denoms p) →+* V.T r :=
      IsLocalization.lift (M := V.toAmbient.denoms p) (g := V.toT r)
        (fun s => toT_denoms_isUnit V r p s.property)
    f y = g y.val := by
  intro g
  obtain ⟨⟨a, s⟩, hys⟩ := IsLocalization.surj (V.toAmbient.denoms p) y.val
  have hclear : algebraMap P (V.toAmbient.Ef V.J p) s.val * y =
      algebraMap P (V.toAmbient.Ef V.J p) a := Subtype.ext (by
    change algebraMap P (Localization (V.toAmbient.denoms p)) s.val * y.val =
      algebraMap P (Localization (V.toAmbient.denoms p)) a
    rw [mul_comm]; exact hys)
  have hf' (b : P) : f (algebraMap P (V.toAmbient.Ef V.J p) b) = V.toT r b :=
    RingHom.congr_fun hf b
  have hg' (b : P) : g (algebraMap P (Localization (V.toAmbient.denoms p)) b) = V.toT r b :=
    IsLocalization.lift_eq (fun s => toT_denoms_isUnit V r p s.property) b
  have hf_eq : V.toT r s.val * f y = V.toT r a := by
    have := congrArg f hclear
    rw [map_mul, hf', hf'] at this
    exact this
  have hg_eq : V.toT r s.val * g y.val = V.toT r a := by
    have := congrArg g hys
    rw [map_mul, hg', hg', mul_comm] at this
    exact this
  exact (toT_denoms_isUnit V r p s.property).mul_left_cancel (hf_eq.trans hg_eq.symm)

open TauCeti in
private theorem fractionIterate_mem_localOrderSpan (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    (x : P) (hx : x ∈ V.J) (j : ℕ) :
    let g : Localization (V.toAmbient.denoms p) →+* V.T r :=
      IsLocalization.lift (M := V.toAmbient.denoms p) (g := V.toT r)
        (fun s => toT_denoms_isUnit V r p s.property)
    g (V.toAmbient.fractionIterate p x j) ∈ Submodule.span ℤ (localOrderTerms V r p) := by
  intro g
  let L := V.toAmbient
  let F := Localization (L.denoms p)
  let c : P →+* F := algebraMap P F
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  let φF : F →+* F := DeltaRing.frobenius p.val F
  let δF : F → F := DeltaRing.delta p.val
  let δP : P → P := DeltaRing.delta p.val
  have hnat_unit (n : ℕ) (hn : n ≠ 0) : IsUnit (n : F) := by
    have hmem : (n : P) ∈ L.denoms p :=
      (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ L.denoms p)
        ⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn), Int.cast_natCast n⟩
    simpa only [map_natCast] using IsLocalization.map_units F (⟨(n : P), hmem⟩ : L.denoms p)
  let invN (n : ℕ) : F := Ring.inverse (n : F)
  have hinvN (n : ℕ) (hn : n ≠ 0) : (n : F) * invN n = 1 :=
    Ring.mul_inverse_cancel (n : F) (hnat_unit n hn)
  have hp0 : p.val ≠ 0 := p.property.ne_zero
  let hF : F := c (algebraMap S P h)
  let z : F := invN p.val * hF ^ (p.val - 1)
  have hpz : (p.val : F) * z = hF ^ (p.val - 1) := by
    dsimp only [z]; rw [← mul_assoc, hinvN p.val hp0, one_mul]
  let U : F := invN p.val * c (algebraMap S P (qInt p.val))
  have hpU : (p.val : F) * U = c (algebraMap S P (qInt p.val)) := by
    dsimp only [U]; rw [← mul_assoc, hinvN p.val hp0, one_mul]
  -- Define the P-subalgebra A of F generated by 1/u (p ∤ u), x^m/m! (x ∈ a), and z^m/m!
  let genSet : Set F :=
    {y | ∃ u : ℕ, ¬ p.val ∣ u ∧ (u : F) * y = 1} ∪
    {y | ∃ m : ℕ, 0 < m ∧ ∃ a ∈ V.a, (m.factorial : F) * y = (c a) ^ m} ∪
    {y | ∃ m : ℕ, 0 < m ∧ (m.factorial : F) * y = z ^ m}
  let A : Subalgebra P F := Algebra.adjoin P genSet
  have hinv_mem (u : ℕ) (hu : ¬ p.val ∣ u) : invN u ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, hu, hinvN u (fun h => hu (h ▸ dvd_zero _))⟩))
  have hda_mem (m : ℕ) (hm : 0 < m) (a : P) (ha : a ∈ V.a) :
      invN m.factorial * (c a) ^ m ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, hm, a, ha, by
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul]⟩))
  have hdz_mem (m : ℕ) (hm : 0 < m) :
      invN m.factorial * z ^ m ∈ A :=
    Algebra.subset_adjoin (Or.inr ⟨m, hm, by
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul]⟩)
  have hz_mem : z ∈ A := by
    have h1 := hdz_mem 1 Nat.one_pos
    have he : invN (Nat.factorial 1) * z ^ 1 = z := by
      have hu := hinvN 1 one_ne_zero
      simp only [Nat.cast_one, one_mul] at hu
      simp only [Nat.factorial_one, pow_one, hu, one_mul]
    rwa [he] at h1
  -- Formula (3.2.2) for U and φ(h), φ(z)
  obtain ⟨coeff, hqInt⟩ := qInt_expansion p
  have hU_eq : U = 1 + (∑ k : Fin (p.val - 2), (coeff k : F) * hF ^ (k.val + 1)) + z := by
    apply (hnat_unit p.val hp0).mul_left_cancel
    rw [hpU, hqInt]
    simp only [map_add, map_mul, map_sum, map_pow, map_natCast, mul_add, mul_one, hpz]
    rfl
  have hU_mem : U ∈ A := by
    rw [hU_eq]
    refine A.add_mem (A.add_mem A.one_mem (A.sum_mem fun k _ => ?_)) hz_mem
    exact A.mul_mem (A.natCast_mem _) (A.pow_mem (A.algebraMap_mem _) _)
  have hφ_coeff (a : P) : φF (c a) = c (L.lambda.adams p.val a) := by
    have h1 : φF (c a) = c (DeltaRing.frobenius p.val P a) := by
      rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
        map_natCast, (L.localizationCoeff_isDeltaMap p).map_delta]
    exact h1.trans (congrArg c (L.frobenius_deltaRing p a))
  have hφh : φF hF = (p.val : F) * hF * U := by
    have had : L.lambda.adams p.val (algebraMap S P h) = algebraMap S P (h * qInt p.val) := by
      have he : h * qInt p.val = Polynomial.X ^ p.val - 1 := by rw [h, qInt_eq_sum, mul_geom_sum]
      let φP := L.special.adamsRingHom (n := p.val) hp0
      have hφP (a : P) : φP a = L.lambda.adams p.val a :=
        congrFun (L.special.coe_adamsRingHom hp0) a
      calc L.lambda.adams p.val (algebraMap S P h)
          = φP (algebraMap S P (Polynomial.X - 1)) := (hφP _).symm
        _ = (algebraMap S P Polynomial.X) ^ p.val - 1 := by
          rw [map_sub, map_one, map_sub, map_one, hφP, L.adams_q _ hp0]
        _ = algebraMap S P (Polynomial.X ^ p.val - 1) := by rw [map_sub, map_pow, map_one]
        _ = algebraMap S P (h * qInt p.val) := congrArg (algebraMap S P) he.symm
    rw [hφ_coeff, had, map_mul, map_mul, ← hpU]
    ring
  have hφz : φF z = (p.val : F) ^ (p.val - 1) * z * U ^ (p.val - 1) := by
    apply (hnat_unit p.val hp0).mul_left_cancel
    have h1 := congrArg φF hpz
    rw [map_mul, map_natCast, map_pow, hφh] at h1
    rw [h1]
    calc ((p.val : F) * hF * U) ^ (p.val - 1)
        = (p.val : F) ^ (p.val - 1) * hF ^ (p.val - 1) * U ^ (p.val - 1) := by ring
      _ = (p.val : F) ^ (p.val - 1) * ((p.val : F) * z) * U ^ (p.val - 1) := by rw [hpz]
      _ = (p.val : F) * ((p.val : F) ^ (p.val - 1) * z * U ^ (p.val - 1)) := by ring
  have hφz_div : invN p.val * φF z ∈ A := by
    have hp2 : p.val - 1 = (p.val - 2) + 1 := by have := p.property.two_le; omega
    have heq : invN p.val * φF z = (p.val : F) ^ (p.val - 2) * z * U ^ (p.val - 1) := by
      apply (hnat_unit p.val hp0).mul_left_cancel
      rw [← mul_assoc, hinvN p.val hp0, one_mul, hφz, hp2, pow_succ']
      ring
    rw [heq]
    exact A.mul_mem (A.mul_mem (A.pow_mem (A.natCast_mem _) _) hz_mem) (A.pow_mem hU_mem _)
  have hφa_div (a : P) (ha : a ∈ V.a) : invN p.val * φF (c a) ∈ A := by
    have heq : invN p.val * φF (c a) =
        ((p.val - 1).factorial : F) * (invN p.val.factorial * (c a) ^ p.val) + c (δP a) := by
      apply (hnat_unit p.val hp0).mul_left_cancel
      rw [← mul_assoc, hinvN p.val hp0, one_mul, DeltaRing.frobenius_apply,
        (L.localizationCoeff_isDeltaMap p).map_delta, mul_add]
      congr 1
      have hfac : (p.val : F) * ((p.val - 1).factorial : F) = (p.val.factorial : F) := by
        rw [← Nat.cast_mul, Nat.mul_factorial_pred hp0]
      rw [← mul_assoc, ← mul_assoc, hfac, hinvN p.val.factorial (Nat.factorial_ne_zero _), one_mul]
    rw [heq]
    exact A.add_mem (A.mul_mem (A.natCast_mem _) (hda_mem p.val p.property.pos a ha)) (A.algebraMap_mem _)
  have hpow_div_fac (m : ℕ) (hm : 0 < m) :
      invN m.factorial * (p.val : F) ^ (m - 1) ∈ A := by
    let e := padicValNat p.val m.factorial
    let u := m.factorial.divMaxPow p.val
    have hu : ¬ p.val ∣ u := Nat.not_dvd_divMaxPow p.property.one_lt (Nat.factorial_ne_zero m)
    have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
    have hfac : u * p.val ^ e = m.factorial := by
      dsimp only [u, e]; exact Nat.divMaxPow_mul_pow_padicValNat p.val m.factorial
    have hle : e ≤ m - 1 := padicValNat_factorial_le_pred p.property hm
    have heq : invN m.factorial * (p.val : F) ^ (m - 1) =
        invN u * (p.val : F) ^ (m - 1 - e) := by
      apply (hnat_unit m.factorial (Nat.factorial_ne_zero m)).mul_left_cancel
      rw [← mul_assoc, hinvN m.factorial (Nat.factorial_ne_zero m), one_mul, ← hfac,
        Nat.cast_mul, Nat.cast_pow]
      calc (p.val : F) ^ (m - 1) = (p.val : F) ^ e * (p.val : F) ^ (m - 1 - e) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
        _ = ((u : F) * invN u) * (p.val : F) ^ e * (p.val : F) ^ (m - 1 - e) := by
            rw [hinvN u hu0, one_mul]
        _ = (u : F) * (p.val : F) ^ e * (invN u * (p.val : F) ^ (m - 1 - e)) := by ring
    rw [heq]
    exact A.mul_mem (hinv_mem u hu) (A.pow_mem (A.natCast_mem _) _)
  -- Stability of A under δF
  have hδ_divpow (w : F) (hφw : invN p.val * φF w ∈ A)
      (hdivw : ∀ k : ℕ, 0 < k → invN k.factorial * w ^ k ∈ A)
      (m : ℕ) (hm : 0 < m) (y : F) (hy : (m.factorial : F) * y = w ^ m) : δF y ∈ A := by
    have hterm1 : invN p.val * φF y =
        (invN m.factorial * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m := by
      apply (hnat_unit (p.val * m.factorial) (Nat.mul_ne_zero hp0 (Nat.factorial_ne_zero m))).mul_left_cancel
      rw [Nat.cast_mul]
      have hL : (p.val : F) * (m.factorial : F) * (invN p.val * φF y) = (φF w) ^ m := by
        calc (p.val : F) * (m.factorial : F) * (invN p.val * φF y)
            = ((p.val : F) * invN p.val) * ((m.factorial : F) * φF y) := by ring
          _ = φF ((m.factorial : F) * y) := by rw [hinvN p.val hp0, one_mul, map_mul, map_natCast]
          _ = (φF w) ^ m := by rw [hy, map_pow]
      have hR : (p.val : F) * (m.factorial : F) *
          ((invN m.factorial * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m) = (φF w) ^ m := by
        calc _ = ((m.factorial : F) * invN m.factorial) *
              ((p.val : F) * (p.val : F) ^ (m - 1)) * (invN p.val * φF w) ^ m := by ring
          _ = ((p.val : F) * (invN p.val * φF w)) ^ m := by
              rw [hinvN m.factorial (Nat.factorial_ne_zero m), one_mul, ← pow_succ',
                Nat.sub_add_cancel hm, ← mul_pow]
          _ = (φF w) ^ m := by rw [← mul_assoc, hinvN p.val hp0, one_mul]
      exact hL.trans hR.symm
    obtain ⟨q, hq⟩ := prime_mul_factorial_pow_dvd p.val m p.property.pos hm
    have hterm2 : invN p.val * y ^ p.val =
        (q : F) * (invN (p.val * m).factorial * w ^ (p.val * m)) := by
      apply (hnat_unit (p.val * m.factorial ^ p.val)
        (Nat.mul_ne_zero hp0 (pow_ne_zero _ (Nat.factorial_ne_zero m)))).mul_left_cancel
      rw [Nat.cast_mul, Nat.cast_pow]
      have hL : (p.val : F) * (m.factorial : F) ^ p.val * (invN p.val * y ^ p.val) =
          w ^ (p.val * m) := by
        calc _ = ((p.val : F) * invN p.val) * ((m.factorial : F) * y) ^ p.val := by
              rw [mul_pow]; ring
          _ = w ^ (p.val * m) := by rw [hinvN p.val hp0, one_mul, hy, ← pow_mul, mul_comm]
      have hR : (p.val : F) * (m.factorial : F) ^ p.val *
          ((q : F) * (invN (p.val * m).factorial * w ^ (p.val * m))) =
          w ^ (p.val * m) := by
        have hqF : (p.val : F) * (m.factorial : F) ^ p.val * (q : F) = ((p.val * m).factorial : F) := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← hq]
        rw [← mul_assoc, ← mul_assoc, hqF, hinvN (p.val * m).factorial (Nat.factorial_ne_zero _), one_mul]
      exact hL.trans hR.symm
    have hδy : δF y = invN p.val * φF y - invN p.val * y ^ p.val := by
      apply (hnat_unit p.val hp0).mul_left_cancel
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hinvN p.val hp0, one_mul, one_mul,
        show φF y = y ^ p.val + (p.val : F) * δF y from DeltaRing.frobenius_apply y]
      ring
    rw [hδy, hterm1, hterm2]
    exact A.sub_mem (A.mul_mem (hpow_div_fac m hm) (A.pow_mem hφw m))
      (A.mul_mem (A.natCast_mem q) (hdivw (p.val * m) (Nat.mul_pos p.property.pos hm)))
  have hδA : ∀ y ∈ A, δF y ∈ A := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y _ => δF y ∈ A) ?_ ?_ ?_ ?_ hy
    · rintro y ((⟨u, hu, huy⟩ | ⟨m, hm, a, ha, hmy⟩) | ⟨m, hm, hmy⟩)
      · have hφy : φF y = y := by
          have h1 := congrArg φF huy
          rw [map_mul, map_natCast, map_one] at h1
          calc φF y = ((u : F) * y) * φF y := by rw [huy, one_mul]
            _ = y * ((u : F) * φF y) := by ring
            _ = y := by rw [h1, mul_one]
        have hδu : δF (u : F) ∈ A := by
          have h1 : (u : F) = c (u : P) := (map_natCast c u).symm
          rw [h1]
          dsimp only [δF, c]
          rw [← (L.localizationCoeff_isDeltaMap p).map_delta]
          exact A.algebraMap_mem _
        have hδy : δF y = - δF (u : F) * y ^ (p.val + 1) := by
          apply (hnat_unit p.val hp0).mul_left_cancel
          have hfu : (u : F) = (u : F) ^ p.val + (p.val : F) * δF (u : F) := by
            have := DeltaRing.frobenius_apply (p := p.val) (u : F)
            rwa [show DeltaRing.frobenius p.val F (u : F) = (u : F) from map_natCast _ u] at this
          have hfy : y ^ p.val + (p.val : F) * δF y = y := by
            rw [← DeltaRing.frobenius_apply (p := p.val) y]; exact hφy
          have hmul1 : (p.val : F) * δF y = y - y ^ p.val := by linear_combination hfy
          have hmul2 : (p.val : F) * (- δF (u : F) * y ^ (p.val + 1)) =
              ((u : F) ^ p.val - (u : F)) * y ^ (p.val + 1) := by
            have : (p.val : F) * (- δF (u : F)) = (u : F) ^ p.val - (u : F) := by
              linear_combination hfu
            rw [← mul_assoc, this]
          rw [hmul1, hmul2, sub_mul]
          have hp1 : (u : F) ^ p.val * y ^ (p.val + 1) = y := by
            rw [pow_succ, ← mul_assoc, ← mul_pow, huy, one_pow, one_mul]
          have hp2 : (u : F) * y ^ (p.val + 1) = y ^ p.val := by
            rw [pow_succ', ← mul_assoc, huy, one_mul]
          rw [hp1, hp2]
        rw [hδy]
        exact A.mul_mem (A.neg_mem hδu) (A.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, hu, huy⟩))) _)
      · exact hδ_divpow (c a) (hφa_div a ha) (fun k hk => hda_mem k hk a ha) m hm y hmy
      · exact hδ_divpow z hφz_div hdz_mem m hm y hmy
    · intro a
      dsimp only [δF]
      rw [← (L.localizationCoeff_isDeltaMap p).map_delta a]
      exact A.algebraMap_mem _
    · intro a b ha hb hda hdb
      have hcor : DeltaRing.addCorrection p.val a b ∈ A := by
        have he : A.val (DeltaRing.addCorrection p.val ⟨a, ha⟩ ⟨b, hb⟩) =
            DeltaRing.addCorrection p.val a b := DeltaRing.map_addCorrection (p := p.val) A.val _ _
        rw [← he]; exact Subtype.property _
      change DeltaRing.delta p.val (a + b) ∈ A
      rw [DeltaRing.delta_add]
      exact A.add_mem (A.add_mem hda hdb) hcor
    · intro a b ha hb hda hdb
      change DeltaRing.delta p.val (a * b) ∈ A
      rw [DeltaRing.delta_mul]
      exact A.add_mem (A.add_mem (A.mul_mem (A.pow_mem ha _) hdb)
        (A.mul_mem (A.pow_mem hb _) hda)) (A.mul_mem (A.mul_mem (A.natCast_mem _) hda) hdb)
  have hφA : ∀ y ∈ A, φF y ∈ A := by
    intro y hy
    change DeltaRing.frobenius p.val F y ∈ A
    rw [DeltaRing.frobenius_apply]
    exact A.add_mem (A.pow_mem hy _) (A.mul_mem (A.natCast_mem _) (hδA y hy))
  -- Denominator monoid W generated by φ^k(U)
  let W : Submonoid F := Submonoid.closure (Set.range fun k : ℕ => φF^[k] U)
  have hWA : ∀ w ∈ W, w ∈ A := by
    intro w hw
    refine Submonoid.closure_induction ?_ A.one_mem (fun _ _ _ _ ha hb => A.mul_mem ha hb) hw
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact hU_mem
    | succ k ih => dsimp only; rw [Function.iterate_succ_apply']; exact hφA _ ih
  have hφW : ∀ w ∈ W, φF w ∈ W := by
    intro w hw
    refine Submonoid.closure_induction ?_ (by rw [map_one]; exact W.one_mem)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact W.mul_mem ha hb) hw
    rintro _ ⟨k, rfl⟩
    exact Submonoid.subset_closure ⟨k + 1, by dsimp only; rw [Function.iterate_succ_apply']⟩
  -- Every δ-iterate of fraction p x has a W-multiple in A
  have hit_loc : ∃ w ∈ W, w * L.fractionIterate p x j ∈ A := by
    induction j with
    | zero =>
      refine ⟨U, Submonoid.subset_closure ⟨0, rfl⟩, ?_⟩
      have hfrac : U * L.fraction p x = invN p.val * φF (c x) := by
        apply (hnat_unit p.val hp0).mul_left_cancel
        rw [← mul_assoc, hpU, ← mul_assoc, hinvN p.val hp0, one_mul, hφ_coeff]
        let d : L.denoms p := ⟨algebraMap S P (qInt p.val),
          (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
        exact (congrArg (c d.val * ·) (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
          (IsLocalization.mk'_spec' F _ d)
      simpa only [Ambient.fractionIterate, Function.iterate_zero_apply, hfrac] using
        hφa_div x (Ideal.mem_sup_left hx)
    | succ k ih =>
      obtain ⟨w, hwW, hwa⟩ := ih
      let y := L.fractionIterate p x k
      let a := w * y
      have hδeq : φF w * δF y + δF w * y ^ p.val = δF a := by
        change DeltaRing.frobenius p.val F w * DeltaRing.delta p.val y +
          DeltaRing.delta p.val w * y ^ p.val = DeltaRing.delta p.val (w * y)
        rw [DeltaRing.delta_mul, DeltaRing.frobenius_apply]
        ring
      have hclear : (φF w * w ^ p.val) * δF y = w ^ p.val * δF a - δF w * a ^ p.val := by
        have hpow : w ^ p.val * y ^ p.val = a ^ p.val := by rw [← mul_pow]
        calc (φF w * w ^ p.val) * δF y = w ^ p.val * (φF w * δF y) := by ring
          _ = w ^ p.val * (δF a - δF w * y ^ p.val) := by linear_combination w ^ p.val * hδeq
          _ = w ^ p.val * δF a - δF w * (w ^ p.val * y ^ p.val) := by ring
          _ = w ^ p.val * δF a - δF w * a ^ p.val := by rw [hpow]
      refine ⟨φF w * w ^ p.val, W.mul_mem (hφW w hwW) (W.pow_mem hwW _), ?_⟩
      rw [Ambient.fractionIterate, Function.iterate_succ_apply']
      change (φF w * w ^ p.val) * δF y ∈ A
      rw [hclear]
      exact A.sub_mem (A.mul_mem (A.pow_mem (hWA w hwW) _) (hδA a hwa))
        (A.mul_mem (hδA w (hWA w hwW)) (A.pow_mem hwa _))
  -- Map g sends A into N = Submodule.span ℤ (localOrderTerms V r p)
  let N := Submodule.span ℤ (localOrderTerms V r p)
  have hg_coeff (a : P) : g (c a) = V.toT r a := IsLocalization.lift_eq _ a
  have hgA : ∀ y ∈ A, g y ∈ N := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y _ => g y ∈ N) ?_ ?_ ?_ ?_ hy
    · rintro y ((⟨u, hu, huy⟩ | ⟨m, hm, a, ha, hmy⟩) | ⟨m, hm, hmy⟩)
      · apply Submodule.subset_span
        refine ⟨0, 0, u, hu, 1, by simp, ?_⟩
        simp only [monomialDenominator, Nat.factorial_zero, pow_zero, mul_one, nsmul_eq_mul, map_one]
        have := congrArg g huy
        rwa [map_mul, map_natCast, map_one] at this
      · apply Submodule.subset_span
        refine ⟨m, 0, 1, p.property.not_dvd_one, a ^ m, by
          simpa only [mul_zero, add_zero] using Ideal.pow_mem_pow ha m, ?_⟩
        simp only [monomialDenominator, pow_zero, Nat.factorial_zero, mul_one, one_mul, nsmul_eq_mul]
        have := congrArg g hmy
        rwa [map_mul, map_natCast, map_pow, hg_coeff, ← map_pow] at this
      · apply Submodule.subset_span
        refine ⟨0, m, 1, p.property.not_dvd_one, (algebraMap S P h) ^ ((p.val - 1) * m), by
          rw [zero_add]
          exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _, ?_⟩
        simp only [monomialDenominator, Nat.factorial_zero, one_mul, nsmul_eq_mul]
        have h1 : ((p.val ^ m * m.factorial : ℕ) : F) * y = hF ^ ((p.val - 1) * m) := by
          rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, hmy, ← mul_pow, hpz, ← pow_mul]
        have := congrArg g h1
        rw [map_mul, map_natCast, map_pow, hg_coeff, ← map_pow] at this
        simpa only [Nat.cast_mul, Nat.cast_pow] using this
    · intro a
      rw [hg_coeff]
      exact Submodule.subset_span (coeff_mem_localOrderTerms V r p a)
    · intro a b _ _ ha hb
      rw [map_add]; exact N.add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul]; exact localOrderSpan_mul V r p ha hb
  -- Every φ^k(U) - 1 lies in B₀ * hF + B₀ * z ⊆ A and maps into V.a.map (V.toT r), hence is nilpotent
  let B₀ : Subring F := Subring.closure {hF, z}
  have hhF_B0 : hF ∈ B₀ := Subring.subset_closure (Or.inl rfl)
  have hz_B0 : z ∈ B₀ := Subring.subset_closure (Or.inr rfl)
  have hU_B0 : U ∈ B₀ := by
    rw [hU_eq]
    exact B₀.add_mem (B₀.add_mem B₀.one_mem (B₀.sum_mem fun k _ =>
      B₀.mul_mem (natCast_mem B₀ _) (B₀.pow_mem hhF_B0 _))) hz_B0
  have hφB0 : ∀ y ∈ B₀, φF y ∈ B₀ := by
    intro y hy
    refine Subring.closure_induction ?_ (by rw [map_zero]; exact B₀.zero_mem)
      (by rw [map_one]; exact B₀.one_mem)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact B₀.add_mem ha hb)
      (fun _ _ ha => by rw [map_neg]; exact B₀.neg_mem ha)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact B₀.mul_mem ha hb) hy
    rintro _ (rfl | rfl)
    · rw [hφh]; exact B₀.mul_mem (B₀.mul_mem (natCast_mem B₀ _) hhF_B0) hU_B0
    · rw [hφz]; exact B₀.mul_mem (B₀.mul_mem (B₀.pow_mem (natCast_mem B₀ _) _) hz_B0) (B₀.pow_mem hU_B0 _)
  have hB0_A : ∀ y ∈ B₀, y ∈ A := by
    intro y hy
    refine Subring.closure_induction ?_ A.zero_mem A.one_mem
      (fun _ _ _ _ ha hb => A.add_mem ha hb) (fun _ _ ha => A.neg_mem ha)
      (fun _ _ _ _ ha hb => A.mul_mem ha hb) hy
    rintro _ (rfl | rfl)
    · exact A.algebraMap_mem _
    · exact hz_mem
  have hU_sub : ∃ a b, a ∈ B₀ ∧ b ∈ B₀ ∧ U - 1 = a * hF + b * z := by
    refine ⟨∑ k : Fin (p.val - 2), (coeff k : F) * hF ^ k.val, 1,
      B₀.sum_mem fun k _ => B₀.mul_mem (natCast_mem B₀ _) (B₀.pow_mem hhF_B0 _), B₀.one_mem, ?_⟩
    rw [hU_eq, one_mul, Finset.sum_mul]
    have hsum : ∑ k : Fin (p.val - 2), (coeff k : F) * hF ^ k.val * hF =
        ∑ k : Fin (p.val - 2), (coeff k : F) * hF ^ (k.val + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [hsum]; ring
  have hiter_sub (k : ℕ) : ∃ a b, a ∈ B₀ ∧ b ∈ B₀ ∧ φF^[k] U - 1 = a * hF + b * z := by
    induction k with
    | zero => exact hU_sub
    | succ k ih =>
      obtain ⟨a, b, ha, hb, heq⟩ := ih
      have hstep : φF^[k + 1] U - 1 = φF (φF^[k] U - 1) := by
        rw [Function.iterate_succ_apply', map_sub, map_one]
      rw [hstep, heq, map_add, map_mul, map_mul, hφh, hφz]
      refine ⟨φF a * ((p.val : F) * U), φF b * ((p.val : F) ^ (p.val - 1) * U ^ (p.val - 1)),
        B₀.mul_mem (hφB0 a ha) (B₀.mul_mem (natCast_mem B₀ _) hU_B0),
        B₀.mul_mem (hφB0 b hb) (B₀.mul_mem (B₀.pow_mem (natCast_mem B₀ _) _) (B₀.pow_mem hU_B0 _)), ?_⟩
      ring
  have h1N : (1 : V.T r) ∈ N := by
    have h1 : V.toT r 1 ∈ N := Submodule.subset_span (coeff_mem_localOrderTerms V r p 1)
    rwa [map_one] at h1
  have hW_inv : ∀ w ∈ W, ∃ v ∈ N, g w * v = 1 := by
    intro w hw
    refine Submonoid.closure_induction ?_
      ⟨1, h1N, by rw [map_one, one_mul]⟩
      (fun x y _ _ ⟨vx, hvx, hx⟩ ⟨vy, hvy, hy⟩ => ⟨vx * vy, localOrderSpan_mul V r p hvx hvy, by
        rw [map_mul]; calc g x * g y * (vx * vy) = (g x * vx) * (g y * vy) := by ring
          _ = 1 := by rw [hx, hy, mul_one]⟩) hw
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, b, ha, hb, heq⟩ := hiter_sub k
    let η := g (φF^[k] U - 1)
    have hηN : η ∈ N := hgA _ (A.add_mem (A.mul_mem (hB0_A a ha) (A.algebraMap_mem _))
      (A.mul_mem (hB0_A b hb) hz_mem) |> fun h => heq.symm ▸ h)
    have hK1_h : g hF ∈ V.a.map (V.toT r) := by
      rw [hg_coeff]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hK1_z : g z ∈ V.a.map (V.toT r) := by
      have hp_unit : IsUnit (p.val : V.T r) := by
        have hp' : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
        simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hp').map (algebraMap ℚ (V.T r))
      have h1 := congrArg g hpz
      rw [map_mul, map_natCast, map_pow] at h1
      have hpow : g hF ^ (p.val - 1) ∈ V.a.map (V.toT r) := by
        have hpos : 0 < p.val - 1 := by have := p.property.two_le; omega
        exact Ideal.pow_le_self hpos.ne' (Ideal.pow_mem_pow hK1_h _)
      rw [← h1] at hpow
      have hmul := (V.a.map (V.toT r)).mul_mem_left (↑(hp_unit.unit⁻¹) : V.T r) hpow
      rwa [← mul_assoc, hp_unit.val_inv_mul, one_mul] at hmul
    have hηK1 : η ∈ V.a.map (V.toT r) := by
      change g (φF^[k] U - 1) ∈ _
      rw [heq, map_add, map_mul, map_mul]
      exact (V.a.map (V.toT r)).add_mem ((V.a.map (V.toT r)).mul_mem_left _ hK1_h)
        ((V.a.map (V.toT r)).mul_mem_left _ hK1_z)
    have hη_pow : η ^ (r : ℕ) = 0 := by
      have hm : η ^ (r : ℕ) ∈ (V.a ^ (r : ℕ)).map (V.toT r) := by
        rw [Ideal.map_pow]; exact Ideal.pow_mem_pow hηK1 _
      have hbot : (V.a ^ (r : ℕ)).map (V.toT r) = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker]
        intro t ht
        rw [RingHom.mem_ker]
        change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
          (Ideal.Quotient.mk (V.a ^ (r : ℕ)) t) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
      exact Ideal.mem_bot.mp (hbot ▸ hm)
    have hpow_N (i : ℕ) : (-η) ^ i ∈ N := by
      induction i with
      | zero => rw [pow_zero]; exact h1N
      | succ i ih => rw [pow_succ]; exact localOrderSpan_mul V r p ih (N.neg_mem hηN)
    refine ⟨∑ i ∈ Finset.range (r : ℕ), (-η) ^ i, N.sum_mem fun i _ => hpow_N i, ?_⟩
    have hgw : g (φF^[k] U) = 1 - (-η) := by
      dsimp only [η]; rw [map_sub, map_one]; ring
    rw [hgw, mul_comm, geom_sum_mul_neg, neg_pow, hη_pow, mul_zero, sub_zero]
  obtain ⟨w, hwW, hwa⟩ := hit_loc
  obtain ⟨v, hvN, hwv⟩ := hW_inv w hwW
  have hgy : g (L.fractionIterate p x j) = g (w * L.fractionIterate p x j) * v := by
    rw [map_mul]
    calc g (L.fractionIterate p x j) = g (L.fractionIterate p x j) * (g w * v) := by
          rw [hwv, mul_one]
      _ = g w * g (L.fractionIterate p x j) * v := by ring
  rw [hgy]
  exact localOrderSpan_mul V r p (hgA _ hwa) hvN

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. In the p-factor, a δ-iterate of one fractional
generator has an expansion in divided monomials in the equations, h and h^(p−1)/p
after truncation. This is the stability and inversion calculation in (3.2.2). -/
private theorem fractionGenerator_expansion (V : Presentation P R) (r : ℕ+)
    (p : Nat.Primes) (f : V.toAmbient.Ef V.J p →+* V.T r)
    (hf : f.comp (algebraMap P _) = V.toT r) (x : P) (hx : x ∈ V.J) (j : ℕ) :
    f (V.toAmbient.fractionGenerator V.J p x hx j) ∈ Submodule.span ℤ (localOrderTerms V r p) := by
  rw [ef_hom_eq_localization_lift V r p f hf]
  exact fractionIterate_mem_localOrderSpan V r p x hx j

private theorem fraction_expansion (V : Presentation P R) (r : ℕ+) (p l : Nat.Primes)
    (f : V.toAmbient.Ef V.J l →+* V.T r) (hf : f.comp (algebraMap P _) = V.toT r)
    (z : V.toAmbient.Ef V.J l) : f z ∈ Submodule.span ℤ (localOrderTerms V r p) := by
  refine Algebra.adjoin_induction (p := fun y hy => f ⟨y, hy⟩ ∈ Submodule.span ℤ (localOrderTerms V r p))
    ?_ ?_ ?_ ?_ z.property
  · rintro _ ⟨x, hx, j, rfl⟩
    by_cases h : p = l
    · subst l
      exact fractionGenerator_expansion V r p f hf x hx j
    · exact Submodule.subset_span (other_prime_fraction_term V r h f hf x hx j)
  · intro b
    exact (RingHom.congr_fun hf b) ▸ Submodule.subset_span (coeff_mem_localOrderTerms V r p b)
  · intro y z hy hz iy iz
    exact (map_add f ⟨y, hy⟩ ⟨z, hz⟩).symm ▸ Submodule.add_mem _ iy iz
  · intro y z hy hz iy iz
    exact (map_mul f ⟨y, hy⟩ ⟨z, hz⟩).symm ▸ localOrderSpan_mul V r p iy iz

open CategoryTheory Limits in
private theorem tensor_expansion (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    (f : V.toAmbient.Bf V.J →+* V.T r) (hf : f.comp (algebraMap P _) = V.toT r)
    (z : V.toAmbient.Bf V.J) : f z ∈ Submodule.span ℤ (localOrderTerms V r p) := by
  let B := V.toAmbient.Bf V.J
  let E (l : Nat.Primes) := CommAlgCat.of P (V.toAmbient.Ef V.J l)
  let N := Submodule.span ℤ (localOrderTerms V r p)
  have hcoeff (b : P) : f (algebraMap P B b) ∈ N := by
    change f.comp (algebraMap P B) b ∈ N
    rw [hf]
    exact Submodule.subset_span (coeff_mem_localOrderTerms V r p b)
  let C : Subalgebra P B :=
    { carrier := {y | f y ∈ N}
      add_mem' := by intro a b ha hb; change f (a+b) ∈ N; rw [map_add]; exact N.add_mem ha hb
      mul_mem' := by intro a b ha hb; change f (a*b) ∈ N; rw [map_mul]; exact localOrderSpan_mul V r p ha hb
      algebraMap_mem' := hcoeff }
  have hE (l : Nat.Primes) (a : E l) : (Sigma.ι E l).hom a ∈ C := by
    let i := V.toAmbient.includeFraction V.J l
    apply fraction_expansion V r p l (f.comp i.toRingHom) _ a
    exact RingHom.ext fun b => (congrArg f (i.commutes b)).trans (RingHom.congr_fun hf b)
  let ι (l : Nat.Primes) : E l ⟶ CommAlgCat.of P C := CommAlgCat.ofHom ((Sigma.ι E l).hom.codRestrict C (hE l))
  let i : CommAlgCat.of P C ⟶ B := CommAlgCat.ofHom C.val
  have he : Sigma.desc ι ≫ i = 𝟙 B := by
    apply Sigma.hom_ext
    intro l
    rw [← Category.assoc, Sigma.ι_comp_desc]
    exact (show ι l ≫ i = Sigma.ι E l from rfl).trans (Category.comp_id _).symm
  have hz := congrArg (fun g : B ⟶ B => g.hom z) he
  exact (show ((Sigma.desc ι).hom z : B) = z from hz) ▸ ((Sigma.desc ι).hom z).property

private theorem clear_localOrderTerm (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    {y : V.T r} (hy : y ∈ localOrderTerms V r p) :
    ∃ u : ℕ, ¬p.val ∣ u ∧ u • (orderDenominator r • y) ∈ (V.toT r).range := by
  obtain ⟨j, k, u, hu, b, hb, he⟩ := hy
  let D := monomialDenominator p.val j k
  have hD : D ≠ 0 := by
    dsimp only [D, monomialDenominator]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero j.factorial_ne_zero (pow_ne_zero _ p.property.ne_zero)) k.factorial_ne_zero
  by_cases hd : j + (p.val-1)*k < r
  · have hdiv : p.val ^ padicValNat p.val D ∣ orderDenominator r := by
      simpa only [D, monomialDenominator, Finset.prod_empty, Finset.sum_empty, one_mul,
        Nat.zero_add, orderDenominator] using
        (denominatorPrimePart_dvd_uniform (∅ : Finset Unit) (fun _ => 0) p.property j k r
          (by simpa only [Finset.sum_empty, Nat.zero_add] using hd))
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨u * D.divMaxPow p.val, fun h => (p.property.dvd_mul.mp h).elim hu
      (Nat.not_dvd_divMaxPow p.property.one_lt hD), c • b, ?_⟩
    rw [map_nsmul, ← he, smul_smul, smul_smul, hc]
    apply congrArg (· • y)
    change c * (u*D) = _
    rw [← mul_assoc (u * _) _ c, mul_assoc u, Nat.divMaxPow_mul_pow_padicValNat]
    exact mul_comm ..
  · have hb' := Ideal.pow_le_pow_right (Nat.le_of_not_gt hd) hb
    have hzero : V.toT r b = 0 := by
      change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk (V.a ^ (r : ℕ)) b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb', map_zero]
    have hn : u * D ≠ 0 := Nat.mul_ne_zero (fun e => hu (e ▸ dvd_zero _)) hD
    have hnQ : IsUnit ((u*D : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    have hunit := hnQ.map (algebraMap ℚ (V.T r))
    rw [map_natCast] at hunit
    have hy0 : y = 0 := hunit.mul_right_injective (by
      change ((u*D : ℕ) : V.T r) * y = _ * 0
      rw [mul_zero, ← nsmul_eq_mul]; exact he.trans hzero)
    exact ⟨1, p.property.not_dvd_one, by rw [hy0, smul_zero, smul_zero]; exact (V.toT r).range.zero_mem⟩

private theorem clear_localOrderSpan (V : Presentation P R) (r : ℕ+) (p : Nat.Primes)
    {y : V.T r} (hy : y ∈ Submodule.span ℤ (localOrderTerms V r p)) :
    ∃ u : ℕ, ¬p.val ∣ u ∧ u • (orderDenominator r • y) ∈ (V.toT r).range := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact clear_localOrderTerm V r p hy
  | zero => exact ⟨1, p.property.not_dvd_one, by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨u, hu, ha'⟩ := ia
    obtain ⟨v, hv, hb'⟩ := ib
    refine ⟨u*v, fun h => (p.property.dvd_mul.mp h).elim hu hv, ?_⟩
    rw [smul_add, smul_add]
    apply (V.toT r).range.add_mem
    · rw [mul_comm, mul_smul]; exact (V.toT r).range.nsmul_mem ha' _
    · rw [mul_smul]; exact (V.toT r).range.nsmul_mem hb' _
  | smul c a ha ia =>
    obtain ⟨u, hu, ha'⟩ := ia
    refine ⟨u, hu, ?_⟩
    rw [smul_comm (orderDenominator r) c, smul_comm u c]
    exact (V.toT r).range.zsmul_mem ha' _

private theorem integral_of_local_multiples {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : L) (hx : ∀ p : Nat.Primes, ∃ u : ℕ, ¬p.val ∣ u ∧ u • x ∈ f.range) :
    x ∈ f.range := by
  let I : Ideal ℤ := f.range.toAddSubgroup.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ L x)
  let d := Submodule.IsPrincipal.generator I
  have hd : Ideal.span {d} = I := Ideal.span_singleton_generator I
  have hu : d.natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨u, hu, hux⟩ := hx ⟨p, hp⟩
    have hI : (u : ℤ) ∈ I := by
      change (u : ℤ) • x ∈ f.range
      simpa only [natCast_zsmul] using hux
    have hdu : d ∣ (u : ℤ) := Ideal.mem_span_singleton.mp (hd.symm ▸ hI)
    exact hu (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hpd).trans hdu))
  have ht := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I)
    (Int.isUnit_iff_natAbs_eq.mpr hu)
  have h1 : (1 : ℤ) ∈ I := ht ▸ Submodule.mem_top
  change (1 : ℤ) • x ∈ f.range at h1
  rwa [one_smul] at h1

private theorem order_fraction_trunc (X : OrderRing U A) (k : ℕ) :
    Nonempty (trunc (U.toAmbient.Bf U.J) (k+1) ≃ₐ[P] trunc A (k+1)) := by
  cases X with
  | onB V => exact ⟨(AlgEquiv.ofBijective _ (fractional_trunc V k)).symm⟩
  | onD V => exact ⟨(AlgEquiv.ofBijective _ (fractional_trunc V k)).symm.trans
      (AlgEquiv.ofBijective _ (completion_trunc V k))⟩
  | localB V poly => exact ⟨AlgEquiv.refl⟩
  | localD V poly => exact ⟨AlgEquiv.ofBijective _ (local_completion_trunc U poly k)⟩

private theorem tau_fraction_value (X : OrderRing U A) (r : ℕ+) (z : A) :
    ∃ f : U.toAmbient.Bf U.J →+* U.T r, f.comp (algebraMap P _) = U.toT r ∧
      X.tau r z ∈ f.range := by
  obtain ⟨_ | k, hk⟩ := r
  · exact (Nat.lt_irrefl 0 hk).elim
  let r : ℕ+ := ⟨k+1, hk⟩
  obtain ⟨e⟩ := order_fraction_trunc X k
  let B := U.toAmbient.Bf U.J
  let t := algebraMap S P h
  let s := algebraMap P A t
  have ht : t ∈ U.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hs : X.tau r s ^ (k+1) = 0 := by
    rw [X.tau_coeff, ← map_pow]
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk (U.a ^ (k+1)) (t ^ (k+1))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ht _), map_zero]
  have hc : level s (k+1) ≤ RingHom.ker (X.tau r) := by
    rw [level, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      map_pow, hs]
  let g : trunc A (k+1) →+* U.T r := Ideal.Quotient.lift _ (X.tau r) (fun _ h => hc h)
  let f := g.comp (e.toRingHom.comp (reduction B (k+1)))
  refine ⟨f, RingHom.ext (fun b => ?_), ?_⟩
  · exact (congrArg g (e.commutes b)).trans (X.tau_coeff r b)
  · obtain ⟨b, hb⟩ := (Ideal.Quotient.mk_surjective (I := level _ (k+1))) (e.symm (reduction A (k+1) z))
    exact ⟨b, congrArg g ((congrArg e hb).trans (e.apply_symm_apply _))⟩

end

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. Multiplying the order-r value of any element of A
by the uniform denominator gives the class of a single integral coefficient. -/
theorem OrderRing.denominator_tau (X : OrderRing U A) (r : ℕ+) (z : A) :
    ∃ a : P, U.toT r a = orderDenominator r • X.tau r z := by
  obtain ⟨f, hf, b, hb⟩ := tau_fraction_value X r z
  rw [← hb]
  exact integral_of_local_multiples _ _ (fun p => clear_localOrderSpan U r p (tensor_expansion U r p f hf b))

section

private theorem reduce_intrinsic {T : Type*} [CommRing T] (V : Presentation P R)
    (ρ : T →+* V.C) (r : ℕ) (z : T)
    (e : V.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1) (he : Function.Injective e)
    (hc : e.comp (algebraMap P V.C) =
      Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P (trunc (CommAlgCat.of P P) 1)))
    (hz : Algebra.TensorProduct.includeRight (A := ℚ) (R := ℤ) z ∈
      ((RingHom.ker (V.specialAug.comp ρ)).map
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ r) :
    e (ρ z) ∈ ((RingHom.ker V.reducedEpsilon).map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ r := by
  let B := ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1
  let g := AlgHom.liftEquiv ℤ ℚ T B (e.comp ρ).toIntAlgHom
  have hg : g.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = e.comp ρ :=
    RingHom.ext (rational_lift_includeRight (e.comp ρ))
  have hle : (RingHom.ker (V.specialAug.comp ρ)).map (e.comp ρ) ≤
      (RingHom.ker V.reducedEpsilon).map
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom := by
    rw [← Ideal.map_map, ← RingHom.comap_ker, ← rational_specialAug V e he hc]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hz' := Ideal.mem_map_of_mem g.toRingHom hz
  rw [Ideal.map_pow, Ideal.map_map, hg] at hz'
  have hgz : g.toRingHom (Algebra.TensorProduct.includeRight z) = e (ρ z) :=
    rational_lift_includeRight (e.comp ρ) z
  rw [hgz] at hz'
  exact Ideal.pow_right_mono hle r hz'

private theorem order_embedding (X : OrderRing U A) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∃ e : U.C →+* ℚ ⊗[ℤ] P₀, Function.Injective e ∧
      e.comp (algebraMap P U.C) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) := by
  cases X with
  | onD V | onB V => exact integral_fiber_embedding V
  | localD V poly | localB V poly => exact local_integral_fiber_embedding U poly

private theorem reduce_order (X : OrderRing U A) (r : ℕ+) {z : A} (hz : z ∈ X.F r) :
    X.rho z ∈ U.barOrder r := by
  obtain ⟨e, he, hc⟩ := order_embedding X
  rw [← X.rational_intersection r e he hc]
  have h := reduce_intrinsic U X.rho (r : ℕ) z e he hc
  -- In the two uncompleted cases, test rational order after the completion map.
  cases X with
  | onD V =>
      have hp : z ∈ _ := (SetLike.ext_iff.mp (rationalOrder V r) z).mp hz
      exact h hp
  | onB V =>
      have hz' : toCompletion V.B z ∈ (OrderRing.onD V).F r := by
        obtain ⟨_ | k, hk⟩ := r
        · exact (Nat.lt_irrefl 0 hk).elim
        exact hz
      have hp := (SetLike.ext_iff.mp (rationalOrder V r) _).mp hz'
      exact reduce_intrinsic V.toPresentation V.rho r (toCompletion V.B z) e he hc hp
  | localD V poly =>
      exact h ((SetLike.ext_iff.mp (local_rationalOrder U poly r) z).mp hz)
  | localB V poly =>
      have hz' : toCompletion (U.toAmbient.Bf U.J) z ∈ (OrderRing.localD U poly).F r := by
        obtain ⟨_ | k, hk⟩ := r
        · exact (Nat.lt_irrefl 0 hk).elim
        exact hz
      have hp := (SetLike.ext_iff.mp (local_rationalOrder U poly r) _).mp hz'
      exact reduce_intrinsic U (U.localRho poly) r (toCompletion (U.toAmbient.Bf U.J) z) e he hc hp

private theorem rho_of_fiber_coeff (V : Presentation P R) (T : CommAlgCat.{u} P)
    (ρ : T →+* V.C) (e : trunc T 1 ≃ₐ[P] V.C)
    (he : ρ = e.toRingHom.comp (reduction T 1)) (x : P) :
    ρ (algebraMap P T x) = algebraMap P V.C x := by
  rw [he, RingHom.comp_apply]
  exact e.commutes x

private theorem rho_coeff (X : OrderRing U A) (x : P) :
    X.rho (algebraMap P A x) = algebraMap P U.C x := by
  cases X with
  | onD V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact rho_of_fiber_coeff V.toPresentation V.D V.rho e he x
  | onB V =>
      obtain ⟨e, he⟩ := V.rho_factors
      have hg := (toCompletion V.B).commutes x
      exact (congrArg V.rho hg).trans (rho_of_fiber_coeff V.toPresentation V.D V.rho e he x)
  | localD V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact rho_of_fiber_coeff U _ _ e he x
  | localB V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      have hg := (toCompletion (U.toAmbient.Bf U.J)).commutes x
      exact (congrArg (U.localRho poly) hg).trans (rho_of_fiber_coeff U _ _ e he x)

private theorem rho_surjective (X : OrderRing U A) : Function.Surjective X.rho := by
  have hcomp {T : CommAlgCat.{u} P}
      (e : trunc (completed T) 1 ≃ₐ[P] U.C) (ρ : completed T →+* U.C)
      (he : ρ = e.toRingHom.comp (reduction (completed T) 1))
      (htr : Function.Surjective (truncMap (toCompletion T) 1)) :
      Function.Surjective (ρ.comp (toCompletion T).toRingHom) := by
    intro c
    obtain ⟨b, hb⟩ := htr (e.symm c)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨x, (congrArg (· (toCompletion T x)) he).trans
      ((congrArg e hb).trans (e.apply_symm_apply c))⟩
  cases X with
  | onD V =>
      obtain ⟨e, he⟩ := V.rho_factors
      rw [show (OrderRing.onD V).rho = V.rho from rfl, he]
      exact e.surjective.comp Ideal.Quotient.mk_surjective
  | onB V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact hcomp e V.rho he (completion_trunc V 0).surjective
  | localD V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      rw [show (OrderRing.localD U poly).rho = U.localRho poly from rfl, he]
      exact e.surjective.comp Ideal.Quotient.mk_surjective
  | localB V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact hcomp e (U.localRho poly) he (local_completion_trunc U poly 0).surjective

private theorem mem_F_iff (X : OrderRing U A) (r : ℕ+) (z : A) :
    z ∈ X.F r ↔ X.tau r z = 0 := by
  obtain ⟨_ | k, hk⟩ := r
  · exact (Nat.lt_irrefl 0 hk).elim
  exact RingHom.mem_ker

end

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. Every divided-order-r element, multiplied by Mᵣ,
has an integral lift of rational order r. -/
theorem OrderRing.denominator_lift (X : OrderRing U A) (r : ℕ+) :
    (((orderDenominator r : U.C) • U.barOrder r : Ideal U.C) : Set U.C) ⊆
      X.rho '' (X.F r : Set A) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨z, hz⟩ := rho_surjective X c
  obtain ⟨a, ha⟩ := X.denominator_tau r z
  let t := orderDenominator r • z - algebraMap P A a
  have ht : t ∈ X.F r := by
    exact (mem_F_iff X r t).mpr (by rw [show t = _ from rfl, map_sub, map_nsmul, X.tau_coeff, ha, sub_self])
  have hc' : algebraMap P U.C a ∈ U.barOrder r := by
    have ht' := reduce_order X r ht
    have hρt : X.rho t = orderDenominator r • c - algebraMap P U.C a := by
      simp only [t, map_sub, map_nsmul, hz, rho_coeff]
    rw [hρt] at ht'
    simpa only [sub_sub_cancel] using
      (U.barOrder r).sub_mem ((U.barOrder r).nsmul_mem hc (orderDenominator r)) ht'
  let P₀ := trunc (CommAlgCat.of P P) 1
  let j := RingHom.ker U.reducedEpsilon
  let q := Ideal.Quotient.mk (j ^ (r : ℕ))
  obtain ⟨e, he, hcoeff⟩ := order_embedding X
  rw [← X.rational_intersection r e he hcoeff] at hc'
  have hc'' : Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (algebraMap P P₀ a) ∈
      (j.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ (r : ℕ) := by
    have h := RingHom.congr_fun hcoeff a
    exact h ▸ hc'
  have hker : RingHom.ker (rationalMap q).toRingHom =
      (j.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ (r : ℕ) := by
    rw [rationalMap_ker q Ideal.Quotient.mk_surjective, show RingHom.ker q = j ^ (r : ℕ)
      from Ideal.mk_ker, Ideal.map_pow]
  rw [← hker, RingHom.mem_ker] at hc''
  have := X.ordinary_quotient_torsionFree r
  have hqzero : q (algebraMap P P₀ a) = 0 := by
    apply (map_eq_zero_iff _ (rational_includeRight_injective (P₀ ⧸ j ^ (r : ℕ)))).mp
    exact (rationalMap_includeRight q _).symm.trans hc''
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hqzero
  have hj : (U.J ^ (r : ℕ)).map (algebraMap P P₀) = j ^ (r : ℕ) := by
    rw [Ideal.map_pow, U.map_J_eq_ker_reducedEpsilon]
  rw [← hj] at hmem
  obtain ⟨b, hb, hab⟩ := (Ideal.mem_map_iff_of_surjective (algebraMap P P₀)
    Ideal.Quotient.mk_surjective).mp hmem
  refine ⟨t + algebraMap P A b, (X.F r).add_mem ht ?_, ?_⟩
  · apply (mem_F_iff X r _).mpr
    rw [X.tau_coeff]
    have hb' : b ∈ U.a ^ (r : ℕ) :=
      Ideal.pow_right_mono (le_sup_left : U.J ≤ U.a) _ hb
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hb'
    exact (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)) hzero).trans (map_zero _)
  · have hab' : algebraMap P U.C b = algebraMap P U.C a :=
      congrArg U.specialEnvelope.algebraMap.toRingHom hab
    simp only [map_add, rho_coeff, t, map_sub, hz, hab', sub_add_cancel, nsmul_eq_mul,
      smul_eq_mul, map_mul, map_natCast]

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. Every rational-order-r element reduces into divided order r. -/
theorem OrderRing.reduce_F_le (X : OrderRing U A) (r : ℕ+) :
    X.F r ≤ (U.barOrder r).comap X.rho :=
  fun _ hz => reduce_order X r hz

section

private theorem special_h_zero (V : Presentation P R) :
    algebraMap P V.C (algebraMap S P h) = 0 := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  have hzero : algebraMap P P₀ (algebraMap S P h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [level, pow_one, Algebra.algebraMap_self_apply] using
        (Ideal.mem_span_singleton_self (algebraMap S P h)))
  exact (congrArg V.specialEnvelope.algebraMap.toRingHom hzero).trans (map_zero _)

private theorem two_mul_injective (V : Setup P R) :
    Function.Injective ((2 : V.toPresentation.C) * ·) := by
  obtain ⟨e, he, _⟩ := integral_fiber_embedding V
  intro a b hab
  apply he
  let B := ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1
  have hu' : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by decide)
  have hu : IsUnit (2 : ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1) :=
    (map_ofNat (algebraMap ℚ B) 2) ▸ hu'.map (algebraMap ℚ B)
  apply hu.mul_left_cancel
  simpa only [map_mul, map_ofNat] using congrArg e hab

private theorem toric_equation :
    ∃ s : toric_minus_setup.choose.indices, toric_minus_setup.choose.x s = Polynomial.X + 1 := by
  let V := toric_minus_setup.choose
  have hi : (0 : ℕ) ∈ V.indices := toric_minus_setup.choose_spec.1.symm ▸ Nat.zero_lt_one
  exact ⟨⟨0, hi⟩, toric_minus_setup.choose_spec.2.2.1 _⟩

private theorem toric_x_mem (V : Setup (Polynomial S) S) {s : V.indices}
    (hs : V.x s = Polynomial.X + 1) : Polynomial.X + 1 ∈ V.toPresentation.J := by
  rw [← hs, show V.toPresentation.J = Ideal.span (Set.range V.x) from V.generates.symm]
  exact Ideal.subset_span (Set.mem_range_self s)

private theorem toric_lift_relation (V : Setup (Polynomial S) S) (s : V.indices)
    (hs : V.x s = Polynomial.X + 1)
    (hT : V.lambda.adams 2 Polynomial.X = Polynomial.X ^ 2) :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let a := algebraMap (Polynomial S) V.D
    (2 + a (Polynomial.C h)) * (V.factorToD p (V.generator p s) + a Polynomial.X) =
      a (Polynomial.X + 1) ^ 2 + a (Polynomial.C h) * a Polynomial.X := by
  intro p a
  let i := algebraMap (Polynomial S) (V.E p)
  have hrel : V.factorToD p ((2 + i (Polynomial.C h)) * V.generator p s) =
      V.factorToD p (i (Polynomial.X ^ 2 + 1)) :=
    congrArg (V.factorToD p) (minus_relation V s hs hT)
  have hr : (2 + a (Polynomial.C h)) * V.factorToD p (V.generator p s) =
      a Polynomial.X ^ 2 + 1 := by
    simpa only [i, a, map_mul, map_ofNat, AlgHom.commutes, map_add, map_pow, map_one] using hrel
  rw [mul_add, hr, map_add, map_one]
  ring

end

/-- Paper: Complete Example I.1.3.2.2, p. 37. The named lift of the divided square is u+T,
where u is the generator of the 2-factor for the toric equation T+1. -/
theorem minus_divided_square_lift :
    let V := toric_minus_setup.choose
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    let x := algebraMap (Polynomial S) V.toPresentation.C (Polynomial.X + 1)
    ∃ s : V.indices, V.x s = Polynomial.X + 1 ∧
      V.rho (V.factorToD p (V.generator p s) + algebraMap (Polynomial S) V.D Polynomial.X) =
        V.toPresentation.specialEnvelope.object.dividedPowers.dpow 2 x := by
  intro V p x
  obtain ⟨s, hs⟩ := toric_equation
  refine ⟨s, hs, two_mul_injective V ?_⟩
  let X := OrderRing.onD V
  have hh : X.rho (algebraMap (Polynomial S) V.D (Polynomial.C h)) = 0 :=
    (rho_coeff X _).trans (special_h_zero V.toPresentation)
  have hx : x ∈ V.toPresentation.specialEnvelope.object.ideal :=
    V.toPresentation.specialEnvelope.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (toric_x_mem V hs)))
  let a := algebraMap (Polynomial S) V.D
  have hrel : X.rho ((2 + a (Polynomial.C h)) *
      (V.factorToD p (V.generator p s) + a Polynomial.X)) =
      X.rho (a (Polynomial.X + 1) ^ 2 + a (Polynomial.C h) * a Polynomial.X) :=
    congrArg X.rho (toric_lift_relation V s hs (toric_minus_setup.choose_spec.2.2.2 2 (by decide)))
  have hsq : 2 * X.rho (V.factorToD p (V.generator p s) + a Polynomial.X) = x ^ 2 := by
    simpa only [a, x, map_mul, map_add, map_ofNat, hh, add_zero, map_pow, zero_mul,
      rho_coeff] using hrel
  exact hsq.trans (V.toPresentation.specialEnvelope.object.dividedPowers.factorial_mul_dpow_eq_pow
    (n := 2) hx).symm

section

private theorem coeff_mem_F (X : OrderRing U A) (r : ℕ+) {x : P}
    (hx : x ∈ U.a ^ (r : ℕ)) : algebraMap P A x ∈ X.F r := by
  apply (mem_F_iff X r _).mpr
  rw [X.tau_coeff]
  exact (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _)

private theorem setup_rho_ker (V : Setup P R) :
    RingHom.ker V.rho = Ideal.span {algebraMap P V.D (algebraMap S P h)} := by
  obtain ⟨e, he⟩ := V.rho_factors
  rw [he, RingHom.ker_comp_of_injective _ e.injective]
  exact Ideal.mk_ker.trans (pow_one _)

private def toric_special_eval :
    (S ⧸ level (algebraMap S S h) 1) ≃+* ℤ := by
  have heq : level (algebraMap S S h) 1 =
      Ideal.span {Polynomial.C (↑(1 : ℤˣ) : ℤ) * Polynomial.X - Polynomial.C (1 : ℤ)} := by
    rw [level, pow_one, Algebra.algebraMap_self_apply, h, Units.val_one, map_one, one_mul]
  exact (Ideal.quotEquivOfEq heq).trans (quotientUnitLinearEquiv (1 : ℤˣ) 1).toRingEquiv

end

/-- Paper: Complete Example I.1.3.2.2, p. 37. In the toric T = −1 presentation the divided
square of the class of T+1 has no lift of rational order two. -/
theorem minus_divided_square_no_lift :
    let V := toric_minus_setup.choose
    let x := algebraMap (Polynomial S) V.toPresentation.C (Polynomial.X + 1)
    V.toPresentation.specialEnvelope.object.dividedPowers.dpow 2 x ∉
      V.rho '' ((OrderRing.onD V).F 2 : Set V.D) := by
  intro V x hz
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let X := OrderRing.onD V
  let a := algebraMap (Polynomial S) V.D
  let H := a (Polynomial.C h)
  obtain ⟨z, hz, hρz⟩ := hz
  obtain ⟨s, hs, hρb⟩ := minus_divided_square_lift
  let b := V.factorToD p (V.generator p s) + a Polynomial.X
  have hρb' : V.rho b = V.toPresentation.specialEnvelope.object.dividedPowers.dpow 2 x := hρb
  have hdiff : z - b ∈ RingHom.ker V.rho :=
    RingHom.mem_ker.mpr ((map_sub V.rho z b).trans (sub_eq_zero.mpr (hρz.trans hρb'.symm)))
  rw [setup_rho_ker] at hdiff
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hdiff
  have hzform : z = b + H * w := by
    have hw' : H * w = z - b := hw.symm
    linear_combination -hw'
  have hb : (2 + H) * b = a (Polynomial.X + 1) ^ 2 + H * a Polynomial.X :=
    toric_lift_relation V s hs (toric_minus_setup.choose_spec.2.2.2 2 (by decide))
  have hcoef : a (Polynomial.X + 1) ^ 2 ∈ X.F 2 := by
    have hm : a ((Polynomial.X + 1) ^ 2) ∈ X.F 2 :=
      coeff_mem_F X (2 : ℕ+) (Ideal.pow_mem_pow (Ideal.mem_sup_left (toric_x_mem V hs)) 2)
    rwa [map_pow] at hm
  let y := a Polynomial.X + (2 + H) * w
  have hhy : H * y = (2 + H) * z - a (Polynomial.X + 1) ^ 2 := by
    dsimp only [y]
    rw [hzform, add_mul, mul_add (2 + H), hb]
    ring
  have hy : y ∈ X.F 1 := by
    rw [← X.F_colon_h 1, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm y]
    exact hhy ▸ ((X.F 2).sub_mem ((X.F 2).mul_mem_left _ hz) hcoef)
  have hy' := X.reduce_F_le (1 : ℕ+) hy
  have hbar : V.toPresentation.barOrder 1 = RingHom.ker V.toPresentation.specialAug := by
    rw [Presentation.barOrder, DividedPowers.pdFiltration_one, V.toPresentation.ker_specialAug]
  have hyρ : X.rho y ∈ RingHom.ker V.toPresentation.specialAug :=
    hbar ▸ (show X.rho y ∈ V.toPresentation.barOrder 1 from hy')
  have hzero : V.augmentation y = 0 := RingHom.mem_ker.mp hyρ
  let e := toric_special_eval
  let f := e.toRingHom.comp V.augmentation
  have ha (u : Polynomial S) : V.augmentation (a u) = Ideal.Quotient.mk _ (V.ε u) :=
    RingHom.congr_fun (augmentation_coeff V.toPresentation V.D V.rho_factors.choose V.rho
      V.rho_factors.choose_spec) u
  have hfT : f (a Polynomial.X) = -1 := by
    change e.toRingHom (V.augmentation (a Polynomial.X)) = _
    rw [ha, show V.ε Polynomial.X = -1 from toric_minus_setup.choose_spec.2.1,
      map_neg, map_one, map_neg, map_one]
  have hfH : f H = 0 := by
    have hh : V.rho H = 0 := (rho_coeff X _).trans (special_h_zero V.toPresentation)
    change e.toRingHom (V.augmentation H) = _
    rw [Setup.augmentation_eq, RingHom.comp_apply, hh, map_zero, map_zero]
  have hc : f y = 0 := (congrArg e hzero).trans (map_zero e)
  have : -1 + 2 * f w = 0 := by
    simpa only [y, map_add, map_mul, map_ofNat, hfT, hfH, add_zero] using hc
  omega

section

private theorem special_d_eval (V : Presentation P R) (n : ℕ) :
    algebraMap P V.C (algebraMap S P (d n)) = (n.factorial : V.C) := by
  let f := (algebraMap P V.C).comp (algebraMap S P)
  have hq : f Polynomial.X = 1 := sub_eq_zero.mp (by
    have hh : f h = 0 := special_h_zero V
    rwa [h, map_sub, map_one] at hh)
  have hqInt (i : ℕ) : f (qInt (i + 1)) = ((i + 1 : ℕ) : V.C) := by
    simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_one]
  change f (d n) = _
  rw [d_eq_prod, map_prod, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  exact Finset.prod_congr rfl (fun i _ => hqInt i)

end

/-- Paper: Complete Example I.1.3.2.2, p. 37. Even the doubled divided square is missed by
the q-factorial multiple G₂ in the same toric presentation. -/
theorem minus_twice_divided_square_not_in_G_image :
    let V := toric_minus_setup.choose
    let x := algebraMap (Polynomial S) V.toPresentation.C (Polynomial.X + 1)
    let levelTwo : Ideal V.D :=
      algebraMap (Polynomial S) V.D (Polynomial.C (d 2)) • (OrderRing.onD V).F 2
    2 • V.toPresentation.specialEnvelope.object.dividedPowers.dpow 2 x ∉
      V.rho '' (levelTwo : Set V.D) := by
  intro V x levelTwo hz
  obtain ⟨z, hz, hr⟩ := hz
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hd : V.rho (algebraMap (Polynomial S) V.D (Polynomial.C (d 2))) = 2 :=
    (rho_coeff (OrderRing.onD V) _).trans (special_d_eval V.toPresentation 2)
  let c : V.toPresentation.C := V.toPresentation.specialEnvelope.object.dividedPowers.dpow 2 x
  have hρ : 2 * V.rho w = 2 * c := by
    have hr' : V.rho (algebraMap (Polynomial S) V.D (Polynomial.C (d 2)) • w) =
        (2 : ℕ) • c := hr
    simpa only [smul_eq_mul, map_mul, hd, nsmul_eq_mul, Nat.cast_ofNat] using hr'
  exact minus_divided_square_no_lift ⟨w, hw, two_mul_injective V hρ⟩

/-- Paper: Complete Definition I.1.3.3.1, p. 38. The q-factorial multiple of rational order n.
The filtration starts at the unit ideal. -/
@[expose] def OrderRing.G (X : OrderRing U A) : ℕ → Ideal A
  | 0 => ⊤
  | n+1 => algebraMap P A (algebraMap S P (d (n+1))) • X.F (n+1)

/-- Paper: Complete Definition I.1.3.3.1, p. 38. Intersect G at the ceiling of n/3 with the
inverse image of n! times divided order n on the special fibre. -/
@[expose] def OrderRing.H (X : OrderRing U A) : ℕ → Ideal A
  | 0 => ⊤
  | n+1 => X.G ((n + 1) ⌈/⌉ 3) ⊓
      ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (n+1)).comap X.rho

section

private theorem onB_F (V : Setup P R) (n : ℕ) :
    (OrderRing.onB V).F n = ((OrderRing.onD V).F n).comap (toCompletion V.B).toRingHom := by
  cases n with
  | zero => exact Ideal.comap_top.symm
  | succ n => rfl

private theorem localB_F (V : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (n : ℕ) :
    (OrderRing.localB V poly).F n = ((OrderRing.localD V poly).F n).comap
      (toCompletion (V.toAmbient.Bf V.J)).toRingHom := by
  cases n with
  | zero => exact Ideal.comap_top.symm
  | succ n => rfl

private theorem F_antitone (X : OrderRing U A) : Antitone X.F := by
  intro i j hij
  cases X with
  | onD V =>
      rw [rationalOrder, rationalOrder]
      exact Ideal.comap_mono (Ideal.pow_le_pow_right hij)
  | onB V =>
      rw [onB_F, onB_F, rationalOrder, rationalOrder]
      exact Ideal.comap_mono (Ideal.comap_mono (Ideal.pow_le_pow_right hij))
  | localD V poly =>
      rw [local_rationalOrder, local_rationalOrder]
      exact Ideal.comap_mono (Ideal.pow_le_pow_right hij)
  | localB V poly =>
      rw [localB_F, localB_F, local_rationalOrder, local_rationalOrder]
      exact Ideal.comap_mono (Ideal.comap_mono (Ideal.pow_le_pow_right hij))

end

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The q-factorial multiples decrease with n. -/
theorem OrderRing.G_antitone (X : OrderRing U A) : Antitone X.G := by
  intro i j hij
  cases i with
  | zero => exact le_top
  | succ i =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero i hij).elim
      | succ j =>
          have hd : d (i+1) ∣ d (j+1) := by
            simpa only [d_eq_prod] using
              (Finset.prod_dvd_prod_of_subset _ _ (fun k => qInt (k+1)) (Finset.range_mono hij))
          let a := (algebraMap P A).comp (algebraMap S P)
          obtain ⟨e, he⟩ := map_dvd a hd
          intro x hx
          obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
            ⟨e * y, (X.F (i+1)).mul_mem_left _ (F_antitone X hij hy),
              by simpa only [a, RingHom.comp_apply, smul_eq_mul, ← mul_assoc] using
                congrArg (· * y) he.symm⟩

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The ideals of the q-PD adic filtration decrease with n. -/
theorem OrderRing.H_antitone (X : OrderRing U A) : Antitone X.H := by
  intro i j hij
  cases i with
  | zero => exact le_top
  | succ i =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero i hij).elim
      | succ j =>
          have hc := (gc_smul_ceilDiv (by decide : (0 : ℕ) < 3)).monotone_l hij
          exact inf_le_inf (X.G_antitone hc) (Ideal.comap_mono ((pdSystem _).anti hij))

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The decreasing ideals G of B or D as a system for completion. -/
@[expose] def OrderRing.GSystem (X : OrderRing U A) : Masullo.System A :=
  ⟨X.G, X.G_antitone⟩

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The q-PD adic ideals H of B or D as a system for completion. -/
@[expose] def OrderRing.HSystem (X : OrderRing U A) : Masullo.System A :=
  ⟨X.H, X.H_antitone⟩

section

private theorem ceil_third_le (n : ℕ) : n ⌈/⌉ 3 ≤ n :=
  (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mpr (by omega)

private theorem rho_d (X : OrderRing U A) (n : ℕ) :
    X.rho (algebraMap P A (algebraMap S P (d n))) = (n.factorial : U.C) :=
  (rho_coeff X _).trans (special_d_eval U n)

private theorem G_pos (X : OrderRing U A) {n : ℕ} (hn : 0 < n) :
    X.G n = algebraMap P A (algebraMap S P (d n)) • X.F n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => rfl

end

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. Every q-factorial multiple of order n belongs to Hₙ. -/
theorem OrderRing.G_le_H (X : OrderRing U A) (n : ℕ) : X.G n ≤ X.H n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
      refine le_inf (X.G_antitone (ceil_third_le (n+1))) ?_
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
      exact (Submodule.mem_smul_pointwise_iff_exists
        (X.rho (algebraMap P A (algebraMap S P (d (n+1))) • y))
        ((n+1).factorial : U.C) (U.barOrder (n+1))).mpr
        ⟨X.rho y, X.reduce_F_le (⟨n+1, Nat.succ_pos n⟩ : ℕ+) hy,
          by simp only [smul_eq_mul, map_mul, rho_d]⟩

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. Hₙ lies in G at the ceiling of n/3. -/
theorem OrderRing.H_le_G (X : OrderRing U A) (n : ℕ) : X.H n ≤ X.G (n ⌈/⌉ 3) := by
  cases n with
  | zero => simp only [zero_ceilDiv, OrderRing.H, OrderRing.G, le_refl]
  | succ n => exact inf_le_left

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. The actual image under reduction of the nth
open ideal is precisely n! times the nth divided power ideal. -/
theorem OrderRing.rho_image_H (X : OrderRing U A) (n : ℕ) :
    X.rho '' (X.H n : Set A) =
      ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level n : Set U.C) := by
  cases n with
  | zero =>
      have hz : (pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level 0 = ⊤ := by
        have hb : U.barOrder 0 = ⊤ := U.specialEnvelope.object.dividedPowers.pdFiltration_zero
        change ((Nat.factorial 0 : U.C) • U.barOrder 0 : Ideal U.C) = ⊤
        rw [hb, Nat.factorial_zero, Nat.cast_one, one_smul]
      rw [hz, OrderRing.H]
      exact Set.image_univ_of_surjective (rho_surjective X)
  | succ n =>
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      · intro y hy
        let r := (n+1) ⌈/⌉ (3 : ℕ)
        have hrPos : 0 < r := by
          have h := le_smul_ceilDiv (β := ℕ) (b := n+1) (by decide : (0 : ℕ) < 3)
          change n + 1 ≤ 3 * r at h
          omega
        let rp : ℕ+ := ⟨r, hrPos⟩
        have hr : r ≤ n+1 := ceil_third_le _
        have hr3 : 3 * r ≤ n+3 := by
          have h := Nat.div_mul_le_self (n+3) 3
          have he : r = (n+3) / 3 := by
            rw [show r = (n+1) ⌈/⌉ (3 : ℕ) from rfl, Nat.ceilDiv_eq_add_pred_div]
            omega
          rw [he, mul_comm]
          exact h
        have hd : r.factorial * orderDenominator rp ∣ (n+1).factorial := by
          exact (Nat.factorial_mul_factorial_dvd_factorial_add r (2*r-2)).trans
            (Nat.factorial_dvd_factorial (by omega))
        obtain ⟨k, hk⟩ := hd
        have hy' : y ∈ (((n+1).factorial : U.C) • U.barOrder (n+1) : Ideal U.C) := hy
        obtain ⟨c, hc, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy'
        have hc' : c ∈ U.barOrder r :=
          U.specialEnvelope.object.dividedPowers.pdFiltration_antitone hr hc
        obtain ⟨z, hz, hρz⟩ := X.denominator_lift rp
          (Submodule.smul_mem_pointwise_smul _ _ _ hc')
        let a := algebraMap P A (algebraMap S P (d r))
        let b := a * ((k : A) * z)
        have hG : b ∈ X.G r := by
          rw [G_pos X hrPos]
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
            ⟨_, (X.F r).mul_mem_left (k : A) hz, rfl⟩
        have hρ : X.rho b = ((n+1).factorial : U.C) • c := by
          have hρa : X.rho a = (r.factorial : U.C) := rho_d X r
          have hk' := congrArg (fun m : ℕ => (m : U.C)) hk
          simp only [Nat.cast_mul] at hk'
          rw [show b = a * ((k : A) * z) from rfl, map_mul, map_mul, map_natCast, hρa,
            hρz, smul_eq_mul, smul_eq_mul, hk']
          ring
        have hb : X.rho b ∈ ((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level
            (n+1) : Set U.C) := hρ.symm ▸ hy
        exact ⟨b, ⟨hG, hb⟩, hρ⟩

section Maps
variable {P' : Type*} [CommRing P'] [Algebra S P'] {R' : Type*} [CommRing R'] [Algebra S R']

section

private theorem map_F_over {V : Presentation P' R'} {A' : CommAlgCat P'}
    (X : OrderRing U A) (Y : OrderRing V A')
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (g : A →+* A')
    (over : g.comp (algebraMap P A) = (algebraMap P' A').comp f.toRingHom)
    (n : ℕ) : X.F n ≤ (Y.F n).comap g := by
  cases n with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ k =>
      let r : ℕ+ := ⟨k+1, Nat.succ_pos k⟩
      have ha : U.a.map f.toRingHom ≤ V.a := Ideal.map_le_iff_le_comap.mpr f.carries
      let f₀ : P ⧸ U.a ^ (k+1) →+* P' ⧸ V.a ^ (k+1) :=
        Ideal.quotientMap _ f.toRingHom (Ideal.map_le_iff_le_comap.mp (by
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono ha (k+1)))
      let f₁ : U.T r →+* V.T r := (rationalMap f₀).toRingHom
      let l := (Y.tau r).comp g
      let m := f₁.comp (X.tau r)
      have hc (x : P) : l (algebraMap P A x) = m (algebraMap P A x) := by
        have ho := RingHom.congr_fun over x
        have hl : l (algebraMap P A x) = V.toT r (f.toRingHom x) :=
          (congrArg (Y.tau r) ho).trans (Y.tau_coeff r _)
        have hm : m (algebraMap P A x) = V.toT r (f.toRingHom x) :=
          (congrArg (rationalMap f₀) (X.tau_coeff r x)).trans (rationalMap_includeRight f₀ _)
        exact hl.trans hm.symm
      have hU : algebraMap S P h ∈ U.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have ht : (X.tau r) (algebraMap P A (algebraMap S P h)) ^ (k+1) = 0 := by
        rw [← map_pow, ← map_pow]
        exact (mem_F_iff X r _).mp (coeff_mem_F X r (Ideal.pow_mem_pow hU _))
      have hm : m (algebraMap P A (algebraMap S P h)) ^ (k+1) = 0 := by
        change (f₁ ((X.tau r) (algebraMap P A (algebraMap S P h)))) ^ (k+1) = 0
        rw [← map_pow, ht, map_zero]
      have h : l = m := order_hom_ext X k l m (by rw [hc]; exact hm) hm (RingHom.ext hc)
      intro z hz
      exact (mem_F_iff Y r (g z)).mpr ((RingHom.congr_fun h z).trans (by
        change f₁ ((X.tau r) z) = 0
        rw [(mem_F_iff X r z).mp hz, map_zero]))

private theorem map_special_filtration {V : Presentation P' R'} {A' : CommAlgCat P'}
    (X : OrderRing U A) (Y : OrderRing V A')
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (g : A →+* A')
    (over : g.comp (algebraMap P A) = (algebraMap P' A').comp f.toRingHom)
    (n : ℕ) :
    (((pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level n).comap X.rho) ≤
      (((pdSystem (R := V.C) V.specialEnvelope.object.dividedPowers).level n).comap Y.rho).comap g := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let P₀' := trunc (CommAlgCat.of P' P') 1
  let q := algebraMap P P₀
  let q' := algebraMap P' P₀'
  have hh : f.toRingHom (algebraMap S P h) = algebraMap S P' h := f.over h
  let I := level (algebraMap P (CommAlgCat.of P P) (algebraMap S P h)) 1
  let I' := level (algebraMap P' (CommAlgCat.of P' P') (algebraMap S P' h)) 1
  have hI : I.map f.toRingHom ≤ I' := by
    simp only [I, I', level, pow_one, Algebra.algebraMap_self_apply, Ideal.map_span,
      Set.image_singleton, hh, le_rfl]
  let f₀ : P₀ →+* P₀' := Ideal.quotientMap I' f.toRingHom (Ideal.map_le_iff_le_comap.mp hI)
  have hf₀ : f₀.comp q = q'.comp f.toRingHom := RingHom.ext fun _ => rfl
  have hh' : q' (algebraMap S P' h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [level, pow_one, Algebra.algebraMap_self_apply] using
        (Ideal.mem_span_singleton_self (algebraMap S P' h)))
  have hV : V.a.map q' = RingHom.ker V.reducedEpsilon := by
    rw [Presentation.a, Ideal.map_sup, V.map_J_eq_ker_reducedEpsilon, Ideal.map_span,
      Set.image_singleton, hh', Ideal.span_singleton_zero, sup_bot_eq]
  have ha : U.a.map f.toRingHom ≤ V.a := Ideal.map_le_iff_le_comap.mpr f.carries
  have hj : (RingHom.ker U.reducedEpsilon).map f₀ ≤ RingHom.ker V.reducedEpsilon := by
    rw [← U.map_J_eq_ker_reducedEpsilon, Ideal.map_map, hf₀, ← Ideal.map_map, ← hV]
    exact Ideal.map_mono ((Ideal.map_mono (le_sup_left : U.J ≤ U.a)).trans ha)
  obtain ⟨e, he, hc⟩ := order_embedding X
  obtain ⟨e', he', hc'⟩ := order_embedding Y
  let l := e'.comp (Y.rho.comp g)
  let m := (rationalMap f₀).toRingHom.comp (e.comp X.rho)
  have hcoeff (x : P) : l (algebraMap P A x) = m (algebraMap P A x) := by
    have ho := RingHom.congr_fun over x
    have hl : l (algebraMap P A x) = Algebra.TensorProduct.includeRight (q' (f.toRingHom x)) :=
      (congrArg (e'.comp Y.rho) ho).trans
        ((congrArg e' (rho_coeff Y _)).trans (RingHom.congr_fun hc' _))
    have hm : m (algebraMap P A x) = Algebra.TensorProduct.includeRight (f₀ (q x)) :=
      (congrArg (fun y => rationalMap f₀ (e y)) (rho_coeff X x)).trans
        ((congrArg (rationalMap f₀) (RingHom.congr_fun hc x)).trans (rationalMap_includeRight f₀ _))
    exact hl.trans ((congrArg Algebra.TensorProduct.includeRight (RingHom.congr_fun hf₀ x)).symm.trans hm.symm)
  have hm : m (algebraMap P A (algebraMap S P h)) = 0 :=
    (congrArg (fun y => rationalMap f₀ (e y))
      ((rho_coeff X _).trans (special_h_zero U))).trans
        ((congrArg (rationalMap f₀) (map_zero e)).trans (map_zero _))
  have h : l = m := order_hom_ext X 0 l m
    (by rw [pow_one, hcoeff]; exact hm) (by rw [pow_one]; exact hm) (RingHom.ext hcoeff)
  intro z hz
  have hz' : X.rho z ∈ ((n.factorial : U.C) • U.barOrder n : Ideal U.C) := hz
  obtain ⟨c, hcn, hzc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz'
  obtain ⟨w, hw⟩ := rho_surjective X c
  have hw' : e (X.rho w) ∈
      ((RingHom.ker U.reducedEpsilon).map
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ n := by
    rw [← X.rational_intersection n e he hc] at hcn
    exact hw.symm ▸ hcn
  have hmap : (((RingHom.ker U.reducedEpsilon).map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ n).map
      (rationalMap f₀).toRingHom ≤
      ((RingHom.ker V.reducedEpsilon).map
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ n := by
    rw [Ideal.map_pow, Ideal.map_map, show (rationalMap f₀).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp f₀ from RingHom.ext (rationalMap_includeRight f₀),
      ← Ideal.map_map]
    exact Ideal.pow_right_mono (Ideal.map_mono hj) _
  have hyw : Y.rho (g w) ∈ V.barOrder n := by
    rw [← Y.rational_intersection n e' he' hc']
    change l w ∈ ((RingHom.ker V.reducedEpsilon).map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom) ^ n
    rw [RingHom.congr_fun h w]
    exact hmap (Ideal.mem_map_of_mem _ hw')
  have hρ : Y.rho (g z) = (n.factorial : V.C) • Y.rho (g w) := by
    apply he'
    have hs : m z = (n.factorial : ℚ ⊗[ℤ] P₀') * m w := by
      change rationalMap f₀ (e (X.rho z)) = _ * rationalMap f₀ (e (X.rho w))
      rw [← hzc, hw, smul_eq_mul, map_mul, map_natCast, map_mul, map_natCast]
    exact (RingHom.congr_fun h z).trans (hs.trans (by
      rw [← RingHom.congr_fun h w]
      simp only [smul_eq_mul, map_mul, map_natCast]
      rfl))
  exact (Submodule.mem_smul_pointwise_iff_exists _ (n.factorial : V.C) (V.barOrder n)).mpr
    ⟨_, hyw, hρ.symm⟩

private theorem map_H_over {V : Presentation P' R'} {A' : CommAlgCat P'}
    (X : OrderRing U A) (Y : OrderRing V A')
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (g : A →+* A')
    (over : g.comp (algebraMap P A) = (algebraMap P' A').comp f.toRingHom)
    (n : ℕ) : X.H n ≤ (Y.H n).comap g := by
  have hG (i : ℕ) : X.G i ≤ (Y.G i).comap g := by
    cases i with
    | zero => exact le_of_eq Ideal.comap_top.symm
    | succ i =>
        intro z hz
        obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
        have hcoeff : g (algebraMap P A (algebraMap S P (d (i+1)))) =
            algebraMap P' A' (algebraMap S P' (d (i+1))) :=
          (RingHom.congr_fun over _).trans (congrArg (algebraMap P' A') (f.over _))
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨g y, map_F_over X Y f g over _ hy, by simp only [smul_eq_mul, map_mul, hcoeff]⟩
  cases n with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ n => intro z hz; exact ⟨hG _ hz.1, map_special_filtration X Y f g over _ hz.2⟩

private theorem completedMap_over {V : Presentation P' R'}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P) :
    f.completedMap (algebraMap P (completed (U.toAmbient.Bf U.J)) x) =
      algebraMap P' (completed (V.toAmbient.Bf V.J)) (f.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let z := algebraMap P (U.toAmbient.Ef U.J p) x
  have hz : (⟨f.localized p z, f.maps_fraction p z⟩ : V.toAmbient.Ef V.J p) =
      algebraMap P' (V.toAmbient.Ef V.J p) (f.toRingHom x) :=
    Subtype.ext (IsLocalization.map_eq _ _)
  have hl : toCompletion _ (U.toAmbient.includeFraction U.J p z) =
      algebraMap P (completed (U.toAmbient.Bf U.J)) x :=
    ((toCompletion _).comp (U.toAmbient.includeFraction U.J p)).commutes x
  rw [← hl, f.completedMap_apply, hz]
  exact ((toCompletion _).comp (V.toAmbient.includeFraction V.J p)).commutes _

private theorem setup_map_over (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) (x : P) :
    V.map W f (algebraMap P V.D x) = algebraMap P' W.D (f.toRingHom x) := by
  have hh := completedMap_over f x
  exact (congrArg (W.fractionEquiv.symm ∘ f.completedMap) (V.fractionEquiv.commutes x)).trans
    ((congrArg W.fractionEquiv.symm hh).trans (W.fractionEquiv.symm.commutes _))

end

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. A map of presentations preserves the q-PD
adic ideals on the original completions. -/
theorem Setup.map_H (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) (n : ℕ) :
    (OrderRing.onD V).H n ≤ ((OrderRing.onD W).H n).comap (V.map W f) := by
  exact map_H_over (OrderRing.onD V) (OrderRing.onD W) f _ (RingHom.ext (setup_map_over V W f)) n

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. On the uncompleted tensor product, the map to
the target completion also preserves H. -/
theorem Setup.map_H_from_B (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) (n : ℕ) :
    (OrderRing.onB V).H n ≤ ((OrderRing.onD W).H n).comap
      ((V.map W f).comp (toCompletion V.B).toRingHom) := by
  apply map_H_over (OrderRing.onB V) (OrderRing.onD W) f
  exact RingHom.ext fun x =>
    (congrArg (V.map W f) ((toCompletion V.B).commutes x)).trans (setup_map_over V W f x)

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. Compare the coefficient ring with the completed
fractional presentation on which Proposition 2.2.1 defines the induced map. -/
@[expose] def OrderRing.toFractionCompletion (X : OrderRing U A) : A →+* completed (U.toAmbient.Bf U.J) :=
  match X with
  | .onD V => V.fractionEquiv.toRingHom
  | .onB V => V.fractionEquiv.toRingHom.comp (toCompletion V.B).toRingHom
  | .localD _ _ => RingHom.id _
  | .localB V _ => (toCompletion (V.toAmbient.Bf V.J)).toRingHom

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. For either kind of presentation, a map on
coefficient rings over the ambient map which agrees on completion with the
induced map of Proposition 2.2.1 preserves H. This includes maps on B. -/
theorem OrderRing.map_H {V : Presentation P' R'} {A' : CommAlgCat P'}
    (X : OrderRing U A) (Y : OrderRing V A')
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J) (g : A →+* A')
    (over : g.comp (algebraMap P A) = (algebraMap P' A').comp f.toRingHom)
    (commutes : Y.toFractionCompletion.comp g = f.completedMap.comp X.toFractionCompletion)
    (n : ℕ) : X.H n ≤ (Y.H n).comap g := by
  clear commutes
  exact map_H_over X Y f g over n

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. For finite polynomial presentations the map on
the completed fractional algebras carries Hₙ into Hₙ. -/
theorem Presentation.local_map_H (V : Presentation P R) (W : Presentation P' R')
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (poly' : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P'))
    (f : PresentationMap V.toAmbient V.J W.toAmbient W.J) (n : ℕ) :
    (OrderRing.localD V poly).H n ≤ ((OrderRing.localD W poly').H n).comap f.completedMap :=
  map_H_over (OrderRing.localD V poly) (OrderRing.localD W poly') f f.completedMap
    (RingHom.ext (completedMap_over f)) n

section

open CategoryTheory Limits

private theorem fraction_tensor_desc (L : Ambient P) (J : Ideal P)
    {B : Type*} [CommRing B] [Algebra P B] (f : ∀ p : Nat.Primes, L.Ef J p →ₐ[P] B) :
    ∃ g : L.Bf J →ₐ[P] B, ∀ p x, g (L.includeFraction J p x) = f p x := by
  let F := fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p)
  let s := Set.range (fun t : Σ p : Nat.Primes, L.Ef J p => f t.1 t.2)
  let D := Algebra.adjoin P s
  let e : Shrink.{u} D ≃ₐ[P] D := Shrink.algEquiv P D
  let g (p : Nat.Primes) : L.Ef J p →ₐ[P] Shrink.{u} D :=
    e.symm.toAlgHom.comp ((f p).codRestrict D fun x => Algebra.subset_adjoin ⟨⟨p, x⟩, rfl⟩)
  let φ := Sigma.desc (f := F) (fun p => CommAlgCat.ofHom (g p))
  refine ⟨D.val.comp (e.toAlgHom.comp φ.hom), fun p x => ?_⟩
  have h := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    (Sigma.ι_comp_desc (f := F) (fun l => CommAlgCat.ofHom (g l)) p)) x
  exact (congrArg (D.val ∘ e) h).trans (congrArg D.val (e.apply_symm_apply _))

end

/-- Paper: Complete Theorem I.1.3.3.2, p. 38. Before completion, the map on the actual
fractional tensor products acts on each prime factor by applying the ambient map to fractions.
It carries each open ideal into the corresponding open ideal. -/
theorem Presentation.local_map_H_B (V : Presentation P R) (W : Presentation P' R')
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (poly' : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P'))
    (f : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    ∃ g : V.toAmbient.Bf V.J →+* W.toAmbient.Bf W.J,
      (∀ (p : Nat.Primes) (x : V.toAmbient.Ef V.J p),
        g (V.toAmbient.includeFraction V.J p x) =
          W.toAmbient.includeFraction W.J p ⟨f.localized p x, f.maps_fraction p x⟩) ∧
      ∀ n, (OrderRing.localB V poly).H n ≤ ((OrderRing.localB W poly').H n).comap g := by
  let B := W.toAmbient.Bf W.J
  let a : P →+* B := (algebraMap P' B).comp f.toRingHom
  let : Algebra P B := a.toAlgebra
  let b₀ (p : Nat.Primes) : V.toAmbient.Ef V.J p →+* W.toAmbient.Ef W.J p :=
    { toFun x := ⟨f.localized p x, f.maps_fraction p x⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_mul' x y := Subtype.ext (map_mul (f.localized p)
        (x : Localization (V.toAmbient.denoms p)) (y : Localization (V.toAmbient.denoms p)))
      map_add' x y := Subtype.ext (map_add (f.localized p)
        (x : Localization (V.toAmbient.denoms p)) (y : Localization (V.toAmbient.denoms p))) }
  let b (p : Nat.Primes) : V.toAmbient.Ef V.J p →ₐ[P] B :=
    { toRingHom := (W.toAmbient.includeFraction W.J p).toRingHom.comp (b₀ p)
      commutes' x := by
        have he : b₀ p (algebraMap P (V.toAmbient.Ef V.J p) x) =
            algebraMap P' (W.toAmbient.Ef W.J p) (f.toRingHom x) :=
          Subtype.ext (IsLocalization.map_eq _ _)
        exact (congrArg (W.toAmbient.includeFraction W.J p) he).trans
          ((W.toAmbient.includeFraction W.J p).commutes _) }
  obtain ⟨g, hg⟩ := fraction_tensor_desc V.toAmbient V.J b
  exact ⟨g.toRingHom, hg, fun n => map_H_over (OrderRing.localB V poly) (OrderRing.localB W poly')
    f g.toRingHom (RingHom.ext g.commutes) n⟩

end Maps

/-- Paper: Complete Remark after Theorem I.1.3.3.2, p. 38. In the two-variable integral PD
polynomial algebra the product of the two coordinates misses 2 times divided order two. -/
theorem two_variable_product_not_mem :
    PDPoly.X ℤ 2 0 * PDPoly.X ℤ 2 1 ∉ (pdSystem (PDPoly.gamma ℤ 2)).level 2 := by
  classical
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have h0 : α 0 = 1 := by simp [α]
  have h1 : α 1 = 1 := by simp [α]
  have hα : PDPoly.basis ℤ 2 α = PDPoly.X ℤ 2 0 * PDPoly.X ℤ 2 1 := by
    rw [PDPoly.basis_apply, Fin.prod_univ_two, h0, h1,
      (PDPoly.gamma ℤ 2).dpow_one (PDPoly.X_mem_augIdeal ℤ 2 0),
      (PDPoly.gamma ℤ 2).dpow_one (PDPoly.X_mem_augIdeal ℤ 2 1)]
  intro hz
  have hz' : PDPoly.basis ℤ 2 α ∈ (2 : PDPoly ℤ 2) • (PDPoly.gamma ℤ 2).pdFiltration 2 :=
    hα.symm ▸ hz
  obtain ⟨z, _, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz'
  have hn : (2 : ℕ) • z = PDPoly.basis ℤ 2 α := by
    simpa only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] using he
  have hw : (PDPoly.basis ℤ 2).repr ((2 : ℕ) • z) α =
      (PDPoly.basis ℤ 2).repr (PDPoly.basis ℤ 2 α) α :=
    congrArg (fun y => (PDPoly.basis ℤ 2).repr y α) hn
  rw [map_nsmul, Finsupp.nsmul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl,
    nsmul_eq_mul, Nat.cast_ofNat] at hw
  omega

section

private def toric_eval {K : Type*} [CommRing K] (t : K) : Polynomial S →+* K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) 1) t

private theorem toric_eval_h {K : Type*} [CommRing K] (t : K) :
    toric_eval t (Polynomial.C h) = 0 := by
  simp only [toric_eval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, h,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one, sub_self]

private theorem toric_eval_x {K : Type*} [CommRing K] (t : K) :
    toric_eval t (Polynomial.X + 1) = t + 1 := by
  rw [map_add, map_one]
  exact congrArg (· + 1) (Polynomial.eval₂_X (Polynomial.eval₂RingHom (Int.castRingHom K) 1) t)

private theorem toric_tau_two :
    toric_minus_setup.choose.toPresentation.toT 2 (Polynomial.X + 1) ≠ 0 := by
  let V := toric_minus_setup.choose
  let W := V.toPresentation
  let B := DualNumber ℚ
  let e : B := DualNumber.eps
  let a := toric_eval (-1 + e)
  have hx : a (Polynomial.X + 1) = e := (toric_eval_x _).trans (by ring)
  have hJ : W.J = Ideal.span {Polynomial.X + 1} := by
    obtain ⟨s, hs⟩ := toric_equation
    have hr : Set.range V.x = {Polynomial.X + 1} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t, rfl⟩
        exact toric_minus_setup.choose_spec.2.2.1 t
      · intro x hx'
        exact ⟨s, hs.trans hx'.symm⟩
    exact V.generates.symm.trans (congrArg Ideal.span hr)
  have ha : W.a.map a = Ideal.span {e} := by
    simp only [Presentation.a, hJ, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      hx, show a (algebraMap S (Polynomial S) h) = 0 from toric_eval_h _, Ideal.span_singleton_zero,
      sup_bot_eq]
  have hz : W.a ^ 2 ≤ RingHom.ker a := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow, ha, Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps,
      Ideal.span_singleton_zero]
  let b : (Polynomial S ⧸ W.a ^ 2) →+* B :=
    Ideal.Quotient.lift _ a fun _ hz' => RingHom.mem_ker.mp (hz hz')
  let g := AlgHom.liftEquiv ℤ ℚ _ B b.toIntAlgHom
  intro hz'
  have he : g (W.toT 2 (Polynomial.X + 1)) = e :=
    (rational_lift_includeRight b (Ideal.Quotient.mk _ _)).trans hx
  have hzero : e = 0 := he.symm.trans ((congrArg g hz').trans (map_zero g))
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hzero : (1 : ℚ) = 0)

private theorem toric_special_x_nonzero
    (e : toric_minus_setup.choose.toPresentation.C →+*
      ℚ ⊗[ℤ] trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1)
    (he : e.comp (algebraMap (Polynomial S) toric_minus_setup.choose.toPresentation.C) =
      Algebra.TensorProduct.includeRight.toRingHom.comp
        (algebraMap (Polynomial S) (trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1)))
    (n : ℕ) :
    let C := toric_minus_setup.choose.toPresentation.C
    (n.factorial : C) * algebraMap (Polynomial S) C (Polynomial.X + 1) ^ n ≠ 0 := by
  intro C
  let P₀ := trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1
  let a := toric_eval (0 : ℚ)
  have ha : level (algebraMap (Polynomial S) (CommAlgCat.of (Polynomial S) (Polynomial S))
      (algebraMap S (Polynomial S) h)) 1 ≤ RingHom.ker a := by
    rw [level, pow_one, Algebra.algebraMap_self_apply, Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr (toric_eval_h _)
  let b : P₀ →+* ℚ := Ideal.Quotient.lift _ a fun _ hx => RingHom.mem_ker.mp (ha hx)
  let f := (AlgHom.liftEquiv ℤ ℚ P₀ ℚ b.toIntAlgHom).toRingHom
  let g : C →+* ℚ := f.comp e
  have hx : g (algebraMap (Polynomial S) C (Polynomial.X + 1)) = 1 :=
    (congrArg f (RingHom.congr_fun he _)).trans
      ((rational_lift_includeRight b _).trans ((toric_eval_x (0 : ℚ)).trans (zero_add 1)))
  intro hz
  have hh := (congrArg g hz).trans (map_zero g)
  rw [map_mul, map_natCast, map_pow, hx, one_pow, mul_one] at hh
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hh

end

/-- Paper: Complete Example I.1.3.2.2 and Theorem I.1.3.3.2, pp. 37, 38. The toric equation is
visible at order two, provides nonzero q-factorial multiples at every level on
both rings, and each positive H level is proper. The same presentation admits
the local polynomial construction and the identity map of presentations. -/
theorem toric_filtration_witness :
    let V := toric_minus_setup.choose
    let W := V.toPresentation
    let x : Polynomial S := Polynomial.X + 1
    let P₀ := trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1
    (∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] Polynomial S)) ∧
      (∃ e : W.C →+* ℚ ⊗[ℤ] P₀, Function.Injective e ∧
        e.comp (algebraMap (Polynomial S) W.C) =
          Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap (Polynomial S) P₀)) ∧
      x ∈ W.a ∧ W.toT 1 x = 0 ∧ W.toT 2 x ≠ 0 ∧
      ∀ (A : CommAlgCat.{0} (Polynomial S)) (X : OrderRing W A) (n : ℕ),
        let z := algebraMap (Polynomial S) A (Polynomial.C (d n) * x ^ n)
        let f := PresentationMap.id W.toAmbient W.J
        X.toFractionCompletion.comp (RingHom.id A) = f.completedMap.comp X.toFractionCompletion ∧
          algebraMap (Polynomial S) A x ∈ X.F 1 ∧ X.rho z ≠ 0 ∧ X.rho z ∈ W.barOrder n ∧
          z ∈ X.GSystem.level n ∧ z ∈ X.HSystem.level n ∧ (1 : A) ∉ X.HSystem.level (n+1) := by
  intro V W x P₀
  obtain ⟨s, hs⟩ := toric_equation
  have hxJ : x ∈ W.J := toric_x_mem V hs
  have hx : x ∈ W.a := Ideal.mem_sup_left hxJ
  have hx₁ : x ∈ W.a ^ 1 := by rwa [pow_one]
  obtain ⟨e, he, hc⟩ := integral_fiber_embedding V
  have h1 : W.toT 1 x = 0 :=
    (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx₁)).trans (map_zero _)
  refine ⟨⟨1, ⟨MvPolynomial.uniqueAlgEquiv S (Fin 1)⟩⟩, ⟨e, he, hc⟩, hx, h1,
    toric_tau_two, ?_⟩
  intro A X n z f
  have hid : X.toFractionCompletion.comp (RingHom.id A) = f.completedMap.comp X.toFractionCompletion := by
    rw [show f.completedMap = RingHom.id _ from completedMap_id _ _, RingHom.comp_id, RingHom.id_comp]
  have hF : algebraMap (Polynomial S) A x ∈ X.F 1 := coeff_mem_F X (1 : ℕ+) hx₁
  have hρ : X.rho z = (n.factorial : W.C) * algebraMap (Polynomial S) W.C x ^ n := by
    rw [show z = _ from rfl, rho_coeff, map_mul, map_pow]
    exact congrArg (· * algebraMap (Polynomial S) W.C x ^ n) (special_d_eval W n)
  have hxC : algebraMap (Polynomial S) W.C x ∈ W.specialEnvelope.object.ideal :=
    W.specialEnvelope.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hxJ))
  have hC : X.rho z ∈ W.barOrder n := hρ.symm ▸ (W.barOrder n).mul_mem_left _
    (W.specialEnvelope.object.dividedPowers.pow_le_pdFiltration n (Ideal.pow_mem_pow hxC n))
  have hG : z ∈ X.G n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
        let r : ℕ+ := ⟨n+1, Nat.succ_pos n⟩
        have hr : algebraMap (Polynomial S) A (x ^ (n+1)) ∈ X.F (n+1) :=
          coeff_mem_F X r (Ideal.pow_mem_pow hx (n+1))
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨_, hr, by simp only [z, smul_eq_mul, map_mul]; rfl⟩
  refine ⟨hid, hF, hρ.symm ▸ toric_special_x_nonzero e hc n, hC, hG, X.G_le_H n hG, ?_⟩
  intro htop
  have hh : X.rho (1 : A) ∈ ((n+1).factorial : W.C) • W.barOrder (n+1) := htop.2
  obtain ⟨c, hcm, hcz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hh
  have hi := W.specialEnvelope.object.dividedPowers.pdFiltration_le_self (Nat.succ_ne_zero n) hcm
  have hk : W.specialAug c = 0 := RingHom.mem_ker.mp (W.ker_specialAug.symm ▸ hi)
  have hz := congrArg (toric_special_eval.toRingHom.comp W.specialAug) hcz
  simp only [smul_eq_mul, RingHom.comp_apply, map_mul, hk, mul_zero, map_zero, map_one] at hz
  exact zero_ne_one hz

end Masullo.ADII
