module

public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations
public import Mathlib.RingTheory.RingHom.Etale
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.PartI.Chapter3.QDeRham.EtaleCoordinates_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §6.2. Étale coordinates, the lifted section, and the comparison on exterior symbols. -/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))

variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]

section EtaleLifting

private theorem existsUnique_etale_adicLift {B A T : Type*}
    [CommRing B] [CommRing A] [CommRing T] [Algebra B A] [Algebra B T]
    [Algebra.FormallyEtale B A] (I : Ideal T) (f : A →ₐ[B] T ⧸ I) :
    ∃! g : A →ₐ[B] AdicCompletion I T, ∀ x, AdicCompletion.evalOneₐ I (g x) = f x := by
  let p (n : ℕ) : T ⧸ I ^ (n + 1) →ₐ[B] T ⧸ I :=
    Ideal.Quotient.factorₐ B (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have hsurj (n : ℕ) : Function.Surjective (p n) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hnil (n : ℕ) : IsNilpotent (RingHom.ker (p n).toRingHom) := by
    refine ⟨n + 1, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n))) ^
      (n + 1) = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le le_rfl]
  let g (n : ℕ) := Algebra.FormallySmooth.liftOfSurjective f (p n) (hsurj n) (hnil n)
  have hg (n : ℕ) (x : A) : p n (g n x) = f x :=
    Algebra.FormallySmooth.liftOfSurjective_apply f (p n) (hsurj n) (hnil n) x
  let G : (n : ℕ) → A →ₐ[B] T ⧸ I ^ n
    | 0 => (Ideal.Quotient.factorₐ B (by rw [pow_zero, Ideal.one_eq_top]; exact le_top)).comp f
    | n + 1 => g n
  have hG {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right hmn)).comp (G n) = G m := by
    cases m with
    | zero =>
      have : Subsingleton (T ⧸ I ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact Subsingleton.elim _ _
    | succ m =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      apply Algebra.FormallyUnramified.ext' (p m).toRingHom (hnil m)
      intro x
      change p m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (g n x)) = p m (g m x)
      rw [hg m]
      have he (z : T ⧸ I ^ (n + 1)) :
          p m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) z) = p n z := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        rfl
      exact (he (g n x)).trans (hg n x)
  refine ⟨AdicCompletion.liftAlgHom I G hG, ?_, ?_⟩
  · intro x
    rw [AdicCompletion.evalOneₐ_liftAlgHom]
    exact hg 0 x
  · intro u hu
    refine AlgHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    rw [AdicCompletion.evalₐ_liftAlgHom]
    cases n with
    | zero =>
      have : Subsingleton (T ⧸ I ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      let ev : AdicCompletion I T →ₐ[B] T ⧸ I ^ (n + 1) :=
        (AdicCompletion.evalₐ I (n + 1)).restrictScalars B
      have he (z : AdicCompletion I T) : p n (ev z) = AdicCompletion.evalOneₐ I z := by
        rw [← AdicCompletion.factorₐ_evalₐ_one]
        rw [← AdicCompletion.factorPow_evalₐ I (show 1 ≤ n + 1 by omega) z]
        change Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n))
            (AdicCompletion.evalₐ I (n + 1) z) = _
        generalize AdicCompletion.evalₐ I (n + 1) z = w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        rfl
      have E : ev.comp u = g n :=
        Algebra.FormallyUnramified.ext' (p n).toRingHom (hnil n) _ _
          (fun y => (he (u y)).trans ((hu y).trans (hg n y).symm))
      exact AlgHom.congr_fun E x

private theorem existsUnique_etale_adicLift_over {B A T : Type*}
    [CommRing B] [CommRing A] [CommRing T] [Algebra S B] [Algebra S A] [Algebra S T]
    (g : B →ₐ[S] A) (hEtale : g.toRingHom.Etale) (b : B →ₐ[S] T)
    (I : Ideal T) (f : A →ₐ[S] T ⧸ I)
    (hf : f.comp g = (Ideal.Quotient.mkₐ S I).comp b) :
    ∃! u : A →ₐ[S] AdicCompletion I T,
      u.comp g = (IsScalarTower.toAlgHom S T (AdicCompletion I T)).comp b ∧
      ∀ x, AdicCompletion.evalOneₐ I (u x) = f x := by
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra B T := b.toRingHom.toAlgebra
  let : IsScalarTower S B A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let : IsScalarTower S B T := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
  let : Algebra.Etale B A := hEtale
  let fB : A →ₐ[B] T ⧸ I := { f.toRingHom with commutes' := AlgHom.congr_fun hf }
  obtain ⟨u, hu, huniq⟩ := existsUnique_etale_adicLift I fB
  refine ⟨u.restrictScalars S, ⟨AlgHom.ext u.commutes, hu⟩, ?_⟩
  intro v hv
  let vB : A →ₐ[B] AdicCompletion I T :=
    { v.toRingHom with commutes' := AlgHom.congr_fun hv.1 }
  exact congrArg (AlgHom.restrictScalars S) (huniq vB hv.2)

private theorem hIdeal_map {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] (f : A →ₐ[S] T) :
    (hIdeal(A)).map f.toRingHom = hIdeal(T) := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x : T => Ideal.span {x}) (f.commutes h)

private theorem hCompletion_complete {A : Type*} [CommRing A] [Algebra S A] :
    IsAdicComplete (hIdeal(hat(A))) (hat(A)) := by
  let i := IsScalarTower.toAlgHom S A (hat(A))
  rw [← hIdeal_map i]
  change IsAdicComplete ((hIdeal(A)).map (algebraMap A (hat(A)))) (hat(A))
  rw [IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem hCompletion_hom_ext {A T : Type*} [CommRing A] [CommRing T]
    [Algebra S A] [Algebra S T] [IsHausdorff (hIdeal(T)) T]
    {f g : hat(A) →ₐ[S] T} (hfg : ∀ x : A, f (algebraMap A _ x) = g (algebraMap A _ x)) :
    f = g := by
  apply AdicCompletion.algHom_ext_of_isHausdorff (hIdeal(A)) (Submodule.fg_span_singleton _)
    (hIdeal(T)) f g hfg
  intro x hx
  let p := f.comp (IsScalarTower.toAlgHom S A (hat(A)))
  rw [← hIdeal_map p]
  exact Ideal.mem_map_of_mem p.toRingHom hx

private theorem hRed_hIdeal_eq_bot {A : Type*} [CommRing A] [Algebra S A] :
    hIdeal(red(A)) = ⊥ := by
  rw [IsScalarTower.algebraMap_apply S A (red(A))]
  have hz : Ideal.Quotient.mk (hIdeal(A)) (algebraMap S A h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  change Ideal.span {Ideal.Quotient.mk (hIdeal(A)) (algebraMap S A h)} = ⊥
  rw [hz, Ideal.span_singleton_zero]

end EtaleLifting

/-- Paper: Complete §I.3.2.3. A specified étale coordinate map over the toric base. -/
structure EtaleFrame (d : ℕ) (R : Type) [CommRing R] [Algebra S R] where
  g : P[d] →ₐ[S] R
  etale : g.toRingHom.Etale

namespace EtaleFrame

variable (F : EtaleFrame d R)

/-- Paper: Complete §I.3.2.3. The images of the chosen coordinates in the h-adic completion. -/
@[expose] def t (i : Fin d) : hat(R) := algebraMap R _ (F.g (MvPolynomial.X i))

/-- Paper: Complete §I.3.2.3. The unique S-endomorphism lifting the coordinate dilation
and reducing to the identity on the entire special fibre. -/
theorem exists_shift (i : Fin d) :
    ∃! σ : hat(R) →ₐ[S] hat(R),
      (∀ j, σ (F.t j) = if j = i then algebraMap S _ Polynomial.X * F.t j else F.t j) ∧
      ∀ x, AdicCompletion.evalOneₐ (hIdeal(R)) (σ x) = AdicCompletion.evalOneₐ _ x := by
  classical
  let b : P[d] →ₐ[S] R := MvPolynomial.aeval fun j =>
    if j = i then algebraMap S R Polynomial.X * F.g (MvPolynomial.X j) else F.g (MvPolynomial.X j)
  let I : Ideal R := hIdeal(R)
  let f := Ideal.Quotient.mkₐ S I
  have hq : f (algebraMap S R Polynomial.X) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one f, ← map_sub, ← map_one (algebraMap S R), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hb : f.comp F.g = f.comp b := by
    ext j
    simp only [AlgHom.comp_apply, b, MvPolynomial.aeval_X]
    split_ifs <;> simp only [map_mul, hq, one_mul]
  obtain ⟨s, ⟨hs, hsmod⟩, huniq⟩ := existsUnique_etale_adicLift_over F.g F.etale b I f hb
  let : IsAdicComplete (hIdeal(hat(R))) (hat(R)) := hCompletion_complete
  obtain ⟨σ, hσ⟩ := AdicCompletion.exists_algHom_of_isAdicComplete I (hIdeal(hat(R))) s
    (hIdeal_map s).le
  have ht (j : Fin d) : s (F.g (MvPolynomial.X j)) =
      if j = i then algebraMap S _ Polynomial.X * F.t j else F.t j := by
    have hj := AlgHom.congr_fun hs (MvPolynomial.X j)
    change s (F.g (MvPolynomial.X j)) = algebraMap R (hat(R)) (b (MvPolynomial.X j)) at hj
    rw [hj]
    simp only [b, MvPolynomial.aeval_X]
    split_ifs <;> simp only [map_mul, ← IsScalarTower.algebraMap_apply S R (hat(R)), t]
  let π := (AdicCompletion.evalOneₐ I).restrictScalars S
  let : IsHausdorff (hIdeal(red(R))) (red(R)) := by
    rw [hRed_hIdeal_eq_bot]
    infer_instance
  have hπ : π.comp σ = π := hCompletion_hom_ext fun x => by
    change AdicCompletion.evalOneₐ I (σ (AdicCompletion.of I R x)) =
      AdicCompletion.evalOneₐ I (AdicCompletion.of I R x)
    rw [hσ, hsmod, AdicCompletion.evalOneₐ_of]
    rfl
  refine ⟨σ, ⟨fun j => (hσ _).trans (ht j), AlgHom.congr_fun hπ⟩, ?_⟩
  intro τ hτ
  let u := τ.comp (IsScalarTower.toAlgHom S R (hat(R)))
  have hu : u = s := by
    apply huniq u
    refine ⟨?_, ?_⟩
    · rw [← hs]
      apply MvPolynomial.algHom_ext
      intro j
      exact (hτ.1 j).trans (ht j).symm
    · intro x
      exact (hτ.2 _).trans (AdicCompletion.evalOneₐ_of I x)
  exact hCompletion_hom_ext fun x => (AlgHom.congr_fun hu x).trans (hσ x).symm

/-- Paper: Complete §I.3.2.3. The lifted ith coordinate dilation σᵢ. -/
def shift (i : Fin d) : hat(R) →ₐ[S] hat(R) := (F.exists_shift i).exists.choose

/-- Paper: Complete §I.3.2.3. The chosen lift scales exactly its distinguished coordinate. -/
theorem shift_t (i j : Fin d) :
    F.shift i (F.t j) = if j = i then algebraMap S _ Polynomial.X * F.t j else F.t j :=
  (F.exists_shift i).exists.choose_spec.1 j

/-- Paper: Complete §I.3.2.3. Every lifted dilation fixes the whole special fibre. -/
theorem shift_mod_h (i : Fin d) (x : hat(R)) :
    AdicCompletion.evalOneₐ (hIdeal(R)) (F.shift i x) = AdicCompletion.evalOneₐ _ x :=
  (F.exists_shift i).exists.choose_spec.2 x

section Regularity

private theorem h_ne_zero : h ≠ 0 := by
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

private theorem adic_mul_injective {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (a : A) (ha : Function.Injective (a * ·)) :
    Function.Injective (algebraMap A (AdicCompletion I A) a * ·) := by
  let f : A →ₗ[A] A := a • LinearMap.id
  have hf : Function.Injective f := ha
  have hmap := AdicCompletion.map_injective I hf
  have he (x : AdicCompletion I A) : AdicCompletion.map I f x = a • x := by
    apply AdicCompletion.ext
    intro n
    rw [AdicCompletion.map_val_apply]
    change f.reduceModIdeal (I ^ n) (x.val n) = a • x.val n
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [← hy, LinearMap.reduceModIdeal_apply, ← Submodule.Quotient.mk_smul]
    rfl
  intro x y hxy
  apply hmap
  rw [he, he]
  exact hxy

private theorem frame_noetherian (F : EtaleFrame d R) : IsNoetherianRing R := by
  let : Algebra P[d] R := F.g.toRingHom.toAlgebra
  let : Algebra.Etale P[d] R := F.etale
  exact Algebra.FiniteType.isNoetherianRing P[d] R

end Regularity

/-- Paper: Complete §I.3.2.3. Cancellation of h times the ith coordinate in the
completed étale algebra. This also ensures uniqueness of the Jackson quotient. -/
theorem ht_regular (i : Fin d) : Function.Injective ((algebraMap S _ h * F.t i) * ·) := by
  let : Algebra P[d] R := F.g.toRingHom.toAlgebra
  let : Algebra.Etale P[d] R := F.etale
  let : IsNoetherianRing R := frame_noetherian F
  have hh : algebraMap S P[d] h ≠ 0 :=
    fun hz => h_ne_zero ((MvPolynomial.C_injective (Fin d) S) (hz.trans (map_zero (algebraMap S P[d])).symm))
  have hr : IsRegular (algebraMap S P[d] h * MvPolynomial.X i) :=
    IsRegular.of_ne_zero (mul_ne_zero hh (MvPolynomial.X_ne_zero i))
  have hmul := Module.Flat.isSMulRegular_of_isRegular (M := R) hr
  have hinj : Function.Injective ((algebraMap S R h * F.g (MvPolynomial.X i)) * ·) := by
    change Function.Injective (F.g (algebraMap S P[d] h * MvPolynomial.X i) * ·) at hmul
    rw [map_mul, F.g.commutes] at hmul
    exact hmul
  simpa only [map_mul, ← IsScalarTower.algebraMap_apply S R (hat(R)), t] using
    adic_mul_injective (hIdeal(R)) _ hinj

section EtaleUniqueness

private theorem etale_hom_ext_mod {B A T : Type*}
    [CommRing B] [CommRing A] [CommRing T] [Algebra S B] [Algebra S A] [Algebra S T]
    (I : Ideal T) [IsHausdorff I T]
    (g : B →ₐ[S] A) (hg : g.toRingHom.Etale) (u v : A →ₐ[S] T)
    (hcoord : u.comp g = v.comp g)
    (hmod : ∀ x, Ideal.Quotient.mk (I) (u x) = Ideal.Quotient.mk (I) (v x)) :
    u = v := by
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra B T := (v.comp g).toRingHom.toAlgebra
  let : Algebra.Etale B A := hg
  let uB : A →ₐ[B] T := { u.toRingHom with commutes' := AlgHom.congr_fun hcoord }
  let vB : A →ₐ[B] T := { v.toRingHom with commutes' := fun _ => rfl }
  have hsep : (⨅ n : ℕ, (I) ^ n) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := I) (M := T) inferInstance)
  have eq := Algebra.FormallyUnramified.ext_of_iInf (I) hsep (g₁ := uB) (g₂ := vB) hmod
  exact AlgHom.ext fun x => AlgHom.congr_fun eq x

private theorem hCompletion_ker_evalOne {A : Type*} [CommRing A] [Algebra S A] :
    RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(A))).toRingHom = hIdeal(hat(A)) := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _)]
  exact hIdeal_map (IsScalarTower.toAlgHom S A (hat(A)))

private theorem q_mul_sub {A : Type*} [CommRing A] [Algebra S A] (x : A) :
    algebraMap S A Polynomial.X * x - x = algebraMap S A h * x := by
  rw [h, map_sub, map_one, sub_mul, one_mul]

end EtaleUniqueness

section Division

private theorem shift_difference_dvd (i : Fin d) :
    ∀ x : hat(R), ∃ y, algebraMap S _ h * F.t i * y = F.shift i x - x := by
  let T := hat(R)
  let c : T := algebraMap S T h * F.t i
  let J : Ideal T := Ideal.span {c}
  let p := Ideal.Quotient.mkₐ S J
  let inc := IsScalarTower.toAlgHom S R T
  let u := p.comp (F.shift i)
  let : IsNoetherianRing R := frame_noetherian F
  let : IsNoetherianRing T := (completion_noetherian R (hIdeal(R))
    inferInstance (Submodule.fg_span_singleton _)).1
  let : IsAdicComplete (hIdeal(T)) T := hCompletion_complete
  let : IsHausdorff (hIdeal(T ⧸ J)) (T ⧸ J) := by
    rw [← hIdeal_map p]
    change IsHausdorff ((hIdeal(T)).map (algebraMap T (T ⧸ J))) (T ⧸ J)
    rw [IsHausdorff.map_algebraMap_iff]
    exact IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson (hIdeal(T)))
  have hbase : u.comp inc = p.comp inc := by
    apply etale_hom_ext_mod (hIdeal(_)) F.g F.etale
    · apply MvPolynomial.algHom_ext
      intro j
      change p (F.shift i (F.t j)) = p (F.t j)
      rw [F.shift_t]
      split_ifs with hij
      · subst j
        apply sub_eq_zero.mp
        rw [← map_sub, q_mul_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)
      · rfl
    · intro x
      apply Ideal.Quotient.eq.mpr
      change p (F.shift i (inc x)) - p (inc x) ∈ hIdeal(T ⧸ J)
      rw [← hIdeal_map p, ← map_sub]
      apply Ideal.mem_map_of_mem
      rw [← hCompletion_ker_evalOne, RingHom.mem_ker]
      change AdicCompletion.evalOneₐ _ (F.shift i (inc x) - inc x) = 0
      rw [map_sub, F.shift_mod_h, sub_self]
  have hu : u = p := hCompletion_hom_ext (AlgHom.congr_fun hbase)
  intro x
  have hx : F.shift i x - x ∈ J := Ideal.Quotient.eq.mp (AlgHom.congr_fun hu x)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  exact ⟨y, hy.symm⟩

end Division

/-- Paper: Complete §I.3.2.3. The coordinate difference is integrally divisible by htᵢ
and its quotients define an S-linear operator. -/
theorem exists_partial (i : Fin d) : ∃! D : hat(R) →ₗ[S] hat(R),
    ∀ x, algebraMap S _ h * F.t i * D x = F.shift i x - x := by
  classical
  let c : hat(R) := algebraMap S _ h * F.t i
  let D (x : hat(R)) := (F.shift_difference_dvd i x).choose
  have hD (x : hat(R)) : c * D x = F.shift i x - x := (F.shift_difference_dvd i x).choose_spec
  let f : hat(R) →ₗ[S] hat(R) :=
    { toFun := D
      map_add' := fun x y => F.ht_regular i (show c * D (x + y) = c * (D x + D y) by
        rw [mul_add, hD, hD, hD, map_add, add_sub_add_comm])
      map_smul' := fun a x => F.ht_regular i (show c * D (a • x) = c * (a • D x) by
        simp only [Algebra.smul_def]
        rw [mul_left_comm c, hD, hD, map_mul, (F.shift i).commutes, mul_sub]) }
  exact ⟨f, hD, fun g hg => LinearMap.ext fun x => F.ht_regular i ((hg x).trans (hD x).symm)⟩

/-- Paper: Complete §I.3.2.3. The Jackson derivative is specified by its exact
multiplication identity in the completed algebra. -/
def partialOp (i : Fin d) : hat(R) →ₗ[S] hat(R) := (F.exists_partial i).exists.choose

/-- Paper: Complete §I.3.2.3. The exact Jackson difference identity on all completed coefficients. -/
theorem partial_difference (i : Fin d) (x : hat(R)) :
    algebraMap S _ h * F.t i * F.partialOp i x = F.shift i x - x :=
  (F.exists_partial i).exists.choose_spec x

/-- Paper: Complete §I.3.2.3. The formally étale lifts of the coordinate dilations commute. -/
theorem shift_commute (i j : Fin d) : Function.Commute (F.shift i) (F.shift j) := by
  classical
  let : IsAdicComplete (hIdeal(hat(R))) (hat(R)) := hCompletion_complete
  let inc := IsScalarTower.toAlgHom S R (hat(R))
  let u := (F.shift i).comp (F.shift j)
  let v := (F.shift j).comp (F.shift i)
  have eq : u = v := by
    apply hCompletion_hom_ext
    have H : u.comp inc = v.comp inc := by
      apply etale_hom_ext_mod (hIdeal(_)) F.g F.etale
      · apply MvPolynomial.algHom_ext
        intro l
        change F.shift i (F.shift j (F.t l)) = F.shift j (F.shift i (F.t l))
        by_cases hj : l = j
        · by_cases hi : l = i
          · rw [F.shift_t j l, ite_eq_left hj, F.shift_t i l, ite_eq_left hi,
              map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, F.shift_t i l,
              F.shift_t j l, ite_eq_left hi, ite_eq_left hj]
          · rw [F.shift_t j l, ite_eq_left hj, F.shift_t i l, ite_eq_right hi,
              map_mul, AlgHom.commutes, F.shift_t i l, ite_eq_right hi,
              F.shift_t j l, ite_eq_left hj]
        · by_cases hi : l = i
          · rw [F.shift_t j l, ite_eq_right hj, F.shift_t i l, ite_eq_left hi,
              map_mul, AlgHom.commutes, F.shift_t j l, ite_eq_right hj]
          · rw [F.shift_t j l, ite_eq_right hj, F.shift_t i l, ite_eq_right hi,
              F.shift_t j l, ite_eq_right hj]
      · intro x
        apply Ideal.Quotient.eq.mpr
        rw [← hCompletion_ker_evalOne, RingHom.mem_ker]
        change AdicCompletion.evalOneₐ _
          (F.shift i (F.shift j (inc x)) - F.shift j (F.shift i (inc x))) = 0
        rw [map_sub, F.shift_mod_h, F.shift_mod_h, F.shift_mod_h, F.shift_mod_h, sub_self]
    exact AlgHom.congr_fun H
  exact AlgHom.congr_fun eq

/-- Paper: Complete §I.3.2.3. The Jackson coordinate derivatives commute. -/
theorem partial_commute (i j : Fin d) : Function.Commute (F.partialOp i) (F.partialOp j) := by
  classical
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  let a : hat(R) := algebraMap S _ h * F.t i
  let b : hat(R) := algebraMap S _ h * F.t j
  have hsi : F.shift i b = b := by
    simp only [b, map_mul, AlgHom.commutes, F.shift_t, ite_eq_right (Ne.symm hij)]
  have hsj : F.shift j a = a := by
    simp only [a, map_mul, AlgHom.commutes, F.shift_t, ite_eq_right hij]
  have hi (x : hat(R)) : a * F.partialOp i x = F.shift i x - x := F.partial_difference i x
  have hj (x : hat(R)) : b * F.partialOp j x = F.shift j x - x := F.partial_difference j x
  intro x
  apply F.ht_regular i
  apply F.ht_regular j
  change b * (a * F.partialOp i (F.partialOp j x)) = b * (a * F.partialOp j (F.partialOp i x))
  calc
    _ = F.shift i (b * F.partialOp j x) - b * F.partialOp j x := by
      rw [hi, map_mul, hsi, mul_sub]
    _ = F.shift j (a * F.partialOp i x) - a * F.partialOp i x := by
      rw [hi, hj, map_sub, map_sub, F.shift_commute i j x]
      abel
    _ = _ := by rw [mul_left_comm b a, hj, map_mul, hsj, mul_sub]

/-- Paper: Complete §I.3.2.3. The Aomoto–Jackson complex of the étale algebra in the
chosen coordinates has completed coefficients and increasing exterior symbols. -/
@[expose] def L : CochainComplex (ModuleCat.{0} S) ℕ := jacksonComplex F.partialOp F.partial_commute

/-- Paper: Complete §I.3.2.3. The reduction of a Jackson derivative is the
ordinary integral derivation with its prescribed coordinate values. -/
theorem reduced_partial (i : Fin d) :
    let redMap := AdicCompletion.evalOneₐ (hIdeal(R))
    ∃ D : Derivation ℤ (red(R)) (red(R)),
      (∀ x : hat(R), D (redMap x) = redMap (F.partialOp i x)) ∧
      ∀ j : Fin d, D (redMap (F.t j)) = if j = i then 1 else 0 := by
  classical
  dsimp only
  let π := AdicCompletion.evalOneₐ (hIdeal(R))
  let P := F.partialOp i
  have hp : Function.Surjective π := AdicCompletion.evalOneₐ_surjective _
  have hvanish (x : hat(R)) (hx : π x = 0) : π (P x) = 0 := by
    have hx' : x ∈ hIdeal(hat(R)) :=
      hCompletion_ker_evalOne (A := R) ▸ RingHom.mem_ker.mpr hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx'
    have hh : π (algebraMap S (hat(R)) h) = 0 := by
      change algebraMap S (hat(R)) h ∈ RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(R))).toRingHom
      rw [hCompletion_ker_evalOne]
      exact Ideal.mem_span_singleton_self _
    rw [hy, ← Algebra.smul_def h y, map_smul, Algebra.smul_def h (P y), map_mul, hh, zero_mul]
  let D (z : red(R)) := π (P (hp z).choose)
  have hD (x : hat(R)) : D (π x) = π (P x) := by
    apply sub_eq_zero.mp
    rw [show D (π x) = π (P (hp (π x)).choose) from rfl, ← map_sub, ← map_sub]
    apply hvanish
    rw [map_sub, (hp (π x)).choose_spec, sub_self]
  let addD : red(R) →+ red(R) :=
    { toFun := D
      map_zero' := by simpa only [map_zero] using hD 0
      map_add' := by
        intro x y
        obtain ⟨x, rfl⟩ := hp x
        obtain ⟨y, rfl⟩ := hp y
        rw [← map_add, hD, hD, hD, map_add, map_add] }
  have hprod (x y : hat(R)) : P (x * y) = F.shift i x * P y + y * P x := by
    apply F.ht_regular i
    let c := algebraMap S (hat(R)) h * F.t i
    change c * P (x * y) = c * (F.shift i x * P y + y * P x)
    have H (z : hat(R)) : c * P z = F.shift i z - z := F.partial_difference i z
    rw [H, map_mul, mul_add, mul_left_comm c (F.shift i x), mul_left_comm c y, H, H]
    ring
  let der : Derivation ℤ (red(R)) (red(R)) := Derivation.mk' addD.toIntLinearMap (by
    intro x y
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    change D (π x * π y) = π x * D (π y) + π y * D (π x)
    rw [← map_mul, hD, hD, hD, hprod, map_add, map_mul, map_mul, F.shift_mod_h])
  refine ⟨der, hD, fun j => ?_⟩
  change D (π (F.t j)) = _
  rw [hD]
  have ht : F.partialOp i (F.t j) = if j = i then 1 else 0 := by
    apply F.ht_regular i
    change algebraMap S (hat(R)) h * F.t i * F.partialOp i (F.t j) =
      algebraMap S (hat(R)) h * F.t i * (if j = i then 1 else 0)
    rw [F.partial_difference, F.shift_t]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, q_mul_sub]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, sub_self]
  rw [show P (F.t j) = F.partialOp i (F.t j) from rfl, ht]
  split_ifs
  · exact map_one π
  · exact map_zero π

section ReducedForms

open KaehlerDifferential
open scoped TensorProduct

private theorem etale_quotient_map {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) (hf : f.Etale) (I : Ideal A) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Etale := by
  let : Algebra A T := f.toAlgebra
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).symm
  have hbase := RingHom.Etale.isStableUnderBaseChange.tensorProduct (A ⧸ I) hf
  have heq : e.toRingHom.comp (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] T)) =
      Ideal.quotientMap (I.map f) f Ideal.le_comap_map := by
    apply RingHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change e (Ideal.Quotient.mk I a ⊗ₜ[A] 1) = Ideal.Quotient.mk _ (f a)
    rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    change _ = 1 ⊗ₜ[A] algebraMap A T a
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq]
  exact heq ▸ RingHom.Etale.stableUnderComposition _ _ hbase (.of_bijective e.bijective)

/-- Paper: Complete §I.3.2.3. Base change of the étale chart along evaluation at one gives
the polynomial chart on the classical fibre. -/
private theorem reduced_chart :
    ∃ g : MvPolynomial (Fin d) ℤ →+* red(R), g.Etale ∧
      ∀ i, g (MvPolynomial.X i) = AdicCompletion.evalOneₐ _ (F.t i) := by
  let I : Ideal S := Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)}
  let J := I.map (MvPolynomial.C : S →+* P[d])
  let K := J.map F.g.toRingHom
  have hK : K = hIdeal(R) := by
    simp only [K, J, I, Ideal.map_span, Set.image_singleton, h, map_one]
    congr 2
    exact F.g.commutes _
  let e := (MvPolynomial.mapEquiv (Fin d) (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).symm.toRingEquiv).trans
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin d) I).toRingEquiv
  let q := Ideal.quotientMap K F.g.toRingHom (Ideal.le_comap_map : J ≤ _)
  let u := (Ideal.quotEquivOfEq hK).toRingHom.comp (q.comp e.toRingHom)
  refine ⟨u, ?_, fun i => ?_⟩
  · apply RingHom.Etale.stableUnderComposition _ _ _ (.of_bijective (Ideal.quotEquivOfEq hK).bijective)
    apply RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.bijective)
    exact etale_quotient_map _ F.etale J
  · have he : e (MvPolynomial.X i) = Ideal.Quotient.mk J (MvPolynomial.X i) := by
      change MvPolynomial.quotientEquivQuotientMvPolynomial I
        (MvPolynomial.map _ (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _
    change Ideal.quotEquivOfEq hK (q (e (MvPolynomial.X i))) = _
    rw [he, Ideal.quotientMap_mk, Ideal.quotEquivOfEq_mk]
    exact (AdicCompletion.evalOneₐ_of _ _).symm

private theorem reduced_basis :
    ∃ B : Module.Basis (Fin d) (red(R)) (Ω[red(R)⁄ℤ]),
      ∀ i, B i = D ℤ _ (AdicCompletion.evalOneₐ _ (F.t i)) := by
  obtain ⟨g, hg, hgX⟩ := reduced_chart F
  let P := MvPolynomial (Fin d) ℤ
  let : Algebra P (red(R)) := g.toAlgebra
  let : Algebra.Etale P (red(R)) := hg
  let b := (KaehlerDifferential.mvPolynomialBasis ℤ (Fin d)).baseChange (red(R))
  let e := tensorKaehlerEquivOfFormallyEtale ℤ P (red(R))
  refine ⟨b.map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, ← hgX]
  apply e.eq_symm_apply.mp
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  exact (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℤ P (red(R)) _).symm

private def wedgeBasis {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) :
    Module.Basis (Fin p ↪o Fin d) A (⋀[A]^p M) :=
  (B.exteriorPower p).reindex Set.powersetCard.ofFinEmbEquiv.symm

private theorem wedgeBasis_apply {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) (I : Fin p ↪o Fin d) :
    wedgeBasis B p I = exteriorPower.ιMulti A p (fun i => B (I i)) := by
  simp only [wedgeBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply,
    Function.comp_def]

private theorem wedgeBasis_repr {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Module.Basis (Fin d) A M) (p : ℕ) (I : Fin p ↪o Fin d) (v : Fin p → M) :
    (wedgeBasis B p).repr (exteriorPower.ιMulti A p v) I =
      (Matrix.of fun i j => B.coord (I j) (v i)).det := by
  simp only [wedgeBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply]

private theorem deRham_coord_summand {A : Type} [CommRing A] (t : Fin d → A)
    (B : Module.Basis (Fin d) A (Ω[A⁄ℤ])) (hB : ∀ i, B i = D ℤ A (t i))
    (p : ℕ) (K : Fin p ↪o Fin d) (J : Fin (p+1) ↪o Fin d) (x : A) :
    (wedgeBasis B (p+1)).repr (deRhamDifferential (A := ℤ) p (x • wedgeBasis B p K)) J =
      ∑ j, (-1 : ℤ) ^ j.val •
        B.coord (J j) (D ℤ A ((wedgeBasis B p).repr (x • wedgeBasis B p K)
          (j.succAboveOrderEmb.trans J))) := by
  classical
  let c : Fin (p+1) → A := Fin.cons x (fun i => t (K i))
  have hd := deRhamDifferential_smul_ιMulti_D (A := ℤ) p c
  simp only [c, Fin.cons_zero, Fin.cons_succ, ← hB, ← wedgeBasis_apply] at hd
  rw [hd, wedgeBasis_repr, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  let I := j.succAboveOrderEmb.trans J
  have hminor : ((Matrix.of fun i l => B.coord (J l) (D ℤ A (c i))).submatrix Fin.succ j.succAbove).det =
      (wedgeBasis B p).repr (wedgeBasis B p K) I := by
    rw [wedgeBasis_apply B p K, wedgeBasis_repr]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, c, Fin.cons_succ, ← hB]
    rfl
  rw [hminor]
  change (-1 : A) ^ j.val * B.coord (J j) (D ℤ A x) * _ =
    (-1 : ℤ) ^ j.val • B.coord (J j) (D ℤ A ((wedgeBasis B p).repr (x • wedgeBasis B p K) I))
  by_cases e : K = I
  · subst K
    simp [Module.Basis.repr_self, zsmul_eq_mul]
  · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm e)]

/-- In a basis of exact one-forms the de Rham differential differentiates the coefficients
and inserts the omitted basis element with its exterior sign. -/
private theorem deRham_coord {A : Type} [CommRing A] (t : Fin d → A)
    (B : Module.Basis (Fin d) A (Ω[A⁄ℤ])) (hB : ∀ i, B i = D ℤ A (t i))
    (p : ℕ) (J : Fin (p+1) ↪o Fin d) (w : ⋀[A]^p (Ω[A⁄ℤ])) :
    (wedgeBasis B (p+1)).repr (deRhamDifferential (A := ℤ) p w) J =
      ∑ j, (-1 : ℤ) ^ j.val • B.coord (J j)
        (D ℤ A ((wedgeBasis B p).repr w (j.succAboveOrderEmb.trans J))) := by
  classical
  conv_lhs => rw [← (wedgeBasis B p).sum_repr w]
  simp only [map_sum, Finsupp.finsetSum_apply, deRham_coord_summand t B hB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum, ← map_sum, ← map_sum, ← Finsupp.finsetSum_apply, ← map_sum,
    Module.Basis.sum_repr]

private theorem reduced_coord (B : Module.Basis (Fin d) (red(R)) (Ω[red(R)⁄ℤ]))
    (hB : ∀ i, B i = D ℤ _ (AdicCompletion.evalOneₐ _ (F.t i))) (i : Fin d) (x : hat(R)) :
    B.coord i (D ℤ _ (AdicCompletion.evalOneₐ _ x)) =
      AdicCompletion.evalOneₐ _ (F.partialOp i x) := by
  obtain ⟨δ, hδ, hδt⟩ := F.reduced_partial i
  have hc : B.coord i = δ.liftKaehlerDifferential := by
    apply B.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hB,
      Derivation.liftKaehlerDifferential_comp_D, hδt]
  rw [hc, Derivation.liftKaehlerDifferential_comp_D, hδ]

private theorem reduced_coeffs (E : Type) :
    letI := (Polynomial.evalRingHom (1 : ℤ)).toAlgebra
    ∃ e : ((ModuleCat.extendScalars (Polynomial.evalRingHom (1 : ℤ))).obj
        (ModuleCat.of S (E → hat(R)))) ≃ₗ[ℤ] (E → red(R)),
      ∀ x : E → hat(R), e ((1 : ℤ) ⊗ₜ[S] x) = fun i => AdicCompletion.evalOneₐ _ (x i) := by
  classical
  let q := Polynomial.evalRingHom (1 : ℤ)
  let := q.toAlgebra
  let M := E → hat(R)
  let π := (AdicCompletion.evalOneₐ (hIdeal(R))).restrictScalars S
  let f : M →ₗ[S] (E → red(R)) := LinearMap.pi fun i => π.toLinearMap.comp (LinearMap.proj i)
  have hs : Function.Surjective f := Function.Surjective.piMap fun _ => AdicCompletion.evalOneₐ_surjective _
  let e₀ := RingHom.quotientKerEquivOfSurjective (f := q)
    (fun n => ⟨Polynomial.C n, Polynomial.eval_C⟩)
  let e₁ : (S ⧸ RingHom.ker q) ≃ₐ[S] ℤ :=
    AlgEquiv.ofCommutes e₀ fun x => RingHom.quotientKerEquivOfSurjective_apply_mk _ x
  have hk : RingHom.ker q • (⊤ : Submodule S M) = LinearMap.ker f := by
    rw [show RingHom.ker q = Ideal.span {h} by simpa only [h, map_one] using Polynomial.ker_evalRingHom (1 : ℤ),
      Submodule.ideal_span_singleton_smul]
    have hπ : RingHom.ker π.toRingHom = hIdeal(hat(R)) := hCompletion_ker_evalOne
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      apply funext
      intro i
      change π.toRingHom (h • y i) = 0
      apply RingHom.mem_ker.mp
      rw [hπ]
      exact Ideal.mem_span_singleton.mpr ⟨y i, Algebra.smul_def _ _⟩
    · intro hx
      have hx' (i : E) : x i ∈ hIdeal(hat(R)) := by
        rw [← hπ]
        exact RingHom.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hx) i)
      choose y hy using fun i => Ideal.mem_span_singleton.mp (hx' i)
      exact ⟨y, Submodule.mem_top, funext fun i => (Algebra.smul_def h (y i)).trans (hy i).symm⟩
  let e := (e₁.symm.toLinearEquiv.rTensor M) ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul M _ ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hk ≪≫ₗ f.quotKerEquivOfSurjective hs
  refine ⟨e.toAddEquiv.toIntLinearEquiv, fun x => ?_⟩
  change f.quotKerEquivOfSurjective hs ((Submodule.quotEquivOfEq _ _ hk)
    (TensorProduct.quotTensorEquivQuotSMul M _ (e₁.symm.toLinearEquiv.rTensor M (1 ⊗ₜ[S] x)))) = _
  rw [LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  rfl

/-- Paper: Complete §I.3.2.3. Setting q=1 degreewise gives the ordinary de Rham
complex of the special fibre over the integers. -/
theorem reduction_deRham :
    Nonempty (((ModuleCat.extendScalars (Polynomial.evalRingHom (1 : ℤ))).mapHomologicalComplex
      (.up ℕ)).obj F.L ≅ KaehlerDifferential.deRhamComplex ℤ (red(R))) := by
  classical
  let q := Polynomial.evalRingHom (1 : ℤ)
  let := q.toAlgebra
  obtain ⟨B, hB⟩ := reduced_basis F
  choose e he using fun p : ℕ => reduced_coeffs (R := R) (Fin p ↪o Fin d)
  let w (p : ℕ) := (wedgeBasis B p).equivFun
  let iso (p : ℕ) := ((e p).trans ((w p).symm.restrictScalars ℤ)).toModuleIso
  refine ⟨HomologicalComplex.Hom.isoOfComponents iso ?_⟩
  intro p c hpc
  obtain rfl : p + 1 = c := hpc
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (Fin p ↪o Fin d) → hat(R) at x
  have hL : F.L.d p (p+1) = ModuleCat.ofHom (jacksonDifferential F.partialOp p) :=
    CochainComplex.of_d (fun n => ModuleCat.of S ((Fin n ↪o Fin d) → hat(R)))
      (fun n => ModuleCat.ofHom (jacksonDifferential F.partialOp n)) p
  change (deRhamComplex ℤ (red(R))).d p (p+1) ((w p).symm (e p ((1 : ℤ) ⊗ₜ[S] x))) =
    (w (p+1)).symm (e (p+1) (((ModuleCat.extendScalars q).map (F.L.d p (p+1))) ((1 : ℤ) ⊗ₜ[S] x)))
  rw [deRhamComplex_d, hL]
  change deRhamDifferential (A := ℤ) p ((w p).symm (e p ((1 : ℤ) ⊗ₜ[S] x))) =
    (w (p+1)).symm (e (p+1) ((1 : ℤ) ⊗ₜ[S] jacksonDifferential F.partialOp p x))
  erw [he p x, he (p+1) (jacksonDifferential F.partialOp p x), LinearEquiv.eq_symm_apply]
  funext J
  let t₀ := fun i => AdicCompletion.evalOneₐ (hIdeal(R)) (F.t i)
  change (wedgeBasis B (p+1)).repr (deRhamDifferential (A := ℤ) p ((w p).symm _)) J =
    AdicCompletion.evalOneₐ _ (jacksonDifferential F.partialOp p x J)
  refine (deRham_coord t₀ B hB p J _).trans ?_
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  change _ • B.coord (J j) (D ℤ _ (w p ((w p).symm _) _)) = _
  rw [LinearEquiv.apply_symm_apply, reduced_coord F B hB]

end ReducedForms

end EtaleFrame

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The first d polynomial generators lift the
specified étale coordinates. The final k generators together with them present R. -/
structure FramedPresentation (d k : ℕ) (R : Type) [CommRing R] [Algebra S R]
    extends EtaleFrame d R where
  presentation : ToricPresentation (d+k) R
  coord : ∀ i, presentation.ε (MvPolynomial.X (Fin.castAdd k i)) = g (MvPolynomial.X i)

namespace FramedPresentation

variable (F : FramedPresentation d k R)
local notation "H" => AdicCompletion F.presentation.a P[d+k]

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The formally étale section into the ordinary
(h,J)-adic completion fixes the chosen parameters and reduces to the identity modulo (h,J). -/
theorem exists_section : ∃! s : R →ₐ[S] H,
    (∀ i : Fin d, s (F.g (MvPolynomial.X i)) = algebraMap P[d+k] H (MvPolynomial.X (Fin.castAdd k i))) ∧
    ∀ p : P[d+k], AdicCompletion.evalOneₐ _ (s (F.presentation.ε p)) = Ideal.Quotient.mk _ p := by
  let V := F.presentation
  let f := (Ideal.Quotient.mkₐ S (hIdeal(R))).comp V.ε
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp V.onto
  have ha : V.a = RingHom.ker f.toRingHom := by
    change V.J ⊔ hIdeal(P[d+k]) = RingHom.ker
      ((Ideal.Quotient.mk (hIdeal(R))).comp V.ε.toRingHom)
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← hIdeal_map V.ε,
      Ideal.comap_map_of_surjective V.ε.toRingHom V.onto, ← RingHom.ker_eq_comap_bot,
      sup_comm, Presentation.J]
  let e : (P[d+k] ⧸ V.a) ≃ₐ[S] red(R) :=
    (Ideal.quotientEquivAlgOfEq S ha).trans (Ideal.quotientKerAlgEquivOfSurjective hf)
  have he (p : P[d+k]) : e (Ideal.Quotient.mk V.a p) = f p := rfl
  let l := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ S (hIdeal(R)))
  have hl (p : P[d+k]) : l (V.ε p) = Ideal.Quotient.mk V.a p := by
    apply e.injective
    exact (e.apply_symm_apply (f p)).trans (he p).symm
  let b : P[d] →ₐ[S] P[d+k] := MvPolynomial.rename (Fin.castAdd k)
  have hcoord : l.comp F.g = (Ideal.Quotient.mkₐ S V.a).comp b := by
    apply MvPolynomial.algHom_ext
    intro i
    change l (F.g (MvPolynomial.X i)) = Ideal.Quotient.mk V.a (b (MvPolynomial.X i))
    rw [← F.coord i]
    simpa only [b, MvPolynomial.rename_X] using hl (MvPolynomial.X (Fin.castAdd k i))
  obtain ⟨s, ⟨hs, hfib⟩, huniq⟩ := existsUnique_etale_adicLift_over F.g F.etale b V.a l hcoord
  refine ⟨s, ⟨fun i => ?_, fun p => (hfib (V.ε p)).trans (hl p)⟩, ?_⟩
  · simpa only [AlgHom.comp_apply, b, MvPolynomial.rename_X, IsScalarTower.toAlgHom_apply] using
      AlgHom.congr_fun hs (MvPolynomial.X i)
  · intro t ht
    apply huniq t
    refine ⟨MvPolynomial.algHom_ext (fun i => ?_), ?_⟩
    · simpa only [AlgHom.comp_apply, b, MvPolynomial.rename_X, IsScalarTower.toAlgHom_apply] using ht.1 i
    · intro r
      obtain ⟨p, rfl⟩ := V.onto r
      exact (ht.2 p).trans (hl p).symm

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The polynomial section into H obtained by formal étaleness. -/
@[expose] def sectionMap := F.exists_section.exists.choose

section OrdinaryPrecision

open scoped Pointwise

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. For fixed factorial order r there
is one positive exponent m such that all powers (h,J)^(am) land in hᵃD+GᵣD. -/
theorem adic_power_bound (r : ℕ+) :
    let U := F.presentation
    let B := U.toAmbient.Bf U.J
    let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
    ∃ m : ℕ+, ∀ a : ℕ, (U.a ^ (a*m.val)).map (algebraMap P[d+k] (completed B)) ≤
      level (parameter (completed B)) a ⊔ Y.G r := by
  dsimp only
  let U := F.presentation
  let B := U.toAmbient.Bf U.J
  let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let I : Ideal U.C := U.specialEnvelope.object.ideal
  let γ : DividedPowers I :=
    U.specialEnvelope.object.dividedPowers
  let f := algebraMap P[d+k] (completed B)
  let M : Ideal U.C := (pdSystem (R := U.C) γ).level (3 * r.val)
  obtain ⟨e, he⟩ := U.localRho_factors ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  have hY : Y.rho = e.toRingHom.comp (reduction (completed B) 1) := he
  have hker : RingHom.ker Y.rho = Ideal.span {parameter (completed B)} := by
    ext x
    rw [RingHom.mem_ker, hY, RingHom.comp_apply, map_eq_zero_iff e.toRingHom e.injective]
    change Ideal.Quotient.mk (level (parameter (completed B)) 1) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
  have hcoeff (x : P[d+k]) : Y.rho (f x) = algebraMap P[d+k] U.C x := by
    rw [hY, RingHom.comp_apply]
    exact e.commutes x
  have hε : U.a ≤ (hIdeal(R)).comap U.ε.toRingHom := by
    rw [← hIdeal_map U.ε, Ideal.comap_map_of_surjective U.ε.toRingHom U.onto,
      ← RingHom.ker_eq_comap_bot, sup_comm]
    exact le_rfl
  have ha (x : P[d+k]) (hx : x ∈ U.a) :
      algebraMap P[d+k] U.C x ∈ U.specialEnvelope.object.ideal := by
    have hxR : U.ε.toRingHom x ∈ hIdeal(R) := hε hx
    have hz : U.specialAug (algebraMap P[d+k] U.C x) = 0 :=
      (RingHom.congr_fun U.specialAug_spec.1 x).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [level, pow_one] using hxR))
    exact U.ker_specialAug ▸ RingHom.mem_ker.mpr hz
  have hrad : U.a ≤ (M.comap (Y.rho.comp f)).radical := by
    intro x hx
    refine ⟨3 * r.val, ?_⟩
    have hm := ha x hx
    change Y.rho (f (x ^ (3 * r.val))) ∈ M
    rw [hcoeff, map_pow]
    change (algebraMap P[d+k] U.C x) ^ (3 * r.val) ∈
      (((3 * r.val).factorial : U.C) • γ.pdFiltration (3 * r.val) : Ideal U.C)
    rw [← γ.factorial_mul_dpow_eq_pow hm, ← smul_eq_mul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (γ.dpow_mem_pdFiltration hm)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad U.a.fg_of_isNoetherianRing
  have hm' : U.a ^ m.succ ≤ M.comap (Y.rho.comp f) :=
    (Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm
  have hbound : (U.a ^ m.succ).map f ≤ Ideal.span {parameter (completed B)} ⊔ Y.G r := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hz : Y.rho (f x) ∈ M := hm' hx
    obtain ⟨z, hz, heq⟩ := (Set.ext_iff.mp (Y.rho_image_H (3 * r.val)) (Y.rho (f x))).mpr hz
    have hd : f x - z ∈ Ideal.span {parameter (completed B)} := by
      rw [← hker, RingHom.mem_ker, map_sub, heq, sub_self]
    exact Submodule.mem_sup.mpr ⟨f x - z, hd, z, Y.H_three_le_G _ hz, sub_add_cancel _ _⟩
  refine ⟨⟨m.succ, Nat.succ_pos m⟩, fun a => ?_⟩
  have hp (I G : Ideal (completed B)) (n : ℕ) : (I ⊔ G) ^ n ≤ I ^ n ⊔ G := by
    induction n with
    | zero => simp only [pow_zero, Ideal.one_eq_top, top_sup_eq, le_refl]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine (mul_le_mul' ih le_rfl).trans ?_
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
        (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))
  rw [mul_comm a, pow_mul, Ideal.map_pow]
  exact (Ideal.pow_right_mono hbound a).trans (hp _ _ a)

end OrdinaryPrecision

section FinitePrecision

private theorem evalₐ_vanishes_below {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (hmn : m ≤ n) {z : AdicCompletion I A} (hz : AdicCompletion.evalₐ I n z = 0) :
    AdicCompletion.evalₐ I m z = 0 := by
  rw [← AdicCompletion.factorPow_evalₐ I hmn z, hz, map_zero]

private theorem finitePrecision_ext {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (I : Ideal A) {f g : AdicCompletion I A →ₐ[S] B}
    (h : ∀ x : A, f (algebraMap A _ x) = g (algebraMap A _ x))
    {m n : ℕ} (hf : ∀ z, AdicCompletion.evalₐ I m z = 0 → f z = 0)
    (hg : ∀ z, AdicCompletion.evalₐ I n z = 0 → g z = 0) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (max m n) x)
  let y := AdicCompletion.of I A a
  have hz : AdicCompletion.evalₐ I (max m n) (x - y) = 0 := by
    rw [map_sub, show AdicCompletion.evalₐ I (max m n) y = Ideal.Quotient.mk _ a from
      AdicCompletion.evalₐ_of I _ a, ha, sub_self]
  have hfx : f x = f y := sub_eq_zero.mp (by
    rw [← map_sub]; exact hf _ (evalₐ_vanishes_below I (le_max_left m n) hz))
  have hgx : g x = g y := sub_eq_zero.mp (by
    rw [← map_sub]; exact hg _ (evalₐ_vanishes_below I (le_max_right m n) hz))
  exact hfx.trans ((h a).trans hgx.symm)

end FinitePrecision

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The polynomial coefficient map extends
continuously from H, with a separate bound on ordinary order for each pair of
h-adic and factorial precisions of (4.1.1). -/
theorem exists_fromAdic :
    let c := CompletionPair.localPolynomial F.presentation.toPresentation
      ⟨(d+k), ⟨AlgEquiv.refl⟩⟩
    ∃! f : H →ₐ[S] F.presentation.coeff,
      (∀ p : P[d+k], f (algebraMap _ H p) = F.presentation.polynomial p) ∧
      ∀ ar : ℕ × ℕ, ∃ m : ℕ, ∀ z : H, AdicCompletion.evalₐ _ m z = 0 →
        (c.mixedEquiv (f z)).val ar = 0 := by
  classical
  dsimp only
  let U := F.presentation
  let B := U.toAmbient.Bf U.J
  let X := OrderRing.localB U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let c : CompletionPair X Y := CompletionPair.localPolynomial _ _
  let : Algebra S Y.HLimit := jacksonBase Y.HLimit
  let : IsScalarTower S P[d+k] Y.HLimit := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra S B := jacksonBase B
  let : IsScalarTower S P[d+k] B := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra S X.mixedLimit := Algebra.compHom X.mixedLimit (algebraMap S P[d+k])
  let : IsScalarTower S P[d+k] X.mixedLimit := IsScalarTower.of_algebraMap_eq' rfl
  let η := (c.mixedEquiv.toAlgHom).restrictScalars S
  let ι := IsScalarTower.toAlgHom S P[d+k] Y.HLimit
  let π (ar : ℕ × ℕ) : X.mixedLimit →ₐ[S] B ⧸ X.mixedIdeal ar :=
    ((Pi.evalAlgHom P[d+k] _ ar).comp X.mixedLimit.val).restrictScalars S
  let q (ar : ℕ × ℕ) := (π ar).comp (η.comp ι)
  have hker (ar : ℕ × ℕ) : ∃ m, U.a ^ m ≤ RingHom.ker (q ar).toRingHom := by
    let r : ℕ+ := ⟨ar.2 + 1, Nat.succ_pos _⟩
    obtain ⟨m, hm⟩ := F.adic_power_bound r
    refine ⟨ar.1 * m.val, fun p hp => ?_⟩
    have hmem : algebraMap P[d+k] (completed B) p ∈ Y.mixedIdeal ar :=
      (sup_le_sup le_rfl ((Y.G_antitone (Nat.le_succ ar.2)).trans (Y.G_le_H ar.2)))
        (hm ar.1 (Ideal.mem_map_of_mem _ hp))
    change (c.mixedEquiv (Y.HSystem.of (algebraMap P[d+k] (completed B) p))).val ar = 0
    rw [← map_zero (Ideal.Quotient.mk (X.mixedIdeal ar))]
    apply (c.exists_mixedEquiv.choose_spec _ ar 0).mpr
    change Ideal.Quotient.factor (show Y.H ar.2 ≤ Y.mixedIdeal ar from le_sup_right)
      (Ideal.Quotient.mk _ (algebraMap P[d+k] (completed B) p)) = _
    rw [Ideal.Quotient.factor_mk]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem).trans
      (map_zero (Ideal.Quotient.mk (Y.mixedIdeal ar))).symm
  let n (ar : ℕ × ℕ) := (hker ar).choose
  let g (ar : ℕ × ℕ) : H →ₐ[S] B ⧸ X.mixedIdeal ar :=
    (Ideal.Quotient.liftₐ _ (q ar) (hker ar).choose_spec).comp
      ((AdicCompletion.evalₐ U.a (n ar)).restrictScalars S)
  have hbase (ar : ℕ × ℕ) (p : P[d+k]) : g ar (algebraMap P[d+k] H p) = q ar p := by
    change (Ideal.Quotient.liftₐ _ (q ar) (hker ar).choose_spec)
      (AdicCompletion.evalₐ U.a (n ar) (AdicCompletion.of U.a P[d+k] p)) = q ar p
    rw [AdicCompletion.evalₐ_of]
    rfl
  have hg (ar : ℕ × ℕ) (z : H) (hz : AdicCompletion.evalₐ U.a (n ar) z = 0) : g ar z = 0 := by
    change (Ideal.Quotient.liftₐ _ (q ar) (hker ar).choose_spec)
      (AdicCompletion.evalₐ U.a (n ar) z) = 0
    rw [hz, map_zero]
  let G : H →ₐ[S] X.mixedLimit :=
    { toFun := fun z => ⟨fun ar => g ar z, by
        intro ar br hab
        let t := (Ideal.Quotient.factorₐ P[d+k] (X.mixedIdeal_antitone hab)).restrictScalars S
        have htg : t.comp (g br) = g ar := by
          apply finitePrecision_ext U.a (m := n br) (n := n ar)
          · intro p
            rw [AlgHom.comp_apply, hbase, hbase]
            exact (η (ι p)).property _ _ hab
          · intro z hz
            rw [AlgHom.comp_apply, hg br z hz, map_zero]
          · exact hg ar
        exact AlgHom.congr_fun htg z⟩
      map_one' := Subtype.ext (funext fun ar => map_one (g ar))
      map_mul' x y := Subtype.ext (funext fun ar => map_mul (g ar) x y)
      map_zero' := Subtype.ext (funext fun ar => map_zero (g ar))
      map_add' x y := Subtype.ext (funext fun ar => map_add (g ar) x y)
      commutes' s := Subtype.ext (funext fun ar => (g ar).commutes s) }
  let f := (c.mixedEquiv.symm.toAlgHom.restrictScalars S).comp G
  have hη (z : H) : η (f z) = G z := c.mixedEquiv.apply_symm_apply _
  refine ⟨f, ⟨?_, fun ar => ⟨n ar, fun z hz => ?_⟩⟩, ?_⟩
  · intro p
    apply c.mixedEquiv.injective
    exact (hη _).trans (Subtype.ext (funext fun ar => hbase ar p))
  · change (η (f z)).val ar = 0
    rw [hη]
    exact hg ar z hz
  · intro u hu
    apply AlgHom.ext
    intro z
    apply c.mixedEquiv.injective
    apply Subtype.ext
    funext ar
    obtain ⟨m, hm⟩ := hu.2 ar
    have hfg : (π ar).comp (η.comp u) = g ar := by
      apply finitePrecision_ext U.a (m := m) (n := n ar)
      · intro p
        exact (congrArg ((π ar).comp η) (hu.1 p)).trans (hbase ar p).symm
      · exact hm
      · exact hg ar
    change (η (u z)).val ar = (η (f z)).val ar
    rw [hη]
    exact AlgHom.congr_fun hfg z

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The continuous map from H to the completed coefficients. -/
@[expose] def fromAdic := F.exists_fromAdic.exists.choose

section CompletedSection

private theorem ordinary_completion_h_complete :
    IsAdicComplete (hIdeal(H)) H := by
  let U := F.presentation
  let inc := IsScalarTower.toAlgHom S P[d+k] H
  let A : Ideal H := U.a.map (algebraMap P[d+k] H)
  have hA : IsAdicComplete A H :=
    (completion_noetherian P[d+k] U.a inferInstance U.a.fg_of_isNoetherianRing).2
  have hle : hIdeal(H) ≤ A := by
    rw [← hIdeal_map inc]
    exact Ideal.map_mono (show hIdeal(P[d+k]) ≤ U.a from le_sup_right)
  exact isAdicComplete_of_le_of_fg_of_isAdicComplete hle hA (Submodule.fg_span_singleton _)

private theorem exists_sectionH :
    ∃ f : hat(R) →ₐ[S] H, ∀ x : R, f (algebraMap R _ x) = F.sectionMap x := by
  let : IsAdicComplete (hIdeal(H)) H := ordinary_completion_h_complete F
  exact AdicCompletion.exists_algHom_of_isAdicComplete (hIdeal(R)) (hIdeal(H))
    F.sectionMap (hIdeal_map F.sectionMap).le

private def sectionH : hat(R) →ₐ[S] H := (exists_sectionH F).choose

private theorem sectionH_algebraMap (x : R) : sectionH F (algebraMap R _ x) = F.sectionMap x :=
  (exists_sectionH F).choose_spec x

private theorem coeff_hHausdorff :
    IsHausdorff (hIdeal(F.presentation.coeff)) F.presentation.coeff := by
  let U := F.presentation
  let B := U.toAmbient.Bf U.J
  let X := OrderRing.localB U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let c := CompletionPair.localPolynomial U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let : Algebra S Y.HLimit := jacksonBase Y.HLimit
  let : IsScalarTower S P[d+k] Y.HLimit := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra S B := jacksonBase B
  let : IsScalarTower S P[d+k] B := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra S X.mixedLimit := Algebra.compHom X.mixedLimit (algebraMap S P[d+k])
  let : IsScalarTower S P[d+k] X.mixedLimit := IsScalarTower.of_algebraMap_eq' rfl
  let η : F.presentation.coeff →ₐ[S] X.mixedLimit := c.mixedEquiv.toAlgHom.restrictScalars S
  refine ⟨fun z hz => ?_⟩
  apply c.mixedEquiv.injective
  apply Subtype.ext
  funext ar
  let π : X.mixedLimit →ₐ[S] B ⧸ X.mixedIdeal ar :=
    ((Pi.evalAlgHom P[d+k] _ ar).comp X.mixedLimit.val).restrictScalars S
  let q := π.comp η
  change q z = q 0
  rw [map_zero]
  have hpow : z ∈ (hIdeal(U.coeff)) ^ ar.1 := by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hz ar.1
  have hmem := Ideal.mem_map_of_mem q.toRingHom hpow
  rw [Ideal.map_pow, hIdeal_map q] at hmem
  have hmap : (hIdeal(B ⧸ X.mixedIdeal ar)) ^ ar.1 = ⊥ := by
    rw [← hIdeal_map (Ideal.Quotient.mkₐ S (X.mixedIdeal ar)), ← Ideal.map_pow]
    exact Ideal.map_mk_eq_bot_of_le (show level (parameter B) ar.1 ≤ X.mixedIdeal ar
      from le_sup_left)
  exact (Ideal.mem_bot.mp (hmap ▸ hmem))

end CompletedSection

/-- Paper: Complete Equation (I.3.2.3.2), p. 86. The completed coefficient map extends the composite
of the formally étale section and the mixed-continuous map to the target. -/
theorem exists_sectionQ : ∃! s : hat(R) →ₐ[S] F.presentation.coeff,
    ∀ r : R, s (algebraMap R _ r) = F.fromAdic (F.sectionMap r) := by
  let f := F.fromAdic.comp (sectionH F)
  have hf (r : R) : f (algebraMap R _ r) = F.fromAdic (F.sectionMap r) :=
    congrArg F.fromAdic (sectionH_algebraMap F r)
  let : IsHausdorff (hIdeal(F.presentation.coeff)) F.presentation.coeff := coeff_hHausdorff F
  exact ⟨f, hf, fun s hs => hCompletion_hom_ext fun x => (hs x).trans (hf x).symm⟩

/-- Paper: Complete Equation (I.3.2.3.2), p. 86. The coefficient map s_q of the comparison. -/
@[expose] def sectionQ := F.exists_sectionQ.exists.choose

section OrdinaryDilation

private theorem evalₐ_eq_zero_iff_mem {A : Type*} [CommRing A] (I : Ideal A) (hI : I.FG)
    (n : ℕ) (z : AdicCompletion I A) :
    AdicCompletion.evalₐ I n z = 0 ↔ z ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
  rw [← Submodule.restrictScalars_mem A ((I ^ n).map _) z, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker]
  have he : (I ^ n • ⊤ : Ideal A) = I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  rw [← AdicCompletion.factor_eval_eq_evalₐ I z he.le]
  exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq A he).injective

private theorem adic_mul_cancel_precision {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (c : A) (hc : Function.Injective (c * ·)) (n : ℕ) :
    ∃ m, n ≤ m ∧ ∀ x, c * x ∈ I ^ m → x ∈ I ^ n := by
  let J : Ideal A := Ideal.span {c}
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (J : Submodule A A)
  refine ⟨n + k, Nat.le_add_right _ _, fun x hx => ?_⟩
  have hy : c * x ∈ I ^ (n + k) ⊓ J :=
    ⟨hx, J.mul_mem_right x (Ideal.mem_span_singleton_self c)⟩
  have he : I ^ (n + k) ⊓ J = I ^ n * (I ^ k ⊓ J) := by
    have E := hk (n + k) (Nat.le_add_left _ _)
    simpa only [Nat.add_sub_cancel, smul_eq_mul, Ideal.mul_top] using E
  rw [he] at hy
  have hz : c * x ∈ J * I ^ n :=
    (mul_le_mul' le_rfl (inf_le_right : I ^ k ⊓ J ≤ J)).trans_eq (mul_comm _ _) hy
  obtain ⟨y, hy, eq⟩ := Ideal.mem_span_singleton_mul.mp hz
  exact hc eq ▸ hy

private theorem polynomial_shift_preserves (i : Fin (d+k)) :
    (F.presentation.a ^ 1).map (jacksonShift i) ≤ F.presentation.a := by
  rw [pow_one, Ideal.map_le_iff_le_comap]
  intro x hx
  have hh : (MvPolynomial.C h : P[d+k]) ∈ F.presentation.a :=
    (show hIdeal(P[d+k]) ≤ F.presentation.a from le_sup_right) (Ideal.mem_span_singleton_self _)
  have e := jacksonPolynomial_difference i x
  change jacksonShift i x ∈ F.presentation.a
  rw [← sub_add_cancel (jacksonShift i x) x, ← e]
  exact F.presentation.a.add_mem
    (F.presentation.a.mul_mem_right _ (F.presentation.a.mul_mem_right _ hh)) hx

private def ordinaryShift (i : Fin (d+k)) : H →ₐ[S] H :=
  AdicCompletion.algHomOfMapPowLe S (jacksonShift i) (polynomial_shift_preserves F i)

private theorem ordinaryShift_algebraMap (i : Fin (d+k)) (p : P[d+k]) :
    ordinaryShift F i (algebraMap P[d+k] H p) =
      algebraMap P[d+k] H (jacksonShift i p) :=
  AdicCompletion.algHomOfMapPowLe_algebraMap _ _ _ _

private theorem ordinaryShift_eval_congr (i : Fin (d+k)) (n : ℕ) {x y : H}
    (he : AdicCompletion.evalₐ F.presentation.a n x = AdicCompletion.evalₐ F.presentation.a n y) :
    AdicCompletion.evalₐ F.presentation.a n (ordinaryShift F i x) =
      AdicCompletion.evalₐ F.presentation.a n (ordinaryShift F i y) := by
  have h : AdicCompletion.evalₐ F.presentation.a (1 * n) x =
      AdicCompletion.evalₐ F.presentation.a (1 * n) y := by
    exact (Nat.one_mul n).symm ▸ he
  unfold ordinaryShift
  rw [AdicCompletion.evalₐ_algHomOfMapPowLe, AdicCompletion.evalₐ_algHomOfMapPowLe, h]

private theorem ordinaryShift_fixed_mod (i : Fin (d+k)) (z : H) :
    AdicCompletion.evalOneₐ F.presentation.a (ordinaryShift F i z) =
      AdicCompletion.evalOneₐ F.presentation.a z := by
  let I := F.presentation.a
  let q : P[d+k] ⧸ I ^ 1 →+* P[d+k] ⧸ I := Ideal.Quotient.factor (by rw [pow_one])
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 z)
  let y := AdicCompletion.of I P[d+k] p
  have he : AdicCompletion.evalₐ I 1 z = AdicCompletion.evalₐ I 1 y :=
    hp.symm.trans (AdicCompletion.evalₐ_of I 1 p).symm
  have hz : AdicCompletion.evalOneₐ I z = AdicCompletion.evalOneₐ I y := congrArg q he
  have hσ : AdicCompletion.evalOneₐ I (ordinaryShift F i z) =
      AdicCompletion.evalOneₐ I (ordinaryShift F i y) :=
    congrArg q (ordinaryShift_eval_congr F i 1 he)
  rw [hz, hσ]
  have hb := congrArg (AdicCompletion.evalOneₐ I) (ordinaryShift_algebraMap F i p)
  change AdicCompletion.evalOneₐ I (ordinaryShift F i y) =
    AdicCompletion.evalOneₐ I (AdicCompletion.of I P[d+k] (jacksonShift i p)) at hb
  rw [hb, AdicCompletion.evalOneₐ_of]
  change Ideal.Quotient.mk I (jacksonShift i p) = Ideal.Quotient.mk I p
  apply Ideal.Quotient.eq.mpr
  rw [← jacksonPolynomial_difference]
  exact I.mul_mem_right _ (I.mul_mem_right _
    ((show hIdeal(P[d+k]) ≤ I from le_sup_right) (Ideal.mem_span_singleton_self _)))

private theorem ordinaryFactor_regular (i : Fin (d+k)) :
    Function.Injective ((algebraMap S H h * algebraMap P[d+k] H (MvPolynomial.X i)) * ·) := by
  have hh : algebraMap S P[d+k] h ≠ 0 :=
    fun hz => EtaleFrame.h_ne_zero ((MvPolynomial.C_injective _ _) (hz.trans (map_zero (algebraMap S P[d+k])).symm))
  have hinj := EtaleFrame.adic_mul_injective F.presentation.a (algebraMap S P[d+k] h * MvPolynomial.X i)
    (mul_right_injective₀ (mul_ne_zero hh (MvPolynomial.X_ne_zero i)))
  simpa only [map_mul, ← IsScalarTower.algebraMap_apply S P[d+k] H] using hinj

end OrdinaryDilation

section MixedDilation

private theorem jackson_mixed_zero (i : Fin (d+k)) (ar : ℕ × ℕ)
    (z : F.presentation.coeff) :
    let c := CompletionPair.localPolynomial F.presentation.toPresentation
      ⟨d+k, ⟨AlgEquiv.refl⟩⟩
    (c.mixedEquiv z).val (ar.1, 3 * (ar.2 + 1)) = 0 →
    (c.mixedEquiv (F.presentation.partialOp i z)).val ar = 0 := by
  let U := F.presentation
  let B := U.toAmbient.Bf U.J
  let X := OrderRing.localB U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let c : CompletionPair X Y := CompletionPair.localPolynomial _ _
  let D := c.jacksonD U.toric i
  let : Algebra S (completed B) := jacksonBase (completed B)
  let m := 3 * (ar.2 + 1)
  dsimp only
  intro hz
  have spec := (c.exists_jacksonCcD U.toric i).exists.choose_spec
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val m)
  have hbm : b ∈ Y.mixedIdeal (ar.1, m) := by
    have hh := (c.exists_mixedEquiv.choose_spec z (ar.1, m) 0).mp
      (hz.trans (map_zero (Ideal.Quotient.mk (X.mixedIdeal (ar.1, m)))).symm)
    have hle : Y.HSystem.level m ≤ Y.mixedIdeal (ar.1, m) := le_sup_right
    have hh' : Ideal.Quotient.mk (Y.mixedIdeal (ar.1, m)) b = 0 :=
      (Ideal.Quotient.factor_mk hle b).symm.trans
        ((congrArg (Ideal.Quotient.factor hle) hb).trans
          (hh.trans ((congrArg (Ideal.Quotient.mk _) (map_zero (toCompletion B))).trans
            (map_zero (Ideal.Quotient.mk _)))))
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh'
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hbm
  have hDv : D v ∈ Y.H ar.2 := by
    have hv' : (0 : Y.HLimit).val m = Ideal.Quotient.mk (Y.HSystem.level m) v :=
      (Ideal.Quotient.eq_zero_iff_mem.mpr hv).symm
    have e := spec 0 ar.2 v hv'
    rw [map_zero] at e
    exact Ideal.Quotient.eq_zero_iff_mem.mp e.symm
  have hDu : D u ∈ level (parameter (completed B)) ar.1 := by
    change u ∈ Ideal.span {parameter (completed B)} ^ ar.1 at hu
    rw [Ideal.span_singleton_pow] at hu
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hu
    have hx' : u = h ^ ar.1 • x := by
      rw [hx, Algebra.smul_def, map_pow]
      rfl
    change D u ∈ Ideal.span {parameter (completed B)} ^ ar.1
    rw [hx', map_smul, Ideal.span_singleton_pow]
    refine Ideal.mem_span_singleton.mpr ⟨D x, ?_⟩
    rw [Algebra.smul_def, map_pow]
    rfl
  have hDb : D b ∈ Y.mixedIdeal ar := by
    rw [← huv, map_add]
    exact Submodule.mem_sup.mpr ⟨D u, hDu, D v, hDv, rfl⟩
  change (c.mixedEquiv (c.jacksonCcD U.toric i z)).val ar = 0
  rw [← map_zero (Ideal.Quotient.mk (X.mixedIdeal ar))]
  apply (c.exists_mixedEquiv.choose_spec _ ar 0).mpr
  have hle : Y.HSystem.level ar.2 ≤ Y.mixedIdeal ar := le_sup_right
  exact (congrArg (Ideal.Quotient.factor hle) (spec z ar.2 b hb.symm)).trans
    ((Ideal.Quotient.factor_mk hle (D b)).trans
      ((Ideal.Quotient.eq_zero_iff_mem.mpr hDb).trans
        ((congrArg (Ideal.Quotient.mk _) (map_zero (toCompletion B))).trans
          (map_zero (Ideal.Quotient.mk _))).symm))

private theorem fromAdic_polynomial_partial (i : Fin (d+k)) (p : P[d+k]) :
    F.presentation.partialOp i (F.fromAdic (algebraMap P[d+k] H p)) =
      F.fromAdic (algebraMap P[d+k] H (jacksonPolynomial i p)) := by
  let U := F.presentation
  let B := U.toAmbient.Bf U.J
  let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let c := CompletionPair.localPolynomial U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  have hp := F.exists_fromAdic.exists.choose_spec.1
  change ∀ p : P[d+k], F.fromAdic (algebraMap _ H p) = F.presentation.polynomial p at hp
  rw [hp, hp]
  change c.jacksonCcD U.toric i (Y.HSystem.of (algebraMap P[d+k] (completed B) p)) =
    Y.HSystem.of (algebraMap P[d+k] (completed B) (jacksonPolynomial i p))
  rw [c.jacksonCcD_of, c.jacksonD_coeff]

end MixedDilation

section DifferenceComparison

private theorem fromAdic_partial_of_difference (i : Fin (d+k)) (z w : H)
    (hdiff : (algebraMap S H h * algebraMap P[d+k] H (MvPolynomial.X i)) * w =
      ordinaryShift F i z - z) :
    F.presentation.partialOp i (F.fromAdic z) = F.fromAdic w := by
  let U := F.presentation
  let B := U.toAmbient.Bf U.J
  let X := OrderRing.localB U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let c := CompletionPair.localPolynomial U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let I := U.a
  let t := algebraMap S H h * algebraMap P[d+k] H (MvPolynomial.X i)
  let A := I.map (algebraMap P[d+k] H)
  let : IsNoetherianRing H :=
    (completion_noetherian P[d+k] I inferInstance I.fg_of_isNoetherianRing).1
  have hval (a : U.coeff) (b : U.coeff) (ar : ℕ × ℕ) :
      (c.mixedEquiv (a - b)).val ar = (c.mixedEquiv a).val ar - (c.mixedEquiv b).val ar :=
    congrArg (fun q : X.mixedLimit => q.val ar) (map_sub c.mixedEquiv a b)
  apply c.mixedEquiv.injective
  apply Subtype.ext
  funext ar
  have hcont := F.exists_fromAdic.exists.choose_spec.2
  obtain ⟨m, hm⟩ := hcont (ar.1, 3 * (ar.2 + 1))
  obtain ⟨n, hn⟩ := hcont ar
  obtain ⟨k₀, _, hk⟩ := adic_mul_cancel_precision A t (ordinaryFactor_regular F i) n
  let l := max m k₀
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I l z)
  let a := algebraMap P[d+k] H p
  let b := algebraMap P[d+k] H (jacksonPolynomial i p)
  have he : AdicCompletion.evalₐ I l z = AdicCompletion.evalₐ I l a :=
    hp.symm.trans (AdicCompletion.evalₐ_of I l p).symm
  have hzero : AdicCompletion.evalₐ I l (z - a) = 0 := by rw [map_sub, he, sub_self]
  have hshift := ordinaryShift_eval_congr F i l he
  have hb : t * b = ordinaryShift F i a - a := by
    have eq := congrArg (algebraMap P[d+k] H) (jacksonPolynomial_difference i p)
    rw [map_mul, map_mul, map_sub] at eq
    change algebraMap P[d+k] H (algebraMap S P[d+k] h) * algebraMap P[d+k] H
      (MvPolynomial.X i) * b = _ at eq
    rw [← IsScalarTower.algebraMap_apply S P[d+k] H] at eq
    exact eq.trans (congrArg (· - a) (ordinaryShift_algebraMap F i p).symm)
  have hmul : AdicCompletion.evalₐ I l (t * (w - b)) = 0 := by
    rw [mul_sub, hdiff, hb, map_sub, map_sub, map_sub, hshift, he, sub_self]
  have hmem : t * (w - b) ∈ A ^ k₀ := by
    rw [← Ideal.map_pow]
    exact (evalₐ_eq_zero_iff_mem I I.fg_of_isNoetherianRing _ _).mp
      (evalₐ_vanishes_below I (le_max_right _ _) hmul)
  have hw : AdicCompletion.evalₐ I n (w - b) = 0 := by
    apply (evalₐ_eq_zero_iff_mem I I.fg_of_isNoetherianRing _ _).mpr
    rw [Ideal.map_pow]
    exact hk _ hmem
  have left := jackson_mixed_zero F i ar (F.fromAdic (z - a))
    (hm _ (evalₐ_vanishes_below I (le_max_left _ _) hzero))
  rw [map_sub, map_sub, hval, sub_eq_zero] at left
  have right := hn (w - b) hw
  change (c.mixedEquiv (F.fromAdic (w - b))).val ar = 0 at right
  rw [map_sub, hval, sub_eq_zero] at right
  exact left.trans ((congrArg (fun y : U.coeff => (c.mixedEquiv y).val ar)
    (fromAdic_polynomial_partial F i p)).trans right.symm)

end DifferenceComparison

section CompletedDilation

private theorem sectionH_t (i : Fin d) : sectionH F (F.t i) =
    algebraMap P[d+k] H (MvPolynomial.X (Fin.castAdd k i)) :=
  (sectionH_algebraMap F _).trans (F.exists_section.exists.choose_spec.1 i)

private theorem sectionH_intertwines (i : Fin (d+k)) (σ : hat(R) →ₐ[S] hat(R))
    (hcoord : ∀ j : Fin d, ordinaryShift F i (sectionH F (F.t j)) = sectionH F (σ (F.t j)))
    (hσ : ∀ x, AdicCompletion.evalOneₐ (hIdeal(R)) (σ x) =
      AdicCompletion.evalOneₐ _ x) :
    (ordinaryShift F i).comp (sectionH F) = (sectionH F).comp σ := by
  let inc := IsScalarTower.toAlgHom S R (hat(R))
  let I := F.presentation.a
  let A : Ideal H := I.map (algebraMap P[d+k] H)
  let τ := ordinaryShift F i
  let α := sectionH F
  let : IsAdicComplete (hIdeal(H)) H := ordinary_completion_h_complete F
  let : IsAdicComplete A H :=
    (completion_noetherian P[d+k] I inferInstance I.fg_of_isNoetherianRing).2
  have hA : RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom = A :=
    AdicCompletion.ker_evalOneₐ_eq_map _ I.fg_of_isNoetherianRing
  have hsmall : hIdeal(H) ≤ A := by
    rw [← hIdeal_map (IsScalarTower.toAlgHom S P[d+k] H)]
    exact Ideal.map_mono (show hIdeal(P[d+k]) ≤ I from le_sup_right)
  apply hCompletion_hom_ext
  have he : (τ.comp α).comp inc = (α.comp σ).comp inc := by
    apply EtaleFrame.etale_hom_ext_mod A F.g F.etale
    · apply MvPolynomial.algHom_ext
      intro j
      exact hcoord j
    · intro x
      apply Ideal.Quotient.eq.mpr
      change τ (α (inc x)) - α (σ (inc x)) ∈ A
      rw [← hA, RingHom.mem_ker]
      change AdicCompletion.evalOneₐ I (τ (α (inc x)) - α (σ (inc x))) = 0
      rw [map_sub, ordinaryShift_fixed_mod, sub_eq_zero]
      symm
      apply sub_eq_zero.mp
      rw [← map_sub, ← map_sub]
      change (AdicCompletion.evalOneₐ I).toRingHom (α (σ (inc x) - inc x)) = 0
      apply RingHom.mem_ker.mp
      rw [hA]
      apply hsmall
      rw [← hIdeal_map α]
      apply Ideal.mem_map_of_mem
      rw [← EtaleFrame.hCompletion_ker_evalOne, RingHom.mem_ker]
      change AdicCompletion.evalOneₐ _ (σ (inc x) - inc x) = 0
      rw [map_sub, hσ, sub_self]
  exact AlgHom.congr_fun he

private theorem sectionQ_eq_comp : F.sectionQ = F.fromAdic.comp (sectionH F) := by
  symm
  exact F.exists_sectionQ.unique (fun x => congrArg F.fromAdic (sectionH_algebraMap F x))
    F.exists_sectionQ.exists.choose_spec

private theorem ordinaryShift_X (i j : Fin (d+k)) :
    ordinaryShift F i (algebraMap P[d+k] H (MvPolynomial.X j)) =
      if j = i then algebraMap S H Polynomial.X * algebraMap P[d+k] H (MvPolynomial.X j)
      else algebraMap P[d+k] H (MvPolynomial.X j) := by
  classical
  rw [ordinaryShift_algebraMap]
  have he : jacksonShift i (MvPolynomial.X j) =
      if j = i then (MvPolynomial.C Polynomial.X) * MvPolynomial.X j else MvPolynomial.X j :=
    MvPolynomial.aeval_X _ _
  rw [he]
  split_ifs
  · rw [map_mul]
    rfl
  · rfl

end CompletedDilation

/-- Paper: Complete Equation (I.3.2.3.2), p. 86. The Tᵢ-coefficient of the differential is the
image of the ith derivative. -/
theorem partial_sectionQ (i : Fin d) (x : hat(R)) :
    F.presentation.partialOp (Fin.castAdd k i) (F.sectionQ x) = F.sectionQ (F.partialOp i x) := by
  classical
  rw [sectionQ_eq_comp F]
  apply fromAdic_partial_of_difference
  have hl : (ordinaryShift F (Fin.castAdd k i)).comp (sectionH F) =
      (sectionH F).comp (F.shift i) := by
    apply sectionH_intertwines F _ _ _ (F.shift_mod_h i)
    intro j
    rw [sectionH_t, ordinaryShift_X, F.shift_t]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, map_mul, AlgHom.commutes, sectionH_t]
    · have hj' : Fin.castAdd k j ≠ Fin.castAdd k i := fun h => hj (Fin.ext (congrArg (fun t : Fin (d+k) => t.val) h))
      rw [ite_eq_right hj, ite_eq_right hj', sectionH_t]
  have hd := congrArg (sectionH F) (F.partial_difference i x)
  rw [map_mul, map_mul, AlgHom.commutes, sectionH_t, map_sub] at hd
  exact hd.trans (congrArg (· - sectionH F x) (AlgHom.congr_fun hl x).symm)

/-- Paper: Complete Equation (I.3.2.3.2), p. 86. The derivative in every auxiliary Y-direction vanishes. -/
theorem aux_partial_sectionQ (j : Fin k) (x : hat(R)) :
    F.presentation.partialOp (Fin.natAdd d j) (F.sectionQ x) = 0 := by
  classical
  rw [sectionQ_eq_comp F]
  have hl : (ordinaryShift F (Fin.natAdd d j)).comp (sectionH F) =
      (sectionH F).comp (AlgHom.id S _) := by
    apply sectionH_intertwines F _ _ _ (fun _ => rfl)
    intro i
    rw [sectionH_t, ordinaryShift_X, AlgHom.id_apply, sectionH_t]
    apply ite_eq_right
    intro h
    have e := congrArg (fun t : Fin (d+k) => t.val) h
    change i.val = d + j.val at e
    exact (Nat.not_lt_of_ge (by omega : d ≤ i.val)) i.isLt
  have hdiff : (algebraMap S H h * algebraMap P[d+k] H (MvPolynomial.X (Fin.natAdd d j))) * 0 =
      ordinaryShift F (Fin.natAdd d j) (sectionH F x) - sectionH F x := by
    rw [mul_zero, show ordinaryShift F (Fin.natAdd d j) (sectionH F x) = sectionH F x
      from AlgHom.congr_fun hl x, sub_self]
  exact (fromAdic_partial_of_difference F _ _ _ hdiff).trans (map_zero F.fromAdic)

section WedgeCoordinates

private def restrictWedge {b d k : ℕ} (J : Fin b ↪o Fin (d+k))
    (hJ : ∀ i, (J i).val < d) : Fin b ↪o Fin d :=
  OrderEmbedding.ofStrictMono (fun i => (J i).castLT (hJ i))
    (fun _ _ h => J.strictMono h)

private theorem restrictWedge_trans {b d k : ℕ} (J : Fin b ↪o Fin (d+k))
    (hJ : ∀ i, (J i).val < d) :
    (restrictWedge J hJ).trans (Fin.castLEOrderEmb (Nat.le_add_right d k)) = J := by
  ext i
  rfl

private theorem wedge_cast_bounds {b d k : ℕ} (I : Fin b ↪o Fin d) (i : Fin b) :
    ((I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) i).val < d :=
  (I i).isLt

private def compareWedge (b : ℕ) : ((Fin b ↪o Fin d) → hat(R)) →ₗ[S]
    ((Fin b ↪o Fin (d+k)) → F.presentation.coeff) :=
  LinearMap.pi fun J =>
    if hJ : ∀ i, (J i).val < d then F.sectionQ.toLinearMap.comp (LinearMap.proj (restrictWedge J hJ))
    else 0

private theorem compareWedge_coord (b : ℕ) (x : (Fin b ↪o Fin d) → hat(R))
    (I : Fin b ↪o Fin d) :
    compareWedge F b x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) = F.sectionQ (x I) := by
  classical
  have hI := wedge_cast_bounds (k := k) I
  have e : restrictWedge (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) hI = I := by
    ext i
    rfl
  simp only [compareWedge, LinearMap.pi_apply, dite_eq_left hI, e, LinearMap.comp_apply,
    LinearMap.proj_apply, AlgHom.toLinearMap_apply]

private theorem compareWedge_aux (b : ℕ) (x : (Fin b ↪o Fin d) → hat(R))
    (J : Fin b ↪o Fin (d+k)) (hJ : ∃ i, d ≤ (J i).val) :
    compareWedge F b x J = 0 := by
  classical
  have hn : ¬ ∀ i, (J i).val < d := fun h => hJ.elim fun i hi => (Nat.not_lt_of_ge hi) (h i)
  simp only [compareWedge, LinearMap.pi_apply, dite_eq_right hn, LinearMap.zero_apply]

private theorem differential_compareWedge (b : ℕ) (x : (Fin b ↪o Fin d) → hat(R)) :
    jacksonDifferential F.presentation.partialOp b (compareWedge F b x) =
      compareWedge F (b+1) (jacksonDifferential F.partialOp b x) := by
  classical
  funext J
  by_cases hJ : ∀ i, (J i).val < d
  · let I := restrictWedge J hJ
    rw [← restrictWedge_trans J hJ]
    change _ = compareWedge F (b + 1) (jacksonDifferential F.partialOp b x)
      (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k)))
    rw [compareWedge_coord]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro j _
    change (-1 : ℤ) ^ j.val • F.presentation.partialOp (Fin.castAdd k (I j))
      (compareWedge F b x ((j.succAboveOrderEmb.trans I).trans
        (Fin.castLEOrderEmb (Nat.le_add_right d k)))) = _
    rw [compareWedge_coord, F.partial_sectionQ]
  · obtain ⟨u, hu⟩ : ∃ u, d ≤ (J u).val := by
      simpa only [not_forall, Nat.not_lt] using hJ
    rw [compareWedge_aux F _ _ _ ⟨u, hu⟩]
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : u = j
    · subst u
      let l : Fin k := ⟨(J j).val - d, by have hlt := (J j).isLt; omega⟩
      have he : J j = Fin.natAdd d l := Fin.ext (by dsimp [l]; omega)
      by_cases hI : ∀ v, ((j.succAboveOrderEmb.trans J) v).val < d
      · rw [he, ← restrictWedge_trans (j.succAboveOrderEmb.trans J) hI,
          compareWedge_coord, F.aux_partial_sectionQ, smul_zero]
      · have hI' : ∃ v, d ≤ ((j.succAboveOrderEmb.trans J) v).val := by
          simpa only [not_forall, Nat.not_lt] using hI
        rw [compareWedge_aux F _ _ _ hI', map_zero, smul_zero]
    · obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq e
      have hI' : ∃ v, d ≤ ((j.succAboveOrderEmb.trans J) v).val := by
        exact ⟨v, by simpa only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, hv] using hu⟩
      rw [compareWedge_aux F _ _ _ hI', map_zero, smul_zero]

end WedgeCoordinates

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. There is an actual cochain map in the printed
direction. It sends each ordered dt-wedge to its dT-wedge via s_q and gives zero
on every target component containing an auxiliary dY. -/
theorem exists_comparison :
    ∃! f : F.L ⟶ F.presentation.K, ∀ b (x : F.L.X b),
      (∀ I : Fin b ↪o Fin d, f.f b x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) =
        F.sectionQ (x I)) ∧
      ∀ J : Fin b ↪o Fin (d+k), (∃ i, d ≤ (J i).val) → f.f b x J = 0 := by
  classical
  let Y := OrderRing.localD F.presentation.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let : Algebra S Y.HLimit := jacksonBase Y.HLimit
  let f : F.L ⟶ F.presentation.K :=
    CochainComplex.ofHom (fun b => ModuleCat.ofHom (compareWedge F b)) fun b => by
      have hL : F.L.d b (b+1) = ModuleCat.ofHom (jacksonDifferential F.partialOp b) :=
        CochainComplex.of_d (fun n => ModuleCat.of S ((Fin n ↪o Fin d) → hat(R)))
          (fun n => ModuleCat.ofHom (jacksonDifferential F.partialOp n)) b
      have hK : F.presentation.K.d b (b+1) =
          ModuleCat.ofHom (jacksonDifferential F.presentation.partialOp b) :=
        CochainComplex.of_d (fun n => ModuleCat.of S ((Fin n ↪o Fin (d+k)) → F.presentation.coeff))
          (fun n => ModuleCat.ofHom (jacksonDifferential F.presentation.partialOp n)) b
      rw [hL, hK]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => (differential_compareWedge F b x).symm)
  refine ⟨f, fun b x => ⟨compareWedge_coord F b x, compareWedge_aux F b x⟩, ?_⟩
  intro g hg
  apply HomologicalComplex.hom_ext
  intro b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext J
  by_cases hJ : ∀ i, (J i).val < d
  · rw [← restrictWedge_trans J hJ]
    exact ((hg b x).1 _).trans (compareWedge_coord F b x _).symm
  · have hJ' : ∃ i, d ≤ (J i).val := by simpa only [not_forall, Nat.not_lt] using hJ
    exact ((hg b x).2 _ hJ').trans (compareWedge_aux F b x _ hJ').symm

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The comparison cochain map in the chosen coordinates. -/
def comparison : F.L ⟶ F.presentation.K := F.exists_comparison.exists.choose

/-- Paper: Complete Equation (I.3.2.3.2), p. 86. The coefficient of the pure T-wedge in
the actual comparison is s_q applied to the corresponding source coefficient. -/
theorem comparison_coord (b : ℕ) (x : F.L.X b) (I : Fin b ↪o Fin d) :
    F.comparison.f b x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) =
      F.sectionQ (x I) :=
  (F.exists_comparison.exists.choose_spec b x).1 I

/-- Paper: Complete Equation (I.3.2.3.2), p. 86. Every wedge involving an auxiliary Y
has zero coefficient in the image of the comparison. -/
theorem comparison_aux (b : ℕ) (x : F.L.X b) (J : Fin b ↪o Fin (d+k))
    (aux : ∃ i, d ≤ (J i).val) : F.comparison.f b x J = 0 :=
  (F.exists_comparison.exists.choose_spec b x).2 J aux

section ClassicalNormal

open Crystalline
open scoped Pointwise

section FactorialQuotients

/-- The PD operations descend to a positive factorial quotient. Its own filtration
vanishes at the level used to form the quotient. -/
private theorem factorial_quotient_powers (B : DividedPowerRing.{0}) (n : ℕ+) :
    let L := (pdSystem B.dividedPowers).level n
    let q := Ideal.Quotient.mk L
    ∃ ε : DividedPowers (B.ideal.map q), B.dividedPowers.IsDPMorphism ε q ∧
      (pdSystem ε).level n = ⊥ := by
  let m : ℕ+ := ⟨n.val.factorial, Nat.factorial_pos _⟩
  let K := truncationIdeal B m n
  let hK := truncationIdeal_isSubDPIdeal B m n
  have hinf : B.dividedPowers.IsSubDPIdeal (K ⊓ B.ideal) :=
    (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  let ε := DividedPowers.Quotient.dividedPowers B.dividedPowers hinf
  let q := Ideal.Quotient.mk K
  have hq : B.dividedPowers.IsDPMorphism ε q := DividedPowers.Quotient.isDPMorphism _ _
  refine ⟨ε, hq, ?_⟩
  have hz : ((n.val.factorial : B) • B.dividedPowers.pdFiltration n).map q = ⊥ :=
    Ideal.map_quotient_self K
  rw [Ideal.map_pointwise_smul, map_natCast, hq.map_pdFiltration_eq rfl n] at hz
  exact hz

private theorem pd_level_lift {A T : Type} [CommRing A] [CommRing T] {I : Ideal A} {J : Ideal T}
    {γ : DividedPowers I} {δ : DividedPowers J} {f : A →+* T}
    (hf : γ.IsDPMorphism δ f) (n : ℕ) (hn : (pdSystem δ).level n = ⊥) :
    let K := (pdSystem γ).level n
    let q := Ideal.Quotient.mk K
    ∀ (ε : DividedPowers (I.map q)), γ.IsDPMorphism ε q →
      ∃ g : A ⧸ K →+* T, g.comp q = f ∧ ε.IsDPMorphism δ g := by
  intro K q ε hq
  have hk : K ≤ RingHom.ker f := by
    intro x hx
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp (hn ▸ (pd_le hf n hx)))
  let g := Ideal.Quotient.lift K f hk
  refine ⟨g, rfl, DividedPowers.IsDPMorphism.of_comp γ ε δ q g rfl hq ?_⟩
  exact hf

private theorem pd_bot_map {A : Type} [CommRing A] (T : DividedPowerRing.{0})
    (s : A →+* T) : (botDPRing A).dividedPowers.IsDPMorphism T.dividedPowers s := by
  apply DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
  · exact fun x hx => (Set.notMem_empty x hx).elim
  · exact fun x hx => (Set.notMem_empty x hx).elim

private theorem normal_bot_compatible {A : Type} [CommRing A] (T : DividedPowerRing.{0})
    (s : botDPRing A →+* T) : DividedPowerRing.IsCompatible (botDPRing A) T s := by
  have h : T.ideal + (botDPRing A).ideal.map s = T.ideal := by
    change T.ideal + (⊥ : Ideal (botDPRing A)).map s = _
    rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  change ∃ ε : DividedPowers (T.ideal + (botDPRing A).ideal.map s), _
  rw [h]
  exact ⟨T.dividedPowers, pd_bot_map T s, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem pd_poly_maps {A : Type} [CommRing A] (T : DividedPowerRing.{0})
    (s : A →+* T) (v : Fin k → T) (hv : ∀ j, v j ∈ T.ideal) :
    ∃! g : PDPoly A k →+* T, (PDPoly.gamma A k).IsDPMorphism T.dividedPowers g ∧
      (∀ a, g (algebraMap A _ a) = s a) ∧ ∀ j, g (PDPoly.X A k j) = v j := by
  let B := botDPRing A
  let u := MvPolynomial.eval₂Hom s v
  have hu : (Ideal.span (Set.range MvPolynomial.X)).map u ≤ T.ideal := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change u (MvPolynomial.X j) ∈ T.ideal
    simpa only [u, MvPolynomial.eval₂Hom_X'] using hv j
  let V : CompatibleTarget B (MvPolynomial.C : A →+* MvPolynomial (Fin k) A)
      (Ideal.span (Set.range MvPolynomial.X)) :=
    { object := T
      map := u
      carries := hu
      compat := normal_bot_compatible T (u.comp MvPolynomial.C) }
  let ι : MvPolynomial (Fin k) A →+* PDPoly A k := (PDPoly.compatibleTarget k B).map
  have hC (a : A) : ι (MvPolynomial.C a) = algebraMap A (PDPoly A k) a :=
    MvPolynomial.aeval_C (PDPoly.X A k) a
  have hX (j : Fin k) : ι (MvPolynomial.X j) = PDPoly.X A k j := by
    change MvPolynomial.aeval (R := A) (PDPoly.X A k) (MvPolynomial.X j) = _
    exact MvPolynomial.aeval_X ..
  obtain ⟨g, hg, hg'⟩ := PDPoly.isCompatibleEnvelope k B V
  refine ⟨g, ⟨hg.2, fun a => ?_, fun j => ?_⟩, fun l hl => hg' l ⟨?_, hl.1⟩⟩
  · rw [← hC]
    exact (RingHom.congr_fun hg.1 _).trans (MvPolynomial.eval₂Hom_C ..)
  · rw [← hX]
    exact (RingHom.congr_fun hg.1 _).trans (MvPolynomial.eval₂Hom_X' ..)
  · exact MvPolynomial.ringHom_ext
      (fun a => ((congrArg l (hC a)).trans (hl.2.1 a)).trans (MvPolynomial.eval₂Hom_C ..).symm)
      (fun j => ((congrArg l (hX j)).trans (hl.2.2 j)).trans (MvPolynomial.eval₂Hom_X' ..).symm)

end FactorialQuotients

section NormalEnvelope

private theorem specialEnvelope_maps (T : DividedPowerRing.{0}) (f : P[d+k] →+* T)
    (hf : F.presentation.a ≤ T.ideal.comap f) (hh : f (algebraMap S P[d+k] h) = 0) :
    ∃! g : F.presentation.C →+* T,
      F.presentation.specialEnvelope.object.dividedPowers.IsDPMorphism T.dividedPowers g ∧
      g.comp (algebraMap P[d+k] F.presentation.C) = f := by
  let V := F.presentation
  let P₀ := trunc (CommAlgCat.of P[d+k] P[d+k]) 1
  let E := V.specialEnvelope
  have hker : level (parameter (CommAlgCat.of P[d+k] P[d+k])) 1 ≤ RingHom.ker f := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr hh
  let b : P₀ →+* T := Ideal.Quotient.lift _ f hker
  have hb : (V.J.map (algebraMap P[d+k] P₀)).map b ≤ T.ideal := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    exact le_sup_left.trans hf
  let a := DividedPowers.DPMorphism.mk' (pd_bot_map T b)
  have hbot : (botDPRing P₀).ideal.map (RingHom.id P₀) ≤ V.J.map (algebraMap P[d+k] P₀) :=
    (Ideal.map_bot (f := RingHom.id P₀)).le.trans bot_le
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id P₀) hbot) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv T a).symm t
  have hb' : q.val.toRingHom.comp E.algebraMap.toRingHom = b := by
    have eq := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
    rw [E.homEquiv_apply] at eq
    exact congrArg IdealPair.Hom.toRingHom eq
  refine ⟨q.val.toRingHom, ⟨q.val.isDPMorphism, RingHom.ext fun p =>
    RingHom.congr_fun hb' (algebraMap P[d+k] P₀ p)⟩, fun g hg => ?_⟩
  have hbase : g.comp E.algebraMap.toRingHom = q.val.toRingHom.comp E.algebraMap.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ : ∃ p : P[d+k], algebraMap P[d+k] P₀ p = z := Ideal.Quotient.mk_surjective z
    exact (RingHom.congr_fun hg.2 p).trans (RingHom.congr_fun hb' (algebraMap P[d+k] P₀ p)).symm
  refine congrArg DividedPowers.DPMorphism.toRingHom (envelopeHom_ext E T (.mk' hg.1) q.val ?_ hbase)
  apply DividedPowers.DPMorphism.ext
  funext z
  change g (E.structureMap z) = q.val (E.structureMap z)
  rw [show E.structureMap z = E.algebraMap.toRingHom z from (RingHom.congr_fun E.algebraMap_comp z).symm]
  exact RingHom.congr_fun hbase z

local notation "V" => F.presentation
local notation "A" => red(R)
local notation "W" => PDPoly A k
local notation "ρ" => Ideal.Quotient.mk (hIdeal(R))
private def normalSystem : System F.presentation.C :=
  pdSystem (R := F.presentation.C) F.presentation.specialEnvelope.object.dividedPowers

local notation "Csys" => normalSystem F
local notation "Nsys" => pdSystem (PDPoly.gamma A k)
local notation "Yord" => OrderRing.localD F.presentation.toPresentation (Exists.intro (d+k) (Nonempty.intro AlgEquiv.refl))
local notation "inc" => RingHom.comp (System.of Csys) (algebraMap P[d+k] F.presentation.C)

private def normalSubst : P[d+k] →+* W :=
  let c := (algebraMap A W).comp ((ρ).comp (V).ε.toRingHom)
  MvPolynomial.eval₂Hom (c.comp MvPolynomial.C) (fun l =>
    c (MvPolynomial.X l) + Fin.addCases (fun _ : Fin d => 0) (PDPoly.X A k) l)

private theorem normalSubst_t (i : Fin d) :
    normalSubst F (MvPolynomial.X (Fin.castAdd k i)) = algebraMap A W (ρ (F.g (MvPolynomial.X i))) := by
  simp only [normalSubst, MvPolynomial.eval₂Hom_X', Fin.addCases_left, add_zero, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, F.coord]

private theorem normalSubst_y (j : Fin k) :
    normalSubst F (MvPolynomial.X (Fin.natAdd d j)) =
      algebraMap A W (ρ ((V).ε (MvPolynomial.X (Fin.natAdd d j)))) + PDPoly.X A k j := by
  simp only [normalSubst, MvPolynomial.eval₂Hom_X', Fin.addCases_right, RingHom.comp_apply]
  rfl

private theorem normalSubst_parameter : normalSubst F (algebraMap S P[d+k] h) = 0 := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C h) = _
  rw [MvPolynomial.eval₂Hom_C]
  change algebraMap A W (ρ ((V).ε (algebraMap S P[d+k] h))) = 0
  rw [AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

private theorem normalSubst_mod (p : P[d+k]) :
    normalSubst F p - algebraMap A W (ρ ((V).ε p)) ∈ Ideal.span (Set.range (PDPoly.X A k)) := by
  let L := Ideal.span (Set.range (PDPoly.X A k))
  let q := Ideal.Quotient.mk L
  let c := (algebraMap A W).comp ((ρ).comp (V).ε.toRingHom)
  have he : q.comp (normalSubst F) = q.comp c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact congrArg q (MvPolynomial.eval₂Hom_C ..)
    · intro l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · change q (normalSubst F _) = q (c _)
        rw [normalSubst_t, ← F.coord]
        rfl
      · change q (normalSubst F _) = q (c _)
        rw [normalSubst_y, map_add, show q (PDPoly.X A k j) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), add_zero]
        rfl
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun he p)

private theorem normalSubst_ideal :
    (V).a ≤ (Ideal.span (Set.range (PDPoly.X A k))).comap (normalSubst F) := by
  let L := Ideal.span (Set.range (PDPoly.X A k))
  apply sup_le
  · intro p hp
    change normalSubst F p ∈ L
    simpa only [show (V).ε p = 0 from hp, map_zero, sub_zero] using normalSubst_mod F p
  · rw [Ideal.span_singleton_le_iff_mem]
    exact show normalSubst F _ ∈ L from normalSubst_parameter F ▸ L.zero_mem

private def redFrom : H →+* (System.limit (R := F.presentation.C) Csys) :=
  (Yord).specialFiberEquiv.toRingHom.comp ((Ideal.Quotient.mk _).comp F.fromAdic.toRingHom)

private theorem redFrom_poly (p : P[d+k]) : redFrom F (algebraMap P[d+k] H p) = inc p := by
  change (Yord).specialFiberEquiv (Ideal.Quotient.mk _ (F.fromAdic _)) = _
  refine (congrArg (fun z : (V).coeff => (Yord).specialFiberEquiv (Ideal.Quotient.mk _ z))
    (F.exists_fromAdic.exists.choose_spec.1 p)).trans ?_
  exact @AlgEquiv.commutes _ _ _ _ _ _ _ (inc).toAlgebra (Yord).specialFiberEquiv p

private theorem section_congr {T : Type} [CommRing T] (f : H →+* T) (J : Ideal T)
    (hf : (V).a ≤ J.comap (f.comp (algebraMap P[d+k] H))) (p : P[d+k]) :
    f (F.sectionMap ((V).ε p)) - f (algebraMap P[d+k] H p) ∈ J := by
  have hm : F.sectionMap ((V).ε p) - algebraMap P[d+k] H p ∈
      RingHom.ker (AdicCompletion.evalOneₐ (V).a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((F.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map (V).a (V).a.fg_of_isNoetherianRing] at hm
  rw [← map_sub]
  exact (Ideal.map_le_iff_le_comap.mpr hf : (V).a.map (algebraMap P[d+k] H) ≤ J.comap f) hm

private theorem specialEnvelope_parameter :
    algebraMap P[d+k] F.presentation.C (algebraMap S P[d+k] h) = 0 := by
  let P₀ := trunc (CommAlgCat.of P[d+k] P[d+k]) 1
  have hz : algebraMap P[d+k] P₀ (algebraMap S P[d+k] h) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [level, pow_one]
    exact Ideal.mem_span_singleton_self _
  exact (congrArg F.presentation.specialEnvelope.algebraMap.toRingHom hz).trans (map_zero _)

private theorem redFrom_section :
    ∃ s : A →+* (System.limit (R := F.presentation.C) Csys),
      (∀ r : R, s (ρ r) = (Yord).specialFiberEquiv (Ideal.Quotient.mk _
        (F.sectionQ (algebraMap R _ r)))) ∧
      (∀ r : R, s (ρ r) = redFrom F (F.sectionMap r)) ∧
      ∀ i : Fin d, s (ρ (F.g (MvPolynomial.X i))) = inc (MvPolynomial.X (Fin.castAdd k i)) := by
  let g := (redFrom F).comp F.sectionMap.toRingHom
  have hh : g (algebraMap S R h) = 0 := by
    change redFrom F (F.sectionMap (algebraMap S R h)) = 0
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S P[d+k] H, redFrom_poly]
    change (Csys).of (algebraMap P[d+k] (V).C (algebraMap S P[d+k] h)) = 0
    exact (congrArg (Csys).of (specialEnvelope_parameter F)).trans (map_zero _)
  have hker : hIdeal(R) ≤ RingHom.ker g := (Ideal.span_singleton_le_iff_mem _).mpr hh
  let s := Ideal.Quotient.lift (hIdeal(R)) g hker
  refine ⟨s, fun r => ?_, fun _ => rfl, fun i => ?_⟩
  · change _ = (Yord).specialFiberEquiv (Ideal.Quotient.mk _ (F.sectionQ _))
    exact congrArg (fun z : (V).coeff => (Yord).specialFiberEquiv (Ideal.Quotient.mk _ z))
      (F.exists_sectionQ.exists.choose_spec r).symm
  · change redFrom F (F.sectionMap (F.g (MvPolynomial.X i))) = _
    exact (congrArg (redFrom F) (F.exists_section.exists.choose_spec.1 i)).trans (redFrom_poly F _)

private def levelEval {T : Type} [CommRing T] (G : System T) (n : ℕ) :
    G.limit →+* T ⧸ G.level n := (Pi.evalRingHom _ n).comp G.limit.subtype

/-- Paper: Complete Equation (I.3.2.3.3), p. 86. At finite precision the ordinary ideal generated by
the normal variables is nilpotent. Formal unramifiedness then identifies the two sections. -/
private theorem normal_constant_at {T : Type} [CommRing T] (n : ℕ+)
    (gr : MvPolynomial (Fin d) ℤ →+* A) (hgr : gr.Etale)
    (hgrX : ∀ i, gr (MvPolynomial.X i) = ρ (F.g (MvPolynomial.X i)))
    (q : W →+* T) (J : Ideal T) (δ : DividedPowers J) (hz : (pdSystem δ).level n = ⊥)
    (hq : (PDPoly.gamma A k).IsDPMorphism δ q)
    (b : (System.limit (R := F.presentation.C) Csys) →+* T)
    (hb : ∀ p : P[d+k], b (inc p) = q (normalSubst F p))
    (s : A →+* (System.limit (R := F.presentation.C) Csys))
    (hs : ∀ r : R, s (ρ r) = redFrom F (F.sectionMap r))
    (ht : ∀ i : Fin d, s (ρ (F.g (MvPolynomial.X i))) = inc (MvPolynomial.X (Fin.castAdd k i))) :
    ∀ a : A, b (s a) = q (algebraMap A W a) := by
  let L := Ideal.span (Set.range (PDPoly.X A k))
  have hL : L ≤ PDPoly.augIdeal A k :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr (PDPoly.X_mem_augIdeal A k))
  have hn : IsNilpotent (L.map q) := by
    have hfg : L.FG := Submodule.fg_span (Set.finite_range _)
    apply (hfg.map q).isNilpotent_iff_le_nilradical.mpr
    intro x hx
    exact mem_nilradical.mpr ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot δ
      (Nat.factorial_pos n.val) n.pos hz x (hq.ideal_comp (Ideal.map_mono hL hx))⟩
  let f := b.comp s
  let g := q.comp (algebraMap A W)
  have hfg : f.comp gr = g.comp gr := by
    apply MvPolynomial.ringHom_ext
    · exact fun a => RingHom.congr_fun (Subsingleton.elim (f.comp (gr.comp MvPolynomial.C)) (g.comp (gr.comp MvPolynomial.C))) a
    · intro i
      change b (s (gr (MvPolynomial.X i))) = q (algebraMap A W (gr (MvPolynomial.X i)))
      rw [hgrX, ht, hb, normalSubst_t]
  let P := MvPolynomial (Fin d) ℤ
  let : Algebra P A := gr.toAlgebra
  let : Algebra.Etale P A := hgr
  let : Algebra P T := (g.comp gr).toAlgebra
  let f' : A →ₐ[P] T := { f with commutes' := RingHom.congr_fun hfg }
  let g' : A →ₐ[P] T := { g with commutes' := fun _ => rfl }
  suffices h : f' = g' from AlgHom.congr_fun h
  apply Algebra.FormallyUnramified.ext (L.map q) hn
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p, rfl⟩ := (V).onto r
  apply Ideal.Quotient.eq.mpr
  change b (s (ρ ((V).ε p))) - q (algebraMap A W (ρ ((V).ε p))) ∈ L.map q
  rw [hs]
  have hpol (z : P[d+k]) : b (redFrom F (algebraMap P[d+k] H z)) = q (normalSubst F z) :=
    (congrArg b (redFrom_poly F z)).trans (hb z)
  have hc := section_congr F (b.comp (redFrom F)) (L.map q) (fun z hz => by
    change b (redFrom F (algebraMap P[d+k] H z)) ∈ L.map q
    rw [hpol]
    exact Ideal.mem_map_of_mem _ (normalSubst_ideal F hz)) p
  change b (redFrom F _) - b (redFrom F (algebraMap P[d+k] H p)) ∈ L.map q at hc
  rw [hpol] at hc
  have hm := Ideal.mem_map_of_mem q (normalSubst_mod F p)
  rw [map_sub] at hm
  simpa only [sub_add_sub_cancel] using (L.map q).add_mem hc hm

private theorem envelope_carries :
    F.presentation.a ≤ F.presentation.specialEnvelope.object.ideal.comap (algebraMap P[d+k] F.presentation.C) := by
  apply sup_le
  · intro x hx
    exact F.presentation.specialEnvelope.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  · rw [Ideal.span_singleton_le_iff_mem]
    change algebraMap P[d+k] F.presentation.C _ ∈ F.presentation.specialEnvelope.object.ideal
    exact (specialEnvelope_parameter F).symm ▸ F.presentation.specialEnvelope.object.ideal.zero_mem

private theorem normal_ideal_section (n : ℕ) (p : P[d+k])
    (s : A →+* (System.limit (R := F.presentation.C) Csys))
    (hs : ∀ r : R, s (ρ r) = redFrom F (F.sectionMap r)) :
    let q := Ideal.Quotient.mk ((Csys).level n)
    q (algebraMap P[d+k] (V).C p) - (s (ρ ((V).ε p))).val n ∈
      (V).specialEnvelope.object.ideal.map q := by
  intro q
  let I : Ideal (V).C := (V).specialEnvelope.object.ideal
  let ev := levelEval Csys n
  have hpol (z : P[d+k]) : ev (redFrom F (algebraMap P[d+k] H z)) = q (algebraMap _ _ z) :=
    congrArg ev (redFrom_poly F z)
  have hc := section_congr F (ev.comp (redFrom F)) (I.map q) (fun z hz => by
    change ev (redFrom F (algebraMap P[d+k] H z)) ∈ I.map q
    rw [hpol]
    exact Ideal.mem_map_of_mem _ (envelope_carries F hz)) p
  rw [hs]
  change ev (redFrom F _) - ev (redFrom F (algebraMap P[d+k] H p)) ∈ I.map q at hc
  rw [hpol] at hc
  change q _ - ev (redFrom F (F.sectionMap ((V).ε p))) ∈ I.map q
  simpa only [neg_sub] using (I.map q).neg_mem hc

/-- Paper: Complete Equation (I.3.2.3.3), p. 86. Construct the inverse at each positive level by
sending each PD variable to the difference between the polynomial lift and the section. -/
private theorem normal_level_bijective (n : ℕ+)
    (gr : MvPolynomial (Fin d) ℤ →+* A) (hgr : gr.Etale)
    (hgrX : ∀ i, gr (MvPolynomial.X i) = ρ (F.g (MvPolynomial.X i)))
    (s : A →+* (System.limit (R := F.presentation.C) Csys))
    (hs : ∀ r : R, s (ρ r) = redFrom F (F.sectionMap r))
    (ht : ∀ i : Fin d, s (ρ (F.g (MvPolynomial.X i))) = inc (MvPolynomial.X (Fin.castAdd k i)))
    (f : (V).C →+* W)
    (hf : (V).specialEnvelope.object.dividedPowers.IsDPMorphism (PDPoly.gamma A k) f)
    (hfp : f.comp (algebraMap P[d+k] (V).C) = normalSubst F) :
    Function.Bijective (Ideal.quotientMap (I := (Csys).level n) ((Nsys).level n) f (pd_le hf n)) := by
  let qC := Ideal.Quotient.mk ((Csys).level n)
  let qN := Ideal.Quotient.mk ((Nsys).level n)
  let γ := (V).specialEnvelope.object.dividedPowers
  let δ := PDPoly.gamma A k
  let θ := Ideal.quotientMap (I := (Csys).level n) ((Nsys).level n) f (pd_le hf n)
  obtain ⟨δC, hqC, hzC⟩ := factorial_quotient_powers (V).specialEnvelope.object n
  obtain ⟨δN, hqN, hzN⟩ := factorial_quotient_powers
    (DividedPowerRing.of W (PDPoly.augIdeal A k) δ) n
  let T := DividedPowerRing.of _ _ δC
  let U := DividedPowerRing.of _ _ δN
  have hθq : θ.comp qC = qN.comp f := RingHom.ext fun _ => rfl
  have hθ : δC.IsDPMorphism δN θ := by
    apply DividedPowers.IsDPMorphism.of_comp γ δC δN qC θ rfl hqC
    exact hθq.symm ▸ hqN.comp δN hf
  let e := levelEval Csys n
  let sn := e.comp s
  let c := qC.comp (algebraMap P[d+k] (V).C)
  let y (j : Fin k) := MvPolynomial.X (R := S) (Fin.natAdd d j)
  let v (j : Fin k) := c (y j) - sn (ρ ((V).ε (y j)))
  obtain ⟨u, ⟨hu, huA, huv⟩, _⟩ := pd_poly_maps T sn v (fun j => normal_ideal_section F n _ s hs)
  obtain ⟨ψ, hψ, hψdp⟩ := pd_level_lift hu n hzC δN hqN
  have hθc (p : P[d+k]) : θ (c p) = qN (normalSubst F p) :=
    (RingHom.congr_fun hθq _).trans (congrArg qN (RingHom.congr_fun hfp p))
  have hconst (a : A) : θ (sn a) = qN (algebraMap A W a) :=
    normal_constant_at F n gr hgr hgrX qN _ δN hzN hqN (θ.comp e) hθc s hs ht a
  have hψA (a : A) : ψ (qN (algebraMap A W a)) = sn a :=
    (RingHom.congr_fun hψ _).trans (huA a)
  have hψX (j : Fin k) : ψ (qN (PDPoly.X A k j)) = v j :=
    (RingHom.congr_fun hψ _).trans (huv j)
  have hbase : (ψ.comp θ).comp c = c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ψ (θ (c (MvPolynomial.C a))) = _
      rw [hθc]
      change ψ (qN (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C a))) = _
      rw [MvPolynomial.eval₂Hom_C]
      change ψ (qN (algebraMap A W (ρ ((V).ε (MvPolynomial.C a))))) = _
      rw [hψA]
      change e (s (ρ ((V).ε (algebraMap S P[d+k] a)))) = _
      rw [AlgHom.commutes, hs, AlgHom.commutes, IsScalarTower.algebraMap_apply S P[d+k] H,
        redFrom_poly]
      rfl
    · intro l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · change ψ (θ (c _)) = _
        rw [hθc, normalSubst_t, hψA]
        exact congrArg e (ht i)
      · change ψ (θ (c _)) = _
        rw [hθc, normalSubst_y, map_add, map_add, hψA, hψX]
        exact add_sub_cancel _ _
  have hc : (V).a ≤ T.ideal.comap c := fun z hz => Ideal.mem_map_of_mem qC (envelope_carries F hz)
  have hch : c (algebraMap S P[d+k] h) = 0 :=
    (congrArg qC (specialEnvelope_parameter F)).trans (map_zero _)
  have hl := (specialEnvelope_maps F T c hc hch).unique
    (y₁ := (ψ.comp θ).comp qC) ⟨(hψdp.comp δC hθ).comp δC hqC, hbase⟩
    (y₂ := qC) ⟨hqC, rfl⟩
  have hr := (pd_poly_maps U (qN.comp (algebraMap A W)) (fun j => qN (PDPoly.X A k j))
    (fun j => Ideal.mem_map_of_mem qN (PDPoly.X_mem_augIdeal A k j))).unique
    (y₁ := (θ.comp ψ).comp qN) (y₂ := qN)
  have hr' : (θ.comp ψ).comp qN = qN := by
    apply hr _ ⟨hqN, fun _ => rfl, fun _ => rfl⟩
    refine ⟨(hθ.comp δN hψdp).comp δN hqN, fun a => (congrArg θ (hψA a)).trans (hconst a), ?_⟩
    intro j
    change θ (ψ (qN (PDPoly.X A k j))) = _
    rw [hψX]
    change θ (c (y j) - sn (ρ ((V).ε (y j)))) = _
    rw [map_sub, hθc, hconst, normalSubst_y, map_add, add_sub_cancel_left]
  exact ⟨Function.LeftInverse.injective (f := θ) (g := ψ) (fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hl x),
    Function.RightInverse.surjective (f := θ) (g := ψ) (fun z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact RingHom.congr_fun hr' x)⟩

private theorem system_equiv_of_quotients {B T : Type} [CommRing B] [CommRing T]
    (G : System B) (N : System T) (f : B →+* T)
    (hf : ∀ n, G.level n ≤ (N.level n).comap f)
    (hb : ∀ n, Function.Bijective (Ideal.quotientMap _ f (hf n))) :
    ∃ e : G.limit ≃+* N.limit, ∀ (x : G.limit) n,
      (e x).val n = Ideal.quotientMap _ f (hf n) (x.val n) := by
  let g := G.map N f id monotone_id hf
  have hs : Function.Surjective g := by
    intro z
    choose x hx using fun n => (hb n).surjective (z.val n)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    apply (TauCeti.mem_ringTowerLimit ..).mpr
    intro n
    apply (hb n).injective
    rw [hx, ← N.compat z (Nat.le_succ n), ← hx]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n+1))
    rw [← ha]
    rfl
  have hi : Function.Injective g := fun x y eq =>
    Subtype.ext (funext fun n => (hb n).injective (congrArg (fun w : N.limit => w.val n) eq))
  exact ⟨RingEquiv.ofBijective g ⟨hi, hs⟩, fun _ _ => rfl⟩

private theorem normal_level_zero {B : Type} [CommRing B] {I : Ideal B} (δ : DividedPowers I) :
          (pdSystem δ).level 0 = ⊤ := by
  change ((Nat.factorial 0 : ℕ) : B) • δ.pdFiltration 0 = ⊤
  rw [Nat.factorial_zero, Nat.cast_one, one_smul, δ.pdFiltration_zero]

private theorem normal_form_of_chart
    (gr : MvPolynomial (Fin d) ℤ →+* A) (hgr : gr.Etale)
    (hgrX : ∀ i, gr (MvPolynomial.X i) = ρ (F.g (MvPolynomial.X i))) :
    ∃ φ : (System.limit (R := F.presentation.C) Csys) ≃+* (Nsys).limit,
      (∀ r : R, φ ((Yord).specialFiberEquiv (Ideal.Quotient.mk _ (F.sectionQ (algebraMap R _ r)))) =
        (Nsys).of (algebraMap A _ (ρ r))) ∧
      (∀ n, ∃ m, ∀ z : (Csys).limit, z.val m = 0 → (φ z).val n = 0) ∧
      (∀ n, ∃ m, ∀ z : (Nsys).limit, z.val m = 0 → (φ.symm z).val n = 0) ∧
      (∀ i : Fin d, φ (inc (MvPolynomial.X (Fin.castAdd k i))) =
        (Nsys).of (algebraMap A _ (ρ (F.g (MvPolynomial.X i))))) ∧
      ∀ j : Fin k, φ (inc (MvPolynomial.X (Fin.natAdd d j))) =
        (Nsys).of (algebraMap A _ (ρ ((V).ε (MvPolynomial.X (Fin.natAdd d j)))) + PDPoly.X A k j) := by
  let U := DividedPowerRing.of W (PDPoly.augIdeal A k) (PDPoly.gamma A k)
  have hi : (V).a ≤ U.ideal.comap (normalSubst F) :=
    (normalSubst_ideal F).trans (Ideal.comap_mono (Ideal.span_le.mpr
      (Set.range_subset_iff.mpr (PDPoly.X_mem_augIdeal A k))))
  obtain ⟨f, ⟨hf, hfp⟩, _⟩ := specialEnvelope_maps F U (normalSubst F) hi (normalSubst_parameter F)
  obtain ⟨s, hsq, hs, ht⟩ := redFrom_section F
  let u (n : ℕ) := Ideal.quotientMap (I := (Csys).level n) ((Nsys).level n) f (pd_le hf n)
  have hb (n : ℕ) : Function.Bijective (u n) := by
    cases n with
    | zero =>
      have : Subsingleton ((V).C ⧸ (Csys).level 0) := Ideal.Quotient.subsingleton_iff.mpr
        (normal_level_zero (V).specialEnvelope.object.dividedPowers)
      have : Subsingleton (W ⧸ (Nsys).level 0) := Ideal.Quotient.subsingleton_iff.mpr (normal_level_zero (PDPoly.gamma A k))
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
    | succ n => exact normal_level_bijective F ⟨_, Nat.succ_pos n⟩ gr hgr hgrX s hs ht f hf hfp
  obtain ⟨φ, hφ⟩ := system_equiv_of_quotients Csys Nsys f (fun n => pd_le hf n) hb
  have hpoly (p : P[d+k]) : φ (inc p) = (Nsys).of (normalSubst F p) := by
    apply Subtype.ext
    funext n
    exact (hφ _ _).trans (congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hfp p))
  refine ⟨φ, fun r => ?_, fun n => ⟨n, fun z hz => ?_⟩, fun n => ⟨n, fun z hz => ?_⟩,
    fun i => (hpoly _).trans (congrArg (Nsys).of (normalSubst_t F i)),
    fun j => (hpoly _).trans (congrArg (Nsys).of (normalSubst_y F j))⟩
  · rw [← hsq]
    apply Subtype.ext
    funext n
    cases n with
    | zero =>
      have : Subsingleton (W ⧸ (Nsys).level 0) := Ideal.Quotient.subsingleton_iff.mpr
        (normal_level_zero (PDPoly.gamma A k))
      exact Subsingleton.elim ..
    | succ n =>
      let m : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
      let q := Ideal.Quotient.mk ((Nsys).level m)
      obtain ⟨δ, hq, hz⟩ := factorial_quotient_powers U m
      let b := (levelEval Nsys m).comp φ.toRingHom
      exact normal_constant_at F m gr hgr hgrX q _ δ hz hq b
        (fun p => congrArg (levelEval Nsys m) (hpoly p)) s hs ht (ρ r)
  · exact (hφ z n).trans ((congrArg (u n) hz).trans (map_zero (u n)))
  · apply (hb n).injective
    rw [← hφ, RingEquiv.apply_symm_apply, hz, map_zero]

end NormalEnvelope

end ClassicalNormal

/-- Paper: Complete Equation (I.3.2.3.3), p. 86. The factorial completion of the classical
envelope identifies with that of the PD polynomial algebra on the auxiliary
normal directions, continuously in both directions. The reduced section becomes the constant section. Tᵢ goes to the reduced coordinate and Yⱼ to ȳⱼ+vⱼ. -/
theorem classical_normal :
    let V := F.presentation
    let A := red(R)
    let ρ := Ideal.Quotient.mk (hIdeal(R))
    let C := pdSystem (R := V.C) V.specialEnvelope.object.dividedPowers
    let N := pdSystem (PDPoly.gamma A k)
    let inc := C.of.comp (algebraMap P[d+k] V.C)
    let Y := OrderRing.localD V.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
    let redC := fun x : V.coeff => Y.specialFiberEquiv (Ideal.Quotient.mk _ x)
    ∃ φ : C.limit ≃+* N.limit,
      (∀ r : R, φ (redC (F.sectionQ (algebraMap R _ r))) = N.of (algebraMap A _ (ρ r))) ∧
      (∀ n, ∃ m, ∀ z : C.limit, z.val m = 0 → (φ z).val n = 0) ∧
      (∀ n, ∃ m, ∀ z : N.limit, z.val m = 0 → (φ.symm z).val n = 0) ∧
      (∀ i : Fin d, φ (inc (MvPolynomial.X (Fin.castAdd k i))) =
        N.of (algebraMap A _ (ρ (F.g (MvPolynomial.X i))))) ∧
      ∀ j : Fin k, φ (inc (MvPolynomial.X (Fin.natAdd d j))) =
        N.of (algebraMap A _ (ρ (V.ε (MvPolynomial.X (Fin.natAdd d j)))) + PDPoly.X A k j) := by
  obtain ⟨gr, hgr, hX⟩ := EtaleFrame.reduced_chart F.toEtaleFrame
  apply normal_form_of_chart F gr hgr
  intro i
  exact (hX i).trans (AdicCompletion.evalOneₐ_of _ _)

section FiniteProductCompletion

private theorem of_bijective_finite_product {A M E : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] [Finite E] (I : Ideal A)
    (hc : IsAdicComplete I M) : Function.Bijective (AdicCompletion.of I (E → M)) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let e := AdicCompletion.piEquivOfFintype I (fun _ : E => M)
  have hbc := AdicCompletion.of_bijective_iff.mpr hc
  have he (x : E → M) (j : E) :
      e (AdicCompletion.of I _ x) j = AdicCompletion.of I M (x j) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    simp only [AdicCompletion.pi, LinearMap.pi_apply, AdicCompletion.map_of, LinearMap.proj_apply]
  refine ⟨fun x y hxy => funext fun j => hbc.injective ?_, fun z => ?_⟩
  · rw [← he, ← he, hxy]
  · choose x hx using fun j : E => hbc.surjective (e z j)
    exact ⟨x, e.injective (funext fun j => (he x j).trans (hx j))⟩

end FiniteProductCompletion

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. Each term of the étale coordinate
complex is already h-adically complete. -/
theorem etale_terms_complete (b : ℕ) :
    Function.Bijective (AdicCompletion.of (Ideal.span {h}) (F.L.X b)) := by
  classical
  let I : Ideal S := Ideal.span {h}
  have hI : I.map (algebraMap S R) = hIdeal(R) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hc : IsAdicComplete I (hat(R)) := by
    have hR : IsAdicComplete (I.map (algebraMap S R)) (hat(R)) := by
      rw [hI]
      exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
    exact (IsAdicComplete.map_algebraMap_iff (I := I) (M := hat(R))).mp hR
  exact of_bijective_finite_product (E := Fin b ↪o Fin d) I hc

section ReductionComparison

open HomologicalComplex Limits
open scoped TensorProduct Pointwise
local notation "Ih" => Ideal.span (singleton h : Set S)
local notation "qev" => Polynomial.evalRingHom (1 : ℤ)
local notation "specialize" => ModuleCat.extendScalars qev

private theorem specialization_surjective_and_kernel (M : ModuleCat.{0} S) :
    let q := (ModuleCat.extendRestrictScalarsAdj qev).unit.app M
    Function.Surjective q ∧ ∀ x, q x = 0 → ∃ y : M, h • y = x := by
  let := (qev).toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S ℤ)
    (show Function.Surjective qev from fun n => ⟨Polynomial.C n, Polynomial.eval_C⟩)
  let e' := e.symm.toLinearEquiv.rTensor M ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul M _
  have he (x : M) : e' (1 ⊗ₜ[S] x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul M _ (e.symm.toLinearEquiv.rTensor M (1 ⊗ₜ[S] x)) = _
    rw [LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e' z)
    exact ⟨x, e'.injective ((he x).trans hx)⟩
  · intro x hx
    change (1 : ℤ) ⊗ₜ[S] x = 0 at hx
    have hm := Submodule.Quotient.mk_eq_zero _ |>.mp ((he x).symm.trans ((congrArg e' hx).trans e'.map_zero))
    change x ∈ (RingHom.ker qev) • (⊤ : Submodule S M) at hm
    rw [show RingHom.ker qev = Ih by simpa only [h, map_one] using Polynomial.ker_evalRingHom (1 : ℤ),
      Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨y, _, eq⟩ := hm
    exact ⟨y, eq⟩

/-- Lift a boundary modulo the parameter and divide its error by the parameter.
Regularity makes the new error a cycle, so successive approximation gives an exact boundary. -/
private theorem exact_of_reduced (T : ShortComplex (ModuleCat.{0} S))
    (hX : TauCeti.IsDerivedComplete Ih T.X₁) (hY : TauCeti.IsDerivedComplete Ih T.X₂)
    (hreg : IsSMulRegular T.X₃ h) (hmod : (T.map specialize).Exact) : T.Exact := by
  let q := (ModuleCat.extendRestrictScalarsAdj qev).unit
  have hn {M N : ModuleCat.{0} S} (f : M ⟶ N) (x : M) :
      (specialize).map f (q.app M x) = q.app N (f x) :=
    (ConcreteCategory.congr_hom (q.naturality f) x).symm
  apply (ShortComplex.moduleCat_exact_iff T).mpr
  intro x hx
  apply hX.subset_range_of_subset_range_add_smul hY (Ideal.mem_span_singleton_self h)
    T.f.hom («S» := (LinearMap.ker T.g.hom : Set T.X₂)) _ hx
  intro y hy
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hmod (q.app _ y)
    (show (specialize).map T.g (q.app _ y) = 0 from (hn _ _).trans ((congrArg (q.app _) hy).trans (map_zero _)))
  obtain ⟨a, rfl⟩ := (specialization_surjective_and_kernel T.X₁).1 z
  have hz' : q.app _ (y - T.f a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (hz.symm.trans (hn T.f a))
  obtain ⟨b, hb⟩ := (specialization_surjective_and_kernel T.X₂).2 _ hz'
  have hgb : T.g b = 0 := hreg (by
    change h • T.g b = h • (0 : T.X₃)
    rw [smul_zero, ← map_smul, hb, map_sub, show T.g y = 0 from hy,
      show T.g (T.f a) = 0 from ConcreteCategory.congr_hom T.zero a, sub_self])
  exact ⟨T.f a, ⟨a, rfl⟩, h • b, ⟨b, hgb, rfl⟩, by rw [hb]; exact add_sub_cancel _ _⟩

private def completeRegularTerm (M : ModuleCat.{0} S) : Prop :=
  TauCeti.IsDerivedComplete Ih M ∧ IsSMulRegular M h

private theorem completeRegularTerm_iso {M N : ModuleCat.{0} S} (e : M ≅ N) (hN : completeRegularTerm N) :
    completeRegularTerm M := by
  refine ⟨hN.1.of_linearEquiv e.symm.toLinearEquiv, fun x y eq => e.toLinearEquiv.injective (hN.2 ?_)⟩
  exact (map_smul e.toLinearEquiv h x).symm.trans ((congrArg e.toLinearEquiv eq).trans (map_smul e.toLinearEquiv h y))

private theorem completeRegularTerm_prod {M N : ModuleCat.{0} S} (hm : completeRegularTerm M) (hn : completeRegularTerm N) :
    completeRegularTerm (ModuleCat.of S (M × N)) := by
  have hdc : TauCeti.IsDerivedComplete Ih (M × N) :=
    TauCeti.IsDerivedComplete.of_exact (g := LinearMap.inl S M N) (g' := LinearMap.snd S M N)
      LinearMap.inl_injective (fun z => ⟨fun h => ⟨z.1, Prod.ext rfl h.symm⟩,
      fun ⟨x, hx⟩ => hx ▸ (rfl : (LinearMap.inl S M N x).2 = 0)⟩) (fun n => ⟨(0,n), rfl⟩) hm.1 hn.1
  exact ⟨hdc, fun x y eq => Prod.ext (hm.2 (congrArg Prod.fst eq)) (hn.2 (congrArg Prod.snd eq))⟩

private theorem completeRegularTerm_extend (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (hC : ∀ n, completeRegularTerm (C.X n)) (j : ℤ) : completeRegularTerm ((C.extend ComplexShape.embeddingUpNat).X j) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact completeRegularTerm_iso (C.extendXIso e hn) (hC n)
  · have : Subsingleton ((C.extend e).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X e j (fun n eq => hj ⟨n, eq⟩))
    exact ⟨TauCeti.isDerivedComplete_iff.mpr (fun _ _ => ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩),
      fun _ _ _ => Subsingleton.elim ..⟩

/-- Apply the lifting criterion to the mapping cone, extending by zero to include
the kernel on degree-zero cohomology. -/
private theorem quasiIso_of_specialization {C D : CochainComplex (ModuleCat.{0} S) ℕ} (f : C ⟶ D)
    (hC : ∀ n, completeRegularTerm (C.X n)) (hD : ∀ n, completeRegularTerm (D.X n))
    (hred : QuasiIso (((specialize).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso f := by
  have : Limits.PreservesBinaryBiproducts (specialize) :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (specialize).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let g := extendMap f ComplexShape.embeddingUpNat
  let K := CochainComplex.mappingCone g
  have hK (n : ℤ) : completeRegularTerm (K.X n) := completeRegularTerm_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod g n (n+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (completeRegularTerm_prod (completeRegularTerm_extend C hC _) (completeRegularTerm_extend D hD _))
  apply (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mp
  apply (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone g).mpr
  have hz : QuasiIso (((specialize).mapHomologicalComplex (.up ℤ)).map g) := by
    apply (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (mapHomologicalComplexExtendIso specialize C ComplexShape.embeddingUpNat).symm
        (mapHomologicalComplexExtendIso specialize D ComplexShape.embeddingUpNat).symm
        (mapHomologicalComplexExtendIso_inv_naturality specialize C f ComplexShape.embeddingUpNat).symm)).2
    exact (quasiIso_extendMap_iff _ _).2 hred
  have ha := (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mp hz
  intro n
  apply exact_of_reduced (K.sc n) (hK _).1 (hK n).1 (hK _).2
  exact (ha n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso g specialize).symm

private theorem of_bijective_of_level_one {A : Type} [CommRing A] (N : System A)
    (hN : N.level 1 = ⊥) : Function.Bijective N.of := by
  have hi : Function.Injective (Ideal.Quotient.mk (N.level 1)) := by
    rw [hN]
    exact (RingEquiv.quotientBot A).symm.injective
  refine ⟨fun _ _ eq => hi (congrArg (fun z : N.limit => z.val 1) eq), fun z => ?_⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val 1)
  refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (n+1))
  have h (i : ℕ) (hle : i ≤ n+1) : Ideal.Quotient.mk (N.level i) a = z.val i :=
    (congrArg (Ideal.Quotient.factor (N.anti hle)) ha).trans (N.compat z hle)
  exact (congrArg (Ideal.Quotient.mk (N.level n)) (hi (hx.trans (h 1 (by omega)).symm))).trans
    (h n (Nat.le_succ _))

private theorem zero_variable_constants (A : Type) [CommRing A] :
    let N := pdSystem (PDPoly.gamma A 0)
    Function.Bijective (N.of.comp (algebraMap A (PDPoly A 0))) := by
  intro N
  have hi : Function.Injective (algebraMap A (PDPoly A 0)) := by
    let ε : PDPoly A 0 →ₐ[A] A := DividedPowerAlgebra.augmentation A (Fin 0 →₀ A)
    exact Function.LeftInverse.injective (g := ε) (fun a => ε.commutes a)
  have hs : Function.Surjective (algebraMap A (PDPoly A 0)) := by
    intro p
    let b := PDPoly.basis A 0
    have hb (a : Fin 0 →₀ ℕ) : b a = 1 := (PDPoly.basis_apply A 0 a).trans (Fin.prod_univ_zero _)
    refine ⟨b.repr p default, ?_⟩
    have he := b.sum_repr p
    classical
    simpa only [Fintype.sum_unique, hb, Algebra.smul_def, mul_one] using he
  have hI : PDPoly.augIdeal A 0 = ⊥ := by
    rw [PDPoly.augIdeal_eq_span, Ideal.span_eq_bot]
    rintro x ⟨i, _⟩
    exact i.elim0
  have hh : N.level 1 = ⊥ := by
    change ((Nat.factorial 1 : ℕ) : PDPoly A 0) • (PDPoly.gamma A 0).pdFiltration 1 = ⊥
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one, hI]
  exact (of_bijective_of_level_one N hh).comp ⟨hi, hs⟩

/-- Equation (6.2.2) identifies the specialization of the section on every completed
coefficient with the constant in the normal variables. -/
private theorem normal_section_reduction (F : FramedPresentation d k R) :
    let N := pdSystem (PDPoly.gamma (red(R)) k)
    ∃ b : red(F.presentation.coeff) ≃+* N.limit, ∀ x : hat(R),
      b (Ideal.Quotient.mk _ (F.sectionQ x)) = N.of (algebraMap (red(R)) _
        (AdicCompletion.evalOneₐ (hIdeal(R)) x)) := by
  intro N
  let Y := OrderRing.localD F.presentation.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨φ, hφ, _⟩ := F.classical_normal
  let C := pdSystem F.presentation.specialEnvelope.object.dividedPowers
  let P := MvPolynomial (Fin (d+k)) S
  let : Algebra P C.limit := (C.of.comp (algebraMap P F.presentation.C)).toAlgebra
  let b : (Y.HLimit ⧸ Ideal.span {parameter Y.HLimit}) ≃+* C.limit :=
    @AlgEquiv.toRingEquiv _ _ _ _ _ _ _ _ _ Y.specialFiberEquiv
  refine ⟨b.trans φ, fun x => ?_⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (hIdeal(R)) x)
  have hr' : AdicCompletion.evalOneₐ (hIdeal(R)) (algebraMap R _ r) = AdicCompletion.evalOneₐ _ x :=
    (AdicCompletion.evalOneₐ_of _ _).trans hr
  have hk := EtaleFrame.hCompletion_ker_evalOne (A := R)
  have hd : algebraMap R _ r - x ∈ hIdeal(hat(R)) := by
    rw [← hk]
    exact RingHom.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr hr'))
  have hs : Ideal.Quotient.mk (hIdeal(F.presentation.coeff)) (F.sectionQ (algebraMap R _ r)) =
      Ideal.Quotient.mk _ (F.sectionQ x) := by
    apply Ideal.Quotient.eq.mpr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hd
    rw [← map_sub, hb, map_mul, AlgHom.commutes]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  rw [← hr, ← hs]
  exact hφ r

private theorem constants_injective (A : Type) [CommRing A] (k : ℕ) :
    let N := pdSystem (PDPoly.gamma A k)
    Function.Injective (N.of.comp (algebraMap A (PDPoly A k))) := by
  intro N
  have hN : N.level 1 = PDPoly.augIdeal A k := by
    change ((Nat.factorial 1 : ℕ) : PDPoly A k) • (PDPoly.gamma A k).pdFiltration 1 = _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
  intro a b eq
  have hd := Ideal.Quotient.eq.mp (congrArg (fun z : N.limit => z.val 1) eq)
  rw [hN] at hd
  have h₀ : PDPoly.basis A k 0 = 1 := by
    rw [PDPoly.basis_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply,
      (PDPoly.gamma A k).dpow_zero (PDPoly.X_mem_augIdeal A k _), Finset.prod_const_one]
  have hc (z : A) : (PDPoly.basis A k).repr (algebraMap A _ z) 0 = z := by
    rw [Algebra.algebraMap_eq_smul_one, ← h₀, map_smul, Module.Basis.repr_self]
    simp
  have hz := (PDPoly.mem_augIdeal_iff A k _).mp hd
  rwa [map_sub, Finsupp.sub_apply, hc, hc, sub_eq_zero] at hz

local notation "qmod(" M ")" => NatTrans.app (Adjunction.unit (ModuleCat.extendRestrictScalarsAdj qev)) M

private theorem unit_h (M : ModuleCat.{0} S) (x : M) : qmod(M) (h • x) = 0 := by
  let := (qev).toAlgebra
  change (1 : ℤ) ⊗ₜ[S] (h • x) = 0
  rw [TensorProduct.tmul_smul]
  change (Polynomial.eval 1 h * (1 : ℤ)) ⊗ₜ[S] x = 0
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul,
    TensorProduct.zero_tmul]

private theorem reduced_comparison_injective (F : FramedPresentation d k R) (n : ℕ) :
    Function.Injective ((specialize).map (F.comparison.f n)) := by
  let N := pdSystem (PDPoly.gamma (red(R)) k)
  let g := N.of.comp (algebraMap (red(R)) (PDPoly (red(R)) k))
  obtain ⟨e, he⟩ := normal_section_reduction F
  have hk := EtaleFrame.hCompletion_ker_evalOne (A := R)
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x, rfl⟩ := (specialization_surjective_and_kernel (F.L.X n)).1 a
  obtain ⟨z, hz⟩ := (specialization_surjective_and_kernel (F.presentation.K.X n)).2 _ ha
  have hm (J : Fin n ↪o Fin d) : x J ∈ hIdeal(hat(R)) := by
    rw [← hk]
    apply RingHom.mem_ker.mpr
    apply constants_injective (red(R)) k
    let J' := J.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))
    have hq : Ideal.Quotient.mk (hIdeal(F.presentation.coeff)) (F.sectionQ (x J)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ⟨z J', ((congrFun hz J').trans (F.comparison_coord n x J)).symm⟩)
    exact (he (x J)).symm.trans ((congrArg e hq).trans (e.map_zero.trans g.map_zero.symm))
  choose y hy using fun J => Ideal.mem_span_singleton.mp (hm J)
  have hxy : h • (y : F.L.X n) = x :=
    funext fun J => (Algebra.smul_def h (y J)).trans (hy J).symm
  exact (congrArg (qmod(F.L.X n)) hxy.symm).trans (unit_h (F.L.X n) y)

private theorem quasiIso_of_acyclic_cokernel {C D : CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : C ⟶ D) [Mono f] (ha : (cokernel f).Acyclic) : QuasiIso f := by
  let T := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have ht : T.ShortExact := { exact := ShortComplex.exact_cokernel f }
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (homologyMap f n) := (ht.homology_exact₂ n).epi_f ((ha n).isZero_homology.eq_of_tgt _ _)
  have : Mono (homologyMap f n) := by
    cases n with
    | zero =>
      exact mono_homologyMap_of_mono_of_not_rel f 0 (fun i eq => Nat.succ_ne_zero i eq)
    | succ n => exact (ht.homology_exact₁ n (n+1) rfl).mono_g ((ha n).isZero_homology.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private theorem specialized_surjective {M N : ModuleCat.{0} S} (f : M ⟶ N)
    (hs : ∀ z : N, ∃ (x : M) (t : N), z - f x = h • t) :
    Function.Surjective ((specialize).map f) := by
  intro a
  obtain ⟨z, rfl⟩ := (specialization_surjective_and_kernel N).1 a
  obtain ⟨x,t,ht⟩ := hs z
  refine ⟨qmod(M) x, (sub_eq_zero.mp ?_).symm⟩
  exact (map_sub (qmod(N)).hom z (f x)).symm.trans ((congrArg (qmod(N)) ht).trans (unit_h N t))

private theorem reduced_comparison_no_aux (F : FramedPresentation d 0 R) :
    IsIso (((specialize).mapHomologicalComplex (.up ℕ)).map F.comparison) := by
  obtain ⟨b, hb⟩ := normal_section_reduction F
  let N := pdSystem (PDPoly.gamma (red(R)) 0)
  let c := RingEquiv.ofBijective (N.of.comp (algebraMap (red(R)) (PDPoly (red(R)) 0)))
    (zero_variable_constants _)
  let e := c.trans b.symm
  have he (x : hat(R)) : e (AdicCompletion.evalOneₐ _ x) = Ideal.Quotient.mk _ (F.sectionQ x) :=
    b.symm_apply_eq.mpr (hb x).symm
  have hf (n : ℕ) (x : F.L.X n) (J : Fin n ↪o Fin d) :
      F.comparison.f n x J = F.sectionQ (x J) := F.comparison_coord n x J
  let f := ((specialize).mapHomologicalComplex (.up ℕ)).map F.comparison
  suffices ∀ n, IsIso (f.f n) by exact HomologicalComplex.Hom.isIso_of_components f
  intro n
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨reduced_comparison_injective F n, specialized_surjective (F.comparison.f n) ?_⟩
  · intro z
    choose x hx using fun J : Fin n ↪o Fin d => AdicCompletion.evalOneₐ_surjective
      (hIdeal(R)) (e.symm (Ideal.Quotient.mk (hIdeal(F.presentation.coeff)) (z J)))
    have hm (J : Fin n ↪o Fin d) : z J - F.comparison.f n x J ∈ hIdeal(F.presentation.coeff) := by
      apply (Ideal.Quotient.eq (R := (F.presentation.coeff : Type)) (I := hIdeal(F.presentation.coeff))).mp
      exact ((e.apply_symm_apply _).symm.trans (congrArg e (hx J).symm)).trans
        ((he _).trans (congrArg (Ideal.Quotient.mk _) (hf n x J).symm))
    choose a ha using fun J => Ideal.mem_span_singleton.mp (hm J)
    exact ⟨x, a, funext ha⟩

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. With a positive number of auxiliary variables,
the quotient of the special-fibre complex by the image of the base forms is acyclic. -/
private theorem reduced_normal_quotient_acyclic (F : FramedPresentation d (k+1) R) :
    (cokernel (((specialize).mapHomologicalComplex (.up ℕ)).map F.comparison)).Acyclic := by
  have : IsAddTorsionFree (red(R)) := by
    obtain ⟨g, hg, _⟩ := EtaleFrame.reduced_chart F.toEtaleFrame
    let B := MvPolynomial (Fin d) ℤ
    let : Algebra B (red(R)) := g.toAlgebra
    let : Algebra.Etale B (red(R)) := hg
    have : Module.Flat ℤ (red(R)) := Module.Flat.trans ℤ B _
    have : HasUniqueDiv (red(R)) := HasUniqueDiv.of_isTorsionFree ℤ _
    infer_instance
  obtain ⟨φ, hφ, hf, hg, _, hy⟩ := F.classical_normal
  refine NormalComparison.acyclic F.presentation F.comparison (red(R))
    specialization_surjective_and_kernel unit_h F.comparison_aux φ hf hg ?_ ?_ ?_
  · intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨F.sectionQ (algebraMap R _ a), hφ a, fun j => F.aux_partial_sectionQ j _⟩
  · intro j
    exact ⟨_, hy j⟩
  · intro n r
    choose a ha using fun I => Ideal.Quotient.mk_surjective (r I)
    let x : F.L.X n := fun I => algebraMap R _ (a I)
    refine ⟨x, fun I => ?_⟩
    rw [F.comparison_coord, ← ha]
    exact hφ (a I)

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The cochain map induced by s_q is a quasi-isomorphism. -/
theorem quasiIso_comparison : QuasiIso F.comparison := by
  let A := AdicCompletion (Ideal.span {algebraMap S R h}) R
  let : Algebra.Smooth S R := F.presentation.smooth
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing S R
  let : Module.Flat S A := Module.Flat.trans S R A
  have hh : h ≠ 0 := by simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hrA : IsSMulRegular A h := Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hh)
  let O := OrderRing.localD F.presentation.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  have hrB : IsSMulRegular F.presentation.coeff h := O.H_limit_regular
  apply quasiIso_of_specialization F.comparison _ _ ?_
  · intro n
    have : IsAdicComplete Ih (F.L.X n) := AdicCompletion.of_bijective_iff.mp (F.etale_terms_complete n)
    exact ⟨TauCeti.IsDerivedComplete.of_isAdicComplete, fun x y eq =>
      funext fun j => hrA (congrFun eq j)⟩
  · intro n
    have : IsAdicComplete Ih (F.presentation.K.X n) := AdicCompletion.of_bijective_iff.mp
      (F.presentation.termwise_h_complete _ (Or.inr (Or.inr rfl)) n)
    exact ⟨TauCeti.IsDerivedComplete.of_isAdicComplete, fun x y eq =>
      funext fun j => hrB (congrFun eq j)⟩
  · cases k with
    | zero =>
      have := reduced_comparison_no_aux F
      infer_instance
    | succ k =>
      let f := ((specialize).mapHomologicalComplex (.up ℕ)).map F.comparison
      have : Mono f := HomologicalComplex.mono_of_mono_f f fun n =>
        (ModuleCat.mono_iff_injective _).mpr (reduced_comparison_injective F n)
      exact quasiIso_of_acyclic_cokernel f (reduced_normal_quotient_acyclic F)

end ReductionComparison

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. The same cochain map with its canonical
completed-base scalar action is a quasi-isomorphism. -/
theorem quasiIso_comparison_completedBase :
    QuasiIso ((ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).map F.comparison) := by
  let I : Ideal S := Ideal.span {h}
  let G := (ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ))
  let Q := ModuleCat.restrictScalars (algebraMap S (AdicCompletion I S))
  let U := Q.mapHomologicalComplex (.up ℕ)
  let f := F.comparison
  let ι (M : ModuleCat.{0} S) : M ⟶ Q.obj (ToricPresentation.hCompletion.obj M) :=
    ConcreteCategory.ofHom (C := ModuleCat S)
      { toFun := AdicCompletion.of I M
        map_add' := (AdicCompletion.of I M).map_add
        map_smul' := fun r x => by
          change AdicCompletion.of I M (r • x) =
            algebraMap S (AdicCompletion I S) r • AdicCompletion.of I M x
          rw [IsScalarTower.algebraMap_smul]
          exact (AdicCompletion.of I M).map_smul r x }
  let unit (C : CochainComplex (ModuleCat.{0} S) ℕ) : C ⟶ U.obj (G.obj C) :=
    { f := fun b => ι (C.X b)
      comm' := fun a b _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
        AdicCompletion.map_of I (C.d a b).hom x) }
  have unitIso (C : CochainComplex (ModuleCat.{0} S) ℕ)
      (hC : ∀ b, Function.Bijective (AdicCompletion.of I (C.X b))) : IsIso (unit C) := by
    let : ∀ b, IsIso ((unit C).f b) := fun b =>
      (ConcreteCategory.isIso_iff_bijective _).mpr (hC b)
    exact HomologicalComplex.Hom.isIso_of_components _
  let : IsIso (unit F.L) := unitIso F.L (F.etale_terms_complete)
  let : IsIso (unit F.presentation.K) := unitIso _ (fun b =>
    F.presentation.termwise_h_complete F.presentation.K (Or.inr (Or.inr rfl)) b)
  let : QuasiIso f := F.quasiIso_comparison
  have hn : unit F.L ≫ U.map (G.map f) =
      f ≫ unit F.presentation.K := by
    apply HomologicalComplex.hom_ext
    intro b
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact AdicCompletion.map_of I (f.f b).hom x
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ Q).mp
  change QuasiIso (U.map (G.map f))
  apply (quasiIso_iff_comp_left (unit F.L) (U.map (G.map f))).mp
  rw [hn]
  infer_instance

end FramedPresentation
end Masullo.ADII
