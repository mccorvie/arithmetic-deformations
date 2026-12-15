module

public import Masullo.PartI.Chapter1.HFactorialFiltration
public import Masullo.Foundations.Completion.Colon
import Masullo.PartI.Chapter1.Completion.FactorialCompletion_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §4.1. The ordinary completion comparisons and their finite projections. -/

public section
noncomputable section
namespace Masullo.ADII

local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]
variable {U : Presentation P R} {A : CommAlgCat.{u} P}

/-- Paper: Complete Lemma I.1.4.1.1, p. 38. The image of the base parameter in a coefficient algebra. -/
@[expose] def parameter (A : CommAlgCat.{u} P) : A := algebraMap P A (algebraMap S P h)

section BasicHelpers

open scoped TensorProduct Pointwise

private theorem order_embedding (X : OrderRing U A) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∃ e : U.C →+* ℚ ⊗[ℤ] P₀, Function.Injective e ∧
      e.comp (algebraMap P U.C) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) := by
  cases X with
  | onD V | onB V => exact integral_fiber_embedding V
  | localD V poly | localB V poly => exact local_integral_fiber_embedding U poly

private theorem C_natCast_mul_injective (X : OrderRing U A) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective ((n : U.C) * ·) := by
  obtain ⟨e, he, _⟩ := order_embedding X
  intro x y hxy
  apply he
  let Q := ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1
  have hq : (n : Q) * e x = (n : Q) * e y := by
    have := congrArg e hxy
    simpa only [map_mul, map_natCast] using this
  have hu : IsUnit (n : Q) := by
    simpa only [map_natCast] using
      (Ne.isUnit (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ Q)
  exact hu.mul_left_cancel hq

private theorem parameter_regular (X : OrderRing U A) :
    Function.Injective (parameter A * ·) := by
  cases X with
  | onD V => exact h_regular_D V
  | onB V => exact h_regular_B V
  | localD _ poly => exact local_h_regular_D U poly
  | localB _ poly => exact local_h_regular_B U poly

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

private theorem rho_ker_of_factors (V : Presentation P R) (T : CommAlgCat.{u} P)
    (ρ : T →+* V.C) (e : trunc T 1 ≃ₐ[P] V.C)
    (he : ρ = e.toRingHom.comp (reduction T 1)) :
    RingHom.ker ρ = Ideal.span {parameter T} := by
  ext x
  rw [RingHom.mem_ker, he, RingHom.comp_apply, map_eq_zero_iff e.toRingHom e.injective]
  change Ideal.Quotient.mk (level (parameter T) 1) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]

private theorem rho_ker_of_comp (V : Presentation P R) (T : CommAlgCat.{u} P)
    (ρ : completed T →+* V.C) (hker : RingHom.ker ρ = Ideal.span {parameter (completed T)})
    (hinj : Function.Injective (truncMap (toCompletion T) 1)) :
    RingHom.ker (ρ.comp (toCompletion T).toRingHom) = Ideal.span {parameter T} := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hker,
    ← pow_one (Ideal.span {parameter (completed T)}), ← level,
    ← Ideal.Quotient.eq_zero_iff_mem]
  change truncMap (toCompletion T) 1 (reduction T 1 x) = 0 ↔ _
  rw [map_eq_zero_iff _ hinj]
  change Ideal.Quotient.mk (level (parameter T) 1) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]

private theorem rho_ker (X : OrderRing U A) :
    RingHom.ker X.rho = Ideal.span {parameter A} := by
  cases X with
  | onD V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact rho_ker_of_factors V.toPresentation V.D V.rho e he
  | onB V =>
      obtain ⟨e, he⟩ := V.rho_factors
      exact rho_ker_of_comp V.toPresentation V.B V.rho
        (rho_ker_of_factors V.toPresentation V.D V.rho e he) (completion_trunc V 0).injective
  | localD V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact rho_ker_of_factors U _ _ e he
  | localB V poly =>
      obtain ⟨e, he⟩ := U.localRho_factors poly
      exact rho_ker_of_comp U _ _
        (rho_ker_of_factors U _ _ e he) (local_completion_trunc U poly 0).injective

private theorem rho_parameter (X : OrderRing U A) : X.rho (parameter A) = 0 := by
  rw [← RingHom.mem_ker, rho_ker X]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem special_h_zero (V : Presentation P R) :
    algebraMap P V.C (algebraMap S P h) = 0 := by
  have h1 : algebraMap P (trunc (CommAlgCat.of P P) 1) (algebraMap S P h) = 0 := by
    change Ideal.Quotient.mk (level (algebraMap S P h) 1) (algebraMap S P h) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (congrArg V.specialEnvelope.algebraMap.toRingHom h1).trans (map_zero _)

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

private theorem rho_d (X : OrderRing U A) (n : ℕ) :
    X.rho (algebraMap P A (algebraMap S P (d n))) = (n.factorial : U.C) :=
  (rho_coeff X _).trans (special_d_eval U n)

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

private theorem G_pos (X : OrderRing U A) {n : ℕ} (hn : 0 < n) :
    X.G n = algebraMap P A (algebraMap S P (d n)) • X.F n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => rfl

private theorem G_colon_one (X : OrderRing U A) (r : ℕ+) :
    (X.G (r.val + 1)).colon {parameter A} ≤ X.G r := by
  intro a ha
  have hmem : a * parameter A ∈ X.G (r.val + 1) := by
    simpa only [smul_eq_mul] using Submodule.mem_colon_singleton.mp ha
  rw [OrderRing.G] at hmem
  obtain ⟨b, hb, hba⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  rw [smul_eq_mul] at hba
  have hrhob : X.rho b = 0 := by
    apply C_natCast_mul_injective X (Nat.factorial_ne_zero (r.val + 1))
    dsimp only
    rw [mul_zero, ← rho_d X (r.val + 1), ← map_mul, hba, map_mul, rho_parameter X, mul_zero]
  have hbker : b ∈ Ideal.span {parameter A} := by
    rw [← rho_ker X, RingHom.mem_ker]
    exact hrhob
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hbker
  have hb'F : b' ∈ X.F r.val := by
    rw [← X.F_colon_h r.val, Submodule.mem_colon_singleton]
    have : b' • algebraMap P A (algebraMap S P h) = b := by
      rw [smul_eq_mul, hb', parameter, mul_comm]
    rwa [this]
  have haeq : a = algebraMap P A (algebraMap S P (d (r.val + 1))) * b' := by
    apply parameter_regular X
    dsimp only
    rw [mul_comm (parameter A) a, ← hba, hb']
    ring
  have hdvd : d r.val ∣ d (r.val + 1) := by
    rw [d_eq_prod, d_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun k => qInt (k + 1))
      (Finset.range_mono (Nat.le_succ _))
  obtain ⟨c, hc⟩ := map_dvd ((algebraMap P A).comp (algebraMap S P)) hdvd
  rw [G_pos X r.pos]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨c * b', (X.F r.val).mul_mem_left c hb'F, ?_⟩
  rw [smul_eq_mul, haeq, ← mul_assoc]
  exact congrArg (· * b') hc.symm

private theorem G_colon_pow_nat (X : OrderRing U A) (r : ℕ+) :
    ∀ m : ℕ, (X.G (r.val + m)).colon {parameter A ^ m} ≤ X.G r
  | 0 => by
      intro a ha
      rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_zero, mul_one, Nat.add_zero] at ha
      exact ha
  | m + 1 => by
      intro a ha
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at ha
      have h1 : a * parameter A ∈ X.G (r.val + 1) := by
        let r' : ℕ+ := ⟨r.val + 1, Nat.succ_pos _⟩
        have hstep := G_colon_pow_nat X r' m
        apply hstep
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        have heq : a * parameter A * parameter A ^ m = a * parameter A ^ (m + 1) := by
          rw [pow_succ', mul_assoc]
        have hidx : r'.val + m = r.val + (m + 1) := by
          change (r.val + 1) + m = r.val + (m + 1)
          omega
        rw [heq, hidx]
        exact ha
      exact G_colon_one X r (Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul] using h1))

end BasicHelpers

/-- Paper: Complete Lemma I.1.4.1.1, p. 38. Division by hᵐ brings level r+m into level r. -/
theorem OrderRing.G_colon_pow (X : OrderRing U A) (r m : ℕ+) :
    (X.G (r.val + m.val)).colon {parameter A ^ m.val} ≤ X.G r :=
  G_colon_pow_nat X r m.val

/-- Paper: Complete Lemma I.1.4.1.1, p. 38. The shift by m supplies the colon condition for G. -/
theorem OrderRing.G_colonShrinks (X : OrderRing U A) (m : ℕ+) :
    X.GSystem.ColonShrinks (parameter A ^ m.val) := by
  intro r
  cases r with
  | zero => exact ⟨0, le_rfl, fun _ _ => trivial⟩
  | succ k =>
      refine ⟨(k + 1) + m.val, Nat.le_add_right _ _, fun x hx => ?_⟩
      exact X.G_colon_pow ⟨k + 1, Nat.succ_pos k⟩ m
        (Submodule.mem_colon_singleton.mpr (by
          rw [smul_eq_mul, mul_comm]
          exact hx))

/-- Paper: Complete Lemma I.1.4.1.1, p. 38. The canonical map reducing each G-coordinate
modulo hᵐ identifies the quotient of the limit with the limit of the quotients. -/
@[expose] def OrderRing.G_quotientEquiv (X : OrderRing U A) (m : ℕ+) :=
  X.GSystem.quotientAddIdealEquiv (parameter A ^ m.val) (X.G_colonShrinks m)

/-- Paper: Complete Lemma I.1.4.1.1, p. 38. Multiplication by h on the G-completion is injective. -/
theorem OrderRing.G_limit_regular (X : OrderRing U A) :
    Function.Injective (X.GSystem.of (parameter A) * ·) := by
  have hc : X.GSystem.ColonShrinks (parameter A) := by
    simpa only [PNat.val_ofNat, pow_one] using X.G_colonShrinks 1
  exact X.GSystem.regular_of_colonShrinks (parameter A) hc

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Reindexing H by 3r puts it inside Gᵣ. -/
theorem OrderRing.H_three_le_G (X : OrderRing U A) (r : ℕ) : X.H (3*r) ≤ X.G r := by
  have hceil : (3 * r) ⌈/⌉ 3 = r := by
    have h1 : (3 * r) ⌈/⌉ 3 ≤ r :=
      (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mpr (by omega)
    have h2 : 3 * r ≤ 3 * ((3 * r) ⌈/⌉ 3) := by
      have := (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mp (le_refl ((3 * r) ⌈/⌉ 3))
      omega
    omega
  simpa only [hceil] using X.H_le_G (3 * r)

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The two decreasing systems compute the same
completion by the identity refinement in one direction and r ↦ 3r in the other. -/
@[expose] def OrderRing.GHEquiv (X : OrderRing U A) : X.GSystem.limit ≃+* X.HSystem.limit :=
  X.GSystem.cofinal X.HSystem id (fun r => 3*r) monotone_id (fun _ _ hle => Nat.mul_le_mul_left 3 hle)
    X.G_le_H X.H_three_le_G (fun _ => le_rfl) (fun r => by omega)

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The H-limit is a P-algebra by the diagonal coefficient map. -/
@[expose] def OrderRing.HLimit (X : OrderRing U A) : CommAlgCat.{u} P :=
  letI := (X.HSystem.of.comp (algebraMap P A)).toAlgebra
  CommAlgCat.of P X.HSystem.limit

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The q-PD adic completion of D for a presentation by a list. -/
@[expose] def Setup.ccD (V : Setup P R) : CommAlgCat.{u} P := (OrderRing.onD V).HLimit

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The q-PD adic completion for a locally regular
finite polynomial presentation uses the completed fractional tensor product. -/
@[expose] def Presentation.localCcD (V : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) : CommAlgCat.{u} P :=
  (OrderRing.localD V poly).HLimit

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The two order rings are the uncompleted and
completed algebras belonging to the same construction of §2. -/
inductive CompletionPair : {V : Presentation P R} → {B : CommAlgCat.{u} P} →
    OrderRing V B → OrderRing V (completed B) → Prop
  | regular (V : Setup P R) : CompletionPair (OrderRing.onB V) (OrderRing.onD V)
  | localPolynomial (V : Presentation P R) (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
      CompletionPair (OrderRing.localB V poly) (OrderRing.localD V poly)

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The two coordinates are h-adic precision m
and factorial filtration level r, in that order. -/
@[expose] def OrderRing.mixedIdeal (X : OrderRing U A) (i : ℕ × ℕ) : Ideal A :=
  level (parameter A) i.1 ⊔ X.H i.2

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. Increasing either precision decreases the ideal. -/
theorem OrderRing.mixedIdeal_antitone (X : OrderRing U A) : Antitone X.mixedIdeal := by
  intro i j hij
  exact sup_le_sup (Ideal.pow_le_pow_right hij.1) (X.H_antitone hij.2)

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. Compatible residues at every pair of indices,
with the quotient transition maps for the product order. -/
@[expose] def OrderRing.mixedLimit (X : OrderRing U A) :
    Subalgebra P (∀ i : ℕ × ℕ, A ⧸ X.mixedIdeal i) where
  carrier := {z | ∀ i j (hij : i ≤ j), Ideal.Quotient.factorₐ P (X.mixedIdeal_antitone hij) (z j) = z i}
  mul_mem' hx hy i j hij := (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx i j hij) (hy i j hij))
  add_mem' hx hy i j hij := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx i j hij) (hy i j hij))
  algebraMap_mem' a _ _ hij := (Ideal.Quotient.factorₐ P (X.mixedIdeal_antitone hij)).commutes a

variable {X : OrderRing U A} {Y : OrderRing U (completed A)}

section MixedEquivHelpers

open scoped Pointwise

private theorem completion_eval_ker (T : CommAlgCat.{u} P) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ (Ideal.span {parameter T}) n).toRingHom =
      level (parameter (completed T)) n := by
  let t : T := parameter T
  let I : Ideal T := Ideal.span {t}
  have hI : I.FG := Submodule.fg_span_singleton t
  have hpow : (I ^ n • ⊤ : Ideal T) = I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  have hker : RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I ^ n).map (algebraMap T (AdicCompletion I T)) := by
    ext x
    rw [← Submodule.restrictScalars_mem T ((I ^ n).map _) x, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval hI]
    simp only [RingHom.mem_ker, LinearMap.mem_ker]
    change AdicCompletion.evalₐ I n x = 0 ↔ _
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x hpow.le]
    change Ideal.quotientEquivAlgOfEq T hpow (AdicCompletion.eval I T n x) = 0 ↔ _
    exact map_eq_zero_iff _ (AlgEquiv.injective _)
  rw [hker, Ideal.map_pow, Ideal.map_span, Set.image_singleton, level,
    AdicCompletion.algebraMap_apply]
  rfl

private theorem completion_trunc_bijective (T : CommAlgCat.{u} P) (n : ℕ) :
    Function.Bijective (truncMap (toCompletion T) n) := by
  let I : Ideal T := Ideal.span {parameter T}
  let π : completed T →+* trunc T n := (AdicCompletion.evalₐ I n).toRingHom
  have hker : RingHom.ker π = level (parameter (completed T)) n := completion_eval_ker T n
  let e := RingHom.quotientKerEquivOfSurjective (f := π) (AdicCompletion.surjective_evalₐ I n)
  let e' : trunc (completed T) n ≃+* trunc T n :=
    (Ideal.quotientEquivAlgOfEq (completed T) hker.symm).toRingEquiv.trans e
  have he (x : T) : e' (truncMap (toCompletion T) n (reduction T n x)) = reduction T n x := by
    change π (toCompletion T x) = reduction T n x
    exact AdicCompletion.evalₐ_of I n x
  have hinv : Function.LeftInverse e' (truncMap (toCompletion T) n) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact he a
  exact ⟨hinv.injective, fun x => ⟨e' x, e'.injective (hinv (e' x))⟩⟩

private theorem eval_eq_zero_iff (T : CommAlgCat.{u} P) (n : ℕ) (x : completed T) :
    AdicCompletion.evalₐ (Ideal.span {parameter T}) n x = 0 ↔
      x ∈ level (parameter (completed T)) n := by
  rw [← completion_eval_ker T n]
  exact Iff.rfl

private theorem completion_separated (T : CommAlgCat.{u} P) {x : completed T}
    (hx : ∀ m : ℕ, x ∈ level (parameter (completed T)) m) : x = 0 := by
  let x' : AdicCompletion (Ideal.span {parameter T}) T := x
  change x' = 0
  apply AdicCompletion.ext_evalₐ
  intro m
  rw [map_zero]
  exact (eval_eq_zero_iff T m x).mpr (hx m)

private theorem completion_complete (T : CommAlgCat.{u} P) (y : ℕ → completed T)
    (hy : ∀ m : ℕ, y (m + 1) - y m ∈ level (parameter (completed T)) m) :
    ∃ a : completed T, ∀ m : ℕ, a - y m ∈ level (parameter (completed T)) m := by
  let I : Ideal T := Ideal.span {parameter T}
  let y' : ℕ → AdicCompletion I T := y
  have hdiff : ∀ {m n : ℕ}, m ≤ n → y n - y m ∈ level (parameter (completed T)) m := by
    intro m n hmn
    induction hmn with
    | refl =>
        rw [sub_self]
        exact (level _ m).zero_mem
    | @step k hmk ih =>
        have hsum : y (k + 1) - y m = (y (k + 1) - y k) + (y k - y m) := by ring
        rw [hsum]
        exact (level _ m).add_mem (Ideal.pow_le_pow_right hmk (hy k)) ih
  have hex (m : ℕ) : ∃ x : T, Ideal.Quotient.mk (I ^ m) x = AdicCompletion.evalₐ I m (y' m) :=
    Ideal.Quotient.mk_surjective _
  choose x hx using hex
  have hcauchy : AdicCompletion.IsAdicCauchy I T x := by
    intro m n hmn
    change x m ≡ x n [SMOD (I ^ m • (⊤ : Submodule T T))]
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    have hynm : AdicCompletion.evalₐ I m (y' n) = AdicCompletion.evalₐ I m (y' m) := by
      have h0 : AdicCompletion.evalₐ I m (y' n - y' m) = 0 :=
        (eval_eq_zero_iff T m (y n - y m)).mpr (hdiff hmn)
      rwa [map_sub, sub_eq_zero] at h0
    have hfac : Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n (y' n)) =
        AdicCompletion.evalₐ I m (y' n) := by
      induction y' n using AdicCompletion.induction_on with
      | _ c =>
        rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
        have hpow : (I ^ m • ⊤ : Ideal T) ≤ I ^ m := by rw [smul_eq_mul, Ideal.mul_top]
        exact congrArg (Ideal.Quotient.factor hpow) (c.mk_eq_mk hmn)
    rw [hx m, ← hynm, ← hfac, ← hx n]
    rfl
  let c : AdicCompletion.AdicCauchySequence I T := ⟨x, hcauchy⟩
  let a' : AdicCompletion I T := AdicCompletion.mk I T c
  refine ⟨a', fun m => ?_⟩
  refine (eval_eq_zero_iff T m (a' - y' m)).mp ?_
  change AdicCompletion.evalₐ I m (a' - y' m) = 0
  rw [map_sub]
  dsimp only [a']
  rw [AdicCompletion.evalₐ_mk I m c, hx m, sub_self]

private theorem level_le_F (X : OrderRing U A) (r : ℕ) : level (parameter A) r ≤ X.F r := by
  cases r with
  | zero => exact le_top
  | succ k =>
      rw [level, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
      let r' : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      change X.tau r' (parameter A ^ (k + 1)) = 0
      have hp : parameter A ^ (k + 1) = algebraMap P A (algebraMap S P h ^ (k + 1)) := by
        rw [map_pow, parameter]
      rw [hp, X.tau_coeff r']
      have hmem : algebraMap S P h ^ (k + 1) ∈ U.a ^ (k + 1) :=
        Ideal.pow_mem_pow (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))) (k + 1)
      have hq : Ideal.Quotient.mk (U.a ^ (k + 1)) (algebraMap S P h ^ (k + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      change (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
        (Ideal.Quotient.mk (U.a ^ (k + 1)) (algebraMap S P h ^ (k + 1))) = 0
      rw [hq, map_zero]

private theorem d_regular_mod_pow (X : OrderRing U A) (s : ℕ) :
    ∀ (m : ℕ) (x : A),
      algebraMap P A (algebraMap S P (d s)) * x ∈ level (parameter A) m →
      x ∈ level (parameter A) m
  | 0, _, _ => by
      rw [level, pow_zero, Ideal.one_eq_top]
      trivial
  | m + 1, x, hx => by
      have hx1 : algebraMap P A (algebraMap S P (d s)) * x ∈ RingHom.ker X.rho := by
        rw [rho_ker X, ← pow_one (Ideal.span {parameter A}), ← level]
        exact Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le m)) hx
      have hrhox : X.rho x = 0 := by
        apply C_natCast_mul_injective X (Nat.factorial_ne_zero s)
        dsimp only
        rw [mul_zero, ← rho_d X s, ← map_mul]
        exact RingHom.mem_ker.mp hx1
      have hxk : x ∈ Ideal.span {parameter A} := by
        rw [← rho_ker X, RingHom.mem_ker]
        exact hrhox
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hxk
      rw [level, Ideal.span_singleton_pow] at hx
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
      have hdy : algebraMap P A (algebraMap S P (d s)) * y ∈ level (parameter A) m := by
        rw [level, Ideal.span_singleton_pow]
        refine Ideal.mem_span_singleton.mpr ⟨z, ?_⟩
        apply parameter_regular X
        dsimp only
        have h1 : parameter A * (algebraMap P A (algebraMap S P (d s)) * y) =
            algebraMap P A (algebraMap S P (d s)) * x := by
          rw [hy]; ring
        rw [h1, hz, pow_succ', mul_assoc]
      have hym : y ∈ level (parameter A) m := d_regular_mod_pow X s m y hdy
      rw [level, Ideal.span_singleton_pow] at hym ⊢
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hym
      exact Ideal.mem_span_singleton.mpr ⟨w, by rw [hy, hw, pow_succ', mul_assoc]⟩

private theorem D_div_d_separated (Y : OrderRing U (completed A)) (s : ℕ) {x : completed A}
    (hx : ∀ m : ℕ, x ∈ Ideal.span {algebraMap P (completed A) (algebraMap S P (d s))} ⊔
      level (parameter (completed A)) m) :
    x ∈ Ideal.span {algebraMap P (completed A) (algebraMap S P (d s))} := by
  let ds : completed A := algebraMap P (completed A) (algebraMap S P (d s))
  have hex (m : ℕ) : ∃ a : completed A, x - ds * a ∈ level (parameter (completed A)) m := by
    obtain ⟨v, hv, u, hu, hvu⟩ := Submodule.mem_sup.mp (hx m)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hv
    refine ⟨a, ?_⟩
    have hsub : x - ds * a = u := by rw [← hvu, ha]; ring
    rwa [hsub]
  choose a ha using hex
  have hstep (m : ℕ) : a (m + 1) - a m ∈ level (parameter (completed A)) m := by
    apply d_regular_mod_pow Y s m
    have hmul : ds * (a (m + 1) - a m) = (x - ds * a m) - (x - ds * a (m + 1)) := by ring
    change ds * (a (m + 1) - a m) ∈ level (parameter (completed A)) m
    rw [hmul]
    exact (level _ m).sub_mem (ha m) (Ideal.pow_le_pow_right (Nat.le_succ m) (ha (m + 1)))
  obtain ⟨b, hb⟩ := completion_complete A a hstep
  have hzero : x - ds * b = 0 := by
    apply completion_separated A
    intro m
    have hsub : x - ds * b = (x - ds * a m) - ds * (b - a m) := by ring
    rw [hsub]
    exact (level _ m).sub_mem (ha m) ((level _ m).mul_mem_left ds (hb m))
  exact Ideal.mem_span_singleton.mpr ⟨b, sub_eq_zero.mp hzero⟩

private theorem D_div_G_separated (Y : OrderRing U (completed A)) (s : ℕ) {x : completed A}
    (hx : ∀ m : ℕ, x ∈ Y.G s ⊔ level (parameter (completed A)) m) : x ∈ Y.G s := by
  cases s with
  | zero => exact trivial
  | succ k =>
      let ds : completed A := algebraMap P (completed A) (algebraMap S P (d (k + 1)))
      have hle : Y.G (k + 1) ≤ Ideal.span {ds} := by
        intro z hz
        obtain ⟨f, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
        exact Ideal.mem_span_singleton.mpr ⟨f, rfl⟩
      have hxd : x ∈ Ideal.span {ds} :=
        D_div_d_separated Y (k + 1) (fun m => sup_le_sup_right hle _ (hx m))
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hxd
      obtain ⟨g, hg, v, hv, hgv⟩ := Submodule.mem_sup.mp (hx (k + 1))
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hg
      have hdiff : ds * (a - f) ∈ level (parameter (completed A)) (k + 1) := by
        have heq : ds * (a - f) = v := by
          rw [mul_sub, ← ha, ← hgv, smul_eq_mul]
          ring
        rwa [heq]
      have haf : a - f ∈ level (parameter (completed A)) (k + 1) :=
        d_regular_mod_pow Y (k + 1) (k + 1) (a - f) hdiff
      have haF : a ∈ Y.F (k + 1) := by
        have hsum : a = f + (a - f) := by ring
        rw [hsum]
        exact (Y.F (k + 1)).add_mem hf (level_le_F Y (k + 1) haf)
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨a, haF, ha.symm⟩

private theorem D_div_H_separated (Y : OrderRing U (completed A)) (r : ℕ) {x : completed A}
    (hx : ∀ m : ℕ, x ∈ Y.H r ⊔ level (parameter (completed A)) m) : x ∈ Y.H r := by
  cases r with
  | zero => exact trivial
  | succ k =>
      refine ⟨?_, ?_⟩
      · exact D_div_G_separated Y ((k + 1) ⌈/⌉ 3) (fun m =>
          (sup_le_sup_right (show Y.H (k + 1) ≤ Y.G ((k + 1) ⌈/⌉ 3) from inf_le_left)
            (level (parameter (completed A)) m)) (hx m))
      · obtain ⟨y, hy, u, hu, hyu⟩ := Submodule.mem_sup.mp (hx 1)
        have hu0 : Y.rho u = 0 := by
          rw [← RingHom.mem_ker, rho_ker Y]
          rwa [level, pow_one] at hu
        change Y.rho x ∈ (pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (k + 1)
        rw [← hyu, map_add, hu0, add_zero]
        exact hy.2

private theorem D_div_ideal_complete (T : CommAlgCat.{u} P) (K : Ideal (completed T))
    (x : ℕ → completed T)
    (hx : ∀ m : ℕ, x (m + 1) - x m ∈ K ⊔ level (parameter (completed T)) m) :
    ∃ y : completed T, ∀ m : ℕ, y - x m ∈ K ⊔ level (parameter (completed T)) m := by
  have hnext (m : ℕ) (z : completed T) (hz : z - x m ∈ K) :
      ∃ z' : completed T, z' - x (m + 1) ∈ K ∧ z' - z ∈ level (parameter (completed T)) m := by
    have hmem : x (m + 1) - z ∈ K ⊔ level (parameter (completed T)) m := by
      have heq : x (m + 1) - z = (x (m + 1) - x m) - (z - x m) := by ring
      rw [heq]
      exact (K ⊔ level _ m).sub_mem (hx m) (Submodule.mem_sup_left hz)
    obtain ⟨km, hkm, wm, hwm, hsum⟩ := Submodule.mem_sup.mp hmem
    refine ⟨z + wm, ?_, by rwa [add_sub_cancel_left]⟩
    have heq : z + wm - x (m + 1) = -km := by
      calc z + wm - x (m + 1) = -(km + wm - wm) := by rw [hsum]; ring
        _ = -km := by ring
    rw [heq]
    exact K.neg_mem hkm
  let build : ∀ m : ℕ, { z : completed T // z - x m ∈ K } :=
    Nat.rec ⟨x 0, by rw [sub_self]; exact K.zero_mem⟩
      (fun m prev => ⟨(hnext m prev.val prev.property).choose,
        (hnext m prev.val prev.property).choose_spec.1⟩)
  have hstep (m : ℕ) : (build (m + 1)).val - (build m).val ∈ level (parameter (completed T)) m :=
    (hnext m (build m).val (build m).property).choose_spec.2
  obtain ⟨y, hy⟩ := completion_complete T (fun m => (build m).val) hstep
  refine ⟨y, fun m => ?_⟩
  have heq : y - x m = ((build m).val - x m) + (y - (build m).val) := by ring
  rw [heq]
  exact Submodule.add_mem_sup (build m).property (hy m)

private def HLimitToMixed (Y : OrderRing U (completed A)) :
    Y.HLimit →ₐ[P] Y.mixedLimit where
  toFun z := ⟨fun i => Ideal.Quotient.factor (show Y.H i.2 ≤ Y.mixedIdeal i from le_sup_right) (z.val i.2), by
    intro i j hij
    dsimp only
    rw [← Y.HSystem.compat z hij.2]
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (z.val j.2)
    rw [← hd]
    rfl⟩
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' _ := Subtype.ext (funext fun _ => rfl)

private theorem HLimitToMixed_bijective (Y : OrderRing U (completed A)) :
    Function.Bijective (HLimitToMixed Y) := by
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ hz
    apply Subtype.ext
    funext r
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (z₁.val r)
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (z₂.val r)
    rw [← ha₁, ← ha₂, Ideal.Quotient.eq]
    apply D_div_H_separated Y r
    intro m
    have hmr := congrArg (fun t : Y.mixedLimit => t.val (m, r)) hz
    change Ideal.Quotient.factor (show Y.H r ≤ Y.mixedIdeal (m, r) from le_sup_right) (z₁.val r) =
      Ideal.Quotient.factor (show Y.H r ≤ Y.mixedIdeal (m, r) from le_sup_right) (z₂.val r) at hmr
    rw [← ha₁, ← ha₂] at hmr
    have hmem : a₁ - a₂ ∈ Y.mixedIdeal (m, r) := Ideal.Quotient.eq.mp hmr
    rwa [OrderRing.mixedIdeal, sup_comm] at hmem
  · intro w
    have hex (r m : ℕ) : ∃ d : completed A,
        Ideal.Quotient.mk (Y.mixedIdeal (m, r)) d = w.val (m, r) :=
      Ideal.Quotient.mk_surjective _
    choose x hx using hex
    have hstep (r m : ℕ) : x r (m + 1) - x r m ∈ Y.H r ⊔ level (parameter (completed A)) m := by
      rw [sup_comm]
      change x r (m + 1) - x r m ∈ Y.mixedIdeal (m, r)
      rw [← Ideal.Quotient.eq, hx r m]
      have hc := w.property (m, r) (m + 1, r) ⟨Nat.le_succ m, le_rfl⟩
      rw [← hx r (m + 1)] at hc
      exact hc
    have hlim (r : ℕ) : ∃ y : completed A,
        ∀ m : ℕ, y - x r m ∈ Y.H r ⊔ level (parameter (completed A)) m :=
      D_div_ideal_complete A (Y.H r) (x r) (hstep r)
    choose y hy using hlim
    have hy_mk (r m : ℕ) : Ideal.Quotient.mk (Y.mixedIdeal (m, r)) (y r) = w.val (m, r) := by
      rw [← hx r m, Ideal.Quotient.eq]
      change y r - x r m ∈ level (parameter (completed A)) m ⊔ Y.H r
      rw [sup_comm]
      exact hy r m
    have hzmem : (fun r => Ideal.Quotient.mk (Y.HSystem.level r) (y r)) ∈ Y.HSystem.limit := by
      unfold System.limit
      rw [TauCeti.mem_ringTowerLimit]
      intro r
      change Ideal.Quotient.mk (Y.H r) (y (r + 1)) = Ideal.Quotient.mk (Y.H r) (y r)
      rw [Ideal.Quotient.eq]
      apply D_div_H_separated Y r
      intro m
      rw [sup_comm]
      change y (r + 1) - y r ∈ Y.mixedIdeal (m, r)
      rw [← Ideal.Quotient.eq, hy_mk r m]
      have hc := w.property (m, r) (m, r + 1) ⟨le_rfl, Nat.le_succ r⟩
      rw [← hy_mk (r + 1) m] at hc
      exact hc
    refine ⟨⟨fun r => Ideal.Quotient.mk (Y.HSystem.level r) (y r), hzmem⟩,
      Subtype.ext (funext fun i => ?_)⟩
    exact hy_mk i.2 i.1

private theorem completionPair_F_comap (c : CompletionPair X Y) (n : ℕ) :
    X.F n = (Y.F n).comap (toCompletion A).toRingHom := by
  cases c <;> cases n <;> first | exact Ideal.comap_top.symm | rfl

private theorem completionPair_rho_comp (c : CompletionPair X Y) :
    X.rho = Y.rho.comp (toCompletion A).toRingHom := by
  cases c <;> rfl

private theorem completionPair_G_le_comap (c : CompletionPair X Y) (n : ℕ) :
    X.G n ≤ (Y.G n).comap (toCompletion A).toRingHom := by
  cases n with
  | zero => exact le_top
  | succ k =>
      intro b hb
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
      rw [Ideal.mem_comap, smul_eq_mul, map_mul]
      have hcomm : (toCompletion A).toRingHom (algebraMap P A (algebraMap S P (d (k + 1)))) =
          algebraMap P (completed A) (algebraMap S P (d (k + 1))) := (toCompletion A).commutes _
      rw [hcomm]
      have hfY : toCompletion A f ∈ Y.F (k + 1) := by
        rw [completionPair_F_comap c (k + 1)] at hf
        exact hf
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨toCompletion A f, hfY, rfl⟩

private theorem completionPair_H_le_comap (c : CompletionPair X Y) (n : ℕ) :
    X.H n ≤ (Y.H n).comap (toCompletion A).toRingHom := by
  cases n with
  | zero => exact le_top
  | succ k =>
      intro b hb
      refine ⟨completionPair_G_le_comap c ((k + 1) ⌈/⌉ 3) hb.1, ?_⟩
      have hrho : Y.rho (toCompletion A b) = X.rho b := by
        rw [completionPair_rho_comp c]; rfl
      have hmem : X.rho b ∈ (pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (k + 1) :=
        hb.2
      rw [← hrho] at hmem
      exact hmem

private theorem completionPair_mixedIdeal_comap (c : CompletionPair X Y) (i : ℕ × ℕ) :
    (Y.mixedIdeal i).comap (toCompletion A).toRingHom = X.mixedIdeal i := by
  apply le_antisymm
  · intro b hb
    cases h2 : i.2 with
    | zero =>
        change b ∈ level (parameter A) i.1 ⊔ X.H i.2
        rw [h2, OrderRing.H, sup_top_eq]
        trivial
    | succ k =>
        have hb' : toCompletion A b ∈ level (parameter (completed A)) i.1 ⊔ Y.H (k + 1) := by
          have := Ideal.mem_comap.mp hb
          simpa only [OrderRing.mixedIdeal, h2, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using this
        obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.mp hb'
        let s : ℕ := (k + 1) ⌈/⌉ 3
        have hs : 0 < s := by
          by_contra h0
          have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
          have hle : k + 1 ≤ 3 * s :=
            (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mp (le_refl s)
          omega
        have hyG : y ∈ Y.G s := hy.1
        rw [G_pos Y hs] at hyG
        obtain ⟨z, hzF, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hyG
        let N : ℕ := max i.1 s
        have hNi : i.1 ≤ N := le_max_left _ _
        have hNs : s ≤ N := le_max_right _ _
        have hN1 : 1 ≤ N := le_trans hs hNs
        obtain ⟨qw, hqw⟩ := (completion_trunc_bijective A N).surjective (reduction (completed A) N z)
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective qw
        have hzw : z - toCompletion A w ∈ level (parameter (completed A)) N := by
          rw [← Ideal.Quotient.eq]
          exact hqw.symm
        have hwF : w ∈ X.F s := by
          rw [completionPair_F_comap c s, Ideal.mem_comap]
          have hzwF : z - toCompletion A w ∈ Y.F s :=
            level_le_F Y s (Ideal.pow_le_pow_right hNs hzw)
          have heq : toCompletion A w = z - (z - toCompletion A w) := by ring
          change toCompletion A w ∈ Y.F s
          rw [heq]
          exact (Y.F s).sub_mem hzF hzwF
        let b' : A := algebraMap P A (algebraMap S P (d s)) * w
        have hb'G : b' ∈ X.G s := by
          rw [G_pos X hs]
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w, hwF, rfl⟩
        have hyb' : y - toCompletion A b' ∈ level (parameter (completed A)) N := by
          have heq : y - toCompletion A b' =
              algebraMap P (completed A) (algebraMap S P (d s)) * (z - toCompletion A w) := by
            rw [← hzy, smul_eq_mul, map_mul, (toCompletion A).commutes]
            ring
          rw [heq]
          exact (level _ N).mul_mem_left _ hzw
        have hb'H : b' ∈ X.H (k + 1) := by
          refine ⟨hb'G, ?_⟩
          have hker : y - toCompletion A b' ∈ RingHom.ker Y.rho := by
            rw [rho_ker Y, ← pow_one (Ideal.span {parameter (completed A)}), ← level]
            exact Ideal.pow_le_pow_right hN1 hyb'
          have hrho : X.rho b' = Y.rho y := by
            rw [completionPair_rho_comp c, RingHom.comp_apply]
            exact (sub_eq_zero.mp ((map_sub Y.rho y (toCompletion A b')).symm.trans
              (RingHom.mem_ker.mp hker))).symm
          have hmem : Y.rho y ∈
              (pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers).level (k + 1) := hy.2
          rw [← hrho] at hmem
          exact hmem
        have hbb' : b - b' ∈ level (parameter A) i.1 := by
          have hD : toCompletion A (b - b') ∈ level (parameter (completed A)) i.1 := by
            have heq : toCompletion A (b - b') = u + (y - toCompletion A b') := by
              rw [map_sub, ← huy]; ring
            rw [heq]
            exact (level _ i.1).add_mem hu (Ideal.pow_le_pow_right hNi hyb')
          have h0 : truncMap (toCompletion A) i.1 (reduction A i.1 (b - b')) = 0 := by
            change Ideal.Quotient.mk (level (parameter (completed A)) i.1) (toCompletion A (b - b')) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hD
          have h1 : reduction A i.1 (b - b') = 0 :=
            (completion_trunc_bijective A i.1).injective (h0.trans (map_zero _).symm)
          exact Ideal.Quotient.eq_zero_iff_mem.mp h1
        change b ∈ level (parameter A) i.1 ⊔ X.H i.2
        rw [h2]
        have hsum : b = (b - b') + b' := by ring
        rw [hsum]
        exact Submodule.add_mem_sup hbb' hb'H
  · refine sup_le ?_ ((completionPair_H_le_comap c i.2).trans (Ideal.comap_mono le_sup_right))
    refine Ideal.map_le_iff_le_comap.mp ?_
    rw [level, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    have hcomm : (toCompletion A).toRingHom (parameter A) = parameter (completed A) :=
      (toCompletion A).commutes _
    rw [hcomm]
    exact le_sup_left

private def completionPairMixedMap (c : CompletionPair X Y) (i : ℕ × ℕ) :
    (A ⧸ X.mixedIdeal i) →ₐ[P] (completed A ⧸ Y.mixedIdeal i) :=
  Ideal.quotientMapₐ (Y.mixedIdeal i) (toCompletion A)
    (completionPair_mixedIdeal_comap c i).ge

private theorem completionPairMixedMap_bijective (c : CompletionPair X Y) (i : ℕ × ℕ) :
    Function.Bijective (completionPairMixedMap c i) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [Ideal.Quotient.eq, ← completionPair_mixedIdeal_comap c i, Ideal.mem_comap,
      map_sub, ← Ideal.Quotient.eq]
    exact hx
  · intro q
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨qb, hqb⟩ := (completion_trunc_bijective A i.1).surjective (reduction (completed A) i.1 d)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective qb
    refine ⟨Ideal.Quotient.mk (X.mixedIdeal i) b, ?_⟩
    change Ideal.Quotient.mk (Y.mixedIdeal i) (toCompletion A b) =
      Ideal.Quotient.mk (Y.mixedIdeal i) d
    rw [Ideal.Quotient.eq]
    exact Submodule.mem_sup_left (Ideal.Quotient.eq.mp hqb)

private def completionPairMixedLimitMap (c : CompletionPair X Y) :
    X.mixedLimit →ₐ[P] Y.mixedLimit where
  toFun x := ⟨fun i => completionPairMixedMap c i (x.val i), by
    intro i j hij
    dsimp only
    have hc := x.property i j hij
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val j)
    rw [← hc, ← hb]
    rfl⟩
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' _ := Subtype.ext (funext fun i => (completionPairMixedMap c i).commutes _)

private theorem completionPairMixedLimitMap_bijective (c : CompletionPair X Y) :
    Function.Bijective (completionPairMixedLimitMap c) := by
  let φ (i : ℕ × ℕ) := AlgEquiv.ofBijective (completionPairMixedMap c i)
    (completionPairMixedMap_bijective c i)
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    apply Subtype.ext
    funext i
    exact (completionPairMixedMap_bijective c i).injective
      (congrArg (fun t : Y.mixedLimit => t.val i) hx)
  · intro y
    let xfun : ∀ i : ℕ × ℕ, A ⧸ X.mixedIdeal i := fun i => (φ i).symm (y.val i)
    have hxmem : xfun ∈ X.mixedLimit := by
      intro i j hij
      apply (φ i).injective
      change φ i (Ideal.Quotient.factorₐ P (X.mixedIdeal_antitone hij) ((φ j).symm (y.val j))) =
        φ i ((φ i).symm (y.val i))
      rw [AlgEquiv.apply_symm_apply]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((φ j).symm (y.val j))
      have hyj : y.val j = Ideal.Quotient.mk (Y.mixedIdeal j) (toCompletion A b) := by
        have h := congrArg (φ j) hb
        rw [AlgEquiv.apply_symm_apply] at h
        exact h.symm
      rw [← hb, ← y.property i j hij, hyj]
      rfl
    refine ⟨⟨xfun, hxmem⟩, Subtype.ext (funext fun i => (φ i).apply_symm_apply (y.val i))⟩

end MixedEquivHelpers

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The first comparison sends a compatible
D-family to the B-family with the same residues at every mixed precision. -/
theorem CompletionPair.exists_mixedEquiv (c : CompletionPair X Y) :
    ∃ e : Y.HLimit ≃ₐ[P] X.mixedLimit, ∀ (z : Y.HLimit) (i : ℕ × ℕ) (b : A),
      (e z).val i = Ideal.Quotient.mk _ b ↔
        Ideal.Quotient.factor (show Y.H i.2 ≤ Y.mixedIdeal i from le_sup_right) (z.val i.2) =
          Ideal.Quotient.mk _ (toCompletion A b) := by
  let e1 : Y.HLimit ≃ₐ[P] Y.mixedLimit :=
    AlgEquiv.ofBijective (HLimitToMixed Y) (HLimitToMixed_bijective Y)
  let e2 : X.mixedLimit ≃ₐ[P] Y.mixedLimit :=
    AlgEquiv.ofBijective (completionPairMixedLimitMap c) (completionPairMixedLimitMap_bijective c)
  let e : Y.HLimit ≃ₐ[P] X.mixedLimit := e1.trans e2.symm
  refine ⟨e, fun z i b => ?_⟩
  have hcoord : completionPairMixedMap c i ((e z).val i) =
      Ideal.Quotient.factor (show Y.H i.2 ≤ Y.mixedIdeal i from le_sup_right) (z.val i.2) := by
    have h := congrArg (fun t : Y.mixedLimit => t.val i) (e2.apply_symm_apply (e1 z))
    exact h
  constructor
  · intro h
    rw [← hcoord, h]
    rfl
  · intro h
    apply (completionPairMixedMap_bijective c i).injective
    rw [hcoord, h]
    rfl

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The canonical equivalence to the two-index limit. -/
@[expose] def CompletionPair.mixedEquiv (c : CompletionPair X Y) := c.exists_mixedEquiv.choose

section IteratedAndSpecial

private theorem H_colonShrinks (X : OrderRing U A) (m : ℕ+) :
    X.HSystem.ColonShrinks (parameter A ^ m.val) := by
  intro r
  obtain ⟨r', hr', hcol⟩ := X.G_colonShrinks m r
  refine ⟨3 * r', le_trans hr' (by omega), fun x hx => ?_⟩
  exact X.G_le_H r (hcol x (X.H_three_le_G r' hx))

private theorem parameter_HLimit (X : OrderRing U A) :
    parameter X.HLimit = X.HSystem.of (parameter A) := rfl

private theorem completion_eval_factor {K : Type*} [CommRing K] (I : Ideal K)
    {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I K) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ c =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    have hpow : (I ^ m • ⊤ : Ideal K) ≤ I ^ m := by rw [smul_eq_mul, Ideal.mul_top]
    exact congrArg (Ideal.Quotient.factor hpow) (c.mk_eq_mk hmn)

private def sliceSystem (X : OrderRing U A) (m : ℕ) : Masullo.System A :=
  X.HSystem.addIdeal (Ideal.span {parameter A ^ m})

private theorem H_le_slice (X : OrderRing U A) (m r : ℕ) :
    X.H r ≤ (sliceSystem X m).level r := le_sup_left

private theorem slice_level_eq (X : OrderRing U A) (m r : ℕ) :
    X.mixedIdeal (m, r) = (sliceSystem X m).level r := by
  change level (parameter A) m ⊔ X.H r = X.H r ⊔ Ideal.span {parameter A ^ m}
  rw [sup_comm, level, Ideal.span_singleton_pow]

private def sliceEquiv (X : OrderRing U A) (m : ℕ) :
    (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ m) ≃+*
      (sliceSystem X m).limit :=
  match m with
  | 0 =>
      letI : Subsingleton (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]
        infer_instance
      letI : Subsingleton ((sliceSystem X 0).limit) := by
        refine ⟨fun x y => Subtype.ext (funext fun r => ?_)⟩
        have htop : (sliceSystem X 0).level r = ⊤ := by
          change X.H r ⊔ Ideal.span {parameter A ^ 0} = ⊤
          rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
        have : Subsingleton (A ⧸ (sliceSystem X 0).level r) := by
          rw [htop]
          infer_instance
        exact Subsingleton.elim _ _
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }
  | k + 1 =>
      let m' : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      have hid : (Ideal.span {X.HSystem.of (parameter A)} : Ideal X.HSystem.limit) ^ (k + 1) =
          Ideal.span {X.HSystem.of (parameter A ^ (k + 1))} := by
        rw [Ideal.span_singleton_pow, map_pow]
      (Ideal.quotEquivOfEq hid).trans
        (X.HSystem.quotientAddIdealEquiv (parameter A ^ (k + 1)) (H_colonShrinks X m'))

private theorem sliceEquiv_mk (X : OrderRing U A) (m : ℕ) (w : X.HLimit) (r : ℕ) :
    (sliceEquiv X m (Ideal.Quotient.mk ((Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ m) w)).val r =
      Ideal.Quotient.factor (H_le_slice X m r) (w.val r) := by
  cases m with
  | zero =>
      have htop : (sliceSystem X 0).level r = ⊤ := by
        change X.H r ⊔ Ideal.span {parameter A ^ 0} = ⊤
        rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
      have : Subsingleton (A ⧸ (sliceSystem X 0).level r) := by
        rw [htop]
        infer_instance
      exact Subsingleton.elim _ _
  | succ k =>
      let m' : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      let w' : X.HSystem.limit := w
      have h1 : sliceEquiv X (k + 1)
          (Ideal.Quotient.mk ((Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ (k + 1)) w) =
          X.HSystem.quotientAddIdealEquiv (parameter A ^ m'.val) (H_colonShrinks X m')
            (Ideal.Quotient.mk (Ideal.span {X.HSystem.of (parameter A ^ m'.val)}) w') := rfl
      rw [h1, X.HSystem.quotientAddIdealEquiv_mk (parameter A ^ m'.val) (H_colonShrinks X m') w',
        X.HSystem.addIdealMap_apply (Ideal.span {parameter A ^ m'.val}) w' r]
      rfl

private def toSlice (X : OrderRing U A) (m : ℕ) :
    X.mixedLimit →+* (sliceSystem X m).limit where
  toFun z := ⟨fun r => Ideal.quotEquivOfEq (slice_level_eq X m r) (z.val (m, r)), by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro r
    have hcomp : Ideal.Quotient.factorₐ P
        (X.mixedIdeal_antitone (show (m, r) ≤ (m, r + 1) from ⟨le_rfl, Nat.le_succ r⟩))
        (z.val (m, r + 1)) = z.val (m, r) :=
      z.property (m, r) (m, r + 1) ⟨le_rfl, Nat.le_succ r⟩
    change Ideal.Quotient.factor ((sliceSystem X m).anti (Nat.le_succ r))
      (Ideal.quotEquivOfEq (slice_level_eq X m (r + 1)) (z.val (m, r + 1))) =
      Ideal.quotEquivOfEq (slice_level_eq X m r) (z.val (m, r))
    rw [← hcomp]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (m, r + 1))
    rw [← ha]
    rfl⟩
  map_one' := Subtype.ext (funext fun r => map_one _)
  map_mul' x y := Subtype.ext (funext fun r => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun r => map_zero _)
  map_add' x y := Subtype.ext (funext fun r => map_add _ _ _)

private def sliceFromMixed (X : OrderRing U A) (m : ℕ) :
    X.mixedLimit →ₐ[P] (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ m) :=
  { (sliceEquiv X m).symm.toRingHom.comp (toSlice X m) with
    commutes' := fun p => by
      apply (sliceEquiv X m).injective
      change sliceEquiv X m ((sliceEquiv X m).symm (toSlice X m (algebraMap P X.mixedLimit p))) = _
      rw [RingEquiv.apply_symm_apply]
      apply Subtype.ext
      funext r
      have h1 : algebraMap P (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ m) p =
          Ideal.Quotient.mk ((Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ m)
            (algebraMap P X.HLimit p) := rfl
      rw [h1, sliceEquiv_mk X m]
      rfl }

private theorem sliceFromMixed_apply (X : OrderRing U A) (m : ℕ) (z : X.mixedLimit) :
    sliceFromMixed X m z = (sliceEquiv X m).symm (toSlice X m z) := rfl

private theorem sliceFromMixed_compat (X : OrderRing U A) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn :
      (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ n ≤
        (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) ^ m)).comp
      (sliceFromMixed X n) = sliceFromMixed X m := by
  apply AlgHom.ext
  intro z
  apply (sliceEquiv X m).injective
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (sliceFromMixed X n z)
  have hw' : toSlice X n z = sliceEquiv X n (Ideal.Quotient.mk _ w) := by
    rw [hw, sliceFromMixed_apply, RingEquiv.apply_symm_apply]
  rw [AlgHom.comp_apply, ← hw, sliceFromMixed_apply, RingEquiv.apply_symm_apply]
  change sliceEquiv X m (Ideal.Quotient.mk _ w) = toSlice X m z
  apply Subtype.ext
  funext r
  rw [sliceEquiv_mk X m]
  have hnr : Ideal.quotEquivOfEq (slice_level_eq X n r) (z.val (n, r)) =
      Ideal.Quotient.factor (H_le_slice X n r) (w.val r) := by
    have := congrArg (fun t : (sliceSystem X n).limit => t.val r) hw'
    rw [sliceEquiv_mk X n] at this
    exact this
  have hcompat : Ideal.Quotient.factorₐ P
      (X.mixedIdeal_antitone (show (m, r) ≤ (n, r) from ⟨hmn, le_rfl⟩)) (z.val (n, r)) =
      z.val (m, r) := z.property (m, r) (n, r) ⟨hmn, le_rfl⟩
  change _ = Ideal.quotEquivOfEq (slice_level_eq X m r) (z.val (m, r))
  rw [← hcompat]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (w.val r)
  have hz : z.val (n, r) = Ideal.Quotient.mk (X.mixedIdeal (n, r)) a := by
    apply (Ideal.quotEquivOfEq (slice_level_eq X n r)).injective
    rw [hnr, ← ha]
    rfl
  rw [hz, ← ha]
  rfl

private theorem comap_rho_pdSystem (X : OrderRing U A) (n : ℕ) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    (F.level n).comap X.rho = (X.HSystem.addIdeal (Ideal.span {parameter A})).level n := by
  intro F
  apply le_antisymm
  · intro a ha
    have himg : X.rho a ∈ X.rho '' (X.H n : Set A) :=
      (Set.ext_iff.mp (X.rho_image_H n) (X.rho a)).mpr ha
    obtain ⟨b, hb, hba⟩ := himg
    have hdiff : a - b ∈ Ideal.span {parameter A} := by
      rw [← rho_ker X, RingHom.mem_ker, map_sub, hba, sub_self]
    have hsum : a = b + (a - b) := by ring
    rw [hsum]
    exact Submodule.add_mem_sup hb hdiff
  · refine sup_le ?_ ?_
    · intro a ha
      exact (Set.ext_iff.mp (X.rho_image_H n) (X.rho a)).mp ⟨a, ha, rfl⟩
    · rw [← rho_ker X]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
      exact (F.level n).zero_mem

end IteratedAndSpecial

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The second isomorphism first completes B for H
and then for h. Its coordinate at (m,r) is obtained by lifting its m-th residue
to the H-limit and reducing its r-th component. -/
theorem OrderRing.exists_iteratedEquiv (X : OrderRing U A) :
    ∃ e : X.mixedLimit ≃ₐ[P] completed X.HLimit,
      ∀ (z : X.mixedLimit) (i : ℕ × ℕ) (w : X.HLimit),
        AdicCompletion.evalₐ (Ideal.span {parameter X.HLimit}) i.1 (e z) =
          Ideal.Quotient.mk _ w →
        z.val i = Ideal.Quotient.factor (show X.H i.2 ≤ X.mixedIdeal i from le_sup_right)
          (w.val i.2) := by
  let I : Ideal X.HLimit := Ideal.span {parameter X.HLimit}
  let fwd : X.mixedLimit →ₐ[P] completed X.HLimit :=
    AdicCompletion.liftAlgHom I (sliceFromMixed X) (fun {_ _} hmn => sliceFromMixed_compat X hmn)
  have hfwd_eval (m : ℕ) (z : X.mixedLimit) :
      AdicCompletion.evalₐ I m (fwd z) = sliceFromMixed X m z :=
    AdicCompletion.evalₐ_liftAlgHom I (sliceFromMixed X)
      (fun {_ _} hmn => sliceFromMixed_compat X hmn) m z
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hz
      apply Subtype.ext
      funext i
      have hm : sliceFromMixed X i.1 z₁ = sliceFromMixed X i.1 z₂ := by
        rw [← hfwd_eval, ← hfwd_eval, hz]
      have hs : toSlice X i.1 z₁ = toSlice X i.1 z₂ := by
        have := congrArg (sliceEquiv X i.1) hm
        rwa [sliceFromMixed_apply, sliceFromMixed_apply, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply] at this
      exact (Ideal.quotEquivOfEq (slice_level_eq X i.1 i.2)).injective
        (congrArg (fun t : (sliceSystem X i.1).limit => t.val i.2) hs)
    · intro c
      let zfun : ∀ i : ℕ × ℕ, A ⧸ X.mixedIdeal i := fun i =>
        (Ideal.quotEquivOfEq (slice_level_eq X i.1 i.2)).symm
          ((sliceEquiv X i.1 (AdicCompletion.evalₐ I i.1 c)).val i.2)
      have hzmem : zfun ∈ X.mixedLimit := by
        intro i j hij
        obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I j.1 c)
        have hwi : AdicCompletion.evalₐ I i.1 c = Ideal.Quotient.mk (I ^ i.1) w := by
          rw [← completion_eval_factor I hij.1 c, ← hw]
          rfl
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (w.val j.2)
        have hwa : w.val i.2 = Ideal.Quotient.mk (X.H i.2) a := by
          rw [← X.HSystem.compat w hij.2, ← ha]
          rfl
        have hzj : zfun j = Ideal.Quotient.mk (X.mixedIdeal j) a := by
          change (Ideal.quotEquivOfEq (slice_level_eq X j.1 j.2)).symm
            ((sliceEquiv X j.1 (AdicCompletion.evalₐ I j.1 c)).val j.2) = _
          rw [← hw, sliceEquiv_mk X j.1, ← ha]
          rfl
        have hzi : zfun i = Ideal.Quotient.mk (X.mixedIdeal i) a := by
          change (Ideal.quotEquivOfEq (slice_level_eq X i.1 i.2)).symm
            ((sliceEquiv X i.1 (AdicCompletion.evalₐ I i.1 c)).val i.2) = _
          rw [hwi, sliceEquiv_mk X i.1, hwa]
          rfl
        rw [hzj, hzi]
        rfl
      refine ⟨⟨zfun, hzmem⟩, ?_⟩
      apply AdicCompletion.ext_evalₐ
      intro m
      change AdicCompletion.evalₐ I m (fwd ⟨zfun, hzmem⟩) = AdicCompletion.evalₐ I m c
      rw [hfwd_eval]
      apply (sliceEquiv X m).injective
      rw [sliceFromMixed_apply, RingEquiv.apply_symm_apply]
      apply Subtype.ext
      funext r
      change Ideal.quotEquivOfEq (slice_level_eq X m r)
        ((Ideal.quotEquivOfEq (slice_level_eq X m r)).symm
          ((sliceEquiv X m (AdicCompletion.evalₐ I m c)).val r)) = _
      exact RingEquiv.apply_symm_apply _ _
  refine ⟨AlgEquiv.ofBijective fwd hbij, fun z i w hw => ?_⟩
  have h1 : sliceFromMixed X i.1 z = Ideal.Quotient.mk (I ^ i.1) w := by
    rw [← hfwd_eval]
    exact hw
  have h2 : toSlice X i.1 z = sliceEquiv X i.1 (Ideal.Quotient.mk (I ^ i.1) w) := by
    have := congrArg (sliceEquiv X i.1) h1
    rwa [sliceFromMixed_apply, RingEquiv.apply_symm_apply] at this
  apply (Ideal.quotEquivOfEq (slice_level_eq X i.1 i.2)).injective
  have h3 := congrArg (fun t : (sliceSystem X i.1).limit => t.val i.2) h2
  rw [sliceEquiv_mk X i.1] at h3
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (w.val i.2)
  have h3' : Ideal.quotEquivOfEq (slice_level_eq X i.1 i.2) (z.val i) =
      Ideal.Quotient.factor (H_le_slice X i.1 i.2) (w.val i.2) := h3
  rw [h3', ← ha]
  rfl

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The canonical algebra isomorphism to the iterated completion. -/
@[expose] def OrderRing.iteratedEquiv (X : OrderRing U A) := X.exists_iteratedEquiv.choose

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The parameter acts injectively on the completed coefficients. -/
theorem OrderRing.H_limit_regular (X : OrderRing U A) :
    Function.Injective (parameter X.HLimit * ·) := by
  have hc : X.HSystem.ColonShrinks (parameter A) := by
    simpa only [PNat.val_ofNat, pow_one] using H_colonShrinks X 1
  exact X.HSystem.regular_of_colonShrinks (parameter A) hc

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. Reducing the H-limit modulo h identifies it
with the factorial PD limit. Every component is reduction by ρ of a representative. -/
theorem OrderRing.exists_specialFiberEquiv (X : OrderRing U A) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    letI := (F.of.comp (algebraMap P U.C)).toAlgebra
    ∃ e : (X.HLimit ⧸ Ideal.span {parameter X.HLimit}) ≃ₐ[P] F.limit,
      ∀ (z : X.HLimit) (n : ℕ) (a : A), z.val n = Ideal.Quotient.mk _ a →
        (e (Ideal.Quotient.mk _ z)).val n = Ideal.Quotient.mk _ (X.rho a) := by
  intro F
  let _ := (F.of.comp (algebraMap P U.C)).toAlgebra
  have hc : X.HSystem.ColonShrinks (parameter A) := by
    simpa only [PNat.val_ofNat, pow_one] using H_colonShrinks X 1
  let KSys := X.HSystem.addIdeal (Ideal.span {parameter A})
  let e1 : (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit)) ≃+* KSys.limit :=
    X.HSystem.quotientAddIdealEquiv (parameter A) hc
  have hlevel (n : ℕ) : (F.level n).comap X.rho = KSys.level n := comap_rho_pdSystem X n
  let φ (n : ℕ) : (A ⧸ KSys.level n) ≃+* (U.C ⧸ F.level n) :=
    let π := (Ideal.Quotient.mk (F.level n)).comp X.rho
    have hker : RingHom.ker π = KSys.level n := by
      rw [← hlevel n]
      ext x
      simp only [π, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_comap]
    have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective.comp (rho_surjective X)
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hφ_mk (n : ℕ) (a : A) :
      φ n (Ideal.Quotient.mk (KSys.level n) a) = Ideal.Quotient.mk (F.level n) (X.rho a) := rfl
  let fwd2 : KSys.limit →+* F.limit :=
    KSys.map F X.rho id monotone_id (fun n => (hlevel n).ge)
  have hfwd2_bij : Function.Bijective fwd2 := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      funext n
      apply (φ n).injective
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val n)
      rw [← ha, ← hb, hφ_mk, hφ_mk]
      have := congrArg (fun t : F.limit => t.val n) hxy
      change Ideal.quotientMap (F.level n) X.rho _ (x.val n) =
        Ideal.quotientMap (F.level n) X.rho _ (y.val n) at this
      rw [← ha, ← hb] at this
      exact this
    · intro y
      let xfun : ∀ n, A ⧸ KSys.level n := fun n => (φ n).symm (y.val n)
      have hxmem : xfun ∈ KSys.limit := by
        unfold System.limit
        rw [TauCeti.mem_ringTowerLimit]
        intro n
        apply (φ n).injective
        change φ n (KSys.step n ((φ (n + 1)).symm (y.val (n + 1)))) =
          φ n ((φ n).symm (y.val n))
        rw [RingEquiv.apply_symm_apply]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((φ (n + 1)).symm (y.val (n + 1)))
        have hy1 : y.val (n + 1) = Ideal.Quotient.mk (F.level (n + 1)) (X.rho a) := by
          rw [← hφ_mk (n + 1) a, ha, RingEquiv.apply_symm_apply]
        rw [← ha, ← F.compat y (Nat.le_succ n), hy1]
        rfl
      refine ⟨⟨xfun, hxmem⟩, Subtype.ext (funext fun n => ?_)⟩
      change Ideal.quotientMap (F.level n) X.rho _ ((φ n).symm (y.val n)) = y.val n
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((φ n).symm (y.val n))
      rw [← ha, Ideal.quotientMap_mk, ← hφ_mk n a, ha, RingEquiv.apply_symm_apply]
  let eRing : (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit)) ≃+* F.limit :=
    e1.trans (RingEquiv.ofBijective fwd2 hfwd2_bij)
  let eHom : (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit)) →ₐ[P] F.limit :=
    { eRing.toRingHom with
      commutes' := fun p => by
        apply Subtype.ext
        funext n
        have h1 : algebraMap P (X.HLimit ⧸ (Ideal.span {parameter X.HLimit} : Ideal X.HLimit)) p =
            Ideal.Quotient.mk (Ideal.span {parameter X.HLimit} : Ideal X.HLimit)
              (algebraMap P X.HLimit p) := rfl
        change (fwd2 (e1 (algebraMap P _ p))).val n =
          Ideal.Quotient.mk (F.level n) (algebraMap P U.C p)
        rw [h1]
        have he1 : e1 (Ideal.Quotient.mk (Ideal.span {parameter X.HLimit} : Ideal X.HLimit)
            (algebraMap P X.HLimit p)) =
            X.HSystem.addIdealMap (Ideal.span {parameter A})
              (X.HSystem.of (algebraMap P A p)) :=
          X.HSystem.quotientAddIdealEquiv_mk (parameter A) hc (X.HSystem.of (algebraMap P A p))
        rw [he1, System.addIdealMap_of]
        change Ideal.Quotient.mk (F.level n) (X.rho (algebraMap P A p)) = _
        rw [rho_coeff X p] }
  refine ⟨AlgEquiv.ofBijective eHom eRing.bijective, fun z n a hz => ?_⟩
  let z' : X.HSystem.limit := z
  change Ideal.quotientMap (F.level n) X.rho _
    ((e1 (Ideal.Quotient.mk (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) z)).val n) =
    Ideal.Quotient.mk (F.level n) (X.rho a)
  have he1 : e1 (Ideal.Quotient.mk (Ideal.span {parameter X.HLimit} : Ideal X.HLimit) z) =
      X.HSystem.addIdealMap (Ideal.span {parameter A}) z' :=
    X.HSystem.quotientAddIdealEquiv_mk (parameter A) hc z'
  rw [he1, X.HSystem.addIdealMap_apply (Ideal.span {parameter A}) z' n]
  have hz' : z'.val n = Ideal.Quotient.mk (X.H n) a := hz
  rw [hz']
  rfl

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The special-fibre isomorphism with the factorial PD completion. -/
@[expose] def OrderRing.specialFiberEquiv (X : OrderRing U A) := X.exists_specialFiberEquiv.choose

section Maps
variable {P' : Type*} [CommRing P'] [Algebra S P'] {R' : Type*} [CommRing R'] [Algebra S R']

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. On lists the map of H-limits applies the
presentation map on D at each level. -/
@[expose] def Setup.completedMap (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) :
    V.ccD →+* W.ccD :=
  (OrderRing.onD V).HSystem.map (OrderRing.onD W).HSystem (V.map W f) id monotone_id (V.map_H W f)

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. On local polynomial presentations the map of
H-limits applies the map of the completed fractional algebras. -/
@[expose] def Presentation.localCompletedMap (V : Presentation P R) (W : Presentation P' R')
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (poly' : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P'))
    (f : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    V.localCcD poly →+* W.localCcD poly' :=
  (OrderRing.localD V poly).HSystem.map (OrderRing.localD W poly').HSystem f.completedMap id
    monotone_id (V.local_map_H W poly poly' f)

variable {V' : Presentation P' R'} {B' : CommAlgCat P'}
variable {X' : OrderRing V' B'} {Y' : OrderRing V' (completed B')}

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. A map on the completed algebras preserving each
H-level acts on compatible families by the maps of quotient rings. This specializes
to Setup.completedMap and Presentation.localCompletedMap. -/
@[expose] def OrderRing.mapHLimit {A' : CommAlgCat P'} (X : OrderRing U A) (X' : OrderRing V' A')
    (g : A →+* A') (hg : ∀ n, X.H n ≤ (X'.H n).comap g) : X.HLimit →+* X'.HLimit :=
  X.HSystem.map X'.HSystem g id monotone_id hg

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. At every pair of precisions the first
comparison intertwines a filtered map on D with its map on mixed residues.
Representatives in the two uncompleted rings suffice even when the presentation
map is specified only on the h-adic completions. -/
theorem CompletionPair.mixedEquiv_natural (c : CompletionPair X Y) (c' : CompletionPair X' Y')
    (g : completed A →+* completed B') (hg : ∀ n, Y.H n ≤ (Y'.H n).comap g)
    (gh : g (parameter (completed A)) = parameter (completed B'))
    (z : Y.HLimit) (i : ℕ × ℕ) (b : A) (b' : B')
    (hb : (c.mixedEquiv z).val i = Ideal.Quotient.mk _ b)
    (hb' : (c'.mixedEquiv (Y.mapHLimit Y' g hg z)).val i = Ideal.Quotient.mk _ b') :
    Ideal.Quotient.mk (Y'.mixedIdeal i) (g (toCompletion A b)) = Ideal.Quotient.mk _ (toCompletion B' b') := by
  have h1 : Ideal.Quotient.factor (show Y.H i.2 ≤ Y.mixedIdeal i from le_sup_right) (z.val i.2) =
      Ideal.Quotient.mk (Y.mixedIdeal i) (toCompletion A b) :=
    (c.exists_mixedEquiv.choose_spec z i b).mp hb
  have h2 : Ideal.Quotient.factor (show Y'.H i.2 ≤ Y'.mixedIdeal i from le_sup_right)
      ((Y.mapHLimit Y' g hg z).val i.2) =
      Ideal.Quotient.mk (Y'.mixedIdeal i) (toCompletion B' b') :=
    (c'.exists_mixedEquiv.choose_spec (Y.mapHLimit Y' g hg z) i b').mp hb'
  have hmix : Y.mixedIdeal i ≤ (Y'.mixedIdeal i).comap g := by
    refine sup_le ?_ ((hg i.2).trans (Ideal.comap_mono le_sup_right))
    refine Ideal.map_le_iff_le_comap.mp ?_
    rw [level, Ideal.map_pow, Ideal.map_span, Set.image_singleton, gh]
    exact le_sup_left
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (z.val i.2)
  have hd1 : Ideal.Quotient.mk (Y.mixedIdeal i) d =
      Ideal.Quotient.mk (Y.mixedIdeal i) (toCompletion A b) := by
    rw [← hd] at h1
    exact h1
  have hgd1 : Ideal.Quotient.mk (Y'.mixedIdeal i) (g d) =
      Ideal.Quotient.mk (Y'.mixedIdeal i) (g (toCompletion A b)) :=
    congrArg (Ideal.quotientMap (Y'.mixedIdeal i) g hmix) hd1
  have hgd2 : Ideal.Quotient.mk (Y'.mixedIdeal i) (g d) =
      Ideal.Quotient.mk (Y'.mixedIdeal i) (toCompletion B' b') := by
    have hz' : (Y.mapHLimit Y' g hg z).val i.2 = Ideal.Quotient.mk (Y'.H i.2) (g d) := by
      change Ideal.quotientMap (Y'.H i.2) g (hg i.2) (z.val i.2) = _
      rw [← hd]
      rfl
    rw [hz'] at h2
    exact h2
  exact hgd1.symm.trans hgd2

/-- Paper: Complete Equation (I.1.4.2.2), p. 39. The same naturality at (m,r) for the iterated
comparison, evaluated first at h-precision m and then at H-level r. -/
theorem CompletionPair.iteratedEquiv_natural (c : CompletionPair X Y) (c' : CompletionPair X' Y')
    (g : completed A →+* completed B') (hg : ∀ n, Y.H n ≤ (Y'.H n).comap g)
    (gh : g (parameter (completed A)) = parameter (completed B'))
    (z : Y.HLimit) (i : ℕ × ℕ) (w : X.HLimit) (w' : X'.HLimit)
    (hw : AdicCompletion.evalₐ (Ideal.span {parameter X.HLimit}) i.1 (X.iteratedEquiv (c.mixedEquiv z)) =
      Ideal.Quotient.mk _ w)
    (hw' : AdicCompletion.evalₐ (Ideal.span {parameter X'.HLimit}) i.1
      (X'.iteratedEquiv (c'.mixedEquiv (Y.mapHLimit Y' g hg z))) = Ideal.Quotient.mk _ w')
    (b : A) (b' : B') (hb : w.val i.2 = Ideal.Quotient.mk _ b) (hb' : w'.val i.2 = Ideal.Quotient.mk _ b') :
    Ideal.Quotient.mk (Y'.mixedIdeal i) (g (toCompletion A b)) = Ideal.Quotient.mk _ (toCompletion B' b') := by
  have hm : (c.mixedEquiv z).val i = Ideal.Quotient.mk (X.mixedIdeal i) b := by
    rw [X.exists_iteratedEquiv.choose_spec (c.mixedEquiv z) i w hw, hb]
    rfl
  have hm' : (c'.mixedEquiv (Y.mapHLimit Y' g hg z)).val i = Ideal.Quotient.mk (X'.mixedIdeal i) b' := by
    rw [X'.exists_iteratedEquiv.choose_spec (c'.mixedEquiv (Y.mapHLimit Y' g hg z)) i w' hw', hb']
    rfl
  exact c.mixedEquiv_natural c' g hg gh z i b b' hm hm'

/-- Paper: Complete Equation (I.1.4.2.3), p. 39. The map on special fibres descends from g
by reduction. Its levelwise extension to the factorial completions intertwines
the two special-fibre equivalences on every quotient class. -/
theorem CompletionPair.specialFiberEquiv_natural (c : CompletionPair X Y) (c' : CompletionPair X' Y')
    (g : completed A →+* completed B') (hg : ∀ n, Y.H n ≤ (Y'.H n).comap g)
    (gh : g (parameter (completed A)) = parameter (completed B')) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    let F' := pdSystem (R := V'.C) V'.specialEnvelope.object.dividedPowers
    ∃ f : U.C →+* V'.C, f.comp Y.rho = Y'.rho.comp g ∧
      ∃ hf : ∀ n, F.level n ≤ (F'.level n).comap f, ∀ z : Y.HLimit,
        F.map F' f id monotone_id hf (Y.specialFiberEquiv (Ideal.Quotient.mk _ z)) =
          Y'.specialFiberEquiv (Ideal.Quotient.mk _ (Y.mapHLimit Y' g hg z)) := by
  intro F F'
  have _ := c
  have _ := c'
  have hker : RingHom.ker Y.rho ≤ RingHom.ker (Y'.rho.comp g) := by
    rw [rho_ker Y, Ideal.span_le, Set.singleton_subset_iff]
    change Y'.rho (g (parameter (completed A))) = 0
    rw [gh, rho_parameter Y']
  let e := RingHom.quotientKerEquivOfSurjective (rho_surjective Y)
  let f : U.C →+* V'.C :=
    (Ideal.Quotient.lift (RingHom.ker Y.rho) (Y'.rho.comp g) (fun _ hx => hker hx)).comp
      e.symm.toRingHom
  have hfcomp : f.comp Y.rho = Y'.rho.comp g := by
    ext x
    have he : e.symm (Y.rho x) = Ideal.Quotient.mk (RingHom.ker Y.rho) x :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    change Ideal.Quotient.lift (RingHom.ker Y.rho) (Y'.rho.comp g) (fun _ hx => hker hx)
      (e.symm (Y.rho x)) = _
    rw [he]
    rfl
  have hf : ∀ n, F.level n ≤ (F'.level n).comap f := by
    intro n x hx
    have himg : x ∈ Y.rho '' (Y.H n : Set (completed A)) :=
      (Set.ext_iff.mp (Y.rho_image_H n) x).mpr hx
    obtain ⟨a, ha, rfl⟩ := himg
    have hga : g a ∈ Y'.H n := hg n ha
    change f (Y.rho a) ∈ F'.level n
    rw [show f (Y.rho a) = Y'.rho (g a) from DFunLike.congr_fun hfcomp a]
    exact (Set.ext_iff.mp (Y'.rho_image_H n) (Y'.rho (g a))).mp ⟨g a, hga, rfl⟩
  refine ⟨f, hfcomp, hf, fun z => Subtype.ext (funext fun n => ?_)⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val n)
  have h1 : (Y.specialFiberEquiv (Ideal.Quotient.mk _ z)).val n =
      Ideal.Quotient.mk (F.level n) (Y.rho a) :=
    Y.exists_specialFiberEquiv.choose_spec z n a ha.symm
  have hz' : (Y.mapHLimit Y' g hg z).val n = Ideal.Quotient.mk (Y'.H n) (g a) := by
    change Ideal.quotientMap (Y'.H n) g (hg n) (z.val n) = _
    rw [← ha]
    rfl
  have h2 : (Y'.specialFiberEquiv (Ideal.Quotient.mk _ (Y.mapHLimit Y' g hg z))).val n =
      Ideal.Quotient.mk (F'.level n) (Y'.rho (g a)) :=
    Y'.exists_specialFiberEquiv.choose_spec (Y.mapHLimit Y' g hg z) n (g a) hz'
  change Ideal.quotientMap (F'.level n) f (hf n)
    ((Y.specialFiberEquiv (Ideal.Quotient.mk _ z)).val n) = _
  rw [h1, h2, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (F'.level n)) (DFunLike.congr_fun hfcomp a)

section MapParamHelper

private theorem completedMap_coeff
    {L : Ambient P} {J : Ideal P} {L' : Ambient P'} {J' : Ideal P'}
    (f : PresentationMap L J L' J') (x : P) :
    f.completedMap (algebraMap P (completed (L.Bf J)) x) =
      algebraMap P' (completed (L'.Bf J')) (f.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h1 : algebraMap P (completed (L.Bf J)) x =
      toCompletion (L.Bf J) (L.includeFraction J p (algebraMap P (L.Ef J p) x)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have h2 : (⟨f.localized p (algebraMap P (L.Ef J p) x),
      f.maps_fraction p (algebraMap P (L.Ef J p) x)⟩ : L'.Ef J' p) =
      algebraMap P' (L'.Ef J' p) (f.toRingHom x) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) x
  rw [h1, f.completedMap_apply p, h2, AlgHom.commutes, AlgHom.commutes]

end MapParamHelper

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. Presentation maps on D fix the base parameter. -/
theorem Setup.map_parameter (V : Setup P R) (W : Setup P' R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) :
    V.map W f (parameter V.D) = parameter W.D := by
  change W.fractionEquiv.symm (f.completedMap (V.fractionEquiv (algebraMap P V.D (algebraMap S P h)))) =
    algebraMap P' W.D (algebraMap S P' h)
  rw [V.fractionEquiv.commutes, completedMap_coeff f, f.over h, W.fractionEquiv.symm.commutes]

/-- Paper: Complete Theorem I.1.4.2.1, p. 39. The fractional comparison maps fix the parameter. -/
theorem PresentationMap.completedMap_parameter (V : Presentation P R) (W : Presentation P' R')
    (f : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    f.completedMap (parameter (completed (V.toAmbient.Bf V.J))) =
      parameter (completed (W.toAmbient.Bf W.J)) := by
  exact (completedMap_coeff f (algebraMap S P h)).trans (congrArg (algebraMap P' _) (f.over h))

end Maps

section EmptyHelpers

open CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise

private theorem empty_isEmpty (V : Setup P R) (hempty : V.indices = ∅) : IsEmpty V.indices :=
  ⟨fun i => by simpa only [hempty, Set.mem_empty_iff_false] using i.property⟩

private theorem empty_J_eq_bot (V : Setup P R) (hempty : V.indices = ∅) :
    V.toPresentation.J = ⊥ := by
  have : IsEmpty V.indices := empty_isEmpty V hempty
  rw [Presentation.J, ← V.generates, Set.range_eq_empty, Ideal.span_empty]

private theorem isDPMorphism_of_bot {K L : Type*} [CommRing K] [CommRing L]
    {I : Ideal K} {J : Ideal L} {δ : DividedPowers I} {ε : DividedPowers J}
    (g : K →+* L) (hI : I = ⊥) : δ.IsDPMorphism ε g := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (hI.trans Ideal.span_empty.symm) ?_ ?_
  · intro x hx
    exact (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem setup_C_natCast_mul_injective (V : Setup P R) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective ((n : V.toPresentation.C) * ·) := by
  obtain ⟨e, he, _⟩ := integral_fiber_embedding V
  intro x y hxy
  apply he
  let Q := ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1
  have hq : (n : Q) * e x = (n : Q) * e y := by
    have := congrArg e hxy
    simpa only [map_mul, map_natCast] using this
  have hu : IsUnit (n : Q) := by
    simpa only [map_natCast] using
      (Ne.isUnit (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ Q)
  exact hu.mul_left_cancel hq

private theorem setup_rho_ker (V : Setup P R) :
    RingHom.ker V.rho = Ideal.span {parameter V.D} := by
  obtain ⟨e, he⟩ := V.rho_factors
  exact rho_ker_of_factors V.toPresentation V.D V.rho e he

private theorem natCast_mul_mem_level_D (V : Setup P R) :
    ∀ (n m : ℕ), m ≠ 0 → ∀ x : V.D,
      (m : V.D) * x ∈ level (parameter V.D) n → x ∈ level (parameter V.D) n
  | 0, _, _, _, _ => by
      rw [level, pow_zero, Ideal.one_eq_top]
      trivial
  | n + 1, m, hm, x, hx => by
      have hx1 : (m : V.D) * x ∈ RingHom.ker V.rho := by
        rw [setup_rho_ker V, ← pow_one (Ideal.span {parameter V.D}), ← level]
        exact Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n)) hx
      have hrhox : V.rho x = 0 := by
        apply setup_C_natCast_mul_injective V hm
        dsimp only
        rw [mul_zero, ← map_natCast V.rho m, ← map_mul]
        exact RingHom.mem_ker.mp hx1
      have hxk : x ∈ Ideal.span {parameter V.D} := by
        rw [← setup_rho_ker V, RingHom.mem_ker]
        exact hrhox
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hxk
      rw [level, Ideal.span_singleton_pow] at hx
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
      have hmy : (m : V.D) * y ∈ level (parameter V.D) n := by
        rw [level, Ideal.span_singleton_pow]
        refine Ideal.mem_span_singleton.mpr ⟨z, ?_⟩
        apply h_regular_D V
        dsimp only
        have h1 : parameter V.D * ((m : V.D) * y) = (m : V.D) * x := by
          rw [hy]; ring
        change parameter V.D * ((m : V.D) * y) = parameter V.D * (parameter V.D ^ n * z)
        rw [h1, hz, pow_succ', mul_assoc]
      have hyn : y ∈ level (parameter V.D) n := natCast_mul_mem_level_D V n m hm y hmy
      rw [level, Ideal.span_singleton_pow] at hyn ⊢
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hyn
      exact Ideal.mem_span_singleton.mpr ⟨w, by rw [hy, hw, pow_succ', mul_assoc]⟩

private theorem trunc_D_isAddTorsionFree (V : Setup P R) (n : ℕ) :
    IsAddTorsionFree (trunc V.D n) := by
  refine ⟨fun m hm a b _ hab => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk (level (parameter V.D) n) x =
    Ideal.Quotient.mk (level (parameter V.D) n) y
  rw [Ideal.Quotient.eq]
  apply natCast_mul_mem_level_D V n m hm (x - y)
  have h0 : Ideal.Quotient.mk (level (parameter V.D) n) ((m : V.D) * (x - y)) = 0 := by
    rw [map_mul, map_natCast, map_sub, mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact sub_eq_zero.mpr hab
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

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

private theorem empty_factor_coeff_general (V : Setup P R) (hempty : V.indices = ∅) (p : Nat.Primes) :
    Function.Bijective (algebraMap P (V.E p)) := by
  have : IsEmpty V.indices := empty_isEmpty V hempty
  let := V.freeDelta p
  have hrel : V.relations p = ⊥ := by
    rw [Setup.relations]
    dsimp only
    rw [Set.range_eq_empty, Ideal.span_empty]
  have hδ : V.deltaRelations p = ⊥ := by
    rw [Setup.deltaRelations, hrel, TauCeti.DeltaRing.deltaStabilization_bot]
  let e : V.E p ≃ₐ[P] P := (Ideal.quotientEquivAlgOfEq P hδ).trans
    ((AlgEquiv.quotientBot P _).trans (MvPolynomial.isEmptyAlgEquiv P (V.indices × ℕ)))
  exact e.symm.bijective

private theorem empty_tensor_coeff_general (V : Setup P R) (hempty : V.indices = ∅) :
    Function.Bijective (algebraMap P V.B) := by
  let F (p : Nat.Primes) := CommAlgCat.of P (V.E p)
  let e (p : Nat.Primes) := AlgEquiv.ofBijective (Algebra.ofId P (V.E p))
    (empty_factor_coeff_general V hempty p)
  let r := Sigma.desc (f := F) (fun p => CommAlgCat.ofHom (e p).symm.toAlgHom)
  let i : CommAlgCat.of P P ⟶ ∐ F := CommAlgCat.ofHom (Algebra.ofId P (∐ F : CommAlgCat P))
  have he : r ≫ i = 𝟙 (∐ F) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    change Sigma.ι F p ≫ r ≫ i = Sigma.ι F p ≫ 𝟙 (∐ F)
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change algebraMap P (∐ F : CommAlgCat P) ((e p).symm x) = (Sigma.ι F p).hom x
    rw [← (Sigma.ι F p).hom.commutes]
    exact congrArg (Sigma.ι F p).hom ((e p).apply_symm_apply x)
  have hl : Function.LeftInverse r.hom (algebraMap P V.B) := by
    intro x
    exact (r.hom.commutes x).trans (Algebra.algebraMap_self_apply x)
  have hr : Function.RightInverse r.hom (algebraMap P V.B) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he)
  exact ⟨hl.injective, hr.surjective⟩

private theorem completion_equiv_of_algEquiv {T T' : CommAlgCat.{u} P} (e : T ≃ₐ[P] T') :
    ∃ E : completed T ≃ₐ[P] completed T',
      ∀ x : T, E (toCompletion T x) = toCompletion T' (e x) := by
  let I : Ideal T := Ideal.span {parameter T}
  let I' : Ideal T' := Ideal.span {parameter T'}
  let fwdM (n : ℕ) : completed T →ₐ[P] (T' ⧸ I' ^ n) :=
    (truncMap e.toAlgHom n).comp ((AdicCompletion.evalₐ I n).restrictScalars P)
  have hfwd_compat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn : I' ^ n ≤ I' ^ m)).comp (fwdM n) =
        fwdM m := by
    apply AlgHom.ext
    intro x
    change Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn : I' ^ n ≤ I' ^ m)
        (truncMap e.toAlgHom n (AdicCompletion.evalₐ I n x)) =
      truncMap e.toAlgHom m (AdicCompletion.evalₐ I m x)
    rw [← completion_eval_factor I hmn x]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    rw [← ha]
    rfl
  let fwd : completed T →ₐ[P] completed T' := AdicCompletion.liftAlgHom I' fwdM hfwd_compat
  let bwdM (n : ℕ) : completed T' →ₐ[P] (T ⧸ I ^ n) :=
    (truncMap e.symm.toAlgHom n).comp ((AdicCompletion.evalₐ I' n).restrictScalars P)
  have hbwd_compat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn : I ^ n ≤ I ^ m)).comp (bwdM n) =
        bwdM m := by
    apply AlgHom.ext
    intro x
    change Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn : I ^ n ≤ I ^ m)
        (truncMap e.symm.toAlgHom n (AdicCompletion.evalₐ I' n x)) =
      truncMap e.symm.toAlgHom m (AdicCompletion.evalₐ I' m x)
    rw [← completion_eval_factor I' hmn x]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I' n x)
    rw [← ha]
    rfl
  let bwd : completed T' →ₐ[P] completed T := AdicCompletion.liftAlgHom I bwdM hbwd_compat
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    let x' : AdicCompletion I T := x
    change (bwd (fwd x) : AdicCompletion I T) = x'
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ I n (bwd (fwd x)) = AdicCompletion.evalₐ I n x
    have h1 : AdicCompletion.evalₐ I n (bwd (fwd x)) =
        truncMap e.symm.toAlgHom n (AdicCompletion.evalₐ I' n (fwd x)) :=
      AdicCompletion.evalₐ_liftAlgHom I bwdM hbwd_compat n (fwd x)
    have h2 : AdicCompletion.evalₐ I' n (fwd x) =
        truncMap e.toAlgHom n (AdicCompletion.evalₐ I n x) :=
      AdicCompletion.evalₐ_liftAlgHom I' fwdM hfwd_compat n x
    rw [h1, h2]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    rw [← ha]
    change Ideal.Quotient.mk (I ^ n) (e.symm (e a)) = Ideal.Quotient.mk (I ^ n) a
    rw [e.symm_apply_apply]
  have hright : Function.RightInverse bwd fwd := by
    intro x
    let x' : AdicCompletion I' T' := x
    change (fwd (bwd x) : AdicCompletion I' T') = x'
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ I' n (fwd (bwd x)) = AdicCompletion.evalₐ I' n x
    have h1 : AdicCompletion.evalₐ I' n (fwd (bwd x)) =
        truncMap e.toAlgHom n (AdicCompletion.evalₐ I n (bwd x)) :=
      AdicCompletion.evalₐ_liftAlgHom I' fwdM hfwd_compat n (bwd x)
    have h2 : AdicCompletion.evalₐ I n (bwd x) =
        truncMap e.symm.toAlgHom n (AdicCompletion.evalₐ I' n x) :=
      AdicCompletion.evalₐ_liftAlgHom I bwdM hbwd_compat n x
    rw [h1, h2]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I' n x)
    rw [← ha]
    change Ideal.Quotient.mk (I' ^ n) (e (e.symm a)) = Ideal.Quotient.mk (I' ^ n) a
    rw [e.apply_symm_apply]
  refine ⟨AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hright) (AlgHom.ext hleft), fun a => ?_⟩
  change (fwd (toCompletion T a) : AdicCompletion I' T') = (toCompletion T' (e a) : AdicCompletion I' T')
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ I' n (fwd (toCompletion T a)) =
    AdicCompletion.evalₐ I' n (toCompletion T' (e a))
  have h1 : AdicCompletion.evalₐ I' n (fwd (toCompletion T a)) =
      truncMap e.toAlgHom n (AdicCompletion.evalₐ I n (toCompletion T a)) :=
    AdicCompletion.evalₐ_liftAlgHom I' fwdM hfwd_compat n (toCompletion T a)
  have h2 : AdicCompletion.evalₐ I n (toCompletion T a) = Ideal.Quotient.mk (I ^ n) a :=
    AdicCompletion.evalₐ_of I n a
  have h3 : AdicCompletion.evalₐ I' n (toCompletion T' (e a)) = Ideal.Quotient.mk (I' ^ n) (e a) :=
    AdicCompletion.evalₐ_of I' n (e a)
  rw [h1, h2, h3]
  rfl

private theorem eval_at_one_h : Polynomial.evalRingHom (1 : ℤ) h = 0 := by
  simp only [h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_one, sub_self]

private theorem h_sq_not_mem : h ∉ Ideal.span {h ^ 2} := by
  intro hh
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hh
  have hn : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hunit : (1 : S) = h * b :=
    mul_left_cancel₀ hn (by rw [mul_one, ← mul_assoc, ← pow_two, ← hb])
  have hz := congrArg (Polynomial.evalRingHom (1 : ℤ)) hunit
  simp only [map_one, map_mul, eval_at_one_h, zero_mul, one_ne_zero] at hz

private theorem one_not_mem_span_h : (1 : S) ∉ Ideal.span {h} := by
  intro hh
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hh
  have hz := congrArg (Polynomial.evalRingHom (1 : ℤ)) hb
  simp only [map_one, map_mul, eval_at_one_h, zero_mul, one_ne_zero] at hz

end EmptyHelpers

/-- Paper: ADII Example 4.1.1, p. 8. The classical envelope of the empty list is P₀
via its coefficient map, and its distinguished divided power ideal is zero. -/
theorem empty_classical_envelope (V : Setup P R) (hempty : V.indices = ∅) :
    Function.Bijective V.toPresentation.specialEnvelope.algebraMap.toRingHom ∧
      V.toPresentation.specialEnvelope.object.ideal = ⊥ := by
  let P₀ := trunc (CommAlgCat.of P P) 1
  let A₀ := Crystalline.botDPRing P₀
  let E := V.toPresentation.specialEnvelope
  have hJ : V.toPresentation.J = ⊥ := empty_J_eq_bot V hempty
  have hJ0 : V.toPresentation.J.map (algebraMap P P₀) = ⊥ := by
    rw [hJ, Ideal.map_bot]
  have hid_dp : A₀.dividedPowers.IsDPMorphism A₀.dividedPowers (RingHom.id P₀) :=
    isDPMorphism_of_bot (RingHom.id P₀) rfl
  let a := DividedPowers.DPMorphism.mk' hid_dp
  have hb : (V.toPresentation.J.map (algebraMap P P₀)).map (RingHom.id P₀) ≤ A₀.ideal := by
    rw [hJ0, Ideal.map_bot]
    exact bot_le
  let t : Crystalline.IdealPair.HomOver
      (Crystalline.IdealPair.Hom.ofRingHom (RingHom.id P₀)
        (show A₀.ideal.map (RingHom.id P₀) ≤ V.toPresentation.J.map (algebraMap P P₀) from
          (Ideal.map_bot (f := RingHom.id P₀)).le.trans bot_le))
      (Crystalline.IdealPair.Hom.ofDPMorphism a) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom (RingHom.id P₀) hb,
      Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv A₀ a).symm t
  let g : E.object →+* A₀ := q.val.toRingHom
  have hg_dp : E.object.dividedPowers.IsDPMorphism A₀.dividedPowers g := q.val.isDPMorphism
  have hg_comp : g.comp E.algebraMap.toRingHom = RingHom.id P₀ := by
    have h := congrArg Subtype.val ((E.homEquiv A₀ a).apply_symm_apply t)
    rw [E.homEquiv_apply] at h
    exact congrArg Crystalline.IdealPair.Hom.toRingHom h
  have halg_dp : A₀.dividedPowers.IsDPMorphism E.object.dividedPowers E.algebraMap.toRingHom :=
    isDPMorphism_of_bot E.algebraMap.toRingHom rfl
  have hcomp_dp : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers
      (E.algebraMap.toRingHom.comp g) :=
    ⟨by rw [← Ideal.map_map]; exact (Ideal.map_mono hg_dp.1).trans halg_dp.1,
     fun {n x} hx => by
       change E.object.dividedPowers.dpow n (E.algebraMap.toRingHom (g x)) =
         E.algebraMap.toRingHom (g (E.object.dividedPowers.dpow n x))
       have h1 : A₀.dividedPowers.dpow n (g x) = g (E.object.dividedPowers.dpow n x) :=
         hg_dp.2 x hx
       have h2 : E.object.dividedPowers.dpow n (E.algebraMap.toRingHom (g x)) =
           E.algebraMap.toRingHom (A₀.dividedPowers.dpow n (g x)) :=
         halg_dp.2 (g x) (hg_dp.1 (Ideal.mem_map_of_mem g hx))
       exact h2.trans (congrArg E.algebraMap.toRingHom h1)⟩
  have hidE_dp : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers
      (RingHom.id E.object) :=
    ⟨by rw [Ideal.map_id], fun {_ _} _ => rfl⟩
  have hcomp_eq : E.algebraMap.toRingHom.comp g = RingHom.id E.object := by
    have hbase : (E.algebraMap.toRingHom.comp g).comp E.algebraMap.toRingHom =
        (RingHom.id E.object).comp E.algebraMap.toRingHom := by
      apply RingHom.ext
      intro y
      change E.algebraMap.toRingHom (g (E.algebraMap.toRingHom y)) = E.algebraMap.toRingHom y
      exact congrArg E.algebraMap.toRingHom (DFunLike.congr_fun hg_comp y)
    have hstruct : (E.algebraMap.toRingHom.comp g).comp E.structureMap.toRingHom =
        (RingHom.id E.object).comp E.structureMap.toRingHom := by
      rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hbase]
    refine congrArg DividedPowers.DPMorphism.toRingHom
      (Crystalline.envelopeHom_ext E E.object (.mk' hcomp_dp) (.mk' hidE_dp) ?_ hbase)
    apply DividedPowers.DPMorphism.ext
    funext x
    exact DFunLike.congr_fun hstruct x
  have hleft : Function.LeftInverse g E.algebraMap.toRingHom := fun x =>
    DFunLike.congr_fun hg_comp x
  have hright : Function.RightInverse g E.algebraMap.toRingHom := fun x =>
    DFunLike.congr_fun hcomp_eq x
  refine ⟨⟨hleft.injective, hright.surjective⟩, eq_bot_iff.mpr fun x hx => ?_⟩
  have hgx : g x ∈ A₀.ideal := hg_dp.1 (Ideal.mem_map_of_mem g hx)
  have hgx0 : g x = 0 := Ideal.mem_bot.mp hgx
  have hx0 : x = E.algebraMap.toRingHom (g x) := (hright x).symm
  rw [hx0, hgx0, map_zero]
  exact Ideal.zero_mem ⊥

/-- Paper: ADII Example 4.1.1, p. 8. Without equations rational order r on D is hʳD. -/
theorem empty_order (V : Setup P R) (hempty : V.indices = ∅) (r : ℕ) :
    (OrderRing.onD V).F r = level (parameter V.D) r := by
  cases r with
  | zero =>
      rw [OrderRing.F, level, pow_zero, Ideal.one_eq_top]
  | succ k =>
      have hJ : V.toPresentation.J = ⊥ := empty_J_eq_bot V hempty
      have ha : V.toPresentation.a ^ (k + 1) = level (algebraMap S P h) (k + 1) := by
        rw [Presentation.a, hJ, bot_sup_eq, level]
      have : IsAddTorsionFree (trunc V.D (k + 1)) := trunc_D_isAddTorsionFree V (k + 1)
      have hinj_inc : Function.Injective
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := trunc V.D (k + 1))) :=
        rational_includeRight_injective (trunc V.D (k + 1))
      let q : trunc (CommAlgCat.of P P) (k + 1) →+* P ⧸ V.toPresentation.a ^ (k + 1) :=
        Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right (k + 1))
      have hq_bij : Function.Bijective q := by
        have hqe : q = (Ideal.quotEquivOfEq ha.symm).toRingHom := by
          ext x
          rfl
        rw [hqe]
        exact (Ideal.quotEquivOfEq ha.symm).bijective
      let qEquiv : trunc (CommAlgCat.of P P) (k + 1) ≃+* P ⧸ V.toPresentation.a ^ (k + 1) :=
        RingEquiv.ofBijective q hq_bij
      have hrq_inj : Function.Injective (rationalMap q) := by
        have hcomp : (rationalMap qEquiv.symm.toRingHom).comp (rationalMap q) = AlgHom.id ℚ _ := by
          apply Algebra.TensorProduct.ext'
          intro a b
          rw [AlgHom.comp_apply, AlgHom.id_apply, rationalMap, rationalMap,
            Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
            AlgHom.id_apply, AlgHom.id_apply]
          exact congrArg (a ⊗ₜ[ℤ] ·) (qEquiv.symm_apply_apply b)
        intro x y hxy
        have := congrArg (rationalMap qEquiv.symm.toRingHom) hxy
        simpa only [← AlgHom.comp_apply, hcomp, AlgHom.id_apply] using this
      let e := AlgEquiv.ofBijective _ (rational_trunc V k)
      ext x
      change (rationalMap q) (e.symm (Algebra.TensorProduct.includeRight (reduction V.D (k + 1) x))) = 0 ↔ _
      rw [map_eq_zero_iff _ hrq_inj, map_eq_zero_iff _ e.symm.injective,
        map_eq_zero_iff _ hinj_inc]
      change Ideal.Quotient.mk (level (parameter V.D) (k + 1)) x = 0 ↔ _
      exact Ideal.Quotient.eq_zero_iff_mem

-- TODO(paper-gap): Example 4.1.1 gives r ≥ m after discussing G; (4.1.1) displays H.

/-- Paper: ADII Example 4.1.1, p. 8. The mixed G-quotients stabilize at r ≥ m.
For the H-quotients in (4.1.1) the refinement in the proof gives stabilization
when m ≤ ⌈r/3⌉. See the H-reading of the printed bound in Sec4_Printed. -/
theorem empty_stable_precisions (V : Setup P R) (hempty : V.indices = ∅) (m r : ℕ) :
    (m ≤ r → (OrderRing.onB V).G r ≤ level (parameter V.B) m) ∧
      (m ≤ r ⌈/⌉ 3 → (OrderRing.onB V).mixedIdeal (m,r) = level (parameter V.B) m) := by
  have hFB (n : ℕ) : (OrderRing.onB V).F n = level (parameter V.B) n := by
    have hF : (OrderRing.onB V).F n = ((OrderRing.onD V).F n).comap (toCompletion V.B).toRingHom :=
      completionPair_F_comap (CompletionPair.regular V) n
    rw [hF, empty_order V hempty n]
    ext b
    change toCompletion V.B b ∈ level (parameter (completed V.B)) n ↔ b ∈ level (parameter V.B) n
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    change truncMap (toCompletion V.B) n (reduction V.B n b) = 0 ↔ reduction V.B n b = 0
    exact map_eq_zero_iff _ (completion_trunc_bijective V.B n).injective
  have hG (k : ℕ) (hmk : m ≤ k) : (OrderRing.onB V).G k ≤ level (parameter V.B) m := by
    cases k with
    | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
        rw [hm0, level, pow_zero, Ideal.one_eq_top]
        exact le_top
    | succ j =>
        intro b hb
        obtain ⟨f, hf, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
        rw [hFB (j + 1)] at hf
        exact Ideal.pow_le_pow_right hmk ((level _ (j + 1)).mul_mem_left _ hf)
  refine ⟨hG r, fun hm => ?_⟩
  exact sup_eq_left.mpr (((OrderRing.onB V).H_le_G r).trans (hG (r ⌈/⌉ 3) hm))

/-- Paper: ADII Example 4.1.1, p. 8. With no equations, the canonical map from the
h-adic completion of P to the q-PD adic completion is an isomorphism over P. -/
theorem empty_ccD (V : Setup P R) (hempty : V.indices = ∅) :
    ∃! e : completed (CommAlgCat.of P P) ≃ₐ[P] V.ccD,
      ∀ a : P, e (toCompletion (CommAlgCat.of P P) a) =
        (OrderRing.onD V).HSystem.of (algebraMap P V.D a) := by
  let X := OrderRing.onB V
  let Y := OrderRing.onD V
  let c := CompletionPair.regular V
  let eB : CommAlgCat.of P P ≃ₐ[P] V.B :=
    AlgEquiv.ofBijective (Algebra.ofId P V.B) (empty_tensor_coeff_general V hempty)
  obtain ⟨eComp, heComp⟩ := completion_equiv_of_algEquiv eB
  let IB : Ideal V.B := Ideal.span {parameter V.B}
  have hstab (m r : ℕ) (hm : m ≤ r ⌈/⌉ 3) : X.mixedIdeal (m, r) = IB ^ m :=
    (empty_stable_precisions V hempty m r).2 hm
  have h3m (m : ℕ) : m ≤ (3 * m) ⌈/⌉ 3 := by
    have : 3 * m ≤ 3 * ((3 * m) ⌈/⌉ 3) :=
      (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mp le_rfl
    omega
  let fac (i : ℕ × ℕ) : (V.B ⧸ IB ^ i.1) →+* (V.B ⧸ X.mixedIdeal i) :=
    Ideal.Quotient.factor (show IB ^ i.1 ≤ X.mixedIdeal i from le_sup_left)
  let fwdM : completed V.B →ₐ[P] X.mixedLimit :=
    { toFun := fun x => ⟨fun i => fac i (AdicCompletion.evalₐ IB i.1 x), by
        intro i j hij
        dsimp only
        rw [← completion_eval_factor IB hij.1 x]
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ IB j.1 x)
        rw [← hb]
        rfl⟩
      map_one' := Subtype.ext (funext fun _ => rfl)
      map_mul' := fun x y => Subtype.ext (funext fun i =>
        (congrArg (fac i) (map_mul (AdicCompletion.evalₐ IB i.1) x y)).trans (map_mul (fac i) _ _))
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun x y => Subtype.ext (funext fun i =>
        (congrArg (fac i) (map_add (AdicCompletion.evalₐ IB i.1) x y)).trans (map_add (fac i) _ _))
      commutes' := fun p => Subtype.ext (funext fun i => by
        have hev : AdicCompletion.evalₐ IB i.1 (toCompletion V.B (algebraMap P V.B p)) =
            Ideal.Quotient.mk (IB ^ i.1) (algebraMap P V.B p) :=
          AdicCompletion.evalₐ_of IB i.1 (algebraMap P V.B p)
        change fac i (AdicCompletion.evalₐ IB i.1 (toCompletion V.B (algebraMap P V.B p))) = _
        rw [hev]
        rfl) }
  let bwdSlice (m : ℕ) : X.mixedLimit →ₐ[P] (V.B ⧸ IB ^ m) :=
    { (Ideal.quotEquivOfEq (hstab m (3 * m) (h3m m))).toRingHom.comp
        ((Pi.evalRingHom (fun i : ℕ × ℕ => V.B ⧸ X.mixedIdeal i) (m, 3 * m)).comp
          X.mixedLimit.toSubring.subtype) with
      commutes' := fun _ => rfl }
  have hbwd_compat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn : IB ^ n ≤ IB ^ m)).comp (bwdSlice n) =
        bwdSlice m := by
    apply AlgHom.ext
    intro z
    have hcomp := z.property (m, 3 * m) (n, 3 * n) ⟨hmn, Nat.mul_le_mul_left 3 hmn⟩
    change Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hmn : IB ^ n ≤ IB ^ m)
        (Ideal.quotEquivOfEq (hstab n (3 * n) (h3m n)) (z.val (n, 3 * n))) =
      Ideal.quotEquivOfEq (hstab m (3 * m) (h3m m)) (z.val (m, 3 * m))
    rw [← hcomp]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val (n, 3 * n))
    rw [← hb]
    rfl
  let bwdM : X.mixedLimit →ₐ[P] completed V.B := AdicCompletion.liftAlgHom IB bwdSlice hbwd_compat
  have hleftM : Function.LeftInverse bwdM fwdM := by
    intro x
    let x' : AdicCompletion IB V.B := x
    change (bwdM (fwdM x) : AdicCompletion IB V.B) = x'
    apply AdicCompletion.ext_evalₐ
    intro m
    change AdicCompletion.evalₐ IB m (bwdM (fwdM x)) = AdicCompletion.evalₐ IB m x
    have h1 : AdicCompletion.evalₐ IB m (bwdM (fwdM x)) = bwdSlice m (fwdM x) :=
      AdicCompletion.evalₐ_liftAlgHom IB bwdSlice hbwd_compat m (fwdM x)
    rw [h1]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ IB m x)
    change Ideal.quotEquivOfEq (hstab m (3 * m) (h3m m))
      (Ideal.Quotient.factor (show IB ^ m ≤ X.mixedIdeal (m, 3 * m) from le_sup_left)
        (AdicCompletion.evalₐ IB m x)) = AdicCompletion.evalₐ IB m x
    rw [← hb]
    rfl
  have hrightM : Function.RightInverse bwdM fwdM := by
    intro z
    apply Subtype.ext
    funext i
    let N : ℕ := max (3 * i.1) i.2
    have hN : i.1 ≤ N ⌈/⌉ 3 := by
      have : 3 * i.1 ≤ 3 * (N ⌈/⌉ 3) := by
        have h1 : N ≤ 3 * (N ⌈/⌉ 3) :=
          (ceilDiv_le_iff_le_mul (by decide : (0 : ℕ) < 3)).mp le_rfl
        omega
      omega
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val (i.1, N))
    have hzi : z.val i = Ideal.Quotient.mk (X.mixedIdeal i) b := by
      have hc := z.property i (i.1, N) ⟨le_rfl, le_max_right _ _⟩
      rw [← hc, ← hb]
      rfl
    have hz3 : z.val (i.1, 3 * i.1) = Ideal.Quotient.mk (X.mixedIdeal (i.1, 3 * i.1)) b := by
      have hc := z.property (i.1, 3 * i.1) (i.1, N) ⟨le_rfl, le_max_left _ _⟩
      rw [← hc, ← hb]
      rfl
    have hev : AdicCompletion.evalₐ IB i.1 (bwdM z) = Ideal.Quotient.mk (IB ^ i.1) b := by
      have h1 : AdicCompletion.evalₐ IB i.1 (bwdM z) = bwdSlice i.1 z :=
        AdicCompletion.evalₐ_liftAlgHom IB bwdSlice hbwd_compat i.1 z
      rw [h1]
      change Ideal.quotEquivOfEq (hstab i.1 (3 * i.1) (h3m i.1)) (z.val (i.1, 3 * i.1)) = _
      rw [hz3]
      rfl
    change Ideal.Quotient.factor _ (AdicCompletion.evalₐ IB i.1 (bwdM z)) = z.val i
    rw [hev, hzi]
    rfl
  let eMix : completed V.B ≃ₐ[P] X.mixedLimit :=
    AlgEquiv.ofAlgHom fwdM bwdM (AlgHom.ext hrightM) (AlgHom.ext hleftM)
  let e : completed (CommAlgCat.of P P) ≃ₐ[P] V.ccD :=
    eComp.trans (eMix.trans c.mixedEquiv.symm)
  have he_spec (a : P) :
      e (toCompletion (CommAlgCat.of P P) a) = Y.HSystem.of (algebraMap P V.D a) := by
    apply c.mixedEquiv.injective
    apply Subtype.ext
    funext i
    have h1 : c.mixedEquiv (e (toCompletion (CommAlgCat.of P P) a)) =
        eMix (toCompletion V.B (algebraMap P V.B a)) := by
      change c.mixedEquiv (c.mixedEquiv.symm (eMix (eComp (toCompletion (CommAlgCat.of P P) a)))) = _
      rw [AlgEquiv.apply_symm_apply, heComp a]
      rfl
    have h2 : (eMix (toCompletion V.B (algebraMap P V.B a))).val i =
        Ideal.Quotient.mk (X.mixedIdeal i) (algebraMap P V.B a) := by
      have hev : AdicCompletion.evalₐ IB i.1 (toCompletion V.B (algebraMap P V.B a)) =
          Ideal.Quotient.mk (IB ^ i.1) (algebraMap P V.B a) :=
        AdicCompletion.evalₐ_of IB i.1 (algebraMap P V.B a)
      change Ideal.Quotient.factor (show IB ^ i.1 ≤ X.mixedIdeal i from le_sup_left)
          (AdicCompletion.evalₐ IB i.1 (toCompletion V.B (algebraMap P V.B a))) = _
      rw [hev]
      rfl
    have h3 : (c.mixedEquiv (Y.HSystem.of (algebraMap P V.D a))).val i =
        Ideal.Quotient.mk (X.mixedIdeal i) (algebraMap P V.B a) := by
      refine (c.exists_mixedEquiv.choose_spec (Y.HSystem.of (algebraMap P V.D a)) i
        (algebraMap P V.B a)).mpr ?_
      change Ideal.Quotient.mk (Y.mixedIdeal i) (algebraMap P V.D a) =
        Ideal.Quotient.mk (Y.mixedIdeal i) (toCompletion V.B (algebraMap P V.B a))
      rw [(toCompletion V.B).commutes]
      rfl
    rw [h1, h2, h3]
  refine ⟨e, he_spec, fun e' he' => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply c.mixedEquiv.injective
  apply Subtype.ext
  funext i
  let IP : Ideal P := Ideal.span {parameter (CommAlgCat.of P P)}
  let x' : AdicCompletion IP P := x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ IP i.1 x')
  have hdiff : x - toCompletion (CommAlgCat.of P P) a ∈
      level (parameter (completed (CommAlgCat.of P P))) i.1 := by
    refine (eval_eq_zero_iff (CommAlgCat.of P P) i.1 _).mp ?_
    change AdicCompletion.evalₐ IP i.1 (x' - AdicCompletion.of IP P a) = 0
    rw [map_sub, ← ha, AdicCompletion.evalₐ_of, sub_self]
  rw [level, Ideal.span_singleton_pow] at hdiff
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hdiff
  have hmod (f : completed (CommAlgCat.of P P) →ₐ[P] X.mixedLimit) :
      (f x).val i = (f (toCompletion (CommAlgCat.of P P) a)).val i := by
    have hsub : x = toCompletion (CommAlgCat.of P P) a +
        parameter (completed (CommAlgCat.of P P)) ^ i.1 * y := by
      rw [← hy]; ring
    have hparam : (f (parameter (completed (CommAlgCat.of P P)) ^ i.1)).val i = 0 := by
      have hp : parameter (completed (CommAlgCat.of P P)) ^ i.1 =
          algebraMap P (completed (CommAlgCat.of P P)) (algebraMap S P h ^ i.1) := by
        rw [map_pow, parameter]
      rw [hp, f.commutes]
      change Ideal.Quotient.mk (X.mixedIdeal i) (algebraMap P V.B (algebraMap S P h ^ i.1)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact Submodule.mem_sup_left (by
        rw [level, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton_self _)
    conv_lhs => rw [hsub, map_add, map_mul]
    change (f (toCompletion (CommAlgCat.of P P) a)).val i +
        (f (parameter (completed (CommAlgCat.of P P)) ^ i.1)).val i * (f y).val i = _
    rw [hparam, zero_mul, add_zero]
  have hm1 : (c.mixedEquiv (e' x)).val i =
      (c.mixedEquiv (e' (toCompletion (CommAlgCat.of P P) a))).val i :=
    hmod (c.mixedEquiv.toAlgHom.comp e'.toAlgHom)
  have hm2 : (c.mixedEquiv (e x)).val i =
      (c.mixedEquiv (e (toCompletion (CommAlgCat.of P P) a))).val i :=
    hmod (c.mixedEquiv.toAlgHom.comp e.toAlgHom)
  rw [hm1, hm2, he' a, he_spec a]

/-- Paper: ADII Example 4.1.1, p. 8. For the empty identity presentation over ℤ[q],
h survives both completions and one survives the simultaneous quotient at (2,2). -/
theorem empty_completion_witness :
    ∃ V : Setup S S, V.indices = ∅ ∧ V.ε = AlgHom.id S S ∧
      parameter V.ccD ≠ 0 ∧ (1 : V.B ⧸ (OrderRing.onB V).mixedIdeal (2, 2)) ≠ 0 ∧
      (OrderRing.onD V).GSystem.of (parameter V.D) ≠ 0 ∧
      (CompletionPair.regular V).mixedEquiv (parameter V.ccD) ≠ 0 ∧
      (OrderRing.onB V).iteratedEquiv ((CompletionPair.regular V).mixedEquiv (parameter V.ccD)) ≠ 0 ∧
      V.completedMap V (PresentationMap.id _ _) (parameter V.ccD) = parameter V.ccD ∧
      ∃ poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] S),
        parameter (V.toPresentation.localCcD poly) ≠ 0 ∧
        V.toPresentation.localCompletedMap V.toPresentation poly poly (PresentationMap.id _ _)
          (parameter (V.toPresentation.localCcD poly)) = parameter (V.toPresentation.localCcD poly) := by
  obtain ⟨V, hempty, hε, _, hBbij, _, _⟩ := empty_envelope_witness
  let eB : S ≃ₐ[S] V.B := AlgEquiv.ofBijective (Algebra.ofId S V.B) hBbij
  have hparam_coord :
      ((CompletionPair.regular V).mixedEquiv (parameter V.ccD)).val (2, 6) =
        Ideal.Quotient.mk ((OrderRing.onB V).mixedIdeal (2, 6)) (parameter V.B) := by
    refine ((CompletionPair.regular V).exists_mixedEquiv.choose_spec (parameter V.ccD) (2, 6)
      (parameter V.B)).mpr ?_
    change Ideal.Quotient.mk ((OrderRing.onD V).mixedIdeal (2, 6)) (parameter V.D) =
      Ideal.Quotient.mk ((OrderRing.onD V).mixedIdeal (2, 6)) (toCompletion V.B (parameter V.B))
    rw [show toCompletion V.B (parameter V.B) = parameter V.D from (toCompletion V.B).commutes _]
  have hmixed_nz : (CompletionPair.regular V).mixedEquiv (parameter V.ccD) ≠ 0 := by
    intro h0
    have hc : ((CompletionPair.regular V).mixedEquiv (parameter V.ccD)).val (2, 6) = 0 :=
      congrArg (fun t : (OrderRing.onB V).mixedLimit => t.val (2, 6)) h0
    rw [hparam_coord, Ideal.Quotient.eq_zero_iff_mem] at hc
    have hstab : (OrderRing.onB V).mixedIdeal (2, 6) = level (parameter V.B) 2 :=
      (empty_stable_precisions V hempty 2 6).2 (by decide)
    rw [hstab, level, Ideal.span_singleton_pow] at hc
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hc
    have hbS : h = h ^ 2 * eB.symm b := by
      have := congrArg eB.symm hb
      have hpar : eB.symm (parameter V.B) = h := by
        change eB.symm (eB h) = h
        exact eB.symm_apply_apply h
      simpa only [map_mul, map_pow, hpar] using this
    exact h_sq_not_mem (Ideal.mem_span_singleton.mpr ⟨eB.symm b, hbS⟩)
  have hccD_nz : parameter V.ccD ≠ 0 :=
    fun h0 => hmixed_nz ((congrArg (CompletionPair.regular V).mixedEquiv h0).trans (map_zero _))
  have hiter_nz : (OrderRing.onB V).iteratedEquiv
      ((CompletionPair.regular V).mixedEquiv (parameter V.ccD)) ≠ 0 :=
    fun h0 => hmixed_nz ((OrderRing.onB V).iteratedEquiv.injective (h0.trans (map_zero _).symm))
  have hG_nz : (OrderRing.onD V).GSystem.of (parameter V.D) ≠ 0 := by
    intro h0
    have h1 : (OrderRing.onD V).GHEquiv ((OrderRing.onD V).GSystem.of (parameter V.D)) =
        parameter V.ccD := Subtype.ext (funext fun _ => rfl)
    rw [h0, map_zero] at h1
    exact hccD_nz h1.symm
  have h22_nz : (1 : V.B ⧸ (OrderRing.onB V).mixedIdeal (2, 2)) ≠ 0 := by
    intro h0
    have h1 : (1 : V.B) ∈ (OrderRing.onB V).mixedIdeal (2, 2) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hle : (OrderRing.onB V).mixedIdeal (2, 2) ≤ level (parameter V.B) 1 := by
      refine sup_le (Ideal.pow_le_pow_right (by decide)) ?_
      exact ((OrderRing.onB V).H_le_G 2).trans
        ((empty_stable_precisions V hempty 1 (2 ⌈/⌉ 3)).1 (by decide))
    have h1' : (1 : V.B) ∈ Ideal.span {parameter V.B} := by
      have := hle h1
      rwa [level, pow_one] at this
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h1'
    have hbS : (1 : S) = h * eB.symm b := by
      have := congrArg eB.symm hb
      have hpar : eB.symm (parameter V.B) = h := by
        change eB.symm (eB h) = h
        exact eB.symm_apply_apply h
      simpa only [map_one, map_mul, hpar] using this
    exact one_not_mem_span_h (Ideal.mem_span_singleton.mpr ⟨eB.symm b, hbS⟩)
  have hmap_ccD : V.completedMap V (PresentationMap.id _ _) (parameter V.ccD) = parameter V.ccD := by
    apply Subtype.ext
    funext n
    change Ideal.Quotient.mk ((OrderRing.onD V).H n)
        (V.map V (PresentationMap.id _ _) (parameter V.D)) =
      Ideal.Quotient.mk ((OrderRing.onD V).H n) (parameter V.D)
    rw [Setup.map_parameter]
  let poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] S) :=
    ⟨0, ⟨MvPolynomial.isEmptyAlgEquiv S (Fin 0)⟩⟩
  have hmap_local : V.toPresentation.localCompletedMap V.toPresentation poly poly
      (PresentationMap.id _ _) (parameter (V.toPresentation.localCcD poly)) =
      parameter (V.toPresentation.localCcD poly) := by
    apply Subtype.ext
    funext n
    change Ideal.Quotient.mk ((OrderRing.localD V.toPresentation poly).H n)
        ((PresentationMap.id _ _).completedMap
          (parameter (completed (V.toAmbient.Bf V.toPresentation.J)))) =
      Ideal.Quotient.mk ((OrderRing.localD V.toPresentation poly).H n)
        (parameter (completed (V.toAmbient.Bf V.toPresentation.J)))
    rw [PresentationMap.completedMap_parameter]
  have hlocal_nz : parameter (V.toPresentation.localCcD poly) ≠ 0 := by
    have hg : ∀ n, (OrderRing.localD V.toPresentation poly).H n ≤
        ((OrderRing.onD V).H n).comap V.fractionEquiv.symm.toRingHom := by
      intro n
      refine OrderRing.map_H (OrderRing.localD V.toPresentation poly) (OrderRing.onD V)
        (PresentationMap.id V.toAmbient V.toPresentation.J) V.fractionEquiv.symm.toRingHom ?_ ?_ n
      · apply RingHom.ext
        intro x
        change V.fractionEquiv.symm (algebraMap S (completed (V.toAmbient.Bf V.toPresentation.J)) x) =
          algebraMap S V.D ((PresentationMap.id V.toAmbient V.toPresentation.J).toRingHom x)
        have hid : (PresentationMap.id V.toAmbient V.toPresentation.J).toRingHom x = x := by
          change (TauCeti.PreLambdaHom.id V.toAmbient.lambda) x = x
          rw [TauCeti.PreLambdaHom.coe_id]
          rfl
        rw [hid]
        exact V.fractionEquiv.symm.commutes x
      · rw [completedMap_id, RingHom.id_comp]
        apply RingHom.ext
        intro x
        exact V.fractionEquiv.apply_symm_apply x
    let ψ : V.toPresentation.localCcD poly →+* V.ccD :=
      (OrderRing.localD V.toPresentation poly).mapHLimit (OrderRing.onD V)
        V.fractionEquiv.symm.toRingHom hg
    intro h0
    have hψ : ψ (parameter (V.toPresentation.localCcD poly)) = parameter V.ccD := by
      apply Subtype.ext
      funext n
      change Ideal.Quotient.mk ((OrderRing.onD V).H n)
          (V.fractionEquiv.symm (parameter (completed (V.toAmbient.Bf V.toPresentation.J)))) =
        Ideal.Quotient.mk ((OrderRing.onD V).H n) (parameter V.D)
      have hpar : V.fractionEquiv.symm
          (parameter (completed (V.toAmbient.Bf V.toPresentation.J))) = parameter V.D :=
        V.fractionEquiv.symm.commutes _
      rw [hpar]
    rw [h0, map_zero] at hψ
    exact hccD_nz hψ.symm
  exact ⟨V, hempty, hε, hccD_nz, h22_nz, hG_nz, hmixed_nz, hiter_nz, hmap_ccD,
    poly, hlocal_nz, hmap_local⟩

end Masullo.ADII
