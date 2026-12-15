module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.Algebra.Module.OppositeOfCommSemiring
public import StacksFrontier.Homology.DerivedComplete.CechReflection
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness
public import TauCeti.RingTheory.LambdaRing.Special
public import TauCeti.RingTheory.Prismatic.Prism
public import TauCeti.Algebra.Ring.QInteger
import Masullo.PartII.Chapter3.PrimeBase.PrimePrism_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, §1. Global prisms and their primewise completions. -/

public section
noncomputable section

namespace Masullo.ADIV

open CategoryTheory CategoryTheory.Limits TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v
variable {A : Type u} [CommRing A]

/-- Paper: ADIV §1.1, p. 3. Evaluate the integral quotient of the Newton polynomial minus
the first variable to the pth power at the exterior powers of x. -/
@[expose] def canonicalDelta (Λ : PreLambdaStructure A) (p : Nat.Primes) (x : A) : A :=
  MvPolynomial.aeval (fun i => Λ.lambda (i + 1) x)
    (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose

section

open MvPolynomial

local notation "U" => MvPolynomial (ℕ ⊕ ℕ) ℤ

private def deltaPolynomial {p : ℕ} (hp : p.Prime) : MvPolynomial ℕ ℤ :=
  (natCast_dvd_lambdaAdamsPoly_sub_X_pow hp).choose

private theorem mul_aeval_deltaPolynomial [Algebra ℤ A] {p : ℕ} (hp : p.Prime) (v : ℕ → A) :
    (p : A) * aeval v (deltaPolynomial hp) = aeval v (lambdaAdamsPoly p) - v 0 ^ p := by
  have h := congrArg (aeval v) (natCast_dvd_lambdaAdamsPoly_sub_X_pow hp).choose_spec
  simpa only [map_sub, map_pow, map_mul, map_natCast, aeval_X, deltaPolynomial] using h.symm

private def sumCoeffs (n : ℕ) : U :=
  ∑ a ∈ Finset.antidiagonal n,
    (if a.1 = 0 then 1 else X (Sum.inl (a.1 - 1))) *
      (if a.2 = 0 then 1 else X (Sum.inr (a.2 - 1)))

private theorem aeval_sumCoeffs (f : ℕ ⊕ ℕ → A) (x y : ℕ → A)
    (hx : ∀ n, aeval f (X (Sum.inl n) : U) = x (n + 1))
    (hy : ∀ n, aeval f (X (Sum.inr n) : U) = y (n + 1))
    (hx₀ : x 0 = 1) (hy₀ : y 0 = 1) (n : ℕ) :
    aeval f (sumCoeffs n) =
      ∑ a ∈ Finset.antidiagonal n, x a.1 * y a.2 := by
  rw [sumCoeffs, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  congr 1
  · cases a.1 <;> simp only [Nat.succ_ne_zero,
      Nat.succ_sub_one, ↓reduceIte, map_one, hx, hx₀]
  · cases a.2 <;> simp only [Nat.succ_ne_zero,
      Nat.succ_sub_one, ↓reduceIte, map_one, hy, hy₀]

private theorem deltaPolynomial_add {p : ℕ} (hp : p.Prime) :
    aeval (fun n => sumCoeffs (n + 1)) (deltaPolynomial hp) =
      rename Sum.inl (deltaPolynomial hp) + rename Sum.inr (deltaPolynomial hp) +
        DeltaRing.addCorrection p (X (Sum.inl 0) : U) (X (Sum.inr 0)) := by
  let : Fact p.Prime := ⟨hp⟩
  -- Cancel in the universal polynomial ring before specializing to rings with torsion.
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : U) ≠ 0)
  refine eq_of_forall_aeval_multiset_esymm_sumElim fun S _ s t => ?_
  simp only [map_mul, map_natCast, map_add, aeval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, DeltaRing.map_addCorrection, aeval_X, Sum.elim_inl, Sum.elim_inr]
  rw [comp_aeval_apply]
  have h (n : ℕ) :
      aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1)))
        (sumCoeffs n) = (s + t).esymm n := by
    rw [aeval_sumCoeffs _ s.esymm t.esymm (by simp) (by simp)
      (Multiset.esymm_zero _) (Multiset.esymm_zero _), Multiset.esymm_add]
  simp_rw [h]
  rw [mul_add, mul_add, DeltaRing.natCast_mul_addCorrection, mul_aeval_deltaPolynomial,
    mul_aeval_deltaPolynomial, mul_aeval_deltaPolynomial]
  simp only [aeval_lambdaAdamsPoly hp.ne_zero, Multiset.map_add, Multiset.sum_add,
    Nat.zero_add, Multiset.esymm_one]
  ring

private theorem deltaPolynomial_mul {p : ℕ} (hp : p.Prime) :
    aeval (fun n => lambdaProductPoly (n + 1)) (deltaPolynomial hp) =
      (X (Sum.inl 0) : U) ^ p * rename Sum.inr (deltaPolynomial hp) +
        (X (Sum.inr 0) : U) ^ p * rename Sum.inl (deltaPolynomial hp) +
        (p : U) * rename Sum.inl (deltaPolynomial hp) * rename Sum.inr (deltaPolynomial hp) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : U) ≠ 0)
  refine (mul_aeval_deltaPolynomial hp (fun n => lambdaProductPoly (n + 1))).trans ?_
  rw [aeval_lambdaProductPoly_lambdaAdamsPoly p, Nat.zero_add, lambdaProductPoly_one]
  have h (f : ℕ → ℕ ⊕ ℕ) :
      rename f (lambdaAdamsPoly p) = X (f 0) ^ p + (p : U) * rename f (deltaPolynomial hp) := by
    have he := congrArg (rename f)
      (natCast_dvd_lambdaAdamsPoly_sub_X_pow hp).choose_spec
    simp only [map_sub, map_pow, map_mul, map_natCast, rename_X] at he
    exact sub_eq_iff_eq_add'.mp he
  rw [h Sum.inl, h Sum.inr, mul_pow]
  ring

/-- Paper: ADIV §1.1, p. 3. The evaluated universal polynomial satisfies the p-derivation
identities of a δ-ring on any special λ-ring. -/
theorem canonicalDelta_isDeltaRing (Λ : PreLambdaStructure A) (hΛ : Λ.IsSpecial)
    (p : Nat.Primes) : ∃ d : DeltaRing p.val A, d.delta = canonicalDelta Λ p := by
  have hadd (x y : A) : canonicalDelta Λ p (x + y) = canonicalDelta Λ p x +
      canonicalDelta Λ p y + DeltaRing.addCorrection p.val x y := by
    let f := Sum.elim (fun n => Λ.lambda (n + 1) x) (fun n => Λ.lambda (n + 1) y)
    have h (n : ℕ) : aeval f (sumCoeffs n) =
        Λ.lambda n (x + y) := by
      rw [aeval_sumCoeffs _ (fun n => Λ.lambda n x) (fun n => Λ.lambda n y)
        (by simp [f]) (by simp [f]) (Λ.lambda_zero x) (Λ.lambda_zero y), Λ.lambda_add]
    have he := congrArg (aeval f) (deltaPolynomial_add p.property)
    simpa only [comp_aeval_apply, h, map_add, aeval_rename, f, Sum.elim_comp_inl,
      Sum.elim_comp_inr, DeltaRing.map_addCorrection, aeval_X, Sum.elim_inl, Sum.elim_inr,
      Nat.zero_add, Λ.lambda_one, canonicalDelta, deltaPolynomial] using he
  have hmul (x y : A) : canonicalDelta Λ p (x * y) = x ^ p.val * canonicalDelta Λ p y +
      y ^ p.val * canonicalDelta Λ p x + p.val * canonicalDelta Λ p x * canonicalDelta Λ p y := by
    let f := Sum.elim (fun n => Λ.lambda (n + 1) x) (fun n => Λ.lambda (n + 1) y)
    have he := congrArg (aeval f) (deltaPolynomial_mul p.property)
    simpa only [comp_aeval_apply, map_add, map_mul, map_pow, map_natCast, aeval_rename,
      f, Sum.elim_comp_inl, Sum.elim_comp_inr, ← hΛ.lambda_mul, aeval_X, Sum.elim_inl,
      Sum.elim_inr, Nat.zero_add, Λ.lambda_one, canonicalDelta, deltaPolynomial] using he
  refine ⟨⟨canonicalDelta Λ p, ?_, ?_, hadd, hmul⟩, rfl⟩
  · simpa only [add_zero, DeltaRing.addCorrection_zero_left, left_eq_add] using hadd 0 0
  · have h : (p.val : A) * canonicalDelta Λ p 1 = 0 := by
      simpa only [← Λ.adams_eq_aeval_lambdaAdamsPoly, hΛ.adams_apply_one p.property.ne_zero,
        Nat.zero_add, Λ.lambda_one, one_pow, sub_self, canonicalDelta, deltaPolynomial] using
        mul_aeval_deltaPolynomial p.property (fun i => Λ.lambda (i + 1) 1)
    simpa only [mul_one, one_pow, one_mul, h, zero_mul, add_zero, left_eq_add] using hmul 1 1

/-- Paper: ADIV §1.1, p. 3. The Frobenius lift of the canonical p-derivation is the
prime-indexed Adams operation. -/
theorem adams_eq_pow_add_delta (Λ : PreLambdaStructure A) (hΛ : Λ.IsSpecial)
    (p : Nat.Primes) (x : A) :
    Λ.adams p.val x = x ^ p.val + (p.val : A) * canonicalDelta Λ p x := by
  have h := congrArg (MvPolynomial.aeval (fun i => Λ.lambda (i + 1) x))
    (natCast_dvd_lambdaAdamsPoly_sub_X_pow p.property).choose_spec
  simp only [map_sub, map_pow, map_mul, map_natCast, MvPolynomial.aeval_X,
    Nat.zero_add, PreLambdaStructure.lambda_one, ← Λ.adams_eq_aeval_lambdaAdamsPoly] at h
  exact sub_eq_iff_eq_add'.mp h

end

/-- Paper: Complete Definition II.3.6.1.1, p. 193. On a finite cover by basic opens the extended
ideal has a single generator. That generator may be a zerodivisor. -/
@[expose] def IsLocallyPrincipal (K : Ideal A) : Prop :=
  ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧
    ∀ f ∈ s, (K.map (algebraMap A (Localization.Away f))).IsPrincipal

/-- Paper: Complete Definition II.3.6.1.1, p. 193. A locally principal ideal on an affine scheme
is finitely generated. -/
theorem IsLocallyPrincipal.fg {K : Ideal A} (hK : IsLocallyPrincipal K) : K.FG := by
  obtain ⟨s, hs, hprincipal⟩ := hK
  exact Ideal.fg_of_localizationSpan (s : Set A) hs fun f => (hprincipal f f.property).fg

/-- Paper: Complete Definition II.3.6.1.1, p. 193. Integral prism data on a commutative ring.
Invertibility of the ideal as a module expresses the effective Cartier condition.
All three ideal relations use the prime-indexed Adams endomorphism. -/
structure GlobalPrism (A : Type u) [CommRing A] where
  lambda : PreLambdaStructure A
  special : lambda.IsSpecial
  I : Ideal A
  J : Nat.Primes → Ideal A
  locallyPrincipal : IsLocallyPrincipal I
  complete : IsDerivedCompleteModule I (ModuleCat.of A A)
  cartier (p) : Module.Invertible A (J p)
  map_I_le (p) : I.map (special.adamsRingHom p.property.ne_zero) ≤ J p
  le_radical (p) : J p ≤ (Ideal.span {(p.val : A)} ⊔ I).radical
  prime_mem (p) : (p.val : A) ∈ J p ⊔ (J p).map (special.adamsRingHom p.property.ne_zero)

/-- Paper: Complete Definition II.3.6.1.1, p. 193. Each Cartier ideal is finitely generated. -/
theorem GlobalPrism.fg_J (G : GlobalPrism A) (p : Nat.Primes) : (G.J p).FG := by
  let : Module.Invertible A (G.J p) := G.cartier p
  exact Submodule.FG.of_finite

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The Frobenius lift at p is the pth Adams ring map. -/
@[expose] def GlobalPrism.phi (G : GlobalPrism A) (p : Nat.Primes) : A →+* A :=
  G.special.adamsRingHom p.property.ne_zero

/-- Paper: Complete Definition II.3.6.1.1, p. 193. Equation (II.3.6.1.2) descends Adams to the
integral special fibre with values in the Cartier quotient. -/
@[expose] def GlobalPrism.residuePhi (G : GlobalPrism A) (p : Nat.Primes) :
    A ⧸ G.I →+* A ⧸ G.J p :=
  Ideal.quotientMap (G.J p) (G.phi p) (Ideal.map_le_iff_le_comap.mp (G.map_I_le p))

/-- Paper: Complete Definition II.3.6.1.1, p. 193. The residue map sends the class of x to the
class of its Adams image. -/
theorem GlobalPrism.residuePhi_mk (G : GlobalPrism A) (p : Nat.Primes) (x : A) :
    G.residuePhi p (Ideal.Quotient.mk G.I x) =
      Ideal.Quotient.mk (G.J p) (G.lambda.adams p.val x) := by
  rw [residuePhi, Ideal.quotientMap_mk, phi, G.special.coe_adamsRingHom]

/-- Paper: ADIV §1.1 after Definition 1.1.1, p. 4. The single power p^c kills every
element of the abelian group killed by a positive power of p. -/
@[expose] def TorsionBound (p : Nat.Primes) (c : ℕ) (M : Type v) [AddCommGroup M] : Prop :=
  ∀ x : M, (∃ n : ℕ, 0 < n ∧ p.val ^ n • x = 0) → p.val ^ c • x = 0

/-- Paper: ADIV §1.1 after Definition 1.1.1, p. 4. Boundedness at p tests the
p-power torsion of the Cartier quotient. -/
@[expose] def GlobalPrism.BoundedAtPrime (G : GlobalPrism A) (p : Nat.Primes) : Prop :=
  ∃ c, TorsionBound p c (A ⧸ G.J p)

/-- Paper: ADIV §1.1 after Definition 1.1.1, p. 4. The torsion exponent may vary
with the rational prime. -/
@[expose] def GlobalPrism.Bounded (G : GlobalPrism A) : Prop :=
  ∀ p, G.BoundedAtPrime p

/-- Paper: Complete Lemma II.3.6.1.2, p. 193. The ideals (p,I) and (p,J_p) have the same radical. -/
theorem GlobalPrism.radical_eq (G : GlobalPrism A) (p : Nat.Primes) :
    (Ideal.span {(p.val : A)} ⊔ G.I).radical =
      (Ideal.span {(p.val : A)} ⊔ G.J p).radical := by
  apply le_antisymm <;> rw [Ideal.radical_le_radical_iff] <;> apply sup_le
  · exact le_sup_left.trans Ideal.le_radical
  · intro x hx
    refine Ideal.mem_radical_iff.mpr ⟨p.val, ?_⟩
    have hphi : G.phi p x ∈ Ideal.span {(p.val : A)} ⊔ G.J p :=
      (le_sup_right : G.J p ≤ _) (G.map_I_le p (Ideal.mem_map_of_mem (G.phi p) hx))
    have hdelta : (p.val : A) * canonicalDelta G.lambda p x ∈
        Ideal.span {(p.val : A)} ⊔ G.J p :=
      (le_sup_left : Ideal.span {(p.val : A)} ≤ _) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    rw [phi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special] at hphi
    simpa only [add_sub_cancel_right] using sub_mem hphi hdelta
  · exact le_sup_left.trans Ideal.le_radical
  · exact G.le_radical p

/-- Paper: ADIV §1.1, p. 4. Present a finitely generated ideal by a finite family for
the Čech model of its derived completion. -/
@[expose] def completionGenerators (K : Ideal A) (hK : K.FG) :
    {f : Fin (Submodule.fg_iff_exists_fin_generating_family.mp hK).choose → A //
      Ideal.span (Set.range f) = K} :=
  let h := (Submodule.fg_iff_exists_fin_generating_family.mp hK).choose_spec
  ⟨h.choose, h.choose_spec⟩

/-- Paper: ADIV §1.1, p. 4. Derived K-completion as an endofunctor of D(A). -/
@[expose] def completionFunctor (K : Ideal A) (hK : K.FG) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  DerivedCompletion.derivedCompletionFunctor A (completionGenerators K hK).val

/-- Paper: ADIV §1.1, p. 4. The natural map from the identity to derived K-completion. -/
@[expose] def completionUnit (K : Ideal A) (hK : K.FG) :
    𝟭 (DerivedCategory (ModuleCat.{u} A)) ⟶ completionFunctor K hK :=
  DerivedCompletion.derivedCompletionUnit A (completionGenerators K hK).val

section

private theorem isDerivedCompleteAt_iff_seqTelescope {C : Type*} [Category C]
    [Preadditive C] [Linear A C] [HasProductsOfShape ℕ C] (X : C) (a : A) :
    IsDerivedCompleteAt X a ↔
      Function.Bijective (seqTelescope ((∏ᶜ fun _ : ℕ => X) ⟶ X) (fun _ => a)) := by
  let P := ∏ᶜ fun _ : ℕ => X
  let d := oneSubSmulShift X a
  let e : (ℕ → (P ⟶ X)) ≃ (P ⟶ P) :=
    ⟨Pi.lift, fun f n => f ≫ Pi.π _ n, fun f => funext fun n => Pi.lift_comp_π f n,
      fun f => Pi.hom_ext _ _ fun n => Pi.lift_comp_π _ n⟩
  have he : (fun f : P ⟶ P => f ≫ d) =
      e ∘ seqTelescope (P ⟶ X) (fun _ => a) ∘ e.symm := by
    funext f
    apply Pi.hom_ext
    intro n
    simp only [e, d, Function.comp_apply, Equiv.coe_fn_mk, Equiv.symm_mk, Pi.lift_comp_π,
      seqTelescope_apply, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul]
  have hb : Function.Bijective (fun f : P ⟶ P => f ≫ d) ↔
      Function.Bijective (seqTelescope (P ⟶ X) (fun _ => a)) := by
    rw [he, Equiv.comp_bijective, Equiv.bijective_comp]
  rw [← hb, isDerivedCompleteAt_iff_isIso]
  refine ⟨fun h => (isIso_iff_yoneda_map_bijective d).mp h P, fun h => ?_⟩
  obtain ⟨g, hg⟩ := h.surjective (𝟙 P)
  have hg' : g ≫ d = 𝟙 P := hg
  have h' : (d ≫ g) ≫ d = (𝟙 P) ≫ d := by
    rw [Category.assoc, hg', Category.comp_id, Category.id_comp]
  exact ⟨g, h.injective h', hg⟩

private theorem seqTelescope_of_pow {M : Type*} [AddCommGroup M] [Module A M]
    {a : A} {n : ℕ} (h : Function.Bijective (seqTelescope M (fun _ => a ^ n))) :
    Function.Bijective (seqTelescope M (fun _ => a)) := by
  let T : Module.End A (ℕ → M) := weightedShift M (fun _ => 1)
  have hT : seqTelescope M (fun _ => a) = 1 - a • T := by
    ext x k
    simp [T]
  have hn := (bijective_seqTelescope_pi fun _ : ℕ => h).bijective_one_sub_smul_of_seqTelescope
    (T ^ n)
  have hu : IsUnit (1 - (a • T) ^ n) :=
    (Module.End.isUnit_iff _).2 (by simpa only [smul_pow] using hn)
  have hc : Commute (1 - a • T) (∑ i ∈ Finset.range n, (a • T) ^ i) :=
    (mul_neg_geom_sum (a • T) n).trans (geom_sum_mul_neg (a • T) n).symm
  rw [hT, ← Module.End.isUnit_iff]
  exact (hc.isUnit_mul_iff.mp ((mul_neg_geom_sum (a • T) n).symm ▸ hu)).1

private theorem isDerivedComplete_radical_iff (K : Ideal A)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    _root_.IsDerivedComplete K.radical X ↔ _root_.IsDerivedComplete K X := by
  refine ⟨fun h x hx => h x (Ideal.le_radical hx), fun h x hx => ?_⟩
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  exact (isDerivedCompleteAt_iff_seqTelescope X x).mpr
    (seqTelescope_of_pow ((isDerivedCompleteAt_iff_seqTelescope X (x ^ n)).mp (h _ hn)))

private theorem completion_reflection (K : Ideal A) (hK : K.FG) :
    (∀ X, _root_.IsDerivedComplete K ((completionFunctor K hK).obj X)) ∧
    ∀ X E, _root_.IsDerivedComplete K E → Function.Bijective
      (fun f : (completionFunctor K hK).obj X ⟶ E => (completionUnit K hK).app X ≫ f) := by
  have h := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at h
  exact h

private theorem isDerivedCompleteAt_iff_isZero_away (a : A)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    IsDerivedCompleteAt X a ↔ IsZero (DerivedHomAway.derivedHomFromAway A a X) := by
  have h :
      oneSubSmulShift X a = Pi.lift (fun n : ℕ =>
        Pi.π (fun _ : ℕ => X) n - a • Pi.π (fun _ : ℕ => X) (n + 1)) := by
    apply Pi.hom_ext
    intro n
    rw [oneSubSmulShift_π, Pi.lift_comp_π]
  rw [isDerivedCompleteAt_iff_isIso, h]
  exact (DerivedHomAway.tfae_ext_localization_vanishing A a X).2.2.out 7 6

private theorem completion_preserves_completeAt (K : Ideal A) (hK : K.FG)
    (X : DerivedCategory (ModuleCat.{u} A)) (a : A) (hX : IsDerivedCompleteAt X a) :
    IsDerivedCompleteAt ((completionFunctor K hK).obj X) a := by
  let d := StacksDraft.DerivedHom.derivedHomAdjunction (R := A)
  let cur := StacksDraft.DerivedHom.derivedHomCurrying (R := A)
  let L := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
    (ModuleCat.of A (Localization.Away a))
  let C := CechCompletion.extendedCechObject A (completionGenerators K hK).val
  let Y := d.hom.obj (Opposite.op L, X)
  have hY : IsZero Y := (isDerivedCompleteAt_iff_isZero_away a X).mp hX
  have hz : IsZero (d.hom.obj (Opposite.op C, Y)) := by
    let E := d.hom.obj (Opposite.op C, Y)
    exact (IsZero.iff_id_eq_zero E).mpr ((d.homEquiv E C Y).injective (hY.eq_of_tgt _ _))
  -- Currying and symmetry move the localization to the inner derived Hom.
  have e := cur.iso L C X ≪≫
    d.hom.mapIso (Iso.prod (d.tensorSwap L C).symm.op (Iso.refl X)) ≪≫ (cur.iso C L X).symm
  exact (isDerivedCompleteAt_iff_isZero_away a _).mpr (hz.of_iso e)

end

namespace GlobalPrism

variable (G : GlobalPrism A) (p : Nat.Primes)

local notation "pA" => Ideal.span {(p.val : A)}

/-- Paper: Complete Lemma II.3.6.1.2, p. 193. The two finitely generated ideals define
naturally isomorphic completion functors, compatibly with their units. -/
theorem completionFunctor_iso :
    ∃ e : completionFunctor (pA ⊔ G.I) ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) ≅
          completionFunctor (pA ⊔ G.J p) ((Submodule.fg_span_singleton _).sup (G.fg_J p)),
      completionUnit _ _ ≫ e.hom = completionUnit _ _ := by
  let K := pA ⊔ G.I
  let L := pA ⊔ G.J p
  let hK := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  let hL := (Submodule.fg_span_singleton (p.val : A)).sup (G.fg_J p)
  let F := completionFunctor K hK
  let H := completionFunctor L hL
  let η := completionUnit K hK
  let θ := completionUnit L hL
  have hcomplete (X : DerivedCategory (ModuleCat.{u} A)) : _root_.IsDerivedComplete K X ↔ _root_.IsDerivedComplete L X := by
    have hrad : K.radical = L.radical := G.radical_eq p
    calc _ ↔ _root_.IsDerivedComplete K.radical X := (isDerivedComplete_radical_iff K X).symm
         _ ↔ _root_.IsDerivedComplete L.radical X := by rw [hrad]
         _ ↔ _ := isDerivedComplete_radical_iff L X
  have hf (X) := (completion_reflection K hK).1 X
  have hh (X) := (completion_reflection L hL).1 X
  have hη (X E) := (completion_reflection K hK).2 X E
  have hθ (X E) := (completion_reflection L hL).2 X E
  choose f h₁ using fun X => (hη X (H.obj X) ((hcomplete _).mpr (hh X))).surjective (θ.app X)
  choose g h₂ using fun X => (hθ X (F.obj X) ((hcomplete _).mp (hf X))).surjective (η.app X)
  have hηf (X) : η.app X ≫ f X = θ.app X := h₁ X
  have hθg (X) : θ.app X ≫ g X = η.app X := h₂ X
  let e (X) : F.obj X ≅ H.obj X :=
    { hom := f X
      inv := g X
      hom_inv_id := (hη X (F.obj X) (hf X)).injective (by
        exact (Category.assoc (η.app X) (f X) (g X)).symm.trans
          (by rw [hηf, hθg, Category.comp_id]))
      inv_hom_id := (hθ X (H.obj X) (hh X)).injective (by
        exact (Category.assoc (θ.app X) (g X) (f X)).symm.trans
          (by rw [hθg, hηf, Category.comp_id])) }
  have hnat {X Y} (k : X ⟶ Y) : F.map k ≫ (e Y).hom = (e X).hom ≫ H.map k := by
    apply (hη X (H.obj Y) ((hcomplete _).mpr (hh Y))).injective
    show η.app X ≫ (F.map k ≫ f Y) = η.app X ≫ (f X ≫ H.map k)
    rw [← Category.assoc, ← η.naturality k, Category.assoc, hηf,
      ← Category.assoc, hηf, θ.naturality]
  exact ⟨NatIso.ofComponents e hnat, NatTrans.ext (funext hηf)⟩

/-- Paper: Complete Lemma II.3.6.1.2, p. 193. For A itself, the maps from A identify its
derived (p)-completion with its derived (p,I)-completion. -/
theorem completion_ring_iso :
    let M := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
    ∃ e : (completionFunctor pA (Submodule.fg_span_singleton _)).obj M ≅
          (completionFunctor (pA ⊔ G.I)
            ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)).obj M,
      (completionUnit _ _).app M ≫ e.hom = (completionUnit _ _).app M := by
  let M := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let hP : (pA).FG := Submodule.fg_span_singleton (p.val : A)
  let hK := Submodule.FG.sup hP G.locallyPrincipal.fg
  let X := (completionFunctor pA hP).obj M
  let Y := (completionFunctor (pA ⊔ G.I) hK).obj M
  have hX : _root_.IsDerivedComplete pA X := (completion_reflection pA hP).1 M
  have hY : _root_.IsDerivedComplete (pA ⊔ G.I) Y :=
    (completion_reflection (pA ⊔ G.I) hK).1 M
  have hXI : _root_.IsDerivedComplete (pA ⊔ G.I) X := by
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
    have h₁ := (isDerivedCompleteAt_iff_seqTelescope X b).mp (hX b hb)
    have h₂ := (isDerivedCompleteAt_iff_seqTelescope X c).mp
      (completion_preserves_completeAt pA hP M c (G.complete c hc))
    exact (isDerivedCompleteAt_iff_seqTelescope X _).mpr (h₁.seqTelescope_const_add h₂)
  let η := (completionUnit pA hP).app M
  let θ := (completionUnit (pA ⊔ G.I) hK).app M
  have hη E (hE : _root_.IsDerivedComplete pA E) := (completion_reflection pA hP).2 M E hE
  have hθ E (hE : _root_.IsDerivedComplete (pA ⊔ G.I) E) :=
    (completion_reflection (pA ⊔ G.I) hK).2 M E hE
  obtain ⟨f, hf⟩ := (hη Y (fun a ha => hY a (Submodule.mem_sup_left ha))).surjective θ
  obtain ⟨g, hg⟩ := (hθ X hXI).surjective η
  have hf' : η ≫ f = θ := hf
  have hg' : θ ≫ g = η := hg
  refine ⟨⟨f, g, (hη X hX).injective ?_, (hθ Y hY).injective ?_⟩, hf⟩
  · show η ≫ (f ≫ g) = η ≫ 𝟙 X
    rw [← Category.assoc, hf', hg', Category.comp_id]
  · show θ ≫ (g ≫ f) = θ ≫ 𝟙 Y
    rw [← Category.assoc, hg', hf', Category.comp_id]

/-- Paper: Complete Definition II.1.2.1.3, p. 140. For each positive thickening order r, the
primes where the Cartier ideal fails containment in pA + I^r form a finite set. -/
@[expose] def IsICrystalline : Prop :=
  ∀ r : ℕ, 0 < r → {ℓ : Nat.Primes | ¬ G.J ℓ ≤ Ideal.span {(ℓ.val : A)} ⊔ G.I ^ r}.Finite

/-- Paper: Complete Lemma II.1.2.1.4, p. 140. Under the factorization at p, reduction of the
Cartier ideal modulo p is generated by the (p−1)st power of the image of h. -/
theorem map_J_mod_prime (h : A) (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h)
    (htf : IsAddTorsionFree (A ⧸ G.I)) (hfactor : G.I.map (G.phi p) = G.I * G.J p) :
    (G.J p).map (Ideal.Quotient.mk pA) =
      Ideal.span {((Ideal.Quotient.mk pA) h) ^ (p.val - 1)} := by
  let π := Ideal.Quotient.mk pA
  have hreg : IsLeftRegular (π h) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : h * x ∈ pA := Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul π h x).trans hy)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
    let πI := Ideal.Quotient.mk G.I
    have hh0 : πI h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI ▸ Ideal.mem_span_singleton_self h)
    have hpz : p.val • πI z = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (A ⧸ G.I), smul_eq_mul, ← map_natCast πI, ← map_mul,
        ← hz, map_mul, hh0, zero_mul]
    let := htf
    have hz0 : πI z = 0 := (nsmul_eq_zero_iff_right p.property.ne_zero).mp hpz
    have hzI := Ideal.Quotient.eq_zero_iff_mem.mp hz0
    rw [hI] at hzI
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hzI
    have hmul : h * x = h * ((p.val : A) * w) := by rw [hz, hw]; ring
    have hxw : x = (p.val : A) * w := hh hmul
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨w, hxw⟩)
  have hφ : π (G.phi p h) = (π h) ^ p.val := by
    have hf : DeltaRing.IsFrobeniusLift p.val (G.phi p) :=
      ⟨fun x => by
        rw [phi, G.special.coe_adamsRingHom]
        exact G.lambda.natCast_dvd_adams_sub_pow p.property x⟩
    exact (hf.mk_eq h).trans (map_pow π h p.val)
  have hprod := congrArg (Ideal.map π) hfactor
  simp only [hI, Ideal.map_mul, Ideal.map_span, Set.image_singleton, hφ] at hprod
  have hpow : (π h) ^ p.val = π h * (π h) ^ (p.val - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel p.property.one_le]
  rw [hpow, ← Ideal.span_singleton_mul_span_singleton] at hprod
  apply le_antisymm
  · intro x hx
    have hx' : π h * x ∈ Ideal.span {π h} * (G.J p).map π :=
      Ideal.mem_span_singleton_mul.mpr ⟨x, hx, rfl⟩
    rw [← hprod] at hx'
    obtain ⟨y, hy, hyx⟩ := Ideal.mem_span_singleton_mul.mp hx'
    exact hreg hyx ▸ hy
  · intro x hx
    have hx' : π h * x ∈ Ideal.span {π h} * Ideal.span {(π h) ^ (p.val - 1)} :=
      Ideal.mem_span_singleton_mul.mpr ⟨x, hx, rfl⟩
    rw [hprod] at hx'
    obtain ⟨y, hy, hyx⟩ := Ideal.mem_span_singleton_mul.mp hx'
    exact hreg hyx ▸ hy

/-- Paper: Complete Lemma II.1.2.1.4, p. 140. If the factorization fails only at finitely many
primes, the regular principal prism with torsion-free special fibre is I-crystalline. -/
theorem isICrystalline_of_factorization (h : A) (hI : G.I = Ideal.span {h})
    (hh : IsLeftRegular h) (htf : IsAddTorsionFree (A ⧸ G.I))
    (hfactor : {ℓ : Nat.Primes | G.I.map (G.phi ℓ) ≠ G.I * G.J ℓ}.Finite) :
    G.IsICrystalline := by
  intro r _
  have hsmall : {ℓ : Nat.Primes | ℓ.val ≤ r}.Finite :=
    (Set.finite_le_nat r).of_injOn (f := fun ℓ : Nat.Primes => ℓ.val)
      (fun _ hx => hx) fun _ _ _ _ he => Subtype.ext he
  refine (hfactor.union hsmall).subset ?_
  intro ℓ hbad
  by_contra hnot
  have hfac : G.I.map (G.phi ℓ) = G.I * G.J ℓ := by
    by_contra hfail
    exact hnot (Or.inl hfail)
  have hlarge : r ≤ ℓ.val - 1 := by
    have hn : ¬ ℓ.val ≤ r := fun hh' => hnot (Or.inr hh')
    omega
  have hbad' : ¬ G.J ℓ ≤ Ideal.span {(ℓ.val : A)} ⊔ G.I ^ r := hbad
  apply hbad'
  let π := Ideal.Quotient.mk (Ideal.span {(ℓ.val : A)})
  have hmap : (G.J ℓ).map π ≤ (G.I ^ r).map π := by
    rw [G.map_J_mod_prime ℓ h hI hh htf hfac, Ideal.map_pow, hI, Ideal.map_span,
      Set.image_singleton, ← Ideal.span_singleton_pow]
    exact Ideal.pow_le_pow_right hlarge
  rw [← Ideal.comap_map_quotientMk]
  exact Ideal.map_le_iff_le_comap.mp hmap

end GlobalPrism

section

open scoped Pointwise

private theorem torsionBound_completion {S : Type*} [CommRing S] (p : Nat.Primes)
    (M : Type*) [AddCommGroup M] [Module S M] (c : ℕ) (hc : TorsionBound p c M) :
    TorsionBound p c (AdicCompletion (Ideal.span {(p.val : S)}) M) := by
  have hmem (n : ℕ) (a : M) :
      a ∈ (Ideal.span {(p.val : S)}) ^ n • (⊤ : Submodule S M) ↔ ∃ b : M, p.val ^ n • b = a := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  intro x ⟨m, hm, hx⟩
  apply AdicCompletion.ext
  intro n
  -- Lift one level higher by the exponent in the torsion hypothesis on x.
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {(p.val : S)}) M (n + m) x)
  have ha' : AdicCompletion.eval (Ideal.span {(p.val : S)}) M (n + m) (AdicCompletion.of (Ideal.span {(p.val : S)}) M a) =
      AdicCompletion.eval (Ideal.span {(p.val : S)}) M (n + m) x := ha
  have han := congrArg (AdicCompletion.transitionMap (Ideal.span {(p.val : S)}) M (Nat.le_add_right n m)) ha'
  simp only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] at han
  have han' : AdicCompletion.eval (Ideal.span {(p.val : S)}) M n (AdicCompletion.of (Ideal.span {(p.val : S)}) M a) =
      AdicCompletion.eval (Ideal.span {(p.val : S)}) M n x := han
  have ham := congrArg (AdicCompletion.eval (Ideal.span {(p.val : S)}) M (n + m)) hx
  rw [map_nsmul, map_zero, ← ha, ← Submodule.Quotient.mk_smul] at ham
  obtain ⟨b, hb⟩ := (hmem (n + m) _).mp ((Submodule.Quotient.mk_eq_zero _).mp ham)
  have ht : p.val ^ m • (a - p.val ^ n • b) = 0 := by
    rw [smul_sub, smul_smul, ← pow_add, add_comm m n, hb, sub_self]
  have hc' := hc (a - p.val ^ n • b) ⟨m, hm, ht⟩
  have he : p.val ^ n • (p.val ^ c • b) = p.val ^ c • a := by
    rw [smul_sub, sub_eq_zero] at hc'
    rw [smul_smul, mul_comm, ← smul_smul, hc']
  rw [← AdicCompletion.eval_apply, map_nsmul, ← han', AdicCompletion.eval_of,
    Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, AdicCompletion.val_zero_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((hmem n _).mpr ⟨_, he⟩)

end

section AbelianGroups

variable (p : Nat.Primes) (M : Type v) [AddCommGroup M] (c : ℕ)
local notation "pZ" => Ideal.span {(p.val : ℤ)}

/-- Paper: Complete Lemma II.3.6.2.1, p. 194. The same exponent kills all p-power torsion in
the ordinary completion of the abelian group. -/
theorem torsionBound_pCompletion (hc : TorsionBound p c M) :
    TorsionBound p c (AdicCompletion pZ M) :=
  torsionBound_completion p M c hc

end AbelianGroups

section

universe w
variable {S : Type w} [CommRing S]

private theorem ideal_sup_pow_le (P J : Ideal S) (n : ℕ) :
    (P ⊔ J) ^ (n + 1) ≤ P ^ (n + 1) ⊔ (P ⊔ J) ^ n * J := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (P ⊔ J) ^ (n + 1) * P ⊔ (P ⊔ J) ^ (n + 1) * J := by
        rw [← Ideal.mul_sup, pow_succ]
      _ ≤ (P ^ (n + 1) ⊔ (P ⊔ J) ^ n * J) * P ⊔ (P ⊔ J) ^ (n + 1) * J :=
        sup_le_sup_right (Ideal.mul_mono_left ih) _
      _ ≤ _ := by
        rw [Ideal.sup_mul, ← pow_succ, mul_right_comm]
        have he : (P ⊔ J) ^ n * P ≤ (P ⊔ J) ^ (n + 1) := by
          rw [pow_succ]; exact Ideal.mul_mono_right le_sup_left
        exact sup_le (sup_le le_sup_left ((Ideal.mul_mono_left he).trans le_sup_right))
          le_sup_right

/-- A bound on torsion modulo J controls the filtration induced on J by (p,J). -/
private theorem cartier_filtration_bound (p : Nat.Primes) (J : Ideal S) (c : ℕ)
    (hc : TorsionBound p c (S ⧸ J)) (n : ℕ) :
    let K := Ideal.span {(p.val : S)} ⊔ J
    K ^ (n + c + 1) ⊓ J ≤ K ^ n * J := by
  let P := Ideal.span {(p.val : S)}
  let K := P ⊔ J
  change K ^ (n + c + 1) ⊓ J ≤ K ^ n * J
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (ideal_sup_pow_le P J (n + c) hx.1)
  have hbJ : b ∈ J := Ideal.mul_le_right hb
  have haJ : a ∈ J := (J.add_mem_iff_left hbJ).mp hx.2
  dsimp only [P] at ha
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨z, rfl⟩ := ha
  let π := Ideal.Quotient.mk J
  have ht : p.val ^ (n + c + 1) • π z = 0 := by
    simpa only [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr haJ)
  have hz : (p.val : S) ^ c * z ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast] using
      hc (π z) ⟨_, Nat.succ_pos _, ht⟩
  apply add_mem _ ((Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right n c))) hb)
  have he : n + c + 1 = n + 1 + c := by omega
  rw [he, pow_add, mul_assoc]
  apply Ideal.mul_mem_mul _ hz
  exact Ideal.pow_le_pow_right n.le_succ (Ideal.pow_mem_pow
    (Submodule.mem_sup_left (Ideal.mem_span_singleton_self (p.val : S)) : (p.val : S) ∈ K) _)

private theorem ideal_subtype_mem_pow (I J : Ideal S) (n : ℕ) (x : J) :
    x ∈ I ^ n • (⊤ : Submodule S J) ↔ (x : S) ∈ I ^ n * J := by
  have he : (I ^ n • (⊤ : Submodule S J)).map J.subtype = I ^ n * J := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rfl
  rw [← he]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ => (J.injective_subtype h) ▸ hy⟩

/-- Cofinality of the two filtrations on J gives exactness of the completed quotient sequence. -/
private theorem cartier_completion_exact (K J : Ideal S) (s : ℕ → ℕ) (hs : Monotone s)
    (hle : ∀ n, n ≤ s n) (hb : ∀ n, K ^ s n ⊓ J ≤ K ^ n * J) :
    Function.Injective (AdicCompletion.map K J.subtype) ∧
    Function.Exact (AdicCompletion.map K J.subtype) (AdicCompletion.map K J.mkQ) := by
  open AdicCompletion in
  have hinj : Function.Injective (map K J.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply AdicCompletion.ext
    intro n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (s n))
    have h := congrArg (fun z : AdicCompletion K S => z.val (s n)) hx
    simp only [map_val_apply, ← ha, LinearMap.reduceModIdeal_apply, val_zero, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply] at h
    have haK : (a : S) ∈ K ^ s n := by simpa only [smul_eq_mul, Ideal.mul_top] using h
    have hm := (ideal_subtype_mem_pow K J n a).mpr (hb n ⟨haK, a.property⟩)
    rw [← x.property (hle n), ← ha]
    simpa only [← Submodule.mkQ_apply, Submodule.factor_mk, val_zero, Pi.zero_apply] using
      (Submodule.Quotient.mk_eq_zero _).mpr hm
  refine ⟨hinj, LinearMap.exact_of_comp_eq_zero_of_ker_le_range ?_ ?_⟩
  · rw [AdicCompletion.map_comp, (LinearMap.exact_subtype_mkQ J).linearMap_comp_eq_zero, AdicCompletion.map_zero]
  · intro x hx
    have hres (n : ℕ) : ∃ j : J, Submodule.Quotient.mk (p := K ^ n • (⊤ : Ideal S)) (j : S) = x.val n := by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have he := congrArg (fun z : AdicCompletion K (S ⧸ J) => z.val n) hx
      simp only [AdicCompletion.map_val_apply, ← ha, LinearMap.reduceModIdeal_apply,
        AdicCompletion.val_zero, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at he
      have hmap : Submodule.map J.mkQ (K ^ n • (⊤ : Ideal S)) = K ^ n • (⊤ : Submodule S (S ⧸ J)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr J.mkQ_surjective]
      obtain ⟨b, hb, hba⟩ := hmap.ge he
      refine ⟨⟨a - b, (Submodule.Quotient.eq _).mp hba.symm⟩, ?_⟩
      rw [Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr hb, sub_zero, ha]
    choose j hj using hres
    have hcompat {m n : ℕ} (hle : m ≤ n) :
        Submodule.Quotient.mk (p := K ^ m • (⊤ : Ideal S)) ((j n : J) : S) = x.val m := by
      have h := congrArg (AdicCompletion.transitionMap K S hle) (hj n)
      simpa only [← Submodule.mkQ_apply, Submodule.factor_mk, x.property] using h
    let a := AdicCauchySequence.mk K J (fun n => j (s n)) (by
      intro n
      apply SModEq.sub_mem.mpr
      apply (ideal_subtype_mem_pow K J n _).mpr
      apply hb n
      refine ⟨?_, Subtype.coe_prop _⟩
      have he := (hj (s n)).trans (hcompat (hs n.le_succ)).symm
      change ((j (s n) : J) : S) - j (s (n + 1)) ∈ K ^ s n
      simpa only [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top, Submodule.coe_sub] using he)
    refine ⟨AdicCompletion.mk K J a, AdicCompletion.ext fun n => ?_⟩
    simpa only [AdicCompletion.map_val_apply, AdicCompletion.mk_apply_coe, a,
      AdicCauchySequence.mk_coe, Submodule.mkQ_apply, LinearMap.reduceModIdeal_apply,
      Submodule.subtype_apply] using hcompat (hle n)

private theorem bounded_filtration {H : Ideal S} (p : Nat.Primes) (J : Ideal S)
    (hH : H.FG) (hJ : J.FG) (hr : H.radical = (Ideal.span {(p.val : S)} ⊔ J).radical)
    (c : ℕ) (hc : TorsionBound p c (S ⧸ J)) :
    ∃ s : ℕ → ℕ, Monotone s ∧ (∀ n, n ≤ s n) ∧ ∀ n, H ^ s n ⊓ J ≤ H ^ n * J := by
  let K := Ideal.span {(p.val : S)} ⊔ J
  have hk : K.FG := (Submodule.fg_span_singleton _).sup hJ
  obtain ⟨a, ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans hr.le) hH
  obtain ⟨b, hb⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans hr.ge) hk
  refine ⟨fun n => a * (b * n + c + 1) + n, fun i j hij => by dsimp only; gcongr,
    fun n => Nat.le_add_left .., fun n => ?_⟩
  have hu : H ^ (a * (b * n + c + 1) + n) ≤ K ^ (b * n + c + 1) :=
    (Ideal.pow_le_pow_right (Nat.le_add_right _ _)).trans (by rw [pow_mul]; exact Ideal.pow_right_mono ha _)
  exact (inf_le_inf_right _ hu).trans ((cartier_filtration_bound p J c hc (b * n)).trans
    (Ideal.mul_mono_left (by rw [pow_mul]; exact Ideal.pow_right_mono hb n)))

private def completionEquivRadical (I J : Ideal S) (hI : I.FG) (hJ : J.FG)
    (he : I.radical = J.radical) : AdicCompletion I S ≃ₐ[S] AdicCompletion J S := by
  let := I.adicTopology
  let := I.nonarchimedean.toIsTopologicalRing
  let := IsTopologicalAddGroup.rightUniformSpace S
  let := isUniformAddGroup_of_addCommGroup (G := S)
  have hi : IsAdic I := rfl
  exact hi.adicCompletionEquiv (IsAdic.of_radical_eq hi hI hJ he) hI hJ

private theorem radical_map_congr (I J : Ideal S) (e : I.radical = J.radical)
    {T : Type*} [CommRing T] (f : S →+* T) : (I.map f).radical = (J.map f).radical := by
  have hs (I : Ideal S) : (I.radical.map f).radical = (I.map f).radical :=
    le_antisymm ((Ideal.radical_mono (Ideal.map_radical_le (I := I) (f := f))).trans (by rw [Ideal.radical_idem]))
      (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
  rw [← hs I, e, hs J]

private theorem completed_ideal_range (I J : Ideal S) (hJ : J.FG) :
    (AdicCompletion.map I J.subtype).range = J.map (algebraMap S (AdicCompletion I S)) := by
  let : Module.Finite S J := Module.Finite.iff_fg.mpr hJ
  let D := J.map (algebraMap S (AdicCompletion I S))
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J y
    induction z using TensorProduct.inductionOn with
    | tmul r j =>
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
      exact D.mul_mem_left _ (Ideal.mem_map_of_mem (algebraMap S (AdicCompletion I S)) j.property)
    | add _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact ⟨AdicCompletion.of I J ⟨x, hx⟩, AdicCompletion.map_of ..⟩

open AdicCompletion in
private theorem injective_ofTensorProduct (I J : Ideal S) [Module.Invertible S J] :
    Function.Injective (ofTensorProduct I J) := by
  let B := AdicCompletion I S
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S J
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hfg : (f.baseChange B).comp (g.baseChange B) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  intro x y he
  have h := congrArg (map I g) he
  change (map I g ∘ₗ ofTensorProduct I J) x = (map I g ∘ₗ ofTensorProduct I J) y at h
  rw [ofTensorProduct_naturality] at h
  have hg' := (ofTensorProduct_bijective_of_pi_of_fintype I (Fin n)).injective h
  have he' := congrArg (f.baseChange B) hg'
  change ((f.baseChange B).comp (g.baseChange B)) x = ((f.baseChange B).comp (g.baseChange B)) y at he'
  simpa only [hfg, LinearMap.id_apply] using he'

open AdicCompletion in
private theorem completed_ideal_invertible (I J : Ideal S) [Module.Invertible S J]
    (hi : Function.Injective (map I J.subtype)) :
    Module.Invertible (AdicCompletion I S) (J.map (algebraMap S (AdicCompletion I S))) := by
  let B := AdicCompletion I S
  have hT := injective_ofTensorProduct I J
  let F := map I J.subtype ∘ₗ ofTensorProduct I J
  have hr : F.range = J.map (algebraMap S B) := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (ofTensorProduct_surjective_of_finite I J),
      Submodule.map_top, completed_ideal_range I J Submodule.FG.of_finite]
  exact Module.Invertible.congr (LinearEquiv.ofInjective F (hi.comp hT) ≪≫ₗ LinearEquiv.ofEq _ _ hr)

open AdicCompletion in
private theorem completion_quotient_exact (I J : Ideal S) (hJ : J.FG)
    (hex : Function.Exact (map I J.subtype) (map I J.mkQ)) :
    ∃ e : AdicCompletion (I.map (Ideal.Quotient.mk J)) (S ⧸ J) ≃+*
        AdicCompletion I S ⧸ J.map (algebraMap S (AdicCompletion I S)),
      ∀ a : S, e (of _ _ (Ideal.Quotient.mk J a)) = Ideal.Quotient.mk _ (of I S a) := by
  let π := Ideal.Quotient.mk J
  let K := I.map π
  let f := Algebra.ofId S (S ⧸ J)
  have hle : I ≤ K.comap f := Ideal.le_comap_map
  let F := mapₐ f hle
  have hmem (n) (x : S ⧸ J) : x ∈ I ^ n • (⊤ : Submodule S (S ⧸ J)) ↔ x ∈ K ^ n := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
    rfl
  have hcoord (y : AdicCompletion I S) (n : ℕ) (b : S ⧸ J) :
      evalₐ K n (F y) = Ideal.Quotient.mk _ b ↔
        (map I J.mkQ y).val n = Submodule.Quotient.mk b := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n y)
    have ha' := congrArg (Ideal.Quotient.factor (show I^n ≤ I^n • (⊤ : Ideal S) by
      rw [smul_eq_mul, Ideal.mul_top])) ha
    rw [factor_evalₐ_eq_eval, Ideal.Quotient.factor_mk] at ha'
    change Submodule.Quotient.mk a = y.val n at ha'
    rw [show F y = mapₐ f hle y from rfl, evalₐ_mapₐ, ← ha, Ideal.quotientMap_mk,
      map_val_apply, ← ha', LinearMap.reduceModIdeal_apply, Ideal.Quotient.eq, Submodule.Quotient.eq]
    exact (hmem n _).symm
  have hsur : Function.Surjective F := by
    intro y
    apply AdicCompletion.induction_on K (S ⧸ J) y
    intro a
    let a' := AdicCauchySequence.mk I (S ⧸ J) a fun n =>
      SModEq.sub_mem.mpr ((hmem n _).mpr (by
        simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using a.property n.le_succ))
    obtain ⟨x, hx⟩ := map_surjective I J.mkQ_surjective (mk I _ a')
    refine ⟨x, ext_evalₐ fun n => ?_⟩
    rw [evalₐ_mk]
    apply (hcoord x n _).mpr
    rw [hx]
    rfl
  have hker : RingHom.ker F.toRingHom = J.map (algebraMap S (AdicCompletion I S)) := by
    rw [← completed_ideal_range I J hJ]
    ext x
    change F x = 0 ↔ x ∈ Set.range (map I J.subtype)
    rw [← hex x]
    constructor
    · intro hx
      apply AdicCompletion.ext
      intro n
      apply (hcoord x n 0).mp
      rw [hx, _root_.map_zero, _root_.map_zero]
    · intro hx
      apply ext_evalₐ
      intro n
      rw [_root_.map_zero, ← _root_.map_zero (Ideal.Quotient.mk _)]
      apply (hcoord x n 0).mpr
      rw [hx]
      rfl
  let e := (Ideal.quotientEquivAlgOfEq S hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsur)
  refine ⟨e.symm.toRingEquiv, fun a => e.symm_apply_eq.mpr ?_⟩
  change of K _ (π a) = e (Ideal.Quotient.mk _ (of I S a))
  exact (e.commutes a).symm

end

section
universe w z
private theorem moduleDerivedComplete_iff_telescope {S : Type z} [CommRing S] (K : Ideal S)
    (M : Type (max w z)) [AddCommGroup M] [Module S M] :
    IsDerivedCompleteModule.{max w z, z} K (ModuleCat.of.{max w z} S M) ↔ TauCeti.IsDerivedComplete K M := by
  let N := ModuleCat.of.{max w z} S M
  let F := DerivedCategory.singleFunctor (ModuleCat.{max w z} S) 0
  let : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{max w z} S)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  let : PreservesLimitsOfShape (Discrete ℕ) (CochainComplex.singleFunctor (ModuleCat.{max w z} S) 0) := by
    change PreservesLimitsOfShape (Discrete ℕ) (HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
    infer_instance
  let : PreservesLimitsOfShape (Discrete ℕ) F :=
    inferInstanceAs (PreservesLimitsOfShape _ (CochainComplex.singleFunctor _ 0 ⋙ DerivedCategory.Q))
  have htel (a : S) : IsDerivedCompleteAt N a ↔ Function.Bijective (telescope M a) := by
    rw [isDerivedCompleteAt_iff_isIso]
    let e := ModuleCat.piIsoPi (fun _ : ℕ => N)
    let d := ModuleCat.ofHom (telescope M a)
    have he : e.inv ≫ oneSubSmulShift N a = d ≫ e.inv := by
      apply Pi.hom_ext
      intro n
      simp only [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
        e, ModuleCat.piIsoPi_inv_kernel_ι]
      ext x
      exact (telescope_apply a x n).symm
    rw [← isIso_comp_left_iff e.inv, he, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
    rfl
  constructor
  · intro h
    apply TauCeti.isDerivedComplete_iff.mpr
    intro a ha
    apply (htel a).mp
    rw [isDerivedCompleteAt_iff_isIso]
    let e := piComparison F (fun _ : ℕ => N)
    have he : e ≫ oneSubSmulShift (F.obj N) a = F.map (oneSubSmulShift N a) ≫ e := by
      apply Pi.hom_ext
      intro n
      simp only [e, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
        piComparison_comp_π, ← F.map_comp, F.map_sub, Functor.Linear.map_smul]
    have hi : IsIso (oneSubSmulShift (F.obj N) a) := isDerivedCompleteAt_iff_isIso.mp (h a ha)
    have hi' : IsIso (e ≫ oneSubSmulShift (F.obj N) a) := inferInstance
    rw [he, isIso_comp_right_iff] at hi'
    exact isIso_of_reflects_iso (oneSubSmulShift N a) F
  · intro h a ha
    exact isDerivedCompleteAt_map F N a ((htel a).mpr (h.bijective ha))

private theorem moduleDerivedComplete_of_adicComplete {S : Type z} [CommRing S] (K : Ideal S)
    (M : Type (max w z)) [AddCommGroup M] [Module S M] [IsAdicComplete K M] :
    IsDerivedCompleteModule.{max w z, z} K (ModuleCat.of.{max w z} S M) := by
  exact (moduleDerivedComplete_iff_telescope K M).mpr TauCeti.IsDerivedComplete.of_isAdicComplete

variable {S : Type z} [CommRing S] {M : Type w} [AddCommGroup M] [Module S M] (p : Nat.Primes)
local notation "I" => Ideal.span {(p.val : S)}
local notation "N" => AdicCompletion I M
local notation "u" => AdicCompletion.of I M

private theorem mem_p_pow {L : Type*} [AddCommGroup L] [Module S L] (n : ℕ) (a : L) :
    a ∈ I ^ n • (⊤ : Submodule S L) ↔ ∃ b, p.val ^ n • b = a := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

private theorem complete_approx (x : N) (n : ℕ) : ∃ a : M, ∃ y : N, x - u a = p.val ^ n • y := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have h : AdicCompletion.eval I M n (x - u a) = 0 := by rw [map_sub, AdicCompletion.eval_of]; exact sub_eq_zero.mpr ha.symm
  have h' : x - u a ∈ I ^ n • (⊤ : Submodule S N) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)]
    exact h
  obtain ⟨y, hy⟩ := (mem_p_pow (S := S) p n _).mp h'
  exact ⟨a, y, hy.symm⟩

private theorem complete_div (a : M) (n : ℕ) (h : AdicCompletion.eval I M n (u a) = 0) :
    ∃ b, p.val ^ n • b = a :=
  (mem_p_pow (S := S) p n a).mp ((Submodule.Quotient.mk_eq_zero _).mp h)

/-- Approximation at level c + 1 lifts a p-torsion element of the completion to p-torsion in M. -/
private theorem complete_lift_torsion (c : ℕ) (hc : TorsionBound p c M)
    (x : N) (hx : p.val • x = 0) : ∃ a : M, p.val • a = 0 ∧ u a = x := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (c + 1))
  have he : AdicCompletion.eval I M (c + 1) (u a) = AdicCompletion.eval I M (c + 1) x := ha
  obtain ⟨b, hb⟩ := complete_div (S := S) p (p.val • a) (c + 1) (by
    rw [map_nsmul, map_nsmul, he, ← map_nsmul, hx, map_zero])
  let t := a - p.val ^ c • b
  have ht : p.val • t = 0 := by
    rw [smul_sub, smul_smul, ← pow_succ', hb, sub_self]
  refine ⟨t, ht, ?_⟩
  have hmod : x - u a ∈ I ^ (c + 1) • (⊤ : Submodule S N) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)]
    simpa only [LinearMap.mem_ker, map_sub] using sub_eq_zero.mpr he.symm
  obtain ⟨z, hz⟩ := (mem_p_pow (S := S) p _ _).mp hmod
  have ht' : p.val ^ c • (p.val • z + u b) = x - u t := by
    rw [smul_add, smul_smul, ← pow_succ, hz]
    simp only [t, map_sub, map_nsmul]
    abel
  apply sub_eq_zero.mp
  apply neg_eq_zero.mp
  rw [neg_sub, ← ht']
  apply torsionBound_completion (S := S) p M c hc
  refine ⟨c + 1, Nat.succ_pos _, ?_⟩
  rw [pow_succ', mul_smul, ht', smul_sub, hx, ← map_nsmul, ht, map_zero, sub_zero]

private theorem completion_kernel_div (c : ℕ) (hc : TorsionBound p c M) :
    Function.Bijective (fun x : LinearMap.ker u => p.val • x) := by
  have hdiv (x : LinearMap.ker u) (n : ℕ) : ∃ b : M, p.val ^ n • b = x :=
    complete_div (S := S) p (x : M) n (by rw [show u x = 0 from x.property, map_zero])
  constructor
  · suffices ∀ x : LinearMap.ker u, p.val • x = 0 → x = 0 by
      intro a b h
      exact sub_eq_zero.mp (this _ (by rw [smul_sub, sub_eq_zero]; exact h))
    intro x hx
    obtain ⟨b, hb⟩ := hdiv x c
    apply Subtype.ext
    change (x : M) = 0
    rw [← hb]
    exact hc b ⟨c + 1, Nat.succ_pos _, by rw [pow_succ', mul_smul, hb]; exact congrArg Subtype.val hx⟩
  · intro x
    obtain ⟨b, hb⟩ := hdiv x (c + 1)
    have hz : u (p.val ^ c • b) = 0 := by
      rw [map_nsmul]
      apply torsionBound_completion (S := S) p M c hc
      exact ⟨c + 1, Nat.succ_pos _, by rw [← map_nsmul, hb]; exact x.property⟩
    exact ⟨⟨_, hz⟩, Subtype.ext (by simpa only [Submodule.coe_smul_of_tower, smul_smul, ← pow_succ'] using hb)⟩

private theorem completion_cokernel_div (c : ℕ) (hc : TorsionBound p c M) :
    Function.Bijective (fun x : N ⧸ LinearMap.range u => p.val • x) := by
  let q := (LinearMap.range u).mkQ
  constructor
  · suffices ∀ x : N ⧸ LinearMap.range u, p.val • x = 0 → x = 0 by
      intro a b h
      exact sub_eq_zero.mp (this _ (by rw [smul_sub, sub_eq_zero]; exact h))
    intro x hx
    obtain ⟨y, rfl⟩ := (LinearMap.range u).mkQ_surjective x
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp (show q (p.val • y) = 0 by rw [map_nsmul]; exact hx)
    obtain ⟨b, hb⟩ := complete_div (S := S) p a 1 (by
      rw [ha, map_nsmul]
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (y.val 1)
      change p.val • y.val 1 = 0
      rw [← hv, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_p_pow (S := S) p 1 _).mpr ⟨v, by rw [pow_one]⟩))
    rw [pow_one] at hb
    obtain ⟨t, _, ht⟩ := complete_lift_torsion p c hc (y - u b) (by rw [smul_sub, ← map_nsmul, hb, ha, sub_self])
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨t + b, by rw [map_add, ht, sub_add_cancel]⟩
  · intro x
    obtain ⟨y, rfl⟩ := (LinearMap.range u).mkQ_surjective x
    obtain ⟨a, z, hz⟩ := complete_approx p y 1
    refine ⟨q z, ?_⟩
    rw [pow_one] at hz
    change p.val • q z = q y
    rw [← map_nsmul, ← hz, map_sub, show q (u a) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩, sub_zero]
end

section
universe w
variable {R : Type w} [CommRing R]
open CategoryTheory.Pretriangulated
variable (p : ℕ)

variable {T : Type*} [CommRing T] [Linear T (DerivedCategory (ModuleCat.{v} R))]

/-- Iterating the inverse of p gives a sequence in the kernel of the telescope of E. -/
private theorem hom_zero_of_p_invertible {E X : DerivedCategory (ModuleCat.{v} R)} (hE : IsDerivedCompleteAt E (p : T))
    (hX : IsIso (p • 𝟙 X)) (g : X ⟶ E) : g = 0 := by
  let d := p • 𝟙 X
  let v := inv d
  let σ : ℕ → (X ⟶ E) := Nat.rec g (fun _ t => v ≫ t)
  have hs (n : ℕ) : (p : T) • σ (n + 1) = σ n := by
    rw [Nat.cast_smul_eq_nsmul]
    change p • (v ≫ σ n) = _
    rw [← Preadditive.nsmul_comp]
    have hv : p • v = 𝟙 X := by
      simpa only [d, Preadditive.nsmul_comp, Category.id_comp] using (IsIso.hom_inv_id d)
    rw [hv, Category.id_comp]
  have hd : IsIso (oneSubSmulShift E (p : T)) := isDerivedCompleteAt_iff_isIso.mp hE
  have hz : Pi.lift σ ≫ oneSubSmulShift E (p : T) = 0 := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, hs, sub_self, Limits.zero_comp]
  have h0 : Pi.lift σ = 0 := (cancel_mono (oneSubSmulShift E (p : T))).mp (by rw [hz, Limits.zero_comp])
  have h := congrArg (fun f => f ≫ Pi.π (fun _ : ℕ => E) 0) h0
  simpa only [Pi.lift_comp_π, σ, Nat.rec_zero, Limits.zero_comp] using h

private theorem shift_p_invertible (X : DerivedCategory (ModuleCat.{v} R)) (k : ℤ) (h : IsIso (p • 𝟙 X)) :
    IsIso (p • 𝟙 (X⟦k⟧)) := by
  have H := (shiftFunctor (DerivedCategory (ModuleCat.{v} R)) k).map_isIso (p • 𝟙 X)
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at H

private theorem triangle_p_bijective (U : Triangle (DerivedCategory (ModuleCat.{v} R))) (hT : U ∈ distTriang (DerivedCategory (ModuleCat.{v} R)))
    (hX : IsIso (p • 𝟙 U.obj₁)) {E : DerivedCategory (ModuleCat.{v} R)} (hE : IsDerivedCompleteAt E (p : T)) :
    Function.Bijective (fun g : U.obj₃ ⟶ E => U.mor₂ ≫ g) := by
  constructor
  · intro f g he
    obtain ⟨b, hb⟩ := U.yoneda_exact₃ hT (f - g) (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    rw [hom_zero_of_p_invertible p hE (shift_p_invertible p _ 1 hX) b, Limits.comp_zero] at hb
    exact sub_eq_zero.mp hb
  · intro g
    obtain ⟨b, hb⟩ := U.yoneda_exact₂ hT g (hom_zero_of_p_invertible p hE hX _)
    exact ⟨b, hb.symm⟩

private theorem module_single_p_iso (L : Type v) [AddCommGroup L] [Module R L]
    (h : Function.Bijective (fun x : L => p • x)) :
    IsIso (p • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R L))) := by
  let M := ModuleCat.of R L
  have hi : IsIso (p • 𝟙 M) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have H := (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map_isIso (p • 𝟙 M)
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at H

private theorem completion_hom_bijective
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hk : Function.Bijective (fun x : LinearMap.ker f => p • x))
    (hq : Function.Bijective (fun x : N ⧸ LinearMap.range f => p • x))
    {E : DerivedCategory (ModuleCat.{v} R)} (hE : IsDerivedCompleteAt E (p : T)) :
    Function.Bijective (fun g : (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R N) ⟶ E => (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom f) ≫ g) := by
  let im := LinearMap.range f
  let L := ModuleCat.shortComplexOfCompEqZero (LinearMap.ker f).subtype f.rangeRestrict
    (by ext; simp)
  have hL : L.ShortExact := ModuleCat.shortComplex_shortExact L
    (fun x => by change f.rangeRestrict x = 0 ↔ ∃ y : LinearMap.ker f, (y : M) = x
                 simp only [Subtype.ext_iff, Submodule.coe_zero, Subtype.exists, exists_prop, exists_eq_right, LinearMap.mem_ker]
                 rfl)
    (LinearMap.ker f).injective_subtype (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  let T := ModuleCat.shortComplexOfCompEqZero im.subtype im.mkQ
    (LinearMap.exact_subtype_mkQ im).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (LinearMap.exact_subtype_mkQ im) im.injective_subtype im.mkQ_surjective
  have h₁ := triangle_p_bijective p hL.singleTriangle hL.singleTriangle_distinguished
    (module_single_p_iso p _ hk) hE
  have h₂ := triangle_p_bijective p hT.singleTriangle.invRotate
    (Pretriangulated.inv_rot_of_distTriang _ hT.singleTriangle_distinguished)
    (shift_p_invertible p _ (-1) (module_single_p_iso p _ hq)) hE
  have he : ModuleCat.ofHom f = ModuleCat.ofHom f.rangeRestrict ≫ ModuleCat.ofHom im.subtype := rfl
  rw [he, Functor.map_comp]
  simp only [Category.assoc]
  exact h₁.comp h₂
end

section AbelianGroups

open scoped Pointwise

variable (p : Nat.Primes) (M : Type v) [AddCommGroup M] (c : ℕ)
local notation "pZ" => Ideal.span {(p.val : ℤ)}

/-- Paper: Complete Lemma II.3.6.2.1, p. 194. The ordinary completion in degree zero, with the
canonical map from M, has the universal property of derived p-completion in D(ℤ). -/
theorem derived_pCompletion_of_torsionBound (hc : TorsionBound p c M) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{v} ℤ) 0
    let N := ModuleCat.of ℤ (AdicCompletion pZ M)
    IsDerivedCompleteModule pZ N ∧
      ∀ E : DerivedCategory (ModuleCat.{v} ℤ), _root_.IsDerivedComplete pZ E →
        Function.Bijective (fun f : S.obj N ⟶ E =>
          S.map (ModuleCat.ofHom (AdicCompletion.of pZ M)) ≫ f) := by
  let h : IsAdicComplete pZ (AdicCompletion pZ M) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  refine ⟨moduleDerivedComplete_of_adicComplete pZ _, fun E hE => ?_⟩
  exact completion_hom_bijective p.val (AdicCompletion.of pZ M)
    (completion_kernel_div p c hc) (completion_cokernel_div p c hc)
    (hE _ (Ideal.mem_span_singleton_self _))

end AbelianGroups

section
open scoped TensorProduct Pointwise
universe w
variable {R : Type w} [CommRing R] (J : Ideal R)
variable {X Y Z : Type w} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

private def idealAction (M : Type w) [AddCommGroup M] [Module R M] : J ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (J.subtype.rTensor M)

private theorem idealAction_tmul (j : J) (x : X) : idealAction J X (j ⊗ₜ x) = (j : R) • x := rfl

private theorem idealAction_naturality (f : X →ₗ[R] Y) (t : J ⊗[R] X) :
    f (idealAction J X t) = idealAction J Y (f.lTensor J t) := by
  induction t using TensorProduct.inductionOn with
  | tmul j x => simp only [LinearMap.lTensor_tmul, idealAction_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem idealAction_prod (hX : Function.Injective (idealAction J X))
    (hY : Function.Injective (idealAction J Y)) : Function.Injective (idealAction J (X × Y)) := by
  let e := TensorProduct.prodRight R R J X Y
  have he : idealAction J (X × Y) = ((idealAction J X).prodMap (idealAction J Y)).comp e.toLinearMap := by
    ext j x <;> rfl
  rw [he]
  exact (Prod.map_injective.mpr ⟨hX, hY⟩).comp e.injective

private theorem mem_smul_top_prod {x : X} {y : Y} (hx : x ∈ J • (⊤ : Submodule R X))
    (hy : y ∈ J • (⊤ : Submodule R Y)) : (x, y) ∈ J • (⊤ : Submodule R (X × Y)) := by
  have inc {U V : Type w} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
      (f : U →ₗ[R] V) {u : U} (hu : u ∈ J • (⊤ : Submodule R U)) : f u ∈ J • (⊤ : Submodule R V) := by
    have h : f u ∈ Submodule.map f (J • (⊤ : Submodule R U)) := ⟨_, hu, rfl⟩
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
    add_mem (inc (LinearMap.inl R X Y) hx) (inc (LinearMap.inr R X Y) hy)

private theorem ker_smul_lift [Module.Flat R J] (g : Y →ₗ[R] Z)
    (hZ : Function.Injective (idealAction J Z)) (y : LinearMap.ker g)
    (hy : (y : Y) ∈ J • (⊤ : Submodule R Y)) :
    y ∈ J • (⊤ : Submodule R (LinearMap.ker g)) := by
  rw [← Ideal.subtype_rTensor_range] at hy ⊢
  obtain ⟨t, ht⟩ := hy
  change idealAction J Y t = _ at ht
  have hz : g.lTensor J t = 0 := hZ (by rw [map_zero, ← idealAction_naturality, ht]; exact y.property)
  obtain ⟨s, hs⟩ := (Module.Flat.lTensor_exact J (LinearMap.exact_subtype_ker_map g) t).mp hz
  exact ⟨s, Subtype.ext ((idealAction_naturality J (LinearMap.ker g).subtype s).trans (by rw [hs, ht]))⟩

/-- Lift exactness modulo J for a complex with p-torsion homology. Flatness of J lifts cycles,
and derived Nakayama kills their quotient by boundaries. -/
private theorem exact_of_cartier_reduction [Module.Flat R J] {I : Ideal R} (hI : I.FG) (hJ : J.FG)
    (p : ℕ) (hr : J ≤ (Ideal.span {(p : R)} ⊔ I).radical)
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (hfg : g.comp f = 0)
    (hX : TauCeti.IsDerivedComplete I X) (hY : TauCeti.IsDerivedComplete I Y)
    (hZ : TauCeti.IsDerivedComplete I Z) (hreg : Function.Injective (idealAction J Z))
    (hp : ∀ y : LinearMap.ker g, ∃ x, f x = p • (y : Y))
    (hmod : ∀ y : LinearMap.ker g, ∃ x, (y : Y) - f x ∈ J • (⊤ : Submodule R Y)) :
    Function.Exact f g := by
  let F := f.codRestrict (LinearMap.ker g) fun x => DFunLike.congr_fun hfg x
  let L := (LinearMap.ker g) ⧸ F.range
  let q := F.range.mkQ
  have hc : TauCeti.IsDerivedComplete I L := hX.quotient_range (hY.ker hZ g) F
  have hJL : J • (⊤ : Submodule R L) = ⊤ := by
    apply top_unique
    intro l _
    obtain ⟨y, rfl⟩ := F.range.mkQ_surjective l
    obtain ⟨x, hx⟩ := hmod y
    have hy := ker_smul_lift J g hreg (y - F x) hx
    have he : Submodule.map q (J • (⊤ : Submodule R (LinearMap.ker g))) = J • ⊤ := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr F.range.mkQ_surjective]
    have hm := he.le (show q (y - F x) ∈ Submodule.map q _ from ⟨_, hy, rfl⟩)
    rwa [map_sub, show q (F x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩, sub_zero] at hm
  have hpL : Ideal.span {(p : R)} • (⊤ : Submodule R L) = ⊥ := by
    apply le_bot_iff.mp
    rw [Submodule.ideal_span_singleton_smul]
    rintro _ ⟨l, _, rfl⟩
    obtain ⟨y, rfl⟩ := F.range.mkQ_surjective l
    obtain ⟨x, hx⟩ := hp y
    change (p : R) • q y = 0
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, Subtype.ext hx⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr hJ
  have hn' (k : ℕ) : J ^ k • (⊤ : Submodule R L) = ⊤ := by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ', mul_smul, ih, hJL]
  have htop := Submodule.smul_mono_left (N := (⊤ : Submodule R L)) hn
  rw [hn', Submodule.sup_smul, hpL, bot_sup_eq, top_le_iff] at htop
  have := hc.subsingleton_of_smul_top_eq_top hI htop
  apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range hfg
  intro y hy
  let z : LinearMap.ker g := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero F.range).mp (Subsingleton.elim (q z) 0)
  exact ⟨x, congrArg Subtype.val hx⟩

/-- Exactness of the three-term complex obtained from a map by reduction modulo p. -/
private def exactModNat (p : ℕ) (f : X → Y) : Prop :=
    (∀ x, p • x = 0 → f x = 0 → x = 0) ∧
    (∀ x y, f x = p • y → ∃ z, p • z = x ∧ f z = y) ∧
    (∀ y, ∃ x z, y = f x + p • z)

private theorem exactModNat_iff (p : ℕ) (f : X →ₗ[R] Y) :
    exactModNat p f ↔ Function.Bijective (fun x : LinearMap.ker f => p • x) ∧
      Function.Bijective (fun y : Y ⧸ f.range => p • y) := by
  let q := f.range.mkQ
  constructor
  · rintro ⟨hl, hm, hr⟩
    refine ⟨⟨fun x y h => ?_, fun x => ?_⟩, ⟨fun x y h => ?_, fun x => ?_⟩⟩
    · apply Subtype.ext
      exact sub_eq_zero.mp (hl _ (by rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val h)
        (by rw [map_sub, x.property, y.property, sub_zero]))
    · obtain ⟨z, hz, hf⟩ := hm x 0 (by rw [x.property, smul_zero])
      exact ⟨⟨z, hf⟩, Subtype.ext hz⟩
    · obtain ⟨z, hz⟩ := f.range.mkQ_surjective (x-y)
      have hz' : q (p • z) = 0 := by rw [map_nsmul, show q z = x-y from hz, smul_sub, sub_eq_zero]; exact h
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz'
      obtain ⟨b, _, hb⟩ := hm a z ha
      exact sub_eq_zero.mp (hz.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hb⟩))
    · obtain ⟨y, rfl⟩ := f.range.mkQ_surjective x
      obtain ⟨a, b, hab⟩ := hr y
      refine ⟨q b, ?_⟩
      change p • q b = q y
      rw [hab, map_add, map_nsmul, show q (f a) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩, zero_add]
  · rintro ⟨hk, hq⟩
    refine ⟨fun x hx hfx => ?_, fun x y hxy => ?_, fun y => ?_⟩
    · have he := hk.injective (a₁ := ⟨x,hfx⟩) (a₂ := 0) (Subtype.ext (hx.trans (smul_zero p).symm))
      exact congrArg Subtype.val he
    · have hy : p • q y = p • (0 : Y ⧸ f.range) := by
        rw [← map_nsmul, ← hxy, smul_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hq.injective hy)
      let k : LinearMap.ker f := ⟨x - p • a, by rw [LinearMap.mem_ker, map_sub, map_nsmul, ha, hxy, sub_self]⟩
      obtain ⟨b, hb⟩ := hk.surjective k
      refine ⟨(b : X) + a, ?_, ?_⟩
      · rw [smul_add]
        exact eq_sub_iff_add_eq.mp (congrArg Subtype.val hb)
      · rw [map_add, b.property, zero_add, ha]
    · obtain ⟨z, hz⟩ := hq.surjective (q y)
      obtain ⟨b, rfl⟩ := f.range.mkQ_surjective z
      have ha : q (y - p • b) = 0 := by rw [map_sub, map_nsmul, sub_eq_zero]; exact hz.symm
      obtain ⟨a, ha'⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
      exact ⟨a, b, (eq_sub_iff_add_eq.mp ha').symm⟩

/-- Apply the Cartier lifting criterion at the three terms of the complex
X → X × Y → Y with differentials (p,f) and (f,−p). -/
private theorem exactModNat_lift {I : Ideal R} (hI : I.FG) (hJ : J.FG)
    [Module.Flat R J] (p : ℕ) (hr : J ≤ (Ideal.span {(p : R)} ⊔ I).radical)
    (f : X →ₗ[R] Y) (hX : TauCeti.IsDerivedComplete I X) (hY : TauCeti.IsDerivedComplete I Y)
    (rX : Function.Injective (idealAction J X)) (rY : Function.Injective (idealAction J Y))
    (hl : ∀ x, p • x = 0 → f x = 0 → x ∈ J • (⊤ : Submodule R X))
    (hm : ∀ x y, f x = p • y → ∃ z, x - p • z ∈ J • (⊤ : Submodule R X) ∧
      y - f z ∈ J • (⊤ : Submodule R Y))
    (hr' : ∀ y, ∃ x z, y - (f x + p • z) ∈ J • (⊤ : Submodule R Y)) :
    exactModNat p f := by
  let a := (p • LinearMap.id : X →ₗ[R] X).prod f
  let b : X × Y →ₗ[R] Y := f.comp (LinearMap.fst R X Y) - p • LinearMap.snd R X Y
  have hab : b.comp a = 0 := by ext x; exact sub_eq_zero.mpr (map_nsmul f p x)
  have hXY : TauCeti.IsDerivedComplete I (X × Y) :=
    TauCeti.IsDerivedComplete.of_exact (g := LinearMap.inl R X Y) (g' := LinearMap.snd R X Y)
      (fun _ _ h => congrArg Prod.fst h)
      (fun x => ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ => congrArg Prod.snd h.symm⟩)
      (fun y => ⟨(0,y),rfl⟩) hX hY
  have left := exact_of_cartier_reduction J hI hJ p hr (0 : X →ₗ[R] X) a
    (LinearMap.comp_zero _) hX hX hXY (idealAction_prod J rX rY)
    (fun y => ⟨0, (congrArg Prod.fst y.property).symm⟩)
    (fun y => ⟨0, by rw [LinearMap.zero_apply, sub_zero]; exact hl _ (congrArg Prod.fst y.property) (congrArg Prod.snd y.property)⟩)
  have mid := exact_of_cartier_reduction J hI hJ p hr a b hab hX hXY hY rY
    (fun y => ⟨y.val.1, Prod.ext rfl (sub_eq_zero.mp y.property)⟩)
    (fun y => by
      obtain ⟨z, hz, hz'⟩ := hm y.val.1 y.val.2 (sub_eq_zero.mp y.property)
      exact ⟨z, mem_smul_top_prod J hz hz'⟩)
  have right := exact_of_cartier_reduction J hI hJ p hr b (0 : Y →ₗ[R] X)
    (LinearMap.zero_comp _) hXY hY hX rX
    (fun y => ⟨(0, -y.val), by change f 0 - p • -y.val = _; rw [map_zero, smul_neg, sub_neg_eq_add, zero_add]⟩)
    (fun y => by
      obtain ⟨x,z,h⟩ := hr' y
      refine ⟨(x,-z), ?_⟩
      simpa only [b, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.smul_apply, LinearMap.snd_apply, smul_neg, sub_neg_eq_add] using h)
  refine ⟨fun x hx hf => ?_, fun x y h => ?_, fun y => ?_⟩
  · obtain ⟨_, he⟩ := (left x).mp (Prod.ext hx hf)
    exact he.symm
  · obtain ⟨z, hz⟩ := (mid (x,y)).mp (sub_eq_zero.mpr h)
    exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  · obtain ⟨⟨x,z⟩, hz⟩ := (right y).mp rfl
    refine ⟨x, -z, ?_⟩
    change f x - p • z = y at hz
    simpa only [smul_neg, sub_eq_add_neg] using hz.symm

end
local instance instFactPrimeSec1 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace GlobalPrism

variable (G : GlobalPrism A) (p : Nat.Primes)

local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "B" => AdicCompletion H A
local notation "D" => Ideal.map (algebraMap A B) (G.J p)
local notation "Q" => A ⧸ G.J p

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. The object B_p is the derived (p,I)-completion
of the coefficient ring in D(A). -/
@[expose] def Bp : DerivedCategory (ModuleCat.{u} A) :=
  (completionFunctor H ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)).obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Exactly one p-derivation on the completed ring
extends the integral λ-polynomial operation on A. -/
theorem comparison_uniqueDelta (hb : G.BoundedAtPrime p) :
    ∃! d : DeltaRing p.val B, ∀ a : A,
      d.delta (algebraMap A B a) = algebraMap A B (canonicalDelta G.lambda p a) := by
  obtain ⟨d, hd⟩ := canonicalDelta_isDeltaRing G.lambda G.special p
  let := d
  have hp : (p.val : A) ∈ H := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  refine ⟨DeltaRing.adicCompletion hp, fun a => ?_, fun e he => ?_⟩
  · simp only [DeltaRing.delta_adicCompletion_algebraMap, hd]
  · exact DeltaRing.eq_adicCompletion
      ((Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg) hp e (by rwa [hd])

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. The p-derivation on B_p given by the unique extension. -/
@[expose, instance_reducible] def completedDeltaRing (hb : G.BoundedAtPrime p) : DeltaRing p.val B :=
  (G.comparison_uniqueDelta p hb).exists.choose

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. The structural ring map preserves the p-derivation. -/
theorem completedDeltaRing_apply (hb : G.BoundedAtPrime p) (a : A) :
    (G.completedDeltaRing p hb).delta (algebraMap A B a) =
      algebraMap A B (canonicalDelta G.lambda p a) :=
  (G.comparison_uniqueDelta p hb).exists.choose_spec a

private theorem completed_cartier_exact (hb : G.BoundedAtPrime p) :
    Function.Injective (AdicCompletion.map H (G.J p).subtype) ∧
    Function.Exact (AdicCompletion.map H (G.J p).subtype) (AdicCompletion.map H (G.J p).mkQ) := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨s, hs, hle, h⟩ := bounded_filtration p (G.J p)
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) (G.fg_J p) (G.radical_eq p) c hc
  exact cartier_completion_exact _ _ s hs hle h

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Equation (II.3.6.2.2) identifies the p-completion
of the Cartier quotient with the quotient of B_p by the extended ideal. The
isomorphism commutes with reduction of the structural map from A. -/
theorem comparison_quotient (hb : G.BoundedAtPrime p) :
    let Qhat := AdicCompletion (Ideal.span {(p.val : Q)}) Q
    ∃ e : Qhat ≃+* B ⧸ D, ∀ a : A,
      e (algebraMap Q Qhat (Ideal.Quotient.mk (G.J p) a)) =
        Ideal.Quotient.mk D (algebraMap A B a) := by
  let π := Ideal.Quotient.mk (G.J p)
  have hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  have he : (Ideal.map π H).radical = (Ideal.span {(p.val : Q)}).radical := by
    simpa only [π, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_quotient_self, sup_bot_eq] using radical_map_congr _ _ (G.radical_eq p) π
  let e := completionEquivRadical _ _ (Submodule.fg_span_singleton _) (Ideal.FG.map hH π) he.symm
  obtain ⟨d, hd⟩ := completion_quotient_exact H (G.J p) (G.fg_J p) (G.completed_cartier_exact p hb).2
  refine ⟨e.toRingEquiv.trans d, fun a => ?_⟩
  exact (congrArg d (e.commutes (π a))).trans (hd a)

section
open scoped TensorProduct Pointwise

private theorem completion_exactModNat (hb : G.BoundedAtPrime p) :
    exactModNat p.val (AdicCompletion.of H A) := by
  let J := G.J p
  let f := AdicCompletion.of H A
  let π := Ideal.Quotient.mk J
  let ρ := Ideal.Quotient.mk D
  let P := Ideal.span {(p.val : Q)}
  let ν := AdicCompletion.of P Q
  let : Module.Invertible A J := G.cartier p
  have hA : TauCeti.IsDerivedComplete G.I A := (moduleDerivedComplete_iff_telescope _ _).mp G.complete
  have hH : (H).FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
  let : IsAdicComplete H B := AdicCompletion.isAdicComplete hH
  have hB : TauCeti.IsDerivedComplete G.I B :=
    (TauCeti.IsDerivedComplete.of_isAdicComplete (I := H) (M := B)).of_le le_sup_right
  have hregA : Function.Injective (idealAction J A) :=
    (TensorProduct.lid A A).injective.comp (Module.Flat.rTensor_preserves_injective_linearMap J.subtype J.injective_subtype)
  have hregB : Function.Injective (idealAction J B) := by
    let U := (AdicCompletion.map H J.subtype).comp (AdicCompletion.ofTensorProduct H J)
    let e := TensorProduct.comm A J B
    have he : idealAction J B = (U.restrictScalars A).comp e.toLinearMap := by
      apply TensorProduct.ext'
      intro j b
      change (j : A) • b = AdicCompletion.map H J.subtype (AdicCompletion.ofTensorProduct H J (b ⊗ₜ j))
      rw [AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
      change (algebraMap A B) (j : A) * b = b * (algebraMap A B) (j : A)
      exact mul_comm _ _
    rw [he]
    exact ((G.completed_cartier_exact p hb).1.comp (injective_ofTensorProduct H J)).comp e.injective
  obtain ⟨e, he⟩ := G.comparison_quotient p hb
  have hmap (a : A) : e (ν (π a)) = ρ (f a) := he a
  obtain ⟨c, hc⟩ := hb
  have ⟨hl, hm, hr⟩ := (exactModNat_iff p.val ν).mpr
    ⟨completion_kernel_div p c hc, completion_cokernel_div p c hc⟩
  have hJA (a : A) : a ∈ J • (⊤ : Submodule A A) ↔ π a = 0 := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.Quotient.eq_zero_iff_mem]
  have hJB (b : B) : b ∈ J • (⊤ : Submodule A B) ↔ ρ b = 0 := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.eq_zero_iff_mem]
  apply exactModNat_lift J G.locallyPrincipal.fg (G.fg_J p) p.val (G.le_radical p)
    f hA hB hregA hregB
  · intro x hx hfx
    apply (hJA x).mpr
    apply hl
    · rw [← map_nsmul, hx, map_zero]
    · apply e.injective
      rw [hmap, map_zero, hfx, map_zero]
  · intro x y hxy
    have heq : ν (π x) = p.val • e.symm (ρ y) := by
      apply e.injective
      rw [hmap, map_nsmul, e.apply_symm_apply, hxy, map_nsmul]
    obtain ⟨z, hz, hz'⟩ := hm (π x) _ heq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨a, (hJA _).mpr ?_, (hJB _).mpr ?_⟩
    · rw [map_sub, map_nsmul, sub_eq_zero]
      exact hz.symm
    · rw [map_sub, sub_eq_zero, ← hmap, hz', e.apply_symm_apply]
  · intro y
    obtain ⟨a, b, hab⟩ := hr (e.symm (ρ y))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e b)
    refine ⟨x, z, (hJB _).mpr ?_⟩
    rw [map_sub, map_add, map_nsmul, sub_eq_zero]
    change ρ z = e b at hz
    rw [← hmap, hz, ← map_nsmul, ← map_add, ← hab, e.apply_symm_apply]

end

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. At a bounded prime B_p is the ordinary
(p,I)-adic completion in degree zero, with its structural map from A. -/
theorem comparison_discrete (hb : G.BoundedAtPrime p) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    ∃ e : G.Bp p ≅ S.obj (ModuleCat.of A B),
      (completionUnit H _).app (S.obj (ModuleCat.of A A)) ≫ e.hom =
        S.map (ModuleCat.ofHom (AdicCompletion.of H A)) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let M := S.obj (ModuleCat.of A A)
  let N := S.obj (ModuleCat.of A B)
  let η := (completionUnit H ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)).app M
  let f := S.map (ModuleCat.ofHom (AdicCompletion.of H A))
  have href := completion_reflection H ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
  have hB : IsAdicComplete H B := AdicCompletion.isAdicComplete
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
  have hN : _root_.IsDerivedComplete H N := moduleDerivedComplete_of_adicComplete H B
  have hBp : _root_.IsDerivedComplete H (G.Bp p) := href.1 M
  obtain ⟨hk, hq⟩ := (exactModNat_iff p.val (AdicCompletion.of H A)).mp (G.completion_exactModNat p hb)
  have hp : (p.val : A) ∈ H := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hf (E : DerivedCategory (ModuleCat.{u} A)) (hc : _root_.IsDerivedComplete H E) :
      Function.Bijective (fun g : N ⟶ E => f ≫ g) :=
    completion_hom_bijective p.val _ hk hq (hc _ hp)
  obtain ⟨a, ha⟩ := (href.2 M N hN).surjective f
  obtain ⟨b, hb'⟩ := (hf _ hBp).surjective η
  have ha' : η ≫ a = f := ha
  have hb'' : f ≫ b = η := hb'
  refine ⟨⟨a, b, (href.2 M _ hBp).injective ?_, (hf N hN).injective ?_⟩, ha'⟩
  · change η ≫ (a ≫ b) = η ≫ 𝟙 _
    rw [← Category.assoc, ha', hb'', Category.comp_id]
  · change f ≫ (b ≫ a) = f ≫ 𝟙 _
    exact (Category.assoc f b a).symm.trans
      ((congrArg (fun k : M ⟶ G.Bp p => k ≫ a) hb'').trans
        (ha'.trans (Category.comp_id f).symm))

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. Every torsion bound on the Cartier quotient
continues to hold on the completed Cartier quotient. -/
theorem comparison_torsionBound (c : ℕ) (hc : TorsionBound p c Q) :
    TorsionBound p c (B ⧸ D) := by
  obtain ⟨e, _⟩ := G.comparison_quotient p ⟨c, hc⟩
  intro x ⟨n, hn, hx⟩
  apply e.symm.injective
  rw [map_nsmul, map_zero]
  apply torsionBound_completion p Q c hc
  exact ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩

/-- Paper: Complete Theorem II.3.6.2.2, p. 194. The extended δ-ring and the extension of J_p
give a bounded Bhatt–Scholze prism. -/
theorem comparison_boundedPrism (hb : G.BoundedAtPrime p) :
    letI := G.completedDeltaRing p hb
    ∃ P : Prism p.val B, P.ideal = D ∧ P.IsBounded := by
  let := G.completedDeltaRing p hb
  let f := algebraMap A B
  let hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
  let : Module.Invertible A (G.J p) := G.cartier p
  have hD := completed_ideal_invertible H (G.J p) (G.completed_cartier_exact p hb).1
  have he : (Ideal.map f H).radical = (Ideal.span {(p.val : B)} ⊔ D).radical := by
    simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, f] using
      radical_map_congr _ _ (G.radical_eq p) f
  have hC : IsAdicComplete (Ideal.map f H) B :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hH)
  have hcomplete : TauCeti.IsDerivedComplete (Ideal.span {(p.val : B)} ⊔ D) B := by
    apply TauCeti.isDerivedComplete_iff.mpr
    intro a ha
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (he.ge (Ideal.le_radical ha))
    have h := (TauCeti.IsDerivedComplete.of_isAdicComplete (I := Ideal.map f H) (M := B)).bijective hn
    rw [← seqTelescope_const] at h ⊢
    exact seqTelescope_of_pow h
  have hφ : (DeltaRing.frobenius p.val B).comp f = f.comp (G.phi p) := by
    ext1 a
    simp only [RingHom.comp_apply, DeltaRing.frobenius_apply, f, GlobalPrism.phi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special p a, map_add, map_pow, map_mul, map_natCast]
    rw [show DeltaRing.delta p.val ((algebraMap A B) a) = _ from G.completedDeltaRing_apply p hb a]
  have hp := Ideal.mem_map_of_mem f (G.prime_mem p)
  change f (p.val : A) ∈ Ideal.map f (G.J p ⊔ (G.J p).map (G.phi p)) at hp
  rw [Ideal.map_sup, Ideal.map_map, ← hφ, ← Ideal.map_map, map_natCast] at hp
  let P : Prism p.val B := ⟨D, hD, hcomplete, hp⟩
  obtain ⟨c, hc⟩ := hb
  refine ⟨P, rfl, P.isBounded_iff.mpr ⟨c, fun x ⟨m, hm⟩ => ?_⟩⟩
  have ht := G.comparison_torsionBound p c hc x
  have hz : p.val ^ (m + 1) • x = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow, pow_succ', mul_assoc, hm, mul_zero]
  simpa only [nsmul_eq_mul, Nat.cast_pow] using ht ⟨m + 1, Nat.succ_pos _, hz⟩

end GlobalPrism

section

private theorem derivedCompleteModule_bot :
    IsDerivedCompleteModule (⊥ : Ideal A) (ModuleCat.of A A) := by
  intro a ha
  obtain rfl : a = 0 := ha
  apply isDerivedCompleteAt_of_isNilpotent
  simp only [zero_smul, IsNilpotent.zero]

end

/-- Paper: Complete Example II.3.6.3.1, p. 195. The binomial integers give a bounded global prism
with zero integral ideal and Cartier ideals (p). Its canonical δ at 2 takes the
value −1 on 2, and each Cartier quotient has nonzero p-torsion. -/
theorem crystallineGlobalPrism_exists :
    ∃ G : GlobalPrism ℤ, G.lambda = PreLambdaStructure.binomial ℤ ∧ G.I = ⊥ ∧
      G.Bounded ∧ canonicalDelta G.lambda ⟨2, Nat.prime_two⟩ 2 = -1 ∧
      ∀ p : Nat.Primes, G.J p = Ideal.span {(p.val : ℤ)} ∧ G.phi p = RingHom.id ℤ ∧
        TorsionBound p 1 (ℤ ⧸ G.J p) ∧ ¬ TorsionBound p 0 (ℤ ⧸ G.J p) := by
  let Λ := PreLambdaStructure.binomial ℤ
  have hs : Λ.IsSpecial := PreLambdaStructure.isSpecial_binomial_int
  let J (p : Nat.Primes) := Ideal.span {(p.val : ℤ)}
  have hp0 (p : Nat.Primes) : (p.val : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hcartier (p : Nat.Primes) : Module.Invertible ℤ (J p) := by
    let f := LinearMap.toSpanSingleton ℤ ℤ (p.val : ℤ)
    have hf : Function.Injective f := fun x y hxy => mul_right_cancel₀ (hp0 p) hxy
    have hr : f.range = J p := LinearMap.range_toSpanSingleton _
    exact Module.Invertible.congr (LinearEquiv.ofInjective f hf ≪≫ₗ LinearEquiv.ofEq _ _ hr)
  let G : GlobalPrism ℤ :=
    { lambda := Λ
      special := hs
      I := ⊥
      J := J
      locallyPrincipal := ⟨{1}, by simp, fun f _ => by rw [Ideal.map_bot]; infer_instance⟩
      complete := derivedCompleteModule_bot
      cartier := hcartier
      map_I_le := fun _ => by rw [Ideal.map_bot]; exact bot_le
      le_radical := fun _ => le_sup_left.trans Ideal.le_radical
      prime_mem := fun _ => Submodule.mem_sup_left (Ideal.mem_span_singleton_self _) }
  have hbound (p : Nat.Primes) : TorsionBound p 1 (ℤ ⧸ J p) := by
    have hzero : (p.val : ℤ ⧸ J p) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (J p))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    intro x _
    rw [pow_one, ← Nat.cast_smul_eq_nsmul (ℤ ⧸ J p), hzero, zero_smul]
  have hdelta := adams_eq_pow_add_delta Λ hs ⟨2, Nat.prime_two⟩ (2 : ℤ)
  have htwo : canonicalDelta Λ ⟨2, Nat.prime_two⟩ 2 = -1 := by
    have had : Λ.adams 2 2 = 2 := PreLambdaStructure.binomial_adams_apply (by decide) _
    change Λ.adams 2 2 = (2 : ℤ) ^ 2 + 2 * canonicalDelta Λ ⟨2, Nat.prime_two⟩ 2 at hdelta
    rw [had] at hdelta
    linarith
  refine ⟨G, rfl, rfl, fun p => ⟨1, hbound p⟩, htwo, fun p => ⟨rfl, ?_, hbound p, ?_⟩⟩
  · ext x
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom, RingHom.id_apply]
    exact PreLambdaStructure.binomial_adams_apply p.property.ne_zero x
  · intro h
    have hp : (p.val : ℤ ⧸ J p) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (J p))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h1 := h 1 ⟨1, Nat.one_pos, by
      rw [pow_one, ← Nat.cast_smul_eq_nsmul (ℤ ⧸ J p), hp, zero_smul]⟩
    rw [pow_zero, one_nsmul] at h1
    have hu : IsUnit (p.val : ℤ) := isUnit_iff_dvd_one.mpr
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))
    have hv := Int.isUnit_iff_natAbs_eq.mp hu
    exact p.property.ne_one (by simpa only [Int.natAbs_natCast] using hv)

section

universe w

private theorem locallyPrincipal_span_singleton {S : Type*} [CommRing S] (s : S) :
    IsLocallyPrincipal (Ideal.span {s}) := by
  refine ⟨{1}, by simp, fun f _ => ?_⟩
  rw [Ideal.map_span, Set.image_singleton]
  infer_instance

private theorem invertible_span_regular {S : Type*} [CommRing S] {s : S} (hs : IsLeftRegular s) :
    Module.Invertible S (Ideal.span {s}) := by
  let f := LinearMap.toSpanSingleton S S s
  have hf : Function.Injective f := fun x y h => hs (by
    change x * s = y * s at h
    simpa only [mul_comm s] using h)
  exact Module.Invertible.congr
    (LinearEquiv.ofInjective f hf ≪≫ₗ LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton s))

end

section

open MvPolynomial
private theorem adamsPolynomial_coordinates {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

private theorem lambda_image_eq {S S' T : Type*} [CommRing S] [CommRing S'] [CommRing T] [IsAddTorsionFree T]
    (L : PreLambdaStructure S) (L' : PreLambdaStructure S') (f : S →+* T) (g : S' →+* T) (a : S) (b : S')
    (hab : ∀ n, n ≠ 0 → f (L.adams n a) = g (L'.adams n b)) (k : ℕ) :
    f (L.lambda k a) = g (L'.lambda k b) := by
  cases k with
  | zero => simp only [L.lambda_zero, L'.lambda_zero, map_one]
  | succ k =>
    apply congrFun (adamsPolynomial_coordinates ?_) k
    intro n hn
    have h := hab n hn
    rw [L.adams_eq_aeval_lambdaAdamsPoly, L'.adams_eq_aeval_lambdaAdamsPoly] at h
    exact (comp_aeval_apply _ f.toIntAlgHom _).symm.trans
      (h.trans (comp_aeval_apply _ g.toIntAlgHom _))

-- Every pair lifts to a common chart. Torsion-freeness makes the lifted λ-coordinates
-- independent of the chosen chart, by the Newton identities.
private theorem specialLambda_of_charts {S T : Type*} [CommRing S] [CommRing T] [IsAddTorsionFree T]
    (L : PreLambdaStructure S) (hs : L.IsSpecial) (ψ : ℕ → T →+* T)
    (cover : ∀ x y : T, ∃ (f : S →+* T) (a b : S), f a = x ∧ f b = y ∧
      ∀ n, n ≠ 0 → ∀ s, f (L.adams n s) = ψ n (f s)) :
    ∃ Λ : PreLambdaStructure T, Λ.IsSpecial ∧ ∀ n, n ≠ 0 → ∀ x, Λ.adams n x = ψ n x := by
  choose f a b ha hb hψ using cover
  let l (k : ℕ) (x : T) := f x x (L.lambda k (a x x))
  have hl (x y : T) (s : S) (k : ℕ) : l k (f x y s) = f x y (L.lambda k s) := by
    apply lambda_image_eq
    intro n hn
    rw [hψ _ _ n hn, ha, hψ _ _ n hn]
  let Λ : PreLambdaStructure T :=
    { lambda := l
      lambda_zero := fun x => by simp only [l, L.lambda_zero, map_one]
      lambda_one := fun x => by simp only [l, L.lambda_one, ha]
      lambda_add := fun k x y => by
        let g := f x y
        have hx : g (a x y) = x := ha x y
        have hy : g (b x y) = y := hb x y
        calc
          l k (x + y) = l k (g (a x y + b x y)) := by rw [map_add, hx, hy]
          _ = g (L.lambda k (a x y + b x y)) := hl _ _ _ _
          _ = _ := by simp only [L.lambda_add, map_sum, map_mul]; simp only [g, ← hl, ha, hb] }
  let F (x y : T) : PreLambdaHom L Λ :=
    { toRingHom := f x y
      map_lambda' := fun k s => (hl x y s k).symm }
  have hF (x y : T) (s : S) : F x y s = f x y s := rfl
  refine ⟨Λ, ?_, ?_⟩
  · refine ⟨map_one (F 0 0) ▸ (F 0 0).map_isLine hs.isLine_one, fun k x y => ?_, fun n m x => ?_⟩
    · let g := F x y
      have hx : g (a x y) = x := ha _ _
      have hy : g (b x y) = y := hb _ _
      have h := congrArg g (hs.lambda_mul k (a x y) (b x y))
      simpa only [g.map_lambda, map_mul, g.map_aeval_lambda_sumElim, hx, hy] using h
    · let g := F x x
      have hx : g (a x x) = x := ha _ _
      simpa only [g.map_lambda, g.map_aeval_lambda, hx] using
        congrArg g (hs.lambda_lambda n m (a x x))
  · intro n hn x
    have h := (F x x).map_adams n (a x x)
    simpa only [hF, ha, hψ _ _ n hn] using h.symm

end

section
open PowerSeries
local notation "PS" => PowerSeries ℤ
local notation "t" => (PowerSeries.X : PS)
local notation "q" => (1 + t)
local notation "K" => (fun k : ℕ => Ideal.span {t ^ k})
local notation "π" => (fun k : ℕ => Ideal.Quotient.mk (K k))

private theorem jet_eq (k : ℕ) (f g : PS) :
    π k f = π k g ↔ ∀ i < k, coeff i f = coeff i g := by
  simp only [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem jet_torsionFree (k : ℕ) : IsAddTorsionFree (PS ⧸ K k) := by
  refine ⟨fun n hn x y _ h => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_nsmul, ← map_nsmul, jet_eq] at h
  apply (jet_eq k a b).mpr
  intro i hi
  apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
  simpa only [map_nsmul] using h i hi

/-- The polynomial λ-operations descend to each jet. Compatibility identifies their coefficients
with the coefficients of a unique operation on power series. -/
private theorem toricLambda_exists :
    ∃ Λ : PreLambdaStructure PS, Λ.IsSpecial ∧ ∀ (p : Nat.Primes) (f : PS),
      Λ.adams p.val f = subst (q ^ p.val - 1) f := by
  obtain ⟨U, _, _⟩ := Masullo.ADII.empty_setup
  let L := U.lambda
  let evalQ := (Polynomial.coeToPowerSeries.algHom ℤ).toRingHom.comp
    (Polynomial.taylorEquiv (1 : ℤ)).toRingEquiv.toRingHom
  have hX : evalQ Polynomial.X = q := by
    change (((Polynomial.taylor (1 : ℤ)) Polynomial.X : Polynomial ℤ) : PS) = _
    simp [Polynomial.taylor_apply, add_comm]
  have ha (n : ℕ) : HasSubst (q ^ n - 1) := HasSubst.of_constantCoeff_zero' (by simp)
  let φ (n : ℕ) : PS →+* PS := (substAlgHom (R := ℤ) (ha n)).toRingHom
  have hφ (n : ℕ) : φ n t = q ^ n - 1 := substAlgHom_X (ha n)
  have hψ (n : ℕ) (hn : n ≠ 0) (f : Polynomial ℤ) :
      evalQ (L.adams n f) = φ n (evalQ f) := by
    let ψ := U.special.adamsRingHom hn
    have he : evalQ.comp ψ = (φ n).comp evalQ := by
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      have hψX : ψ Polynomial.X = Polynomial.X ^ n := by
        rw [show ψ Polynomial.X = L.adams n Polynomial.X from congrFun (U.special.coe_adamsRingHom hn) _]
        simpa only [Algebra.algebraMap_self, RingHom.id_apply] using U.adams_q n hn
      simp only [RingHom.comp_apply, hψX, map_pow, hX, map_add, map_one, hφ]
      ring
    exact (congrArg evalQ (congrFun (U.special.coe_adamsRingHom hn) f)).symm.trans
      (RingHom.congr_fun he f)
  let rep (k : ℕ) (x : PS) := (Polynomial.taylorEquiv (1 : ℤ)).symm (trunc k x)
  have hr (k : ℕ) (x : PS) : π k (evalQ (rep k x)) = π k x := by
    apply (jet_eq k _ _).mpr
    intro i hi
    change coeff i ((Polynomial.coeToPowerSeries.algHom ℤ)
      (Polynomial.taylorEquiv (1 : ℤ) ((Polynomial.taylorEquiv (1 : ℤ)).symm (trunc k x)))) = _
    rw [AlgEquiv.apply_symm_apply, Polynomial.coeToPowerSeries.algHom_apply]
    exact coeff_coe_trunc_of_lt hi
  let ψ (k n : ℕ) := Ideal.quotientMap (K k) (φ n) (I := K k) (by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change φ n (t ^ k) ∈ K k
    rw [map_pow, hφ, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) _)
  let f (k : ℕ) := (π k).comp evalQ
  have cfg (k) : IsAddTorsionFree (PS ⧸ K k) := jet_torsionFree k
  have hc (k n : ℕ) (hn : n ≠ 0) (s : Polynomial ℤ) :
      f k (L.adams n s) = ψ k n (f k s) := by
    simp only [f, RingHom.comp_apply, ψ, Ideal.quotientMap_mk, hψ n hn]
  have hsur (k : ℕ) : Function.Surjective (f k) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨rep k y, hr k y⟩
  have hjet (k : ℕ) := specialLambda_of_charts L U.special (ψ k) (fun x y => by
    obtain ⟨a, ha⟩ := hsur k x
    obtain ⟨b, hb⟩ := hsur k y
    exact ⟨f k, a, b, ha, hb, hc k⟩)
  choose J hJ hJψ using hjet
  have hcoord (k n : ℕ) (s : Polynomial ℤ) : f k (L.lambda n s) = (J k).lambda n (f k s) :=
    lambda_image_eq L (J k) (f k) (RingHom.id _) s (f k s) (fun r h => (hc k r h s).trans
      (hJψ k r h _).symm) n
  let l (n : ℕ) (x : PS) := mk fun i => coeff i (evalQ (L.lambda n (rep (i+1) x)))
  have hl (k n : ℕ) (x : PS) : π k (l n x) = (J k).lambda n (π k x) := by
    calc
      _ = f k (L.lambda n (rep k x)) := by
        apply (jet_eq k _ _).mpr
        intro i hi
        simp only [l, coeff_mk]
        apply (jet_eq (i+1) _ _).mp _ i i.lt_succ_self
        change f (i+1) _ = f (i+1) _
        rw [hcoord, hcoord]
        apply congrArg ((J (i+1)).lambda n)
        apply (jet_eq (i+1) _ _).mpr
        intro j hj
        exact ((jet_eq _ _ _).mp (hr (i+1) x) j hj).trans
          ((jet_eq _ _ _).mp (hr k x) j (by omega)).symm
      _ = _ := (hcoord k n _).trans (congrArg ((J k).lambda n) (hr k x))
  have hsep {x y : PS} (h : ∀ k : ℕ, π k x = π k y) : x = y :=
    PowerSeries.ext fun i => (jet_eq (i+1) x y).mp (h (i+1)) i i.lt_succ_self
  let Λ : PreLambdaStructure PS :=
    { lambda := l
      lambda_zero := fun x => hsep fun k => by rw [hl, (J k).lambda_zero, map_one]
      lambda_one := fun x => hsep fun k => by rw [hl, (J k).lambda_one]
      lambda_add := fun n x y => hsep fun k => by
        simp only [hl, map_add, (J k).lambda_add, map_sum, map_mul] }
  let F (k : ℕ) : PreLambdaHom Λ (J k) := { toRingHom := π k, map_lambda' := hl k }
  have hF (k : ℕ) (x : PS) : F k x = π k x := rfl
  refine ⟨Λ, ?_, fun p x => hsep fun k => ?_⟩
  · refine ⟨(Λ.isLine_iff).mpr (fun n hn => hsep fun k => ?_), fun n x y => hsep fun k => ?_,
      fun n m x => hsep fun k => ?_⟩
    · rw [← hF, (F k).map_lambda, map_one, (hJ k).isLine_one.lambda_eq_zero hn, map_zero]
    · change F k _ = F k _
      rw [(F k).map_lambda, map_mul, (hJ k).lambda_mul, (F k).map_aeval_lambda_sumElim]
    · change F k _ = F k _
      rw [(F k).map_lambda, (F k).map_lambda, (hJ k).lambda_lambda, (F k).map_aeval_lambda]
  · rw [← hF, (F k).map_adams, hJψ k _ p.property.ne_zero, hF]
    change ψ k p.val (π k x) = _
    simp only [ψ, Ideal.quotientMap_mk]
    exact congrArg (π k) (congrFun (coe_substAlgHom (R := ℤ) (ha p.val)) x)
end

section Cyclotomic

local notation "R" => PowerSeries ℤ
local notation "t" => (PowerSeries.X : R)
local notation "q" => (1 + t)

section

open PowerSeries

private theorem toric_parameter_ne_zero (k : Type*) [Field k] {m : ℕ} (hm : 0 < m) :
    (1 + X : PowerSeries k) ^ m - 1 ≠ 0 := by
  intro he
  have hp : (Polynomial.X + Polynomial.C (1 : k)) ^ m = 1 := by
    apply Polynomial.coe_injective k
    simpa only [Polynomial.C_1, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_one, add_comm] using sub_eq_zero.mp he
  have hd := congrArg Polynomial.natDegree hp
  rw [(Polynomial.monic_X_add_C (1 : k)).natDegree_pow, Polynomial.natDegree_X_add_C,
    Polynomial.natDegree_one] at hd
  omega

private theorem toric_reduction (p : Nat.Primes) {m : ℕ} (hm : 0 < m) :
    let π := PowerSeries.map (Int.castRingHom (ZMod p.val))
    π (QCrys.qInteger (q ^ m) p.val) = π (q ^ m - 1) ^ (p.val - 1) ∧
      π (q ^ m - 1) ≠ 0 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let π := PowerSeries.map (Int.castRingHom (ZMod p.val))
  let : CharP (PowerSeries (ZMod p.val)) p.val := charP_of_injective_ringHom PowerSeries.C_injective _
  have hn : π (q ^ m - 1) ≠ 0 := by
    simpa only [π, map_sub, map_pow, map_one, map_add, map_X] using toric_parameter_ne_zero (ZMod p.val) hm
  refine ⟨mul_right_cancel₀ hn ?_, hn⟩
  rw [← map_mul, QCrys.qInteger_mul_sub_one, ← pow_succ, Nat.sub_add_cancel p.property.one_le,
    map_sub, map_pow, map_one, map_sub, map_one, sub_pow_char, one_pow]

private theorem toric_ker_reduction (p : Nat.Primes) (f : R) :
    PowerSeries.map (Int.castRingHom (ZMod p.val)) f = 0 ↔ (p.val : R) ∣ f := by
  let π := PowerSeries.map (Int.castRingHom (ZMod p.val))
  constructor
  · intro he
    have hd (n : ℕ) : (p.val : ℤ) ∣ coeff n f := by
      have h := congrArg (coeff n) he
      simpa only [coeff_map, map_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] using h
    choose b hb using hd
    refine ⟨mk b, PowerSeries.ext fun n => ?_⟩
    rw [← map_natCast (C : ℤ →+* R), coeff_C_mul, coeff_mk, hb]
  · rintro ⟨b, rfl⟩
    have hp : (p.val : PowerSeries (ZMod p.val)) = 0 := by
      rw [← map_natCast (C : ZMod p.val →+* _), ZMod.natCast_self, map_zero]
    rw [map_mul, map_natCast, hp, zero_mul]

private theorem regular_quotient_of_reduction (p : Nat.Primes) (z : R)
    (hz : PowerSeries.map (Int.castRingHom (ZMod p.val)) z ≠ 0) :
    IsLeftRegular (p.val : R ⧸ Ideal.span {z}) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let π := PowerSeries.map (Int.castRingHom (ZMod p.val))
  let ρ := Ideal.Quotient.mk (Ideal.span {z})
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro y hy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : ρ ((p.val : R) * a) = 0 := by simpa only [map_mul, map_natCast] using hy
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hp : π (p.val : R) = 0 := (toric_ker_reduction p _).mpr dvd_rfl
  have h := congrArg π hb
  rw [map_mul, map_mul, hp, zero_mul, eq_comm, mul_eq_zero] at h
  obtain ⟨b', rfl⟩ := (toric_ker_reduction p b).mp (h.resolve_left hz)
  have hp' : (p.val : R) ≠ 0 := fun h => p.property.ne_zero (by simpa using congrArg PowerSeries.constantCoeff h)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact ⟨b', mul_left_cancel₀ hp' (hb.trans (mul_left_comm _ _ _))⟩

private theorem toric_level (Λ : PreLambdaStructure R) (hs : Λ.IsSpecial)
    (hψ : ∀ (p : Nat.Primes) (f : R), Λ.adams p.val f = subst (q ^ p.val - 1) f)
    (m : ℕ) (hm : 0 < m) :
    ∃ G : GlobalPrism R, G.lambda = Λ ∧ G.I = Ideal.span {q ^ m - 1} ∧
      G.Bounded ∧ G.IsICrystalline ∧ ∀ p : Nat.Primes,
        G.J p = Ideal.span {QCrys.qInteger (q ^ m) p.val} ∧
        G.I.map (G.phi p) = G.I * G.J p ∧ TorsionBound p 0 (R ⧸ G.J p) := by
  let u := q ^ m
  let h := u - 1
  let d (p : Nat.Primes) := QCrys.qInteger u p.val
  let φ (p : Nat.Primes) := hs.adamsRingHom p.property.ne_zero
  have hφ (p : Nat.Primes) : φ p u = u ^ p.val := by
    have ha : HasSubst (q ^ p.val - 1) := HasSubst.of_constantCoeff_zero' (by simp)
    have hq : φ p q = q ^ p.val := by
      rw [map_add, map_one]
      rw [show φ p t = Λ.adams p.val t from congrFun (hs.coe_adamsRingHom _) _, hψ,
        subst_X ha, add_comm, sub_add_cancel]
    dsimp only [u]
    rw [map_pow, hq, ← pow_mul, ← pow_mul, Nat.mul_comm]
  let I := Ideal.span {h}
  let J (p : Nat.Primes) := Ideal.span {d p}
  have hfac (p : Nat.Primes) : I.map (φ p) = I * J p := by
    simp only [I, J, h, Ideal.map_span, Set.image_singleton, map_sub, map_one, hφ,
      Ideal.span_singleton_mul_span_singleton, mul_comm (u - 1), d, QCrys.qInteger_mul_sub_one]
  have hlev (p : Nat.Primes) {r : ℕ} (hr : r ≤ p.val - 1) :
      J p ≤ Ideal.span {(p.val : R)} ⊔ I ^ r := by
    have hred := (toric_reduction p hm).1
    have hd : d p - h ^ (p.val - 1) ∈ Ideal.span {(p.val : R)} := by
      apply Ideal.mem_span_singleton.mpr
      apply (toric_ker_reduction p _).mp
      rw [map_sub, map_pow, sub_eq_zero]
      exact hred
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← sub_add_cancel (d p) (h ^ (p.val - 1))]
    exact Submodule.add_mem_sup hd (Ideal.pow_le_pow_right hr
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self h) _))
  have hnonzero (p : Nat.Primes) :
      PowerSeries.map (Int.castRingHom (ZMod p.val)) (d p) ≠ 0 := by
    let : Fact p.val.Prime := ⟨p.property⟩
    exact (toric_reduction p hm).1 ▸ pow_ne_zero _ (toric_reduction p hm).2
  have hbound (p : Nat.Primes) : TorsionBound p 0 (R ⧸ J p) := by
    intro x ⟨n, _, hx⟩
    rw [pow_zero, one_nsmul]
    rw [nsmul_eq_mul, Nat.cast_pow] at hx
    exact (regular_quotient_of_reduction p _ (hnonzero p)).pow n (hx.trans (mul_zero _).symm)
  have hI : I ≤ Ideal.span {t} := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_span_singleton.mpr
    apply X_dvd_iff.mpr
    simp [h, u]
  let G : GlobalPrism R :=
    { lambda := Λ
      special := hs
      I := I
      J := J
      locallyPrincipal := locallyPrincipal_span_singleton h
      complete := fun a ha => moduleDerivedComplete_of_adicComplete (Ideal.span {t}) R a (hI ha)
      cartier := fun p => invertible_span_regular (s := d p) (IsRegular.of_ne_zero' (by
        intro he
        apply hnonzero p
        rw [he, map_zero])).left
      map_I_le := fun p => (hfac p).le.trans Ideal.mul_le_right
      le_radical := fun p => by
        have he := hlev p (r := 1) (by have := p.property.two_le; omega)
        rw [pow_one] at he
        exact he.trans Ideal.le_radical
      prime_mem := fun p => by
        change (p.val : R) ∈ J p ⊔ (J p).map (φ p)
        have he := QCrys.natCast_mem_span_qInteger_qInteger_pow u p.val
        simpa only [J, Ideal.map_span, Set.image_singleton, ← Ideal.span_insert, d,
          QCrys.map_qInteger, hφ] using he }
  refine ⟨G, rfl, rfl, fun p => ⟨0, hbound p⟩, ?_, fun p => ⟨rfl, hfac p, hbound p⟩⟩
  intro r _
  apply (Set.finite_le_nat r).of_injOn (f := fun p : Nat.Primes => p.val)
  · intro p hp
    by_contra hn
    exact hp (hlev p (by change ¬ p.val ≤ r at hn; omega))
  · exact fun _ _ _ _ he => Subtype.ext he

end

/-- Paper: Complete Example II.3.6.3.2, p. 195. On ℤ[[t]] the substitutions q ↦ q^p, the
regular parameter t and the divisors ([p]_q) jointly realize all the global
prism, boundedness, factorization and I-crystallinity hypotheses. Each
Cartier quotient is p-torsion-free and the integral fibre is torsion-free. -/
theorem cyclotomicGlobalPrism_exists :
    ∃ G : GlobalPrism R, G.I = Ideal.span {t} ∧ IsLeftRegular t ∧
      IsAddTorsionFree (R ⧸ G.I) ∧ G.Bounded ∧ G.IsICrystalline ∧
      ∀ p : Nat.Primes, G.J p = Ideal.span {QCrys.qInteger q p.val} ∧
        (∀ f : R, G.phi p f = PowerSeries.subst (q ^ p.val - 1) f) ∧
        G.I.map (G.phi p) = G.I * G.J p ∧ TorsionBound p 0 (R ⧸ G.J p) := by
  obtain ⟨Λ, hs, hψ⟩ := toricLambda_exists
  obtain ⟨G, hΛ, hI, hb, hcrys, hJ⟩ := toric_level Λ hs hψ 1 Nat.one_pos
  simp only [pow_one, add_sub_cancel_left] at hI hJ
  refine ⟨G, hI, (IsRegular.of_ne_zero PowerSeries.X_ne_zero).left, ?_, hb, hcrys, fun p =>
    ⟨(hJ p).1, fun f => ?_, (hJ p).2⟩⟩
  · rw [hI]
    have ht := jet_torsionFree 1
    change IsAddTorsionFree (R ⧸ Ideal.span {t ^ 1}) at ht
    rwa [pow_one] at ht
  · rw [GlobalPrism.phi, G.special.coe_adamsRingHom, hΛ, hψ]

section

open PowerSeries

private theorem mem_span_C_X_pow_iff {T : Type*} [CommRing T] (a : T)
    (n : ℕ) (f : PowerSeries T) :
    f ∈ Ideal.span {C a, X} ^ n ↔ ∀ k, a ^ (n - k) ∣ coeff k f := by
  let I : Ideal (PowerSeries T) := Ideal.span {C a, X}
  have hC : C a ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hX : X ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hconst : I ≤ (Ideal.span {a}).comap (constantCoeff : PowerSeries T →+* T) := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · show constantCoeff (C a) ∈ Ideal.span {a}
      rw [constantCoeff_C]
      exact Ideal.mem_span_singleton_self _
    · show constantCoeff (X : PowerSeries T) ∈ Ideal.span {a}
      rw [constantCoeff_X]
      exact zero_mem _
  constructor
  · intro hf
    induction n generalizing f with
    | zero => simp only [Nat.zero_sub, pow_zero, one_dvd, implies_true]
    | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun g hg h hh k => ?_) fun g h hg hh k => ?_
      · rw [coeff_mul]
        apply Finset.dvd_sum
        intro ij hij
        have he := Finset.mem_antidiagonal.mp hij
        have hd : a ^ (1 - ij.2) ∣ coeff ij.2 h := by
          cases hm : ij.2 with
          | zero =>
            simpa only [hm, Nat.sub_zero, pow_one, coeff_zero_eq_constantCoeff_apply] using
              Ideal.mem_span_singleton.mp (hconst hh)
          | succ m => simp only [Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le m)),
              pow_zero, one_dvd]
        have hle : n + 1 - k ≤ (n - ij.1) + (1 - ij.2) := by omega
        exact (pow_dvd_pow _ hle).trans
          (by rw [pow_add]; exact mul_dvd_mul (ih g hg ij.1) hd)
      · rw [map_add]
        exact dvd_add (hg k) (hh k)
  · intro hf
    rw [eq_X_pow_mul_shift_add_trunc n f, ← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX n))
      (Ideal.sum_mem _ fun k hk => ?_)
    obtain ⟨b, hb⟩ := hf k
    rw [hb, map_mul, map_pow]
    have he := Ideal.mul_mem_mul
      (Ideal.mul_mem_right (C b) _ (Ideal.pow_mem_pow hC (n - k))) (Ideal.pow_mem_pow hX k)
    rwa [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hk).le] at he

private theorem padicInt_mod_eq_zero_iff_dvd {l : ℕ} [Fact l.Prime] (n : ℕ) (x : PadicInt l) :
    PadicInt.toZModPow n x = 0 ↔ (l : PadicInt l) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private theorem intCast_dvd_iff_padic {l : ℕ} [Fact l.Prime] (n : ℕ) (z : ℤ) :
    (l : PadicInt l) ^ n ∣ (z : PadicInt l) ↔ (l : ℤ) ^ n ∣ z := by
  rw [← padicInt_mod_eq_zero_iff_dvd, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

private theorem padicInt_span_complete (p : Nat.Primes) :
    IsAdicComplete (Ideal.span {(p.val : PadicInt p.val)}) (PadicInt p.val) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance

private theorem padicInt_powerSeries_complete (p : Nat.Primes) :
    IsAdicComplete (Ideal.span {(p.val : PowerSeries (PadicInt p.val)), PowerSeries.X})
      (PowerSeries (PadicInt p.val)) := by
  let S := PowerSeries (PadicInt p.val)
  let K : Ideal S := Ideal.span {(p.val : S), X}
  have hmem (n : ℕ) (f : S) : f ∈ K ^ n ↔
      ∀ k, (p.val : PadicInt p.val) ^ (n - k) ∣ coeff k f := by
    simpa only [map_natCast] using mem_span_C_X_pow_iff (p.val : PadicInt p.val) n f
  rw [isAdicComplete_iff]
  constructor
  · refine ⟨fun f hf => PowerSeries.ext fun k => ?_⟩
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have hd := (hmem (n + k) f).mp (by
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hf (n + k)) k
    rw [Nat.add_sub_cancel] at hd
    simpa only [map_zero] using (padicInt_mod_eq_zero_iff_dvd n _).mpr hd
  · refine ⟨fun f hf => ?_⟩
    have hdiff {m n} (hle : m ≤ n) (k) :
        (p.val : PadicInt p.val) ^ (m - k) ∣ coeff k (f m) - coeff k (f n) := by
      rw [← map_sub]
      exact (hmem m _).mp (by
        simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hf hle) k
    have hc (k : ℕ) : ∃ L : PadicInt p.val, ∀ n,
        (p.val : PadicInt p.val) ^ n ∣ coeff k (f (n + k)) - L := by
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (padicInt_span_complete p).toIsPrecomplete
        (f := fun n => coeff k (f (n + k))) (by
          intro m n hmn
          simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
            Ideal.mem_span_singleton, Nat.add_sub_cancel] using
            hdiff (Nat.add_le_add_right hmn k) k)
      exact ⟨L, fun n => by simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hL n⟩
    choose L hL using hc
    refine ⟨PowerSeries.mk L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply (hmem n _).mpr
    intro k
    rw [map_sub, coeff_mk]
    by_cases hk : k ≤ n
    · simpa only [Nat.sub_add_cancel hk] using hL k (n - k)
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hk), pow_zero]
      exact one_dvd _

/-- Paper: Complete Example II.3.6.3.2, p. 195. Completing ℤ[[t]] at (p,t) extends coefficients
to ℤ_p. The identification agrees with coefficient inclusion on every series. -/
theorem cyclotomic_completion (p : Nat.Primes) :
    let B := AdicCompletion (Ideal.span {(p.val : R), t}) R
    ∃ e : B ≃+* PowerSeries (PadicInt p.val), ∀ f : R,
      e (algebraMap R B f) = PowerSeries.map (Int.castRingHom _) f := by
  let S := PowerSeries (PadicInt p.val)
  let I : Ideal R := Ideal.span {(p.val : R), t}
  let K : Ideal S := Ideal.span {(p.val : S), PowerSeries.X}
  let f := PowerSeries.mapAlgHom (Algebra.ofId ℤ (PadicInt p.val))
  have he : I.map f.toRingHom = K := by
    simp only [I, K, f, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_natCast, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]
    rfl
  have hle : I ≤ K.comap f := Ideal.map_le_iff_le_comap.mp he.le
  have hmem (n : ℕ) (g : R) : (f g) ∈ K ^ n ↔ g ∈ I ^ n := by
    have hS := mem_span_C_X_pow_iff (p.val : PadicInt p.val) n (f g)
    have hR := mem_span_C_X_pow_iff (p.val : ℤ) n g
    simp only [map_natCast] at hS hR
    rw [hS, hR]
    simp only [f, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
    exact forall_congr' fun _ => intCast_dvd_iff_padic _ _
  have hq (n : ℕ) : Function.Bijective
      (Ideal.quotientMap (K ^ n) f.toRingHom
        ((Ideal.pow_right_mono hle n).trans (Ideal.le_comap_pow _ n))) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem n g).mp hx)
    · intro x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      let h : R := PowerSeries.mk fun k => (PowerSeries.coeff k g).appr (n - k)
      refine ⟨Ideal.Quotient.mk (I ^ n) h, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      apply (mem_span_C_X_pow_iff (p.val : PadicInt p.val) n _).mpr
      intro k
      simp only [map_sub, f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.mapAlgHom_apply,
        PowerSeries.coeff_map, h, PowerSeries.coeff_mk, Algebra.ofId_apply]
      exact dvd_sub_comm.mp
        (Ideal.mem_span_singleton.mp (PadicInt.appr_spec (n - k) (PowerSeries.coeff k g)))
  let : IsAdicComplete K S := padicInt_powerSeries_complete p
  refine ⟨(AdicCompletion.mapEquivOfBijective f hle hq).toRingEquiv.trans
    (AdicCompletion.ofAlgEquiv K).symm.toRingEquiv, fun g => ?_⟩
  show (AdicCompletion.ofAlgEquiv K).symm
    (AdicCompletion.mapEquivOfBijective f hle hq (AdicCompletion.of I R g)) = _
  rw [AdicCompletion.mapEquivOfBijective_apply f hle hq (AdicCompletion.of I R g),
    AdicCompletion.mapₐ_of, ← AdicCompletion.ofAlgEquiv_apply, AlgEquiv.symm_apply_apply]
  rfl

end

section

open Polynomial

private theorem shiftedCyclotomic_distinguished (l : ℕ) [hl : Fact l.Prime] :
    (taylor 1 (cyclotomic l (PadicInt l))).IsDistinguishedAt
      (IsLocalRing.maximalIdeal (PadicInt l)) := by
  let O := PadicInt l
  let F := cyclotomic l O
  let P := taylor 1 F
  let r := PadicInt.toZMod (p := l)
  have hP : P * X = (X + 1) ^ l - 1 := by
    have h := congrArg (compRingHom (X + 1 : Polynomial O)) (cyclotomic_prime_mul_X_sub_one O l)
    simpa only [map_mul, map_sub, map_pow, map_one, coe_compRingHom_apply, X_comp,
      one_comp, add_sub_cancel_right, P, F, taylor_apply, C_1] using h
  have hPX := congrArg (Polynomial.mapRingHom r) hP
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, map_X, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, add_pow_char, one_pow,
    add_sub_cancel_right] at hPX
  have hmod : P.map r = X ^ (l - 1) := by
    apply mul_right_cancel₀ (X_ne_zero : (X : Polynomial (ZMod l)) ≠ 0)
    rw [hPX, ← pow_succ, Nat.sub_add_cancel hl.out.one_le]
  have hdeg : P.natDegree = l - 1 := by
    rw [natDegree_taylor, natDegree_cyclotomic, Nat.totient_prime hl.out]
  refine { mem := ?_, monic := ?_ }
  · intro k hk
    have hk' : k < l - 1 := hdeg ▸ hk
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map, hmod]
    simp only [coeff_X_pow, ne_of_lt hk', ↓reduceIte]
  · simpa only [taylor_apply, ← C_1] using (cyclotomic.monic l O).comp_X_add_C 1

private theorem shiftedCyclotomic_series (l : ℕ) [Fact l.Prime] :
    ((taylor 1 (cyclotomic l (PadicInt l)) : Polynomial (PadicInt l)) :
      PowerSeries (PadicInt l)) = QCrys.qInteger (1 + PowerSeries.X) l := by
  let O := PadicInt l
  have hT : taylor 1 (X : Polynomial O) = X + 1 := by
    rw [taylor_apply, X_comp, C_1]
  let ev : Polynomial O →ₐ[O] Polynomial O := (taylorEquiv (1 : O)).toAlgHom
  show coeToPowerSeries.ringHom (ev (cyclotomic l O)) = _
  rw [cyclotomic_prime, map_sum, map_sum, QCrys.qInteger_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx : ev X = X + 1 := hT
  rw [map_pow, map_pow, hx, map_add, coeToPowerSeries.ringHom_apply, coe_X, map_one, add_comm]

private theorem cyclotomic_subst_class (p : Nat.Primes) (f : R) :
    let S := PowerSeries (PadicInt p.val)
    let qS : S := 1 + PowerSeries.X
    let J := Ideal.span {QCrys.qInteger qS p.val}
    Ideal.Quotient.mk J (PowerSeries.map (Int.castRingHom _)
      (PowerSeries.subst (q ^ p.val - 1) f : R)) =
        (PowerSeries.constantCoeff f : ℤ) := by
  let S := PowerSeries (PadicInt p.val)
  let qS : S := 1 + PowerSeries.X
  let J := Ideal.span {QCrys.qInteger qS p.val}
  let a : R := q ^ p.val - 1
  let F := (Ideal.Quotient.mk J).comp (PowerSeries.map (Int.castRingHom (PadicInt p.val)))
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [a])
  have hfa : F a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    show PowerSeries.map (Int.castRingHom (PadicInt p.val)) a ∈ J
    have hf : PowerSeries.map (Int.castRingHom (PadicInt p.val)) a = qS ^ p.val - 1 := by
      simp only [a, qS, map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
    rw [hf, ← QCrys.qInteger_mul_sub_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  show F (PowerSeries.subst a f) = (PowerSeries.constantCoeff f : ℤ)
  conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const f]
  rw [PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_X ha,
    PowerSeries.subst_C, map_add, map_mul, hfa, mul_zero, zero_add]
  have hC : (MvPowerSeries.C (PowerSeries.constantCoeff f) : R) =
      (PowerSeries.constantCoeff f : ℤ) := map_intCast PowerSeries.C _
  rw [hC, map_intCast]

/-- Paper: Complete Example II.3.6.3.2, p. 195. Over ℤ_p the Cartier quotient is the
cyclotomic algebra ℤ_p[ζ_p] with q sent to its distinguished root of Φ_p.
Substituting q^p in a series before taking its class gives its constant term. -/
theorem cyclotomic_cartierQuotient (p : Nat.Primes) :
    let S := PowerSeries (PadicInt p.val)
    let qS : S := 1 + PowerSeries.X
    let J := Ideal.span {QCrys.qInteger qS p.val}
    let F := Polynomial.cyclotomic p.val (PadicInt p.val)
    ∃ e : (S ⧸ J) ≃ₐ[PadicInt p.val] AdjoinRoot F,
      e (Ideal.Quotient.mk J qS) = AdjoinRoot.root F ∧
      ∀ f : R, e (Ideal.Quotient.mk J (PowerSeries.map (Int.castRingHom _)
        (PowerSeries.subst (q ^ p.val - 1) f : R))) =
        ((PowerSeries.constantCoeff f : ℤ) : AdjoinRoot F) := by
  let O := PadicInt p.val
  let F := cyclotomic p.val O
  let P := taylor 1 F
  let S := PowerSeries O
  let qS : S := 1 + PowerSeries.X
  let J := Ideal.span {QCrys.qInteger qS p.val}
  let : IsAdicComplete (IsLocalRing.maximalIdeal O) O :=
    inferInstanceAs (IsAdicComplete (IsLocalRing.maximalIdeal (PadicInt p.val)) (PadicInt p.val))
  have hP := shiftedCyclotomic_distinguished p.val
  have hJ : Ideal.span {(P : S)} = J := by rw [shiftedCyclotomic_series]
  let e₁ := Ideal.quotientEquivAlgOfEq O hJ
  let e₂ := hP.algEquivQuotient
  have hI : Ideal.span {P} =
      (Ideal.span {F}).map (taylorEquiv (1 : O) : Polynomial O →+* Polynomial O) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let e₃ := Ideal.quotientEquivAlg (Ideal.span {F}) (Ideal.span {P}) (taylorEquiv 1) hI
  let e : AdjoinRoot F ≃ₐ[O] S ⧸ J := (e₃.trans e₂).trans e₁
  have hq : e (AdjoinRoot.root F) = Ideal.Quotient.mk J qS := by
    show e₁ (e₂ (e₃ (Ideal.Quotient.mk (Ideal.span {F}) X))) = _
    rw [Ideal.quotientEquivAlg_mk]
    have hX : ((taylorEquiv (1 : O)) X) = X + 1 := by
      show taylor (1 : O) X = X + 1
      rw [taylor_apply, X_comp, C_1]
    rw [hX]
    have hmk : e₂ (Ideal.Quotient.mk (Ideal.span {P}) (X + 1)) =
        Ideal.Quotient.mk (Ideal.span {(P : S)}) qS := by
      show Ideal.Quotient.mk (Ideal.span {(P : S)})
        (Polynomial.coeToPowerSeries.algHom O (X + 1)) = _
      rw [Polynomial.coeToPowerSeries.algHom_apply]
      simp only [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one, map_add,
        map_one, PowerSeries.map_X, qS, add_comm]
    rw [hmk, Ideal.quotientEquivAlgOfEq_mk]
  refine ⟨e.symm, e.symm_apply_eq.mpr hq.symm, fun f => ?_⟩
  rw [cyclotomic_subst_class]
  exact map_intCast e.symm _

end

/-- Paper: Complete Example II.3.6.3.3, p. 196. At positive level m the integral ideal is
(q^m−1) and the Cartier divisor is given by the q^m-integer. These data on the
same toric λ-ring again give bounded I-crystalline global prisms. -/
theorem higherCyclotomicGlobalPrisms_exist :
    ∃ Λ : PreLambdaStructure R,
      (∀ (p : Nat.Primes) (f : R), Λ.adams p.val f = PowerSeries.subst (q ^ p.val - 1) f) ∧
      ∀ m : ℕ, 0 < m → ∃ G : GlobalPrism R,
        G.lambda = Λ ∧ G.I = Ideal.span {q ^ m - 1} ∧ G.Bounded ∧ G.IsICrystalline ∧
        ∀ p : Nat.Primes, G.J p = Ideal.span {QCrys.qInteger (q ^ m) p.val} ∧
          TorsionBound p 0 (R ⧸ G.J p) := by
  obtain ⟨Λ, hs, hψ⟩ := toricLambda_exists
  refine ⟨Λ, hψ, fun m hm => ?_⟩
  obtain ⟨G, hΛ, hI, hb, hcrys, hJ⟩ := toric_level Λ hs hψ m hm
  exact ⟨G, hΛ, hI, hb, hcrys, fun p => ⟨(hJ p).1, (hJ p).2.2⟩⟩

end Cyclotomic

section SquareZero
open TrivSqZeroExt

attribute [local instance] Module.oppositeOfCommSemiring Module.isCentralScalar_oppositeOfCommSemiring
variable {L : Type*} [CommRing L]
local notation "E" => TrivSqZeroExt ℤ L

private theorem sqLambda [IsAddTorsionFree L] :
    ∃ Λ : PreLambdaStructure E, Λ.IsSpecial ∧ ∀ (p : Nat.Primes) (x : E),
      Λ.adams p.val x = inl x.fst := by
  let : IsAddTorsionFree E := ⟨fun n hn a b _ h => TrivSqZeroExt.ext
    (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg fst h))
    (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg snd h))⟩
  let proj := (inlHom ℤ L).comp (fstHom ℤ ℤ L).toRingHom
  let ψ (n : ℕ) := if n = 1 then RingHom.id E else proj
  have hψr (n : ℕ) (hn : n ≠ 0) (b : L) : ψ n (inr b) = (inr b : E) ^ n := by
    by_cases he : n = 1
    · simp only [ψ, he, ite_true, RingHom.id_apply, pow_one]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      have hz : (inr b : E) ^ 2 = 0 := by rw [pow_two]; exact inr_mul_inr ℤ b b
      rw [show ψ n = proj from ite_eq_right he, hd, pow_add, hz, zero_mul]
      exact inl_zero L
  obtain ⟨U, _, _, _, hUX⟩ := Masullo.ADII.toric_minus_setup
  have cover (x y : E) : ∃ (f : Polynomial (Polynomial ℤ) →+* E) (a b : Polynomial (Polynomial ℤ)),
      f a = x ∧ f b = y ∧ ∀ n, n ≠ 0 → ∀ s, f (U.lambda.adams n s) = ψ n (f s) := by
    let f₁ := Polynomial.eval₂RingHom (Int.castRingHom E) (inr x.snd)
    let f := Polynomial.eval₂RingHom f₁ (inr y.snd)
    have h₁ : f (Polynomial.C Polynomial.X) = inr x.snd := by
      simp only [f, f₁, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h₂ : f Polynomial.X = inr y.snd := Polynomial.eval₂_X _ _
    have hcomm (n : ℕ) (hn : n ≠ 0) (s : Polynomial (Polynomial ℤ)) :
        f (U.lambda.adams n s) = ψ n (f s) := by
      let P := U.special.adamsRingHom hn
      have hP (a) : P a = U.lambda.adams n a := congrFun (U.special.coe_adamsRingHom _) _
      have ha : P (Polynomial.C Polynomial.X) = (Polynomial.C Polynomial.X) ^ n := by
        rw [hP]
        exact U.adams_q n hn
      have he : f.comp P = (ψ n).comp f := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
          simp only [RingHom.comp_apply, ha, map_pow, h₁, hψr n hn]
        · simp only [RingHom.comp_apply, hP, hUX n hn, map_pow, h₂, hψr n hn]
      rw [← hP]
      exact RingHom.congr_fun he s
    have int_eq (z : ℤ) : (z : E) = inl z := by
      simpa only [Int.cast_id] using (inl_intCast (M := L) (R := ℤ) z).symm
    have hx : f ((x.fst : Polynomial (Polynomial ℤ)) + Polynomial.C Polynomial.X) = x := by
      rw [map_add, map_intCast, int_eq, h₁, inl_fst_add_inr_snd_eq]
    have hy : f ((y.fst : Polynomial (Polynomial ℤ)) + Polynomial.X) = y := by
      rw [map_add, map_intCast, int_eq, h₂, inl_fst_add_inr_snd_eq]
    exact ⟨f, _, _, hx, hy, hcomm⟩
  obtain ⟨Λ, hs, hΛ⟩ := specialLambda_of_charts U.lambda U.special ψ cover
  exact ⟨Λ, hs, fun p x => (hΛ _ p.property.ne_zero x).trans (by simp only [ψ, ite_eq_right p.property.ne_one]; rfl)⟩
private theorem square_prism (ℓ : Nat.Primes) [IsAddTorsionFree L]
    (v : L) (hv : (ℓ.val : L) * v = 1) (hinj : Function.Injective (Int.castRingHom L)) :
    ∃ G : GlobalPrism E, G.I = Ideal.span {inr (1 : L)} ∧ G.I ^ 2 = ⊥ ∧ G.Bounded ∧
      (∀ c : ℕ, ¬ TorsionBound ℓ c (E ⧸ G.I)) ∧ ∀ p : Nat.Primes,
      G.J p = Ideal.span {(p.val : E)} ∧ TorsionBound p 1 (E ⧸ G.J p) ∧
      ∀ x : E, G.phi p x = inl x.fst := by
  let e : TrivSqZeroExt ℤ L := inr 1
  let I := Ideal.span {e}
  let J (p : Nat.Primes) := Ideal.span {(p.val : TrivSqZeroExt ℤ L)}
  obtain ⟨Λ, hs, hψ⟩ := sqLambda (L := L)
  have hz : I ^ 2 = ⊥ := by
    dsimp only [I]
    rw [Ideal.span_singleton_pow, pow_two, show e * e = 0 from inr_mul_inr ℤ 1 1,
      Ideal.span_singleton_zero]
  have hφ (p : Nat.Primes) (x : TrivSqZeroExt ℤ L) :
      hs.adamsRingHom p.property.ne_zero x = inl x.fst :=
    (congrFun (hs.coe_adamsRingHom _) x).trans (hψ p x)
  let G : GlobalPrism (TrivSqZeroExt ℤ L) :=
    { lambda := Λ
      special := hs
      I := I
      J := J
      locallyPrincipal := locallyPrincipal_span_singleton e
      complete := fun a ha => isDerivedCompleteAt_of_isNilpotent (by
        refine ⟨2, End.ext ?_⟩
        have he : a ^ 2 ∈ (⊥ : Ideal E) := hz ▸ (Ideal.pow_mem_pow ha 2)
        change a ^ 2 = 0 at he
        rw [smul_id_pow, he, zero_smul, End.zero_asHom])
      cartier := fun p => invertible_span_regular (s := (p.val : TrivSqZeroExt ℤ L)) (by
        intro a b hab
        have he : p.val • a = p.val • b := by simpa only [nsmul_eq_mul] using hab
        exact TrivSqZeroExt.ext
          (eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all _ _) (congrArg fst he))
          (eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all _ _) (congrArg snd he)))
      map_I_le := fun p => by
        dsimp only [I]
        rw [Ideal.map_span, Set.image_singleton, hφ, show e.fst = 0 from rfl,
          inl_zero, Ideal.span_singleton_zero]
        exact bot_le
      le_radical := fun p => le_sup_left.trans Ideal.le_radical
      prime_mem := fun p => Submodule.mem_sup_left (Ideal.mem_span_singleton_self _) }
  have hbound (p : Nat.Primes) : TorsionBound p 1 (TrivSqZeroExt ℤ L ⧸ J p) := by
    have hp : (p.val : TrivSqZeroExt ℤ L ⧸ J p) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (J p))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    intro x _
    rw [pow_one, nsmul_eq_mul, hp, zero_mul]
  refine ⟨G, rfl, hz, fun p => ⟨1, hbound p⟩, ?_, fun p => ⟨rfl, hbound p, hφ p⟩⟩
  have hmul (x : TrivSqZeroExt ℤ L) : e * x = inr (x.fst : L) := by
    conv_lhs => rw [mul_comm, ← inl_fst_add_inr_snd_eq x, add_mul]
    rw [show e = inr (1 : L) from rfl, inl_mul_inr, inr_mul_inr, add_zero, zsmul_eq_mul, mul_one]
  have hmem : ∀ b : L, (inr b : TrivSqZeroExt ℤ L) ∈ I ↔ ∃ z : ℤ, b = z := by
    intro b
    dsimp only [I]
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.fst, inr_injective (R := ℤ) ((hmul x) ▸ hx)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨inl z, (hmul (inl z)).symm⟩
  intro c hc
  let π := Ideal.Quotient.mk I
  let b := v ^ (c + 1)
  have hvpow : (ℓ.val : L) ^ (c + 1) * b = 1 := by rw [← mul_pow, hv, one_pow]
  have he (k : ℕ) : ℓ.val ^ k • π (inr b) =
      π (inr ((ℓ.val : L) ^ k * b)) := by
    rw [← map_nsmul, ← inr_smul, nsmul_eq_mul, Nat.cast_pow]
  have ht : ℓ.val ^ (c+1) • π (inr b) = 0 := by
    rw [he, hvpow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e)
  have h := hc (π (inr b)) ⟨c+1, Nat.succ_pos _, ht⟩
  rw [he] at h
  obtain ⟨z, hz'⟩ := (hmem _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hcast : (Int.castRingHom L) ((ℓ.val : ℤ) * z) = (Int.castRingHom L) 1 := by
    simp only [map_mul, map_one, Int.coe_castRingHom, Int.cast_natCast, ← hz', ← mul_assoc,
      ← pow_succ']
    exact hvpow
  have hunit : IsUnit (ℓ.val : ℤ) := isUnit_iff_dvd_one.mpr ⟨z, (hinj hcast).symm⟩
  exact ℓ.property.ne_one (by simpa only [Int.natAbs_natCast] using Int.isUnit_iff_natAbs_eq.mp hunit)

end SquareZero

/-- Paper: Complete Example II.3.6.3.4, p. 196. On ℤ ⊕ ℤ[1/ℓ]ε the integral ideal generated
by ε has square zero. Every Cartier quotient has bound one while the integral
quotient has unbounded ℓ-power torsion. -/
theorem squareZeroGlobalPrism_exists (ℓ : Nat.Primes) :
    let L := Localization.Away (ℓ.val : ℤ)
    letI := Module.oppositeOfCommSemiring ℤ L
    letI := Module.isCentralScalar_oppositeOfCommSemiring ℤ L
    let R := TrivSqZeroExt ℤ L
    ∃ G : GlobalPrism R, G.I = Ideal.span {TrivSqZeroExt.inr (1 : L)} ∧
      G.I ^ 2 = ⊥ ∧ G.Bounded ∧ (∀ c : ℕ, ¬ TorsionBound ℓ c (R ⧸ G.I)) ∧
      ∀ p : Nat.Primes, G.J p = Ideal.span {(p.val : R)} ∧ TorsionBound p 1 (R ⧸ G.J p) ∧
        ∀ x : R, G.phi p x = TrivSqZeroExt.inl x.fst := by
  extract_lets L
  have hl : (ℓ.val : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.property.ne_zero
  let : IsDomain L := IsLocalization.Away.isDomain L hl
  have hinj : Function.Injective (algebraMap ℤ L) := IsLocalization.injective L
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hl) :
      Submonoid.powers (ℓ.val : ℤ) ≤ nonZeroDivisors ℤ)
  let : CharZero L := charZero_of_injective_ringHom hinj
  apply square_prism ℓ (IsLocalization.Away.invSelf (ℓ.val : ℤ))
  · simpa only [map_natCast] using (IsLocalization.Away.mul_invSelf (S := L) (ℓ.val : ℤ))
  · exact (Int.castRingHom L).injective_int

/-- Paper: Complete Example II.3.6.3.5, p. 197. With zero integral ideal in ℤ[q] the
cyclotomic Cartier ideal fails the radical axiom at every prime. -/
theorem polynomial_cyclotomic_not_le_radical (p : Nat.Primes) :
    ¬ Ideal.span {QCrys.qInteger (Polynomial.X : Polynomial ℤ) p.val} ≤
      (Ideal.span {(p.val : Polynomial ℤ)}).radical := by
  intro h
  let f := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p.val)) 0
  have hp : f (p.val : Polynomial ℤ) = 0 := (map_natCast f _).trans (ZMod.natCast_self _)
  have h0 : f Polynomial.X = 0 := Polynomial.eval₂_X _ _
  have hq : QCrys.qInteger (0 : ZMod p.val) p.val = 1 := by
    have he := QCrys.qInteger_mul_sub_one (0 : ZMod p.val) p.val
    simpa only [zero_sub, zero_pow p.property.ne_zero, mul_neg, mul_one, neg_inj] using he
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
    (h (Ideal.mem_span_singleton_self (QCrys.qInteger (Polynomial.X : Polynomial ℤ) p.val)))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
  have he := congrArg f hb
  have hne : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [map_pow, QCrys.map_qInteger, h0, hq, one_pow, map_mul, hp, zero_mul] at he
  exact one_ne_zero he

end Masullo.ADIV
