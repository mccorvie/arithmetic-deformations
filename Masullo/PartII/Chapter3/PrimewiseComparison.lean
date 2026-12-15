module
import Masullo.PartII.Chapter3.PrimewiseComparison.ResPrime
import Masullo.PartII.Chapter3.PrimewiseComparison.RegularChart
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceLocalization
import Masullo.PartII.Chapter3.PrimewiseComparison.SourceCompletion
import Masullo.PartII.Chapter3.PrimewiseComparison.RootIdentification
import Masullo.PartII.Chapter3.PrimewiseComparison.CofaceTransport
import Masullo.PartII.Chapter3.PrimewiseComparison.QuotientDiagram
import Masullo.PartII.Chapter3.PrimewiseComparison.DoubleBasis_FreeEnvelope

public import Masullo.PartII.Chapter1.Factorial.ToricFiltration
public import Masullo.PartII.Chapter3.PrimewiseComparison.Base
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartII.Chapter3.PrimewiseComparison.Imports
import Masullo.PartII.Chapter3.PrimewiseComparison.Evaluation
import Masullo.PartII.Chapter3.PrimewiseComparison.ToricFibre
import Masullo.PartII.Chapter3.PrimewiseComparison.TwistedPresentation

/-! §II.3.7.1. The factorial comparison and evaluation on the Adams pullback.
The affine comparison uses cosimplicial commutative algebras over the completed base.
The source is characterized by freely lifting the marked coordinates into bounded prisms.

This file proves the comparison on affine charts in the normalized prime-indexed model.
The global multiplicative equivalence and compatibility on the étale site in
(II.3.7.1.6) require additional arguments. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I
local notation "baseIdeal" p => Ideal.span {((p : ℕ) : A)} ⊔ G.I
local notation "B(" p ")" => CompletedBase G p
local notation "J(" p ")" => Ideal.map (algebraMap A B(p)) (G.J p)
local notation "C(" p ")" => B(p) ⧸ J(p)

local instance instFactPrimeSec5 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (G)

/-- Paper: §II.3.7.1, Equation (II.3.7.1.2), pp. 200–201. The coefficient map σₚ takes the Adams residue of §II.3.6.1
and then extends the Cartier quotient to the completed base. -/
@[expose] def completedResidue (p : Nat.Primes) : A₀ →+* C(p) :=
  (Ideal.quotientMap J(p) (algebraMap A B(p)) Ideal.le_comap_map).comp (G.residuePhi p)

/-- Paper: §II.3.7.1, Equation (II.3.7.1.2), p. 200. On a representative the coefficient map reduces its
Adams image modulo the extended Cartier ideal. -/
theorem completedResidue_mk (p : Nat.Primes) (x : A) :
    completedResidue G p (Ideal.Quotient.mk G.I x) =
      Ideal.Quotient.mk J(p) (algebraMap A B(p) (G.phi p x)) := by
  rw [completedResidue, RingHom.comp_apply, G.residuePhi_mk, Ideal.quotientMap_mk,
    GlobalPrism.phi, G.special.coe_adamsRingHom]

/-- Paper: §II.3.7.1, Equation (II.3.7.1.2), pp. 200–201. Under the completed quotient identification of
Theorem II.3.6.2.2, σₚ is the completion map applied to the Adams residue. -/
theorem completedResidue_comparison (N : Normalization G) (p : Nat.Primes) :
    let Q := A ⧸ G.J p
    let Qhat := AdicCompletion (Ideal.span {(p.val : Q)}) Q
    let e := completedBaseEquiv G p
    let eJ := Ideal.quotientEquivAlg J(p) _ e
      (by
        rw [Ideal.map_map]
        exact congrArg (fun f => (G.J p).map f) e.toAlgHom.comp_algebraMap.symm)
    eJ.toRingHom.comp (completedResidue G p) =
      (G.comparison_quotient p (N.bounded p)).choose.toRingHom.comp
        ((algebraMap Q Qhat).comp (G.residuePhi p)) := by
  intro Q Qhat e eJ
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hJ : (G.J p).map (algebraMap A (AdicCompletion (baseIdeal p) A)) =
      J(p).map e.toRingHom := by
    rw [Ideal.map_map]
    exact congrArg (fun f => (G.J p).map f) e.toAlgHom.comp_algebraMap.symm
  have hphi : G.phi p a = G.lambda.adams p.val a :=
    congrFun (G.special.coe_adamsRingHom p.property.ne_zero) a
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, completedResidue_mk,
    G.residuePhi_mk, ← hphi]
  calc
    _ = Ideal.Quotient.mk _ (e (algebraMap A B(p) (G.phi p a))) :=
      Ideal.quotientEquivAlg_mk _ e hJ _
    _ = _ := (congrArg (Ideal.Quotient.mk _) (e.commutes (G.phi p a))).trans
      ((G.comparison_quotient p (N.bounded p)).choose_spec (G.phi p a)).symm

variable (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]

/-- Paper: §II.3.7.1, Equation (II.3.7.1.3), p. 201. The coordinate ring of the affine Adams pullback is
the p-adic completion of scalar extension along σₚ. We put C on the left. -/
@[expose] def adamsPullback (p : Nat.Primes) : CommAlgCat.{u} C(p) :=
  letI := (completedResidue G p).toAlgebra
  CommAlgCat.of C(p) (AdicCompletion (Ideal.span {(p.val : C(p) ⊗[A₀] R)}) (C(p) ⊗[A₀] R))

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.7), p. 202. The image of an affine coordinate in
the pullback is the completed pure tensor 1 ⊗ r. -/
@[expose] def pullbackCoordinate (p : Nat.Primes) : R →+* adamsPullback G R p :=
  letI := (completedResidue G p).toAlgebra
  (algebraMap (C(p) ⊗[A₀] R) (AdicCompletion (Ideal.span {(p.val : C(p) ⊗[A₀] R)}) (C(p) ⊗[A₀] R))).comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- Paper: Lemma II.3.7.1.1 (setup), p. 201. Data of Definition II.1.6.1.1 at a smooth affine
open, with its finite generating set and the toric Adams operations in every degree. -/
structure Chart where
  smooth : Algebra.Smooth A₀ R
  generators : Finset R
  generate : Algebra.adjoin A₀ (generators : Set R) = ⊤
  toric (a : ℕ) : LambdaAlgebra G (MvPolynomial (Fin (a+1) × generators) A)
  adams (a k : ℕ) (hk : k ≠ 0) (i : Fin (a+1) × generators) :
    (toric a).lambda.adams k (MvPolynomial.X i) = MvPolynomial.X i ^ k

variable {G R} (N : Normalization G) (X : Chart G R)
local notation "P" => fun a : ℕ => MvPolynomial (Fin (a+1) × X.generators) A

section

private def transportLambda {P₁ P₂ : Type*} [CommRing P₁] [CommRing P₂]
    (e : P₁ ≃+* P₂) (L : PreLambdaStructure P₂) : PreLambdaStructure P₁ where
  lambda n x := e.symm (L.lambda n (e x))
  lambda_zero x := by rw [L.lambda_zero, map_one]
  lambda_one x := by rw [L.lambda_one, e.symm_apply_apply]
  lambda_add n x y := by rw [map_add, L.lambda_add, map_sum]; simp only [map_mul]

private def transportLambdaHom {P₁ P₂ : Type*} [CommRing P₁] [CommRing P₂]
    (e : P₁ ≃+* P₂) (L : PreLambdaStructure P₂) :
    PreLambdaHom (transportLambda e L) L where
  toRingHom := e.toRingHom
  map_lambda' _ _ := e.apply_symm_apply _

private theorem transportLambdaHom_apply {P₁ P₂ : Type*} [CommRing P₁] [CommRing P₂]
    (e : P₁ ≃+* P₂) (L : PreLambdaStructure P₂) (x : P₁) :
    transportLambdaHom e L x = e x := rfl

private theorem chart_toric_exists {ι : Type*} [Fintype ι] (N : Normalization G) :
    ∃ L : LambdaAlgebra G (MvPolynomial ι A), ∀ (k : ℕ) (_ : k ≠ 0) (i : ι),
      L.lambda.adams k (MvPolynomial.X i) = MvPolynomial.X i ^ k := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let _ : IsEmpty ι := h
    let e := MvPolynomial.isEmptyAlgEquiv A ι
    let F := transportLambdaHom e.toRingEquiv G.lambda
    refine ⟨⟨_, G.special.of_injective F e.injective, ?_⟩, fun _ _ i => isEmptyElim i⟩
    intro n x
    apply e.injective
    exact (F.map_lambda n (algebraMap A _ x)).trans (by
      simp only [F, transportLambdaHom_apply, AlgEquiv.coe_toRingEquiv, e.commutes,
        Algebra.algebraMap_self_apply])
  | inr h =>
    let _ : Nonempty ι := h
    let r : ℕ+ := ⟨Fintype.card ι, Fintype.card_pos⟩
    let v : ι ≃ Fin r.val := Fintype.equivFin ι
    let e := MvPolynomial.renameEquiv A v
    obtain ⟨L, hL, _⟩ := Toric.lambdaAlgebra_exists r N
    let F := transportLambdaHom e.toRingEquiv L.lambda
    refine ⟨⟨_, L.special.of_injective F e.injective, ?_⟩, ?_⟩
    · intro n x
      apply e.injective
      exact (F.map_lambda n (algebraMap A _ x)).trans (by
        simp only [F, transportLambdaHom_apply, AlgEquiv.coe_toRingEquiv, e.commutes, L.map_lambda])
    · intro k hk i
      apply e.injective
      exact (F.map_adams k (MvPolynomial.X i)).trans (by
        simp only [F, transportLambdaHom_apply, AlgEquiv.coe_toRingEquiv, map_pow, e,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hL k hk])

end

/-- Paper: Definition II.1.6.1.1, p. 155, as used in Lemma II.3.7.1.1, p. 201. Every choice of
generators on a smooth affine gives the required chart, including the empty set. -/
theorem chart_exists (_N : Normalization G) (hs : Algebra.Smooth A₀ R) (V : Finset R)
    (hV : Algebra.adjoin A₀ (V : Set R) = ⊤) : ∃ X : Chart G R, X.generators = V := by
  have hL (a : ℕ) := chart_toric_exists (ι := Fin (a + 1) × V) _N
  exact ⟨⟨hs, V, hV, fun a => (hL a).choose, fun a => (hL a).choose_spec⟩, rfl⟩

/-- Paper: Definition II.1.6.1.1, p. 155, as used in Lemma II.3.7.1.1, p. 201. The diagonal augmentation reduces coefficients
modulo I and sends every copy of a generator to that same function on the open. -/
@[expose] def Chart.augmentation (a : ℕ) : P a →+* R :=
  MvPolynomial.eval₂Hom ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I)) (fun j => j.2.val)

local notation "K" => fun a => RingHom.ker (X.augmentation a)
local notation "E" => fun a => N.envelope (X.toric a) (K a)
local notation "coeff" => fun a : ℕ => RingHom.comp (algebraMap (P a) (E a)) (algebraMap A (P a))

section

open scoped nonZeroDivisors

private theorem completion_hom_ext {B D : Type*} [CommRing B] [CommRing D]
    {J : Ideal B} (hJ : J.FG) (n : ℕ) {f g : AdicCompletion J B →+* D}
    (hf : (J ^ n).map (algebraMap B (AdicCompletion J B)) ≤ RingHom.ker f)
    (hg : (J ^ n).map (algebraMap B (AdicCompletion J B)) ≤ RingHom.ker g)
    (h : f.comp (algebraMap B _) = g.comp (algebraMap B _)) : f = g := by
  ext x
  obtain ⟨b, he⟩ := AdicCompletion.exists_sub_mem_map_pow J hJ n x
  have hfx := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hf he)
  have hgx := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hg he)
  exact hfx.trans ((RingHom.congr_fun h b).trans hgx.symm)

private theorem fraction_hom_ext {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} {F : Subalgebra B (Localization S)} {f g : F →+* D}
    (h : f.comp (algebraMap B F) = g.comp (algebraMap B F))
    (hu : ∀ s : S, IsLeftRegular (g (algebraMap B F s.val))) : f = g := by
  ext x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj S (x : Localization S)
  have hx : x * algebraMap B F s.val = algebraMap B F b := Subtype.ext hb
  apply (hu s)
  show g (algebraMap B F s.val) * f x = g (algebraMap B F s.val) * g x
  calc
    _ = f (algebraMap B F s.val) * f x :=
      congrArg (· * f x) (RingHom.congr_fun h s.val).symm
    _ = f (algebraMap B F b) := by rw [mul_comm, ← map_mul, hx]
    _ = g (algebraMap B F b) := RingHom.congr_fun h b
    _ = _ := by rw [mul_comm, ← map_mul, hx]

private theorem fraction_completion_lift {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} (F : Subalgebra B (Localization S)) (I : Ideal B) (hI : I.FG)
    (n : ℕ) (t : B →+* D) (ht : I ^ n ≤ RingHom.ker t)
    (hu : ∀ s : S, IsUnit (t s.val)) :
    let J := I.map (algebraMap B F)
    ∃! τ : AdicCompletion J F →+* D, τ.comp (algebraMap B _) = t := by
  dsimp only
  let J := I.map (algebraMap B F)
  let i : F →+* AdicCompletion J F := algebraMap F _
  let q := AdicCompletion.evalₐ J n
  let l : Localization S →+* D := IsLocalization.lift (M := S) hu
  let b := l.comp (Subalgebra.val F).toRingHom
  have hl : b.comp (algebraMap B F) = t :=
    RingHom.ext (IsLocalization.lift_eq (M := S) (S := Localization S) hu)
  have hJ : J.FG := hI.map _
  have annihilates (g : F →+* D) (hg : g.comp (algebraMap B F) = t) :
      J ^ n ≤ RingHom.ker g := by
    rw [show J = I.map (algebraMap B F) from rfl, ← Ideal.map_pow,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg]
    exact ht
  let τ := (Ideal.Quotient.lift _ b (annihilates b hl)).comp q.toRingHom
  have hτ : τ.comp i = b := by
    apply RingHom.ext
    intro x
    let φ := Ideal.Quotient.lift (J ^ n) b (annihilates b hl)
    have hqi : q (i x) = Ideal.Quotient.mk (J ^ n) x := AdicCompletion.evalₐ_of J n x
    exact (congrArg φ hqi).trans (Ideal.Quotient.lift_mk _ _ _)
  have hi : i.comp (algebraMap B F) = algebraMap B (AdicCompletion J F) :=
    (IsScalarTower.algebraMap_eq B F (AdicCompletion J F)).symm
  have hτB : τ.comp (algebraMap B (AdicCompletion J F)) = t := by
    rw [← hi, ← RingHom.comp_assoc, hτ, hl]
  refine ⟨τ, hτB, fun g hg => ?_⟩
  have hgF : (g.comp i).comp (algebraMap B F) = t := by
    rw [RingHom.comp_assoc, hi, hg]
  have hb : g.comp i = b := fraction_hom_ext (hgF.trans hl.symm) fun s =>
    (show IsUnit (b (algebraMap B F s.val)) from
      (RingHom.congr_fun hl s.val).symm ▸ hu s).isSMulRegular (M := D) |>.isLeftRegular
  apply completion_hom_ext hJ n ?_ ?_ (hb.trans hτ.symm)
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact annihilates _ hgF
  · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact annihilates _ (by rw [hτ, hl])

private theorem denom_residue_local (p : Nat.Primes) (j : ℕ) :
    Ideal.Quotient.mk G.I (N.denom p j) = (p.val : A ⧸ G.I) := by
  rw [Normalization.denom]
  induction j with
  | zero => exact N.residue p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmem : (G.phi p)^[k] (N.d p) - (p.val : A) ∈ G.I :=
      Ideal.Quotient.eq.mp (ih.trans (map_natCast (Ideal.Quotient.mk G.I) p.val).symm)
    have hphi := Ideal.map_le_iff_le_comap.mp (N.adams_I p.val p.property.ne_zero) hmem
    rw [Ideal.mem_comap] at hphi
    change G.phi p ((G.phi p)^[k] (N.d p) - (p.val : A)) ∈ G.I at hphi
    rw [map_sub, map_natCast] at hphi
    exact (Ideal.Quotient.eq.mpr hphi).trans (map_natCast (Ideal.Quotient.mk G.I) p.val)


private theorem jet_units {B T : Type*} [CommRing B] [CommRing T] [Algebra A B]
    [Algebra ℚ T] (N : Normalization G) (f : B →+* T)
    (hnil : ∀ x ∈ G.I, IsNilpotent (f (algebraMap A B x))) (s : N.allDenoms B) :
    IsUnit (f s.val) := by
  let g := f.comp (algebraMap A B)
  have hint (k : ℤ) (hk : k ≠ 0) : IsUnit (k : T) := by
    rw [← map_intCast (algebraMap ℚ T)]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map _
  have h : N.denoms ≤ (IsUnit.submonoid T).comap g.toMonoidHom := by
    rw [Normalization.denoms]
    refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
    · rintro _ ⟨k, hk, rfl⟩
      show IsUnit (g (k : A))
      rw [map_intCast]
      exact hint k (mem_nonZeroDivisors_iff_ne_zero.mp hk)
    · rintro _ ⟨⟨p, j⟩, rfl⟩
      have hd : N.denom p j - (p.val : A) ∈ G.I :=
        Ideal.Quotient.eq.mp ((denom_residue_local N p j).trans (map_natCast _ _).symm)
      have hn : IsNilpotent (g (N.denom p j - (p.val : A))) := hnil _ hd
      have hu : IsUnit (p.val : T) := by
        simpa only [Int.cast_natCast] using hint (p.val : ℤ)
          (Int.ofNat_ne_zero.mpr p.property.ne_zero)
      have hunit := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
      rw [map_sub, map_natCast, add_sub_cancel] at hunit
      exact hunit
  obtain ⟨x, hx, he⟩ := s.property
  rw [← he]
  exact h hx

end

/-- Paper: Lemma II.3.7.1.1, p. 201. The order projection (II.3.3.2.1) to the rational
jet quotient is uniquely determined on polynomial representatives. -/
theorem Chart.jet_existsUnique (a r : ℕ) :
    ∃! τ : E a →+* ℚ ⊗[ℤ] (P a ⧸ (K a) ^ (r+1)),
      τ.comp (algebraMap (P a) (E a)) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _) := by
  let T := ℚ ⊗[ℤ] (P a ⧸ (K a) ^ (r + 1))
  let t : P a →+* T :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _)
  let I := G.I.map (algebraMap A (P a))
  have hIK : I ≤ K a := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, Chart.augmentation, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      map_zero]
  have ht : I ^ (r + 1) ≤ RingHom.ker t := by
    intro x hx
    apply RingHom.mem_ker.mpr
    have hzero : Ideal.Quotient.mk ((K a) ^ (r + 1)) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono hIK (r + 1) hx)
    simp only [t, RingHom.comp_apply, hzero, map_zero]
  refine fraction_completion_lift (N.fractions (X.toric a) (K a)) I
    (G.locallyPrincipal.fg.map _) (r + 1) t ht (jet_units N t ?_)
  intro x hx
  exact ⟨r + 1, by
    rw [← map_pow]
    exact ht (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hx) _)⟩

/-- Paper: Lemma II.3.7.1.1, p. 201. In the prime-power model, the denominator
at precisions m+1 and r+1 is the sum of the extended I-power and the weighted rational-order kernel. -/
@[expose] def Chart.finiteIdeal (a m r : ℕ) : Ideal (E a) :=
  (G.I ^ (m+1)).map (coeff a) ⊔
    (factorialIdeal G (r+1)).map (coeff a) * RingHom.ker (X.jet_existsUnique N a r).exists.choose

/-- Paper: Lemma II.3.7.1.1, p. 201. The positive diagonal precisions form a
decreasing tower cofinal in the two independent precisions of the chart. -/
theorem Chart.finiteIdeal_antitone (a : ℕ) :
    Antitone (fun n => X.finiteIdeal N a n n) := by
  intro m n hmn
  have hmn' := Nat.succ_le_succ hmn
  let τ (j : ℕ) := (X.jet_existsUnique N a j).exists.choose
  have hτ (j : ℕ) := (X.jet_existsUnique N a j).exists.choose_spec
  let q := Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right (I := K a) hmn')
  let t := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
  have ht : t.toRingHom.comp (τ n) = τ m := by
    apply (X.jet_existsUnique N a m).unique ?_ (hτ m)
    rw [RingHom.comp_assoc, hτ n]
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeRight_apply, t, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, q, Ideal.Quotient.factorₐ_apply_mk]
  have hk : RingHom.ker (τ n) ≤ RingHom.ker (τ m) := by
    intro x hx
    have hzero := RingHom.mem_ker.mp hx
    exact RingHom.mem_ker.mpr (by rw [← ht, RingHom.comp_apply, hzero, map_zero])
  exact sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right hmn'))
    (mul_le_mul' (Ideal.map_mono (factorialIdeal_antitone N hmn')) hk)

/-- Paper: Lemma II.3.7.1.1 (setup), p. 201, and Equation (II.3.3.2.3), p. 179. The limit of this cofinal system is the
factorial completion. Its unit sends x to the family of its residues. -/
@[expose] def Chart.factorialSystem (a : ℕ) : Masullo.System (E a) :=
  ⟨fun n => X.finiteIdeal N a n n, X.finiteIdeal_antitone N a⟩

/-- Paper: Lemma II.3.7.1.1, p. 201. Apply derived p-completion to the actual
map of degree-zero A-modules induced by a homomorphism of A-algebras. -/
@[expose] def completeMap (p : Nat.Primes) {S T : Type u} [CommRing S] [CommRing T]
    (base : A →+* S) (f : S →+* T) :=
  letI := base.toAlgebra
  letI := (f.comp base).toAlgebra
  let g : S →ₐ[A] T := { f with commutes' := fun _ => rfl }
  (completionFunctor (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)).map
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map ((ModuleCat.ofHom g.toLinearMap : ModuleCat.of A S ⟶ ModuleCat.of A T)))

section

private theorem factorial_mem_iff {t : ℕ} {i : {p // Nat.Prime p} × ℕ} :
    i ∈ factorialIndices t ↔ i.1.val ^ (i.2 + 1) ≤ t := by
  show i ∈ Finset.filter (fun j : {p // Nat.Prime p} × ℕ => j.1.val ^ (j.2 + 1) ≤ t)
    ((Finset.subtype Nat.Prime (Finset.range (t + 1))).product (Finset.range t)) ↔ _
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_subtype,
    Finset.mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · have hp : i.1.val ≤ i.1.val ^ (i.2 + 1) := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right i.1.property.pos (show 1 ≤ i.2 + 1 from Nat.succ_pos _)
    exact Nat.lt_succ_of_le (hp.trans h)
  · have hp := Nat.pow_le_pow_left i.1.property.two_le (i.2 + 1)
    have hj : i.2 + 1 < 2 ^ (i.2 + 1) := Nat.lt_two_pow_self
    omega

end

/-- Paper: Lemma II.3.7.1.1, p. 201. In the normalized prime-power model,
the product of the additional factors from r to s is divisible by pᵏ modulo Iᵐ
as soon as the number of additional p-factors reaches m+k. -/
theorem factorial_transition (p : Nat.Primes) (r s : ℕ) (m k : ℕ+) (hrs : r ≤ s)
    (hcount : r / p.val + m.val + k.val ≤ s / p.val) :
    ∃ c : A, N.factorialGenerator s = N.factorialGenerator r * c ∧
      c ∈ Ideal.span {(p.val : A) ^ k.val} ⊔ G.I ^ m.val := by
  classical
  let e (n : ℕ) (i : Nat.Primes × ℕ) := n / i.1.val ^ (i.2 + 1)
  let b (i : Nat.Primes × ℕ) := N.denom i.1 i.2
  let c := ∏ i ∈ factorialIndices s, b i ^ (e s i - e r i)
  have h₁ : N.factorialGenerator r = ∏ i ∈ factorialIndices s, b i ^ (e r i) := by
    apply Finset.prod_subset
    · intro i hi
      exact factorial_mem_iff.mpr ((factorial_mem_iff.mp hi).trans hrs)
    · intro i _ hi
      have hlt : r < i.1.val ^ (i.2 + 1) :=
        Nat.lt_of_not_ge (factorial_mem_iff.not.mp hi)
      simp only [Nat.div_eq_of_lt hlt, pow_zero]
  have h₂ : N.factorialGenerator s = N.factorialGenerator r * c := by
    rw [h₁, Finset.prod_mul_distrib.symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_div_right hrs)]
  refine ⟨c, h₂, ?_⟩
  have hps : p.val ≤ s := by
    apply Nat.le_of_not_gt
    intro hlt
    have hz := Nat.div_eq_of_lt hlt
    rw [hz] at hcount
    exact (Nat.not_lt_zero _) (calc
      0 < m.val := m.pos
      _ ≤ r / p.val + m.val := Nat.le_add_left _ _
      _ ≤ r / p.val + m.val + k.val := Nat.le_add_right _ _
      _ ≤ 0 := hcount)
  have hmem : (p, 0) ∈ factorialIndices s := factorial_mem_iff.mpr (by
    simpa only [zero_add, pow_one] using hps)
  have he : m.val + k.val ≤ e s (p, 0) - e r (p, 0) := by
    simp only [e, zero_add, pow_one]
    omega
  have hd : (N.d p) ^ (m.val + k.val) ∣ c :=
    (pow_dvd_pow _ he).trans (Finset.dvd_prod_of_mem _ hmem)
  have hd₀ : N.d p ∈ baseIdeal p := by
    have hdiff : N.d p - (p.val : A) ∈ G.I :=
      Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
    rw [← sub_add_cancel (N.d p) (p.val : A)]
    exact add_mem (Ideal.mem_sup_right hdiff)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hp : (N.d p) ^ (m.val + k.val) ∈
      Ideal.span {(p.val : A) ^ k.val} ⊔ G.I ^ m.val := by
    rw [Nat.add_comm, ← Ideal.span_singleton_pow]
    exact Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow hd₀ _)
  obtain ⟨w, hw⟩ := hd
  rw [hw]
  exact Ideal.mul_mem_right _ _ hp

section

private theorem algHom_preserves_primeDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) (p : Nat.Primes) :
    N.primeDenoms P₁ p ≤ (N.primeDenoms P₂ p).comap φ.toRingHom := by
  rw [Normalization.primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P₂ p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]
    exact (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
      (Submonoid.subset_closure ⟨j, rfl⟩)

private theorem algHom_preserves_allDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) :
    N.allDenoms P₁ ≤ (N.allDenoms P₂).comap φ.toRingHom := by
  rintro _ ⟨d, hd, rfl⟩
  rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  change φ (algebraMap A P₁ d) ∈ N.allDenoms P₂
  rw [AlgHom.commutes]
  exact ⟨d, hd, rfl⟩

private theorem prime_local_cast_isUnit_local {P₀ : Type u} [CommRing P₀] [Algebra A P₀]
    (p : Nat.Primes) : IsUnit (p.val : Localization (N.primeDenoms P₀ p)) := by
  rw [← map_natCast (algebraMap P₀ (Localization (N.primeDenoms P₀ p)))]
  exact IsLocalization.map_units (M := N.primeDenoms P₀ p) _
    ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P₀ p) (Submonoid.mem_powers _)⟩

private theorem fraction_mul_denom_local {P₀ : Type u} [CommRing P₀] [Algebra A P₀]
    (L : LambdaAlgebra G P₀) (p : Nat.Primes) (x : P₀) :
    N.fraction L p x * algebraMap P₀ _ (algebraMap A P₀ (N.d p)) =
      algebraMap P₀ (Localization (N.primeDenoms P₀ p)) (L.lambda.adams p.val x) := by
  rw [Normalization.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _


variable {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂] [Algebra A P₁] [Algebra A P₂]
    {L₁ : LambdaAlgebra G P₁} {L₂ : LambdaAlgebra G P₂} {K₁ : Ideal P₁} {K₂ : Ideal P₂}
    (σ : P₁ →ₐ[A] P₂)

private theorem primeFractions_map (hK : K₁ ≤ K₂.comap σ.toRingHom)
    (hφ : ∀ p : Nat.Primes, σ.toRingHom.comp (L₁.special.adamsRingHom p.property.ne_zero) =
      (L₂.special.adamsRingHom p.property.ne_zero).comp σ.toRingHom) (p : Nat.Primes) :
    ∀ z ∈ N.primeFractions L₁ K₁ p, IsLocalization.map (Localization (N.primeDenoms P₂ p))
      σ.toRingHom (algHom_preserves_primeDenoms N σ p) z ∈ N.primeFractions L₂ K₂ p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  set hpres := algHom_preserves_primeDenoms N σ p
  set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
    IsLocalization.map _ σ.toRingHom hpres
  have hcoeff₁ (x : P₁) :
      @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P₁ p)) _ _
          (N.localizedDelta L₁ p) (algebraMap P₁ _ x) =
        algebraMap P₁ _ (L₁.lambda.adams p.val x) := by
    simp only [TauCeti.DeltaRing.frobenius_apply]
    exact ((N.existsUnique_localizedDelta L₁ p).exists.choose_spec x).symm
  have hcoeff₂ (x : P₂) :
      @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P₂ p)) _ _
          (N.localizedDelta L₂ p) (algebraMap P₂ _ x) =
        algebraMap P₂ _ (L₂.lambda.adams p.val x) := by
    simp only [TauCeti.DeltaRing.frobenius_apply]
    exact ((N.existsUnique_localizedDelta L₂ p).exists.choose_spec x).symm
  have hdelta : ∀ z, σp ((N.localizedDelta L₁ p).delta z) =
      (N.localizedDelta L₂ p).delta (σp z) := by
    let _ := N.localizedDelta L₁ p
    let _ := N.localizedDelta L₂ p
    have hf := (TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius
      (prime_local_cast_isUnit_local (P₀ := P₂) N p).isRegular σp).mpr (by
        apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply]
        rw [hcoeff₁ x, IsLocalization.map_eq hpres, IsLocalization.map_eq hpres, hcoeff₂]
        have had := DFunLike.congr_fun (hφ p) x
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] at had
        exact congrArg (algebraMap P₂ _) had)
    exact hf.map_delta
  have hfrac (x : P₁) : σp (N.fraction L₁ p x) = N.fraction L₂ p (σ x) := by
    have hu : IsUnit (algebraMap P₂ (Localization (N.primeDenoms P₂ p)) (algebraMap A P₂ (N.d p))) :=
      IsLocalization.map_units (M := N.primeDenoms P₂ p) _
        ⟨_, (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
          (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    apply hu.isRegular.right
    dsimp only
    have h1 := congrArg σp (fraction_mul_denom_local N L₁ p x)
    rw [map_mul, IsLocalization.map_eq hpres, IsLocalization.map_eq hpres] at h1
    have had := DFunLike.congr_fun (hφ p) x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] at had
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h1
    rw [h1, had, fraction_mul_denom_local N L₂ p (σ x)]
  have hle_adjoin : Algebra.adjoin P₂ (σp '' (N.primeFractions L₁ K₁ p : Set _)) ≤
      N.primeFractions L₂ K₂ p := by
    rw [Normalization.primeFractions]
    refine le_sInf ?_
    rintro T ⟨hTfrac, hTdelta⟩
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    let B : Subalgebra P₁ (Localization (N.primeDenoms P₁ p)) :=
      { (T.toSubring.comap σp) with
        algebraMap_mem' := fun x => by
          change σp (algebraMap P₁ _ x) ∈ T
          rw [IsLocalization.map_eq hpres]
          exact T.algebraMap_mem _ }
    have hB : N.primeFractions L₁ K₁ p ≤ B := by
      rw [Normalization.primeFractions]
      refine sInf_le ⟨?_, ?_⟩
      · intro x hx
        change σp (N.fraction L₁ p x) ∈ T
        rw [hfrac x]
        exact hTfrac (σ x) (hK hx)
      · intro y hy
        change σp ((N.localizedDelta L₁ p).delta y) ∈ T
        rw [hdelta y]
        exact hTdelta (σp y) hy
    exact hB hz
  intro z hz
  exact hle_adjoin (Algebra.subset_adjoin ⟨z, hz, rfl⟩)

private theorem fractionMap_exists (hK : K₁ ≤ K₂.comap σ.toRingHom)
    (hφ : ∀ p : Nat.Primes, σ.toRingHom.comp (L₁.special.adamsRingHom p.property.ne_zero) =
      (L₂.special.adamsRingHom p.property.ne_zero).comp σ.toRingHom) :
    ∃ f : N.fractions L₁ K₁ →ₐ[A] N.fractions L₂ K₂,
      ∀ x, (f x).val = IsLocalization.map (Localization (N.allDenoms P₂)) σ.toRingHom
        (algHom_preserves_allDenoms N σ) x.val := by
  let F₁ := N.fractions L₁ K₁
  let F₂ := N.fractions L₂ K₂
  set hall := algHom_preserves_allDenoms N σ
  set σall : Localization (N.allDenoms P₁) →+* Localization (N.allDenoms P₂) :=
    IsLocalization.map _ σ.toRingHom hall
  have hmemF : ∀ z ∈ F₁, σall z ∈ F₂ := by
    let B : Subalgebra P₁ (Localization (N.allDenoms P₁)) :=
      { (F₂.toSubring.comap σall) with
        algebraMap_mem' := fun x => by
          change σall (algebraMap P₁ _ x) ∈ F₂
          rw [IsLocalization.map_eq hall]
          exact F₂.algebraMap_mem _ }
    have hle : F₁ ≤ B := by
      rw [show F₁ = Algebra.adjoin P₁ _ from rfl]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨_, ⟨p, rfl⟩, z, hz, rfl⟩
      change σall (N.includeLocalization p z) ∈ F₂
      set hpres := algHom_preserves_primeDenoms N σ p
      set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
        IsLocalization.map _ σ.toRingHom hpres
      have hcomm : σall.comp (N.includeLocalization («P» := P₁) p) =
          (N.includeLocalization («P» := P₂) p).comp σp := by
        apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, Normalization.includeLocalization]
        rw [IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq hall,
          IsLocalization.map_eq hpres, IsLocalization.map_eq (N.primeDenoms_le p)]
        rfl
      rw [show σall (N.includeLocalization p z) = N.includeLocalization p (σp z) from
        DFunLike.congr_fun hcomm z]
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
        ⟨p, σp z, primeFractions_map N σ hK hφ p z hz, rfl⟩)
    exact fun z hz => hle hz
  let σF : F₁ →+* F₂ :=
    { toFun := fun z => ⟨σall z.val, hmemF z.val z.property⟩
      map_one' := Subtype.ext (map_one σall)
      map_mul' := fun x y => Subtype.ext (map_mul σall x.val y.val)
      map_zero' := Subtype.ext (map_zero σall)
      map_add' := fun x y => Subtype.ext (map_add σall x.val y.val) }
  have hσF_poly : σF.comp (algebraMap P₁ F₁) = (algebraMap P₂ F₂).comp σ.toRingHom := by
    refine RingHom.ext fun x => Subtype.ext ?_
    exact IsLocalization.map_eq hall x
  refine ⟨{ σF with commutes' := fun x => ?_ }, fun _ => rfl⟩
  exact (RingHom.congr_fun hσF_poly (algebraMap A P₁ x)).trans
    (congrArg (algebraMap P₂ F₂) (σ.commutes x))

private theorem fractionMap_polynomial
    {f : N.fractions L₁ K₁ →ₐ[A] N.fractions L₂ K₂}
    (hf : ∀ x, (f x).val = IsLocalization.map (Localization (N.allDenoms P₂)) σ.toRingHom
      (algHom_preserves_allDenoms N σ) x.val) (x : P₁) :
    f (algebraMap P₁ _ x) = algebraMap P₂ _ (σ x) :=
  Subtype.ext ((hf _).trans (IsLocalization.map_eq _ x))

private theorem fractionIdeal_map {f : N.fractions L₁ K₁ →ₐ[A] N.fractions L₂ K₂} :
    (N.fractionIdeal L₁ K₁).map f.toRingHom = N.fractionIdeal L₂ K₂ := by
  simp only [Normalization.fractionIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact congrArg G.I.map f.comp_algebraMap

private theorem envelopeMap_of_substitution (hK : K₁ ≤ K₂.comap σ.toRingHom)
    (hφ : ∀ p : Nat.Primes, σ.toRingHom.comp (L₁.special.adamsRingHom p.property.ne_zero) =
      (L₂.special.adamsRingHom p.property.ne_zero).comp σ.toRingHom) :
    ∃ f : N.envelope L₁ K₁ →+* N.envelope L₂ K₂,
      f.comp (algebraMap P₁ _) = (algebraMap P₂ _).comp σ.toRingHom := by
  obtain ⟨g, hg⟩ := fractionMap_exists N σ hK hφ
  have hle := Ideal.map_le_iff_le_comap.mp (fractionIdeal_map N (f := g)).le
  exact ⟨(AdicCompletion.mapₐ g hle).toRingHom, RingHom.ext fun x =>
    (AdicCompletion.mapₐ_of g hle (algebraMap P₁ _ x)).trans
      (congrArg (algebraMap _ _) (fractionMap_polynomial N σ hg x))⟩

private theorem envelope_equiv_flat (e : P₁ ≃ₐ[A] P₂)
    (hK : ∀ x, x ∈ K₁ ↔ e x ∈ K₂)
    (hφ : ∀ (p : Nat.Primes) (x : P₁),
      e (L₁.lambda.adams p.val x) = L₂.lambda.adams p.val (e x))
    (hflat : ((algebraMap P₂ (N.envelope L₂ K₂)).comp (algebraMap A P₂)).Flat) :
    ((algebraMap P₁ (N.envelope L₁ K₁)).comp (algebraMap A P₁)).Flat := by
  obtain ⟨f, hf⟩ := fractionMap_exists N e.toAlgHom (fun x hx => (hK x).mp hx)
    (fun p => RingHom.ext fun x => by
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgEquiv.toAlgHom_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom] using hφ p x)
  obtain ⟨g, hg⟩ := fractionMap_exists N (K₁ := K₂) (K₂ := K₁) e.symm.toAlgHom
    (fun x hx => (hK (e.symm x)).mpr ((e.apply_symm_apply x).symm ▸ hx))
    (fun p => RingHom.ext fun x => e.injective (by
      simpa only [RingHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
        e.apply_symm_apply] using (hφ p (e.symm x)).symm))
  have leftInv {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
      {L : LambdaAlgebra G B} {L' : LambdaAlgebra G C} {I : Ideal B} {J : Ideal C}
      (s : B ≃ₐ[A] C) (i : N.fractions L I →ₐ[A] N.fractions L' J)
      (j : N.fractions L' J →ₐ[A] N.fractions L I)
      (hi : ∀ x, (i x).val = IsLocalization.map _ s.toAlgHom.toRingHom
        (algHom_preserves_allDenoms N s.toAlgHom) x.val)
      (hj : ∀ x, (j x).val = IsLocalization.map _ s.symm.toAlgHom.toRingHom
        (algHom_preserves_allDenoms N s.symm.toAlgHom) x.val) : Function.LeftInverse j i := by
    let l : Localization (N.allDenoms B) →+* Localization (N.allDenoms C) := IsLocalization.map (Localization (N.allDenoms C)) s.toAlgHom.toRingHom
      (algHom_preserves_allDenoms N s.toAlgHom)
    let l' : Localization (N.allDenoms C) →+* Localization (N.allDenoms B) := IsLocalization.map (Localization (N.allDenoms B)) s.symm.toAlgHom.toRingHom
      (algHom_preserves_allDenoms N s.symm.toAlgHom)
    have hid : l'.comp l = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (N.allDenoms B)
      exact RingHom.ext fun x => (congrArg l' (IsLocalization.map_eq _ x)).trans
        ((IsLocalization.map_eq _ (s x)).trans (congrArg (algebraMap B _) (s.symm_apply_apply x)))
    intro x
    exact Subtype.ext ((hj _).trans ((congrArg l' (hi x)).trans (RingHom.congr_fun hid x.val)))
  let t := AlgEquiv.ofBijective f ⟨(leftInv e f g hf hg).injective,
    (leftInv e.symm g f hg hf).surjective⟩
  have hJ := fractionIdeal_map N (f := f)
  have hle := Ideal.map_le_iff_le_comap.mp hJ.le
  let t' := AdicCompletion.mapEquivOfBijective f hle fun n =>
    (Ideal.quotientEquiv _ _ t.toRingEquiv (by rw [Ideal.map_pow]; exact congrArg (· ^ n) hJ.symm)).bijective
  have he : t'.symm.toRingHom.comp ((algebraMap P₂ (N.envelope L₂ K₂)).comp (algebraMap A P₂)) =
      (algebraMap P₁ (N.envelope L₁ K₁)).comp (algebraMap A P₁) := by
    apply RingHom.ext
    intro x
    exact t'.symm.commutes x
  exact he ▸ hflat.comp (RingHom.Flat.of_bijective t'.symm.bijective)

end

section

private theorem rename_adams {ι κ : Type u} (s : ι → κ)
    (L : LambdaAlgebra G (MvPolynomial ι A)) (M : LambdaAlgebra G (MvPolynomial κ A))
    (p : Nat.Primes)
    (hL : ∀ i, L.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (hM : ∀ i, M.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val) :
    (MvPolynomial.rename s).toRingHom.comp (L.special.adamsRingHom p.property.ne_zero) =
      (M.special.adamsRingHom p.property.ne_zero).comp (MvPolynomial.rename s).toRingHom := by
  have base {B : Type u} [CommRing B] [Algebra A B] (T : LambdaAlgebra G B) (x : A) :
      T.lambda.adams p.val (algebraMap A B x) = algebraMap A B (G.lambda.adams p.val x) := by
    let m : PreLambdaHom G.lambda T.lambda :=
      { toRingHom := algebraMap A B
        map_lambda' := fun n y => (T.map_lambda n y).symm }
    exact (m.map_adams p.val x).symm
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PreLambdaStructure.IsSpecial.coe_adamsRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, base]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PreLambdaStructure.IsSpecial.coe_adamsRingHom, hL, hM, map_pow, MvPolynomial.rename_X]

open AlgebraicGeometry in
open scoped AlgebraicGeometry in
private theorem chart_flat (a : ℕ) : (coeff a).Flat := by
  classical
  let f := Spec.map (CommRingCat.ofHom (algebraMap A₀ R))
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have scalars : openScalars f ⊤ = e.toRingHom.comp (algebraMap A₀ R) := by
    dsimp only [openScalars, f]
    have ht : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ ⊤)).op = 𝟙 _ := rfl
    rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  let V := X.generators.map e.toEquiv.toEmbedding
  let s := Finset.equivMap e.toEquiv.toEmbedding X.generators
  let C : DiagonalChart f :=
    { U := ⊤
      affine := isAffineOpen_top _
      V := V
      generates := by
        intro y
        have onto : Function.Surjective (MvPolynomial.aeval (R := A₀) (Subtype.val : X.generators → R)) :=
          (AlgHom.range_eq_top _).mp ((Algebra.adjoin_eq_range A₀ (X.generators : Set R)).symm.trans X.generate)
        obtain ⟨z, hz⟩ := onto (e.symm y)
        refine ⟨MvPolynomial.rename s z, ?_⟩
        rw [MvPolynomial.eval₂Hom_rename, scalars]
        have h := MvPolynomial.map_aeval (Subtype.val : X.generators → R) e.toRingHom z
        exact h.symm.trans ((congrArg e hz).trans (e.apply_symm_apply y)) }
  have : Smooth f := (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr X.smooth)
  let t : Fin (a+1) × X.generators ≃ Fin (a+1) × C.V := (Equiv.refl _).prodCongr s
  let φ := MvPolynomial.renameEquiv A t
  apply envelope_equiv_flat N (L₂ := C.polynomialLambda a N) (K₂ := C.kernel a) φ
  · intro x
    have hv : C.evaluation a (φ x) = e (X.augmentation a x) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename t x) = _
      rw [MvPolynomial.eval₂Hom_rename, Chart.augmentation]
      change _ = e.toRingHom _
      rw [MvPolynomial.map_eval₂Hom]
      change MvPolynomial.eval₂Hom ((openScalars f ⊤).comp (Ideal.Quotient.mk G.I)) _ x = _
      rw [scalars]
      rfl
    change X.augmentation a x = 0 ↔ C.evaluation a (φ x) = 0
    rw [hv, map_eq_zero_iff _ e.injective]
  · intro p x
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PreLambdaStructure.IsSpecial.coe_adamsRingHom, φ, MvPolynomial.renameEquiv_apply] using
      RingHom.congr_fun (rename_adams t (X.toric a) (C.polynomialLambda a N) p
      (X.adams a p.val p.property.ne_zero) ((C.lambda_exists a N).exists.choose_spec
        ⟨_, p.property.pos⟩)) x
  · exact C.envelope_flat a N

end

section

open scoped nonZeroDivisors

private theorem normalization_ideal_flat (N : Normalization G) : Module.Flat A G.I := by
  rcases N.principal with h | ⟨h, hh, he⟩
  · rw [h]
    infer_instance
  · let f := LinearMap.toSpanSingleton A A h
    have hf : Function.Injective f := fun a b hab => (isLeftRegular_iff_isRegular.mp hh).right hab
    let e := LinearEquiv.ofInjective f hf ≪≫ₗ
      LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton h).trans he.symm)
    exact Module.Flat.of_linearEquiv e.symm

private theorem prime_mem_denoms (p : Nat.Primes) : (p.val : A) ∈ N.denoms :=
  (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom A).toMonoidHom ≤ N.denoms)
    ⟨(p.val : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
      (Int.natCast_ne_zero.mpr p.property.ne_zero), by simp⟩

private theorem denoms_regular : N.denoms ≤ nonZeroDivisors A := by
  have : IsAdicComplete G.I A := N.complete
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : Module.Flat A G.I := normalization_ideal_flat N
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨z, hz, rfl⟩
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply isLeftRegular_iff_isRegular.mp
    apply (TauCeti.IsDerivedComplete.of_isAdicComplete (I := G.I) (M := A)).isLeftRegular_of_quotient
      G.locallyPrincipal.fg
    change IsLeftRegular (Ideal.Quotient.mk G.I (z : A))
    rw [map_intCast, isLeftRegular_iff_right_eq_zero_of_mul]
    intro y hy
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (nonZeroDivisors.ne_zero hz)).mp
      (by simpa only [zsmul_eq_mul] using hy)
  · rintro _ ⟨⟨p, j⟩, rfl⟩
    exact isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp (N.denom_regular p j))

private theorem fraction_adic_ext {B D : Type*} [CommRing B] [CommRing D]
    {S : Submonoid B} (F : Subalgebra B (Localization S)) (I : Ideal B) (hI : I.FG)
    (J : Ideal D) [IsHausdorff J D] (b : B →+* D) (hc : I.map b ≤ J)
    (hu : ∀ s : S, IsLeftRegular (b s.val)) :
    let I' := I.map (algebraMap B F)
    ∀ f g : AdicCompletion I' F →+* D,
      f.comp (algebraMap B _) = b → g.comp (algebraMap B _) = b → f = g := by
  intro I' f g hf hg
  let i := algebraMap F (AdicCompletion I' F)
  have hb : i.comp (algebraMap B F) = algebraMap B (AdicCompletion I' F) := rfl
  have cont (k : AdicCompletion I' F →+* D) (hk : k.comp (algebraMap B _) = b) :
      I'.map i ≤ J.comap k := by
    rw [← Ideal.map_le_iff_le_comap]
    simpa only [I', Ideal.map_map, ← RingHom.comp_assoc i, hb, hk] using hc
  apply AdicCompletion.ringHom_ext (hI.map _) (cont f hf) (cont g hg)
  apply fraction_hom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, hb, hf, hg]
  · intro s
    exact (RingHom.congr_fun hg s.val).symm ▸ hu s

private theorem chart_envelope_ext {D : Type u} [CommRing D] (a : ℕ) (c : A →+* D)
    [IsHausdorff (G.I.map c) D] {f g : E a →+* D}
    (hg : g.comp (coeff a) = c)
    (hfg : f.comp (algebraMap (P a) (E a)) = g.comp (algebraMap (P a) (E a)))
    (hreg : ∀ d ∈ N.denoms, IsLeftRegular (c d)) : f = g := by
  let b := g.comp (algebraMap (P a) (E a))
  apply fraction_adic_ext (N.fractions (X.toric a) (K a)) (G.I.map (algebraMap A (P a)))
    (G.locallyPrincipal.fg.map _) (G.I.map c) b _ _ f g hfg rfl
  · rw [Ideal.map_map, RingHom.comp_assoc]
    exact (congrArg G.I.map hg).le
  · rintro ⟨_, d, hd, rfl⟩
    exact (RingHom.congr_fun hg d).symm ▸ hreg d hd

private theorem chart_envelope_complete (a : ℕ) :
    IsAdicComplete (G.I.map (coeff a)) (E a) := by
  let F := N.fractions (X.toric a) (K a)
  let J := N.fractionIdeal (X.toric a) (K a)
  let D := AdicCompletion J F
  have hJ : J.map (algebraMap F D) = G.I.map (coeff a) := by
    simp only [J, Normalization.fractionIdeal, Ideal.map_map]
    rfl
  rw [← hJ]
  exact (IsAdicComplete.map_algebraMap_iff (S := D) J D).mpr
    (AdicCompletion.isAdicComplete ((G.locallyPrincipal.fg.map _).map _))

private theorem chart_jet_ext (a n : ℕ) {D : Type u} [CommRing D] [Algebra ℚ D]
    {f g : E a →+* D}
    (hfg : f.comp (algebraMap (P a) (E a)) = g.comp (algebraMap (P a) (E a)))
    (hI : (G.I.map (g.comp (coeff a))) ^ (n+1) = ⊥) : f = g := by
  let c := g.comp (coeff a)
  have : IsHausdorff (G.I.map c) D := by
    constructor
    intro x hx
    apply Ideal.mem_bot.mp
    rw [← hI]
    exact (by simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] using hx (n+1))
  apply chart_envelope_ext N X a c rfl hfg
  intro d hd
  have hd' : algebraMap A (P a) d ∈ N.allDenoms (P a) := ⟨_, hd, rfl⟩
  exact (jet_units N (g.comp (algebraMap (P a) (E a))) (fun x hx =>
    ⟨n+1, Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow (Ideal.mem_map_of_mem c hx) (n+1))⟩)
    ⟨_, hd'⟩).isRegular.left

end


section

open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped nonZeroDivisors
variable {B : Type u} [CommRing B]

private theorem single_complete {I : Ideal B} (M : ModuleCat.{u} B)
    [IsAdicComplete I M] : _root_.IsDerivedComplete I ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M) := by
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat.{u} B) (I := ℕ)
  have : PreservesLimitsOfShape (Discrete ℕ) (CochainComplex.singleFunctor (ModuleCat.{u} B) 0) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 0))
  have : PreservesLimitsOfShape (Discrete ℕ)
      (CochainComplex.singleFunctor (ModuleCat.{u} B) 0 ⋙ DerivedCategory.Q) :=
    comp_preservesLimitsOfShape _ _
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0) :=
    preservesLimitsOfShape_of_natIso (DerivedCategory.singleFunctorIsoCompQ _ 0).symm
  intro h hh
  apply isDerivedCompleteAt_map (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0) M h
  let e := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let t := ModuleCat.ofHom (telescope M h)
  have ht : e.inv ≫ oneSubSmulShift M h = t ≫ e.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι, ModuleCat.piIsoPi_inv_kernel_ι]
    ext x
    exact (telescope_apply h x n).symm
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff e.inv, ht, isIso_comp_right_iff,
    ConcreteCategory.isIso_iff_bijective]
  exact (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := M)).bijective hh

/-- A derived-complete object receives only the zero map from an object on which the
completing element acts invertibly. -/
private theorem hom_zero_of_invertible_scalar {X Y : DerivedCategory (ModuleCat.{u} B)} {h : B} (hc : IsDerivedCompleteAt Y h)
    (hi : IsIso (h • 𝟙 X)) (f : X ⟶ Y) : f = 0 := by
  exact DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc
    ⟨fun _ _ e => (cancel_epi _).mp e,
      fun g => ⟨inv (h • 𝟙 X) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩ f

private theorem precomp_triangle {T : Triangle (DerivedCategory (ModuleCat.{u} B))} (hd : T ∈ distTriang (DerivedCategory (ModuleCat.{u} B)))
    {Y : DerivedCategory (ModuleCat.{u} B)} {h : B} (hc : IsDerivedCompleteAt Y h) (hi : IsIso (h • 𝟙 T.obj₃)) :
    Function.Bijective (fun f : T.obj₂ ⟶ Y => T.mor₁ ≫ f) := by
  constructor
  · intro f g he
    apply sub_eq_zero.mp
    obtain ⟨k, hk⟩ := T.yoneda_exact₂ hd (f - g)
      (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr he)
    rw [hk, hom_zero_of_invertible_scalar hc hi k, comp_zero]
  · intro f
    have hshift : IsIso (h • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨k, hk⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hd) f
      (hom_zero_of_invertible_scalar hc hshift _)
    exact ⟨k, hk.symm⟩

private theorem precomp_single_of_ker_coker {M N : Type u} [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (f : M →ₗ[B] N) {h : B}
    (hk : Function.Bijective (fun x : LinearMap.ker f => h • x))
    (hq : Function.Bijective (fun x : N ⧸ LinearMap.range f => h • x))
    (Y : DerivedCategory (ModuleCat.{u} B)) (hc : IsDerivedCompleteAt Y h) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} B) 0
    Function.Bijective (fun g : S.obj (ModuleCat.of B N) ⟶ Y => S.map (ModuleCat.ofHom f) ≫ g) := by
  let u := f.rangeRestrict
  let v := f.range.subtype
  have hker : LinearMap.ker u = LinearMap.ker f := LinearMap.ker_rangeRestrict f
  let s := ModuleCat.shortComplexOfCompEqZero u.ker.subtype u u.comp_ker_subtype
  have hs : s.ShortExact := ModuleCat.shortComplex_shortExact s u.exact_subtype_ker_map
    u.ker.subtype_injective f.surjective_rangeRestrict
  let t := ModuleCat.shortComplexOfCompEqZero v f.range.mkQ (LinearMap.exact_subtype_mkQ f.range).linearMap_comp_eq_zero
  have ht : t.ShortExact := ModuleCat.shortComplex_shortExact t (LinearMap.exact_subtype_mkQ _)
    f.range.subtype_injective f.range.mkQ_surjective
  have hiso (M' : ModuleCat.{u} B) (hb : Function.Bijective (fun x : M' => h • x)) :
      IsIso (h • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M')) := by
    have : IsIso (h • 𝟙 M') := (ConcreteCategory.isIso_iff_bijective _).mpr hb
    rw [← (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).map_id, ← Functor.map_smul]
    infer_instance
  have hk' : Function.Bijective (fun x : u.ker => h • x) := hker.symm ▸ hk
  have h₁ := hiso s.X₁ hk'
  have h₁' : IsIso (h • 𝟙 (((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj s.X₁)⟦(1 : ℤ)⟧)) := by
    rw [← (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (1 : ℤ)).map_id, ← Functor.map_smul]
    infer_instance
  have h₂ := precomp_triangle (rot_of_distTriang _ hs.singleTriangle_distinguished) hc h₁'
  have h₃ := precomp_triangle ht.singleTriangle_distinguished hc (hiso t.X₃ hq)
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} B) 0
  have hh : Function.Bijective (fun g : S.obj (ModuleCat.of B N) ⟶ Y =>
      S.map (ModuleCat.ofHom u) ≫ S.map (ModuleCat.ofHom v) ≫ g) := h₂.comp h₃
  change Function.Bijective (fun g : S.obj (ModuleCat.of B N) ⟶ Y => S.map (ModuleCat.ofHom (v.comp u)) ≫ g)
  have he : S.map (ModuleCat.ofHom (v.comp u)) = S.map (ModuleCat.ofHom u) ≫
      S.map (ModuleCat.ofHom v) := S.map_comp (ModuleCat.ofHom u) (ModuleCat.ofHom v)
  simpa only [he, Category.assoc] using hh

private theorem reflection_iso_of_precomp {I : Ideal B} (hI : I.FG) {X Z : DerivedCategory (ModuleCat.{u} B)} (i : X ⟶ Z)
    (hz : _root_.IsDerivedComplete I Z)
    (hi : ∀ Y : DerivedCategory (ModuleCat.{u} B), _root_.IsDerivedComplete I Y → Function.Bijective (fun g : Z ⟶ Y => i ≫ g)) :
    ∃ e : (completionFunctor I hI).obj X ≅ Z, (completionUnit I hI).app X ≫ e.hom = i := by
  have H := DerivedCompletion.derivedCompletion_isReflection B (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  let C := (completionFunctor I hI).obj X
  let η := (completionUnit I hI).app X
  have hη (Y : DerivedCategory (ModuleCat.{u} B)) (hY : _root_.IsDerivedComplete I Y) :
      Function.Bijective (fun g : C ⟶ Y => η ≫ g) := H.2 X Y hY
  have hC : _root_.IsDerivedComplete I C := H.1 X
  obtain ⟨f, hf : η ≫ _ = i⟩ := (hη Z hz).surjective i
  obtain ⟨g, hg : i ≫ _ = η⟩ := (hi C hC).surjective η
  refine ⟨⟨f, g, (hη C hC).injective ?_, (hi Z hz).injective ?_⟩, hf⟩
  · change η ≫ f ≫ g = η ≫ 𝟙 C
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · change i ≫ g ≫ f = i ≫ 𝟙 Z
    rw [← Category.assoc, hg, hf, Category.comp_id]

/-- A regular generator acts bijectively on the kernel and cokernel of ordinary completion. -/
private theorem principal_kernel_cokernel (h : B) (hr : IsLeftRegular h) :
    let i := AdicCompletion.of (Ideal.span {h}) B
    Function.Bijective (fun x : LinearMap.ker i => h • x) ∧
      Function.Bijective (fun x : AdicCompletion (Ideal.span {h}) B ⧸ LinearMap.range i => h • x) := by
  let I := Ideal.span {h}
  let C := AdicCompletion I B
  let i := AdicCompletion.of I B
  have hfg : I.FG := Submodule.fg_span_singleton h
  have hc : IsSMulRegular C h := hr.isSMulRegular.adicCompletion
  have hk (x : B) : x ∈ i.ker ↔ ∀ n : ℕ, h ^ n ∣ x := AdicCompletion.of_span_singleton_eq_zero_iff
  refine ⟨⟨fun x y hxy => Subtype.ext (hr (congrArg Subtype.val hxy)), ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ : h ∣ x.val := by simpa only [pow_one] using (hk _).mp x.property 1
    have hy' : y ∈ i.ker := (hk _).mpr (fun n => by
      obtain ⟨z, hz⟩ := (hk _).mp x.property (n + 1)
      exact ⟨z, hr (by change h * y = h * (h ^ n * z); rw [← hy, hz, pow_succ', mul_assoc])⟩)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy.symm⟩
  constructor
  · apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap B (C ⧸ i.range) h)).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective z
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show Submodule.Quotient.mk (h • x) = (0 : C ⧸ i.range) from hz)
    have hm := AdicCompletion.comap_of_smul_top_le hfg B
    have ha' : a ∈ I • (⊤ : Submodule B B) := hm (show i a ∈ I • (⊤ : Submodule B C) from
      ha ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self h) Submodule.mem_top)
    rw [Submodule.ideal_span_singleton_smul] at ha'
    obtain ⟨b, -, hb⟩ := ha'
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hc ((i.map_smul h b).symm.trans ((congrArg i hb).trans ha))⟩
  · intro z
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective z
    have hx : x ∈ i.range ⊔ I • (⊤ : Submodule B C) := by
      rw [AdicCompletion.range_of_sup_smul_top_eq_top hfg B]; exact Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.ideal_span_singleton_smul] at hy
    obtain ⟨b, -, rfl⟩ := hy
    have ha : i.range.mkQ (i a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    exact ⟨i.range.mkQ b, by rw [map_add, ha, zero_add]; exact (i.range.mkQ.map_smul h b).symm⟩

private theorem regular_on_ideal_powers {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (I : Ideal B) [IsAddTorsionFree (B ⧸ I)] (p : Nat.Primes)
    (hp : IsSMulRegular C (p.val : C)) (hI : I = ⊥ ∨ ∃ h : B, IsLeftRegular h ∧ I = Ideal.span {h})
    (m : ℕ) : IsSMulRegular (C ⧸ ((I.map (algebraMap B C)) ^ m • ⊤ : Submodule C C)) (p.val : C) := by
  rcases hI with rfl | ⟨h, hh, rfl⟩
  · cases m with
    | zero =>
      rw [pow_zero, one_smul, isSMulRegular_quotient_iff_mem_of_smul_mem]
      exact fun _ _ => Submodule.mem_top
    | succ n =>
      rw [Ideal.map_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero _), zero_smul]
      exact ((Submodule.quotEquivOfEqBot _ rfl).isSMulRegular_congr _).mpr hp
  have hr : IsSMulRegular (B ⧸ Ideal.span {h}) (p.val : B) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
  have hs : RingTheory.Sequence.IsWeaklyRegular B [h, (p.val : B)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hh.isSMulRegular, ((QuotSMulTop.equivQuotSpanSingleton h).isSMulRegular_congr _).mpr hr⟩
  have hs' := hs.of_flat (S := C)
  simp only [List.map_cons, List.map_nil, map_natCast] at hs'
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using hs'.isSMulRegular_quotSMulTop_pow m 1

private theorem principal_sup_equiv {B : Type u} [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] (h : B)
    (hp : ∀ m : ℕ, IsSMulRegular (B ⧸ (I ^ m • ⊤ : Submodule B B)) h) :
    let J := Ideal.span {h}
    ∃ e : AdicCompletion J B ≃ₗ[B] AdicCompletion (J ⊔ I) B, ∀ x,
      e (AdicCompletion.of J B x) = AdicCompletion.of (J ⊔ I) B x := by
  let J := Ideal.span {h}
  let c := ((AdicCompletion.congr J (AdicCompletion.ofLinearEquiv I B)).restrictScalars B).trans
    (AdicCompletion.iteratedEquivSup B hp)
  refine ⟨c, fun x => ?_⟩
  exact (AdicCompletion.iteratedEquivSup_apply hp
    (AdicCompletion.of J _ (AdicCompletion.of I B x))).trans (AdicCompletion.iteratedToSup_of_of J I B x)


private theorem restriction_divisible [Algebra A B]
    {D : Type u} [AddCommGroup D] [Module A D] [Module B D] [IsScalarTower A B D]
    (i : B →ₗ[B] D) (n : ℕ)
    (hk : Function.Bijective (fun x : i.ker => (n : B) • x))
    (hq : Function.Bijective (fun x : D ⧸ i.range => (n : B) • x)) :
    let f := i.restrictScalars A
    Function.Bijective (fun x : f.ker => (n : A) • x) ∧
      Function.Bijective (fun x : D ⧸ f.range => (n : A) • x) := by
  let f := i.restrictScalars A
  have transfer {U V : Type u} [AddCommGroup U] [AddCommGroup V] (j : U ≃+ V)
      (hv : Function.Bijective (fun x : V => n • x)) :
      Function.Bijective (fun x : U => n • x) := by
    have he : (fun x : U => n • x) = j.symm ∘ (fun x : V => n • x) ∘ j := by
      funext x
      simp only [Function.comp_apply, ← map_nsmul, j.symm_apply_apply]
    rw [he]
    exact j.symm.bijective.comp (hv.comp j.bijective)
  have hk' : Function.Bijective (fun x : f.ker => (n : A) • x) := by
    dsimp only [f]
    rw [LinearMap.ker_restrictScalars]
    simp only [Nat.cast_smul_eq_nsmul] at hk ⊢
    exact transfer (i.ker.restrictScalarsEquiv A).toAddEquiv hk
  have hq' : Function.Bijective (fun x : D ⧸ f.range => (n : A) • x) := by
    dsimp only [f]
    rw [LinearMap.range_restrictScalars]
    simp only [Nat.cast_smul_eq_nsmul] at hq ⊢
    exact transfer (Submodule.Quotient.restrictScalarsEquiv A i.range).toAddEquiv hq
  exact ⟨hk', hq'⟩

/-- For a flat algebra already complete along I, its ordinary (p,I)-completion
represents derived p-completion in the derived category of the base. -/
private theorem flat_prime_completion (N : Normalization G) (p : Nat.Primes) [Algebra A B] [Module.Flat A B]
    (hB : IsAdicComplete (G.I.map (algebraMap A B)) B) (H : Ideal B)
    (hbase : (Ideal.span {(p.val : A)} ⊔ G.I).map (algebraMap A B) = H) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let M := S.obj (ModuleCat.of A B)
    let J := Ideal.span {(p.val : A)}
    ∃ e : (completionFunctor J (Submodule.fg_span_singleton _)).obj M ≅
        S.obj (ModuleCat.of A (AdicCompletion H B)),
      (completionUnit J _).app M ≫ e.hom = S.map
        (ModuleCat.ofHom ((AdicCompletion.of H B).restrictScalars A)) := by
  let J := Ideal.span {(p.val : A)}
  let JB := Ideal.span {(p.val : B)}
  let C := AdicCompletion JB B
  let i := AdicCompletion.of JB B
  have hm : J.map (algebraMap A B) = JB := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsAdicComplete J C := by
    apply (IsAdicComplete.map_algebraMap_iff (S := B) J C).mp
    rw [hm]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have hd : (p.val : A) ∈ N.denoms := prime_mem_denoms N p
  have hpA := (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).left
  have hp : IsLeftRegular (p.val : B) := by
    exact (show IsSMulRegular B (p.val : B) from
      by simpa only [map_natCast] using (hpA.isSMulRegular.of_flat (S := B))).isLeftRegular
  obtain ⟨hk, hq⟩ := principal_kernel_cokernel (p.val : B) hp
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let f := i.restrictScalars A
  obtain ⟨hk', hq'⟩ := restriction_divisible (A := A) i p.val hk hq
  obtain ⟨e, he⟩ := reflection_iso_of_precomp (Submodule.fg_span_singleton (p.val : A))
    (S.map (ModuleCat.ofHom f)) (single_complete (I := J) (ModuleCat.of A C))
    (fun Y hY => precomp_single_of_ker_coker f hk' hq' Y (hY _ (Ideal.mem_span_singleton_self _)))
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have hH : H = JB ⊔ G.I.map (algebraMap A B) := by rw [← hbase, Ideal.map_sup]; exact congrArg (· ⊔ _) hm
  obtain ⟨j, hj⟩ : ∃ j : C ≃ₗ[B] AdicCompletion H B, ∀ x, j (i x) = AdicCompletion.of H B x := by
    rw [hH]
    exact principal_sup_equiv _ _ (regular_on_ideal_powers G.I p hp N.principal)
  refine ⟨e ≪≫ S.mapIso (j.restrictScalars A).toModuleIso, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, he]
  exact (S.map_comp _ _).symm.trans (congrArg S.map (ModuleCat.hom_ext (LinearMap.ext hj)))

end


section

open scoped nonZeroDivisors

private def powersSystem {B : Type*} [CommRing B] (I : Ideal B) : System B where
  level n := I ^ n • ⊤
  anti _ _ h := by simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.pow_le_pow_right (I := I) h

private theorem powersSystem_bijective {B : Type*} [CommRing B] (I : Ideal B) [IsAdicComplete I B] :
    Function.Bijective (powersSystem I).of := by
  let T := powersSystem I
  have hs {i j : ℕ} (h : i ≤ j) (x : B ⧸ T.level j) :
      AdicCompletion.transitionMap I B h x = Ideal.Quotient.factor (T.anti h) x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  let e : T.limit ≃ AdicCompletion I B :=
    { toFun := fun x => ⟨x.val, fun h => (hs h _).trans (T.compat x h)⟩
      invFun := fun x => ⟨x.val, TauCeti.mem_ringTowerLimit.mpr fun n =>
        (hs (Nat.le_succ n) _).symm.trans (x.property (Nat.le_succ n))⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => AdicCompletion.ext fun _ => rfl }
  exact (Function.Bijective.of_comp_iff' e.bijective T.of).mp (AdicCompletion.ofLinearEquiv I B).bijective

/-- The comparison of two filtrations modulo an element can be tested by mutual
refinement of the shifted levels. The stronger containment before reduction
gives cancellation on the finer completion. -/
private theorem comparison_mod_scalar {B : Type*} [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] (F : System B) (t : B) (hreg : ∀ n x, t * x ∈ I ^ n → x ∈ I ^ n)
    (u : ℕ → ℕ) (hu : Monotone u) (hn : ∀ n, n ≤ u n)
    (hI : ∀ n, I ^ (n+1) ≤ F.level n)
    (hs : ∀ n, F.level (u n) ≤ I ^ (n+1) ⊔ Ideal.span {t} * F.level n) :
    Function.Injective (F.of t * ·) ∧ Function.Bijective (F.reduce t) := by
  let T := powersSystem I
  let V := Ideal.span {t}
  have ht (n : ℕ) : T.level n = I ^ n := by
    change I ^ n • ⊤ = _
    rw [smul_eq_mul, Ideal.mul_top]
  have hc : F.ColonShrinks t := by
    intro n
    refine ⟨u n, hn n, fun x hx => ?_⟩
    obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.mp (hs n hx)
    obtain ⟨v, hv, rfl⟩ := Ideal.mem_span_singleton_mul.mp hw
    have hz' : t * (x - v) ∈ I ^ (n+1) := by rwa [mul_sub, ← he, add_sub_cancel_right]
    exact sub_add_cancel x v ▸ (F.level n).add_mem (hI n (hreg _ _ hz')) hv
  refine ⟨F.regular_of_colonShrinks t hc, ?_⟩
  have hcT : T.ColonShrinks t := fun n => ⟨n, le_rfl, by simpa only [ht] using hreg n⟩
  let e := RingEquiv.ofBijective T.of (powersSystem_bijective I)
  let e₀ := Ideal.quotientEquiv V (Ideal.span {T.of t}) e
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  let e₁ := T.quotientAddIdealEquiv t hcT
  have hv (n : ℕ) : (T.addIdeal V).level (n+1) ≤ (F.addIdeal V).level n :=
    sup_le_sup_right (ht _ ▸ hI n) V
  have hw (n : ℕ) : (F.addIdeal V).level (u n) ≤ (T.addIdeal V).level n := by
    change F.level (u n) ⊔ V ≤ T.level n ⊔ V
    refine sup_le ?_ le_sup_right
    exact (hs n).trans (sup_le (le_sup_of_le_left (ht n ▸ Ideal.pow_le_pow_right (Nat.le_succ n)))
      (le_sup_of_le_right Ideal.mul_le_left))
  let e₂ := (T.addIdeal V).cofinal (F.addIdeal V) Nat.succ u (fun _ _ h => Nat.succ_le_succ h) hu hv hw
    Nat.le_succ hn
  let e₃ := F.quotientAddIdealEquiv t hc
  have formula (x : B) :
      e₃ (F.reduce t (Ideal.Quotient.mk V x)) = e₂ (e₁ (e₀ (Ideal.Quotient.mk V x))) := by
    rw [show F.reduce t (Ideal.Quotient.mk V x) = Ideal.Quotient.mk _ (F.of x) from rfl,
      show e₀ (Ideal.Quotient.mk V x) = Ideal.Quotient.mk _ (T.of x) from rfl,
      show e₁ (Ideal.Quotient.mk _ (T.of x)) = _ from T.quotientAddIdealEquiv_mk t hcT _,
      show e₃ (Ideal.Quotient.mk _ (F.of x)) = _ from F.quotientAddIdealEquiv_mk t hc _,
      T.addIdealMap_of, F.addIdealMap_of]
    exact ((T.addIdeal V).map_of (F.addIdeal V) (RingHom.id B) Nat.succ (fun _ _ h => Nat.succ_le_succ h) hv x).symm
  have he : (fun x => e₃ (F.reduce t x)) = (fun x => e₂ (e₁ (e₀ x))) := by
    funext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact formula b
  apply (Function.Bijective.of_comp_iff' e₃.bijective (F.reduce t)).mp
  change Function.Bijective (fun x => e₃ (F.reduce t x))
  rw [he]
  exact e₂.bijective.comp (e₁.bijective.comp e₀.bijective)

private theorem chart_jet_kernel_antitone (a : ℕ) :
    Antitone (fun r => RingHom.ker (X.jet_existsUnique N a r).exists.choose) := by
  intro m n hmn
  have hmn' := Nat.succ_le_succ hmn
  let τ (j : ℕ) := (X.jet_existsUnique N a j).exists.choose
  have hτ (j : ℕ) := (X.jet_existsUnique N a j).exists.choose_spec
  let q := Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right (I := K a) hmn')
  let t := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
  have ht : t.toRingHom.comp (τ n) = τ m := by
    apply (X.jet_existsUnique N a m).unique ?_ (hτ m)
    rw [RingHom.comp_assoc, hτ n]
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeRight_apply, t, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, q, Ideal.Quotient.factorₐ_apply_mk]
  change RingHom.ker (τ n) ≤ RingHom.ker (τ m)
  intro x hx
  have hzero := RingHom.mem_ker.mp hx
  exact RingHom.mem_ker.mpr (by rw [← ht, RingHom.comp_apply, hzero, map_zero])

private theorem chart_factorial_mod_prime (p : Nat.Primes) (a : ℕ) :
    let F := X.factorialSystem N a
    Function.Injective (F.of (p.val : E a) * ·) ∧ Function.Bijective (F.reduce (p.val : E a)) := by
  let c := coeff a
  let := c.toAlgebra
  let I := G.I.map c
  let F := X.factorialSystem N a
  have : Module.Flat A (E a) := chart_flat N X a
  have : IsAdicComplete I (E a) := chart_envelope_complete N X a
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have hd : (p.val : A) ∈ N.denoms := prime_mem_denoms N p
  have hpA := (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).left
  have hp : IsSMulRegular (E a) (p.val : E a) := by
    simpa only [map_natCast] using (hpA.isSMulRegular.of_flat (S := E a))
  have hreg (n : ℕ) (x : E a) (hx : (p.val : E a) * x ∈ I ^ n) : x ∈ I ^ n := by
    have h := regular_on_ideal_powers (C := E a) G.I p hp N.principal n
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem, smul_eq_mul, Ideal.mul_top] at h
    exact h _ hx
  let u := fun n : ℕ => (n + n + 3) * p.val
  have hu : Monotone u := fun _ _ h => Nat.mul_le_mul_right _ (by omega)
  have hn (n : ℕ) : n ≤ u n := (show n ≤ n+n+3 by omega).trans
    (Nat.le_mul_of_pos_right _ p.property.pos)
  refine comparison_mod_scalar I F (p.val : E a) hreg u hu hn (fun n => ?_) (fun n => ?_)
  · change I ^ (n+1) ≤ X.finiteIdeal N a n n
    exact (Ideal.map_pow c G.I _).symm.le.trans le_sup_left
  · have hrs := Nat.succ_le_succ (hn n)
    obtain ⟨d, he, hd⟩ := factorial_transition N p (n+1) (u n+1) ⟨n+1, Nat.succ_pos _⟩ 1 hrs (by
      have hdiv := Nat.div_le_self (n+1) p.val
      have hmono := Nat.div_le_div_right (Nat.le_succ (u n)) (c := p.val)
      rw [show u n / p.val = n+n+3 from Nat.mul_div_cancel _ p.property.pos] at hmono
      change (n+1) / p.val + (n+1) + 1 ≤ (u n+1) / p.val
      exact le_trans (by omega : _ ≤ n+n+3) hmono)
    let M := fun r => RingHom.ker (X.jet_existsUnique N a r).exists.choose
    change (G.I ^ (u n+1)).map c ⊔ (factorialIdeal G (u n+1)).map c * M (u n) ≤ _
    apply sup_le
    · rw [Ideal.map_pow]
      exact le_sup_of_le_left (Ideal.pow_le_pow_right hrs)
    · rw [factorialIdeal_eq_span N, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_le_iff]
      intro y hy
      have hmem : c (N.factorialGenerator (n+1)) * y ∈ F.level n := by
        apply Ideal.mem_sup_right
        rw [factorialIdeal_eq_span N, Ideal.map_span, Set.image_singleton]
        exact Ideal.mem_span_singleton_mul.mpr ⟨_, chart_jet_kernel_antitone N X a (hn n) hy, rfl⟩
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hd
      simp only [PNat.val_ofNat, pow_one] at hz
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [he, map_mul, map_add, map_mul, map_natCast]
      let b := c (N.factorialGenerator (n+1)) * y
      have hw' : c w ∈ I ^ (n+1) := Ideal.map_pow c G.I _ ▸ Ideal.mem_map_of_mem c hw
      have hi := (I ^ (n+1)).mul_mem_left b hw'
      have hpy : (p.val : E a) * (c z * b) ∈ Ideal.span {(p.val : E a)} * F.level n := Ideal.mem_span_singleton_mul.mpr
        ⟨c z * b, (F.level n).mul_mem_left _ hmem, rfl⟩
      exact (show c (N.factorialGenerator (n+1)) * ((p.val : E a) * c z + c w) * y =
        b * c w + (p.val : E a) * (c z * b) by dsimp only [b]; ring) ▸
        Submodule.add_mem_sup hi hpy

end

section

/-- Reduction modulo p and cancellation on the target suffice for the kernel
and cokernel of the comparison to be uniquely p-divisible. -/
private theorem completion_divisible {B : Type u} [CommRing B] (c : A →+* B)
    (F : System B) (p : Nat.Primes) (hp : IsLeftRegular (p.val : B))
    (hpF : IsLeftRegular (F.of (p.val : B))) (hr : Function.Bijective (F.reduce (p.val : B))) :
    letI := c.toAlgebra
    letI := (F.of.comp c).toAlgebra
    let f : B →ₐ[A] F.limit := { F.of with commutes' := fun _ => rfl }
    Function.Bijective (fun x : f.toLinearMap.ker => (p.val : A) • x) ∧
      Function.Bijective (fun x : F.limit ⧸ f.toLinearMap.range => (p.val : A) • x) := by
  let := c.toAlgebra
  let := (F.of.comp c).toAlgebra
  let f : B →ₐ[A] F.limit := { F.of with commutes' := fun _ => rfl }
  let t := (p.val : B)
  let k := f.toLinearMap.ker
  let q := f.toLinearMap.range.mkQ
  have hd (x : B) (y : F.limit) (h : F.of x = F.of t * y) : ∃ z, x = t * z := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hr.injective
    rw [map_zero]
    change Ideal.Quotient.mk _ (F.of x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, h⟩)
  have hm (x : B) : (p.val : A) • x = t * x := by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hmF (x : F.limit) : (p.val : A) • x = F.of t * x := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_natCast]
  constructor
  · refine ⟨fun x y h => Subtype.ext (hp (show t * x.val = t * y.val from
      (hm x.val).symm.trans ((congrArg Subtype.val h).trans (hm y.val)))), ?_⟩
    intro x
    have hx : F.of x.val = 0 := x.property
    obtain ⟨z, hz⟩ := hd x.val 0 (by rw [hx, mul_zero])
    have hz' : F.of z = 0 := hpF (show F.of t * F.of z = F.of t * 0 from ((F.of.map_mul t z).symm.trans ((congrArg F.of hz.symm).trans hx)).trans (mul_zero _).symm)
    exact ⟨⟨z, hz'⟩, Subtype.ext ((hm z).trans hz.symm)⟩
  · constructor
    · apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap A _ (p.val : A))).mpr
      intro z hz
      obtain ⟨y, rfl⟩ := f.toLinearMap.range.mkQ_surjective z
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp
        (show q ((p.val : A) • y) = 0 from (q.map_smul _ _).trans hz)
      have hx' : F.of x = F.of t * y := hx.trans (hmF y)
      obtain ⟨w, hw⟩ := hd x y hx'
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨w, hpF (show F.of t * F.of w = F.of t * y from (F.of.map_mul t w).symm.trans ((congrArg F.of hw.symm).trans hx'))⟩
    · intro z
      obtain ⟨y, rfl⟩ := f.toLinearMap.range.mkQ_surjective z
      obtain ⟨b, hb⟩ := hr.surjective (Ideal.Quotient.mk _ y)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hb)
      change F.of x - y = F.of t * w at hw
      have hf : q (F.of x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      refine ⟨q (-w), ?_⟩
      change (p.val : A) • q (-w) = q y
      rw [← q.map_smul, hmF, mul_neg, ← hw, neg_sub, map_sub, hf, sub_zero]

private theorem invert_of_complete_precomp (J : Ideal A) (hj : J.FG)
    {M T : DerivedCategory (ModuleCat.{u} A)} (f : M ⟶ T)
    (h : ∀ Y, _root_.IsDerivedComplete J Y → Function.Bijective (fun g : T ⟶ Y => f ≫ g)) :
    IsIso ((completionFunctor J hj).map f) := by
  let L := completionFunctor J hj
  let η := completionUnit J hj
  have H := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators J hj).val
  rw [(completionGenerators J hj).property] at H
  have test (Y) (hY : _root_.IsDerivedComplete J Y) :
      Function.Bijective (fun g : L.obj T ⟶ Y => L.map f ≫ g) := by
    apply (Function.Bijective.of_comp_iff' (H.2 M Y hY) _).mp
    have eq : (fun g : L.obj T ⟶ Y => η.app M ≫ L.map f ≫ g) = fun g => f ≫ η.app T ≫ g :=
      funext fun g => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun g : L.obj T ⟶ Y => η.app M ≫ L.map f ≫ g)
    rw [eq]
    exact (h Y hY).comp (H.2 T Y hY)
  obtain ⟨g, hg⟩ := (test _ (H.1 M)).surjective (𝟙 _)
  refine ⟨g, hg, (test _ (H.1 T)).injective ?_⟩
  change L.map f ≫ g ≫ L.map f = L.map f ≫ 𝟙 _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map f) hg).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

end

open scoped nonZeroDivisors in
/-- Paper: Lemma II.3.7.1.1, Equation (II.3.7.1.5), p. 201. Derived p-completion makes the canonical
map from the diagonal Adams envelope to its factorial completion invertible. -/
theorem p_factorial (p : Nat.Primes) (a : ℕ) :
    IsIso (completeMap p (coeff a) (X.factorialSystem N a).of) := by
  let F := X.factorialSystem N a
  let := (coeff a).toAlgebra
  let := (F.of.comp (coeff a)).toAlgebra
  let f : E a →ₐ[A] F.limit := { F.of with commutes' := fun _ => rfl }
  obtain ⟨hF, hred⟩ := chart_factorial_mod_prime N X p a
  have : Module.Flat A (E a) := chart_flat N X a
  have hd : (p.val : A) ∈ N.denoms := prime_mem_denoms N p
  have hp : IsSMulRegular (E a) (p.val : E a) := by
    have h := (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat (S := E a)
    simpa only [map_natCast] using h
  obtain ⟨hk, hq⟩ := completion_divisible (coeff a) F p hp.isLeftRegular hF hred
  apply invert_of_complete_precomp
  intro Y hY
  exact precomp_single_of_ker_coker f.toLinearMap hk hq Y (hY _ (Ideal.mem_span_singleton_self _))

/-- Paper: Lemma II.3.7.1.1, p. 201. Substitution along a chart morphism induces
a map on envelopes preserving every diagonal level. The square of canonical
maps commutes before, and hence also after, applying derived p-completion. -/
theorem p_factorial_naturality {R' : Type u} [CommRing R'] [Algebra A₀ R']
    (Y : Chart G R') (ρ : R →ₐ[A₀] R') (hρ : ∀ v ∈ X.generators, ρ v ∈ Y.generators)
    (a b : ℕ) (θ : Fin (a+1) →o Fin (b+1)) :
    let P' := MvPolynomial (Fin (b+1) × Y.generators) A
    let E' := N.envelope (Y.toric b) (RingHom.ker (Y.augmentation b))
    let sub : P a →ₐ[A] P' := MvPolynomial.rename fun i =>
      (θ i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)
    let F := X.factorialSystem N a
    let F' := Y.factorialSystem N b
    ∃! f : E a →+* E', f.comp (algebraMap (P a) (E a)) =
        (algebraMap P' E').comp sub.toRingHom ∧
      ∃ h : ∀ n, F.level n ≤ (F'.level n).comap f,
        (F.map F' f id monotone_id h).comp F.of = F'.of.comp f := by
  intro P' E' sub F F'
  let c' := (algebraMap P' E').comp (algebraMap A P')
  dsimp only [P'] at sub
  have haug : (Y.augmentation b).comp sub.toRingHom = ρ.toRingHom.comp (X.augmentation a) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [sub, Chart.augmentation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, AlgHom.commutes]
    · intro i
      simp only [sub, Chart.augmentation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
  have hK : K a ≤ (RingHom.ker (Y.augmentation b)).comap sub.toRingHom := by
    rw [RingHom.comap_ker, haug]
    exact fun x hx => RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])
  obtain ⟨f, hf⟩ := envelopeMap_of_substitution N sub hK
    (fun p => rename_adams _ (X.toric a) (Y.toric b) p (X.adams a _ p.property.ne_zero)
      (Y.adams b _ p.property.ne_zero))
  have hc (g : E a →+* E') (hg : g.comp (algebraMap (P a) (E a)) =
      (algebraMap P' E').comp sub.toRingHom) : g.comp (coeff a) = c' := by
    rw [← RingHom.comp_assoc, hg, RingHom.comp_assoc]
    exact congrArg (algebraMap P' E').comp sub.comp_algebraMap
  have level (n : ℕ) : F.level n ≤ (F'.level n).comap f := by
    change X.finiteIdeal N a n n ≤ (Y.finiteIdeal N b n n).comap f
    rw [← Ideal.map_le_iff_le_comap, Chart.finiteIdeal, Chart.finiteIdeal,
      Ideal.map_sup, Ideal.map_mul, Ideal.map_map, Ideal.map_map, hc f hf]
    apply sup_le_sup le_rfl (mul_le_mul' le_rfl ?_)
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    let τ := (X.jet_existsUnique N a n).exists.choose
    let υ := (Y.jet_existsUnique N b n).exists.choose
    let q := Ideal.quotientMapₐ _ (sub.restrictScalars ℤ)
      ((Ideal.pow_right_mono hK (n+1)).trans (Ideal.le_comap_pow _ _))
    let t := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
    have hpoly : (t.toRingHom.comp τ).comp (algebraMap (P a) (E a)) =
        (υ.comp f).comp (algebraMap (P a) (E a)) := by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, hf, ← RingHom.comp_assoc sub.toRingHom (algebraMap P' E') υ,
        (Y.jet_existsUnique N b n).exists.choose_spec, (X.jet_existsUnique N a n).exists.choose_spec]
      exact RingHom.ext fun x => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Algebra.TensorProduct.includeRight_apply, t, Algebra.TensorProduct.map_tmul, q,
          AlgHom.id_apply]
        rfl
    have he : υ.comp f = t.toRingHom.comp τ := by
      apply chart_jet_ext N X a n hpoly.symm
      rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro x hx
      have hxK : G.I.map (algebraMap A (P a)) ≤ K a := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro y hy
        simp only [Ideal.mem_comap, RingHom.mem_ker, Chart.augmentation, MvPolynomial.algebraMap_eq,
          MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
      have hm : algebraMap A (P a) x ∈ (G.I.map (algebraMap A (P a))) ^ (n+1) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hx
      have hz : Ideal.Quotient.mk ((K a) ^ (n+1)) (algebraMap A (P a) x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono hxK _ hm)
      have hτ := RingHom.congr_fun (X.jet_existsUnique N a n).exists.choose_spec (algebraMap A (P a) x)
      change t (τ (algebraMap (P a) (E a) (algebraMap A (P a) x))) = 0
      rw [show τ (algebraMap (P a) (E a) (algebraMap A (P a) x)) =
          Algebra.TensorProduct.includeRight.toRingHom (Ideal.Quotient.mk _ (algebraMap A (P a) x)) from hτ,
        hz, map_zero, map_zero]
    change RingHom.ker τ ≤ RingHom.ker (υ.comp f)
    rw [he]
    exact fun x hx => RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])
  refine ⟨f, ⟨hf, level, RingHom.ext (F.map_of F' f id monotone_id level)⟩, ?_⟩
  rintro g ⟨hg, _⟩
  let := c'.toAlgebra
  have : Module.Flat A E' := chart_flat N Y b
  have : IsAdicComplete (G.I.map c') E' := chart_envelope_complete N Y b
  apply chart_envelope_ext N X a c' (hc f hf) (hg.trans hf.symm)
  intro d hd
  exact (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat

variable (p : Nat.Primes)
local notation "Bₚ" => B(p)
local notation "Jₚ" => J(p)
local notation "Cₚ" => C(p)
local notation "Yₚ" => adamsPullback G R p
local notation "extJ" S => Ideal.map (algebraMap Bₚ S) Jₚ

section

open scoped Pointwise

private theorem adicComplete_of_bounded_power_torsion {T : Type*} [CommRing T]
    (t : T) (h : TauCeti.IsDerivedComplete (Ideal.span {t}) T)
    (hb : ∃ c : ℕ, ∀ x : T, (∃ n : ℕ, t ^ n * x = 0) → t ^ c * x = 0) :
    IsAdicComplete (Ideal.span {t}) T := by
  let I := Ideal.span {t}
  let infinitePart : Ideal T := ⨅ n : ℕ, I ^ n
  obtain ⟨c, hc⟩ := hb
  -- Choose divisions by t inside t^c T. There they are unique by bounded torsion.
  have hdiv : infinitePart ≤ t • infinitePart := by
    intro x hx
    have hrepr (n : ℕ) : ∃ y ∈ I ^ n, t * y = x := by
      have hn := ((Submodule.mem_iInf _).mp hx) (n + 1)
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn
      obtain ⟨z, hz⟩ := hn
      refine ⟨t ^ n * z, Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _), ?_⟩
      rw [← mul_assoc, ← pow_succ', ← hz]
    obtain ⟨y, hyc, hy⟩ := hrepr c
    apply (Submodule.mem_smul_pointwise_iff_exists x t infinitePart).mpr
    refine ⟨y, (Submodule.mem_iInf _).mpr fun n => ?_, ?_⟩
    · obtain ⟨z, hzmax, hz⟩ := hrepr (max n c)
      have hzc := Ideal.pow_le_pow_right (I := I) (le_max_right n c) hzmax
      have hd := sub_mem hyc hzc
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
      obtain ⟨w, hw⟩ := hd
      have hw₀ : t ^ (c + 1) * w = 0 := by
        rw [pow_succ', mul_assoc, ← hw, mul_sub, hy, hz, sub_self]
      have he : y = z := sub_eq_zero.mp (hw.trans (hc w ⟨c + 1, hw₀⟩))
      exact he.symm ▸ Ideal.pow_le_pow_right (I := I) (le_max_left n c) hzmax
    · exact hy
  have hbot := h.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self t) hdiv
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton t)).mpr ⟨h, ⟨fun x hx => ?_⟩⟩
  have hxK : x ∈ infinitePart := (Submodule.mem_iInf _).mpr fun n => by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n
  exact (Submodule.eq_bot_iff infinitePart).mp hbot x hxK

private theorem bounded_prism_quotient_complete {T : Type*} [CommRing T]
    (p : Nat.Primes) [DeltaRing p.val T] (Q : Prism p.val T) (hq : Q.IsBounded)
    {d : T} (hd : Q.ideal = Ideal.span {d}) :
    IsAdicComplete (Ideal.span {(p.val : T ⧸ Q.ideal)}) (T ⧸ Q.ideal) := by
  have hT : TauCeti.IsDerivedComplete (Ideal.span {(p.val : T)}) T :=
    Q.isDerivedComplete.of_le le_sup_left
  have hD : TauCeti.IsDerivedComplete (Ideal.span {(p.val : T)}) (T ⧸ Q.ideal) := by
    let l := LinearMap.toSpanSingleton T T d
    have hl : LinearMap.range l = Q.ideal := (LinearMap.range_toSpanSingleton _).trans hd.symm
    rw [← hl]
    exact hT.quotient_range hT l
  apply adicComplete_of_bounded_power_torsion _ ?_ (Q.isBounded_iff.mp hq)
  apply TauCeti.isDerivedComplete_span_singleton_iff.mpr
  have h := TauCeti.isDerivedComplete_span_singleton_iff.mp hD
  convert h using 1
  ext x n
  simp only [TauCeti.telescope_apply, Algebra.smul_def, map_natCast]

end

section

variable (G R) in
private theorem adamsPullback_lift {T : Type u} [CommRing T] (p : Nat.Primes)
    (c : C(p) →+* T) (r : R →+* T)
    (hr : r.comp (algebraMap A₀ R) = c.comp (completedResidue G p))
    (hT : IsAdicComplete (Ideal.span {(p.val : T)}) T) :
    ∃! μ : adamsPullback G R p →+* T,
      (∀ x : C(p), μ (algebraMap C(p) (adamsPullback G R p) x) = c x) ∧
      ∀ x : R, μ (pullbackCoordinate G R p x) = r x := by
  let _ : Algebra A₀ C(p) := (completedResidue G p).toAlgebra
  let _ : Algebra C(p) T := c.toAlgebra
  let _ : Algebra A₀ T := (c.comp (completedResidue G p)).toAlgebra
  let _ : IsScalarTower A₀ C(p) T := IsScalarTower.of_algebraMap_eq' rfl
  let L := C(p) ⊗[A₀] R
  let I : Ideal L := Ideal.span {(p.val : L)}
  let J : Ideal T := Ideal.span {(p.val : T)}
  let _ : IsAdicComplete J T := hT
  let rA : R →ₐ[A₀] T := { r with commutes' := RingHom.congr_fun hr }
  let q : L →ₐ[C(p)] T := AlgHom.liftEquiv A₀ C(p) R T rA
  have hq : I.map q.toRingHom ≤ J := by
    simp only [I, J, Ideal.map_span, Set.image_singleton, map_natCast, le_rfl]
  obtain ⟨μ, hμ⟩ := AdicCompletion.exists_algHom_of_isAdicComplete I J q hq
  let ι := algebraMap L (AdicCompletion I L)
  have hqr (x : R) : q (Algebra.TensorProduct.includeRight x) = r x := by
    exact ((AlgHom.liftEquiv_tmul rA 1 x).trans (one_smul _ _))
  refine ⟨μ.toRingHom, ⟨μ.commutes, fun x => (hμ _).trans (hqr x)⟩, fun g hg => ?_⟩
  have hgc (x : C(p)) : (g.comp ι) (algebraMap C(p) L x) = c x :=
    (congrArg g (IsScalarTower.algebraMap_apply C(p) L (AdicCompletion I L) x).symm).trans (hg.1 x)
  let gA : L →ₐ[C(p)] T := { g.comp ι with commutes' := hgc }
  have hga : gA = q := by
    apply (AlgHom.liftEquiv A₀ C(p) R T).symm.injective
    rw [Equiv.symm_apply_apply]
    apply AlgHom.ext
    exact hg.2
  have hcomp : g.comp ι = q.toRingHom := congrArg AlgHom.toRingHom hga
  let gC : AdicCompletion I L →ₐ[C(p)] T := { g with commutes' := hg.1 }
  apply congrArg AlgHom.toRingHom (AdicCompletion.algHom_ext_of_isHausdorff I
    (Submodule.fg_span_singleton (p.val : L)) J gC μ
    (fun x => (RingHom.congr_fun hcomp x).trans (hμ x).symm) ?_)
  intro x hx
  exact (RingHom.congr_fun hcomp x).symm ▸ hq (Ideal.mem_map_of_mem _ hx)

end

section

private theorem completedBase_hom_ext {T : Type*} [CommRing T]
    {J : Ideal T} [IsHausdorff J T] (p : Nat.Primes)
    {b₁ b₂ : B(p) →+* T} {f : A →+* T}
    (hf : (baseIdeal p).map f ≤ J)
    (h₁ : b₁.comp (algebraMap A B(p)) = f) (h₂ : b₂.comp (algebraMap A B(p)) = f) :
    b₁ = b₂ := by
  let H := (baseIdeal p)
  let e : B(p) ≃ₐ[A] AdicCompletion H A := completedBaseEquiv G p
  let alg := algebraMap A (AdicCompletion H A)
  have hfg : H.FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
  have hcoe (b : B(p) →+* T) (hb : b.comp (algebraMap A B(p)) = f) :
      (b.comp e.symm.toRingHom).comp alg = f :=
    RingHom.ext fun x => (congrArg b (e.symm.commutes x)).trans (RingHom.congr_fun hb x)
  let _ := f.toAlgebra
  let lift (b : B(p) →+* T) (hb : b.comp (algebraMap A B(p)) = f) :
      AdicCompletion H A →ₐ[A] T :=
    { b.comp e.symm.toRingHom with commutes' := RingHom.congr_fun (hcoe b hb) }
  have he := AdicCompletion.algHom_ext_of_isHausdorff H hfg J (lift b₁ h₁) (lift b₂ h₂)
    (RingHom.congr_fun ((hcoe b₁ h₁).trans (hcoe b₂ h₂).symm))
    (fun x hx => (RingHom.congr_fun (hcoe b₁ h₁) x).symm ▸ hf (Ideal.mem_map_of_mem f hx))
  apply RingHom.ext
  intro x
  have hx := AlgHom.congr_fun he (e x)
  exact (congrArg b₁ (e.symm_apply_apply x).symm).trans
    (hx.trans (congrArg b₂ (e.symm_apply_apply x)))

end

section Presentation

variable {P₁ : Type u} [CommRing P₁] [Algebra A P₁] {L : LambdaAlgebra G P₁}
variable [Algebra A R]

section

private theorem presentation_residue_lift (U : AdamsPresentation L R)
    (hε : ∀ x : A, U.ε (algebraMap A P₁ x) = algebraMap A₀ R (Ideal.Quotient.mk G.I x))
    {D : Type u} [CommRing D] (fP : P₁ →+* D) (b : Bₚ →+* D)
    (hb : b.comp (algebraMap A Bₚ) = fP.comp (algebraMap A P₁)) :
    let J' := Ideal.map b Jₚ
    U.K.map (L.special.adamsRingHom p.property.ne_zero) ≤ J'.comap fP →
    IsAdicComplete (Ideal.span {(p.val : D ⧸ J')}) (D ⧸ J') →
    ∃! μ : Yₚ →+* D ⧸ J',
      (∀ x : Bₚ, μ (algebraMap Cₚ Yₚ (Ideal.Quotient.mk Jₚ x)) =
        Ideal.Quotient.mk J' (b x)) ∧
      ∀ f : P₁, μ (pullbackCoordinate G R p (U.ε f)) =
        Ideal.Quotient.mk J' (fP (L.special.adamsRingHom p.property.ne_zero f)) := by
  intro J' hrel hT
  let π := Ideal.Quotient.mk J'
  let c := Ideal.quotientMap J' b Ideal.le_comap_map
  let ψ := L.special.adamsRingHom p.property.ne_zero
  let F := π.comp (fP.comp ψ)
  have hF (x : P₁) (hx : x ∈ U.K) : F x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hrel (Ideal.mem_map_of_mem ψ hx))
  let r := (Ideal.Quotient.lift U.K F hF).comp
    (U.ε.toRingHom.quotientKerEquivOfSurjective U.onto).symm.toRingHom
  have hrP (x : P₁) : r (U.ε x) = π (fP (ψ x)) :=
    (congrArg (Ideal.Quotient.lift U.K F hF)
      (RingHom.quotientKerEquivOfSurjective_symm_apply U.onto x)).trans
        (Ideal.Quotient.lift_mk _ _ _)
  have hr : r.comp (algebraMap A₀ R) = c.comp (completedResidue G p) := by
    apply RingHom.ext
    intro x
    obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective x
    let Lmap : PreLambdaHom G.lambda L.lambda :=
      { toRingHom := algebraMap A P₁
        map_lambda' := fun n x => (L.map_lambda n x).symm }
    have hψ : ψ (algebraMap A P₁ k) = algebraMap A P₁ (G.phi p k) := by
      simp only [ψ, GlobalPrism.phi, PreLambdaStructure.IsSpecial.coe_adamsRingHom]
      exact (Lmap.map_adams p.val k).symm
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hε, hrP, hψ, completedResidue_mk]
    have hc : c (Ideal.Quotient.mk Jₚ (algebraMap A Bₚ (G.phi p k))) =
        π (b (algebraMap A Bₚ (G.phi p k))) := Ideal.quotientMap_mk
    rw [hc]
    exact congrArg π (RingHom.congr_fun hb _).symm
  obtain ⟨μ, hμ, huniq⟩ := adamsPullback_lift G R p c r hr hT
  refine ⟨μ, ⟨fun x => hμ.1 (Ideal.Quotient.mk Jₚ x), fun x => (hμ.2 _).trans (hrP x)⟩, ?_⟩
  intro μ' hμ'
  apply huniq μ'
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hμ'.1 y
  · intro x
    obtain ⟨y, rfl⟩ := U.onto x
    exact (hμ'.2 y).trans (hrP y).symm

end

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.7), p. 202. For a regular list the composite B → P̂ → D of
AdamsPresentation.primewise_prismaticEnvelope is determined on coefficients.
On this prism there is a unique residue map
from the completed pullback acting on coefficients by the base map and on
a lift f by φₚ(f). The diagonal interface also allows locally regular kernels. -/
theorem presentation_mark (U : AdamsPresentation L R)
    (hε : ∀ x : A, U.ε (algebraMap A P₁ x) = algebraMap A₀ R (Ideal.Quotient.mk G.I x)) :
    let E₁ := N.envelope L U.K
    let H := Ideal.map (algebraMap A P₁) (baseIdeal p)
    let D := AdicCompletion (H.map (algebraMap P₁ E₁)) E₁
    ∃! b : Bₚ →+* D,
      b.comp (algebraMap A Bₚ) =
        (algebraMap E₁ D).comp ((algebraMap P₁ E₁).comp (algebraMap A P₁)) ∧
      let J' := Ideal.map b Jₚ
      ∃! μ : Yₚ →+* D ⧸ J',
        (∀ x : Bₚ, μ (algebraMap Cₚ Yₚ (Ideal.Quotient.mk Jₚ x)) =
          Ideal.Quotient.mk J' (b x)) ∧
        ∀ f : P₁, μ (pullbackCoordinate G R p (U.ε f)) = Ideal.Quotient.mk J'
          (algebraMap E₁ D (algebraMap P₁ E₁ (L.special.adamsRingHom p.property.ne_zero f))) := by
  intro E₁ H D
  let e := completedBaseEquiv G p
  let fP := (algebraMap E₁ D).comp (algebraMap P₁ E₁)
  let fA := fP.comp (algebraMap A P₁)
  obtain ⟨δP, δD, a, i, _, ha, hi, _, _, Q, hQ, hQd, hmarked, _⟩ :=
    AdamsPresentation.primewise_prismaticEnvelope.{u, u, u, u} N U p
  let b := (i.comp a).comp e.toRingHom
  have hb : b.comp (algebraMap A Bₚ) = fA := by
    apply RingHom.ext
    intro x
    calc
      _ = i (a (algebraMap A _ x)) := congrArg (i.comp a) (e.commutes x)
      _ = i ((algebraMap P₁ _) (algebraMap A P₁ x)) :=
        congrArg i (RingHom.congr_fun ha x)
      _ = _ := RingHom.congr_fun hi (algebraMap A P₁ x)
  let _ : DeltaRing p.val D := δD
  let J' := Ideal.map b Jₚ
  have hQJ : Q.ideal = J' := by
    have he : i (a (algebraMap A _ (N.d p))) = b (algebraMap A Bₚ (N.d p)) :=
      (congrArg (i.comp a) (e.commutes (N.d p))).symm
    simp only [J', hQd, he, ← N.generates p, Ideal.map_span, Set.image_singleton]
  have hT : IsAdicComplete (Ideal.span {(p.val : D ⧸ J')}) (D ⧸ J') :=
    hQJ ▸ bounded_prism_quotient_complete p Q hQ hQd
  refine ⟨b, ⟨hb, ?_⟩, fun g hg => ?_⟩
  · apply presentation_residue_lift p U hε fP b hb ?_ hT
    intro x hx
    have hm := hmarked (Ideal.mem_map_of_mem i (Ideal.mem_map_of_mem _
      (Ideal.mem_sup_right hx)))
    have hpoly : i (algebraMap P₁ _ x) = fP x := RingHom.congr_fun hi x
    rw [hQJ, hpoly] at hm
    exact hm
  · have hfgH : H.FG := Ideal.FG.map
      ((Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg) (algebraMap A P₁)
    have hfg : (H.map (algebraMap P₁ E₁)).FG := hfgH.map _
    have hI : (H.map (algebraMap P₁ E₁)).map (algebraMap E₁ D) = (baseIdeal p).map fA := by
      simp only [H, Ideal.map_map, fA, fP, RingHom.comp_assoc]
    have : IsAdicComplete ((baseIdeal p).map fA) D :=
      hI ▸ (IsAdicComplete.map_algebraMap_iff _ D).mpr (AdicCompletion.isAdicComplete hfg)
    exact completedBase_hom_ext p le_rfl hg.1 hb

end Presentation

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.7), p. 202. An affine object of the relative
prismatic site has a bounded prism over B and a C-linear residue point of
the completed Adams pullback. The base p-derivation is the one from §II.3.6.2. -/
structure Marking (S : CommAlgCat.{u} Bₚ) where
  delta : DeltaRing p.val S
  prism : @Prism p.val _ S _ delta
  bounded : prism.IsBounded
  ideal_eq : prism.ideal = extJ S
  base_delta (b : Bₚ) : delta.delta (algebraMap Bₚ S b) =
    algebraMap Bₚ S ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
  mark : Yₚ →+* S ⧸ extJ S
  over (b : Bₚ) : mark (algebraMap Cₚ Yₚ (Ideal.Quotient.mk Jₚ b)) =
    Ideal.Quotient.mk _ (algebraMap Bₚ S b)

/-- Paper: Theorem II.3.7.1.2, p. 202. Ring arrows in the relative prismatic
site preserve δ and the specified residue point. The latter equality is
tested on representatives in the source quotient. -/
@[expose] def Marking.Preserves {S T : CommAlgCat.{u} Bₚ}
    (Q : Marking (R := R) N p S) (Q' : Marking (R := R) N p T) (f : S ⟶ T) : Prop :=
  (∀ s : S, f.hom (Q.delta.delta s) = Q'.delta.delta (f.hom s)) ∧
  ∀ (y : Yₚ) (s : S), Q.mark y = Ideal.Quotient.mk _ s →
    Q'.mark y = Ideal.Quotient.mk _ (f.hom s)

/-- Paper: Theorem II.3.7.1.2, p. 202. A cosimplicial diagram of marked bounded
prisms with a lift of each generator at each vertex. All substitutions,
including cofaces and codegeneracies, respect the lifts and the markings. -/
structure MarkedDiagram where
  algebras : CosimplicialObject (CommAlgCat.{u} Bₚ)
  point (a : SimplexCategory) : Marking (R := R) N p (algebras.obj a)
  compatible {a b : SimplexCategory} (θ : a ⟶ b) :
    (point a).Preserves N p (point b) (algebras.map θ)
  lift (a : SimplexCategory) : Fin (a.len+1) × X.generators → algebras.obj a
  residue (a : SimplexCategory) (i : Fin (a.len+1) × X.generators) :
    Ideal.Quotient.mk _ (lift a i) = (point a).mark (pullbackCoordinate G R p i.2.val)
  substitution {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1) × X.generators) :
    (algebras.map θ).hom (lift a i) = lift b (θ.toOrderHom i.1, i.2)

variable {N X p}

/-- Paper: Theorem II.3.7.1.2, pp. 202–203. The prismatic Čech–Alexander resolution
of the smooth affine is characterized in degree a by the universal marked
prism with a+1 systems of lifts of the polynomial coordinates. -/
@[expose] def MarkedDiagram.IsCechAlexander (D : MarkedDiagram N X p) : Prop :=
  ∀ (a : SimplexCategory) (T : CommAlgCat.{u} Bₚ) (Q : Marking (R := R) N p T)
    (t : Fin (a.len+1) × X.generators → T),
    (∀ i, Ideal.Quotient.mk _ (t i) = Q.mark (pullbackCoordinate G R p i.2.val)) →
    ∃! f : D.algebras.obj a ⟶ T,
      (D.point a).Preserves N p Q f ∧ ∀ i, f.hom (D.lift a i) = t i

local notation "HE" => fun a : ℕ => Ideal.map (algebraMap (P a) (E a))
  (Ideal.map (algebraMap A (P a)) (baseIdeal p))
local notation "Ep" => fun a : ℕ => AdicCompletion (HE a) (E a)

variable (N X p) in
/-- Paper: Theorem II.3.7.1.2, p. 202. At every diagonal chart the ordinary
(p,I)-adic ring models the derived p-completion of E, with its unit.
This includes the locally regular case in the first paragraph of the proof. -/
theorem Chart.primewise_completion (a : ℕ) :
    letI := (coeff a).toAlgebra
    letI := ((algebraMap (E a) (Ep a)).comp (coeff a)).toAlgebra
    let f : E a →ₐ[A] Ep a := { algebraMap (E a) (Ep a) with commutes' := fun _ => rfl }
    let single := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let M := single.obj (ModuleCat.of A (E a))
    let JpA := Ideal.span {(p.val : A)}
    ∃ e : (completionFunctor JpA (Submodule.fg_span_singleton _)).obj M ≅
        single.obj (ModuleCat.of A (Ep a)),
      (completionUnit JpA _).app M ≫ e.hom = single.map (ModuleCat.ofHom f.toLinearMap) := by
  dsimp only
  let := (coeff a).toAlgebra
  have : Module.Flat A (E a) := chart_flat N X a
  exact flat_prime_completion (B := E a) N p (chart_envelope_complete N X a) (HE a)
    (Ideal.map_map _ _).symm

/-- Paper: Theorem II.3.7.1.2, p. 202. Identify the target in every degree with
the ordinary model of the completed Adams envelope from Theorem II.3.6.4.1.
The representative formula specifies (II.3.7.1.7) on all functions.
The displayed polynomial maps also specify the cosimplicial substitutions. -/
@[expose] def MarkedDiagram.IsAdamsDiagonal (D : MarkedDiagram N X p) : Prop :=
  ∃ e : ∀ a : SimplexCategory, Ep a.len ≃+* D.algebras.obj a,
    let poly := fun a : SimplexCategory => (e a).toRingHom.comp
      ((algebraMap (E a.len) (Ep a.len)).comp (algebraMap (P a.len) (E a.len)))
    (∀ (a : SimplexCategory) (x : A), poly a (algebraMap A (P a.len) x) =
      algebraMap Bₚ (D.algebras.obj a) (algebraMap A Bₚ x)) ∧
    (∀ (a : SimplexCategory) (f : P a.len),
      (D.point a).delta.delta (poly a f) = poly a (canonicalDelta (X.toric a.len).lambda p f)) ∧
    (∀ (a : SimplexCategory) (f : P a.len),
      (D.point a).mark (pullbackCoordinate G R p (X.augmentation a.len f)) =
        Ideal.Quotient.mk _ (poly a ((X.toric a.len).special.adamsRingHom p.property.ne_zero f))) ∧
    (∀ (a : SimplexCategory) (i : Fin (a.len+1) × X.generators),
      D.lift a i = poly a ((MvPolynomial.X i) ^ p.val)) ∧
    ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1) × X.generators),
      (D.algebras.map θ).hom (poly a (MvPolynomial.X i)) =
        poly b (MvPolynomial.X (θ.toOrderHom i.1, i.2))

/-- Paper: Theorem II.3.7.1.2, p. 202. The polynomial structure map of the
completed Adams diagonal sends each unraised coordinate to its image in Bᵃ. -/
@[expose] def MarkedDiagram.polynomialMap (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) : P a.len →+* D.algebras.obj a :=
  (hD.choose a).toRingHom.comp
    ((algebraMap (E a.len) (Ep a.len)).comp (algebraMap (P a.len) (E a.len)))

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.8), p. 202. Evaluation is a map of cosimplicial
B-algebras over the marked site which takes each freely lifted coordinate
to the designated lift in the target. -/
@[expose] def IsEvaluation {F D : MarkedDiagram N X p} (α : F.algebras ⟶ D.algebras) : Prop :=
  ∀ a : SimplexCategory, (F.point a).Preserves N p (D.point a) (α.app a) ∧
    ∀ i, (α.app a).hom (F.lift a i) = D.lift a i

section

private theorem preserves_comp {S T U : CommAlgCat.{u} Bₚ}
    {Q : Marking (R := R) N p S} {Q' : Marking (R := R) N p T}
    {Q'' : Marking (R := R) N p U} {f : S ⟶ T} {g : T ⟶ U}
    (hf : Q.Preserves N p Q' f) (hg : Q'.Preserves N p Q'' g) :
    Q.Preserves N p Q'' (f ≫ g) := by
  refine ⟨fun s => ?_, fun y s hs => hg.2 y (f.hom s) (hf.2 y s hs)⟩
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, hf.1, hg.1]

end

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.8), p. 202. The evaluation map is the unique
multiplicative map induced by the chosen lifts on all marked prisms. -/
theorem evaluation_existsUnique (F D : MarkedDiagram N X p) (hF : F.IsCechAlexander) :
    ∃! α : F.algebras ⟶ D.algebras, IsEvaluation (F := F) (D := D) α := by
  let h (a : SimplexCategory) := hF a (D.algebras.obj a) (D.point a) (D.lift a) (D.residue a)
  let f (a : SimplexCategory) := (h a).exists.choose
  have hf (a : SimplexCategory) : (F.point a).Preserves N p (D.point a) (f a) ∧
      ∀ i, (f a).hom (F.lift a i) = D.lift a i := (h a).exists.choose_spec
  let α : F.algebras ⟶ D.algebras :=
    { app := f
      naturality := by
        intro a b θ
        let shift (i : Fin (a.len + 1) × X.generators) := (θ.toOrderHom i.1, i.2)
        let t := D.lift b ∘ shift
        have ht (i) : Ideal.Quotient.mk _ (t i) =
            (D.point b).mark (pullbackCoordinate G R p i.2.val) := D.residue b (shift i)
        apply (hF a (D.algebras.obj b) (D.point b) t ht).unique
        · refine ⟨preserves_comp (F.compatible θ) (hf b).1, fun i => ?_⟩
          rw [CommAlgCat.hom_comp, AlgHom.comp_apply, F.substitution]
          exact (hf b).2 (shift i)
        · refine ⟨preserves_comp (hf a).1 (D.compatible θ), fun i => ?_⟩
          rw [CommAlgCat.hom_comp, AlgHom.comp_apply, (hf a).2, D.substitution]
          rfl }
  refine ⟨α, hf, fun β hβ => ?_⟩
  apply NatTrans.ext
  funext a
  exact (h a).unique (hβ a) (hf a)

section Crystalline

open Crystalline
local notation "IB" => Ideal.map (algebraMap A Bₚ) G.I
local notation "Sₚ" => Bₚ ⧸ IB
local notation "pIdeal" T => Ideal.span {((p : ℕ) : T)}
local notation "Rk" => R ⧸ pIdeal R

section

variable (G) in
private theorem completedBase_lift_residue {T : Type*} [CommRing T]
    (p : Nat.Primes) (f : A →+* T) (hf : (baseIdeal p) ≤ RingHom.ker f) :
    ∃! b : B(p) →+* T, b.comp (algebraMap A B(p)) = f := by
  let H : Ideal A := Ideal.span {(p.val : A)} ⊔ G.I
  let e : B(p) ≃ₐ[A] AdicCompletion H A := completedBaseEquiv G p
  let q := Ideal.Quotient.lift H f (fun _ hx => hf hx)
  let l := q.comp (AdicCompletion.evalOneₐ H).toRingHom
  let b := l.comp e.toRingHom
  have hl : l.comp (algebraMap A (AdicCompletion H A)) = f := by
    apply RingHom.ext
    intro x
    exact (congrArg q (RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk H) x)).trans
      (Ideal.Quotient.lift_mk _ _ _)
  have hb : b.comp (algebraMap A B(p)) = f := by
    apply RingHom.ext
    intro x
    exact (congrArg l (e.commutes x)).trans (RingHom.congr_fun hl x)
  have hmap : H.map f ≤ (⊥ : Ideal T) := Ideal.map_le_iff_le_comap.mpr hf
  exact ⟨b, hb, fun _ hb' => completedBase_hom_ext p hmap hb' hb⟩

end

/-- Paper: Theorem II.3.7.1.2, p. 203. Reduction C → A₀/p after σₚ gives the absolute
Frobenius on the residue fibre. Its values on coefficients characterize the reduction. -/
theorem crystalline_residue (N : Normalization G) (p : Nat.Primes) :
    ∃! red : C(p) →+* A₀ ⧸ Ideal.span {(p.val : A₀)},
      (∀ a : A, red (Ideal.Quotient.mk J(p) (algebraMap A B(p) a)) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk G.I a)) ∧
      ∀ x : A₀, red (completedResidue G p x) = (Ideal.Quotient.mk _ x) ^ p.val := by
  let kp := Ideal.span {(p.val : A₀)}
  let f := (Ideal.Quotient.mk kp).comp (Ideal.Quotient.mk G.I)
  have hp : f (p.val : A) = 0 := by
    have hmem : (p.val : A₀) ∈ kp := Ideal.mem_span_singleton_self _
    exact (congrArg (Ideal.Quotient.mk kp) (map_natCast (Ideal.Quotient.mk G.I) p.val)).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hH : (baseIdeal p) ≤ RingHom.ker f := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hp)) ?_
    intro x hx
    exact RingHom.mem_ker.mpr (by
      simp only [f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  obtain ⟨b, hb, hu⟩ := completedBase_lift_residue G p f hH
  have hJ : J(p) ≤ RingHom.ker b := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hb, ← N.generates p,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp only [f, RingHom.comp_apply, N.residue p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let red := Ideal.Quotient.lift J(p) b (fun _ hx => hJ hx)
  have hr (x : A) : red (Ideal.Quotient.mk J(p) (algebraMap A B(p) x)) = f x :=
    (Ideal.Quotient.lift_mk _ _ _).trans (RingHom.congr_fun hb x)
  refine ⟨red, ⟨hr, ?_⟩, fun g hg => ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hphi : G.phi p a = G.lambda.adams p.val a :=
      congrFun (G.special.coe_adamsRingHom p.property.ne_zero) a
    rw [completedResidue_mk, hr, hphi, adams_eq_pow_add_delta G.lambda G.special p,
      map_add, map_pow, map_mul, hp, zero_mul, add_zero]
    rfl
  · have hgb : g.comp (Ideal.Quotient.mk J(p)) = b :=
      hu _ (RingHom.ext hg.1)
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (RingHom.congr_fun hgb y).trans (Ideal.Quotient.lift_mk _ _ _).symm

variable (G R p) in
/-- Paper: Theorem II.3.7.1.2, p. 203. The crystalline base S = B/IB has its
canonical divided powers on pS and its ordinary coefficient map to R/pR. -/
structure CrystallineFibre where
  powers : DividedPowers (pIdeal Sₚ)
  canonical (n : ℕ) (s : Sₚ) :
    (n.factorial : Sₚ) * powers.dpow n (p.val * s) = (p.val * s) ^ n
  residue : Sₚ →+* Rk
  residue_coeff (x : A) : residue (Ideal.Quotient.mk IB (algebraMap A Bₚ x)) =
    Ideal.Quotient.mk _ (algebraMap A₀ R (Ideal.Quotient.mk G.I x))

/-- Paper: Theorem II.3.7.1.2, p. 203. The normalized base supplies the
crystalline coefficient data. The factorial identity determines the powers
since S is integer-torsion-free. -/
theorem crystallineFibre_exists (N : Normalization G) (p : Nat.Primes) :
    Nonempty (CrystallineFibre G R p) := by
  let H : Ideal A := Ideal.span {(p.val : A)} ⊔ G.I
  let jI := G.I.map (algebraMap A B(p))
  let S := B(p) ⧸ jI
  let rP : Ideal R := Ideal.span {(p.val : R)}
  let e := completedBaseEquiv G p
  let _ : IsNoetherianRing A := N.noetherian
  have hfg : H.FG := H.fg_of_isNoetherianRing
  let _ : IsAdicComplete (H.map (algebraMap A (AdicCompletion H A))) (AdicCompletion H A) :=
    (IsAdicComplete.map_algebraMap_iff H (AdicCompletion H A)).mpr
      (AdicCompletion.isAdicComplete hfg)
  let q := (AdicCompletion.evalOneₐ H).toRingHom
  have : IsLocalHom q := by
    rw [RingHom.isLocalHom_iff_ker_le_jacobson (AdicCompletion.evalOneₐ_surjective H),
      AdicCompletion.ker_evalOneₐ_eq_map H hfg]
    exact IsAdicComplete.le_jacobson _
  have hp : (p.val : A ⧸ H) = 0 := by
    have hmem : (p.val : A) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hcop (m : ℕ) (hm : p.val.Coprime m) : IsUnit (m : S) := by
    have h : IsCoprime (p.val : A ⧸ H) (m : A ⧸ H) := by
      simpa only [map_natCast] using hm.isCoprime.map (Int.castRingHom (A ⧸ H))
    have hu : IsUnit (m : A ⧸ H) := isCoprime_zero_left.mp (hp ▸ h)
    have hu' : IsUnit (m : AdicCompletion H A) :=
      isUnit_of_map_unit q _ (by simpa only [map_natCast] using hu)
    simpa only [map_natCast] using hu'.map ((Ideal.Quotient.mk jI).comp e.symm.toRingHom)
  let powers : DividedPowers (Ideal.span {(p.val : S)}) := DividedPowers.spanNatCast p.val hcop
  let f := (Ideal.Quotient.mk rP).comp ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I))
  have hI : G.I ≤ RingHom.ker f := by
    intro x hx
    exact RingHom.mem_ker.mpr (by
      simp only [f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  have hH : H ≤ RingHom.ker f := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_)) hI
    have hmem : (p.val : R) ∈ rP := Ideal.mem_span_singleton_self _
    exact (congrArg (Ideal.Quotient.mk rP)
      (map_natCast ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I)) p.val)).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  obtain ⟨b, hb, _⟩ := completedBase_lift_residue G p f hH
  have hIB : jI ≤ RingHom.ker b := by
    rwa [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hb]
  let res := Ideal.Quotient.lift jI b (fun _ hx => hIB hx)
  refine ⟨⟨powers, fun n x => powers.factorial_mul_dpow_eq_pow ?_, res, fun x => ?_⟩⟩
  · exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  · exact (Ideal.Quotient.lift_mk _ _ _).trans (RingHom.congr_fun hb x)

variable (W : CrystallineFibre G R p)
local notation:max "Vars" a:arg => Fin (a+1) × X.generators

/-- Paper: Theorem II.3.7.1.2, p. 203. The divided power envelope over (S,pS)
of the equations of R/p extended along a renaming of the polynomial
variables. The identity gives the toric presentation. Inclusion at index
zero gives the free δ-presentation, whose other variables are δ-iterates.
In both cases we take p-adic completion after adjoining the divided powers. -/
@[expose] def CrystallineFibre.envelope (a : ℕ) {ι : Type u} (v : Vars a → ι) :=
  let base := DividedPowerRing.of Sₚ (pIdeal Sₚ) W.powers
  let aug : MvPolynomial (Vars a) Sₚ →+* Rk :=
    MvPolynomial.eval₂Hom W.residue (fun i => Ideal.Quotient.mk _ i.2.val)
  let H := (RingHom.ker aug).map (MvPolynomial.rename v).toRingHom
  Masullo.ambientEnvelope base (MvPolynomial.C (σ := ι)) H

local notation:max "hat" T:arg => AdicCompletion (pIdeal T) T

section Evaluation

/-- Paper: Theorem II.3.7.1.2, pp. 202–204. A δ-map over B carrying the chosen lifts to
lifts of the prescribed residues respects the entire completed marking. -/
theorem MarkedDiagram.preserves_of_lifts (F : MarkedDiagram N X p) (a : SimplexCategory)
    {T : CommAlgCat.{u} Bₚ} (Q : Marking (R := R) N p T)
    (f : F.algebras.obj a ⟶ T)
    (hd : ∀ z, f.hom ((F.point a).delta.delta z) = Q.delta.delta (f.hom z))
    (hx : ∀ i, Ideal.Quotient.mk _ (f.hom (F.lift a i)) =
      Q.mark (pullbackCoordinate G R p i.2.val)) :
    (F.point a).Preserves N p Q f := by
  let v := fun i : Vars a.len => i.2.val
  let ε := adamsTwistedPresentation G R p v
  have hε := adamsTwistedPresentation_simplicial_surjective G R p X.generators X.generate a.len
  obtain ⟨hb, hv⟩ := adamsTwistedPresentation_completed_formulas G R p v
  have formula {U : CommAlgCat.{u} Bₚ} (L : Marking (R := R) N p U)
      (t : Vars a.len → U)
      (ht : ∀ i, Ideal.Quotient.mk _ (t i) = L.mark (pullbackCoordinate G R p (v i))) :=
    completedMark_formula p.val ε t (extJ U) L.mark
      (fun b => (congrArg L.mark (hb b)).trans (L.over b))
      (fun i => (congrArg L.mark (hv i)).trans (ht i).symm)
  have hj : (extJ (F.algebras.obj a)) ≤ (extJ T).comap f.hom.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, AlgHom.toRingHom_eq_coe, f.hom.comp_algebraMap]
  let := Q.delta
  have hc : IsAdicComplete (pIdeal (T ⧸ extJ T)) (T ⧸ extJ T) := by
    have hJ : Q.prism.ideal = Ideal.span {algebraMap Bₚ T (algebraMap A Bₚ (N.d p))} := by
      rw [Q.ideal_eq, completedCartierIdeal_eq_span N p, Ideal.map_span, Set.image_singleton]
    rw [← Q.ideal_eq]
    exact boundedPrism_residue_complete Q.prism Q.bounded ⟨_, hJ⟩
  exact ⟨hd, completedMark_preserves p.val ε hε
    (formula (F.point a) (F.lift a) (F.residue a))
    (formula Q (fun i => f.hom (F.lift a i)) hx) f.hom hj (fun _ => rfl)⟩

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Test the Čech–Alexander property against
a p-regular complete crystalline algebra. An ordinary map from a marked
diagram supplies its residue point. Only its values modulo p are used.
The resulting δ-map is determined by the coefficients and actual lifts. -/
theorem crystalline_lift_existsUnique (F D : MarkedDiagram N X p)
    (hF : F.IsCechAlexander) (a : SimplexCategory)
    {T : Type u} [CommRing T] [IsAdicComplete (pIdeal T) T]
    (ht : IsLeftRegular (p.val : T)) (δ : DeltaRing p.val T)
    (b : Bₚ →+* T) (hI : IB ≤ RingHom.ker b)
    (hb : ∀ z, δ.delta (b z) = b ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p z))))
    (t : Vars a.len → T) (k : D.algebras.obj a →+* T)
    (hk : ∀ z, k (algebraMap Bₚ _ z) = b z)
    (hx : ∀ i, Ideal.Quotient.mk (pIdeal T) (t i) =
      Ideal.Quotient.mk (pIdeal T) (k (D.lift a i))) :
    ∃! f : F.algebras.obj a →+* T,
      (∀ z, f (algebraMap Bₚ _ z) = b z) ∧
      (∀ z, f ((F.point a).delta.delta z) = δ.delta (f z)) ∧
      ∀ i, f (F.lift a i) = t i := by
  let := b.toAlgebra
  let := δ
  let U := CommAlgCat.of Bₚ T
  have hj : (extJ T) = pIdeal T := crystallineBase_ideal N p b hI
  have hK : (extJ (D.algebras.obj a)) ≤ (extJ T).comap k := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, show k.comp (algebraMap Bₚ _) = b from
      RingHom.ext hk]
    exact le_rfl
  let π := Ideal.quotientMap (extJ T) k hK
  let prismT := Prism.ofIsDistinguished (isLeftRegular_iff_isRegular.mp ht)
    (DeltaRing.isDistinguished_natCast_self
      (IsAdicComplete.le_jacobson (pIdeal T) (Ideal.mem_span_singleton_self _)))
    (by rw [sup_idem]; exact TauCeti.IsDerivedComplete.of_isAdicComplete)
  have hP : prismT.ideal = pIdeal T := Prism.ofIsDistinguished_ideal _ _ _
  let Q : Marking (R := R) N p U :=
    { delta := δ
      prism := prismT
      bounded := prismT.isBounded_of_natCast_mem (hP ▸ Ideal.mem_span_singleton_self (p.val : T))
      ideal_eq := hP.trans hj.symm
      base_delta := hb
      mark := π.comp (D.point a).mark
      over := fun z => (congrArg π ((D.point a).over z)).trans
        (Ideal.quotientMap_mk.trans (congrArg (Ideal.Quotient.mk _) (hk z))) }
  have ht' (i) : Ideal.Quotient.mk (extJ T) (t i) = Q.mark (pullbackCoordinate G R p i.2.val) := by
    refine Eq.trans ?_ (congrArg π (D.residue a i))
    rw [show π _ = _ from Ideal.quotientMap_mk, hj]
    exact hx i
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := hF a U Q t ht'
  refine ⟨f.hom.toRingHom, ⟨f.hom.commutes, hf.1, hf'⟩, ?_⟩
  rintro g ⟨gb, gd, gt⟩
  let g' : F.algebras.obj a ⟶ U :=
    CommAlgCat.ofHom (show F.algebras.obj a →ₐ[Bₚ] T from { g with commutes' := gb })
  have hg : (F.point a).Preserves N p Q g' :=
    F.preserves_of_lifts a Q g' gd fun i =>
      (congrArg (Ideal.Quotient.mk _) (gt i)).trans (ht' i)
  exact congrArg (fun m : F.algebras.obj a ⟶ U => m.hom.toRingHom) (hu g' ⟨hg, gt⟩)

end Evaluation

section ToricEvaluation

variable (p) in
private theorem evaluation_complete (T : Type u) [CommRing T] :
    IsAdicComplete (pIdeal (hat T)) (hat T) := by
  have h : IsAdicComplete ((pIdeal T).map (algebraMap T (hat T))) (hat T) :=
    (IsAdicComplete.map_algebraMap_iff (pIdeal T) (hat T)).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

/-- Paper: Theorem II.3.7.1.2, p. 203. The crystalline identification of the
given diagonal is uniquely specified by its coefficients and unraised
variables. Its target is p-regular. -/
theorem crystalline_toric_equiv (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) :
    let V := Vars a.len
    let tor := W.envelope (X := X) a.len (id : V → V)
    let Dt := tor.object.carrier
    let xt := fun i : V => algebraMap Dt (hat Dt) (tor.algebraMap.toRingHom (MvPolynomial.X i))
    let I' := Ideal.map (algebraMap Bₚ (D.algebras.obj a)) IB
    let toricVar := fun i : V => D.polynomialMap hD a (MvPolynomial.X i)
    IsLeftRegular (p.val : hat Dt) ∧
      ∃! e : (D.algebras.obj a ⧸ I') ≃+* hat Dt,
        (∀ b : Bₚ, e (Ideal.Quotient.mk I' (algebraMap Bₚ _ b)) =
          algebraMap Dt (hat Dt) (tor.structureMap (Ideal.Quotient.mk IB b))) ∧
        (∀ i, e (Ideal.Quotient.mk I' (toricVar i)) = xt i) := by
  intro V tor Dt xt I' toricVar
  obtain ⟨hr, e, hb, hx⟩ := toricFibre_diagonal N p X.generators a.len
    (X.toric a.len) X.smooth X.generate (fun l => X.adams a.len l.val l.property.ne_zero)
    W.powers W.residue W.residue_coeff (hD.choose a) (hD.choose_spec.1 a)
  refine ⟨hr, e, ⟨hb, hx⟩, ?_⟩
  rintro g ⟨gb, gx⟩
  have := evaluation_complete p Dt
  have he : g.toRingHom = e.toRingHom := completedPD_equiv_ext (T := hat Dt) tor hr e
    (Ideal.Quotient.mk IB) Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk I').comp (algebraMap Bₚ _)) ((Ideal.Quotient.mk I') ∘ toricVar) hb hx
    (fun z => (gb z).trans (hb z).symm) (fun i => (gx i).trans (hx i).symm)
  exact RingEquiv.ext (RingHom.congr_fun he)

/-- The Adams diagonal has toric Frobenius on the unraised variables. -/
private theorem crystalline_diagonal_frob (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) (i : Vars a.len) :
    letI := (D.point a).delta
    let x := D.polynomialMap hD a (MvPolynomial.X i)
    DeltaRing.frobenius p.val _ x = x ^ p.val := by
  let L := X.toric a.len
  let m := D.polynomialMap hD a
  let := (D.point a).delta
  have h : m (L.lambda.adams p.val (MvPolynomial.X i)) = m (MvPolynomial.X i) ^ p.val :=
    (congrArg m (X.adams a.len p.val p.property.ne_zero i)).trans (map_pow _ _ _)
  rw [adams_eq_pow_add_delta L.lambda L.special p, map_add, map_pow, map_mul, map_natCast] at h
  refine (DeltaRing.frobenius_apply (p := p.val) (m (MvPolynomial.X i))).trans ?_
  exact (congrArg (fun z => m (MvPolynomial.X i) ^ p.val + p.val * z)
    (hD.choose_spec.2.1 a (MvPolynomial.X i))).trans h

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.9), pp. 203–204. The lower arrow of the evaluation square
is a δ-map, and it carries the marked lifts to the p-th powers. -/
theorem crystalline_toric_reduction (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) :
    let V := Vars a.len
    let tor := W.envelope (X := X) a.len (id : V → V)
    let Dt := tor.object.carrier
    let xt := fun i : V => algebraMap Dt (hat Dt) (tor.algebraMap.toRingHom (MvPolynomial.X i))
    let c := ((algebraMap Dt (hat Dt)).comp tor.structureMap.toRingHom).comp (Ideal.Quotient.mk IB)
    let I' := Ideal.map (algebraMap Bₚ (D.algebras.obj a)) IB
    let toricVar := fun i : V => D.polynomialMap hD a (MvPolynomial.X i)
    ∀ (e : (D.algebras.obj a ⧸ I') ≃+* hat Dt) (δt : DeltaRing p.val (hat Dt)),
      let k := e.toRingHom.comp (Ideal.Quotient.mk I')
      (∀ b, k (algebraMap Bₚ _ b) = c b) →
      (∀ i, k (toricVar i) = xt i) →
      (∀ z, δt.delta (c z) = c ((completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p z)))) →
      (∀ i, δt.delta (xt i) = 0) →
      (∀ z, k ((D.point a).delta.delta z) = δt.delta (k z)) ∧
      ∀ i, k (D.lift a i) = xt i ^ p.val := by
  intro V tor Dt xt c I' toricVar e δt k hb hx hc hv
  let := (D.point a).delta
  let := δt
  have := evaluation_complete p Dt
  obtain ⟨δ, hπ, _⟩ := reduced_delta N p (D.point a).base_delta
  let := δ
  have hr := (crystalline_toric_equiv W D hD a).1
  have hd (z) : k ((D.point a).delta.delta (algebraMap Bₚ _ z)) =
      δt.delta (k (algebraMap Bₚ _ z)) := by
    rw [(D.point a).base_delta, hb, hb, hc]
  refine ⟨(toricPD_reduction_delta tor hπ (Ideal.Quotient.mk IB) Ideal.Quotient.mk_surjective
    (algebraMap Bₚ _) toricVar (crystalline_diagonal_frob D hD a) hr hv e hb hx hd).map_delta, ?_⟩
  intro i
  have hl : D.lift a i = toricVar i ^ p.val :=
    (hD.choose_spec.2.2.2.1 a i).trans (map_pow (D.polynomialMap hD a) _ _)
  rw [hl, map_pow, hx]

end ToricEvaluation

section FreeEvaluation

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.9), pp. 203–204. The completed free envelope is p-regular.
For any δ-structure extending the base, there is a unique δ-map over B
sending each lift to xᵢ₀ᵖ + p xᵢ₁. For the shift δ-structure this is the
Bhatt–Scholze evaluation by relative Frobenius. -/
theorem crystalline_free_lift (F D : MarkedDiagram N X p)
    (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    let V := Vars a.len
    let free := W.envelope (X := X) a.len (fun i : V => (i, (0 : ℕ)))
    let Df := free.object.carrier
    let xf := fun (i : V) (j : ℕ) =>
      algebraMap Df (hat Df) (free.algebraMap.toRingHom (MvPolynomial.X (i,j)))
    let b := ((algebraMap Df (hat Df)).comp free.structureMap.toRingHom).comp (Ideal.Quotient.mk IB)
    IsLeftRegular (p.val : hat Df) ∧
      ∀ (δf : DeltaRing p.val (hat Df)),
        (∀ z, δf.delta (b z) = b ((completedBaseEquiv G p).symm
          ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p z)))) →
        ∃! bs : F.algebras.obj a →+* hat Df,
          (∀ z, bs (algebraMap Bₚ _ z) = b z) ∧
          (∀ z, bs ((F.point a).delta.delta z) = δf.delta (bs z)) ∧
          ∀ i, bs (F.lift a i) = (xf i 0) ^ p.val + p.val * xf i 1 := by
  intro V free Df xf b
  let base := DividedPowerRing.of Sₚ (pIdeal Sₚ) W.powers
  let J := RingHom.ker (MvPolynomial.eval₂Hom W.residue
    (fun i : V => Ideal.Quotient.mk (pIdeal R) i.2.val))
  obtain ⟨ht, e, ⟨he, hex⟩, _⟩ := crystalline_toric_equiv W D hD a
  have hr : IsLeftRegular (p.val : hat Df) := freePD_regular p.val base J ht
  refine ⟨hr, ?_⟩
  intro δf hb
  have := evaluation_complete p Df
  -- Transport the toric marking along the ordinary section only modulo p.
  let s := freePDSectionHat p.val base J
  obtain ⟨hs, hsx⟩ := freePDSectionHat_formulas p.val base J
  let k : D.algebras.obj a →+* hat Df := s.comp (e.toRingHom.comp (Ideal.Quotient.mk _))
  have hI : IB ≤ RingHom.ker b := fun z hz => RingHom.mem_ker.mpr (by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero])
  refine crystalline_lift_existsUnique F D hF a hr δf b hI hb _ k
    (fun z => (congrArg s (he z)).trans (hs _)) ?_
  intro i
  have hx : k (D.polynomialMap hD a (MvPolynomial.X i)) = xf i 0 :=
    (congrArg s (hex i)).trans (hsx i)
  have hl : D.lift a i = D.polynomialMap hD a (MvPolynomial.X i) ^ p.val :=
    (hD.choose_spec.2.2.2.1 a i).trans (map_pow (D.polynomialMap hD a) _ _)
  have hk : k (D.lift a i) = xf i 0 ^ p.val :=
    (congrArg k hl).trans ((map_pow k _ _).trans (congrArg (· ^ p.val) hx))
  rw [hk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (p.val : hat Df))), add_zero]

/-- Paper: Theorem II.3.7.1.2, p. 204. In a crystalline test algebra, any
δ-map over B agreeing on the marked lifts with the reduced evaluation
agrees with it everywhere. This tests the specified evaluation α. -/
theorem crystalline_evaluation_eq (F D : MarkedDiagram N X p)
    (hF : F.IsCechAlexander) (α : F.algebras ⟶ D.algebras)
    (hα : IsEvaluation (F := F) (D := D) α) (a : SimplexCategory)
    {T : Type u} [CommRing T] [IsAdicComplete (pIdeal T) T]
    (ht : IsLeftRegular (p.val : T)) (δ : DeltaRing p.val T)
    (c : Sₚ →+* T) (k : D.algebras.obj a →+* T) (g : F.algebras.obj a →+* T)
    (hk : ∀ z, k (algebraMap Bₚ _ z) = c (Ideal.Quotient.mk IB z))
    (hkd : ∀ z, k ((D.point a).delta.delta z) = δ.delta (k z))
    (hg : ∀ z, g (algebraMap Bₚ _ z) = c (Ideal.Quotient.mk IB z))
    (hgd : ∀ z, g ((F.point a).delta.delta z) = δ.delta (g z))
    (hx : ∀ i, g (F.lift a i) = k (D.lift a i)) :
    g = k.comp (α.app a).hom.toRingHom := by
  let b := c.comp (Ideal.Quotient.mk IB)
  have hI : IB ≤ RingHom.ker b := fun z hz => RingHom.mem_ker.mpr (by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero])
  have hb (z) : δ.delta (b z) = b ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p z))) :=
    (congrArg δ.delta (hk z).symm).trans ((hkd _).symm.trans
      ((congrArg k ((D.point a).base_delta z)).trans (hk _)))
  apply (crystalline_lift_existsUnique F D hF a ht δ b hI hb (k ∘ D.lift a) k hk
    (fun _ => rfl)).unique ⟨hg, hgd, hx⟩
  exact ⟨fun z => (congrArg k ((α.app a).hom.commutes z)).trans (hk z),
    fun z => (congrArg k ((hα a).1.1 z)).trans (hkd _),
    fun i => congrArg k ((hα a).2 i)⟩

end FreeEvaluation

private theorem crystalline_evaluation_concrete [δ : DeltaRing p.val Sₚ]
    (hδ : ∀ b : Bₚ, δ.delta (Ideal.Quotient.mk IB b) = Ideal.Quotient.mk IB
      ((completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b))))
    (F D : MarkedDiagram N X p) (hF : F.IsCechAlexander)
    (hD : D.IsAdamsDiagonal) (α : F.algebras ⟶ D.algebras)
    (hα : IsEvaluation (F := F) (D := D) α) (a : SimplexCategory) :
    let V := Vars a.len
    let tor := W.envelope (X := X) a.len (id : V → V)
    let free := W.envelope (X := X) a.len (fun i : V => (i, (0 : ℕ)))
    let Dt := tor.object.carrier
    let Df := free.object.carrier
    let xt := fun i : V => algebraMap Dt (hat Dt) (tor.algebraMap.toRingHom (MvPolynomial.X i))
    let xf := fun (i : V) (j : ℕ) =>
      algebraMap Df (hat Df) (free.algebraMap.toRingHom (MvPolynomial.X (i,j)))
    let base := DividedPowerRing.of Sₚ (pIdeal Sₚ) W.powers
    let J := RingHom.ker (MvPolynomial.eval₂Hom W.residue
      (fun i : V => Ideal.Quotient.mk (pIdeal R) i.2.val))
    let qhat := freePDSpecializationHat p.val base J
    let I' := Ideal.map (algebraMap Bₚ (D.algebras.obj a)) IB
    let toricVar := fun i : V => D.polynomialMap hD a (MvPolynomial.X i)
    ∃ (bs : F.algebras.obj a →+* hat Df) (e : (D.algebras.obj a ⧸ I') ≃+* hat Dt)
      (δf : DeltaRing p.val (hat Df)),
      IsLeftRegular (p.val : hat Df) ∧
      @DeltaRing.IsDeltaMap p.val _ _ _ _ δ δf
        ((algebraMap Df (hat Df)).comp free.structureMap.toRingHom) ∧
      (∀ b : Bₚ, bs (algebraMap Bₚ _ b) =
        algebraMap Df (hat Df) (free.structureMap (Ideal.Quotient.mk IB b))) ∧
      (∀ i j, δf.delta (xf i j) = xf i (j+1)) ∧
      (∀ z, bs ((F.point a).delta.delta z) = δf.delta (bs z)) ∧
      (∀ i, bs (F.lift a i) = (xf i 0) ^ p.val + p.val * xf i 1) ∧
      (∀ b : Bₚ, e (Ideal.Quotient.mk I' (algebraMap Bₚ _ b)) =
        algebraMap Dt (hat Dt) (tor.structureMap (Ideal.Quotient.mk IB b))) ∧
      (∀ i, e (Ideal.Quotient.mk I' (toricVar i)) = xt i) ∧
      qhat.comp bs = (e.toRingHom.comp (Ideal.Quotient.mk I')).comp (α.app a).hom.toRingHom := by
  intro V tor free Dt Df xt xf base J qhat I' toricVar
  let q := freePDSpecialization base J
  have hq := freePDSpecialization_algebraMap base J
  have hhat := freePDSpecializationHat_comp p.val base J
  obtain ⟨ht, e, ⟨he, hex⟩, _⟩ := crystalline_toric_equiv W D hD a
  obtain ⟨hf, lift⟩ := crystalline_free_lift W F D hF hD a
  let : DeltaRing p.val base := δ
  obtain ⟨δf, δt, hbf, hbt, hxf, hxt, hdq, hφ⟩ :=
    toric_specialization_delta p.val base J hf ht q qhat hhat hq
  let cf := (algebraMap Df (hat Df)).comp free.structureMap.toRingHom
  let ct := (algebraMap Dt (hat Dt)).comp tor.structureMap.toRingHom
  have hcf (z : Bₚ) := (hbf.map_delta (Ideal.Quotient.mk IB z)).symm.trans (congrArg cf (hδ z))
  have hct (z : Bₚ) := (hbt.map_delta (Ideal.Quotient.mk IB z)).symm.trans (congrArg ct (hδ z))
  obtain ⟨bs, ⟨hb, hd, hx⟩, _⟩ := lift δf hcf
  refine ⟨bs, e, δf, hf, hbf,
    hb, hxf, hd, hx, he, hex, ?_⟩
  obtain ⟨hed, hel⟩ := crystalline_toric_reduction W D hD a e δt he hex hct hxt
  have := evaluation_complete p Dt
  have hqc := (freePDSpecializationHat_formulas p.val base J).1
  exact crystalline_evaluation_eq F D hF α hα a ht δt ct
    (e.toRingHom.comp (Ideal.Quotient.mk I')) (qhat.comp bs) he hed
    (fun z => (congrArg qhat (hb z)).trans (hqc _))
    (fun z => (congrArg qhat (hd z)).trans (hdq.map_delta _))
    (fun i => (congrArg qhat (hx i)).trans ((hφ i).trans (hel i).symm))


/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.9), pp. 203–204. On the crystalline fibre, Bhatt–Scholze
evaluation into the free-δ divided power envelope followed by toric
specialization agrees with evaluation on the Adams diagonal. The variable
xᵢ and its first δ-iterate occur in φ(xᵢ) = xᵢᵖ + p δxᵢ. Specialization
keeps xᵢ and kills every positive δ-iterate. The lower identification is
on the quotient of the specified diagonal ring by IB. -/
theorem crystalline_evaluation (F D : MarkedDiagram N X p) (hF : F.IsCechAlexander)
    (hD : D.IsAdamsDiagonal) (α : F.algebras ⟶ D.algebras)
    (hα : IsEvaluation (F := F) (D := D) α) (a : SimplexCategory) :
    let V := Vars a.len
    let tor := W.envelope (X := X) a.len (id : V → V)
    let free := W.envelope (X := X) a.len (fun i : V => (i, (0 : ℕ)))
    let Dt := tor.object.carrier
    let Df := free.object.carrier
    let xt := fun i : V => algebraMap Dt (hat Dt) (tor.algebraMap.toRingHom (MvPolynomial.X i))
    let xf := fun (i : V) (j : ℕ) =>
      algebraMap Df (hat Df) (free.algebraMap.toRingHom (MvPolynomial.X (i,j)))
    let σ : MvPolynomial (V × ℕ) Sₚ →ₐ[Sₚ] MvPolynomial V Sₚ :=
      MvPolynomial.aeval fun ij => if ij.2 = 0 then MvPolynomial.X ij.1 else 0
    let I' := Ideal.map (algebraMap Bₚ (D.algebras.obj a)) IB
    let toricVar := fun i : V => D.polynomialMap hD a (MvPolynomial.X i)
    ∃ (q : Df →+* Dt) (qhat : hat Df →+* hat Dt)
      (bs : F.algebras.obj a →+* hat Df) (e : (D.algebras.obj a ⧸ I') ≃+* hat Dt)
      (δf : DeltaRing p.val (hat Df)),
      DividedPowers.IsDPMorphism free.object.dividedPowers tor.object.dividedPowers q ∧
      q.comp free.algebraMap.toRingHom = tor.algebraMap.toRingHom.comp σ.toRingHom ∧
      qhat.comp (algebraMap Df (hat Df)) = (algebraMap Dt (hat Dt)).comp q ∧
      (∀ b : Bₚ, bs (algebraMap Bₚ _ b) =
        algebraMap Df (hat Df) (free.structureMap (Ideal.Quotient.mk IB b))) ∧
      (∀ i j, δf.delta (xf i j) = xf i (j+1)) ∧
      (∀ z, bs ((F.point a).delta.delta z) = δf.delta (bs z)) ∧
      (∀ i, bs (F.lift a i) = (xf i 0) ^ p.val + p.val * xf i 1) ∧
      (∀ b : Bₚ, e (Ideal.Quotient.mk I' (algebraMap Bₚ _ b)) =
        algebraMap Dt (hat Dt) (tor.structureMap (Ideal.Quotient.mk IB b))) ∧
      (∀ i, e (Ideal.Quotient.mk I' (toricVar i)) = xt i) ∧
      qhat.comp bs = (e.toRingHom.comp (Ideal.Quotient.mk I')).comp (α.app a).hom.toRingHom := by
  intro V tor free Dt Df xt xf σ I' toricVar
  let base := DividedPowerRing.of Sₚ (pIdeal Sₚ) W.powers
  let J := RingHom.ker (MvPolynomial.eval₂Hom W.residue
    (fun i : V => Ideal.Quotient.mk (pIdeal R) i.2.val))
  let q := freePDSpecialization base J
  let qhat : hat Df →+* hat Dt := freePDSpecializationHat p.val base J
  obtain ⟨δ, hδ⟩ := crystallineBase_delta N p
  obtain ⟨bs, e, δf, _, _, hb, hxf, hd, hx, he, hex, hcomp⟩ :=
    crystalline_evaluation_concrete W hδ F D hF hD α hα a
  exact ⟨q, qhat, bs, e, δf, freePDSpecialization_isDP base J,
    freePDSpecialization_algebraMap base J, freePDSpecializationHat_comp p.val base J,
    hb, hxf, hd, hx, he, hex, hcomp⟩

section RootComparison

open DeltaRing
local notation:max "extI" T:arg => Ideal.map (algebraMap Bₚ T) IB

private theorem sec5_twisted_coeff (W : CrystallineFibre G R p) [DeltaRing p.val Sₚ]
    {T : Type u} [CommRing T] (hp : (p.val : T) = 0) (c : Sₚ →+* T) (r : Rk →+* T)
    (hr : ∀ x : A,
      r (Ideal.Quotient.mk _ (algebraMap A₀ R (Ideal.Quotient.mk G.I x))) =
        c (Ideal.Quotient.mk IB (algebraMap A Bₚ (G.phi p x)))) :
    r.comp W.residue = c.comp (DeltaRing.frobenius p.val Sₚ) := by
  let γ := Ideal.Quotient.mk IB
  let f := (r.comp W.residue).comp γ
  let g := (c.comp (DeltaRing.frobenius p.val Sₚ)).comp γ
  let a := f.comp (algebraMap A Bₚ)
  have ha : (baseIdeal p) ≤ RingHom.ker a := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr ((map_natCast a p.val).trans hp))) ?_
    intro x hx
    have hx' : γ (algebraMap A Bₚ x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    exact RingHom.mem_ker.mpr ((congrArg (r.comp W.residue) hx').trans (map_zero _))
  have hg : g.comp (algebraMap A Bₚ) = a := by
    apply RingHom.ext
    intro x
    change c (DeltaRing.frobenius p.val Sₚ (γ (algebraMap A Bₚ x))) =
      r (W.residue (Ideal.Quotient.mk IB (algebraMap A Bₚ x)))
    rw [W.residue_coeff, hr, GlobalPrism.phi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special, DeltaRing.frobenius_apply]
    simp only [γ, map_add, map_mul, map_pow, map_natCast, hp, zero_mul, add_zero]
  have he : f = g := completedBase_hom_ext p
    (J := (⊥ : Ideal T)) (Ideal.map_le_iff_le_comap.mpr ha) rfl hg
  apply RingHom.ext
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun he b

private theorem sec5_pullback_coeff (x : A₀) :
    pullbackCoordinate G R p (algebraMap A₀ R x) =
      algebraMap Cₚ Yₚ (completedResidue G p x) := by
  let := (completedResidue G p).toAlgebra
  let Z := Cₚ ⊗[A₀] R
  let H := Ideal.span {(p.val : Z)}
  let inc := algebraMap Z (AdicCompletion H Z)
  exact (congrArg inc
    ((Algebra.TensorProduct.includeRight (A := Cₚ) (B := R)).commutes x)).trans
    ((congrArg inc (IsScalarTower.algebraMap_apply A₀ Cₚ Z x)).trans
      (IsScalarTower.algebraMap_apply Cₚ Z (AdicCompletion H Z) _).symm)

private theorem sec5_twisted_residue (W : CrystallineFibre G R p) [DeltaRing p.val Sₚ]
    (F : MarkedDiagram N X p) (a : SimplexCategory) :
    let T := F.algebras.obj a
    let K₀ := extI T
    let c := Ideal.quotientMap K₀ (algebraMap Bₚ T) (Ideal.le_comap_map (I := IB))
    let y := fun i : Vars a.len => Ideal.Quotient.mk K₀ (F.lift a i)
    let aug : MvPolynomial (Vars a.len) Sₚ →+* Rk :=
      MvPolynomial.eval₂Hom W.residue (fun i => Ideal.Quotient.mk _ i.2.val)
    ∀ z ∈ RingHom.ker aug, (p.val : T ⧸ K₀) ∣
      (MvPolynomial.eval₂Hom (c.comp (DeltaRing.frobenius p.val Sₚ)) y) z := by
  intro T K₀ c y aug
  let V := T ⧸ K₀
  let π := Ideal.Quotient.mk K₀
  let proj := Ideal.Quotient.mk (pIdeal V)
  let D := V ⧸ (pIdeal V)
  have hp : (p.val : D) = 0 := (map_natCast proj p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hb : IB ≤ RingHom.ker (π.comp (algebraMap Bₚ T)) := fun _ hx =>
    RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  have hj : (extJ T) ≤ (pIdeal V).comap π := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact (crystallineBase_ideal N p _ hb).le
  let q := Ideal.quotientMap (pIdeal V) π hj
  let g := q.comp ((F.point a).mark.comp (pullbackCoordinate G R p))
  have hg : (pIdeal R) ≤ RingHom.ker g :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ((map_natCast g p.val).trans hp))
  let r := Ideal.Quotient.lift (pIdeal R) g fun _ hx => hg hx
  have hr (x : A) : r (Ideal.Quotient.mk _ (algebraMap A₀ R (Ideal.Quotient.mk G.I x))) =
      (proj.comp c) (Ideal.Quotient.mk IB (algebraMap A Bₚ (G.phi p x))) := by
    change q ((F.point a).mark (pullbackCoordinate G R p
      (algebraMap A₀ R (Ideal.Quotient.mk G.I x)))) = _
    rw [sec5_pullback_coeff, completedResidue_mk, (F.point a).over]
    rfl
  have hc := sec5_twisted_coeff W hp (proj.comp c) r hr
  let v := MvPolynomial.eval₂Hom (c.comp (DeltaRing.frobenius p.val Sₚ)) y
  have he : proj.comp v = r.comp aug := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [v, aug, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (RingHom.congr_fun hc b).symm
    · intro i
      simp only [v, aug, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact congrArg q (F.residue a i)
  intro z hz
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (RingHom.congr_fun he z).trans ((congrArg r (RingHom.mem_ker.mp hz)).trans (map_zero _))

private theorem sec5_reduced_ext (F : MarkedDiagram N X p) (hF : F.IsCechAlexander)
    (a : SimplexCategory) {T : Type u} [CommRing T] [IsAdicComplete (pIdeal T) T]
    (ht : IsLeftRegular (p.val : T)) [δ : DeltaRing p.val T] :
    let V := F.algebras.obj a
    let K₀ := extI V
    let π := Ideal.Quotient.mk K₀
    let c := Ideal.quotientMap K₀ (algebraMap Bₚ V) (Ideal.le_comap_map (I := IB))
    let y := fun i : Vars a.len => π (F.lift a i)
    letI := (F.point a).delta
    ∀ [DeltaRing p.val (V ⧸ K₀)], IsDeltaMap p.val π →
    ∀ f g : (V ⧸ K₀) →+* T, IsDeltaMap p.val f → IsDeltaMap p.val g →
      f.comp c = g.comp c → (∀ i, f (y i) = g (y i)) → f = g := by
  intro V K₀ π c y δQ hπ f g hf hg hc hy
  let := (F.point a).delta
  let k := f.comp π
  let b := k.comp (algebraMap Bₚ V)
  have hI : IB ≤ RingHom.ker b := by
    intro x hx
    exact RingHom.mem_ker.mpr ((congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr
      (show algebraMap Bₚ V x ∈ K₀ from Ideal.mem_map_of_mem _ hx))).trans (map_zero _))
  have hb (z : Bₚ) : δ.delta (b z) = b ((completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p z))) :=
    ((hf.comp hπ).map_delta _).symm.trans (congrArg k ((F.point a).base_delta z))
  have hu := crystalline_lift_existsUnique F F hF a ht δ b hI hb
    (fun i => k (F.lift a i)) k (fun _ => rfl) (fun _ => rfl)
  have he : k = g.comp π := hu.unique
    ⟨fun _ => rfl, (hf.comp hπ).map_delta, fun _ => rfl⟩
    ⟨fun z => (RingHom.congr_fun hc (Ideal.Quotient.mk IB z)).symm,
      (hg.comp hπ).map_delta, fun i => (hy i).symm⟩
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact RingHom.congr_fun he x

private theorem sec5_reduced_regular (N : Normalization G) {T : Type u} [CommRing T]
    [Algebra Bₚ T] (hT : ((algebraMap Bₚ T).comp (algebraMap A Bₚ)).Flat) :
    IsLeftRegular (p.val : T ⧸ extI T) := by
  let f := (algebraMap Bₚ T).comp (algebraMap A Bₚ)
  rw [Ideal.map_map]
  let g := Ideal.quotientMap (G.I.map f) f Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat A₀ (T ⧸ G.I.map f) := RingHom.flat_quotientMap f hT G.I
  have : IsAddTorsionFree A₀ := N.torsionFree
  have hp : IsLeftRegular (p.val : A₀) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have h := hp.isSMulRegular.of_flat (S := T ⧸ G.I.map f)
  rw [map_natCast] at h
  exact h

private theorem sec5_reduced_map (F : MarkedDiagram N X p) (a : SimplexCategory)
    {T : Type u} [CommRing T] [DeltaRing p.val T]
    (b : Sₚ →+* T) (k : F.algebras.obj a →+* T)
    (hb : ∀ z : Bₚ, k (algebraMap Bₚ _ z) = b (Ideal.Quotient.mk IB z))
    (hd : ∀ z, k ((F.point a).delta.delta z) = delta p.val (k z)) :
    let V := F.algebras.obj a
    let K₀ := extI V
    let π := Ideal.Quotient.mk K₀
    let c := Ideal.quotientMap K₀ (algebraMap Bₚ V) (Ideal.le_comap_map (I := IB))
    letI := (F.point a).delta
    ∀ [DeltaRing p.val (V ⧸ K₀)], IsDeltaMap p.val π →
    ∃ f : (V ⧸ K₀) →+* T, IsDeltaMap p.val f ∧ f.comp c = b ∧ f.comp π = k := by
  intro V K₀ π c δQ hπ
  let := (F.point a).delta
  have hK : K₀ ≤ RingHom.ker k := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    intro z hz
    exact RingHom.mem_ker.mpr ((hb z).trans ((congrArg b
      (Ideal.Quotient.eq_zero_iff_mem.mpr hz)).trans (map_zero b)))
  let f := Ideal.Quotient.lift K₀ k (fun _ hz => hK hz)
  refine ⟨f, (hπ.comp_iff_of_surjective Ideal.Quotient.mk_surjective).mp ?_, ?_,
    RingHom.ext (fun _ => rfl)⟩
  · exact (show IsDeltaMap p.val k from ⟨hd⟩)
  · apply RingHom.ext
    intro s
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact hb z

open MvPolynomial

private theorem sec5_root_model
    (F : MarkedDiagram N X p) (hF : F.IsCechAlexander) (a : SimplexCategory)
    (hflat : ((algebraMap Bₚ (F.algebras.obj a)).comp (algebraMap A Bₚ)).Flat) :
    let V := Vars a.len
    let free := W.envelope (X := X) a.len (fun i : V => (i, (0 : ℕ)))
    let Df := free.object.carrier
    let L := hat Df
    let b := (algebraMap Df L).comp free.structureMap.toRingHom
    let xf := fun (i : V) (j : ℕ) =>
      algebraMap Df L (free.algebraMap.toRingHom (MvPolynomial.X (i,j)))
    let T := F.algebras.obj a
    let K₀ := extI T
    let H := T ⧸ K₀
    let F₀ := H ⧸ pIdeal H
    IsLeftRegular (p.val : L) →
    ∀ (bs : T →+* L) (δf : DeltaRing p.val L),
    (∀ z : Bₚ, bs (algebraMap Bₚ _ z) = b (Ideal.Quotient.mk IB z)) →
    (∀ i j, δf.delta (xf i j) = xf i (j+1)) →
    (∀ z, bs ((F.point a).delta.delta z) = δf.delta (bs z)) →
    (∀ i, bs (F.lift a i) = (xf i 0) ^ p.val + p.val * xf i 1) →
    ∃ (w : V × ℕ → F₀)
      (e : (L ⧸ pIdeal L) ≃+* (MvPolynomial (V × ℕ) F₀ ⧸ rootIdeal p.val w)),
      (∀ z : T, e (Ideal.Quotient.mk _ (bs z)) = Ideal.Quotient.mk _
        (C (Ideal.Quotient.mk (pIdeal H) (Ideal.Quotient.mk K₀ z)))) ∧
      ∀ i j, e (Ideal.Quotient.mk _ (xf i j)) = Ideal.Quotient.mk _ (MvPolynomial.X (i,j)) := by
  intro V free Df L b xf T K₀ H F₀ hL bs δf hbs hxf hδ hvar
  let π := Ideal.Quotient.mk K₀
  let c := Ideal.quotientMap K₀ (algebraMap Bₚ T) (Ideal.le_comap_map (I := IB))
  let y := fun i : V => π (F.lift a i)
  let S := DividedPowerRing.of Sₚ (pIdeal Sₚ) W.powers
  let aug : MvPolynomial V Sₚ →+* Rk :=
    MvPolynomial.eval₂Hom W.residue (fun i => Ideal.Quotient.mk _ i.2.val)
  let J₀ := RingHom.ker aug
  let := (F.point a).delta
  let := δf
  obtain ⟨δH, hπ, _⟩ := reduced_delta N p (T := T) (F.point a).base_delta
  let := δH
  obtain ⟨δS, hS⟩ := crystallineBase_delta N p
  let := δS
  have hc : IsDeltaMap p.val c := by
    constructor
    intro s
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective s
    change c (δS.delta (Ideal.Quotient.mk IB z)) = δH.delta (π (algebraMap Bₚ T z))
    rw [hS]
    exact (congrArg π ((F.point a).base_delta z).symm).trans (hπ.map_delta _)
  obtain ⟨β, hβ, hβc, hβπ⟩ := sec5_reduced_map F a b bs hbs hδ hπ
  have hb : IsDeltaMap p.val b := hβc ▸ hβ.comp hc
  have hyv (i) : β (y i) = DeltaRing.frobenius p.val L (xf i 0) := by
    refine (RingHom.congr_fun hβπ (F.lift a i)).trans ((hvar i).trans ?_)
    rw [DeltaRing.frobenius_apply]
    exact congrArg (fun t => xf i 0 ^ p.val + p.val * t) (hxf i 0).symm
  have hH : IsLeftRegular (p.val : H) := sec5_reduced_regular N hflat
  have := RelativeFrob.complete p.val y
  have hU := RelativeFrob.regular_completion p.val y hH
  let := RelativeFrob.completionDeltaRing p.val y hH
  obtain ⟨e, _, _, _, _, hec, hex⟩ :=
    @RelativeFrob.exists_freePDEquiv p.val _ S δS V J₀ H _ δH c y δf rfl hH hL hb hxf hc β hβ hβc hyv
      (sec5_twisted_residue W F a) (sec5_reduced_ext F hF a hU hπ)
  refine ⟨RelativeFrob.ybar p.val y, RelativeFrob.rootQuotientEquiv p.val y e,
    fun z => ?_, RelativeFrob.rootQuotientEquiv_variable p.val y e (x := xf) hex⟩
  rw [← RingHom.congr_fun hβπ z]
  exact RelativeFrob.rootQuotientEquiv_coeff p.val y e hec (π z)

end RootComparison


/-- Paper: Theorem II.3.7.1.2, pp. 203–204. The two descriptions of the completed
free envelope yield a single factorization, natural on the simplex category. -/
private theorem crystalline_coface_factorization
    (F D : MarkedDiagram N X p) (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal)
    (α : F.algebras ⟶ D.algebras) (hα : IsEvaluation (F := F) (D := D) α)
    (hflat : ∀ a, ((algebraMap Bₚ (F.algebras.obj a)).comp (algebraMap A Bₚ)).Flat) :
    HasCofaceFactorization (Functor.whiskerRight
      (Functor.whiskerRight α (crystallineReduction IB p.val))
      (forget₂ (CommAlgCat Bₚ) (AlgCat Bₚ) ⋙ forget₂ (AlgCat Bₚ) (ModuleCat Bₚ))) := by
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  obtain ⟨δ, hδ⟩ := crystallineBase_delta N p
  let base := DividedPowerRing.of Sₚ (pIdeal Sₚ) W.powers
  let J := fun a : SimplexCategory => RingHom.ker (MvPolynomial.eval₂Hom W.residue
    (fun i : Vars a.len => Ideal.Quotient.mk (pIdeal R) i.2.val))
  let d := fun (a : SimplexCategory) (i : Vars a.len) =>
    D.polynomialMap hD a (MvPolynomial.X i)
  let : DeltaRing p.val base := δ
  choose bs e δf hr hbf hb hxf hδf hxl he hex hq using
    fun a => crystalline_evaluation_concrete W hδ F D hF hD α hα a
  refine hasCofaceFactorization_of_freeEnvelope (W := X.generators) p.val base IB α
    (Ideal.Quotient.mk IB) Ideal.Quotient.mk_surjective J d
    (fun θ i => hD.choose_spec.2.2.2.2 θ i) e bs δf hr hbf hxf hb he hex
    (fun a z => RingHom.congr_fun (hq a) z) ?_ ?_
  · intro a b θ g hg hgc hgx z
    obtain ⟨hgδ⟩ := hg
    let free := W.envelope (X := X) b.len (fun i : Vars b.len => (i, (0 : ℕ)))
    let Df := free.object.carrier
    let c := (algebraMap Df (hat Df)).comp free.structureMap.toRingHom
    have := evaluation_complete p Df
    let k := (bs b).comp (F.algebras.map θ).hom.toRingHom
    have hk (x) : k (algebraMap Bₚ _ x) = c (Ideal.Quotient.mk IB x) :=
      (congrArg (bs b) ((F.algebras.map θ).hom.commutes x)).trans (hb b x)
    have hkd (x) : k ((F.point a).delta.delta x) = (δf b).delta (k x) :=
      (congrArg (bs b) ((F.compatible θ).1 x)).trans (hδf b _)
    let ι : F.algebras ⟶ F.algebras := 𝟙 F.algebras
    have hid : IsEvaluation (F := F) (D := F) ι :=
      fun _ => ⟨⟨fun _ => rfl, fun _ _ h => h⟩, fun _ => rfl⟩
    have heq : g.comp (bs a) = k.comp (ι.app a).hom.toRingHom := by
      refine crystalline_evaluation_eq F F hF ι hid a (hr b) (δf b) c k _ hk hkd ?_ ?_ ?_
      · intro x
        exact (congrArg g (hb a x)).trans (RingHom.congr_fun hgc _)
      · intro x
        exact (congrArg g (hδf a x)).trans (hgδ _)
      · intro i
        change g (bs a (F.lift a i)) = bs b ((F.algebras.map θ).hom (F.lift a i))
        rw [F.substitution, hxl, hxl]
        have hpow {T U : Type u} [CommRing T] [CommRing U] (f : T →+* U)
            {s t : T} {x y : U} (hs : f s = x) (ht : f t = y) :
            f (s ^ p.val + p.val * t) = x ^ p.val + p.val * y := by
          rw [map_add, map_pow, map_mul, map_natCast, hs, ht]
        exact hpow g (hgx i 0) (hgx i 1)
    exact RingHom.congr_fun heq z
  · intro a
    exact sec5_root_model W F hF a (hflat a) (hr a) (bs a) (δf a)
      (hb a) (hxf a) (hδf a) (hxl a)


end Crystalline
section SourceFlatness

variable (N X p)

/-- Degreewise marking for an arbitrary presentation of the twisted kernel.
The marking argument is adapted from task 488. -/
private theorem sec5_degreewise_marking_of_flatAt (n : ℕ)
    {E₀ : Type u} (gAll : E₀ → MvPolynomial (Fin (n + 1) × X.generators) (CompletedBase G p))
    (hker : letI := (completedResidue G p).toAlgebra
            RingHom.ker (adamsTwistedPresentation G R p
              (fun i : Fin (n + 1) × X.generators => i.2.val)) = Ideal.span (Set.range gAll)) :
      let B := CompletedBase G p
      let d := algebraMap A B (N.d p)
      letI := (completedBase_delta N p).choose
      let g := gAll
      let P₀ := FreeDeltaAlgebra p.val B ((Fin (n + 1) × X.generators) ⊕ E₀)
      let I := deltaSaturation p.val (algebraMap B P₀ d) (divisionRelations p.val d g)
      let U := P₀ ⧸ I
      let H := Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap B U d}
      let C := AdicCompletion H U
      letI := DeltaRing.quotient I (delta_mem_deltaSaturation p.val (algebraMap B P₀ d) (divisionRelations p.val d g))
      letI := DeltaRing.adicCompletion (show (p.val : U) ∈ H from
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (∀ (q : Ideal U) [q.IsPrime], (p.val : B) ∈ q.comap (algebraMap B U) →
        d ∈ q.comap (algebraMap B U) →
        ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) →
      Module.Flat B C ∧ ((algebraMap B C).comp (algebraMap A B)).Flat ∧
      IsAdicComplete ((Ideal.span {(p.val : A)} ⊔ G.I).map
        ((algebraMap B C).comp (algebraMap A B))) C ∧
      ∃ (Q_C : Marking (R := R) N p (CommAlgCat.of B C))
        (x : Fin (n + 1) × X.generators → C),
        (∀ i, Ideal.Quotient.mk _ (x i) = Q_C.mark (pullbackCoordinate G R p i.2.val)) ∧
        ∀ (T : CommAlgCat.{u} B) (Q : Marking (R := R) N p T)
          (t : Fin (n + 1) × X.generators → T),
          (∀ i, Ideal.Quotient.mk _ (t i) = Q.mark (pullbackCoordinate G R p i.2.val)) →
          ∃! f : CommAlgCat.of B C ⟶ T,
            Q_C.Preserves N p Q f ∧ ∀ i, f.hom (x i) = t i := by
  intro B d
  let J := Ideal.map (algebraMap A B) (G.J p)
  let := (completedBase_delta N p).choose
  let := (completedResidue G p).toAlgebra
  have hBdelta : ∀ b : B, DeltaRing.delta p.val b =
      (completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)) :=
    (completedBase_delta N p).choose_spec
  have hsurj := adamsTwistedPresentation_simplicial_surjective G R p X.generators X.generate n
  let ε := adamsTwistedPresentation G R p (fun i : Fin (n + 1) × X.generators => i.2.val)
  intro g P₀ I U H C hflat
  let := DeltaRing.quotient I (delta_mem_deltaSaturation p.val (algebraMap B P₀ d) (divisionRelations p.val d gAll))
  let := DeltaRing.adicCompletion (show (p.val : U) ∈ H from
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hJspan : J = Ideal.span {d} := completedCartierIdeal_eq_span N p
  obtain ⟨hfB, hfA, D, hDb, hDideal, hDspan⟩ :=
    completedDivision_flat_boundedPrism N p gAll hBdelta hflat
  refine ⟨hfB, hfA, marked_joint_complete N p C D hDb hDideal, ?_⟩
  obtain ⟨μ, hμ, huniv⟩ := completedDivision_marked p.val d gAll ε hsurj hker D hDb hDspan
  have hspec := (completedDivision_spec p.val d gAll).1
  have hcomp := adamsTwistedPresentation_completed_formulas G R p
    (fun i : Fin (n + 1) × X.generators => i.2.val)
  let x : Fin (n + 1) × X.generators → C := fun i =>
    algebraMap U C (Ideal.Quotient.mk I (FreeDeltaAlgebra.X (Sum.inl i) 0))
  let eD : C ⧸ D.ideal ≃+* C ⧸ Ideal.map (algebraMap B C) J :=
    Ideal.quotEquivOfEq hDideal
  let Y := (B ⧸ J) ⊗[A ⧸ G.I] R
  let W := AdicCompletion (Ideal.span {(p.val : Y)}) Y
  have hcompC (b : B) :
      algebraMap Y W (ε (MvPolynomial.C b)) = algebraMap (B ⧸ J) W (Ideal.Quotient.mk J b) :=
    hcomp.1 b
  have hcompX (i : Fin (n + 1) × X.generators) :
      algebraMap Y W (ε (MvPolynomial.X i)) =
        algebraMap Y W (Algebra.TensorProduct.includeRight i.2.val) :=
    hcomp.2 i
  let Q_C : Marking (R := R) N p (CommAlgCat.of B C) :=
    Marking.mk inferInstance D hDb hDideal
      (fun b => (hspec.map_delta b).symm.trans (congrArg (algebraMap B C) (hBdelta b)))
      (eD.toRingHom.comp μ)
      (fun b => by
        have h1 : eD (μ (algebraMap (B ⧸ J) W (Ideal.Quotient.mk J b))) =
            eD (μ (algebraMap Y W (ε (MvPolynomial.C b)))) :=
          congrArg (fun z => eD (μ z)) (hcompC b).symm
        have h2 : eD (μ (algebraMap Y W (ε (MvPolynomial.C b)))) =
            eD (Ideal.Quotient.mk D.ideal (algebraMap B C b)) := by
          have := hμ (MvPolynomial.C b)
          rw [MvPolynomial.aeval_C] at this
          exact congrArg eD this
        exact h1.trans (h2.trans (Ideal.quotEquivOfEq_mk hDideal _)))
  refine ⟨Q_C, x, ?_, ?_⟩
  · intro i
    have h1 : eD (μ (algebraMap Y W (Algebra.TensorProduct.includeRight i.2.val))) =
        eD (μ (algebraMap Y W (ε (MvPolynomial.X i)))) :=
      congrArg (fun z => eD (μ z)) (hcompX i).symm
    have h2 : eD (μ (algebraMap Y W (ε (MvPolynomial.X i)))) =
        eD (Ideal.Quotient.mk D.ideal (x i)) := by
      have := hμ (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X] at this
      exact congrArg eD this
    exact (h1.trans (h2.trans (Ideal.quotEquivOfEq_mk hDideal (x i)))).symm
  · intro T Q t ht
    let : DeltaRing p.val T := Q.delta
    have hQeq : Q.prism.ideal = Ideal.map (algebraMap B T) J := Q.ideal_eq
    have hQspan : Q.prism.ideal = Ideal.span {algebraMap B T d} := by
      rw [hQeq, hJspan, Ideal.map_span, Set.image_singleton]
    have hTdelta : DeltaRing.IsDeltaMap p.val (algebraMap B T) :=
      ⟨fun b => (congrArg (algebraMap B T) (hBdelta b)).trans (Q.base_delta b).symm⟩
    let eQ : T ⧸ Ideal.map (algebraMap B T) J ≃+* T ⧸ Q.prism.ideal :=
      Ideal.quotEquivOfEq hQeq.symm
    let ν : W →+* T ⧸ Q.prism.ideal := eQ.toRingHom.comp Q.mark
    have hν : ∀ z, ν (algebraMap Y W (ε z)) =
        Ideal.Quotient.mk Q.prism.ideal (MvPolynomial.aeval t z) := by
      refine completedMark_formula p.val ε t Q.prism.ideal ν ?_ ?_
      · intro b
        change eQ (Q.mark (algebraMap Y W (ε (MvPolynomial.C b)))) =
          Ideal.Quotient.mk Q.prism.ideal (algebraMap B T b)
        rw [hcompC b]
        change eQ (Q.mark (algebraMap (B ⧸ J) (adamsPullback G R p) (Ideal.Quotient.mk J b))) = _
        rw [Q.over b]
        exact Ideal.quotEquivOfEq_mk hQeq.symm _
      · intro i
        change eQ (Q.mark (algebraMap Y W (ε (MvPolynomial.X i)))) =
          Ideal.Quotient.mk Q.prism.ideal (t i)
        rw [hcompX i]
        change eQ (Q.mark (pullbackCoordinate G R p i.2.val)) = _
        rw [← ht i]
        exact Ideal.quotEquivOfEq_mk hQeq.symm _
    obtain ⟨f, ⟨hfΔ, hfmark, hfx⟩, hfu⟩ :=
      huniv Q.prism Q.bounded hQspan hTdelta ν t hν
    refine ⟨CommAlgCat.ofHom f, ⟨⟨fun s => hfΔ.map_delta s, ?_⟩, hfx⟩, ?_⟩
    · intro w s hs
      have hs' : μ w = Ideal.Quotient.mk D.ideal s :=
        eD.injective (hs.trans (Ideal.quotEquivOfEq_mk hDideal s).symm)
      have h1 : eQ (Q.mark w) = Ideal.Quotient.mk Q.prism.ideal (f s) := hfmark w s hs'
      have h2 := congrArg eQ.symm h1
      rw [RingEquiv.symm_apply_apply] at h2
      exact h2.trans (Ideal.quotEquivOfEq_mk hQeq (f s))
    · intro k ⟨⟨hkΔ, hkmark⟩, hkx⟩
      have hk : k.hom = f := hfu k.hom ⟨⟨fun s => hkΔ s⟩, fun w s hs => by
        have hs' : Q_C.mark w = Ideal.Quotient.mk _ s :=
          (congrArg eD hs).trans (Ideal.quotEquivOfEq_mk hDideal s)
        have h1 := hkmark w s hs'
        exact (congrArg eQ h1).trans (Ideal.quotEquivOfEq_mk hQeq.symm _), hkx⟩
      exact CommAlgCat.hom_ext hk

section

variable {N X p}
local notation "B" => CompletedBase G p

/-- Inverse maps from the two lifting properties identify the given degree.
This is the flatness and completeness input of comparison_of_coface_factorization. -/
private theorem sec5_transfer_source (F : MarkedDiagram N X p) (hF : F.IsCechAlexander) (a : SimplexCategory)
    {S : CommAlgCat.{u} B} (Q : Marking (R := R) N p S)
    (hf : ((algebraMap B S).comp (algebraMap A B)).Flat)
    (x : Fin (a.len + 1) × X.generators → S)
    (hx : ∀ i, Ideal.Quotient.mk _ (x i) = Q.mark (pullbackCoordinate G R p i.2.val))
    (hu : ∀ (T : CommAlgCat.{u} B) (Q' : Marking (R := R) N p T)
      (t : Fin (a.len + 1) × X.generators → T),
      (∀ i, Ideal.Quotient.mk _ (t i) = Q'.mark (pullbackCoordinate G R p i.2.val)) →
      ∃! f : S ⟶ T, Q.Preserves N p Q' f ∧ ∀ i, f.hom (x i) = t i) :
    let T := F.algebras.obj a
    let c := (algebraMap B T).comp (algebraMap A B)
    IsAdicComplete ((Ideal.span {(p.val : A)} ⊔ G.I).map c) T ∧ c.Flat := by
  intro T c
  let : DeltaRing p.val T := (F.point a).delta
  refine ⟨marked_joint_complete N p T (F.point a).prism (F.point a).bounded
    (F.point a).ideal_eq, ?_⟩
  obtain ⟨i, ⟨hi, hix⟩, -⟩ := hF a S Q x hx
  obtain ⟨r, ⟨hr, hrx⟩, -⟩ := hu T (F.point a) (F.lift a) (F.residue a)
  have hir : i ≫ r = 𝟙 T := by
    apply (hF a T (F.point a) (F.lift a) (F.residue a)).unique
    · refine ⟨⟨fun t => ?_, fun y t ht => hr.2 y (i.hom t) (hi.2 y t ht)⟩, fun j => ?_⟩
      · exact (congrArg r.hom (hi.1 t)).trans (hr.1 _)
      · exact (congrArg r.hom (hix j)).trans (hrx _)
    · exact ⟨⟨fun _ => rfl, fun _ _ h => h⟩, fun _ => rfl⟩
  have hri : r ≫ i = 𝟙 S := by
    apply (hu S Q x hx).unique
    · refine ⟨⟨fun t => ?_, fun y t ht => hi.2 y (r.hom t) (hr.2 y t ht)⟩, fun j => ?_⟩
      · exact (congrArg i.hom (hr.1 t)).trans (hi.1 _)
      · exact (congrArg i.hom (hrx j)).trans (hix _)
    · exact ⟨⟨fun _ => rfl, fun _ _ h => h⟩, fun _ => rfl⟩
  have hbij : Function.Bijective r.hom.toRingHom :=
    ⟨Function.LeftInverse.injective (g := i.hom) (fun z =>
      congrArg (fun k : S ⟶ S => k.hom z) hri),
     Function.RightInverse.surjective (g := i.hom) (fun z =>
      congrArg (fun k : T ⟶ T => k.hom z) hir)⟩
  have he : r.hom.toRingHom.comp ((algebraMap B S).comp (algebraMap A B)) = c :=
    RingHom.ext fun z => r.hom.commutes _
  exact he ▸ hf.comp (RingHom.Flat.of_bijective hbij)

/-- It suffices to produce one family of generators of the uncompleted
Adams kernel with locally flat saturated presentation in the chosen degree. -/
private theorem given_source_complete_flat (F : MarkedDiagram N X p) (hF : F.IsCechAlexander)
    (a : SimplexCategory)
    (hloc : letI := (completedBase_delta N p).choose
            letI := (completedResidue G p).toAlgebra
            let d := algebraMap A B (N.d p)
            let V := Fin (a.len + 1) × X.generators
            let ε := adamsTwistedPresentation G R p (fun i : V => i.2.val)
            ∃ (E₀ : Type u) (g : E₀ → MvPolynomial V B),
              RingHom.ker ε = Ideal.span (Set.range g) ∧
              let P₀ := FreeDeltaAlgebra p.val B (V ⊕ E₀)
              let I := deltaSaturation p.val (algebraMap B P₀ d) (divisionRelations p.val d g)
              let U := P₀ ⧸ I
              ∀ (q : Ideal U) [q.IsPrime], (p.val : B) ∈ q.comap (algebraMap B U) →
                d ∈ q.comap (algebraMap B U) →
                ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    let T := F.algebras.obj a
    let c := (algebraMap B T).comp (algebraMap A B)
    IsAdicComplete ((Ideal.span {(p.val : A)} ⊔ G.I).map c) T ∧ c.Flat := by
  obtain ⟨E₀, g, hk, h⟩ := hloc
  obtain ⟨_, hf, _, Q, x, hx, hu⟩ :=
    sec5_degreewise_marking_of_flatAt N X p a.len g hk h
  exact sec5_transfer_source F hF a Q hf x hx hu

end

variable {N X p}

/-- Paper: Theorem II.3.7.1.2, pp. 202–204. The given source is jointly complete
and flat over the original base. Local regular equations are used only
to test the saturated presentation along its closed fibre. -/
theorem cechAlexander_complete_flat
    (F : MarkedDiagram N X p) (hF : F.IsCechAlexander) (a : SimplexCategory) :
    let B := CompletedBase G p
    let T := F.algebras.obj a
    let c := (algebraMap B T).comp (algebraMap A B)
    IsAdicComplete ((Ideal.span {(p.val : A)} ⊔ G.I).map c) T ∧ c.Flat := by
  intro B T c
  apply given_source_complete_flat F hF a
  let := (completedBase_delta N p).choose
  let := (completedResidue G p).toAlgebra
  let d := algebraMap A (CompletedBase G p) (N.d p)
  let V := Fin (a.len + 1) × X.generators
  let v := fun i : V => i.2.val
  let ε := adamsTwistedPresentation G R p v
  obtain ⟨hsurj, m, _, g, _, _, hsep, hker⟩ :=
    adamsTwistedPresentation_simplicial_exists G R N p X.generators X.generate a.len
  let gAll := withOrientation d (simplicialEquations g a.len)
  have hd : MvPolynomial.C d ∈ RingHom.ker ε :=
    hsep.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hs := X.smooth
  let J := Ideal.map (algebraMap A B) (G.J p)
  have ht : Algebra.Smooth (B ⧸ J) ((B ⧸ J) ⊗[A ⧸ G.I] R) :=
    adamsPullback_uncompleted_smooth G R p
  have charts := exists_sourceRegularChart (smooth := ht) d
    (completedCartierIdeal_eq_span N p) ε hsurj (adamsTwistedPresentation_C G R p v)
  have hlocal := normalizedSourceJets_flatAt_of_charts N p gAll
    (completedBase_delta N p).choose_spec (RingHom.ker ε) hker hd (by
      intro r hr hle _
      obtain ⟨k, h, _, he, hreg⟩ := charts r hle
      exact ⟨k, h, he.symm, hreg⟩)
  refine ⟨_, gAll, hker, ?_⟩
  intro P₀₀ I U q hq hp hqd
  refine (hlocal q (sup_le ?_ ?_)).1
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← map_natCast (algebraMap B U)]
    exact hp
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hqd

end SourceFlatness


section Restriction

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {X' : Chart G R'}

/-- Paper: Theorem II.3.7.1.2, p. 204. A restriction of marked resolutions carries
the point along the completed Adams pullback, commutes with δ and preserves
the labelled coordinate lifts under restriction or enlargement of generators. -/
@[expose] def Restricts (ρ : R →ₐ[A₀] R')
    (hρ : ∀ v ∈ X.generators, ρ v ∈ X'.generators) (r : Yₚ →ₐ[Cₚ] adamsPullback G R' p)
    (F : MarkedDiagram N X p) (F' : MarkedDiagram N X' p) (f : F.algebras ⟶ F'.algebras) : Prop :=
  ∀ a : SimplexCategory,
    (∀ s, (f.app a).hom ((F.point a).delta.delta s) =
      (F'.point a).delta.delta ((f.app a).hom s)) ∧
    (∀ (y : Yₚ) (s : F.algebras.obj a), (F.point a).mark y = Ideal.Quotient.mk _ s →
      (F'.point a).mark (r y) = Ideal.Quotient.mk _ ((f.app a).hom s)) ∧
    ∀ i : Fin (a.len+1) × X.generators, (f.app a).hom (F.lift a i) =
      F'.lift a (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)

section

private theorem pullback_restriction (ρ : R →ₐ[A₀] R') :
    ∃ r : Yₚ →ₐ[Cₚ] adamsPullback G R' p,
      ∀ x : R, r (pullbackCoordinate G R p x) = pullbackCoordinate G R' p (ρ x) := by
  let := (completedResidue G p).toAlgebra
  let S := Cₚ ⊗[A₀] R
  let T := Cₚ ⊗[A₀] R'
  let j := AlgHom.liftEquiv A₀ Cₚ R T (Algebra.TensorProduct.includeRight.comp ρ)
  have h : Ideal.span {(p.val : S)} ≤ (Ideal.span {(p.val : T)}).comap j.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast]
  let r := AdicCompletion.mapₐ j h
  refine ⟨r, fun x => ?_⟩
  exact (AdicCompletion.mapₐ_of j h _).trans (congrArg (AdicCompletion.of _ T)
    ((AlgHom.liftEquiv_tmul _ 1 x).trans (one_smul _ _)))

private def pullMarking {S : CommAlgCat.{u} Bₚ} (r : Yₚ →ₐ[Cₚ] adamsPullback G R' p)
    (Q : Marking (R := R') N p S) : Marking (R := R) N p S where
  delta := Q.delta
  prism := Q.prism
  bounded := Q.bounded
  ideal_eq := Q.ideal_eq
  base_delta := Q.base_delta
  mark := Q.mark.comp r.toRingHom
  over b := (congrArg Q.mark (r.commutes _)).trans (Q.over b)

private def pullDiagram (ρ : R →ₐ[A₀] R') (hρ : ∀ v ∈ X.generators, ρ v ∈ X'.generators)
    (r : Yₚ →ₐ[Cₚ] adamsPullback G R' p)
    (hr : ∀ x, r (pullbackCoordinate G R p x) = pullbackCoordinate G R' p (ρ x))
    (D : MarkedDiagram N X' p) : MarkedDiagram N X p where
  algebras := D.algebras
  point a := pullMarking r (D.point a)
  compatible θ := ⟨(D.compatible θ).1, fun y _ hy => (D.compatible θ).2 (r y) _ hy⟩
  lift a i := D.lift a (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)
  residue a i := (D.residue a (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)).trans
    (congrArg (D.point a).mark (hr i.2.val).symm)
  substitution θ i := D.substitution θ (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)

private theorem cech_restriction (ρ : R →ₐ[A₀] R') (hρ : ∀ v ∈ X.generators, ρ v ∈ X'.generators)
    (r : Yₚ →ₐ[Cₚ] adamsPullback G R' p)
    (hr : ∀ x, r (pullbackCoordinate G R p x) = pullbackCoordinate G R' p (ρ x))
    (F D : MarkedDiagram N X p) (F' D' : MarkedDiagram N X' p)
    (hF : F.IsCechAlexander)
    (α : F.algebras ⟶ D.algebras) (hα : IsEvaluation (F := F) (D := D) α)
    (β : F'.algebras ⟶ D'.algebras) (hβ : IsEvaluation (F := F') (D := D') β)
    (d : D.algebras ⟶ D'.algebras) (hd : Restricts ρ hρ r D D' d) :
    ∃ f : F.algebras ⟶ F'.algebras, Restricts ρ hρ r F F' f ∧ α ≫ d = f ≫ β := by
  let F₀ := pullDiagram ρ hρ r hr F'
  let D₀ := pullDiagram ρ hρ r hr D'
  obtain ⟨f, hf, _⟩ := evaluation_existsUnique F F₀ hF
  have hh (a) := hf a
  have hd' (a) : (D.point a).Preserves N p (D₀.point a) (d.app a) := ⟨(hd a).1, (hd a).2.1⟩
  have hb' (a) : (F₀.point a).Preserves N p (D₀.point a) (β.app a) :=
    ⟨(hβ a).1.1, fun y _ hy => (hβ a).1.2 (r y) _ hy⟩
  refine ⟨f, fun a => ⟨(hh a).1.1, (hh a).1.2, (hh a).2⟩,
    (evaluation_existsUnique F D₀ hF).unique (fun a => ?_) (fun a => ?_)⟩
  · refine ⟨preserves_comp (hα a).1 (hd' a), fun i => ?_⟩
    exact (congrArg (d.app a).hom ((hα a).2 i)).trans ((hd a).2.2 i)
  · refine ⟨preserves_comp (hf a).1 (hb' a), fun i => ?_⟩
    exact (congrArg (β.app a).hom ((hf a).2 i)).trans ((hβ a).2 _)

end
section

open scoped nonZeroDivisors

open scoped Pointwise in
private theorem flat_quotSMulTop_of_flat_quotient {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : S)
    [Module.Flat (S ⧸ Ideal.span {h}) (T ⧸ (Ideal.span {h}).map (algebraMap S T))] :
    Module.Flat (S ⧸ Ideal.span {h}) (QuotSMulTop h T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {h}).map (algebraMap S T))
  apply LinearEquiv.extendScalarsOfSurjective (R := S) (S := S ⧸ Ideal.span {h})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {h}).map (algebraMap S T)
  have he : h • (⊤ : Submodule S T) = J.restrictScalars S :=
    (Submodule.ideal_span_singleton_smul h ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv S J)

private theorem principal_completion_flat {S B : Type*} [CommRing S] [CommRing B]
    [IsNoetherianRing S] (f : S →+* B) (hf : f.Flat) (h : S) (hreg : IsLeftRegular (f h)) :
    let J := (Ideal.span {h}).map f
    ((algebraMap B (AdicCompletion J B)).comp f).Flat := by
  let I := Ideal.span {h}
  let J := I.map f
  let C := AdicCompletion J B
  let i := algebraMap B C
  let c := i.comp f
  have hI : I.FG := Submodule.fg_span_singleton _
  let := c.toAlgebra
  have hJ : J = Ideal.span {f h} := by simp only [J, I, Ideal.map_span, Set.image_singleton]
  have hregC : IsSMulRegular C h := by
    change IsLeftRegular (algebraMap B (AdicCompletion J B) (f h))
    rw [hJ]
    exact (isLeftRegular_iff_isRegular.mp hreg).adicCompletion.left
  have hmap : J.map i = I.map c := Ideal.map_map _ _
  have hfg := hI.map f
  have hC : IsAdicComplete (J.map i) C :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)
  have : IsAdicComplete I C := (IsAdicComplete.map_algebraMap_iff _ _).mp (hmap ▸ hC)
  have hb := RingHom.flat_quotientMap f hf I
  let g := Ideal.quotientMap (J.map i) i Ideal.le_comap_map
  have hg : g.Flat := RingHom.Flat.of_bijective (AdicCompletion.quotientMap_algebraMap_bijective_one hfg)
  let e := Ideal.quotEquivOfEq hmap
  have he : Ideal.quotientMap (I.map c) c Ideal.le_comap_map =
      e.toRingHom.comp (g.comp (Ideal.quotientMap J f Ideal.le_comap_map)) := by
    ext x
    rfl
  have hflat : Module.Flat (S ⧸ I) (C ⧸ I.map (algebraMap S C)) :=
    RingHom.flat_algebraMap_iff.mp (show (Ideal.quotientMap (I.map c) c Ideal.le_comap_map).Flat from
      he.symm ▸ (hb.comp hg).comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective))
  have : Module.Flat (S ⧸ I) (QuotSMulTop h C) := flat_quotSMulTop_of_flat_quotient h
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hregC

/-- Transport flatness between coefficient maps along an additive equivalence intertwining
multiplication by coefficients. -/
private theorem transport_flat {B C : Type*} [CommRing B] [CommRing C] (f : A →+* B) (g : A →+* C)
    (t : B ≃+ C) (h : ∀ x y, t (f x * y) = g x * t y) (hf : f.Flat) : g.Flat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let e : B ≃ₗ[A] C := { t with map_smul' := h }
  have : Module.Flat A B := hf
  exact Module.Flat.of_linearEquiv e.symm

private theorem flat_transport_completions {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (H J : Ideal B) (e : AdicCompletion J B ≃ₗ[B] AdicCompletion H B)
    (hc : ((algebraMap B (AdicCompletion J B)).comp f).Flat) :
    ((algebraMap B (AdicCompletion H B)).comp f).Flat := by
  apply transport_flat _ _ e.toAddEquiv _ hc
  intro x y
  exact (congrArg e (Algebra.smul_def (f x) y).symm).trans
    ((e.map_smul (f x) y).trans (Algebra.smul_def (f x) (e y)))

private theorem flat_joint_completion {B : Type u} [CommRing B] [Algebra A B] [hf : Module.Flat A B]
    (N : Normalization G) (p : Nat.Primes) (H : Ideal B)
    (hH : (baseIdeal p).map (algebraMap A B) = H)
    [IsAdicComplete (G.I.map (algebraMap A B)) B] :
    ((algebraMap B (AdicCompletion H B)).comp (algebraMap A B)).Flat := by
  let f := algebraMap A B
  let J := Ideal.span {(p.val : B)}

  have : IsNoetherianRing A := N.noetherian
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree

  have hd : (p.val : A) ∈ N.denoms := prime_mem_denoms N p
  have hreg := (isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat (S := B)
  have hp : IsLeftRegular (p.val : B) := by simpa only [map_natCast] using hreg.isLeftRegular
  have hc := principal_completion_flat f (RingHom.flat_algebraMap_iff.mpr hf) (p.val : A) hreg.isLeftRegular
  have hm : (Ideal.span {(p.val : A)}).map f = J := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  dsimp only at hc
  rw [hm] at hc
  have he : H = J ⊔ G.I.map f := hH.symm.trans ((Ideal.map_sup _ _ _).trans (congrArg (· ⊔ _) hm))
  obtain ⟨e, _⟩ : ∃ e : AdicCompletion J B ≃ₗ[B] AdicCompletion H B, ∀ x,
      e (AdicCompletion.of J B x) = AdicCompletion.of H B x := by
    rw [he]
    exact principal_sup_equiv _ _ (regular_on_ideal_powers G.I p hp N.principal)
  exact flat_transport_completions f H J e hc

variable (N X p) in
private theorem chart_p_model_flat (a : ℕ) :
    ((algebraMap (E a) (Ep a)).comp (coeff a)).Flat := by
  let := (coeff a).toAlgebra
  have : Module.Flat A (E a) := chart_flat N X a
  have : IsAdicComplete (G.I.map (coeff a)) (E a) := chart_envelope_complete N X a
  exact flat_joint_completion N p (HE a) (Ideal.map_map _ _).symm

private theorem chart_joint_fg (a : ℕ) : (HE a).FG :=
  Ideal.FG.map (Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _) _

private theorem chart_joint_map (a : ℕ) {T : Type*} [CommRing T] (f : E a →+* T) :
    (HE a).map f = (baseIdeal p).map (f.comp (coeff a)) := by
  simp only [Ideal.map_map]

private def diagramBase (D : MarkedDiagram N X p) (a : SimplexCategory) : A →+* D.algebras.obj a :=
  (algebraMap Bₚ _).comp (algebraMap A Bₚ)
local notation "dIdeal" D:arg a:arg => Ideal.map (diagramBase D a) (baseIdeal p)

private theorem diagonal_complete_flat (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) :
    IsAdicComplete (dIdeal D a) (D.algebras.obj a) ∧ (diagramBase D a).Flat := by
  let C := Ep a.len
  let T := D.algebras.obj a
  let f := (algebraMap (E a.len) C).comp (coeff a.len)
  let g := diagramBase D a
  let := f.toAlgebra
  let := g.toAlgebra
  let e := hD.choose a
  have eg : e.toRingHom.comp f = g := RingHom.ext (hD.choose_spec.1 a)
  let eA : C ≃ₐ[A] T := AlgEquiv.ofCommutes e (RingHom.congr_fun eg)
  have hI : (HE a.len).map (algebraMap (E a.len) C) = (baseIdeal p).map f := by
    simp only [Ideal.map_map, f]
  have hfg : (HE a.len).FG := chart_joint_fg (N := N) (X := X) (p := p) a.len
  have : IsAdicComplete ((baseIdeal p).map f) C :=
    hI ▸ (IsAdicComplete.map_algebraMap_iff _ C).mpr (AdicCompletion.isAdicComplete hfg)
  have : IsAdicComplete (baseIdeal p) C := (IsAdicComplete.map_algebraMap_iff (S := C) (baseIdeal p) C).mp inferInstance
  have : IsAdicComplete (baseIdeal p) T := IsAdicComplete.of_linearEquiv (I := baseIdeal p) eA.toLinearEquiv
  refine ⟨(IsAdicComplete.map_algebraMap_iff (S := T) (baseIdeal p) T).mpr inferInstance, ?_⟩
  change g.Flat
  rw [← eg]
  exact (chart_p_model_flat N X p a.len).comp (RingHom.Flat.of_bijective e.bijective)


section CrystallineReduction

local notation "forgetSec5" => forget₂ (CommAlgCat Bₚ) (AlgCat Bₚ) ⋙
  forget₂ (AlgCat Bₚ) (ModuleCat Bₚ)
local notation "IB₀" => Ideal.map (algebraMap A Bₚ) G.I

/-- Paper: Theorem II.3.7.1.2, p. 204. It suffices to exhibit the coface
factorization after the single functor of reduction modulo I and p. -/
private theorem comparison_of_crystalline_factorization (F D : MarkedDiagram N X p)
    (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal)
    (α : F.algebras ⟶ D.algebras)
    (hα : HasCofaceFactorization (Functor.whiskerRight
      (Functor.whiskerRight α (crystallineReduction IB₀ p.val)) forgetSec5)) :
    QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} Bₚ)).map
      (Functor.whiskerRight α forgetSec5)) := by
  apply comparison_of_coface_factorization N p α
    (cechAlexander_complete_flat F hF) (diagonal_complete_flat D hD)
  · intro h
    have he : IB₀ = ⊥ := by rw [h, Ideal.map_bot]
    let e := crystallineReductionBotIso IB₀ p.val he
    refine HasCofaceFactorization.of_iso (Functor.isoWhiskerLeft F.algebras e)
      (Functor.isoWhiskerLeft D.algebras e) ?_ hα
    exact NatTrans.ext (funext fun n => e.hom.naturality (α.app n))
  · intro x _ h
    have he : IB₀ = Ideal.span {algebraMap A Bₚ x} := by
      rw [h, Ideal.map_span, Set.image_singleton]
    let e := crystallineReductionSpanIso IB₀ (algebraMap A Bₚ x) p.val he
    refine HasCofaceFactorization.of_iso (Functor.isoWhiskerLeft F.algebras e)
      (Functor.isoWhiskerLeft D.algebras e) ?_ hα
    exact NatTrans.ext (funext fun n => e.hom.naturality (α.app n))

end CrystallineReduction


/-- Paper: Theorem II.3.7.1.2, pp. 202–204. Affine comparison in (II.3.7.1.8).
For the supplied resolutions and evaluation map, the induced map of
alternating coface complexes is a quasi-isomorphism. The evaluation
is a map of cosimplicial commutative B-algebras. Lemma II.3.7.1.1
identifies the target termwise with the derived p-completed factorial diagram. -/
theorem p_comparison (F D : MarkedDiagram N X p)
    (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal)
    (α : F.algebras ⟶ D.algebras) (hα : IsEvaluation (F := F) (D := D) α) :
    let forgetAlg := forget₂ (CommAlgCat.{u} Bₚ) (AlgCat.{u} Bₚ) ⋙
      forget₂ (AlgCat.{u} Bₚ) (ModuleCat.{u} Bₚ)
    QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} Bₚ)).map
      (Functor.whiskerRight α forgetAlg)) := by
  apply comparison_of_crystalline_factorization F D hF hD α
  exact crystalline_coface_factorization F D hF hD α hα
    (fun a => (cechAlexander_complete_flat F hF a).2)

/-- Agreement on the unraised polynomial variables controls maps out of the completed
diagonal whenever the coefficient denominators remain regular in the target. -/
private theorem diagonal_ext (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) {T : Type u} [CommRing T] (J : Ideal T) [IsHausdorff J T]
    {f g : D.algebras.obj a →+* T} (c : A →+* T)
    (hbase : g.comp (diagramBase D a) = c) (hc : (baseIdeal p).map c ≤ J)
    (hreg : ∀ d ∈ N.denoms, IsLeftRegular (c d))
    (hpoly : f.comp (D.polynomialMap hD a) = g.comp (D.polynomialMap hD a)) : f = g := by
  let e := hD.choose a
  let i := algebraMap (E a.len) (Ep a.len)
  let j := e.toRingHom.comp i
  have hb : j.comp (coeff a.len) = diagramBase D a := RingHom.ext (hD.choose_spec.1 a)
  have hgc : (g.comp j).comp (coeff a.len) = c := (RingHom.comp_assoc _ _ _).trans
    ((congrArg g.comp hb).trans hbase)
  have : IsHausdorff (G.I.map c) T := IsHausdorff.of_le ((Ideal.map_mono le_sup_right).trans hc)
  have hE : f.comp j = g.comp j := chart_envelope_ext N X a.len c hgc hpoly hreg
  have hfg : (HE a.len).FG := chart_joint_fg (N := N) (X := X) (p := p) a.len
  have c' : (HE a.len).map (g.comp j) ≤ J := (chart_joint_map (p := p) a.len (g.comp j)).trans_le
    ((congrArg (baseIdeal p).map hgc).trans_le hc)
  have cg : ((HE a.len).map i).map (g.comp e.toRingHom) ≤ J :=
    (Ideal.map_map _ _).trans_le c'
  have cf : ((HE a.len).map i).map (f.comp e.toRingHom) ≤ J :=
    (Ideal.map_map _ _).trans_le (show (HE a.len).map (f.comp j) ≤ J from hE.symm ▸ c')
  have H := AdicCompletion.ringHom_ext hfg (Ideal.map_le_iff_le_comap.mp cf)
    (Ideal.map_le_iff_le_comap.mp cg) hE
  exact RingHom.ext fun x => (congrArg f (e.apply_symm_apply x)).symm.trans
    ((RingHom.congr_fun H (e.symm x)).trans (congrArg g (e.apply_symm_apply x)))

private theorem diagonal_substitution (ρ : R →ₐ[A₀] R') (hρ : ∀ v ∈ X.generators, ρ v ∈ X'.generators)
    (D : MarkedDiagram N X p) (D' : MarkedDiagram N X' p) (hD : D.IsAdamsDiagonal)
    (hD' : D'.IsAdamsDiagonal) (a b : SimplexCategory) (θ : Fin (a.len+1) →o Fin (b.len+1)) :
    let sub := MvPolynomial.rename (R := A) fun i : Fin (a.len+1) × X.generators =>
      (θ i.1, (⟨ρ i.2.val, hρ i.2.val i.2.property⟩ : X'.generators))
    ∃ k : D.algebras.obj a ⟶ D'.algebras.obj b,
      k.hom.toRingHom.comp (D.polynomialMap hD a) = (D'.polynomialMap hD' b).comp sub.toRingHom := by
  intro sub
  let E' := N.envelope (X'.toric b.len) (RingHom.ker (X'.augmentation b.len))
  let T := D'.algebras.obj b
  let c := diagramBase D' b
  let J := (baseIdeal p).map c
  let e := hD.choose a
  let e' := hD'.choose b
  let i' := e'.toRingHom.comp (algebraMap E' _)
  have : IsAdicComplete J T := (diagonal_complete_flat D' hD' b).1
  obtain ⟨s, hs, _⟩ := p_factorial_naturality N X X' ρ hρ a.len b.len θ
  let s' := i'.comp s
  have hs' : s'.comp (algebraMap (P a.len) (E a.len)) = (D'.polynomialMap hD' b).comp sub.toRingHom :=
    (RingHom.comp_assoc _ _ _).trans ((congrArg i'.comp hs.1).trans (RingHom.comp_assoc _ _ _).symm)
  have hc : s'.comp (coeff a.len) = c := RingHom.ext fun x =>
    (RingHom.congr_fun hs' (algebraMap A (P a.len) x)).trans
      ((congrArg (D'.polynomialMap hD' b) (sub.commutes x)).trans (hD'.choose_spec.1 b x))
  have hJ : (HE a.len).map s' ≤ J := by
    exact (chart_joint_map (p := p) a.len s').trans_le (congrArg (baseIdeal p).map hc).le
  let sC : Ep a.len →+* T := AdicCompletion.liftOfComplete s' hJ
  let k := sC.comp e.symm.toRingHom
  have hk : k.comp (D.polynomialMap hD a) = (D'.polynomialMap hD' b).comp sub.toRingHom := by
    apply RingHom.ext
    intro x
    exact (congrArg sC (e.symm_apply_apply _)).trans
      ((AdicCompletion.liftOfComplete_algebraMap s' hJ _).trans (RingHom.congr_fun hs' x))
  have hb : (k.comp (algebraMap Bₚ (D.algebras.obj a))).comp (algebraMap A Bₚ) = c := by
    apply RingHom.ext
    intro x
    exact (congrArg k (hD.choose_spec.1 a x).symm).trans
      ((RingHom.congr_fun hk (algebraMap A (P a.len) x)).trans
        ((congrArg (D'.polynomialMap hD' b) (sub.commutes x)).trans (hD'.choose_spec.1 b x)))
  have hB : k.comp (algebraMap Bₚ (D.algebras.obj a)) = algebraMap Bₚ T :=
    completedBase_hom_ext p (J := J) le_rfl hb rfl
  let kA : D.algebras.obj a →ₐ[Bₚ] T := { k with commutes' := RingHom.congr_fun hB }
  exact ⟨CommAlgCat.ofHom kA, hk⟩

private theorem phi_denoms_regular (N : Normalization G) (p : Nat.Primes) :
    N.denoms ≤ (nonZeroDivisors A).comap (G.phi p).toMonoidHom := by
  have : IsAdicComplete G.I A := N.complete
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : Module.Flat A G.I := normalization_ideal_flat N
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨z, hz, rfl⟩
    change G.phi p (z : A) ∈ nonZeroDivisors A
    rw [map_intCast]
    exact denoms_regular N ((le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom A).toMonoidHom ≤ N.denoms) ⟨_, hz, rfl⟩)
  · rintro _ ⟨⟨l,j⟩, rfl⟩
    have step (q : Nat.Primes) {x : A} (hx : x - (l.val : A) ∈ G.I) :
        G.phi q x - (l.val : A) ∈ G.I := by
      rw [← map_natCast (G.phi q) l.val, ← map_sub]
      exact Ideal.map_le_iff_le_comap.mp (N.adams_I q.val q.property.ne_zero) hx
    have hj : N.denom l j - (l.val : A) ∈ G.I := by
      induction j with
      | zero => exact Ideal.Quotient.eq.mp ((N.residue l).trans (map_natCast _ _).symm)
      | succ j ih => simpa only [Normalization.denom, Function.iterate_succ_apply'] using step l (x := N.denom l j) ih
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply isLeftRegular_iff_isRegular.mp
    apply (TauCeti.IsDerivedComplete.of_isAdicComplete (I := G.I) (M := A)).isLeftRegular_of_quotient G.locallyPrincipal.fg
    change IsLeftRegular (Ideal.Quotient.mk G.I (G.phi p (N.denom l j)))
    rw [Ideal.Quotient.eq.mpr (step p hj), map_natCast, isLeftRegular_iff_right_eq_zero_of_mul]
    intro x hx
    exact (nsmul_eq_zero_iff_right l.property.ne_zero).mp (by simpa only [nsmul_eq_mul] using hx)

private def diagramFrob (D : MarkedDiagram N X p) (a : SimplexCategory) :
    D.algebras.obj a →+* D.algebras.obj a :=
  @DeltaRing.frobenius p.val (D.algebras.obj a) _ _ (D.point a).delta

private theorem diagramFrob_poly (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) (x : P a.len) :
    diagramFrob D a (D.polynomialMap hD a x) =
      D.polynomialMap hD a ((X.toric a.len).lambda.adams p.val x) := by
  let L := X.toric a.len
  let i := D.polynomialMap hD a
  let := (D.point a).delta
  rw [diagramFrob, DeltaRing.frobenius_apply]
  change i x ^ p.val + p.val * (D.point a).delta.delta (i x) = i (L.lambda.adams p.val x)
  rw [adams_eq_pow_add_delta L.lambda L.special p, map_add, map_pow, map_mul, map_natCast]
  exact congrArg (fun z => i x ^ p.val + p.val * z) (hD.choose_spec.2.1 a x)

private theorem diagramFrob_base (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) (x : A) :
    diagramFrob D a (diagramBase D a x) = diagramBase D a (G.phi p x) := by
  let L := X.toric a.len
  let m : PreLambdaHom G.lambda L.lambda :=
    { toRingHom := algebraMap A (P a.len)
      map_lambda' := fun n y => (L.map_lambda n y).symm }
  exact (congrArg (diagramFrob D a) (hD.choose_spec.1 a x).symm).trans
    ((diagramFrob_poly D hD a _).trans ((congrArg (D.polynomialMap hD a) (m.map_adams p.val x).symm).trans
      ((congrArg (fun z => D.polynomialMap hD a (algebraMap A (P a.len) z))
        (congrFun (G.special.coe_adamsRingHom p.property.ne_zero) x).symm).trans
          (hD.choose_spec.1 a (G.phi p x)))))

private theorem substitution_delta (D : MarkedDiagram N X p) (D' : MarkedDiagram N X' p)
    (hD : D.IsAdamsDiagonal) (hD' : D'.IsAdamsDiagonal) (a b : SimplexCategory)
    (k : D.algebras.obj a ⟶ D'.algebras.obj b)
    (v : Fin (a.len+1) × X.generators → Fin (b.len+1) × X'.generators)
    (hk : ∀ i, k.hom (D.polynomialMap hD a (MvPolynomial.X i)) =
      D'.polynomialMap hD' b (MvPolynomial.X (v i))) :
    ∀ x, k.hom ((D.point a).delta.delta x) = (D'.point b).delta.delta (k.hom x) := by
  let T := D'.algebras.obj b
  let c := diagramBase D' b
  let J := (baseIdeal p).map c
  let := c.toAlgebra
  let := (D.point a).delta
  let := (D'.point b).delta
  have : IsAdicComplete J T := (diagonal_complete_flat D' hD' b).1
  have : Module.Flat A T := (diagonal_complete_flat D' hD' b).2
  have hreg {x : A} (hx : x ∈ nonZeroDivisors A) : IsLeftRegular (c x) :=
    ((isRegular_iff_mem_nonZeroDivisors.mpr hx).isSMulRegular.of_flat (S := T)).isLeftRegular
  have hpA : (p.val : A) ∈ N.denoms := prime_mem_denoms N p
  have hpT : IsLeftRegular (p.val : T) := by simpa only [map_natCast] using hreg (denoms_regular N hpA)
  apply DeltaRing.IsDeltaMap.map_delta
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius (isLeftRegular_iff_isRegular.mp hpT) k.hom.toRingHom).mpr
  let v₁ := k.hom.toRingHom.comp (diagramFrob D a)
  let v₂ := (diagramFrob D' b).comp k.hom.toRingHom
  have hcoeff (x : A) : v₁ (diagramBase D a x) = v₂ (diagramBase D a x) := by
    exact (congrArg k.hom (diagramFrob_base D hD a x)).trans
      ((k.hom.commutes _).trans ((diagramFrob_base D' hD' b x).symm.trans
        (congrArg (diagramFrob D' b) (k.hom.commutes _).symm)))
  apply diagonal_ext D hD a J (c.comp (G.phi p))
  · exact RingHom.ext fun x => (congrArg (diagramFrob D' b) (k.hom.commutes _)).trans
      (diagramFrob_base D' hD' b x)
  · rw [← Ideal.map_map]
    apply Ideal.map_mono
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    exact sup_le_sup_left (N.adams_I _ p.property.ne_zero) _
  · exact fun d hd => hreg (phi_denoms_regular N p hd)
  · apply MvPolynomial.ringHom_ext
    · intro x
      exact (congrArg v₁ (hD.choose_spec.1 a x)).trans
        ((hcoeff x).trans (congrArg v₂ (hD.choose_spec.1 a x).symm))
    · intro i
      have h₁ := (diagramFrob_poly D hD a (MvPolynomial.X i)).trans
        ((congrArg (D.polynomialMap hD a) (X.adams _ _ p.property.ne_zero i)).trans (map_pow _ _ _))
      have h₂ := (diagramFrob_poly D' hD' b (MvPolynomial.X (v i))).trans
        ((congrArg (D'.polynomialMap hD' b) (X'.adams _ _ p.property.ne_zero _)).trans (map_pow _ _ _))
      exact (congrArg k.hom h₁).trans ((map_pow k.hom _ _).trans ((congrArg (· ^ p.val) (hk i)).trans
        (h₂.symm.trans (congrArg (diagramFrob D' b) (hk i).symm))))

private theorem adams_pullback_ext (X : Chart G R) {T : Type u} [CommRing T] {f g : Yₚ →+* T}
    (hT : IsAdicComplete (Ideal.span {(p.val : T)}) T)
    (hb : ∀ x : Cₚ, f (algebraMap Cₚ Yₚ x) = g (algebraMap Cₚ Yₚ x))
    (hv : ∀ x ∈ X.generators, f (pullbackCoordinate G R p x) = g (pullbackCoordinate G R p x)) : f = g := by
  let := (completedResidue G p).toAlgebra
  let Z := Cₚ ⊗[A₀] R
  let c := f.comp (algebraMap Cₚ Yₚ)
  let s := f.comp (pullbackCoordinate G R p)
  let t := g.comp (pullbackCoordinate G R p)
  have hcoeff (x : A₀) : pullbackCoordinate G R p (algebraMap A₀ R x) =
      algebraMap Cₚ Yₚ (completedResidue G p x) := by
    let H := Ideal.span {(p.val : Z)}
    let inc := algebraMap Z (AdicCompletion H Z)
    exact (congrArg inc
      ((Algebra.TensorProduct.includeRight (A := Cₚ) (B := R)).commutes x)).trans
      ((congrArg inc (IsScalarTower.algebraMap_apply A₀ Cₚ Z x)).trans
        (IsScalarTower.algebraMap_apply Cₚ Z (AdicCompletion H Z) _).symm)
  have hs : s.comp (algebraMap A₀ R) = c.comp (completedResidue G p) :=
    RingHom.ext fun x => congrArg f (hcoeff x)
  let := (c.comp (completedResidue G p)).toAlgebra
  let sA : R →ₐ[A₀] T := { s with commutes' := RingHom.congr_fun hs }
  let tA : R →ₐ[A₀] T := { t with commutes' := fun x => (congrArg g (hcoeff x)).trans (hb _).symm }
  have hst : sA = tA := AlgHom.ext_of_adjoin_eq_top X.generate hv
  apply (adamsPullback_lift G R p c s hs hT).unique
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun x => (hb x).symm, fun x => (AlgHom.congr_fun hst x).symm⟩

private theorem respects_residue (ρ : R →ₐ[A₀] R') (hρ : ∀ v ∈ X.generators, ρ v ∈ X'.generators)
    (r : Yₚ →ₐ[Cₚ] adamsPullback G R' p)
    (hr : ∀ x, r (pullbackCoordinate G R p x) = pullbackCoordinate G R' p (ρ x))
    (D : MarkedDiagram N X p) (D' : MarkedDiagram N X' p)
    (a : SimplexCategory) (k : D.algebras.obj a ⟶ D'.algebras.obj a)
    (hl : ∀ i, k.hom (D.lift a i) = D'.lift a (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)) :
    ∀ y s, (D.point a).mark y = Ideal.Quotient.mk _ s →
      (D'.point a).mark (r y) = Ideal.Quotient.mk _ (k.hom s) := by
  let S := D.algebras.obj a
  let T := D'.algebras.obj a
  let L := extJ S
  let L' := extJ T
  let _ := (D'.point a).delta
  have hgen : (D'.point a).prism.ideal = Ideal.span {algebraMap Bₚ T (algebraMap A Bₚ (N.d p))} := by
    rw [(D'.point a).ideal_eq, ← N.generates]
    simp only [Ideal.map_span, Set.image_singleton, T]
  have hT : IsAdicComplete (Ideal.span {(p.val : T ⧸ L')}) (T ⧸ L') := by
    have hL : (D'.point a).prism.ideal = L' := (D'.point a).ideal_eq
    rw [← hL]
    exact bounded_prism_quotient_complete p (D'.point a).prism (D'.point a).bounded hgen
  have hmap : L.map k.hom.toRingHom ≤ L' := (Ideal.map_map _ _).trans_le
    (congrArg (fun b : Bₚ →+* T => Ideal.map b Jₚ) k.hom.comp_algebraMap).le
  let q := Ideal.quotientMap L' k.hom.toRingHom (Ideal.map_le_iff_le_comap.mp hmap)
  have eq : q.comp (D.point a).mark = (D'.point a).mark.comp r.toRingHom := by
    apply adams_pullback_ext X hT
    · intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (congrArg q ((D.point a).over b)).trans
        ((congrArg (Ideal.Quotient.mk L') (k.hom.commutes b)).trans
          (((congrArg (D'.point a).mark (r.commutes _)).trans ((D'.point a).over b)).symm))
    · intro x hx
      let i : Fin (a.len+1) × X.generators := (0, ⟨x, hx⟩)
      exact (congrArg q (D.residue a i).symm).trans
        ((congrArg (Ideal.Quotient.mk L') (hl i)).trans ((D'.residue a _).trans
          (congrArg (D'.point a).mark (hr x).symm)))
  intro y s hy
  exact (RingHom.congr_fun eq y).symm.trans (congrArg q hy)

private theorem diagonal_alg_ext (D : MarkedDiagram N X p) (D' : MarkedDiagram N X' p)
    (hD : D.IsAdamsDiagonal) (hD' : D'.IsAdamsDiagonal) (a b : SimplexCategory)
    {f g : D.algebras.obj a ⟶ D'.algebras.obj b}
    (hx : ∀ i, f.hom (D.polynomialMap hD a (MvPolynomial.X i)) =
      g.hom (D.polynomialMap hD a (MvPolynomial.X i))) : f = g := by
  let T := D'.algebras.obj b
  let c := diagramBase D' b
  let J := (baseIdeal p).map c
  let := c.toAlgebra
  have : Module.Flat A T := (diagonal_complete_flat D' hD' b).2
  have : IsAdicComplete J T := (diagonal_complete_flat D' hD' b).1
  have he : f.hom.toRingHom = g.hom.toRingHom := by
    apply diagonal_ext D hD a J c (RingHom.ext fun x => g.hom.commutes _) le_rfl
    · intro d hd
      exact ((isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat (S := T)).isLeftRegular
    · apply MvPolynomial.ringHom_ext _ hx
      intro x
      exact (congrArg f.hom (hD.choose_spec.1 a x)).trans ((f.hom.commutes _).trans
        (((congrArg g.hom (hD.choose_spec.1 a x)).trans (g.hom.commutes _)).symm))
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun he))

end

/-- Paper: Theorem II.3.7.1.2, p. 204. The affine evaluations commute with
restriction and enlargement of generators. On the Adams diagonals the map
is the substitution on the original, unraised polynomial coordinates. -/
theorem evaluation_restriction (ρ : R →ₐ[A₀] R') (hρ : ∀ v ∈ X.generators, ρ v ∈ X'.generators)
    (F D : MarkedDiagram N X p) (F' D' : MarkedDiagram N X' p)
    (hF : F.IsCechAlexander) (hD : D.IsAdamsDiagonal)
    (hF' : F'.IsCechAlexander) (hD' : D'.IsAdamsDiagonal)
    (α : F.algebras ⟶ D.algebras) (hα : IsEvaluation (F := F) (D := D) α)
    (β : F'.algebras ⟶ D'.algebras) (hβ : IsEvaluation (F := F') (D := D') β) :
    ∃ (r : Yₚ →ₐ[Cₚ] adamsPullback G R' p)
      (f : F.algebras ⟶ F'.algebras) (d : D.algebras ⟶ D'.algebras),
      (∀ x : R, r (pullbackCoordinate G R p x) = pullbackCoordinate G R' p (ρ x)) ∧
      Restricts ρ hρ r F F' f ∧ Restricts ρ hρ r D D' d ∧
      (∀ (a : SimplexCategory) (i : Fin (a.len+1) × X.generators),
        let i' : Fin (a.len+1) × X'.generators := (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)
        (d.app a).hom (D.polynomialMap hD a (MvPolynomial.X i)) =
          D'.polynomialMap hD' a (MvPolynomial.X i')) ∧
      α ≫ d = f ≫ β := by
  obtain ⟨r, hr⟩ := pullback_restriction (p := p) ρ
  let idx (a : SimplexCategory) (i : Fin (a.len+1) × X.generators) :
      Fin (a.len+1) × X'.generators := (i.1, ⟨ρ i.2.val, hρ i.2.val i.2.property⟩)
  let m (a : SimplexCategory) := diagonal_substitution ρ hρ D D' hD hD' a a (OrderHom.id)
  let k (a : SimplexCategory) := (m a).choose
  have hk (a : SimplexCategory) (i) :
      (k a).hom (D.polynomialMap hD a (MvPolynomial.X i)) =
        D'.polynomialMap hD' a (MvPolynomial.X (idx a i)) :=
    (RingHom.congr_fun (m a).choose_spec (MvPolynomial.X i)).trans
      (congrArg (D'.polynomialMap hD' a) (MvPolynomial.rename_X _ _))
  let d : D.algebras ⟶ D'.algebras :=
    { app := k
      naturality := by
        intro a b θ
        apply diagonal_alg_ext D D' hD hD' a b
        intro i
        exact (congrArg (k b).hom (hD.choose_spec.2.2.2.2 θ i)).trans
          ((hk b _).trans (((congrArg (D'.algebras.map θ).hom (hk a i)).trans
            (hD'.choose_spec.2.2.2.2 θ (idx a i))).symm)) }
  have hl (a : SimplexCategory) (i) : (k a).hom (D.lift a i) = D'.lift a (idx a i) := by
    have hp (D₀ : MarkedDiagram N X p) (u : D₀.IsAdamsDiagonal) :
        D₀.lift a i = D₀.polynomialMap u a (MvPolynomial.X i) ^ p.val :=
      (u.choose_spec.2.2.2.1 a i).trans ((D₀.polynomialMap u a).map_pow _ _)
    exact (congrArg (k a).hom (hp D hD)).trans (((k a).hom.map_pow _ _).trans
      ((congrArg (· ^ p.val) (hk a i)).trans (((hD'.choose_spec.2.2.2.1 a (idx a i)).trans
        ((D'.polynomialMap hD' a).map_pow _ _)).symm)))
  have hd : Restricts ρ hρ r D D' d := fun a =>
    ⟨substitution_delta D D' hD hD' a a (k a) (idx a) (hk a),
      respects_residue ρ hρ r hr D D' a (k a) (hl a), hl a⟩
  obtain ⟨f, hf, he⟩ := cech_restriction ρ hρ r hr F D F' D' hF α hα β hβ d hd
  exact ⟨r, f, d, hr, hf, hd, hk, he⟩

end Restriction

section Resolutions

variable (N X p)

-- Use the same local equations as cechAlexander_complete_flat, retaining
-- the universal object itself before any transport to a given diagram.
private theorem resolution_source_degree (a : SimplexCategory) :
    ∃ (S : CommAlgCat.{u} Bₚ) (Q : Marking (R := R) N p S)
      (x : Fin (a.len + 1) × X.generators → S),
      (∀ i, Ideal.Quotient.mk _ (x i) = Q.mark (pullbackCoordinate G R p i.2.val)) ∧
      ∀ (T : CommAlgCat.{u} Bₚ) (M : Marking (R := R) N p T)
        (t : Fin (a.len + 1) × X.generators → T),
        (∀ i, Ideal.Quotient.mk _ (t i) = M.mark (pullbackCoordinate G R p i.2.val)) →
        ∃! f : S ⟶ T, Q.Preserves N p M f ∧ ∀ i, f.hom (x i) = t i := by
  let B := Bₚ
  let := (completedBase_delta N p).choose
  let := (completedResidue G p).toAlgebra
  let d := algebraMap A (CompletedBase G p) (N.d p)
  let V := Fin (a.len + 1) × X.generators
  let v := fun i : V => i.2.val
  let ε := adamsTwistedPresentation G R p v
  obtain ⟨hsurj, m, _, g, _, _, hsep, hker⟩ :=
    adamsTwistedPresentation_simplicial_exists G R N p X.generators X.generate a.len
  let gAll := withOrientation d (simplicialEquations g a.len)
  have hd : MvPolynomial.C d ∈ RingHom.ker ε :=
    hsep.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hs := X.smooth
  let J := Ideal.map (algebraMap A B) (G.J p)
  have ht : Algebra.Smooth (B ⧸ J) ((B ⧸ J) ⊗[A ⧸ G.I] R) :=
    adamsPullback_uncompleted_smooth G R p
  have charts := exists_sourceRegularChart (smooth := ht) d
    (completedCartierIdeal_eq_span N p) ε hsurj (adamsTwistedPresentation_C G R p v)
  have hlocal := normalizedSourceJets_flatAt_of_charts N p gAll
    (completedBase_delta N p).choose_spec (RingHom.ker ε) hker hd (by
      intro r hr hle _
      obtain ⟨k, h, _, he, hreg⟩ := charts r hle
      exact ⟨k, h, he.symm, hreg⟩)
  have step := sec5_degreewise_marking_of_flatAt N X p a.len gAll hker
  refine ⟨_, (step ?_).2.2.2⟩
  intro q hq hp hqd
  refine (hlocal q (sup_le ?_ ?_)).1
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← map_natCast (algebraMap B _)]
    exact hp
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hqd

private theorem resolution_source : ∃ F : MarkedDiagram N X p, F.IsCechAlexander := by
  choose S Q x hx hu using resolution_source_degree N X p
  have step {a b : SimplexCategory} (θ : a ⟶ b) :=
    hu a (S b) (Q b) (fun i => x b (θ.toOrderHom i.1, i.2))
      (fun i => hx b (θ.toOrderHom i.1, i.2))
  let k {a b : SimplexCategory} (θ : a ⟶ b) := (step θ).exists.choose
  have hk {a b : SimplexCategory} (θ : a ⟶ b) :
      (Q a).Preserves N p (Q b) (k θ) ∧ ∀ i, (k θ).hom (x a i) =
        x b (θ.toOrderHom i.1, i.2) := (step θ).exists.choose_spec
  let F : CosimplicialObject (CommAlgCat.{u} Bₚ) :=
    { obj := S
      map := k
      map_id := fun a => (step (𝟙 a)).unique (hk _) ⟨⟨fun _ => rfl, fun _ _ h => h⟩, fun _ => rfl⟩
      map_comp := by
        intro a b c θ φ
        apply (step (θ ≫ φ)).unique (hk _)
        refine ⟨preserves_comp (hk θ).1 (hk φ).1, fun i => ?_⟩
        rw [CommAlgCat.hom_comp, AlgHom.comp_apply, (hk θ).2, (hk φ).2]
        rfl }
  exact ⟨⟨F, Q, fun θ => (hk θ).1, x, hx, fun θ => (hk θ).2⟩, hu⟩

end Resolutions

section AdamsResolution

open scoped nonZeroDivisors
variable (N X p)
local notation "polyE" => fun n : ℕ =>
  RingHom.comp (algebraMap (E n) (Ep n)) (algebraMap (P n) (E n))
local notation "baseE" => fun n : ℕ => RingHom.comp (algebraMap (E n) (Ep n)) (coeff n)
local notation "jointE" => fun n : ℕ => Ideal.map (baseE n) (baseIdeal p)

private theorem resolution_complete (n : ℕ) : IsAdicComplete (jointE n) (Ep n) := by
  have hfg : (HE n).FG := chart_joint_fg (N := N) (X := X) (p := p) n
  have he : (HE n).map (algebraMap (E n) (Ep n)) = jointE n :=
    chart_joint_map (p := p) n _
  exact he ▸ (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)

private theorem resolution_regular (n : ℕ) {d : A} (hd : d ∈ nonZeroDivisors A) :
    IsLeftRegular (baseE n d) := by
  let := (baseE n).toAlgebra
  have : Module.Flat A (Ep n) := chart_p_model_flat N X p n
  exact ((isRegular_iff_mem_nonZeroDivisors.mpr hd).isSMulRegular.of_flat (S := Ep n)).isLeftRegular

private theorem resolution_ext (n : ℕ) {T : Type u} [CommRing T] (J : Ideal T) [IsHausdorff J T]
    {f g : Ep n →+* T} (c : A →+* T) (hg : g.comp (baseE n) = c)
    (hc : (baseIdeal p).map c ≤ J) (hreg : ∀ d ∈ N.denoms, IsLeftRegular (c d))
    (hpoly : f.comp (polyE n) = g.comp (polyE n)) : f = g := by
  let i := algebraMap (E n) (Ep n)
  have : IsHausdorff (G.I.map c) T := IsHausdorff.of_le ((Ideal.map_mono le_sup_right).trans hc)
  have he : f.comp i = g.comp i := chart_envelope_ext N X n c hg hpoly hreg
  have hfg : (HE n).FG := chart_joint_fg (N := N) (X := X) (p := p) n
  have hJ : (HE n).map (g.comp i) ≤ J := (chart_joint_map (p := p) n _).trans_le
    ((congrArg (baseIdeal p).map hg).trans_le hc)
  refine AdicCompletion.ringHom_ext (J := J) hfg ?_ ?_ he
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
      ((congrArg (HE n).map he).trans_le hJ))
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le hJ)

-- Flatness is already known for these charts. A regular list need only exist
-- locally, so take δ from the completed one-prime fraction algebra.
private theorem resolution_delta (n : ℕ) :
    ∃ δ : DeltaRing p.val (Ep n), ∀ x : P n,
      δ.delta (polyE n x) = polyE n (canonicalDelta (X.toric n).lambda p x) := by
  have : IsAdicComplete (jointE n) (Ep n) := resolution_complete N X p n
  apply completedEnvelope_delta N (X.toric n) (K n) p
  · rintro _ ⟨d, hd, rfl⟩
    exact isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp
      ((isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat
        (S := P n)).isLeftRegular)
  · have he : ((baseIdeal p).map (algebraMap A (P n))).map (polyE n) = jointE n :=
      Ideal.map_map _ _
    exact he.symm ▸ resolution_complete N X p n
  · intro f hf
    exact resolution_ext N X p n (jointE n) (baseE n) rfl le_rfl
      (fun _ hd => resolution_regular N X p n (denoms_regular N hd)) hf

private theorem resolution_base (n : ℕ) :
    ∃! b : Bₚ →+* Ep n, b.comp (algebraMap A Bₚ) = baseE n := by
  let e := completedBaseEquiv G p
  have : IsAdicComplete (jointE n) (Ep n) := resolution_complete N X p n
  have h : (baseIdeal p).map (baseE n) ≤ jointE n := le_rfl
  let l := AdicCompletion.liftOfComplete (baseE n) h
  refine ⟨l.comp e.toRingHom, RingHom.ext fun x => ?_, fun b hb => ?_⟩
  · exact (congrArg l (e.commutes x)).trans (AdicCompletion.liftOfComplete_algebraMap _ h x)
  · exact completedBase_hom_ext p h hb (RingHom.ext fun x =>
      (congrArg l (e.commutes x)).trans (AdicCompletion.liftOfComplete_algebraMap _ h x))

include N in
private theorem resolution_phi_le :
    (baseIdeal p).map (G.phi p) ≤ baseIdeal p := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  exact sup_le_sup_left (N.adams_I _ p.property.ne_zero) _

private theorem resolution_base_delta {T : Type u} [CommRing T] [DeltaRing p.val T]
    (c : A →+* T) (b : Bₚ →+* T) (hb : b.comp (algebraMap A Bₚ) = c)
    (hc : IsAdicComplete ((baseIdeal p).map c) T) (hp : IsRegular (p.val : T))
    (hφ : c.comp (G.phi p) = (DeltaRing.frobenius p.val T).comp c) (x : Bₚ) :
    DeltaRing.delta p.val (b x) = b ((completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p x))) := by
  let := (completedBase_delta N p).choose
  have hB (a : A) : DeltaRing.frobenius p.val Bₚ (algebraMap A Bₚ a) =
      algebraMap A Bₚ (G.phi p a) := by
    have hd : DeltaRing.delta p.val (algebraMap A Bₚ a) =
        algebraMap A Bₚ (canonicalDelta G.lambda p a) := by
      rw [show DeltaRing.delta p.val (algebraMap A Bₚ a) = _ from
        (completedBase_delta N p).choose_spec _, (completedBaseEquiv G p).commutes,
        G.completedDeltaRing_apply, (completedBaseEquiv G p).symm.commutes]
    rw [DeltaRing.frobenius_apply, hd, GlobalPrism.phi, G.special.coe_adamsRingHom,
      adams_eq_pow_add_delta G.lambda G.special p, map_add, map_mul, map_natCast, map_pow]
  have hδ : DeltaRing.IsDeltaMap p.val b := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius hp b).mpr
    apply completedBase_hom_ext p (J := (baseIdeal p).map c) (f := c.comp (G.phi p))
    · rw [← Ideal.map_map]
      exact Ideal.map_mono (resolution_phi_le N p)
    · exact RingHom.ext fun a => (congrArg b (hB a)).trans (RingHom.congr_fun hb _)
    · rw [RingHom.comp_assoc, hb, hφ]
  exact (hδ.map_delta x).symm.trans (congrArg b ((completedBase_delta N p).choose_spec x))

private theorem resolution_augmentation (n : ℕ) : Function.Surjective (X.augmentation n) := by
  let v := fun i : Fin (n+1) × X.generators => i.2.val
  have hrange : Set.range v = (X.generators : Set R) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2.property, fun hx => ⟨(0, ⟨x, hx⟩), rfl⟩⟩
  have hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v) :=
    (aeval_surjective_iff_adjoin_range_eq_top v).mpr (hrange.symm ▸ X.generate)
  intro y
  obtain ⟨z, rfl⟩ := hv y
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective z
  exact ⟨f, (MvPolynomial.eval₂Hom_map_hom _ v (algebraMap A₀ R) f).symm⟩

private theorem resolution_frob (n : ℕ) [δ : DeltaRing p.val (Ep n)]
    (hδ : ∀ x : P n, δ.delta (polyE n x) = polyE n (canonicalDelta (X.toric n).lambda p x)) :
    (baseE n).comp (G.phi p) = (DeltaRing.frobenius p.val (Ep n)).comp (baseE n) := by
  let L := X.toric n
  let m : PreLambdaHom G.lambda L.lambda :=
    { toRingHom := algebraMap A (P n)
      map_lambda' := fun k y => (L.map_lambda k y).symm }
  apply RingHom.ext
  intro x
  have h : algebraMap A (P n) (G.phi p x) = L.lambda.adams p.val (algebraMap A (P n) x) := by
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom]
    exact m.map_adams _ _
  refine (congrArg (polyE n) h).trans ?_
  rw [adams_eq_pow_add_delta L.lambda L.special p, map_add, map_pow, map_mul, map_natCast]
  symm
  exact (DeltaRing.frobenius_apply (p := p.val) (baseE n x)).trans (congrArg
    (fun z => baseE n x ^ p.val + p.val * z) (hδ _))

-- Descend the Adams formula through the surjective augmentation. This is
-- the residue argument of presentation_mark without a global equation list.
private theorem resolution_residue (n : ℕ) (b : Bₚ →+* Ep n)
    (hb : b.comp (algebraMap A Bₚ) = baseE n)
    (hc : IsAdicComplete (Ideal.span {(p.val : Ep n ⧸ Ideal.map b Jₚ)}) (Ep n ⧸ Ideal.map b Jₚ)) :
    ∃ μ : Yₚ →+* Ep n ⧸ Ideal.map b Jₚ,
      (∀ x : Bₚ, μ (algebraMap Cₚ Yₚ (Ideal.Quotient.mk Jₚ x)) =
        Ideal.Quotient.mk _ (b x)) ∧
      ∀ f : P n, μ (pullbackCoordinate G R p (X.augmentation n f)) =
        Ideal.Quotient.mk _ (polyE n ((X.toric n).special.adamsRingHom p.property.ne_zero f)) := by
  let L := X.toric n
  let J := Ideal.map b Jₚ
  let π := Ideal.Quotient.mk J
  let c := Ideal.quotientMap J b Ideal.le_comap_map
  let ψ := L.special.adamsRingHom p.property.ne_zero
  let f := π.comp ((polyE n).comp ψ)
  have hf (x : P n) (hx : x ∈ K n) : f x = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hJ : J = Ideal.span {baseE n (N.d p)} := by
      dsimp only [J]
      rw [completedCartierIdeal_eq_span N p, Ideal.map_span, Set.image_singleton,
        ← RingHom.comp_apply, hb]
    rw [hJ, Ideal.mem_span_singleton]
    exact map_dvd ((algebraMap (E n) (Ep n)).comp (N.toEnvelope L (K n)).toRingHom)
      (fraction_adams_dvd N L (K n) p x hx)
  have onto := resolution_augmentation X n
  let r := (Ideal.Quotient.lift (K n) f hf).comp
    ((X.augmentation n).quotientKerEquivOfSurjective onto).symm.toRingHom
  have hrP (x : P n) : r (X.augmentation n x) = π (polyE n (ψ x)) :=
    (congrArg (Ideal.Quotient.lift (K n) f hf)
      (RingHom.quotientKerEquivOfSurjective_symm_apply onto x)).trans
        (Ideal.Quotient.lift_mk _ _ _)
  have hr : r.comp (algebraMap A₀ R) = c.comp (completedResidue G p) := by
    apply RingHom.ext
    intro x
    obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective x
    let m : PreLambdaHom G.lambda L.lambda :=
      { toRingHom := algebraMap A (P n)
        map_lambda' := fun i a => (L.map_lambda i a).symm }
    have hψ : ψ (algebraMap A (P n) k) = algebraMap A (P n) (G.phi p k) := by
      simp only [ψ, GlobalPrism.phi, PreLambdaStructure.IsSpecial.coe_adamsRingHom]
      exact (m.map_adams p.val k).symm
    have he : X.augmentation n (algebraMap A (P n) k) =
        algebraMap A₀ R (Ideal.Quotient.mk G.I k) := MvPolynomial.eval₂Hom_C _ _ _
    change r (algebraMap A₀ R (Ideal.Quotient.mk G.I k)) = c (completedResidue G p (Ideal.Quotient.mk G.I k))
    rw [← he, hrP, hψ, completedResidue_mk]
    exact congrArg π (RingHom.congr_fun hb _).symm
  obtain ⟨μ, hμ, _⟩ := adamsPullback_lift G R p c r hr hc
  exact ⟨μ, fun x => hμ.1 (Ideal.Quotient.mk Jₚ x), fun x => (hμ.2 _).trans (hrP x)⟩

local notation "baseMapE" => fun n : ℕ => Exists.choose (ExistsUnique.exists (resolution_base N X p n))
@[instance_reducible] private def resolutionAlgebra (n : ℕ) : Algebra Bₚ (Ep n) := (baseMapE n).toAlgebra
attribute [local instance] resolutionAlgebra

local notation "objE" => fun n : ℕ =>
  CommAlgCat.of Bₚ (Ep n)

private theorem resolution_p_regular (n : ℕ) : IsRegular (p.val : Ep n) := by
  apply isLeftRegular_iff_isRegular.mp
  simpa only [map_natCast] using
    resolution_regular N X p n (denoms_regular N (prime_mem_denoms N p))

private theorem resolution_point (n : ℕ) :
    ∃ Q : Marking (R := R) N p (objE n),
      (∀ x : P n, Q.delta.delta (polyE n x) = polyE n (canonicalDelta (X.toric n).lambda p x)) ∧
      ∀ x : P n, Q.mark (pullbackCoordinate G R p (X.augmentation n x)) =
        Ideal.Quotient.mk _ (polyE n ((X.toric n).special.adamsRingHom p.property.ne_zero x)) := by
  let b := baseMapE n
  have hb : b.comp (algebraMap A Bₚ) = baseE n := (resolution_base N X p n).exists.choose_spec
  have hc := resolution_complete N X p n
  obtain ⟨δ, hδ⟩ := resolution_delta N X p n
  let := δ
  have hφ := resolution_frob N X p n hδ
  obtain ⟨Q, hq, hi⟩ := resolution_prism_of_flat_complete N p (baseE n)
    (chart_p_model_flat N X p n) hc hφ
  have hJ : Q.ideal = Ideal.map b Jₚ := hi.trans
    ((congrArg (G.J p).map hb.symm).trans (Ideal.map_map _ _).symm)
  have hgen : Q.ideal = Ideal.span {b (algebraMap A Bₚ (N.d p))} := by
    rw [hJ, completedCartierIdeal_eq_span N p, Ideal.map_span, Set.image_singleton]
  obtain ⟨μ, hμ, hm⟩ := resolution_residue N X p n b hb
    (hJ ▸ bounded_prism_quotient_complete p Q hq hgen)
  exact ⟨⟨δ, Q, hq, hJ, resolution_base_delta N p (baseE n) b hb hc
    (resolution_p_regular N X p n) hφ, μ, hμ⟩, hδ, hm⟩

-- Extend substitution on the original polynomial variables first. The
-- designated lifts are their p-th powers, which need not generate the algebra.
private theorem resolution_substitution {a b : SimplexCategory} (θ : a ⟶ b) :
    let sub := MvPolynomial.rename (R := A) fun i : Fin (a.len+1) × X.generators =>
      (θ.toOrderHom i.1, i.2)
    ∃ k : objE a.len ⟶ objE b.len,
      k.hom.toRingHom.comp (polyE a.len) = (polyE b.len).comp sub.toRingHom := by
  intro sub
  obtain ⟨s, hs, _⟩ := p_factorial_naturality N X X (AlgHom.id A₀ R)
    (fun _ hx => hx) a.len b.len θ.toOrderHom
  let i := algebraMap (E b.len) (Ep b.len)
  let t := i.comp s
  have ht : t.comp (algebraMap (P a.len) (E a.len)) = (polyE b.len).comp sub.toRingHom :=
    (RingHom.comp_assoc _ _ _).trans ((congrArg i.comp hs.1).trans (RingHom.comp_assoc _ _ _).symm)
  have hA : t.comp (coeff a.len) = baseE b.len := RingHom.ext fun x =>
    (RingHom.congr_fun ht (algebraMap A (P a.len) x)).trans (congrArg (polyE b.len) (sub.commutes x))
  have : IsAdicComplete (jointE b.len) (Ep b.len) := resolution_complete N X p b.len
  have hJ : (HE a.len).map t ≤ jointE b.len :=
    (chart_joint_map (p := p) a.len _).trans_le (congrArg (baseIdeal p).map hA).le
  let k := AdicCompletion.liftOfComplete t hJ
  have hk : k.comp (polyE a.len) = (polyE b.len).comp sub.toRingHom :=
    RingHom.ext fun x => (AdicCompletion.liftOfComplete_algebraMap t hJ _).trans
      (RingHom.congr_fun ht x)
  have hb : k.comp (baseMapE a.len) = baseMapE b.len := by
    apply (resolution_base N X p b.len).unique _ (resolution_base N X p b.len).exists.choose_spec
    rw [RingHom.comp_assoc, (resolution_base N X p a.len).exists.choose_spec]
    exact RingHom.ext fun x => (RingHom.congr_fun hk (algebraMap A (P a.len) x)).trans
      (congrArg (polyE b.len) (sub.commutes x))
  let kA : objE a.len →ₐ[Bₚ] objE b.len := { k with commutes' := RingHom.congr_fun hb }
  exact ⟨CommAlgCat.ofHom kA, hk⟩

private theorem resolution_alg_ext (m n : ℕ) {f g : objE m ⟶ objE n}
    (hx : ∀ i, f.hom (polyE m (MvPolynomial.X i)) = g.hom (polyE m (MvPolynomial.X i))) :
    f = g := by
  have hc := resolution_complete N X p n
  have h (k : objE m ⟶ objE n) : k.hom.toRingHom.comp (baseE m) = baseE n := by
    have hb : k.hom.toRingHom.comp (baseMapE m) = baseMapE n := k.hom.comp_algebraMap
    exact (congrArg k.hom.toRingHom.comp (resolution_base N X p m).exists.choose_spec.symm).trans
      ((RingHom.comp_assoc _ _ _).symm.trans ((congrArg
        (fun u => RingHom.comp u (algebraMap A Bₚ)) hb).trans
          (resolution_base N X p n).exists.choose_spec))
  have he : f.hom.toRingHom = g.hom.toRingHom := by
    apply resolution_ext N X p m (jointE n) (baseE n) (h g) le_rfl
      (fun _ hd => resolution_regular N X p n (denoms_regular N hd))
    exact MvPolynomial.ringHom_ext (RingHom.congr_fun ((h f).trans (h g).symm)) hx
  exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun he))

local notation "pointE" => fun n : ℕ => Exists.choose (resolution_point N X p n)
local notation "ψE" => fun n : ℕ =>
  PreLambdaStructure.IsSpecial.adamsRingHom (LambdaAlgebra.special (X.toric n)) p.property.ne_zero

private theorem resolution_poly_frob (n : ℕ) :
    letI := (pointE n).delta
    (DeltaRing.frobenius p.val (Ep n)).comp (polyE n) = (polyE n).comp (ψE n) := by
  let := (pointE n).delta
  apply RingHom.ext
  intro x
  change DeltaRing.frobenius p.val (Ep n) (polyE n x) =
    polyE n ((X.toric n).special.adamsRingHom p.property.ne_zero x)
  rw [DeltaRing.frobenius_apply,
    PreLambdaStructure.IsSpecial.coe_adamsRingHom, adams_eq_pow_add_delta _ (X.toric n).special p,
    map_add, map_pow, map_mul, map_natCast]
  exact congrArg (fun z => polyE n x ^ p.val + p.val * z) ((resolution_point N X p n).choose_spec.1 x)

private theorem resolution_map_delta (m n : ℕ) (k : objE m ⟶ objE n)
    (v : Fin (m+1) × X.generators → Fin (n+1) × X.generators)
    (hk : k.hom.toRingHom.comp (polyE m) = (polyE n).comp (MvPolynomial.rename v).toRingHom) :
    ∀ x, k.hom ((pointE m).delta.delta x) = (pointE n).delta.delta (k.hom x) := by
  let := (pointE m).delta
  let := (pointE n).delta
  have hc := resolution_complete N X p n
  have hb : k.hom.toRingHom.comp (baseE m) = baseE n := RingHom.ext fun x =>
    (RingHom.congr_fun hk (algebraMap A (P m) x)).trans
      (congrArg (polyE n) ((MvPolynomial.rename v).commutes x))
  have hφ := resolution_frob N X p n (resolution_point N X p n).choose_spec.1
  have hr := rename_adams v (X.toric m) (X.toric n) p
    (X.adams m _ p.property.ne_zero) (X.adams n _ p.property.ne_zero)
  apply DeltaRing.IsDeltaMap.map_delta
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius (resolution_p_regular N X p n) k.hom.toRingHom).mpr
  apply resolution_ext N X p m (jointE n) ((baseE n).comp (G.phi p))
  · exact (RingHom.comp_assoc _ _ _).trans
      ((congrArg (DeltaRing.frobenius p.val (Ep n)).comp hb).trans hφ.symm)
  · rw [← Ideal.map_map]
    exact Ideal.map_mono (resolution_phi_le N p)
  · exact fun _ hd => resolution_regular N X p n (phi_denoms_regular N p hd)
  · rw [RingHom.comp_assoc, resolution_poly_frob, ← RingHom.comp_assoc, hk,
      RingHom.comp_assoc, hr, ← RingHom.comp_assoc, ← resolution_poly_frob, RingHom.comp_assoc]
    exact congrArg (DeltaRing.frobenius p.val (Ep n)).comp hk.symm

private theorem resolution_lift_residue (n : ℕ) (i : Fin (n+1) × X.generators) :
    Ideal.Quotient.mk (extJ (objE n)) (polyE n ((MvPolynomial.X i) ^ p.val)) =
      (pointE n).mark (pullbackCoordinate G R p i.2.val) := by
  have h := (resolution_point N X p n).choose_spec.2 (MvPolynomial.X i)
  have hx : X.augmentation n (MvPolynomial.X i) = i.2.val :=
    MvPolynomial.eval₂Hom_X' _ (fun t : Fin (n+1) × X.generators => t.2.val) i
  have hψ : ψE n (MvPolynomial.X i) = (MvPolynomial.X i : P n) ^ p.val :=
    (congrFun ((X.toric n).special.coe_adamsRingHom p.property.ne_zero) _).trans
      (X.adams n _ p.property.ne_zero i)
  exact (congrArg (Ideal.Quotient.mk _) (congrArg (polyE n) hψ.symm)).trans
    (h.symm.trans (congrArg (pointE n).mark (congrArg (pullbackCoordinate G R p) hx)))

private theorem resolution_marked_map {S T : CommAlgCat.{u} Bₚ}
    (Q : Marking (R := R) N p S) (Q' : Marking (R := R) N p T) (k : S ⟶ T)
    (hd : ∀ x, k.hom (Q.delta.delta x) = Q'.delta.delta (k.hom x))
    (hl : ∀ x ∈ X.generators, ∃ s : S, Q.mark (pullbackCoordinate G R p x) =
      Ideal.Quotient.mk _ s ∧ Q'.mark (pullbackCoordinate G R p x) =
        Ideal.Quotient.mk _ (k.hom s)) :
    Q.Preserves N p Q' k := by
  let := Q'.delta
  have hgen : Q'.prism.ideal = Ideal.span {algebraMap Bₚ T (algebraMap A Bₚ (N.d p))} := by
    rw [Q'.ideal_eq, completedCartierIdeal_eq_span N p, Ideal.map_span, Set.image_singleton]
  have hc : IsAdicComplete (Ideal.span {(p.val : T ⧸ extJ T)}) (T ⧸ extJ T) := by
    rw [← Q'.ideal_eq]
    exact bounded_prism_quotient_complete p Q'.prism Q'.bounded hgen
  have hmap : (extJ S).map k.hom.toRingHom ≤ extJ T := (Ideal.map_map _ _).trans_le
    (congrArg (fun b : Bₚ →+* T => Ideal.map b Jₚ) k.hom.comp_algebraMap).le
  let q := Ideal.quotientMap (extJ T) k.hom.toRingHom (Ideal.map_le_iff_le_comap.mp hmap)
  have eq : q.comp Q.mark = Q'.mark := by
    apply adams_pullback_ext X hc
    · intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (congrArg q (Q.over b)).trans
        ((congrArg (Ideal.Quotient.mk _) (k.hom.commutes b)).trans (Q'.over b).symm)
    · intro x hx
      obtain ⟨s, hs, ht⟩ := hl x hx
      exact (congrArg q hs).trans ht.symm
  exact ⟨hd, fun y _ hy => (RingHom.congr_fun eq y).symm.trans (congrArg q hy)⟩

private theorem resolution_diagonal : ∃ D : MarkedDiagram N X p, D.IsAdamsDiagonal := by
  let k {a b : SimplexCategory} (θ : a ⟶ b) := (resolution_substitution N X p θ).choose
  have hx {a b : SimplexCategory} (θ : a ⟶ b) (i) :
      (k θ).hom (polyE a.len (MvPolynomial.X i)) =
        polyE b.len (MvPolynomial.X (θ.toOrderHom i.1, i.2)) :=
    (RingHom.congr_fun (resolution_substitution N X p θ).choose_spec (MvPolynomial.X i)).trans
      (congrArg (polyE b.len) (MvPolynomial.rename_X _ _))
  let D : CosimplicialObject (CommAlgCat.{u} Bₚ) :=
    { obj := fun a => objE a.len
      map := k
      map_id := fun a => resolution_alg_ext N X p a.len a.len (hx (𝟙 a))
      map_comp := by
        intro a b c θ φ
        apply resolution_alg_ext N X p a.len c.len
        intro i
        exact (hx (θ ≫ φ) i).trans
          (((congrArg (k φ).hom (hx θ i)).trans (hx φ _)).symm) }
  have hl {a b : SimplexCategory} (θ : a ⟶ b) (i) :
      (k θ).hom (polyE a.len (MvPolynomial.X i ^ p.val)) =
        polyE b.len (MvPolynomial.X (θ.toOrderHom i.1, i.2) ^ p.val) := by
    rw [map_pow, map_pow, hx, map_pow]
  have hd {a b : SimplexCategory} (θ : a ⟶ b) :
      (pointE a.len).Preserves N p (pointE b.len) (k θ) := by
    apply resolution_marked_map N X p _ _ _ (resolution_map_delta N X p a.len b.len
      (k θ) (fun i => (θ.toOrderHom i.1, i.2)) (resolution_substitution N X p θ).choose_spec)
    intro x hx
    let i : Fin (a.len+1) × X.generators := (0, ⟨x, hx⟩)
    refine ⟨_, (resolution_lift_residue N X p a.len i).symm, ?_⟩
    exact (resolution_lift_residue N X p b.len (θ.toOrderHom i.1, i.2)).symm.trans
      (congrArg (Ideal.Quotient.mk _) (hl θ i).symm)
  refine ⟨⟨D, fun a => pointE a.len, fun θ => hd θ,
    fun a i => polyE a.len (MvPolynomial.X i ^ p.val),
    fun a => resolution_lift_residue N X p a.len, fun θ => hl θ⟩, ?_⟩
  exact ⟨fun _ => RingEquiv.refl _, fun a x =>
    (RingHom.congr_fun (resolution_base N X p a.len).exists.choose_spec x).symm,
    fun a => (resolution_point N X p a.len).choose_spec.1,
    fun a => (resolution_point N X p a.len).choose_spec.2, fun _ _ => rfl, fun θ => hx θ⟩

end AdamsResolution

/-- Paper: Theorem II.3.7.1.2, p. 202. Both resolutions exist for every
smooth affine chart over a normalized base, also for locally regular presentations. -/
theorem resolutions_exist (N : Normalization G) (X : Chart G R) (p : Nat.Primes) :
    ∃ F D : MarkedDiagram N X p, F.IsCechAlexander ∧ D.IsAdamsDiagonal := by
  obtain ⟨F, hF⟩ := resolution_source N X p
  obtain ⟨D, hD⟩ := resolution_diagonal N X p
  exact ⟨F, D, hF, hD⟩

-- The descent to the étale site of X in (II.3.7.1.6) also requires identifying
-- the factorial totalization with the derived sections in Lemma II.3.3.3.1.

section

open scoped nonZeroDivisors

/-- With an empty equation list, every fraction comes from the polynomial ring. -/
private theorem empty_fractions_bijective {P₀ R₀ : Type u} [CommRing P₀] [Algebra A P₀]
    [CommRing R₀] [Algebra A R₀] {L : LambdaAlgebra G P₀} (N : Normalization G)
    (U : AdamsPresentation L R₀) (hn : U.equations = []) :
    Function.Bijective (algebraMap P₀ (N.fractions L U.K)) := by
  let S := N.allDenoms P₀
  have : Module.Flat A P₀ := U.flat
  have hs : S ≤ nonZeroDivisors P₀ := by
    rintro _ ⟨d, hd, rfl⟩
    exact isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp
      ((isRegular_iff_mem_nonZeroDivisors.mpr (denoms_regular N hd)).isSMulRegular.of_flat
        (S := P₀)).isLeftRegular)
  have inj := IsLocalization.injective (Localization S) hs
  have hF : N.fractions L U.K ≤ (⊥ : Subalgebra P₀ (Localization S)) := by
    apply Algebra.adjoin_le
    intro y hy
    obtain ⟨p, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    rw [U.primeFractions_equations N p] at hz
    have e : {z | ∃ x ∈ U.equations, ∃ j : ℕ,
        ((N.localizedDelta L p).delta)^[j] (N.fraction L p x) = z} = ∅ := by simp [hn]
    rw [e, Algebra.adjoin_empty] at hz
    obtain ⟨x, rfl⟩ := Algebra.mem_bot.mp hz
    refine Algebra.mem_bot.mpr ⟨x, ?_⟩
    symm
    exact IsLocalization.map_eq (N.primeDenoms_le («P» := P₀) p) x
  refine ⟨fun x y h => inj (congrArg Subtype.val h), fun y => ?_⟩
  obtain ⟨x, hx⟩ := Algebra.mem_bot.mp (hF y.property)
  exact ⟨x, Subtype.ext hx⟩

private theorem completion_residue {B T : Type*} [CommRing B] [CommRing T]
    (J : Ideal B) (f : B →+* T) (h : J ≤ RingHom.ker f) :
    ∃ g : AdicCompletion J B →+* T, g.comp (algebraMap B _) = f := by
  let q := Ideal.Quotient.lift J f (fun _ hx => h hx)
  exact ⟨q.comp (AdicCompletion.evalOneₐ J).toRingHom, RingHom.ext fun x =>
    (congrArg q (RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk J) x)).trans
      (Ideal.Quotient.lift_mk _ _ _)⟩

/-- The two ordinary completions preserve evaluation in any residue ring that kills
(p,I). In degree zero on the line the underlying fractions impose no equations. -/
private theorem empty_diagonal_reduction [Algebra A R] (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (a : SimplexCategory) (U : AdamsPresentation (X.toric a.len) R)
    (hε : U.ε.toRingHom = X.augmentation a.len) (hn : U.equations = [])
    {T : Type u} [CommRing T] (f : P a.len →+* T)
    (hf : (baseIdeal p) ≤ RingHom.ker (f.comp (algebraMap A (P a.len)))) :
    ∃ g : D.algebras.obj a →+* T, g.comp (D.polynomialMap hD a) = f := by
  let L := X.toric a.len
  let F := N.fractions L (K a.len)
  let e : P a.len ≃+* F := RingEquiv.ofBijective (algebraMap (P a.len) F) (by
    have h := empty_fractions_bijective N U hn
    rwa [AdamsPresentation.K, hε] at h)
  let c := f.comp e.symm.toRingHom
  have hc : c.comp (algebraMap (P a.len) F) = f :=
    RingHom.ext fun x => congrArg f (e.symm_apply_apply x)
  have hi : N.fractionIdeal L (K a.len) ≤ RingHom.ker c := by
    rw [Normalization.fractionIdeal, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hc,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact le_sup_right.trans hf
  obtain ⟨b, hb⟩ := completion_residue _ c hi
  let b₀ : E a.len →+* T := b
  have hbP : b₀.comp (algebraMap (P a.len) (E a.len)) = f := by
    let C := AdicCompletion (N.fractionIdeal L (K a.len)) F
    change b.comp (algebraMap (P a.len) C) = f
    rw [IsScalarTower.algebraMap_eq (P a.len) F C, ← RingHom.comp_assoc, hb, hc]
  have hH : HE a.len ≤ RingHom.ker b₀ := by
    change ((baseIdeal p).map (algebraMap A (P a.len))).map (algebraMap (P a.len) (E a.len)) ≤ _
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hbP, Ideal.map_le_iff_le_comap,
      RingHom.comap_ker]
    exact hf
  obtain ⟨k, hk⟩ := completion_residue _ b₀ hH
  refine ⟨k.comp (hD.choose a).symm.toRingHom, RingHom.ext fun x => ?_⟩
  exact (congrArg k ((hD.choose a).symm_apply_apply _)).trans
    ((RingHom.congr_fun hk _).trans (RingHom.congr_fun hbP x))

private theorem line_presentation (X : Chart G (Polynomial (A ⧸ G.I)))
    (hX : X.generators = {Polynomial.X}) :
    ∃ U : AdamsPresentation (X.toric 0) (Polynomial (A ⧸ G.I)),
      U.ε.toRingHom = X.augmentation 0 ∧ U.equations = [] := by
  classical
  let v : X.generators := ⟨Polynomial.X, by simp only [hX, Finset.mem_singleton]⟩
  have hv (i : X.generators) : i.val = Polynomial.X := Finset.mem_singleton.mp (hX ▸ i.property)
  let _ : Unique X.generators := ⟨⟨v⟩, fun i => Subtype.ext (hv i)⟩
  let V := Fin (0+1) × X.generators
  let _ : Unique V := ⟨⟨(0,v)⟩, fun i => Prod.ext (Fin.ext (by have := i.1.isLt; omega)) (Subtype.ext (hv i.2))⟩
  let e := MvPolynomial.uniqueAlgEquiv (A ⧸ G.I) V
  let q := MvPolynomial.map (σ := V) (Ideal.Quotient.mk G.I)
  have ha : X.augmentation 0 = e.toRingHom.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [Chart.augmentation, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        q, MvPolynomial.map_C]
      exact (e.commutes _).symm
    · intro i
      simp only [Chart.augmentation, MvPolynomial.eval₂Hom_X', RingHom.comp_apply,
        q, MvPolynomial.map_X]
      change i.2.val = MvPolynomial.eval₂ Polynomial.C (fun _ : V => Polynomial.X) (MvPolynomial.X i)
      rw [MvPolynomial.eval₂_X, hv]
  let ε : MvPolynomial V A →ₐ[A] Polynomial (A ⧸ G.I) :=
    { X.augmentation 0 with commutes' := fun x => MvPolynomial.eval₂Hom_C _ _ _ }
  refine ⟨⟨inferInstance, inferInstance, ε, ?_, [], ?_, ?_⟩, rfl, rfl⟩
  · change Function.Surjective (X.augmentation 0)
    rw [ha]
    exact e.surjective.comp (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  · change RingHom.ker (X.augmentation 0) = _
    rw [ha, RingHom.ker_comp_of_injective _ e.injective, MvPolynomial.ker_map,
      Ideal.mk_ker]
    simp
  · intro p a hp hI fibre inc z hz
    simpa only [List.map_nil] using RingTheory.Sequence.IsRegular.nil (Localization.AtPrime z.asIdeal) (Localization.AtPrime z.asIdeal)

private theorem parameter_square (G : GlobalPrism (PowerSeries ℤ)) (p : Nat.Primes)
    (hI : G.I = Ideal.span {PowerSeries.X}) :
    let H := Ideal.span {(p.val : PowerSeries ℤ)} ⊔ G.I
    AdicCompletion.evalₐ H 2 (completedBaseEquiv G p
      (algebraMap (PowerSeries ℤ) (CompletedBase G p) PowerSeries.X)) ≠ 0 := by
  intro H
  rw [(completedBaseEquiv G p).commutes, show algebraMap (PowerSeries ℤ) (AdicCompletion H (PowerSeries ℤ)) PowerSeries.X =
    AdicCompletion.of H _ PowerSeries.X from rfl, AdicCompletion.evalₐ_of]
  intro hz
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let f := PowerSeries.map (Int.castRingHom (ZMod p.val))
  let X := (PowerSeries.X : PowerSeries (ZMod p.val))
  have hp : (p.val : PowerSeries (ZMod p.val)) = 0 :=
    (map_natCast PowerSeries.C p.val).symm.trans ((congrArg PowerSeries.C (ZMod.natCast_self p.val)).trans (map_zero _))
  have hm : H.map f ≤ Ideal.span {X} := by
    simp only [H, f, hI, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      hp, PowerSeries.map_X, Ideal.span_singleton_zero, bot_sup_eq, X, le_rfl]
  have hx := Ideal.mem_map_of_mem f (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [Ideal.map_pow] at hx
  have hx' : f PowerSeries.X ∈ (Ideal.span {X}) ^ 2 := Ideal.pow_right_mono hm 2 hx
  rw [Ideal.span_singleton_pow] at hx'
  have hd : X ^ 2 ∣ X := Ideal.mem_span_singleton.mp (by simpa only [f, PowerSeries.map_X, X] using hx')
  have hh := PowerSeries.X_pow_dvd_iff.mp hd 1 (by decide)
  exact one_ne_zero (PowerSeries.coeff_one_X.symm.trans hh)

section

local notation "Zq" => PowerSeries ℤ

private theorem residues_from_base {T : Type u} [CommRing T] (f : Bₚ →+* T)
    (hf : Ideal.span {(p.val : A)} ⊔ G.I ≤ RingHom.ker (f.comp (algebraMap A Bₚ))) (b : Bₚ) :
    ∃ a : A, f b = f (algebraMap A Bₚ a) := by
  let H := Ideal.span {(p.val : A)} ⊔ G.I
  let e := completedBaseEquiv G p
  let k := f.comp e.symm.toRingHom
  have he : k.comp (algebraMap A (AdicCompletion H A)) = f.comp (algebraMap A Bₚ) :=
    RingHom.ext fun x => congrArg f (e.symm.commutes x)
  have hk : H.map (algebraMap A (AdicCompletion H A)) ≤ RingHom.ker k := by
    rwa [Ideal.map_le_iff_le_comap, RingHom.comap_ker, he]
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_mem_map_pow H
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) 1 (e b)
  rw [pow_one] at hx
  have hy := sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub] using hk hx)
  exact ⟨x, (congrArg f (e.symm_apply_apply b)).symm.trans (hy.trans (RingHom.congr_fun he x))⟩

private theorem line_detector {G : GlobalPrism Zq} {N : Normalization G}
    {X : Chart G (Polynomial (Zq ⧸ G.I))} (hI : G.I = Ideal.span {PowerSeries.X})
    (D : MarkedDiagram N X p) (hD : D.IsAdamsDiagonal)
    (v : X.generators) (hX : X.generators = {Polynomial.X}) :
    let U := D.algebras.obj ⦋0⦌
    let B := CompletedBase G p
    let J := ((G.J p).map (algebraMap Zq B)).map (algebraMap B U)
    ∃ q : U ⧸ J →+* Polynomial (ZMod p.val),
      (∀ b : B, q (Ideal.Quotient.mk J (algebraMap B U b)) ∈ Set.range Polynomial.C) ∧
      q (Ideal.Quotient.mk J (D.polynomialMap hD ⦋0⦌ (MvPolynomial.X (0,v)))) = Polynomial.X := by
  intro U B J
  let z := (Int.castRingHom (ZMod p.val)).comp PowerSeries.constantCoeff
  let c₀ := Polynomial.C.comp z
  let f := MvPolynomial.eval₂Hom c₀ (fun _ : Fin (0+1) × X.generators =>
    (Polynomial.X : Polynomial (ZMod p.val)))
  have hf : f.comp (algebraMap Zq _) = c₀ := RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ _
  have hp : (p.val : Polynomial (ZMod p.val)) = 0 := CharP.cast_eq_zero _ _
  have h₀ : Ideal.span {(p.val : Zq)} ⊔ G.I ≤ RingHom.ker c₀ := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr
      ((map_natCast c₀ p.val).trans hp))) ?_
    rw [hI, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp only [c₀, z, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]
  obtain ⟨π, hπ, hn⟩ := line_presentation X hX
  obtain ⟨g, hg⟩ := empty_diagonal_reduction D hD ⦋0⦌ π hπ hn f (hf.symm ▸ h₀)
  let b := g.comp (algebraMap B U)
  let c := b.comp (algebraMap Zq B)
  have ha (x : Zq) : c x = Polynomial.C (z x) :=
    (congrArg g (hD.choose_spec.1 ⦋0⦌ x).symm).trans ((RingHom.congr_fun hg _).trans
      (RingHom.congr_fun hf x))
  have hker : Ideal.span {(p.val : Zq)} ⊔ G.I ≤ RingHom.ker c :=
    (RingHom.ext ha : c = c₀) ▸ h₀
  have hd : N.d p ∈ Ideal.span {(p.val : Zq)} ⊔ G.I := by
    have h := Ideal.Quotient.eq.mp ((N.residue p).trans (map_natCast _ _).symm)
    exact sub_add_cancel (N.d p) (p.val : Zq) ▸ add_mem (Ideal.mem_sup_right h)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hJ : J ≤ RingHom.ker g := by
    rw [show J = ((G.J p).map (algebraMap Zq B)).map (algebraMap B U) from rfl,
      Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
      RingHom.comap_ker, ← N.generates, Ideal.span_singleton_le_iff_mem]
    exact hker hd
  let q := Ideal.Quotient.lift J g (fun _ hx => hJ hx)
  refine ⟨q, fun y => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := residues_from_base b hker y
    exact ⟨z x, (hx.trans (ha x)).symm⟩
  · exact (RingHom.congr_fun hg (MvPolynomial.X (0,v))).trans (MvPolynomial.eval₂Hom_X' _ _ _)

end

end

section Cyclotomic

local notation "Zq" => PowerSeries ℤ
local notation "h" => (PowerSeries.X : Zq)
local notation "q" => (1 + h)

/-- Paper: Example II.3.7.1.3, p. 204. The cyclotomic affine line realizes the
hypotheses of both comparisons jointly. Its marked coordinate is nonconstant
in degree zero and its two lifts have equal residue in degree one. The base
parameter has nonzero residue modulo (p,I)², and the fourth factorial has
integral specialization 24. -/
theorem cyclotomic_line_witness (p : Nat.Primes) :
    ∃ (G : GlobalPrism Zq) (N : Normalization G),
      G.I = Ideal.span {h} ∧
      (∀ ℓ, N.d ℓ = QCrys.qInteger q ℓ.val ∧
        ∀ f : Zq, G.phi ℓ f = PowerSeries.subst (q ^ ℓ.val - 1) f) ∧
      AdicCompletion.evalₐ (Ideal.span {(p.val : Zq)} ⊔ G.I) 2
        (completedBaseEquiv G p (algebraMap Zq (CompletedBase G p) h)) ≠ 0 ∧
      PowerSeries.constantCoeff (N.factorialGenerator 4) = 24 ∧
      let R₀ := Polynomial (Zq ⧸ G.I)
      ∃ (X : Chart G R₀) (v : X.generators) (F D : MarkedDiagram N X p)
        (α : F.algebras ⟶ D.algebras),
        letI := (D.point ⦋1⦌).delta
        X.generators = {Polynomial.X} ∧ v.val = Polynomial.X ∧
        (∃ U : AdamsPresentation (X.toric 0) R₀,
          U.ε.toRingHom = X.augmentation 0 ∧ U.equations = []) ∧
        (X.factorialSystem N 0).of 1 ≠ 0 ∧
        F.IsCechAlexander ∧ D.IsAdamsDiagonal ∧ IsEvaluation (F := F) (D := D) α ∧
        Restricts (AlgHom.id _ R₀) (fun _ hv => hv) (AlgHom.id _ _) D D (𝟙 D.algebras) ∧
        Nonempty (CrystallineFibre G R₀ p) ∧
        (D.point ⦋0⦌).mark (pullbackCoordinate G R₀ p v.val) ∉
          Set.range (fun b : CompletedBase G p =>
            Ideal.Quotient.mk _ (algebraMap _ (D.algebras.obj ⦋0⦌) b)) ∧
        (∀ hD : D.IsAdamsDiagonal,
          (D.point ⦋0⦌).mark (pullbackCoordinate G R₀ p v.val) ≠
            Ideal.Quotient.mk _ (D.polynomialMap hD ⦋0⦌ (MvPolynomial.X (0, v)))) ∧
        Ideal.Quotient.mk (D.point ⦋1⦌).prism.ideal (D.lift ⦋1⦌ (0, v)) =
          Ideal.Quotient.mk _ (D.lift ⦋1⦌ (1, v)) := by
  classical
  obtain ⟨G, N, hI, hphi, _, h24, _⟩ := cyclotomic_factorial_witness
  refine ⟨G, N, hI, hphi, parameter_square G p hI, h24, ?_⟩
  intro R₀
  have hs : Algebra.Smooth (Zq ⧸ G.I) R₀ :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv (Zq ⧸ G.I) Unit)
  obtain ⟨X, hX⟩ := chart_exists N hs {Polynomial.X} (by
    simpa only [Finset.coe_singleton] using (Polynomial.adjoin_X (R := Zq ⧸ G.I)))
  let v : X.generators := ⟨Polynomial.X, by simp only [hX, Finset.mem_singleton]⟩
  obtain ⟨F, D, hF, hD⟩ := resolutions_exist N X p
  obtain ⟨α, hα, _⟩ := evaluation_existsUnique F D hF
  obtain ⟨W⟩ := crystallineFibre_exists (R := R₀) N p
  let T := D.algebras.obj ⦋0⦌
  let B := CompletedBase G p
  let J := ((G.J p).map (algebraMap Zq B)).map (algebraMap B T)
  let mark := (D.point ⦋0⦌).mark (pullbackCoordinate G R₀ p v.val)
  have detect (d : D.IsAdamsDiagonal) := line_detector hI D d v hX
  have marked (d : D.IsAdamsDiagonal) :
      mark = Ideal.Quotient.mk J (D.polynomialMap d ⦋0⦌ (MvPolynomial.X (0, v))) ^ p.val := by
    exact (D.residue ⦋0⦌ (0,v)).symm.trans ((congrArg (Ideal.Quotient.mk J)
      (d.choose_spec.2.2.2.1 ⦋0⦌ (0,v))).trans ((congrArg (Ideal.Quotient.mk J)
        ((D.polynomialMap d ⦋0⦌).map_pow _ _)).trans ((Ideal.Quotient.mk J).map_pow _ _)))
  obtain ⟨k, hkc, hkx⟩ := detect hD
  have hmk : k mark = Polynomial.X ^ p.val := (congrArg k (marked hD)).trans
    ((k.map_pow _ _).trans (congrArg (· ^ p.val) hkx))
  have each (d : D.IsAdamsDiagonal) : mark ≠
      Ideal.Quotient.mk J (D.polynomialMap d ⦋0⦌ (MvPolynomial.X (0, v))) := by
    obtain ⟨l, _, hl⟩ := detect d
    intro hy
    have eq := ((congrArg l (marked d)).trans
      ((l.map_pow _ _).trans (congrArg (· ^ p.val) hl))).symm.trans ((congrArg l hy).trans hl)
    have hcoef := congrArg (fun z : Polynomial (ZMod p.val) => z.coeff p.val) eq
    simp only [Polynomial.coeff_X_pow_self, Polynomial.coeff_X, ite_eq_right p.property.ne_one.symm, one_ne_zero] at hcoef
  refine ⟨X, v, F, D, α, hX, rfl, line_presentation X hX, ?_, hF, hD, hα, ?_, ⟨W⟩, ?_, each, ?_⟩
  · let L := N.envelope (X.toric 0) (RingHom.ker (X.augmentation 0))
    let ep := (hD.choose ⦋0⦌).toRingHom.comp (algebraMap L _)
    let f := (k.comp (Ideal.Quotient.mk J)).comp ep
    have hp : (p.val : Polynomial (ZMod p.val)) = 0 := CharP.cast_eq_zero _ _
    let red := Ideal.Quotient.lift (Ideal.span {(p.val : L)}) f (fun _ hx =>
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ((map_natCast f p.val).trans hp))) hx)
    let S := X.factorialSystem N 0
    have hr := (chart_factorial_mod_prime N X p 0).2.injective
    intro he
    have ht : (1 : S.limit) = 0 := (S.of.map_one).symm.trans he
    have hq : (1 : L ⧸ Ideal.span {(p.val : L)}) = 0 := by
      apply hr
      rw [map_one, map_zero]
      exact (map_one (Ideal.Quotient.mk _)).symm.trans
        ((congrArg (Ideal.Quotient.mk _) ht).trans (map_zero _))
    exact one_ne_zero (red.map_one.symm.trans ((congrArg red hq).trans red.map_zero))
  · exact fun _ => ⟨fun _ => rfl, fun _ _ hx => hx, fun _ => rfl⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := hkc b
    have eq := hc.trans ((congrArg k hb).trans hmk)
    have hcoef := congrArg (fun z : Polynomial (ZMod p.val) => z.coeff p.val) eq
    simp only [Polynomial.coeff_C, ite_eq_right p.property.ne_zero, Polynomial.coeff_X_pow_self, zero_ne_one] at hcoef
  · apply Ideal.Quotient.eq.mpr
    rw [(D.point ⦋1⦌).ideal_eq]
    exact Ideal.Quotient.eq.mp ((D.residue ⦋1⦌ (0,v)).trans (D.residue ⦋1⦌ (1,v)).symm)

end Cyclotomic

end Masullo.ADIV.PrimeComparison
