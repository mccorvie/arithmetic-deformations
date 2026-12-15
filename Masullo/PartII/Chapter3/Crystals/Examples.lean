module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.RingTheory.AdjoinRoot
import Masullo.PartII.Chapter3.Crystals.Examples.Helpers
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. The Kummer derivative and the rank-two obstruction on the torus. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct

universe u
section ChartNilKernel
open scoped Pointwise

private theorem chart_residue_map
    {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g]
    (C : DiagonalChart g) (a : ℕ) (N : Normalization G) :
    ∃ π : (C.pdEnvelope a).object →+* Γ(Y, C.U),
      RingHom.ker π = (C.pdEnvelope a).object.ideal ∧
      (π.comp (C.reduction a N)).comp (C.polynomialMap a N) = C.evaluation a := by
  let ι := Fin (a + 1) × C.V
  let b : MvPolynomial ι (A ⧸ G.I) →+* Γ(Y, C.U) :=
    MvPolynomial.eval₂Hom (openScalars g C.U) (fun i => i.2.val)
  let D := C.pdEnvelope a
  obtain ⟨_, q, hq, _, _, hker, _⟩ := dividedPowerEnvelope_factorization
    (botDPRing (A ⧸ G.I)) (B := MvPolynomial ι (A ⧸ G.I))
    (MvPolynomial.C (σ := ι)) (RingHom.ker b) _ D
  refine ⟨b.kerLift.comp q, ?_, ?_⟩
  · exact (RingHom.ker_comp_of_injective q b.kerLift_injective).trans hker
  · have hr : (C.reduction a N).comp (C.polynomialMap a N) =
        D.algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) :=
      (C.reduction_exists a N).exists.choose_spec
    have hpoly : b.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) = C.evaluation a := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply, b, DiagonalChart.evaluation, MvPolynomial.map_C,
          MvPolynomial.eval₂Hom_C]
      · intro i
        simp only [RingHom.comp_apply, b, DiagonalChart.evaluation, MvPolynomial.map_X,
          MvPolynomial.eval₂Hom_X']
    calc
      ((b.kerLift.comp q).comp (C.reduction a N)).comp (C.polynomialMap a N) =
          (b.kerLift.comp q).comp ((C.reduction a N).comp (C.polynomialMap a N)) := rfl
      _ = ((b.kerLift.comp q).comp D.algebraMap.toRingHom).comp
          (MvPolynomial.map (Ideal.Quotient.mk G.I)) := congrArg ((b.kerLift.comp q).comp) hr
      _ = b.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) :=
        congrArg (fun h => (b.kerLift.comp h).comp (MvPolynomial.map (Ideal.Quotient.mk G.I))) hq
      _ = C.evaluation a := hpoly

private theorem chart_augmentation_comp
    {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g]
    (C : DiagonalChart g) (a : ℕ) (N : Normalization G) (m r : ℕ+)
    (π : (C.pdEnvelope a).object →+* Γ(Y, C.U))
    (hπker : RingHom.ker π = (C.pdEnvelope a).object.ideal)
    (hpoly : (π.comp (C.reduction a N)).comp (C.polynomialMap a N) = C.evaluation a)
    (hker : RingHom.ker (C.reduction a N) = G.I.map (algebraMap A (C.envelope a N))) :
    (C.augmentation N a m r).comp (Ideal.Quotient.mk (C.precisionIdeal a N m r)) =
      π.comp (C.reduction a N) := by
  let red := C.reduction a N
  let D := (C.pdEnvelope a).object
  let J := G.I.map (algebraMap A (C.envelope a N))
  let q := Ideal.Quotient.mk (C.precisionIdeal a N m r)
  have hprec : C.precisionIdeal a N m r ≤ RingHom.ker (π.comp red) := by
    apply sup_le
    · have hI : (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ≤ J :=
        Ideal.map_mono (Ideal.pow_le_self m.ne_zero)
      intro y hy
      have hy' : red y = 0 := RingHom.mem_ker.mp (hker.symm ▸ hI hy)
      exact RingHom.mem_ker.mpr ((congrArg π hy').trans (map_zero π))
    · intro y hy
      have hup := C.reduction_upper a N r (Ideal.mem_map_of_mem red hy)
      obtain ⟨z, hz, hez⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hup
      have hle := D.dividedPowers.pdFiltration_antitone r.pos
      rw [DividedPowers.pdFiltration_one] at hle
      rw [RingHom.mem_ker, RingHom.comp_apply, ← hez, smul_eq_mul]
      exact RingHom.mem_ker.mp (hπker ▸ D.ideal.mul_mem_left _ (hle hz))
  let ε := Ideal.Quotient.lift _ (π.comp red) (fun z hz => RingHom.mem_ker.mp (hprec hz))
  have hεcomp : (ε.comp q).comp (C.polynomialMap a N) = C.evaluation a := hpoly
  have hεsurj : Function.Surjective ε := by
    intro y
    obtain ⟨p, hp⟩ := C.generates y
    obtain ⟨p', rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
      Ideal.Quotient.mk_surjective p
    let pp := MvPolynomial.rename (fun v : C.V => ((0 : Fin (a + 1)), v)) p'
    refine ⟨q (C.polynomialMap a N pp), (DFunLike.congr_fun hεcomp pp).trans ?_⟩
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_rename]
    exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I) Subtype.val
      (openScalars g C.U) p').symm.trans hp
  have hε : ε = C.augmentation N a m r :=
    (C.augmentation_exists N a m r).unique ⟨hεsurj, hεcomp⟩
      (C.augmentation_exists N a m r).exists.choose_spec
  exact congrArg (fun h => h.comp q) hε.symm

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. A power in the divided power filtration
lifts into the weighted ideal up to the extended base ideal. -/
private theorem chart_augmentation_has_nil_kernel
    {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g]
    (C : DiagonalChart g) (a : ℕ) (N : Normalization G) (hc : G.IsICrystalline) (m r : ℕ+) :
    ∀ x ∈ RingHom.ker (C.augmentation N a m r), IsNilpotent x := by
  let red := C.reduction a N
  let D := (C.pdEnvelope a).object
  let W := C.weightedIdeal a N r
  let J := G.I.map (algebraMap A (C.envelope a N))
  let q := Ideal.Quotient.mk (C.precisionIdeal a N m r)
  obtain ⟨π, hπker, hpoly⟩ := chart_residue_map C a N
  obtain ⟨e, he⟩ := C.discrete_fibre a N
  have hred : red = e.toRingHom.comp (Ideal.Quotient.mk J) := he.symm
  have hker : RingHom.ker red = J := by
    rw [hred, RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker]
  have hsurj : Function.Surjective red := by
    rw [hred]
    exact e.surjective.comp Ideal.Quotient.mk_surjective
  have hε := chart_augmentation_comp C a N m r π hπker hpoly hker
  obtain ⟨s, _, _, hs⟩ := DiagonalChart.exists_uniform_order N hc r
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  intro hx
  have hz0 : π (red z) = 0 :=
    (DFunLike.congr_fun hε z).symm.trans (RingHom.mem_ker.mp hx)
  have hz : red z ∈ D.ideal := hπker ▸ RingHom.mem_ker.mpr hz0
  have hp : red (z ^ s.val) ∈ W.map red := hs g C a (by
    rw [map_pow, ← D.dividedPowers.factorial_mul_dpow_eq_pow hz]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, D.dividedPowers.dpow_mem_pdFiltration hz, (smul_eq_mul ..)⟩)
  obtain ⟨y, hy, hyz⟩ := (Ideal.mem_map_iff_of_surjective red hsurj).mp hp
  have hzy : z ^ s.val - y ∈ J := by
    rw [← hker, RingHom.mem_ker, map_sub, hyz, sub_self]
  have hW : W ≤ C.precisionIdeal a N m r := le_sup_right
  have hq : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hW hy)
  have hqz : q z ^ s.val = q (z ^ s.val - y) := by rw [map_sub, hq, sub_zero, map_pow]
  have hqpow : q z ^ (s.val * m.val) = 0 := by
    rw [pow_mul, hqz, ← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hI : (G.I ^ m.val).map (algebraMap A (C.envelope a N)) ≤
        C.precisionIdeal a N m r := le_sup_left
    apply hI
    rw [Ideal.map_pow]
    exact Ideal.pow_mem_pow hzy _
  exact ⟨s.val * m.val, hqpow⟩

end ChartNilKernel

section KummerSign
open Polynomial QuadraticAlgebra

private theorem isUnit_of_nil_kernel {B R : Type*} [CommRing B] [CommRing R]
    (ε : B →+* R) (hs : Function.Surjective ε)
    (hn : ∀ x ∈ RingHom.ker ε, IsNilpotent x) {b : B} (hb : IsUnit (ε b)) :
    IsUnit b := by
  obtain ⟨c, hc⟩ := hs (↑hb.unit⁻¹ : R)
  have hbc : IsNilpotent (1 - b * c) := hn _ (by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, hc, IsUnit.mul_val_inv, sub_self])
  exact isUnit_of_dvd_unit (dvd_mul_right b c)
    (by simpa only [sub_sub_cancel] using hbc.isUnit_one_sub)

private def kummerQuadraticEquiv {R : Type*} [CommRing R] (s b : R) (hb : b = 0) :
    QuadraticAlgebra R s b ≃ₐ[R] AdjoinRoot (X ^ 2 - C s) := by
  subst b
  let P : Polynomial R := X ^ 2 - C s
  have hs : AdjoinRoot.root P * AdjoinRoot.root P = s • (1 : AdjoinRoot P) := by
    have h := AdjoinRoot.eval₂_root P
    dsimp only [P] at h
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact (pow_two (AdjoinRoot.root P)).symm.trans
      (h.trans (Algebra.algebraMap_eq_smul_one s))
  let l : QuadraticAlgebra R s 0 →ₐ[R] AdjoinRoot P :=
    QuadraticAlgebra.lift ⟨AdjoinRoot.root P, by rw [hs, zero_smul, add_zero]⟩
  let r : AdjoinRoot P →ₐ[R] QuadraticAlgebra R s 0 :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId R _) ω (by
      dsimp only [P]
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, pow_two,
        omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
      rfl)
  have hl : l ω = AdjoinRoot.root P := by simp only [l, lift_apply_apply, re_omega, im_omega,
    zero_smul, one_smul, zero_add]
  have hr : r (AdjoinRoot.root P) = ω := AdjoinRoot.liftAlgHom_root ..
  refine AlgEquiv.ofAlgHom l r ?_ ?_
  · apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      exact (l.comp r).commutes x
    · exact (congrArg l hr).trans hl
  · apply QuadraticAlgebra.algHom_ext
    simp only [AlgHom.comp_apply, hl, hr, AlgHom.id_apply]

private theorem kummerQuadraticEquiv_omega {R : Type*} [CommRing R] (s b : R) (hb : b = 0) :
    kummerQuadraticEquiv s b hb ω = AdjoinRoot.root (X ^ 2 - C s) := by
  subst b
  simp only [kummerQuadraticEquiv, AlgEquiv.ofAlgHom_apply, lift_apply_apply, re_omega,
    im_omega, zero_smul, one_smul, zero_add]

private theorem kummer_quadratic_etale {B : Type u} [CommRing B] {s : B}
    (hs : IsUnit s) (h₂ : IsUnit (2 : B)) : Algebra.Etale B (QuadraticAlgebra B s 0) := by
  let P : StandardEtalePair B :=
    ⟨X ^ 2 - C s, monic_X_pow_sub_C _ (by decide), derivative (X ^ 2 - C s),
      ⟨1, 0, 1, by simp only [mul_one, mul_zero, add_zero, pow_one]⟩⟩
  have heval {D : Type u} [CommRing D] [Algebra B D] (x : D) :
      aeval x P.f = x * x - algebraMap B D s := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C]
    rw [pow_two]
  have hroot : (ω : QuadraticAlgebra B s 0) * ω = algebraMap B _ s := by
    rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hω : IsUnit (ω : QuadraticAlgebra B s 0) :=
    isUnit_of_dvd_unit ⟨ω, hroot.symm⟩ (hs.map (algebraMap B _))
  let l : P.Ring →ₐ[B] QuadraticAlgebra B s 0 :=
    P.lift ω ⟨by rw [heval, hroot, sub_self], by
      simpa only [P, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
        Nat.reduceSub, pow_one, map_mul, aeval_X, aeval_C, Nat.cast_ofNat] using
        (h₂.map (algebraMap B (QuadraticAlgebra B s 0))).mul hω⟩
  let r : QuadraticAlgebra B s 0 →ₐ[B] P.Ring :=
    QuadraticAlgebra.lift ⟨P.X, by
      rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, ← sub_eq_zero, ← heval]
      exact P.hasMap_X.1⟩
  have hl : l P.X = ω := StandardEtalePair.lift_X ..
  have hr : r ω = P.X := by simp only [r, lift_apply_apply, re_omega, im_omega, zero_smul,
    one_smul, zero_add]
  refine Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom l r ?_ ?_)
  · apply QuadraticAlgebra.algHom_ext
    simp only [AlgHom.comp_apply, hr, hl, AlgHom.id_apply]
  · apply StandardEtalePair.hom_ext
    simp only [AlgHom.comp_apply, hl, hr, AlgHom.id_apply]

private theorem kummer_quadratic_sign {B R : Type*} [CommRing B] [CommRing R]
    (ε : B →+* R) (hs : Function.Surjective ε)
    (hn : ∀ x ∈ RingHom.ker ε, IsNilpotent x) {s : B} (h₂ : IsUnit (2 : B)) :
    ∃! σ : QuadraticAlgebra B s 0 ≃ₐ[B] QuadraticAlgebra B s 0,
      (∀ x, σ (σ x) = x) ∧
      ∃ e : QuadraticAlgebra B s 0, mapRingHom ε s 0 e = ω ∧ σ e = -e ∧
        ∀ x : QuadraticAlgebra B s 0, σ x = -x ↔ ∃! b : B, b • e = x := by
  have hstar : starAlgEquiv (ω : QuadraticAlgebra B s 0) = -ω :=
    QuadraticAlgebra.ext
      (by simp only [starAlgEquiv_apply, re_star, re_omega, zero_mul, add_zero, re_neg, neg_zero])
      (by simp only [starAlgEquiv_apply, im_star, im_neg])
  refine ⟨starAlgEquiv, ⟨fun x => star_star x, ω, mapRingHom_omega .., hstar, ?_⟩, ?_⟩
  · intro x
    constructor
    · intro hx
      have hre : x.re = -x.re := by
        simpa only [starAlgEquiv_apply, re_star, zero_mul, add_zero, re_neg] using
          congrArg QuadraticAlgebra.re hx
      have hzero : x.re = 0 := h₂.mul_right_inj.mp (by
        rw [two_mul, mul_zero]
        exact eq_neg_iff_add_eq_zero.mp hre)
      refine ⟨x.im, QuadraticAlgebra.ext ?_ ?_, fun b hb => ?_⟩
      · simp only [re_smul, re_omega, smul_zero, hzero]
      · simp only [im_smul, im_omega, smul_eq_mul, mul_one]
      · simpa only [im_smul, im_omega, smul_eq_mul, mul_one] using congrArg QuadraticAlgebra.im hb
    · rintro ⟨b, rfl, _⟩
      rw [map_smul, hstar, smul_neg]
  · rintro σ ⟨_, e, he, hσe, _⟩
    have he₁ : ε e.im = 1 := congrArg QuadraticAlgebra.im he
    have heunit : IsUnit e.im := isUnit_of_nil_kernel ε hs hn (by rw [he₁]; exact isUnit_one)
    have hσim : (σ ω).im = -1 := by
      have hdecomp : σ e = e.re • 1 + e.im • σ ω := by
        conv_lhs => rw [← re_smul_add_im_smul e]
        rw [map_add, map_smul, map_one, map_smul]
      have h := congrArg QuadraticAlgebra.im (hdecomp.symm.trans hσe)
      simp only [im_add, im_smul, im_one, im_neg, smul_eq_mul, mul_zero, zero_add] at h
      exact heunit.mul_right_inj.mp (h.trans (by rw [mul_neg, mul_one]))
    have hσsq : σ ω * σ ω = algebraMap B _ s := by
      rw [← map_mul, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, AlgEquiv.commutes]
    have h := congrArg QuadraticAlgebra.im hσsq
    simp only [im_mul, zero_mul, add_zero, hσim, algebraMap_im] at h
    have hσre : (σ ω).re = 0 := h₂.mul_right_inj.mp (by
      rw [mul_zero]
      linear_combination -h)
    apply AlgEquiv.coe_toAlgHom_injective
    apply QuadraticAlgebra.algHom_ext
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, hstar]
    exact QuadraticAlgebra.ext (by rw [hσre, re_neg, re_omega, neg_zero])
      (by rw [hσim, im_neg, im_omega])

attribute [local instance] QuadraticAlgebra.algebra

private theorem kummer_quadratic_pushout {B R : Type u} [CommRing B] [CommRing R]
    (ε : B →+* R) (s : B) :
    IsPushout (CommRingCat.ofHom (algebraMap B (QuadraticAlgebra B s 0))) (CommRingCat.ofHom ε)
      (CommRingCat.ofHom ((kummerQuadraticEquiv (ε s) (ε 0) (map_zero ε)).toRingHom.comp
        (mapRingHom ε s 0))) (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (ε s)))) := by
  let : Algebra B R := ε.toAlgebra
  let e := kummerQuadraticEquiv (ε s) (ε 0) (map_zero ε)
  have h := (CommRingCat.isPushout_of_isPushout B R (QuadraticAlgebra B s 0)
    (QuadraticAlgebra R (algebraMap B R s) (algebraMap B R 0))).flip
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) ?_ ?_
  · ext x
    rfl
  · ext x
    exact e.commutes x

end KummerSign

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
local notation "A₀" => A ⧸ G.I
variable (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y) (N : Normalization G)

/-- Paper: Complete Example II.3.4.2.3, p. 185. On a finite chart on which 2 is a
unit in the residue ring, the étale lift of u² = T has a unique involution
lifting sign. Its negative eigenspace has a basis lifting u. Coordinates
on a whole chart need only supply an invertible T. -/
theorem kummer_sign_line [Smooth g] (_hc : G.IsICrystalline) (C : DiagonalChart g)
    (a : ℕ) (m r : ℕ+) (T : Γ(Y, C.U)ˣ) (h₂ : IsUnit (2 : Γ(Y, C.U))) :
    let B := C.coefficient a N m r
    let R := Γ(Y, C.U)
    let ε := DiagonalChart.augmentation N C a m r
    let P : Polynomial R := Polynomial.X ^ 2 - Polynomial.C (T : R)
    ∃ (D : CommAlgCat.{u} B) (π : D →+* AdjoinRoot P),
      Algebra.Etale B D ∧ Module.Finite B D ∧
      IsPushout (CommRingCat.ofHom (algebraMap B D)) (CommRingCat.ofHom ε)
        (CommRingCat.ofHom π) (CommRingCat.ofHom (AdjoinRoot.of P)) ∧
      ∃! σ : D ≃ₐ[B] D, (∀ x, σ (σ x) = x) ∧
        ∃ e : D, π e = AdjoinRoot.root P ∧ σ e = -e ∧
          ∀ x : D, σ x = -x ↔ ∃! b : B, b • e = x := by
  dsimp only
  let B := C.coefficient a N m r
  let ε : B →+* Γ(Y, C.U) := DiagonalChart.augmentation N C a m r
  have hsurj : Function.Surjective ε :=
    (C.augmentation_exists N a m r).exists.choose_spec.1
  have hnil : ∀ x ∈ RingHom.ker ε, IsNilpotent x := chart_augmentation_has_nil_kernel C a N _hc m r
  obtain ⟨s, hs⟩ := hsurj (T : Γ(Y, C.U))
  have htwo : IsUnit (2 : B) := isUnit_of_nil_kernel ε hsurj hnil
    (by simpa only [map_ofNat] using h₂)
  have hsunit : IsUnit s := isUnit_of_nil_kernel ε hsurj hnil (by rw [hs]; exact T.isUnit)
  rw [← hs]
  let e := kummerQuadraticEquiv (ε s) (ε 0) (map_zero ε)
  refine ⟨CommAlgCat.of B (QuadraticAlgebra B s 0),
    e.toRingHom.comp (QuadraticAlgebra.mapRingHom ε s 0),
    kummer_quadratic_etale hsunit htwo, inferInstance,
    kummer_quadratic_pushout ε s, ?_⟩
  have hroot : e QuadraticAlgebra.omega = AdjoinRoot.root
      (Polynomial.X ^ 2 - Polynomial.C (ε s)) := kummerQuadraticEquiv_omega ..
  have he (x : QuadraticAlgebra _ (ε s) (ε 0)) : e.toRingHom x = e x := rfl
  simpa only [RingHom.comp_apply, he, ← hroot, e.injective.eq_iff]
    using kummer_quadratic_sign ε hsurj hnil (s := s) htwo

section KummerDerivative

private theorem kummer_falling_factorial_dvd {R : Type*} [CommRing R]
    (h₂ : IsUnit (2 : R)) (h : R) (hh : h * 2 = 1) (j : ℤ) (k : ℕ) :
    (k.factorial : R) ∣ ∏ i ∈ Finset.range k, ((j : R) + h - i) := by
  obtain ⟨e, d, ⟨a, ha⟩, hd⟩ := Nat.exists_eq_two_pow_mul_odd k.factorial_ne_zero
  let I : Ideal R := Ideal.span {(k.factorial : R)}
  let π := Ideal.Quotient.mk I
  have hfac : (k.factorial : R) = 2 ^ e * (d : R) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → R) hd
  have hfac0 : π (k.factorial : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hd0 : π (d : R) = 0 := ((h₂.map π).pow e).mul_right_inj.mp (by
    rw [hfac, map_mul, map_pow] at hfac0
    rw [mul_zero, hfac0])
  let z : ℤ := j + a + 1
  have haR : (d : R) = 2 * (a : R) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → R) ha
  have hz : (j : R) + h - (z : R) = -(d : R) * h := by
    simp only [z, Int.cast_add, Int.cast_natCast, Int.cast_one, haR]
    linear_combination ((a : R) + 1) * hh
  have hzπ : π ((j : R) + h) = π (z : R) := by
    rw [← sub_eq_zero, ← map_sub, hz, map_mul, map_neg, hd0, neg_zero, zero_mul]
  have hasc : (k.factorial : R) ∣ ∏ i ∈ Finset.range k, (-(z : R) + i) := by
    simpa only [map_natCast, map_prod, map_add, Int.coe_castRingHom, Int.cast_neg,
      Int.cast_natCast] using map_dvd (Int.castRingHom R) (Nat.factorial_coe_dvd_prod k (-z))
  have hdesc : (k.factorial : R) ∣ ∏ i ∈ Finset.range k, ((z : R) - i) := by
    simp_rw [show ∀ i : ℕ, (z : R) - (i : R) = (-1 : R) * (-(z : R) + i) by
      intro i
      ring]
    rw [Finset.prod_mul_distrib]
    exact dvd_mul_of_dvd_right hasc _
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change π (∏ i ∈ Finset.range k, ((j : R) + h - i)) = 0
  have hdesc0 : π (∏ i ∈ Finset.range k, ((z : R) - i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdesc)
  simpa only [map_prod, map_sub, hzπ] using hdesc0

end KummerDerivative

/-- Paper: Complete Example II.3.4.2.3, p. 185. In the sign summand of u² = T over
the integers with 2 inverted, d/dT on u is u⁻¹/2. Its iterates on every
Tʲu have the stated Laurent coefficient, divisible by k! in this ring. -/
theorem kummer_sign_derivative :
    let R := Localization.Away (2 : ℤ)
    let half := Ring.inverse (2 : R)
    let mon := fun (n : ℤ) (b : R) => AddMonoidAlgebra.single n b
    let d := fun x : AddMonoidAlgebra R ℤ => x.coeff.sum (fun n b => mon (n-2) (half * n * b))
    d (mon 1 1) = mon (-1) half ∧ d (mon 1 1) ≠ 0 ∧
      ∀ (j : ℤ) (k : ℕ), let c : R := ∏ i ∈ Finset.range k, ((j : R) + half - i)
        d^[k] (mon (2*j+1) 1) = mon (2*(j-k)+1) c ∧ (k.factorial : R) ∣ c := by
  intro R half mon d
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide : (2 : ℤ) ≠ 0)))
  have h₂ : IsUnit (2 : R) := by
    simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := R) (2 : ℤ)
  have hh : half * 2 = 1 := Ring.inverse_mul_cancel _ h₂
  have hsingle (n : ℤ) (b : R) : d (mon n b) = mon (n - 2) (half * n * b) := by
    dsimp only [d, mon]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    rw [mul_zero, AddMonoidAlgebra.single_zero]
  have hfirst : d (mon 1 1) = mon (-1) half := by
    simpa only [Int.cast_one, mul_one, show (1 - 2 : ℤ) = -1 by decide] using hsingle 1 1
  refine ⟨hfirst, ?_, ?_⟩
  · rw [hfirst]
    intro he
    have h := congrArg (fun z : AddMonoidAlgebra R ℤ => z.coeff (-1)) he
    exact (Ring.isUnit_iff_inverse_ne_zero.mp h₂)
      (by simpa only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h)
  · intro j k
    dsimp only
    refine ⟨?_, kummer_falling_factorial_dvd h₂ half hh j k⟩
    induction k with
    | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, sub_zero,
        Finset.range_zero, Finset.prod_empty]
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hsingle, Finset.prod_range_succ]
        have hc : half * (((2 * (j - k) + 1 : ℤ) : R)) = (j : R) + half - k := by
          simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
            Int.cast_ofNat, Int.cast_one]
          linear_combination ((j : R) - k) * hh
        rw [hc, mul_comm ((j : R) + half - k)]
        congr 1
        omega

/-- Paper: Complete Example II.3.4.2.4, p. 185. On the two-dimensional torus over the
power-series prism with I = (t²), the indicated rank-two crystalline
connection has no prismatic lift. Its logarithmic coefficients are tE₁₂
and tE₂₁. The first curvature obstruction is the constant Laurent
coefficient of their commutator after dividing by t². -/
theorem torus_no_lift :
    let A := PowerSeries (Localization.Away (2 : ℤ))
    let t : A := PowerSeries.X
    ∃ (G : GlobalPrism A) (N : Normalization G),
      G.I = Ideal.span {t^2} ∧ G.IsICrystalline ∧
      (∀ p : Nat.Primes, G.J p = Ideal.span {TauCeti.QCrys.qInteger (1+t) p.val} ∧
        ∀ z : A, G.phi p z = PowerSeries.subst ((1+t)^p.val-1) z) ∧
      let L := AddMonoidAlgebra (A ⧸ G.I) (ℤ × ℤ)
      let X := Spec (CommRingCat.of L)
      let f := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) L))
      ∃ hs : Smooth f, letI := hs
      ∃ (C : DiagonalChart f) (S : CrisBase (botDPRing (A ⧸ G.I)))
        (hS : Algebra.FiniteType (botDPRing (A ⧸ G.I)) S.R), letI := hS
      ∃ (ρ : S.R ≃+* Γ(X, C.U)) (ζ : S.R ≃+* L) (E : Crystal S) (T : Cris S),
        C.U = ⊤ ∧ ρ.toRingHom.comp (algebraMap (botDPRing (A ⧸ G.I)) S.R) = openScalars f C.U ∧
        ρ.toRingHom = (X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op).hom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp ζ.toRingHom) ∧
        (∀ D : Cris S, Module.Finite D.B (E.value D) ∧ Module.Projective D.B (E.value D)) ∧
        Function.Bijective T.augmentation ∧
        (∃ (x y : T.Bˣ) (b : Module.Basis (Fin 2) T.B (E.value T)),
          ζ (T.augmentation x) = AddMonoidAlgebra.single (1,0) 1 ∧
          ζ (T.augmentation y) = AddMonoidAlgebra.single (0,1) 1 ∧
          let τ := algebraMap (botDPRing (A ⧸ G.I)) T.B (Ideal.Quotient.mk G.I t)
          let dlog := fun z : T.Bˣ => (↑z⁻¹ : T.B) • T.d (z : T.B)
          E.connection T (b 0) = τ • (b 1 ⊗ₜ[T.B] dlog y) ∧
          E.connection T (b 1) = τ • (b 0 ⊗ₜ[T.B] dlog x)) ∧
        ¬ ∃ F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory, Nonempty (AffineReduction F ρ E) := by
  obtain ⟨G, ⟨N⟩, hI, hc, hφ⟩ := Torus.base
  exact ⟨G, N, hI, hc, hφ, Torus.realization G N hI hc⟩

/-- Paper: Complete Example II.3.4.2.4, p. 185. The order-t² curvature equation for a
putative lift of the rank-two torus connection has no solution. The two
Euler derivatives of Laurent matrices have zero constant term, whereas the
commutator of E₁₂ and E₂₁ has diagonal entries 1 and −1. -/
theorem torus_curvature_obstruction :
    let R := AddMonoidAlgebra ℚ (ℤ × ℤ)
    let P : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
    let Q : Matrix (Fin 2) (Fin 2) R := Matrix.single 1 0 1
    let euler := fun (v : ℤ × ℤ → ℤ) (x : R) =>
      x.coeff.sum (fun n b => AddMonoidAlgebra.single n ((v n : ℚ) * b))
    ¬ ∃ U V : Matrix (Fin 2) (Fin 2) R,
      V.map (euler Prod.fst) - U.map (euler Prod.snd) + (P*Q-Q*P) = 0 := by
  intro R P Q euler
  classical
  have hEuler (v : ℤ × ℤ → ℤ) (hv : v 0 = 0) (x : R) : (euler v x).coeff 0 = 0 := by
    dsimp only [euler]
    rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro n _
    dsimp only
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hn : n = 0
    · subst n
      rw [hv, Int.cast_zero, zero_mul, Finsupp.single_eq_same]
    · exact Finsupp.single_eq_of_ne' hn
  have hPQ : (P * Q) 0 0 = 1 := by
    dsimp only [P, Q]
    rw [Matrix.single_mul_single_same, one_mul, Matrix.single_apply_same]
  have hQP : (Q * P) 0 0 = 0 := by
    dsimp only [P, Q]
    rw [Matrix.single_mul_single_same, one_mul]
    exact Matrix.single_apply_of_row_ne (by decide) _ _ _
  rintro ⟨U, V, h⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => (M 0 0).coeff 0) h
  have h10 : (1 : ℚ) = 0 := by
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.zero_apply,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, hEuler Prod.fst rfl, hEuler Prod.snd rfl, hPQ, hQP,
      AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_one_zero,
      Finsupp.zero_apply, sub_self, sub_zero, zero_add] using h00
  exact one_ne_zero h10

end Masullo.ADIV
