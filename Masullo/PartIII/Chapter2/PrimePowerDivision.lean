module

public import Masullo.PartIII.Chapter1.Principalizers.SimultaneousTransfer
public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
import Masullo.PartIII.Chapter2.PrimePowerDivision_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §3, pp. 16–17. The twisted isogeny kernel over the completed
integers, its geometric generic fibre, and the formal kernel on discrete algebras. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain TauCeti
open scoped TensorProduct

section Division

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)

local notation "R" => w.adicCompletionIntegers H
local notation "L" => w.adicCompletion H
local notation "O" => v.adicCompletionIntegers F

/-- Paper: Complete Definition III.2.1.1.1, p. 256. The equation of the local division scheme is
the completed integral ideal homomorphism for the prime power. Its composition
law is the twisted one of Theorem 1.9. -/
@[expose] def IntegralModel.divisionSeries (_s : LocalGround g v w) (n : ℕ+) : PowerSeries R :=
  (M.idealHom (primeIdeal v ^ (n : ℕ))).toPowerSeries.map (algebraMap (𝓞 H) R)

/-- Paper: Complete Definition III.2.1.1.1, p. 256. The ideal cutting out the kernel in the
chosen coordinate on the completed formal module, as in (3.1.1). -/
@[expose] def IntegralModel.divisionIdeal : Ideal (PowerSeries R) :=
  Ideal.span {M.divisionSeries s m}

local notation "D" => PowerSeries R ⧸ M.divisionIdeal s m

/-- Paper: Complete Definition III.2.1.1.1, p. 256. The finite division scheme over the
completed integers is the affine spectrum of the quotient in (3.1.1). -/
@[expose] def IntegralModel.divisionScheme : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of D)

/-- Paper: Complete Lemma III.2.1.1.2, p. 256. Reduction of the twisted composite at the prime
above v is the monomial of degree (N v)^m. -/
theorem IntegralModel.divisionSeries_reduction :
    (M.divisionSeries s m).map (IsLocalRing.residue R) = PowerSeries.X ^ (v.asIdeal.absNorm ^ (m : ℕ)) :=
  by
    let f := algebraMap (𝓞 H) R
    let r := IsLocalRing.residue R
    let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom
    let q := v.asIdeal.absNorm
    have hq : q ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
    have hr (a : 𝓞 H) (ha : a ∈ w.asIdeal) : (r.comp f) a = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun hu ↦ (w.isUnit_algebraMap_adicCompletionIntegers_iff a).mp hu ha)
    let e := Ideal.Quotient.lift w.asIdeal (r.comp f) hr
    have he : e.comp (Ideal.Quotient.mk w.asIdeal) = r.comp f := by
      exact Ideal.Quotient.lift_comp_mk _ _ _
    have hp : ((M.idealHom (primeIdeal v)).toPowerSeries.map f).map r =
        PowerSeries.X ^ q := by
      rw [← RingHom.comp_apply, ← PowerSeries.map_comp, ← he, PowerSeries.map_comp,
        RingHom.comp_apply,
        M.primeHom_reduction v w s.liesOver, map_pow, PowerSeries.map_X]
    have hσ (a : 𝓞 H) : f (σ a) = s.tauInt (f a) := by
      apply Subtype.ext
      rw [s.tauInt_coe]
      exact (s.tau_extends (a : H)).symm
    have hm (n : ℕ) : ((M.idealHom (primeIdeal v ^ (n + 1))).toPowerSeries.map f).map r =
        PowerSeries.X ^ (q ^ (n + 1)) := by
      induction n with
      | zero =>
        have hh := congrArg (fun I ↦ (M.idealHom I).toPowerSeries) (pow_one (primeIdeal v))
        simpa only [Nat.zero_add, hh, pow_one] using hp
      | succ n ih =>
        let B := (M.idealHom (primeIdeal v)).toPowerSeries
        let A := ((M.idealHom (primeIdeal v ^ (n + 1))).toPowerSeries.map σ)
        have hz : PowerSeries.HasSubst B := .of_constantCoeff_zero'
          (M.idealHom (primeIdeal v)).zero_constantCoeff
        have h₁ : PowerSeries.map f (A.subst B) = (A.map f).subst (B.map f) :=
          PowerSeries.map_subst hz A
        have h₂ : PowerSeries.map r ((A.map f).subst (B.map f)) =
            ((A.map f).map r).subst ((B.map f).map r) :=
          PowerSeries.map_subst (hz.map f) (A.map f)
        have ht' : (A.map f).map r = PowerSeries.X ^ (q ^ (n + 1)) := by
          apply PowerSeries.ext
          intro i
          have hi := congrArg (PowerSeries.coeff i) ih
          simp only [A, PowerSeries.coeff_map] at hi ⊢
          rw [hσ, s.residue_pow, hi, PowerSeries.coeff_X_pow]
          split
          · exact one_pow _
          · exact zero_pow hq
        rw [pow_succ', M.idealHom_mul]
        calc
          _ = PowerSeries.map r (PowerSeries.map f (A.subst B)) := rfl
          _ = _ := by
            rw [h₁, h₂, ht', show (B.map f).map r = _ from hp,
              PowerSeries.subst_pow (.X_pow hq), PowerSeries.subst_X (.X_pow hq),
              ← pow_mul, mul_comm, ← pow_succ]
    obtain ⟨n, hn⟩ := m
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n => exact hm n

section

private theorem divisionSeries_preparation :
    ∃ (P : Polynomial R) (U : PowerSeries R),
      (M.divisionSeries s m).IsWeierstrassFactorization P U ∧
        P.natDegree = v.asIdeal.absNorm ^ (m : ℕ) := by
  have hn : (M.divisionSeries s m).map (IsLocalRing.residue R) ≠ 0 := by
    rw [M.divisionSeries_reduction s m]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨P, U, h⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  refine ⟨P, U, h, ?_⟩
  rw [h.natDegree_eq_toNat_order_map, M.divisionSeries_reduction s m, PowerSeries.order_X_pow]
  rfl

end

/-- Paper: Complete Lemma III.2.1.1.2, p. 256. The coordinate algebra has a basis of the
printed cardinality over the completed integers, so is finite free of that rank. -/
theorem IntegralModel.divisionAlgebra_basis :
    Nonempty (Module.Basis (Fin (v.asIdeal.absNorm ^ (m : ℕ))) R D) := by
  obtain ⟨P, U, h, hn⟩ := divisionSeries_preparation M s m
  exact ⟨((AdjoinRoot.powerBasis' h.isDistinguishedAt.monic).basis.map
    h.algEquivQuotient.toLinearEquiv).reindex (finCongr hn)⟩

section

private theorem adicComplete_of_basis {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] (I : Ideal A) [IsAdicComplete I A] (b : Module.Basis ι A B) :
    IsAdicComplete (I.map (algebraMap A B)) B :=
  (IsAdicComplete.map_algebraMap_iff I B).mpr
    (IsAdicComplete.of_linearEquiv b.equivFun.symm)

private theorem weierstrass_root {A : Type*} [CommRing A] {I : Ideal A}
    [IsAdicComplete I A] {f : PowerSeries A} {P : Polynomial A} {U : PowerSeries A}
    (h : f.IsWeierstrassFactorizationAt P U I) :
    h.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {P}) Polynomial.X) =
      Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X := by
  rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply,
    Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
    Ideal.quotientEquivAlgOfEq_mk]

private theorem pow_root_mem_map {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal A} {P : Polynomial A} (hP : P.IsDistinguishedAt I)
    {x : B} (hx : Polynomial.aeval x P = 0) :
    x ^ P.natDegree ∈ I.map (algebraMap A B) := by
  let J := I.map (algebraMap A B)
  let a := Ideal.Quotient.mk J x
  let c := Ideal.Quotient.mkₐ A J
  have h : Polynomial.aeval a P = 0 := by
    simpa only [a, c, Ideal.Quotient.mkₐ_eq_mk, hx, map_zero] using
      (Polynomial.aeval_algHom_apply c x P)
  let j : A ⧸ I →+* B ⧸ J := Ideal.Quotient.lift I (algebraMap A (B ⧸ J))
    (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
  have hj : j.comp (Ideal.Quotient.mk I) = algebraMap A (B ⧸ J) :=
    Ideal.Quotient.lift_comp_mk _ _ _
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow, ← Polynomial.eval₂_X_pow j a, ← hP.map_eq_X_pow, Polynomial.eval₂_map, hj]
  exact h

private theorem formalPoint_hom_eq_zero_iff {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [UniformSpace B] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [IsTopologicalRing B]
    [IsLinearTopology B B] {G G' : FormalGroup A} (f : FormalGroupHom G G')
    {P : Polynomial A} {U : PowerSeries A} {I : Ideal A}
    (h : f.toPowerSeries.IsWeierstrassFactorizationAt P U I) (x : G.TopNilpotentPoint B) :
    f.toTopNilpotentPointHom B x = 0 ↔ Polynomial.aeval x.val P = 0 := by
  let _ : UniformSpace A := ⊥
  let _ : ContinuousSMul A B := DiscreteTopology.instContinuousSMul A B
  rw [FormalGroup.TopNilpotentPoint.ext_iff, FormalGroup.TopNilpotentPoint.val_zero,
    f.val_toTopNilpotentPointHom, ← PowerSeries.coe_aeval x.hasEval,
    h.eq_mul, map_mul, PowerSeries.aeval_coe]
  exact (h.isUnit.map (PowerSeries.aeval x.hasEval)).mul_left_eq_zero

private def adicAlgHom {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (I : Ideal A) (f : B →ₐ[A] C) :
    letI : WithIdeal B := ⟨I.map (algebraMap A B)⟩
    letI : WithIdeal C := ⟨I.map (algebraMap A C)⟩
    B →A[A] C := by
  letI : WithIdeal B := ⟨I.map (algebraMap A B)⟩
  letI : WithIdeal C := ⟨I.map (algebraMap A C)⟩
  refine ⟨f, (WithIdeal.uniformContinuous_of_map_le (f := f.toRingHom) ?_).continuous⟩
  show (I.map (algebraMap A B)).map f.toRingHom ≤ I.map (algebraMap A C)
  have hf : f.toRingHom.comp (algebraMap A B) = algebraMap A C :=
    RingHom.ext f.commutes
  rw [Ideal.map_map, hf]

private theorem adic_complete_topology {A : Type*} [CommRing A] [WithIdeal A]
    (h : IsAdicComplete (@WithIdeal.i A _ _) A) : CompleteSpace A ∧ T2Space A :=
  (IsAdic.isAdicComplete_iff (show IsAdic (@WithIdeal.i A _ _) from rfl)).mp h

universe u

open Algebra.TensorProduct in
private theorem formalPoint_coassoc {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) (G : FormalGroup A) (Δ : B →ₐ[A] (B ⊗[A] B)) (t : B)
    (hB : IsAdicComplete (I.map (algebraMap A B)) B)
    (hT : IsAdicComplete (I.map (algebraMap A (B ⊗[A] B))) (B ⊗[A] B))
    (hV : IsAdicComplete (I.map (algebraMap A (B ⊗[A] (B ⊗[A] B)))) (B ⊗[A] (B ⊗[A] B)))
    (ht : @IsTopologicallyNilpotent B _ (I.map (algebraMap A B)).adicTopology t)
    (extB : ∀ {C : Type u} [CommRing C] [Algebra A C] {j k : B →ₐ[A] C}, j t = k t → j = k) :
    let T := B ⊗[A] B
    letI : WithIdeal B := ⟨I.map (algebraMap A B)⟩
    letI : WithIdeal T := ⟨I.map (algebraMap A T)⟩
    letI : CompleteSpace B := (adic_complete_topology hB).1
    letI : T2Space B := (adic_complete_topology hB).2
    letI : CompleteSpace T := (adic_complete_topology hT).1
    letI : T2Space T := (adic_complete_topology hT).2
    let x : G.TopNilpotentPoint B := ⟨t, ht⟩
    let x₁ := FormalGroup.TopNilpotentPoint.map G
      (adicAlgHom I (includeLeft : B →ₐ[A] T)) x
    let x₂ := FormalGroup.TopNilpotentPoint.map G
      (adicAlgHom I (includeRight : B →ₐ[A] T)) x
    Δ t = (x₁ + x₂).val →
      (Algebra.TensorProduct.assoc A A A B B B).toAlgHom.comp
        ((map Δ (.id A B)).comp Δ) = (map (.id A B) Δ).comp Δ := by
  dsimp only
  let T := B ⊗[A] B
  let V := B ⊗[A] T
  let _ : WithIdeal B := ⟨I.map (algebraMap A B)⟩
  let _ : WithIdeal T := ⟨I.map (algebraMap A T)⟩
  let _ : WithIdeal V := ⟨I.map (algebraMap A V)⟩
  have := (adic_complete_topology hB).1
  have := (adic_complete_topology hB).2
  have := (adic_complete_topology hT).1
  have := (adic_complete_topology hT).2
  have := (adic_complete_topology hV).1
  have := (adic_complete_topology hV).2
  let i₁ : B →ₐ[A] T := includeLeft
  let i₂ : B →ₐ[A] T := includeRight
  have hi₁ (z : B) : i₁ z = z ⊗ₜ[A] (1 : B) := includeLeft_apply z
  have hi₂ (z : B) : i₂ z = (1 : B) ⊗ₜ[A] z := includeRight_apply z
  let x : G.TopNilpotentPoint B := ⟨t, ht⟩
  have hxval : x.val = t := rfl
  let x₁ := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I i₁) x
  let x₂ := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I i₂) x
  intro hΔ
  have hpush (j : T →A[A] V) :
      j (Δ t) = ((FormalGroup.TopNilpotentPoint.map G j) x₁ +
        (FormalGroup.TopNilpotentPoint.map G j) x₂).val := by
    have hval : Δ t = (x₁ + x₂).val := hΔ
    rw [hval]
    simpa only [FormalGroup.TopNilpotentPoint.val_map] using
      congrArg FormalGroup.TopNilpotentPoint.val (map_add (FormalGroup.TopNilpotentPoint.map G j) x₁ x₂)
  let α := (Algebra.TensorProduct.assoc A A A B B B).toAlgHom
  let l := α.comp (map Δ (.id A B))
  let r := map (.id A B) Δ
  let j := map (.id A B) i₁
  have hr₁ : r (i₁ t) = t ⊗ₜ[A] (1 : T) := by
    simp only [r, hi₁, map_tmul, AlgHom.id_apply, map_one]
  have hr₂ : r (i₂ t) = (1 : B) ⊗ₜ[A] Δ t := by
    simp only [r, hi₂, map_tmul, AlgHom.id_apply]
  have hl₂ : l (i₂ t) = (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] t) := by
    simp only [l, α, AlgHom.comp_apply, hi₂, map_tmul, AlgHom.id_apply,
      map_one, AlgEquiv.coe_toAlgHom, one_def, assoc_tmul]
  have hj (z : T) : α (z ⊗ₜ[A] (1 : B)) = j z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [α, j, AlgEquiv.coe_toAlgHom, assoc_tmul, map_tmul, AlgHom.id_apply,
        hi₁]
    | add z y hz hy => rw [TensorProduct.add_tmul, map_add, hz, hy, map_add]
  have hl₁ : l (i₁ t) = j (Δ t) := by
    simpa only [l, AlgHom.comp_apply, hi₁, map_tmul, AlgHom.id_apply] using hj (Δ t)
  let a := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I j) x₁
  let b := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I j) x₂
  let c := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I l) x₂
  have hj₂ (z : T) : (includeRight : T →ₐ[A] V) z = (1 : B) ⊗ₜ[A] z :=
    includeRight_apply z
  have ha : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I r) x₁ = a := by
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval]
    simp only [a, x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval]
    show r (i₁ t) = j (i₁ t)
    rw [hr₁, hi₁, show j = map (.id A B) i₁ from rfl, map_tmul,
      AlgHom.id_apply, map_one]
  have hb : FormalGroup.TopNilpotentPoint.map G
      (adicAlgHom I (includeRight : T →ₐ[A] V)) x₁ = b := by
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval]
    simp only [b, x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval, hj₂]
    simp only [j, hi₂, map_tmul, AlgHom.id_apply]
  have hc : FormalGroup.TopNilpotentPoint.map G
      (adicAlgHom I (includeRight : T →ₐ[A] V)) x₂ = c := by
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval]
    simp only [c, x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval, hj₂]
    rw [hl₂, hi₂]
  have hp : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I l) x₁ = a + b := by
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval]
    exact hl₁.trans (hpush (adicAlgHom I j))
  have hq : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I r) x₂ = b + c := by
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
      ContinuousAlgHom.coe_mk', hxval]
    calc
      r (i₂ t) = (1 : B) ⊗ₜ[A] Δ t := hr₂
      _ = _ := by
        have hh := hpush (adicAlgHom I (includeRight : T →ₐ[A] V))
        rw [hb, hc] at hh
        exact hh
  apply extB
  show l (Δ t) = r (Δ t)
  have hl := hpush (adicAlgHom I l)
  have hr := hpush (adicAlgHom I r)
  rw [hp] at hl
  rw [ha, hq] at hr
  exact hl.trans ((congrArg FormalGroup.TopNilpotentPoint.val (add_assoc a b c)).trans hr.symm)

private theorem tensor_parameter_powers {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (t : B) (i j : ℕ) :
    (t ⊗ₜ[A] (1 : B)) ^ i * ((1 : B) ⊗ₜ[A] t) ^ j = (t ^ i) ⊗ₜ[A] (t ^ j) := by
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

open Algebra.TensorProduct in
private theorem formalKernel_hopf {A : Type u} [CommRing A]
    {G G' : FormalGroup A} (f : FormalGroupHom G G')
    {P : Polynomial A} {U : PowerSeries A} (I : Ideal A) [IsAdicComplete I A]
    (h : f.toPowerSeries.IsWeierstrassFactorizationAt P U I) (hn : P.natDegree ≠ 0) :
    let B := PowerSeries A ⧸ Ideal.span {f.toPowerSeries}
    let t := Ideal.Quotient.mk (Ideal.span {f.toPowerSeries}) PowerSeries.X
    let base := (inferInstance : Algebra A B)
    ∃ b : HopfAlgebra A B, letI : Algebra A B := b.toAlgebra
      letI : Module A B := Algebra.toModule
      b.toAlgebra = base ∧ b.counit t = 0 ∧
      let J := I.map (algebraMap A (B ⊗[A] B))
      letI := J.adicTopology
      HasSum (fun d : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff d G.toPowerSeries •
        ((t ^ d 0) ⊗ₜ[A] (t ^ d 1))) (b.comul t) := by
  let B := PowerSeries A ⧸ Ideal.span {f.toPowerSeries}
  let T := B ⊗[A] B
  let V := B ⊗[A] T
  let e : AdjoinRoot P ≃ₐ[A] B := h.algEquivQuotient
  let t : B := Ideal.Quotient.mk (Ideal.span {f.toPowerSeries}) PowerSeries.X
  have ht : e (AdjoinRoot.root P) = t := weierstrass_root h
  let b := (AdjoinRoot.powerBasis' h.isDistinguishedAt.monic).basis.map e.toLinearEquiv
  let bT := b.tensorProduct b
  let _ : WithIdeal B := ⟨I.map (algebraMap A B)⟩
  let _ : WithIdeal T := ⟨I.map (algebraMap A T)⟩
  let _ : WithIdeal V := ⟨I.map (algebraMap A V)⟩
  have hB := adicComplete_of_basis I b
  have hT := adicComplete_of_basis I bT
  have hV := adicComplete_of_basis I (b.tensorProduct bT)
  have hcB : CompleteSpace B ∧ T2Space B := adic_complete_topology hB
  have hcT : CompleteSpace T ∧ T2Space T := adic_complete_topology hT
  have := hcB.1
  have := hcB.2
  have := hcT.1
  have := hcT.2
  have htP : Polynomial.aeval t P = 0 := by
    rw [← ht]
    exact AdjoinRoot.aeval_algHom_eq_zero P e.toAlgHom
  have htNil : IsTopologicallyNilpotent t := (isTopologicallyNilpotent_pow_iff hn).mp
    (WithIdeal.isTopologicallyNilpotent_of_mem (pow_root_mem_map h.isDistinguishedAt htP))
  let x : G.TopNilpotentPoint B := ⟨t, htNil⟩
  have hx : f.toTopNilpotentPointHom B x = 0 :=
    (formalPoint_hom_eq_zero_iff f h x).mpr htP
  let coord {C : Type u} [CommRing C] [Algebra A C] (z : C) (hz : Polynomial.aeval z P = 0) :
      B →ₐ[A] C := ((AdjoinRoot.algHomEquiv C P).symm ⟨z, hz⟩).comp e.symm.toAlgHom
  have hcoord {C : Type u} [CommRing C] [Algebra A C] (z : C)
      (hz : Polynomial.aeval z P = 0) : coord z hz t = z := by
    rw [← ht]
    exact (congrArg ((AdjoinRoot.algHomEquiv C P).symm ⟨z, hz⟩)
      (e.symm_apply_apply (AdjoinRoot.root P))).trans
      (AdjoinRoot.algHomEquiv_symm_apply_root ⟨z, hz⟩)
  have extB {C : Type u} [CommRing C] [Algebra A C] {j k : B →ₐ[A] C}
      (hk : j t = k t) : j = k := by
    have h' : j.comp e.toAlgHom = k.comp e.toAlgHom :=
      AdjoinRoot.algHom_ext (by simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ht] using hk)
    ext z
    obtain ⟨z, rfl⟩ := e.surjective z
    exact DFunLike.congr_fun h' z
  let i₁ : B →ₐ[A] T := Algebra.TensorProduct.includeLeft
  let i₂ : B →ₐ[A] T := Algebra.TensorProduct.includeRight
  have hi₁ (z : B) : i₁ z = z ⊗ₜ[A] (1 : B) := includeLeft_apply z
  have hi₂ (z : B) : i₂ z = (1 : B) ⊗ₜ[A] z := includeRight_apply z
  have hxval : x.val = t := rfl
  let x₁ := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I i₁) x
  let x₂ := FormalGroup.TopNilpotentPoint.map G (adicAlgHom I i₂) x
  have hx₁ : f.toTopNilpotentPointHom T x₁ = 0 := by
    rw [f.toTopNilpotentPointHom_map, hx, map_zero]
  have hx₂ : f.toTopNilpotentPointHom T x₂ = 0 := by
    rw [f.toTopNilpotentPointHom_map, hx, map_zero]
  let Δ : B →ₐ[A] T := coord (x₁ + x₂).val ((formalPoint_hom_eq_zero_iff f h _).mp
    (by rw [map_add, hx₁, hx₂, add_zero]))
  let S : B →ₐ[A] B := coord (-x).val ((formalPoint_hom_eq_zero_iff f h _).mp
    (by rw [map_neg, hx, neg_zero]))
  have hε₀ : Polynomial.aeval (0 : A) P = 0 := by
    have h0 := congrArg PowerSeries.constantCoeff h.eq_mul
    rw [f.zero_constantCoeff, map_mul] at h0
    rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (h.isUnit.map PowerSeries.constantCoeff).mul_left_eq_zero.mp h0.symm
  let ε : B →ₐ[A] A := coord 0 hε₀
  have hΔ : Δ t = (x₁ + x₂).val := hcoord _ _
  have hS : S t = (-x).val := hcoord _ _
  have hε : ε t = 0 := hcoord _ _
  have hpush {C : Type u} [CommRing C] [Algebra A C]
      [UniformSpace C] [IsUniformAddGroup C] [CompleteSpace C] [T2Space C]
      [IsTopologicalRing C] [IsLinearTopology C C] (j : T →A[A] C) :
      j (Δ t) = ((FormalGroup.TopNilpotentPoint.map G j) x₁ +
        (FormalGroup.TopNilpotentPoint.map G j) x₂).val := by
    rw [hΔ]
    simpa only [FormalGroup.TopNilpotentPoint.val_map] using
      congrArg FormalGroup.TopNilpotentPoint.val (map_add (FormalGroup.TopNilpotentPoint.map G j) x₁ x₂)
  have hAssoc := formalPoint_coassoc I G Δ t hB hT hV htNil (@extB) hΔ
  have hL : (map ε (.id A B)).comp Δ = (Algebra.TensorProduct.lid A B).symm := by
    apply extB
    apply (Algebra.TensorProduct.lid A B).injective
    let k := (Algebra.TensorProduct.lid A B).toAlgHom.comp (map ε (.id A B))
    have k₁ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I k) x₁ = 0 := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show k (i₁ t) = 0
      simp only [k, AlgHom.comp_apply, hi₁, map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, lid_tmul, hε, zero_smul]
    have k₂ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I k) x₂ = x := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show k (i₂ t) = t
      simp only [k, AlgHom.comp_apply, hi₂, map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, lid_tmul, map_one, one_smul]
    have hh := hpush (adicAlgHom I k)
    rw [k₁, k₂, zero_add] at hh
    exact hh.trans ((Algebra.TensorProduct.lid A B).apply_symm_apply t).symm
  have hR : (map (.id A B) ε).comp Δ = (Algebra.TensorProduct.rid A A B).symm := by
    apply extB
    apply (Algebra.TensorProduct.rid A A B).injective
    let k := (Algebra.TensorProduct.rid A A B).toAlgHom.comp (map (.id A B) ε)
    have k₁ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I k) x₁ = x := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show k (i₁ t) = t
      simp only [k, AlgHom.comp_apply, hi₁, map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, rid_tmul, map_one, one_smul]
    have k₂ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I k) x₂ = 0 := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show k (i₂ t) = 0
      simp only [k, AlgHom.comp_apply, hi₂, map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, rid_tmul, hε, zero_smul]
    have hh := hpush (adicAlgHom I k)
    rw [k₁, k₂, add_zero] at hh
    exact hh.trans ((Algebra.TensorProduct.rid A A B).apply_symm_apply t).symm
  let _ : Bialgebra A B := Bialgebra.ofAlgHom Δ ε hAssoc hL hR
  let z := Algebra.ofId A B
  let antiL := Algebra.TensorProduct.lift S (AlgHom.id A B) (fun _ _ ↦ Commute.all _ _)
  let antiR := Algebra.TensorProduct.lift (AlgHom.id A B) S (fun _ _ ↦ Commute.all _ _)
  have hSL : antiL.comp Δ = z.comp ε := by
    apply extB
    have k₁ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I antiL) x₁ = -x := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show antiL (i₁ t) = (-x).val
      simp only [antiL, hi₁,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, mul_one, hS]
    have k₂ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I antiL) x₂ = x := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show antiL (i₂ t) = t
      simp only [antiL, hi₂,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, one_mul]
    have hh := hpush (adicAlgHom I antiL)
    rw [k₁, k₂, neg_add_cancel, FormalGroup.TopNilpotentPoint.val_zero] at hh
    exact hh.trans (by rw [AlgHom.comp_apply, hε, map_zero])
  have hSR : antiR.comp Δ = z.comp ε := by
    apply extB
    have k₁ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I antiR) x₁ = x := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₁, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show antiR (i₁ t) = t
      simp only [antiR, hi₁,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one]
    have k₂ : FormalGroup.TopNilpotentPoint.map G (adicAlgHom I antiR) x₂ = -x := by
      apply FormalGroup.TopNilpotentPoint.ext
      simp only [x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
        ContinuousAlgHom.coe_mk', hxval]
      show antiR (i₂ t) = (-x).val
      simp only [antiR, hi₂,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul, hS]
    have hh := hpush (adicAlgHom I antiR)
    rw [k₁, k₂, add_neg_cancel, FormalGroup.TopNilpotentPoint.val_zero] at hh
    exact hh.trans (by rw [AlgHom.comp_apply, hε, map_zero])
  refine ⟨HopfAlgebra.ofAlgHom S hSL hSR, rfl, hε, ?_⟩
  show HasSum _ (Δ t)
  rw [hΔ]
  convert FormalGroup.TopNilpotentPoint.hasSum_val_add G x₁ x₂ using 1
  funext d
  simp only [x₁, x₂, FormalGroup.TopNilpotentPoint.val_map, adicAlgHom,
    ContinuousAlgHom.coe_mk', hxval, hi₁, hi₂]
  exact congrArg (fun z : T ↦ MvPowerSeries.coeff d G.toPowerSeries • z)
    (tensor_parameter_powers t (d 0) (d 1)).symm

end

/-- Paper: Complete Lemma III.2.1.1.2, p. 256. The finite kernel has the Hopf structure induced by
the given formal group law. In the maximal-ideal-adic topology its coproduct
on the parameter is the sum of that law at the two tensor parameters. -/
theorem IntegralModel.divisionAlgebra_hopf :
    let t := Ideal.Quotient.mk (M.divisionIdeal s m) PowerSeries.X
    let base := (inferInstance : Algebra R D)
    ∃ h : HopfAlgebra R D, letI : Algebra R D := h.toAlgebra
      letI : Module R D := Algebra.toModule
      h.toAlgebra = base ∧
      h.counit t = 0 ∧
      let J := (IsLocalRing.maximalIdeal R).map (algebraMap R (D ⊗[R] D))
      letI := J.adicTopology
      HasSum (fun d : Fin 2 →₀ ℕ ↦
        algebraMap (𝓞 H) R (MvPowerSeries.coeff d M.law.toPowerSeries) •
          ((t ^ d 0) ⊗ₜ[R] (t ^ d 1))) (h.comul t) := by
  let f := (M.idealHom (primeIdeal v ^ (m : ℕ))).toFormalGroupHom.map (algebraMap (𝓞 H) R)
  have hf : f.toPowerSeries = M.divisionSeries s m := FormalGroupHom.map_toPowerSeries _ _
  obtain ⟨P, U, h, hdeg⟩ := divisionSeries_preparation M s m
  have hn : P.natDegree ≠ 0 := hdeg ▸ pow_ne_zero _ <|
    Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  let Claim (φ : PowerSeries R) : Prop :=
    let B := PowerSeries R ⧸ Ideal.span {φ}
    let t := Ideal.Quotient.mk (Ideal.span {φ}) PowerSeries.X
    let base := (inferInstance : Algebra R B)
    ∃ h : HopfAlgebra R B, letI : Algebra R B := h.toAlgebra
      letI : Module R B := Algebra.toModule
      h.toAlgebra = base ∧ h.counit t = 0 ∧
      let J := (IsLocalRing.maximalIdeal R).map (algebraMap R (B ⊗[R] B))
      letI := J.adicTopology
      HasSum (fun d : Fin 2 →₀ ℕ ↦
        algebraMap (𝓞 H) R (MvPowerSeries.coeff d M.law.toPowerSeries) •
          ((t ^ d 0) ⊗ₜ[R] (t ^ d 1))) (h.comul t)
  have hφ : Claim f.toPowerSeries := by
    dsimp only [Claim]
    simpa only [FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map] using
      formalKernel_hopf f (IsLocalRing.maximalIdeal R) (hf.symm ▸ h) hn
  exact (hf ▸ hφ : Claim (M.divisionSeries s m))

section

open HeightOneSpectrum
open scoped nonZeroDivisors WithZeroTopology

private theorem division_base_valuation (a : O) :
    Valued.v (s.intMap a : L) = Valued.v (a : v.adicCompletion F) := by
  let _ := s.liesOver
  let _ := g.unramified w
  have hL := (Valued.continuous_valuation_of_surjective
    (w.valuedAdicCompletion_surjective H)).comp (continuous_subtypeVal.comp s.intMap_continuous)
  have hF := (Valued.continuous_valuation_of_surjective
    (v.valuedAdicCompletion_surjective F)).comp (continuous_subtypeVal :
      Continuous ((↑) : O → v.adicCompletion F))
  refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
    hL hF ?_) a
  funext b
  simp only [Function.comp_apply, s.intMap_extends]
  show Valued.v (algebraMap H L (algebraMap F H (algebraMap (𝓞 F) F b))) =
    Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F b))
  simp only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
    valuedAdicCompletion_eq_valuation']
  have h := valuation_liesOver (K := F) H v w (algebraMap (𝓞 F) F b)
  rwa [Ideal.ramificationIdx_eq_one, pow_one, eq_comm] at h

private theorem division_tau_fix_base (a : O) : s.tau (s.intMap a : L) = s.intMap a := by
  have hd := v.denseRange_algebraMap_adicCompletionIntegers (K := F)
  have hc := continuous_subtypeVal.comp s.intMap_continuous
  refine congrFun (hd.equalizer (s.tau_continuous.comp hc) hc ?_) a
  funext b
  simp only [Function.comp_apply, s.intMap_extends]
  show s.tau (algebraMap H L (algebraMap F H (algebraMap (𝓞 F) F b))) =
    algebraMap H L (algebraMap F H (algebraMap (𝓞 F) F b))
  rw [s.tau_extends, AlgEquiv.commutes]

private theorem division_tau_pow_extends (n : ℕ) (a : H) :
    (s.tau ^ n) (algebraMap H L a) = algebraMap H L (g.sigma (primeIdeal v ^ n) a) := by
  have hs (k : ℕ) : g.sigma (primeIdeal v ^ k) = g.sigma (primeIdeal v) ^ k := by
    simp only [Ground.sigma, map_pow]
  rw [hs]
  induction n with
  | zero => simp only [pow_zero, RingAut.one_apply, AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, ih, s.tau_extends, pow_succ', AlgEquiv.mul_apply]

private theorem division_tau_pow_coe (n : ℕ) (a : R) :
    ((s.tauInt ^ n) a : L) = (s.tau ^ n) (a : L) := by
  induction n with
  | zero => simp only [pow_zero, RingAut.one_apply]
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, s.tauInt_coe, ih, pow_succ', RingAut.mul_apply]

private theorem division_principalizer_succ (n : ℕ) :
    let d (k : ℕ) := algebraMap (𝓞 H) R (idealPrincipalizer c (primeIdeal v ^ k))
    let b := algebraMap (𝓞 H) R (c.pi v)
    (d (n + 1) : L) = (b : L) * s.tau (d n : L) ∧
      (d (n + 1) : L) = (d n : L) * (s.tau ^ n) (b : L) := by
  dsimp only
  have hp : idealPrincipalizer c (primeIdeal v) = c.pi v := by
    have h := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by simp))
    simpa only [primePairProduct, List.foldr_cons, List.foldr_nil, map_one, mul_one] using h.symm
  constructor
  · have hh := idealPrincipalizer_mul c (primeIdeal v) (primeIdeal v ^ n)
    rw [← pow_succ', hp] at hh
    show algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ (n + 1))) =
      algebraMap (𝓞 H) L (c.pi v) * s.tau (algebraMap (𝓞 H) L
        (idealPrincipalizer c (primeIdeal v ^ n)))
    rw [hh, map_mul]
    rw [show algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ n)) =
      algebraMap H L ((idealPrincipalizer c (primeIdeal v ^ n) : 𝓞 H) : H) from rfl, s.tau_extends]
    rfl
  · have hh := idealPrincipalizer_mul c (primeIdeal v ^ n) (primeIdeal v)
    rw [← pow_succ, hp] at hh
    show algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ (n + 1))) =
      algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ n)) *
        (s.tau ^ n) (algebraMap (𝓞 H) L (c.pi v))
    rw [hh, map_mul, show algebraMap (𝓞 H) L (c.pi v) = algebraMap H L (c.pi v : H) from rfl,
      division_tau_pow_extends s]
    rfl



private theorem division_principalizer_valuation (s : LocalGround g v w) (n : ℕ) :
    Valued.v (algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ n))) =
      (WithZero.exp (-1 : ℤ)) ^ n := by
  let d := algebraMap (𝓞 H) R (c.pi v)
  have hd : Irreducible d := primeGenerator_uniformizer c s.liesOver
  have hone : idealPrincipalizer c 1 = 1 :=
    (congrArg Prod.fst (primePairProduct_eq c 1 [] rfl)).symm
  induction n with
  | zero => rw [pow_zero, pow_zero, hone, map_one, map_one]
  | succ n ih =>
    have h := (division_principalizer_succ (c := c) s n).2
    show Valued.v (algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ (n + 1)))) = _
    rw [show algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ (n + 1))) =
      algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ n)) *
        (s.tau ^ n) (d : L) from h, map_mul, ih, ← division_tau_pow_coe s]
    have hval : Valued.v ((s.tauInt ^ n) d : L) = WithZero.exp (-1 : ℤ) :=
      w.valued_algebraMap_eq_exp_neg_one_of_irreducible
        (show Irreducible ((s.tauInt ^ n) d) from hd.map (s.tauInt ^ n).toMulEquiv)
    rw [hval, pow_succ]

private theorem division_mapped_log (M : IntegralModel c) :
    ((M.law.map (algebraMap (𝓞 H) R)).map (adicCompletionIntegers H w).subtype).log =
      (idealLog c).map (algebraMap H L) := by
  let φ : FormalCoordinate H := ⟨idealLog c, idealLog_constantCoeff c,
    (idealLog_linear c) ▸ isUnit_one⟩
  let ψ := φ.map (algebraMap H L)
  have hφ : (φ⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup H)).toPowerSeries = groupSeries c := by
    have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := H) i
    have hpair := MvPowerSeries.hasSubst_finTwo (φ.hasSubst_subst (hX 0)) (φ.hasSubst_subst (hX 1))
    rw [FormalGroup.smul_toPowerSeries, inv_inv, FormalGroup.𝔾ₐ_toPowerSeries,
      MvPowerSeries.subst_add hpair, MvPowerSeries.subst_X hpair, MvPowerSeries.subst_X hpair,
      FormalCoordinate.toPowerSeries_inv]
    rfl
  have hG : (((M.law.map (algebraMap (𝓞 H) R)).map (adicCompletionIntegers H w).subtype)) =
      ψ⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup L) := by
    rw [show ψ = φ.map (algebraMap H L) from rfl, ← map_inv,
      ← FormalGroup.map_𝔾ₐ (algebraMap H L), ← FormalGroup.map_smul]
    apply FormalGroup.ext
    rw [FormalGroup.map_toPowerSeries, FormalGroup.map_toPowerSeries,
      FormalGroup.map_toPowerSeries, hφ, ← M.law_map]
    exact MvPowerSeries.ext fun d ↦ by simp only [MvPowerSeries.coeff_map]; rfl
  have hψ : (ψ.linearCoeff : L) = 1 := by
    simp only [FormalCoordinate.val_linearCoeff, ψ, FormalCoordinate.toPowerSeries_map,
      φ, PowerSeries.coeff_map, idealLog_linear, map_one]
  have hψ' : ψ.linearCoeff = 1 := Units.ext hψ
  rw [hG, FormalGroup.log_smul, inv_inv, FormalGroup.log_𝔾ₐ,
    PowerSeries.subst_X ψ.hasSubst, map_inv, hψ', inv_one, Units.val_one, one_smul]
  exact FormalCoordinate.toPowerSeries_map _ _

private theorem division_log_identity (M : IntegralModel c) (n : ℕ+) :
    let I := primeIdeal v ^ (n : ℕ)
    let incl := (adicCompletionIntegers H w).subtype
    let φ := (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) R)
    let K := (idealLog c).map (algebraMap H L)
    (K.map (s.tau ^ (n : ℕ)).toRingHom).subst (φ.map incl) =
      (algebraMap (𝓞 H) L (idealPrincipalizer c I)) • K := by
  dsimp only
  let I := primeIdeal v ^ (n : ℕ)
  let e := algebraMap H L
  let U := (idealLog c).map (g.sigma I).toRingHom
  have hU₀ : U.constantCoeff = 0 := by
    simp only [U, PowerSeries.constantCoeff_map, idealLog_constantCoeff, map_zero]
  have hQ : (((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  have hu : U.subst (isogenySeries c I) = ((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c := by
    rw [isogenySeries]
    dsimp only
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit _ _)
      (.of_constantCoeff_zero' hQ), PowerSeries.subst_substInvOfIsUnit_right _ hU₀,
      PowerSeries.subst_X (.of_constantCoeff_zero' hQ)]
  have hz : (isogenySeries c I).constantCoeff = 0 := by
    rw [← M.idealHom_map, PowerSeries.constantCoeff_map, (M.idealHom I).zero_constantCoeff, map_zero]
  have htw : U.map e = ((idealLog c).map e).map (s.tau ^ (n : ℕ)).toRingHom := by
    exact PowerSeries.ext fun i ↦ by
      simp only [U, PowerSeries.coeff_map]
      exact (division_tau_pow_extends s (n : ℕ) _).symm
  have hf : PowerSeries.map (adicCompletionIntegers H w).subtype
      ((M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) R)) = (isogenySeries c I).map e := by
    rw [← M.idealHom_map]
    exact PowerSeries.ext fun _ ↦ by simp only [PowerSeries.coeff_map]; rfl
  have hsub : PowerSeries.map e (U.subst (isogenySeries c I)) =
      (U.map e).subst ((isogenySeries c I).map e) :=
    PowerSeries.map_subst (.of_constantCoeff_zero' hz) U
  rw [← htw, hf, ← hsub, hu, PowerSeries.map_smul_eq_smul_map]
  rfl


-- The quotient of the scalar slope by the isogeny slope compensates for
-- the change in uniformizer in the twisted functional equation.
private theorem division_localOperator_normalized (n : ℕ) (b : L)
    (hb : s.tau b * (algebraMap (𝓞 H) L (c.pi v))⁻¹ =
      b * ((s.tau ^ n) (algebraMap (𝓞 H) L (c.pi v)))⁻¹)
    (hbi : b ∈ R) :
    let d := algebraMap (𝓞 H) R (c.pi v)
    let Φ := (idealLog c).map (algebraMap H L)
    ∀ i, PowerSeries.coeff i (localOperator s ⟨d, primeGenerator_uniformizer c s.liesOver⟩
      (b • Φ.map (s.tau ^ n).toRingHom)) ∈ R := by
  dsimp only
  let d := algebraMap (𝓞 H) R (c.pi v)
  let di : {x : R // Irreducible x} := ⟨d, primeGenerator_uniformizer c s.liesOver⟩
  let Φ := (idealLog c).map (algebraMap H L)
  let q := v.asIdeal.absNorm
  have hq : q ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hop (P : PowerSeries L) : localOperator s di P =
      P - (d : L)⁻¹ • PowerSeries.expand q hq (P.map s.tau.toRingHom) := rfl
  have hcomm : ((Φ.map (s.tau ^ n).toRingHom).map s.tau.toRingHom) =
      ((Φ.map s.tau.toRingHom).map (s.tau ^ n).toRingHom) := by
    apply PowerSeries.ext
    intro i
    simp only [PowerSeries.coeff_map]
    exact DFunLike.congr_fun ((Commute.refl s.tau).pow_right n).eq (PowerSeries.coeff i Φ)
  have he : (localOperator s di (b • Φ.map (s.tau ^ n).toRingHom) : PowerSeries L) =
      b • PowerSeries.map (s.tau ^ n).toRingHom (localOperator s di Φ) := by
    rw [hop, hop, PowerSeries.map_smul_eq_smul_map, PowerSeries.expand_smul,
      hcomm, map_sub, PowerSeries.map_smul_eq_smul_map, PowerSeries.map_expand,
      smul_sub, smul_smul, smul_smul, map_inv₀]
    have hb' : s.tau.toRingHom b * (d : L)⁻¹ =
        b * ((s.tau ^ n).toRingHom (d : L))⁻¹ := hb
    rw [mul_comm (d : L)⁻¹, hb']
  intro i
  have hcoeff := localEquation_integral s c i
  let a : R := ⟨_, hcoeff⟩
  have ha : (a : L) = PowerSeries.coeff i (localOperator s di Φ) := rfl
  show PowerSeries.coeff i (localOperator s di (b • Φ.map (s.tau ^ n).toRingHom)) ∈ R
  have ht : ((s.tauInt ^ n) a : L) = (s.tau ^ n).toRingHom (a : L) :=
    division_tau_pow_coe s n a
  rw [he, PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, ← ha, ← ht]
  exact mul_mem hbi ((s.tauInt ^ n) a).property

private theorem division_quotient_slope (n : ℕ) (π : O) (hπ : Irreducible π) :
    let α := algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ n))
    let a := (s.intMap π : L) ^ n
    ∃ b : R, IsUnit b ∧ (b : L) * α = a ∧
      s.tau (b : L) * (algebraMap (𝓞 H) L (c.pi v))⁻¹ =
        (b : L) * ((s.tau ^ n) (algebraMap (𝓞 H) L (c.pi v)))⁻¹ := by
  dsimp only
  let d := algebraMap (𝓞 H) L (c.pi v)
  let α := algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ n))
  let a := (s.intMap π : L) ^ n
  have hαv : Valued.v α = (WithZero.exp (-1 : ℤ)) ^ n :=
    division_principalizer_valuation (c := c) s n
  have hva : Valued.v a = (WithZero.exp (-1 : ℤ)) ^ n := by
    simp only [a, map_pow, division_base_valuation s π]
    exact congrArg (· ^ n) (v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ)
  have hval : Valued.v (a / α) = 1 := by
    rw [map_div₀, hva, hαv, div_self (pow_ne_zero _ WithZero.exp_ne_zero)]
  let b : R := ⟨a / α, (mem_adicCompletionIntegers _ _ _).mpr hval.le⟩
  have hα : α ≠ 0 := (FaithfulSMul.algebraMap_injective (𝓞 H) L).ne
    (idealPrincipalizer_ne_zero c _)
  have hfix : s.tau a = a := by
    rw [show a = (s.intMap π : L) ^ n from rfl, map_pow, division_tau_fix_base s]
  have hcomm : d * s.tau α = α * (s.tau ^ n) d :=
    (division_principalizer_succ (c := c) s n).1.symm.trans (division_principalizer_succ (c := c) s n).2
  refine ⟨b, adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hval,
    div_mul_cancel₀ _ hα, ?_⟩
  show s.tau (a / α) * d⁻¹ = (a / α) * ((s.tau ^ n) d)⁻¹
  rw [map_div₀, hfix, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div,
    mul_comm (s.tau α) d, hcomm]


private theorem division_span_subst {A : Type*} [CommRing A] {U φ : PowerSeries A}
    (hU : U.constantCoeff = 0) (hU₁ : IsUnit (PowerSeries.coeff 1 U))
    (hφ : φ.constantCoeff = 0) : Ideal.span {U.subst φ} = Ideal.span {φ} := by
  obtain ⟨V, hV⟩ := PowerSeries.X_dvd_iff.mpr hU
  have hu : IsUnit V := by
    have h := congrArg (PowerSeries.coeff 1) hV
    rw [← pow_one (PowerSeries.X : PowerSeries A), PowerSeries.coeff_X_pow_mul',
      ite_eq_left (le_refl 1), Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (h ▸ hU₁)
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hφ
  have hunit : IsUnit (V.subst φ) := by
    rw [← PowerSeries.coe_substAlgHom hs]
    exact hu.map (PowerSeries.substAlgHom hs)
  rw [hV, PowerSeries.subst_mul hs, PowerSeries.subst_X hs, Ideal.span_singleton_mul_right_unit hunit]

-- The inverse-logarithm lemma lifts the rescaled target logarithm to an
-- integral change of parameter after the twisted isogeny.
private theorem division_scalar_span (M : IntegralModel c) (m : ℕ+) (π : O) (hπ : Irreducible π) :
    letI := s.intMap.toAlgebra
    ∀ ρ : FormalModule O (M.law.map (algebraMap (𝓞 H) R)),
      Ideal.span {(ρ.act (π ^ (m : ℕ))).toPowerSeries} = M.divisionIdeal s m := by
  let _ := s.intMap.toAlgebra
  intro ρ
  let ι := (adicCompletionIntegers H w).subtype
  let φ := M.divisionSeries s m
  let a := (s.intMap π : L) ^ (m : ℕ)
  let d := algebraMap (𝓞 H) R (c.pi v)
  let K := (idealLog c).map (algebraMap H L)
  let Kτ := K.map (s.tau ^ (m : ℕ)).toRingHom
  obtain ⟨b, hbu, hb, hbτ⟩ := division_quotient_slope (c := c) s (m : ℕ) π hπ
  let P := (b : L) • Kτ
  have hK : LocalLogHypotheses s d K := {
    uniformizer := primeGenerator_uniformizer c s.liesOver
    constantCoeff := by simp only [K, PowerSeries.constantCoeff_map, idealLog_constantCoeff, map_zero]
    linear := by simp only [K, PowerSeries.coeff_map, idealLog_linear, map_one]
    bound n := by
      rw [PowerSeries.coeff_map]
      exact idealLog_conjugate_bound c s.liesOver (1 : Gal(H/F)) n
    equation := localEquation_integral s c }
  have hP₀ : P.constantCoeff = 0 := by
    simp only [P, Kτ, PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_map,
      hK.constantCoeff, map_zero, smul_zero]
  let inv := K.substInvOfIsUnit (hK.linear ▸ isUnit_one)
  let V : PowerSeries L := inv.subst P
  have hV₀ : V.constantCoeff = 0 := by
    simp only [V, inv, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hP₀,
      PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]
  have hV₁ : PowerSeries.coeff 1 V = (b : L) := by
    have h := congrArg (PowerSeries.coeff 1)
      (K.subst_substInvOfIsUnit_left hK.constantCoeff (hK.linear ▸ isUnit_one))
    have hi : PowerSeries.coeff 1 inv = 1 := by
      simpa only [PowerSeries.coeff_one_subst hK.constantCoeff, hK.linear,
        Algebra.algebraMap_self_apply, mul_one, PowerSeries.coeff_one_X] using h
    simp only [V, PowerSeries.coeff_one_subst hP₀, hi, one_mul,
      P, Kτ, PowerSeries.coeff_smul, PowerSeries.coeff_map, hK.linear, map_one, smul_eq_mul, mul_one]
  have hiV (i : ℕ) : PowerSeries.coeff i V ∈ R := by
    have hd := division_localOperator_normalized (c := c) s (m : ℕ) (b : L) hbτ b.property
    rw [PowerSeries.coeff_def Finsupp.single_eq_same]
    refine inverseLog_integral s hK P hP₀ (fun j ↦ ?_) _
    rw [← PowerSeries.coeff_def (n := j ()) rfl]
    exact hd (j ())
  let W : PowerSeries R := PowerSeries.toSubring V (adicCompletionIntegers H w).toSubring hiV
  have hW : W.map ι = V := PowerSeries.map_toSubring _ _ _
  have hW₀ : W.constantCoeff = 0 := by
    apply Subtype.ext
    have h := congrArg PowerSeries.constantCoeff hW
    rw [PowerSeries.constantCoeff_map] at h
    exact h.trans hV₀
  have hW₁ : IsUnit (PowerSeries.coeff 1 W) := by
    have hb' : PowerSeries.coeff 1 W = b := by
      apply Subtype.ext
      have h := congrArg (PowerSeries.coeff 1) hW
      rw [PowerSeries.coeff_map] at h
      exact h.trans hV₁
    rw [hb']
    exact hbu
  have hφ₀ : φ.constantCoeff = 0 := by
    simp only [φ, IntegralModel.divisionSeries, PowerSeries.constantCoeff_map,
      (M.idealHom _).zero_constantCoeff, map_zero]
  have hz : (φ.map ι).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_map, hφ₀, map_zero]
  have hsub : V.subst (φ.map ι) = inv.subst (a • K) := by
    dsimp only [V]
    rw [PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hP₀)
      (.of_constantCoeff_zero' hz)]
    have hL : Kτ.subst (φ.map ι) =
        (algebraMap (𝓞 H) L (idealPrincipalizer c (primeIdeal v ^ (m : ℕ)))) • K :=
      division_log_identity s M m
    rw [show P = (b : L) • Kτ from rfl, PowerSeries.subst_smul (.of_constantCoeff_zero' hz),
      hL, smul_smul, hb]
  let A₀ : PowerSeries R := (ρ.act (π ^ (m : ℕ))).toPowerSeries
  have hA : A₀.map ι = inv.subst (a • K) := by
    let j := (ρ.act (π ^ (m : ℕ))).map ι
    have hj : j.toPowerSeries = A₀.map ι := FormalGroupHom.map_toPowerSeries _ _
    have ht : PowerSeries.coeff 1 j.toPowerSeries = a := by
      rw [hj, PowerSeries.coeff_map, show A₀ = (ρ.act (π ^ (m : ℕ))).toPowerSeries from rfl,
        ρ.coeff_one_act]
      show (s.intMap (π ^ (m : ℕ)) : L) = _
      rw [map_pow]
      rfl
    have he : ((M.law.map (algebraMap (𝓞 H) R)).map ι).exp = inv := by
      symm
      refine (FormalGroup.eq_exp_of_subst_log_eq_X _ (PowerSeries.HasSubst.substInvOfIsUnit _ _)) ?_
      rw [division_mapped_log M]
      exact K.subst_substInvOfIsUnit_right hK.constantCoeff _
    have hF : ((M.law.map (algebraMap (𝓞 H) R)).map ι).log = K :=
      division_mapped_log M
    have hjexp := j.toPowerSeries_eq_subst_exp
    rw [ht, he, hF] at hjexp
    exact hj.symm.trans hjexp
  have hEq : A₀ = W.subst φ := by
    apply PowerSeries.map_injective ι Subtype.val_injective
    have hm : PowerSeries.map ι (W.subst φ) = (W.map ι).subst (φ.map ι) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' hφ₀) W
    rw [hm, hW, hA, hsub]
  show Ideal.span {A₀} = Ideal.span {φ}
  rw [hEq]
  exact division_span_subst hW₀ hW₁ hφ₀

end

/-- Paper: Complete Lemma III.2.1.1.2, p. 256. For the extended scalar action of the relative
local formal module, the kernel is cut out by the scalar [ϖ^m] for every
uniformizer of the base completion. Equality of the defining ideals compares
the closed subgroup schemes in the same integral coordinate. -/
theorem IntegralModel.divisionIdeal_eq_torsion :
    letI := s.intMap.toAlgebra
    ∃ ρ : FormalModule O (M.law.map (algebraMap (𝓞 H) R)),
      (∀ a : 𝓞 F, (ρ.act (algebraMap (𝓞 F) O a)).toPowerSeries =
        (M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) R)) ∧
      (∀ a : O, let φ := M.divisionSeries s 1
        φ.subst (ρ.act a).toPowerSeries =
          ((ρ.act a).toPowerSeries.map s.tauInt.toRingHom).subst φ) ∧
      ∀ π : O, Irreducible π → M.divisionIdeal s m =
        Ideal.span {(ρ.act (π ^ (m : ℕ))).toPowerSeries} := by
  let _ := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, hcomp⟩ := M.localFormalModule s
  refine ⟨ρ, hρ, ?_, fun π hπ ↦ (division_scalar_span s M m π hπ ρ).symm⟩
  have hφ : M.divisionSeries s 1 =
      (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) R) :=
    congrArg (fun I ↦ (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) R))
      (pow_one (primeIdeal v))
  simpa only [hφ] using hcomp

/-- Paper: Complete §III.2.1.2 following Lemma III.2.1.1.2, p. 256. Extending the finite coordinate
algebra to the fraction field gives dimension (N v)^m. -/
theorem IntegralModel.divisionGeneric_finrank :
    Module.finrank L (L ⊗[R] D) = v.asIdeal.absNorm ^ (m : ℕ) := by
  obtain ⟨b⟩ := M.divisionAlgebra_basis s m
  rw [Module.finrank_eq_card_basis (b.baseChange L), Fintype.card_fin]

section

open scoped nonZeroDivisors

private theorem idealHom_coeff_one (I : (Ideal (𝓞 F))⁰) :
    PowerSeries.coeff 1 (M.idealHom I).toPowerSeries = idealPrincipalizer c I := by
  apply RingOfIntegers.coe_injective (K := H)
  rw [← PowerSeries.coeff_map (algebraMap (𝓞 H) H), M.idealHom_map, isogenySeries]
  let T := (idealLog c).map (g.sigma I).toRingHom
  have hT₀ : T.constantCoeff = 0 := by
    simp only [T, PowerSeries.constantCoeff_map, idealLog_constantCoeff, map_zero]
  have hT₁ : PowerSeries.coeff 1 T = 1 := idealLog_coeff_one c _
  have hU : IsUnit (PowerSeries.coeff 1 T) := hT₁ ▸ isUnit_one
  have hA : (((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  have hInv := congrArg (PowerSeries.coeff 1) (T.subst_substInvOfIsUnit_left hT₀ hU)
  rw [PowerSeries.coeff_one_subst hT₀, Algebra.algebraMap_self_apply, hT₁, mul_one,
    PowerSeries.coeff_one_X] at hInv
  show PowerSeries.coeff 1 ((T.substInvOfIsUnit hU).subst
    (((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c)) = _
  rw [PowerSeries.coeff_one_subst hA, Algebra.algebraMap_self_apply, hInv, one_mul,
    PowerSeries.coeff_smul, idealLog_linear, smul_eq_mul, mul_one]

end

section

private theorem divisionPolynomial_separable {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {G G' : FormalGroup A} (f : FormalGroupHom G G')
    {P : Polynomial A} {U : PowerSeries A} (h : f.toPowerSeries.IsWeierstrassFactorization P U)
    (h₁ : algebraMap A K (PowerSeries.coeff 1 f.toPowerSeries) ≠ 0) :
    (P.map (algebraMap A K)).Separable := by
  let Q := P.map (algebraMap A K)
  let j := AdjoinRoot.mapAlgHom (Algebra.ofId A K) P Q (dvd_refl Q)
  let ψ := j.comp (h.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ A _))
  have hpoly (p : Polynomial A) :
      ψ (p : PowerSeries A) = AdjoinRoot.mk Q (p.map (algebraMap A K)) := by
    have hp : h.algEquivQuotient (Ideal.Quotient.mk (Ideal.span {P}) p) =
        Ideal.Quotient.mk _ (p : PowerSeries A) := by
      rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply]
      simp only [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
        Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id,
        Ideal.quotientEquivAlgOfEq_mk, id_eq]
    calc
      ψ (p : PowerSeries A) = j (h.algEquivQuotient.symm (Ideal.Quotient.mk _ (p : PowerSeries A))) := rfl
      _ = j (AdjoinRoot.mk P p) := congrArg j (h.algEquivQuotient.symm_apply_eq.mpr hp.symm)
      _ = _ := AdjoinRoot.map_mk (dvd_refl Q) p
  have hP : ψ (P : PowerSeries A) = 0 := (hpoly P).trans AdjoinRoot.mk_self
  have hu : IsUnit (ψ (PowerSeries.derivative f.toPowerSeries)) := by
    have hi : IsUnit G.invariantDifferential :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (G.constantCoeff_invariantDifferential ▸ isUnit_one)
    have hc : IsUnit (ψ (PowerSeries.C (PowerSeries.coeff 1 f.toPowerSeries))) := by
      rw [← PowerSeries.algebraMap_eq, ψ.commutes, IsScalarTower.algebraMap_apply A K]
      exact (isUnit_iff_ne_zero.mpr h₁).map (algebraMap K (AdjoinRoot Q))
    have hd := congrArg ψ f.subst_invariantDifferential_mul_derivative
    simp only [PowerSeries.smul_eq_C_mul, map_mul] at hd
    exact isUnit_of_mul_isUnit_right (hd ▸ hc.mul (hi.map ψ))
  have hd := congrArg ψ (congrArg PowerSeries.derivative h.eq_mul)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hP, zero_mul,
    zero_add, PowerSeries.derivative_coe] at hd
  have hunit : IsUnit (AdjoinRoot.mk Q Q.derivative) := by
    rw [hd, hpoly, ← Polynomial.derivative_map] at hu
    exact isUnit_of_mul_isUnit_right hu
  obtain ⟨x, hx⟩ := hunit.dvd
  obtain ⟨B, rfl⟩ := AdjoinRoot.mk_surjective x
  have he : AdjoinRoot.mk Q (1 - Q.derivative * B) = 0 := by
    rw [map_sub, map_one, map_mul, ← hx, sub_self]
  obtain ⟨C, hC⟩ := AdjoinRoot.mk_eq_zero.mp he
  exact ⟨C, B, by linear_combination -hC⟩

end

/-- Paper: Complete Lemma III.2.1.1.2 and §III.2.1.2, p. 256. There are (N v)^m distinct geometric
points of the finite generic fibre, counted in an algebraic closure of H_w. -/
theorem IntegralModel.divisionGeneric_card :
    Nat.card ((L ⊗[R] D) →ₐ[L] AlgebraicClosure L) = v.asIdeal.absNorm ^ (m : ℕ) := by
  classical
  let I := primeIdeal v ^ (m : ℕ)
  let f := (M.idealHom I).toFormalGroupHom.map (algebraMap (𝓞 H) R)
  have hf : f.toPowerSeries = M.divisionSeries s m :=
    FormalGroupHom.map_toPowerSeries _ _
  obtain ⟨P, U, h, hdeg⟩ := divisionSeries_preparation M s m
  have hsep := divisionPolynomial_separable (K := L) f (hf.symm ▸ h) (by
    rw [hf, IntegralModel.divisionSeries, PowerSeries.coeff_map, idealHom_coeff_one]
    exact (FaithfulSMul.algebraMap_injective R L).ne
      ((FaithfulSMul.algebraMap_injective (𝓞 H) R).ne (idealPrincipalizer_ne_zero c I)))
  let Q := P.map (algebraMap R L)
  let e : (L ⊗[R] D) ≃ₐ[L] AdjoinRoot Q :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
      h.algEquivQuotient.symm).trans (AdjoinRoot.algebraTensorAlgEquiv L P)
  let E := AlgebraicClosure L
  let eroot : {x // x ∈ Q.aroots E} ≃ Q.rootSet E := Equiv.subtypeEquivProp (by
    funext x
    simp only [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset])
  have he := (AlgEquiv.arrowCongr e (AlgEquiv.refl : E ≃ₐ[L] E)).trans
    ((AdjoinRoot.equiv E L Q hsep.ne_zero).trans eroot)
  rw [Nat.card_congr he, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
  exact (h.isDistinguishedAt.monic.natDegree_map _).trans hdeg

/-- Paper: Complete Lemma III.2.1.2.1, p. 257. A point on a discrete H-algebra has a nilpotent
parameter x. For every exponent killing x the truncated series computes its
value, and that value vanishes exactly at the origin. -/
theorem IntegralModel.discreteDivisionKernel (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+)
    {A : Type*} [CommRing A] [Algebra H A] (x : A) (k : ℕ) (hx : x ^ k = 0) :
    let φ := (M.idealHom (primeIdeal v ^ (n : ℕ))).toPowerSeries.map (algebraMap (𝓞 H) H)
    Polynomial.aeval x (φ.trunc k) = 0 ↔ x = 0 := by
  let I := primeIdeal v ^ (n : ℕ)
  let φ := (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) H)
  have h₀ : φ.constantCoeff = 0 := by
    simp only [φ, PowerSeries.constantCoeff_map, (M.idealHom I).zero_constantCoeff, map_zero]
  have h₁ : IsUnit (PowerSeries.coeff 1 φ) := by
    dsimp only [φ]
    rw [PowerSeries.coeff_map, idealHom_coeff_one M I]
    exact isUnit_iff_ne_zero.mpr (RingOfIntegers.coe_ne_zero_iff.mpr
      (idealPrincipalizer_ne_zero c I))
  have hs : PowerSeries.HasSubst (PowerSeries.C x) := ⟨k, hx⟩
  have hev := PowerSeries.subst_C_eq_C_aeval_trunc hx φ
  show Polynomial.aeval x (φ.trunc k) = 0 ↔ x = 0
  constructor
  · intro h
    have hz : φ.subst (PowerSeries.C x) = 0 := by rw [hev, h, map_zero]
    have hInv₀ : (φ.substInvOfIsUnit h₁).constantCoeff = 0 :=
      PowerSeries.constantCoeff_substInvOfIsUnit φ h₁
    have hi := congrArg (fun f : PowerSeries A ↦ (φ.substInvOfIsUnit h₁).subst f) hz
    rw [← PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' h₀) hs,
      φ.subst_substInvOfIsUnit_left h₀ h₁, PowerSeries.subst_X hs,
      PowerSeries.subst_zero_of_constantCoeff_zero hInv₀] at hi
    simpa only [map_eq_zero_iff _ PowerSeries.C_injective] using hi
  · rintro rfl
    have hz : φ.subst (PowerSeries.C (0 : A)) = 0 := by
      rw [map_zero, PowerSeries.subst_zero_of_constantCoeff_zero h₀]
    rw [hev] at hz
    exact (map_eq_zero_iff _ PowerSeries.C_injective).mp hz

end Division

section Two

local notation "D₂" => PowerSeries ℤ_[2] ⧸ Ideal.span
  {(2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ_[2])}
local notation "t₂" => Ideal.Quotient.mk (Ideal.span
  {(2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ_[2])}) PowerSeries.X

/-- Paper: Complete Example III.2.1.2.2, p. 257. The rational positive generators jointly give
the displayed logarithm and quadratic division equation at the prime of norm
two. The kernel contains the origin. On the discrete dual numbers the
nonzero nilpotent ε maps to 2ε. -/
theorem rationalDivisionWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v) (M : IntegralModel c),
      (∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧ v.asIdeal.absNorm = 2 ∧
      (∀ n : ℕ+, PowerSeries.coeff (n : ℕ) (idealLog c) = (n : ℚ)⁻¹) ∧
      M.divisionSeries s 1 = 2 * PowerSeries.X - PowerSeries.X ^ 2 ∧
      (M.divisionSeries s 1).map (IsLocalRing.residue _) ≠ 0 ∧
      M.divisionIdeal s 1 ≠ ⊥ ∧ M.divisionIdeal s 1 ≠ ⊤ ∧ Nonempty (M.divisionScheme s 1) ∧
      let x : DualNumber ℚ := DualNumber.eps
      let φ := (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 ℚ) ℚ)
      x ≠ 0 ∧ x ^ 2 = 0 ∧ Polynomial.aeval x (φ.trunc 2) = 2 * x ∧ 2 * x ≠ 0 := by
  obtain ⟨g, c, v, s, M, hc, hv, hφ, _⟩ := rationalLocalExample
  obtain ⟨g', c', hc', _, _, _, hlog, _⟩ := rationalExample
  have hone (z : 𝓞 ℚ) : RingOfIntegers.mapAlgEquiv (1 : Gal(ℚ/ℚ)) z = z :=
    RingOfIntegers.coe_injective (K := ℚ) rfl
  have hprod (vs : List (HeightOneSpectrum (𝓞 ℚ))) :
      (primePairProduct c vs).1 = (primePairProduct c' vs).1 := by
    induction vs with
    | nil => rfl
    | cons u vs ih =>
      have hσ : g.sigma (primeIdeal u) = 1 := Subsingleton.elim _ _
      have hσ' : g'.sigma (primeIdeal u) = 1 := Subsingleton.elim _ _
      simpa only [primePairProduct, List.foldr_cons, hσ, hσ', hc, hc', hone] using
        congrArg ((u.asIdeal.absNorm : 𝓞 ℚ) * ·) ih
  have hπ (I : nonZeroDivisors (Ideal (𝓞 ℚ))) :
      idealPrincipalizer c I = idealPrincipalizer c' I := by
    rw [idealPrincipalizer, idealPrincipalizer]
    exact hprod _
  have hL : idealLog c = idealLog c' := by
    simp only [idealLog, idealSum, hπ]
  have hpow : primeIdeal v ^ (1 : ℕ) = primeIdeal v := pow_one _
  have hpower := congrArg (fun I ↦ (M.idealHom I).toPowerSeries) hpow
  have hseries : M.divisionSeries s 1 = 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [IntegralModel.divisionSeries, show (↑(1 : ℕ+) : ℕ) = 1 from rfl, hpower, hφ]
    simp only [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_pow]
  have hres : (M.divisionSeries s 1).map (IsLocalRing.residue _) ≠ 0 := by
    rw [M.divisionSeries_reduction, hv]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  have hbot : M.divisionIdeal s 1 ≠ ⊥ := by
    intro h
    have hz := Ideal.span_singleton_eq_bot.mp h
    exact hres (by rw [hz, map_zero])
  have htop : M.divisionIdeal s 1 ≠ ⊤ := by
    intro h
    have hu := PowerSeries.isUnit_iff_constantCoeff.mp (Ideal.span_singleton_eq_top.mp h)
    rw [hseries, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X] at hu
    exact not_isUnit_zero (by simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero] using hu)
  refine ⟨g, c, v, s, M, hc, hv, fun n ↦ ?_, hseries, hres, hbot, htop, ?_, ?_⟩
  · rw [hL, hlog _ n.pos]
  · exact PrimeSpectrum.nonempty_iff_nontrivial.mpr (Ideal.Quotient.nontrivial_iff.mpr htop)
  · let x : DualNumber ℚ := DualNumber.eps
    have hx : x ≠ 0 := by
      intro h
      have h' := congrArg TrivSqZeroExt.snd h
      exact one_ne_zero h'
    refine ⟨hx, DualNumber.eps_pow_two, ?_, ?_⟩
    · have htr : PowerSeries.trunc 2 (PowerSeries.X ^ 2 : PowerSeries ℚ) = 0 := by
        simpa only [mul_one] using PowerSeries.trunc_X_pow_self_mul 2 (1 : PowerSeries ℚ)
      rw [hφ]
      simp only [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_pow]
      rw [htr, map_zero, sub_zero, ← map_ofNat PowerSeries.C 2,
        PowerSeries.trunc_C_mul, PowerSeries.trunc_X 0, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, map_ofNat]
    · intro h
      have h' := congrArg TrivSqZeroExt.snd h
      have hf : (2 : DualNumber ℚ).fst = 2 := rfl
      exact (by decide : (2 : ℚ) ≠ 0) (by
        simpa only [x, DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps,
          TrivSqZeroExt.snd_zero, hf, mul_one, mul_zero, add_zero] using h')

/-- Paper: Complete Example III.2.1.2.2, p. 257. Weierstrass division identifies the integral
power-series quotient with the stated polynomial quotient, preserving T. -/
theorem twoDivision_integral :
    let J := Ideal.span {(Polynomial.X * (Polynomial.X - 2) : Polynomial ℤ_[2])}
    ∃ e : D₂ ≃ₐ[ℤ_[2]] (Polynomial ℤ_[2] ⧸ J), e t₂ = Ideal.Quotient.mk J Polynomial.X := by
  let P : Polynomial ℤ_[2] := Polynomial.X * (Polynomial.X - 2)
  let I := IsLocalRing.maximalIdeal ℤ_[2]
  have hX : (Polynomial.X : Polynomial ℤ_[2]).IsDistinguishedAt I := by
    refine ⟨⟨?_⟩, Polynomial.monic_X⟩
    intro n hn
    rw [Polynomial.natDegree_X] at hn
    rw [show n = 0 by omega, Polynomial.coeff_X_zero]
    exact I.zero_mem
  have hsub : (Polynomial.X - Polynomial.C (2 : ℤ_[2])).IsDistinguishedAt I := by
    refine ⟨⟨?_⟩, Polynomial.monic_X_sub_C _⟩
    intro n hn
    rw [Polynomial.natDegree_X_sub_C] at hn
    rw [show n = 0 by omega, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub]
    exact I.neg_mem PadicInt.p_nonunit
  have hP : P.IsDistinguishedAt I := hX.mul hsub
  have h :
      (2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ_[2]).IsWeierstrassFactorization
        P (-1) := by
    refine ⟨hP, isUnit_one.neg, ?_⟩
    have htwo : ((2 : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) = 2 :=
      map_ofNat Polynomial.coeToPowerSeries.ringHom 2
    simp only [P, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, htwo]
    ring
  refine ⟨h.algEquivQuotient.symm, h.algEquivQuotient.injective ?_⟩
  rw [AlgEquiv.apply_symm_apply, PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply]
  rw [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X,
    Ideal.quotientEquivAlgOfEq_mk]

/-- Paper: Complete Example III.2.1.2.2, p. 257. Evaluation at zero and two splits the generic
fibre of the integral division algebra in this order. -/
theorem twoDivision_generic :
    ∃ e : (ℚ_[2] ⊗[ℤ_[2]] D₂) ≃ₐ[ℚ_[2]] ℚ_[2] × ℚ_[2],
      e (1 ⊗ₜ[ℤ_[2]] t₂) = (0, 2) := by
  obtain ⟨e, he⟩ := twoDivision_integral
  let P : Polynomial ℤ_[2] := Polynomial.X * (Polynomial.X - 2)
  let z : ℚ_[2] × ℚ_[2] := (0, 2)
  have ht : e t₂ = AdjoinRoot.root P := he
  have hzero : P.eval₂ (algebraMap ℤ_[2] (ℚ_[2] × ℚ_[2])) z = 0 := by
    have htwo : (2 : Polynomial ℤ_[2]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    dsimp only [P]
    rw [htwo, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, map_ofNat]
    ext <;> simp [z]
  let j := AdjoinRoot.liftAlgHom P (Algebra.ofId ℤ_[2] (ℚ_[2] × ℚ_[2])) z hzero
  let f := AlgHom.liftEquiv ℤ_[2] ℚ_[2] D₂ (ℚ_[2] × ℚ_[2]) (j.comp e.toAlgHom)
  have hf : f (1 ⊗ₜ[ℤ_[2]] t₂) = z := by
    dsimp only [f]
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact (congrArg j ht).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    refine ⟨algebraMap ℚ_[2] _ a + algebraMap ℚ_[2] _ ((b - a) / 2) *
      (1 ⊗ₜ[ℤ_[2]] t₂), ?_⟩
    rw [map_add, map_mul, f.commutes, f.commutes, hf]
    ext
    · simp [z]
    · simp only [z, Prod.snd_add, Prod.snd_mul, Prod.algebraMap_apply,
        Algebra.algebraMap_self_apply, div_mul_cancel₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
      ring
  have hmonic : P.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C _)
  have hdeg : P.natDegree = 2 := by
    dsimp only [P]
    rw [← map_ofNat Polynomial.C 2, Polynomial.natDegree_X_mul
      (Polynomial.monic_X_sub_C _).ne_zero, Polynomial.natDegree_X_sub_C]
  let b := ((AdjoinRoot.powerBasis' hmonic).basis.map e.symm.toLinearEquiv).baseChange ℚ_[2]
  have := Module.Finite.of_basis b
  have hdim : Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] D₂) =
      Module.finrank ℚ_[2] (ℚ_[2] × ℚ_[2]) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin, AdjoinRoot.powerBasis'_dim,
      hdeg, Module.finrank_prod,
      Module.finrank_self]
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mpr hs
  exact ⟨AlgEquiv.ofBijective f ⟨hi, hs⟩, hf⟩

/-- Paper: Complete Example III.2.1.2.2, p. 257. Over the field the factor 2 − T is a unit
and the formal quotient is the field via evaluation at the origin. -/
theorem twoDivision_formal :
    let J := Ideal.span {(2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ_[2])}
    IsUnit (2 - PowerSeries.X : PowerSeries ℚ_[2]) ∧
      ∃ e : (PowerSeries ℚ_[2] ⧸ J) ≃ₐ[ℚ_[2]] ℚ_[2],
        ∀ f, e (Ideal.Quotient.mk J f) = f.constantCoeff := by
  have hu : IsUnit (2 - PowerSeries.X : PowerSeries ℚ_[2]) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_ofNat,
      PowerSeries.constantCoeff_X, sub_zero]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hJ : Ideal.span {(2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ_[2])} =
      Ideal.span {PowerSeries.X} := by
    rw [show (2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ_[2]) =
      PowerSeries.X * (2 - PowerSeries.X) by ring, Ideal.span_singleton_mul_right_unit hu]
  refine ⟨hu, (Ideal.quotientEquivAlgOfEq ℚ_[2] hJ).trans
    (PowerSeries.quotientSpanXAlgEquiv ℚ_[2] ℚ_[2]), fun f ↦ ?_⟩
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, PowerSeries.quotientSpanXAlgEquiv_mk]

/-- Paper: Complete Example III.2.1.2.2, p. 257. The nonzero second root has powers tending
to zero over the 2-adic integers. -/
theorem twoDivision_secondRoot :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℤ_[2]) ^ n) Filter.atTop (nhds 0) ∧
      (2 : ℚ_[2]) ≠ 0 := by
  refine ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_, by norm_num⟩
  rw [show ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ from PadicInt.norm_p]
  norm_num

end Two

end Masullo.ADIII
