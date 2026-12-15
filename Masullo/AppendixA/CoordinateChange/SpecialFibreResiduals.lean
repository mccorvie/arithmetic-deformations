module

public import Masullo.AppendixA.Envelopes.Hyperbola
public import Masullo.AppendixA.Envelopes.StandardEtale
public import Masullo.AppendixA.CoordinateChange.OrderedFamilies
public import Masullo.AppendixA.SmallEtale.NonaffineDescent
public import Masullo.AppendixA.SmallEtale.TranspositionHomotopy
import Masullo.AppendixA.CoordinateChange.SpecialFibreResiduals_Imports

/-! Complete, Appendix A.

ADI v1 §3. Independence of étale coordinates and affine functoriality. -/

public section
noncomputable section
namespace Masullo.ADI
open CochainComplex CategoryTheory
open scoped Classical TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Lemma A.3.2.4, p. 470. The special fibre of every graph roof is ordinary
pullback of de Rham forms. The comparisons depend on the polynomial factors alone
and are simultaneous for all substitutions, including noninvertible substitutions. -/
theorem Graph.pullback_special_fibre :
    let red := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} (Polynomial.evalRingHom (1 : ℤ))).functor
    let Q := DerivedCategory.Q (C := ModuleCat.{0} S)
    let emb := ComplexShape.embeddingUpNat
    let dr := fun n ↦ KaehlerDifferential.deRhamComplex ℤ (P[n] ⧸ hIdeal P[n])
    ∃ e : ∀ n : ℕ, red.obj (Q.obj ((Graph.identityChart n).complex.extend emb)) ≅
        DerivedCategory.Q.obj ((dr n).extend emb),
      ∀ (n k : ℕ) (a : Fin k → P[n]),
        let X : AffineChart := ⟨CommAlgCat.of S P[k],k,Graph.identityChart k⟩
        let Y : AffineChart := ⟨CommAlgCat.of S P[n],n,Graph.identityChart n⟩
        let u := (EtaleSite.exists_fibreMap (X := X) (Y := Y) (Graph.substitution a)).exists.choose
        red.map (Graph.pullback a) ≫ (e n).hom =
          (e k).hom ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap (EtaleSite.ordinaryMap u) emb) := by sorry

/-- Paper: Complete Proposition A.3.1.7, p. 467. The ordinary PD envelope itself is the special
fibre of the h-completed graph coefficients. The map on mixed symbols uses its
divided powers and the kernel consists precisely of the h-multiples. -/
theorem Graph.special_fibre_pd {d e : ℕ} (a : Fin e → P[d]) :
    let A := P[d+e]
    let E := (Graph.presentation a).classicalEnvelope
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    ∃ ρ : AdicCompletion (hIdeal A) (Graph.span a) →+ E.object,
      Function.Surjective ρ ∧ (∀ b : A, ∀ z, ρ (b • z) = red b * ρ z) ∧
      (∀ z, ρ z = 0 ↔ ∃ y, z = (algebraMap S A ADII.h) • y) ∧
      ∀ ν, ρ (AdicCompletion.of (hIdeal A) _ (Graph.basisVector a ν)) =
        ∏ j, E.object.dividedPowers.dpow (ν j) (red (Graph.equation a j)) := by sorry

section

open TauCeti

private theorem ts_lambda_two_add {R : Type*} [CommRing R] (Λ : PreLambdaStructure R) (u v : R) :
    Λ.lambda 2 (u + v) = Λ.lambda 2 u + u * v + Λ.lambda 2 v := by
  rw [Λ.lambda_add]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Λ.lambda_zero, Λ.lambda_one, one_mul, mul_one]
  ring

private theorem ts_jackson_monomial (m : Fin 1 →₀ ℕ) (c : S) :
    ADII.jacksonPolynomial 0 (MvPolynomial.monomial m c) =
      ADII.qInt (m 0) • MvPolynomial.monomial (m - Finsupp.single 0 1) c := by
  exact Finsupp.lsum_single S (fun d : Fin 1 →₀ ℕ =>
    ADII.qInt (d 0) • MvPolynomial.monomial (d - Finsupp.single 0 1)) m c

private theorem ts_qInt_two : ADII.qInt 2 = 1 + Polynomial.X := by
  simp only [ADII.qInt_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    zero_add]

end

/-- Paper: Complete Example A.3.2.3, p. 469. The integral quadratic numerator and the discrepancy
in differentiating a translated square. These use the ordinary toric structures on
both polynomial factors. -/
theorem Graph.translation_square :
    let t : P[1] := MvPolynomial.X 0
    let a : Fin 1 → P[1] := fun _ ↦ t+1
    let f := Graph.equation a 0
    let x := Graph.left 1 1 t
    let loc := algebraMap P[2] (Localization (scalarDenoms P[2]))
    let hA : P[2] := MvPolynomial.C ADII.h
    loc (MvPolynomial.C (1+Polynomial.X)) * Graph.symbol a 0 2 =
      loc (f^2-hA*(x+1)*f-hA*x) ∧
      (MvPolynomial.C (ADII.qInt 2) * (t+1)) - ADII.jacksonPolynomial 0 ((t+1)^2) =
        MvPolynomial.C ADII.h := by
  intro t a f x loc hA
  refine ⟨?_, ?_⟩
  · let U := Graph.presentation a
    let Y : P[1 + 1] := MvPolynomial.X (Fin.natAdd 1 0)
    have hx : x = MvPolynomial.X (Fin.castAdd 1 0) := by
      simp only [x, t, Graph.left, MvPolynomial.rename_X]
    have hf : f = Y + (-x + -1) := by
      simp only [f, Graph.equation, Y, x, map_add, map_one, a]
      ring
    have hker : f ∈ RingHom.ker U.ε.toRingHom := by
      rw [(Graph.presentation_spec a).1, Graph.ker_augment]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hp := U.power_two f hker
    have hlx : U.lambda.IsLine x := hx ▸ (Graph.presentation_spec a).2.2 _
    have hlY : U.lambda.IsLine Y := (Graph.presentation_spec a).2.2 _
    have hl2 : U.lambda.lambda 2 f = x ^ 2 + x + 1 - Y * (x + 1) := by
      rw [hf, ts_lambda_two_add, ts_lambda_two_add, hlY.lambda_eq_zero le_rfl, hlx.lambda_neg,
        U.special.isLine_one.lambda_neg]
      ring
    rw [← ts_qInt_two, Graph.symbol, ← MvPolynomial.algebraMap_eq]
    refine hp.trans (congrArg _ ?_)
    rw [hl2, MvPolynomial.algebraMap_eq, hf]
    ring
  · have hsq : (t + 1) ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 +
        MvPolynomial.monomial (Finsupp.single 0 1) 2 + MvPolynomial.monomial 0 1 := by
      rw [← MvPolynomial.C_apply, ← MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_mul_X_eq_monomial]
      simp only [t, map_ofNat, map_one]
      ring
    rw [hsq, map_add, map_add, ts_jackson_monomial, ts_jackson_monomial, ts_jackson_monomial]
    simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, zero_tsub,
      ← Finsupp.single_tsub]
    have h0 : ADII.qInt 0 = 0 := by
      simp only [ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty]
    have h1 : ADII.qInt 1 = 1 := by
      simp only [ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
    rw [h0, h1, zero_smul, add_zero, one_smul, show (2:ℕ) - 1 = 1 from rfl,
      MvPolynomial.smul_monomial, ← MvPolynomial.C_mul_X_eq_monomial, Nat.sub_self,
      Finsupp.single_zero, ← MvPolynomial.C_apply, ts_qInt_two, ADII.h]
    simp only [t, smul_eq_mul, mul_one, map_add, map_one, map_sub, map_ofNat]
    ring

/-- Paper: Complete Proposition A.3.3.15, p. 477. On the ordinary special fibre the inverse
of the section is restriction to the closed subscheme. It kills all mixed symbols
of positive degree and sends the ambient exterior generators to their residual
differentials in R/hR. -/
theorem FramedPresentation.special_restriction {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    {g : Chart S R d} (T : FramedPresentation g) :
    let q := Polynomial.evalRingHom (1 : ℤ)
    letI : Algebra S ℤ := q.toAlgebra
    let F := (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)
    let dr := KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R)
    let red := Ideal.Quotient.mk (hIdeal R)
    ∃ f : F.obj T.complex ⟶ dr, QuasiIso f ∧ QuasiIso (F.map T.j ≫ f) ∧
      ∀ r (J : Fin r ↪o Fin T.vars) (p : P[T.vars]) (ν : Fin T.data.arity → ℕ),
        let z : T.complex.X r := fun I ↦ if I = J then p • T.data.toCompleted (T.data.generator ν) else 0
        f.f r ((1 : ℤ) ⊗ₜ[S] z) =
          if ν = 0 then red (T.data.ε p) • exteriorPower.ιMulti (R ⧸ hIdeal R) r
            (fun j ↦ KaehlerDifferential.D ℤ _ (red (T.data.ε (MvPolynomial.X (J j))))) else 0 := by sorry

section
local notation "Ih" => Ideal.span (Set.singleton ADII.h)

private theorem haw_h_not_mem : ADII.h ∉ (Ih) ^ 2 := by
  intro hm
  have hsq : (Ih) ^ 2 = Ideal.span {ADII.h ^ 2} := Ideal.span_singleton_pow ADII.h 2
  rw [hsq, Ideal.mem_span_singleton] at hm
  have hne : ADII.h ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hnu : ¬ IsUnit ADII.h := Polynomial.not_isUnit_X_sub_C 1
  obtain ⟨c, hc⟩ := hm
  have h1 : ADII.h * (ADII.h * c) = ADII.h * 1 := by rw [← mul_assoc, ← pow_two, ← hc, mul_one]
  exact hnu (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hne h1))

private theorem haw_smul_of_ne_zero {M : Type*} [AddCommGroup M] [Module S M]
    (φ : M →ₗ[S] S ⧸ (Ih) ^ 2) (m : M) (hm : φ m = 1) :
    algebraMap S (AdicCompletion (Ih) S) ADII.h • AdicCompletion.of (Ih) M m ≠ 0 := by
  intro h0
  rw [algebraMap_smul, ← map_smul] at h0
  have h1 := congrArg (AdicCompletion.eval (Ih) M 2) h0
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  have h2 : φ (ADII.h • m) = 0 := by
    refine Submodule.smul_induction_on h1 (fun r hr n _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul]
    · rw [map_add, hx, hy, add_zero]
  rw [map_smul, hm, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at h2
  exact haw_h_not_mem h2

end


/-- Paper: Complete Proposition A.3.5.3, p. 498. On the polynomial line multiplication by h
on the chart sheaf is nonzero and its cone computes the ordinary de Rham fibre. -/
theorem EtaleSite.h_action_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    let emb := ComplexShape.embeddingUpNat
    ∃ (Ω : EtaleSite.OrdinaryForms (EtaleSite.fibre X)) (L : EtaleSite.AugmentedChart X Ω),
      let K := L.object.left.extend emb
      ∃ (u : K ⟶ K) (p : mappingCone u ⟶ Ω.complex.extend emb),
        EtaleSite.IsHAction K u ∧ u ≠ 0 ∧ QuasiIso p ∧
          mappingCone.inr u ≫ p = HomologicalComplex.extendMap L.object.hom emb := by
  intro A X emb
  obtain ⟨Ω⟩ := EtaleSite.ordinaryForms_nonempty (EtaleSite.fibre X)
  obtain ⟨L, -, t, p, ht, hp, hcomm⟩ := EtaleSite.sheaf_derived_fibre X Ω
  refine ⟨Ω, L, t, p, ht, ?_, hp, hcomm⟩
  rintro rfl
  let V := AlgebraicGeometry.Scheme.Etale.mk (𝟙 (EtaleSite.fibre X))
  let i := L.object.left.extendXIso emb (i' := 0) (i := 0) rfl
  let y0 : (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
      X.chart.complex |>.X 0 := AdicCompletion.of _ _ (fun _ ↦ 1)
  let y : (L.object.left.X 0).obj.obj (Opposite.op V) := L.atGlobal.hom.f 0 y0
  have h1 := ht 0 V (i.inv.hom.app (Opposite.op V) y)
  simp only [HomologicalComplex.zero_f, ObjectProperty.zero_hom, Limits.zero_app,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  have hii : ∀ z, i.hom.hom.app (Opposite.op V) (i.inv.hom.app (Opposite.op V) z) = z := by
    intro z
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, i.inv_hom_id]
    rfl
  have h2 := congrArg (i.hom.hom.app (Opposite.op V)) h1
  rw [map_zero, map_smul, hii] at h2
  have h3 : L.atGlobal.hom.f 0
      (algebraMap S (AdicCompletion (Ideal.span (Set.singleton ADII.h)) S) ADII.h • y0) = 0 := by
    rw [map_smul]; exact h2.symm
  have h4 := congrArg (L.atGlobal.inv.f 0) h3
  have hGi : L.atGlobal.hom ≫ L.atGlobal.inv = 𝟙 _ := Iso.hom_inv_id _
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, hGi, HomologicalComplex.id_f,
    ConcreteCategory.id_apply, map_zero] at h4
  have hle : (hIdeal A) ^ 2 ≤ ((Ideal.span (Set.singleton ADII.h)) ^ 2).comap
      (MvPolynomial.aeval (fun _ ↦ (0 : S)) : A →ₐ[S] S) := by
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_comap, map_pow, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) 2
  let ψ := (Ideal.quotientMapₐ ((Ideal.span (Set.singleton ADII.h)) ^ 2)
    (MvPolynomial.aeval (fun _ ↦ (0 : S)) : A →ₐ[S] S) hle).comp
      ((AdicCompletion.evalₐ (hIdeal A) 2).restrictScalars S)
  let φ : ((Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal A) A) →ₗ[S] _ := ψ.toLinearMap ∘ₗ
    LinearMap.proj (φ := fun _ ↦ AdicCompletion (hIdeal A) A)
      (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin 1)
  exact haw_smul_of_ne_zero φ _ (map_one ψ) h4

end Masullo.ADI
