module

public import Masullo.AppendixA.SmallEtale.FormalLiftDescent
public import Masullo.AppendixA.SmallEtale.DifferentialOrder
import Masullo.AppendixA.SmallEtale.SheafifiedEnvelopes_Imports

/-! Complete, Appendix A.

ADI v1, §3.6. Affine sections of the envelope complexes after étale extension. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical TensorProduct
open Masullo.ADII (h jacksonComplex)
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Definition A.3.6.1, p. 500. A marked lift of the affine étale neighborhood
to the ordinary completion of the ambient polynomial algebra. Its reductions at
all ordinary precisions are étale, with the indicated maps on polynomials. -/
structure AmbientLift {X : AffineChart} (T : PolynomialPresentation X.ring) (W : (fibre X).Etale) where
  B : CommAlgCat.{0} S
  polynomial : P[T.vars] →ₐ[S] B
  complete : IsAdicComplete (T.ordinaryIdeal.map polynomial) B
  level : ∀ m : ℕ, (P[T.vars] ⧸ T.ordinaryIdeal^(m+1)) →+* (B ⧸ (T.ordinaryIdeal.map polynomial)^(m+1))
  etale : ∀ m, (level m).Etale
  spec : ∀ m p, level m (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (polynomial p)
  residual : (X.ring ⧸ hIdeal X.ring) →+* (B ⧸ T.ordinaryIdeal.map polynomial)
  residual_spec : ∀ p, residual (Ideal.Quotient.mk _ (T.data.ε p)) = Ideal.Quotient.mk _ (polynomial p)
  mark : W.left ≅ Spec (CommRingCat.of (B ⧸ T.ordinaryIdeal.map polynomial))
  mark_over : mark.hom ≫ Spec.map (CommRingCat.ofHom residual) = W.hom

/-- Paper: Complete Definition A.3.6.1, p. 500. These marked lifts exist on each affine object
of the small site of the special fibre. -/
theorem exists_ambientLift {X : AffineChart} (T : PolynomialPresentation X.ring) (W : (fibre X).AffineEtale) :
    Nonempty (AmbientLift T ((Scheme.AffineEtale.Spec _).obj W)) := by sorry

namespace AmbientLift
variable {X : AffineChart} {T : PolynomialPresentation X.ring} {W : (fibre X).Etale} (L : AmbientLift T W)
local notation "P" => P[T.vars]

/-- Paper: Complete Definition A.3.6.1, p. 500. Ambient scalars act via the lifted polynomial map. -/
instance instAlgebraPolynomial : Algebra P L.B := L.polynomial.toAlgebra

/-- Paper: Complete Proposition A.3.6.2, p. 500. Tensor the coefficient neighborhoods with the
lifted ambient algebra before taking the two-precision inverse limit. -/
@[expose] def levelModule (k : ℕ) := (T.data.level (k+1) (k+1)).baseChange L.B

/-- Paper: Complete Proposition A.3.6.2, p. 500. The extended finite quotients form a tower. -/
theorem level_anti : Antitone L.levelModule := fun _ _ hle ↦
  Submodule.baseChange_mono L.B
    (Presentation.level_anti T.data (Nat.succ_le_succ hle) (Nat.succ_le_succ hle))

/-- Paper: Complete Proposition A.3.6.2, p. 500. Completed mixed coefficients on the étale object. -/
@[expose] def coefficients := System.sections L.levelModule L.level_anti

/-- Paper: Complete (A.3.6.3), p. 501. An elementary tensor in the completed module, given at
each level by its residue class. -/
@[expose] def elementary (b : L.B) (v : T.data.mixedSpan) : L.coefficients :=
  ⟨fun k ↦ (L.levelModule k).mkQ (b ⊗ₜ[P] v), fun _ ↦ rfl⟩

/-- Paper: Complete Proposition A.3.6.2, p. 500. The lifted scaling, with its ordinary Jackson
derivative on the étale coefficient algebra. The residual map is the identity. -/
@[expose] def IsDifference (i : Fin T.vars) (α : L.B →ₐ[S] L.B) (D : L.B →ₗ[S] L.B) : Prop :=
  (∀ b, Ideal.Quotient.mk (T.ordinaryIdeal.map L.polynomial) (α b) = Ideal.Quotient.mk _ b) ∧
  (∀ j, let x := L.polynomial (MvPolynomial.X j)
        α x = if j = i then algebraMap S L.B Polynomial.X * x else x) ∧
  ∀ b, algebraMap S L.B h * L.polynomial (MvPolynomial.X i) * D b = α b - b

/-- Paper: Complete (A.3.6.3), p. 501. The unique continuous coordinate operator on the
limit obeys the twisted tensor product formula on elementary tensors. -/
theorem exists_partial (_hr : T.data.RegularEquations) (i : Fin T.vars) :
    ∃! F : L.coefficients →ₗ[S] L.coefficients,
      (∀ n, ∃ k, ∀ z : L.coefficients, z.val k = 0 → (F z).val n = 0) ∧
      ∃ α D, L.IsDifference i α D ∧ ∀ b v, F (L.elementary b v) =
        L.elementary (α b) ⟨localPartial i v.val, T.partial_mem i v⟩ + L.elementary (D b) v := by sorry

/-- Paper: Complete Proposition A.3.6.2, p. 500. Directional derivative on the étale coefficients. -/
def partialOp (hr : T.data.RegularEquations) (i : Fin T.vars) := (L.exists_partial hr i).exists.choose

/-- Paper: Complete Proposition A.3.6.2, p. 500. Commutation of the prolonged derivatives. -/
theorem commute (hr : T.data.RegularEquations) (i j : Fin T.vars) :
    Function.Commute (L.partialOp hr i) (L.partialOp hr j) := by sorry

/-- Paper: Complete Proposition A.3.6.2, p. 500. The complex on this affine étale neighborhood,
with the extended mixed coefficients and the prolonged Jackson differential. -/
@[expose] def complex (hr : T.data.RegularEquations) := jacksonComplex (L.partialOp hr) (L.commute hr)

end AmbientLift

section lwHelpers
open PowerSeries
open Masullo.ADII (jacksonDifferential)

local notation "Rx" => Polynomial ℤ
local notation "Bx" => PowerSeries (Polynomial ℤ)

private def lw_psi : Rx →+* Bx :=
  Polynomial.eval₂RingHom (Int.castRingHom _) ((1 + X) * C Polynomial.X)

private def lw_psi' : Polynomial Rx →+* Bx := Polynomial.eval₂RingHom lw_psi X

private theorem lw_psi'_X : lw_psi' Polynomial.X = X := by
  simp only [lw_psi', Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem lw_psi'_C (a : Rx) : lw_psi' (Polynomial.C a) = lw_psi a := by
  simp only [lw_psi', Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem lw_trunc_X_pow_mul (k : ℕ) (g : Bx) : trunc k (X ^ k * g) = 0 := by
  ext d
  rw [coeff_trunc, coeff_X_pow_mul']
  split_ifs with h1 h2 <;> first | rfl | omega

private theorem lw_eq_of_trunc {u v : Bx} (huv : ∀ n, trunc (n+1) u = trunc (n+1) v) : u = v := by
  refine PowerSeries.ext fun n => ?_
  have := congrArg (fun q : Polynomial Rx => q.coeff n) (huv n)
  simpa only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] using this

private theorem lw_psi'_trunc_congr {k : ℕ} {p p' : Polynomial Rx}
    (hp : trunc k (p : Bx) = trunc k (p' : Bx)) :
    trunc k (lw_psi' p) = trunc k (lw_psi' p') := by
  have hd : (Polynomial.X : Polynomial Rx) ^ k ∣ p - p' := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have := congrArg (fun q : Polynomial Rx => q.coeff d) hp
    simp only [coeff_trunc, hd, ↓reduceIte, Polynomial.coeff_coe] at this
    rw [Polynomial.coeff_sub, this, sub_self]
  obtain ⟨r, hr⟩ := hd
  have : lw_psi' p = lw_psi' p' + X ^ k * lw_psi' r := by
    rw [← sub_eq_iff_eq_add', ← map_sub, hr, map_mul, map_pow, lw_psi'_X]
  rw [this, map_add, lw_trunc_X_pow_mul, add_zero]

private def lw_alphaFun (f : Bx) : Bx := mk fun n => coeff n (lw_psi' (trunc (n+1) f))

private theorem lw_trunc_alphaFun (f : Bx) (n : ℕ) :
    trunc (n+1) (lw_alphaFun f) = trunc (n+1) (lw_psi' (trunc (n+1) f)) := by
  ext1
  refine Finsupp.ext fun m => ?_
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hm
  · rw [lw_alphaFun, coeff_mk]
    have h1 := lw_psi'_trunc_congr (k := m+1) (p := trunc (m+1) f) (p' := trunc (n+1) f)
      (by rw [trunc_trunc, trunc_trunc_of_le f (by omega)])
    have h2 := congrArg (fun q : Polynomial Rx => q.coeff m) h1
    simpa only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] using h2
  · rfl

private theorem lw_alphaFun_coe (p : Polynomial Rx) : lw_alphaFun p = lw_psi' p := by
  apply lw_eq_of_trunc
  intro n
  rw [lw_trunc_alphaFun]
  exact lw_psi'_trunc_congr (by rw [trunc_trunc])

private def lw_alphaRing : Bx →+* Bx where
  toFun := lw_alphaFun
  map_one' := by
    rw [← Polynomial.coe_one, lw_alphaFun_coe, map_one, Polynomial.coe_one]
  map_mul' f g := by
    apply lw_eq_of_trunc
    intro n
    rw [lw_trunc_alphaFun, ← trunc_trunc_mul_trunc (lw_alphaFun f), lw_trunc_alphaFun,
      lw_trunc_alphaFun, trunc_trunc_mul_trunc, ← map_mul]
    apply lw_psi'_trunc_congr
    rw [trunc_trunc, Polynomial.coe_mul, trunc_trunc_mul_trunc]
  map_zero' := by
    rw [← Polynomial.coe_zero, lw_alphaFun_coe, map_zero, Polynomial.coe_zero]
  map_add' f g := by
    apply lw_eq_of_trunc
    intro n
    rw [lw_trunc_alphaFun, map_add, map_add, map_add, map_add, lw_trunc_alphaFun,
      lw_trunc_alphaFun]

private theorem lw_alphaRing_X : lw_alphaRing X = X := by
  change lw_alphaFun X = X
  have := lw_alphaFun_coe Polynomial.X
  rwa [lw_psi'_X, Polynomial.coe_X] at this

private theorem lw_alphaRing_C (a : Rx) : lw_alphaRing (C a) = lw_psi a := by
  change lw_alphaFun (C a) = _
  have := lw_alphaFun_coe (Polynomial.C a)
  rwa [lw_psi'_C, Polynomial.coe_C] at this


private theorem lw_int_ext {T : Type*} [Ring T] (f g : Rx →+* T) (a : ℤ) :
    f (Polynomial.C a) = g (Polynomial.C a) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp Polynomial.C) (g.comp Polynomial.C)) a

private theorem lw_psi'_sub_mem (p : Polynomial Rx) :
    lw_psi' p - (p : Bx) ∈ Ideal.span {X * C Polynomial.X} := by
  rw [← Ideal.Quotient.eq]
  have hψ : (Ideal.Quotient.mk (Ideal.span {X * C Polynomial.X})).comp lw_psi =
      (Ideal.Quotient.mk (Ideal.span {X * C Polynomial.X})).comp (C : Rx →+* Bx) := by
    apply Polynomial.ringHom_ext (lw_int_ext _ _)
    simp only [RingHom.comp_apply, lw_psi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [Ideal.Quotient.eq, show (1 + X) * C Polynomial.X - C Polynomial.X =
      (X * C Polynomial.X : Bx) by ring]
    exact Ideal.subset_span rfl
  have : (Ideal.Quotient.mk (Ideal.span {X * C Polynomial.X})).comp lw_psi' =
      (Ideal.Quotient.mk (Ideal.span {X * C Polynomial.X})).comp
        (Polynomial.coeToPowerSeries.ringHom : Polynomial Rx →+* Bx) := by
    apply Polynomial.ringHom_ext
    · intro a
      have := RingHom.congr_fun hψ a
      simpa only [RingHom.comp_apply, lw_psi'_C, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C] using this
    · simp only [RingHom.comp_apply, lw_psi'_X, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
  exact RingHom.congr_fun this p

private theorem lw_dvd_of_coeff (g : Bx)
    (hg : ∀ n, ∃ k : Bx, coeff n g = coeff n (X * C Polynomial.X * k)) :
    X * C Polynomial.X ∣ g := by
  refine ⟨mk fun n => Polynomial.divX (coeff (n+1) g), PowerSeries.ext fun n => ?_⟩
  rcases n with _ | n
  · obtain ⟨k, hk⟩ := hg 0
    rw [hk, mul_assoc, mul_assoc, coeff_zero_X_mul, coeff_zero_X_mul]
  · obtain ⟨k, hk⟩ := hg (n+1)
    rw [mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk]
    have h0 : (coeff (n+1) g).coeff 0 = 0 := by
      rw [hk, mul_assoc, coeff_succ_X_mul, coeff_C_mul, Polynomial.coeff_X_mul_zero]
    conv_lhs => rw [← Polynomial.divX_mul_X_add (coeff (n+1) g), h0, map_zero, add_zero, mul_comm]

private theorem lw_dvd_alpha_sub (f : Bx) : X * C Polynomial.X ∣ lw_alphaRing f - f := by
  refine lw_dvd_of_coeff _ fun n => ?_
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (lw_psi'_sub_mem (trunc (n+1) f))
  refine ⟨k, ?_⟩
  change coeff n (lw_alphaFun f - f) = _
  rw [map_sub, lw_alphaFun, coeff_mk, ← coeff_coe_trunc_of_lt (f := f) (Nat.lt_succ_self n),
    ← map_sub, ← hk, mul_comm]

private def lw_sigma : S →+* Bx := Polynomial.eval₂RingHom (Int.castRingHom _) (1 + X)

private theorem lw_sigma_h : lw_sigma h = X := by
  simp only [lw_sigma, h, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one, add_sub_cancel_left]

private theorem lw_sigma_X : lw_sigma Polynomial.X = 1 + X := by
  simp only [lw_sigma, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem lw_alphaRing_sigma : lw_alphaRing.comp lw_sigma = lw_sigma := by
  apply Polynomial.ringHom_ext (lw_int_ext _ _)
  rw [RingHom.comp_apply, lw_sigma_X, map_add, map_one, lw_alphaRing_X]

private def lw_Dfun (f : Bx) : Bx := (lw_dvd_alpha_sub f).choose

private theorem lw_Dfun_spec (f : Bx) : X * C Polynomial.X * lw_Dfun f = lw_alphaRing f - f :=
  (lw_dvd_alpha_sub f).choose_spec.symm

private theorem lw_factor_ne_zero : (X * C Polynomial.X : Bx) ≠ 0 :=
  mul_ne_zero X_ne_zero fun h0 ↦ Polynomial.X_ne_zero (by rw [← coeff_zero_C (R := Rx) Polynomial.X, h0, map_zero])

private theorem lw_Dfun_add (f g : Bx) : lw_Dfun (f + g) = lw_Dfun f + lw_Dfun g := by
  apply mul_left_cancel₀ lw_factor_ne_zero
  rw [lw_Dfun_spec, mul_add, lw_Dfun_spec, lw_Dfun_spec, map_add]
  ring

private theorem lw_Dfun_mul_sigma (s : S) (f : Bx) : lw_Dfun (lw_sigma s * f) = lw_sigma s * lw_Dfun f := by
  apply mul_left_cancel₀ lw_factor_ne_zero
  rw [lw_Dfun_spec, mul_left_comm, lw_Dfun_spec, map_mul, ← RingHom.comp_apply lw_alphaRing,
    lw_alphaRing_sigma]
  ring

private def lw_B : Type := Bx

private instance lw_instCommRing : CommRing lw_B := inferInstanceAs (CommRing Bx)

private instance lw_instAlgebra : Algebra S lw_B := RingHom.toAlgebra lw_sigma

private def lw_alpha : lw_B →ₐ[S] lw_B :=
  { lw_alphaRing with
    commutes' := fun s => RingHom.congr_fun lw_alphaRing_sigma s }

private def lw_D : lw_B →ₗ[S] lw_B where
  toFun := lw_Dfun
  map_add' := lw_Dfun_add
  map_smul' s f := by
    rw [RingHom.id_apply]
    exact lw_Dfun_mul_sigma s f

private theorem lw_algebraMap (s : S) : algebraMap S lw_B s = lw_sigma s := rfl

private def lw_x : lw_B := (C Polynomial.X : Bx)

private theorem lw_D_spec (f : lw_B) :
    algebraMap S lw_B h * lw_x * lw_D f = lw_alpha f - f := by
  rw [lw_algebraMap, lw_sigma_h]
  exact lw_Dfun_spec f

private def lw_X : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩

private def lw_pres : Presentation P[1] lw_X.ring where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[1])
  ε := AlgHom.id S P[1]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private theorem lw_pres_ε : lw_pres.ε = AlgHom.id S P[1] := rfl

private instance lw_instIsEmptyArity : IsEmpty (Fin lw_pres.arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private instance lw_instIsEmptyAux :
    IsEmpty {j : Fin 1 // j ∉ Set.range (Function.Embedding.refl (Fin 1))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

private def lw_T : FramedPresentation lw_X.chart where
  toPolynomialPresentation := ⟨1, lw_pres, (toric_polynomial (Fin 1)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ lw_instIsEmptyArity lw_instIsEmptyAux
  extendsChart := by
    change (AlgHom.id S P[1]).comp (MvPolynomial.rename id) = (Graph.identityChart 1).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
  jacobian := by
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private def lw_poly : P[1] →ₐ[S] lw_B :=
  @MvPolynomial.aeval S lw_B (Fin 1) _ _ lw_instAlgebra fun _ ↦ lw_x

private def lw_polyR : P[1] →+* Bx := lw_poly.toRingHom

private theorem lw_polyR_C (s : S) : lw_polyR (MvPolynomial.C s) = lw_sigma s :=
  lw_poly.commutes s

private theorem lw_poly_X (i : Fin 1) : lw_poly (MvPolynomial.X i) = lw_x :=
  MvPolynomial.aeval_X _ _

private theorem lw_polyR_X (i : Fin 1) : lw_polyR (MvPolynomial.X i) = C Polynomial.X :=
  lw_poly_X i

private def lw_lam : Polynomial Rx →+* P[1] :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom P[1]) (MvPolynomial.X 0))
    (MvPolynomial.C h)

private def lw_mu : P[1] →+* Polynomial Rx :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom _) (1 + Polynomial.X))
    fun _ ↦ Polynomial.C Polynomial.X

private theorem lw_lam_X : lw_lam Polynomial.X = MvPolynomial.C h := by
  simp only [lw_lam, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem lw_lam_mu (p : P[1]) : lw_lam (lw_mu p) = p := by
  have hC : (lw_lam.comp lw_mu).comp MvPolynomial.C = (MvPolynomial.C : S →+* P[1]) := by
    apply Polynomial.ringHom_ext (lw_int_ext _ _)
    simp only [RingHom.comp_apply, lw_mu, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_add, map_one, lw_lam_X, h, map_sub]
    ring
  have : lw_lam.comp lw_mu = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext (fun r ↦ RingHom.congr_fun hC r)
    intro i
    rw [Fin.fin_one_eq_zero i]
    simp only [RingHom.comp_apply, lw_mu, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      lw_lam, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.id_apply]
  exact RingHom.congr_fun this p

private theorem lw_poly_lam (p : Polynomial Rx) : lw_polyR (lw_lam p) = (p : Bx) := by
  have hC : (lw_polyR.comp lw_lam).comp Polynomial.C =
      (Polynomial.coeToPowerSeries.ringHom : Polynomial Rx →+* Bx).comp Polynomial.C := by
    apply Polynomial.ringHom_ext (lw_int_ext _ _)
    simp only [RingHom.comp_apply, lw_lam, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, lw_polyR_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  have : lw_polyR.comp lw_lam = Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext (fun a ↦ RingHom.congr_fun hC a)
    rw [RingHom.comp_apply, lw_lam_X, lw_polyR_C, lw_sigma_h,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  exact RingHom.congr_fun this p

private theorem lw_poly_eq_mu (p : P[1]) : lw_polyR p = (lw_mu p : Bx) := by
  conv_lhs => rw [← lw_lam_mu p]
  exact lw_poly_lam _

private theorem lw_core_inj (n : ℕ) (p : P[1]) (hp : lw_polyR p ∈ Ideal.span {(X : Bx) ^ n}) :
    p ∈ Ideal.span {MvPolynomial.C h ^ n} := by
  rw [Ideal.mem_span_singleton] at hp ⊢
  rw [lw_poly_eq_mu] at hp
  have hd : (Polynomial.X : Polynomial Rx) ^ n ∣ lw_mu p := Polynomial.X_pow_dvd_iff.2 fun d hd ↦ by
    rw [← Polynomial.coeff_coe]
    exact PowerSeries.X_pow_dvd_iff.1 hp d hd
  obtain ⟨r, hr⟩ := hd
  exact ⟨lw_lam r, by rw [← lw_lam_mu p, hr, map_mul, map_pow, lw_lam_X]⟩

private theorem lw_core_surj (n : ℕ) (b : Bx) : ∃ a, lw_polyR a - b ∈ Ideal.span {(X : Bx) ^ n} :=
  ⟨lw_lam (trunc n b), by
    rw [lw_poly_lam, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, coeff_coe_trunc_of_lt hd, sub_self]⟩

private theorem lw_quotientMap_bijective {A B' : Type*} [CommRing A] [CommRing B'] (f : A →+* B')
    (I : Ideal A) (J : Ideal B') (hIJ : I ≤ J.comap f) (hinj : ∀ a, f a ∈ J → a ∈ I)
    (hsurj : ∀ b, ∃ a, f a - b ∈ J) : Function.Bijective (Ideal.quotientMap J f hIJ) := by
  refine ⟨Ideal.quotientMap_injective' fun a ha ↦ hinj a ha, fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := hsurj b
  exact ⟨Ideal.Quotient.mk I a, by rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]; exact ha⟩

private def lw_t : lw_B := (X : Bx)

private def lw_polyT : MvPolynomial (Fin lw_T.vars) S →ₐ[S] lw_B := lw_poly

private theorem lw_ordinaryIdeal :
    lw_T.ordinaryIdeal = Ideal.span {(MvPolynomial.C h : MvPolynomial (Fin lw_T.vars) S)} := by
  change hIdeal P[1] ⊔ RingHom.ker (AlgHom.id S P[1]).toRingHom = _
  rw [(RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id, sup_bot_eq, hIdeal,
    MvPolynomial.algebraMap_eq]
  rfl

private theorem lw_map_ideal : lw_T.ordinaryIdeal.map lw_polyT = Ideal.span {lw_t} := by
  rw [lw_ordinaryIdeal, Ideal.map_span, Set.image_singleton]
  congr 2
  exact (lw_polyR_C h).trans lw_sigma_h

private theorem lw_le_comap (m : ℕ) : lw_T.ordinaryIdeal ^ (m+1) ≤
    ((lw_T.ordinaryIdeal.map lw_polyT) ^ (m+1)).comap lw_polyT.toRingHom := fun a ha ↦ by
  rw [Ideal.mem_comap, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

private def lw_level (m : ℕ) : (MvPolynomial (Fin lw_T.vars) S ⧸ lw_T.ordinaryIdeal ^ (m+1)) →+*
    (lw_B ⧸ (lw_T.ordinaryIdeal.map lw_polyT) ^ (m+1)) :=
  Ideal.quotientMap _ lw_polyT.toRingHom (lw_le_comap m)

private theorem lw_level_bijective (m : ℕ) : Function.Bijective (lw_level m) := by
  refine lw_quotientMap_bijective _ _ _ _ (fun a ha ↦ ?_) (fun b ↦ ?_)
  · rw [lw_map_ideal, Ideal.span_singleton_pow] at ha
    rw [lw_ordinaryIdeal, Ideal.span_singleton_pow]
    exact lw_core_inj (m+1) a ha
  · rw [lw_map_ideal, Ideal.span_singleton_pow]
    exact lw_core_surj (m+1) b

private theorem lw_hIdeal_le : hIdeal lw_X.ring ≤
    (lw_T.ordinaryIdeal.map lw_polyT).comap lw_polyT.toRingHom := fun a ha ↦ by
  have ha' : (a : MvPolynomial (Fin lw_T.vars) S) ∈ lw_T.ordinaryIdeal := by
    rw [lw_ordinaryIdeal]
    rw [hIdeal] at ha
    exact ha
  exact Ideal.mem_map_of_mem _ ha'

private def lw_residual : (lw_X.ring ⧸ hIdeal lw_X.ring) →+* (lw_B ⧸ lw_T.ordinaryIdeal.map lw_polyT) :=
  Ideal.quotientMap _ lw_polyT.toRingHom lw_hIdeal_le

private theorem lw_residual_bijective : Function.Bijective lw_residual := by
  refine lw_quotientMap_bijective _ _ _ _ (fun a ha ↦ ?_) (fun b ↦ ?_)
  · rw [lw_map_ideal, ← pow_one lw_t] at ha
    have := lw_core_inj 1 a ha
    rw [pow_one] at this
    rw [hIdeal]
    exact this
  · rw [lw_map_ideal, ← pow_one lw_t]
    exact lw_core_surj 1 b

private def lw_e := RingEquiv.ofBijective lw_residual lw_residual_bijective

private def lw_W : (fibre lw_X).Etale := Scheme.Etale.mk (𝟙 (fibre lw_X))

private theorem lw_spec_inv {A B' : Type} [CommRing A] [CommRing B'] (e : A ≃+* B') :
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
      𝟙 (Spec (CommRingCat.of A)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.symm_toRingHom_comp_toRingHom,
    CommRingCat.ofHom_id, Spec.map_id]

private theorem lw_spec_inv' {A B' : Type} [CommRing A] [CommRing B'] (e : A ≃+* B') :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      𝟙 (Spec (CommRingCat.of B')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom,
    CommRingCat.ofHom_id, Spec.map_id]

private def lw_mark : lw_W.left ≅ Spec (CommRingCat.of (lw_B ⧸ lw_T.ordinaryIdeal.map lw_polyT)) where
  hom := Spec.map (CommRingCat.ofHom lw_e.symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom lw_residual)
  hom_inv_id := lw_spec_inv lw_e
  inv_hom_id := lw_spec_inv' lw_e

private theorem lw_complete : IsAdicComplete (lw_T.ordinaryIdeal.map lw_polyT) lw_B := by
  rw [lw_map_ideal]
  exact (inferInstance : IsAdicComplete (Ideal.span {(X : Bx)}) Bx)

private def lw_L : AmbientLift lw_T.toPolynomialPresentation lw_W where
  B := CommAlgCat.of S lw_B
  polynomial := lw_polyT
  complete := lw_complete
  level := lw_level
  etale m := RingHom.Etale.of_bijective (lw_level_bijective m)
  spec _ _ := rfl
  residual := lw_residual
  residual_spec _ := rfl
  mark := lw_mark
  mark_over := lw_mark.hom_inv_id

private theorem lw_algebraMap_h : algebraMap S lw_B h = lw_t := lw_sigma_h

private theorem lw_alpha_x : lw_alpha lw_x = algebraMap S lw_B Polynomial.X * lw_x := by
  change lw_alphaRing (C Polynomial.X) = lw_sigma Polynomial.X * C Polynomial.X
  rw [lw_alphaRing_C, lw_sigma_X]
  simp only [lw_psi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

private def lw_i : Fin lw_T.vars := ⟨0, Nat.one_pos⟩

private instance lw_instSubsingletonVars : Subsingleton (Fin lw_T.vars) :=
  inferInstanceAs (Subsingleton (Fin 1))

private theorem lw_poly_i : lw_L.polynomial (MvPolynomial.X lw_i) = lw_x := lw_poly_X 0

private theorem lw_alpha_mk (b : lw_B) :
    Ideal.Quotient.mk (lw_T.ordinaryIdeal.map lw_polyT) (lw_alpha b) =
      Ideal.Quotient.mk (lw_T.ordinaryIdeal.map lw_polyT) b := by
  rw [Ideal.Quotient.eq, lw_map_ideal, Ideal.mem_span_singleton, ← lw_D_spec, lw_algebraMap_h,
    mul_assoc]
  exact dvd_mul_right _ _

private theorem lw_polyT_i : lw_polyT (MvPolynomial.X lw_i) = lw_x := lw_poly_X 0

private theorem lw_alpha_poly : lw_alpha (lw_polyT (MvPolynomial.X lw_i)) =
    algebraMap S lw_B Polynomial.X * lw_polyT (MvPolynomial.X lw_i) := by
  rw [lw_polyT_i]
  exact lw_alpha_x

private theorem lw_D_spec_i (b : lw_B) :
    algebraMap S lw_B h * lw_polyT (MvPolynomial.X lw_i) * lw_D b = lw_alpha b - b := by
  rw [lw_polyT_i]
  exact lw_D_spec b

private theorem lw_isDifference : lw_L.IsDifference lw_i lw_alpha lw_D := by
  refine ⟨fun b ↦ lw_alpha_mk b, fun j ↦ ?_, fun b ↦ lw_D_spec_i b⟩
  obtain rfl : j = lw_i := Subsingleton.elim _ _
  intro x
  exact lw_alpha_poly.trans (ite_eq_left_of_eq_true _ _ (eq_self _)).symm

private theorem lw_cancel {d a p : Bx} (hp : p = C Polynomial.X)
    (h1 : lw_sigma h * p * d = a - p) (h2 : a = lw_sigma Polynomial.X * p) : d = 1 := by
  rw [h2, hp, lw_sigma_h, lw_sigma_X] at h1
  apply mul_left_cancel₀ lw_factor_ne_zero
  rw [h1]
  ring

private theorem lw_difference_x {α : lw_L.B →ₐ[S] lw_L.B} {D : lw_L.B →ₗ[S] lw_L.B}
    (hd : lw_L.IsDifference lw_i α D) : D (lw_L.polynomial (MvPolynomial.X lw_i)) = 1 :=
  lw_cancel lw_polyT_i (hd.2.2 _) ((hd.2.1 lw_i).trans (ite_eq_left_of_eq_true _ _ (eq_self _)))

local notation "PT" => MvPolynomial (Fin lw_T.vars) S

private theorem lw_qInt_ne_zero (n : ℕ) : ADII.qInt (n+1) ≠ 0 := by
  intro h0
  have := qInt_eval_one (n+1)
  rw [h0, Polynomial.eval_zero] at this
  omega

private theorem lw_scalarDenoms_le : scalarDenoms PT ≤ nonZeroDivisors PT := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨n, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [MvPolynomial.algebraMap_eq, Ne, MvPolynomial.C_eq_zero]
  exact lw_qInt_ne_zero n

private def lw_g0 : lw_T.data.mixedSpan := lw_T.data.generator fun _ ↦ 0

private theorem lw_mixed (ν : Fin lw_T.data.arity → ℕ) : lw_T.data.mixed ν = 1 := by
  have : ν = fun _ ↦ 0 := funext fun i ↦ absurd i.2 (Nat.not_lt_zero _)
  rw [this, Presentation.mixed_zero]

private theorem lw_g0_val : lw_g0.val = 1 := lw_mixed fun _ ↦ 0

private theorem lw_span_exists (v : lw_T.data.mixedSpan) : ∃ p : PT, p • lw_g0 = v := by
  have hv : v.val ∈ Submodule.span PT {(1 : Localization (scalarDenoms PT))} := by
    refine Submodule.span_le.2 ?_ v.2
    rintro _ ⟨ν, rfl⟩
    rw [lw_mixed]
    exact Submodule.subset_span rfl
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 hv
  refine ⟨p, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, lw_g0_val, hp]

private theorem lw_smul_g0_injective :
    Function.Injective (LinearMap.toSpanSingleton PT lw_T.data.mixedSpan lw_g0) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  have := congrArg Subtype.val hp
  rw [LinearMap.toSpanSingleton_apply, Submodule.coe_smul, lw_g0_val, Algebra.smul_def, mul_one,
    ZeroMemClass.coe_zero] at this
  exact IsLocalization.injective _ lw_scalarDenoms_le (this.trans (map_zero _).symm)

private def lw_ellEquiv : PT ≃ₗ[PT] lw_T.data.mixedSpan :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton PT _ lw_g0)
    ⟨lw_smul_g0_injective, fun v ↦ lw_span_exists v⟩

private def lw_ell : lw_T.data.mixedSpan →ₗ[PT] PT := lw_ellEquiv.symm.toLinearMap

private theorem lw_ell_g0 : lw_ell lw_g0 = 1 := by
  rw [lw_ell, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq]
  change lw_g0 = (1 : PT) • lw_g0
  rw [one_smul]

private def lw_Phi : lw_L.B ⊗[PT] lw_T.data.mixedSpan →ₗ[lw_L.B] lw_L.B :=
  (TensorProduct.AlgebraTensorModule.rid PT lw_L.B lw_L.B).toLinearMap ∘ₗ
    lw_ell.baseChange lw_L.B

private def lw_tL : lw_L.B := lw_t

private def lw_J : Ideal lw_L.B := Ideal.span {lw_tL}

private def lw_Psi := lw_J.mkQ ∘ₗ lw_Phi

private theorem lw_Psi_tmul (b : lw_L.B) (v : lw_T.data.mixedSpan) :
    lw_Psi (b ⊗ₜ v) = lw_J.mkQ (lw_ell v • b) := rfl

private theorem lw_tail : lw_T.data.tail 1 = ⊥ := by
  rw [Presentation.tail, Submodule.span_eq_bot]
  rintro _ ⟨ν, hν, rfl⟩
  exfalso
  have : ∑ i, ν i = 0 := Finset.sum_eq_zero fun i _ ↦ absurd i.2 (Nat.not_lt_zero _)
  simp only [Set.mem_ofPred_eq] at hν
  omega

private theorem lw_polyT_h : lw_polyT (algebraMap S PT h) = lw_t :=
  (lw_polyT.commutes h).trans lw_algebraMap_h

private theorem lw_level_le_ker : lw_L.levelModule 0 ≤ LinearMap.ker lw_Psi := by
  change (lw_T.data.level 1 1).baseChange lw_L.B ≤ _
  rw [Submodule.baseChange_le_iff_le_comap]
  intro v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  rw [lw_tail] at hz
  obtain ⟨z', hz', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
  rw [Submodule.mem_bot] at hz'
  subst hz'
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  rw [smul_zero, add_zero, Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_ker,
    TensorProduct.mk_apply, lw_Psi_tmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    map_smul, smul_eq_mul, Algebra.smul_def, mul_one, map_mul, pow_one]
  refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
  exact lw_polyT_h

private theorem lw_t_not_dvd_one : ¬ lw_tL ∣ 1 := fun h0 ↦ by
  have := PowerSeries.X_dvd_iff.1 (show (X : Bx) ∣ 1 from h0)
  rw [map_one] at this
  exact one_ne_zero this

private theorem lw_elementary_ne : lw_L.elementary 1 lw_g0 ≠ 0 := by
  intro H
  have h0 : (lw_L.levelModule 0).mkQ (1 ⊗ₜ lw_g0) = 0 :=
    congrArg (fun z : lw_L.coefficients ↦ z.val 0) H
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have h1 := lw_level_le_ker h0
  rw [LinearMap.mem_ker, lw_Psi_tmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, lw_ell_g0,
    one_smul, lw_J, Ideal.mem_span_singleton] at h1
  exact lw_t_not_dvd_one h1

private theorem lw_jackson_one : ADII.jacksonPolynomial lw_i (1 : PT) = 0 := by
  have := ADII.jacksonPolynomial_X_pow lw_i 0
  rw [pow_zero] at this
  rw [this, ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, map_zero, zero_mul]

private theorem lw_localPartial_one : localPartial lw_i lw_g0.val = 0 := by
  have := localPartial_fraction lw_i (1 : PT) 1
  dsimp only at this
  rw [IsLocalization.mk'_one, map_one, lw_jackson_one, IsLocalization.mk'_zero] at this
  rw [lw_g0_val]
  exact this

private theorem lw_elementary_zero (b : lw_L.B) : lw_L.elementary b 0 = 0 := by
  apply Subtype.ext
  funext k
  change (lw_L.levelModule k).mkQ (b ⊗ₜ (0 : lw_T.data.mixedSpan)) = 0
  rw [TensorProduct.tmul_zero, map_zero]

private theorem lw_partial_x :
    lw_L.partialOp lw_T.regular lw_i (lw_L.elementary (lw_L.polynomial (MvPolynomial.X lw_i)) lw_g0) =
      lw_L.elementary 1 lw_g0 := by
  obtain ⟨-, α, D, hd, hF⟩ := (lw_L.exists_partial lw_T.regular lw_i).exists.choose_spec
  have e0 : ∀ hp, (⟨localPartial lw_i lw_g0.val, hp⟩ : lw_T.data.mixedSpan) = 0 :=
    fun _ ↦ Subtype.ext lw_localPartial_one
  have h := hF (lw_L.polynomial (MvPolynomial.X lw_i)) lw_g0
  rw [lw_difference_x hd, e0, lw_elementary_zero, zero_add] at h
  exact h

private theorem lw_jackson_zero {k : ℕ} {M : Type*} [AddCommGroup M] [Module S M]
    (F : Fin k → M →ₗ[S] M) (a : M) (J : Fin 1 ↪o Fin k) :
    jacksonDifferential F 0 (fun _ ↦ a) J = F (J 0) a := by
  simp only [jacksonDifferential, LinearMap.pi_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, LinearMap.comp_apply, LinearMap.proj_apply, Fin.val_zero, pow_zero, one_smul]

private theorem lw_d_ne : (lw_L.complex lw_T.regular).d 0 1 ≠ 0 := by
  intro eq
  have hd0 : (lw_L.complex lw_T.regular).d 0 (0 + 1) =
      ModuleCat.ofHom (jacksonDifferential (lw_L.partialOp lw_T.regular) 0) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin lw_T.vars) → lw_L.coefficients))
      (fun b ↦ ModuleCat.ofHom (jacksonDifferential (lw_L.partialOp lw_T.regular) b)) 0
  have he : ModuleCat.ofHom (jacksonDifferential (lw_L.partialOp lw_T.regular) 0) = 0 :=
    hd0.symm.trans eq
  have hz : jacksonDifferential (lw_L.partialOp lw_T.regular) 0 = 0 := by
    simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_zero] using congrArg ModuleCat.Hom.hom he
  let ω : (Fin 0 ↪o Fin lw_T.vars) → lw_L.coefficients :=
    fun _ ↦ lw_L.elementary (lw_L.polynomial (MvPolynomial.X lw_i)) lw_g0
  let J : Fin 1 ↪o Fin lw_T.vars := (OrderIso.refl (Fin 1)).toOrderEmbedding
  have ev := congrFun (LinearMap.congr_fun hz ω) J
  rw [lw_jackson_zero] at ev
  change lw_L.partialOp lw_T.regular lw_i
    (lw_L.elementary (lw_L.polynomial (MvPolynomial.X lw_i)) lw_g0) = 0 at ev
  rw [lw_partial_x] at ev
  exact lw_elementary_ne ev

end lwHelpers

/-- Paper: Complete Proposition A.3.6.2, p. 500. On the identity neighborhood of the affine line
the coefficient tensor, scaled parameter and differential are nonzero. -/
theorem ambient_line_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    let W := Scheme.Etale.mk (𝟙 (fibre X))
    ∃ (T : FramedPresentation X.chart) (L : AmbientLift T.toPolynomialPresentation W)
      (i : Fin T.vars) (α : L.B →ₐ[S] L.B) (D : L.B →ₗ[S] L.B),
      L.IsDifference i α D ∧ D (L.polynomial (MvPolynomial.X i)) = 1 ∧
      L.elementary 1 (T.data.generator (fun _ ↦ 0)) ≠ 0 ∧
      (L.complex T.regular).d 0 1 ≠ 0 :=
  ⟨lw_T, lw_L, lw_i, lw_alpha, lw_D, lw_isDifference, lw_difference_x lw_isDifference,
    lw_elementary_ne, lw_d_ne⟩

end Masullo.ADI.EtaleSite
