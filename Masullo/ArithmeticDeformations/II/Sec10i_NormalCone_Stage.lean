module

public import Masullo.ArithmeticDeformations.II.Sec10i_NormalCone_Conormal
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Smooth.Flat

/-!
ADII v1, proof of Theorem 10.5.1, pp. 37–38, lines 2938–2947 and
3007–3024. Complete, proof of Theorem I.1.6.3.1, p. 44, lines 3109–3141.
The constant family at every simplex is the base change of the same
smooth integral algebra. This supplies saturation and smoothness in
the computation of the normal bundle.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open _root_.Masullo.ADII.Affine
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

section Presentation

variable {ι T : Type} [CommRing T] (x : ι → T)

private theorem kernel_eq (R : Type) [CommRing R]
    (hx : Function.Surjective (aeval (R := ℤ) x)) :
    RingHom.ker (aeval (R := R) (fun i => (1 : R) ⊗ₜ[ℤ] x i)) =
      (RingHom.ker (aeval (R := ℤ) x)).map (MvPolynomial.map (algebraMap ℤ R)) := by
  let I := RingHom.ker (aeval (R := ℤ) x)
  let G := Algebra.Generators.ofSurjective x hx
  let Q : Algebra.Presentation ℤ T ι I :=
    { toGenerators := G
      relation := fun f => f.val
      span_range_relation_eq_ker := by
        rw [G.ker_eq_ker_aeval_val]
        change Ideal.span (Set.range (Subtype.val : I → MvPolynomial ι ℤ)) = I
        rw [Subtype.range_coe, Ideal.span_eq] }
  have hr : Set.range (fun f : I => MvPolynomial.map (algebraMap ℤ R) f.val) =
      MvPolynomial.map (algebraMap ℤ R) '' (I : Set (MvPolynomial ι ℤ)) := by
    ext z
    exact ⟨fun ⟨f, h⟩ => ⟨_, f.property, h⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
  change _ = Ideal.span (MvPolynomial.map (algebraMap ℤ R) '' (I : Set (MvPolynomial ι ℤ)))
  rw [← hr]
  exact (Q.span_range_relation_eq_ker_baseChange R).symm

private theorem retract_map (I : Ideal (MvPolynomial ι ℤ)) :
    (I.map (MvPolynomial.map (algebraMap ℤ S))).map
      (MvPolynomial.map (Polynomial.evalRingHom 0)) = I := by
  rw [Ideal.map_map]
  have h : (MvPolynomial.map (σ := ι) (Polynomial.evalRingHom (0 : ℤ))).comp
      (MvPolynomial.map (algebraMap ℤ S)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, map_C, map_C, RingHom.id_apply]
      exact congrArg C (DFunLike.congr_fun (Subsingleton.elim
        ((Polynomial.evalRingHom (0 : ℤ)).comp (algebraMap ℤ S)) (RingHom.id ℤ)) c)
    · intro i
      rw [RingHom.comp_apply, map_X, map_X, RingHom.id_apply]
  rw [h, Ideal.map_id]

private theorem regular_baseChange {V : Type} [CommRing V] [Module.Flat ℤ T]
    {t : V} (ht : IsLeftRegular t) : IsLeftRegular (algebraMap V (V ⊗[ℤ] T) t) := by
  let f := LinearMap.mulLeft ℤ t
  have h (x : V ⊗[ℤ] T) : f.rTensor T x = algebraMap V _ t * x := by
    induction x using TensorProduct.inductionOn with
    | tmul v a =>
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  intro x y he
  apply Module.Flat.rTensor_preserves_injective_linearMap f ht
  rw [h, h]
  exact he

end Presentation

variable (A : SmoothZ) (W : generatingSets A.obj)

local notation "P[" W "," n "," R "]" => MvPolynomial (Fin ((n+1)*Finset.card (Subtype.val W))) R
local notation "I[" W "," n "," R "]" =>
  (Ideal.map (MvPolynomial.map (algebraMap ℤ R)) (relations A W n))

/-- The label used to evaluate a block coordinate, ignoring its vertex. -/
@[expose] def blockValue (n : ℕ) (i : Fin ((n+1)*W.val.card)) : A.obj :=
  (W.val.equivFin.symm (finProdFinEquiv.symm i).2).val

private theorem block_onto (n : ℕ) :
    Function.Surjective (aeval (R := ℤ) (blockValue A W n)) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  apply top_unique
  rw [← W.property]
  apply Algebra.adjoin_mono
  intro x hx
  refine ⟨finProdFinEquiv (0, W.val.equivFin ⟨x, hx⟩), ?_⟩
  simp only [blockValue, Equiv.symm_apply_apply]

private theorem integral_kernel (n : ℕ) :
    relations A W n = RingHom.ker (aeval (R := ℤ) (blockValue A W n)) := by
  let U := (stage A W).blocks n
  have h : U.ε = aeval (R := S) (fun i => (1 : S) ⊗ₜ[ℤ] blockValue A W n i) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [show U = (stage A W).blocks n from rfl, ToricPresentation.blocks_eval,
      ToricPresentation.blockEval, aeval_X, aeval_X, stage_eval]
    rfl
  have hI : I[W,n,S] = U.J := (blocks_J A W n).symm
  rw [Masullo.ADII.Presentation.J, h] at hI
  have he : I[W,n,S] =
      (RingHom.ker (aeval (R := ℤ) (blockValue A W n))).map (MvPolynomial.map (algebraMap ℤ S)) :=
    hI.trans (kernel_eq _ S (block_onto A W n))
  exact (retract_map _).symm.trans
    ((congrArg (Ideal.map (MvPolynomial.map (Polynomial.evalRingHom (0 : ℤ)))) he).trans
      (retract_map _))

/-- The kernel on all blocks after any change of coefficients is generated
by the integral equations of the actual chart. -/
theorem block_kernel (R : Type) [CommRing R] (n : ℕ) :
    RingHom.ker (aeval (R := R) (fun i => (1 : R) ⊗ₜ[ℤ] blockValue A W n i)) = I[W,n,R] := by
  rw [integral_kernel]
  exact kernel_eq _ R (block_onto A W n)

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. The coefficient ring
of the normal bundle in each degree, identified with the constant family. -/
def coefficients (R : Type) [CommRing R] (n : ℕ) :
    (P[W,n,R] ⧸ I[W,n,R]) ≃ₐ[R] R ⊗[ℤ] A.obj :=
  (Ideal.quotientEquivAlgOfEq R (block_kernel A W R n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      ((Algebra.Generators.ofSurjective _ (block_onto A W n)).baseChange R).aeval_val_surjective)

/-- Each vertex gives the very same label in the base of the cone. -/
theorem coefficients_X (R : Type) [CommRing R] {n : ℕ} (p : Fin (n+1)) (i : Fin W.val.card) :
    coefficients A W R n (Ideal.Quotient.mk _ (X (finProdFinEquiv (p,i)))) =
      (1 : R) ⊗ₜ[ℤ] (W.val.equivFin.symm i).val := by
  rw [coefficients, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  change aeval (R := R) (fun j => (1 : R) ⊗ₜ[ℤ] blockValue A W n j)
    (X (finProdFinEquiv (p,i))) = _
  rw [aeval_X, blockValue, Equiv.symm_apply_apply]

private theorem saturated {V : Type} [CommRing V] (n : ℕ)
    {t : V} (ht : IsLeftRegular t) (f : P[W,n,V]) (hf : C t * f ∈ I[W,n,V]) :
    f ∈ I[W,n,V] := by
  have : Algebra.Smooth ℤ A.obj := A.property
  rw [← block_kernel, RingHom.mem_ker, map_mul, aeval_C] at hf
  rw [← block_kernel, RingHom.mem_ker]
  exact regular_baseChange (T := A.obj) ht (hf.trans (mul_zero _).symm)

local notation "B[" W "," n "," L "]" => (P[W,n,L] ⧸ I[W,n,L])
local notation "N[" W "," n "," L "]" =>
  SymmetricAlgebra B[W,n,L] (Ideal.Cotangent I[W,n,L])
local notation "D[" W "," n "," V "," s "]" => (PolynomialNerve.ring (chart V A W s) n)
local notation "modulo(" D "," t "," V ")" => (Ideal.span {algebraMap V D t})

/-- The class of an integral equation in the normal bundle algebra over
the coefficient ring `L`. -/
@[expose] def equation (L : Type) [CommRing L] {n : ℕ} (f : relations A W n) :
    N[W,n,L] :=
  SymmetricAlgebra.ι B[W,n,L] _ (I[W,n,L].toCotangent
    ⟨MvPolynomial.map (algebraMap ℤ L) f.val, Ideal.mem_map_of_mem _ f.property⟩)

/-- The pullback of a polynomial on the ambient space to the normal
bundle, through its base. -/
@[expose] def onBase (L : Type) [CommRing L] (n : ℕ) : P[W,n,L] →+* N[W,n,L] :=
  (algebraMap B[W,n,L] _).comp (Ideal.Quotient.mk _)

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. In every degree
of the original chart, over a parameter ring with flat quotient over
the integers, reduction gives the symmetric algebra of the conormal
of the simultaneous evaluation. -/
theorem exists_chartEquiv {V K L : Type} [CommRing V] [Field K] [Algebra V K]
    [CommRing L] [Module.Flat ℤ L] (π : V →+* L) (hπ : Function.Surjective π)
    (t : V) (hk : RingHom.ker π = Ideal.span {t}) (s : K) (hs : s = algebraMap V K t)
    (ht : s ≠ 0) (hi : Function.Injective (algebraMap V K)) (n : ℕ) :
    ∃ E : (D[W,n,V,s] ⧸ modulo(D[W,n,V,s],t,V)) ≃+* N[W,n,L],
      (∀ v, E (Ideal.Quotient.mk _ (algebraMap V _ v)) = onBase A W L n (C (π v))) ∧
      (∀ i, E (Ideal.Quotient.mk _ ⟨X i, (chart V A W s).hasX n i⟩) = onBase A W L n (X i)) ∧
      ∀ f : relations A W n, E (Ideal.Quotient.mk _ ⟨divided s f.val,
        Algebra.subset_adjoin (Or.inr ⟨_, f.property, rfl⟩)⟩) = equation A W L f := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth L B[W,n,L] :=
    Algebra.Smooth.of_equiv (coefficients A W L n).symm
  have reg : IsLeftRegular t := by
    intro y z h
    apply hi
    have H := congrArg (algebraMap V K) (show t * y = t * z from h)
    rw [map_mul, map_mul, ← hs] at H
    exact mul_left_cancel₀ ht H
  exact exists_normalEquiv π hπ t hk s hs ht hi _ _ rfl (saturated A W n reg)

end Masullo.ADII.Hab.PowerDescent.NormalCone
