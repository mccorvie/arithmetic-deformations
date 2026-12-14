module

public import Masullo.ArithmeticDeformations.II.Sec10i_NormalCone_Stage
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.Basic

/-!
ADII v1, proof of Theorem 10.5.1, pp. 37–38, lines 2969–2978 and 3020–3029.
Complete, Theorem I.3.1.3.1, p. 77, lines 5677–5685 and 5717–5724.
Polynomial translation coordinates commute with reduction. In normal
coordinates, changing vertices translates an equation by its differential.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open _root_.Masullo.ADII.Affine
open ToricPresentation (blockIndex)

section Reduction

variable {ι V B T H R : Type} [CommRing V] [CommRing B] [CommRing T] [CommRing H]
    [CommRing R] [Algebra V B] [Algebra V T]

local notation "J[" t "," B "]" => (Ideal.span {algebraMap V B t})

/-- Reduction of a polynomial presentation together with identifications
of its two special fibres. The defining rule applies to arbitrary polynomials. -/
theorem reduce_translation (t : V) (e : MvPolynomial ι B ≃ₐ[V] T)
    (a : (B ⧸ J[t,B]) ≃+* H) (b : (T ⧸ J[t,T]) ≃+* R) :
    ∃ E : MvPolynomial ι H ≃+* R, ∀ p,
      E (MvPolynomial.map (a.toRingHom.comp (Ideal.Quotient.mk _)) p) =
        b (Ideal.Quotient.mk _ (e p)) := by
  let f : B →+* H := a.toRingHom.comp (Ideal.Quotient.mk _)
  let g := MvPolynomial.map (σ := ι) f
  have hf : Function.Surjective f := a.surjective.comp Ideal.Quotient.mk_surjective
  have hg : Function.Surjective g := map_surjective _ hf
  have hk : RingHom.ker f = J[t,B] := by
    ext x
    exact (map_eq_zero_iff a a.injective).trans Ideal.Quotient.eq_zero_iff_mem
  have he : J[t,T] = (RingHom.ker g).map e.toRingEquiv.toRingHom := by
    rw [show RingHom.ker g = _ from MvPolynomial.ker_map f, hk, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton]
    have h : e (C (algebraMap V B t)) = algebraMap V T t := e.commutes t
    exact congrArg (fun x : T => Ideal.span {x}) h.symm
  let E := (g.quotientKerEquivOfSurjective hg).symm.trans
    ((Ideal.quotientEquiv _ _ e.toRingEquiv he).trans b)
  refine ⟨E, fun p => ?_⟩
  change E (g p) = _
  rw [RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply]
  rfl

end Reduction

section Derivative

/-- A derivation into a ring with a specified polynomial action is the
sum of the partial derivatives paired with the coordinate velocities. -/
theorem derivative_expansion {ι L B : Type} [Fintype ι] [CommRing L] [CommRing B]
    (x : MvPolynomial ι L →+* B) (d : MvPolynomial ι L →+ B)
    (hC : ∀ c, d (C c) = 0) (hd : ∀ f g, d (f * g) = x f * d g + x g * d f)
    (f : MvPolynomial ι L) :
    d f = ∑ i, x (pderiv i f) * d (X i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp only [hC, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    have aux : (∑ j, x (pderiv j (X i)) * d (X j)) = d (X i) := by
      rw [Finset.sum_eq_single i]
      · rw [pderiv_X_self, map_one, one_mul]
      · intro j _ h
        rw [pderiv_X_of_ne (Ne.symm h), map_zero, zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    simp only [hd, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    rw [hp, add_comm, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, mul_left_comm]
    · rw [← aux, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end Derivative

section Action

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj) (L : Type) [CommRing L] {n l : ℕ}
local notation "P[" k "," R "]" => MvPolynomial (Fin ((k+1)*Finset.card (Subtype.val W))) R
local notation "I[" k "]" => (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W k))
local notation "B[" k "]" => (P[k,L] ⧸ I[k])
local notation "N[" k "]" => SymmetricAlgebra B[k] (Ideal.Cotangent I[k])

/-- The displacement of a coordinate along two maps of vertex sets is
an integral equation. -/
theorem coordinate_difference (α β : Fin (n+1) → Fin (l+1)) (i : Fin ((n+1)*W.val.card)) :
    X (blockIndex β i) - X (blockIndex α i) ∈ relations A W l :=
  difference_mem A W _ _ _

/-- Paper: ADII v1, Theorem 10.5.1 (proof), p. 38. Translation of a normal
parameter is addition of `df(v)`. Here the two vertices can more generally
be any two substitutions of blocks, and `v` is their divided difference. -/
theorem equation_translate (α β : Fin (n+1) → Fin (l+1)) (f : relations A W n) :
    equation A W L ⟨_, relations_map A W β f.property⟩ =
      equation A W L ⟨_, relations_map A W α f.property⟩ +
      ∑ i, onBase A W L l (MvPolynomial.map (algebraMap ℤ L)
        (rename (blockIndex α) (pderiv i f.val))) *
          equation A W L ⟨_, coordinate_difference A W α β i⟩ := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth L B[l] := Algebra.Smooth.of_equiv (coefficients A W L l).symm
  obtain ⟨d, hd, _, hf⟩ := conormal_derivation I[l]
  let j (γ : Fin (n+1) → Fin (l+1)) : P[n,ℤ] →+* P[l,L] :=
    (MvPolynomial.map (algebraMap ℤ L)).comp (rename (blockIndex γ)).toRingHom
  let x := (onBase A W L l).comp (j α)
  have jX (γ : Fin (n+1) → Fin (l+1)) (i) : j γ (X i) = X (blockIndex γ i) := by
    simp only [j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      rename_X, map_X]
  have hbase : (onBase A W L l).comp (j β) = x := by
    apply MvPolynomial.ringHom_ext
    · exact fun c => DFunLike.congr_fun
        (Subsingleton.elim (((onBase A W L l).comp (j β)).comp C) (x.comp C)) c
    · intro i
      change onBase A W L l (j β (X i)) = onBase A W L l (j α (X i))
      rw [jX, jX]
      apply congrArg (algebraMap B[l] N[l])
      apply Ideal.Quotient.eq.mpr
      simpa only [map_sub, map_X] using Ideal.mem_map_of_mem
        (MvPolynomial.map (algebraMap ℤ L)) (coordinate_difference A W α β i)
  let δ := (d.comp (j β).toAddMonoidHom) - (d.comp (j α).toAddMonoidHom)
  have δC (c : ℤ) : δ (C c) = 0 := by
    change d (j β (C c)) - d (j α (C c)) = 0
    simp only [j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      rename_C, map_C, sub_self]
  have δmul (p q) : δ (p * q) = x p * δ q + x q * δ p := by
    have h (γ : Fin (n+1) → Fin (l+1)) (he : (onBase A W L l).comp (j γ) = x) :
        d (j γ (p * q)) = x p * d (j γ q) + x q * d (j γ p) := by
      rw [map_mul, hd, ← he]
      rfl
    change d (j β (p * q)) - d (j α (p * q)) =
      x p * (d (j β q) - d (j α q)) + x q * (d (j β p) - d (j α p))
    rw [h β hbase, h α rfl, mul_sub, mul_sub, add_sub_add_comm]
  have he (γ : Fin (n+1) → Fin (l+1)) :
      equation A W L ⟨_, relations_map A W γ f.property⟩ = d (j γ f.val) :=
    (hf ⟨_, Ideal.mem_map_of_mem _ (relations_map A W γ f.property)⟩).symm
  rw [he β, he α, ← sub_eq_iff_eq_add']
  change δ f.val = _
  rw [derivative_expansion x δ δC δmul]
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg (x (pderiv i f.val) * ·) ?_
  change d (j β (X i)) - d (j α (X i)) = _
  rw [jX, jX, ← map_sub]
  have h := hf ⟨_, Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℤ L))
    (coordinate_difference A W α β i)⟩
  refine Eq.trans (congrArg d ?_) h
  change _ = MvPolynomial.map (algebraMap ℤ L) (X (blockIndex β i) - X (blockIndex α i))
  rw [map_sub, map_X, map_X]

end Action
end Masullo.ADII.Hab.PowerDescent.NormalCone
