module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Base
public import Masullo.ArithmeticDeformations.IV.Sec2a
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! §II.3.7.1. Twisted polynomial presentation of the uncompleted Adams pullback
`C ⊗[A₀, σ] R` over `B`, where `C = B ⧸ J` (in particular `C = B ⧸ (d)`), before
`p`-adic completion.

This module establishes:
1. Ordinary base change of a polynomial presentation `A₀[V] → R` along an arbitrary
   coefficient homomorphism `σ : A₀ →+* C`, with no flatness assumption on `σ`.
2. Lifting of the presentation across a coefficient surjection `π : B →+* C`, describing
   the kernel by `ker π` (or `(d)` when `ker π = (d)`) together with lifts of the
   base-changed equations, and via a ring-homomorphic lift square when available.
3. Duplicated vertex indexing `ι × V₀` and simplicial degree `Fin (n + 1) × V₀`, verifying
   that all copies of a generator map to the same coordinate and decomposing the kernel
   into base equations at vertex `0` plus explicit non-redundant duplication equations
   `X (k.succ, j) - X (0, j)`.
4. Finite generation of the presentation kernel (from either a Noetherian base or finite
   presentation of `R`), separated from smoothness / local regularity under base change.
5. Specialization to the completed base `CompletedBase G p` and Adams residue map `σₚ`
   of §II.3.7.1, matching the scalar action of `adamsPullback` before `p`-completion and
   supplying the presentation hypotheses of `completedDivision_marked`. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open scoped TensorProduct

section BaseChange

variable {A₀ C R V : Type*} [CommRing A₀] [CommRing C] [Algebra A₀ C]
  [CommRing R] [Algebra A₀ R]

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. The base-changed polynomial evaluation
`C[V] → C ⊗[A₀] R` sending `X i` to `1 ⊗ v i`. -/
@[expose] def baseChangeEval (v : V → R) : MvPolynomial V C →ₐ[C] C ⊗[A₀] R :=
  MvPolynomial.aeval (fun i => (1 : C) ⊗ₜ[A₀] v i)

/-- On constants, `baseChangeEval` is the left algebra map `C → C ⊗[A₀] R`. -/
theorem baseChangeEval_C (v : V → R) (c : C) :
    baseChangeEval (A₀ := A₀) (C := C) v (MvPolynomial.C c) = algebraMap C (C ⊗[A₀] R) c :=
  MvPolynomial.aeval_C _ c

/-- On variables, `baseChangeEval` sends `X i` to `1 ⊗ v i`. -/
theorem baseChangeEval_X (v : V → R) (i : V) :
    baseChangeEval (A₀ := A₀) (C := C) v (MvPolynomial.X i) = (1 : C) ⊗ₜ[A₀] v i :=
  MvPolynomial.aeval_X _ i

/-- Base-changing a polynomial over `A₀` and evaluating in `C ⊗[A₀] R` agrees with
evaluating in `R` and embedding via `includeRight`. -/
theorem baseChangeEval_map (v : V → R) (f : MvPolynomial V A₀) :
    baseChangeEval (A₀ := A₀) (C := C) v (MvPolynomial.map (algebraMap A₀ C) f) =
      Algebra.TensorProduct.includeRight (MvPolynomial.aeval (R := A₀) v f) := by
  have h : (baseChangeEval (A₀ := A₀) (C := C) v).toRingHom.comp
      (MvPolynomial.map (algebraMap A₀ C)) =
      Algebra.TensorProduct.includeRight.toRingHom.comp
        (MvPolynomial.aeval (R := A₀) v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.map_C, baseChangeEval_C, MvPolynomial.aeval_C,
        Algebra.TensorProduct.includeRight_apply]
      rw [← IsScalarTower.algebraMap_apply A₀ C (C ⊗[A₀] R),
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.map_X, baseChangeEval_X, MvPolynomial.aeval_X,
        Algebra.TensorProduct.includeRight_apply]
  exact RingHom.congr_fun h f

/-- Surjectivity of `MvPolynomial.aeval v` is equivalent to `Set.range v` generating `R`
as an `A₀`-algebra. -/
theorem aeval_surjective_iff_adjoin_range_eq_top (v : V → R) :
    Function.Surjective (MvPolynomial.aeval (R := A₀) v) ↔
      Algebra.adjoin A₀ (Set.range v) = ⊤ := by
  rw [← AlgHom.range_eq_top, Algebra.adjoin_range_eq_range_aeval]

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. Surjectivity of a polynomial presentation is preserved
under arbitrary scalar extension `A₀ → C`, with no flatness assumption. -/
theorem baseChangeEval_surjective (v : V → R)
    (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v)) :
    Function.Surjective (baseChangeEval (A₀ := A₀) (C := C) v) := by
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul c r =>
    obtain ⟨f, rfl⟩ := hv r
    refine ⟨MvPolynomial.C c * MvPolynomial.map (algebraMap A₀ C) f, ?_⟩
    rw [map_mul, baseChangeEval_C, baseChangeEval_map, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ p q⟩

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. The kernel of the base-changed presentation
`C[V] → C ⊗[A₀] R` is the extension of the kernel of `A₀[V] → R` along `A₀ → C`.
This uses only the tensor-product universal property and requires no flatness on `A₀ → C`. -/
theorem ker_baseChangeEval (v : V → R)
    (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v)) :
    RingHom.ker (baseChangeEval (A₀ := A₀) (C := C) v).toRingHom =
      (RingHom.ker (MvPolynomial.aeval (R := A₀) v).toRingHom).map
        (MvPolynomial.map (algebraMap A₀ C)) := by
  set α : MvPolynomial V A₀ →ₐ[A₀] R := MvPolynomial.aeval v
  set ψ : MvPolynomial V C →ₐ[C] C ⊗[A₀] R := baseChangeEval (A₀ := A₀) (C := C) v
  set K₀ : Ideal (MvPolynomial V A₀) := RingHom.ker α.toRingHom
  set K_C : Ideal (MvPolynomial V C) := K₀.map (MvPolynomial.map (algebraMap A₀ C))
  apply le_antisymm
  · let Q := MvPolynomial V C ⧸ K_C
    let q : MvPolynomial V C →ₐ[C] Q := Ideal.Quotient.mkₐ C K_C
    let l : C →ₐ[A₀] Q :=
      (Algebra.ofId C Q).restrictScalars A₀
    let m : MvPolynomial V A₀ →ₐ[A₀] Q :=
      (q.restrictScalars A₀).comp (MvPolynomial.mapAlgHom (Algebra.ofId A₀ C))
    have hm : ∀ f ∈ K₀, m f = 0 := fun f hf => by
      change Ideal.Quotient.mk K_C (MvPolynomial.map (algebraMap A₀ C) f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf)
    let r : R →ₐ[A₀] Q :=
      (Ideal.Quotient.liftₐ K₀ m hm).comp (Ideal.quotientKerAlgEquivOfSurjective hv).symm.toAlgHom
    have hr (f : MvPolynomial V A₀) :
        r (α f) = Ideal.Quotient.mk K_C (MvPolynomial.map (algebraMap A₀ C) f) := by
      change Ideal.Quotient.liftₐ K₀ m hm
        ((Ideal.quotientKerAlgEquivOfSurjective hv).symm (α f)) = _
      have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hv).symm (α f) =
          Ideal.Quotient.mk K₀ f :=
        (Ideal.quotientKerAlgEquivOfSurjective hv).injective (by
          rw [AlgEquiv.apply_symm_apply]
          rfl)
      rw [hsymm]
      rfl
    let φ : C ⊗[A₀] R →ₐ[A₀] Q := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
    have hcomp : φ.toRingHom.comp ψ.toRingHom = Ideal.Quotient.mk K_C := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ψ,
          baseChangeEval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          φ, Algebra.TensorProduct.lift_tmul, map_one, mul_one, l, AlgHom.coe_restrictScalars',
          Algebra.ofId_apply]
        rfl
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ψ,
          baseChangeEval_X, φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        simpa only [α, MvPolynomial.aeval_X, MvPolynomial.map_X] using hr (MvPolynomial.X i)
    intro z hz
    have hq0 : Ideal.Quotient.mk K_C z = 0 := by
      rw [← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hz, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
  · refine Ideal.map_le_iff_le_comap.mpr ?_
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      baseChangeEval_map]
    have h0 : MvPolynomial.aeval (R := A₀) v f = 0 := RingHom.mem_ker.mp hf
    rw [h0, map_zero]

/-- Smoothness of `R` over `A₀` passes to the base change `C ⊗[A₀] R` over `C`
without flatness on `A₀ → C`. This records the local regularity property separately
from global finite generation of a presentation kernel. -/
theorem baseChange_smooth [Algebra.Smooth A₀ R] : Algebra.Smooth C (C ⊗[A₀] R) :=
  inferInstance

end BaseChange

section LiftedPresentation

variable {A₀ B C R V : Type*} [CommRing A₀] [CommRing B] [CommRing C] [Algebra A₀ C]
  [CommRing R] [Algebra A₀ R]

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. Polynomial presentation `B[V] → C ⊗[A₀] R` lifted along
a coefficient ring homomorphism `π : B →+* C` (typically `B → B ⧸ (d)`). -/
@[expose] def twistedPresentation (π : B →+* C) (v : V → R) :
    MvPolynomial V B →+* C ⊗[A₀] R :=
  (baseChangeEval (A₀ := A₀) (C := C) v).toRingHom.comp (MvPolynomial.map π)

/-- On constants, `twistedPresentation` applies `π` and embeds into the left tensor factor. -/
theorem twistedPresentation_C (π : B →+* C) (v : V → R) (b : B) :
    twistedPresentation (A₀ := A₀) π v (MvPolynomial.C b) =
      algebraMap C (C ⊗[A₀] R) (π b) := by
  simp only [twistedPresentation, RingHom.comp_apply, MvPolynomial.map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, baseChangeEval_C]

/-- On variables, `twistedPresentation` sends `X i` to `1 ⊗ v i`. -/
theorem twistedPresentation_X (π : B →+* C) (v : V → R) (i : V) :
    twistedPresentation (A₀ := A₀) π v (MvPolynomial.X i) = (1 : C) ⊗ₜ[A₀] v i := by
  simp only [twistedPresentation, RingHom.comp_apply, MvPolynomial.map_X,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, baseChangeEval_X]

/-- Explicit `eval₂Hom` formula for `twistedPresentation`. -/
theorem twistedPresentation_eq_eval₂Hom (π : B →+* C) (v : V → R) :
    twistedPresentation (A₀ := A₀) π v =
      MvPolynomial.eval₂Hom ((algebraMap C (C ⊗[A₀] R)).comp π)
        (fun i => (1 : C) ⊗ₜ[A₀] v i) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [twistedPresentation_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  · intro i
    rw [twistedPresentation_X, MvPolynomial.eval₂Hom_X']

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. The lifted polynomial presentation `B[V] → C ⊗[A₀] R` is
surjective whenever `π : B →+* C` and `A₀[V] → R` are surjective. -/
theorem twistedPresentation_surjective (π : B →+* C) (hπ : Function.Surjective π)
    (v : V → R) (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v)) :
    Function.Surjective (twistedPresentation (A₀ := A₀) π v) :=
  (baseChangeEval_surjective v hv).comp (MvPolynomial.map_surjective π hπ)

private theorem ker_comp_of_surjective {P Q Y : Type*} [CommRing P] [CommRing Q] [CommRing Y]
    {q : P →+* Q} (hq : Function.Surjective q) (ψ : Q →+* Y) (L : Ideal P)
    (hL : L.map q = RingHom.ker ψ) :
    RingHom.ker (ψ.comp q) = RingHom.ker q ⊔ L := by
  apply le_antisymm
  · intro x hx
    have hqx : q x ∈ L.map q := hL.symm ▸ RingHom.mem_ker.mpr hx
    obtain ⟨u, hu, hqu⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hqx
    have hdiff : x - u ∈ RingHom.ker q :=
      RingHom.mem_ker.mpr (by rw [map_sub, hqu, sub_self])
    rw [← sub_add_cancel x u]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff) (Ideal.mem_sup_right hu)
  · refine sup_le ?_ ?_
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
    · intro x hx
      have hqx : q x ∈ RingHom.ker ψ := hL ▸ Ideal.mem_map_of_mem q hx
      exact RingHom.mem_ker.mpr (RingHom.mem_ker.mp hqx)

/-- Kernel of `twistedPresentation` given any ideal `L ⊆ B[V]` whose reduction modulo `ker π`
equals the base-changed kernel in `C[V]`. -/
theorem ker_twistedPresentation_of_image (π : B →+* C) (hπ : Function.Surjective π)
    (v : V → R) (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v))
    (L : Ideal (MvPolynomial V B))
    (hL : L.map (MvPolynomial.map π) =
      (RingHom.ker (MvPolynomial.aeval (R := A₀) v).toRingHom).map
        (MvPolynomial.map (algebraMap A₀ C))) :
    RingHom.ker (twistedPresentation (A₀ := A₀) π v) =
      (RingHom.ker π).map MvPolynomial.C ⊔ L := by
  rw [twistedPresentation,
    ker_comp_of_surjective (MvPolynomial.map_surjective π hπ) _ L
      (hL.trans (ker_baseChangeEval v hv).symm),
    MvPolynomial.ker_map]

/-- Existence of polynomial lifts to `B[V]` for any family of base-changed equations. -/
theorem exists_lifts_of_baseChange (π : B →+* C) (hπ : Function.Surjective π)
    {E : Type*} (g₀ : E → MvPolynomial V A₀) :
    ∃ g : E → MvPolynomial V B,
      ∀ e, MvPolynomial.map π (g e) = MvPolynomial.map (algebraMap A₀ C) (g₀ e) := by
  have hsurj : ∀ e, ∃ f : MvPolynomial V B,
      MvPolynomial.map π f = MvPolynomial.map (algebraMap A₀ C) (g₀ e) :=
    fun e => MvPolynomial.map_surjective π hπ _
  exact Classical.axiomOfChoice hsurj

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. Kernel of `B[V] → C ⊗[A₀] R` described by `ker π`
and lifts of a generating family for the base-changed equations. -/
theorem ker_twistedPresentation_of_lifts (π : B →+* C) (hπ : Function.Surjective π)
    (v : V → R) (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v))
    {E : Type*} (g₀ : E → MvPolynomial V A₀)
    (hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) v).toRingHom = Ideal.span (Set.range g₀))
    (g : E → MvPolynomial V B)
    (hg : ∀ e, MvPolynomial.map π (g e) = MvPolynomial.map (algebraMap A₀ C) (g₀ e)) :
    RingHom.ker (twistedPresentation (A₀ := A₀) π v) =
      (RingHom.ker π).map MvPolynomial.C ⊔ Ideal.span (Set.range g) := by
  apply ker_twistedPresentation_of_image π hπ v hv
  rw [hg₀, Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext hg)

/-- When `A₀ → C` is lifted by a ring homomorphism `φ : A →+* B` along a surjection
`π_A : A →+* A₀`, the kernel of `B[V] → C ⊗[A₀] R` is generated by `ker π` together with
the `MvPolynomial.map φ`-image of the lifted augmentation kernel in `A[V]`. -/
theorem ker_twistedPresentation_of_liftHom {A : Type*} [CommRing A]
    (π_A : A →+* A₀) (hπ_A : Function.Surjective π_A)
    (π : B →+* C) (hπ : Function.Surjective π)
    (φ : A →+* B) (hsq : π.comp φ = (algebraMap A₀ C).comp π_A)
    (v : V → R) (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v)) :
    RingHom.ker (twistedPresentation (A₀ := A₀) π v) =
      (RingHom.ker π).map MvPolynomial.C ⊔
        (RingHom.ker ((MvPolynomial.aeval (R := A₀) v).toRingHom.comp
          (MvPolynomial.map π_A))).map (MvPolynomial.map φ) := by
  apply ker_twistedPresentation_of_image π hπ v hv
  have hmap_comp : (MvPolynomial.map (σ := V) π).comp (MvPolynomial.map φ) =
      (MvPolynomial.map (algebraMap A₀ C)).comp (MvPolynomial.map π_A) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (RingHom.congr_fun hsq a)
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X]
  rw [Ideal.map_map, hmap_comp, ← Ideal.map_map]
  have hker : (RingHom.ker ((MvPolynomial.aeval (R := A₀) v).toRingHom.comp
      (MvPolynomial.map π_A))).map (MvPolynomial.map π_A) =
      RingHom.ker (MvPolynomial.aeval (R := A₀) v).toRingHom := by
    rw [← RingHom.comap_ker]
    exact Ideal.map_comap_of_surjective _ (MvPolynomial.map_surjective π_A hπ_A) _
  rw [hker]

/-- Prepend the constant polynomial `C d` as generator `none` to an equation family. -/
@[expose] def withOrientation {B V E : Type*} [CommRing B]
    (d : B) (g : E → MvPolynomial V B) : Option E → MvPolynomial V B :=
  Option.elim' (MvPolynomial.C d) g

/-- The ideal spanned by `withOrientation d g` is `(C d) ⊔ span (range g)`. -/
theorem span_range_withOrientation {B V E : Type*} [CommRing B]
    (d : B) (g : E → MvPolynomial V B) :
    Ideal.span (Set.range (withOrientation d g)) =
      Ideal.span {MvPolynomial.C d} ⊔ Ideal.span (Set.range g) := by
  rw [← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Option.exists, withOrientation, Option.elim'_none, Option.elim'_some,
    Set.mem_union, Set.mem_singleton_iff, eq_comm]

/-- Kernel of `B[V] → (B ⧸ (d)) ⊗[A₀] R` packaged as a single indexed family
`withOrientation d g`, matching the hypothesis `RingHom.ker ε = Ideal.span (Set.range _)`
of `completedDivision_marked`. -/
theorem ker_twistedPresentation_principal (π : B →+* C) (hπ : Function.Surjective π)
    (d : B) (hd : RingHom.ker π = Ideal.span {d})
    (v : V → R) (hv : Function.Surjective (MvPolynomial.aeval (R := A₀) v))
    {E : Type*} (g₀ : E → MvPolynomial V A₀)
    (hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) v).toRingHom = Ideal.span (Set.range g₀))
    (g : E → MvPolynomial V B)
    (hg : ∀ e, MvPolynomial.map π (g e) = MvPolynomial.map (algebraMap A₀ C) (g₀ e)) :
    RingHom.ker (twistedPresentation (A₀ := A₀) π v) =
      Ideal.span (Set.range (withOrientation d g)) := by
  rw [ker_twistedPresentation_of_lifts π hπ v hv g₀ hg₀ g hg, hd, Ideal.map_span,
    Set.image_singleton, span_range_withOrientation]

end LiftedPresentation

section Duplication

variable {S ι V₀ : Type*} [CommRing S]

/-- Duplication equations `X (k, j) - X (i₀, j)` for all non-base vertices `k ≠ i₀`. -/
@[expose] def duplicationRelations (i₀ : ι) :
    {k : ι // k ≠ i₀} × V₀ → MvPolynomial (ι × V₀) S :=
  fun p => MvPolynomial.X (p.1.val, p.2) - MvPolynomial.X (i₀, p.2)

/-- Non-redundant simplicial duplication equations `X (k.succ, j) - X (0, j)` in degree `n`. -/
@[expose] def simplicialDuplicationRelations (n : ℕ) :
    Fin n × V₀ → MvPolynomial (Fin (n + 1) × V₀) S :=
  fun p => MvPolynomial.X (p.1.succ, p.2) - MvPolynomial.X (0, p.2)

/-- Combined degree-`n` equations without `d`: vertex-`0` base equations plus
the `n * |V₀|` simplicial duplication equations. -/
@[expose] def simplicialEquations {E₀ : Type*} (g : E₀ → MvPolynomial V₀ S) (n : ℕ) :
    E₀ ⊕ (Fin n × V₀) → MvPolynomial (Fin (n + 1) × V₀) S :=
  Sum.elim (fun e => MvPolynomial.rename (fun j => (0, j)) (g e))
    (simplicialDuplicationRelations (S := S) (V₀ := V₀) n)

/-- The kernel of collapsing vertex copies `MvPolynomial.rename Prod.snd` is generated
by the non-base duplication differences `X (k, j) - X (i₀, j)`. -/
theorem ker_rename_snd (i₀ : ι) :
    RingHom.ker (MvPolynomial.rename (R := S) (Prod.snd : ι × V₀ → V₀)).toRingHom =
      Ideal.span (Set.range (duplicationRelations (S := S) (V₀ := V₀) i₀)) := by
  set D : Ideal (MvPolynomial (ι × V₀) S) :=
    Ideal.span (Set.range (duplicationRelations (S := S) (V₀ := V₀) i₀))
  set proj : MvPolynomial (ι × V₀) S →ₐ[S] MvPolynomial V₀ S := MvPolynomial.rename Prod.snd
  set incl : MvPolynomial V₀ S →ₐ[S] MvPolynomial (ι × V₀) S :=
    MvPolynomial.rename (fun j => (i₀, j))
  apply le_antisymm
  · have hq : (Ideal.Quotient.mkₐ S D).comp (incl.comp proj) = Ideal.Quotient.mkₐ S D := by
      apply MvPolynomial.algHom_ext
      rintro ⟨k, j⟩
      simp only [AlgHom.comp_apply, proj, incl, MvPolynomial.rename_X,
        Ideal.Quotient.mkₐ_eq_mk]
      by_cases hk : k = i₀
      · subst hk; rfl
      · symm
        exact Ideal.Quotient.eq.mpr
          (Ideal.subset_span ⟨(⟨k, hk⟩, j), rfl⟩)
    intro f hf
    have hzero : Ideal.Quotient.mk D f = 0 := by
      have h1 := AlgHom.congr_fun hq f
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
      rw [← h1, show proj f = 0 from RingHom.mem_ker.mp hf, map_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨⟨k, _⟩, j⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      duplicationRelations, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, sub_self]

/-- Kernel of any ring homomorphism precomposed with vertex collapse `rename Prod.snd`:
it is the vertex-`i₀` image of `ker f₀` together with the duplication equations. -/
theorem ker_comp_rename_snd {T : Type*} [CommRing T] (i₀ : ι) (f₀ : MvPolynomial V₀ S →+* T) :
    RingHom.ker (f₀.comp (MvPolynomial.rename (R := S) (Prod.snd : ι × V₀ → V₀)).toRingHom) =
      (RingHom.ker f₀).map (MvPolynomial.rename (R := S) (fun j => (i₀, j))).toRingHom ⊔
        Ideal.span (Set.range (duplicationRelations (S := S) (V₀ := V₀) i₀)) := by
  set proj : MvPolynomial (ι × V₀) S →ₐ[S] MvPolynomial V₀ S := MvPolynomial.rename Prod.snd
  set incl : MvPolynomial V₀ S →ₐ[S] MvPolynomial (ι × V₀) S :=
    MvPolynomial.rename (fun j => (i₀, j))
  have hpi : proj.toRingHom.comp incl.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        incl, proj, MvPolynomial.rename_C, RingHom.id_apply]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        incl, proj, MvPolynomial.rename_X, RingHom.id_apply]
  have hsurj : Function.Surjective proj.toRingHom :=
    fun p => ⟨incl p, RingHom.congr_fun hpi p⟩
  have hmap : ((RingHom.ker f₀).map incl.toRingHom).map proj.toRingHom = RingHom.ker f₀ := by
    rw [Ideal.map_map, hpi, Ideal.map_id]
  rw [ker_comp_of_surjective hsurj f₀ _ hmap, ker_rename_snd i₀, sup_comm]

/-- In simplicial degree `n`, the kernel of collapsing `Fin (n + 1) × V₀ → V₀` is generated
by `simplicialDuplicationRelations n`. -/
theorem ker_rename_snd_fin (n : ℕ) :
    RingHom.ker (MvPolynomial.rename (R := S) (Prod.snd : Fin (n + 1) × V₀ → V₀)).toRingHom =
      Ideal.span (Set.range (simplicialDuplicationRelations (S := S) (V₀ := V₀) n)) := by
  rw [ker_rename_snd (S := S) (V₀ := V₀) (0 : Fin (n + 1))]
  congr 1
  ext x
  simp only [Set.mem_range, duplicationRelations, simplicialDuplicationRelations, Prod.exists,
    Subtype.exists]
  constructor
  · rintro ⟨k, hk, j, rfl⟩
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ m => exact ⟨m, j, rfl⟩
  · rintro ⟨m, j, rfl⟩
    exact ⟨m.succ, Fin.succ_ne_zero m, j, rfl⟩

/-- Kernel of a ring homomorphism precomposed with the simplicial vertex collapse
`Fin (n + 1) × V₀ → V₀`. -/
theorem ker_comp_rename_snd_fin {T : Type*} [CommRing T] (n : ℕ) (f₀ : MvPolynomial V₀ S →+* T) :
    RingHom.ker (f₀.comp (MvPolynomial.rename (R := S)
        (Prod.snd : Fin (n + 1) × V₀ → V₀)).toRingHom) =
      (RingHom.ker f₀).map (MvPolynomial.rename (R := S) (fun j : V₀ => ((0 : Fin (n + 1)), j))).toRingHom ⊔
        Ideal.span (Set.range (simplicialDuplicationRelations (S := S) (V₀ := V₀) n)) := by
  rw [ker_comp_rename_snd (S := S) (V₀ := V₀) (0 : Fin (n + 1)) f₀,
    ← ker_rename_snd (S := S) (V₀ := V₀) (0 : Fin (n + 1)), ker_rename_snd_fin (S := S) (V₀ := V₀) n]

/-- Ideal spanned by `simplicialEquations g n`. -/
theorem span_range_simplicialEquations {E₀ : Type*} (g : E₀ → MvPolynomial V₀ S) (n : ℕ) :
    Ideal.span (Set.range (simplicialEquations g n)) =
      (Ideal.span (Set.range g)).map
        (MvPolynomial.rename (R := S) (fun j : V₀ => ((0 : Fin (n + 1)), j))).toRingHom ⊔
        Ideal.span (Set.range (simplicialDuplicationRelations (S := S) (V₀ := V₀) n)) := by
  rw [Ideal.map_span, ← Set.range_comp, ← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, simplicialEquations, Sum.elim_inl, Sum.elim_inr,
    Set.mem_union, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

end Duplication

section SimplicialTwisted

variable {A₀ B C R V₀ : Type*} [CommRing A₀] [CommRing B] [CommRing C] [Algebra A₀ C]
  [CommRing R] [Algebra A₀ R]

/-- The duplicated twisted presentation factors through vertex collapse `rename Prod.snd`. -/
theorem twistedPresentation_dup_eq_comp (π : B →+* C) (v₀ : V₀ → R) (ι : Type*) :
    twistedPresentation (A₀ := A₀) π (fun p : ι × V₀ => v₀ p.2) =
      (twistedPresentation (A₀ := A₀) π v₀).comp
        (MvPolynomial.rename (R := B) (Prod.snd : ι × V₀ → V₀)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_C, twistedPresentation_C]
  · intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X, twistedPresentation_X]

/-- Every vertex copy `(k, j)` maps to the same coordinate `1 ⊗ v₀ j`. -/
theorem twistedPresentation_dup_X (π : B →+* C) (v₀ : V₀ → R) {ι : Type*} (k : ι) (j : V₀) :
    twistedPresentation (A₀ := A₀) π (fun p : ι × V₀ => v₀ p.2) (MvPolynomial.X (k, j)) =
      (1 : C) ⊗ₜ[A₀] v₀ j :=
  twistedPresentation_X π (fun p : ι × V₀ => v₀ p.2) (k, j)

/-- Any two vertex copies of the same generator have the same image under the twisted
presentation. -/
theorem twistedPresentation_dup_vertex_independent (π : B →+* C) (v₀ : V₀ → R) {ι : Type*}
    (k₁ k₂ : ι) (j : V₀) :
    twistedPresentation (A₀ := A₀) π (fun p : ι × V₀ => v₀ p.2) (MvPolynomial.X (k₁, j)) =
      twistedPresentation (A₀ := A₀) π (fun p : ι × V₀ => v₀ p.2) (MvPolynomial.X (k₂, j)) :=
  (twistedPresentation_dup_X π v₀ k₁ j).trans (twistedPresentation_dup_X π v₀ k₂ j).symm

/-- Reindexing vertices by any map `θ : Fin (a + 1) → Fin (b + 1)` commutes with
the simplicial twisted presentations. -/
theorem twistedPresentation_simplicial_comp_rename (π : B →+* C) (v₀ : V₀ → R)
    {a b : ℕ} (θ : Fin (a + 1) → Fin (b + 1)) :
    (twistedPresentation (A₀ := A₀) π (fun p : Fin (b + 1) × V₀ => v₀ p.2)).comp
        (MvPolynomial.rename (R := B) (Prod.map θ id)).toRingHom =
      twistedPresentation (A₀ := A₀) π (fun p : Fin (a + 1) × V₀ => v₀ p.2) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_C, twistedPresentation_C]
  · rintro ⟨k, j⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_X, Prod.map_apply, id_eq, twistedPresentation_X]

/-- Surjectivity of the degree-`n` twisted presentation on `Fin (n + 1) × V₀`. -/
theorem twistedPresentation_simplicial_surjective (π : B →+* C) (hπ : Function.Surjective π)
    (v₀ : V₀ → R) (hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) v₀)) (n : ℕ) :
    Function.Surjective (twistedPresentation (A₀ := A₀) π (fun p : Fin (n + 1) × V₀ => v₀ p.2)) := by
  rw [twistedPresentation_dup_eq_comp]
  have hsurj : Function.Surjective
      (MvPolynomial.rename (R := B) (Prod.snd : Fin (n + 1) × V₀ → V₀)).toRingHom := by
    intro f
    refine ⟨MvPolynomial.rename (fun j => ((0 : Fin (n + 1)), j)) f, ?_⟩
    change MvPolynomial.rename Prod.snd (MvPolynomial.rename (fun j => ((0 : Fin (n + 1)), j)) f) = f
    rw [MvPolynomial.rename_rename]
    exact AlgHom.congr_fun MvPolynomial.rename_id f
  exact (twistedPresentation_surjective π hπ v₀ hv₀).comp hsurj

/-- Paper: §II.3.7.1, Equations (II.3.7.1.3) and (II.3.7.1.7), pp. 201–202. Degree-`n` kernel decomposition on `Fin (n + 1) × V₀`:
`ker π` extended by constants, together with `simplicialEquations g n` (vertex-`0` lifts
of base-changed equations and the `n * |V₀|` duplication equations). -/
theorem ker_twistedPresentation_simplicial (π : B →+* C) (hπ : Function.Surjective π)
    (v₀ : V₀ → R) (hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) v₀)) (n : ℕ)
    {E₀ : Type*} (g₀ : E₀ → MvPolynomial V₀ A₀)
    (hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom = Ideal.span (Set.range g₀))
    (g : E₀ → MvPolynomial V₀ B)
    (hg : ∀ e, MvPolynomial.map π (g e) = MvPolynomial.map (algebraMap A₀ C) (g₀ e)) :
    RingHom.ker (twistedPresentation (A₀ := A₀) π (fun p : Fin (n + 1) × V₀ => v₀ p.2)) =
      (RingHom.ker π).map MvPolynomial.C ⊔ Ideal.span (Set.range (simplicialEquations g n)) := by
  rw [twistedPresentation_dup_eq_comp, ker_comp_rename_snd_fin n,
    ker_twistedPresentation_of_lifts π hπ v₀ hv₀ g₀ hg₀ g hg, Ideal.map_sup,
    Ideal.map_map, span_range_simplicialEquations, sup_assoc]
  have hc : (MvPolynomial.rename (R := B) (fun j : V₀ => ((0 : Fin (n + 1)), j))).toRingHom.comp
      MvPolynomial.C = MvPolynomial.C := by
    ext b
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.rename_C]
  rw [hc]

/-- Degree-`n` kernel on `Fin (n + 1) × V₀` when `ker π = (d)`, packaged as a single
indexed generating family `withOrientation d (simplicialEquations g n)`. -/
theorem ker_twistedPresentation_simplicial_principal (π : B →+* C) (hπ : Function.Surjective π)
    (d : B) (hd : RingHom.ker π = Ideal.span {d})
    (v₀ : V₀ → R) (hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) v₀)) (n : ℕ)
    {E₀ : Type*} (g₀ : E₀ → MvPolynomial V₀ A₀)
    (hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom = Ideal.span (Set.range g₀))
    (g : E₀ → MvPolynomial V₀ B)
    (hg : ∀ e, MvPolynomial.map π (g e) = MvPolynomial.map (algebraMap A₀ C) (g₀ e)) :
    RingHom.ker (twistedPresentation (A₀ := A₀) π (fun p : Fin (n + 1) × V₀ => v₀ p.2)) =
      Ideal.span (Set.range (withOrientation d (simplicialEquations g n))) := by
  rw [ker_twistedPresentation_simplicial π hπ v₀ hv₀ n g₀ hg₀ g hg, hd, Ideal.map_span,
    Set.image_singleton, span_range_withOrientation]

/-- Finite generation of the base kernel when `A₀` is Noetherian and `V₀` is finite.
This uses only Hilbert's basis theorem and does not assert global regularity of generators. -/
theorem ker_aeval_fg_of_isNoetherianRing [IsNoetherianRing A₀] [Finite V₀] (v₀ : V₀ → R) :
    (RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom).FG :=
  IsNoetherian.noetherian _

/-- Finite generation of the base kernel when `R` is finitely presented over `A₀`
(for example smooth over `A₀`) and `V₀` is finite, without assuming `A₀` is Noetherian. -/
theorem ker_aeval_fg_of_finitePresentation [Algebra.FinitePresentation A₀ R] [Finite V₀]
    (v₀ : V₀ → R) (hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) v₀)) :
    (RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom).FG :=
  Algebra.FinitePresentation.ker_fG_of_surjective (MvPolynomial.aeval (R := A₀) v₀) hv₀

/-- Given any finite-generation proof for `ker (aeval v₀)`, there exists a finite family
of base equations `g₀ : Fin m → A₀[V₀]` and lifts `g : Fin m → B[V₀]` presenting the
degree-`n` twisted pullback both in separated form `(d) ⊔ span (simplicialEquations g n)`
and as a single family `withOrientation d (simplicialEquations g n)`.
The resulting global list need not be a regular sequence even when `R` is smooth. -/
theorem exists_finite_twistedPresentation_simplicial (π : B →+* C) (hπ : Function.Surjective π)
    (d : B) (hd : RingHom.ker π = Ideal.span {d})
    (v₀ : V₀ → R) (hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) v₀))
    (hfg : (RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom).FG) (n : ℕ) :
    ∃ (m : ℕ) (g₀ : Fin m → MvPolynomial V₀ A₀) (g : Fin m → MvPolynomial V₀ B),
      RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom = Ideal.span (Set.range g₀) ∧
      (∀ e, MvPolynomial.map π (g e) = MvPolynomial.map (algebraMap A₀ C) (g₀ e)) ∧
      RingHom.ker (twistedPresentation (A₀ := A₀) π (fun p : Fin (n + 1) × V₀ => v₀ p.2)) =
        Ideal.span {MvPolynomial.C d} ⊔ Ideal.span (Set.range (simplicialEquations g n)) ∧
      RingHom.ker (twistedPresentation (A₀ := A₀) π (fun p : Fin (n + 1) × V₀ => v₀ p.2)) =
        Ideal.span (Set.range (withOrientation d (simplicialEquations g n))) := by
  obtain ⟨s, hs⟩ := hfg
  let eFin : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let g₀ : Fin (Fintype.card s) → MvPolynomial V₀ A₀ := fun i => (eFin i).val
  have hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) v₀).toRingHom =
      Ideal.span (Set.range g₀) := by
    rw [← hs]
    congr 1
    ext x
    simp only [Finset.mem_coe, Set.mem_range, g₀]
    exact ⟨fun hx => ⟨eFin.symm ⟨x, hx⟩, by simp⟩,
      fun ⟨i, hi⟩ => hi ▸ (eFin i).property⟩
  obtain ⟨g, hg⟩ := exists_lifts_of_baseChange π hπ g₀
  have hsep : RingHom.ker (twistedPresentation (A₀ := A₀) π
      (fun p : Fin (n + 1) × V₀ => v₀ p.2)) =
      Ideal.span {MvPolynomial.C d} ⊔ Ideal.span (Set.range (simplicialEquations g n)) := by
    rw [ker_twistedPresentation_simplicial π hπ v₀ hv₀ n g₀ hg₀ g hg, hd, Ideal.map_span,
      Set.image_singleton]
  exact ⟨Fintype.card s, g₀, g, hg₀, hg, hsep,
    hsep.trans (span_range_withOrientation d (simplicialEquations g n)).symm⟩

end SimplicialTwisted

section AdamsPullback

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I
local notation "B(" p ")" => CompletedBase G p
local notation "J(" p ")" => Ideal.map (algebraMap A B(p)) (G.J p)
local notation "C(" p ")" => B(p) ⧸ J(p)
local notation "σ(" p ")" =>
  RingHom.comp (Ideal.quotientMap J(p) (algebraMap A B(p)) Ideal.le_comap_map) (G.residuePhi p)

/-- For a normalized global prism, the extended Cartier ideal `J(p)` in `CompletedBase G p`
is generated by the image of `N.d p`. -/
theorem completedCartierIdeal_eq_span (N : Normalization G) (p : Nat.Primes) :
    Ideal.map (algebraMap A (CompletedBase G p)) (G.J p) =
      Ideal.span {algebraMap A (CompletedBase G p) (N.d p)} := by
  rw [← N.generates p, Ideal.map_span, Set.image_singleton]

variable (G) (R : Type u) [CommRing R] [Algebra (A ⧸ G.I) R]

/-- Paper: §II.3.7.1, Equations (II.3.7.1.1)–(II.3.7.1.3) and (II.3.7.1.7), pp. 200–202. The twisted polynomial presentation
`B(p)[V] → C(p) ⊗[A₀, σₚ] R` using the exact coefficient action `completedResidue G p`
before `p`-adic completion. -/
@[expose] def adamsTwistedPresentation (p : Nat.Primes) {V : Type u} (v : V → R) :
    letI := (σ(p)).toAlgebra
    MvPolynomial V B(p) →+* C(p) ⊗[A₀] R :=
  letI := (σ(p)).toAlgebra
  twistedPresentation (Ideal.Quotient.mk J(p)) v

/-- On constants, `adamsTwistedPresentation` reduces modulo `J(p)` and embeds into
the left factor of `C(p) ⊗[A₀, σₚ] R`. -/
theorem adamsTwistedPresentation_C (p : Nat.Primes) {V : Type u} (v : V → R) (b : B(p)) :
    letI := (σ(p)).toAlgebra
    adamsTwistedPresentation G R p v (MvPolynomial.C b) =
      algebraMap C(p) (C(p) ⊗[A₀] R) (Ideal.Quotient.mk J(p) b) :=
  letI := (σ(p)).toAlgebra
  twistedPresentation_C (Ideal.Quotient.mk J(p)) v b

/-- On variables, `adamsTwistedPresentation` sends `X i` to `1 ⊗ v i`. -/
theorem adamsTwistedPresentation_X (p : Nat.Primes) {V : Type u} (v : V → R) (i : V) :
    letI := (σ(p)).toAlgebra
    adamsTwistedPresentation G R p v (MvPolynomial.X i) = (1 : C(p)) ⊗ₜ[A₀] v i :=
  letI := (σ(p)).toAlgebra
  twistedPresentation_X (Ideal.Quotient.mk J(p)) v i

/-- Composing `adamsTwistedPresentation` with `p`-adic completion sends constants to
the structure map of `adamsPullback` and variables to `pullbackCoordinate`. -/
theorem adamsTwistedPresentation_completed_formulas (p : Nat.Primes) {V : Type u} (v : V → R) :
    letI := (σ(p)).toAlgebra
    let W := AdicCompletion (Ideal.span {(p.val : C(p) ⊗[A₀] R)}) (C(p) ⊗[A₀] R)
    let j := algebraMap (C(p) ⊗[A₀] R) W
    (∀ b : B(p), j (adamsTwistedPresentation G R p v (MvPolynomial.C b)) =
      algebraMap C(p) W (Ideal.Quotient.mk J(p) b)) ∧
    ∀ i : V, j (adamsTwistedPresentation G R p v (MvPolynomial.X i)) =
      j (Algebra.TensorProduct.includeRight (v i)) := by
  let := (σ(p)).toAlgebra
  refine ⟨fun b => ?_, fun i => ?_⟩
  · rw [adamsTwistedPresentation_C, ← IsScalarTower.algebraMap_apply C(p) (C(p) ⊗[A₀] R)]
  · rw [adamsTwistedPresentation_X, Algebra.TensorProduct.includeRight_apply]

/-- On `Fin (n + 1) × V₀`, every vertex copy `(k, j)` maps to the same tensor `1 ⊗ j`. -/
theorem adamsTwistedPresentation_simplicial_X (p : Nat.Primes) (V₀ : Finset R) (n : ℕ)
    (k : Fin (n + 1)) (j : V₀) :
    letI := (σ(p)).toAlgebra
    adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val) (MvPolynomial.X (k, j)) =
      (1 : C(p)) ⊗ₜ[A₀] j.val :=
  letI := (σ(p)).toAlgebra
  twistedPresentation_dup_X (Ideal.Quotient.mk J(p)) (Subtype.val : V₀ → R) k j

/-- Surjectivity of `adamsTwistedPresentation` in simplicial degree `n` for any
generating finset `V₀` of `R` over `A₀`. -/
theorem adamsTwistedPresentation_simplicial_surjective (p : Nat.Primes)
    (V₀ : Finset R) (hV₀ : Algebra.adjoin A₀ (V₀ : Set R) = ⊤) (n : ℕ) :
    letI := (σ(p)).toAlgebra
    Function.Surjective
      (adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)) := by
  let := (σ(p)).toAlgebra
  have hrange : Set.range (Subtype.val : V₀ → R) = (V₀ : Set R) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, exists_prop, exists_eq_right]
  have hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)) :=
    (aeval_surjective_iff_adjoin_range_eq_top _).mpr (hrange.symm ▸ hV₀)
  exact twistedPresentation_simplicial_surjective
    (Ideal.Quotient.mk J(p)) Ideal.Quotient.mk_surjective _ hv₀ n

/-- Paper: §II.3.7.1, Equations (II.3.7.1.1)–(II.3.7.1.3) and (II.3.7.1.7), pp. 200–202. The kernel of `adamsTwistedPresentation` is generated by `J(p)`
together with the Adams-lifted image `(algebraMap A B(p) ∘ G.phi p)` of the ordinary
augmentation kernel `ker (A[V] → R)`. This uses no arbitrary choices of lifts and no
flatness assumption on `σₚ`. -/
theorem ker_adamsTwistedPresentation_of_augmentation (p : Nat.Primes)
    (V₀ : Finset R) (hV₀ : Algebra.adjoin A₀ (V₀ : Set R) = ⊤) (n : ℕ) :
    letI := (σ(p)).toAlgebra
    let aug : MvPolynomial (Fin (n + 1) × V₀) A →+* R :=
      MvPolynomial.eval₂Hom ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I)) (fun j => j.2.val)
    RingHom.ker (adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)) =
      J(p).map MvPolynomial.C ⊔
        (RingHom.ker aug).map (MvPolynomial.map ((algebraMap A B(p)).comp (G.phi p))) := by
  let := (σ(p)).toAlgebra
  have hsq : (Ideal.Quotient.mk J(p)).comp ((algebraMap A B(p)).comp (G.phi p)) =
      (σ(p)).comp (Ideal.Quotient.mk G.I) := by
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, G.residuePhi_mk, Ideal.quotientMap_mk, GlobalPrism.phi,
      G.special.coe_adamsRingHom]
  have hv : Function.Surjective
      (MvPolynomial.aeval (R := A₀) (fun i : Fin (n + 1) × V₀ => i.2.val)) := by
    refine (aeval_surjective_iff_adjoin_range_eq_top _).mpr ?_
    have hrange : Set.range (fun i : Fin (n + 1) × V₀ => i.2.val) = (V₀ : Set R) := by
      ext r
      simp only [Set.mem_range, Prod.exists, Subtype.exists, Finset.mem_coe]
      exact ⟨fun ⟨_, _, hr, h⟩ => h ▸ hr, fun hr => ⟨0, r, hr, rfl⟩⟩
    rw [hrange]
    exact hV₀
  have haug : (MvPolynomial.aeval (R := A₀) (fun i : Fin (n + 1) × V₀ => i.2.val)).toRingHom.comp
      (MvPolynomial.map (Ideal.Quotient.mk G.I)) =
      MvPolynomial.eval₂Hom ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I)) (fun j => j.2.val) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
  have hker := ker_twistedPresentation_of_liftHom
    (Ideal.Quotient.mk G.I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk J(p)) Ideal.Quotient.mk_surjective
    ((algebraMap A B(p)).comp (G.phi p)) hsq
    (fun i : Fin (n + 1) × V₀ => i.2.val) hv
  simpa only [adamsTwistedPresentation, haug, Ideal.mk_ker] using hker

/-- Paper: §II.3.7.1, Equations (II.3.7.1.1)–(II.3.7.1.3) and (II.3.7.1.7), pp. 200–202. Simplicial kernel description for `adamsTwistedPresentation`
over a normalized base `N` from any explicit generating family `g₀` of `ker (A₀[V₀] → R)`
and lifts `g` over `B(p)`. -/
theorem ker_adamsTwistedPresentation_simplicial (N : Normalization G) (p : Nat.Primes)
    (V₀ : Finset R) (hV₀ : Algebra.adjoin A₀ (V₀ : Set R) = ⊤) (n : ℕ)
    {E₀ : Type*} (g₀ : E₀ → MvPolynomial V₀ A₀)
    (hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)).toRingHom =
      Ideal.span (Set.range g₀))
    (g : E₀ → MvPolynomial V₀ B(p))
    (hg : ∀ e, MvPolynomial.map (Ideal.Quotient.mk J(p)) (g e) =
      MvPolynomial.map (σ(p)) (g₀ e)) :
    letI := (σ(p)).toAlgebra
    let d := algebraMap A B(p) (N.d p)
    RingHom.ker (adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)) =
      Ideal.span {MvPolynomial.C d} ⊔ Ideal.span (Set.range (simplicialEquations g n)) ∧
    RingHom.ker (adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)) =
      Ideal.span (Set.range (withOrientation d (simplicialEquations g n))) := by
  let := (σ(p)).toAlgebra
  have hrange : Set.range (Subtype.val : V₀ → R) = (V₀ : Set R) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, exists_prop, exists_eq_right]
  have hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)) :=
    (aeval_surjective_iff_adjoin_range_eq_top _).mpr (hrange.symm ▸ hV₀)
  have hd : RingHom.ker (Ideal.Quotient.mk J(p)) =
      Ideal.span {algebraMap A B(p) (N.d p)} :=
    Ideal.mk_ker.trans (completedCartierIdeal_eq_span N p)
  have hsep : RingHom.ker (adamsTwistedPresentation G R p
      (fun i : Fin (n + 1) × V₀ => i.2.val)) =
      Ideal.span {MvPolynomial.C (algebraMap A B(p) (N.d p))} ⊔
        Ideal.span (Set.range (simplicialEquations g n)) := by
    rw [adamsTwistedPresentation,
      ker_twistedPresentation_simplicial (Ideal.Quotient.mk J(p)) Ideal.Quotient.mk_surjective
        _ hv₀ n g₀ hg₀ g hg, hd, Ideal.map_span, Set.image_singleton]
  exact ⟨hsep, hsep.trans (span_range_withOrientation _ _).symm⟩

/-- Paper: §II.3.7.1, Equations (II.3.7.1.1)–(II.3.7.1.3) and (II.3.7.1.7), pp. 200–202. Complete finite presentation theorem for the actual Adams pullback
over a normalized base `N` in every simplicial degree `n`: provides surjectivity, vertex
independence, and a finite generating family for the kernel (both separated by `d` and
packaged via `withOrientation` for `completedDivision_marked`).
Uses `N.noetherian` for finite generation; no flatness of `σₚ` or global regularity of the
chosen equations is assumed or claimed. -/
theorem adamsTwistedPresentation_simplicial_exists (N : Normalization G) (p : Nat.Primes)
    (V₀ : Finset R) (hV₀ : Algebra.adjoin A₀ (V₀ : Set R) = ⊤) (n : ℕ) :
    letI := (σ(p)).toAlgebra
    let d := algebraMap A B(p) (N.d p)
    let ε := adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)
    Function.Surjective ε ∧
    ∃ (m : ℕ) (g₀ : Fin m → MvPolynomial V₀ A₀) (g : Fin m → MvPolynomial V₀ B(p)),
      RingHom.ker (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)).toRingHom =
        Ideal.span (Set.range g₀) ∧
      (∀ e, MvPolynomial.map (Ideal.Quotient.mk J(p)) (g e) =
        MvPolynomial.map (σ(p)) (g₀ e)) ∧
      RingHom.ker ε =
        Ideal.span {MvPolynomial.C d} ⊔ Ideal.span (Set.range (simplicialEquations g n)) ∧
      RingHom.ker ε =
        Ideal.span (Set.range (withOrientation d (simplicialEquations g n))) := by
  let := (σ(p)).toAlgebra
  have : IsNoetherianRing A := N.noetherian
  have : IsNoetherianRing A₀ := inferInstance
  have hrange : Set.range (Subtype.val : V₀ → R) = (V₀ : Set R) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, exists_prop, exists_eq_right]
  have hv₀ : Function.Surjective (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)) :=
    (aeval_surjective_iff_adjoin_range_eq_top _).mpr (hrange.symm ▸ hV₀)
  have hd : RingHom.ker (Ideal.Quotient.mk J(p)) =
      Ideal.span {algebraMap A B(p) (N.d p)} :=
    Ideal.mk_ker.trans (completedCartierIdeal_eq_span N p)
  exact ⟨adamsTwistedPresentation_simplicial_surjective G R p V₀ hV₀ n,
    exists_finite_twistedPresentation_simplicial
      (Ideal.Quotient.mk J(p)) Ideal.Quotient.mk_surjective _ hd _ hv₀
      (ker_aeval_fg_of_isNoetherianRing _) n⟩

/-- Paper: §II.3.7.1, Equations (II.3.7.1.1)–(II.3.7.1.3) and (II.3.7.1.7), pp. 200–202. When the base augmentation kernel over `A` is given by
`G.I.map C ⊔ Ideal.span (Set.range f₀)` (as in `AdamsPresentation.kernel`), the canonical
Adams lifts `MvPolynomial.map ((algebraMap A B(p)).comp (G.phi p)) (f₀ e)` present the
degree-`n` twisted pullback with no arbitrary choice of lifts. -/
theorem ker_adamsTwistedPresentation_of_lifted_equations (N : Normalization G) (p : Nat.Primes)
    (V₀ : Finset R) (hV₀ : Algebra.adjoin A₀ (V₀ : Set R) = ⊤) (n : ℕ)
    {E₀ : Type*} (f₀ : E₀ → MvPolynomial V₀ A)
    (hf₀ : RingHom.ker (MvPolynomial.eval₂Hom ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I))
        (Subtype.val : V₀ → R)) =
      G.I.map MvPolynomial.C ⊔ Ideal.span (Set.range f₀)) :
    letI := (σ(p)).toAlgebra
    let d := algebraMap A B(p) (N.d p)
    let g : E₀ → MvPolynomial V₀ B(p) :=
      fun e => MvPolynomial.map ((algebraMap A B(p)).comp (G.phi p)) (f₀ e)
    RingHom.ker (adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)) =
      Ideal.span {MvPolynomial.C d} ⊔ Ideal.span (Set.range (simplicialEquations g n)) ∧
    RingHom.ker (adamsTwistedPresentation G R p (fun i : Fin (n + 1) × V₀ => i.2.val)) =
      Ideal.span (Set.range (withOrientation d (simplicialEquations g n))) := by
  let := (σ(p)).toAlgebra
  let g₀ : E₀ → MvPolynomial V₀ A₀ := fun e => MvPolynomial.map (Ideal.Quotient.mk G.I) (f₀ e)
  let g : E₀ → MvPolynomial V₀ B(p) :=
    fun e => MvPolynomial.map ((algebraMap A B(p)).comp (G.phi p)) (f₀ e)
  have haug₀ : (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)).toRingHom.comp
      (MvPolynomial.map (Ideal.Quotient.mk G.I)) =
      MvPolynomial.eval₂Hom ((algebraMap A₀ R).comp (Ideal.Quotient.mk G.I))
        (Subtype.val : V₀ → R) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
  have hg₀ : RingHom.ker (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)).toRingHom =
      Ideal.span (Set.range g₀) := by
    have hmap : (RingHom.ker ((MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)).toRingHom.comp
        (MvPolynomial.map (Ideal.Quotient.mk G.I)))).map
        (MvPolynomial.map (Ideal.Quotient.mk G.I)) =
        RingHom.ker (MvPolynomial.aeval (R := A₀) (Subtype.val : V₀ → R)).toRingHom := by
      rw [← RingHom.comap_ker]
      exact Ideal.map_comap_of_surjective _
        (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective) _
    rw [← hmap, haug₀, hf₀, Ideal.map_sup, Ideal.map_map]
    have hkill : G.I.map ((MvPolynomial.map (σ := V₀) (Ideal.Quotient.mk G.I)).comp
        MvPolynomial.C) = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.comp_apply, MvPolynomial.map_C,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      exact Ideal.zero_mem _
    rw [hkill, bot_sup_eq, Ideal.map_span, ← Set.range_comp]
    rfl
  have hg : ∀ e, MvPolynomial.map (Ideal.Quotient.mk J(p)) (g e) =
      MvPolynomial.map (σ(p)) (g₀ e) := by
    intro e
    have hcomp : (MvPolynomial.map (σ := V₀) (Ideal.Quotient.mk J(p))).comp
        (MvPolynomial.map ((algebraMap A B(p)).comp (G.phi p))) =
        (MvPolynomial.map (σ(p))).comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.map_C, G.residuePhi_mk, Ideal.quotientMap_mk,
          GlobalPrism.phi, G.special.coe_adamsRingHom]
      · intro j
        simp only [RingHom.comp_apply, MvPolynomial.map_X]
    exact RingHom.congr_fun hcomp (f₀ e)
  exact ker_adamsTwistedPresentation_simplicial G R N p V₀ hV₀ n g₀ hg₀ g hg

/-- Vertex reindexing commutes with the simplicial `adamsTwistedPresentation` maps. -/
theorem adamsTwistedPresentation_simplicial_comp_rename (p : Nat.Primes) (V₀ : Finset R)
    {a b : ℕ} (θ : Fin (a + 1) → Fin (b + 1)) :
    letI := (σ(p)).toAlgebra
    (adamsTwistedPresentation G R p (fun i : Fin (b + 1) × V₀ => i.2.val)).comp
        (MvPolynomial.rename (R := B(p)) (Prod.map θ id)).toRingHom =
      adamsTwistedPresentation G R p (fun i : Fin (a + 1) × V₀ => i.2.val) :=
  letI := (σ(p)).toAlgebra
  twistedPresentation_simplicial_comp_rename (Ideal.Quotient.mk J(p)) (Subtype.val : V₀ → R) θ

/-- Smoothness of `R` over `A₀` passes to the uncompleted Adams pullback `C(p) ⊗[A₀, σₚ] R`
over `C(p)` without flatness on `σₚ`. This records local regularity separately from the
finite kernel generation proved above. -/
theorem adamsPullback_uncompleted_smooth (p : Nat.Primes) [Algebra.Smooth A₀ R] :
    letI := (σ(p)).toAlgebra
    Algebra.Smooth C(p) (C(p) ⊗[A₀] R) :=
  letI := (σ(p)).toAlgebra
  baseChange_smooth

end AdamsPullback

end Masullo.ADIV.PrimeComparison
