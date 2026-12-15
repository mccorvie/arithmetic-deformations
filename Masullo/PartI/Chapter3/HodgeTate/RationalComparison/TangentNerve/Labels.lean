module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Cotangent
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Symbols
import Mathlib.RingTheory.Smooth.Basic

/-!
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3023–3084).
Complete, Theorem I.3.1.3.1, pp. 77–78 (1:thm:hab-rat, lines 5719–5773).

For the actual generating lists, the tangent map evaluates on the
differentials of the generators. The normal model therefore computes
exterior forms, with precisely the representatives of labelForm.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open _root_.Masullo.ADII.Affine
open scoped TensorProduct
open KaehlerDifferential

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "B[" k "," A "]" => ((k) ⊗[ℤ] (A))
local notation "Ω₁[" k "," A "]" => Ω[B[k,A]⁄(k)]

variable (k : Type) [CommRing k] (A : SmoothZ) (W : generatingSets A.obj)

/-- Value of a presentation label on the common base. -/
@[expose] def label (j : Fin W.val.card) : B[k,A.obj] :=
  (1 : k) ⊗ₜ[ℤ] (W.val.equivFin.symm j).val

/-- Differential of a label after base change. -/
@[expose] def cotangentLabel (j : Fin W.val.card) : Ω₁[k,A.obj] :=
  D k B[k,A.obj] (label k A W j)

private theorem generated (a : A.obj) :
    D k B[k,A.obj] ((1 : k) ⊗ₜ[ℤ] a) ∈ Submodule.span B[k,A.obj] (Set.range (cotangentLabel k A W)) := by
  let ι : A.obj →ₐ[ℤ] B[k,A.obj] := Algebra.TensorProduct.includeRight
  change D k B[k,A.obj] (ι a) ∈ _
  have ha : a ∈ Algebra.adjoin ℤ (W.val : Set A.obj) := by rw [W.property]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    apply Submodule.subset_span
    refine ⟨W.val.equivFin ⟨x, hx⟩, ?_⟩
    rw [cotangentLabel, label, Equiv.symm_apply_apply]
    rfl
  | algebraMap z =>
    rw [ι.commutes, show algebraMap ℤ B[k,A.obj] z = (z : B[k,A.obj]) from rfl,
      Derivation.map_intCast]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul, Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

/-- The base-changed generator differentials span all Kähler differentials. -/
theorem span_labels :
    Submodule.span B[k,A.obj] (Set.range (cotangentLabel k A W)) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation k B[k,A.obj]]
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun z => ?_)
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    have he : c ⊗ₜ[ℤ] a = c • ((1 : k) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, Derivation.map_smul]
    exact Submodule.smul_of_tower_mem _ _ (generated k A W a)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. Evaluation of a
tangent vector on the generators, written via the dual of Kähler differentials. -/
@[expose] def labelTangent :
    Module.Dual B[k,A.obj] Ω₁[k,A.obj] →ₗ[B[k,A.obj]] (Fin W.val.card → B[k,A.obj]) :=
  tangent B[k,A.obj] (cotangentLabel k A W)

theorem labelTangent_split :
    ∃ p : (Fin W.val.card → B[k,A.obj]) →ₗ[B[k,A.obj]] Module.Dual B[k,A.obj] Ω₁[k,A.obj],
      LinearMap.comp p (labelTangent k A W) = LinearMap.id (R := B[k,A.obj]) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  exact tangent_split (span_labels k A W)

/-- Finite generation after smooth base change. -/
theorem omegaFinite : Module.Finite B[k,A.obj] Ω₁[k,A.obj] := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth k B[k,A.obj] := inferInstance
  exact KaehlerDifferential.finite k B[k,A.obj]

/-- Projectivity after smooth base change. -/
theorem omegaProjective : Module.Projective B[k,A.obj] Ω₁[k,A.obj] := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth k B[k,A.obj] := inferInstance
  infer_instance

variable [Algebra ℚ k]

/-- Cohomology of the normal nerve for this presentation, as exterior forms. -/
def labelEquiv (r : ℕ) :=
  let _ := omegaFinite k A
  let _ := omegaProjective k A
  let _ : Algebra ℚ B[k,A.obj] := ((algebraMap k B[k,A.obj]).comp (algebraMap ℚ k)).toAlgebra
  formEquiv (K := B[k,A.obj]) (M := Ω₁[k,A.obj]) (v := cotangentLabel k A W)
    (span_labels k A W) r

/-- Place a form in the extended de Rham complex. -/
def asDeRham (r : ℕ) (x : ⋀[B[k,A.obj]]^r Ω₁[k,A.obj]) :
    ((deRhamComplexOver k A).extend ComplexShape.embeddingUpNat).X r :=
  ((deRhamComplexOver k A).extendXIso ComplexShape.embeddingUpNat
    (i := r) (i' := r) rfl).inv x

/-- A normalized cycle with a specified image in the extended de Rham
complex under the cotangent comparison defining `labelEquiv`. -/
@[expose] def RepresentsForm (r : ℕ)
    (z : SymmetricAlgebra B[k,A.obj] (Module.Dual B[k,A.obj]
      ((Fin (r+1) → Fin W.val.card → B[k,A.obj]) ⧸ diagonal (labelTangent k A W) r)))
    (x : ((deRhamComplexOver k A).extend ComplexShape.embeddingUpNat).X r) : Prop :=
  let _ := omegaFinite k A
  let _ := omegaProjective k A
  let _ : Algebra ℚ B[k,A.obj] := ((algebraMap k B[k,A.obj]).comp (algebraMap ℚ k)).toAlgebra
  ∃ w, Represents (span_labels k A W) r z w ∧ asDeRham k A r w = x

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 78. In all degrees the
coefficient and consecutive linear differences give the existing labelled form. -/
theorem labelComparison_symbol (r : ℕ) (j : Fin (r+1) → Fin W.val.card) :
    RepresentsForm k A W r
      (symbol (labelTangent k A W) (label k A W (j 0))
        (fun a : Fin r => LinearMap.proj (j a.succ))) (labelForm k A W r j) := by
  let := omegaFinite k A
  let := omegaProjective k A
  let : Algebra ℚ B[k,A.obj] := ((algebraMap k B[k,A.obj]).comp (algebraMap ℚ k)).toAlgebra
  exact ⟨_, represents_symbol (span_labels k A W) (label k A W (j 0))
    (fun a : Fin r => j a.succ), rfl⟩

end Masullo.ADII.Hab.TangentNerve
