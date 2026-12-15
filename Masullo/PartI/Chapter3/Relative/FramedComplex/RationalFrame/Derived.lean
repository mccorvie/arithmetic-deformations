module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeForms
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Category.ModuleCat.Descent
import StacksFrontier.Homology.KFlat.Flat

/-!
# Computing the two derived scalar extensions

ADII v1, equation (9.3.1), p. 27. Complete, equation (I.3.5.5.2), p. 108.
Use regularity for the completed complex, and bounded flatness for forms.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open CategoryTheory KaehlerDifferential
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "H(" R ")" => algebraMap S Ah(R) h

open CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
local notation "ι" => ComplexShape.embeddingUpNat
local notation "F₀(" f ")" => ModuleCat.extendScalars f
local notation "Fℤ(" f ")" => Functor.mapHomologicalComplex (F₀(f)) (ComplexShape.up ℤ)

section ScalarExtension

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- The flat step in the comparison, by exactness of extension of scalars. -/
private theorem flat_comparison (g : B →+* C) (hg : g.Flat)
    (K : CochainComplex (ModuleCat.{0} B) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).comparison.app K) := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let : (ModuleCat.extendScalars.{0,0,0} g).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).isLeftAdjoint
  have hF : (HomologicalComplex.quasiIso (ModuleCat.{0} B) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{0,0,0} g) := by
    intro X Y φ hφ
    have : QuasiIso φ := hφ
    change IsIso (DerivedCategory.Q.map ((Fℤ(g)).map φ))
    infer_instance
  let Dg := totalDerivedExtensionScalars.{0,0,0} g
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts Dg.functor Dg.comparison hF
  infer_instance

private theorem comp_comparison (f : A →+* B) (g : B →+* C) (hg : g.Flat)
    (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hf : IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (g.comp f)).comparison.app K) := by
  have hgK := flat_comparison g hg ((Fℤ(f)).obj K)
  have hmap : IsIso ((totalDerivedExtensionScalars.{0,0,0} g).functor.map
      ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K)) :=
    (totalDerivedExtensionScalars.{0,0,0} g).functor.map_isIso _
  have ht : IsIso ((extensionOfScalarsComplexComp.{0,0} f g).inv.app K) := inferInstance
  rw [← isIso_comp_left_iff
    ((totalDerivedExtensionScalarsComp.{0,0} f g).hom.app (DerivedCategory.Q.obj K)),
    ← totalDerivedExtensionScalarsComp_comparison]
  exact IsIso.comp_isIso' hmap (IsIso.comp_isIso' hgK ht)

private theorem rational_flat (A : Type) [CommRing A] :
    (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[ℤ] ℚ).Flat := by
  change (algebraMap A (A ⊗[ℤ] ℚ)).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

private theorem regular_h (A : Type) [CommRing A] : IsRegular H(A) := by
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  intro x y hxy
  apply (constLiftEquiv A).injective
  apply PowerSeries.X_mul_cancel
  rw [← (constLiftEquiv_spec A).1, ← map_mul, ← map_mul]
  exact congrArg (constLiftEquiv A) hxy

private theorem extend_regular {t : A} (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (n : ℤ) :
    IsSMulRegular ((K.extend ι).X n) t := by
  by_cases hn : ∃ i, (ι).f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := (K.extendXIso ι hi).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ι n (fun i h => hn ⟨i, h⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

end ScalarExtension

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)

/-- Paper: Complete equation (I.3.5.5.2), p. 108. For the framed Jackson complex
the canonical derived-to-termwise comparison is invertible at every
rational precision, by regularity of `h^m` followed by flat base change. -/
theorem rational_comparison_isIso (m : ℕ) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (ratPrecMap R m)).comparison.app
      (L.relComplex.extend ι)) := by
  refine comp_comparison (Ideal.Quotient.mk (hIdeal(Ah(R)) ^ m)) _
    (rational_flat _) _ ?_
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ (H(R) ^ m)
    (Ideal.span_singleton_pow _ _) (IsRegular.pow m (regular_h R)) _
    (fun n => IsSMulRegular.pow m (extend_regular L.relComplex L.relComplex_regular n))

section Forms

include L

private theorem flat_of_frame : Module.Flat R E := by
  let P := MvPolynomial (Fin e) R
  let : Algebra P E := L.y.toRingHom.toAlgebra
  have : IsScalarTower R P E := IsScalarTower.of_algebraMap_eq (fun r => (L.y.commutes r).symm)
  have : Algebra.Etale P E := L.etale
  exact Module.Flat.trans R P E

private theorem forms_flat (n : ℤ) :
    Module.Flat R (((deRhamComplex R E).extend ι).X n) := by
  by_cases hn : ∃ i, (ι).f i = n
  · obtain ⟨i, hi⟩ := hn
    have := flat_of_frame L
    have : Module.Free E (⋀[E]^i (Ω[E⁄R])) := Module.Free.of_basis (L.formsBasis i)
    have : Module.Flat R ((deRhamComplex R E).X i) :=
      Module.Flat.trans R E ↥(⋀[E]^i (Ω[E⁄R]))
    exact Module.Flat.of_linearEquiv ((deRhamComplex R E).extendXIso ι hi).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      ((deRhamComplex R E).isZero_extend_X ι n (fun i h => hn ⟨i, h⟩))
    infer_instance

private theorem forms_bounded :
    CochainComplex.IsStrictlyLE ((deRhamComplex R E).extend ι) (e : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  by_cases hmem : ∃ i, (ι).f i = n
  · obtain ⟨i, rfl⟩ := hmem
    change (e : ℤ) < i at hn
    have : IsEmpty (Fin i ↪o Fin e) := ⟨fun J => by
      have hle := Fintype.card_le_of_injective _ J.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega⟩
    apply ModuleCat.isZero_iff_subsingleton.mpr
    let a := ((deRhamComplex R E).extendXIso ι (rfl : (ι).f i = (ι).f i)).toLinearEquiv
    exact Function.Injective.subsingleton
      ((L.formsBasis i).equivFun.injective.comp a.injective)
  · exact (deRhamComplex R E).isZero_extend_X ι n (fun i h => hmem ⟨i, h⟩)

/-- The ordinary relative de Rham complex on a framed chart is K-flat over
the base. The basis in degree `p` is empty once `p` exceeds the fibre dimension. -/
theorem forms_kFlat : CochainComplex.KFlat ((deRhamComplex R E).extend ι) := by
  have := forms_bounded L
  have := forms_flat L
  exact CochainComplex.KFlat.kFlat_of_flat _ e

end Forms

end Masullo.ADII.Scholze.RelFrame
