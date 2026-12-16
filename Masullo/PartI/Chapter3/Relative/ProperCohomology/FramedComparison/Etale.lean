module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Augmentation
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeForms
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Nakayama
import Masullo.PartI.Chapter3.Absolute.Frobenius.FramedCompletion
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! ADII 9.3.1 and Complete I.3.5.5.1, pp. 107–108.
The empty system of relative parameters. The comparison is over the
specified completed base and uses the full filtered presentation nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
variable (E : (smoothAlgebras R).FullSubcategory)
variable (G : CompatibleFrame F E)

open HomologicalComplex Limits
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "A" => Ah(R)
local notation "J" => RelFrame.relCoeff R E.obj
local notation "K" => Functor.obj (CochainComplex.single₀ (ModuleCat A)) J
local notation "res" => ModuleCat.restrictScalars (constAug R)
local notation "resK" => Functor.mapHomologicalComplex (res) (ComplexShape.up ℕ)
local notation "hA" => algebraMap S (A) h
local notation "emb" => ComplexShape.embeddingUpNat

section

private theorem completed (T : Type) [CommRing T] :
    IsAdicComplete (Ideal.span {algebraMap S Ah(T) h}) Ah(T) := by
  let I := Ideal.span {algebraMap S (S ⊗[ℤ] T) h}
  have ht : IsAdicComplete (I.map (algebraMap (S ⊗[ℤ] T) Ah(T))) Ah(T) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  dsimp only [I] at ht
  rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply] at ht
  exact ht

private theorem coeff_complete : IsAdicComplete (Ideal.span {hA}) J := by
  let := (baseMap R E.obj).toRingHom.toAlgebra
  change IsAdicComplete (Ideal.span {hA}) Ah(E.obj)
  rw [← IsAdicComplete.map_algebraMap_iff («S» := Ah(E.obj)), Ideal.map_span, Set.image_singleton]
  have he : algebraMap (A) Ah(E.obj) hA = algebraMap S Ah(E.obj) h := (baseMap R E.obj).commutes h
  rw [he]
  exact completed _

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The augmented term is
derived complete over the completed base for any smooth algebra. -/
theorem single_complete :
    IsDerivedComplete (Ideal.span {hA}) (DerivedCategory.Q.obj ((K).extend emb)) := by
  apply FramedCompletion.derived_of_terms
  rintro (_ | n)
  · exact coeff_complete E
  · have : Subsingleton ((K).X (n+1)) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_single_obj_X (.up ℕ) 0 (J) (n+1) (Nat.succ_ne_zero _))
    infer_instance

end

section
variable (V : generators F E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For the empty system of
parameters the completed étale section is a quasi-isomorphism onto the
actual expanded normalized nerve. -/
theorem augmentation_quasiIso : QuasiIso (augmentation F E G V) := by
  let f := augmentation F E G V
  let g := (resK).map (specialAugmentation F E G V)
  have hg : QuasiIso g := by
    have := specialAugmentation_quasiIso F E G V
    exact quasiIso_map_of_preservesHomology (specialAugmentation F E G V) (res)
  let ev := (CategoryTheory.evaluation (Sm)
    (CochainComplex (ModuleCat.{0} (A)) ℕ)).obj E
  have ht := (relativeReduction_shortExact F).map_of_exact ev
  refine Projectivity.quasiIso_of_parameter hA (single_exact E) ht
    ⟨f, f, g, ?_, augmentation_reduce F E G V⟩ (𝟙 (K)) (𝟙 ((relativeComplex F).obj E))
    (inferInstanceAs (QuasiIso (𝟙 (K))))
    (inferInstanceAs (QuasiIso (𝟙 ((relativeComplex F).obj E)))) (Category.id_comp _) (Category.id_comp _)
    (single_complete E) (relative_complete F E) hg
  change f ≫ (hA • 𝟙 _) = (hA • 𝟙 _) ≫ f
  rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The full normalized
Taylor nerve on a chart étale over the common polynomial block computes
the completed coefficient module in degree zero. -/
def derivedIso :
    DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ≅
      DerivedCategory.Q.obj ((K).extend emb) := by
  let := generators_filtered F E
  let V := Classical.choice (IsFiltered.nonempty (C := generators F E))
  have := augmentation_quasiIso F E G V
  exact (asIso (DerivedCategory.Q.map (extendMap (augmentation F E G V) emb))).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. On the identity algebra
the comparison is induced by the specified scalar action. -/
theorem identity_quasiIso (V : generators F (baseObject R)) :
    QuasiIso (augmentation F (baseObject R) ⟨F, fun _ => rfl⟩ V) :=
  augmentation_quasiIso F _ _ V

end Masullo.ADII.Scholze.RelativeTotal.Framed

namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory HomologicalComplex Limits RelativeNerve
attribute [local instance] HasDerivedCategory.standard
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
  (E : (smoothAlgebras R).FullSubcategory)
local notation "emb" => ComplexShape.embeddingUpNat

private def emptyIso (L : RelFrame d 0 R E.obj) :
    L.relComplex ≅ (CochainComplex.single₀ _).obj (RelFrame.relCoeff R E.obj) := by
  let e := (relComplex_zero L).1.some
  let f := (CochainComplex.toSingle₀Equiv _ _).symm e.hom
  have hf : IsIso f := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    rintro (_ | n)
    · dsimp only [f]
      rw [CochainComplex.toSingle₀Equiv_symm_apply_f_zero]
      infer_instance
    · exact ⟨⟨0, ((relComplex_zero L).2 _ (Nat.succ_pos n)).eq_of_src _ _,
        (isZero_single_obj_X (.up ℕ) 0 (RelFrame.relCoeff R E.obj) _ (Nat.succ_ne_zero n)).eq_of_src _ _⟩⟩
  exact asIso f

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The framed comparison
for any smooth algebra with an empty étale system of fibre parameters,
including the identity algebra. -/
theorem hframe_zero (L : RelFrame d 0 R E.obj) (hL : L.base = F) :
    Nonempty (DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ≅
      DerivedCategory.Q.obj (L.relComplex.extend emb)) := by
  have h : ∀ i, L.total.x (MvPolynomial.X i) = baseValue F E i := by
    intro i
    change MvPolynomial.aeval L.coords (MvPolynomial.X (Fin.castAdd 0 i)) = _
    rw [MvPolynomial.aeval_X, RelFrame.coords, Fin.append_left, hL]
    rfl
  exact ⟨Framed.derivedIso F E ⟨L.total, h⟩ ≪≫
    DerivedCategory.Q.mapIso (((emb).extendFunctor _).mapIso (emptyIso E L).symm)⟩

end Masullo.ADII.Scholze.RelativeTotal
