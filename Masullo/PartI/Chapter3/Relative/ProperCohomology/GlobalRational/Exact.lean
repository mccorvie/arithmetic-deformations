module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Mayer
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. A natural comparison of a kernel
with the homotopy fibre of an epimorphism, for applying two-open descent
to resolutions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
local notation "Ch(" C ")" => CochainComplex C ℤ

section Kernel

variable {C : Type*} [Category* C] [Abelian C]
  (S : ShortComplex Ch(C))

open CochainComplex.mappingCone

private def rotated : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  (rotateHomotopyEquiv S.f).hom ≫ mappingCone.map (inr S.f) S.g (𝟙 _)
    (descShortComplex S) (by rw [inr_descShortComplex, Category.id_comp])

private lemma rotated_quasi (hS : S.ShortExact) : QuasiIso (rotated S) := by
  have := quasiIso_descShortComplex hS
  have h : inr S.f ≫ descShortComplex S = 𝟙 _ ≫ S.g := by simp
  have hq : QuasiIso (mappingCone.map _ _ _ _ h) := by
    let a := Q.mapTriangle.map (triangleMap _ _ _ _ h)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
      (isIso₃_of_isIso₁₂ a (mappingCone_triangle_distinguished _)
        (mappingCone_triangle_distinguished _) (inferInstanceAs (IsIso (Q.map (𝟙 S.X₂))))
          (inferInstanceAs (IsIso (Q.map (descShortComplex S)))))
  unfold rotated
  infer_instance

private lemma rotated_f (n : ℤ) :
    (rotated S).f n = S.f.f (n+1) ≫ (inl S.g).v (n+1) n (by lia) := by
  simp [rotated, rotateHomotopyEquiv, mappingCone.map, lift_desc_f _ _ _ _ _ _ _ _ _ rfl,
    (inl S.f).leftShift_v 1 0 _ _ n _ (n + 1) (by lia),
    (HomComplex.Cochain.ofHom S.f).leftShift_v 1 1 _ n (n + 1) rfl (n + 1) (by lia)]

private lemma rotated_natural {S T : ShortComplex Ch(C)} (u : S ⟶ T) :
    u.τ₁⟦(1 : ℤ)⟧' ≫ rotated T =
      rotated S ≫ mappingCone.map S.g T.g u.τ₂ u.τ₃ u.comm₂₃.symm := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, rotated_f, rotated_f]
  simp [mappingCone.map]
  rw [← Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f, u.comm₁₂,
    HomologicalComplex.comp_f]

/-- The comparison from the left term of a short complex to the homotopy
fibre of its second map. -/
def toFibre : S.X₁ ⟶ (mappingCone S.g)⟦(-1 : ℤ)⟧ :=
  (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).inv.app S.X₁ ≫ (rotated S)⟦(-1 : ℤ)⟧'

/-- Short exact sequences compute the homotopy fibre. -/
theorem toFibre_quasi (hS : S.ShortExact) : QuasiIso (toFibre S) := by
  have := rotated_quasi S hS
  unfold toFibre
  infer_instance

/-- Naturality before passing to the derived category, needed for iteration. -/
theorem toFibre_natural {S T : ShortComplex Ch(C)} (u : S ⟶ T) :
    u.τ₁ ≫ toFibre T =
      toFibre S ≫ (mappingCone.map S.g T.g u.τ₂ u.τ₃ u.comm₂₃.symm)⟦(-1 : ℤ)⟧' := by
  unfold toFibre
  have e := (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).inv.naturality u.τ₁
  simp only [Functor.id_map, Functor.comp_map] at e
  rw [← Category.assoc, e, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, rotated_natural]

end Kernel
end Masullo.ADII.Scholze.Projectivity.GlobalRational
