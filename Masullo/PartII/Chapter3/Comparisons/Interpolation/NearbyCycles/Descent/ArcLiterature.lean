module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.RingTheory.RingHom.ArcCover
import Masullo.Meta.StandardResult

/-! Ordinary arc descent for finite constant coefficients on affines. -/

noncomputable section
namespace Masullo.EtaleDescent

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite HomologicalComplex
open scoped Simplicial
universe u
local notation "N" => ComplexShape.up ℕ

/-- Standard result: Bhargav Bhatt and Akhil Mathew, *The arc-topology*,
arXiv:1807.04725v4, Theorem 5.4, p. 38. Affine single-cover case over Spec ℤ
for the constant torsion sheaf ℤ/m. Evaluate an integral injective resolution
on the big étale site, take alternating cofaces of the Čech diagram and
reduce the augmentation modulo m by the two-term free resolution.
The degreewise equation specifies the canonical edge map. -/
public standard_result bhattMathew_arc [ComplexShape.TensorSigns N]
    (m : ℕ) [NeZero m] (a : Arrow CommRingCat.{u}) (ha : a.hom.hom.IsArcCover)
    (I : InjectiveResolution ((constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} ℤ)))) :
    let P := sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
    let E := opOp CommRingCat.{u} ⋙ Scheme.Spec.op ⋙
      ((P.mapHomologicalComplex N).obj I.cocomplex).asFunctor
    let D : HomologicalComplex₂ AddCommGrpCat.{u+1} N N := (alternatingCofaceMapComplex _).obj (a.cechConerve ⋙ E)
    ∀ f : E.obj a.left ⟶ D.total N,
      (∀ i : ℕ, f.f i = (E.map (a.augmentedCechConerve.hom.app ⦋0⦌)).f i ≫
        D.ιTotal N 0 i i (Nat.zero_add i)) →
      let g := extendMap f ComplexShape.embeddingUpNat
      QuasiIso (CochainComplex.mappingCone.map (m • 𝟙 _) (m • 𝟙 _) g g (by
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]))

end Masullo.EtaleDescent
