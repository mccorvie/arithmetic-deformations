module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Cone
public import StacksFrontier.Homology.DerivedIndexing.Extend

/-! Complete II.3.8.4.1. Derived reduction of a nonnegative complex
commutes with an additive functor, naturally in the complex. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

open PrimeComparison.FiniteFixed
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive]

private theorem square {K L : CochainComplex A ℤ} (s : K ⟶ K) (t : L ⟶ L) (f : K ⟶ L)
    (w : s ≫ f = f ≫ t)
    (v : (F.mapHomologicalComplex upZ).map s ≫ (F.mapHomologicalComplex upZ).map f =
      (F.mapHomologicalComplex upZ).map f ≫ (F.mapHomologicalComplex upZ).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t F).inv =
      (mappingCone.mapHomologicalComplexIso s F).inv ≫
        (F.mapHomologicalComplex upZ).map (mappingCone.map s t f f w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t F i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s F i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← F.map_comp, ← F.map_comp] <;> congr 1 <;> simp

private def scalarIso {m : ℕ} {K : CochainComplex B ℤ} {s : K ⟶ K} (e : m • 𝟙 K = s) :
    (reduction m).obj K ≅ mappingCone s :=
  eqToIso (congrArg (fun f : K ⟶ K ↦ mappingCone f) e)

private theorem scalar_square {K L : CochainComplex B ℤ} {s : K ⟶ K} {t : L ⟶ L}
    {m : ℕ} (hs : m • 𝟙 K = s) (ht : m • 𝟙 L = t) (f : K ⟶ L) (h : s ≫ f = f ≫ t) :
    (reduction m).map f ≫ (scalarIso ht).hom =
      (scalarIso hs).hom ≫ mappingCone.map s t f f h := by
  subst s t
  change (reduction m).map f ≫ 𝟙 _ = 𝟙 _ ≫ (reduction m).map f
  rw [Category.comp_id, Category.id_comp]

private theorem scalar (m : ℕ) (K : CochainComplex A ℤ) :
    m • 𝟙 ((F.mapHomologicalComplex upZ).obj K) = (F.mapHomologicalComplex upZ).map (m • 𝟙 K) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private def commute (m : ℕ) :
    F.mapHomologicalComplex upZ ⋙ reduction m ≅ reduction m ⋙ F.mapHomologicalComplex upZ :=
  NatIso.ofComponents (fun K ↦ scalarIso (scalar F m K) ≪≫
    (mappingCone.mapHomologicalComplexIso (m • 𝟙 K) F).symm) (by
      intro K L f
      have w : (m • 𝟙 K) ≫ f = f ≫ (m • 𝟙 L) := by simp
      have v := congrArg (F.mapHomologicalComplex upZ).map w
      rw [Functor.map_comp, Functor.map_comp] at v
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.comp_map]
      rw [← Category.assoc, scalar_square (scalar F m K) (scalar F m L) _ v,
        Category.assoc, square F _ _ f w v, Category.assoc]
      rfl)

/-- Extend a nonnegative complex, then reduce by a scalar cone. -/
@[expose] public def modFunctor (A : Type*) [Category* A] [Abelian A] (m : ℕ) :
    CochainComplex A ℕ ⥤ CochainComplex A ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor _ ⋙ reduction m

/-- Interchange with an additive functor before and after reduction. -/
public def interchange (m : ℕ) :
    F.mapHomologicalComplex (.up ℕ) ⋙ modFunctor B m ≅ modFunctor A m ⋙ F.mapHomologicalComplex upZ := by
  unfold modFunctor
  exact Functor.isoWhiskerRight (Stacks.DerivedIndexing.mapExtendNatIso F emb) (reduction m) ≪≫
      Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor A) (commute F m)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
