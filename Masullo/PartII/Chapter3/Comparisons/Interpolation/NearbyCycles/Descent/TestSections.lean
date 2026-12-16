module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestResolution
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.LinearYonedaObj

/-! Complete II.3.8.4.1. Computing the complex of derived sections
using the projective resolution attached to the given presentation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
open CategoryTheory TauCeti PrimeComparison Coherent Opposite AlgebraicTopology
open scoped Simplicial
universe u

section
variable {B : Type*} [Category.{u} B] [Abelian B] (A : B)

private theorem differential (X : SimplicialObject B) (n : ℕ) :
    (preadditiveYoneda.obj A).map ((AlternatingFaceMapComplex.obj X).d (n+1) n).op =
      ((alternatingCofaceMapComplex _).obj (X.rightOp ⋙ preadditiveYoneda.obj A)).d n (n+1) := by
  have h := CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD
    (X.rightOp ⋙ preadditiveYoneda.obj A)) n
  refine Eq.trans ?_ h.symm
  rw [AlternatingFaceMapComplex.obj_d_eq, op_sum, Functor.map_sum]
  simp only [AlternatingCofaceMapComplex.objD, op_zsmul, Functor.map_zsmul]
  rfl

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} (D : RelativeCech p R)
    (A : Test p R ⥤ AddCommGrpCat.{u+1})

/-- Apply coefficients to the actual Čech presentation, by additive Yoneda. -/
public def valuesIso :
    (freeRows (vertices D)).left.rightOp ⋙ preadditiveYoneda.obj A ≅ chart D ⋙ A :=
  NatIso.ofComponents (fun a ↦ (Global.yoneda D a A).toAddCommGrpIso) (by
    intro a b θ
    exact ConcreteCategory.hom_ext _ _ (fun f ↦ yoneda_simplex D A θ f))

/-- Hom from the resolution into the coefficients, in nonnegative degrees. -/
@[expose] public def sections : CochainComplex AddCommGrpCat.{u+1} ℕ :=
  ((preadditiveYoneda.obj A).mapHomologicalComplex _).obj (resolution D).complex.op

private def applyHomIso :
    sections D A ≅ ((alternatingCofaceMapComplex _).obj
      ((freeRows (vertices D)).left.rightOp ⋙ preadditiveYoneda.obj A)) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      erw [Category.id_comp, Category.comp_id]
      exact (differential A (freeRows (vertices D)).left i).symm)

/-- The original alternating cofaces compute the derived sections of
the coefficients on the category of all bounded marked prisms. -/
public def sectionsIso : sections D A ≅
    (alternatingCofaceMapComplex _).obj (chart D ⋙ A) :=
  applyHomIso D A ≪≫ (alternatingCofaceMapComplex _).mapIso (valuesIso D A)

/-- The comparison is evaluation on the universal tuple in every degree. -/
public theorem sectionsIso_apply (n : ℕ) (f : freeTerm D ⦋n⦌ ⟶ A) :
    (sectionsIso D A).hom.f n f = Global.yoneda D ⦋n⦌ A f := by
  rfl

/-- The corresponding map on derived sections is postcomposition. -/
@[expose] public def sectionsMap {B : Test p R ⥤ AddCommGrpCat.{u+1}} (f : A ⟶ B) :
    sections D A ⟶ sections D B :=
  (NatTrans.mapHomologicalComplex (preadditiveYoneda.map f) _).app (resolution D).complex.op

/-- The cochain identification is natural, including for Frobenius. -/
public theorem sectionsIso_natural {B : Test p R ⥤ AddCommGrpCat.{u+1}} (f : A ⟶ B) :
    sectionsMap D A f ≫ (sectionsIso D B).hom = (sectionsIso D A).hom ≫
      (alternatingCofaceMapComplex _).map (Functor.whiskerLeft (chart D) f) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ (fun g ↦ yoneda_post D ⦋n⦌ A g f)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
