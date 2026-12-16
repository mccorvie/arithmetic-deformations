module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Cosimplicial
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Homology.DerivedIndexing.Extend
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The chart and simplex indices

The derived limit of alternating cochains equals the single derived limit
on pairs of charts and simplices. We use the injective resolution on pairs
to make this compatible with the model of prismatic sections in §3.1.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits DerivedCategory AlgebraicTopology
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u

variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "P" => (I × Δ)
local notation "eN" => ComplexShape.embeddingUpNat

/-- Sections of a termwise injective bounded-below model compute the derived limit. -/
public theorem sections_of_injective (K : Plus (I ⥤ ModuleCat.{u} R))
    (L : CochainComplex (I ⥤ ModuleCat.{u} R) ℤ)
    [L.IsStrictlyGE 0] (hL : ∀ n, Injective (L.X n)) (e : Plus.ι.obj K ≅ Q.obj L) :
    Nonempty (Plus.ι.obj ((lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus.obj K) ≅
      Q.obj ((lim.mapHomologicalComplex _).obj L)) := by
  let Z : CochainComplex (InjectiveObject (I ⥤ ModuleCat.{u} R)) ℤ :=
    HomologicalComplex.liftObjectProperty _ L hL
  have hZ : Z.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (L.IsStrictlyGE 0)
  let F := lim (J := I) (C := ModuleCat.{u} R)
  let J := (InjectiveObject.ι (I ⥤ ModuleCat.{u} R)).mapCochainComplexPlus.obj ⟨Z, 0, hZ⟩
  let k : K ≅ Plus.Q.obj J := Plus.ι.preimageIso e
  exact ⟨Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso k ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app J)).symm) ≪≫
    (Plus.QCompιIso _).app (F.mapCochainComplexPlus.obj J)⟩

/-- A resolution of a single diagram computes its derived limit. -/
public theorem derivedRow_resolution (D : I ⥤ ModuleCat.{u} R) (J : InjectiveResolution D) :
    Nonempty (derivedRow D ≅ Q.obj ((lim.mapHomologicalComplex _).obj J.cochainComplex)) := by
  exact sections_of_injective ((Plus.singleFunctor _ 0).obj D) J.cochainComplex
    (fun _ => inferInstance) ((Plus.singleFunctorιIso _ 0).app D ≪≫
      (singleFunctorIsoCompQ _ 0).app D ≪≫ asIso (Q.map J.ι'))

/-- Isomorphic diagrams give isomorphic derived limits. -/
public def derivedRowIso {D D' : I ⥤ ModuleCat.{u} R} (e : D ≅ D') : derivedRow D ≅ derivedRow D' :=
  (Plus.singleFunctor _ 0 ⋙ (lim (J := I) (C := ModuleCat.{u} R)).rightDerivedFunctorPlus ⋙ Plus.ι).mapIso e

private theorem cofaces_d {A : Type*} [Category* A] [Abelian A] (D : Δ ⥤ A) (n : ℕ) :
    ((alternatingCofaceMapComplex A).obj D).d n (n+1) = AlternatingCofaceMapComplex.objD D n :=
  CochainComplex.of_d (fun k => D.obj ⦋k⦌) _ n

private def cofacesIso (D : I ⥤ Δ ⥤ ModuleCat.{u} R) :
    diagramComplex (D ⋙ alternatingCofaceMapComplex (ModuleCat.{u} R)) ≅
      (alternatingCofaceMapComplex (I ⥤ ModuleCat.{u} R)).obj D.flip := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  rintro n _ rfl
  erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  symm
  apply NatTrans.ext
  funext i
  change ((alternatingCofaceMapComplex (ModuleCat.{u} R)).obj (D.obj i)).d n (n+1) =
    (((alternatingCofaceMapComplex (I ⥤ ModuleCat.{u} R)).obj D.flip).d n (n+1)).app i
  erw [cofaces_d, cofaces_d]
  simp only [AlternatingCofaceMapComplex.objD, NatTrans.app_sum, NatTrans.app_zsmul]
  rfl

private def transpose : (P ⥤ ModuleCat.{u} R) ≌ (Δ ⥤ (I ⥤ ModuleCat.{u} R)) :=
  Functor.currying.symm.trans Functor.flipping

local notation "T" => Equivalence.functor (transpose (I := I) (R := R))
local notation "S" => T ⋙ lim (J := Δ)

private def limIso : (S) ⋙ lim (J := I) (C := ModuleCat.{u} R) ≅ lim (J := P) (C := ModuleCat.{u} R) := by
  let F : (ModuleCat.{u} R) ⥤ (P ⥤ ModuleCat.{u} R) := Functor.const I ⋙ Functor.const Δ ⋙
    (transpose (I := I) (R := R)).inverse
  let a : F ⊣ (S) ⋙ lim := constLimAdj.comp
    (constLimAdj.comp (transpose (I := I) (R := R)).symm.toAdjunction)
  let w : F ≅ Functor.const P :=
    NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro i j f
      change (𝟙 X ≫ 𝟙 X) ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
      simp only [Category.id_comp])) (by
        intro X Y f
        apply NatTrans.ext
        funext i
        exact (Category.comp_id f).trans (Category.id_comp f).symm)
  exact (a.ofNatIsoLeft w).rightAdjointUniq constLimAdj

private theorem cofaces_resolution (D : P ⥤ ModuleCat.{u} R) (J : InjectiveResolution D) :
    Nonempty (Q.obj (((alternatingCofaceMapComplex (I ⥤ ModuleCat.{u} R)).obj ((T).obj D)).extend eN) ≅
      Q.obj (((S).mapHomologicalComplex _).obj J.cochainComplex)) := by
  let F := T
  let a := (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app D ≫
    (F.mapHomologicalComplex _).map J.ι
  let L := (F.mapHomologicalComplex _).obj J.cocomplex
  have : QuasiIso a := by
    dsimp only [a]
    infer_instance
  have hL (n : ℕ) : Injective (L.X n) := F.injective_obj (J.cocomplex.X n)
  obtain ⟨s⟩ := cosimplicialResolution a
  exact ⟨s ≪≫ Q.mapIso (Stacks.DerivedIndexing.mapExtendIso
    (lim (J := Δ) (C := (I ⥤ ModuleCat.{u} R))) eN L ≪≫
    (lim.mapHomologicalComplex _).mapIso (Stacks.DerivedIndexing.mapExtendIso F eN J.cocomplex))⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The derived limit of the
alternating cochain complexes on the chart category equals the derived
limit on pairs of charts and simplices. -/
public theorem derivedDiagram_cofaces (D : I ⥤ Δ ⥤ ModuleCat.{u} R) :
    Nonempty (derivedDiagram (D ⋙ alternatingCofaceMapComplex (ModuleCat.{u} R)) ≅
      derivedRow (Functor.uncurry.obj D)) := by
  let Z := Functor.uncurry.obj D
  let J := InjectiveResolution.of Z
  let K := diagramPlus (D ⋙ alternatingCofaceMapComplex (ModuleCat.{u} R))
  let L : CochainComplex (I ⥤ ModuleCat.{u} R) ℤ :=
    ((S).mapHomologicalComplex _).obj J.cochainComplex
  let α : D.flip ≅ (T).obj Z := Functor.flipping.functor.mapIso (Functor.currying.unitIso.app D)
  let β := cofacesIso D ≪≫ (alternatingCofaceMapComplex (I ⥤ ModuleCat.{u} R)).mapIso α
  let e : Plus.ι.obj K ≅ Q.obj L :=
    Q.mapIso (((eN).extendFunctor (I ⥤ ModuleCat.{u} R)).mapIso β) ≪≫ (cofaces_resolution Z J).some
  have hL : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => (S).map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  have hi (n : ℤ) : Injective (L.X n) := constLimAdj.map_injective _
    ((T).injective_obj (J.cochainComplex.X n))
  exact ⟨(sections_of_injective K L hi e).some ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex limIso (.up ℤ)).app J.cochainComplex) ≪≫
    (derivedRow_resolution Z J).some.symm⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
