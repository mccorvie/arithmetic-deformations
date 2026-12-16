module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.SingleRing
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Fields.Reduction
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Complete II.3.8.4.1. The integral constant 1 in the Frobenius fibre. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Fields

open CategoryTheory Category Pretriangulated CochainComplex DerivedCategory
open PrimeComparison ArtinSchreier FiniteFixed BaseOpen
attribute [local instance] HasDerivedCategory.standard
universe u

private theorem distinguished {K : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K) :
    FiniteFixed.lift.{u}.mapTriangle.obj (mappingCocone.triangle φ) ∈ distTriang _ := by
  let F := AddCommGrpCat.uliftFunctor.{u+1,u}
  let T := mappingCocone.triangle φ
  exact isomorphic_distinguished _
    (F.mapDerivedCategory.map_distinguished _ (mappingCocone_triangle_distinguished φ)) _
    ((Functor.mapTriangleIso F.mapDerivedCategoryFactors).symm.app T ≪≫
      (Functor.mapTriangleCompIso Q F.mapDerivedCategory).app T)

variable (E : Type u) [CommRing E]
private def integers :
    AddCommGrpCat.of (ULift.{u+1} ℤ) ⟶ AddCommGrpCat.of (ULift.{u+1} E) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Int.castRingHom E).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

private theorem indivisible (p : ℕ) (hp : ¬ IsUnit (p : E))
    (b : AddCommGrpCat.of (ULift.{u+1} ℤ) ⟶ AddCommGrpCat.of (ULift.{u+1} E)) :
    integers E ≠ p • b := by
  intro h
  apply hp
  apply isUnit_of_dvd_one
  refine ⟨(b (ULift.up 1)).down, ?_⟩
  have eq := ConcreteCategory.congr_hom h (ULift.up 1)
  have hd := congrArg ULift.down eq
  change ((1 : ℤ) : E) = p • (b (ULift.up 1)).down at hd
  simpa only [Int.cast_one, nsmul_eq_mul] using hd

private def liftedSingle (M : AddCommGrpCat.{u}) :
    FiniteFixed.lift.{u}.obj ((CochainComplex.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.uliftFunctor.{u+1,u}.obj M) :=
  Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
    AddCommGrpCat.uliftFunctor.{u+1,u} (.up ℤ) 0).app M)

private theorem commute {M : AddCommGrpCat.{u}} (f : M ⟶ M) :
    (liftedSingle M).inv ≫ FiniteFixed.lift.{u}.map ((CochainComplex.singleFunctor _ 0).map f) =
    (DerivedCategory.singleFunctor _ 0).map (AddCommGrpCat.uliftFunctor.{u+1,u}.map f) ≫
      (liftedSingle M).inv :=
  (Q.map_comp _ _).symm.trans ((Q.congr_map
    ((HomologicalComplex.singleMapHomologicalComplex
      AddCommGrpCat.uliftFunctor.{u+1,u} (.up ℤ) 0).inv.naturality f).symm).trans
        (Q.map_comp _ _))

variable (g : E →+* E)

private theorem fixed :
    integers E ≫ AddCommGrpCat.uliftFunctor.{u+1,u}.map
      (AddCommGrpCat.ofHom g.toAddMonoidHom) = integers E := by
  ext ⟨x⟩
  exact congrArg ULift.up (map_intCast g x)

private theorem lift_fixed {M : AddCommGrpCat.{u}} (f : M ⟶ M)
    (a : AddCommGrpCat.of (ULift.{u+1} ℤ) ⟶ AddCommGrpCat.uliftFunctor.{u+1,u}.obj M)
    (ha : a ≫ AddCommGrpCat.uliftFunctor.{u+1,u}.map f = a) :
    let ψ := 𝟙 _ - (CochainComplex.singleFunctor _ 0).map f
    ∃ c : (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u+1} ℤ)) ⟶
        FiniteFixed.lift.{u}.obj (mappingCocone ψ),
      c ≫ FiniteFixed.lift.{u}.map (mappingCocone.fst ψ) ≫ (liftedSingle M).hom =
        (DerivedCategory.singleFunctor _ 0).map a := by
  intro ψ
  let i := liftedSingle M
  let S := DerivedCategory.singleFunctor AddCommGrpCat.{u+1} 0
  have hz : (S.map a ≫ i.inv) ≫ FiniteFixed.lift.{u}.map ψ = 0 := by
    unfold ψ i
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.comp_sub,
      comp_id, assoc, commute f, ← assoc, ← Functor.map_comp, ha, sub_self]
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ (distinguished ψ) (S.map a ≫ i.inv) hz
  refine ⟨c, ?_⟩
  change S.map a ≫ i.inv = c ≫ FiniteFixed.lift.{u}.map (mappingCocone.fst ψ) at hc
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ i.hom) hc.symm).trans (by simp [S]))

/-- Integers map to the integral fibre of one minus any ring endomorphism.
When p is not a unit their image survives derived reduction modulo p. -/
public theorem survives_fibre (p : ℕ) (hp : ¬ IsUnit (p : E)) :
    ∃ c : (DerivedCategory.singleFunctor _ 0).obj (AddCommGrpCat.of (ULift.{u+1} ℤ)) ⟶
      FiniteFixed.lift.{u}.obj (singleFibre (CommRingCat.of E) (CommRingCat.ofHom g)),
      (FiniteFixed.derivedReduction p).map c ≠ 0 := by
  obtain ⟨c, hc⟩ := lift_fixed (AddCommGrpCat.ofHom g.toAddMonoidHom) (integers E) (fixed E g)
  refine ⟨c, fun h => survives p (integers E) (indivisible E p hp) ?_⟩
  refine ((FiniteFixed.derivedReduction p).congr_map hc.symm).trans ?_
  rw [Functor.map_comp]
  exact (congrArg (· ≫ _) h).trans Limits.zero_comp

end Masullo.ADIV.Interpolation.NearbyCycles.Fields
