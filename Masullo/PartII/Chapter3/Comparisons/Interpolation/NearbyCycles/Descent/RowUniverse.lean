module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.ULift

/-! Complete II.3.8.4.1. Inverting a lifted integral map modulo p
can be checked on its scalar cone before lifting universes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open CategoryTheory CochainComplex PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {K L : CochainComplex C ℤ}
    (a : K ⟶ K) (b : L ⟶ L) (f : K ⟶ L)

local notation "H" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

private theorem cone_square (h : a ≫ f = f ≫ b) (h' : (H).map a ≫ (H).map f = (H).map f ≫ (H).map b) :
    (H).map (mappingCone.map a b f f h) ≫ (mappingCone.mapHomologicalComplexIso b F).hom =
      (mappingCone.mapHomologicalComplexIso a F).hom ≫
        mappingCone.map _ _ ((H).map f) ((H).map f) h' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n
  apply mappingCone.ext_from _ (n + 1) n rfl <;>
    simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]

private theorem quasiIso_cone (h : a ≫ f = f ≫ b) {a' : (H).obj K ⟶ (H).obj K} {b' : (H).obj L ⟶ (H).obj L}
    (ha : (H).map a = a') (hb : (H).map b = b')
    (h' : a' ≫ (H).map f = (H).map f ≫ b')
    (hq : QuasiIso ((H).map (mappingCone.map a b f f h))) :
    QuasiIso (mappingCone.map _ _ ((H).map f) ((H).map f) h') := by
  subst a' b'
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (mappingCone.mapHomologicalComplexIso a F)
    (mappingCone.mapHomologicalComplexIso b F)
    (cone_square F a b f h h').symm)).mp hq

end

/-- Passing a comparison of integral complexes to the universe of the
étale site preserves invertibility after derived scalar reduction. -/
public theorem invert_lift {K L : CochainComplex AddCommGrpCat.{u} ℤ} (m : ℕ)
    (f : K ⟶ L) (h : QuasiIso ((reduction m).map f)) :
    IsIso ((PrimeComparison.FiniteFixed.derivedReduction m).map (lift.{u}.map f)) := by
  let U := AddCommGrpCat.uliftFunctor.{u+1,u}
  let G := U.mapHomologicalComplex (.up ℤ)
  have hu : QuasiIso (G.map ((reduction m).map f)) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).mpr h
  apply (isIso_derivedReduction_map_iff m (G.map f)).mpr
  exact quasiIso_cone U (m • 𝟙 K) (m • 𝟙 L) f (by simp)
    (show G.map (m • 𝟙 K) = m • 𝟙 (G.obj K) by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id])
    (show G.map (m • 𝟙 L) = m • 𝟙 (G.obj L) by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id])
    (by simp [G]) hu

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
