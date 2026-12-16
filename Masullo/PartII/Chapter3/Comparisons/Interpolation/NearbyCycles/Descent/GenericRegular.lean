module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.EtaleZero
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Bockstein
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Complete II.3.8.4.1. Locally constant sections lift through the integral
coefficient map. Hence the first integral cohomology group has no torsion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Category AlgebraicGeometry Opposite DerivedCategory HomologySequence
open PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard enoughInjectives
variable (X : Scheme.{u}) (m : ℕ)

private def cast : ULift.{u+1} ℤ →+ ULift.{u+1} (ZMod m) :=
  (AddCommGrpCat.uliftFunctor.{u+1, 0}.map (AddCommGrpCat.ofHom
    (Int.castAddHom (ZMod m)))).hom

private theorem surjective (V : X.Etale) :
    Function.Surjective (LocallyConstant.mapAddMonoidHom (cast.{u} m) :
      LocallyConstant V.left (ULift.{u+1} ℤ) →+ _) := by
  intro f
  let g : ULift.{u+1} (ZMod m) → ULift.{u+1} ℤ :=
    fun z ↦ ULift.up (ZMod.intCast_surjective z.down).choose
  refine ⟨LocallyConstant.map g f, LocallyConstant.ext fun x ↦ ULift.ext ?_⟩
  exact (ZMod.intCast_surjective (f x).down).choose_spec

private theorem across {C : Type*} [Category* C] {A B D E : C}
    {f : A ⟶ B} {i : B ⟶ D} {j : A ⟶ E} {g : E ⟶ D}
    [IsIso i] [IsIso j] [Epi g] (h : f ≫ i = j ≫ g) : Epi f := by
  rw [← comp_id f, ← IsIso.hom_inv_id i, ← assoc, h]
  infer_instance

private theorem onto (V : X.Etale) :
    Epi (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).map
      (AddCommGrpCat.ofHom (cast m))).hom.app (op V)) := by
  have e := PrismTilt.constantSections_map X V (cast m)
  have : Epi (AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom
      (X := V.left) (cast.{u} m))) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (surjective X m V)
  exact across e

private theorem via_iso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (g : A ⟶ B) (h : Epi (G.map g)) :
    Epi (F.map g) := across (e.hom.naturality g)

/-- Every mod-m étale global section lifts to an integral section. -/
public theorem onto_zero :
    Epi ((homologyFunctor AddCommGrpCat 0).map (fromIntegral X m)) := by
  exact via_iso (PrismTilt.sectionsZero X)
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).map (AddCommGrpCat.ofHom (cast m)))
    (onto X m (Scheme.Etale.mk (𝟙 X)))

/-- The integral Bockstein from degree zero is zero on any scheme. -/
public theorem regular_one [NeZero m] :
    Mono ((homologyFunctor AddCommGrpCat 1).map (m • 𝟙 (integralValue X))) := by
  let t := Pretriangulated.Triangle.mk (m • 𝟙 (integralValue X))
    (fromIntegral X m) (integralBoundary X m)
  exact (mono_homologyMap_mor₁_iff t (integral_triangle X m) 0 1).mpr
    ((epi_homologyMap_mor₂_iff t (integral_triangle X m) 0 1).mp (onto_zero X m))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
