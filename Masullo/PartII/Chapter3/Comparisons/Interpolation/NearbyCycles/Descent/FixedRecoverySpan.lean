module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryComparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryDescent
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularAssembly

/-! Complete II.3.8.4.1. The two maps to total cochains give a
common integral target after taking Frobenius fibres. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology PrimeComparison
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)

open Generic HomologicalComplex PrimeComparison.FiniteFixed CochainComplex DerivedCategory
open LiftConstants
attribute [local instance] AffineCris.cochainSigns HasDerivedCategory.standard

section

variable {K L : CochainComplex AddCommGrpCat.{u+1} ℕ}

/-- Fixed points on nonnegative complexes after extension by zero. -/
@[expose] public def fixed (a : K ⟶ K) : DerivedCategory AddCommGrpCat.{u+1} :=
  Q.obj (mappingCocone (𝟙 _ - extendMap a ComplexShape.embeddingUpNat))

/-- The same integral map of shifted cones works for every finite level. -/
public def fixedMap (m : ℕ) (a : K ⟶ K) (b : L ⟶ L) (f : K ⟶ L)
    (w : a ≫ f = f ≫ b) (h : QuasiIso ((ArcResolution.modCoefficients m).map f)) :
    CommonTarget m (fixed a) (fixed b) := by
  let E := ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u+1}
  have he : E.map a ≫ E.map f = E.map f ≫ E.map b := by
    rw [← E.map_comp, w, E.map_comp]
  refine CommonTarget.ofMap (Q.map (fibreMap (E.map a) (E.map b) (E.map f) he))
    ((isIso_derivedReduction_map_iff _ _).mpr ((quasiIso_fixedMap_iff _ _ _ he m).mp ?_))
  let r := PrimeComparison.FiniteFixed.reduction (C := AddCommGrpCat.{u+1}) m
  have hr : r.map (E.map a) ≫ r.map (E.map f) = r.map (E.map f) ≫ r.map (E.map b) := by
    rw [← r.map_comp, he, r.map_comp]
  exact BaseOpen.quasiIso_cocone _ _ (r.map (E.map f)) (sub_comm _ _ _ hr) h

end

variable (M : (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1})
    (I : InjectiveResolution ((presheafToSheaf (testTopology p R) _).obj M))
    (g : M ⟶ M)
    (v : InjectiveResolution.Hom I I ((presheafToSheaf (testTopology p R) _).map g))

private theorem descent_natural :
    ((ResidueFibre.sections p R).mapHomologicalComplex _).map v.hom ≫
      totalAugmentation (augmentation he D I.cocomplex) =
    totalAugmentation (augmentation he D I.cocomplex) ≫
      (totalCochains _).map (restrictMap (simplices he D) (lifted _ M I v.hom)) := by
  symm
  apply totalAugmentation_naturality
  apply NatTrans.ext
  funext a
  apply HomologicalComplex.hom_ext
  intro n
  exact (limMap_π (v.hom.f n).hom ((simplices he D).obj a)).symm

/-- A common target for the fibre on alternating cochains and the
fibre on sections of an injective resolution. -/
public theorem span (m : ℕ) (hm : m ≠ 0)
    (h : ∀ a, QuasiIso ((ArcResolution.modCoefficients m).map
      ((recover (testTopology p R) M I (simplices he D)).app a))) :
    Nonempty (CommonTarget m
      (fixed ((alternatingCofaceMapComplex _).map (Functor.whiskerLeft (simplices he D) g)))
      (fixed (((ResidueFibre.sections p R).mapHomologicalComplex _).map v.hom))) := by
  let w := fixedMap m _ _ _ (comparison_natural _ M I (simplices he D) g v)
    (comparison_mod _ M I (simplices he D) m hm h)
  let z := fixedMap m _ _ _ (descent_natural he D M I g v)
    (mod_quasi m _ (descent he D I.cocomplex))
  exact w.join z.reverse

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
