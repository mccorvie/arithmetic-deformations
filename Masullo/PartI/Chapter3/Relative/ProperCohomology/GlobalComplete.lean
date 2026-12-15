module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestExact
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Charts
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Reduction
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Relative
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. Complete, Theorem I.3.5.5.1,
pp. 107–108. The completeness component of `GlobalComparisons`.

The three defining equations used here are the bodies of `relDeRhamMap`
in Sec9e and of `relEtaleComplex` and `relEtaleSections` in Sec9e2. These
definitions are not exposed across their module boundaries. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Higher
open Masullo.ADII.Descent EtaleNerve
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)

variable {R : Type} [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    {d : ℕ} (F : ZFrame d R)

include f F in
/-- The base framing makes the absolute scheme smooth over the integers.
This is needed only to index the affine hypercovers of §7.3. -/
theorem smoothScheme_of_frame : smoothSchemes X := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
  have : Smooth g := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (zframe_smooth F)
  change Smooth (specZIsTerminal.from X)
  rw [show specZIsTerminal.from X = f ≫ g from specZIsTerminal.hom_ext _ _]
  infer_instance

variable (G : (smoothAlgebras R).FullSubcategory ⥤
    CochainComplex (ModuleCat.{0} Ah(R)) ℕ)
local notation "I₀" => Exists.choose (exists_relResolution f G)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Descent of the relative model on the
affine étale basis of `X` follows by reducing to individual rows of
relative forms. The equation for pullback is the definition in Sec9e. -/
theorem relChart_satisfies
    {K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))}
    (hm : IsRelativeComplexModel F K G)
    (hmap : ∀ {D E : (smoothAlgebras R).FullSubcategory} (g : D ⟶ E),
      relDeRhamMap g = (exists_relDeRhamMap g).exists.choose)
    (U : X.AffineEtale) (V : AffineHypercover (Scheme.Spec.obj U.left)) :
    (chartTest (Y := ⟨X, smoothScheme_of_frame f F⟩) U V).Satisfies (relChartComplex f G) := by
  obtain ⟨W, a, b, hab⟩ := hm.2.2.2.2.1
  have hs : Function.Surjective (constAug R) := fun r =>
    ⟨constIncl R r, DFunLike.congr_fun (constAug_comp_constIncl R) r⟩
  let T := chartTest (Y := ⟨X, smoothScheme_of_frame f F⟩) U V
  refine relChart_satisfies_of_deRham f _ (constAug R) G T hs (ker_constAug R)
    (regular_parameter R) hm.2.2.1 hm.2.2.2.1 W a b hab
    ((T.satisfies_iff _).mpr (totalAugmentation_quasiIso _ fun n => ?_))
  exact quasiIso_relativeForms (Y := ⟨X, smoothScheme_of_frame f F⟩) U f n (constAug R) hmap V

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The first conjunct of
`GlobalComparisons f G` for smooth proper `X/R`, given a relative
complex model. The choice equations identify its chosen resolution.
The sheaf site is the small étale site of `X`. The ideal is generated
by `q - 1` in the completed constant lift of `R`. -/
theorem complete_relEtaleSections [IsProper f]
    {K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))}
    (hm : IsRelativeComplexModel F K G) :
    IsDerivedComplete (hIdeal(Ah(R))) (relEtaleSections f G) := by
  have hΓ : relEtaleSections f G =
      sectionsAt I₀ (MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance) := by
    rw [relEtaleSections_choice]
    rfl
  rw [hΓ]
  exact complete_relResolution_of_tests f G _ (smoothScheme_of_frame f F)
    (relEtaleComplex_choice f G) hm.2.2.1
    (relChart_satisfies f F G hm fun g => relDeRhamMap_choice g)

end Masullo.ADII.Scholze.Projectivity
