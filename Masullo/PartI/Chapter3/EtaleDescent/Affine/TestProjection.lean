module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SiteTest
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.FirstCohomology
import Masullo.PartI.Chapter3.EtaleDescent.Affine.HyperResolution_Imports

/-! Theorem I.3.2.1.4, p. 84. Detection on the vertices of a covering family. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.SiteTest

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial
attribute [local instance] cochainProducts

variable {B : Type} [CommRing B]

private theorem product_ext {ι : Type} (K : ι → CochainComplex (ModuleCat.{0} B) ℕ)
    (n : ℕ) {x y : (∏ᶜ K).homology n}
    (h : ∀ i, homologyMap (Pi.π K i) n x = homologyMap (Pi.π K i) n y) : x = y := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (.up ℕ) n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := ModuleCat.{0} B) (I := ι)
  have : PreservesLimitsOfShape (Discrete ι) H :=
    comp_preservesLimitsOfShape (HomologicalComplex.shortComplexFunctor _ (.up ℕ) n)
      (ShortComplex.homologyFunctor _)
  let s (a : (∏ᶜ K).homology n) : ModuleCat.of B B ⟶ H.obj (∏ᶜ K) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton B _ a)
  have e : s x = s y := by
    apply (cancel_mono (piComparison H K)).mp
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, piComparison_comp_π]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change homologyMap (Pi.π K i) n (b • x) = homologyMap (Pi.π K i) n (b • y)
    rw [map_smul, map_smul, h]
  have e' : (1 : B) • x = (1 : B) • y := ConcreteCategory.congr_hom e (1 : B)
  rwa [one_smul, one_smul] at e'

universe u
variable {C : Type u} [Category.{0} C] {X : C}
    (T : SiteTest X) (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ)

/-- The cohomology of sections over a family vanishes in each degree
where the cohomology on every member vanishes. -/
theorem isZero_levels_homology (p : SimplexCategory) (n : ℕ)
    (h : ∀ Y : C, IsZero ((evalAt K Y).homology n)) :
    IsZero (((T.levels K).obj p).homology n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => product_ext (fun i => evalAt K ((T.U.obj (op p)).obj i)) n ?_⟩
  intro i
  exact (ModuleCat.isZero_iff_subsingleton.mp (h _)).elim _ _

/-- Paper: Theorem I.3.2.1.4, p. 84. If descent holds for this test, the maps
to the vertices are jointly injective in the first possible cohomology degree. -/
theorem detects (ht : T.Satisfies K) (n : ℕ)
    (hvan : ∀ m < n, ∀ Y : C, IsZero ((evalAt K Y).homology m))
    (x : (evalAt K X).homology n)
    (hx : ∀ i, homologyMap (restrictAlong K (T.π ⦋0⦌ i)) n x = 0) : x = 0 := by
  obtain ⟨a, ha, hq⟩ := ht
  have hm := mono_homologyMap_zero_of_quasiIso_totalAugmentation (T.levels K) a hq n
    (fun p m h => T.isZero_levels_homology K p m (hvan m h))
  apply (ModuleCat.mono_iff_injective _).mp hm
  apply product_ext (fun i => evalAt K ((T.U.obj (op ⦋0⦌)).obj i)) n
  intro i
  have e := hx i
  erw [← ha, homologyMap_comp] at e
  erw [map_zero, map_zero]
  exact e

end Masullo.ADII.Descent.SiteTest
