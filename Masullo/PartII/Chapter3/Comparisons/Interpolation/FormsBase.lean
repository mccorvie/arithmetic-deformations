module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsClosed.InverseImage
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Hypercohomology of differential forms on the Adams pullback. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeComparison
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
section Forms

variable {T : Type u} [CommRing T] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of T))
/-- Paper: Complete §II.3.8.3. The coefficient sheaf of the relative de Rham
complex is the inverse image of the structure sheaf of the base. -/
@[expose] def formBaseRing : TopCat.Sheaf RingCat.{u} Y.carrier :=
  AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of T)).sheaf)

/-- Paper: Complete §II.3.9.4. A bounded-below resolution by injectives exists
for the relative de Rham complex and for each individual sheaf of forms. -/
theorem formResolution (K : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ) :
    ∃ L : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ, (∀ j, Injective (L.X j)) ∧ ∃ t : K ⟶ L, QuasiIso t := by
  let : EnoughInjectives (_root_.SheafOfModules.{u} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hinj, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let : L.IsStrictlyGE 0 := hL
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let F := e.extendFunctor (_root_.SheafOfModules.{u} (formBaseRing g))
  let k : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, fun j => hinj (j : ℤ), k,
    (HomologicalComplex.quasiIso_extendMap_iff k e).mp ?_⟩
  have hk : HomologicalComplex.extendMap k e = s := F.map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

namespace HodgeTateSpectral

/-- Scalars of the affine target on the inverse image of its ring sheaf. -/
@[expose] public def globalAction : T →+* (formBaseRing g).obj.obj (op ⊤) :=
  let F := (TopCat.Sheaf.pullback CommRingCat.{u} g.base).obj (Spec (CommRingCat.of T)).sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).unit.app
    (Spec (CommRingCat.of T)).sheaf
  let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
  ((F.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Hypercohomology using
the chosen resolution. This spells out the two unexposed definitions
`formSections` and `formHypercohomology` for use outside their defining module. -/
@[expose] public def resolvedHypercohomology
    (K : CochainComplex (_root_.SheafOfModules.{u} (formBaseRing g)) ℕ) :
    DerivedCategory (ModuleCat.{u} T) :=
  let F := _root_.SheafOfModules.evaluation.{u} (formBaseRing g) (op ⊤) ⋙
    ModuleCat.restrictScalars (globalAction g)
  letI : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let L := (formResolution g K).choose
  DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj (L.extend ComplexShape.embeddingUpNat))

end HodgeTateSpectral

end Forms

end Masullo.ADIV.Interpolation
