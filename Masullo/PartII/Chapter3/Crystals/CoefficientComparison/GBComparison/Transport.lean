module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Modules
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! # Realizing the comparison by a chain map and returning to the small universe -/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
universe u

/-- Resolve the chosen complex itself in nonnegative degrees, as in ADIV Sec3. -/
public theorem resolveNonnegative {D : Type*} [Category D] [Abelian D]
    [EnoughInjectives D] (K : CochainComplex D ℕ) :
    ∃ L : CochainComplex D ℕ, (∀ n, Injective (L.X n)) ∧ ∃ t : K ⟶ L, QuasiIso t := by
  let _ := HasDerivedCategory.standard D
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
      (K.extend ComplexShape.embeddingUpNat) 0
  let _ : L.IsStrictlyGE 0 := hLge
  let ι := L.ιStupidTrunc ComplexShape.embeddingUpNat
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv ι
  let F := e.extendFunctor D
  let k : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, fun n => hL (n : ℤ), k, ?_⟩
  apply (HomologicalComplex.quasiIso_extendMap_iff k e).mp
  have hk : HomologicalComplex.extendMap k e = s := F.map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (P : C ⥤ D) [P.Additive] (M : C)
local notation "upZ" => ComplexShape.up ℤ

private def computed :
    DerivedCategory.Plus.ι.obj (P.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≅
    Q.obj ((P.mapHomologicalComplex upZ).obj (injectiveResolution M).cochainComplex) := by
  let e := P.rightDerivedFunctorPlus.mapIso (singleIsoResPlusQh.app M) ≪≫
    (resDerivedIso P).symm.app M
  exact DerivedCategory.Plus.ι.mapIso e ≪≫ (quotientCompQhIso D).app _

private theorem realize (K L : CochainComplex D ℤ) [L.IsKInjective]
    (e : Q.obj K ≅ Q.obj L) : ∃ f : K ⟶ L, QuasiIso f := by
  obtain ⟨g,hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ L).surjective
    ((quotientCompQhIso D).hom.app K ≫ e.hom ≫ (quotientCompQhIso D).inv.app L)
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient D upZ).map_surjective g
  have h := quotientCompQhIso_hom_naturality f
  rw [hg] at h
  have he : Q.map f = e.hom := by simpa using h.symm
  refine ⟨f, (isIso_Q_map_iff_quasiIso _ _).mp ?_⟩
  rw [he]
  infer_instance

/-- A derived identification with a resolved complex can be represented
by an actual quasi-isomorphism into the direct image of an injective resolution. -/
public theorem directImageMap [P.PreservesInjectiveObjects] (K : CochainComplex D ℤ)
    (e : DerivedCategory.Plus.ι.obj (P.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≅ Q.obj K) :
    ∃ f : K ⟶ (P.mapHomologicalComplex upZ).obj (injectiveResolution M).cochainComplex,
      QuasiIso f := by
  let J : CochainComplex D ℤ := (P.mapHomologicalComplex upZ).obj
    (injectiveResolution M).cochainComplex
  have (n : ℤ) : Injective (J.X n) := P.injective_obj _
  have : J.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => P.map_isZero
      ((injectiveResolution M).cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  exact realize K J (e.symm ≪≫ computed P M)

end

attribute [local instance] lift_additive

/-- A quasi-isomorphism between the lifted complexes of presheaves
descends along the fully faithful change of coefficients. -/
public theorem descendLift {O : Type u} [SmallCategory O] {A B : Type u} [CommRing A] [CommRing B]
    (σ : A ≃+* B) (K L : CochainComplex (O ⥤ ModuleCat.{u} B) ℤ)
    (h : let W := (Functor.whiskeringRight O _ _).obj (liftScalars σ)
         ∃ g : (W.mapHomologicalComplex _).obj K ⟶ (W.mapHomologicalComplex _).obj L,
           QuasiIso g) : ∃ f : K ⟶ L, QuasiIso f := by
  let U := ModuleCat.restrictScalars.{u} σ.toRingHom ⋙ ModuleCat.uliftFunctor.{u+1,u} A
  let W := (Functor.whiskeringRight O _ _).obj U
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf⟩ := (W.mapHomologicalComplex (.up ℤ)).map_surjective (X := K) (Y := L) g
  have hq : QuasiIso ((W.mapHomologicalComplex _).map f) := by rw [hf]; exact hg
  refine ⟨f, (quasiIso_iff_evaluation _).mpr fun i => ?_⟩
  let k := (((evaluation O _).obj i).mapHomologicalComplex _).map f
  exact (quasiIso_map_iff_of_preservesHomology k U).mp
    ((quasiIso_iff_evaluation _).mp hq i)

end Masullo.ADIV.CoefficientReduction
