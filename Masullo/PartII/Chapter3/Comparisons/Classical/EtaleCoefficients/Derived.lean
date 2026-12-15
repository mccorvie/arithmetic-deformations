module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import StacksFrontier.Homology.DerivedIndexing.Extend

/-! Computing a right derived functor on degree-zero objects, keeping the
order of extension by zero and evaluation used in ADIV Theorem 5.5.1. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open CategoryTheory Category Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive]

/-- Apply the bounded-below right derived functor to objects in degree zero,
then include the result into the unbounded derived category. -/
@[expose] def derivedValue : C ⥤ DerivedCategory D :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

section Resolution

variable {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)

private theorem pasteSquares {A : Type*} [Category* A] {a b c d e f : A}
    {u : a ⟶ b} {v : c ⟶ d} {w : e ⟶ f} {i : a ⟶ c} {j : b ⟶ d} {k : c ⟶ e} {l : d ⟶ f}
    (h₁ : u ≫ j = i ≫ v) (h₂ : v ≫ l = k ≫ w) :
    u ≫ (j ≫ l) = (i ≫ k) ≫ w := by rw [← assoc, h₁, assoc, h₂, assoc]

private def boundedResolution : CochainComplex.Plus C :=
  ⟨I.cochainComplex, 0, inferInstance⟩

private theorem unit_isIso : IsIso (G.rightDerivedFunctorPlusUnit.app (boundedResolution I)) := by
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ I.cochainComplex inferInstance
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact inferInstanceAs (I.cochainComplex.IsStrictlyGE 0)
  let L' : CochainComplex.Plus (InjectiveObject C) := ⟨L, 0, hL⟩
  exact inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj L')))

private def augmentation :
    (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
      DerivedCategory.Plus.Q.obj (boundedResolution I) :=
  let e := asIso (DerivedCategory.Q.map I.ι')
  ObjectProperty.isoMk _ e

private def boundedIso :
    (G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj (boundedResolution I) ≅
      G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) :=
  have := unit_isIso G I
  asIso (G.rightDerivedFunctorPlusUnit.app (boundedResolution I)) ≪≫
    G.rightDerivedFunctorPlus.mapIso (augmentation I).symm

variable {I J} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f)

private def boundedMap : boundedResolution I ⟶ boundedResolution J :=
  ObjectProperty.homMk φ.hom'

private theorem augmentation_naturality :
    (augmentation I).hom ≫ DerivedCategory.Plus.Q.map (boundedMap φ) =
      (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (augmentation J).hom := by
  apply DerivedCategory.Plus.ι.map_injective
  change DerivedCategory.Q.map I.ι' ≫ DerivedCategory.Q.map φ.hom' =
    DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f) ≫ DerivedCategory.Q.map J.ι'
  rw [← Functor.map_comp, φ.ι'_comp_hom', Functor.map_comp]

private theorem boundedIso_naturality :
    (G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map (boundedMap φ) ≫
        (boundedIso G J).hom =
      (boundedIso G I).hom ≫ G.rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor C 0).map f) := by
  dsimp only [boundedIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← assoc, G.rightDerivedFunctorPlusUnit.naturality, assoc, assoc]
  simp only [Functor.comp_map, ← Functor.map_comp]
  congr 2
  rw [Iso.eq_inv_comp, ← assoc, augmentation_naturality φ, assoc, Iso.hom_inv_id, comp_id]

/-- An arbitrary injective resolution computes the derived value, including
the extension by zero *after* mapping the natural-number-indexed complex. -/
def resolutionIso {A : C} (R : InjectiveResolution A) :
    DerivedCategory.Q.obj (((G.mapHomologicalComplex _).obj R.cocomplex).extend
      ComplexShape.embeddingUpNat) ≅ (derivedValue G).obj A :=
  DerivedCategory.Q.mapIso ((Stacks.DerivedIndexing.mapExtendNatIso G
    ComplexShape.embeddingUpNat).app R.cocomplex) ≪≫
    DerivedCategory.Plus.ι.mapIso (boundedIso G R)

/-- The comparison identifies the map of any compatible resolution lift
with the right derived functor applied to the original morphism. -/
theorem resolutionIso_naturality :
    DerivedCategory.Q.map (HomologicalComplex.extendMap
        ((G.mapHomologicalComplex _).map φ.hom) ComplexShape.embeddingUpNat) ≫
      (resolutionIso G J).hom =
    (resolutionIso G I).hom ≫ (derivedValue G).map f := by
  let e := Functor.isoWhiskerRight
    (Stacks.DerivedIndexing.mapExtendNatIso G ComplexShape.embeddingUpNat) DerivedCategory.Q
  have h := congrArg (DerivedCategory.Plus.ι (C := D)).map (boundedIso_naturality G φ)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact pasteSquares (e.hom.naturality φ.hom) h

end Resolution

section Triangle

variable {S : ShortComplex C}

private theorem single_shortExact (hS : S.ShortExact) :
    (S.map (HomologicalComplex.single C (.up ℤ) 0)).ShortExact :=
  hS.map_of_exact _

private def singleBoundary (hS : S.ShortExact) :
    (DerivedCategory.Plus.singleFunctor C 0).obj S.X₃ ⟶
      ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage (DerivedCategory.triangleOfSESδ (single_shortExact hS) ≫
    (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
      ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁))

private theorem singleBoundary_map (hS : S.ShortExact) :
    DerivedCategory.Plus.ι.map (singleBoundary hS) ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁) =
      DerivedCategory.triangleOfSESδ (single_shortExact hS) := by
  rw [singleBoundary, Functor.map_preimage]
  exact (assoc _ _ _).trans ((congrArg (DerivedCategory.triangleOfSESδ
    (single_shortExact hS) ≫ ·) (Iso.inv_hom_id_app (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ))
      ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁))).trans (comp_id _))

private def singleTriangle (hS : S.ShortExact) : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor C 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C 0).map S.g) (singleBoundary hS)

private theorem singleTriangle_distinguished (hS : S.ShortExact) :
    singleTriangle hS ∈ distTriang (DerivedCategory.Plus C) := by
  rw [← DerivedCategory.Plus.ι.map_distinguished_iff]
  refine isomorphic_distinguished _
    (DerivedCategory.triangleOfSES_distinguished (single_shortExact hS)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (comp_id _).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm
  · exact (congrArg ((DerivedCategory.Plus.ι.mapTriangle.obj (singleTriangle hS)).mor₃ ≫ ·)
      ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      ((comp_id _).trans ((singleBoundary_map hS).trans (id_comp _).symm))

/-- The boundary induced by the extension class of a short exact sequence. -/
def derivedBoundary (hS : S.ShortExact) :
    (derivedValue G).obj S.X₃ ⟶ ((derivedValue G).obj S.X₁)⟦(1 : ℤ)⟧ :=
  ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj
    (singleTriangle hS)).mor₃

/-- Apply the triangulated right derived functor to the short exact sequence
in degree zero. The third morphism uses the shift isomorphism of this functor. -/
@[expose] def derivedTriangle (hS : S.ShortExact) : Triangle (DerivedCategory D) :=
  Triangle.mk ((derivedValue G).map S.f) ((derivedValue G).map S.g) (derivedBoundary G hS)

theorem derivedTriangle_distinguished (hS : S.ShortExact) :
    derivedTriangle G hS ∈ distTriang (DerivedCategory D) :=
  (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (singleTriangle_distinguished hS)

variable {S' : ShortComplex C}

private theorem singleBoundary_naturality (hS : S.ShortExact) (hS' : S'.ShortExact)
    (a : S ⟶ S') :
    singleBoundary hS ≫ ((DerivedCategory.Plus.singleFunctor C 0).map a.τ₁)⟦(1 : ℤ)⟧' =
      (DerivedCategory.Plus.singleFunctor C 0).map a.τ₃ ≫ singleBoundary hS' := by
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp, ← cancel_mono
    ((DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
      ((DerivedCategory.Plus.singleFunctor C 0).obj S'.X₁)), assoc, assoc,
    Functor.commShiftIso_hom_naturality, ← assoc, singleBoundary_map, singleBoundary_map]
  exact DerivedCategory.triangleOfSESδ_naturality (single_shortExact hS)
    (single_shortExact hS') ((HomologicalComplex.single C (.up ℤ) 0).mapShortComplex.map a)

/-- Naturality of the connecting morphism, including the shift on the map
of the subobjects. -/
theorem derivedBoundary_naturality (hS : S.ShortExact) (hS' : S'.ShortExact) (a : S ⟶ S') :
    derivedBoundary G hS ≫ ((derivedValue G).map a.τ₁)⟦(1 : ℤ)⟧' =
      (derivedValue G).map a.τ₃ ≫ derivedBoundary G hS' := by
  let H := DerivedCategory.Plus.singleFunctor C 0
  let b : singleTriangle hS ⟶ singleTriangle hS' :=
    { hom₁ := H.map a.τ₁
      hom₂ := H.map a.τ₂
      hom₃ := H.map a.τ₃
      comm₁ := (a.comm₁₂_map H).symm
      comm₂ := (a.comm₂₃_map H).symm
      comm₃ := singleBoundary_naturality hS hS' a }
  exact ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.map b).comm₃

end Triangle

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
