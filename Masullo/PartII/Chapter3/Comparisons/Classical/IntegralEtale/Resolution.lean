module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Cone
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Derived

/-!
# Reducing a right derived functor on degree-zero coefficients

For the section functor in ADIV v1, Theorem 5.5.1, p. 32. The cone on
one injective resolution is still bounded below and termwise injective.
Using the derived functor unit on this cone makes the comparison natural
in the maps of coefficient resolutions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open CategoryTheory Category CochainComplex DerivedCategory FiniteFixed

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] {X : C} (I : InjectiveResolution X)
  {m n a b : ℕ}

/-- The two-term resolution on an object in degree zero, as an object of
the bounded below derived category. -/
@[expose] def singleReduction (X : C) (m : ℕ) : DerivedCategory.Plus C :=
  DerivedCategory.Plus.Q.obj
    ⟨(reduction m).obj ((CochainComplex.singleFunctor C 0).obj X), -1,
      isStrictlyGE_mappingCone _ 0 0 (-1)⟩

/-- The corresponding map of two-term resolutions. -/
@[expose] def singleCoefficientMap (X : C) (h : m * b = a * n) :
    singleReduction X m ⟶ singleReduction X n :=
  ObjectProperty.homMk (Q.map ((coefficientMap h).app ((CochainComplex.singleFunctor C 0).obj X)))

section

private def bounded (K : CochainComplex C ℤ) (j : ℤ) [K.IsStrictlyGE j] :
    CochainComplex.Plus C := ⟨K, j, inferInstance⟩

private def unitIso (K : CochainComplex C ℤ) (j : ℤ) [K.IsStrictlyGE j]
    [∀ i, Injective (K.X i)] :
    Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj K) ≅
      (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj
        (DerivedCategory.Plus.Q.obj (bounded K j)) := by
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ K inferInstance
  have hL : L.IsStrictlyGE j := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact inferInstanceAs (K.IsStrictlyGE j)
  let L' : CochainComplex.Plus (InjectiveObject C) := ⟨L, j, hL⟩
  have : IsIso (G.rightDerivedFunctorPlusUnit.app (bounded K j)) :=
    inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L')))
  exact DerivedCategory.Plus.ι.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app (bounded K j)))

private theorem unitIso_naturality {K L : CochainComplex C ℤ} (j : ℤ) [K.IsStrictlyGE j]
    [L.IsStrictlyGE j] [∀ i, Injective (K.X i)] [∀ i, Injective (L.X i)] (f : K ⟶ L) :
    Q.map ((G.mapHomologicalComplex (.up ℤ)).map f) ≫ (unitIso G L j).hom =
      (unitIso G K j).hom ≫ (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
        (ObjectProperty.homMk (Q.map f) : DerivedCategory.Plus.Q.obj (bounded K j) ⟶
          DerivedCategory.Plus.Q.obj (bounded L j)) := by
  let f' : bounded K j ⟶ bounded L j := ObjectProperty.homMk f
  have h := congrArg DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.naturality f')
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private instance cone_ge (m : ℕ) :
    ((reduction m).obj I.cochainComplex).IsStrictlyGE (-1) :=
  isStrictlyGE_mappingCone (m • 𝟙 I.cochainComplex) 0 0 (-1)

private instance cone_injective (m : ℕ) (i : ℤ) :
    Injective (((reduction m).obj I.cochainComplex).X i) :=
  Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod
    (m • 𝟙 I.cochainComplex) i (i + 1) rfl).symm inferInstance

private def integralIso :
    Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) ≅
      (derivedValue G).obj X :=
  let u := asIso (Q.map I.ι')
  let e : (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
      DerivedCategory.Plus.Q.obj (bounded I.cochainComplex 0) :=
    ObjectProperty.isoMk _ u
  unitIso G I.cochainComplex 0 ≪≫ (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapIso e.symm

private def coneAugmentation (m : ℕ) :
    singleReduction X m ≅ DerivedCategory.Plus.Q.obj
      (bounded ((reduction m).obj I.cochainComplex) (-1)) :=
  have := quasiIso_reduction m I.ι' inferInstance
  let u := asIso (Q.map ((reduction m).map I.ι'))
  ObjectProperty.isoMk _ u

private theorem coneAugmentation_naturality (h : m * b = a * n) :
    (ObjectProperty.homMk (Q.map ((coefficientMap h).app I.cochainComplex)) :
      DerivedCategory.Plus.Q.obj (bounded ((reduction m).obj I.cochainComplex) (-1)) ⟶
        DerivedCategory.Plus.Q.obj (bounded ((reduction n).obj I.cochainComplex) (-1))) ≫
        (coneAugmentation I n).inv =
      (coneAugmentation I m).inv ≫ singleCoefficientMap X h := by
  rw [Iso.eq_inv_comp, ← assoc, Iso.comp_inv_eq]
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map ((reduction m).map I.ι') ≫ Q.map ((coefficientMap h).app I.cochainComplex) =
    Q.map ((coefficientMap h).app _) ≫ Q.map ((reduction n).map I.ι')
  rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]

end

/-- Compute derived reduction after deriving `G` by first taking the
two-term scalar cone, then deriving `G`. -/
def resolvedReductionIso (m : ℕ) :
    (derivedReduction m).obj ((derivedValue G).obj X) ≅
      (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj (singleReduction X m) :=
  (derivedReduction m).mapIso (integralIso G I).symm ≪≫
    mapReductionIso G I.cochainComplex m ≪≫
    unitIso G ((reduction m).obj I.cochainComplex) (-1) ≪≫
    (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapIso (coneAugmentation I m).symm

/-- Both terms of the free resolution act functorially under this identification. -/
theorem resolvedReductionIso_naturality (h : m * b = a * n) :
    (derivedCoefficientMap h).app ((derivedValue G).obj X) ≫ (resolvedReductionIso G I n).hom =
      (resolvedReductionIso G I m).hom ≫
        (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map (singleCoefficientMap X h) := by
  simp only [resolvedReductionIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc]
  rw [← assoc, ← NatTrans.naturality, assoc, ← assoc (derivedCoefficientMap h |>.app _),
    mapReductionIso_naturality, assoc, ← assoc (Q.map _), unitIso_naturality, assoc,
    ← Functor.map_comp, ← Functor.map_comp, coneAugmentation_naturality]

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
