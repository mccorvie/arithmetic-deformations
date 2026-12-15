module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage

/-!
# Maps of the two-term coefficient resolutions

For ADIV v1, Theorem 5.5.1, p. 32, and Complete, (II.3.8.4.4), p. 211.
A square of integer multiplications acts on derived reduction. We keep the
two scalars separate since a projection and an inclusion use different
maps on the term in degree −1.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory Category CochainComplex DerivedCategory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {m n a b : ℕ}

/-- The map of scalar cones given by multiplication by `a` in degree −1
and by `b` in degree zero of the coefficient resolution. -/
@[expose] def coefficientMap (h : m * b = a * n) :
    reduction (C := C) m ⟶ reduction n where
  app K := mappingCone.map (m • 𝟙 K) (n • 𝟙 K) (a • 𝟙 K) (b • 𝟙 K) (by
    rw [Preadditive.nsmul_comp, id_comp, ← mul_smul, h,
      Preadditive.nsmul_comp, id_comp, mul_smul])
  naturality _ _ _ := by
    dsimp only [reduction]
    apply map_square <;> simp

section

variable [HasDerivedCategory C]

private instance scalarLifting (m : ℕ) :
    Localization.Lifting Q (HomologicalComplex.quasiIso C (.up ℤ))
      (reduction m ⋙ Q) (derivedReduction m) :=
  ⟨derivedReductionIso m⟩

/-- The map of reductions on arbitrary objects of the derived category. -/
def derivedCoefficientMap (h : m * b = a * n) :
    derivedReduction (C := C) m ⟶ derivedReduction n :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _
    (Functor.whiskerRight (coefficientMap h) Q)

/-- On a representative the descended map is the given map of cones. -/
theorem derivedCoefficientMap_app (h : m * b = a * n) (K : CochainComplex C ℤ) :
    (derivedCoefficientMap h).app (Q.obj K) ≫ ((derivedReductionIso n).app K).hom =
      ((derivedReductionIso m).app K).hom ≫ Q.map ((coefficientMap h).app K) := by
  rw [derivedCoefficientMap, Localization.liftNatTrans_app]
  change (((derivedReductionIso m).app K).hom ≫ Q.map ((coefficientMap h).app K) ≫
    ((derivedReductionIso n).app K).inv) ≫ _ = _
  rw [assoc, assoc, Iso.inv_hom_id, comp_id]

end

/-- Identify a scalar cone with the cone of a map known to be that scalar. -/
def scalarConeIso {K : CochainComplex C ℤ} {s : K ⟶ K} (e : m • 𝟙 K = s) :
    (reduction m).obj K ≅ mappingCone s :=
  eqToIso (congrArg (fun f : K ⟶ K => mappingCone f) e)

/-- Transport of a square across the two scalar identifications. -/
theorem scalarConeIso_naturality {K : CochainComplex C ℤ} {s t x y : K ⟶ K}
    (h : m * b = a * n) (es : m • 𝟙 K = s) (et : n • 𝟙 K = t)
    (ex : a • 𝟙 K = x) (ey : b • 𝟙 K = y) (w : s ≫ y = x ≫ t) :
    (coefficientMap h).app K ≫ (scalarConeIso et).hom =
      (scalarConeIso es).hom ≫ mappingCone.map s t x y w := by
  subst s t x y
  exact (comp_id _).trans (id_comp _).symm

section

variable (G : C ⥤ D) [G.Additive]

private theorem map_cone_square {K : CochainComplex C ℤ} (s t x y : K ⟶ K)
    (w : s ≫ y = x ≫ t)
    (v : (G.mapHomologicalComplex (.up ℤ)).map s ≫ (G.mapHomologicalComplex (.up ℤ)).map y =
      (G.mapHomologicalComplex (.up ℤ)).map x ≫ (G.mapHomologicalComplex (.up ℤ)).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t G).inv =
      (mappingCone.mapHomologicalComplexIso s G).inv ≫
        (G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map s t x y w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t G i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s G i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← G.map_comp, ← G.map_comp] <;> congr 1 <;> simp

private theorem scalar_eq (K : CochainComplex C ℤ) (m : ℕ) :
    m • 𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj K) =
      (G.mapHomologicalComplex (.up ℤ)).map (m • 𝟙 K) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private def coneIso (K : CochainComplex C ℤ) (m : ℕ) :
    (reduction m).obj ((G.mapHomologicalComplex (.up ℤ)).obj K) ≅
      (G.mapHomologicalComplex (.up ℤ)).obj ((reduction m).obj K) :=
  scalarConeIso (scalar_eq G K m) ≪≫
    (mappingCone.mapHomologicalComplexIso (m • 𝟙 K) G).symm

private theorem coneIso_naturality (K : CochainComplex C ℤ) (h : m * b = a * n) :
    (coefficientMap h).app ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫ (coneIso G K n).hom =
      (coneIso G K m).hom ≫ (G.mapHomologicalComplex (.up ℤ)).map ((coefficientMap h).app K) := by
  have w : (m • 𝟙 K) ≫ (b • 𝟙 K) = (a • 𝟙 K) ≫ (n • 𝟙 K) := by
    rw [Preadditive.nsmul_comp, id_comp, ← mul_smul, h,
      Preadditive.nsmul_comp, id_comp, mul_smul]
  have v := congrArg (G.mapHomologicalComplex (.up ℤ)).map w
  rw [Functor.map_comp, Functor.map_comp] at v
  rw [coneIso, coneIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    ← assoc, scalarConeIso_naturality h (scalar_eq G K m) (scalar_eq G K n)
      (scalar_eq G K a) (scalar_eq G K b) v, assoc, map_cone_square G _ _ _ _ w v, assoc]
  rfl

variable [HasDerivedCategory D]

/-- Reduction of the localized image of a complex by an additive functor
is computed by applying that functor to the scalar cone. -/
def mapReductionIso (K : CochainComplex C ℤ) (m : ℕ) :
    (derivedReduction m).obj (Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj K)) ≅
      Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj ((reduction m).obj K)) :=
  (derivedReductionIso m).app _ ≪≫ Q.mapIso (coneIso G K m)

/-- The comparison for additive functors respects maps of resolutions. -/
theorem mapReductionIso_naturality (K : CochainComplex C ℤ) (h : m * b = a * n) :
    (derivedCoefficientMap h).app (Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        (mapReductionIso G K n).hom =
      (mapReductionIso G K m).hom ≫
        Q.map ((G.mapHomologicalComplex (.up ℤ)).map ((coefficientMap h).app K)) := by
  rw [mapReductionIso, mapReductionIso, Iso.trans_hom, Iso.trans_hom, ← assoc,
    derivedCoefficientMap_app, assoc, assoc, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Functor.map_comp, ← Functor.map_comp, coneIso_naturality]

end

end Masullo.ADIV.PrimeComparison.FiniteFixed
