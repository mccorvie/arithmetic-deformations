module

public import Masullo.PartII.Chapter3.Comparisons.Classical.IntegralEtale.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The integral presentation of the finite coefficients

For ADIV v1, Theorem 5.5.1, p. 32. We use the map from the cone to the
quotient in degree zero *before* deriving the section functor. Its
naturality is the naturality of the augmentation of the free resolution.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open CategoryTheory Category Limits CochainComplex DerivedCategory FiniteFixed

variable {m n a b : ℕ}

section

private theorem scalar_apply (m : ℕ) (z : ℤ) :
    (m • 𝟙 (AddCommGrpCat.of ℤ)) z = (m : ℤ) * z :=
  nsmul_eq_mul m z

@[implicit_reducible] private def presentation (m : ℕ) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (m • 𝟙 (AddCommGrpCat.of ℤ))
    (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m))) (by
      apply ConcreteCategory.hom_ext
      intro z
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2
        ⟨z, scalar_apply m z⟩)

private theorem presentation_exact (m : ℕ) [NeZero m] : (presentation m).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 ?_)
    ((AddCommGrpCat.epi_iff_surjective _).2 ZMod.intCast_surjective)
  · intro z hz
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z : ℤ) m).1 hz
    exact ⟨w, (scalar_apply m w).trans hw.symm⟩
  · intro x y h
    change ℤ at x y
    change (m • 𝟙 (AddCommGrpCat.of ℤ)) x = (m • 𝟙 (AddCommGrpCat.of ℤ)) y at h
    rw [scalar_apply, scalar_apply] at h
    change (x : ℤ) = y
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)) h

private def presentationMap (h : m * b = a * n)
    (f : AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of (ZMod n))
    (hf : ∀ z : ℤ, f (z : ZMod m) = (((b : ℤ) * z : ℤ) : ZMod n)) :
    presentation m ⟶ presentation n where
  τ₁ := a • 𝟙 (AddCommGrpCat.of ℤ)
  τ₂ := b • 𝟙 (AddCommGrpCat.of ℤ)
  τ₃ := f
  comm₁₂ := by
    dsimp only [presentation]
    rw [Preadditive.nsmul_comp, id_comp, ← mul_smul, ← h,
      Preadditive.nsmul_comp, id_comp, mul_smul]
  comm₂₃ := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (congrArg (Int.cast (R := ZMod n)) (scalar_apply b z)).trans (hf z).symm

end

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : AddCommGrpCat.{0} ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ D) [G.Additive] (I : InjectiveResolution (F.obj (AddCommGrpCat.of ℤ)))

section

private def inDegreeZero : AddCommGrpCat.{0} ⥤ CochainComplex C ℤ :=
  F ⋙ HomologicalComplex.single C (.up ℤ) 0

private instance inDegreeZero_additive : (inDegreeZero F).Additive :=
  inferInstanceAs (F ⋙ HomologicalComplex.single C (.up ℤ) 0).Additive

private theorem inDegreeZero_exact (m : ℕ) [NeZero m] :
    ((presentation m).map (inDegreeZero F)).ShortExact :=
  ((presentation_exact m).map_of_exact F).map_of_exact (HomologicalComplex.single C (.up ℤ) 0)

private theorem scalar_eq (m : ℕ) :
    m • 𝟙 ((inDegreeZero F).obj (AddCommGrpCat.of ℤ)) =
      (inDegreeZero F).map (m • 𝟙 (AddCommGrpCat.of ℤ)) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private def quotientIso (m : ℕ) [NeZero m] :
    singleReduction (F.obj (AddCommGrpCat.of ℤ)) m ≅
      (DerivedCategory.Plus.singleFunctor C 0).obj (F.obj (AddCommGrpCat.of (ZMod m))) :=
  have := mappingCone.quasiIso_descShortComplex (inDegreeZero_exact F m)
  let u := asIso (Q.map (mappingCone.descShortComplex ((presentation m).map (inDegreeZero F))))
  ObjectProperty.isoMk _ (Q.mapIso (scalarConeIso (scalar_eq F m)) ≪≫ u)

private theorem quotientIso_naturality [NeZero m] [NeZero n] (h : m * b = a * n)
    (f : AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of (ZMod n))
    (hf : ∀ z : ℤ, f (z : ZMod m) = (((b : ℤ) * z : ℤ) : ZMod n)) :
    singleCoefficientMap (F.obj (AddCommGrpCat.of ℤ)) h ≫ (quotientIso F n).hom =
      (quotientIso F m).hom ≫ (DerivedCategory.Plus.singleFunctor C 0).map (F.map f) := by
  let H := inDegreeZero F
  let ψ := H.mapShortComplex.map (presentationMap h f hf)
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map ((coefficientMap h).app (H.obj (AddCommGrpCat.of ℤ))) ≫
      (Q.map (scalarConeIso (scalar_eq F n)).hom ≫
        Q.map (mappingCone.descShortComplex ((presentation n).map H))) =
    (Q.map (scalarConeIso (scalar_eq F m)).hom ≫
        Q.map (mappingCone.descShortComplex ((presentation m).map H))) ≫ Q.map ψ.τ₃
  simp only [← Functor.map_comp]
  apply congrArg Q.map
  rw [← assoc, scalarConeIso_naturality h (scalar_eq F m) (scalar_eq F n)
    (scalar_eq F a) (scalar_eq F b) ψ.comm₁₂.symm, assoc, assoc]
  exact congrArg ((scalarConeIso (scalar_eq F m)).hom ≫ ·)
    (mappingCone.descShortComplex_naturality ψ)

private theorem pasteIsoSquares {E : Type*} [Category* E] {A B X Y U V : E}
    {f : A ⟶ B} {g : X ⟶ Y} {k : U ⟶ V}
    (a : A ≅ X) (b : B ≅ Y) (c : X ≅ U) (d : Y ≅ V)
    (h : f ≫ b.hom = a.hom ≫ g) (i : g ≫ d.hom = c.hom ≫ k) :
    f ≫ (b ≪≫ d).hom = (a ≪≫ c).hom ≫ k := by
  rw [Iso.trans_hom, Iso.trans_hom, ← assoc, h, assoc, i, assoc]

end

/-- Reduction commutes with the right derived functor on integral
coefficients obtained by an exact functor from abelian groups. -/
def coefficientReductionIso (m : ℕ) [NeZero m] :
    (derivedReduction m).obj ((derivedValue G).obj (F.obj (AddCommGrpCat.of ℤ))) ≅
      (derivedValue G).obj (F.obj (AddCommGrpCat.of (ZMod m))) :=
  resolvedReductionIso G I m ≪≫
    (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapIso (quotientIso F m)

/-- The isomorphisms respect every map on coefficients represented by the
specified commuting square of integer multiplications. -/
theorem coefficientReductionIso_naturality [NeZero m] [NeZero n] (h : m * b = a * n)
    (f : AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of (ZMod n))
    (hf : ∀ z : ℤ, f (z : ZMod m) = (((b : ℤ) * z : ℤ) : ZMod n)) :
    (derivedCoefficientMap h).app ((derivedValue G).obj (F.obj (AddCommGrpCat.of ℤ))) ≫
        (coefficientReductionIso F G I n).hom =
      (coefficientReductionIso F G I m).hom ≫ (derivedValue G).map (F.map f) := by
  let R := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have e := congrArg R.map (quotientIso_naturality F h f hf)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact pasteIsoSquares (resolvedReductionIso G I m) (resolvedReductionIso G I n)
    (R.mapIso (quotientIso F m)) (R.mapIso (quotientIso F n))
    (resolvedReductionIso_naturality G I h) e

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
