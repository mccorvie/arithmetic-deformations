module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Triangle

/-! Factoring the boundary through the integral Bockstein on the small
étale site. This fixes the sign by a morphism of short exact sequences. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Category Pretriangulated
attribute [local instance] HasDerivedCategory.standard enoughInjectives

universe u

section Integral

private def integerReduction (m : ℕ) :
    AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod m) :=
  AddCommGrpCat.ofHom (Int.castAddHom _)

private theorem nsmul_int_apply (m : ℕ) (a : ℤ) :
    (m • 𝟙 (AddCommGrpCat.of ℤ)) a = (m : ℤ) * a := by
  change m • a = (m : ℤ) * a
  exact nsmul_eq_mul m a

private def integerSequence (m : ℕ) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (m • 𝟙 (AddCommGrpCat.of ℤ)) (integerReduction m) (by
    apply ConcreteCategory.hom_ext
    intro a
    change integerReduction m ((m • 𝟙 (AddCommGrpCat.of ℤ)) a) = 0
    rw [nsmul_int_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _))

private theorem integerSequence_shortExact (m : ℕ) [NeZero m] :
    (integerSequence m).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_)
    ((AddCommGrpCat.mono_iff_injective _).2 ?_)
    ((AddCommGrpCat.epi_iff_surjective _).2 ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) m).1 ha
    exact ⟨b, (nsmul_int_apply m b).trans hb.symm⟩
  · intro a b h
    change ℤ at a b
    change (m • 𝟙 (AddCommGrpCat.of ℤ)) a = (m • 𝟙 (AddCommGrpCat.of ℤ)) b at h
    rw [nsmul_int_apply, nsmul_int_apply] at h
    change (a : ℤ) = b
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)) h
  · exact ZMod.intCast_surjective

private def integerToFinite (p r : ℕ) : integerSequence p ⟶ sequence p r where
  τ₁ := integerReduction (p ^ r)
  τ₂ := integerReduction (p ^ (r + 1))
  τ₃ := 𝟙 _
  comm₁₂ := by
    ext a
    change ℤ at a
    change inclusion p r ((a : ℤ) : ZMod (p ^ r)) =
      integerReduction (p ^ (r + 1)) ((p • 𝟙 (AddCommGrpCat.of ℤ)) a)
    rw [nsmul_int_apply]
    exact inclusion_intCast p r a
  comm₂₃ := by
    ext a
    exact reduction_intCast p r a

end Integral

variable (η : Scheme.{u})

/-- Derived sections with lifted integral coefficients. -/
@[expose] def integralValue : DerivedCategory AddCommGrpCat.{u+1} :=
  (derivedSections η).obj ((constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} ℤ)))

section

private def constantLift :
    AddCommGrpCat.{0} ⥤ Sheaf η.smallEtaleTopology AddCommGrpCat.{u+1} :=
  AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙ constantSheaf η.smallEtaleTopology _

private instance constantLift_additive : (constantLift η).Additive :=
  inferInstanceAs (AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙
    constantSheaf η.smallEtaleTopology _).Additive

private theorem constantLift_shortExact (m : ℕ) [NeZero m] :
    ((integerSequence m).map (constantLift η)).ShortExact :=
  (integerSequence_shortExact m).map_of_exact (AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙
    Functor.const _ ⋙ presheafToSheaf η.smallEtaleTopology _)

private def toFinite (p r : ℕ) :
    (integerSequence p).map (constantLift η) ⟶ sheafSequence η p r :=
  (constantLift η).mapShortComplex.map (integerToFinite p r)

end

/-- Derived reduction of integral coefficients. -/
@[expose] def fromIntegral (m : ℕ) : integralValue η ⟶ value η m :=
  (derivedSections η).map ((constantSheaf η.smallEtaleTopology AddCommGrpCat.{u+1}).map
    (AddCommGrpCat.uliftFunctor.{u+1, 0}.map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)))))

/-- The boundary of the short exact sequence given by multiplication by `m`
on the constant integral sheaf. -/
def integralBoundary (m : ℕ) [NeZero m] : value η m ⟶ (integralValue η)⟦(1 : ℤ)⟧ :=
  derivedBoundary (sections η (Scheme.Etale.mk (𝟙 η))) (constantLift_shortExact η m)

section

private theorem scalar_map {C : Type*} [Category* C] [Preadditive C]
    (F : AddCommGrpCat.{0} ⥤ C) [F.Additive] (m : ℕ) :
    F.map (integerSequence m).f = m • 𝟙 (F.obj (AddCommGrpCat.of ℤ)) := by
  change F.map (m • 𝟙 (AddCommGrpCat.of ℤ)) = _
  rw [F.map_nsmul, F.map_id]

end

/-- Finite coefficients realize derived reduction of integral sections,
without any assumption of torsion freeness on their cohomology. -/
theorem integral_triangle (m : ℕ) [NeZero m] :
    Triangle.mk (m • 𝟙 (integralValue η)) (fromIntegral η m) (integralBoundary η m) ∈
      distTriang (DerivedCategory AddCommGrpCat.{u+1}) := by
  have e : (constantLift η ⋙ derivedSections η).map (integerSequence m).f =
      m • 𝟙 (integralValue η) :=
    scalar_map _ m
  rw [← e]
  exact derivedTriangle_distinguished (sections η (Scheme.Etale.mk (𝟙 η)))
    (constantLift_shortExact η m)

/-- The first square for the map from the integral sequence to finite
coefficients. The vertical maps are reduction modulo consecutive powers. -/
theorem fromIntegral_includeMap (p r : ℕ) :
    fromIntegral η (p ^ r) ≫ includeMap η p r =
      (p • 𝟙 (integralValue η)) ≫ fromIntegral η (p ^ (r + 1)) := by
  let H := constantLift η ⋙ derivedSections η
  have e : H.map (integerSequence p).f = p • 𝟙 (integralValue η) := scalar_map H p
  exact ((integerToFinite p r).comm₁₂_map H).trans
    (congrArg (· ≫ fromIntegral η (p ^ (r + 1))) e)

/-- Reduction modulo `p` factors through reduction modulo `p^(r+1)`. -/
theorem fromIntegral_reduceMap (p r : ℕ) :
    fromIntegral η (p ^ (r + 1)) ≫ reduceMap η p r = fromIntegral η p := by
  let H := constantLift η ⋙ derivedSections η
  have e : H.map (integerToFinite p r).τ₃ = 𝟙 (value η p) :=
    H.map_id (AddCommGrpCat.of (ZMod p))
  exact ((integerToFinite p r).comm₂₃_map H).trans
    ((congrArg (fromIntegral η p ≫ ·) e).trans (comp_id _))

/-- Every successive coefficient boundary is the integral Bockstein for
`p` followed by reduction of its target modulo `p^r`. -/
theorem boundary_eq_integral (p r : ℕ) [NeZero p] :
    boundary η p r = integralBoundary η p ≫ (fromIntegral η (p ^ r))⟦(1 : ℤ)⟧' := by
  have h : integralBoundary η p ≫ (fromIntegral η (p ^ r))⟦(1 : ℤ)⟧' =
      ((constantLift η ⋙ derivedSections η).map (𝟙 (AddCommGrpCat.of (ZMod p)))) ≫
        boundary η p r :=
    derivedBoundary_naturality (sections η (Scheme.Etale.mk (𝟙 η)))
      (constantLift_shortExact η p) (sheafSequence_shortExact η p r) (toFinite η p r)
  exact (h.trans ((congrArg (· ≫ boundary η p r)
    ((constantLift η ⋙ derivedSections η).map_id (AddCommGrpCat.of (ZMod p)))).trans
      (id_comp _))).symm

/-- Any complex representing the integral sections gives a cone model for
each finite coefficient value. The isomorphism intertwines the map into the
cone and its connecting map. No uniqueness of the cone isomorphism is claimed. -/
theorem reduction_cone (m : ℕ) [NeZero m] (K : CochainComplex AddCommGrpCat.{u+1} ℤ)
    (e : DerivedCategory.Q.obj K ≅ integralValue η) :
    let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (m • 𝟙 K))
    ∃ f : DerivedCategory.Q.obj (CochainComplex.mappingCone (m • 𝟙 K)) ≅ value η m,
      T.mor₂ ≫ f.hom = e.hom ≫ fromIntegral η m ∧
      T.mor₃ ≫ e.hom⟦(1 : ℤ)⟧' = f.hom ≫ integralBoundary η m := by
  intro T
  have h : DerivedCategory.Q.map (m • 𝟙 K) ≫ e.hom = e.hom ≫ (m • 𝟙 (integralValue η)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,
      Preadditive.comp_nsmul, id_comp, comp_id]
  let t := isoTriangleOfIso₁₂ T _ (DerivedCategory.mappingCone_triangle_distinguished _)
    (integral_triangle η m) e e h
  exact ⟨Triangle.π₃.mapIso t, t.hom.comm₂, t.hom.comm₃⟩

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
