module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcFiniteIsoIntegral
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcFiniteIsoDescent

/-! Complete II.3.8.4.1. Regularity of degree-one arc cohomology. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits HomologicalComplex Opposite

local notation "N" => ComplexShape.up ℕ
variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}
local notation "J" => topology p

open AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard PrimeComparison.EtaleCoefficients.enoughInjectives

/-- Regularity of multiplication by an integer is invariant under isomorphism. -/
public theorem regular_of_iso {C : Type*} [Category* C] [Preadditive C]
    {A B : C} (e : A ≅ B) (m : ℕ) (h : Mono (m • 𝟙 B)) : Mono (m • 𝟙 A) := by
  have he : (m • 𝟙 A) ≫ e.hom = e.hom ≫ (m • 𝟙 B) := by
    rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
  have : Mono ((m • 𝟙 A) ≫ e.hom) := he.symm ▸ inferInstanceAs (Mono (e.hom ≫ (m • 𝟙 B)))
  exact mono_of_mono _ e.hom

private theorem source (p m : ℕ) [NeZero m] :
    Mono (m • 𝟙 ((ArcResolution.presheaves.{u} p).homology 1)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro X
  let R := X.unop.unop
  let W := AdicCompletion (Ideal.span {(p : R)}) R
  let Y := Spec (CommRingCat.of (Localization.Away (p : W)))
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} 1
  let K := (Generic.cochains p).obj R
  let S := (ArcResolution.presheaves.{u} p).sc 1
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj X
  let e := (S.mapHomologyIso E).symm ≪≫
    (K.extendHomologyIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 1)).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors _ 1).app ((Generic.complex p).obj R)).symm ≪≫
    H.mapIso (Generic.integralIso p R)
  have h := GenericZero.regular_one Y m
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  change Mono (E.map (m • 𝟙 S.homology))
  rw [Functor.map_nsmul, E.map_id]
  exact regular_of_iso e m h

private theorem target (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ) [NeZero m] :
    Mono (m • 𝟙 ((presheafToSheaf J _).obj
      ((((sheafToPresheaf J _).mapHomologicalComplex N).obj I).homology 1))) := by
  let F := presheafToSheaf J AddCommGrpCat.{u+1}
  have := unit_mapped t ht 1
  have := source.{u} p m
  have h := F.map_mono (m • 𝟙 ((ArcResolution.presheaves p).homology 1))
  rw [Functor.map_nsmul, F.map_id] at h
  exact regular_of_iso (asIso (F.map (homologyMap (ArcResolution.unit t) 1))).symm m h

private theorem pointwise {C : Type*} [Category* C]
    (S : ShortComplex (C ⥤ AddCommGrpCat.{u}))
    (h : ∀ X, (S.map ((evaluation _ _).obj X)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro X
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h X))
    (S.mapHomologyIso ((evaluation _ _).obj X)).symm

open LiftConstants
private def functionsOn (p m : ℕ) : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions (ULift.{u+1} (ZMod m))

private def reduce (p m : ℕ) : functionsOn.{u} p 0 ⟶ functionsOn p m where
  app X := AddCommGrpCat.ofHom (reduceSection m (PrimeSpectrum
    ((Big.punctured p).obj X.unop.unop)))
  naturality _ _ _ := by ext; rfl

private theorem reduced (p m : ℕ) [NeZero m] :
    Mono (m • 𝟙 (functionsOn.{u} p 0)) ∧ Epi (reduce.{u} p m) ∧
    ∃ h : (m • 𝟙 _) ≫ reduce.{u} p m = 0, (ShortComplex.mk _ _ h).Exact := by
  constructor
  · apply (NatTrans.mono_iff_mono_app _).mpr
    intro X
    exact (AddCommGrpCat.mono_iff_injective _).mpr (section_regular m
      (PrimeSpectrum ((Big.punctured p).obj X.unop.unop)) (NeZero.ne m))
  constructor
  · apply (NatTrans.epi_iff_epi_app _).mpr
    intro X
    exact (AddCommGrpCat.epi_iff_surjective _).mpr (reduce_surjective m
      (PrimeSpectrum ((Big.punctured p).obj X.unop.unop)))
  have h : (m • 𝟙 _) ≫ reduce.{u} p m = 0 := by
    ext X f
    exact (reduce_zero_iff m (PrimeSpectrum ((Big.punctured p).obj X.unop.unop)) _).mpr ⟨f, rfl⟩
  refine ⟨h, pointwise _ fun X ↦ (ShortComplex.ab_exact_iff_function_exact _).mpr ?_⟩
  exact reduce_zero_iff m (PrimeSpectrum ((Big.punctured p).obj X.unop.unop))

private theorem cohomology {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (F : C ⥤ E) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
    (K : CochainComplex C ℕ) {A Q : C} (e : A ≅ K.cycles 0)
    (m : ℕ) [Mono (m • 𝟙 A)] (r : A ⟶ Q) [Epi r]
    (hm : (m • 𝟙 A) ≫ r = 0) (hr : (ShortComplex.mk _ _ hm).Exact)
    (hq : ∀ T, Function.Surjective (F.map (X := T) (Y := Q)))
    (hb : ∀ T, Function.Surjective (F.map (X := T) (Y := K.X 0)))
    (hz : ∀ T, Function.Injective (F.map (X := T) (Y := K.cycles 1)))
    (h : Mono (m • 𝟙 (F.obj (K.homology 1)))) : Mono (m • 𝟙 (K.homology 1)) := by
  have hid : (e.hom ≫ K.iCycles 0) ≫ K.toCycles 0 1 = 0 := by
    apply (cancel_mono (K.iCycles 1)).mp
    rw [Category.assoc, Category.assoc, K.toCycles_i, K.iCycles_d, comp_zero, zero_comp]
  refine quotient_regular F hid ?_ (K.toCycles_comp_homologyπ 0 1)
    (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel 0 1 (by simp))) hm hr hq hb hz h
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  change x ≫ K.toCycles 0 1 = 0 at hx
  have hx' : x ≫ K.d 0 1 = 0 := by rw [← K.toCycles_i, ← Category.assoc, hx, zero_comp]
  let z := K.liftCycles (i := 0) x 1 (by simp) hx'
  refine ⟨T, 𝟙 T, inferInstance, z ≫ e.inv, ?_⟩
  change 𝟙 T ≫ x = (z ≫ e.inv) ≫ e.hom ≫ K.iCycles 0
  rw [Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, K.liftCycles_i]

/-- The first cohomology presheaf of the arc resolution has no m-torsion. -/
public theorem regular_presheaf (h : ∀ (L : Type (u+1)) [AddCommGroup L], Presheaf.IsSheaf J
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L))
    (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ) [NeZero m] :
    Mono (m • 𝟙 ((((sheafToPresheaf J _).mapHomologicalComplex N).obj I).homology 1)) := by
  let F := presheafToSheaf J AddCommGrpCat.{u+1}
  let U := sheafToPresheaf J AddCommGrpCat.{u+1}
  let K := (U.mapHomologicalComplex N).obj I
  have := unit_iso h t ht
  let e := (integralConstants.{u} p).symm ≪≫ asIso (homologyMap (ArcResolution.unit t) 0) ≪≫
    (K.isoHomologyπ _ 0 rfl (K.shape _ 0 (by simp))).symm
  obtain ⟨hn, he, hm, hr⟩ := reduced.{u} p m
  have loc (Y : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) (hy : Presheaf.IsSheaf J Y)
      (T : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
      Function.Bijective (F.map (X := T) (Y := Y)) :=
    local_bijective F (sheafificationAdjunction J _) T Y (isIso_toSheafify J hy)
  refine cohomology F K (A := functionsOn p 0) e m (reduce p m) hm hr
    (fun T ↦ (loc _ (h _) T).surjective)
    (fun T ↦ (loc _ (I.X 0).property T).surjective) ?_ (target t ht m)
  let j := (K.sc 1).cyclesIsoKernel ≪≫
    (PreservesKernel.iso U (I.d 1 ((ComplexShape.up ℕ).next 1))).symm
  have hy : Presheaf.IsSheaf J (K.cycles 1) :=
    (Presheaf.isSheaf_of_iso_iff j).mpr (kernel (I.d 1 ((ComplexShape.up ℕ).next 1))).property
  exact fun T ↦ (loc _ hy T).injective

/-- The first integral cohomology of recovered sections is torsion-free. -/
public theorem regular_sections (h : ∀ (L : Type (u+1)) [AddCommGroup L], Presheaf.IsSheaf J
      (unopUnop _ ⋙ Big.punctured p ⋙ Sharp.functions L))
    (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ) [NeZero m]
    (R : CommRingCat.{u}) :
    Mono (m • 𝟙 (((ArcResolution.sections I).obj R).homology 1)) := by
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op R))
  let K := ((sheafToPresheaf J _).mapHomologicalComplex N).obj I
  have := regular_presheaf h t ht m
  have he := E.map_mono (m • 𝟙 (K.homology 1))
  rw [Functor.map_nsmul, E.map_id] at he
  exact regular_of_iso ((K.sc 1).mapHomologyIso E) m he

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
