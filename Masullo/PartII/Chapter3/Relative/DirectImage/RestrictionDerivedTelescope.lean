module

public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.AB
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.Algebra.Homology.Functor

/-! Complete, Part II, Chapter 3.

ADIV v1, §4.2.2, p. 23. Derived completeness from chartwise torsion. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
universe u v

section
variable {A : Type u} [CommRing A] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear A D]

open HomologicalComplex

private theorem chart_homotopy {X : C} (I : InjectiveResolution X)
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Additive]
    (hi : ∀ n, Injective (F.obj (I.cocomplex.X n))) (x : A) (hx : x • 𝟙 (F.obj X) = 0) :
    Nonempty (Homotopy (x • 𝟙 ((F.mapHomologicalComplex _).obj I.cocomplex)) 0) := by
  let J : InjectiveResolution (F.obj X) :=
    { cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
      ι := (singleMapHomologicalComplex F (.up ℕ) 0).inv.app X ≫ (F.mapHomologicalComplex _).map I.ι
      injective := hi }
  refine ⟨InjectiveResolution.descHomotopyZero (I := J) (J := J) (x • 𝟙 _) ?_⟩
  apply from_single_hom_ext
  rw [comp_f, smul_f_apply, id_f, zero_f_apply, Linear.comp_smul, Category.comp_id]
  have e := congrArg (fun z => z ≫ (singleObjXSelf (.up ℕ) 0 (F.obj X)).inv ≫ J.ι.f 0) hx
  rw [Linear.smul_comp, Category.id_comp, zero_comp, ← Linear.comp_smul] at e
  exact (cancel_epi (singleObjXSelf (.up ℕ) 0 (F.obj X)).inv).mp (by rw [comp_zero]; exact e)

private theorem complete_of_homotopy (M : CochainComplex (ModuleCat.{u} A) ℕ)
    (x : A) (m : ℕ) (h : Homotopy (x ^ m • 𝟙 M) 0) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (M.extend ComplexShape.embeddingUpNat)) x := by
  let e := ComplexShape.embeddingUpNat
  have he : extendMap (x ^ m • 𝟙 M) e = x ^ m • 𝟙 (M.extend e) := by
    ext1 i
    by_cases hi : ∃ n, e.f n = i
    · obtain ⟨n, rfl⟩ := hi
      rw [extendMap_f _ e (i := n) rfl, smul_f_apply, id_f, smul_f_apply, id_f,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
    · exact (M.isZero_extend_X _ i (fun n hn => hi ⟨n, hn⟩)).eq_of_src _ _
  have hd := DerivedCategory.Q_map_eq_of_homotopy _ (h.extend e)
  rw [he, extendMap_zero, Functor.map_smul, DerivedCategory.Q.map_id, DerivedCategory.Q.map_zero] at hd
  exact isDerivedCompleteAt_of_isNilpotent ⟨m, End.ext (by rw [smul_id_pow, End.zero_asHom]; exact hd)⟩

-- The product comparison and telescope calculation are the ones for ADIV
-- Corollary 3.2.5, now applied before taking the limit over the entire site.
end

private theorem shift_map_iff {A C D : Type*} [CommRing A] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear A C] [Linear A D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D] (F : C ⥤ D) [F.Additive] [F.Linear A]
    (M : C) (x : A) [IsIso (piComparison F (fun _ : ℕ => M))] :
    IsIso (F.map (oneSubSmulShift M x)) ↔ IsDerivedCompleteAt (F.obj M) x := by
  let e := piComparison F (fun _ : ℕ => M)
  have he : F.map (oneSubSmulShift M x) ≫ e = e ≫ oneSubSmulShift (F.obj M) x := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, piComparison_comp_π, ← F.map_comp, oneSubSmulShift_π,
      F.map_sub, F.map_smul, Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub,
      Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ e, he, isIso_comp_left_iff]

private theorem complete_iso {A C : Type*} [CommRing A] [Category* C] [Preadditive C]
    [Linear A C] [HasProductsOfShape ℕ C] {M L : C} (e : M ≅ L) (x : A)
    (h : IsDerivedCompleteAt M x) : IsDerivedCompleteAt L x := by
  let k := Limits.Pi.map (fun _ : ℕ => e.hom)
  have : IsIso k := by
    refine ⟨Limits.Pi.map (fun _ : ℕ => e.inv), ?_, ?_⟩
    all_goals
      apply Pi.hom_ext
      intro n
      simp only [k, Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
        Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have : IsIso (oneSubSmulShift M x) := h
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff k, ← oneSubSmulShift_naturality]
  infer_instance

private theorem complex_pi_compare {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]
    (F : C ⥤ D) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
    (K : ℕ → CochainComplex C ℤ) :
    IsIso (piComparison (F.mapHomologicalComplex (.up ℤ)) K) := by
  let T := F.mapHomologicalComplex (.up ℤ)
  have hj (i : ℤ) : IsIso ((piComparison T K).f i) := by
    let E := HomologicalComplex.eval D (.up ℤ) i
    let E' := HomologicalComplex.eval C (.up ℤ) i
    change IsIso (E.map (piComparison T K))
    rw [← isIso_comp_right_iff _ (piComparison E _), ← Stacks.DerivedProducts.piComparison_comp_eq]
    change IsIso (piComparison (E' ⋙ F) K)
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

section
variable {A : Type u} [CommRing A] {C : Type*} [Category* C] [Abelian C]
  [Linear A C] [HasProductsOfShape ℕ C]

private theorem shift_quasi_iff (F : C ⥤ ModuleCat.{u} A) [F.Additive] [F.Linear A]
    [PreservesLimitsOfShape (Discrete ℕ) F] (K : CochainComplex C ℤ) (x : A) :
    QuasiIso ((F.mapHomologicalComplex _).map (oneSubSmulShift K x)) ↔
      IsDerivedCompleteAt (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K)) x := by
  let T := F.mapHomologicalComplex (.up ℤ)
  let Q := DerivedCategory.Q (C := ModuleCat A)
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModuleCat A) (I := ℕ)
  have := complex_pi_compare F (fun _ : ℕ => K)
  have : IsIso (piComparison (T ⋙ Q) (fun _ : ℕ => K)) := by
    rw [Stacks.DerivedProducts.piComparison_comp_eq]
    infer_instance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact shift_map_iff (T ⋙ Q) K x

end

section
variable {A : Type u} [CommRing A] {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
    {P : GrothendieckTopology C} [HasSheafify P (ModuleCat.{u} A)]
    [HasZeroObject (Sheaf P (ModuleCat.{u} A))]
    {X : Sheaf P (ModuleCat.{u} A)} (I : InjectiveResolution X)
open HomologicalComplex

/-- A power killing the coefficients on a finite chart acts null-homotopically
on the resolution evaluated at any open in that chart. -/
public theorem chart_annihilation {E : Type u} [SmallCategory E]
    (R : GrothendieckTopology E) (B : E ⥤ C) [B.IsContinuous R P] [B.IsCocontinuous R P]
    (hB : ∀ M : Cᵒᵖ ⥤ ModuleCat.{u} A, [Injective M] → Injective (B.op ⋙ M))
    (y : A) (h : ∀ V : E, y • 𝟙 (X.obj.obj (op (B.obj V))) = 0) (V : E) :
    let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op (B.obj V))
    Nonempty (Homotopy (y • 𝟙 ((U.mapHomologicalComplex _).obj I.cocomplex)) 0) := by
  let F := B.sheafPushforwardContinuous (ModuleCat.{u} A) R P
  have (w : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow w B.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : F.IsLeftAdjoint := (B.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint
  have : F.Additive := ⟨by intros; rfl⟩
  have hi (n : ℕ) : Injective (F.obj (I.cocomplex.X n)) := by
    have : Injective (I.cocomplex.X n).obj :=
      (sheafificationAdjunction P (ModuleCat.{u} A)).map_injective _ (I.injective n)
    exact (sheafificationAdjunction R (ModuleCat.{u} A)).injective_of_map_injective _ (@hB _ this)
  have hx : y • 𝟙 (F.obj X) = 0 := Sheaf.hom_ext (NatTrans.ext (funext fun w => h w.unop))
  obtain ⟨hh⟩ := chart_homotopy I F hi y hx
  let W := sheafToPresheaf R (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op V)
  have hh' := W.mapHomotopy hh
  rw [CategoryTheory.Functor.map_zero] at hh'
  exact ⟨hh'⟩

private theorem complete_at_object (w : Cᵒᵖ) (x : A)
    (h : ∃ m : ℕ, let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj w
      Nonempty (Homotopy (x ^ m • 𝟙 ((U.mapHomologicalComplex _).obj I.cocomplex)) 0)) :
    let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj w
    IsDerivedCompleteAt (DerivedCategory.Q.obj ((U.mapHomologicalComplex _).obj I.cochainComplex)) x := by
  intro U
  obtain ⟨m, ⟨hh⟩⟩ := h
  exact complete_iso (DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso U
    I.cocomplex ComplexShape.embeddingUpNat)) x (complete_of_homotopy _ x m hh)

variable [HasProductsOfShape ℕ (Cᵒᵖ ⥤ ModuleCat.{u} A)]

private theorem telescope_aux (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{u} A) ℤ)
    [∀ n, Injective (K.X n)] [K.IsStrictlyGE 0] (x : A)
    (h : ∀ w : Cᵒᵖ, let E := (evaluation _ (ModuleCat.{u} A)).obj w
      IsDerivedCompleteAt (DerivedCategory.Q.obj ((E.mapHomologicalComplex _).obj K)) x) :
    homotopyEquivalences _ (.up ℤ) (oneSubSmulShift K x) := by
  have hprod : (∏ᶜ fun _ : ℕ => K).IsKInjective :=
    Stacks.Injectives.KInjectiveProduct.product_mathlib_isKInjective _ fun _ =>
      CochainComplex.isKInjective_of_injective K 0
  apply (CochainComplex.IsKInjective.quasiIso_iff _).mp
  apply (quasiIso_iff_evaluation _).mpr
  intro w
  let E := (evaluation Cᵒᵖ (ModuleCat.{u} A)).obj w
  have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
  exact (shift_quasi_iff E K x).mpr (h w)

private theorem telescope (x : A)
    (h : ∀ w : Cᵒᵖ, ∃ m : ℕ, let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj w
      Nonempty (Homotopy (x ^ m • 𝟙 ((U.mapHomologicalComplex _).obj I.cocomplex)) 0)) :
    let U := sheafToPresheaf P (ModuleCat.{u} A)
    homotopyEquivalences _ (.up ℤ) (oneSubSmulShift ((U.mapHomologicalComplex _).obj
      I.cochainComplex) x) := by
  intro U
  let K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{u} A) ℤ := (U.mapHomologicalComplex _).obj I.cochainComplex
  have hi (n : ℤ) : Injective (K.X n) :=
    (sheafificationAdjunction P (ModuleCat.{u} A)).map_injective _ (inferInstance : Injective (I.cochainComplex.X n))
  have hk : K.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => U.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  exact telescope_aux K x (fun w => complete_at_object I w x (h w))

/-- The same completeness test applies after restricting to a subdiagram
and taking its limit. There is no uniform bound on the powers required. -/
public theorem subdiagram_complete {D : Type*} [Category* D] (B : D ⥤ Cᵒᵖ)
    [HasLimitsOfShape D (ModuleCat.{u} A)]
    (x : A) (h : ∀ w : Cᵒᵖ, ∃ m : ℕ,
      let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj w
      Nonempty (Homotopy (x ^ m • 𝟙 ((U.mapHomologicalComplex _).obj I.cocomplex)) 0)) :
    let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj B ⋙ lim
    let K := (U.mapHomologicalComplex _).obj I.cocomplex
    IsDerivedCompleteAt (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) x := by
  let L := lim (J := D) (C := ModuleCat.{u} A)
  let R := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj B
  have : (Functor.const D (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  have : L.Additive := constLimAdj.right_adjoint_additive
  have : L.Linear A := by
    constructor
    intro M K g r
    apply limit.hom_ext
    intro j
    change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]
  have : R.Linear A := ⟨by intros; rfl⟩
  let U := sheafToPresheaf P (ModuleCat.{u} A)
  let j := mapHomologicalComplexExtendIso (U ⋙ R ⋙ L) I.cocomplex ComplexShape.embeddingUpNat
  apply complete_iso (DerivedCategory.Q.mapIso j.symm) x
  apply (shift_quasi_iff (R ⋙ L) ((U.mapHomologicalComplex _).obj I.cochainComplex) x).mp
  exact homotopyEquivalences_le_quasiIso _ _ _
    ((R ⋙ L).homotopyEquivalences_mapHomologicalComplex_map _ (telescope I x h))

variable [HasLimitsOfShape Cᵒᵖ (ModuleCat.{u} A)]

private theorem lim_additive :
    (lim (J := Cᵒᵖ) (C := ModuleCat.{u} A)).Additive := by
  have : (Functor.const Cᵒᵖ (C := ModuleCat.{u} A)).Additive := ⟨by intros; rfl⟩
  exact constLimAdj.right_adjoint_additive

/-- A complex of limiting cones is canonically isomorphic to the degreewise limit. -/
public theorem sections_iso (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
    (hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) :
    let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ lim
    Nonempty (K ≅ (U.mapHomologicalComplex _).obj I.cocomplex) := by
  intro U
  let e n := (hη n).some.conePointUniqueUpToIso (limit.isLimit _)
  have he (n) (w : Cᵒᵖ) : (e n).hom ≫ limit.π _ w = (η n).app w :=
    (limit.isLimit _).fac _ w
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩
  intro n m _
  apply limit.hom_ext
  intro w
  change ((e n).hom ≫ limMap (I.cocomplex.d n m).hom) ≫ _ = (K.d n m ≫ (e m).hom) ≫ _
  rw [Category.assoc]
  erw [limMap_π, ← Category.assoc, he, Category.assoc (K.d n m), he]
  exact (NatTrans.congr_app (hd n m) w).symm

/-- For global sections of an injective resolution, null-homotopies of scalar
powers on each object suffice for derived completeness. The powers are allowed
to vary across the site. -/
public theorem complete_of_chart_annihilation (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (e : let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ lim
      K ≅ (U.mapHomologicalComplex _).obj I.cocomplex)
    (x : A) (h : ∀ w : Cᵒᵖ, ∃ m : ℕ,
      let U := sheafToPresheaf P (ModuleCat.{u} A) ⋙ (evaluation _ _).obj w
      Nonempty (Homotopy (x ^ m • 𝟙 ((U.mapHomologicalComplex _).obj I.cocomplex)) 0)) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) x := by
  let L := lim (J := Cᵒᵖ) (C := ModuleCat.{u} A)
  have : L.Additive := lim_additive
  have : L.Linear A := by
    constructor
    intro M K g r
    apply limit.hom_ext
    intro j
    change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
    rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]
  let U := sheafToPresheaf P (ModuleCat.{u} A)
  let emb := ComplexShape.embeddingUpNat
  let i := emb.extendFunctor _ |>.mapIso e
  let j := mapHomologicalComplexExtendIso (U ⋙ L) I.cocomplex emb
  apply complete_iso (DerivedCategory.Q.mapIso (i ≪≫ j).symm) x
  apply (shift_quasi_iff L ((U.mapHomologicalComplex _).obj I.cochainComplex) x).mp
  exact homotopyEquivalences_le_quasiIso _ _ _
    (L.homotopyEquivalences_mapHomologicalComplex_map _ (telescope I x h))

end

end Masullo.ADIV.RelativeDiagonal.SmoothTests
