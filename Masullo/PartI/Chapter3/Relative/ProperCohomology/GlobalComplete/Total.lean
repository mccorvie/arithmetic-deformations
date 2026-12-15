module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SiteTest
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveTransport
import Masullo.PartI.Chapter3.EtaleDescent.Affine.KernelTotal
import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! Complete, Part I, Chapter 3.

ADII v1, Theorems 7.3.1 and 9.3.1, pp. 16 and 26. Completeness of
the additive total over an augmented simplicial family follows from
completeness of the individual chart complexes. The products of charts
can be infinite. Each diagonal in the first quadrant is finite. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite Masullo.ADII.Descent AlgebraicTopology HomologicalComplex₂
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] cochainProducts ToricPresentation.affineTensorSigns

variable {B : Type} [CommRing B]
local notation "ModB" => (ModuleCat B : Type 1)
local notation "Cx" => CochainComplex ModB ℕ
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor ModB
local notation "Qn" => (Ext) ⋙ DerivedCategory.Q
local notation "upN" => ComplexShape.up ℕ
local notation "deg" => ComplexShape.π upN upN upN

section Total

private def diagonal (n : ℕ) :
    (SimplexCategory ⥤ Cx) ⥤ Discrete ((deg) ⁻¹' {n}) ⥤ ModB where
  obj D := Discrete.functor ((additiveBicomplex D).toGradedObject.mapObjFun deg n)
  map f := Discrete.natTrans fun i => (f.app ⦋i.as.val.1⦌).f i.as.val.2
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

private lemma total_map (n : ℕ) {D E : SimplexCategory ⥤ Cx} (f : D ⟶ E) :
    ((additiveTotal B).map f).f n = colim.map ((diagonal n).map f) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  erw [colim_map, ι_colimMap]
  exact ιTotal_map _ _ ((alternatingCofaceMapComplex _).map f) upN i.val.1 i.val.2 n i.property

private instance totalProducts : PreservesLimitsOfShape (Discrete ℕ) (additiveTotal B) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro n
  have : Finite ((deg) ⁻¹' {n}) := by
    rw [Set.finite_coe_iff]
    exact (Finset.antidiagonal n).finite_toSet.subset fun _ h => Finset.mem_antidiagonal.mpr h
  have : PreservesLimitsOfShape (Discrete ℕ) (diagonal (B := B) n) := by
    apply preservesLimitsOfShape_of_evaluation
    intro i
    exact inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
      ((evaluation _ Cx).obj ⦋i.as.val.1⦌ ⋙ HomologicalComplex.eval ModB upN i.as.val.2))
  have : PreservesLimitsOfShape (Discrete ℕ)
      (colim (J := Discrete ((deg) ⁻¹' {n})) (C := ModB)) :=
    preservesLimitsOfShape_of_natIso HasBiproductsOfShape.colimIsoLim.symm
  let e : additiveTotal B ⋙ HomologicalComplex.eval _ _ n ≅ diagonal n ⋙ colim :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
      (Category.comp_id _).trans ((total_map n f).trans (Category.id_comp _).symm))
  exact preservesLimitsOfShape_of_natIso e.symm

/-- Scalar multiplication acts on each summand of the total complex. -/
theorem additiveTotal_linear : (additiveTotal B).Linear B where
  map_smul {D E} f r := by
    ext n : 1
    rw [HomologicalComplex.smul_f_apply, total_map, total_map]
    apply colimit.hom_ext
    intro i
    erw [colim_map, colim_map, Linear.comp_smul, ι_colimMap, ι_colimMap]
    change (r • ((diagonal n).map f).app i) ≫ _ = _
    rw [Linear.smul_comp]

end Total

attribute [local instance] additiveTotal_linear

section Products

/-- Extension by zero of nonnegative complexes respects the scalar action. -/
theorem extensionLinear : (Ext).Linear B where
  map_smul {K L} f r := by
    ext i : 1
    by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      change (HomologicalComplex.extendMap (r • f) _).f i = r • (HomologicalComplex.extendMap f _).f i
      rw [HomologicalComplex.extendMap_f _ _ hn, HomologicalComplex.extendMap_f _ _ hn]
      change _ ≫ (r • f.f n) ≫ _ = _
      rw [Linear.smul_comp, Linear.comp_smul]
    · exact (K.isZero_extend_X _ i (fun n h => hi ⟨n,h⟩)).eq_of_src _ _

attribute [local instance] extensionLinear

private instance extensionProducts : PreservesLimitsOfShape (Discrete ℕ) (Ext) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro i
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact preservesLimitsOfShape_of_natIso
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModB hn).symm
  · apply Functor.preservesLimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    exact fun K => K.isZero_extend_X _ i (fun n h => hi ⟨n,h⟩)

private theorem complete_iff_map {C : Type*} [Category* C] [Preadditive C] [Linear B C]
    [HasProductsOfShape ℕ C] (F : C ⥤ Cx) [F.Additive] [F.Linear B]
    [PreservesLimitsOfShape (Discrete ℕ) F] (D : C) (r : B) :
    IsDerivedCompleteAt ((Qn).obj (F.obj D)) r ↔ QuasiIso (F.map (oneSubSmulShift D r)) := by
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := ModB) (I := ℕ)
  let G := F ⋙ (Qn)
  let p := piComparison G (fun _ : ℕ => D)
  have he : p ≫ oneSubSmulShift (G.obj D) r = G.map (oneSubSmulShift D r) ≫ p := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, piComparison_comp_π, piComparison_comp_π,
      ← G.map_comp, oneSubSmulShift_π, G.map_sub, G.map_smul]
  change IsDerivedCompleteAt (G.obj D) r ↔ _
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_left_iff p, he, isIso_comp_right_iff]
  dsimp only [G, Functor.comp_map]
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.quasiIso_extendMap_iff]

private theorem complete_eval {C : Type} [Category C] (D : C ⥤ Cx) (r : B)
    (h : ∀ i, IsDerivedCompleteAt ((Qn).obj (D.obj i)) r) (i : C) :
    QuasiIso ((oneSubSmulShift D r).app i) := by
  let E := (evaluation C Cx).obj i
  have : E.Linear B := ⟨fun {_ _} _ _ => rfl⟩
  exact (complete_iff_map E D r).mp (h i)

/-- Small products of nonnegative module complexes preserve quasi-isomorphisms. -/
theorem quasiIso_discrete_limit {I : Type} {D E : Discrete I ⥤ Cx} (f : D ⟶ E)
    (hf : ∀ i, QuasiIso (f.app i)) : QuasiIso (lim.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor ModB upN n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := ModB) (I := I)
  have : PreservesLimitsOfShape (Discrete I) H := inferInstanceAs
    (PreservesLimitsOfShape (Discrete I)
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have (i : Discrete I) : IsIso (H.map (f.app i)) :=
    (quasiIsoAt_iff_isIso_homologyMap (f.app i) n).mp
      ((hf i).quasiIsoAt n)
  have : ∀ i, IsIso ((Functor.whiskerRight f H).app i) := fun i =>
    inferInstanceAs (IsIso (H.map (f.app i)))
  have : IsIso (Functor.whiskerRight f H) := NatIso.isIso_of_isIso_app _
  exact (NatIso.isIso_map_iff (preservesLimitNatIso H) f).mpr (by
    change IsIso (lim.map (Functor.whiskerRight f H))
    infer_instance)

private theorem complete_product {I : Type} (K : I → Cx) (r : B)
    (h : ∀ i, IsDerivedCompleteAt ((Qn).obj (K i)) r) :
    IsDerivedCompleteAt ((Qn).obj (∏ᶜ K)) r := by
  let D := Discrete.functor K
  let F := lim (J := Discrete I) (C := Cx)
  have : F.Additive := by
    constructor
    intro X Y f g
    apply limit.hom_ext
    intro i
    simp only [F, lim_map, limMap_π, NatTrans.app_add, Preadditive.comp_add, Preadditive.add_comp]
  have : F.Linear B := by
    constructor
    intro X Y f a
    apply limit.hom_ext
    intro i
    simp only [F, lim_map, limMap_π, NatTrans.app_smul, Linear.comp_smul, Linear.smul_comp]
  apply (complete_iff_map F D r).mpr
  exact quasiIso_discrete_limit _ (complete_eval D r (fun j => h j.as))

end Products

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The target of the affine descent
augmentation is derived complete at every scalar at which all chart
values are derived complete. No regularity of the terms is required. -/
theorem complete_test_total {C : Type 1} [Category.{0} C] {X : C} (T : SiteTest X)
    (K : CochainComplex (Cᵒᵖ ⥤ ModB) ℕ) (J : Ideal B)
    (h : ∀ Y, IsDerivedComplete J ((Qn).obj (evalAt K Y))) :
    IsDerivedComplete J ((Qn).obj ((additiveTotal B).obj (T.levels K))) := by
  intro r hr
  apply (complete_iff_map (additiveTotal B) (T.levels K) r).mpr
  apply additiveTotal_map_quasiIso
  apply complete_eval
  intro p
  exact complete_product (fun i => evalAt K ((T.U.obj (op p)).obj i)) r (fun i => h _ r hr)

end Masullo.ADII.Scholze.Projectivity
