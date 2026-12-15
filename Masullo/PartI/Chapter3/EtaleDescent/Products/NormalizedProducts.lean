module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality

/-! Theorem I.3.2.1.4, p. 84.
Products on disjoint unions and the homology of their algebra totalizations. -/

public section
noncomputable section
namespace Masullo.ADII.Higher

open CategoryTheory Limits IAlgebra Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "CosAlg" => (SimplexCategory ⥤ CommAlgCat Sh : Type 1)

section NormalizedProducts

open SimplexCategory

variable {I : Type} (X : I → CosAlg)

/-- The projections of the chosen algebra product exhibit an ordinary product
of sets in each cosimplicial degree. -/
private theorem product_coefficients (n : ℕ) (y : ∀ i, (X i).obj ⦋n⦌) :
    ∃! x : (∏ᶜ X).obj ⦋n⦌, ∀ i, (Pi.π X i).app ⦋n⦌ x = y i := by
  let U := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌ ⋙
    forget (CommAlgCat.{0} Sh)
  let : PreservesLimits (forget (CommAlgCat.{0} Sh)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Sh)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have h := isLimitOfHasProductOfPreservesLimit U X
  have hs := (Types.isLimit_iff _).mp ⟨h⟩ (fun i => y i.as) (by
    intro i j f
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain rfl := Discrete.eq_of_hom f
    rw [Discrete.functor_map]
    rfl)
  obtain ⟨x, hx, huniq⟩ := hs
  exact ⟨x, fun i => hx ⟨i⟩, fun z hz => huniq z (fun i => hz i.as)⟩

private theorem product_normalized_mem (m : ℕ) (x : (∏ᶜ X).obj ⦋m+1⦌)
    (hx : ∀ i, (Pi.π X i).app ⦋m+1⦌ x ∈ normalizedTerm (X i) (m+1)) :
    x ∈ normalizedTerm (∏ᶜ X) (m+1) := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker,
    AlgHom.toLinearMap_apply] at hx ⊢
  intro k
  apply (product_coefficients X m (fun _ => 0)).unique
  · intro i
    rw [← CommAlgCat.comp_apply, (Pi.π X i).naturality, CommAlgCat.comp_apply]
    exact hx i k
  · intro i
    exact map_zero _

private theorem product_normalized_coefficients (n : ℕ) (y : ∀ i, normalizedTerm (X i) n) :
    ∃! x : normalizedTerm (∏ᶜ X) n, ∀ i, (Pi.π X i).app ⦋n⦌ x.val = (y i).val := by
  obtain ⟨x, hx, huniq⟩ := product_coefficients X n (fun i => (y i).val)
  have hm : x ∈ normalizedTerm (∏ᶜ X) n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ m =>
      apply product_normalized_mem X m x
      intro i
      rw [hx i]
      exact (y i).property
  exact ⟨⟨x, hm⟩, hx, fun z hz => Subtype.ext (huniq z.val hz)⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. The normalized cochains of a product
are the product of the normalized cochains, with projections specified
on coefficients as in Lemma I.1.6.4.2. -/
theorem normalize_product_isLimit
    (p : ∀ i, Affine.normalize (∏ᶜ X) ⟶ Affine.normalize (X i))
    (hp : ∀ i n (x : normalizedTerm (∏ᶜ X) n),
      ((p i).f n x).val = (Pi.π X i).app ⦋n⦌ x.val) :
    Nonempty (IsLimit (Fan.mk (Affine.normalize (∏ᶜ X)) p)) := by
  refine ⟨HomologicalComplex.isLimitOfEval _ _ (fun n => ?_)⟩
  apply isLimitOfReflects (forget (ModuleCat.{0} Sh))
  apply Classical.choice
  rw [Types.isLimit_iff]
  intro s _
  let y : ∀ i, normalizedTerm (X i) n := fun i => s ⟨i⟩
  obtain ⟨x, hx, huniq⟩ := product_normalized_coefficients X n y
  refine ⟨x, fun i => Subtype.ext ((hp i.as n x).trans (hx i.as)), ?_⟩
  intro z hz
  exact huniq z (fun i => (hp i n z).symm.trans (congrArg Subtype.val (hz ⟨i⟩)))

/-- Paper: Theorem I.3.2.1.4, p. 84. Taking the unique cochain maps
specified in Lemma I.1.6.4.2 gives a limiting fan on the normalized complexes. -/
theorem normalize_product_projections :
    Nonempty (IsLimit (Fan.mk (f := fun i => Affine.normalize (X i))
      (Affine.normalize (∏ᶜ X)) (fun i => (exists_normalizeMap (Pi.π X i)).exists.choose))) :=
  normalize_product_isLimit X _ (fun i => (exists_normalizeMap (Pi.π X i)).exists.choose_spec)

/-- Paper: Theorem I.3.2.1.4, p. 84. For a single family it suffices
to identify the action of normalization on just its projections. -/
theorem normalization_preservesProduct
    (hπ : ∀ i n (x : normalizedTerm (∏ᶜ X) n),
      ((normalizeMap (Pi.π X i)).f n x).val = (Pi.π X i).app ⦋n⦌ x.val) :
    PreservesLimit (Discrete.functor X) normalization := by
  apply preservesLimit_of_preserves_limit_cone (productIsProduct X)
  apply (Fan.isLimitMapConeEquiv normalization X _).invFun
  exact (normalize_product_isLimit X (fun i => normalizeMap (Pi.π X i)) hπ).some

/-- Paper: Theorem I.3.2.1.4, p. 84. For the functor used in §I.1.6.4 only the
coefficient formula on product projections is needed. -/
theorem normalization_preservesProducts (I : Type)
    (hπ : ∀ (Y : I → CosAlg) (i : I) (n : ℕ) (x : normalizedTerm (∏ᶜ Y) n),
      ((normalizeMap (Pi.π Y i)).f n x).val = (Pi.π Y i).app ⦋n⦌ x.val) :
    PreservesLimitsOfShape (Discrete I) normalization := by
  have : ∀ Y : I → CosAlg, PreservesLimit (Discrete.functor Y) normalization :=
    fun Y => normalization_preservesProduct Y (hπ Y)
  exact preservesLimitsOfShape_of_discrete _

end NormalizedProducts

section HomologyProducts

/-- Extension by zero preserves products. In a degree in the image it
is evaluation, and outside the image it is the zero functor. -/
private theorem extend_preservesProducts (I : Type) :
    PreservesLimitsOfShape (Discrete I)
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro n
  by_cases h : ∃ i, ComplexShape.embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := h
    exact preservesLimitsOfShape_of_natIso
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat Sh) hi).symm
  · apply Functor.preservesLimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    exact fun K => K.isZero_extend_X _ n (fun i hi => h ⟨i, hi⟩)

variable {M : DiscreteModel} (T : Totalization M)

/-- Paper: Theorem I.3.2.1.4, p. 84. Applying homology to both legs of
the comparison in the Taylor model of Theorem I.1.6.4.3 identifies the functors, including
their actions on every projection. -/
theorem Totalization.homologyComparison (n : ℤ) :
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℤ) n
    Nonempty (T.total ⋙ underlying ⋙ H ≅
      normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ H) := by
  intro H
  obtain ⟨W, l, r, hl, hr⟩ := T.comparison
  have il : ∀ D, IsIso ((Functor.whiskerRight l H).app D) := fun D =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hl D) n)
  have ir : ∀ D, IsIso ((Functor.whiskerRight r H).app D) := fun D =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hr D) n)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight l H)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight r H)
  exact ⟨asIso (Functor.whiskerRight l H) ≪≫ (asIso (Functor.whiskerRight r H)).symm⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. The homology of totalization preserves
each discrete limit that normalization preserves. -/
theorem Totalization.homology_preservesProduct {I : Type} (F : Discrete I ⥤ CosAlg)
    [PreservesLimit F normalization] (n : ℤ) :
    PreservesLimit F (T.total ⋙ underlying ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℤ) n) := by
  have := extend_preservesProducts I
  have := Stacks.DerivedProducts.preservesLimitsOfShape_homologyFunctor
    (A := ModuleCat.{0} Sh) (I := I) n
  exact preservesLimit_of_natIso F (T.homologyComparison n).some.symm

/-- Paper: Theorem I.3.2.1.4, p. 84. Exactness of arbitrary module products
transfers preservation of products from normalization to the homology
of totalization in every integer degree. -/
theorem Totalization.homology_preservesProducts (I : Type)
    [PreservesLimitsOfShape (Discrete I) normalization] (n : ℤ) :
    PreservesLimitsOfShape (Discrete I) (T.total ⋙ underlying ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℤ) n) where
  preservesLimit {F} := T.homology_preservesProduct F n

end HomologyProducts

section ProductLifts

variable {I : Type}

/-- Paper: Theorem I.3.2.1.4, p. 84. For any cone of algebras inducing
products on all homology modules, its canonical lift to the strict
product is a weak equivalence if the underlying complex functor
preserves that product. -/
theorem weakEquivalences_limit_lift_of_homology {D : Discrete I ⥤ IAlgebra}
    [HasLimit D] [PreservesLimit D underlying] (c : Cone D)
    (hc : ∀ n : ℤ, Nonempty (IsLimit ((underlying ⋙
      HomologicalComplex.homologyFunctor (ModuleCat Sh) (ComplexShape.up ℤ) n).mapCone c))) :
    weakEquivalences (limit.lift D c) := by
  change QuasiIso (underlying.map (limit.lift D c))
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := Stacks.DerivedProducts.preservesLimitsOfShape_homologyFunctor
    (A := ModuleCat.{0} Sh) (I := I) n
  let F := underlying ⋙ HomologicalComplex.homologyFunctor (ModuleCat Sh) (ComplexShape.up ℤ) n
  have h := isLimitOfPreserves F (limit.isLimit D)
  have he : F.map (limit.lift D c) = h.lift (F.mapCone c) := by
    refine h.uniq (F.mapCone c) (F.map (limit.lift D c)) ?_
    intro j
    rw [Functor.mapCone_π_app, ← F.map_comp, limit.cone_π, limit.lift_π, Functor.mapCone_π_app]
  change IsIso (F.map (limit.lift D c))
  rw [he]
  exact h.nonempty_isLimit_iff_isIso_lift.mp (hc n)

variable {M : DiscreteModel} (T : Totalization M)

/-- Paper: Theorem I.3.2.1.4, p. 84. The lift of the totalization of any
limiting cone on a discrete family to the strict algebra product is a
weak equivalence when that product exists and is preserved. -/
theorem Totalization.weakEquivalences_mapCone_lift {F : Discrete I ⥤ CosAlg}
    [PreservesLimit F normalization]
    [HasLimit (F ⋙ T.total)] [PreservesLimit (F ⋙ T.total) underlying]
    {c : Cone F} (hc : IsLimit c) :
    weakEquivalences (limit.lift (F ⋙ T.total) (T.total.mapCone c)) := by
  apply weakEquivalences_limit_lift_of_homology
  intro n
  have := T.homology_preservesProduct F n
  exact ⟨isLimitOfPreserves (T.total ⋙ underlying ⋙
    HomologicalComplex.homologyFunctor (ModuleCat Sh) (ComplexShape.up ℤ) n) hc⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. With the family indexed as in the
disjoint union, the lift uses precisely the totalized projections. -/
theorem Totalization.weakEquivalences_product_lift (X : I → CosAlg)
    [PreservesLimit (Discrete.functor X) normalization]
    [HasProductsOfShape I IAlgebra] [PreservesLimitsOfShape (Discrete I) underlying] :
    let D := Discrete.functor (fun i => T.total.obj (X i))
    let A := T.total.obj (∏ᶜ X)
    let π : (Functor.const (Discrete I)).obj A ⟶ D :=
      Discrete.natTrans (fun i => T.total.map (Pi.π X i.as))
    weakEquivalences (limit.lift D (Cone.mk A π)) := by
  intro D A π
  apply weakEquivalences_limit_lift_of_homology
  intro n
  let F := underlying ⋙ HomologicalComplex.homologyFunctor (ModuleCat Sh) (ComplexShape.up ℤ) n
  have := T.homology_preservesProduct (Discrete.functor X) n
  exact ⟨(Fan.isLimitMapConeEquiv F (fun i => T.total.obj (X i)) (Cone.mk A π)).invFun
    (isLimitOfHasProductOfPreservesLimit (T.total ⋙ F) X)⟩

end ProductLifts

end Masullo.ADII.Higher
