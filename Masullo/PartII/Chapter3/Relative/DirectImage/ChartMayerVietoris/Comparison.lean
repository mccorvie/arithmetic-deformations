module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris.Sequence
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Comparison on adjoining one piece,
including comparison after a triangulated functor such as derived
extension of scalars. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
attribute [local instance] HasDerivedCategory.standard

section Exact

private theorem map_biprod_iso {D E : Type*} [Category* D] [Category* E]
    [Preadditive D] [Preadditive E] (F : D ⥤ E) [F.Additive]
    {X Y X' Y' : D} [HasBinaryBiproduct X Y] [HasBinaryBiproduct X' Y']
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : IsIso (F.map f)) (hg : IsIso (F.map g)) :
    IsIso (F.map (biprod.map f g)) := by
  refine ⟨⟨F.map biprod.fst ≫ inv (F.map f) ≫ F.map biprod.inl +
    F.map biprod.snd ≫ inv (F.map g) ≫ F.map biprod.inr, ?_, ?_⟩⟩
  · rw [Preadditive.comp_add, ← F.map_comp_assoc, ← F.map_comp_assoc, biprod.map_fst,
      biprod.map_snd, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, ← F.map_comp,
      ← F.map_add, biprod.total, F.map_id]
  · simp only [Preadditive.add_comp, Category.assoc, ← F.map_comp, biprod.inl_map,
      biprod.inr_map]
    rw [F.map_comp, F.map_comp, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc,
      ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]

open ComplexShape (embeddingUpNat)

-- Extension by zero is exact, including at every negative degree.
private theorem extend_exact {D : Type*} [Category* D] [Abelian D]
    {S : ShortComplex (CochainComplex D ℕ)} (hS : S.ShortExact) :
    (S.map (embeddingUpNat.extendFunctor D)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  by_cases hn : ∃ i, embeddingUpNat.f i = n
  · obtain ⟨i, e⟩ := hn
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (S.X₁.extendXIso embeddingUpNat e).symm (S.X₂.extendXIso embeddingUpNat e).symm
      (S.X₃.extendXIso embeddingUpNat e).symm ?_ ?_)
        ((shortExact_iff_degreewise_shortExact S).mp hS i)
    · exact ((embeddingUpNat.extendFunctorCompEvalIso D e).inv.naturality S.f).symm
    · exact ((embeddingUpNat.extendFunctorCompEvalIso D e).inv.naturality S.g).symm
  · have hz (X : CochainComplex D ℕ) := X.isZero_extend_X embeddingUpNat n (fun i hi => hn ⟨i, hi⟩)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂))
      ⟨fun _ _ _ => (hz S.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz S.X₃).eq_of_src _ _⟩

private theorem compare_first {A B : Type u} [CommRing A] [CommRing B]
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.CommShift ℤ] [R.IsTriangulated]
    {S T : ShortComplex (CochainComplex (ModuleCat.{u} A) ℕ)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙ R
    IsIso (F.map φ.τ₃) → (IsIso (F.map φ.τ₂) ↔ IsIso (F.map φ.τ₁)) := by
  intro F h₃
  let m := (embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapShortComplex.map φ
  let f := R.mapTriangle.map
    (DerivedCategory.triangleOfSES.map (extend_exact hS) (extend_exact hT) m)
  have hs := R.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished (extend_exact hS))
  have ht := R.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished (extend_exact hT))
  exact ⟨fun h₂ => Pretriangulated.isIso₁_of_isIso₂₃ f hs ht h₂ h₃,
    fun h₁ => Pretriangulated.isIso₂_of_isIso₁₃ f hs ht h₁ h₃⟩

/-- Compare a complex to a pullback by comparing kernels over the
common base. Since `f` is epi and factors through `s`, both `f` and `s`
are epi. The pullback identifies the kernel of `s` with that of `q`. -/
public theorem isIso_toPullback_iff_kernelMap {A B : Type u} [CommRing A] [CommRing B]
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.CommShift ℤ] [R.IsTriangulated]
    {X Y Z T U : CochainComplex (ModuleCat.{u} A) ℕ}
    {s : U ⟶ Y} {t : U ⟶ Z} {p : Y ⟶ T} {q : Z ⟶ T} (sq : IsPullback s t p q)
    (m : X ⟶ U) (f : X ⟶ Y) (g : X ⟶ Z) [Epi f]
    (h₁ : m ≫ s = f) (h₂ : m ≫ t = g) (h : f ≫ p = g ≫ q) :
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙ R
    IsIso (F.map m) ↔ IsIso (F.map (kernel.map f q g p h)) := by
  intro F
  have hs := epi_of_epi_fac h₁
  have hX : (ShortComplex.kernelSequence f).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact f, epi_g := inferInstanceAs (Epi f) }
  have hU : (ShortComplex.kernelSequence s).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact s, epi_g := hs }
  let k := kernel.map f s m (𝟙 Y) ((Category.comp_id f).trans h₁.symm)
  let φ : ShortComplex.kernelSequence f ⟶ ShortComplex.kernelSequence s :=
    { τ₁ := k
      τ₂ := m
      τ₃ := 𝟙 Y
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := h₁.trans (Category.comp_id f).symm }
  let l := kernel.map s q t p sq.w
  have : IsIso l := isIso_kernel_map_of_isPullback sq
  have e : kernel.map f q g p h = k ≫ l := by
    apply (cancel_mono (kernel.ι q)).mp
    dsimp only [k, l, kernel.map]
    rw [Category.assoc, kernel.lift_ι, kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc, h₂]
  rw [e, F.map_comp, isIso_comp_right_iff]
  exact compare_first R φ hX hU (F.map_isIso (𝟙 Y))

end Exact

variable {A B : Type u} [CommRing A] [CommRing B] {C : Type (u+1)} [Category.{u} C]
    {x : C} {ι : Type u} {y : ι → C} (a : (i : ι) → x ⟶ y i)
    {z : C} (b : x ⟶ z) {w : ι → C} (p : (i : ι) → y i ⟶ w i) (q : (i : ι) → z ⟶ w i)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}

section Compare

/-- The realization of a map of nonnegative cochains in the derived
category detects quasi-isomorphisms. -/
public theorem isIso_chartQ_map_iff {X Y : CochainComplex (ModuleCat.{u} A) ℕ} (f : X ⟶ Y) :
    IsIso ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q).map f) ↔ QuasiIso f :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap f ComplexShape.embeddingUpNat)).trans
    (quasiIso_extendMap_iff f ComplexShape.embeddingUpNat)

/-- Given comparison on the base and on matching complexes, either
augmentation is inverted precisely when the other is. -/
public theorem matchingAugmentation_iff_of_comparison (φ : K ⟶ L)
    {D : Type*} [Category* D] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ D)
    (hx : IsIso (F.map (testMap φ x))) (hm : IsIso (F.map (matchingComplexMap a φ))) :
    IsIso (F.map (matchingAugmentation a K)) ↔ IsIso (F.map (matchingAugmentation a L)) := by
  rw [← isIso_comp_right_iff _ (F.map (matchingComplexMap a φ)), ← F.map_comp,
    matchingAugmentation_naturality, F.map_comp, isIso_comp_left_iff]

/-- Mayer–Vietoris comparison after applying a triangulated functor
to the derived category. The hypotheses on the old family and its
intersections are comparisons on matching complexes, with no assumption
that either family covers the test on which it is defined. -/
public theorem isIso_matchingComplexMap_addPiece [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated] :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    IsIso (F.map (matchingComplexMap a φ)) → IsIso (F.map (testMap φ z)) →
    IsIso (F.map (matchingComplexMap q φ)) →
    IsIso (F.map (matchingComplexMap (addPiece a b) φ)) := by
  intro F ha hz hq
  exact (compare_first R (matchingMayerVietorisMap a b p q sq φ)
    (matchingMayerVietoris_shortExact a b p q sq K hK)
    (matchingMayerVietoris_shortExact a b p q sq L hL)
    hq).mp (map_biprod_iso F _ _ ha hz)

/-- Quasi-isomorphisms on the old matching complex, the new test and
the matching complex of intersections give a quasi-isomorphism on the
enlarged matching complex. -/
public theorem quasiIso_matchingComplexMap_addPiece [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (ha : QuasiIso (matchingComplexMap a φ)) (hz : QuasiIso (testMap φ z))
    (hq : QuasiIso (matchingComplexMap q φ)) :
    QuasiIso (matchingComplexMap (addPiece a b) φ) := by
  let R := 𝟭 (DerivedCategory (ModuleCat.{u} A))
  apply (isIso_chartQ_map_iff _).mp
  exact isIso_matchingComplexMap_addPiece a b p q sq φ hK hL R
    ((isIso_chartQ_map_iff _).mpr ha) ((isIso_chartQ_map_iff _).mpr hz)
    ((isIso_chartQ_map_iff _).mpr hq)

end Compare

/-- Descent for the enlarged family is equivalent to comparison of
sections vanishing on the old pieces with sections on the extra test
vanishing on the intersections. The kernels are taken before applying
the triangulated functor. -/
public theorem isIso_matchingAugmentation_iff_kernelMap [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.CommShift ℤ] [R.IsTriangulated] :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    IsIso (F.map (matchingAugmentation (addPiece a b) K)) ↔
      IsIso (F.map (kernel.map (matchingAugmentation a K) (matchingAugmentation q K)
        (K.asFunctor.map b) (matchingOverlap a b p q sq K)
        (matchingOverlap_augmentation a b p q sq K))) := by
  have : Epi (matchingAugmentation a K) :=
    epi_of_epi_f _ (fun n => matchingRestriction_epi a (K.X n))
  exact isIso_toPullback_iff_kernelMap R (matchingPullback a b p q sq K)
    (matchingAugmentation (addPiece a b) K) (matchingAugmentation a K) (K.asFunctor.map b) rfl rfl
    (matchingOverlap_augmentation a b p q sq K)

section Overlap

-- Replace the bottom arrow of a pullback square by the identity.
private def toGraph {D : Type*} [Category* D] [Abelian D]
    {X Y Z T : D} {s : X ⟶ Y} {t : X ⟶ Z} {f : Y ⟶ T} {g : Z ⟶ T}
    (h : CommSq s t f g) : h.shortComplex' ⟶ (IsPullback.id_horiz f).shortComplex' where
  τ₁ := s
  τ₂ := biprod.map (𝟙 Y) g
  τ₃ := 𝟙 T
  comm₁₂ := by
    dsimp only [CommSq.shortComplex'_f]
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc]
    · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc, h.w]
  comm₂₃ := by
    dsimp only [CommSq.shortComplex'_g]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
        Category.id_comp]
      exact (Category.comp_id f).symm
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        Preadditive.comp_neg, Category.comp_id]
      exact (Category.comp_id (-g)).symm

/-- If the intersections give descent on the new test after applying
`R`, the new piece can be removed when checking descent at the base. -/
public theorem isIso_matchingAugmentation_addPiece_iff [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated] :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    IsIso (F.map (matchingAugmentation q K)) →
    (IsIso (F.map (matchingAugmentation (addPiece a b) K)) ↔
      IsIso (F.map (matchingAugmentation a K))) := by
  intro F hq
  have ho : IsIso (F.map (matchingOld a b K)) :=
    (compare_first R (toGraph (matchingPullback a b p q sq K).toCommSq)
      (matchingMayerVietoris_shortExact a b p q sq K hK)
      (shortExact_of_pullback_epi (IsPullback.id_horiz (matchingOverlap a b p q sq K)))
      (F.map_isIso (𝟙 _))).mp (map_biprod_iso F (𝟙 _) _ (by infer_instance) hq)
  have e : matchingAugmentation (addPiece a b) K ≫ matchingOld a b K =
      matchingAugmentation a K := rfl
  rw [← isIso_comp_right_iff _ (F.map (matchingOld a b K)), ← F.map_comp, e]

/-- The unreduced descent criterion for removing a piece. -/
public theorem quasiIso_matchingAugmentation_addPiece_iff [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (hq : QuasiIso (matchingAugmentation q K)) :
    QuasiIso (matchingAugmentation (addPiece a b) K) ↔ QuasiIso (matchingAugmentation a K) := by
  let R := 𝟭 (DerivedCategory (ModuleCat.{u} A))
  exact (isIso_chartQ_map_iff _).symm.trans
    ((isIso_matchingAugmentation_addPiece_iff a b p q sq K hK R
      ((isIso_chartQ_map_iff _).mpr hq)).trans (isIso_chartQ_map_iff _))

end Overlap

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
