module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Derived
public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. For a family of test maps, take the
submodule of sections restricting to zero on every member. On injective
diagrams this gives the first term of the short exact sequence for the
matching augmentation. We can thus apply the regular generator triangle
to a single linear functor, retaining all the intersection maps. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard charts simplex_add
universe u
local notation "Δ" => SimplexCategory
open ComplexShape (embeddingUpNat)

variable {A : Type u} [CommRing A]

section
variable {C : Type (u+1)} [Category.{u} C] {x : C} {ι : Type u}
    {y : ι → C} (a : ∀ i, x ⟶ y i)

private def sections (A : Type u) [CommRing A] : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (LinearMap.ker (matchingRestriction a M).hom)
  map {M L} φ := ModuleCat.ofHom
    { toFun z := ⟨φ.app x z.val, by
        apply Subtype.ext
        funext i
        have h : M.map (a i) z.val = 0 :=
          congrFun (congrArg Subtype.val (show matchingRestriction a M z.val = 0 from z.property)) i
        change (φ.app x ≫ L.map (a i)) z.val = 0
        rw [← φ.naturality, ModuleCat.comp_apply, h, map_zero]⟩
      map_add' s t := Subtype.ext (map_add (φ.app x).hom _ _)
      map_smul' r s := Subtype.ext (map_smul (φ.app x).hom _ _) }
  map_id _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => Subtype.ext rfl
  map_comp _ _ := rfl

private instance sections_add : (sections a A).Additive := ⟨by intros; rfl⟩
private instance sections_linear : (sections a A).Linear A := ⟨by intros; rfl⟩

private theorem simplex_linear : (simplexLimit C A).Linear A := by
  constructor
  intro M L f r
  apply NatTrans.ext
  funext t
  apply limit.hom_ext
  intro i
  change limMap (r • f.app t) ≫ _ = (r • limMap (f.app t)) ≫ _
  rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]

variable (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)

private def incl : ((sections a A).mapHomologicalComplex _).obj K ⟶ K.asFunctor.obj x where
  f n := ModuleCat.ofHom (LinearMap.ker (matchingRestriction a (K.X n)).hom).subtype
  comm' _ _ _ := rfl

private theorem incl_zero : incl a K ≫ matchingAugmentation a K = 0 := by
  ext1 n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun z => z.property

private theorem sections_exact (hK : ∀ n, Injective (K.X n)) :
    (ShortComplex.mk _ _ (incl_zero a K)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr
    (fun _ _ h => Subtype.ext h)) (matchingRestriction_epi a (K.X n))
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun z hz => ⟨⟨z, hz⟩, rfl⟩

-- Exactness of extension by zero, as for the two-piece sequence.
/-- Extension by zero preserves short exact sequences of cochain complexes. -/
public theorem extend_exact {D : Type*} [Category* D] [Abelian D]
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

private theorem zero_iff {B : Type u} [CommRing B]
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.CommShift ℤ] [R.IsTriangulated] (hK : ∀ n, Injective (K.X n)) :
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙ R
    IsZero (F.obj (((sections a A).mapHomologicalComplex _).obj K)) ↔
      IsIso (F.map (matchingAugmentation a K)) :=
  Pretriangulated.Triangle.isZero₁_iff_isIso₂ _
    (R.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished
      (extend_exact (sections_exact a K hK))))

end

variable {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- The PD cochains on all tests, computed from a simultaneous resolution. -/
@[expose] public def pdTotals (J : InjectiveResolution (special g)) :
    CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ :=
  ((simplexLimit (SmoothChart g) A).mapHomologicalComplex _).obj J.cocomplex

/-- These terms are injective on the whole chart category, so the
two-piece matching complex computes the homotopy pullback. -/
public theorem pdTotals_terms (J : InjectiveResolution (special g)) (n : ℕ) :
    Injective ((pdTotals J).X n) :=
  simplex_injective _ (J.injective n)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For any family of maps on a test,
the actual matching augmentation becomes invertible under derived
reduction exactly when the PD augmentation is a quasi-isomorphism.
Derived completeness is used for the forward implication. -/
public theorem reduced_matching_iff_pd (T : SmoothSite g N) (hc : G.IsICrystalline)
    (J : InjectiveResolution (special g)) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) {x : SmoothChart g} {ι : Type u}
      {y : ι → SmoothChart g} (a : ∀ i, x ⟶ y i),
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙
      derivedReduction G
    IsIso (F.map (matchingAugmentation a (totals T I))) ↔
      QuasiIso (matchingAugmentation a (pdTotals J)) := by
  let := T.category
  intro z O I x ι y a F
  obtain ⟨P, ⟨e⟩⟩ := totals_iso T I
  have := simplex_linear (C := SmoothChart g) (A := A)
  let L := simplexLimit (SmoothChart g) A ⋙ sections a A
  have h := transfer_zero T hc L P J
  let Q := embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q
  let d := ((sections a A).mapHomologicalComplex _ ⋙ Q).mapIso e
  have hpd := (zero_iff a (pdTotals J) (𝟭 _) (pdTotals_terms J)).trans
    (isIso_chartQ_map_iff _)
  constructor
  · intro hr
    have hq := quasiIso_of_reduction N _ (totals_complete T I x) (matching_complete T I a) hr
    have hz := (zero_iff a (totals T I) (𝟭 _) (totals_terms T I)).mpr
      ((isIso_chartQ_map_iff _).mpr hq)
    exact hpd.mp (h.1 (hz.of_iso d.symm))
  · intro hp
    let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk G.I)
    exact (zero_iff a (totals T I) D.functor (totals_terms T I)).mp
      ((h.2 (hpd.mpr hp)).of_iso (D.functor.mapIso d))

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Transfer of excision on the given
intersection square, including an empty intersection. It suffices to
work with ordinary kernels of the resolved PD diagram. -/
public theorem reduced_excision_iff_pd (T : SmoothSite g N) (hc : G.IsICrystalline)
    (J : InjectiveResolution (special g)) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) {x y z w : SmoothChart g}
      {a : x ⟶ y} {b : x ⟶ z} [Epi a] [Epi b] {p : y ⟶ w} {q : z ⟶ w}
      (sq : IsPushout a b p q),
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙
      derivedReduction G
    IsIso (F.map (testKernelMap (totals T I) sq)) ↔
      QuasiIso (testKernelMap (pdTotals J) sq) := by
  let := T.category
  intro Z O I x y z w a b ha hb p q sq F
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  exact (isIso_testPair_iff (totals T I) sq (totals_terms T I) D.functor).symm.trans
    ((reduced_matching_iff_pd T hc J I (testPair a b)).trans
      (quasiIso_testPair_iff (pdTotals J) sq (pdTotals_terms J)))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
