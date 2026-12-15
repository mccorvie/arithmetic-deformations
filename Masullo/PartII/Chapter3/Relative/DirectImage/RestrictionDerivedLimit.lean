module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedResolution
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedNakayama
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedComplete
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Comparison on limits, with the given cone maps. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section
variable {A : Type u} [CommRing A] {C : Type u} [SmallCategory C]
    {D : Type (u+1)} [Category.{u} D] {Q : GrothendieckTopology D} (H : C ⥤ D)
    [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    {X : Sheaf Q (ModuleCat.{u} A)} (I : InjectiveResolution X)
    (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)

/-- Restriction of the given cones to the subcategory, before changing
resolutions. Each component is the universal map from the restricted cone. -/
@[expose] public def restrictionLimit
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) :
    let U := sheafToPresheaf Q (ModuleCat.{u} A) ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H.op
    K ⟶ (lim.mapHomologicalComplex _).obj ((U.mapHomologicalComplex _).obj I.cocomplex) := by
  intro U
  let c (n : ℕ) : Cone (H.op ⋙ (I.cocomplex.X n).obj) :=
    ⟨K.X n, Functor.whiskerLeft H.op (η n)⟩
  refine ⟨fun n => limit.lift _ (c n), ?_⟩
  intro n m _
  apply limit.hom_ext
  intro w
  change (limit.lift _ (c n) ≫ limMap (Functor.whiskerLeft H.op (I.cocomplex.d n m).hom)) ≫
    limit.π _ w = (K.d n m ≫ limit.lift _ (c m)) ≫ limit.π _ w
  erw [Category.assoc, limMap_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
  exact (NatTrans.congr_app (hd n m) (H.op.obj w)).symm

/-- The components of the map to the restricted limit are the specified legs. -/
public theorem restrictionLimit_π
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
    (n : ℕ) (w : Cᵒᵖ) :
    (restrictionLimit H I K η hd).f n ≫ limit.π (H.op ⋙ (I.cocomplex.X n).obj) w =
      (η n).app (H.op.obj w) := by
  dsimp only [restrictionLimit]
  rw [limit.lift_π]
  rfl

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

variable [Smooth g] {D : Type (u+1)} [Category.{u} D] {Q : GrothendieckTopology D}
    (H : PrismaticOpen N g ⥤ D)
    [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    [HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A))]
    {X : Sheaf Q (ModuleCat.{u} A)} (I : InjectiveResolution X)
    (J : InjectiveResolution (PrismaticOpen.structureModules g N))
    (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
    (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)
    (hrd : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
      r n ≫ (J.cocomplex.d n m).hom)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The specified map on sections factors
through restriction of the original limiting cones. The second factor
is a homotopy equivalence, even before applying derived reduction. -/
public theorem restriction_factor
    (hr : HomologicalComplex.homotopyEquivalences _ _ (restrictionCochainMap H I J r hrd)) :
    let π := (PrismaticOpen.toOpens g N).op
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∀ q : K ⟶ L,
      (∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
        q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
          (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s)) →
      ∃ b : _ ⟶ L, HomologicalComplex.homotopyEquivalences _ _ b ∧
        q = restrictionLimit H I K η hd ≫ b := by
  intro π F L q hq
  obtain ⟨e, he⟩ := top_sections_iso g N J.cocomplex
  let R := lim (J := (PrismaticOpen N g)ᵒᵖ) (C := ModuleCat.{u} A)
  have : R.Additive := R.additive_of_preserves_binary_products
  let b := (R.mapHomologicalComplex _).map (restrictionCochainMap H I J r hrd)
  have hb : HomologicalComplex.homotopyEquivalences _ _ b :=
    R.homotopyEquivalences_mapHomologicalComplex_map _ hr
  have eq : q ≫ e.hom = restrictionLimit H I K η hd ≫ b := by
    ext1 n
    apply limit.hom_ext
    rintro ⟨s⟩
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc]
    change q.f n ≫ e.hom.f n ≫ limit.π (J.cocomplex.X n).obj (op s) =
      (restrictionLimit H I K η hd).f n ≫ limMap (r n) ≫ limit.π _ (op s)
    rw [he, limMap_π, ← Category.assoc ((restrictionLimit H I K η hd).f n)]
    exact (hq n s).trans
      (congrArg (fun f => f ≫ (r n).app (op s)) (restrictionLimit_π H I K η hd n (op s)).symm)
  refine ⟨b ≫ e.inv, (HomologicalComplex.homotopyEquivalences _ _).comp_mem _ _ hb
    (.of_isIso _), ?_⟩
  rw [← Category.assoc, ← eq, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- When the restricted cone is already limiting, the actual map on
sections is a homotopy equivalence. -/
public theorem restriction_homotopy [IsIso (restrictionLimit H I K η hd)]
    (hr : HomologicalComplex.homotopyEquivalences _ _ (restrictionCochainMap H I J r hrd)) :
    let π := (PrismaticOpen.toOpens g N).op
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∀ q : K ⟶ L,
      (∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
        q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
          (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s)) →
      HomologicalComplex.homotopyEquivalences _ _ q := by
  intro π F L q hq
  obtain ⟨b, hb, he⟩ := restriction_factor H I J K η hd r hrd hr q hq
  rw [he]
  exact (HomologicalComplex.homotopyEquivalences _ _).comp_mem _ _ (.of_isIso _) hb

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Once both sides are derived complete, the
specified comparison is a quasi-isomorphism exactly when the map restricting
the original cones alone is invertible after derived reduction. -/
public theorem restriction_iff_reduced_limit
    (hc : IsDerivedComplete G.I (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)))
    (hr : HomologicalComplex.homotopyEquivalences _ _ (restrictionCochainMap H I J r hrd)) :
    let π := (PrismaticOpen.toOpens g N).op
    let F := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∀ q : K ⟶ L,
      (∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
        q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
          (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s)) →
      (QuasiIso q ↔ IsIso ((derivedReduction G).map (DerivedCategory.Q.map
        (HomologicalComplex.extendMap (restrictionLimit H I K η hd) ComplexShape.embeddingUpNat)))) := by
  intro π F L q hq
  obtain ⟨b, hb, he⟩ := restriction_factor H I J K η hd r hrd hr q hq
  have hb' := homotopyEquivalences_le_quasiIso _ _ _ hb
  have h : QuasiIso (HomologicalComplex.extendMap b ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hb'
  let D := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
  have : IsIso (D.map b) := (derivedReduction G).map_isIso
    (DerivedCategory.Q.map (HomologicalComplex.extendMap b ComplexShape.embeddingUpNat))
  have e : IsIso (D.map q) ↔ IsIso (D.map (restrictionLimit H I K η hd)) := by
    rw [he, D.map_comp, isIso_comp_right_iff]
  refine Iff.trans ?_ e
  constructor
  · intro h
    have := (HomologicalComplex.quasiIso_extendMap_iff q ComplexShape.embeddingUpNat).mpr h
    exact (derivedReduction G).map_isIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap q ComplexShape.embeddingUpNat))
  · exact quasiIso_of_reduction N q hc (small_complete g N J)

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests
