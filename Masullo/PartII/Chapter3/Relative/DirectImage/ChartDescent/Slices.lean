module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedReindex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Adjunction.Evaluation
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.LeftKanExtensionExactness
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Limits over the tests lying in each
member of a basis. The incidence categories need only have filtered
connected components. In particular this works for affine opens even
when the target has no separation hypothesis. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits
universe u

section

variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C]
    [EssentiallySmall.{u} C]

/-- The shape of a slice cut out by a property of tests admits module limits. -/
public theorem sliceLimits (P : ObjectProperty C) :
    HasLimitsOfShape P.FullSubcategory (ModuleCat.{u} A) := by
  have : EssentiallySmall.{u} P.FullSubcategory := essentiallySmall_of_fully_faithful P.ι
  exact hasLimitsOfShape_of_essentiallySmall.{u} _ _

attribute [local instance] sliceLimits

private theorem exact_of_spans (J : Type (u+1)) [Category.{u} J] [EssentiallySmall.{u} J]
    [HasColimitsOfShape J (ModuleCat.{u} A)]
    (hs : ∀ ⦃x y z : J⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : J) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hp : ∀ ⦃x y : J⦄ (a b : x ⟶ y), ∃ (z : J) (c : y ⟶ z), a ≫ c = b ≫ c) :
    HasExactColimitsOfShape J (ModuleCat.{u} A) := by
  let e := equivSmallModel.{u} J
  have : HasExactColimitsOfShape (SmallModel.{u} J) (ModuleCat.{u} A) :=
    hasExactColimitsOfShape_of_isPseudofiltered (hasSpanCocone_of_equivalence e hs)
      (hasCoequalizingHom_of_equivalence e hp)
  exact HasExactColimitsOfShape.of_domain_equivalence _ e.symm

/-- Restriction of an injective diagram to a full subcategory is injective
if the factorization categories have filtered components. -/
public theorem slice_injective (P : ObjectProperty C) (M : C ⥤ ModuleCat.{u} A) [Injective M]
    (hs : ∀ {x y z w : C}, P x → P y → P z → ∀ (a : x ⟶ y) (b : x ⟶ z)
      (i : y ⟶ w) (j : z ⟶ w), a ≫ i = b ≫ j →
      ∃ (t : C) (_ : P t) (c : y ⟶ t) (d : z ⟶ t) (e : t ⟶ w),
        a ≫ c = b ≫ d ∧ c ≫ e = i ∧ d ≫ e = j)
    (hp : ∀ {x y w : C}, P x → P y → ∀ (a b : x ⟶ y) (i : y ⟶ w), a ≫ i = b ≫ i →
      ∃ (t : C) (_ : P t) (c : y ⟶ t) (e : t ⟶ w), a ≫ c = b ≫ c ∧ c ≫ e = i) :
    Injective (P.ι ⋙ M) := by
  let E := ModuleCat.{u} A
  have : EssentiallySmall.{u} P.FullSubcategory := essentiallySmall_of_fully_faithful P.ι
  have hlw (w : C) : HasColimitsOfShape (CostructuredArrow P.ι w) E :=
    hasColimitsOfShape_of_essentiallySmall.{u} _ _
  have he (w : C) : HasExactColimitsOfShape (CostructuredArrow P.ι w) E := by
    apply exact_of_spans
    · intro x y z a b
      obtain ⟨t, ht, c, d, e, hab, hc, hd⟩ := hs x.left.property y.left.property z.left.property
        a.left.hom b.left.hom y.hom z.hom ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
      refine ⟨CostructuredArrow.mk (S := P.ι) (Y := (⟨t, ht⟩ : P.FullSubcategory)) e,
        CostructuredArrow.homMk ⟨c⟩ hc,
        CostructuredArrow.homMk ⟨d⟩ hd, CostructuredArrow.hom_ext _ _ ?_⟩
      exact ObjectProperty.hom_ext _ hab
    · intro x y a b
      obtain ⟨t, ht, c, e, hab, hc⟩ := hp x.left.property y.left.property
        a.left.hom b.left.hom y.hom ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
      refine ⟨CostructuredArrow.mk (S := P.ι) (Y := (⟨t, ht⟩ : P.FullSubcategory)) e,
        CostructuredArrow.homMk ⟨c⟩ hc,
        CostructuredArrow.hom_ext _ _ ?_⟩
      exact ObjectProperty.hom_ext _ hab
  have hl (F : P.FullSubcategory ⥤ E) : P.ι.HasPointwiseLeftKanExtension F :=
    fun w => (hlw w).has_colimit _
  have hll (F : P.FullSubcategory ⥤ E) : P.ι.HasLeftKanExtension F := inferInstance
  have : (P.ι.lan (H := E)).PreservesMonomorphisms := by
    constructor
    intro F G f hf
    have hw (w : C) : Mono ((P.ι.lan.map f).app w) := by
      let L := P.ι.lan ⋙ (evaluation C E).obj w
      have : L.PreservesMonomorphisms :=
        Functor.PreservesMonomorphisms.of_iso (lanEvaluationIsoColimit E P.ι w).symm
      exact L.map_mono f
    exact NatTrans.mono_of_mono_app _
  exact (P.ι.lanAdjunction E).map_injective _ (show Injective M from inferInstance)

/-- The tests inside an open form a cosieve. -/
public theorem cosieve_injective (P : ObjectProperty C)
    (h : ∀ {x y : C} (_ : x ⟶ y), P x → P y)
    (M : C ⥤ ModuleCat.{u} A) [Injective M] : Injective (P.ι ⋙ M) := by
  apply slice_injective
  · intro x y z w _ hy _ a b i j he
    exact ⟨w, h i hy, i, j, 𝟙 _, he, Category.comp_id _, Category.comp_id _⟩
  · intro x y w _ hy a b i he
    exact ⟨w, h i hy, i, 𝟙 _, he, Category.comp_id _⟩

end

section
variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C]
    [EssentiallySmall.{u} C] {B : Type u} [SmallCategory B]
    (P : B → ObjectProperty C)

attribute [local instance] sliceLimits

/-- The diagram of sections on a basis, formed by taking the limit on
the full subcategory of tests contained in each basis open. -/
@[expose] public def slices (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (M : C ⥤ ModuleCat.{u} A) : B ⥤ ModuleCat.{u} A where
  obj i := limit ((P i).ι ⋙ M)
  map {i j} a := limit.pre ((P i).ι ⋙ M) (ObjectProperty.ιOfLE (r a))
  map_id i := by
    apply limit.hom_ext
    intro x
    rw [limit.pre_π, Category.id_comp]
    rfl
  map_comp a b := by
    apply limit.hom_ext
    intro x
    erw [Category.assoc, limit.pre_π, limit.pre_π, limit.pre_π]
    rfl

/-- Form the sections over the basis in each degree of a complex. -/
@[expose] public def sliceComplex (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    CochainComplex (B ⥤ ModuleCat.{u} A) ℕ where
  X n := slices P r (K.X n)
  d n m :=
    { app i := limMap (Functor.whiskerLeft (P i).ι (K.d n m))
      naturality _ _ a := (limit.map_pre (Functor.whiskerLeft _ (K.d n m))
        (ObjectProperty.ιOfLE (r a))).symm }
  shape n m h := by
    rw [K.shape n m h]
    refine NatTrans.ext (funext fun i => ?_)
    exact Functor.map_zero (lim (J := (P i).FullSubcategory)) _ _
  d_comp_d' n m l _ _ := by
    refine NatTrans.ext (funext fun i => ?_)
    let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (P i).ι ⋙ lim
    change F.map (K.d n m) ≫ F.map (K.d m l) = 0
    rw [← F.map_comp, K.d_comp_d, F.map_zero]


@[implicit_reducible] private def neighborhoods (x : C) : ObjectProperty B := fun i => P i x

private def extendBasis (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (F : B ⥤ ModuleCat.{u} A) : C ⥤ ModuleCat.{u} A where
  obj x := colimit ((neighborhoods P x).ι ⋙ F)
  map {x y} a := colimit.pre ((neighborhoods P y).ι ⋙ F) (ObjectProperty.ιOfLE
    (show neighborhoods P x ≤ neighborhoods P y from fun i => s i a))
  map_id x := by
    apply colimit.hom_ext
    intro i
    erw [colimit.ι_pre, Category.comp_id]
    rfl
  map_comp {x y z} a b := by
    exact (colimit.pre_pre ((neighborhoods P z).ι ⋙ F)
      (ObjectProperty.ιOfLE (show neighborhoods P y ≤ neighborhoods P z from fun i => s i b))
      (ObjectProperty.ιOfLE (show neighborhoods P x ≤ neighborhoods P y from fun i => s i a))).symm

private theorem ι_extend (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (F : B ⥤ ModuleCat.{u} A) {x y : C} (a : x ⟶ y) (i : (neighborhoods P x).FullSubcategory)
    {Z : ModuleCat.{u} A} (k : (extendBasis P s F).obj y ⟶ Z) :
    colimit.ι ((neighborhoods P x).ι ⋙ F) i ≫ (extendBasis P s F).map a ≫ k =
      colimit.ι ((neighborhoods P y).ι ⋙ F) ⟨i.obj, s i.obj a i.property⟩ ≫ k :=
  colimit.ι_pre_assoc ((neighborhoods P y).ι ⋙ F)
    (ObjectProperty.ιOfLE (show neighborhoods P x ≤ neighborhoods P y from fun j => s j a)) i k

private def extendBasisMap (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    {F G : B ⥤ ModuleCat.{u} A} (f : F ⟶ G) :
    extendBasis P s F ⟶ extendBasis P s G where
  app x := colimMap (Functor.whiskerLeft (neighborhoods P x).ι f)
  naturality x y a := colimit.pre_map (Functor.whiskerLeft _ f)
    (ObjectProperty.ιOfLE (show neighborhoods P x ≤ neighborhoods P y from fun i => s i a))

private def transpose (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    {F : B ⥤ ModuleCat.{u} A} {M : C ⥤ ModuleCat.{u} A}
    (k : F ⟶ slices P r M) : extendBasis P s F ⟶ M where
  app x := colimit.desc ((neighborhoods P x).ι ⋙ F)
    { pt := M.obj x
      ι :=
        { app i := k.app i.obj ≫ limit.π ((P i.obj).ι ⋙ M) ⟨x, i.property⟩
          naturality i j a := by
            change F.map a.hom ≫ k.app j.obj ≫ _ = _ ≫ 𝟙 _
            erw [← Category.assoc, k.naturality, Category.assoc, Category.comp_id]
            exact congrArg (k.app i.obj ≫ ·)
              (limit.pre_π ((P i.obj).ι ⋙ M) (ObjectProperty.ιOfLE (r a.hom)) ⟨x, j.property⟩) } }
  naturality x y a := by
    apply colimit.hom_ext
    intro i
    erw [ι_extend P s F a i, colimit.ι_desc, colimit.ι_desc_assoc]
    change k.app i.obj ≫ limit.π ((P i.obj).ι ⋙ M) ⟨y, s i.obj a i.property⟩ =
      (k.app i.obj ≫ limit.π ((P i.obj).ι ⋙ M) ⟨x, i.property⟩) ≫ M.map a
    erw [Category.assoc]
    exact congrArg (k.app i.obj ≫ ·)
      (limit.w ((P i.obj).ι ⋙ M) (show (⟨x, i.property⟩ : (P i.obj).FullSubcategory) ⟶
        ⟨y, s i.obj a i.property⟩ from ⟨a⟩)).symm

private def untranspose (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    {F : B ⥤ ModuleCat.{u} A} {M : C ⥤ ModuleCat.{u} A}
    (k : extendBasis P s F ⟶ M) : F ⟶ slices P r M where
  app i := limit.lift ((P i).ι ⋙ M)
    { pt := F.obj i
      π :=
        { app x := colimit.ι ((neighborhoods P x.obj).ι ⋙ F) ⟨i, x.property⟩ ≫ k.app x.obj
          naturality x y a := by
            change 𝟙 _ ≫ _ = (_ ≫ k.app x.obj) ≫ M.map a.hom
            erw [Category.id_comp, Category.assoc, ← k.naturality]
            exact (ι_extend P s F a.hom ⟨i, x.property⟩ (k.app y.obj)).symm } }
  naturality i j a := by
    apply limit.hom_ext
    intro x
    dsimp only [slices]
    erw [Category.assoc, limit.lift_π, Category.assoc, limit.pre_π, limit.lift_π]
    let l : (⟨i, r a x.obj x.property⟩ : (neighborhoods P x.obj).FullSubcategory) ⟶
        ⟨j, x.property⟩ := ⟨a⟩
    exact colimit.w_assoc ((neighborhoods P x.obj).ι ⋙ F) l (k.app x.obj)

/-- Injectives on the category of tests give injective diagrams on the
basis. A span of neighborhoods has a common refinement inside the
component of that span. Different components need not meet. -/
public theorem slices_injective [Quiver.IsThin B]
    (r : ∀ {i j : B} (_ : i ⟶ j), P j ≤ P i)
    (s : ∀ (i : B) {x y : C} (_ : x ⟶ y), P i x → P i y)
    (hs : ∀ (x : C) {i j k : B} (_ : i ⟶ j) (_ : i ⟶ k), P j x → P k x →
      ∃ t : B, P t x ∧ Nonempty (j ⟶ t) ∧ Nonempty (k ⟶ t))
    (M : C ⥤ ModuleCat.{u} A) [Injective M] : Injective (slices P r M) := by
  constructor
  intro F G k f hf
  have he (x : C) : HasExactColimitsOfShape (neighborhoods P x).FullSubcategory
      (ModuleCat.{u} A) := by
    apply hasExactColimitsOfShape_of_isPseudofiltered
    · intro i j l a b
      obtain ⟨t, ht, ⟨c⟩, ⟨d⟩⟩ := hs x a.hom b.hom j.property l.property
      exact ⟨⟨t, ht⟩, ⟨c⟩, ⟨d⟩, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
    · intro i j a b
      exact ⟨j, 𝟙 _, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
  have hm (x : C) : Mono ((extendBasisMap P s f).app x) := by
    let L := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (neighborhoods P x).ι ⋙ colim
    exact L.map_mono f
  have : Mono (extendBasisMap P s f) := NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := Injective.factors (transpose P r s k) (extendBasisMap P s f)
  refine ⟨untranspose P r s v, NatTrans.ext (funext fun i => ?_)⟩
  apply limit.hom_ext
  intro x
  have e := congrArg (colimit.ι ((neighborhoods P x.obj).ι ⋙ F) ⟨i, x.property⟩ ≫ ·)
    (NatTrans.congr_app hv x.obj)
  dsimp only [NatTrans.comp_app, extendBasisMap, transpose] at e
  erw [ι_colimMap_assoc, colimit.ι_desc] at e
  dsimp only [NatTrans.comp_app, untranspose]
  erw [Category.assoc, limit.lift_π, ← Category.assoc]
  exact e

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
