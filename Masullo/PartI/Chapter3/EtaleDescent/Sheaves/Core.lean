module

import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Hyperdescent
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.AffineCharts
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Imports
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Classes
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Derived
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Homology.ExtendScalars.Flat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! §I.3.2.1. The underlying complexes of sheaves on the small étale site,
derived global sections, pullbacks and specialization. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] HasDerivedCategory.standard

variable (Y : smoothSchemes.FullSubcategory)

section EtaleComplexHelper

/-- An adjunction `F ⊣ G` between categories with zero morphisms gives, for every complex `P`,
a complex `K` with a map `P ⟶ G(K)` through which every map `P ⟶ G(L)` factors uniquely:
take `K = F(P)` and the unit in each degree. -/
private theorem adj_complex {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] {ι : Type*} {c : ComplexShape ι} (P : HomologicalComplex C c) :
    ∃ (K : HomologicalComplex D c) (u : P ⟶ (G.mapHomologicalComplex c).obj K), ∀ L,
      Function.Bijective (fun f : K ⟶ L => u ≫ (G.mapHomologicalComplex c).map f) := by
  refine ⟨(F.mapHomologicalComplex c).obj P,
    { f := fun n => adj.unit.app (P.X n)
      comm' := fun i j _ => by
        simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d]
        exact (adj.unit.naturality (P.d i j)).symm }, fun L => ⟨fun f g h => ?_, fun h => ?_⟩⟩
  · ext n
    have := congrArg (fun k => k.f n) h
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at this
    apply (adj.homEquiv _ _).injective
    simpa only [Adjunction.homEquiv_unit] using this
  · refine ⟨{ f := fun n => (adj.homEquiv _ _).symm (h.f n), comm' := fun i j _ => ?_ }, ?_⟩
    · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d]
      rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
      congr 1
      exact h.comm i j
    · ext n
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
      rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

/-- Restriction of étale sheaves to the affine basis is a right adjoint: it is the
pushforward equivalence `Sheaf(Y_ét) ≌ Sheaf(Y_affét)` followed by the forgetful functor
from sheaves to presheaves on the affine étale site. -/
private theorem restrictCharts_isRightAdjoint (B : Type) [CommRing B] :
    (restrictCharts Y B).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso
    (Functor.sheafPushforwardContinuousCompSheafToPresheafIso (Scheme.AffineEtale.Spec Y.obj)
      (ModuleCat.{0} B) (Scheme.AffineEtale.topology Y.obj) Y.obj.smallEtaleTopology)

end EtaleComplexHelper

/-- Paper: Theorem I.3.2.1.4, p. 84. The associated complex of étale sheaves
has the universal property of sheafification on the affine basis. -/
theorem exists_etaleComplex {B : Type} [CommRing B]
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    let res := (restrictCharts Y B).mapHomologicalComplex upN
    ∃ (K : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
      (u : chartComplex Y F ⟶ res.obj K), ∀ L,
      Function.Bijective (fun f : K ⟶ L => u ≫ res.map f) := by
  have := restrictCharts_isRightAdjoint Y B
  exact adj_complex (Adjunction.ofIsRightAdjoint (restrictCharts Y B)) _

/-- Paper: Theorem I.3.2.1.4, p. 84. The underlying complex of sheaves on the
full small étale site. Applying this construction to the ordinary de Rham
diagram gives the integral étale de Rham complex. -/
def etaleComplex {B : Type} [CommRing B]
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :=
  (exists_etaleComplex Y F).choose

section ResolutionHelper

/-- A nonnegative cochain complex in an abelian category with enough injectives admits a
quasi-isomorphism into a nonnegative complex of injectives: extend to `ℤ`, apply Mathlib's
bounded-below injective resolution, and come back through `truncGE'`. -/
private theorem resolve_nat {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (K : CochainComplex C ℕ) :
    ∃ (I : CochainComplex C ℕ) (i : K ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n) := by
  let e := ComplexShape.embeddingUpIntGE 0
  obtain ⟨L, i, hi, hL, hL0⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let F := e.extendFunctor C
  let φ : K ⟶ HomologicalComplex.truncGE' L e := F.preimage (i ≫ HomologicalComplex.πTruncGE L e)
  have hφ : HomologicalComplex.extendMap φ e = i ≫ HomologicalComplex.πTruncGE L e :=
    F.map_preimage _
  refine ⟨HomologicalComplex.truncGE' L e, φ, ?_, fun n => ?_⟩
  · rw [← HomologicalComplex.quasiIso_extendMap_iff φ e, hφ]
    infer_instance
  · have e1 : L.X (e.f n) ≅ (HomologicalComplex.truncGE L e).X (e.f n) :=
      HomologicalComplex.Hom.isoApp (asIso (HomologicalComplex.πTruncGE L e)) (e.f n)
    exact Injective.of_iso
      (e1 ≪≫ HomologicalComplex.extendXIso (HomologicalComplex.truncGE' L e) e rfl) (hL _)

end ResolutionHelper

/-- Paper: Theorem I.3.2.1.4, p. 84. Resolve the nonnegative complex on the small
étale site by a nonnegative complex of injective sheaves. -/
theorem exists_resolution {B : Type} [CommRing B]
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    ∃ (I : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
      (i : etaleComplex Y F ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n) :=
  resolve_nat _

/-- Paper: Theorem I.3.2.1.4, p. 84. Bounded-below hypercohomology is computed
by evaluating the injective resolution at the terminal étale chart. -/
def etaleSections {B : Type} [CommRing B]
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    DerivedCategory (ModuleCat.{0} B) :=
  let Yid : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let Γ := sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
    (evaluation _ _).obj (op Yid)
  let K := (Γ.mapHomologicalComplex upN).obj (exists_resolution Y F).choose
  DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

section CoverHelper

/-! An explicit affine étale hypercover of a smooth scheme `Y`. An `a`-simplex label is an
antitone assignment of affine opens of `Y` to all simplices `b ⟶ a` of `Δ[a]`; its component
is the spectrum of the sections over the label of the identity simplex, mapped to `Y` by
`IsAffineOpen.fromSpec`. A boundary is filled Zariski locally: each face lies in a single
component near the point, the face labels agree on common subfaces, and the top simplex gets
an affine neighbourhood of the point inside every face label. -/

open scoped Simplicial

private theorem coverRing_smooth (V : Y.obj.affineOpens) : Algebra.Smooth ℤ Γ(Y.obj, V) := by
  have hY : Smooth (specZIsTerminal.from Y.obj) := Y.property
  have : IsOpenImmersion V.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec V.2
  have : Etale V.2.fromSpec := inferInstance
  have h1 : Smooth (V.2.fromSpec ≫ specZIsTerminal.from Y.obj) := inferInstance
  have h2 : V.2.fromSpec ≫ specZIsTerminal.from Y.obj =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(Y.obj, V))) := specZIsTerminal.hom_ext _ _
  rw [h2, HasRingHomProperty.Spec_iff (P := @Smooth)] at h1
  exact RingHom.smooth_algebraMap.mp h1

private def coverRing (V : Y.obj.affineOpens) : smoothRings.FullSubcategory :=
  ⟨Γ(Y.obj, V), coverRing_smooth Y V⟩

private def coverRes {V W : Y.obj.affineOpens} (h : (W : Y.obj.Opens) ≤ V) : coverRing Y V ⟶ coverRing Y W :=
  ObjectProperty.homMk (Y.obj.presheaf.map (homOfLE h).op)

/-- CoverLabels of `a`-simplices: antitone labellings of all simplices of `Δ[a]` by affine opens. -/
private def CoverLabels (a : SimplexCategory) : Type :=
  {W : ∀ b : SimplexCategory, (b ⟶ a) → Y.obj.affineOpens //
    ∀ (b c : SimplexCategory) (u : b ⟶ a) (v : c ⟶ b),
      (W b u : Y.obj.Opens) ≤ W c (v ≫ u)}

variable {Y}

private def CoverLabels.top {a : SimplexCategory} (W : CoverLabels Y a) : Y.obj.affineOpens := W.1 a (𝟙 a)

private def CoverLabels.pull {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') : CoverLabels Y a :=
  ⟨fun b u => W.1 b (u ≫ θ), fun b c u v => by
    simpa only [Category.assoc] using W.2 b c (u ≫ θ) v⟩

private theorem CoverLabels.pull_top_le {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') :
    (W.top : Y.obj.Opens) ≤ (W.pull θ).top := by
  have := W.2 a' a (𝟙 a') (𝟙 a ≫ θ)
  simpa only [CoverLabels.top, CoverLabels.pull, Category.comp_id] using this



private theorem CoverLabels.pull_id {a : SimplexCategory} (W : CoverLabels Y a) : W.pull (𝟙 a) = W := by
  apply Subtype.ext
  funext b u
  exact congrArg (W.1 b) (Category.comp_id u)

private theorem CoverLabels.pull_comp {a a' a'' : SimplexCategory} (θ : a ⟶ a') (θ' : a' ⟶ a'')
    (W : CoverLabels Y a'') : W.pull (θ ≫ θ') = (W.pull θ').pull θ := by
  apply Subtype.ext
  funext b u
  exact congrArg (W.1 b) (Category.assoc u θ θ').symm

variable (Y)

private def coverFamObj (a : SimplexCategory) : FormalCoproduct.{0} smoothRings.FullSubcategoryᵒᵖ :=
  ⟨CoverLabels Y a, fun W => op (coverRing Y W.top)⟩

private def coverFamMap {a a' : SimplexCategory} (θ : a ⟶ a') : coverFamObj Y a' ⟶ coverFamObj Y a :=
  ⟨CoverLabels.pull θ, fun W => (coverRes Y (CoverLabels.pull_top_le θ W)).op⟩

private theorem coverRes_comp {U V W : Y.obj.affineOpens} (h : (V : Y.obj.Opens) ≤ U)
    (h' : (W : Y.obj.Opens) ≤ V) : coverRes Y h ≫ coverRes Y h' = coverRes Y (h'.trans h) := by
  apply ObjectProperty.hom_ext
  exact (Y.obj.presheaf.map_comp _ _).symm

private theorem coverRes_refl (V : Y.obj.affineOpens) : coverRes Y (le_refl (V : Y.obj.Opens)) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  exact Y.obj.presheaf.map_id _

private theorem coverRes_op_eqToHom {U V V' : Y.obj.affineOpens} (h : (U : Y.obj.Opens) ≤ V)
    (h' : (U : Y.obj.Opens) ≤ V') (e : V = V') (p : op (coverRing Y V) = op (coverRing Y V')) :
    (coverRes Y h).op ≫ eqToHom p = (coverRes Y h').op := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

private def faceCover : SimplicialObject (FormalCoproduct.{0} smoothRings.FullSubcategoryᵒᵖ) where
  obj a := coverFamObj Y a.unop
  map θ := coverFamMap Y θ.unop
  map_id a := by
    refine FormalCoproduct.hom_ext (funext fun W => CoverLabels.pull_id W) ?_
    intro W
    refine (coverRes_op_eqToHom Y _ le_rfl (congrArg CoverLabels.top (CoverLabels.pull_id W)) _).trans ?_
    rw [coverRes_refl]
    rfl
  map_comp _ _ := by
    refine FormalCoproduct.hom_ext (funext fun W => CoverLabels.pull_comp _ _ W) ?_
    intro W
    refine (coverRes_op_eqToHom Y _ (CoverLabels.pull_top_le _ _ |>.trans (CoverLabels.pull_top_le _ _))
      (congrArg CoverLabels.top (CoverLabels.pull_comp _ _ W)) _).trans ?_
    rw [← coverRes_comp]
    rfl

local notation "SpecF" => (smoothRings.ι.op ⋙ Scheme.Spec)

private def coverFrom (V : Y.obj.affineOpens) : (SpecF).obj (op (coverRing Y V)) ⟶ Y.obj := V.2.fromSpec

private instance instIsOpenImmersionCoverFromSec7h (V : Y.obj.affineOpens) :
    IsOpenImmersion (coverFrom Y V) :=
  IsAffineOpen.isOpenImmersion_fromSpec V.2

private theorem coverRes_coverFrom {U V : Y.obj.affineOpens} (h : (U : Y.obj.Opens) ≤ V) :
    (SpecF).map (coverRes Y h).op ≫ coverFrom Y V = coverFrom Y U :=
  IsAffineOpen.map_fromSpec V.2 U.2 (homOfLE h).op

private theorem range_coverFrom (V : Y.obj.affineOpens) : Set.range (coverFrom Y V) = (V : Set Y.obj) :=
  IsAffineOpen.range_fromSpec V.2

private theorem ι_realize_map {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') :
    Sigma.ι (fun W : CoverLabels Y a' => (SpecF).obj (op (coverRing Y W.top))) W ≫
      realizeFamily.map ((faceCover Y).map θ.op) =
    (SpecF).map (coverRes Y (CoverLabels.pull_top_le θ W)).op ≫
      Sigma.ι (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top))) (W.pull θ) :=
  Sigma.ι_comp_desc _ _

private def faceAug : faceCover Y ⋙ realizeFamily ⟶ (SimplicialObject.const Scheme).obj Y.obj where
  app a := Sigma.desc fun W : CoverLabels Y a.unop => coverFrom Y W.top
  naturality a a' θ := by
    apply Sigma.hom_ext
    intro (W : CoverLabels Y a.unop)
    change (Sigma.ι (fun W : CoverLabels Y a.unop => (SpecF).obj (op (coverRing Y W.top))) W ≫
      realizeFamily.map ((faceCover Y).map θ.unop.op)) ≫
        (Sigma.desc fun W : CoverLabels Y a'.unop => coverFrom Y W.top) =
      Sigma.ι (fun W : CoverLabels Y a.unop => (SpecF).obj (op (coverRing Y W.top))) W ≫
        (Sigma.desc fun W : CoverLabels Y a.unop => coverFrom Y W.top)
    refine (ι_realize_map Y θ.unop W =≫ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun k => _ ≫ k) (Sigma.ι_comp_desc
      (fun W : CoverLabels Y a'.unop => coverFrom Y W.top) (W.pull θ.unop))).trans ?_
    exact (coverRes_coverFrom Y _).trans (Sigma.ι_comp_desc (fun W : CoverLabels Y a.unop => coverFrom Y W.top) W).symm

private theorem faceAug_etale (n : ℕ) : Etale ((faceAug Y).app (op ⦋n⦌)) := by
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0}) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
    (fun W : CoverLabels Y ⦋n⦌ => (inferInstance : Etale (coverFrom Y W.top)))

private def incl {a : SimplexCategory} (W : CoverLabels Y a) :
    (SpecF).obj (op (coverRing Y W.top)) ⟶ realizeFamily.obj ((faceCover Y).obj (op a)) :=
  Sigma.ι (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top))) W

private instance instIsOpenImmersionCoverInclSec7h {a : SimplexCategory}
    (W : CoverLabels Y a) : IsOpenImmersion (incl Y W) :=
  inferInstanceAs (IsOpenImmersion
    (Sigma.ι (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top))) W))

private theorem incl_aug {a : SimplexCategory} (W : CoverLabels Y a) :
    incl Y W ≫ (faceAug Y).app (op a) = coverFrom Y W.top :=
  Sigma.ι_comp_desc (fun W : CoverLabels Y a => coverFrom Y W.top) W

private theorem incl_realize {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') :
    incl Y W ≫ realizeFamily.map ((faceCover Y).map θ.op) =
      (SpecF).map (coverRes Y (CoverLabels.pull_top_le θ W)).op ≫ incl Y (W.pull θ) :=
  ι_realize_map Y θ W

private theorem realize_aug {a a' : SimplexCategory} (θ : a ⟶ a') :
    realizeFamily.map ((faceCover Y).map θ.op) ≫ (faceAug Y).app (op a) =
      (faceAug Y).app (op a') :=
  ((faceAug Y).naturality θ.op).trans (Category.comp_id _)

private theorem exists_label {T : Scheme.{0}} {a : SimplexCategory}
    (f : T ⟶ realizeFamily.obj ((faceCover Y).obj (op a))) (t : T) :
    ∃ W : CoverLabels Y a, f t ∈ Set.range (incl Y W) := by
  obtain ⟨⟨W, z⟩, hz⟩ :=
    (sigmaMk (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top)))).surjective (f t)
  exact ⟨W, z, (sigmaMk_mk _ _ _).symm.trans hz⟩

private theorem label_eq {T : Scheme.{0}} (t : T) {a : SimplexCategory} {W W' : CoverLabels Y a}
    (g : T ⟶ (SpecF).obj (op (coverRing Y W.top))) (g' : T ⟶ (SpecF).obj (op (coverRing Y W'.top)))
    (e : g ≫ incl Y W = g' ≫ incl Y W') : W = W' := by
  have h := congrArg (fun f : T ⟶ _ => f t) e
  have hs := (sigmaι_eq_iff (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top)))
    W W' _ _).mp h
  exact congrArg Sigma.fst hs

private theorem incl_ext {T : Scheme.{0}} {a : SimplexCategory} {W W' : CoverLabels Y a} (e : W = W')
    (g : T ⟶ (SpecF).obj (op (coverRing Y W.top))) (g' : T ⟶ (SpecF).obj (op (coverRing Y W'.top)))
    (h : g ≫ coverFrom Y W.top = g' ≫ coverFrom Y W'.top) : g ≫ incl Y W = g' ≫ incl Y W' := by
  subst e
  rw [cancel_mono] at h
  rw [h]

private theorem faceOver {O : Scheme.{0}} {n : ℕ}
    (z : O ⟶ realizeFamily.obj ((faceCover Y).obj (op ⦋n⦌))) (y : O ⟶ Y.obj)
    (hz : z ≫ (faceAug Y).app (op ⦋n⦌) = y) :
    (SSet.yonedaEquiv.symm z : Δ[n] ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op O))) ≫
      Functor.whiskerRight (faceAug Y) (coyoneda.obj (op O)) = SSet.const y := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro α
  change (z ≫ realizeFamily.map ((faceCover Y).map (SSet.stdSimplex.objEquiv α).op)) ≫
    (faceAug Y).app (op a.unop) = y ≫ 𝟙 _
  rw [Category.assoc, realize_aug, hz, Category.comp_id]

private theorem faceMatching_zero (T : Scheme.{0})
    (b : (SSet.boundary 0 : SSet) ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (x : T ⟶ Y.obj) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[0] ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op V)),
        (SSet.boundary 0).ι ≫ s =
          b ≫ Functor.whiskerLeft (faceCover Y ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight (faceAug Y) (coyoneda.obj (op V)) = SSet.const (p ≫ x) := by
  obtain ⟨A, hA, hxA, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.obj.isBasis_affineOpens
    (show x t ∈ (⊤ : Y.obj.Opens) from trivial)
  let A' : Y.obj.affineOpens := ⟨A, hA⟩
  let W : CoverLabels Y ⦋0⦌ := ⟨fun _ _ => A', fun _ _ _ _ => le_rfl⟩
  let O : T.Opens := x ⁻¹ᵁ A
  have ht : t ∈ O := hxA
  have hsub : Set.range (O.ι ≫ x) ⊆ Set.range (coverFrom Y W.top) := by
    rw [range_coverFrom]
    rintro _ ⟨o, rfl⟩
    exact o.2
  let l := IsOpenImmersion.lift (coverFrom Y W.top) (O.ι ≫ x) hsub
  let z := l ≫ incl Y W
  have hz : z ≫ (faceAug Y).app (op ⦋0⦌) = O.ι ≫ x := by
    rw [Category.assoc, incl_aug]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨O, O.ι, inferInstance, ?_, SSet.yonedaEquiv.symm z, ?_, faceOver Y z _ hz⟩
  · rw [Scheme.Opens.range_ι]; exact ht
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have h : (SSet.boundary 0).obj a = ∅ := by rw [SSet.boundary_zero, Subfunctor.bot_obj]
    exact (Set.notMem_empty y.val (h ▸ y.property)).elim

private theorem notSurj_comp_δ {c : SimplexCategory} {n : ℕ} (u' : c ⟶ ⦋n⦌) (i : Fin (n + 2)) :
    ¬ Function.Surjective (u' ≫ SimplexCategory.δ i).toOrderHom := by
  intro hs
  obtain ⟨k, hk⟩ := hs i
  exact Fin.succAbove_ne i _ hk

open Classical in
private def glueFun {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (c : SimplexCategory) (u : c ⟶ ⦋n + 1⦌) : Y.obj.affineOpens :=
  if hs : Function.Surjective u.toOrderHom then A else
    (L (SimplexCategory.eq_comp_δ_of_not_surjective u hs).choose).1 c
      (SimplexCategory.eq_comp_δ_of_not_surjective u hs).choose_spec.choose

private theorem glueFun_surj {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    {c : SimplexCategory} {u : c ⟶ ⦋n + 1⦌} (hs : Function.Surjective u.toOrderHom) :
    glueFun Y L A c u = A := dite_eq_left hs

private theorem glueFun_of_eq {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    {c : SimplexCategory} {u : c ⟶ ⦋n + 1⦌} {u' : c ⟶ ⦋n⦌} {i : Fin (n + 2)}
    (h : u = u' ≫ SimplexCategory.δ i) : glueFun Y L A c u = (L i).1 c u' := by
  have hs : ¬ Function.Surjective u.toOrderHom := h ▸ notSurj_comp_δ u' i
  have spec := (SimplexCategory.eq_comp_δ_of_not_surjective u hs).choose_spec.choose_spec
  rw [glueFun, dite_eq_right hs]
  exact hcons _ _ _ _ _ (spec.symm.trans h)

private def glue {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    (hA : ∀ i, (A : Y.obj.Opens) ≤ (L i).top) : CoverLabels Y ⦋n + 1⦌ :=
  ⟨glueFun Y L A, fun c d u v => by
    by_cases hs : Function.Surjective u.toOrderHom
    · rw [glueFun_surj Y L A hs]
      by_cases hvs : Function.Surjective (v ≫ u).toOrderHom
      · rw [glueFun_surj Y L A hvs]
      · obtain ⟨i, w', hw⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (v ≫ u) hvs
        rw [glueFun_of_eq Y L A hcons hw]
        have := (L i).2 _ _ (𝟙 _) w'
        rw [Category.comp_id] at this
        exact (hA i).trans this
    · obtain ⟨i, u', hu⟩ := SimplexCategory.eq_comp_δ_of_not_surjective u hs
      have hvu : v ≫ u = (v ≫ u') ≫ SimplexCategory.δ i := by rw [hu, Category.assoc]
      rw [glueFun_of_eq Y L A hcons hu, glueFun_of_eq Y L A hcons hvu]
      exact (L i).2 _ _ u' v⟩

private theorem glue_pull {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    (hA : ∀ i, (A : Y.obj.Opens) ≤ (L i).top) (i : Fin (n + 2)) :
    (glue Y L A hcons hA).pull (SimplexCategory.δ i) = L i := by
  apply Subtype.ext
  funext c u'
  exact glueFun_of_eq Y L A hcons rfl

private theorem glue_top {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    (hA : ∀ i, (A : Y.obj.Opens) ≤ (L i).top) : (glue Y L A hcons hA).top = A :=
  glueFun_surj Y L A (fun k => ⟨k, rfl⟩)

private theorem notSurj_δ {n : ℕ} (i : Fin (n + 2)) :
    ¬ Function.Surjective (SimplexCategory.δ i).toOrderHom := by
  intro hs
  obtain ⟨k, hk⟩ := hs i
  exact Fin.succAbove_ne i _ hk

private def bdElt {n : ℕ} {c : SimplexCategory} (v : c ⟶ ⦋n + 1⦌)
    (hv : ¬ Function.Surjective v.toOrderHom) : (SSet.boundary (n + 1) : SSet).obj (op c) :=
  ⟨SSet.stdSimplex.objEquiv.symm v, hv⟩

private theorem b_face {T : Scheme.{0}} {n : ℕ}
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    {c : SimplexCategory} (u' : c ⟶ ⦋n⦌) (i : Fin (n + 2)) :
    b.app (op c) (bdElt (u' ≫ SimplexCategory.δ i) (notSurj_comp_δ u' i)) =
      b.app (op ⦋n⦌) (bdElt (SimplexCategory.δ i) (notSurj_δ i)) ≫
        realizeFamily.map ((faceCover Y).map u'.op) :=
  NatTrans.naturality_apply b u'.op (bdElt (SimplexCategory.δ i) (notSurj_δ i))

private theorem faceMatching_succ (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (x : T ⟶ Y.obj)
    (hb : ∀ a y, b.app a y ≫ (faceAug Y).app a = x) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n + 1] ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op V)),
        (SSet.boundary (n + 1)).ι ≫ s =
          b ≫ Functor.whiskerLeft (faceCover Y ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight (faceAug Y) (coyoneda.obj (op V)) = SSet.const (p ≫ x) := by
  let f : Fin (n + 2) → (T ⟶ realizeFamily.obj ((faceCover Y).obj (op ⦋n⦌))) :=
    fun i => b.app (op ⦋n⦌) (bdElt (SimplexCategory.δ i) (notSurj_δ i))
  choose L hL using fun i => exists_label Y (f i) t
  let O1 : T.Opens := ⨅ i, (f i) ⁻¹ᵁ (incl Y (L i)).opensRange
  have ht1 : t ∈ O1 := by
    change t ∈ (O1 : Set T)
    simp only [O1, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hL
  have hsub1 (i : Fin (n + 2)) : Set.range (O1.ι ≫ f i) ⊆ Set.range (incl Y (L i)) := by
    rintro _ ⟨o, rfl⟩
    have ho : O1.ι o ∈ (O1 : Set T) := Scheme.Opens.range_ι O1 ▸ ⟨o, rfl⟩
    exact (iInf_le (fun i => (f i) ⁻¹ᵁ (incl Y (L i)).opensRange) i) ho
  let g (i : Fin (n + 2)) := IsOpenImmersion.lift (incl Y (L i)) (O1.ι ≫ f i) (hsub1 i)
  have hg (i : Fin (n + 2)) : g i ≫ incl Y (L i) = O1.ι ≫ f i := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t1, rfl⟩ : t ∈ Set.range O1.ι := by rwa [Scheme.Opens.range_ι]
  have hgx (i : Fin (n + 2)) : g i ≫ coverFrom Y (L i).top = O1.ι ≫ x := by
    rw [← incl_aug, ← Category.assoc, hg, Category.assoc, hb]
  have hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'' := by
    intro c i j u' u'' e
    have key (k : Fin (n + 2)) (w : c ⟶ ⦋n⦌) :
        O1.ι ≫ b.app (op c) (bdElt (w ≫ SimplexCategory.δ k) (notSurj_comp_δ w k)) =
          (g k ≫ (SpecF).map (coverRes Y (CoverLabels.pull_top_le w (L k))).op) ≫
            incl Y ((L k).pull w) := by
      rw [b_face, ← Category.assoc, ← hg, Category.assoc, incl_realize, Category.assoc]
    have hbe : bdElt (u' ≫ SimplexCategory.δ i) (notSurj_comp_δ u' i) =
        bdElt (u'' ≫ SimplexCategory.δ j) (notSurj_comp_δ u'' j) :=
      Subtype.ext (by
        change SSet.stdSimplex.objEquiv.symm _ = SSet.stdSimplex.objEquiv.symm _
        rw [e])
    have h3 := (key i u').symm.trans
      ((congrArg (fun y => O1.ι ≫ b.app (op c) y) hbe).trans (key j u''))
    have hl := label_eq Y t1 _ _ h3
    have := congrArg (fun W : CoverLabels Y c => W.1 c (𝟙 c)) hl
    simpa only [CoverLabels.pull, Category.id_comp] using this
  have hxL (i : Fin (n + 2)) : x (O1.ι t1) ∈ ((L i).top : Y.obj.Opens) := by
    change x (O1.ι t1) ∈ ((L i).top : Set Y.obj)
    rw [← range_coverFrom]
    exact ⟨g i t1, by rw [← Scheme.Hom.comp_apply, hgx]; rfl⟩
  obtain ⟨A, hA, hxA, hAL⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    Y.obj.isBasis_affineOpens (U := ⨅ i, ((L i).top : Y.obj.Opens)) (x := x (O1.ι t1)) (by
      simp only [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
      exact hxL)
  let A' : Y.obj.affineOpens := ⟨A, hA⟩
  have hAL' (i : Fin (n + 2)) : (A' : Y.obj.Opens) ≤ (L i).top := hAL.trans (iInf_le _ i)
  let W := glue Y L A' hcons hAL'
  let O : T.Opens := O1 ⊓ x ⁻¹ᵁ A
  have ht : O1.ι t1 ∈ O := ⟨Scheme.Opens.range_ι O1 ▸ ⟨t1, rfl⟩, hxA⟩
  have hsub : Set.range (O.ι ≫ x) ⊆ Set.range (coverFrom Y W.top) := by
    rw [range_coverFrom, glue_top]
    rintro _ ⟨o, rfl⟩
    exact o.2.2
  let l := IsOpenImmersion.lift (coverFrom Y W.top) (O.ι ≫ x) hsub
  have hl : l ≫ coverFrom Y W.top = O.ι ≫ x := IsOpenImmersion.lift_fac _ _ _
  let z := l ≫ incl Y W
  have hz : z ≫ (faceAug Y).app (op ⦋n + 1⦌) = O.ι ≫ x := by
    rw [Category.assoc, incl_aug]; exact hl
  have hle : O ≤ O1 := inf_le_left
  have hface (i : Fin (n + 2)) :
      z ≫ realizeFamily.map ((faceCover Y).map (SimplexCategory.δ i).op) = O.ι ≫ f i := by
    have e1 : O.ι ≫ f i = (T.homOfLE hle ≫ g i) ≫ incl Y (L i) := by
      rw [Category.assoc, hg, ← Category.assoc, T.homOfLE_ι]
    rw [e1]
    change (l ≫ incl Y W) ≫ _ = _
    rw [Category.assoc, incl_realize, ← Category.assoc]
    apply incl_ext Y (glue_pull Y L A' hcons hAL' i)
    rw [Category.assoc, coverRes_coverFrom, hl, Category.assoc, hgx, ← Category.assoc, T.homOfLE_ι]
  refine ⟨O, O.ι, inferInstance, ?_, SSet.yonedaEquiv.symm z, ?_, faceOver Y z _ hz⟩
  · rw [Scheme.Opens.range_ι]; exact ht
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    obtain ⟨c⟩ := a
    rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective v
    have hv' : ¬ Function.Surjective u.toOrderHom := hv
    obtain ⟨i, u', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective u hv'
    change z ≫ realizeFamily.map ((faceCover Y).map (u' ≫ SimplexCategory.δ i).op) =
      O.ι ≫ b.app (op c) (bdElt (u' ≫ SimplexCategory.δ i) (notSurj_comp_δ u' i))
    rw [b_face, op_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc, hface,
      Category.assoc]

end CoverHelper

/-- Paper: Theorem I.3.2.1.4, p. 84. Every smooth integral scheme has an affine
étale hypercover. -/
theorem exists_cover : Nonempty (AffineHypercover Y.obj) :=
  ⟨{ U := faceCover Y
     augmentation := faceAug Y
     etale := faceAug_etale Y
     matching := fun T n b x hb t => by
       cases n with
       | zero => exact faceMatching_zero Y T b x t
       | succ n =>
         refine faceMatching_succ Y T n b x (fun a y => ?_) t
         have := congrArg (fun φ => φ.app a y) hb
         exact this.trans (Category.comp_id x) }⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. Smooth schemes over S with their specified
structure morphisms. -/
@[expose] def smoothOverS : ObjectProperty (Over (Scheme.Spec.obj (op (CommRingCat.of S)))) :=
  fun X => Smooth X.hom

/-- Paper: Theorem I.3.2.1.4, p. 84. The closed base immersion is induced by
evaluation of q at one. -/
@[expose] def atOne := Scheme.Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ))).op

/-- Paper: Theorem I.3.2.1.4, p. 84. Base change along q ↦ 1 sends every
smooth S-scheme to a smooth integral scheme. -/
theorem fiber_smooth (X : smoothOverS.FullSubcategory) :
    smoothSchemes (((Over.pullback atOne).obj X.obj).left) := by
  have hX : Smooth X.obj.hom := X.property
  have h : specZIsTerminal.from (((Over.pullback atOne).obj X.obj).left) =
      pullback.snd X.obj.hom atOne := specZIsTerminal.hom_ext _ _
  show Smooth _
  rw [h]
  infer_instance

/-- Paper: Theorem I.3.2.1.4, p. 84. The special-fibre functor on schemes,
using the scheme-theoretic pullback. -/
@[expose] def schemeFiber : smoothOverS.FullSubcategory ⥤ smoothSchemes.FullSubcategory :=
  smoothSchemes.lift (smoothOverS.ι ⋙ Over.pullback atOne ⋙ Over.forget _) fiber_smooth

/-- Paper: Theorem I.3.2.1.4, p. 84. The underlying q-crystalline complex is
derived global sections on the small étale site of the special fibre. -/
@[expose] def globalQ (X : smoothOverS.FullSubcategory) := etaleSections (schemeFiber.obj X) cochains

section GlobalCohomology

/-- Degree zero has no boundaries, so its homology is the kernel of the first differential. -/
private def degreeZeroIso {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) : K.homology 0 ≅ kernel (K.d 0 1) :=
  K.isoHomologyπ₀.symm ≪≫ (K.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso
    (limit.isLimit _)

/-- Left exactness suffices in degree zero, even after passing to a resolution. -/
private theorem mono_of_zero_sections {C : Type*} [Category* C] [Abelian C]
    {B : Type} [CommRing B] (G : C ⥤ ModuleCat.{0} B)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
    {K I : CochainComplex C ℕ} (i : K ⟶ I) [QuasiIso i]
    (hz : IsZero (DerivedCategory.Q.obj
      (((G.mapHomologicalComplex upN).obj I).extend ComplexShape.embeddingUpNat))) :
    Mono (G.map (K.d 0 1)) := by
  let L := (G.mapHomologicalComplex upN).obj I
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat B) 0).app
    (L.extend ComplexShape.embeddingUpNat) ≪≫
    L.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl
  have hL := ((DerivedCategory.homologyFunctor (ModuleCat B) 0).map_isZero hz).of_iso e.symm
  have hi : IsIso (HomologicalComplex.homologyMap i 0) :=
    (quasiIsoAt_iff_isIso_homologyMap i 0).mp ((quasiIso_iff i).mp ‹QuasiIso i› 0)
  apply Preadditive.mono_of_isZero_kernel
  exact hL.of_iso ((PreservesKernel.iso G (K.d 0 1)).symm ≪≫
    G.mapIso ((degreeZeroIso K).symm ≪≫ asIso (HomologicalComplex.homologyMap i 0) ≪≫
      degreeZeroIso I) ≪≫ PreservesKernel.iso G (I.d 0 1) ≪≫ (degreeZeroIso L).symm)

/-- Uniqueness of an object with the universal arrow property. -/
private theorem adj_object_iso {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P : C} {K : D}
    (u : P ⟶ G.obj K)
    (hu : ∀ L, Function.Bijective (fun f : K ⟶ L => u ≫ G.map f)) :
    Nonempty (F.obj P ≅ K) := by
  let f := (adj.homEquiv _ _).symm u
  obtain ⟨g, hg⟩ := (hu _).surjective (adj.unit.app P)
  change u ≫ G.map g = _ at hg
  have hf : adj.unit.app P ≫ G.map f = u := (adj.homEquiv _ _).apply_symm_apply u
  refine ⟨⟨f, g, (adj.homEquiv _ _).injective ?_, (hu _).injective ?_⟩⟩
  · rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, hf, hg, G.map_id]
    exact (Category.comp_id _).symm
  · rw [Functor.map_comp, ← Category.assoc, hg, hf, G.map_id, Category.comp_id]

end GlobalCohomology

section ChartSheafification

variable (B : Type) [CommRing B]

/-- Sheafify on the affine basis and transfer along the dense-subsite equivalence. -/
private def chartSheafify :=
  presheafToSheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} B) ⋙
    (Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)).functor

private def chartAdj : chartSheafify Y B ⊣ restrictCharts Y B :=
  (sheafificationAdjunction (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} B)).comp
    (Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)).toAdjunction

private instance instChartSheafifyAdditiveSec7h : (chartSheafify Y B).Additive := by
  have := (chartAdj Y B).isLeftAdjoint
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (chartSheafify Y B)
  exact Functor.additive_of_preservesBinaryBiproducts _

variable {B}

private theorem etaleComplex_iso
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    Nonempty (((chartSheafify Y B).mapHomologicalComplex upN).obj (chartComplex Y F) ≅
      etaleComplex Y F) := by
  obtain ⟨u, hu⟩ := (exists_etaleComplex Y F).choose_spec
  let adj := chartAdj Y B
  let a : (chartSheafify Y B).mapHomologicalComplex upN ⊣
      (restrictCharts Y B).mapHomologicalComplex upN :=
    Adjunction.mkOfUnitCounit
      { unit := NatTrans.mapHomologicalComplex adj.unit upN
        counit := NatTrans.mapHomologicalComplex adj.counit upN
        left_triangle := by ext X i; simp
        right_triangle := by ext X i; simp }
  exact adj_object_iso a u hu

private theorem additive_equiv {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (e : C ≌ D) : e.functor.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.functor
  exact Functor.additive_of_preservesBinaryBiproducts _

private theorem transfer_resolution {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Abelian C] [Abelian D] [Abelian E] {L : C ⥤ D} {R : D ⥤ C}
    [L.Additive] [R.Additive] [R.Full] [R.Faithful]
    (a₀ : L ⊣ R) (e : D ≌ E)
    [e.functor.Additive] [e.inverse.Additive]
    (P : CochainComplex C ℕ) (I : CochainComplex E ℕ)
    (j : (e.functor.mapHomologicalComplex upN).obj
      ((L.mapHomologicalComplex upN).obj P) ⟶ I) (hj : QuasiIso j) :
    ∃ f : P ⟶ (R.mapHomologicalComplex upN).obj
        ((e.inverse.mapHomologicalComplex upN).obj I),
      QuasiIso ((L.mapHomologicalComplex upN).map f) := by
  let a := a₀.mapHomologicalComplexAdjunction upN
  let u := e.toAdjunction.mapHomologicalComplexAdjunction upN
  let K := (L.mapHomologicalComplex upN).obj P
  let l := u.homEquiv K I j
  have hl : QuasiIso l := by
    dsimp only [l]
    rw [u.homEquiv_unit, quasiIso_iff_comp_left]
    exact HomologicalComplex.quasiIso_map_of_preservesHomology j e.inverse
  let T := (e.inverse.mapHomologicalComplex upN).obj I
  refine ⟨a.homEquiv P T l, ?_⟩
  rw [← (a.homEquiv P T).symm_apply_apply l, a.homEquiv_counit,
    quasiIso_iff_comp_right] at hl
  exact hl

/-- Paper: Theorem I.3.2.1.4, p. 84. A single injective resolution computes
the chosen sections and receives the comparison from the affine basis.
After sheafification on that basis, the comparison is a quasi-isomorphism. -/
theorem exists_chart_resolution
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    let Yid : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
    let Γ := sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
      (evaluation _ _).obj (op Yid)
    ∃ (I : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
      (f : chartComplex Y F ⟶ ((restrictCharts Y B).mapHomologicalComplex upN).obj I),
      (∀ n, Injective (I.X n)) ∧
      QuasiIso (((presheafToSheaf (Scheme.AffineEtale.topology Y.obj)
        (ModuleCat.{0} B)).mapHomologicalComplex upN).map f) ∧
      Nonempty (etaleSections Y F ≅ DerivedCategory.Q.obj
        (((Γ.mapHomologicalComplex upN).obj I).extend ComplexShape.embeddingUpNat)) := by
  let I := (exists_resolution Y F).choose
  obtain ⟨i, hi, hI⟩ := (exists_resolution Y F).choose_spec
  obtain ⟨e⟩ := etaleComplex_iso Y F
  let J := Scheme.AffineEtale.topology Y.obj
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)
  have : E.functor.Additive := additive_equiv E
  have : E.inverse.Additive := additive_equiv E.symm
  let a := sheafificationAdjunction J (ModuleCat.{0} B)
  have hj : QuasiIso (e.hom ≫ i) := (quasiIso_iff_comp_left e.hom i).mpr hi
  obtain ⟨f, hf⟩ := transfer_resolution a E (chartComplex Y F) I (e.hom ≫ i) hj
  exact ⟨I, f, hI, hf, ⟨Iso.refl _⟩⟩

end ChartSheafification

section PointCharts

/-- A covering sieve of a nonempty affine chart contains a nonempty chart. -/
private theorem nonempty_member (U : Y.obj.AffineEtale) [Nontrivial U.left.unop]
    (R : Sieve U) (hR : R ∈ Scheme.AffineEtale.topology Y.obj U) :
    ∃ (V : Y.obj.AffineEtale) (f : V ⟶ U), R f ∧ Nontrivial V.left.unop := by
  have h := (Functor.IsDenseSubsite.coverPreserving (Scheme.AffineEtale.topology Y.obj)
    Y.obj.smallEtaleTopology (Scheme.AffineEtale.Spec Y.obj)).cover_preserve hR
  obtain ⟨W, _, _, hW⟩ := (Scheme.mem_smallGrothendieckTopology (P := @Etale) _ _).mp h
  let x : PrimeSpectrum U.left.unop := Classical.arbitrary _
  obtain ⟨j, u, _⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp W.mem₀).1 x
  let : Category.{0} (MorphismProperty.Over @Etale ⊤ Y.obj) :=
    inferInstanceAs (Category Y.obj.Etale)
  obtain ⟨V, f, a, hf, _⟩ := hW _ _ ⟨j⟩
  exact ⟨V, f, hf, PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨a.left u⟩⟩

private theorem section_nonzero {B : Type} [CommRing B]
    {P Q : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B} (φ : P ⟶ Q)
    [Presheaf.IsLocallyInjective (Scheme.AffineEtale.topology Y.obj) φ]
    (U : Y.obj.AffineEtale) [Nontrivial U.left.unop] (x : P.obj (op U))
    (hx : ∀ (V : Y.obj.AffineEtale) (f : V ⟶ U), Nontrivial V.left.unop → P.map f.op x ≠ 0) :
    φ.app (op U) x ≠ 0 := by
  intro he
  have h := Presheaf.equalizerSieve_mem (Scheme.AffineEtale.topology Y.obj) φ
    (X := op U) x 0 (he.trans (map_zero (φ.app (op U)).hom).symm)
  obtain ⟨V, f, hf, hV⟩ := nonempty_member Y U _ h
  exact hx V f hV (Eq.trans hf (map_zero (P.map f.op).hom))

end PointCharts

section DetectUnit

variable {B : Type} [CommRing B]

private theorem chartAdj_locally_injective (P : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) :
    Presheaf.IsLocallyInjective (Scheme.AffineEtale.topology Y.obj) ((chartAdj Y B).unit.app P) := by
  let J := Scheme.AffineEtale.topology Y.obj
  let E := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} B)
  let a := (sheafificationAdjunction J (ModuleCat.{0} B)).comp E.toAdjunction
  change Presheaf.IsLocallyInjective J (a.unit.app P)
  rw [Adjunction.comp_unit_app]
  change Presheaf.IsLocallyInjective J
    (toSheafify J P ≫ (sheafToPresheaf J _).map (E.unitIso.hom.app _))
  infer_instance

private theorem chart_mono_of_zero_sections
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (U : Y.obj.AffineEtale) [IsIso U.hom] (hz : IsZero (etaleSections Y F)) :
    Mono (((restrictCharts Y B).map ((chartSheafify Y B).map
      ((chartComplex Y F).d 0 1))).app (op U)) := by
  let T : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let G := sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
    (evaluation _ _).obj (op T)
  obtain ⟨e⟩ := etaleComplex_iso Y F
  obtain ⟨i, hi, _⟩ := (exists_resolution Y F).choose_spec
  let K := ((chartSheafify Y B).mapHomologicalComplex upN).obj (chartComplex Y F)
  have hm : Mono (G.map (K.d 0 1)) := mono_of_zero_sections G (e.hom ≫ i) hz
  let j := asIso U.hom
  let t : (Scheme.AffineEtale.Spec Y.obj).obj U ≅ T :=
    MorphismProperty.Over.isoMk j (Category.comp_id j.hom)
  let f := (K.d 0 1).hom
  have hm' : Mono (f.app (op T)) := hm
  let g := (K.X 0).obj.map t.inv.op
  have hg : IsIso g := (K.X 0).obj.map_isIso _
  have hc : Mono (g ≫ f.app (op T)) := mono_comp g (f.app (op T))
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hc (f.naturality t.inv.op).symm

/-- A cycle on a terminal chart whose restrictions survive on every nonempty chart
survives both sheafification and the injective resolution. -/
private theorem sections_nonzero_of_cycle
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
    (U : Y.obj.AffineEtale) [IsIso U.hom] [Nontrivial U.left.unop]
    (x : (F.obj ((chartRings Y).obj (op U))).X 0)
    (hd : (F.obj ((chartRings Y).obj (op U))).d 0 1 x = 0)
    (hx : ∀ (V : Y.obj.AffineEtale) (f : V ⟶ U), Nontrivial V.left.unop →
      (F.map ((chartRings Y).map f.op)).f 0 x ≠ 0) :
    ¬ IsZero (etaleSections Y F) := by
  intro hz
  let P := chartComplex Y F
  let u := (chartAdj Y B).unit
  have := chartAdj_locally_injective Y (P.X 0)
  apply section_nonzero Y (u.app (P.X 0)) U x hx
  let d := ((restrictCharts Y B).map ((chartSheafify Y B).map (P.d 0 1))).app (op U)
  apply (ModuleCat.mono_iff_injective d).mp (chart_mono_of_zero_sections Y F U hz)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (P.d 0 1)) (op U)) x
  exact he.symm.trans ((congrArg (fun z => (u.app (P.X 1)).app (op U) z) hd).trans
    ((map_zero ((u.app (P.X 1)).app (op U)).hom).trans (map_zero d.hom).symm))

end DetectUnit

section UnitSections

private theorem sections_of_units {B : Type} [CommRing B]
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) (hF : HasUnitSections F)
    (U : Y.obj.AffineEtale) [IsIso U.hom] [Nontrivial U.left.unop] :
    ¬ IsZero (etaleSections Y F) := by
  obtain ⟨u, hd, hn, hu⟩ := hF
  refine sections_nonzero_of_cycle Y F U (u _) (hd _) ?_
  intro V f hV
  rw [hn]
  exact hu _ hV

end UnitSections

section ScalarRestriction

local notation "J₀" => Y.obj.smallEtaleTopology
local notation "J₁" => Scheme.AffineEtale.topology Y.obj
local notation "t₀" => algebraMap S Sh h
open HomologicalComplex

/-- Flatness over the integers makes the left adjoint preserve monomorphisms. -/
private theorem restrict_injective (I : Sheaf J₀ (ModuleCat.{0} Sh)) [Injective I] :
    Injective ((sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))).obj I) := by
  let f := algebraMap ℤ Sh
  have h : f.Flat := by
    let : Module.Flat S Sh := AdicCompletion.flat_of_isNoetherian _
    exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans ℤ S Sh)
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} f h
  have : (Sheaf.composeAndSheafify J₀ (ModuleCat.extendScalars.{0,0,0} f)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  exact (Sheaf.adjunction J₀ (ModuleCat.extendRestrictScalarsAdj f)).map_injective I inferInstance

private theorem restrict_left :
    (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))).IsLeftAdjoint := by
  let U := (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))
  let e := asIso (sheafificationAdjunction J₀ (ModuleCat.{0} ℤ)).counit
  exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J₀ U)
    (Functor.isoWhiskerLeft (sheafCompose J₀ U) e ≪≫ Functor.rightUnitor _)

private def forgetChartScalars :=
  (Functor.whiskeringRight Y.obj.AffineEtaleᵒᵖ _ _).obj (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))

private instance instForgetChartZeroSec7h : (forgetChartScalars Y).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Restriction of scalars commutes with sheafification on the affine basis.
Check the comparison after the fully faithful restriction to that basis. -/
private theorem restrict_compare :
    Nonempty (forgetChartScalars Y ⋙ chartSheafify Y ℤ ≅
      chartSheafify Y Sh ⋙ sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))) := by
  let U := (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))
  let A := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} Sh)
  let Z := Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} ℤ)
  let p := presheafToSheaf J₁ (ModuleCat.{0} Sh)
  let q := presheafToSheaf J₁ (ModuleCat.{0} ℤ)
  let e := sheafComposeNatIso J₁ U (sheafificationAdjunction J₁ _) (sheafificationAdjunction J₁ _)
  let b : sheafCompose J₀ U ⋙ Z.inverse ≅ A.inverse ⋙ sheafCompose J₁ U := Iso.refl _
  refine ⟨Functor.fullyFaithfulCancelRight Z.inverse ?_⟩
  exact Functor.isoWhiskerLeft (forgetChartScalars Y ⋙ q) Z.unitIso.symm ≪≫ e ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft p A.unitIso) (sheafCompose J₁ U) ≪≫
    Functor.isoWhiskerLeft (p ⋙ A.functor) b.symm

private def scalarNat : 𝟭 (ModuleCat.{0} Sh) ⟶ 𝟭 (ModuleCat.{0} Sh) where
  app X := t₀ • 𝟙 X
  naturality X Y f := by
    change f ≫ (t₀ • 𝟙 Y) = (t₀ • 𝟙 X) ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

private def scalarOnSheaves : 𝟭 (Sheaf J₀ (ModuleCat.{0} Sh)) ⟶ 𝟭 (Sheaf J₀ (ModuleCat.{0} Sh)) where
  app P := ⟨Functor.whiskerLeft P.obj scalarNat⟩
  naturality P Q f := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    exact scalarNat.naturality (f.hom.app X)

private theorem parameter_sheafify (P : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} Sh) :
    (chartSheafify Y Sh).map (Functor.whiskerLeft P scalarNat) =
      (scalarOnSheaves Y).app ((chartSheafify Y Sh).obj P) := by
  let adj := chartAdj Y Sh
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (adj.unit.naturality (Functor.whiskerLeft P scalarNat)).symm.trans ?_
  apply NatTrans.ext
  funext X
  exact (scalarNat.naturality ((adj.unit.app P).app X)).symm

private instance instChartExactLimitsSec7h {B : Type} [CommRing B] :
    PreservesFiniteLimits (chartSheafify Y B) := by unfold chartSheafify; infer_instance

private instance instChartExactColimitsSec7h {B : Type} [CommRing B] :
    PreservesFiniteColimits (chartSheafify Y B) := by unfold chartSheafify; infer_instance

private theorem exact_app {C : Type*} [Category* C] {D : Type*} [Category* D] [Abelian D]
    (s : ShortComplex (C ⥤ D)) (hs : ∀ X, (s.map ((evaluation C D).obj X)).ShortExact) :
    s.ShortExact := by
  have hm : ∀ X, Mono (s.f.app X) := fun X => (hs X).mono_f
  have he : ∀ X, Epi (s.g.app X) := fun X => (hs X).epi_g
  refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext X
  have h := (ShortComplex.exact_iff_isZero_homology _).mp (hs X).exact
  exact (h.of_iso (s.mapHomologyIso ((evaluation C D).obj X)).symm).eq_of_src _ _

private def chartParam (P : Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} Sh) : P ⟶ P :=
  Functor.whiskerLeft P scalarNat

private def chartAction (P : CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} Sh) ℕ) :
    P ⟶ P where
  f n := chartParam Y (P.X n)
  comm' i j _ := by
    apply NatTrans.ext
    funext X
    exact (scalarNat.naturality ((P.d i j).app X)).symm

private def chartProjection :
    ((forgetChartScalars Y).mapHomologicalComplex upN).obj (chartComplex Y cochains) ⟶ chartComplex Y reduced where
  f n := Functor.whiskerLeft ((chartComplex Y cochains).X n) reductionProjection
  comm' i j _ := by
    apply NatTrans.ext
    funext X
    exact (reductionProjection.naturality (((chartComplex Y cochains).d i j).app X)).symm

private theorem chart_action_zero :
    ((forgetChartScalars Y).mapHomologicalComplex upN).map (chartAction Y (chartComplex Y cochains)) ≫
      chartProjection Y = 0 := by
  ext n : 1
  apply NatTrans.ext
  funext X
  exact parameter_reduction_zero (((chartComplex Y cochains).X n).obj X)

private theorem chart_action_exact :
    (ShortComplex.mk _ _ (chart_action_zero Y)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  apply exact_app
  intro X
  let A := (chartRings Y).obj X
  refine reduction_shortExact ((cochains.obj A).X n) ?_
  intro x y hxy
  exact Subtype.ext (common_h_regular A n (congrArg Subtype.val hxy))

private def chartMap {B : Type} [CommRing B]
    {F G : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ} (i : F ⟶ G) :
    chartComplex Y F ⟶ chartComplex Y G where
  f n := Functor.whiskerLeft (chartRings Y) (Functor.whiskerRight i (eval _ _ n))
  comm' n m _ := by
    apply NatTrans.ext
    funext X
    exact (i.app ((chartRings Y).obj X)).comm n m

private theorem chartMap_quasiIso {B : Type} [CommRing B]
    {F G : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ} (i : F ⟶ G)
    (hi : ∀ A, QuasiIso (i.app A)) :
    QuasiIso (((chartSheafify Y B).mapHomologicalComplex upN).map (chartMap Y i)) := by
  have : QuasiIso (chartMap Y i) :=
    (quasiIso_iff_evaluation _).mpr (fun X => hi ((chartRings Y).obj X))
  infer_instance

local notation "extN" => ComplexShape.embeddingUpNat

/-- Exact sheafification transports both legs of the affine comparison. -/
private theorem complex_reduction
    {W : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (i : reduced ⟶ W) (j : deRham ⟶ W)
    (hi : ∀ A, QuasiIso (i.app A)) (hj : ∀ A, QuasiIso (j.app A)) :
    let F := (chartSheafify Y ℤ).mapHomologicalComplex upN
    Nonempty (DerivedCategory.Q.obj ((F.obj (chartComplex Y reduced)).extend extN) ≅
      DerivedCategory.Q.obj ((etaleComplex Y deRham).extend extN)) := by
  intro F
  obtain ⟨e⟩ := etaleComplex_iso Y deRham
  let a := extendMap (F.map (chartMap Y i)) extN
  let b := extendMap (F.map (chartMap Y j)) extN
  have : QuasiIso a := (quasiIso_extendMap_iff _ _).mpr (chartMap_quasiIso Y i hi)
  have : QuasiIso b := (quasiIso_extendMap_iff _ _).mpr (chartMap_quasiIso Y j hj)
  exact ⟨asIso (DerivedCategory.Q.map a) ≪≫ (asIso (DerivedCategory.Q.map b)).symm ≪≫
    DerivedCategory.Q.mapIso (((extN).extendFunctor _).mapIso e)⟩

/-- Compare the integral chart complex with the restricted injective resolution,
keeping track of multiplication by the parameter. -/
private theorem integral_resolution :
    let I := (exists_resolution Y cochains).choose
    let P := chartComplex Y cochains
    let F := (chartSheafify Y ℤ).mapHomologicalComplex upN
    let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))).mapHomologicalComplex upN
    let W := (forgetChartScalars Y).mapHomologicalComplex upN
    ∃ u : F.obj (W.obj P) ⟶ H.obj I, QuasiIso u ∧
      F.map (W.map (chartAction Y P)) ≫ u =
        u ≫ H.map (((scalarOnSheaves Y).mapHomologicalComplex upN).app I) := by
  intro I P F H W
  let B := (chartSheafify Y Sh).mapHomologicalComplex upN
  obtain ⟨e⟩ := restrict_compare Y
  let b : W ⋙ F ≅ B ⋙ H :=
    Functor.mapHomologicalComplexCompIso (Iso.refl _) upN ≪≫
      NatIso.mapHomologicalComplex e upN ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) upN).symm
  obtain ⟨c⟩ := etaleComplex_iso Y cochains
  obtain ⟨i, hi, _⟩ := (exists_resolution Y cochains).choose_spec
  let v : B.obj P ⟶ I := c.hom ≫ i
  have hv : QuasiIso v := by unfold v; infer_instance
  have := restrict_left Y
  let R := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh)))
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  have hH : QuasiIso (H.map v) := quasiIso_map_of_preservesHomology v R
  refine ⟨b.hom.app P ≫ H.map v, inferInstance, ?_⟩
  have hc : B.map (chartAction Y P) =
      ((scalarOnSheaves Y).mapHomologicalComplex upN).app (B.obj P) := by
    ext n : 1
    exact parameter_sheafify Y (P.X n)
  have h : B.map (chartAction Y P) ≫ v =
      v ≫ ((scalarOnSheaves Y).mapHomologicalComplex upN).app I := by
    rw [hc]
    exact (((scalarOnSheaves Y).mapHomologicalComplex upN).naturality v).symm
  rw [← Category.assoc, show F.map (W.map (chartAction Y P)) ≫ b.hom.app P =
      b.hom.app P ≫ H.map (B.map (chartAction Y P)) from b.hom.naturality _,
    Category.assoc, Category.assoc, ← H.map_comp, h, H.map_comp]

/-- A two-term free resolution computes the reduction of derived sections. Evaluation
commutes with the cone on the restricted resolution, whose terms are still injective. -/
private theorem compare_sections
    {Z : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (i : reduced ⟶ Z) (k : deRham ⟶ Z)
    (hi : ∀ A, QuasiIso (i.app A)) (hk : ∀ A, QuasiIso (k.app A)) :
    let T := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      completedBaseAug).functor
    Nonempty (T.obj (etaleSections Y cochains) ≅ etaleSections Y deRham) := by
  let I := (exists_resolution Y cochains).choose
  let J := (exists_resolution Y deRham).choose
  let P := chartComplex Y cochains
  let F := (chartSheafify Y ℤ).mapHomologicalComplex upN
  let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ Sh))).mapHomologicalComplex upN
  let W := (forgetChartScalars Y).mapHomologicalComplex upN
  let T : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj) inferInstance
  let G := sheafToPresheaf J₀ (ModuleCat.{0} ℤ) ⋙ (evaluation _ _).obj (op T)
  let G' := sheafToPresheaf J₀ (ModuleCat.{0} Sh) ⋙ (evaluation _ _).obj (op T)
  obtain ⟨u, hu, hc⟩ := integral_resolution Y
  obtain ⟨_, _, hI⟩ := (exists_resolution Y cochains).choose_spec
  obtain ⟨j, hj, hJ⟩ := (exists_resolution Y deRham).choose_spec
  have : ∀ n, Injective ((H.obj I).X n) := fun n => restrict_injective Y (I.X n)
  obtain ⟨e⟩ := complex_reduction Y i k hi hk
  have : QuasiIso (extendMap j extN) := (quasiIso_extendMap_iff _ _).mpr hj
  let d := e ≪≫ asIso (DerivedCategory.Q.map (extendMap j extN))
  let g := H.map (((scalarOnSheaves Y).mapHomologicalComplex upN).app I)
  let s := ShortComplex.mk _ _ (chart_action_zero Y)
  have hs : (s.map F).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro n
    exact ((shortExact_iff_degreewise_shortExact s).mp (chart_action_exact Y) n).map_of_exact
      (chartSheafify Y ℤ)
  obtain ⟨a⟩ := eval_cone (I := H.obj I) (J := J) G
    (F.map (W.map (chartAction Y P))) (F.map (chartProjection Y)) (s.map F).zero hs g u hc d
  obtain ⟨b⟩ := tensor_cone_nat ((G'.mapHomologicalComplex upN).obj I)
  exact ⟨b ≪≫ a⟩

end ScalarRestriction

/-- Paper: Theorem I.3.2.1.4, p. 84. Derived extension of scalars of the global
sections to ℤ gives integral de Rham hypercohomology on the same small étale site. -/
theorem global_specialization (X : smoothOverS.FullSubcategory) :
    let tensorZ := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
      completedBaseAug).functor
    Nonempty (tensorZ.obj (globalQ X) ≅ etaleSections (schemeFiber.obj X) deRham) := by
  obtain ⟨W, i, j, hi, hj⟩ := reduction_as_diagrams
  exact compare_sections (schemeFiber.obj X) i j hi hj

/-- Paper: Theorem I.3.2.1.4, p. 84. On the base scheme itself the specialized
global complex has nonzero degree-zero cohomology. -/
theorem global_point_witness :
    ∃ X : smoothOverS.FullSubcategory, IsIso X.obj.hom ∧
      ¬ IsZero (globalQ X) ∧ ¬ IsZero (etaleSections (schemeFiber.obj X) deRham) := by
  let T := Scheme.Spec.obj (op (CommRingCat.of S))
  let X : smoothOverS.FullSubcategory := ⟨Over.mk (𝟙 T), inferInstanceAs (Smooth (𝟙 T))⟩
  let Y := schemeFiber.obj X
  let e : Y.obj ≅ Scheme.Spec.obj (op (CommRingCat.of ℤ)) :=
    let j := asIso (pullback.snd (𝟙 T) atOne)
    j
  let U : Y.obj.AffineEtale := Scheme.AffineEtale.mk e.inv
  have : IsIso U.hom := inferInstanceAs (IsIso e.inv)
  have : Nontrivial U.left.unop := inferInstanceAs (Nontrivial ℤ)
  exact ⟨X, inferInstanceAs (IsIso (𝟙 T)), sections_of_units Y cochains cochains_unitSections U,
    sections_of_units Y deRham deRham_unitSections U⟩

end Masullo.ADII.Descent
