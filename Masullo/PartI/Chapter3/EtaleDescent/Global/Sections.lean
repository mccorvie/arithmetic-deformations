module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Global
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Pullbacks
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Masullo.PartI.Chapter3.EtaleDescent.Global.AlgebraCone
import Masullo.PartI.Chapter3.EtaleDescent.Global.Imports
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
import Masullo.PartI.Chapter3.EtaleDescent.Products.LocalizedLimits
import Masullo.PartI.Chapter3.EtaleDescent.Products.NormalizedProducts
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness
import Masullo.PartI.Chapter3.EtaleDescent.Global.Restriction

/-! Theorem I.3.2.1.4, p. 84. Multiplicative hyperdescent on the smooth site,
restriction to the small étale site, and direct image from the special fibre.

These results concern étale descent for the Taylor-completed model
over Ŝ. Identifying this model with both sites and the derived Habiro
tower of Theorem I.3.2.1.4 requires additional comparisons. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmSch" => smoothSchemes.FullSubcategory
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Theorem I.3.2.1.4, p. 84. Every étale object over a smooth integral
scheme is again smooth over the integers. -/
theorem smooth_etale (Y : SmSch) (U : Y.obj.Etale) : smoothSchemes U.left := by
  unfold smoothSchemes
  have : Smooth (specZIsTerminal.from Y.obj) := Y.property
  rw [show specZIsTerminal.from U.left = U.hom ≫ specZIsTerminal.from Y.obj from
    specZIsTerminal.hom_ext _ _]
  infer_instance

/-- Paper: Theorem I.3.2.1.4, p. 84. The small étale site maps into the big
smooth category by forgetting the étale structure morphism. -/
@[expose] def etaleObjects (Y : SmSch) : Y.obj.Etale ⥤ SmSch where
  obj U := ⟨U.left, smooth_etale Y U⟩
  map f := ObjectProperty.homMk f.left

/-- Paper: Theorem I.3.2.1.4, p. 84. Restriction of the hypersheaf to the small
étale site of the special fibre. -/
@[expose] def smallEtaleValue {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (X : smoothOverS.FullSubcategory) := (etaleObjects (schemeFiber.obj X)).op ⋙ G.value

section SmoothOfSpecIso

/-- A ring whose spectrum is isomorphic to a smooth integral scheme is smooth over `ℤ`. -/
private theorem smoothRings_of_spec_iso {B : CommRingCat.{0}} {Y : Scheme.{0}}
    (e : Scheme.Spec.obj (op B) ≅ Y) (hY : smoothSchemes Y) : smoothRings B := by
  have h1 : Smooth (specZIsTerminal.from (Scheme.Spec.obj (op B))) := by
    have : Smooth (specZIsTerminal.from Y) := hY
    rw [show specZIsTerminal.from (Scheme.Spec.obj (op B)) = e.hom ≫ specZIsTerminal.from Y from
      specZIsTerminal.hom_ext _ _]
    infer_instance
  rw [show specZIsTerminal.from (Scheme.Spec.obj (op B)) =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ B)) from specZIsTerminal.hom_ext _ _,
    HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap] at h1
  exact h1

end SmoothOfSpecIso

/-- Paper: Theorem I.3.2.1.4, p. 84. On an affine chart identified with the
special fibre of a framed smooth lift, the underlying hypersheaf value is
represented by the Aomoto–Jackson complex of that frame. -/
theorem etale_chart_comparison {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (X : smoothOverS.FullSubcategory) (U : (schemeFiber.obj X).obj.Etale)
    {d k : ℕ} {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d k R)
    (_ : Scheme.Spec.obj (op (CommRingCat.of (R ⧸ Ideal.span {algebraMap S R h}))) ≅ U.left) :
    let H := ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
    Nonempty (Q.obj (H.obj F.L) ≅
      DerivedCategory.Q.obj (underlying.obj ((smallEtaleValue G X).obj (op U)))) := by
  rename_i e
  intro H Q
  let A : smoothRings.FullSubcategory := ⟨_, smoothRings_of_spec_iso e (smooth_etale _ U)⟩
  obtain ⟨spec, α, W, l, r, hl, hr⟩ := G.affineAgreement
  have ft := framed_transport T
  dsimp only at ft
  obtain ⟨_, htr⟩ := ft
  obtain ⟨u, _⟩ := htr F A (RingEquiv.refl _)
  have hl' : QuasiIso (underlying.map (l.app A)) := hl A
  have hr' : QuasiIso (underlying.map (r.app A)) := hr A
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso] at hl' hr'
  let f : smoothSchemes.ι.obj (spec.obj (op A)) ≅ smoothSchemes.ι.obj ((etaleObjects _).obj U) :=
    α.app (op A) ≪≫ e
  let g := G.value.mapIso (smoothSchemes.fullyFaithfulι.preimageIso f).op
  exact ⟨u ≪≫ asIso (DerivedCategory.Q.map (underlying.map (r.app A))) ≪≫
    (asIso (DerivedCategory.Q.map (underlying.map (l.app A)))).symm ≪≫
    DerivedCategory.Q.mapIso (underlying.mapIso g.symm)⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. Direct image to the small étale site of X
evaluates on the base change of each étale chart to X₀. -/
@[expose] def directImage {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (X : smoothOverS.FullSubcategory) : X.obj.left.Etaleᵒᵖ ⥤ IAlgebra :=
  let i : (schemeFiber.obj X).obj ⟶ X.obj.left := pullback.fst X.obj.hom atOne
  letI : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  let pull : X.obj.left.Etale ⥤ (schemeFiber.obj X).obj.Etale :=
    MorphismProperty.Over.pullback (@Etale) ⊤ i
  pull.op ⋙ smallEtaleValue G X

/-- Paper: Theorem I.3.2.1.4, p. 84. The multiplicative global sections functor
on arbitrary smooth S-scheme morphisms pulls back along the special-fibre functor. -/
@[expose] def globalAlgebra {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T) :=
  schemeFiber.op ⋙ G.value

section GlobalCompleteness

private theorem cover_value_iso {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (Y : Covered) :
    Nonempty (DerivedCategory.Q.obj (underlying.obj (G.value.obj (op Y.base))) ≅
      DerivedCategory.Q.obj ((sections Y.cover).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨_, l, r, hl, hr⟩ := G.on_covers
  obtain ⟨_, a, b, ha, hb⟩ := T.comparison
  let D := diagonal Y.cover.U
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  have : IsIso (Q.map (underlying.map (l.app (op Y)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hl (op Y))
  have : IsIso (Q.map (underlying.map (r.app (op Y)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr (op Y))
  have : IsIso (Q.map (a.app D)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha D)
  have : IsIso (Q.map (b.app D)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hb D)
  let e₁ := asIso (Q.map (underlying.map (l.app (op Y)))) ≪≫
    (asIso (Q.map (underlying.map (r.app (op Y))))).symm
  let e₂ := asIso (Q.map (a.app D)) ≪≫ (asIso (Q.map (b.app D))).symm
  exact ⟨e₁ ≪≫ e₂⟩

private theorem cover_sections_complete (Y : Covered) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj ((sections Y.cover).extend ComplexShape.embeddingUpNat)) := by
  apply complete_normalized_diagonal (Y.cover.U.rightOp ⋙ onFamilies commonFunctor)
  intro a
  let U := Y.cover.U.obj (op a)
  exact complete_normalized_product (fun i ↦ common (U.obj i).unop) _
    (fun i ↦ cochains_complete (U.obj i).unop)

end GlobalCompleteness

/-- Paper: Theorem I.3.2.1.4, p. 84. Every global algebra has derived h-complete
underlying complex. -/
theorem global_complete {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (X : smoothOverS.FullSubcategory) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj (underlying.obj ((globalAlgebra G).obj (op X)))) := by
  obtain ⟨U⟩ := exists_cover (schemeFiber.obj X)
  let Y : Covered := ⟨schemeFiber.obj X, U⟩
  obtain ⟨e⟩ := cover_value_iso G Y
  intro r hr
  change IsDerivedCompleteAt (DerivedCategory.Q.obj (underlying.obj (G.value.obj (op Y.base)))) r
  rw [isDerivedCompleteAt_iff_isIso, ← isIso_comp_right_iff _ (Limits.Pi.map (fun _ : ℕ ↦ e.hom)),
    oneSubSmulShift_naturality, isIso_comp_left_iff]
  exact isDerivedCompleteAt_iff_isIso.mp (cover_sections_complete Y r hr)

/-- Paper: Theorem I.3.2.1.4, p. 84. On the base itself the model, its direct
image evaluated at the terminal chart, and global sections all have nonzero
underlying cohomology. -/
theorem global_model_witness :
    ∃ (M : DiscreteModel) (T : Totalization M) (G : GlobalModel T) (X : smoothOverS.FullSubcategory),
      IsIso X.obj.hom ∧
      let U : X.obj.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 _) inferInstance
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((directImage G X).obj (op U)))) ∧
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((globalAlgebra G).obj (op X)))) := by
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨G⟩ := globalization T
  obtain ⟨X, hX, hQ, -⟩ := global_point_witness
  have hglob : ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((globalAlgebra G).obj (op X)))) :=
    fun hz => hQ (hz.of_iso (G.sections_iso (schemeFiber.obj X)).some.symm)
  refine ⟨M, T, G, X, hX, ?_, hglob⟩
  intro hz
  -- The pullback of the identity chart along the special-fibre immersion is the fibre itself.
  let i : (schemeFiber.obj X).obj ⟶ X.obj.left := pullback.fst X.obj.hom atOne
  let V : (schemeFiber.obj X).obj.Etale :=
    MorphismProperty.Over.mk ⊤ (pullback.snd (𝟙 X.obj.left) i) inferInstance
  let f : smoothSchemes.ι.obj ((etaleObjects _).obj V) ⟶ smoothSchemes.ι.obj (schemeFiber.obj X) :=
    pullback.snd (𝟙 X.obj.left) i
  have hf : IsIso f := inferInstanceAs (IsIso (pullback.snd (𝟙 X.obj.left) i))
  have e : G.value.obj (op ((etaleObjects _).obj V)) ≅ G.value.obj (op (schemeFiber.obj X)) :=
    G.value.mapIso (smoothSchemes.fullyFaithfulι.preimageIso (asIso f)).op.symm
  exact hglob (hz.of_iso (DerivedCategory.Q.mapIso (underlying.mapIso e)).symm)

end Masullo.ADII.Descent
