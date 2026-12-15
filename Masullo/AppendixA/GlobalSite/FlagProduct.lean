module

public import Masullo.AppendixA.GlobalSite.StructureSheaf
import Masullo.AppendixA.GlobalSite.FlagProduct_Imports

/-! Complete, Appendix A.

ADI v1, §5.7.1, pp. 69–70 (TeX lines 4651–4753): the direct image for a family of flags.
Definition 5.7.9 (`def:i46-flag-product`, TeX 4656–4667, the product `𝓕_{U,I} = (U₀)_ét × 𝒫_I` of
the flag site with the small étale site) and the affine computations and Jackson target of
Proposition 5.7.10 (`prop:markedflagdirectimage`, TeX 4669–4753). The `Ŝ`-linear comparison of
Proposition 5.7.10 with its subfamily maps is `flagComparison` in `Sec5n`; the restriction morphism
(5.7.11) and Proposition 5.7.11 are in `Sec5o`.

Conventions are those of `Sec5j`: objects of `𝒯_X` are `SiteTriple f` with `V` affine étale over
`U₀`, module-valued sheaves on the large sites are taken in `ModuleCat.{1} SU`, and small
coefficient
modules are lifted by `liftSU`.

Deviation (whole file).
* The étale factor of `𝓕_{U,I}` is the affine étale site of `U₀` (a dense subsite of `(U₀)_ét`,
  as for `𝒯_X`); the projection `p_{U,I}` lands in `(U₀)_ét` through `Scheme.AffineEtale.Spec`.
* The labels `I` live in `Type 1`, so that `I` may contain every presentation with chosen equations
of
  `R` (the type of all of them is large); the alternating complexes are then `ModuleCat.{1}`-valued.
* `ℒ_g` is represented by a K-injective complex on `(U₀)_ét` related by a quasi-isomorphism to the
  augmented chart sheaf of Definition 3.6.7 (`EtaleSite.AugmentedChart`, which fixes the
  restrictions and the formal lifts of all affine étale objects), and whose derived sections on
  every étale chart with the inherited parameters are the completed Jackson complex
  (`jacksonSheaf`).
* The paper's `Ŝ`-linear comparison is in `Sec5n`; the `SU`-module lifts `liftSheafCx` here are used
  for the restriction morphism (5.7.11) in `Sec5o`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Sheaves on a product, slice by slice (proof helpers) -/

section Sec5mSliceHelpers

universe u₁ v₁ u₂ v₂ t

private theorem sec5m_family_congr {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ Type t} {X : C}
    {T : Sieve X} (x : Presieve.FamilyOfElements P T.arrows) {Y : C} {g g' : Y ⟶ X} (e : g' = g)
    (hg : T g) (hg' : T g') : x g' hg' = x g hg := by
  subst e
  rfl

/-- A presheaf on a product is a sheaf for a sieve cut out by its first component as soon as its
restriction to the slice is a sheaf for that component. -/
private theorem sec5m_isSheafFor_of_slice {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (P : (C × D)ᵒᵖ ⥤ Type t) {V : C} {w₀ : D} (T : Sieve ((V, w₀) : C × D))
    (Sv : Sieve V) (hT : ∀ {Y : C × D} (g : Y ⟶ (V, w₀)), T g ↔ Sv g.1)
    (hS : Presieve.IsSheafFor (((𝟭 C).prod' ((Functor.const C).obj w₀)).op ⋙ P) Sv.arrows) :
    Presieve.IsSheafFor P T.arrows := by
  intro x hx
  have hsc := hx.to_sieveCompatible
  let y : Presieve.FamilyOfElements (((𝟭 C).prod' ((Functor.const C).obj w₀)).op ⋙ P) Sv.arrows :=
    fun Y a ha ↦ x ((a, 𝟙 w₀) : (Y, w₀) ⟶ (V, w₀)) ((hT _).2 ha)
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ a₁ a₂ h₁ h₂ comm
    exact hx (Y₁ := (Y₁, w₀)) (Y₂ := (Y₂, w₀)) ((g₁, 𝟙 w₀) : (Z, w₀) ⟶ (Y₁, w₀))
      ((g₂, 𝟙 w₀) : (Z, w₀) ⟶ (Y₂, w₀)) ((hT _).2 h₁) ((hT _).2 h₂) (Prod.ext comm rfl)
  obtain ⟨t, ht, huniq⟩ := hS y hy
  refine ⟨t, ?_, ?_⟩
  · intro Y g hg
    have hg1 : Sv g.1 := (hT g).1 hg
    have hfac : ((𝟙 Y.1, g.2) : Y ⟶ (Y.1, w₀)) ≫ ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀)) = g :=
      Prod.ext (Category.id_comp _) (Category.comp_id _)
    have hT1 : T ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀)) := (hT (Y := (Y.1, w₀)) (g.1, 𝟙 w₀)).2 hg1
    have h1 : P.map (Quiver.Hom.op ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀))) t =
        x ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀)) hT1 := ht g.1 hg1
    have h2 := hsc ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀)) ((𝟙 Y.1, g.2) : Y ⟶ (Y.1, w₀)) hT1
    have h3 : P.map (Quiver.Hom.op (((𝟙 Y.1, g.2) : Y ⟶ (Y.1, w₀)) ≫
          ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀)))) t =
        P.map (Quiver.Hom.op ((𝟙 Y.1, g.2) : Y ⟶ (Y.1, w₀)))
          (P.map (Quiver.Hom.op ((g.1, 𝟙 w₀) : (Y.1, w₀) ⟶ (V, w₀))) t) := by
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    rw [← sec5m_family_congr x hfac hg (T.downward_closed hT1 _), h2, ← h1, ← h3]
    exact congrArg (fun q ↦ P.map (Quiver.Hom.op q) t) hfac.symm
  · intro t' ht'
    exact huniq t' (fun Y a ha ↦ ht' _ _)

end Sec5mSliceHelpers

/-! ### Continuity of the fibre inclusions `V ↦ (U, T, V)` (proof helpers) -/

section Sec5mInclGeneric

universe v₁ v₂ u₁ u₂ w

/-- Compatible families are preserved as soon as every commuting square factors through a
commuting square in the source. -/
private theorem sec5m_incl_compatible {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (ℱ : Dᵒᵖ ⥤ Type w) {Z : C} {T : Presieve Z}
    {x : Presieve.FamilyOfElements (G.op ⋙ ℱ) T} (hx : x.Compatible) {Y₁ Y₂ W : C} {X : D}
    (f₁ : X ⟶ G.obj Y₁) (f₂ : X ⟶ G.obj Y₂) {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z} (hg₁ : T g₁) (hg₂ : T g₂)
    (p₁ : W ⟶ Y₁) (p₂ : W ⟶ Y₂) (hp : p₁ ≫ g₁ = p₂ ≫ g₂) (q : X ⟶ G.obj W)
    (h₁ : q ≫ G.map p₁ = f₁) (h₂ : q ≫ G.map p₂ = f₂) :
    ℱ.map f₁.op (x g₁ hg₁) = ℱ.map f₂.op (x g₂ hg₂) := by
  subst h₁ h₂
  have hc : ℱ.map (G.map p₁).op (x g₁ hg₁) = ℱ.map (G.map p₂).op (x g₂ hg₂) := hx p₁ p₂ hg₁ hg₂ hp
  rw [op_comp, op_comp, ℱ.map_comp, ℱ.map_comp]
  exact congrArg (ℱ.map q.op) hc

/-- Pullbacks in `P.CostructuredArrow ⊤ L X` are computed on underlying objects when `L` is
fully faithful and preserves pullbacks. -/
private theorem sec5m_incl_lift_gen {T : Type u₁} [Category.{v₁} T] {A : Type u₂} [Category.{v₂} A]
    (L : A ⥤ T) (P : MorphismProperty T) (X : T) [P.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P] [HasPullbacks A] [HasPullbacks T]
    [PreservesLimitsOfShape WalkingCospan L] [L.Full] [L.Faithful]
    {Y₁ Y₂ Z : P.CostructuredArrow ⊤ L X} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z) {B : A}
    (k₁ : B ⟶ Y₁.left) (k₂ : B ⟶ Y₂.left) (hk : k₁ ≫ g₁.left = k₂ ≫ g₂.left) :
    ∃ k : B ⟶ (pullback g₁ g₂).left,
      k ≫ (pullback.fst g₁ g₂).left = k₁ ∧ k ≫ (pullback.snd g₁ g₂).left = k₂ := by
  have hpb : IsPullback (L.map (pullback.fst g₁ g₂).left) (L.map (pullback.snd g₁ g₂).left)
      (L.map g₁.left) (L.map g₂.left) :=
    IsPullback.map (MorphismProperty.CostructuredArrow.forget P ⊤ L X ⋙
      CategoryTheory.CostructuredArrow.toOver L X ⋙ CategoryTheory.Over.forget X)
      (IsPullback.of_hasPullback g₁ g₂)
  have hk' : L.map k₁ ≫ L.map g₁.left = L.map k₂ ≫ L.map g₂.left := by
    rw [← L.map_comp, ← L.map_comp, hk]
  refine ⟨L.preimage (hpb.lift (L.map k₁) (L.map k₂) hk'), L.map_injective ?_, L.map_injective ?_⟩
  · rw [L.map_comp, L.map_preimage, hpb.lift_fst]
  · rw [L.map_comp, L.map_preimage, hpb.lift_snd]

end Sec5mInclGeneric

section Sec5mIncl

private theorem sec5m_incl_lift {T : Scheme.{0}} {Y₁ Y₂ Z : T.AffineEtale} (g₁ : Y₁ ⟶ Z)
    (g₂ : Y₂ ⟶ Z) {B : CommRingCatᵒᵖ} (k₁ : B ⟶ Y₁.left) (k₂ : B ⟶ Y₂.left)
    (hk : k₁ ≫ g₁.left = k₂ ≫ g₂.left) :
    ∃ k : B ⟶ (pullback g₁ g₂).left,
      k ≫ (pullback.fst g₁ g₂).left = k₁ ∧ k ≫ (pullback.snd g₁ g₂).left = k₂ := by
  have hE : MorphismProperty.IsStableUnderComposition @Etale.{0} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact sec5m_incl_lift_gen Scheme.Spec @Etale T g₁ g₂ k₁ k₂ hk

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

private theorem sec5m_incl_coverPreserving (P : SiteTriple f) :
    CoverPreserving (Scheme.AffineEtale.topology (fibreSpec P.R)) (siteTopology f) (fibreIncl P) where
  cover_preserve {V Sv} hSv := by
    refine (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ ?_
    exact hJ ((fibreIncl P).obj V) Sv hSv

private theorem sec5m_incl_compatiblePreserving (P : SiteTriple f) :
    CompatiblePreserving.{1} (siteTopology f) (fibreIncl P) where
  compatible ℱ Z T x hx Y₁ Y₂ Q f₁ f₂ g₁ g₂ hg₁ hg₂ hf := by
    have hφ : f₁.φ.comp (AlgHom.id S P.R) = f₂.φ.comp (AlgHom.id S P.R) :=
      congrArg SiteTriple.Hom.φ hf
    have hρ : f₁.ρ.comp (AlgHom.id S P.A) = f₂.ρ.comp (AlgHom.id S P.A) :=
      congrArg SiteTriple.Hom.ρ hf
    have hk : f₁.k ≫ g₁.left = f₂.k ≫ g₂.left := congrArg SiteTriple.Hom.k hf
    obtain ⟨k, hk₁, hk₂⟩ := sec5m_incl_lift g₁ g₂ f₁.k f₂.k hk
    have hW : Scheme.Spec.map (pullback.fst g₁ g₂).left ≫ Y₁.hom = (pullback g₁ g₂).hom :=
      CategoryTheory.Over.w ((Scheme.AffineEtale.Spec _).map (pullback.fst g₁ g₂)).hom
    have hcomm : Scheme.Spec.map k ≫ (pullback g₁ g₂).hom =
        Q.V.hom ≫ Spec.map (CommRingCat.ofHom (fibreHom f₁.φ)) := by
      rw [← hW, ← Category.assoc, ← Scheme.Spec.map_comp, hk₁]
      exact f₁.k_comm
    let q : Q ⟶ (fibreIncl P).obj (pullback g₁ g₂) :=
      ⟨f₁.φ, f₁.chart_comm, f₁.ρ, f₁.adm, k, hcomm⟩
    exact sec5m_incl_compatible (fibreIncl P) ℱ.obj hx f₁ f₂ hg₁ hg₂ (pullback.fst g₁ g₂)
      (pullback.snd g₁ g₂) pullback.condition q
      (SiteTriple.Hom.ext rfl rfl hk₁) (SiteTriple.Hom.ext hφ hρ hk₂)

private theorem sec5m_incl_isContinuous (P : SiteTriple f) :
    (fibreIncl P).IsContinuous (Scheme.AffineEtale.topology (fibreSpec P.R)) (siteTopology f) :=
  Functor.isContinuous_of_coverPreserving (sec5m_incl_compatiblePreserving P)
    (sec5m_incl_coverPreserving P)

end Sec5mIncl

/-! ### The finest topology making a functor cocontinuous (proof helper) -/

section Sec5mCocontGeneric

universe v₁ v₂ u₁ u₂

/-- The finest topology on the target for which a functor is cocontinuous. -/
private theorem sec5m_cocont_exists_top {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (J : GrothendieckTopology C) :
    ∃ K : GrothendieckTopology D, ∀ (X : D) (T : Sieve X),
      T ∈ K X ↔ ∀ (U : C) (g : F.obj U ⟶ X), (T.pullback g).functorPullback F ∈ J U := by
  refine ⟨{
    sieves := fun X ↦ {T | ∀ (U : C) (g : F.obj U ⟶ X), (T.pullback g).functorPullback F ∈ J U}
    top_mem' := fun X U g ↦ by
      rw [Sieve.pullback_top, Sieve.functorPullback_top]
      exact J.top_mem U
    pullback_stable' := fun X Y T k hT U g ↦ by
      rw [← Sieve.pullback_comp]
      exact hT U (g ≫ k)
    transitive' := fun X T hT R hR U g ↦ by
      refine J.transitive (hT U g) _ (fun U' u hu ↦ ?_)
      have h1 := hR hu U' (𝟙 _)
      rw [Sieve.pullback_id, Sieve.pullback_comp, Sieve.functorPullback_pullback] at h1
      exact h1 }, fun X T ↦ Iff.rfl⟩

end Sec5mCocontGeneric

/-! ### Lifting complexes of `Ŝ`-module sheaves -/

section LiftSheaves

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- Paper: Complete Proposition A.5.7.10, p. 547. Lifting the values of a sheaf of small `Ŝ`-modules to
`SU`-modules preserves the sheaf condition (`liftShSU` preserves limits). -/
theorem hasSheafCompose_liftShSU : J.HasSheafCompose liftShSU := by
  have : PreservesLimitsOfSize.{0, 1} liftSU := liftSU_preservesLimits
  have : PreservesLimitsOfSize.{0, 1} liftShSU := by
    unfold liftShSU
    infer_instance
  exact hasSheafCompose_of_preservesLimitsOfSize J

/-- Paper: Complete Proposition A.5.7.10, p. 547. Lifting sheaves of `Ŝ`-modules is additive. -/
theorem sheafCompose_liftShSU_additive :
    letI := hasSheafCompose_liftShSU J
    (sheafCompose J liftShSU).Additive := by
  have := hasSheafCompose_liftShSU J
  have : liftShSU.Additive := by
    unfold liftShSU liftSU
    infer_instance
  exact ⟨fun {P Q f g} ↦ by
    apply Sheaf.hom_ext
    ext X : 2
    exact liftShSU.map_add⟩

/-- Paper: Complete Proposition A.5.7.10, p. 547. Complexes of sheaves of small `Ŝ`-modules as complexes of
sheaves of `SU`-modules. -/
@[expose] def liftSheafCx :
    CochainComplex (Sheaf J (ModuleCat.{0} Sh)) ℤ ⥤ CochainComplex (Sheaf J (ModuleCat.{1} SU)) ℤ :=
  letI := hasSheafCompose_liftShSU J
  letI := sheafCompose_liftShSU_additive J
  (sheafCompose J liftShSU).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Paper: Complete Proposition A.5.7.10, p. 547, proof. A complex of `ℕ`-graded `S`-modules (in the universe of
the labels) as an object of the derived category of `SU`-modules (extension by zero to negative
degrees). -/
@[expose] def toSUDerived : CochainComplex (ModuleCat.{1} S) ℕ ⥤ DerivedCategory (ModuleCat.{1} SU) :=
  (ModuleCat.restrictScalars downSU).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

end LiftSheaves

/-! ### Definition 5.7.9: the product of the flag site with the small étale site -/

section FlagProduct

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.7.9, p. 547, `def:i46-flag-product`, ADI TeX lines 4656–4667. The data of
Definition 5.7.9: an affine étale chart `U = Spec R → X` over `S`, with a family of presentations
with
chosen equations of `R` indexed by `I`, its auxiliary étale coordinate map `C = S[t₁, …, t_d] → R`,
lifts and diagonal selectors, and the distinguished polynomial presentation `∗ ∈ I` with étale
coordinates `g` (Proposition 5.5.7, `FlagFamily`). -/
structure FlagChart (I : Type 1) where
  /-- The coordinate ring of `U`. -/
  R : CommAlgCat.{0} S
  /-- The étale chart `U = Spec R → X`. -/
  chart : Spec (CommRingCat.of R) ⟶ X
  /-- `U → X` is étale. -/
  etale : Etale chart
  /-- `U → X` is an `S`-morphism. -/
  over : chart ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S R))
  /-- The family of presentations with its distinguished polynomial presentation. -/
  D : FlagFamily R I

variable {f} {I : Type 1}

/-- Paper: Complete Definition A.5.7.9, p. 547. The affine chart `(R, g)` given by the étale coordinates at the
distinguished presentation. -/
@[expose] def FlagChart.affineChart (c : FlagChart f I) : AffineChart :=
  ⟨c.R, c.D.dimStar, c.D.chart⟩

/-- Paper: Complete Definition A.5.7.9, p. 547 ("to `(V, w)` assign `(U, T_w, V)`"). The object of `𝒯_X`
attached to an affine étale `V → U₀` and a sequence `w`. -/
@[expose] def FlagChart.triple (c : FlagChart f I) (V : (fibreSpec c.R).AffineEtale) (w : Word I) :
    SiteTriple f where
  R := c.R
  chart := c.chart
  etale := c.etale
  over := c.over
  A := CommAlgCat.of S (c.D.wordRing w)
  T := c.D.wordPres w
  V := V

/-- Paper: Complete Definition A.5.7.9, p. 547 ("the subsequence inclusions are admissible and hence define
restriction of the structure module"). An arrow `(V, w) → (V', w')` of `𝓕_{U,I}` (a map `V → V'`
and a subsequence inclusion `w' → w`) gives the arrow `(U, T_w, V) → (U, T_{w'}, V')` of `𝒯_X`
with the identity of `U` and the factor inclusion `A_{w'} → A_w`. -/
@[expose] def FlagChart.tripleMap (c : FlagChart f I) {V V' : (fibreSpec c.R).AffineEtale}
    {w w' : Word I} (u : V ⟶ V') (e : w' ⟶ w) : c.triple V w ⟶ c.triple V' w' :=
  ⟨AlgHom.id S c.R, (c.triple V w).id_conditions.1, c.D.wordMap e, c.D.wordMap_admissible e, u.left,
    (c.triple V w).fibre_condition u⟩

/-- Paper: Complete Definition A.5.7.9, p. 547. The arrows of `𝓕_{U,I}` act functorially. -/
theorem FlagChart.tripleMap_id_comp (c : FlagChart f I) :
    (∀ (V : (fibreSpec c.R).AffineEtale) (w : Word I), c.tripleMap (𝟙 V) (𝟙 w) = 𝟙 _) ∧
      ∀ {V V' V'' : (fibreSpec c.R).AffineEtale} {w w' w'' : Word I} (u : V ⟶ V') (u' : V' ⟶ V'')
        (e : w' ⟶ w) (e' : w'' ⟶ w'),
        c.tripleMap (u ≫ u') (e' ≫ e) = c.tripleMap u e ≫ c.tripleMap u' e' :=
  ⟨fun _ w ↦ SiteTriple.Hom.ext rfl (c.D.wordMap_id w) rfl,
    fun _ _ e e' ↦ SiteTriple.Hom.ext rfl (c.D.wordMap_comp e' e) rfl⟩

/-- Paper: Complete Definition A.5.7.9, p. 547, display (A.5.7.8). The functor `𝓕_{U,I} → 𝒯_X`,
`(V, w) ↦ (U, T_w, V)`, on `(affine étale U₀-schemes) × 𝒫_I` (`𝒫_I = (Word I)ᵒᵖ`). -/
@[expose] def FlagChart.toSite (c : FlagChart f I) :
    (fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ ⥤ SiteTriple f where
  obj x := c.triple x.1 x.2.unop
  map g := c.tripleMap g.1 g.2.unop
  map_id x := c.tripleMap_id_comp.1 x.1 x.2.unop
  map_comp g g' := c.tripleMap_id_comp.2 g.1 g'.1 g.2.unop g'.2.unop

/-- Paper: Complete Definition A.5.7.9, p. 547. The inclusion of the étale factor at a fixed sequence `w`. -/
@[expose] def flagSlice (R : CommAlgCat.{0} S) (I : Type 1) (w : Word I) :
    (fibreSpec R).AffineEtale ⥤ (fibreSpec R).AffineEtale × (Word I)ᵒᵖ :=
  (𝟭 _).prod' ((Functor.const _).obj (op w))

/-- Paper: Complete Definition A.5.7.9, p. 547 ("a covering on `𝓕_{U,I}` is an étale covering in the first
factor at a fixed sequence"). The topology of `𝓕_{U,I}` generated by these coverings. -/
@[expose] def flagProdTopology (R : CommAlgCat.{0} S) (I : Type 1) :
    GrothendieckTopology ((fibreSpec R).AffineEtale × (Word I)ᵒᵖ) :=
  sInf {J | ∀ (V : (fibreSpec R).AffineEtale) (w : Word I) (Sv : Sieve V),
    Sv ∈ Scheme.AffineEtale.topology (fibreSpec R) V →
      Sv.functorPushforward (flagSlice R I w) ∈ J ((flagSlice R I w).obj V)}

section Sec5mFlagHelpers

private theorem sec5m_pushforward_slice_iff (R : CommAlgCat.{0} S) (I : Type 1) (w : Word I)
    {V : (fibreSpec R).AffineEtale} (Sv : Sieve V)
    {Y : (fibreSpec R).AffineEtale × (Word I)ᵒᵖ} (g : Y ⟶ (flagSlice R I w).obj V) :
    (Sv.functorPushforward (flagSlice R I w)) g ↔ Sv g.1 := by
  constructor
  · rintro ⟨Z, a, k, ha, rfl⟩
    exact Sv.downward_closed ha k.1
  · intro hg
    exact ⟨Y.1, g.1, ((𝟙 Y.1, g.2) : Y ⟶ (flagSlice R I w).obj Y.1), hg,
      (Prod.ext (Category.id_comp _) (Category.comp_id _)).symm⟩

private theorem sec5m_pushforward_mem (R : CommAlgCat.{0} S) (I : Type 1) (w : Word I)
    {V : (fibreSpec R).AffineEtale} (Sv : Sieve V)
    (hSv : Sv ∈ Scheme.AffineEtale.topology (fibreSpec R) V) :
    Sv.functorPushforward (flagSlice R I w) ∈ flagProdTopology R I ((flagSlice R I w).obj V) := by
  rw [flagProdTopology, GrothendieckTopology.mem_sInf]
  exact fun J hJ ↦ hJ V w Sv hSv

/-- A presheaf of types on `𝓕_{U,I}` is a sheaf as soon as its restriction to every slice (fixed
sequence) is a sheaf on the affine étale site. -/
private theorem sec5m_isSheaf_of_slices (R : CommAlgCat.{0} S) (I : Type 1)
    (P : ((fibreSpec R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ Type 1)
    (hP : ∀ w : Word I, Presieve.IsSheaf (Scheme.AffineEtale.topology (fibreSpec R))
      ((flagSlice R I w).op ⋙ P)) :
    Presieve.IsSheaf (flagProdTopology R I) P := by
  have hle : flagProdTopology R I ≤ Sheaf.finestTopologySingle P := by
    refine sInf_le ?_
    intro V w Sv hSv Y g
    refine sec5m_isSheafFor_of_slice P _ (Sv.pullback g.1) (fun {Z} q ↦ ?_)
      (hP Y.2.unop _ ((Scheme.AffineEtale.topology (fibreSpec R)).pullback_stable g.1 hSv))
    exact sec5m_pushforward_slice_iff R I w Sv (q ≫ g)
  intro X T hT
  have := hle _ hT X (𝟙 X)
  rwa [Sieve.pullback_id] at this

end Sec5mFlagHelpers

/-- Paper: Complete Definition A.5.7.9, p. 547, display (A.5.7.8). The projection `p_{U,I} : 𝓕_{U,I} → (U₀)_ét`
forgetting the sequence. -/
@[expose] def flagProj (R : CommAlgCat.{0} S) (I : Type 1) :
    (fibreSpec R).AffineEtale × (Word I)ᵒᵖ ⥤ (fibreSpec R).Etale :=
  CategoryTheory.Prod.fst _ _ ⋙ Scheme.AffineEtale.Spec (fibreSpec R)

/-- Paper: Complete Definition A.5.7.9, p. 547. The projection `p_{U,I}` is continuous. -/
theorem flagProj_isContinuous (R : CommAlgCat.{0} S) (I : Type 1) :
    (flagProj R I).IsContinuous (flagProdTopology R I) (fibreSpec R).smallEtaleTopology :=
  ⟨fun G ↦ sec5m_isSheaf_of_slices R I _ (fun _ ↦
    Functor.op_comp_isSheaf_of_types (Scheme.AffineEtale.Spec (fibreSpec R))
      (Scheme.AffineEtale.topology (fibreSpec R)) (fibreSpec R).smallEtaleTopology G)⟩

/-- Paper: Complete Definition A.5.7.9, p. 547. The projection `p_{U,I}` is cocontinuous (coverings keep the
sequence fixed), so its direct image is the sheaf right Kan extension. -/
theorem flagProj_isCocontinuous (R : CommAlgCat.{0} S) (I : Type 1) :
    (flagProj R I).IsCocontinuous (flagProdTopology R I) (fibreSpec R).smallEtaleTopology := by
  refine ⟨fun {U} {T} hT ↦ ?_⟩
  have h1 : T.functorPullback (Scheme.AffineEtale.Spec (fibreSpec R)) ∈
      Scheme.AffineEtale.topology (fibreSpec R) U.1 :=
    Functor.cover_lift (Scheme.AffineEtale.Spec (fibreSpec R)) _ _ hT
  refine (flagProdTopology R I).superset_covering ?_
    (sec5m_pushforward_mem R I U.2.unop _ h1)
  intro Y g hg
  exact (sec5m_pushforward_slice_iff R I U.2.unop _ g).1 hg

/-- Paper: Complete Definition A.5.7.9, p. 547. The right Kan extensions defining `p_{U,I,*}` exist. -/
theorem flagProj_hasRan (R : CommAlgCat.{0} S) (I : Type 1)
    (F : ((fibreSpec R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} SU) :
    (flagProj R I).op.HasPointwiseRightKanExtension F := by
  have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} SU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
  infer_instance

/-- Paper: Complete Definition A.5.7.9, p. 547. The inverse image `p_{U,I}⁻¹`. -/
@[expose] def flagInverse (R : CommAlgCat.{0} S) (I : Type 1) :
    Sheaf (fibreSpec R).smallEtaleTopology (ModuleCat.{1} SU) ⥤
      Sheaf (flagProdTopology R I) (ModuleCat.{1} SU) :=
  letI := flagProj_isContinuous R I
  (flagProj R I).sheafPushforwardContinuous (ModuleCat.{1} SU) (flagProdTopology R I)
    (fibreSpec R).smallEtaleTopology

/-- Paper: Complete Definition A.5.7.9 and Proposition A.5.7.10, p. 547. The direct image `p_{U,I,*}`. -/
@[expose] def flagDirect (R : CommAlgCat.{0} S) (I : Type 1) :
    Sheaf (flagProdTopology R I) (ModuleCat.{1} SU) ⥤
      Sheaf (fibreSpec R).smallEtaleTopology (ModuleCat.{1} SU) :=
  letI := flagProj_isCocontinuous R I
  letI := flagProj_hasRan R I
  (flagProj R I).sheafPushforwardCocontinuous (ModuleCat.{1} SU) (flagProdTopology R I)
    (fibreSpec R).smallEtaleTopology

/-- Paper: Complete Definition A.5.7.9, p. 547. The adjunction `p_{U,I}⁻¹ ⊣ p_{U,I,*}`. -/
@[expose] def flagAdjunction (R : CommAlgCat.{0} S) (I : Type 1) : flagInverse R I ⊣ flagDirect R I :=
  letI := flagProj_isContinuous R I
  letI := flagProj_isCocontinuous R I
  letI := flagProj_hasRan R I
  (flagProj R I).sheafAdjunctionCocontinuous (ModuleCat.{1} SU) (flagProdTopology R I)
    (fibreSpec R).smallEtaleTopology

/-- Paper: Complete Proposition A.5.7.10, p. 547. The direct image `p_{U,I,*}` is additive (a right adjoint). -/
theorem flagDirect_additive (R : CommAlgCat.{0} S) (I : Type 1) : (flagDirect R I).Additive := by
  have : (flagDirect R I).IsRightAdjoint := (flagAdjunction R I).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- Paper: Complete Definition A.5.7.9, p. 547 ("define restriction of the structure module to `𝓕_{U,I}`"). The
functor `𝓕_{U,I} → 𝒯_X` is continuous, so restriction preserves sheaves. -/
theorem FlagChart.toSite_isContinuous (c : FlagChart f I) :
    c.toSite.IsContinuous (flagProdTopology c.R I) (siteTopology f) := by
  refine ⟨fun G ↦ sec5m_isSheaf_of_slices c.R I _ (fun w V Sv hSv ↦ ?_)⟩
  have : (fibreIncl (c.triple V w)).IsContinuous (Scheme.AffineEtale.topology (fibreSpec c.R))
      (siteTopology f) := sec5m_incl_isContinuous (c.triple V w)
  have hsh := Functor.op_comp_isSheaf_of_types (fibreIncl (c.triple V w))
    (Scheme.AffineEtale.topology (fibreSpec c.R)) (siteTopology f) G
  let e : fibreIncl (c.triple V w) ≅ flagSlice c.R I w ⋙ c.toSite :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {V₁ V₂} u ↦ by
      have hu : (fibreIncl (c.triple V w)).map u = (flagSlice c.R I w ⋙ c.toSite).map u :=
        SiteTriple.Hom.ext rfl (c.D.wordMap_id w).symm rfl
      exact (Category.comp_id _).trans (hu.trans (Category.id_comp _).symm))
  exact Presieve.isSheaf_iso _ (Functor.isoWhiskerRight (NatIso.op e).symm G.obj) hsh Sv hSv

/-- Paper: Complete Definition A.5.7.9, p. 547. Restriction `G ↦ G|_{𝓕_{U,I}}` of sheaves on `𝒯_X`. -/
@[expose] def FlagChart.restrict (c : FlagChart f I) :
    Sheaf (siteTopology f) (ModuleCat.{1} SU) ⥤ Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU) :=
  letI := c.toSite_isContinuous
  c.toSite.sheafPushforwardContinuous (ModuleCat.{1} SU) (flagProdTopology c.R I) (siteTopology f)

/-- Paper: Complete Proposition A.5.7.10, p. 547, proof ("restriction to these sequence objects is exact on
abelian sheaves"). Restriction to `𝓕_{U,I}` is additive. -/
theorem FlagChart.restrict_additive (c : FlagChart f I) : c.restrict.Additive :=
  ⟨fun {P Q f g} ↦ by
    apply Sheaf.hom_ext
    rfl⟩

/-- Paper: Complete (A.5.7.11), p. 548, ADI TeX lines 4769–4771 ("Restriction to these sequence objects is exact on
abelian sheaves"). Restriction to `𝓕_{U,I}` preserves finite limits. -/
theorem FlagChart.restrict_preservesFiniteLimits (c : FlagChart f I) :
    PreservesFiniteLimits c.restrict := by
  have := c.toSite_isContinuous
  have : (c.toSite.sheafPushforwardContinuous (ModuleCat.{1} SU) (flagProdTopology c.R I)
      (siteTopology f)).IsRightAdjoint := inferInstance
  unfold FlagChart.restrict
  infer_instance

section Sec5mCocont

/-- Pointwise description of the covering sieves of the small étale site. -/
private theorem sec5m_cocont_mem_etale (T : Scheme.{0}) (W : T.Etale) (R : Sieve W) :
    R ∈ T.smallEtaleTopology W ↔ ∀ x : W.left, ∃ (Y : T.Etale) (g : Y ⟶ W) (y : Y.left),
      R g ∧ Etale g.left ∧ g.left y = x := by
  have hE : MorphismProperty.IsStableUnderComposition @Etale.{0} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have heq := Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
    (P := @Etale) (Q := @Etale) T le_rfl
  exact (iff_of_eq (congrArg (fun K : GrothendieckTopology T.Etale ↦ R ∈ K W) heq)).trans
    (Scheme.mem_toGrothendieck_smallPretopology W R)

/-- Base change of an affine étale covering sieve along an arbitrary map of affine schemes. -/
private theorem sec5m_cocont_baseChange {T T' : Scheme.{0}} {V : T.AffineEtale}
    {V' : T'.AffineEtale} (k : V'.left ⟶ V.left) (Sv : Sieve V)
    (hSv : Sv ∈ Scheme.AffineEtale.topology T V) :
    ∃ Sv' : Sieve V', Sv' ∈ Scheme.AffineEtale.topology T' V' ∧
      ∀ {V'' : T'.AffineEtale} (u : V'' ⟶ V'), Sv' u →
        ∃ (Vᵢ : T.AffineEtale) (a : Vᵢ ⟶ V) (j : V''.left ⟶ Vᵢ.left),
          Sv a ∧ u.left ≫ k = j ≫ a.left := by
  let Sv' : Sieve V' :=
    { arrows := fun V'' u ↦ ∃ (Vᵢ : T.AffineEtale) (a : Vᵢ ⟶ V) (j : V''.left ⟶ Vᵢ.left),
        Sv a ∧ u.left ≫ k = j ≫ a.left
      downward_closed := by
        rintro Y Z u ⟨Vᵢ, a, j, ha, e⟩ v
        refine ⟨Vᵢ, a, v.left ≫ j, ha, ?_⟩
        change (v.left ≫ u.left) ≫ k = (v.left ≫ j) ≫ a.left
        rw [Category.assoc, e, Category.assoc] }
  refine ⟨Sv', ?_, fun u hu ↦ hu⟩
  have hSv1 : Sv.functorPushforward (Scheme.AffineEtale.Spec T) ∈
      T.smallEtaleTopology ((Scheme.AffineEtale.Spec T).obj V) :=
    (Functor.functorPushforward_mem_iff (J := Scheme.AffineEtale.topology T)
      (K := T.smallEtaleTopology) (G := Scheme.AffineEtale.Spec T)).2 hSv
  refine (Functor.functorPushforward_mem_iff (J := Scheme.AffineEtale.topology T')
      (K := T'.smallEtaleTopology) (G := Scheme.AffineEtale.Spec T')).1 ?_
  rw [sec5m_cocont_mem_etale] at hSv1 ⊢
  intro x'
  obtain ⟨Y, fY, y, ⟨Vᵢ, a, p, ha, rfl⟩, -, hy⟩ := hSv1 ((Scheme.Spec.map k) x')
  have hEa : Etale (Scheme.Spec.map a.left) :=
    inferInstanceAs (Etale ((Scheme.AffineEtale.Spec T).map a).left)
  have hpb : IsPullback (Scheme.Spec.map (pullback.fst k a.left))
      (Scheme.Spec.map (pullback.snd k a.left)) (Scheme.Spec.map k) (Scheme.Spec.map a.left) :=
    IsPullback.map Scheme.Spec (IsPullback.of_hasPullback k a.left)
  have hEfst : Etale (Scheme.Spec.map (pullback.fst k a.left)) :=
    MorphismProperty.of_isPullback (P := @Etale) hpb.flip hEa
  have hEV' : Etale V'.hom := V'.prop
  have hEcomp : Etale (Scheme.Spec.map (pullback.fst k a.left) ≫ V'.hom) := inferInstance
  let V'' : T'.AffineEtale :=
    @Scheme.AffineEtale.mk T' (pullback k a.left).unop
      (Scheme.Spec.map (pullback.fst k a.left) ≫ V'.hom) hEcomp
  let u : V'' ⟶ V' := MorphismProperty.CostructuredArrow.homMk (pullback.fst k a.left) trivial rfl
  have hu : Sv' u := ⟨Vᵢ, a, pullback.snd k a.left, ha, pullback.condition⟩
  have hxy : (Scheme.Spec.map k) x' = (Scheme.Spec.map a.left) (p.left y) := hy.symm
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback x' (p.left y) hxy
  refine ⟨(Scheme.AffineEtale.Spec T').obj V'', (Scheme.AffineEtale.Spec T').map u,
    hpb.isoPullback.inv z, Sieve.image_mem_functorPushforward _ _ hu, hEfst, ?_⟩
  have h2 : hpb.isoPullback.inv ≫ Scheme.Spec.map (pullback.fst k a.left) =
      pullback.fst (Scheme.Spec.map k) (Scheme.Spec.map a.left) := hpb.isoPullback_inv_fst
  have h3 : (Scheme.Spec.map (pullback.fst k a.left)) (hpb.isoPullback.inv z) =
      (pullback.fst (Scheme.Spec.map k) (Scheme.Spec.map a.left)) z := by
    rw [← h2]
    rfl
  exact h3.trans hz1

private theorem sec5m_cocont_core (c : FlagChart f I) (P : SiteTriple f) (Sv : Sieve P.V)
    (hSv : Sv ∈ Scheme.AffineEtale.topology (fibreSpec P.R) P.V)
    (U : (fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)
    (g : c.toSite.obj U ⟶ (fibreIncl P).obj P.V) :
    ((Sv.functorPushforward (fibreIncl P)).pullback g).functorPullback c.toSite ∈
      flagProdTopology c.R I U := by
  obtain ⟨Sv', hSv', hfac⟩ := sec5m_cocont_baseChange (V' := U.1) g.k Sv hSv
  refine (flagProdTopology c.R I).superset_covering ?_
    (sec5m_pushforward_mem c.R I U.2.unop Sv' hSv')
  intro Y q hq
  have hq1 : Sv' q.1 := (sec5m_pushforward_slice_iff c.R I U.2.unop Sv' q).1 hq
  obtain ⟨Vᵢ, a, j, ha, hj⟩ := hfac q.1 hq1
  let m : c.toSite.obj Y ⟶ (fibreIncl P).obj P.V := c.toSite.map q ≫ g
  have hmk : m.k = j ≫ a.left := hj
  have hW : Scheme.Spec.map a.left ≫ P.V.hom = Vᵢ.hom :=
    CategoryTheory.Over.w ((Scheme.AffineEtale.Spec _).map a).hom
  have hcomm : Scheme.Spec.map j ≫ Vᵢ.hom =
      (c.toSite.obj Y).V.hom ≫ Spec.map (CommRingCat.ofHom (fibreHom m.φ)) :=
    (congrArg (Scheme.Spec.map j ≫ ·) hW).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.V.hom) ((Scheme.Spec.map_comp j a.left).symm.trans
        (congrArg Scheme.Spec.map hmk.symm))).trans m.k_comm))
  let hh : c.toSite.obj Y ⟶ (fibreIncl P).obj Vᵢ := ⟨m.φ, m.chart_comm, m.ρ, m.adm, j, hcomm⟩
  exact ⟨Vᵢ, a, hh, ha, SiteTriple.Hom.ext rfl rfl hmk⟩

private theorem sec5m_cocont_toSite (c : FlagChart f I) :
    c.toSite.IsCocontinuous (flagProdTopology c.R I) (siteTopology f) := by
  obtain ⟨K, hK⟩ := sec5m_cocont_exists_top c.toSite (flagProdTopology c.R I)
  have hle : siteTopology f ≤ K :=
    sInf_le (fun P Sv hSv ↦ (hK _ _).2 (fun U g ↦ sec5m_cocont_core c P Sv hSv U g))
  refine ⟨fun {U} {T} hT ↦ ?_⟩
  have h1 := (hK _ _).1 (hle _ hT) U (𝟙 _)
  rwa [Sieve.pullback_id] at h1

end Sec5mCocont

/-- Paper: Complete (A.5.7.11), p. 548, ADI TeX lines 4769–4771 ("A locally surjective map remains locally
surjective since the covering families keep the ambient fixed"). Restriction to `𝓕_{U,I}`
preserves finite colimits. -/
theorem FlagChart.restrict_preservesFiniteColimits (c : FlagChart f I) :
    PreservesFiniteColimits c.restrict := by
  have := c.toSite_isContinuous
  have := sec5m_cocont_toSite c
  have hRan : ∀ F : ((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} SU,
      c.toSite.op.HasPointwiseRightKanExtension F := by
    intro F
    have : HasLimitsOfSize.{0, 1} (ModuleCat.{1} SU) := hasLimitsOfSizeShrink.{0, 1, 1, 1} _
    infer_instance
  have : c.restrict.IsLeftAdjoint :=
    (c.toSite.sheafAdjunctionCocontinuous (ModuleCat.{1} SU) (flagProdTopology c.R I)
      (siteTopology f)).isLeftAdjoint
  infer_instance

/-- Paper: Complete Proposition A.5.7.10, p. 547, display (ADI 5.7.9). The tower `n ↦ 𝒪_{q;n+1,n+1}|_{𝓕_{U,I}}` (the
cofinal diagonal of the precisions `(m, N)`). -/
@[expose] def FlagChart.tower (c : FlagChart f I) :
    ℕᵒᵖ ⥤ Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU) :=
  diagTowerSheaf f ⋙ c.restrict

/-- Paper: Complete Proposition A.5.7.10, p. 547, proof, display (ADI 5.7.10). For an affine étale `V → U₀` and a
precision `(m, N)`, the diagram of sequences `w ↦ 𝒪_{q;m,N}(U, T_w, V)`. -/
@[expose] def FlagChart.wordsAt (c : FlagChart f I) (V : (fibreSpec c.R).AffineEtale) (p : Precision) :
    Word I ⥤ ModuleCat.{0} S :=
  (((Functor.const (Word I)ᵒᵖ).obj V).prod' (𝟭 _) ⋙ c.toSite).rightOp ⋙
    (structureSystem f).obj (op p)

/-- Paper: Complete Proposition A.5.7.10, p. 547. The structure sheaf `𝒪_{q;m,N}|_{𝓕_{U,I}}` at a precision
`(m, N)`, restricted to the flag product. -/
@[expose] def FlagChart.levelAt (c : FlagChart f I) (p : Precision) :
    Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU) :=
  c.restrict.obj ⟨(structureSystem f).obj (op p) ⋙ liftSU, structureSystem_isSheaf f _⟩

/-- Paper: Complete Proposition A.5.7.10, p. 547, proof. For an affine étale `V → U₀`, the diagram of sequences
`w ↦ 𝒪_q(U, T_w, V)` of completed coefficients. -/
@[expose] def FlagChart.wordCompleted (c : FlagChart f I) (V : (fibreSpec c.R).AffineEtale) :
    Word I ⥤ ModuleCat.{0} S :=
  (((Functor.const (Word I)ᵒᵖ).obj V).prod' (𝟭 _) ⋙ c.toSite).rightOp ⋙ completedSheaf f

end FlagProduct

/-! ### Proposition 5.7.10: the direct image for a family of flags -/

section FlagDirectImage

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Proposition A.5.7.10, p. 547, with Proposition 3.5.3 (section characterization, a component
of `jacksonSheaf`). A K-injective complex on `(U₀)_ét` whose derived sections on every étale chart
`Y` over `U` with the inherited parameters are the completed Jackson complex `q-Ω^•_{Y}` of those
parameters. -/
@[expose] def IsJacksonComplex (c : FlagChart f I)
    (Ig : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) : Prop :=
  Ig.IsKInjective ∧ ∀ (Y : AffineChart) (φ : c.affineChart.ring →ₐ[S] Y.ring)
    (hφ : EtaleSite.Inherited c.affineChart Y φ),
    Nonempty (EtaleSite.sections Ig
      (@Scheme.Etale.mk _ _ (EtaleSite.fibreMap φ) (EtaleSite.etale_fibreMap φ hφ)) ≅ Y.object)

/-- Paper: Complete Proposition A.5.7.10, p. 547, with Proposition 3.5.3. A complex with the section
characterization `IsJacksonComplex` exists. -/
theorem exists_jacksonComplex (c : FlagChart f I) : ∃ Ig, IsJacksonComplex c Ig := by
  obtain ⟨Ig, hK, hs⟩ := EtaleSite.inherited_descent c.affineChart
  exact ⟨Ig, hK, hs⟩

/-- Paper: Complete Proposition A.5.7.10, p. 547, ADI TeX lines 4672–4673 ("`ℒ_g` the complex on `(U₀)_ét` given
by the Jackson differential in the parameters of `g` and their étale pullbacks"), with Proposition
3.5.3 and Definition 3.6.7. `Ig` represents `ℒ_g`: it is K-injective with the Jackson complexes as
derived sections on inherited charts (`IsJacksonComplex`), and it receives a quasi-isomorphism from
the augmented chart sheaf `EtaleSite.AugmentedChart` of the chart `(R, g)` (which fixes the
restriction maps and the formal lifts of all affine étale objects of `(U₀)_ét`). -/
@[expose] def jacksonSheaf (c : FlagChart f I)
    (Ig : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) : Prop :=
  IsJacksonComplex c Ig ∧
    ∃ (Ω : EtaleSite.OrdinaryForms (fibreSpec c.R))
      (L : EtaleSite.AugmentedChart c.affineChart Ω)
      (r : L.object.left.extend ComplexShape.embeddingUpNat ⟶ Ig), QuasiIso r

/-- Paper: Complete Proposition A.5.7.10, p. 547, proof, display (ADI 5.7.10), ADI TeX lines 4684–4700. For `X` smooth
over `S` and every positive precision `(m, N)`: derived sections of
`Rp_{U,I,*}(𝒪_{q;m,N}|_{𝓕_{U,I}})` on an affine `V → U₀` are computed by the alternating sequence
complex with degree `j` term `∏_{w ∈ I^{j+1}} 𝒪_{q;m,N}(U, T_w, V)`: for every K-injective
resolution `𝒪_{q;m,N}|_{𝓕_{U,I}} → J`, the sections of `p_{U,I,*} J` on `V` are, in the derived
category, the alternating complex of `w ↦ 𝒪_{q;m,N}(U, T_w, V)`. -/
theorem flagSections (_hf : Smooth f) (c : FlagChart f I) (m N : ℕ+)
    (J : CochainComplex (Sheaf (flagProdTopology c.R I) (ModuleCat.{1} SU)) ℤ)
    (r : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (c.levelAt (Precision.mk m N)) ⟶ J)
    (_hr : QuasiIso r) (_hJ : J.IsKInjective) (V : (fibreSpec c.R).AffineEtale) :
    letI := flagDirect_additive c.R I
    Nonempty (DerivedCategory.Q.obj
        ((((sheafSections _ _).obj (op ((Scheme.AffineEtale.Spec _).obj V))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (((flagDirect c.R I).mapHomologicalComplex _).obj J)) ≅
      toSUDerived.obj (altComplex (c.wordsAt V (Precision.mk m N)))) := by
  sorry

/-- Paper: Complete Proposition A.5.7.10, p. 547, proof, ADI TeX lines 4702–4719 (proof step, not the printed
assertion). For `X` smooth over `S`, a subfamily `I' ⊆ I` containing `∗` (an injective relabelling
`σ` whose image contains `∗`) and an affine `V → U₀`: restriction of the alternating complexes of
the completed coefficients `w ↦ 𝒪_q(U, T_w, V)` to the relabelled sequences is a
quasi-isomorphism. The printed subfamily assertion, a statement about the derived limits and the
map induced by restriction of the derived direct images, is `flagComparison` (`Sec5n`). -/
theorem flagSubfamily (_hf : Smooth f) (c : FlagChart f I) {I' : Type 1} (σ : I' → I)
    (hσ : Function.Injective σ) (hstar : c.D.star ∈ Set.range σ) (V : (fibreSpec c.R).AffineEtale) :
    QuasiIso (altRestrict σ (c.wordCompleted V)) := by
  sorry

/-- Paper: Complete Definition A.5.7.9 and Proposition A.5.7.10, p. 547 (joint non-vacuity). Over the affine line
`X = Spec S[x]` (smooth over `S`) there are a flag chart with two labels, the subfamily `{∗}`
satisfying the hypotheses of `flagSubfamily`, an affine `V → U₀` at which the restriction of
alternating complexes is nonzero in degree zero, a representative `Ig` of `ℒ_g` (`jacksonSheaf`),
and a K-injective resolution `r` of `𝒪_{q;1,2}|_{𝓕_{U,I}}` (an off-diagonal precision, as in the
hypotheses of `flagSections`), with a nonzero coefficient module on the one-letter sequence `∗`. -/
theorem flag_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S P[1]))
    ∃ (c : FlagChart f (ULift.{1} Bool)) (σ : PUnit.{2} → ULift.{1} Bool)
      (V : (fibreSpec c.R).AffineEtale)
      (Ig : CochainComplex (Sheaf (fibreSpec c.R).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
      (J : CochainComplex (Sheaf (flagProdTopology c.R (ULift.{1} Bool)) (ModuleCat.{1} SU)) ℤ)
      (r : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (c.levelAt (Precision.mk 1 2)) ⟶ J),
      Smooth f ∧ Function.Injective σ ∧ c.D.star ∈ Set.range σ ∧
      (altRestrict σ (c.wordCompleted V)).f 0 ≠ 0 ∧ jacksonSheaf c Ig ∧
      QuasiIso r ∧ J.IsKInjective ∧
      Nontrivial ((c.wordsAt V (Precision.mk 1 2)).obj ⟨0, fun _ ↦ c.D.star⟩) := by
  sorry

end FlagDirectImage

end Masullo.ADI.Globalization
