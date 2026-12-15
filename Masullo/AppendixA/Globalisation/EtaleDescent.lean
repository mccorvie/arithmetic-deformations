module

public import Masullo.AppendixA.Globalisation.AffineBasisSections
import Masullo.AppendixA.Globalisation.EtaleDescent_Imports

/-! Complete, Appendix A.

ADI v1, §5.8.1, pp. 75–76 (TeX lines 5224–5345): Definition 5.8.18
(`def:i46-global-complexes`, TeX 5224–5240) with the comparisons stated after it, Proposition 5.8.19
(`prop:globalCechAlexanderdescent`, TeX 5243–5293), Lemma 5.8.20 (`lem:i46-two-open`, TeX
5295–5321) and Example 5.8.1 ("A nonaffine overlap", TeX 5323–5345).

Conventions are those of `Sec5t`. In addition:
* The prescribed affine comparisons of `𝒦_V` are a strict roof `RΓ(U₀, 𝒦_V) ← Z → 𝒬(U)` of
  `𝓑(V)^op`-diagrams of objectwise quasi-isomorphisms whose components are the chosen chart
  identifications `M.chartIso` followed by the specified limit components `isLimitComponent` and the
  change of coordinates `AffineChart.change` (`IsChartRoof`).
* "If resolutions are chosen separately on the members of a hypercover, use these equivalences to
  transport the augmented diagram of `𝒬` to the `A_q`" (TeX 5236–5240): the augmented diagram on
  `X_ét` is one strict presheaf `A` of complexes of `A`-modules, equivalent as a diagram (in the
  localized diagram category) to `W ↦ RΓ(W₀, 𝒦_X)`, whose value at every `U` is, in `D(A)`,
  `A_q(U)` for *every* choice of resolution data on `U` (`IsTransported`). Proposition 5.8.19 and
  Lemma 5.8.20 are stated for such a transported diagram. Hypercovers are encoded by `localFill`
  as in `Sec5i`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone diagramEquivalences derivedConst)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Definition 5.8.18: the two complexes on a smooth scheme -/

section GlobalComplexes

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.8.18, p. 556, display (A.5.8.20), second complex. `C_q(V) = RΓ(V₀, 𝒦_V)`,
the sections over `V₀` of the K-injective model `M.I` of `𝒦_V`. -/
@[expose] def Cq (M : GlobalModel f) : CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (secFunctor Sh M.I).obj (op (topEtale _))

/-- Paper: Complete Definition A.5.8.18, p. 556, display (A.5.8.20), first complex.
`A_q(V) = RΓ(𝒫_V^prec, 𝒪^res)`, computed on a K-injective resolution `I` of `𝒪^res` as the
sections over `V₀` of its direct image `(πρ)_* I`. -/
@[expose] def Aq (F : ResolutionCover f)
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ) :
    CochainComplex (ModuleCat.{1} ShU) ℤ :=
  letI := precDirect_additive F
  (secFunctor ShU (((precDirect F).mapHomologicalComplex _).obj I)).obj (op (topEtale _))

/-- Paper: Complete Definition A.5.8.18, p. 556, TeX 5224–5240 ("Projection to its global index `G` gives
`A_q(V) ≃ C_q(V)`"). For `V` smooth over `S`, resolution data and the structure module, and every
K-injective resolution `𝒪^res → I` on `𝒫_V^prec`, `A_q(V)` is isomorphic in `D(A)` to `C_q(V)`
(with coefficients lifted along `Ŝ → A`, `hatCx`). The identification is the one obtained from the
projection to `G` (`BranchClaim`, its cone at the index `G` over `V₀`), Dold–Kan normalization of
`Γ(C_m)` and the derived limit over `m` of the killed tower `C_m` representing `𝒦_V ⊗^L A_m`.

Deviation: only the existence of the isomorphism is stated; the identification of the specific
composite (G-cone, normalization, completion) is recorded in `BranchClaim` and `ResolutionData`
but not yet as an equation on this isomorphism. -/
theorem aq_cq (_hf : Smooth f) (F : ResolutionCover f) (M : GlobalModel f)
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (_hO : IsPrecisionStructure D O)
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    (r : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj O ⟶ I) (_hr : QuasiIso r)
    (_hI : I.IsKInjective) :
    Nonempty (DerivedCategory.Q.obj (Aq F I) ≅
      DerivedCategory.Q.obj ((secFunctor ShU ((hatCx _).obj M.I)).obj (op (topEtale _)))) := by
  sorry

/-- Paper: Complete Definition A.5.8.18, p. 556, TeX 5233–5236 ("Formula (ADI 5.8.16) applied to `𝒦_V`, with its
prescribed affine comparisons"), and Theorem 5.8.21, p. 76, display (5.8.26). A strict roof
`RΓ(U₀, 𝒦_V) ←l− Z −r→ 𝒬(U)` of `𝓑(V)^op`-diagrams realizes the prescribed affine comparisons: both
legs are objectwise quasi-isomorphisms, and at every member `U = (R, g)` of the basis the induced
isomorphism in `D(Ŝ)` is the chart identification `M.chartIso` followed by the inverse of the
specified limit component `a` (`isLimitComponent`) and the change of coordinates from the chosen
coordinates of `R` to `g` (`AffineChart.change`). -/
@[expose] def IsChartRoof (M : GlobalModel f) {Ch : Choices} (K : KanModel Ch)
    (a : completedDiagram K ≅ toAffineChart Ch ⋙ AffineChart.functor)
    (Z : (Basis f)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (l : Z ⟶ (basisFibre f).op ⋙ secFunctor Sh M.I) (r : Z ⟶ basisDiagram f K) : Prop :=
  (∀ R hr, isLimitComponent K R hr (a.app R)) ∧
    ∀ c : Basis f, QuasiIso (l.app (op c)) ∧ QuasiIso (r.app (op c)) ∧
      DerivedCategory.Q.map (l.app (op c)) ≫ (M.chartIso c).hom =
        DerivedCategory.Q.map (r.app (op c)) ≫ a.hom.app ((basisAff f).obj (op c)) ≫
          AffineChart.change (Ch.chart ((basisAff f).obj (op c))) c.chart

/-- Paper: Complete Definition A.5.8.18, p. 556, and Theorem 5.8.21, p. 76. A chart roof (`IsChartRoof`)
exists. -/
@[expose] def ChartRoof (M : GlobalModel f) {Ch : Choices} (K : KanModel Ch) : Prop :=
  ∃ (a : completedDiagram K ≅ toAffineChart Ch ⋙ AffineChart.functor)
    (Z : (Basis f)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (l : Z ⟶ (basisFibre f).op ⋙ secFunctor Sh M.I) (r : Z ⟶ basisDiagram f K),
    IsChartRoof M K a Z l r

/-- Paper: Complete Definition A.5.8.18, p. 556, TeX 5233–5236 ("Formula (ADI 5.8.16) applied to `𝒦_V`, with its
prescribed affine comparisons, identifies `C_q(V)` with `𝒬(V)`"). For `V` smooth over `S`, a model
`M` of `𝒦_V`, a coherent Kan model and a chart roof `(a, Z, l, r)`, the restriction cone
`C_q(V) → RΓ(U₀, 𝒦_V)` over the basis, transported along the roof to the diagram `U ↦ 𝒬(U)` (in
the localized diagram category), is universal: `C_q(V) = R lim_{U ∈ 𝓑(V)^op} 𝒬(U) = 𝒬(V)` through
the prescribed comparisons. -/
theorem cq_basis (_hf : Smooth f) (M : GlobalModel f) {Ch : Choices} (K : KanModel Ch)
    (_H : Coherent K) (a : completedDiagram K ≅ toAffineChart Ch ⋙ AffineChart.functor)
    (Z : (Basis f)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (l : Z ⟶ (basisFibre f).op ⋙ secFunctor Sh M.I) (r : Z ⟶ basisDiagram f K)
    (hR : IsChartRoof M K a Z l r) :
    let D := diagramEquivalences (qis Sh) (Basis f)ᵒᵖ
    let fac : (qis Sh).Q ⋙ derivedConst (qis Sh) (Basis f)ᵒᵖ = Functor.const _ ⋙ D.Q :=
      Localization.Construction.fac _ _
    let ρ : (Functor.const (Basis f)ᵒᵖ).obj (Cq M) ⟶ (basisFibre f).op ⋙ secFunctor Sh M.I :=
      (Functor.constComp _ _ (secFunctor Sh M.I)).inv ≫
        Functor.whiskerRight (basisAug f) (secFunctor Sh M.I)
    let hl : D l := fun c ↦ (hR.2 c.unop).1
    IsUniversalCone (D := basisDiagram f K) (Q := Cq M)
      (eqToHom (Functor.congr_obj fac (Cq M)) ≫ D.Q.map ρ ≫ (Localization.isoOfHom D.Q D l hl).inv ≫
        D.Q.map r) := by
  sorry

end GlobalComplexes

/-! ### Proposition 5.8.19 and Lemma 5.8.20: étale descent -/

section EtaleDescent

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Proposition A.5.8.19, p. 556 (proof: "`U_{n,0} = U_n ×_X X₀`"). Base change
`W ↦ W ×_X X₀` from the small étale site of `X` to that of `X₀`. -/
@[expose] def fibreEtale : X.Etale ⥤ (EtaleSite.thickening f 0).Etale :=
  let i : EtaleSite.thickening f 0 ⟶ X := pullback.fst f (EtaleSite.base 0)
  letI : MorphismProperty.HasPullbacksAlong (@Etale) i := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) i :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩
  MorphismProperty.Over.pullback (@Etale) ⊤ i

/-- Paper: Complete Proposition A.5.8.19, p. 556. The strict presheaf `W ↦ C_q(W) = RΓ(W₀, 𝒦_X)` on the small
étale site of `X`, with the restriction maps to which the pullbacks of `A_q` are transported. -/
@[expose] def cqPresheaf (M : GlobalModel f) : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (fibreEtale f).op ⋙ secFunctor Sh M.I

variable {f}

/-- Paper: Complete Lemma A.5.8.17, p. 555, and Theorem 5.8.21, p. 76 ("`𝒦_X/h ≃ Ω^•_{X₀/ℤ}`"). The whole
special-fibre diagram: for ordinary forms `Ω` on `(X₀)_ét` with a K-injective resolution `J`, the
derived reduction modulo `h` of the strict presheaf `W ↦ RΓ(W₀, 𝒦_X)` on `X_ét` is equivalent as a
diagram to `W ↦ RΓ(W₀, Ω)` (`Reduces`). -/
@[expose] def SpecialDiagram (M : GlobalModel f) : Prop :=
  ∃ (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J),
    QuasiIso ι ∧ J.IsKInjective ∧
      Reduces (cqPresheaf f M) ((fibreEtale f).op ⋙ secFunctor Sh J)

/-- Paper: Complete Theorem A.5.8.22, p. 557 ("`𝒦_X|_{U₀} ≃ ℒ_g`"), with Proposition 3.5.3. The restriction of
`𝒦_X` to the special fibre `U₀` of an étale chart is equivalent, as a presheaf of derived sections on
the small étale site of `U₀` (a strict roof of objectwise quasi-isomorphisms, `common`), to the
complex `ℒ_g` of an augmented chart (`EtaleSite.AugmentedChart`, Proposition 3.5.3) with a
K-injective resolution `J`. -/
@[expose] def LocalSheaf (M : GlobalModel f) (c : EtaleChartOver f) : Prop :=
  letI : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let R : (EtaleSite.fibre c.toAffineChart).Etale ⥤ (EtaleSite.thickening f 0).Etale :=
    MorphismProperty.Over.map (P := @Etale) ⊤ c.etale_fibreTo
  ∃ (Ω : EtaleSite.OrdinaryForms (EtaleSite.fibre c.toAffineChart))
    (L : EtaleSite.AugmentedChart c.toAffineChart Ω)
    (J : CochainComplex (Sheaf (EtaleSite.fibre c.toAffineChart).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ) (r : L.object.left.extend ComplexShape.embeddingUpNat ⟶ J),
    J.IsKInjective ∧ QuasiIso r ∧ common (R.op ⋙ secFunctor Sh M.I) (secFunctor Sh J)

/-- Paper: Complete Definition A.5.8.18, p. 556 ("If resolutions are chosen separately on the members of a
hypercover"). A complete choice of resolution data on a smooth `S`-scheme with structure map `g`: a
model `M`, selected charts `F`, resolution data `D`, the structure module `O` (killed by `hᵐ` at
precision `(m, N)`) and a K-injective resolution `O → I`. -/
structure Resolved {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S)) where
  /-- The model of `𝒦`. -/
  M : GlobalModel g
  /-- The selected charts. -/
  F : ResolutionCover g
  /-- The resolution data. -/
  D : ResolutionData F M
  /-- The structure module on the site with precisions. -/
  O : Sheaf (precTopology F) (ModuleCat.{1} ShU)
  /-- A K-injective resolution of `O`. -/
  I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ
  /-- The resolution map. -/
  r : (HomologicalComplex.single _ (.up ℤ) 0).obj O ⟶ I
  /-- `O` is the structure module, killed at finite precision, and `r` is a K-injective
  resolution. -/
  specs : IsPrecisionStructure D O ∧ PrecisionBound F O ∧ QuasiIso r ∧ I.IsKInjective

/-- Paper: Complete Definition A.5.8.18, p. 556. A complex `Y` of `A`-modules is `A_q` of the smooth `S`-scheme
with structure map `g` for every choice of resolutions: resolutions exist, and for each of them
`Y ≃ A_q` in `D(A)`. -/
@[expose] def AtResolution {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of S))
    (T : CochainComplex (ModuleCat.{1} ShU) ℤ) : Prop :=
  Nonempty (Resolved g) ∧ ∀ Z : Resolved g,
    Nonempty (DerivedCategory.Q.obj T ≅ DerivedCategory.Q.obj (Aq Z.F Z.I))

/-- Paper: Complete Definition A.5.8.18, p. 556, TeX 5236–5240 ("use these equivalences to transport the
augmented diagram of `𝒬` to the `A_q`. This specifies its pullbacks, including their
compositions"). A strict presheaf `A` of complexes of `A`-modules on `X_ét` is the transported
augmented diagram: it is equivalent as a diagram (in the localization at objectwise
quasi-isomorphisms) to `W ↦ RΓ(W₀, 𝒦_X)` (lifted to `A`-modules), and its value at every étale
`U → X` is `A_q(U)` for every choice of resolutions on `U`. -/
@[expose] def IsTransported (M : GlobalModel f)
    (A : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ) : Prop :=
  let W := HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)
  Nonempty ((diagramEquivalences W X.Etaleᵒᵖ).Q.obj A ≅
      (diagramEquivalences W X.Etaleᵒᵖ).Q.obj
        ((fibreEtale f).op ⋙ secFunctor ShU ((hatCx _).obj M.I))) ∧
    ∀ U : X.Etale, AtResolution (U.hom ≫ f) (A.obj (op U))

/-- Paper: Complete Definition A.5.8.18 and Proposition A.5.8.19, p. 556, with Theorem 5.8.21, p. 76. The
descent package for a model `M` and a coherent Kan model: the prescribed affine comparisons
(`ChartRoof`), the whole special-fibre diagram (`SpecialDiagram`), the restriction to every chart
(`LocalSheaf`), and a transported augmented diagram `A` (`IsTransported`) satisfying hyperdescent:
for every augmented étale hypercover the augmentation is a homotopy limit cone. -/
@[expose] def Descent (M : GlobalModel f) {Ch : Choices} (K : KanModel Ch) : Prop :=
  let W := HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)
  ChartRoof M K ∧ SpecialDiagram M ∧ (∀ c, LocalSheaf M c) ∧
    ∃ A : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ, IsTransported M A ∧
      ∀ (D : SimplexCategoryᵒᵖ ⥤ X.Etale)
        (a : (Functor.const SimplexCategory).obj (op (topEtale X)) ⟶ D.rightOp),
        localFill D → IsHomotopyLimitCone W
          ((Functor.constComp _ _ A).inv ≫ Functor.whiskerRight a A)

/-- Paper: Complete Proposition A.5.8.19, p. 556, `prop:globalCechAlexanderdescent`, TeX 5243–5293, with
Definition 5.8.18, TeX 5224–5240. For `X` smooth over `S` and a coherent Kan model there is a model
`M` of `𝒦_X` with the descent package (`Descent`): chart roof, special-fibre diagram, local sheaves,
and a transported augmented diagram `A` with `A(U) ≃ A_q(U)` for every choice of resolutions, whose
augmentation `A_q(X) → Tot_{[n] ∈ Δ} A_q(U_n)` is a quasi-isomorphism for every étale hypercover
(nonaffine `X` and `U_n` allowed). -/
theorem exists_descent (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) :
    ∃ M : GlobalModel f, Descent M K := by
  sorry

/-- Paper: Complete Proposition A.5.8.19, p. 556, `prop:globalCechAlexanderdescent`, TeX 5243–5293. Let `X` be
smooth over `S`, `M` a model of `𝒦_X` and `A` a transported augmented diagram (`IsTransported`).
For every étale hypercover `U_• → X` (a simplicial object of `X_ét` with `localFill`, augmented to
`X`; nonaffine terms allowed, e.g. the Čech nerve of a jointly surjective family) the augmentation
`α_X : A_q(X) → Tot_{[n] ∈ Δ} A_q(U_n)` is a homotopy limit cone, and for a disjoint union
`V = ∐_λ V_λ` (possibly infinite) the restriction `A_q(V) → ∏_λ A_q(V_λ)` is a homotopy product
cone. -/
theorem etaleDescent (_hf : Smooth f) (M : GlobalModel f)
    (A : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ) (_hA : IsTransported M A) :
    let W := HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)
    (∀ (D : SimplexCategoryᵒᵖ ⥤ X.Etale)
        (a : (Functor.const SimplexCategory).obj (op (topEtale X)) ⟶ D.rightOp),
        localFill D →
        IsHomotopyLimitCone W ((Functor.constComp _ _ A).inv ≫ Functor.whiskerRight a A)) ∧
      ∀ (V : X.Etale) (ι : Type) (Y : ι → X.Etale) (j : ∀ l, Y l ⟶ V),
        IsColimit (Cofan.mk V j) →
        IsHomotopyLimitCone W
          (Discrete.natTrans (fun l ↦ A.map (j l.as).op) :
            (Functor.const (Discrete ι)).obj (A.obj (op V)) ⟶
              Discrete.functor (fun l ↦ A.obj (op (Y l)))) := by
  sorry

/-- Paper: Complete Lemma A.5.8.20, p. 556. An inclusion of opens of `X` as an arrow of `X_ét`. -/
@[expose] def openHom {U V : X.Opens} (hUV : U ≤ V) : Scheme.Etale.mk U.ι ⟶ Scheme.Etale.mk V.ι :=
  MorphismProperty.Over.homMk (X.homOfLE hUV) (X.homOfLE_ι hUV) trivial

end EtaleDescent

/-! ### Helpers for Lemma 5.8.20 -/

section sec5t2_Cover

variable {Z : Scheme.{0}}

/-- Restriction of an injective sheaf along a monomorphism of the small étale site is onto. -/
private theorem sec5t2_surj (F : Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) [Injective F]
    {W U : Z.Etale} (c : W ⟶ U) [Mono c] : Function.Surjective (F.obj.map c.op) := by
  have : (sheafToPresheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction _ _)
  have : Injective F.obj :=
    (sheafToPresheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)).injective_obj F
  intro y
  let Fr (T : Z.Etale) : Z.Etaleᵒᵖ ⥤ ModuleCat.{0} Sh := yoneda.obj T ⋙ ModuleCat.free Sh
  let j : Fr W ⟶ Fr U := Functor.whiskerRight (yoneda.map c) _
  have : Mono j := by
    have (T : Z.Etaleᵒᵖ) : Mono (j.app T) := by
      rw [ModuleCat.mono_iff_injective]
      change Function.Injective (Finsupp.lmapDomain Sh Sh ((yoneda.map c).app T))
      refine Finsupp.mapDomain_injective fun a b hab ↦ ?_
      exact (cancel_mono c).1 hab
    exact NatTrans.mono_of_mono_app j
  let g : Fr W ⟶ F.obj :=
    { app := fun T ↦ ModuleCat.freeDesc (TypeCat.ofHom (fun a : T.unop ⟶ W ↦ F.obj.map a.op y))
      naturality := fun T T' u ↦ by
        refine ModuleCat.free_hom_ext fun a ↦ ?_
        simp only [ConcreteCategory.comp_apply]
        erw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
        change F.obj.map (u.unop ≫ a).op y = F.obj.map u (F.obj.map a.op y)
        rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
        rfl }
  let k := Injective.factorThru g j
  refine ⟨k.app (op U) (ModuleCat.freeMk (𝟙 U)), ?_⟩
  have h1 := Injective.comp_factorThru g j
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op W)) (ModuleCat.freeMk (𝟙 W))
  have h3 := ConcreteCategory.congr_hom (k.naturality c.op) (ModuleCat.freeMk (𝟙 U))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2 h3
  rw [← h3]
  simpa [Fr, j, g, ModuleCat.freeDesc_apply] using h2

/-- Two jointly surjective open immersions generate a covering sieve of the small étale site. -/
private theorem sec5t2_sieve {U V P : Z.Etale} (a : U ⟶ P) (b : V ⟶ P)
    (hc : ∀ x : P.left, x ∈ Set.range a.left ∨ x ∈ Set.range b.left) :
    Sieve.ofArrows (fun i : Bool ↦ cond i U V)
      (fun i ↦ Bool.rec (motive := fun i ↦ cond i U V ⟶ P) b a i) ∈
      Z.smallEtaleTopology P := by
  refine (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2 (Set.eq_univ_of_forall fun x ↦ ?_)
  rcases hc x with hx | hx
  · exact Set.mem_iUnion.2 ⟨true, hx⟩
  · exact Set.mem_iUnion.2 ⟨false, hx⟩

/-- The sections of a sheaf on a two-member cover: `0 → F(P) → F(U) × F(V) → F(W)`. -/
private theorem sec5t2_exact (F : Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh))
    {U V W P : Z.Etale} (a : U ⟶ P) (b : V ⟶ P) (c : W ⟶ U) (d : W ⟶ V) [Mono a] [Mono b]
    (hc : ∀ x : P.left, x ∈ Set.range a.left ∨ x ∈ Set.range b.left)
    (hl : ∀ (T : Z.Etale) (g : T ⟶ U) (k : T ⟶ V), g ≫ a = k ≫ b →
      ∃ l : T ⟶ W, l ≫ c = g ∧ l ≫ d = k) :
    (∀ s : F.obj.obj (op P), F.obj.map a.op s = 0 → F.obj.map b.op s = 0 → s = 0) ∧
      ∀ (s : F.obj.obj (op U)) (t : F.obj.obj (op V)),
        F.obj.map c.op s = F.obj.map d.op t →
          ∃ u : F.obj.obj (op P), F.obj.map a.op u = s ∧ F.obj.map b.op u = t := by
  let G := F.obj ⋙ forget (ModuleCat.{0} Sh)
  have hG : Presieve.IsSheaf Z.smallEtaleTopology G :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf F.obj F.property)
  have hS := hG _ (sec5t2_sieve a b hc)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  refine ⟨fun s ha hb ↦ ?_, fun s t hst ↦ ?_⟩
  · obtain ⟨u, -, hu⟩ := hS (fun i ↦ (0 : F.obj.obj (op (cond i U V))))
      (fun i j T gi gj _ ↦ by
        change F.obj.map gi.op 0 = F.obj.map gj.op 0
        rw [map_zero, map_zero])
    have h1 : s = u := hu s (fun i ↦ by cases i; exacts [hb, ha])
    have h2 : (0 : F.obj.obj (op P)) = u := hu 0 (fun i ↦ by
      cases i
      · exact map_zero (F.obj.map b.op).hom
      · exact map_zero (F.obj.map a.op).hom)
    rw [h1, h2]
  · let x : ∀ i : Bool, F.obj.obj (op (cond i U V)) :=
      fun i ↦ Bool.rec (motive := fun i ↦ F.obj.obj (op (cond i U V))) t s i
    obtain ⟨u, hu, -⟩ := hS x (fun i j T gi gj hg ↦ by
      cases i <;> cases j
      · have : gi = gj := (cancel_mono b).1 hg
        subst this
        rfl
      · obtain ⟨l, rfl, rfl⟩ := hl T gj gi hg.symm
        change F.obj.map (l ≫ d).op t = F.obj.map (l ≫ c).op s
        rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
        simp only [ConcreteCategory.comp_apply, hst]
      · obtain ⟨l, rfl, rfl⟩ := hl T gi gj hg
        change F.obj.map (l ≫ c).op s = F.obj.map (l ≫ d).op t
        rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
        simp only [ConcreteCategory.comp_apply, hst]
      · have : gi = gj := (cancel_mono a).1 hg
        subst this
        rfl)
    exact ⟨u, hu true, hu false⟩

end sec5t2_Cover

section sec5t2_TwoOpen

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Base change to the special fibre along an arrow, on underlying schemes. -/
private theorem sec5t2_fibre_fst {E E' : X.Etale} (u : E ⟶ E') :
    ((fibreEtale f).map u).left ≫ pullback.fst E'.hom (pullback.fst f (EtaleSite.base 0)) =
      pullback.fst E.hom (pullback.fst f (EtaleSite.base 0)) ≫ u.left :=
  pullback.lift_fst _ _ _

private theorem sec5t2_fibre_snd {E E' : X.Etale} (u : E ⟶ E') :
    ((fibreEtale f).map u).left ≫ pullback.snd E'.hom (pullback.fst f (EtaleSite.base 0)) =
      pullback.snd E.hom (pullback.fst f (EtaleSite.base 0)) :=
  pullback.lift_snd _ _ _

private theorem sec5t2_fibre_mono {E E' : X.Etale} (u : E ⟶ E') [Mono u.left] :
    Mono ((fibreEtale f).map u) := by
  have : Mono ((fibreEtale f).map u).left := by
    refine ⟨fun x y hxy ↦ pullback.hom_ext ?_ ?_⟩
    · rw [← cancel_mono u.left]
      have h1 := sec5t2_fibre_fst f u
      have h2 := congrArg (· ≫ pullback.fst E'.hom (pullback.fst f (EtaleSite.base 0))) hxy
      exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h1.symm).trans
        ((Category.assoc _ _ _).symm.trans (h2.trans ((Category.assoc _ _ _).trans
          ((congrArg (y ≫ ·) h1).trans (Category.assoc _ _ _).symm)))))
    · have h1 := sec5t2_fibre_snd f u
      have h2 := congrArg (· ≫ pullback.snd E'.hom (pullback.fst f (EtaleSite.base 0))) hxy
      exact (congrArg (x ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
        (h2.trans ((Category.assoc _ _ _).trans (congrArg (y ≫ ·) h1))))
  exact ⟨fun g k e ↦ MorphismProperty.Over.Hom.ext
    (this.right_cancellation _ _ (congrArg (fun t ↦ t.left) e))⟩

private theorem sec5t2_square (U : X.Opens) :
    IsPullback (pullback.fst U.ι (pullback.fst f (EtaleSite.base 0)))
      ((fibreEtale f).map (toTop (Scheme.Etale.mk U.ι))).left U.ι
      (pullback.fst (𝟙 X) (pullback.fst f (EtaleSite.base 0))) := by
  let i := pullback.fst f (EtaleSite.base 0)
  have h1 : ((fibreEtale f).map (toTop (Scheme.Etale.mk U.ι))).left ≫ pullback.snd (𝟙 X) i =
      pullback.snd U.ι i := sec5t2_fibre_snd f (toTop (Scheme.Etale.mk U.ι))
  refine IsPullback.of_bot (h₃₁ := i) (v₂₁ := pullback.snd (𝟙 X) i) (v₂₂ := 𝟙 X) ?_
    (sec5t2_fibre_fst f (toTop (Scheme.Etale.mk U.ι))).symm (IsPullback.of_hasPullback (𝟙 X) i)
  exact (congrArg₂ (fun v w ↦ IsPullback (pullback.fst U.ι i) v w i) h1
    (Category.comp_id U.ι)).mpr (IsPullback.of_hasPullback U.ι i)

private theorem sec5t2_range (U : X.Opens)
    (x : (pullback (𝟙 X) (pullback.fst f (EtaleSite.base 0)) : Scheme))
    (hx : pullback.fst (𝟙 X) (pullback.fst f (EtaleSite.base 0)) x ∈ U) :
    x ∈ Set.range ((fibreEtale f).map (toTop (Scheme.Etale.mk U.ι))).left := by
  have h := sec5t2_square f U
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.ι)
    (g := pullback.fst (𝟙 X) (pullback.fst f (EtaleSite.base 0))) ⟨_, hx⟩ x rfl
  refine ⟨h.isoPullback.inv z, ?_⟩
  exact (Scheme.Hom.comp_apply h.isoPullback.inv _ z).symm.trans
    ((congrArg (fun g ↦ g z) h.isoPullback_inv_snd).trans hz)

private theorem sec5t2_cover_lift (U V : X.Opens) (T : (EtaleSite.thickening f 0).Etale)
    (g : T ⟶ (fibreEtale f).obj (Scheme.Etale.mk U.ι))
    (k : T ⟶ (fibreEtale f).obj (Scheme.Etale.mk V.ι))
    (hgk : g ≫ (fibreEtale f).map (toTop _) = k ≫ (fibreEtale f).map (toTop _)) :
    ∃ l : T ⟶ (fibreEtale f).obj (Scheme.Etale.mk (U ⊓ V).ι),
      l ≫ (fibreEtale f).map (openHom inf_le_left) = g ∧
        l ≫ (fibreEtale f).map (openHom inf_le_right) = k := by
  let i := pullback.fst f (EtaleSite.base 0)
  have hX : g.left ≫ pullback.fst U.ι i ≫ U.ι = k.left ≫ pullback.fst V.ι i ≫ V.ι := by
    have h1 := congrArg (fun t ↦ t.left ≫ pullback.fst (topEtale X).hom i) hgk
    exact (congrArg (g.left ≫ ·) (sec5t2_fibre_fst f (toTop (Scheme.Etale.mk U.ι))).symm).trans
      ((Category.assoc _ _ _).symm.trans (h1.trans ((Category.assoc _ _ _).trans
        (congrArg (k.left ≫ ·) (sec5t2_fibre_fst f (toTop (Scheme.Etale.mk V.ι)))))))
  have hr : Set.range (g.left ≫ pullback.fst U.ι i ≫ U.ι) ⊆ Set.range (U ⊓ V).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · exact (pullback.fst U.ι i (g.left t)).2
    · rw [hX]
      exact (pullback.fst V.ι i (k.left t)).2
  let m := IsOpenImmersion.lift (U ⊓ V).ι (g.left ≫ pullback.fst U.ι i ≫ U.ι) hr
  have hm : m ≫ (U ⊓ V).ι = g.left ≫ pullback.fst U.ι i ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  have hw : m ≫ (U ⊓ V).ι = (g.left ≫ pullback.snd U.ι i) ≫ i := by
    exact hm.trans ((congrArg (g.left ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  let l0 : T.left ⟶ pullback (U ⊓ V).ι i := pullback.lift m (g.left ≫ pullback.snd U.ι i) hw
  let l : T ⟶ (fibreEtale f).obj (Scheme.Etale.mk (U ⊓ V).ι) :=
    MorphismProperty.Over.homMk l0
      ((pullback.lift_snd _ _ _).trans (MorphismProperty.Over.w g)) trivial
  have h1 : l0 ≫ pullback.fst (U ⊓ V).ι i = m := pullback.lift_fst _ _ _
  have h2 : l0 ≫ pullback.snd (U ⊓ V).ι i = g.left ≫ pullback.snd U.ι i := pullback.lift_snd _ _ _
  have h3 : g.left ≫ pullback.snd U.ι i = k.left ≫ pullback.snd V.ι i := by
    have h3 := congrArg (fun t ↦ t.left ≫ pullback.snd (topEtale X).hom i) hgk
    exact (congrArg (g.left ≫ ·) (sec5t2_fibre_snd f (toTop (Scheme.Etale.mk U.ι))).symm).trans
      ((Category.assoc _ _ _).symm.trans (h3.trans ((Category.assoc _ _ _).trans
        (congrArg (k.left ≫ ·) (sec5t2_fibre_snd f (toTop (Scheme.Etale.mk V.ι)))))))
  have key : ∀ (W : X.Opens) (le : U ⊓ V ≤ W) (t : T.left ⟶ pullback W.ι i),
      m ≫ (U ⊓ V).ι = t ≫ pullback.fst W.ι i ≫ W.ι →
      g.left ≫ pullback.snd U.ι i = t ≫ pullback.snd W.ι i →
      l0 ≫ ((fibreEtale f).map (openHom le)).left = t := by
    intro W le t ht1 ht2
    refine pullback.hom_ext ?_ ?_
    · refine (cancel_mono W.ι).1 ?_
      have e : ((fibreEtale f).map (openHom le)).left ≫ pullback.fst W.ι i =
          pullback.fst (U ⊓ V).ι i ≫ X.homOfLE le := sec5t2_fibre_fst f (openHom le)
      have e' : (l0 ≫ ((fibreEtale f).map (openHom le)).left) ≫ pullback.fst W.ι i =
          m ≫ X.homOfLE le :=
        (Category.assoc _ _ _).trans ((congrArg (l0 ≫ ·) e).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.homOfLE le) h1)))
      exact (congrArg (· ≫ W.ι) e').trans ((Category.assoc _ _ _).trans
        ((congrArg (m ≫ ·) (X.homOfLE_ι le)).trans (ht1.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (l0 ≫ ·) (sec5t2_fibre_snd f (openHom le))).trans (h2.trans ht2))
  exact ⟨l, MorphismProperty.Over.Hom.ext (key U inf_le_left g.left hm rfl),
    MorphismProperty.Over.Hom.ext (key V inf_le_right k.left (hm.trans hX) h3)⟩

end sec5t2_TwoOpen

section sec5t2_Triangle

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- An isomorphism of diagrams in the localization at objectwise quasi-isomorphisms gives an
isomorphism of the diagrams of objects of the derived category. -/
private theorem sec5t2_diagramIso {J : Type*} [Category* J]
    (F G : J ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ)
    (e : (diagramEquivalences (HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)) J).Q.obj F ≅
      (diagramEquivalences (HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)) J).Q.obj G) :
    Nonempty (F ⋙ DerivedCategory.Q ≅ G ⋙ DerivedCategory.Q) := by
  let Φ := (Functor.whiskeringRight J _ _).obj
    (DerivedCategory.Q (C := ModuleCat.{1} ShU))
  have hΦ : (diagramEquivalences (HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ))
      J).IsInvertedBy Φ := by
    intro A B g hg
    have (j : J) : IsIso ((Φ.map g).app j) := by
      have : QuasiIso (g.app j) := (HomologicalComplex.mem_quasiIso_iff _).1 (hg j)
      change IsIso (DerivedCategory.Q.map (g.app j))
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  let W := diagramEquivalences (HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)) J
  have i := Localization.fac Φ hΦ W.Q
  exact ⟨(i.app F).symm ≪≫ (Localization.lift Φ hΦ W.Q).mapIso e ≪≫ i.app G⟩

/-- Sections over `T` of a termwise injective resolution agree with those of the model, after
lifting coefficients. -/
private theorem sec5t2_sectionsIso {Z : Scheme.{0}}
    (I I' : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    [I.IsKInjective] [I'.IsKInjective] (ι : I ⟶ I') [QuasiIso ι] :
    ∃ η : secFunctor ShU ((hatCx _).obj I) ⟶ secFunctor ShU ((hatCx _).obj I'),
      ∀ T, QuasiIso (η.app T) := by
  obtain ⟨g, -, hg⟩ := CochainComplex.exists_quasiIso_of_isKInjective_of_iso I' I
    (asIso (DerivedCategory.Q.map ι)).symm
  have key : ∀ (K : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
      [K.IsKInjective] (u : K ⟶ K), DerivedCategory.Q.map u = 𝟙 _ → Nonempty (Homotopy u (𝟙 K)) := by
    intro K _ u hu
    refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
    refine (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) K).injective ?_
    have h1 := DerivedCategory.quotientCompQhIso_hom_naturality u
    have h2 := DerivedCategory.quotientCompQhIso_hom_naturality (𝟙 K)
    rw [hu] at h1
    rw [CategoryTheory.Functor.map_id DerivedCategory.Q] at h2
    exact (cancel_mono _).1 (h1.trans h2.symm)
  obtain ⟨H1⟩ := key I (ι ≫ g) (by
    rw [Functor.map_comp, hg]
    exact (asIso (DerivedCategory.Q.map ι)).hom_inv_id)
  obtain ⟨H2⟩ := key I' (g ≫ ι) (by
    rw [Functor.map_comp, hg]
    exact (asIso (DerivedCategory.Q.map ι)).inv_hom_id)
  let E (T : Z.Etale) := (sheafSections Z.smallEtaleTopology (ModuleCat.{1} ShU)).obj (op T)
  have := hatCompose Z.smallEtaleTopology
  refine ⟨{ app := fun T ↦ ((E T.unop).mapHomologicalComplex _).map ((hatCx _).map ι)
            naturality := fun T T' u ↦ ?_ }, fun T ↦ ?_⟩
  · exact (NatTrans.mapHomologicalComplex ((sheafSections _ _).map u) (.up ℤ)).naturality
      ((hatCx _).map ι) |>.symm
  · let G := sheafCompose Z.smallEtaleTopology liftHat ⋙ E T.unop
    have : G.Additive := { map_add := by intros; rfl }
    let e : HomotopyEquiv ((G.mapHomologicalComplex (.up ℤ)).obj I)
        ((G.mapHomologicalComplex (.up ℤ)).obj I') :=
      { hom := (G.mapHomologicalComplex _).map ι
        inv := (G.mapHomologicalComplex _).map g
        homotopyHomInvId := (Homotopy.ofEq (by rw [Functor.map_comp])).trans
          ((G.mapHomotopy H1).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))
        homotopyInvHomId := (Homotopy.ofEq (by rw [Functor.map_comp])).trans
          ((G.mapHomotopy H2).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _))) }
    exact (quasiIso_iff e.hom).2 fun n ↦ e.quasiIsoAt_hom n

end sec5t2_Triangle

/-! ### Lemma 5.8.20: the two-open formula -/

section TwoOpen

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

open Pretriangulated in
/-- Paper: Complete Lemma A.5.8.20, p. 556, `lem:i46-two-open`, display (ADI 5.8.24), TeX 5295–5321. For `X` smooth
over `S`, a transported augmented diagram `A` (`IsTransported`) and a two-open cover `X = U ∪ V`,
`W = U ∩ V` (possibly nonaffine), with `C(T) = A_q(T)` (the values of `A` in `D(A)`):
`C(X) ≃ fib(C(U) ⊕ C(V) → C(W))` with the map `r_U − r_V`. Equivalently there is a distinguished
triangle `C(X) → C(U) ⊕ C(V) → C(W) → C(X)[1]` in `D(A)` whose first map is the pair of
restrictions and whose second map is `r_U − r_V`. -/
theorem twoOpen (_hf : Smooth f) (M : GlobalModel f)
    (A : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ) (_hA : IsTransported M A)
    (U V : X.Opens) (_hUV : U ⊔ V = ⊤) :
    let C := A ⋙ DerivedCategory.Q
    let eU := Scheme.Etale.mk U.ι
    let eV := Scheme.Etale.mk V.ι
    ∃ δ : C.obj (op (Scheme.Etale.mk (U ⊓ V).ι)) ⟶ (C.obj (op (topEtale X)))⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift (C.map (toTop eU).op) (C.map (toTop eV).op))
        (biprod.desc (C.map (openHom inf_le_left).op) (-C.map (openHom inf_le_right).op)) δ ∈
          distTriang _ := by
  intro C eU eV
  let J := (EtaleSite.thickening f 0).smallEtaleTopology
  let I' := (Stacks.Injectives.kInjectiveResolutionFunctor (Sheaf J (ModuleCat.{0} Sh))).obj M.I
  let ι : M.I ⟶ I' := (Stacks.Injectives.kInjectiveResolutionInclusion _).app M.I
  have : M.I.IsKInjective := M.global.1
  obtain ⟨η, hη⟩ := sec5t2_sectionsIso M.I I' ι
  let G := fibreEtale f
  let N := G.op ⋙ secFunctor ShU ((hatCx _).obj I')
  obtain ⟨eA⟩ := sec5t2_diagramIso _ _ _hA.1.some
  have : IsIso (Functor.whiskerRight (Functor.whiskerLeft G.op η) DerivedCategory.Q) := by
    have (T : X.Etaleᵒᵖ) :
        IsIso ((Functor.whiskerRight (Functor.whiskerLeft G.op η) DerivedCategory.Q).app T) := by
      have := hη (G.op.obj T)
      change IsIso (DerivedCategory.Q.map (η.app (G.op.obj T)))
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  let e : C ≅ N ⋙ DerivedCategory.Q :=
    eA ≪≫ asIso (Functor.whiskerRight (Functor.whiskerLeft G.op η) DerivedCategory.Q)
  let P := G.obj (topEtale X)
  let a : G.obj eU ⟶ P := G.map (toTop eU)
  let b : G.obj eV ⟶ P := G.map (toTop eV)
  let c : G.obj (Scheme.Etale.mk (U ⊓ V).ι) ⟶ G.obj eU := G.map (openHom inf_le_left)
  let d : G.obj (Scheme.Etale.mk (U ⊓ V).ι) ⟶ G.obj eV := G.map (openHom inf_le_right)
  have hcd : c ≫ a = d ≫ b := by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp, toTop_comp, toTop_comp]
  have : Mono a := by
    have : Mono (toTop eU).left := inferInstanceAs (Mono U.ι)
    exact sec5t2_fibre_mono f _
  have : Mono b := by
    have : Mono (toTop eV).left := inferInstanceAs (Mono V.ι)
    exact sec5t2_fibre_mono f _
  have : Mono c := by
    have : Mono (openHom (inf_le_left : U ⊓ V ≤ U)).left :=
      inferInstanceAs (Mono (X.homOfLE (inf_le_left : U ⊓ V ≤ U)))
    exact sec5t2_fibre_mono f _
  have hc : ∀ x : P.left, x ∈ Set.range a.left ∨ x ∈ Set.range b.left := by
    intro x
    have hx : pullback.fst (𝟙 X) (pullback.fst f (EtaleSite.base 0)) x ∈ U ⊔ V := by
      rw [_hUV]
      trivial
    exact hx.imp (sec5t2_range f U x) (sec5t2_range f V x)
  have hex (n : ℤ) := sec5t2_exact (I'.X n) a b c d hc
    (fun T g k hgk ↦ sec5t2_cover_lift f U V T g k hgk)
  let F := secFunctor ShU ((hatCx _).obj I')
  let ra := F.map a.op
  let rb := F.map b.op
  let rc := F.map c.op
  let rd := F.map d.op
  have hzero : biprod.lift ra rb ≫ biprod.desc rc (-rd) = 0 := by
    rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
    change F.map a.op ≫ F.map c.op = F.map b.op ≫ F.map d.op
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hcd]
  let Sq := ShortComplex.mk (biprod.lift ra rb) (biprod.desc rc (-rd)) hzero
  have hS : Sq.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact Sq fun n ↦ ?_
    let XU : ModuleCat.{1} ShU := (F.obj (op (G.obj eU))).X n
    let XV : ModuleCat.{1} ShU := (F.obj (op (G.obj eV))).X n
    let β : (F.obj (op (G.obj eU)) ⊞ F.obj (op (G.obj eV))).X n ≅ ModuleCat.of ShU (XU × XV) :=
      HomologicalComplex.biprodXIso (F.obj (op (G.obj eU))) (F.obj (op (G.obj eV))) n ≪≫
        ModuleCat.biprodIsoProd XU XV
    let l := ModuleCat.ofHom (LinearMap.prod (ra.f n).hom (rb.f n).hom)
    let r := ModuleCat.ofHom (LinearMap.coprod (rc.f n).hom (-(rd.f n).hom))
    have hfst : β.hom ≫ ModuleCat.ofHom (LinearMap.fst ShU XU XV) =
        (biprod.fst : F.obj (op (G.obj eU)) ⊞ F.obj (op (G.obj eV)) ⟶ _).f n := by
      rw [← ModuleCat.biprodIsoProd_inv_comp_fst]
      simp only [β, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
      exact HomologicalComplex.biprodXIso_hom_fst (F.obj (op (G.obj eU))) (F.obj (op (G.obj eV))) n
    have hsnd : β.hom ≫ ModuleCat.ofHom (LinearMap.snd ShU XU XV) =
        (biprod.snd : F.obj (op (G.obj eU)) ⊞ F.obj (op (G.obj eV)) ⟶ _).f n := by
      rw [← ModuleCat.biprodIsoProd_inv_comp_snd]
      simp only [β, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
      exact HomologicalComplex.biprodXIso_hom_snd (F.obj (op (G.obj eU))) (F.obj (op (G.obj eV))) n
    have hl : (biprod.lift ra rb).f n ≫ β.hom = l := by
      have h1 : ((biprod.lift ra rb).f n ≫ β.hom) ≫ ModuleCat.ofHom (LinearMap.fst ShU XU XV) =
          ra.f n := by
        rw [Category.assoc, hfst, ← HomologicalComplex.comp_f, biprod.lift_fst]
      have h2 : ((biprod.lift ra rb).f n ≫ β.hom) ≫ ModuleCat.ofHom (LinearMap.snd ShU XU XV) =
          rb.f n := by
        rw [Category.assoc, hsnd, ← HomologicalComplex.comp_f, biprod.lift_snd]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Prod.ext ?_ ?_)
      · exact ConcreteCategory.congr_hom h1 x
      · exact ConcreteCategory.congr_hom h2 x
    have hr : (biprod.desc rc (-rd)).f n = β.hom ≫ r := by
      have h1 : r = ModuleCat.ofHom (LinearMap.fst ShU XU XV) ≫ rc.f n +
          ModuleCat.ofHom (LinearMap.snd ShU XU XV) ≫ (-rd).f n := rfl
      have e1 : β.hom ≫ ModuleCat.ofHom (LinearMap.fst ShU XU XV) ≫ rc.f n =
          (biprod.fst : F.obj (op (G.obj eU)) ⊞ F.obj (op (G.obj eV)) ⟶ _).f n ≫ rc.f n :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ rc.f n) hfst)
      have e2 : β.hom ≫ ModuleCat.ofHom (LinearMap.snd ShU XU XV) ≫ (-rd).f n =
          (biprod.snd : F.obj (op (G.obj eU)) ⊞ F.obj (op (G.obj eV)) ⟶ _).f n ≫ (-rd).f n :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (-rd).f n) hsnd)
      have e3 : β.hom ≫ r =
          β.hom ≫ ModuleCat.ofHom (LinearMap.fst ShU XU XV) ≫ rc.f n +
          β.hom ≫ ModuleCat.ofHom (LinearMap.snd ShU XU XV) ≫ (-rd).f n :=
        (congrArg (β.hom ≫ ·) h1).trans (Preadditive.comp_add _ _ _ _ _ _)
      refine Eq.trans ?_ (e3.trans (congrArg₂ (· + ·) e1 e2)).symm
      rw [biprod.desc_eq, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.comp_f]
    have hlr : l ≫ r = 0 := by
      rw [← hl, Category.assoc, ← hr, ← HomologicalComplex.comp_f, hzero]
      rfl
    refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk l r hlr) (Iso.symm
      (ShortComplex.isoMk (Iso.refl _) β (Iso.refl _) ?_ ?_)) ?_
    · exact (Category.id_comp _).trans hl.symm
    · exact (hr.symm.trans (Category.comp_id _).symm)
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      rintro ⟨s, t⟩ hst
      replace hst : (rc.f n) s + -((rd.f n) t) = 0 := hst
      obtain ⟨u, hu, hv⟩ := (hex n).2 s.down t.down
        (congrArg ULift.down (add_neg_eq_zero.1 hst))
      exact ⟨ULift.up u, Prod.ext (ULift.down_injective hu) (ULift.down_injective hv)⟩
    · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro x hx
      exact ULift.down_injective ((hex n).1 x.down (congrArg (fun y ↦ y.1.down) hx)
        (congrArg (fun y ↦ y.2.down) hx))
    · rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨s, hs⟩ := sec5t2_surj (I'.X n) c y.down
      refine ⟨(ULift.up s, 0), ?_⟩
      change (rc.f n) (ULift.up s) + -((rd.f n) 0) = y
      rw [map_zero, neg_zero, add_zero]
      exact ULift.down_injective hs
  let T := DerivedCategory.triangleOfSES hS
  let eP : C.obj (op (topEtale X)) ≅ DerivedCategory.Q.obj (F.obj (op P)) := e.app _
  let eU' : C.obj (op eU) ≅ DerivedCategory.Q.obj (F.obj (op (G.obj eU))) := e.app _
  let eV' : C.obj (op eV) ≅ DerivedCategory.Q.obj (F.obj (op (G.obj eV))) := e.app _
  let eW : C.obj (op (Scheme.Etale.mk (U ⊓ V).ι)) ≅
      DerivedCategory.Q.obj (F.obj (op (G.obj (Scheme.Etale.mk (U ⊓ V).ι)))) := e.app _
  have na : C.map (toTop eU).op ≫ eU'.hom = eP.hom ≫ DerivedCategory.Q.map ra :=
    e.hom.naturality (toTop eU).op
  have nb : C.map (toTop eV).op ≫ eV'.hom = eP.hom ≫ DerivedCategory.Q.map rb :=
    e.hom.naturality (toTop eV).op
  have nc : C.map (openHom inf_le_left).op ≫ eW.hom = eU'.hom ≫ DerivedCategory.Q.map rc :=
    e.hom.naturality (openHom (inf_le_left : U ⊓ V ≤ U)).op
  have nd : C.map (openHom inf_le_right).op ≫ eW.hom = eV'.hom ≫ DerivedCategory.Q.map rd :=
    e.hom.naturality (openHom (inf_le_right : U ⊓ V ≤ V)).op
  have : PreservesBinaryBiproducts (DerivedCategory.Q (C := ModuleCat.{1} ShU)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  let m : C.obj (op eU) ⊞ C.obj (op eV) ≅
      DerivedCategory.Q.obj (F.obj (op (G.obj eU)) ⊞ F.obj (op (G.obj eV))) :=
    biprod.mapIso eU' eV' ≪≫
      (DerivedCategory.Q.mapBiprod (F.obj (op (G.obj eU))) (F.obj (op (G.obj eV)))).symm
  refine ⟨eW.hom ≫ T.mor₃ ≫ eP.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _
    (DerivedCategory.triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ T eP m eW ?_ ?_ ?_)⟩
  · change biprod.lift (C.map (toTop eU).op) (C.map (toTop eV).op) ≫ m.hom =
      eP.hom ≫ DerivedCategory.Q.map (biprod.lift ra rb)
    rw [← cancel_mono
      (DerivedCategory.Q.mapBiprod (F.obj (op (G.obj eU))) (F.obj (op (G.obj eV)))).hom]
    simp only [m, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [biprod.mapIso_hom, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
      refine na.trans (congrArg (eP.hom ≫ ·) ?_)
      rw [Functor.mapBiprod_hom, biprod.lift_fst, ← Functor.map_comp, biprod.lift_fst]
    · simp only [biprod.mapIso_hom, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
      refine nb.trans (congrArg (eP.hom ≫ ·) ?_)
      rw [Functor.mapBiprod_hom, biprod.lift_snd, ← Functor.map_comp, biprod.lift_snd]
  · change biprod.desc (C.map (openHom inf_le_left).op) (-C.map (openHom inf_le_right).op) ≫
        eW.hom = m.hom ≫ DerivedCategory.Q.map (biprod.desc rc (-rd))
    simp only [m, Iso.trans_hom, Iso.symm_hom, Category.assoc, biprod.mapBiprod_inv_map_desc,
      biprod.mapIso_hom]
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
      exact nc
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
        Preadditive.neg_comp, Functor.map_neg, Preadditive.comp_neg]
      exact congrArg Neg.neg nd
  · change (eW.hom ≫ T.mor₃ ≫ eP.inv⟦(1 : ℤ)⟧') ≫ eP.hom⟦(1 : ℤ)⟧' = eW.hom ≫ T.mor₃
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, eP.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end TwoOpen

/-! ### Example 5.8.1: a nonaffine overlap -/

section NonaffineOverlap

/-- Paper: Complete Example A.5.8.21, p. 557, TeX 5323–5345. On `W₀ = D(x) ∪ D(y) ⊂ 𝔸²_ℤ` the derived sections
`RΓ(W₀, Ω^•_{W₀/ℤ})` have a copy of `ℤ` in degree three, split by the coefficient of `x⁻¹y⁻¹` in
`x⁻¹y⁻¹ dx ∧ dy` (the Čech class of degree `(1, 2)`), while the complex of ordinary sections of forms
on `W₀` vanishes above degree two: for ordinary forms `Ω` on `(W₀)_ét` and every K-injective
resolution `J` of `Ω`, there are a class `x` in `H³ RΓ(W₀, Ω)` and an additive retraction onto `ℤ`
taking `x` to `1`, and `Γ(W₀, Ω^r) = 0` for `r ≥ 3`.

Deviation: only the computation on `W₀` is formalized; the gluing of two copies of `𝔸²_S` along `W`
(used to show that the two-open formula is needed for a nonaffine overlap) is not. -/
theorem nonaffineOverlap :
    let Y := Spec (CommRingCat.of (MvPolynomial (Fin 2) ℤ))
    let W : Y.Opens := PrimeSpectrum.basicOpen (MvPolynomial.X 0) ⊔
      PrimeSpectrum.basicOpen (MvPolynomial.X 1)
    ∀ (Ω : EtaleSite.OrdinaryForms W.toScheme)
      (J : CochainComplex (Sheaf W.toScheme.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
      (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J), QuasiIso ι → J.IsKInjective →
      (∃ (x : ((secFunctor Sh J).obj (op (topEtale _))).homology 3)
        (t : ((secFunctor Sh J).obj (op (topEtale _))).homology 3 →+ ℤ), t x = 1) ∧
      ∀ r, 3 ≤ r → IsZero ((Ω.complex.X r).obj.obj (op (topEtale _))) := by
  sorry

/-- Paper: Complete Example A.5.8.21, p. 557, TeX 5323–5345 (joint non-vacuity). On `W₀ = D(x) ∪ D(y) ⊂ 𝔸²_ℤ`
there are ordinary forms `Ω`, a K-injective resolution `J` of `Ω` (so the hypotheses of
`nonaffineOverlap` are jointly satisfiable on this particular open), and the degree-three cohomology
of `RΓ(W₀, Ω)` is nontrivial. -/
theorem nonaffineOverlap_witness :
    let Y := Spec (CommRingCat.of (MvPolynomial (Fin 2) ℤ))
    let W : Y.Opens := PrimeSpectrum.basicOpen (MvPolynomial.X 0) ⊔
      PrimeSpectrum.basicOpen (MvPolynomial.X 1)
    ∃ (Ω : EtaleSite.OrdinaryForms W.toScheme)
      (J : CochainComplex (Sheaf W.toScheme.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
      (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J), QuasiIso ι ∧ J.IsKInjective ∧
      Nontrivial (((secFunctor Sh J).obj (op (topEtale _))).homology 3) := by
  intro Y W
  obtain ⟨Ω⟩ := EtaleSite.ordinaryForms_nonempty W.toScheme
  obtain ⟨J, ι, hJ, hι⟩ := Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _
    (Ω.complex.extend ComplexShape.embeddingUpNat)
  obtain ⟨⟨x, t, ht⟩, -⟩ := nonaffineOverlap Ω J ι hι hJ
  refine ⟨Ω, J, ι, hι, hJ, ⟨x, 0, fun h0 ↦ ?_⟩⟩
  rw [h0, map_zero] at ht
  exact zero_ne_one ht

end NonaffineOverlap

/-! ### Helper: the constant hypercover -/

section sec5t2_Const

/-- The constant simplicial object at the terminal étale object satisfies `localFill`. -/
private theorem sec5t2_localFill_const (Z : Scheme.{0}) :
    localFill ((Functor.const SimplexCategoryᵒᵖ).obj (topEtale Z)) := by
  intro n V b _
  refine ⟨⊤, Z.smallEtaleTopology.top_mem V, fun W t _ ↦ ?_⟩
  have ext (x y : W ⟶ topEtale Z) : x = y := by
    refine MorphismProperty.Over.Hom.ext ?_
    have hx := MorphismProperty.Over.w x
    have hy := MorphismProperty.Over.w y
    exact ((Category.comp_id _).symm.trans hx).trans ((Category.comp_id _).symm.trans hy).symm
  exact ⟨toTop W, fun k hk u ↦ ext _ _⟩

end sec5t2_Const

/-! ### Joint non-vacuity -/

section Witness

/-- Paper: Complete §A.5.8.1 (joint non-vacuity for Definitions 5.8.14–5.8.18). For the affine line
`X = Spec S[x]` (smooth over `S`) there are a model `M` of `𝒦_X`, a coherent Kan model with a
universal cone exhibiting `𝒬(X)` over the basis, a chart roof, the constant simplicial object at `X`
is a hypercover, and `C_q(X)` is nonzero in `D(Ŝ)`. -/
theorem globalComplexes_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    ∃ (M : GlobalModel f) (Ch : Choices) (K : KanModel Ch) (_ : Coherent K)
      (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
      (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
        (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K)),
      Smooth f ∧ IsUniversalCone π ∧ ChartRoof M K ∧
        localFill ((Functor.const SimplexCategoryᵒᵖ).obj
          (topEtale (Spec (CommRingCat.of (MvPolynomial (Fin 1) S))))) ∧
        ¬ IsZero (DerivedCategory.Q.obj (Cq M)) := by
  intro f
  have hf : Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨Ch⟩ := choices_nonempty
  obtain ⟨K, ⟨H⟩⟩ := kan Ch
  obtain ⟨M, hD⟩ := exists_descent hf K H
  obtain ⟨Q, π, hπ⟩ := exists_basisLimit f hf K H
  refine ⟨M, Ch, K, H, Q, π, hf, hπ, hD.1, sec5t2_localFill_const _, fun hz ↦ ?_⟩
  let c : EtaleChartOver f :=
    ⟨CommAlgCat.of S (MvPolynomial (Fin 1) S), 1, Graph.identityChart 1, 𝟙 _, inferInstance,
      Category.id_comp _⟩
  have : IsIso c.map := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso c.fibreTo := c.isPullback_fibreTo.isIso_snd_of_isIso
  let e0 := asIso c.fibreTo
  let e : c.fibreObj ≅ topEtale (EtaleSite.thickening f 0) :=
    MorphismProperty.Over.isoMk e0 (Category.comp_id _)
  have h1 : IsZero (EtaleSite.sections M.I c.fibreObj) :=
    hz.of_iso (DerivedCategory.Q.mapIso ((secFunctor Sh M.I).mapIso e.op.symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnz⟩ := FramedPresentation.permutation_witness
  have hnz' : ¬ IsZero c.toAffineChart.object := hnz
  exact hnz' (h1.of_iso (M.chartIso c).symm)

end Witness

end Masullo.ADI.Globalization
