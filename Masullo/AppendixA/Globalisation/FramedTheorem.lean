module

public import Masullo.AppendixA.Globalisation.EtaleDescent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Masullo.AppendixA.Globalisation.FramedTheorem_Imports

/-! Complete, Appendix A.

ADI v1, Theorem 5.8.21 and §5.9, pp. 76–79 (TeX lines 5347–5546): globalization of the
`q`-de Rham complex with étale coordinates (`thm:framedqglobalisation`, TeX 5347–5459), and the
cohomology of a proper smooth scheme: Definition 5.9.1 (`def:i46-proper-cohomology`), Lemma 5.9.2
(`lem:i46-regular-base`), Proposition 5.9.3 (`prop:properqfinite`) and Proposition 5.9.4
(`prop:properproducts`).

Conventions are those of `Sec5t`. In addition:
* The object `𝒦_X` of Theorem 5.8.21 is recorded by a model `M : GlobalModel f` (Proposition 5.6.2):
  a K-injective complex of sheaves of `A`-modules on `(X₀)_ét` which is derived `h`-complete, has
  special fibre `Ω^•_{X₀/ℤ}` (`sheafFibre`), and chart identifications `RΓ(U₀, 𝒦_X) ≃ q-Ω^•_{R,g}`
  (`GlobalModel.chartIso`). "Determined by the affine complexes with their specified pullbacks" is
  the chart roof (`ChartRoof`, `Sec5t2`): a strict roof of `𝓑(X)^op`-diagrams between the sections
  of `𝒦_X` on the basis and the completed affine diagram whose components are `M.chartIso` followed
  by the specified limit components and changes of coordinates (it induces an identification in the
  localized category of `𝓑(X)^op`-diagrams, `BasisModel`).
* `𝒦_X|_{U₀} ≃ ℒ_g` is an equivalence of presheaves of derived sections on `(U₀)_ét` with the complex
  of an augmented chart (`LocalSheaf`), and `𝒦_X/h ≃ Ω^•_{X₀/ℤ}` is an equivalence of the whole
  special-fibre diagram (`SpecialDiagram`).
* The glued object `i_{X*}𝒦_X` on `X_ét` is recorded by a K-injective complex of sheaves on `X_ét`
  whose presheaf of sections is coherently identified with `W ↦ C_q(W) = RΓ(W₀, 𝒦_X)`; its
  boundedness below is a bounded-below representative. (Deviation: it is kept as a complex of
  sheaves of `A`-modules; forgetting the `A`-module structure is exact.)
* `(ℙ¹_S)^d` is the `d`-fold product over `Spec S` of `Proj S[x₀, x₁]` (standard grading).
* The pullback `a^* : C_q(Y) → C_q(X)` of Definition 5.9.1 is the map induced on global sections by
  the actual sheaf pullback: a bundled `Action` (the data and laws of `globalPullback`, `Sec5i`)
  whose maps reduce modulo `h` to the ordinary de Rham pullbacks on affines (`OrdinarySquares`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone diagramEquivalences)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Theorem 5.8.21: globalization of the `q`-de Rham complex with étale coordinates -/

section Globalisation

/-- Paper: Complete Theorem A.5.8.22, p. 557 (proof: "The basis of affines with étale coordinates detects
equivalences of sheaves"). A chain map of sheaf complexes on a small étale site induces a natural
map of the presheaves of sections. -/
theorem secMap_naturality {Z : Scheme.{0}} (A : Type*) [Ring A]
    {I I' : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat A)) ℤ} (φ : I ⟶ I')
    {W W' : Z.Etaleᵒᵖ} (u : W ⟶ W') :
    (secFunctor A I).map u ≫ (((sheafSections _ _).obj W').mapHomologicalComplex (.up ℤ)).map φ =
      (((sheafSections _ _).obj W).mapHomologicalComplex (.up ℤ)).map φ ≫
        (secFunctor A I').map u := by
  exact ((NatTrans.mapHomologicalComplex ((sheafSections _ _).map u) (.up ℤ)).naturality φ).symm

/-- Paper: Complete Theorem A.5.8.22, p. 557. The map of presheaves of sections `Γ(−, I) → Γ(−, I')` induced by
a chain map `I → I'` of sheaf complexes. -/
@[expose] def secMap {Z : Scheme.{0}} (A : Type*) [Ring A]
    {I I' : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat A)) ℤ} (φ : I ⟶ I') :
    secFunctor A I ⟶ secFunctor A I' where
  app W := (((sheafSections _ _).obj W).mapHomologicalComplex (.up ℤ)).map φ
  naturality _ _ u := secMap_naturality A φ u

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Theorem A.5.8.22, p. 557 ("The affine complexes in étale coordinates, together with their
specified pullbacks, determine ..."). A coherent identification of a model `M` of `𝒦_X` with the
affine complexes: an isomorphism, in the localization of `𝓑(X)^op`-diagrams at objectwise
quasi-isomorphisms, between the presheaf `U ↦ RΓ(U₀, 𝒦_X)` on the basis and the completed affine
diagram `U ↦ 𝒬(U)` of a Kan model. -/
@[expose] def BasisModel (M : GlobalModel f) {Ch : Choices} (K : KanModel Ch) :=
  (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj ((basisFibre f).op ⋙ secFunctor Sh M.I) ≅
    (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K)

/-- Paper: Complete Theorem A.5.8.22, p. 557, `thm:framedqglobalisation`, TeX 5347–5388, displays
(5.8.26)–(5.8.27). Let `X` be smooth over `S = ℤ[q]`, `A = ℤ[[q − 1]]`, and fix a coherent Kan model
of the affine diagram. There is a derived `h`-complete object `𝒦_X` of the derived category of
sheaves of `A`-modules on `(X₀)_ét` (a model `M`, which carries `RΓ(U₀, 𝒦_X) ≃ q-Ω^•_{R,g}` and
`𝒦_X/h ≃ Ω^•_{X₀/ℤ}`) such that
* it is determined by the affine complexes with their specified pullbacks: a chart roof
  (`ChartRoof`) whose components are the chart identifications `M.chartIso`, the specified limit
  components and the changes of coordinates;
* the whole special-fibre diagram is the de Rham complex (`SpecialDiagram`);
* `𝒦_X|_{U₀} ≃ ℒ_g` on every chart, as an equivalence of presheaves of derived sections on `(U₀)_ét`
  (`LocalSheaf`);
* the chart identifications are the compatible ones: restriction along the special fibre of every
  map of charts over `X` (in particular a change of étale coordinates, `φ = id`) is the affine
  pullback `AffineChart.map φ` of §3;
* on `X_ét` the glued object `i_{X*}𝒦_X` lies in `D⁺`: there is a K-injective complex `H` of
  sheaves on `X_ét`, quasi-isomorphic to a complex concentrated in degrees `≥ 0`, whose presheaf of
  sections is coherently identified with `W ↦ RΓ(W₀, 𝒦_X)` (its derived sections over `U` are the
  sections over `U₀`). -/
theorem framedqGlobalisation (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) :
    ∃ M : GlobalModel f,
      ChartRoof M K ∧ SpecialDiagram M ∧ (∀ c, LocalSheaf M c) ∧
      (∀ (c c' : EtaleChartOver f) (φ : c.R →ₐ[S] c'.R),
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = c'.map →
        ∀ u : c'.fibreObj ⟶ c.fibreObj, u.left = Spec.map (CommRingCat.ofHom (fibreHom φ)) →
          sectionsMap M.I u ≫ (M.chartIso c').hom =
            (M.chartIso c).hom ≫ AffineChart.map (X := c.toAffineChart) (Y := c'.toAffineChart) φ) ∧
      ∃ (H H' : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ) (j : H' ⟶ H),
        H.IsKInjective ∧ H'.IsStrictlyGE 0 ∧ QuasiIso j ∧
          Nonempty ((diagramEquivalences (qis Sh) X.Etaleᵒᵖ).Q.obj (secFunctor Sh H) ≅
            (diagramEquivalences (qis Sh) X.Etaleᵒᵖ).Q.obj (cqPresheaf f M)) := by
  sorry

/-- Paper: Complete Theorem A.5.8.22, p. 557, TeX 5385–5387 ("The object is unique up to the isomorphism
compatible with the specified descent data"). For two models `M, M'` of `𝒦_X` with coherent
identifications `e, e'` with the affine complexes, there is a unique morphism
`u : 𝒦_X → 𝒦'_X` in the derived category of sheaves which is represented by a quasi-isomorphism of
sheaf complexes `φ : M.I → M'.I` carrying `e` to `e'` on the basis (different chain representatives
`φ` of the same `u` allowed). -/
@[expose] def Uniqueness {Ch : Choices} (K : KanModel Ch) (M M' : GlobalModel f)
    (e : BasisModel f M K) (e' : BasisModel f M' K) : Prop :=
  ∃! u : DerivedCategory.Q.obj M.I ⟶ DerivedCategory.Q.obj M'.I,
    ∃ φ : M.I ⟶ M'.I, QuasiIso φ ∧ DerivedCategory.Q.map φ = u ∧
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.map
        (Functor.whiskerLeft (basisFibre f).op (secMap Sh φ)) ≫ e'.hom = e.hom

/-- Paper: Complete Theorem A.5.8.22, p. 557, TeX 5385–5387 ("The object is unique up to the isomorphism
compatible with the specified descent data"). For `X` smooth over `S`, two models of `𝒦_X` with
coherent identifications `e, e'` with the affine complexes are related by a unique derived morphism
compatible with them (`Uniqueness`). -/
theorem framedq_unique (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K)
    (M M' : GlobalModel f) (e : BasisModel f M K) (e' : BasisModel f M' K) :
    Uniqueness f K M M' e e' := by
  sorry

section

private theorem sec5u_chartFibreIso (c : EtaleChartOver f) :
    Nonempty (c.fibreObj ≅ (fibreEtale f).obj (@Scheme.Etale.mk _ _ c.map c.etale)) := by
  refine ⟨MorphismProperty.Over.isoMk c.isPullback_fibreTo.isoPullback ?_⟩
  exact c.isPullback_fibreTo.isoPullback_hom_snd

end

/-- Paper: Complete Theorem A.5.8.22, p. 557, display (ADI 5.8.27), TeX 5368–5381. Let `X` be smooth over `S`, `M`
a model of `𝒦_X` with a chart roof (`ChartRoof`, so the factor identifications below are the
chart identifications `M.chartIso`), and `A` the transported augmented diagram (`IsTransported`,
`A(U) ≃ A_q(U)` for every choice of resolutions). Let `U_• → X` be an étale hypercover whose `n`-th
term is a disjoint union of affines `Spec R_{nλ}` with étale coordinates `g_{nλ}` (charts `c n λ`
with a coproduct decomposition `i n`). Then
`RΓ(X₀, 𝒦_X) ≃ A_q(X) ≃ Tot_{[n] ∈ Δ} (∏_λ q-Ω^•_{R_{nλ}, g_{nλ}})`: the augmentation of `A` along
the hypercover is a homotopy limit cone, each `A_q(U_n) → ∏_λ A_q(U_{nλ})` is a homotopy product,
and each factor `RΓ(U_{nλ} ×_X X₀, 𝒦_X)` is identified with `RΓ(U_{nλ,0}, 𝒦_X)` by an isomorphism
`U_{nλ,0} ≅ U_{nλ} ×_X X₀` of étale `X₀`-schemes, and then with `q-Ω^•_{R_{nλ}, g_{nλ}}` by
`M.chartIso` (the same comparison as in the chart roof). The formula holds for every such hypercover
and all choices of coordinates. -/
theorem framedq_tot (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (M : GlobalModel f)
    (_hR : ChartRoof M K) (A : X.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ)
    (_hA : IsTransported M A) (D : SimplexCategoryᵒᵖ ⥤ X.Etale)
    (a : (Functor.const SimplexCategory).obj (op (topEtale X)) ⟶ D.rightOp) (_hD : localFill D)
    (ι : SimplexCategory → Type) (c : ∀ n, ι n → EtaleChartOver f)
    (i : ∀ n l, @Scheme.Etale.mk _ _ (c n l).map (c n l).etale ⟶ D.obj (op n))
    (_hi : ∀ n, Nonempty (IsColimit (Cofan.mk _ (i n)))) :
    let W := HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)
    IsHomotopyLimitCone W ((Functor.constComp _ _ A).inv ≫ Functor.whiskerRight a A) ∧
      (∀ n, IsHomotopyLimitCone W
        (Discrete.natTrans (fun l ↦ A.map (i n l.as).op) :
          (Functor.const (Discrete (ι n))).obj (A.obj (op (D.obj (op n)))) ⟶
            Discrete.functor
              (fun l ↦ A.obj (op (@Scheme.Etale.mk _ _ (c n l).map (c n l).etale))))) ∧
      ∀ n l, ∃ u : (c n l).fibreObj ⟶
          (fibreEtale f).obj (@Scheme.Etale.mk _ _ (c n l).map (c n l).etale), IsIso u := by
  obtain ⟨hHyper, hProd⟩ := etaleDescent _hf M A _hA
  refine ⟨hHyper D a _hD, ?_, ?_⟩
  · intro n
    exact hProd (D.obj (op n)) (ι n) _ (i n) (_hi n).some
  · intro n l
    obtain ⟨e⟩ := sec5u_chartFibreIso f (c n l)
    exact ⟨e.hom, inferInstance⟩

section

private theorem sec5u_injectiveResolution {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (L : CochainComplex C ℤ) [L.IsStrictlyGE 0] :
    ∃ (I : CochainComplex C ℤ) (r : L ⟶ I), QuasiIso r ∧ I.IsKInjective := by
  let K : CochainComplex.Plus C := ⟨L, 0, inferInstance⟩
  obtain ⟨J, _, r, hr⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  exact ⟨_, r.hom, hr, inferInstanceAs
    (CochainComplex.IsKInjective (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj J.obj))⟩

private theorem sec5u_liftReflectsZero {X : Scheme.{0}}
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
    (W : X.Etaleᵒᵖ)
    (hz : IsZero (DerivedCategory.Q.obj ((secFunctor ShU ((hatCx _).obj I)).obj W))) :
    IsZero (DerivedCategory.Q.obj ((secFunctor Sh I).obj W)) := by
  let L := (secFunctor Sh I).obj W
  let F := ModuleCat.uliftFunctor.{1, 0} Sh ⋙
    ModuleCat.restrictScalars (show ShU →+* Sh from (ULift.ringEquiv (R := Sh)).toRingHom)
  have : F.PreservesHomology := inferInstanceAs ((_ ⋙ _).PreservesHomology)
  have : F.ReflectsIsomorphisms := inferInstanceAs ((_ ⋙ _).ReflectsIsomorphisms)
  have hz' : IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj L)) := hz
  let z : L ⟶ L := 0
  have hLift : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map z) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hz'.isIso hz' _)
  have hZ : QuasiIso z := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology z F).mp hLift
  have : IsIso (DerivedCategory.Q.map z) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ z).mpr hZ
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← IsIso.hom_inv_id (DerivedCategory.Q.map z)]
  simp only [z, Functor.map_zero, zero_comp]

end

/-- Paper: Complete Theorem A.5.8.22 and §A.5.8, p. 557 (joint non-vacuity). For the affine line
`X = Spec S[x]` (smooth over `S`) there are a coherent Kan model, a model `M` of `𝒦_X` with a chart
roof and a coherent identification with the affine complexes, selected charts with resolution data,
the structure module (killed at finite precision) with a K-injective resolution, ordinary forms on
`X₀` with a K-injective resolution, a chart `c` mapping isomorphically to `X` which is the only
summand of the constant hypercover (its coproduct decomposition), and both `A_q(X)` and `C_q(X)`
are nonzero. -/
theorem framedq_joint :
    let R := MvPolynomial (Fin 1) S
    let X := Spec (CommRingCat.of R)
    let f := Spec.map (CommRingCat.ofHom (algebraMap S R))
    let D := (Functor.const SimplexCategoryᵒᵖ).obj (topEtale X)
    ∃ (_hf : Smooth f) (Ch : Choices) (K : KanModel Ch) (_H : Coherent K)
      (M : GlobalModel f) (F : ResolutionCover f) (d : ResolutionData F M)
      (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
      (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
      (r : (HomologicalComplex.single _ (.up ℤ) 0).obj O ⟶ I)
      (c : EtaleChartOver f) (i : ∀ _ : Unit, @Scheme.Etale.mk _ _ c.map c.etale ⟶ topEtale X)
      (a : (Functor.const SimplexCategory).obj (op (topEtale X)) ⟶ D.rightOp)
      (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
      (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
        (ModuleCat.{0} Sh)) ℤ)
      (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J),
      ChartRoof M K ∧ Nonempty (BasisModel f M K) ∧ IsPrecisionStructure d O ∧
      PrecisionBound F O ∧ QuasiIso r ∧ I.IsKInjective ∧ QuasiIso ι ∧ J.IsKInjective ∧
      localFill D ∧ IsIso c.map ∧ Nonempty (IsColimit (Cofan.mk _ i)) ∧
      ¬ IsZero (DerivedCategory.Q.obj (Aq F I)) ∧ ¬ IsZero (DerivedCategory.Q.obj (Cq M)) := by
  dsimp only
  obtain ⟨M, Ch, K, hK, _, _, hf, _, hRoof, hCover, hCq⟩ := globalComplexes_joint
  obtain ⟨_, F, _, _, _, _, _⟩ := resolution_joint
  obtain ⟨d⟩ := exists_resolutionData hf F M
  obtain ⟨O, hO⟩ := exists_precisionStructure hf F M d
  obtain ⟨I, r, hr, hI⟩ := sec5u_injectiveResolution ((HomologicalComplex.single _ (.up ℤ) 0).obj O)
  obtain ⟨Ω, _, _, _⟩ := M.fibre
  obtain ⟨J, ι, hι, hJ⟩ := sec5u_injectiveResolution (Ω.complex.extend ComplexShape.embeddingUpNat)
  let c : EtaleChartOver _ :=
    ⟨CommAlgCat.of S (MvPolynomial (Fin 1) S), 1, Graph.identityChart 1,
      𝟙 _, inferInstance, Category.id_comp _⟩
  let i : ∀ _ : Unit, @Scheme.Etale.mk _ _ c.map c.etale ⟶ topEtale _ := fun _ ↦ 𝟙 _
  let T := topEtale (Spec (CommRingCat.of (MvPolynomial (Fin 1) S)))
  let a : (Functor.const SimplexCategory).obj (op T) ⟶
      ((Functor.const SimplexCategoryᵒᵖ).obj T).rightOp := 𝟙 _
  refine ⟨hf, Ch, K, hK, M, F, d, O, I, r, c, i, a, Ω, J, ι, hRoof, ?_, hO,
    precisionBound_of_structure hf d O hO, hr, hI, hι, hJ, hCover, ?_, ?_, ?_, hCq⟩
  · obtain ⟨_, _, l, r, hRoof⟩ := hRoof
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    let B := diagramEquivalences (qis Sh) (Basis f)ᵒᵖ
    let e₁ := Localization.isoOfHom B.Q B l (fun W ↦ (hRoof.2 W.unop).1)
    let e₂ := Localization.isoOfHom B.Q B r (fun W ↦ (hRoof.2 W.unop).2.1)
    exact ⟨e₁.symm ≪≫ e₂⟩
  · exact inferInstanceAs (IsIso (𝟙 _))
  · exact ⟨(colimitCoconeOfUnique (fun _ : Unit ↦ T)).isColimit⟩
  · obtain ⟨e⟩ := aq_cq hf F M d O hO I r hr hI
    exact fun hz ↦ hCq (sec5u_liftReflectsZero M.I _ (hz.of_iso e.symm))

end Globalisation

/-! ### Definition 5.9.1: the cohomology modules -/

section ProperCohomology

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.9.1, p. 559, display (A.5.9.1). `H_q^j(X) = H^j(C_q(X))`, the cohomology of
the derived sections `C_q(X) = RΓ((X₀)_ét, 𝒦_X)` (≃ `A_q(X)`, `aq_cq`). -/
@[expose] def Hq (M : GlobalModel f) (j : ℤ) : ModuleCat.{0} Sh := (Cq M).homology j

/-- Paper: Complete Definition A.5.9.1, p. 559, `def:i46-proper-cohomology`, TeX 5464–5476 ("the pullback
`a₀⁻¹𝒦_Y → 𝒦_X` gives ... a map `a^* : C_q(Y) → C_q(X)`"), with Proposition 5.6.2 (`globalPullback`,
`Sec5i`). The actual sheaf pullback, bundled: models `M f hf` of `𝒦_X` for all smooth `X`, and the
chain maps `θ_a(W, V, t) : Γ(W, 𝒦_Y) → Γ(V, 𝒦_X)` on sections over every square `t : V → W` lying
over `a₀`, with the laws of `globalPullback`: naturality on squares, composition, identity,
quasi-isomorphism for étale `a` and isomorphic `t`, and the affine pullbacks `AffineChart.map φ` on
special fibres of charts under the chosen chart identifications. -/
structure Action where
  /-- The models of `𝒦_X`. -/
  M : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)), Smooth f → GlobalModel f
  /-- The pullbacks on sections over squares lying over `a₀`. -/
  θ : ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (W : (EtaleSite.thickening g 0).Etale) (V : (EtaleSite.thickening f 0).Etale)
        (t : V.left ⟶ W.left), t ≫ W.hom = V.hom ≫ specialMap a ha →
          (sectionsCx (M g hg).I W ⟶ sectionsCx (M f hf).I V)
  /-- Naturality, composition, identity, étale invariance and the affine pullbacks. -/
  laws :
      (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
          {W₁ W₂ : (EtaleSite.thickening g 0).Etale} {V₁ V₂ : (EtaleSite.thickening f 0).Etale}
          (u : W₁ ⟶ W₂) (v : V₁ ⟶ V₂) (t₁ : V₁.left ⟶ W₁.left) (t₂ : V₂.left ⟶ W₂.left)
          (h₁ : t₁ ≫ W₁.hom = V₁.hom ≫ specialMap a ha)
          (h₂ : t₂ ≫ W₂.hom = V₂.hom ≫ specialMap a ha), v.left ≫ t₂ = t₁ ≫ u.left →
          sectionsMapCx (M g hg).I u ≫ θ a ha hf hg W₁ V₁ t₁ h₁ =
            θ a ha hf hg W₂ V₂ t₂ h₂ ≫ sectionsMapCx (M f hf).I v) ∧
      (∀ {X Y Z : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          {k : Z ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ g = f)
          (hb : b ≫ k = g) (hab : (a ≫ b) ≫ k = f) (hf : Smooth f) (hg : Smooth g) (hk : Smooth k)
          (W : (EtaleSite.thickening k 0).Etale) (V : (EtaleSite.thickening g 0).Etale)
          (U : (EtaleSite.thickening f 0).Etale) (t : V.left ⟶ W.left) (s : U.left ⟶ V.left)
          (ht : t ≫ W.hom = V.hom ≫ specialMap b hb) (hs : s ≫ V.hom = U.hom ≫ specialMap a ha)
          (hc : (s ≫ t) ≫ W.hom = U.hom ≫ specialMap (a ≫ b) hab),
          θ (a ≫ b) hab hf hk W U (s ≫ t) hc = θ b hb hg hk W V t ht ≫ θ a ha hf hg V U s hs) ∧
      (∀ {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (hf : Smooth f)
          (W : (EtaleSite.thickening f 0).Etale) h₁,
          θ (𝟙 X) (Category.id_comp f) hf hf W W (𝟙 _) h₁ = 𝟙 _) ∧
      (∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g), Etale a →
          ∀ W V t h₁, IsIso t → QuasiIso (θ a ha hf hg W V t h₁)) ∧
      ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
        (c : EtaleChartOver g) (d : EtaleChartOver f) (φ : c.R →ₐ[S] d.R),
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = d.map ≫ a →
        let t := Spec.map (CommRingCat.ofHom (fibreHom φ))
        ∃ ht, DerivedCategory.Q.map (θ a ha hf hg c.fibreObj d.fibreObj t ht) ≫
          ((M f hf).chartIso d).hom = ((M g hg).chartIso c).hom ≫
            AffineChart.map (X := c.toAffineChart) (Y := d.toAffineChart) φ

/-- Paper: Complete Definition A.5.9.1, p. 559. The pullback `a^* : C_q(Y) → C_q(X)` on global sections induced
by an `Action`: `θ_a` over the square `X₀ → Y₀` of terminal objects. -/
@[expose] def pb (D : Action) {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    {g : Y ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (ha : a ≫ g = f)
    (hf : Smooth f) (hg : Smooth g) : Cq (D.M g hg) ⟶ Cq (D.M f hf) :=
  D.θ a ha hf hg (topEtale _) (topEtale _) (specialMap a ha)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Complete Definition A.5.9.1, p. 559, and Proposition 5.6.2. The de Rham complex `Ω^•_{B/ℤ}` of a ring
`B`, regarded as a `ℤ`-indexed complex of `Ŝ`-modules through `q ↦ 1`. -/
@[expose] def dr (B : CommRingCat.{0}) : (CochainComplex (ModuleCat.{0} Sh) ℤ) :=
  (((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
    (KaehlerDifferential.deRhamComplex ℤ B)).extend ComplexShape.embeddingUpNat

/-- Paper: Complete Definition A.5.9.1, p. 559. The ordinary de Rham pullback `Ω^•_{B/ℤ} → Ω^•_{C/ℤ}` of a ring
map `B → C`, regarded over `Ŝ`. -/
@[expose] def drMap {B C : CommRingCat.{0}} (u : B ⟶ C) : dr B ⟶ dr C :=
  HomologicalComplex.extendMap
    (((ModuleCat.restrictScalars ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).map
      (EtaleSite.ordinaryMap u.hom)) ComplexShape.embeddingUpNat

/-- Paper: Complete Definition A.5.9.1, p. 559 ("The printed map comes from the sheaf pullback"), with
Proposition 5.6.2 ("`𝒦/h ≃ Ω^•_{X₀/ℤ}`") and Lemma 5.10.4. The pullbacks of an `Action` reduce modulo
`h` to the ordinary de Rham pullbacks: there are identifications
`RΓ(V, 𝒦_X)/h ≃ Ω^•_{B/ℤ}` for every affine étale `V = Spec B → X₀`, under which the reduction of
`θ_a` along every square of affines over `a₀` (ring map `u : B_W → B_V`) is the de Rham map of `u`. -/
@[expose] def OrdinarySquares (D : Action) : Prop :=
  ∃ e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f)
    (V : (EtaleSite.thickening f 0).AffineEtale),
    DerivedCategory.Q.obj (derivedRed 1 (sectionsCx (D.M f hf).I
      ((Scheme.AffineEtale.Spec _).obj V))) ≅ DerivedCategory.Q.obj (dr V.left.unop),
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
      (W : (EtaleSite.thickening g 0).AffineEtale) (V : (EtaleSite.thickening f 0).AffineEtale)
      (u : W.left.unop ⟶ V.left.unop) (hu : Spec.map u ≫ ((Scheme.AffineEtale.Spec _).obj W).hom =
        ((Scheme.AffineEtale.Spec _).obj V).hom ≫ specialMap a ha),
      DerivedCategory.Q.map (derivedRedMap 1
        (D.θ a ha hf hg _ _ (Spec.map u) hu)) ≫ (e f hf V).hom =
        (e g hg W).hom ≫ DerivedCategory.Q.map (drMap u)

/-- Paper: Complete Definition A.5.9.1, p. 559, `def:i46-proper-cohomology`, TeX 5464–5476 ("the pullback
`a₀⁻¹𝒦_Y → 𝒦_X` gives ... a map `a^* : C_q(Y) → C_q(X)` in `D(Ŝ)`. The identities for composition
and the identity morphism follow from those for the maps of sheaf complexes"). There is an actual
sheaf pullback (`Action`) reducing modulo `h` to the ordinary de Rham pullbacks
(`OrdinarySquares`), and the induced maps `a^* = Q(pb D a)` on `C_q` satisfy `(b a)^* = a^* b^*`,
`id^* = id`, and are isomorphisms for isomorphisms `a`. -/
theorem cq_pullback :
    ∃ D : Action, OrdinarySquares D ∧
      (∀ {X Y Z : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
          {k : Z ⟶ Spec (CommRingCat.of S)} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ g = f)
          (hb : b ≫ k = g) (hab : (a ≫ b) ≫ k = f) (hf : Smooth f) (hg : Smooth g)
          (hk : Smooth k), DerivedCategory.Q.map (pb D (a ≫ b) hab hf hk) =
            DerivedCategory.Q.map (pb D b hb hg hk) ≫ DerivedCategory.Q.map (pb D a ha hf hg)) ∧
      (∀ {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} (hf : Smooth f),
          DerivedCategory.Q.map (pb D (𝟙 X) (Category.id_comp f) hf hf) = 𝟙 _) ∧
      ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
        (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g), IsIso a →
        IsIso (DerivedCategory.Q.map (pb D a ha hf hg)) := by
  sorry

end ProperCohomology

/-! ### Lemma 5.9.2: finite resolutions over the completed base -/

section RegularBase

section

local notation "Ih" => (Ideal.span (Set.singleton h))
local notation "t" => (algebraMap S Sh h)

private theorem sec5u_completedBaseAug :
    ∃ e : Sh →+* ℤ, Function.Surjective e ∧ RingHom.ker e = Ideal.span {t} := by
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker' : Ideal.span {h} = RingHom.ker ev := by
    simpa only [ev, h, Polynomial.C_1] using (Polynomial.ker_evalRingHom (1 : ℤ)).symm
  have hker : Ih = RingHom.ker ev := hker'
  have heval : Function.Surjective ev := fun z ↦ ⟨Polynomial.C z, Polynomial.eval_C⟩
  let e : (S ⧸ Ih) ≃+* ℤ :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective heval)
  let red := (AdicCompletion.evalOneₐ Ih).toRingHom
  refine ⟨e.toRingHom.comp red, e.surjective.comp (AdicCompletion.evalOneₐ_surjective Ih), ?_⟩
  rw [RingHom.ker_comp_of_injective _ e.injective,
    AdicCompletion.ker_evalOneₐ_eq_map Ih (Submodule.fg_span_singleton h)]
  have hmap : Ideal.map (algebraMap S Sh) (Ideal.span {h}) = Ideal.span {t} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact hmap

private theorem sec5u_completedBaseMaximal (e : Sh →+* ℤ) (he : Function.Surjective e)
    (hker : RingHom.ker e = Ideal.span {t}) (m : Ideal Sh) [m.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2 := by
  have hmap : Ideal.map (algebraMap S Sh) (Ideal.span {h}) = Ideal.span {t} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hJmap : Ideal.map (algebraMap S Sh) Ih = RingHom.ker e := hmap.trans hker.symm
  have : IsAdicComplete (RingHom.ker e) Sh :=
    hJmap ▸ AdicCompletion.isAdicComplete_self Ih (Submodule.fg_span_singleton h)
  have hJm : RingHom.ker e ≤ m := (IsAdicComplete.le_jacobson (RingHom.ker e)).trans
    (Ideal.ringJacobson_le_jacobson.trans (Ideal.jacobson_eq_self_of_isMaximal (I := m)).le)
  have hp : (m.map e).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le he hJm
  have hpht : (m.map e).height = 1 :=
    IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField
  have hlt : RingHom.ker e < m := lt_of_le_of_ne hJm fun hEq ↦ by
    rw [← hEq, RingHom.map_ker, Ideal.height_bot] at hpht
    exact zero_ne_one hpht
  have hreg : IsSMulRegular Sh h := Module.Flat.isSMulRegular_of_isRegular
    (IsRegular.of_ne_zero (by simpa only [h, Polynomial.C_1] using
      (Polynomial.X_sub_C_ne_zero (1 : ℤ))))
  have ht : t ∈ nonZeroDivisors Sh := by
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply (Commute.isRegular_iff fun x : Sh ↦ Commute.all _ x).mpr
    simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using hreg
  have hJprime : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  have hheight : 2 ≤ m.height := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ (RingHom.ker e).height + 1 := by
        rw [hker]
        exact add_le_add_left (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ht) 1
      _ ≤ m.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (m.map e)
  have hp' : m.map e = Ideal.span {p} := hp
  have hgen : m = Ideal.span {t, (p : Sh)} := by
    have hmap : (Ideal.span {(p : Sh)}).map e = m.map e := by
      rw [hp', Ideal.map_span, Set.image_singleton, map_intCast, Int.cast_id]
    have hcm := Ideal.comap_map_of_surjective e he m
    rw [← RingHom.ker_eq_comap_bot, sup_of_le_left hJm, ← hmap,
      Ideal.comap_map_of_surjective e he, ← RingHom.ker_eq_comap_bot, hker,
      sup_comm, ← Ideal.span_insert] at hcm
    exact hcm.symm
  let L := Localization.AtPrime m
  let a := algebraMap Sh L
  have hdim : 2 ≤ ringKrullDim L := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m L]
    exact WithBot.coe_le_coe.mpr hheight
  have hspan : (IsLocalRing.maximalIdeal L).spanFinrank ≤ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, congrArg (Ideal.map a) hgen,
      Ideal.map_span, Set.image_pair]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite
      ((Set.finite_singleton (a (p : Sh))).insert (a t))).trans ?_
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le (a t) {a (p : Sh)}
  have hspan' : ((IsLocalRing.maximalIdeal L).spanFinrank : WithBot ℕ∞) ≤ 2 := by
    exact_mod_cast hspan
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le L (hspan'.trans hdim),
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal L).trans hspan') hdim⟩

end

/-- Paper: Complete Lemma A.5.9.2, p. 559, `lem:i46-regular-base`, first assertion, TeX 5478–5480. The ring
`Ŝ = ℤ[[h]]` has global dimension two: every `Ŝ`-module has projective dimension at most two, and
some module (e.g. `Ŝ/(p, h) = 𝔽_p`) has projective dimension exactly two. -/
theorem completedBase_gldim :
    (∀ M : ModuleCat.{0} Sh, HasProjectiveDimensionLE M 2) ∧
      ∃ M : ModuleCat.{0} Sh, ¬ HasProjectiveDimensionLE M 1 := by
  obtain ⟨e, he, hker⟩ := sec5u_completedBaseAug
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top e)
  have hMax : (∀ (p : Ideal Sh), ∀ _ : p.IsMaximal, IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) ≤ (2 : WithBot ℕ∞)) ∧
      ∃ p : Ideal Sh, ∃ _ : p.IsMaximal, ringKrullDim (Localization.AtPrime p) = (2 : WithBot ℕ∞) := by
    refine ⟨?_, m, hm, (sec5u_completedBaseMaximal e he hker m).2⟩
    intro p hp
    obtain ⟨hreg, hdim⟩ := sec5u_completedBaseMaximal e he hker p
    exact ⟨hreg, hdim.le⟩
  have hDim : (⨆ M : ModuleCat.{0} Sh, projectiveDimension M) = 2 :=
    ((Stacks.RegularRing.GlobalDimension.solution (R := Sh) 2).out 3 1).mp hMax
  refine ⟨fun M ↦ (projectiveDimension_le_iff M 2).mp ((le_iSup _ M).trans hDim.le), ?_⟩
  by_contra! h
  have hLe : (⨆ M : ModuleCat.{0} Sh, projectiveDimension M) ≤ 1 :=
    iSup_le fun M ↦ (projectiveDimension_le_iff M 1).mpr (h M)
  rw [hDim] at hLe
  norm_num at hLe

/-- Paper: Complete Lemma A.5.9.2, p. 559, second assertion, TeX 5480–5481. Every finite `Ŝ`-module `N` has a
resolution `0 → P₂ → P₁ → P₀ → N → 0` of length at most two by finite projective `Ŝ`-modules. -/
theorem completedBase_resolution (N : Type) [AddCommGroup N] [Module Sh N] [Module.Finite Sh N] :
    ∃ (P₀ P₁ P₂ : Type) (_ : AddCommGroup P₀) (_ : AddCommGroup P₁) (_ : AddCommGroup P₂)
      (_ : Module Sh P₀) (_ : Module Sh P₁) (_ : Module Sh P₂)
      (d₂ : P₂ →ₗ[Sh] P₁) (d₁ : P₁ →ₗ[Sh] P₀) (ε : P₀ →ₗ[Sh] N),
      Module.Finite Sh P₀ ∧ Module.Finite Sh P₁ ∧ Module.Finite Sh P₂ ∧
      Module.Projective Sh P₀ ∧ Module.Projective Sh P₁ ∧ Module.Projective Sh P₂ ∧
      Function.Injective d₂ ∧ LinearMap.range d₂ = LinearMap.ker d₁ ∧
      LinearMap.range d₁ = LinearMap.ker ε ∧ Function.Surjective ε := by
  obtain ⟨n, ε, hε⟩ := Module.Finite.exists_fin' Sh N
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Sh (LinearMap.ker ε)
  have hN : HasProjectiveDimensionLT (ModuleCat.of Sh N) 3 := completedBase_gldim.1 _
  have hK : HasProjectiveDimensionLT (ModuleCat.of Sh (LinearMap.ker ε)) 2 :=
    ((LinearMap.shortExact_shortComplexKer hε).hasProjectiveDimensionLT_X₃_iff 1
      (inferInstanceAs (Projective (ModuleCat.of Sh (Fin n → Sh))))).mp hN
  have hP : HasProjectiveDimensionLT (ModuleCat.of Sh (LinearMap.ker f)) 1 :=
    ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff 0
      (inferInstanceAs (Projective (ModuleCat.of Sh (Fin m → Sh))))).mp hK
  have hProjective : Module.Projective Sh (LinearMap.ker f) :=
    (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr hP)
  let d₁ := (LinearMap.ker ε).subtype.comp f
  refine ⟨Fin n → Sh, Fin m → Sh, LinearMap.ker f, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (LinearMap.ker f).subtype, d₁, ε,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hProjective,
    (LinearMap.ker f).injective_subtype, ?_, ?_, hε⟩
  · rw [Submodule.range_subtype]
    ext x
    simp only [d₁, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.coe_eq_zero]
  · exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)).trans
      (Submodule.range_subtype _)

end RegularBase

/-! ### Propositions 5.9.3 and 5.9.4: finiteness and products of projective lines -/

section ProperFinite

/-- Paper: Complete Proposition A.5.9.3, p. 559, `prop:properqfinite`, TeX 5485–5528. Let `X` be proper and
smooth over `S = ℤ[q]`. The complex `C_q(X)` of derived sections of `𝒦_X` on `(X₀)_ét` is perfect
over `Ŝ = ℤ[[q − 1]]`: it is isomorphic in `D(Ŝ)` to a bounded complex of finite projective
`Ŝ`-modules. In particular every `H_q^j(X)` is a finite `Ŝ`-module. -/
theorem properqFinite {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (_hf : Smooth f)
    (_hp : IsProper f) (M : GlobalModel f) :
    (∃ (P : CochainComplex (ModuleCat.{0} Sh) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ n, Module.Finite Sh (P.X n) ∧ Module.Projective Sh (P.X n)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (Cq M))) ∧
      ∀ j, Module.Finite Sh (Hq M j) := by
  sorry

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Paper: Complete Proposition A.5.9.4, p. 560. The projective line `ℙ¹_S = Proj S[x₀, x₁]` (standard grading)
over `Spec S`. -/
@[expose] def projLine : Over (Spec (CommRingCat.of S)) :=
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) S) ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial.homogeneousSubmodule (Fin 2) S 0))))

/-- Paper: Complete Proposition A.5.9.4, p. 560. The `d`-fold product `(ℙ¹_S)^d` over `Spec S`. -/
@[expose] def projLinePow (d : ℕ) : Over (Spec (CommRingCat.of S)) := ∏ᶜ (fun _ : Fin d ↦ projLine)

/-- Paper: Complete Proposition A.5.9.4, p. 560, `prop:properproducts`, TeX 5530–5546. For `X = (ℙ¹_S)^d`
(smooth and proper over `S`, `projLinePow_geometry`) and every model of `𝒦_X`, `H_q^{2r}(X) ≃ Ŝ^{binom(d, r)}` for
`0 ≤ r ≤ d`, and `H_q^j(X) = 0` in all other degrees. -/
theorem properProducts (d : ℕ) (M : GlobalModel (projLinePow d).hom) :
    (∀ r : ℕ, r ≤ d →
      Nonempty (Hq M (2 * r) ≅ ModuleCat.of Sh (Fin (d.choose r) → Sh))) ∧
      ∀ j : ℤ, (∀ r : ℕ, r ≤ d → j ≠ 2 * r) → IsZero (Hq M j) := by
  sorry

/-- Paper: Complete Proposition A.5.9.4, p. 560 ("For `X = (ℙ¹_S)^d`"). For every `d`, the product
`(ℙ¹_S)^d` is smooth and proper over `S` (for `d = 0` it is `Spec S` with its identity; in general by
base change and composition), and a model of `𝒦_{(ℙ¹_S)^d}` exists. -/
theorem projLinePow_geometry (d : ℕ) :
    Smooth (projLinePow d).hom ∧ IsProper (projLinePow d).hom ∧
      Nonempty (GlobalModel (projLinePow d).hom) := by
  sorry

/-- Paper: Complete §A.5.9 (joint non-vacuity for Propositions 5.9.3 and 5.9.4). The projective
line `ℙ¹_S` is smooth and proper over `S`, a model of `𝒦_{ℙ¹}` exists, and `H_q^0(ℙ¹)` is
nonzero. -/
theorem properq_joint :
    ∃ M : GlobalModel (projLinePow 1).hom,
      Smooth (projLinePow 1).hom ∧ IsProper (projLinePow 1).hom ∧ Nontrivial (Hq M 0) := by
  obtain ⟨hs, hp, ⟨M⟩⟩ := projLinePow_geometry 1
  obtain ⟨e⟩ := (properProducts 1 M).1 0 (Nat.zero_le _)
  obtain ⟨_, he, _⟩ := sec5u_completedBaseAug
  have : Nontrivial Sh := he.nontrivial
  have : Nonempty (Fin (Nat.choose 1 0)) := ⟨⟨0, by decide⟩⟩
  have hNontrivial : Nontrivial (Hq M (2 * (0 : ℕ))) := e.toLinearEquiv.symm.injective.nontrivial
  exact ⟨M, hs, hp, by simpa only [Nat.cast_zero, mul_zero] using hNontrivial⟩

end ProperFinite

end Masullo.ADI.Globalization
