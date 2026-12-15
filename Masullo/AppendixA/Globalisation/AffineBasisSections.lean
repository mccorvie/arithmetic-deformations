module

public import Masullo.AppendixA.Globalisation.ResolutionDirectImage
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Masullo.AppendixA.Globalisation.AffineBasisSections_Imports

/-! Complete, Appendix A.

ADI v1, §5.8.1, pp. 74–75 (TeX lines 5098–5222): the augmentation on an arbitrary smooth
scheme. Definition 5.8.14 (`def:i46-affine-basis`, TeX 5115–5147), Lemma 5.8.15
(`lem:i46-basis-sections`), Definition 5.8.16 (`def:i46-derived-reduction`) and Lemma 5.8.17
(`lem:i46-augmented-special`). Definition 5.8.18, Proposition 5.8.19, Lemma 5.8.20 and Example
5.8.1 are in `Sec5t2`.

Conventions (whole file).
* `X` (or `V`) is a scheme over `Spec S` with structure map `f`; smoothness `Smooth f` is bound
  explicitly on every paper claim. `V₀ = V ×_S ℤ` is `EtaleSite.thickening f 0`.
* The affine basis `𝓑(V)` is the category `Basis f` of étale charts `U = Spec R → V` over `S` with
  étale coordinates (`EtaleChartOver f`); an arrow `U → U'` over `V` is recorded by the
  `S`-algebra map `R' → R` inducing it.
* `𝒬(U) = R lim_m 𝒬_m(R)` is the strict completed affine diagram `completedCh K` of a coherent Kan
  model (`Sec4n`, `Sec5i`). `𝒬(V) = R lim_{U ∈ 𝓑(V)^op} 𝒬(U)` is a homotopy limit: an object `Q`
  with a cone `π` in the localization of the diagram category at the objectwise quasi-isomorphisms
  (ADII `IsHomotopyLimit`) which represents coherent cones from every test object
  (`IsUniversalCone`). The cone is *not* required to be strict on the unreplaced diagram (a
  strict cone need not exist: even `A → A² ← A` with both inclusions into the first factor has a
  homotopy pullback with `H¹ = A`, while strict cones factor through the ordinary pullback).
* The pullback `𝒬(V) → 𝒬(W)` along an étale `W → V` is the unique map identifying the two cones in
  the localization of the diagram category of `𝓑(W)^op` (`BasisPullback`), not a map
  characterized by its composites with the projections in `D(Ŝ)` one affine at a time.
* Derived sections on `(V₀)_ét` are the sections of a K-injective representative, as in `Sec5i`;
  their strict functoriality is `secFunctor` (`Sec5s2`).
* Derived reduction `L/hᵐ = L ⊗^L_A A_m` is represented by the cofibre of `hᵐ` on `L` (Deviation:
  this is the identification made in the proof of Lemma 5.8.17 through the free resolution
  `[A → A]` of `A_m`; it keeps the reduction in `D(A)`, by restriction of scalars along
  `A → A_m`). -/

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

/-! ### Definition 5.8.14: the affine basis and its augmentation -/

section AffineBasis

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Definition A.5.8.14, p. 554. The affine basis `𝓑(V)`: étale maps `U → V` over `S` with
`U = Spec R` affine admitting étale coordinates over `S` (in a fixed universe). -/
@[expose] def Basis := EtaleChartOver f

variable {f}

/-- Paper: Complete Definition A.5.8.14, p. 554. The identity ring map induces the identity of `U` over `V`. -/
theorem basisHom_id_over (c : Basis f) :
    Spec.map (CommRingCat.ofHom (AlgHom.id S c.R).toRingHom) ≫ c.map = c.map := by
  exact (Spec.map_id (CommRingCat.of c.R) ▸ Category.id_comp c.map)

/-- Paper: Complete Definition A.5.8.14, p. 554. Arrows over `V` compose. -/
theorem basisHom_comp_over {c c' c'' : Basis f} (φ : c'.R →ₐ[S] c.R) (ψ : c''.R →ₐ[S] c'.R)
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c'.map = c.map)
    (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ c''.map = c'.map) :
    Spec.map (CommRingCat.ofHom (φ.comp ψ).toRingHom) ≫ c''.map = c.map := by
  rw [specMap_algHom_comp ψ φ, Category.assoc, hψ, hφ]

/-- Paper: Complete Definition A.5.8.14, p. 554 ("An arrow in `𝓑(V)` is a morphism over `V`"). An arrow
`U → U'` of `𝓑(V)` is an `S`-algebra map `R' → R` whose spectrum lies over `V`. -/
instance instCategoryBasisSec5t : Category (Basis f) where
  Hom c c' := {φ : c'.R →ₐ[S] c.R // Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c'.map = c.map}
  id c := ⟨AlgHom.id S c.R, basisHom_id_over c⟩
  comp φ ψ := ⟨φ.1.comp ψ.1, basisHom_comp_over φ.1 ψ.1 φ.2 ψ.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (f)

/-- Paper: Complete Definition A.5.8.14, p. 554. The coordinate rings of the basis, as objects of the affine
category `𝒞` (Definition 4.2.1), contravariantly in `U`. -/
@[expose] def basisAff : (Basis f)ᵒᵖ ⥤ AffObj where
  obj c := ⟨c.unop.R, ⟨c.unop.dim, ⟨c.unop.chart⟩⟩⟩
  map u := u.unop.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15), first line. The values
`𝒬(U) = R lim_m 𝒬_m(R)` on the basis, through the strict completed affine diagram of a Kan
model. -/
@[expose] def basisDiagram {Ch : Choices} (K : KanModel Ch) :
    (Basis f)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  basisAff f ⋙ completedCh K

section

variable {J : Type*} [Category* J]

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15), second line (`R lim` over a diagram). A cone
`π` from `Q` to a diagram `D` of complexes of `Ŝ`-modules *in the localization of the diagram
category* at the objectwise quasi-isomorphisms is universal: composing with `π` is a bijection from
`Hom(B, Q)` (in the localization of complexes at the quasi-isomorphisms) to the coherent cones from
`B`, for every test complex `B`. Then `Q = R lim D`. -/
@[expose] def IsUniversalCone {D : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    {Q : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (π : (derivedConst (qis Sh) J).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) J).Q.obj D) : Prop :=
  ∀ B : CochainComplex (ModuleCat.{0} Sh) ℤ,
    Function.Bijective (fun g : (qis Sh).Q.obj B ⟶ (qis Sh).Q.obj Q ↦
      (derivedConst (qis Sh) J).map g ≫ π)

/-- Paper: Complete Definition A.5.8.14, p. 554. Evaluation at an object `j` inverts the objectwise
quasi-isomorphisms of diagrams. -/
theorem evalLoc_inverts (j : J) :
    (diagramEquivalences (qis Sh) J).IsInvertedBy
      ((evaluation J (CochainComplex (ModuleCat.{0} Sh) ℤ)).obj j ⋙ (qis Sh).Q) :=
  fun _ _ g hg ↦ Localization.inverts (qis Sh).Q (qis Sh) (g.app j) (hg j)

/-- Paper: Complete Definition A.5.8.14, p. 554. Evaluation at `j` on the localized diagram category. -/
@[expose] def evalLoc (j : J) :
    (diagramEquivalences (qis Sh) J).Localization ⥤ (qis Sh).Localization :=
  Localization.Construction.lift _ (evalLoc_inverts j)

end

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15), TeX 5115–5147. For `V` smooth over `S` and a
coherent Kan model, the homotopy limit `𝒬(V) = R lim_{U ∈ 𝓑(V)^op} 𝒬(U)` exists (ADII
`IsHomotopyLimit`: a cone in the localized diagram category representing coherent cones). -/
theorem exists_basisLimit (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) :
    ∃ Q : CochainComplex (ModuleCat.{0} Sh) ℤ,
      Masullo.ADII.Higher.IAlgebra.IsHomotopyLimit (qis Sh) (basisDiagram f K) Q := by
  sorry

section AffineLimitHelpers

/-- A chart which is isomorphic to the base is terminal in the basis. -/
private def sec5t_basisTerminal (c : Basis f) [IsIso c.map] : IsTerminal c := by
  let lift (d : Basis f) : d ⟶ c := by
    let v := d.map ≫ inv c.map
    let k := Spec.preimage v
    have hk : Spec.map k = v := Spec.map_preimage v
    have hv : v ≫ c.map = d.map := by
      dsimp only [v]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hbase : CommRingCat.ofHom (algebraMap S c.R) ≫ k =
        CommRingCat.ofHom (algebraMap S d.R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk, ← c.over, ← d.over, ← Category.assoc, hv]
    let φ : c.R →ₐ[S] d.R :=
      { k.hom with
        commutes' := fun s ↦ congrArg (fun a : CommRingCat.of S ⟶ CommRingCat.of d.R ↦ a.hom s) hbase }
    exact ⟨φ, (congrArg (· ≫ c.map) hk).trans hv⟩
  refine IsTerminal.ofUniqueHom lift fun d u ↦ ?_
  apply Subtype.ext
  have hspec : Spec.map (CommRingCat.ofHom u.1.toRingHom) =
      Spec.map (CommRingCat.ofHom (lift d).1.toRingHom) :=
    (cancel_mono c.map).1 (u.2.trans (lift d).2.symm)
  have hring := Spec.map_injective hspec
  exact AlgHom.ext fun x ↦
    congrArg (fun a : CommRingCat.of c.R ⟶ CommRingCat.of d.R ↦ a.hom x) hring

/-- The constant-diagram functor is left adjoint to evaluation at an initial object. -/
private def sec5t_constEvalAdj {C J : Type*} [Category* C] [Category* J] {j : J}
    (hj : IsInitial j) : (Functor.const J : C ⥤ J ⥤ C) ⊣ (evaluation J C).obj j :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ 𝟙 X
          naturality := fun X Y g ↦ (Category.comp_id g).trans (Category.id_comp g).symm }
      counit :=
        { app := fun D ↦
            { app := fun i ↦ D.map (hj.to i)
              naturality := fun i k g ↦ by
                dsimp
                rw [Category.id_comp, ← D.map_comp]
                exact congrArg D.map (hj.hom_ext _ _) }
          naturality := fun D E g ↦ by
            ext i
            exact (g.naturality (hj.to i)).symm }
      left_triangle := by
        ext X i
        dsimp
        simp only [Category.id_comp]
      right_triangle := by
        ext D
        dsimp
        rw [hj.hom_ext (hj.to j) (𝟙 j), D.map_id, Category.id_comp, Category.id_comp] }

/-- A universal cone evaluates to an isomorphism at an initial index, even after localization
at the objectwise weak equivalences. -/
private theorem sec5t_isIso_eval_of_universal {C J : Type*} [Category* C] [Category* J]
    (W : MorphismProperty C) (V : MorphismProperty (J ⥤ C)) {j : J} (hj : IsInitial j)
    (F : W.Localization ⥤ V.Localization) (G : V.Localization ⥤ W.Localization)
    (facF : W.Q ⋙ F = Functor.const J ⋙ V.Q)
    (facG : V.Q ⋙ G = (evaluation J C).obj j ⋙ W.Q)
    {Q : C} {D : J ⥤ C} (π : F.obj (W.Q.obj Q) ⟶ V.Q.obj D)
    (hπ : ∀ B : C, Function.Bijective (fun g : W.Q.obj B ⟶ W.Q.obj Q ↦ F.map g ≫ π)) :
    IsIso (G.map π) := by
  let : CatCommSq (Functor.const J) W.Q V.Q F := ⟨eqToIso facF.symm⟩
  let : CatCommSq ((evaluation J C).obj j) V.Q W.Q G := ⟨eqToIso facG.symm⟩
  let a := sec5t_constEvalAdj (C := C) hj
  let adj := a.localization W.Q W V.Q V F G
  have hη : IsIso (adj.unit.app (W.Q.obj Q)) := by
    have hu := Adjunction.localization_unit_app a W.Q W V.Q V F G Q
    have : IsIso (a.unit.app Q) := (inferInstance : IsIso (𝟙 Q : Q ⟶ Q))
    rw [hu]
    infer_instance
  have hcomp : IsIso (adj.unit.app (W.Q.obj Q) ≫ G.map π) := by
    apply isIso_of_yoneda_map_bijective
    intro T
    let B := (Localization.Construction.objEquiv W).symm T
    have hB : W.Q.obj B = T := Localization.Construction.objEquiv_apply_symm_apply W T
    rw [← hB]
    have key (g : W.Q.obj B ⟶ W.Q.obj Q) :
        adj.homEquiv (W.Q.obj B) (V.Q.obj D) (F.map g ≫ π) =
          g ≫ (adj.unit.app (W.Q.obj Q) ≫ G.map π) := by
      rw [adj.homEquiv_naturality_left, Adjunction.homEquiv_unit]
    simpa only [Function.comp_def, key, Functor.id_obj] using
      (adj.homEquiv (W.Q.obj B) (V.Q.obj D)).bijective.comp (hπ B)
  exact IsIso.of_isIso_comp_left (adj.unit.app (W.Q.obj Q)) (G.map π)

end AffineLimitHelpers

/-- Paper: Complete Definition A.5.8.14, p. 554 ("If `V` itself belongs to the affine basis, its identity is
initial in `𝓑(V)^op`, so the second line recovers its affine value"). If a member `c` of the basis
maps isomorphically to `V`, then for every universal cone `π` (`IsUniversalCone`) its component at
`c`, the evaluation of `π` at `c`, is an isomorphism `𝒬(V) ≅ 𝒬(U_c)` in the localization. -/
theorem basisLimit_affine (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K)
    (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K))
    (_hπ : IsUniversalCone π) (c : Basis f) (_hc : IsIso c.map) :
    IsIso ((evalLoc (op c)).map π) := by
  exact sec5t_isIso_eval_of_universal (qis Sh) (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ)
    (sec5t_basisTerminal f c).op
    (derivedConst (qis Sh) (Basis f)ᵒᵖ) (evalLoc (op c))
    (Localization.Construction.fac _ _) (Localization.Construction.fac _ _) π _hπ

/-- Paper: Complete Definition A.5.8.14, p. 554. The smooth source of an étale map `a : W → V` over `S` is
again an `S`-scheme, with structure map `a ≫ f`; composition with `a` is a map of bases. -/
theorem basisCompose_over {W : Scheme.{0}} (a : W ⟶ X) (c : Basis (a ≫ f)) :
    (c.map ≫ a) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S c.R)) := by
  rw [Category.assoc, c.over]

/-- Paper: Complete Definition A.5.8.14, p. 554 ("An étale map `W → V` gives `𝓑(W) → 𝓑(V)` by
composition"). -/
@[expose] def basisCompose {W : Scheme.{0}} (a : W ⟶ X) [Etale a] : Basis (a ≫ f) ⥤ Basis f where
  obj c := ⟨c.R, c.dim, c.chart, c.map ≫ a, by have := c.etale; infer_instance,
    basisCompose_over f a c⟩
  map u := ⟨u.1, by rw [← Category.assoc, u.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.14, p. 554, display (A.5.8.15) ("An étale map `W → V` gives `𝓑(W) → 𝓑(V)`
by composition, and hence the pullback `𝒬(V) → 𝒬(W)`"). For an étale `a : W → V` and universal
cones `π` (for `𝒬(V) = Q`) and `π'` (for `𝒬(W) = Q'`), the restriction of diagrams along
`𝓑(W) → 𝓑(V)` inverts objectwise quasi-isomorphisms, and there is a unique map
`ρ : 𝒬(V) → 𝒬(W)` (in the localization of complexes at quasi-isomorphisms) carrying `π'` to the
restriction of the whole cone `π`: an equality of cones in the localization of the diagram category
of `𝓑(W)^op` (this retains the agreement on overlaps, not only at each affine separately). -/
@[expose] def BasisPullback {W : Scheme.{0}} (a : W ⟶ X) [Etale a] {Ch : Choices} (K : KanModel Ch)
    (Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ) : Prop :=
  let J₁ := (Basis f)ᵒᵖ
  let J₂ := (Basis (a ≫ f))ᵒᵖ
  let L := (qis Sh).Q
  let D₁ := diagramEquivalences (qis Sh) J₁
  let D₂ := diagramEquivalences (qis Sh) J₂
  let R := (Functor.whiskeringLeft J₂ J₁ (CochainComplex (ModuleCat.{0} Sh) ℤ)).obj
    (basisCompose f a).op
  ∀ (π : (derivedConst (qis Sh) J₁).obj (L.obj Q) ⟶ D₁.Q.obj (basisDiagram f K))
    (π' : (derivedConst (qis Sh) J₂).obj (L.obj Q') ⟶ D₂.Q.obj (basisDiagram (a ≫ f) K)),
    IsUniversalCone (D := basisDiagram f K) (Q := Q) π →
    IsUniversalCone (D := basisDiagram (a ≫ f) K) (Q := Q') π' →
    ∃ (hr : D₁.IsInvertedBy (R ⋙ D₂.Q)),
      let R' := Localization.Construction.lift (R ⋙ D₂.Q) hr
      let fac : D₁.Q ⋙ R' = R ⋙ D₂.Q := Localization.Construction.fac _ _
      let c₁ : L ⋙ derivedConst (qis Sh) J₁ = Functor.const J₁ ⋙ D₁.Q :=
        Localization.Construction.fac _ _
      let c₂ : L ⋙ derivedConst (qis Sh) J₂ = Functor.const J₂ ⋙ D₂.Q :=
        Localization.Construction.fac _ _
      ∃! ρ : L.obj Q ⟶ L.obj Q',
        (derivedConst (qis Sh) J₂).map ρ ≫ π' =
          eqToHom (Functor.congr_obj c₂ Q) ≫
          eqToHom (Functor.congr_obj fac ((Functor.const J₁).obj Q)).symm ≫
          R'.map (eqToHom (Functor.congr_obj c₁ Q).symm ≫ π) ≫
          eqToHom (Functor.congr_obj fac (basisDiagram f K))

/-- Paper: Complete Definition A.5.8.14, p. 554 ("and hence the pullback `𝒬(V) → 𝒬(W)`. These maps supply the
whole augmented diagram for an étale hypercover"). For `V` smooth over `S`, an étale `a : W → V`
and a coherent Kan model, the pullback exists and is unique as a map of cones in the localized
diagram category (`BasisPullback`). -/
theorem basisRestrict (_hf : Smooth f) {W : Scheme.{0}} (a : W ⟶ X) [Etale a] {Ch : Choices}
    (K : KanModel Ch) (_H : Coherent K) (Q Q' : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    BasisPullback f a K Q Q' := by
  intro π π' _ hπ'
  refine ⟨fun _ _ g hg ↦ ?_, ?_⟩
  · exact (diagramEquivalences (qis Sh) (Basis (a ≫ f))ᵒᵖ).Q_inverts _
      (fun j ↦ hg ((basisCompose f a).op.obj j))
  · exact (hπ' Q).existsUnique _

end AffineBasis

/-! ### Lemma 5.8.15: derived sections from the affine basis -/

section BasisSections

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

section FibreHelpers

/-- A morphism between the sources of two compatible triangles lies over their common base
when the outer projection is monic. -/
private theorem sec5t_comp_over_mono {C : Type*} [Category* C] {A A' B B' Y Z : C}
    (p : Y ⟶ Z) [Mono p] {u₀ : A ⟶ A'} {u : B ⟶ B'} {q : A ⟶ B} {q' : A' ⟶ B'}
    {t : A ⟶ Y} {t' : A' ⟶ Y} {v : B ⟶ Z} {v' : B' ⟶ Z}
    (hq : u₀ ≫ q' = q ≫ u) (hu : u ≫ v' = v)
    (ht : t ≫ p = q ≫ v) (ht' : t' ≫ p = q' ≫ v') :
    u₀ ≫ t' = t := by
  apply (cancel_mono p).1
  rw [Category.assoc, ht', ← Category.assoc, hq, Category.assoc, hu, ht]

end FibreHelpers

/-- Paper: Complete Lemma A.5.8.15, p. 555. An arrow `U → U'` of `𝓑(V)` with ring map `φ : R' → R` induces
the map `U₀ → U'₀` of special fibres over `V₀`. -/
theorem basisFibre_w {c c' : Basis f} (u : c ⟶ c') :
    Spec.map (CommRingCat.ofHom (fibreHom u.1)) ≫ (EtaleChartOver.fibreObj c').hom =
      (EtaleChartOver.fibreObj c).hom := by
  let q (d : Basis f) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal d.R)))
  let p := pullback.fst f (EtaleSite.base 0)
  have : IsClosedImmersion (EtaleSite.base 0) := by
    rw [EtaleSite.base]
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) _
  have : Mono (EtaleSite.base 0) := inferInstance
  have : Mono p := inferInstanceAs (Mono (pullback.fst f (EtaleSite.base 0)))
  have hquot : (fibreHom u.1).comp (Ideal.Quotient.mk (hIdeal c'.R)) =
      (Ideal.Quotient.mk (hIdeal c.R)).comp u.1.toRingHom :=
    Ideal.quotientMap_comp_mk _
  have hq : Spec.map (CommRingCat.ofHom (fibreHom u.1)) ≫ q c' =
      q c ≫ Spec.map (CommRingCat.ofHom u.1.toRingHom) := by
    dsimp only [q]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hquot]
  have ht : (EtaleChartOver.fibreObj c).hom ≫ p = q c ≫ c.map :=
    pullback.lift_fst _ _ (EtaleChartOver.fibreTo_comm c)
  have ht' : (EtaleChartOver.fibreObj c').hom ≫ p = q c' ≫ c'.map :=
    pullback.lift_fst _ _ (EtaleChartOver.fibreTo_comm c')
  exact sec5t_comp_over_mono p hq u.2 ht ht'

/-- Paper: Complete Lemma A.5.8.15, p. 555. The special fibre of an arrow of `𝓑(V)`. -/
@[expose] def basisFibreMap {c c' : Basis f} (u : c ⟶ c') :
    EtaleChartOver.fibreObj c ⟶ EtaleChartOver.fibreObj c' :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (fibreHom u.1))) (basisFibre_w u) trivial

/-- Paper: Complete Lemma A.5.8.15, p. 555. Special fibres of arrows of `𝓑(V)` are functorial. -/
theorem basisFibreMap_id (c : Basis f) : basisFibreMap (𝟙 c) = 𝟙 _ := by
  exact MorphismProperty.Over.Hom.ext (specMap_fibreHom_id c.R)

/-- Paper: Complete Lemma A.5.8.15, p. 555. Special fibres of arrows of `𝓑(V)` are functorial. -/
theorem basisFibreMap_comp {c c' c'' : Basis f} (u : c ⟶ c') (v : c' ⟶ c'') :
    basisFibreMap (u ≫ v) = basisFibreMap u ≫ basisFibreMap v := by
  exact MorphismProperty.Over.Hom.ext (specMap_fibreHom_comp v.1 u.1)

variable (f)

/-- Paper: Complete Lemma A.5.8.15, p. 555. The functor `𝓑(V) → (V₀)_ét`, `U ↦ U₀ = U ×_V V₀`. -/
@[expose] def basisFibre : Basis f ⥤ (EtaleSite.thickening f 0).Etale where
  obj c := EtaleChartOver.fibreObj c
  map u := basisFibreMap u
  map_id c := basisFibreMap_id c
  map_comp u v := basisFibreMap_comp u v

/-- Paper: Complete Lemma A.5.8.15, p. 555. The augmentation of the basis: restriction from `V₀` to the special
fibres `U₀` of the members of `𝓑(V)`. -/
@[expose] def basisAug :
    (Functor.const (Basis f)ᵒᵖ).obj (op (topEtale (EtaleSite.thickening f 0))) ⟶
      (basisFibre f).op where
  app c := (toTop ((basisFibre f).obj c.unop)).op
  naturality c c' u := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.op_obj, Functor.op_map,
      Category.id_comp]
    exact congrArg Quiver.Hom.op (toTop_comp _).symm

/-- Paper: Complete Lemma A.5.8.15, p. 555, `lem:i46-basis-sections`, display (ADI 5.8.16), TeX 5149–5193. For a
smooth `S`-scheme `V` and a bounded below complex `M` of sheaves of `A`-modules on `(V₀)_ét` (for
`A = ℤ`: abelian sheaves) with a K-injective resolution `M → I`, the restriction maps
`RΓ(V₀, M) → RΓ(U₀, M|_{U₀})`, `U ∈ 𝓑(V)`, form a homotopy limit cone:
`RΓ(V₀, M) ≃ R lim_{U ∈ 𝓑(V)^op} RΓ(U₀, M|_{U₀})`, the equivalence being the restriction map
itself. -/
theorem basis_sections (_hf : Smooth f) (A : Type) [CommRing A]
    (M I : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{0} A)) ℤ)
    (_hM : ∃ n, M.IsStrictlyGE n) (ι : M ⟶ I) (_hι : QuasiIso ι) (_hI : I.IsKInjective) :
    IsHomotopyLimitCone (qis A)
      ((Functor.constComp _ _ (secFunctor A I)).inv ≫ Functor.whiskerRight (basisAug f)
        (secFunctor A I)) := by
  sorry

end BasisSections

/-! ### Definition 5.8.16 and Lemma 5.8.17: derived reduction and the special fibre -/

section DerivedReduction

/-- Paper: Complete Definition A.5.8.16, p. 555, display (A.5.8.18). The derived reduction `L/hᵐ = L ⊗^L_A A_m`
of a complex of `A`-modules, represented by the cofibre of `hᵐ` on `L`.

Deviation: the cofibre is the representative used in the proof of Lemma 5.8.17 (free resolution
`[A → A]` of `A_m`), regarded in `D(A)` by restriction of scalars along `A → A_m`. -/
@[expose] def derivedRed (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex (ModuleCat.{0} Sh) ℤ :=
  CochainComplex.mappingCone ((hSh ^ (m : ℕ)) • 𝟙 L)

/-- Paper: Complete Definition A.5.8.16, p. 555. Multiplication by `hᵐ` commutes with chain maps. -/
theorem derivedRed_comm (m : ℕ+) {L L' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : L ⟶ L') :
    ((hSh ^ (m : ℕ)) • 𝟙 L) ≫ φ = φ ≫ ((hSh ^ (m : ℕ)) • 𝟙 L') := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Paper: Complete Definition A.5.8.16, p. 555. The functoriality `L/hᵐ → L'/hᵐ` of the derived reduction. -/
@[expose] def derivedRedMap (m : ℕ+) {L L' : CochainComplex (ModuleCat.{0} Sh) ℤ} (φ : L ⟶ L') :
    derivedRed m L ⟶ derivedRed m L' :=
  CochainComplex.mappingCone.map _ _ φ φ (derivedRed_comm m φ)

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Lemma A.5.8.17, p. 555, and Definition 5.8.14, p. 74 ("reduction modulo `h` identifies
the augmentation on a cover as well as the complexes on its individual charts"). Two diagrams of
complexes of `Ŝ`-modules on the same index category: the derived reduction modulo `h` of `F`,
realized by a strict diagram `D` termwise identified with the cofibres of `h` on `F` (compatibly with
`derivedRedMap`), is equivalent *as a diagram* to `G` (a strict roof of objectwise
quasi-isomorphisms, `common`), so the identification includes the homotopies for compositions. -/
@[expose] def Reduces {J : Type*} [Category* J] (F G : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) :
    Prop :=
  ∃ (D : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (e : ∀ i, D.obj i ≅ derivedRed 1 (F.obj i)),
    (∀ {i j} (u : i ⟶ j), D.map u ≫ (e j).hom = (e i).hom ≫ derivedRedMap 1 (F.map u)) ∧
      common D G

/-- Paper: Complete Lemma A.5.8.17, p. 555, `lem:i46-augmented-special`, display (A.5.8.19), TeX 5201–5222. For
every smooth `S`-scheme `V`, coherent Kan model and homotopy limit `𝒬(V) = Q`:
* `𝒬(V) ≃ R lim_m 𝒬(V)/hᵐ` (derived `h`-completeness, `IsHComplete`);
* `𝒬(V)/h ≃ RΓ(V₀, Ω^•_{V₀/ℤ})` naturally: for ordinary forms `Ω` on `(V₀)_ét` with the supplied
  K-injective resolution `J`, the whole special-fibre diagram `U ↦ 𝒬(U)/h` on the basis is
  equivalent as a diagram to `U ↦ RΓ(U₀, Ω)` (`Reduces`, including the homotopies for compositions),
  and `𝒬(V)/h ≃ RΓ(V₀, Ω)` in `D(Ŝ)`. -/
theorem augmented_special (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K)
    (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (π : (derivedConst (qis Sh) (Basis f)ᵒᵖ).obj ((qis Sh).Q.obj Q) ⟶
      (diagramEquivalences (qis Sh) (Basis f)ᵒᵖ).Q.obj (basisDiagram f K))
    (_hπ : IsUniversalCone π)
    (Ω : EtaleSite.OrdinaryForms (EtaleSite.thickening f 0))
    (J : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
      (ModuleCat.{0} Sh)) ℤ)
    (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J) (_hι : QuasiIso ι)
    (_hJ : J.IsKInjective) :
    let G := secFunctor Sh J
    IsHComplete Q ∧ Reduces (basisDiagram f K) ((basisFibre f).op ⋙ G) ∧
      Nonempty (DerivedCategory.Q.obj (derivedRed 1 Q) ≅
        DerivedCategory.Q.obj (G.obj (op (topEtale _)))) := by
  sorry

end DerivedReduction

end Masullo.ADI.Globalization
