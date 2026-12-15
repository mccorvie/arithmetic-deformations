module

public import Masullo.AppendixA.AffineDiagram.PrecisionTransitions
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.AppendixA.AffineDiagram.KanRecovery_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 49–51: Proposition 4.2.12, Example 4.2.2, Definition 4.2.13 and
Lemmas 4.2.14–4.2.15.

Proposition 4.2.12 produces, by the simplicial replacement (4.2.21) of the pointwise left Kan
extension along `t`, strict cochain-level functors `𝒬_m` on `𝒞` together with strict transitions
in `m` and strict units `F_m(σ) → 𝒬_m(t σ)` on every string which are quasi-isomorphisms. We
record this strict output as the structure `KanModel`. The coherence of the units on the entire
diagram of strings (in place of independently chosen homotopies on single faces, which need not
extend over pairs of faces) and the colimit property over `t/R` are the structure `Coherent` of
`Sec4m2`; Proposition 4.2.12 is the statement `kan` there, and later statements are made for an
arbitrary model with a coherence structure.

Deviation (whole file): the printed statements are made in derived `∞`-categories
(`𝒬_m = Lan_{Nt} F_m : N𝒞 → D_∞(S_m)`). Mathlib has no derived `∞`-category; the strict cochain
model `KanModel` carries the data the printed construction (4.2.21) provides, and the statements
about `D(S_m)` are its images in the derived (homotopy) categories. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Proposition 4.2.12: recovery of the affine diagram from its strings -/

section Sec4mRecoveryHelpers

/-- If `R/hR = 0` then the `h`-adic completion of `R` vanishes. -/
private theorem sec4m_subsingleton_adic (R : AffObj) (hR : ¬ SpecialNonempty R) :
    Subsingleton (AdicCompletion (hIdeal R.ring) R.ring) := by
  have htop : hIdeal R.ring = ⊤ := by
    by_contra hne
    exact hR (Ideal.Quotient.nontrivial_iff.mpr hne)
  refine ⟨fun x y ↦ AdicCompletion.ext fun n ↦ ?_⟩
  obtain ⟨u⟩ := Submodule.unique_quotient_iff_eq_top.mpr
    (show (hIdeal R.ring ^ n • ⊤ : Submodule R.ring R.ring) = ⊤ by
      rw [htop, Ideal.top_pow, Submodule.top_smul])
  exact (@Unique.instSubsingleton _ u).elim _ _

/-- If `R/hR = 0` then `L_m(R, g) = 0` for every chart `g` of `R`. -/
private theorem sec4m_isZero_lComplex (m : ℕ) (R : AffObj) (hR : ¬ SpecialNonempty R) {d : ℕ}
    (g : Chart S R.ring d) : IsZero (lComplex m g) := by
  have hs := sec4m_subsingleton_adic R hR
  have hz : IsZero g.complex := by
    rw [IsZero.iff_id_eq_zero]
    ext r x
    exact Subsingleton.elim (α := (Fin r ↪o Fin d) → AdicCompletion (hIdeal R.ring) R.ring) _ _
  exact ((ModuleCat.extendScalars (algebraMap S (Sm m))).mapHomologicalComplex
    (.up ℕ)).map_isZero hz

end Sec4mRecoveryHelpers

section Recovery

/-- Paper: Complete Proposition A.4.2.13, p. 518, displays (A.4.2.20)–(A.4.2.21). A strict cochain model of the
tower of Kan extensions `𝒬_m = Lan_{Nt} F_m`, as produced by the simplicial replacement (4.2.21):
* `G m : 𝒞 → Ch(S_m)` is a strict functor (the realization `|B_•(R)|`, functorial in `R` by
  reindexing structure maps);
* `step m : G (m + 1) → G m` are the strict transitions after restriction of scalars along
  `S_{m+1} → S_m` ("the transition maps in `m` commute with the cochain maps in the simplicial
  replacement");
* `unit m σ : F_m(σ) → G m (t σ)` is the strict unit (inclusion of the summand of the
  `0`-simplex `(σ, 1_{tσ})`), a quasi-isomorphism on every string, strictly compatible with the
  transitions.

The naturality of the units along faces (the `1`- and higher simplices of (4.2.21)) is not
  recorded here by independent choices; it is the structure `Coherent` (`Sec4m2`). -/
structure KanModel (Ch : Choices) where
  /-- The strict functor `𝒬_m : 𝒞 → Ch(S_m)`. -/
  G : ∀ m : ℕ, AffObj ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ
  /-- The strict transitions `𝒬_{m+1} → 𝒬_m` after restriction of scalars. -/
  step : ∀ m : ℕ, G (m + 1) ⟶ G m ⋙ resStepZ m
  /-- The strict units `F_m(σ) → 𝒬_m(t σ)`. -/
  unit : ∀ (m : ℕ) (σ : Str), (fiberFunctor m Ch).obj σ ⟶ (G m).obj (last.obj σ)
  /-- Every unit is a quasi-isomorphism. -/
  quasiIso_unit : ∀ (m : ℕ) (σ : Str), QuasiIso (unit m σ)
  /-- The units commute strictly with the transitions. -/
  unit_step : ∀ (m : ℕ) (σ : Str),
    unit (m + 1) σ ≫ (step m).app (last.obj σ) = (fiberStep m Ch).app σ ≫ (resStepZ m).map (unit m σ)

variable {Ch : Choices}

variable (K : KanModel Ch) (m : ℕ)

/-- Paper: Complete Proposition A.4.2.13, p. 518, display (A.4.2.20). The functor `𝒬_m : 𝒞 → D(S_m)`, the
image of the strict model. -/
@[expose] def qm : AffObj ⥤ DerivedCategory (ModuleCat.{0} (Sm m)) := K.G m ⋙ DerivedCategory.Q

/-- Paper: Complete Proposition A.4.2.13, p. 518. Every unit `F_m(σ) → 𝒬_m(t σ)` is an equivalence. -/
theorem isIso_Q_unit (σ : Str) : IsIso (DerivedCategory.Q.map (K.unit m σ)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} (Sm m)) (K.unit m σ)).2 (K.quasiIso_unit m σ)

/-- Paper: Complete Proposition A.4.2.13, p. 518. In particular `𝒬_m(R)` is computed by `L_m(R, g)` of
(4.2.16) for the chosen coordinates `g` of `R` (through the singleton string `(R)` and
Lemma 4.2.11 when `R/hR ≠ 0`; both sides vanish otherwise). -/
theorem qm_obj_iso (R : AffObj) :
    Nonempty ((qm K m).obj R ≅ DerivedCategory.Q.obj ((extZ m).obj (lComplex m (Ch.chart R)))) := by
  have := isIso_Q_unit K m (singleton R)
  by_cases hR : SpecialNonempty R
  · have hR' : SpecialNonempty (last.obj (singleton R)) := hR
    exact ⟨(asIso (DerivedCategory.Q.map (K.unit m (singleton R)))).symm ≪≫
      eqToIso (congrArg DerivedCategory.Q.obj (fiberFunctor_obj m Ch (singleton R) hR')) ≪≫
      (lastObjectIso m Ch (singleton R) hR').symm⟩
  · have z1 : IsZero ((qm K m).obj R) :=
      IsZero.of_iso (DerivedCategory.Q.map_isZero (isZero_fiberFunctor m Ch (singleton R) hR))
        (asIso (DerivedCategory.Q.map (K.unit m (singleton R)))).symm
    have z2 : IsZero (DerivedCategory.Q.obj ((extZ m).obj (lComplex m (Ch.chart R)))) :=
      DerivedCategory.Q.map_isZero
        ((extZ m).map_isZero (sec4m_isZero_lComplex m R hR (Ch.chart R)))
    exact ⟨z1.iso z2⟩

/-- Paper: Complete Proposition A.4.2.13, p. 518. Non-vacuity: on the polynomial line at precision `h`, the
value of `𝒬₁` is nonzero. -/
theorem qm_witness : ∃ R : AffObj, ¬ IsZero ((qm K 1).obj R) := by
  obtain ⟨R, hR, hnz⟩ := fiber_witness Ch
  refine ⟨R, fun hz ↦ hnz ?_⟩
  have hz' : IsZero (DerivedCategory.Q.obj ((fiberFunctor 1 Ch).obj (singleton R))) :=
    IsZero.of_iso hz (@asIso _ _ _ _ (DerivedCategory.Q.map (K.unit 1 (singleton R)))
      (isIso_Q_unit K 1 (singleton R)))
  have hobj : DerivedCategory.Q.obj ((fiberFunctor 1 Ch).obj (singleton R)) =
      DerivedCategory.Q.obj (fiber 1 Ch (singleton R) hR) :=
    congrArg DerivedCategory.Q.obj (fiberFunctor_obj 1 Ch (singleton R) hR)
  exact hobj ▸ hz'

end Recovery

/-! ### Example 4.2.2: the faces of two composable homomorphisms -/

section Sec4mEdgeHelpers

/-- A face inclusion inducing the identity on the last algebra is invertible in `D(S_m)`
(Lemma 4.2.11 on strings with nonempty last special fiber; both sides vanish otherwise). -/
private theorem sec4m_isIso_of_last (m : ℕ) (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (e : last.obj τ = last.obj σ) (he : last.map ι = eqToHom e) :
    IsIso ((arithDiagram m Ch).map ι) := by
  by_cases hσ : SpecialNonempty (last.obj σ)
  · have h1 : (arithDiagram m Ch).map ι =
        DerivedCategory.Q.map ((fiberFunctor m Ch).map ι) := rfl
    rw [h1, fiberFunctor_map m Ch ι hσ, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
    exact IsIso.comp_isIso' (Iso.isIso_hom (eqToIso (congrArg DerivedCategory.Q.obj
        (fiberFunctor_obj m Ch τ (specialNonempty_face ι hσ)))))
      (IsIso.comp_isIso' (isIso_faceFiber_of_last m Ch ι hσ e he) (Iso.isIso_hom (eqToIso
        (congrArg DerivedCategory.Q.obj (fiberFunctor_obj m Ch σ hσ).symm))))
  · have hτ : ¬ SpecialNonempty (last.obj τ) := fun h ↦ hσ (e ▸ h)
    have zτ : IsZero ((arithDiagram m Ch).obj τ) :=
      DerivedCategory.Q.map_isZero (isZero_fiberFunctor m Ch τ hτ)
    have zσ : IsZero ((arithDiagram m Ch).obj σ) :=
      DerivedCategory.Q.map_isZero (isZero_fiberFunctor m Ch σ hσ)
    exact ⟨⟨0, zτ.eq_of_src _ _, zσ.eq_of_src _ _⟩⟩

/-- The triangle `(f, g)` with its three edges, and the incidences of the endpoints. -/
private theorem sec4m_exists_triangle {R₀ R₁ R₂ : AffObj} (f : R₀ ⟶ R₁) (g : R₁ ⟶ R₂) :
    ∃ (ω : Str) (a : ofHom f ⟶ ω) (b : ofHom g ⟶ ω) (c : ofHom (f ≫ g) ⟶ ω),
      sourceFace f ≫ a = sourceFace (f ≫ g) ≫ c ∧
      targetFace f ≫ a = sourceFace g ≫ b ∧
      targetFace g ≫ b = targetFace (f ≫ g) ≫ c ∧
      (∃ e : last.obj (ofHom g) = last.obj ω, last.map b = eqToHom e) ∧
      (∃ e : last.obj (ofHom (f ≫ g)) = last.obj ω, last.map c = eqToHom e) := by
  have ha : ComposableArrows.mk₁ f =
      (Fin.castSuccOrderEmb (n := 2)).monotone.functor ⋙ ComposableArrows.mk₂ f g :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hb : ComposableArrows.mk₁ g =
      (Fin.succOrderEmb 2).monotone.functor ⋙ ComposableArrows.mk₂ f g :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hc : ComposableArrows.mk₁ (f ≫ g) =
      (Fin.succAboveOrderEmb (1 : Fin 3)).monotone.functor ⋙ ComposableArrows.mk₂ f g :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let ω : Str := ⟨2, ComposableArrows.mk₂ f g⟩
  let a : ofHom f ⟶ ω := (⟨Fin.castSuccOrderEmb, ha⟩ : Face (ofHom f) ω)
  let b : ofHom g ⟶ ω := (⟨Fin.succOrderEmb 2, hb⟩ : Face (ofHom g) ω)
  let c : ofHom (f ≫ g) ⟶ ω := (⟨Fin.succAboveOrderEmb 1, hc⟩ : Face (ofHom (f ≫ g)) ω)
  have hext : ∀ {ρ : Str} (hρ : ρ.len = 0) (u v : ρ ⟶ ω),
      (u : Face ρ ω).pos ⟨0, by omega⟩ = (v : Face ρ ω).pos ⟨0, by omega⟩ → u = v := by
    intro ρ hρ u v huv
    refine Face.ext (RelEmbedding.ext fun i ↦ ?_)
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    rw [hi]
    exact huv
  refine ⟨ω, a, b, c, ?_, ?_, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · refine hext rfl _ _ ?_
    change (a : Face _ _).pos ((sourceFace f : Face _ _).pos 0) =
      (c : Face _ _).pos ((sourceFace (f ≫ g) : Face _ _).pos 0)
    rw [sourceFace_pos, sourceFace_pos]
    rfl
  · refine hext rfl _ _ ?_
    change (a : Face _ _).pos ((targetFace f : Face _ _).pos 0) =
      (b : Face _ _).pos ((sourceFace g : Face _ _).pos 0)
    rw [targetFace_pos, sourceFace_pos]
    rfl
  · refine hext rfl _ _ ?_
    change (b : Face _ _).pos ((targetFace g : Face _ _).pos 0) =
      (c : Face _ _).pos ((targetFace (f ≫ g) : Face _ _).pos 0)
    rw [targetFace_pos, targetFace_pos]
    rfl
  · change eqToHom _ ≫ (ComposableArrows.mk₂ f g).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  · change eqToHom _ ≫ (ComposableArrows.mk₂ f g).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

/-- The cocycle identity (4.2.24) from the three incidences `z₁ T₀₁ = z₀`, `z₂ T₁₂ = z₁`,
`z₂ T₀₂ = z₀` in any category. -/
private theorem sec4m_comp_aux {C : Type*} [Category C] {X₀ X₁ X₂ E₀₁ E₁₂ E₀₂ W : C}
    (s₀₁ : X₀ ⟶ E₀₁) (t₀₁ : X₁ ⟶ E₀₁) (s₁₂ : X₁ ⟶ E₁₂) (t₁₂ : X₂ ⟶ E₁₂)
    (s₀₂ : X₀ ⟶ E₀₂) (t₀₂ : X₂ ⟶ E₀₂) (a : E₀₁ ⟶ W) (b : E₁₂ ⟶ W) (c : E₀₂ ⟶ W)
    [IsIso t₀₁] [IsIso t₁₂] [IsIso t₀₂] [IsIso b] [IsIso c]
    (h0 : s₀₁ ≫ a = s₀₂ ≫ c) (h1 : t₀₁ ≫ a = s₁₂ ≫ b) (h2 : t₁₂ ≫ b = t₀₂ ≫ c) :
    s₀₂ ≫ inv t₀₂ = (s₀₁ ≫ inv t₀₁) ≫ (s₁₂ ≫ inv t₁₂) := by
  rw [← cancel_mono (t₀₂ ≫ c)]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← h2, IsIso.inv_hom_id_assoc, ← h1, IsIso.inv_hom_id_assoc, h0]

end Sec4mEdgeHelpers

section Edges

variable (m : ℕ) (Ch : Choices)

/-- Paper: Complete Example A.4.2.14, p. 519. The face `u_{{j}}^{{i,j}}` including the last endpoint of an edge
induces the identity on the last algebra, hence is invertible in `D(S_m)` by Lemma 4.2.11. -/
theorem isIso_targetFace {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    IsIso ((arithDiagram m Ch).map (targetFace f)) := by
  exact sec4m_isIso_of_last m Ch (targetFace f) rfl (last_endpoints f).2

/-- Paper: Complete Example A.4.2.14, p. 519, display (ADI 4.2.22). The pullback carried by an edge,
`T_{ij} = (u_{{j}}^{{i,j}})⁻¹ u_{{i}}^{{i,j}} : F_m((R_i)) → F_m((R_j))`. -/
@[expose] def edgePullback {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂) :
    (arithDiagram m Ch).obj (singleton R₁) ⟶ (arithDiagram m Ch).obj (singleton R₂) :=
  letI := isIso_targetFace m Ch f
  (arithDiagram m Ch).map (sourceFace f) ≫ inv ((arithDiagram m Ch).map (targetFace f))

/-- Paper: Complete Example A.4.2.14, p. 519, display (A.4.2.24). The edge pullbacks compose:
`T_{12} T_{01} = T_{02}`, as follows from `z₁ T_{01} = z₀`, `z₂ T_{12} = z₁`, `z₂ T_{02} = z₀`
and invertibility of `z₂`. -/
theorem edgePullback_comp {R₀ R₁ R₂ : AffObj} (f : R₀ ⟶ R₁) (g : R₁ ⟶ R₂) :
    edgePullback m Ch (f ≫ g) = edgePullback m Ch f ≫ edgePullback m Ch g := by
  obtain ⟨ω, a, b, c, h0, h1, h2, ⟨eb, hb⟩, ⟨ec, hc⟩⟩ := sec4m_exists_triangle f g
  have := isIso_targetFace m Ch f
  have := isIso_targetFace m Ch g
  have := isIso_targetFace m Ch (f ≫ g)
  have := sec4m_isIso_of_last m Ch b eb hb
  have := sec4m_isIso_of_last m Ch c ec hc
  exact sec4m_comp_aux ((arithDiagram m Ch).map (sourceFace f))
    ((arithDiagram m Ch).map (targetFace f)) ((arithDiagram m Ch).map (sourceFace g))
    ((arithDiagram m Ch).map (targetFace g)) ((arithDiagram m Ch).map (sourceFace (f ≫ g)))
    ((arithDiagram m Ch).map (targetFace (f ≫ g))) ((arithDiagram m Ch).map a)
    ((arithDiagram m Ch).map b) ((arithDiagram m Ch).map c)
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h0])
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h1])
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h2])

/-- Paper: Complete Example A.4.2.14, p. 519, display (A.4.2.23). For `S[x] → S[y] → S`, `x ↦ 2y`, `y ↦ 2`, the
edge equation `x − 2y` lies in the triangle ideal `(x − 4, y − 2)`. -/
theorem example_edge_equation :
    (MvPolynomial.X 0 - 2 * MvPolynomial.X 1 : P[2]) =
      (MvPolynomial.X 0 - 4) - 2 * (MvPolynomial.X 1 - 2) := by
  ring

/-- Paper: Complete Example A.4.2.14, p. 519. Non-vacuity: on the polynomial line at precision `h` the edge
pullback of the identity is not zero (it is the identity of the nonzero `F₁((R))`). -/
theorem edgePullback_witness : ∃ R : AffObj, edgePullback 1 Ch (𝟙 R) ≠ 0 := by
  obtain ⟨R, hR, hnz⟩ := fiber_witness Ch
  refine ⟨R, fun h0 ↦ hnz ?_⟩
  have := isIso_targetFace 1 Ch (𝟙 R)
  have : IsIso ((arithDiagram 1 Ch).map (sourceFace (𝟙 R))) :=
    sec4m_isIso_of_last 1 Ch (sourceFace (𝟙 R)) rfl (last_endpoints (𝟙 R)).1
  have hiso : IsIso (edgePullback 1 Ch (𝟙 R)) :=
    inferInstanceAs (IsIso ((arithDiagram 1 Ch).map (sourceFace (𝟙 R)) ≫
      inv ((arithDiagram 1 Ch).map (targetFace (𝟙 R)))))
  have hz : IsZero ((arithDiagram 1 Ch).obj (singleton R)) :=
    (IsZero.iff_id_eq_zero _).2 ((IsIso.hom_inv_id (edgePullback 1 Ch (𝟙 R))).symm.trans
      ((congrArg (· ≫ inv (edgePullback 1 Ch (𝟙 R))) h0).trans zero_comp))
  have hobj : (arithDiagram 1 Ch).obj (singleton R) =
      DerivedCategory.Q.obj (fiber 1 Ch (singleton R) hR) :=
    congrArg DerivedCategory.Q.obj (fiberFunctor_obj 1 Ch (singleton R) hR)
  exact hobj ▸ hz

end Edges

/-! ### Definition 4.2.13: the additional polynomial factor for inherited coordinates -/

section Inherited

variable (Ch : Choices) {d : ℕ}

/-- Paper: Complete Definition A.4.2.15, p. 519. A string `σ` of étale neighborhoods of the polynomial chart
`C = S[t₁, …, t_d]` with its standard étale coordinates: every algebra `R_i` of `σ` carries the
inherited étale coordinates `C → R_i` (a chart in the sense of Definition 2.2.1), and the maps
of the string are maps of `C`-algebras. -/
structure Nbhd (d : ℕ) (σ : Str) where
  /-- The inherited étale coordinates on the algebra at each position. -/
  chart : ∀ i : Fin (σ.len + 1), Chart S (σ.arr.obj i).ring d
  /-- The maps of the string preserve the coordinates `t`. -/
  inherited : ∀ (i j : Fin (σ.len + 1)) (hij : i ≤ j) (k : Fin d),
    toAlg (σ.arr.map (homOfLE hij)) ((chart i).map (MvPolynomial.X k)) = (chart j).map (MvPolynomial.X k)

/-- Paper: Complete Definition A.4.2.15, p. 519. Non-vacuity: the singleton string of the polynomial line,
with nonzero special fiber, is a string of neighborhoods of the line. -/
theorem nbhd_witness : ∃ R : AffObj, SpecialNonempty R ∧ Nonempty (Nbhd 1 (singleton R)) := by
  obtain ⟨R, hR, ⟨c⟩⟩ := affObj_witness
  refine ⟨R, hR, ⟨⟨fun _ ↦ c, fun i j hij k ↦ ?_⟩⟩⟩
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  have h1 : (singleton R).arr.map (homOfLE hij) = 𝟙 _ :=
    (congrArg (singleton R).arr.map (Subsingleton.elim (homOfLE hij) (𝟙 i))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [h1]
  rfl

/-- Paper: Complete Definition A.4.2.15, p. 519, display (A.4.2.25). The inherited coordinate map
`g_b^* : C^* = S[t^*] → R_b` at the last algebra. -/
@[expose] def gStar {σ : Str} (nb : Nbhd d σ) : P[d] →ₐ[S] (last.obj σ).ring :=
  (nb.chart (Fin.last σ.len)).map

/-- Paper: Complete Definition A.4.2.15, p. 519, display (A.4.2.25). The enlarged augmentation
`ε_σ^* : P_σ^* = P_σ ⊗_S C^* → R_b`, `a ⊗ c ↦ ε_σ(a) g_b^*(c)`; the variables of `C^*` follow
those of `P_σ`. -/
@[expose] def augStar (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) :
    P[vars Ch σ hσ + d] →ₐ[S] (last.obj σ).ring :=
  MvPolynomial.aeval (Fin.append (fun k ↦ aug Ch σ hσ (MvPolynomial.X k))
    (fun j ↦ gStar nb (MvPolynomial.X j)))

section Sec4mAugHelpers

private theorem sec4m_augStar_X_castAdd (Ch : Choices) {d : ℕ} (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (k : Fin (vars Ch σ hσ)) :
    augStar Ch σ hσ nb (MvPolynomial.X (Fin.castAdd d k)) = aug Ch σ hσ (MvPolynomial.X k) :=
  (MvPolynomial.aeval_X _ _).trans (Fin.append_left _ _ k)

private theorem sec4m_augStar_X_natAdd (Ch : Choices) {d : ℕ} (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (j : Fin d) :
    augStar Ch σ hσ nb (MvPolynomial.X (Fin.natAdd (vars Ch σ hσ) j)) =
      gStar nb (MvPolynomial.X j) :=
  (MvPolynomial.aeval_X _ _).trans (Fin.append_right _ _ j)

private theorem sec4m_augStar_rename_castAdd (Ch : Choices) {d : ℕ} (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (a : P[vars Ch σ hσ]) :
    augStar Ch σ hσ nb (MvPolynomial.rename (Fin.castAdd d) a) = aug Ch σ hσ a := by
  have key : (augStar Ch σ hσ nb).comp (MvPolynomial.rename (Fin.castAdd d)) = aug Ch σ hσ := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact sec4m_augStar_X_castAdd Ch σ hσ nb k
  exact AlgHom.congr_fun key a

private theorem sec4m_augStar_rename_natAdd (Ch : Choices) {d : ℕ} (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (c : P[d]) :
    augStar Ch σ hσ nb (MvPolynomial.rename (Fin.natAdd (vars Ch σ hσ)) c) = gStar nb c := by
  have key : (augStar Ch σ hσ nb).comp (MvPolynomial.rename (Fin.natAdd (vars Ch σ hσ))) =
      gStar nb := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact sec4m_augStar_X_natAdd Ch σ hσ nb k
  exact AlgHom.congr_fun key c

end Sec4mAugHelpers

/-- Paper: Complete Definition A.4.2.15, p. 519, display (A.4.2.25). `ε_σ^*(a ⊗ c) = ε_σ(a) g_b^*(c)`. -/
theorem augStar_tensor (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ)
    (a : P[vars Ch σ hσ]) (c : P[d]) :
    augStar Ch σ hσ nb (MvPolynomial.rename (Fin.castAdd d) a *
        MvPolynomial.rename (Fin.natAdd (vars Ch σ hσ)) c) =
      aug Ch σ hσ a * gStar nb c := by
  rw [map_mul, sec4m_augStar_rename_castAdd, sec4m_augStar_rename_natAdd]

variable (p : Nat.Primes)

/-- Paper: Complete Definition A.4.2.15, p. 519. The enlarged graph ideal `I_σ^* = ker ε_σ^*` after
extension of scalars to `S_(p)`, from which the inherited primewise complexes are formed. -/
@[expose] def idealStarAt (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) :
    Ideal (MvPolynomial (Fin (vars Ch σ hσ + d)) (Sp p)) :=
  RingHom.ker (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch σ hσ nb (MvPolynomial.X k) :
    MvPolynomial (Fin (vars Ch σ hσ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj σ).ring).toRingHom

/-- Paper: Complete Definition A.4.2.15, p. 519. The inclusion of the factor `P_σ → P_σ^*` maps `I_σ` into
`I_σ^*`. -/
theorem idealAt_le_star (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) :
    idealAt Ch p σ hσ ≤ (idealStarAt Ch p σ hσ nb).comap
      (MvPolynomial.rename (Fin.castAddOrderEmb d) :
        MvPolynomial (Fin (vars Ch σ hσ)) (Sp p) →ₐ[Sp p] MvPolynomial (Fin _) (Sp p)) := by
  have key : (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch σ hσ nb (MvPolynomial.X k) :
        MvPolynomial (Fin (vars Ch σ hσ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj σ).ring).comp
      (MvPolynomial.rename (Fin.castAddOrderEmb d)) = augAt Ch p σ hσ := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    refine Eq.trans ?_ (MvPolynomial.aeval_X _ _).symm
    exact congrArg (fun r ↦ (1 : Sp p) ⊗ₜ[S] r) (sec4m_augStar_X_castAdd Ch σ hσ nb k)
  intro x hx
  have hx' : augAt Ch p σ hσ x = 0 := hx
  change (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch σ hσ nb (MvPolynomial.X k) :
      MvPolynomial (Fin (vars Ch σ hσ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj σ).ring)
    (MvPolynomial.rename (Fin.castAddOrderEmb d) x) = 0
  exact (AlgHom.congr_fun key x).trans hx'

/-- Paper: Complete Lemma A.4.2.16, p. 520. A face inclusion of strings of neighborhoods: the inherited
coordinates of the face are those of the indicated positions. -/
@[expose] def IsNbFace {τ σ : Str} (ι : τ ⟶ σ) (nbτ : Nbhd d τ) (nbσ : Nbhd d σ) : Prop :=
  ∀ (k : Fin (τ.len + 1)) (j : Fin d),
    toAlg (eqToHom (face_obj ι k)) ((nbτ.chart k).map (MvPolynomial.X j)) =
      (nbσ.chart ((ι : Face τ σ).pos k)).map (MvPolynomial.X j)

section Sec4mFaceHelpers

/-- The inherited coordinates at the last position of a face are those of the ambient string. -/
private theorem sec4m_gStar_face {d : ℕ} {τ σ : Str} (ι : τ ⟶ σ) (nbτ : Nbhd d τ) (nbσ : Nbhd d σ)
    (hι : IsNbFace ι nbτ nbσ) (j : Fin d) :
    toAlg (last.map ι) (gStar nbτ (MvPolynomial.X j)) = gStar nbσ (MvPolynomial.X j) := by
  have h1 := hι (Fin.last τ.len) j
  have h2 := nbσ.inherited ((ι : Face τ σ).pos (Fin.last τ.len)) (Fin.last σ.len)
    (Fin.le_last _) j
  change toAlg (σ.arr.map (homOfLE (Fin.le_last _)))
    (toAlg (eqToHom (face_obj ι (Fin.last τ.len)))
      ((nbτ.chart (Fin.last τ.len)).map (MvPolynomial.X j))) = _
  rw [h1]
  exact h2

end Sec4mFaceHelpers

/-- Paper: Complete Lemma A.4.2.16, p. 520 ("every face map preserves the additional variables `t^*`"). The
face map of enlarged graphs, `ι_* ⊗ 1 : P_τ^* → P_σ^*`, maps `I_τ^*` into `I_σ^*`. -/
theorem idealStarAt_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ))
    (nbτ : Nbhd d τ) (nbσ : Nbhd d σ) (hι : IsNbFace ι nbτ nbσ) :
    idealStarAt Ch p τ (specialNonempty_face ι hσ) nbτ ≤ (idealStarAt Ch p σ hσ nbσ).comap
      (MvPolynomial.rename (Fin.append (fun k ↦ Fin.castAdd d (faceVars Ch ι hσ k))
        (fun j ↦ Fin.natAdd (vars Ch σ hσ) j)) :
        MvPolynomial (Fin _) (Sp p) →ₐ[Sp p] MvPolynomial (Fin _) (Sp p)) := by
  have hτ := specialNonempty_face ι hσ
  have key : (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch σ hσ nbσ (MvPolynomial.X k) :
        MvPolynomial (Fin (vars Ch σ hσ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj σ).ring).comp
      (MvPolynomial.rename (Fin.append (fun k ↦ Fin.castAdd d (faceVars Ch ι hσ k))
        (fun j ↦ Fin.natAdd (vars Ch σ hσ) j))) =
      (Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) (toAlg (last.map ι))).comp
        (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch τ hτ nbτ (MvPolynomial.X k) :
          MvPolynomial (Fin (vars Ch τ hτ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj τ).ring) := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, Algebra.TensorProduct.map_tmul]
    refine congrArg (fun r ↦ (1 : Sp p) ⊗ₜ[S] r) ?_
    induction x using Fin.addCases with
    | left k =>
      rw [Fin.append_left, sec4m_augStar_X_castAdd, sec4m_augStar_X_castAdd]
      exact (congrArg (aug Ch σ hσ) (MvPolynomial.rename_X _ _).symm).trans
        (AlgHom.congr_fun (aug_face Ch ι hσ) (MvPolynomial.X k))
    | right j =>
      rw [Fin.append_right, sec4m_augStar_X_natAdd, sec4m_augStar_X_natAdd]
      exact (sec4m_gStar_face ι nbτ nbσ hι j).symm
  intro x hx
  have hx' : (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch τ hτ nbτ (MvPolynomial.X k) :
      MvPolynomial (Fin (vars Ch τ hτ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj τ).ring) x = 0 := hx
  change (MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] augStar Ch σ hσ nbσ (MvPolynomial.X k) :
      MvPolynomial (Fin (vars Ch σ hσ + d)) (Sp p) →ₐ[Sp p] Sp p ⊗[S] (last.obj σ).ring)
    (MvPolynomial.rename (Fin.append (fun k ↦ Fin.castAdd d (faceVars Ch ι hσ k))
      (fun j ↦ Fin.natAdd (vars Ch σ hσ) j)) x) = 0
  refine (AlgHom.congr_fun key x).trans ?_
  rw [AlgHom.comp_apply, hx', map_zero]

end Inherited

/-! ### Lemma 4.2.14: changing the polynomial presentations -/

section Presentations

variable (m : ℕ)

/-- Paper: Complete Lemma A.4.2.16, p. 520 (proof). The inclusion of the factor `P_σ → P_σ^*` of
Definition 4.2.13 acts by a quasi-isomorphism on the primewise complexes `J_{p,m}` ("the
inclusions from the original graphs are equivalences on each string"). -/
theorem quasiIso_factorStar (Ch : Choices) {d : ℕ} (p : Nat.Primes) (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) :
    IsIso ((overApMod p m).map (faceHPrec p (idealAt Ch p σ hσ) (Fin.castAddOrderEmb d)
      (idealStarAt Ch p σ hσ nb) m (idealAt_le_star Ch p σ hσ nb))) := by
  sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. Joint non-vacuity for `IsNbFace` and `inherited` (`Sec4m2`):
for a genuine étale restriction (such as `S[x] → S[x, x⁻¹]`), there is a length-one string of
neighborhoods and a face inclusion satisfying `IsNbFace` with nonempty last special fiber and a
nonzero inherited restriction `ρ`. -/
theorem arithDiagram_inherited_witness :
    ∃ (τ σ : Str) (ι : τ ⟶ σ) (nbτ : Nbhd 1 τ) (nbσ : Nbhd 1 σ),
      τ.len < σ.len ∧ IsNbFace ι nbτ nbσ ∧ SpecialNonempty (last.obj σ) ∧
      ∃ (ρ : (nbτ.chart (Fin.last τ.len)).complex ⟶ (nbσ.chart (Fin.last σ.len)).complex)
        (α : AdicCompletion (hIdeal (last.obj τ).ring) (last.obj τ).ring →ₐ[S]
          AdicCompletion (hIdeal (last.obj σ).ring) (last.obj σ).ring),
        (∀ x, α (algebraMap _ _ x) = algebraMap _ _ (toAlg (last.map ι) x)) ∧
        (∀ (r : ℕ) (x : (nbτ.chart (Fin.last τ.len)).complex.X r) (I : Fin r ↪o Fin 1),
          ρ.f r x I = α (x I)) ∧
        DerivedCategory.Q.map ((extZ 1).map ((toSmC 1).map ρ)) ≠ 0 := by
  sorry

end Presentations

/-! ### Lemma 4.2.15: ordinary specialization -/

section Special

variable {Ch : Choices} (K : KanModel Ch)

/-- Paper: Complete Lemma A.4.2.17, p. 520. The base `S_m[1/m!]`. -/
@[expose] def SmLoc (m : ℕ) : Type := Localization.Away ((m.factorial : ℕ) : Sm m)

instance instCommRingSmLocSec4m (m : ℕ) : CommRing (SmLoc m) :=
  inferInstanceAs (CommRing (Localization.Away ((m.factorial : ℕ) : Sm m)))

instance instAlgebraSmLocSec4m (m : ℕ) : Algebra (Sm m) (SmLoc m) :=
  inferInstanceAs (Algebra (Sm m) (Localization.Away ((m.factorial : ℕ) : Sm m)))

/-- Paper: Complete Lemma A.4.2.17, p. 520, display (A.4.2.26). Inverting `m!`, `M ↦ M[1/m!]`, as the (exact)
derived extension of scalars `D(S_m) → D(S_m[1/m!])`. -/
@[expose] def invertFactD (m : ℕ) :
    DerivedCategory (ModuleCat.{0} (Sm m)) ⥤ DerivedCategory (ModuleCat.{0} (SmLoc m)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0, 0, 0}
    (algebraMap (Sm m) (SmLoc m))).functor

section Sec4mSpecialHelpers

/-- `S₂[1/2!]` is nonzero: the augmentation `q ↦ 1` maps it to `ℚ`. (First half of
`invertFact_witness`.) -/
private theorem sec4m_nontrivial_SmLoc_two : Nontrivial (SmLoc 2) := by
  have hker : ∀ a ∈ Ideal.span {h ^ 2}, Polynomial.evalRingHom (1 : ℤ) a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have h1 : Polynomial.eval (1 : ℤ) h = 0 := by
      change Polynomial.eval (1 : ℤ) (Polynomial.X - Polynomial.C 1) = 0
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, h1]
    ring
  let ε : Sm 2 →+* ℚ := (Int.castRingHom ℚ).comp
    (Ideal.Quotient.lift (Ideal.span {h ^ 2}) (Polynomial.evalRingHom (1 : ℤ)) hker)
  have hu : IsUnit (ε ((Nat.factorial 2 : ℕ) : Sm 2)) := by
    rw [map_natCast]
    exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2))
  exact (IsLocalization.Away.lift ((Nat.factorial 2 : ℕ) : Sm 2) hu :
    Localization.Away ((Nat.factorial 2 : ℕ) : Sm 2) →+* ℚ).domain_nontrivial

end Sec4mSpecialHelpers

/-- Paper: Complete Lemma A.4.2.17, p. 520. Non-vacuity: `S₂[1/2!]` is nonzero, and `𝒬₂(S[x])[1/2]` is not
zero. -/
theorem invertFact_witness : Nontrivial (SmLoc 2) ∧
    ∃ R : AffObj, ¬ IsZero ((invertFactD 2).obj ((qm K 2).obj R)) := by
  sorry

end Special

end Masullo.ADI.AffineDiagram
