module

public import Masullo.AppendixA.Globalisation.PrecisionSheaf
import Masullo.AppendixA.Globalisation.ResolutionDirectImage_Imports

/-! Complete, Appendix A.

ADI v1, §5.8, pp. 73–74 (TeX lines 5004–5096): Proposition 5.8.13 (`prop:qindexedglobal`,
TeX 5004–5013, proof 5014–5096), the derived direct image of the structure module on the site with
precisions.

Conventions are those of `Sec5q`–`Sec5s`. In addition:
* Derived sections on the small étale site are the sections of a K-injective representative
  (`secFunctor`, strictly functorial); the terminal étale object is `topEtale`.
* "Tracing the branch projections" (TeX 5063–5070) is recorded by `BranchClaim`: at every étale
  `V → X₀` the sections of `(πρ)_* I` map to the sections of `I` along the adjunction counit at the
  objects of the index `G` over `V`, and over each chart at the objects of the indices `F_U` and
  `S_U` over `V → U₀ → X₀`; these strict cones are homotopy limit cones over the simplex (resp.
  sequence) and precision directions. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### Derived sections on a small étale site -/

section Sections

/-- Paper: Complete Proposition A.5.8.13, p. 553, and Lemma 5.8.15, p. 74 (sections of a sheaf complex on the
small étale site). The strict
presheaf of complexes of sections `W ↦ Γ(W, I)` of a complex `I` of sheaves of `A`-modules on a
small étale site; for K-injective `I` its values are the derived sections. -/
@[expose] def secFunctor {Z : Scheme.{0}} (A : Type*) [Ring A]
    (I : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat A)) ℤ) :
    Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat A) ℤ where
  obj W := (((sheafSections _ _).obj W).mapHomologicalComplex (.up ℤ)).obj I
  map u := (NatTrans.mapHomologicalComplex ((sheafSections _ _).map u) (.up ℤ)).app I
  map_id W := by
    simp only [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]; rfl
  map_comp u v := by
    simp only [CategoryTheory.Functor.map_comp, NatTrans.mapHomologicalComplex_comp]; rfl

/-- Paper: Complete Proposition A.5.8.13, p. 553, and Lemma 5.8.15, p. 74. The terminal object `Z → Z` of the small étale site of `Z`. -/
@[expose] def topEtale (Z : Scheme.{0}) : Z.Etale := Scheme.Etale.mk (𝟙 Z)

/-- Paper: Complete Proposition A.5.8.13, p. 553, and Lemma 5.8.15, p. 74. The unique map of an étale `Z`-scheme to the terminal object. -/
@[expose] def toTop {Z : Scheme.{0}} (W : Z.Etale) : W ⟶ topEtale Z :=
  MorphismProperty.Over.homMk W.hom (Category.comp_id _) trivial

/-- Paper: Complete Proposition A.5.8.13, p. 553, and Lemma 5.8.15, p. 74. Maps to the terminal object are unique. -/
theorem toTop_comp {Z : Scheme.{0}} {W W' : Z.Etale} (u : W ⟶ W') : u ≫ toTop W' = toTop W :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w u)

end Sections

/-! ### The limit over the precisions -/

section Sec5s2Limit

/-- The topology induced from a discrete one along an injection is discrete. -/
private theorem sec5s2_induced_bot {α β : Type*} {j : α → β} (hj : Function.Injective j) :
    TopologicalSpace.induced j ⊥ = ⊥ := by
  let : TopologicalSpace β := ⊥
  have : DiscreteTopology β := ⟨rfl⟩
  let : TopologicalSpace α := TopologicalSpace.induced j ⊥
  exact ((Topology.IsEmbedding.induced hj).discreteTopology).eq_bot

/-- Every precision lies below a diagonal one. -/
private theorem sec5s2_le_diag (p : Precision) : ∃ n : ℕ, p ≤ diagPrecision.obj n := by
  let m : ℕ+ := Prod.fst (α := ℕ+) (β := ℕ+) p
  let N : ℕ+ := Prod.snd (α := ℕ+) (β := ℕ+) p
  refine ⟨max m N, ?_⟩
  have key (a : ℕ+) (ha : a ≤ max m N) : a ≤ ⟨(max m N : ℕ+) + 1, Nat.succ_pos _⟩ :=
    ha.trans (show ((max m N : ℕ+) : ℕ) ≤ (max m N : ℕ+) + 1 from Nat.le_succ _)
  exact Prod.mk_le_mk.2 ⟨key _ (le_max_left _ _), key _ (le_max_right _ _)⟩

/-- The diagonal `(n + 1, n + 1)` is cofinal in the precisions. -/
private theorem sec5s2_diagPrecision_final : diagPrecision.Final :=
  (Monotone.final_functor_iff Precision.diag_monotone).2 sec5s2_le_diag

/-- A system of `ShU`-modules over the precisions lifting the structure system at `B` has as limit
the completed module at `B`, compatibly with the diagonal projections, and homeomorphically for the
inverse limit topologies. -/
private theorem sec5s2_limit {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}
    (D : Precisionᵒᵖ ⥤ ModuleCat.{1} ShU) (B : SiteTriple f)
    (α : D ⋙ ModuleCat.restrictScalars hatIn ≅
      structureSystem f ⋙ (evaluation _ _).obj (op B) ⋙ liftSU) :
    ∃ e : (ModuleCat.restrictScalars hatIn).obj (limit D) ≅
        liftSU.obj ((completedSheaf f).obj (op B)),
      (∀ n : ℕ, ∃ a : (ModuleCat.restrictScalars hatIn).obj
              (D.obj (diagPrecision.op.obj (op n))) ≅
            liftSU.obj (((diagTower f).obj (op n)).obj (op B)),
          (ModuleCat.restrictScalars hatIn).map (limit.π D (diagPrecision.op.obj (op n))) ≫ a.hom =
            e.hom ≫ liftSU.map ((limit.π (diagTower f) (op n)).app (op B))) ∧
        @IsHomeomorph (limit D : ModuleCat.{1} ShU) ((completedSheaf f).obj (op B))
          (⨅ p : Precision, TopologicalSpace.induced ((limit.π D (op p)).hom) ⊥)
          (completedSheafTopology f B) (fun x ↦ (e.hom x).down) := by
  have := sec5s2_diagPrecision_final
  have h1 : PreservesLimitsOfSize.{0, 1} liftSU := liftSU_preservesLimits
  have h2 : PreservesLimitsOfSize.{0, 0} liftSU := preservesSmallestLimits_of_preservesLimits liftSU
  have h3 : PreservesLimitsOfShape ℕᵒᵖ liftSU := h2.preservesLimitsOfShape
  have c0 : IsLimit (((ModuleCat.restrictScalars hatIn).mapCone (limit.cone D)).whisker
      diagPrecision.op) :=
    (Functor.Initial.isLimitWhiskerEquiv diagPrecision.op _).symm
      (isLimitOfPreserves _ (limit.isLimit D))
  have c1 : IsLimit (liftSU.mapCone (((evaluation _ _).obj (op B)).mapCone
      (limit.cone (diagTower f)))) :=
    isLimitOfPreserves _ (isLimitOfPreserves _ (limit.isLimit (diagTower f)))
  let β : diagPrecision.op ⋙ D ⋙ ModuleCat.restrictScalars hatIn ≅
      (diagTower f ⋙ (evaluation _ _).obj (op B)) ⋙ liftSU :=
    Functor.isoWhiskerLeft diagPrecision.op α
  let e := IsLimit.conePointsIsoOfNatIso c0 c1 β
  have he (n : ℕ) : (ModuleCat.restrictScalars hatIn).map
        (limit.π D (diagPrecision.op.obj (op n))) ≫ (β.app (op n)).hom =
      e.hom ≫ liftSU.map ((limit.π (diagTower f) (op n)).app (op B)) :=
    (IsLimit.conePointsIsoOfNatIso_hom_comp c0 c1 β (op n)).symm
  refine ⟨e, fun n ↦ ⟨β.app (op n), he n⟩, ?_⟩
  let g : (limit D : ModuleCat.{1} ShU) ≃ (completedSheaf f).obj (op B) :=
    e.toLinearEquiv.toEquiv.trans Equiv.ulift
  let t : TopologicalSpace (limit D : ModuleCat.{1} ShU) :=
    ⨅ p : Precision, TopologicalSpace.induced ((limit.π D (op p)).hom) ⊥
  have ht : t = ⨅ n : ℕ, TopologicalSpace.induced
      ((limit.π D (diagPrecision.op.obj (op n))).hom) ⊥ := by
    refine le_antisymm (le_iInf fun n ↦ iInf_le _ (diagPrecision.obj n)) (le_iInf fun p ↦ ?_)
    obtain ⟨n, hn⟩ := sec5s2_le_diag p
    let u : p ⟶ diagPrecision.obj n := homOfLE hn
    refine (iInf_le _ n).trans ?_
    have hπ : (limit.π D (op p)).hom =
        (D.map u.op).hom ∘ₗ (limit.π D (diagPrecision.op.obj (op n))).hom := by
      rw [← ModuleCat.hom_comp]
      exact congrArg ModuleCat.Hom.hom (limit.w D u.op).symm
    rw [hπ, LinearMap.coe_comp, ← induced_compose]
    exact induced_mono bot_le
  have hg : t = TopologicalSpace.induced g (completedSheafTopology f B) := by
    rw [completedSheafTopology_eq_iInf, ht]
    refine Eq.trans ?_ induced_iInf.symm
    refine iInf_congr fun n ↦ ?_
    have hn : ((limit.π (diagTower f) (op n)).app (op B)).hom ∘ g =
        (fun y ↦ ((β.app (op n)).hom y).down) ∘
          (limit.π D (diagPrecision.op.obj (op n))).hom := by
      funext x
      exact congrArg ULift.down (ConcreteCategory.congr_hom (he n) x).symm
    have hinj : Function.Injective (fun y ↦ ((β.app (op n)).hom y).down) :=
      ULift.down_injective.comp (β.app (op n)).toLinearEquiv.injective
    refine Eq.trans ?_ induced_compose.symm
    refine Eq.trans ?_ (congrArg (fun φ ↦ TopologicalSpace.induced φ ⊥) hn).symm
    refine Eq.trans ?_ induced_compose
    exact congrArg (TopologicalSpace.induced _) (sec5s2_induced_bot hinj).symm
  let := t
  let := completedSheafTopology f B
  exact (g.toHomeomorphOfIsInducing ⟨hg⟩).isHomeomorph

end Sec5s2Limit

/-! ### Proposition 5.8.13 -/

section QIndexedGlobal

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Proposition A.5.8.13, p. 553, `prop:qindexedglobal`, first assertion, ADI TeX lines 5004–5013.
For `X` smooth over `S`, resolution data `D` and the structure module `𝒪^res`, there is a
quasi-isomorphism of `A`-module sheaf complexes `R lim_{m,N} Rπ_* 𝒪^res_{m,N} ≃ 𝒦_X`: K-injective
resolutions of the diagonal tower `n ↦ 𝒪^res_{n+1,n+1}` (natural in `n`) and homotopy limit cones
over their direct images exist, and the apex of every such cone is isomorphic to `𝒦_X` in the
derived category of sheaves of `A`-modules on `(X₀)_ét`. -/
theorem qindexedGlobal (_hf : Smooth f) (F : ResolutionCover f) (M : GlobalModel f)
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (_hO : IsPrecisionStructure D O) :
    letI := resDirect_additive F
    let Z := HomologicalComplex.single (Sheaf (resTopology F) (ModuleCat.{1} ShU))
      (ComplexShape.up ℤ) 0
    let Pd := (resDirect F).mapHomologicalComplex (ComplexShape.up ℤ)
    let T := diagPrecision.op ⋙ precLevels F O ⋙ Z
    let W := HomologicalComplex.quasiIso
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) (ComplexShape.up ℤ)
    (∃ (I : ℕᵒᵖ ⥤ CochainComplex (Sheaf (resTopology F) (ModuleCat.{1} ShU)) ℤ) (r : T ⟶ I)
        (L : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
          (ModuleCat.{1} ShU)) ℤ) (c : (Functor.const ℕᵒᵖ).obj L ⟶ I ⋙ Pd),
        (∀ n, QuasiIso (r.app n) ∧ (I.obj n).IsKInjective) ∧ IsHomotopyLimitCone W c) ∧
      ∀ (I : ℕᵒᵖ ⥤ CochainComplex (Sheaf (resTopology F) (ModuleCat.{1} ShU)) ℤ) (r : T ⟶ I)
        (L : CochainComplex (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology
          (ModuleCat.{1} ShU)) ℤ) (c : (Functor.const ℕᵒᵖ).obj L ⟶ I ⋙ Pd),
        (∀ n, QuasiIso (r.app n) ∧ (I.obj n).IsKInjective) → IsHomotopyLimitCone W c →
          Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj ((hatCx _).obj M.I)) := by
  sorry

/-- Paper: Complete Proposition A.5.8.13, p. 553, last assertion, ADI TeX lines 5004–5013 ("There is a sheaf of
discrete `A`-modules `𝒪^res` on `𝒫_X^prec` for which `R(πρ)_* 𝒪^res ≃ 𝒦_X`"). For `X` smooth over
`S`, resolution data `D` and the structure module `𝒪^res`, K-injective resolutions of `𝒪^res` on
`𝒫_X^prec` exist, and for every such resolution `𝒪^res → I` the direct image `(πρ)_* I` is
isomorphic to `𝒦_X` in the derived category of sheaves of `A`-modules on `(X₀)_ét`. -/
theorem qindexedGlobal_prec (_hf : Smooth f) (F : ResolutionCover f) (M : GlobalModel f)
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (_hO : IsPrecisionStructure D O) :
    letI := precDirect_additive F
    let Z := HomologicalComplex.single (Sheaf (precTopology F) (ModuleCat.{1} ShU))
      (ComplexShape.up ℤ) 0
    (∃ (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ) (r : Z.obj O ⟶ I),
        QuasiIso r ∧ I.IsKInjective) ∧
      ∀ (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ) (r : Z.obj O ⟶ I),
        QuasiIso r → I.IsKInjective →
          Nonempty (DerivedCategory.Q.obj (((precDirect F).mapHomologicalComplex _).obj I) ≅
            DerivedCategory.Q.obj ((hatCx _).obj M.I)) := by
  sorry

/-- Paper: Complete Proposition A.5.8.13, proof, p. 553, ADI TeX lines 5063–5070 ("By tracing the branch projections,
we obtain the chosen local comparison and the restriction to the constant-index sequences"). For a
complex `I` of sheaves on `𝒫_X^prec`, a diagram `T : B → ResObj F` of objects at one index (all
lying over the fixed `V` through `t`), the projection from the sections of `(πρ)_* I` over `V` to the
sections of `I` at the objects `(T b, p)`: a strict diagram `D` over `(B × Precision)ᵒᵖ`, identified
termwise (`e`) with the sections of `I` compatibly with restriction, and a strict cone `π` whose
components are the restriction along `t` followed by the adjunction counit of `(πρ)⁻¹ ⊣ (πρ)_*`;
the cone is a homotopy limit cone. -/
@[expose] def BranchCone {F : ResolutionCover f} (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    {B : Type*} [Category* B] (T : B ⥤ ResObj F) (V : (EtaleSite.thickening f 0).Etale)
    (t : ∀ b, (T.obj b).proj ⟶ V) : Prop :=
  letI := precDirect_additive F
  letI := precProj_isContinuous F
  letI := precProj_isCocontinuous F
  letI := precProj_hasRan F
  let ε := ((precProj F).sheafAdjunctionCocontinuous (ModuleCat.{1} ShU) (precTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology).counit
  let P := ((precDirect F).mapHomologicalComplex (.up ℤ)).obj I
  let R := (T.prod (𝟭 Precision)).op
  let E := sheafSections (precTopology F) (ModuleCat.{1} ShU)
  ∃ (D : (B × Precision)ᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ)
    (e : ∀ b, D.obj b ≅ ((E.obj (R.obj b)).mapHomologicalComplex (.up ℤ)).obj I)
    (π : (Functor.const _).obj ((secFunctor ShU P).obj (op V)) ⟶ D),
    (∀ {b b'} (u : b ⟶ b'), D.map u ≫ (e b').hom =
      (e b).hom ≫ (NatTrans.mapHomologicalComplex (E.map (R.map u)) (.up ℤ)).app I) ∧
    (∀ b i, (π.app b ≫ (e b).hom).f i =
      (P.X i).obj.map (t b.unop.1).op ≫ (ε.app (I.X i)).hom.app (R.obj b)) ∧
    IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (.up ℤ)) π

/-- Paper: Complete Proposition A.5.8.13, p. 553, ADI TeX lines 5009–5010 and 5063–5070. The branch projections
of the derived direct image: for a K-injective resolution `𝒪^res → I` on `𝒫_X^prec`, the counit
cones (`BranchCone`) at the index `G` over every étale `V → X₀`, and at the indices `F_U` (sequences)
and `S_U` (constant-index sequences) over every affine étale `V → U₀` of every chart, are homotopy
limit cones. -/
@[expose] def BranchClaim {F : ResolutionCover f} (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ) :
    Prop :=
  (∀ V : (EtaleSite.thickening f 0).Etale,
    BranchCone I (((Functor.const SimplexCategoryᵒᵖ).obj V).prod' (𝟭 _) ⋙ gTotal F) V
      (fun _ ↦ 𝟙 _)) ∧
  ∀ (u : F.κ) (V : (fibreSpec (F.chart u).R).AffineEtale),
    let W := (chartGeom (F.chart u)).obj V
    BranchCone I (((Functor.const (Word (F.I u))ᵒᵖ).obj V).prod' (𝟭 _) ⋙ fTotal F u) W
      (fun _ ↦ 𝟙 _) ∧
    BranchCone I (((Functor.const DeltaInjᵒᵖ).obj V).prod' (𝟭 _) ⋙ sTotal F u) W (fun _ ↦ 𝟙 _)

/-- Paper: Complete Proposition A.5.8.13, p. 553, `prop:qindexedglobal`, ADI TeX lines 5009–5010 ("On each
selected chart, restriction to its category of sequences induces the Čech–Alexander comparison
... after taking both limits"), with the proof, TeX 5063–5070. For `X` smooth over `S`, resolution
data `D`, the structure module `𝒪^res` and every K-injective resolution `𝒪^res → I` on `𝒫_X^prec`,
the projections from `(πρ)_* I` to the indices `G`, `F_U` and `S_U`, fixed by the adjunction counit,
are homotopy limit cones (`BranchClaim`). -/
theorem qindexedGlobal_branches (_hf : Smooth f) {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (_hO : IsPrecisionStructure D O) (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    (r : (HomologicalComplex.single _ (.up ℤ) 0).obj O ⟶ I) (_hr : QuasiIso r)
    (_hI : I.IsKInjective) : BranchClaim I := by
  sorry

/-- Paper: Complete Proposition A.5.8.13, proof, p. 553, display (ADI 5.8.14), ADI TeX lines 5088–5095. The value of
the ordinary direct image `ρ_* 𝒪` at a sequence `w` and an affine étale `V → U₀` of the chart `u`:
the limit `L = lim_{m,N} 𝒪(F_U, V, w; m, N)`, with its inverse limit topology (the initial topology
for the projections to the discrete finite levels), is the factorially and `h`-adically completed
module of corrected powers on `(w, V)` (`completedSheaf`, §5.7): an isomorphism of `S`-modules
compatible with the projections to the diagonal precisions `(n + 1, n + 1)` and the levels of
`diagTower`, which is a homeomorphism for the completed topology. -/
@[expose] def RhoValue {F : ResolutionCover f} (O : Sheaf (precTopology F) (ModuleCat.{1} ShU)) (u : F.κ)
    (w : Word (F.I u)) (V : (fibreSpec (F.chart u).R).AffineEtale) : Prop :=
  let T : ResObj F := .ch u (.F V w)
  let D := (precCurry F _).obj O.obj ⋙ (evaluation _ _).obj (op T)
  let L := limit D
  let t : TopologicalSpace L :=
    ⨅ p : Precision, TopologicalSpace.induced ((limit.π D (op p)).hom) ⊥
  let B := (F.chart u).triple V w
  ∃ e : (ModuleCat.restrictScalars hatIn).obj L ≅ liftSU.obj ((completedSheaf f).obj (op B)),
    (∀ n : ℕ, ∃ a : (ModuleCat.restrictScalars hatIn).obj (D.obj (diagPrecision.op.obj (op n))) ≅
          liftSU.obj (((diagTower f).obj (op n)).obj (op B)),
      (ModuleCat.restrictScalars hatIn).map (limit.π D (diagPrecision.op.obj (op n))) ≫ a.hom =
        e.hom ≫ liftSU.map ((limit.π (diagTower f) (op n)).app (op B))) ∧
    @IsHomeomorph L ((completedSheaf f).obj (op B)) t (completedSheafTopology f B)
      (fun x ↦ (e.hom x).down)

/-- Paper: Complete Proposition A.5.8.13, proof, p. 553, display (ADI 5.8.14), ADI TeX lines 5088–5095 ("For a sequence
`w` and an étale map `V → U₀`, the ordinary direct image has value `lim_{m,N} 𝒪_{q;m,N}(U, T_w, V)`.
With its inverse limit topology this is the factorially and `h`-adically completed module of
corrected powers on `(w, V)`"). For `X` smooth over `S`, resolution data and the structure module,
`RhoValue` holds at every chart, sequence and affine étale `V → U₀`. -/
theorem rhoValue_holds (_hf : Smooth f) {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (_hO : IsPrecisionStructure D O) : ∀ u w V, RhoValue O u w V := by
  intro u w V
  obtain ⟨_, _, _, _, iF, -⟩ := _hO
  obtain ⟨γ⟩ := D.hH u
  exact sec5s2_limit _ _ (NatIso.ofComponents
    (fun p ↦ (ModuleCat.restrictScalars hatIn).mapIso (((iF u).app p).app (op (V, op w))) ≪≫
      (γ.app p).app (op (V, op w)))
    (fun {p q} g ↦ by
      have h1 := congrArg (ModuleCat.restrictScalars hatIn).map
        (NatTrans.congr_app ((iF u).hom.naturality g) (op (V, op w)))
      have h2 := NatTrans.congr_app (γ.hom.naturality g) (op (V, op w))
      simp only [NatTrans.comp_app, CategoryTheory.Functor.map_comp] at h1 h2
      exact (reassoc_of% h1) _ |>.trans (congrArg _ h2) |>.trans (Category.assoc _ _ _).symm))

/-- Paper: Complete §A.5.8 (joint non-vacuity for Definitions 5.8.9–5.8.12 and Proposition 5.8.13).
For the affine line `X = Spec S[x]` (smooth over `S`) there are a model `M` of `𝒦_X`, a family `F` of
selected charts covering `X`, resolution data `D`, and a structure module `𝒪^res` on the site with
precisions whose value at the object `(G, X₀, [0])` at precision `(1, 1)` is nonzero. -/
theorem resolution_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    ∃ (M : GlobalModel f) (F : ResolutionCover f) (D : ResolutionData F M)
      (O : Sheaf (precTopology F) (ModuleCat.{1} ShU)),
      Smooth f ∧ IsPrecisionStructure D O ∧
        Nontrivial (O.obj.obj (op (ResObj.G (Scheme.Etale.mk (𝟙 _)) (SimplexCategory.mk 0),
          Precision.mk 1 1))) := by
  sorry


end QIndexedGlobal

end Masullo.ADI.Globalization
