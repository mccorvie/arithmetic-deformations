module

public import Masullo.AppendixA.Globalisation.ResolutionSite
import Masullo.AppendixA.Globalisation.PrecisionSheaf_Imports

/-! Complete, Appendix A.

ADI v1, §5.8, pp. 72–73 (TeX lines 4936–5003): the projection `π : 𝒫_X^res → (X₀)_ét` of
Definition 5.8.9 with its adjunction, the structure module on the site of resolutions, Definition
5.8.11 (`def:i46-resolved-sheaf`, TeX 4976–4986), and the site with precisions, Definition 5.8.12
(`def:i46-precision-index`, TeX 4988–5003). Proposition 5.8.13 is in `Sec5s2`.

Conventions are those of `Sec5q`–`Sec5r` (`X` smooth over `S` bound on every paper claim,
coefficients in `A`-modules `ModuleCat.{1} ShU`, affine étale geometric parameters over the
charts).
* The resolution data ("the maps involving the chosen tower resolutions are part of the resolution
  data", TeX 4976–4986) are recorded in `ResolutionData`: the tower `C_m` (Definition 5.8.5), the
  `A`-linear sequence sheaves, the equivalences `e_U` of Lemma 5.8.4 between the killed towers
  `L_{U,m}` and `C_m|_{U₀}`, the roofs representing exactly these `e_U` (Lemma 5.8.6), and the
  Dold–Kan denormalizations `Γ(C_m)`,
  `Γ(I_{U,m})`, `Γ(L_{U,m})` chosen as towers, characterized by their normalized complexes
  (`IsNormalization`, Definition 5.8.7), with `Γ(L_{U,m}) = j_*V_{U,m}` (Lemma 5.8.8), and the maps
  `Γ(a)`, `Γ(b)` characterized degreewise on normalized cochains.
* The site with precisions is `𝒫_X^prec = 𝒫_X^res × H` with `H` the poset of positive precisions
  (site direction: the opposite of the product of the total category with `H = Precisionᵒᵖ`, i.e.
  `ResObj F × Precision`), with the étale coverings at a fixed precision. A sheaf on it is an
  `H`-diagram of sheaves on `𝒫_X^res` (TeX 5026–5027); the structure module is characterized by its
  values (5.8.9) and transition maps on the five kinds of fibres (`IsPrecisionStructure`), the
  sheaf `𝒪^res_{m,N}` being its value at `(m, N)`.
* Derived direct images and derived limits are formed on K-injective resolutions as apexes of
  homotopy limit cones (`IsHomotopyLimitCone`), along the cofinal diagonal `(n + 1, n + 1)` of the
  precisions (Deviation, as in `Sec5l`). -/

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

/-! ### The projection `π : 𝒫_X^res → (X₀)_ét` -/

section Projection

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.8.9, p. 551, ADI TeX lines 4936–4950. The projection of an object to `(X₀)_ét`:
`V` at `G`, and `V → U₀ → X₀` over a chart. -/
@[expose] def ResObj.proj {F : ResolutionCover f} : ResObj F → (EtaleSite.thickening f 0).Etale
  | .G V _ => V
  | .ch u P => (chartGeom (F.chart u)).obj P.geom

/-- Paper: Complete Definition A.5.8.9, p. 551. The projection of an arrow. -/
@[expose] def ResHom.proj {F : ResolutionCover f} : ∀ {P Q : ResObj F}, ResHom P Q → (P.proj ⟶ Q.proj)
  | _, _, .GG g _ => g
  | _, _, .BG g _ => g
  | _, _, .ch a => (chartGeom _).map a.geom

/-- Paper: Complete Definition A.5.8.9, p. 551. The projection preserves identities and composites. -/
theorem ResHom.proj_id_comp {F : ResolutionCover f} :
    (∀ P : ResObj F, ResHom.proj (𝟙 P) = 𝟙 P.proj) ∧
      ∀ {P Q R : ResObj F} (a : P ⟶ Q) (b : Q ⟶ R),
        ResHom.proj (a ≫ b) = ResHom.proj a ≫ ResHom.proj b := by
  constructor
  · intro P
    cases P with
    | G V n => rfl
    | ch u Q =>
      cases Q <;> exact (chartGeom (F.chart u)).map_id _
  · intro P Q R a b
    cases b with
    | GG g' s' =>
      cases a with
      | GG g s => rfl
      | BG g s => rfl
    | BG g' s' =>
      cases a with
      | ch a₀ =>
        cases a₀ with
        | BB g s => rfl
    | ch b₀ =>
      cases a with
      | ch a₀ =>
        have hgeom : (ChartHom.comp a₀ b₀).geom = a₀.geom ≫ b₀.geom := by
          cases a₀ <;> cases b₀ <;> rfl
        exact (congrArg (chartGeom _).map hgeom).trans ((chartGeom _).map_comp _ _)

/-- Paper: Complete Definition A.5.8.9, p. 551, ADI TeX lines 4936–4950. The projection `π : 𝒫_X^res → (X₀)_ét`. -/
@[expose] def resProj (F : ResolutionCover f) : ResObj F ⥤ (EtaleSite.thickening f 0).Etale where
  obj P := P.proj
  map a := ResHom.proj a
  map_id P := ResHom.proj_id_comp.1 P
  map_comp a b := ResHom.proj_id_comp.2 a b

section Sec5sSiteHelpers

private theorem sec5s_mem_small {Y : Scheme.{0}} (W : Y.Etale) (R : Sieve W) :
    R ∈ Y.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Z : Y.Etale) (g : Z ⟶ W) (z : Z.left),
        R g ∧ Etale g.left ∧ g.left z = x := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have e : Y.smallEtaleTopology = Y.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl
  exact (iff_of_eq (congrArg (fun J : GrothendieckTopology Y.Etale ↦ R ∈ J W) e)).trans
    (Scheme.mem_toGrothendieck_smallPretopology W R)

private theorem sec5s_slice_cover_lift {I : Type 1} (c : FlagChart f I)
    (W : (fibreSpec c.R).Etale) (Sx : Sieve (c.slice.obj W))
    (hSx : Sx ∈ (EtaleSite.thickening f 0).smallEtaleTopology _) :
    Sx.functorPullback c.slice ∈ (fibreSpec c.R).smallEtaleTopology W := by
  rw [sec5s_mem_small] at hSx ⊢
  intro x
  obtain ⟨Z, g, z, hg, hge, hz⟩ := hSx x
  let gl : Z.left ⟶ W.left := g.left
  have : Etale gl := hge
  have : Etale W.hom := W.prop
  have : Etale (gl ≫ W.hom) := inferInstance
  let Z' : (fibreSpec c.R).Etale := Scheme.Etale.mk (gl ≫ W.hom)
  let g' : Z' ⟶ W := MorphismProperty.Over.homMk gl rfl trivial
  have hw : g.left ≫ (W.hom ≫ c.toSpecial) = Z.hom := CategoryTheory.Over.w g.hom
  let e : c.slice.obj Z' ⟶ Z :=
    MorphismProperty.Over.homMk (𝟙 _)
      ((Category.id_comp _).trans (hw.symm.trans (Category.assoc _ _ _).symm)) trivial
  have he : c.slice.map g' = e ≫ g := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  refine ⟨Z', g', z, ?_, hge, hz⟩
  show Sx.arrows (c.slice.map g')
  rw [he]
  exact Sx.downward_closed hg e

private theorem sec5s_chartGeom_cover_lift {I : Type 1} (c : FlagChart f I)
    (V : (fibreSpec c.R).AffineEtale) (Sx : Sieve ((chartGeom c).obj V))
    (hSx : Sx ∈ (EtaleSite.thickening f 0).smallEtaleTopology _) :
    Sx.functorPullback (chartGeom c) ∈ Scheme.AffineEtale.topology (fibreSpec c.R) V := by
  have h1 := sec5s_slice_cover_lift c ((Scheme.AffineEtale.Spec (fibreSpec c.R)).obj V) Sx hSx
  exact (Scheme.AffineEtale.Spec (fibreSpec c.R)).cover_lift
    (Scheme.AffineEtale.topology (fibreSpec c.R)) (fibreSpec c.R).smallEtaleTopology h1

private theorem sec5s_chartGeom_isContinuous {I : Type 1} (c : FlagChart f I) :
    (chartGeom c).IsContinuous (Scheme.AffineEtale.topology (fibreSpec c.R))
      (EtaleSite.thickening f 0).smallEtaleTopology := by
  have hpres : PreservesLimitsOfShape WalkingCospan c.slice := by
    have e : c.slice ⋙ (Scheme.Etale.forget _ ⋙ Over.forget _) ≅
        Scheme.Etale.forget _ ⋙ Over.forget _ :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    have : PreservesLimitsOfShape WalkingCospan
        (c.slice ⋙ (Scheme.Etale.forget _ ⋙ Over.forget _)) :=
      preservesLimitsOfShape_of_natIso e.symm
    exact preservesLimitsOfShape_of_reflects_of_preserves c.slice
      (Scheme.Etale.forget _ ⋙ Over.forget _)
  have hcp : CoverPreserving (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology c.slice := ⟨by
    intro W R hR
    rw [sec5s_mem_small] at hR ⊢
    intro x
    obtain ⟨Z, g, z, hg, hge, hz⟩ := hR x
    exact ⟨c.slice.obj Z, c.slice.map g, z, Sieve.image_mem_functorPushforward _ _ hg, hge, hz⟩⟩
  have : Functor.PreservesOneHypercovers.{1} c.slice (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving hcp
  have : c.slice.IsContinuous (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology := inferInstance
  exact Functor.isContinuous_comp (Scheme.AffineEtale.Spec (fibreSpec c.R)) c.slice
    (Scheme.AffineEtale.topology (fibreSpec c.R)) (fibreSpec c.R).smallEtaleTopology
    (EtaleSite.thickening f 0).smallEtaleTopology

private theorem sec5s_isSheafFor_of_factor.{v₁, v₂, u₁, u₂, t}
    {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    (P : Cᵒᵖ ⥤ Type t) (ι : A ⥤ C) {V : A}
    (T : Sieve (ι.obj V)) (Sv : Sieve V)
    (hinc : ∀ {W : A} (u : W ⟶ V), Sv u → T (ι.map u))
    (hfac : ∀ {R : C} (b : R ⟶ ι.obj V), T b →
      ∃ (W : A) (u : W ⟶ V) (c : R ⟶ ι.obj W), Sv u ∧ c ≫ ι.map u = b)
    (hS : Presieve.IsSheafFor (ι.op ⋙ P) Sv.arrows) :
    Presieve.IsSheafFor P T.arrows := by
  intro x hx
  have hsc := hx.to_sieveCompatible
  let y : Presieve.FamilyOfElements (ι.op ⋙ P) Sv.arrows :=
    fun _ u hu ↦ x (ι.map u) (hinc u hu)
  have hy : y.Compatible := by
    intro W₁ W₂ Z g₁ g₂ u₁ u₂ h₁ h₂ comm
    exact hx (ι.map g₁) (ι.map g₂) (hinc u₁ h₁) (hinc u₂ h₂)
      ((ι.map_comp g₁ u₁).symm.trans ((congrArg ι.map comm).trans (ι.map_comp g₂ u₂)))
  obtain ⟨t, ht, huniq⟩ := hS y hy
  refine ⟨t, ?_, ?_⟩
  · intro R b hb
    obtain ⟨W, u, c, hu, rfl⟩ := hfac b hb
    have h1 : P.map (ι.map u).op t = x (ι.map u) (hinc u hu) := ht u hu
    have h2 := hsc (ι.map u) c (hinc u hu)
    rw [op_comp, P.map_comp]
    exact (congrArg (P.map c.op) h1).trans h2.symm
  · intro t' ht'
    exact huniq t' (fun _ u hu ↦ ht' (ι.map u) (hinc u hu))

private theorem sec5s_chartHom_comp_geom {I : Type 1} {c : FlagChart f I}
    {P Q R : ChartObj c} (a : ChartHom P Q) (b : ChartHom Q R) :
    (ChartHom.comp a b).geom = a.geom ≫ b.geom := by
  cases a <;> cases b <;> rfl

private def sec5s_ch_geom {F : ResolutionCover f} {u : F.κ}
    {P₀ Q₀ : ChartObj (F.chart u)} :
    (ResObj.ch u P₀ ⟶ ResObj.ch u Q₀) → (P₀.geom ⟶ Q₀.geom)
  | .ch d => d.geom

private theorem sec5s_ch_geom_comp {F : ResolutionCover f} {u : F.κ}
    {P₀ Q₀ R₀ : ChartObj (F.chart u)}
    (a : ResObj.ch u P₀ ⟶ ResObj.ch u Q₀) (b : ResObj.ch u Q₀ ⟶ ResObj.ch u R₀) :
    sec5s_ch_geom (a ≫ b) = sec5s_ch_geom a ≫ sec5s_ch_geom b := by
  cases a with
  | ch a₀ =>
    cases b with
    | ch b₀ => exact sec5s_chartHom_comp_geom a₀ b₀

private theorem sec5s_chartHom_factor_B {I : Type 1} {c : FlagChart f I}
    {P : ChartObj c} {V : (fibreSpec c.R).AffineEtale} {n : SimplexCategory}
    (d : ChartHom P (.B V n)) :
    ∃ q : ChartHom P (.B P.geom n), ChartHom.comp q (.BB d.geom (𝟙 n)) = d := by
  cases d with
  | BB g s => exact ⟨.BB (𝟙 _) s, congrArg₂ ChartHom.BB (Category.id_comp g) (Category.id_comp s)⟩

private theorem sec5s_chartHom_factor_C {I : Type 1} {c : FlagChart f I}
    {P : ChartObj c} {V : (fibreSpec c.R).AffineEtale} {n : SimplexCategory}
    (d : ChartHom P (.C V n)) :
    ∃ q : ChartHom P (.C P.geom n), ChartHom.comp q (.CC d.geom (𝟙 n)) = d := by
  cases d with
  | CC g s => exact ⟨.CC (𝟙 _) s, congrArg₂ ChartHom.CC (Category.id_comp g) (Category.id_comp s)⟩
  | BC g s => exact ⟨.BC (𝟙 _) s, congrArg₂ ChartHom.BC (Category.id_comp g) (Category.id_comp s)⟩
  | SC g s => exact ⟨.SC (𝟙 _) s, congrArg₂ ChartHom.SC (Category.id_comp g) (Category.id_comp s)⟩

private theorem sec5s_chartHom_factor_S {I : Type 1} {c : FlagChart f I}
    {P : ChartObj c} {V : (fibreSpec c.R).AffineEtale} {k : DeltaInj}
    (d : ChartHom P (.S V k)) :
    ∃ q : ChartHom P (.S P.geom k), ChartHom.comp q (.SS d.geom (𝟙 k)) = d := by
  cases d with
  | SS g s => exact ⟨.SS (𝟙 _) s, congrArg₂ ChartHom.SS (Category.id_comp g) (Category.id_comp s)⟩

private theorem sec5s_chartHom_factor_F {I : Type 1} {c : FlagChart f I}
    {P : ChartObj c} {V : (fibreSpec c.R).AffineEtale} {w : Word I}
    (d : ChartHom P (.F V w)) :
    ∃ q : ChartHom P (.F P.geom w), ChartHom.comp q (.FF d.geom (𝟙 w)) = d := by
  cases d with
  | SF g s => exact ⟨.SF (𝟙 _) s, congrArg₂ ChartHom.SF (Category.id_comp g) (Category.id_comp s)⟩
  | FF g s => exact ⟨.FF (𝟙 _) s, congrArg₂ ChartHom.FF (Category.id_comp g) (Category.id_comp s)⟩

private theorem sec5s_isSheafFor_ch_pullback.{t} {F : ResolutionCover f}
    (P : (ResObj F)ᵒᵖ ⥤ Type t) (u : F.κ)
    (hB : ∀ n, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (bTotal F u) n).op ⋙ P))
    (hC : ∀ n, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (cTotal F u) n).op ⋙ P))
    (hS : ∀ k, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (sTotal F u) k).op ⋙ P))
    (hF : ∀ w, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (fTotal F u) w).op ⋙ P))
    {Q₀ : ChartObj (F.chart u)} {T : Sieve (ResObj.ch u Q₀)}
    {Sv : Sieve Q₀.geom} (hSv : Sv ∈ Scheme.AffineEtale.topology _ Q₀.geom)
    (hT : ∀ {R₀ : ChartObj (F.chart u)} (d : ChartHom R₀ Q₀), T (ResHom.ch d) ↔ Sv d.geom) :
    Presieve.IsSheafFor P T.arrows := by
  rcases Q₀ with ⟨V', n'⟩ | ⟨V', n'⟩ | ⟨V', k'⟩ | ⟨V', w'⟩
  · refine sec5s_isSheafFor_of_factor P (sliceAt (bTotal F u) n') T Sv
      (fun w hw ↦ (hT (.BB w (𝟙 n'))).2 hw) ?_ (hB n' _ hSv)
    intro R b hb
    cases b with
    | ch d =>
      obtain ⟨q, hq⟩ := sec5s_chartHom_factor_B d
      exact ⟨_, d.geom, .ch q, (hT d).1 hb, congrArg ResHom.ch hq⟩
  · refine sec5s_isSheafFor_of_factor P (sliceAt (cTotal F u) n') T Sv
      (fun w hw ↦ (hT (.CC w (𝟙 n'))).2 hw) ?_ (hC n' _ hSv)
    intro R b hb
    cases b with
    | ch d =>
      obtain ⟨q, hq⟩ := sec5s_chartHom_factor_C d
      exact ⟨_, d.geom, .ch q, (hT d).1 hb, congrArg ResHom.ch hq⟩
  · refine sec5s_isSheafFor_of_factor P (sliceAt (sTotal F u) k') T Sv
      (fun w hw ↦ (hT (.SS w (𝟙 k'))).2 hw) ?_ (hS k' _ hSv)
    intro R b hb
    cases b with
    | ch d =>
      obtain ⟨q, hq⟩ := sec5s_chartHom_factor_S d
      exact ⟨_, d.geom, .ch q, (hT d).1 hb, congrArg ResHom.ch hq⟩
  · refine sec5s_isSheafFor_of_factor P (sliceAt (fTotal F u) w') T Sv
      (fun w hw ↦ (hT (.FF w (𝟙 w'))).2 hw) ?_ (hF w' _ hSv)
    intro R b hb
    cases b with
    | ch d =>
      obtain ⟨q, hq⟩ := sec5s_chartHom_factor_F d
      exact ⟨_, d.geom, .ch q, (hT d).1 hb, congrArg ResHom.ch hq⟩

private theorem sec5s_isSheaf_of_slices.{t} {F : ResolutionCover f}
    (P : (ResObj F)ᵒᵖ ⥤ Type t)
    (hG : ∀ n, Presieve.IsSheaf (EtaleSite.thickening f 0).smallEtaleTopology
      ((sliceAt (gTotal F) n).op ⋙ P))
    (hch : ∀ u,
      (∀ n, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (bTotal F u) n).op ⋙ P)) ∧
      (∀ n, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (cTotal F u) n).op ⋙ P)) ∧
      (∀ k, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (sTotal F u) k).op ⋙ P)) ∧
      (∀ w, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (fTotal F u) w).op ⋙ P))) :
    Presieve.IsSheaf (resTopology F) P := by
  have hle : resTopology F ≤ Sheaf.finestTopologySingle P := by
    refine sInf_le ⟨?_, fun u ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · intro n V Sv hSv Q a
      dsimp only [sliceAt, gTotal, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
        Functor.const_obj_obj, unop_op] at a
      cases a with
      | GG g s =>
        refine sec5s_isSheafFor_of_factor P (sliceAt (gTotal F) _) _ (Sv.pullback g)
          (fun {W} w hw ↦ ⟨W, w ≫ g, .GG (𝟙 W) s, hw,
            congrArg₂ ResHom.GG (Category.id_comp _).symm
              ((Category.comp_id s).trans (Category.id_comp s).symm)⟩)
          ?_ (hG _ _ ((EtaleSite.thickening f 0).smallEtaleTopology.pullback_stable g hSv))
        intro R b hb
        obtain ⟨W, w, c, hw, heq⟩ := hb
        have hp : ResHom.proj b ≫ g = ResHom.proj c ≫ w :=
          (ResHom.proj_id_comp.2 b (ResHom.GG g s)).symm.trans
            ((congrArg ResHom.proj heq).trans
              (ResHom.proj_id_comp.2 c ((sliceAt (gTotal F) n).map w)))
        have hproj : Sv.arrows (ResHom.proj b ≫ g) :=
          Eq.mpr (congrArg (fun x ↦ Sv.arrows x) hp) (Sv.downward_closed hw _)
        cases b with
        | GG g_b s_b =>
          exact ⟨_, g_b, .GG (𝟙 _) s_b, hproj,
            congrArg₂ ResHom.GG (Category.id_comp _) (Category.id_comp _)⟩
        | BG g_b s_b =>
          exact ⟨_, g_b, .BG (𝟙 _) s_b, hproj,
            congrArg₂ ResHom.BG (Category.id_comp _) (Category.id_comp _)⟩
      | @BG u V' _ n' _ g s =>
        have hSv' : (Sv.pullback g).functorPullback (chartGeom (F.chart u)) ∈
            Scheme.AffineEtale.topology _ V' :=
          sec5s_chartGeom_cover_lift (F.chart u) V' (Sv.pullback g)
            ((EtaleSite.thickening f 0).smallEtaleTopology.pullback_stable g hSv)
        refine sec5s_isSheafFor_of_factor P (sliceAt (bTotal F u) n') _
          ((Sv.pullback g).functorPullback (chartGeom (F.chart u)))
          (fun {W} w hw ↦ ⟨(chartGeom (F.chart u)).obj W, (chartGeom (F.chart u)).map w ≫ g,
            .BG (𝟙 _) s, hw,
            congrArg₂ ResHom.BG (Category.id_comp _).symm
              ((Category.comp_id s).trans (Category.id_comp s).symm)⟩)
          ?_ ((hch u).1 n' _ hSv')
        intro R b hb
        cases b with
        | ch d =>
          cases d with
          | BB g_b s_b =>
            obtain ⟨W, w, c, hw, heq⟩ := hb
            have hp : (chartGeom (F.chart u)).map g_b ≫ g = ResHom.proj c ≫ w :=
              (ResHom.proj_id_comp.2 (ResHom.ch (ChartHom.BB g_b s_b)) (ResHom.BG g s)).symm.trans
                ((congrArg ResHom.proj heq).trans
                  (ResHom.proj_id_comp.2 c ((sliceAt (gTotal F) n).map w)))
            have hproj : Sv.arrows ((chartGeom (F.chart u)).map g_b ≫ g) :=
              Eq.mpr (congrArg (fun x ↦ Sv.arrows x) hp) (Sv.downward_closed hw _)
            exact ⟨_, g_b, .ch (.BB (𝟙 _) s_b), hproj,
              congrArg ResHom.ch (congrArg₂ ChartHom.BB (Category.id_comp _) (Category.id_comp _))⟩
    · intro n V Sv hSv Q a
      dsimp only [sliceAt, bTotal, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
        Functor.const_obj_obj, unop_op] at a
      cases a with
      | ch a₀ =>
        refine sec5s_isSheafFor_ch_pullback P u (hch u).1 (hch u).2.1 (hch u).2.2.1 (hch u).2.2.2
          ((Scheme.AffineEtale.topology _).pullback_stable a₀.geom hSv) (fun d ↦ ⟨?_, ?_⟩)
        · rintro ⟨W, w, c, hw, heq⟩
          cases c with
          | ch c₀ =>
            have hg : d.geom ≫ a₀.geom = c₀.geom ≫ w :=
              (sec5s_chartHom_comp_geom d a₀).symm.trans
                ((congrArg sec5s_ch_geom heq).trans
                  (sec5s_chartHom_comp_geom c₀ (.BB w (𝟙 n))))
            exact Eq.mpr (congrArg (fun x ↦ Sv.arrows x) hg) (Sv.downward_closed hw _)
        · intro hd
          obtain ⟨q, hq⟩ := sec5s_chartHom_factor_B (ChartHom.comp d a₀)
          refine ⟨_, d.geom ≫ a₀.geom, .ch q, hd, ?_⟩
          exact (congrArg ResHom.ch hq).symm.trans (by
            have hg := sec5s_chartHom_comp_geom d a₀
            exact congrArg (fun x ↦ ResHom.ch q ≫ (sliceAt (bTotal F u) n).map x) hg)
    · intro n V Sv hSv Q a
      dsimp only [sliceAt, cTotal, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
        Functor.const_obj_obj, unop_op] at a
      cases a with
      | ch a₀ =>
        refine sec5s_isSheafFor_ch_pullback P u (hch u).1 (hch u).2.1 (hch u).2.2.1 (hch u).2.2.2
          ((Scheme.AffineEtale.topology _).pullback_stable a₀.geom hSv) (fun d ↦ ⟨?_, ?_⟩)
        · rintro ⟨W, w, c, hw, heq⟩
          cases c with
          | ch c₀ =>
            have hg : d.geom ≫ a₀.geom = c₀.geom ≫ w :=
              (sec5s_chartHom_comp_geom d a₀).symm.trans
                ((congrArg sec5s_ch_geom heq).trans
                  (sec5s_chartHom_comp_geom c₀ (.CC w (𝟙 n))))
            exact Eq.mpr (congrArg (fun x ↦ Sv.arrows x) hg) (Sv.downward_closed hw _)
        · intro hd
          obtain ⟨q, hq⟩ := sec5s_chartHom_factor_C (ChartHom.comp d a₀)
          refine ⟨_, d.geom ≫ a₀.geom, .ch q, hd, ?_⟩
          exact (congrArg ResHom.ch hq).symm.trans (by
            have hg := sec5s_chartHom_comp_geom d a₀
            exact congrArg (fun x ↦ ResHom.ch q ≫ (sliceAt (cTotal F u) n).map x) hg)
    · intro k V Sv hSv Q a
      dsimp only [sliceAt, sTotal, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
        Functor.const_obj_obj, unop_op] at a
      cases a with
      | ch a₀ =>
        refine sec5s_isSheafFor_ch_pullback P u (hch u).1 (hch u).2.1 (hch u).2.2.1 (hch u).2.2.2
          ((Scheme.AffineEtale.topology _).pullback_stable a₀.geom hSv) (fun d ↦ ⟨?_, ?_⟩)
        · rintro ⟨W, w, c, hw, heq⟩
          cases c with
          | ch c₀ =>
            have hg : d.geom ≫ a₀.geom = c₀.geom ≫ w :=
              (sec5s_chartHom_comp_geom d a₀).symm.trans
                ((congrArg sec5s_ch_geom heq).trans
                  (sec5s_chartHom_comp_geom c₀ (.SS w (𝟙 k))))
            exact Eq.mpr (congrArg (fun x ↦ Sv.arrows x) hg) (Sv.downward_closed hw _)
        · intro hd
          obtain ⟨q, hq⟩ := sec5s_chartHom_factor_S (ChartHom.comp d a₀)
          refine ⟨_, d.geom ≫ a₀.geom, .ch q, hd, ?_⟩
          exact (congrArg ResHom.ch hq).symm.trans (by
            have hg := sec5s_chartHom_comp_geom d a₀
            exact congrArg (fun x ↦ ResHom.ch q ≫ (sliceAt (sTotal F u) k).map x) hg)
    · intro w V Sv hSv Q a
      dsimp only [sliceAt, fTotal, Functor.comp_obj, Functor.prod'_obj, Functor.id_obj,
        Functor.const_obj_obj, unop_op] at a
      cases a with
      | ch a₀ =>
        refine sec5s_isSheafFor_ch_pullback P u (hch u).1 (hch u).2.1 (hch u).2.2.1 (hch u).2.2.2
          ((Scheme.AffineEtale.topology _).pullback_stable a₀.geom hSv) (fun d ↦ ⟨?_, ?_⟩)
        · rintro ⟨W, v, c, hw, heq⟩
          cases c with
          | ch c₀ =>
            have hg : d.geom ≫ a₀.geom = c₀.geom ≫ v :=
              (sec5s_chartHom_comp_geom d a₀).symm.trans
                ((congrArg sec5s_ch_geom heq).trans
                  (sec5s_chartHom_comp_geom c₀ (.FF v (𝟙 w))))
            exact Eq.mpr (congrArg (fun x ↦ Sv.arrows x) hg) (Sv.downward_closed hw _)
        · intro hd
          obtain ⟨q, hq⟩ := sec5s_chartHom_factor_F (ChartHom.comp d a₀)
          refine ⟨_, d.geom ≫ a₀.geom, .ch q, hd, ?_⟩
          exact (congrArg ResHom.ch hq).symm.trans (by
            have hg := sec5s_chartHom_comp_geom d a₀
            exact congrArg (fun x ↦ ResHom.ch q ≫ (sliceAt (fTotal F u) w).map x) hg)
  intro Q R hR
  have := hle _ hR Q (𝟙 Q)
  rwa [Sieve.pullback_id] at this

end Sec5sSiteHelpers

/-- Paper: Complete Definition A.5.8.9, p. 551 ("the inverse image of a sheaf is its geometric restriction at
each index, made constant in the simplex or sequence component"). The projection is continuous. -/
theorem resProj_isContinuous (F : ResolutionCover f) :
    (resProj F).IsContinuous (resTopology F) (EtaleSite.thickening f 0).smallEtaleTopology := by
  refine ⟨fun G ↦ sec5s_isSheaf_of_slices _
    (fun n ↦ (isSheaf_iff_isSheaf_of_type _ _).1 G.2) (fun u ↦ ?_)⟩
  have := sec5s_chartGeom_isContinuous (F.chart u)
  have hsh : Presieve.IsSheaf (Scheme.AffineEtale.topology _)
      ((chartGeom (F.chart u)).op ⋙ G.obj) :=
    Functor.op_comp_isSheaf_of_types (chartGeom (F.chart u)) _ _ G
  exact ⟨fun _ ↦ hsh, fun _ ↦ hsh, fun _ ↦ hsh, fun _ ↦ hsh⟩

/-- Paper: Complete Proposition A.5.8.13, p. 553, proof ("the restrictions ... preserve injectives"). The
projection is cocontinuous (the coverings are geometric), so its direct image is the sheaf right
Kan extension. -/
theorem resProj_isCocontinuous (F : ResolutionCover f) :
    (resProj F).IsCocontinuous (resTopology F) (EtaleSite.thickening f 0).smallEtaleTopology := by
  refine ⟨fun {P} {Sx} hSx ↦ ?_⟩
  cases P with
  | G V n =>
    have hgen : Sx.functorPushforward (sliceAt (gTotal F) n) ∈ resTopology F _ :=
      (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ hJ.1 n V Sx hSx
    refine (resTopology F).superset_covering ?_ hgen
    rintro Q a ⟨W, w, b, hw, rfl⟩
    have e := (resProj F).map_comp b ((sliceAt (gTotal F) n).map w)
    exact Eq.mpr (congrArg (fun x ↦ Sx.arrows x) e) (Sx.downward_closed hw _)
  | ch u Q₀ =>
    rcases Q₀ with ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w₀⟩
    · have hSv : Sx.functorPullback (chartGeom (F.chart u)) ∈ Scheme.AffineEtale.topology _ V :=
        sec5s_chartGeom_cover_lift (F.chart u) V Sx hSx
      have hgen : (Sx.functorPullback (chartGeom (F.chart u))).functorPushforward
          (sliceAt (bTotal F u) n) ∈ resTopology F _ :=
        (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ (hJ.2 u).1 n V _ hSv
      refine (resTopology F).superset_covering ?_ hgen
      rintro Q a ⟨W, w, b, hw, rfl⟩
      have e := (resProj F).map_comp b ((sliceAt (bTotal F u) n).map w)
      exact Eq.mpr (congrArg (fun x ↦ Sx.arrows x) e) (Sx.downward_closed hw _)
    · have hSv : Sx.functorPullback (chartGeom (F.chart u)) ∈ Scheme.AffineEtale.topology _ V :=
        sec5s_chartGeom_cover_lift (F.chart u) V Sx hSx
      have hgen : (Sx.functorPullback (chartGeom (F.chart u))).functorPushforward
          (sliceAt (cTotal F u) n) ∈ resTopology F _ :=
        (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ (hJ.2 u).2.1 n V _ hSv
      refine (resTopology F).superset_covering ?_ hgen
      rintro Q a ⟨W, w, b, hw, rfl⟩
      have e := (resProj F).map_comp b ((sliceAt (cTotal F u) n).map w)
      exact Eq.mpr (congrArg (fun x ↦ Sx.arrows x) e) (Sx.downward_closed hw _)
    · have hSv : Sx.functorPullback (chartGeom (F.chart u)) ∈ Scheme.AffineEtale.topology _ V :=
        sec5s_chartGeom_cover_lift (F.chart u) V Sx hSx
      have hgen : (Sx.functorPullback (chartGeom (F.chart u))).functorPushforward
          (sliceAt (sTotal F u) k) ∈ resTopology F _ :=
        (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ (hJ.2 u).2.2.1 k V _ hSv
      refine (resTopology F).superset_covering ?_ hgen
      rintro Q a ⟨W, w, b, hw, rfl⟩
      have e := (resProj F).map_comp b ((sliceAt (sTotal F u) k).map w)
      exact Eq.mpr (congrArg (fun x ↦ Sx.arrows x) e) (Sx.downward_closed hw _)
    · have hSv : Sx.functorPullback (chartGeom (F.chart u)) ∈ Scheme.AffineEtale.topology _ V :=
        sec5s_chartGeom_cover_lift (F.chart u) V Sx hSx
      have hgen : (Sx.functorPullback (chartGeom (F.chart u))).functorPushforward
          (sliceAt (fTotal F u) w₀) ∈ resTopology F _ :=
        (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ (hJ.2 u).2.2.2 w₀ V _ hSv
      refine (resTopology F).superset_covering ?_ hgen
      rintro Q a ⟨W, w, b, hw, rfl⟩
      have e := (resProj F).map_comp b ((sliceAt (fTotal F u) w₀).map w)
      exact Eq.mpr (congrArg (fun x ↦ Sx.arrows x) e) (Sx.downward_closed hw _)

/-- Paper: Complete Proposition A.5.8.13, p. 553. The right Kan extensions defining `π_*` exist. -/
theorem resProj_hasRan (F : ResolutionCover f) (P : (ResObj F)ᵒᵖ ⥤ ModuleCat.{1} ShU) :
    (resProj F).op.HasPointwiseRightKanExtension P := by
  infer_instance

/-- Paper: Complete Definition A.5.8.9, p. 551. The inverse image `π⁻¹` on sheaves of `A`-modules. -/
@[expose] def resInverse (F : ResolutionCover f) :
    Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU) ⥤
      Sheaf (resTopology F) (ModuleCat.{1} ShU) :=
  letI := resProj_isContinuous F
  (resProj F).sheafPushforwardContinuous (ModuleCat.{1} ShU) (resTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Definition A.5.8.9, p. 551. The inverse image has value `G(V)` at every object over `V`. -/
theorem resInverse_obj_val (F : ResolutionCover f)
    (G : Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) (P : ResObj F) :
    ((resInverse F).obj G).obj.obj (op P) = G.obj.obj (op P.proj) :=
  rfl

/-- Paper: Complete Proposition A.5.8.13, p. 553. The direct image `π_*` on sheaves of `A`-modules. -/
@[expose] def resDirect (F : ResolutionCover f) :
    Sheaf (resTopology F) (ModuleCat.{1} ShU) ⥤
      Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU) :=
  letI := resProj_isCocontinuous F
  letI := resProj_hasRan F
  (resProj F).sheafPushforwardCocontinuous (ModuleCat.{1} ShU) (resTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Proposition A.5.8.13, p. 553. The adjunction `π⁻¹ ⊣ π_*`. -/
@[expose] def resAdjunction (F : ResolutionCover f) : resInverse F ⊣ resDirect F :=
  letI := resProj_isContinuous F
  letI := resProj_isCocontinuous F
  letI := resProj_hasRan F
  (resProj F).sheafAdjunctionCocontinuous (ModuleCat.{1} ShU) (resTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Proposition A.5.8.13, p. 553. The direct image `π_*` is additive (a right adjoint). -/
theorem resDirect_additive (F : ResolutionCover f) : (resDirect F).Additive := by
  have : (resDirect F).IsRightAdjoint := (resAdjunction F).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

end Projection

/-! ### The values at the indices `S_U` -/

section ConstantValues

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Definition A.5.8.11, p. 552, display (ADI 5.8.9), value `V_{U,m,N}` at `S_U`, for all
precisions: the restriction `ι_U^* M_{−;m,N}` of an `A`-linear structure `H` to the constant-index
sequences, as semicosimplicial presheaves on the affine étale site of `U₀`. -/
@[expose] def constPre (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    Precisionᵒᵖ ⥤ DeltaInj ⥤ (fibreSpec c.R).AffineEtaleᵒᵖ ⥤ ModuleCat.{1} ShU :=
  H ⋙ curryWords _ _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (constWords c.D.star)

/-- Paper: Complete Definition A.5.8.11, p. 552. The values `V_{U,m,N}` as semicosimplicial sheaves (the terms
are sheaves; sheafification is the identity on them). -/
@[expose] def constSh (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU)) :
    Precisionᵒᵖ ⥤ DeltaInj ⥤ Sheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU) :=
  constPre c H ⋙ (Functor.whiskeringRight _ _ _).obj
    (presheafToSheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU))

/-- Paper: Complete Definition A.5.8.11, p. 552. The height index `(m, N) ↦ m − 1` of the towers (tower index
`n ↔ m = n + 1`). -/
@[expose] def precM : Precisionᵒᵖ ⥤ ℕᵒᵖ :=
  (Monotone.functor (f := fun p : Precision ↦ p.m - 1)
    (fun _ _ hpq ↦ Nat.sub_le_sub_right (Precision.le_of_hom (homOfLE hpq)).1 1)).op

/-- Paper: Complete Definition A.5.8.11, p. 552. A precision `(m, N)` lies below `(m − 1 + 1, N)` (they are
equal, `m ≥ 1`). -/
theorem le_precM_succ (p : Precision) :
    p ≤ Precision.mk ⟨p.m - 1 + 1, Nat.succ_pos _⟩ ⟨p.N, p.2.pos⟩ :=
  Prod.mk_le_mk.2 ⟨Nat.le_of_eq (Nat.sub_add_cancel p.1.pos).symm, le_rfl⟩

/-- Paper: Complete Definition A.5.8.11, p. 552, ADI TeX lines 4976–4986 ("the counit `j^*Γ(L_{U,m}) → V_{U,m}`
followed by the quotient to factorial precision `N`"). The projection `V_{U,m} → V_{U,m,N}` from the
limit over the factorial precision, at the precision `p = (m, N)`. -/
@[expose] def constProj (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (p : Precision) :
    (towerSheaf c H).obj (shiftPos.obj (precM.obj (op p))) ⟶ (constSh c H).obj (op p) :=
  ((curryWords _ _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (constWords c.D.star) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (presheafToSheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU))).map
    (limit.π ((Functor.curry.obj (precPair ⋙ H)).obj (shiftPos.obj (precM.obj (op p))))
        (op ⟨p.N, p.2.pos⟩) ≫ H.map (homOfLE (le_precM_succ p)).op))

end ConstantValues

/-! ### The resolution data -/

section Data

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: ADI Definitions 5.8.5–5.8.7 and 5.8.11, pp. 71–73. The resolution data for a family `F` of
selected charts and a model `M` of `𝒦_X`:
* the tower `C_m` of Definition 5.8.5 (a killed tower representing `𝒦_X ⊗^L_A A_m`) and, on each
  chart, the `A`-linear sequence sheaves, the equivalence `e_U : {L_{U,m}} ≃ {C_m|_{U₀}}` of killed
  towers supplied by Lemma 5.8.4, and a killed roof `C_m|_{U₀} → I_{U,m} ← L_{U,m}` of towers
  representing that same `e_U` (Lemma 5.8.6: `Q(b) = e_U ≫ Q(a)`);
* towers of Dold–Kan denormalizations `Γ(C_m)`, `Γ(I_{U,m})`, `Γ(L_{U,m})` with chosen
  normalizations (`IsNormalization`), where `Γ(L_{U,m})` is the right Kan extension `j_*V_{U,m}` with
  counit `α` and `ι ≫ Alt(α) = 1` (Lemma 5.8.8);
* the maps `Γ(a) : Γ(C_m)|_{U₀} → Γ(I_{U,m})` and `Γ(b) : Γ(L_{U,m}) → Γ(I_{U,m})`, characterized
  degreewise on normalized cochains as the denormalizations of the roof arrows. -/
structure ResolutionData (F : ResolutionCover f) (M : GlobalModel f) where
  /-- The tower `C_m` on `(X₀)_ét`. -/
  C : ℕᵒᵖ ⥤ CochainComplex
    (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ
  /-- It is killed and represents `𝒦_X ⊗^L_A A_m` over the varying coefficients. -/
  hC : RepresentsRed (EtaleSite.thickening f 0).smallEtaleTopology ((hatCx _).obj M.I) C
  /-- The `A`-linear sequence sheaves on each chart. -/
  H : ∀ u, Precisionᵒᵖ ⥤ (((fibreSpec (F.chart u).R).AffineEtale × (Word (F.I u))ᵒᵖ)ᵒᵖ ⥤
    ModuleCat.{1} ShU)
  /-- They lift the sequence sheaves `M_{−;m,N}`. -/
  hH : ∀ u, IsHatLift (F.chart u) (H u)
  /-- The roofs (5.8.6). -/
  roof : ∀ u, TowerRoof (F.chart u) (H u) C
  /-- The towers `L_{U,m}` are killed. -/
  hl : ∀ u, IsKilledTower (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))
    (locTower (F.chart u) (H u))
  /-- The towers `C_m|_{U₀}` are killed. -/
  ha : ∀ u, IsKilledTower (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))
    ((C ⋙ (letI := chartRestrict_additive (F.chart u)
      (chartRestrict (F.chart u)).mapHomologicalComplex _)) ⋙
        ComplexShape.embeddingUpNat.extendFunctor _)
  /-- The equivalences `e_U : {L_{U,m}} ≃ {C_m|_{U₀}}` of Lemma 5.8.4, in the localization of killed
  towers (fixed before the roofs; the roofs are chosen to represent them). -/
  e : ∀ u, (killedQis (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))).Q.obj
      ⟨locTower (F.chart u) (H u), hl u⟩ ≅
    (killedQis (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))).Q.obj ⟨_, ha u⟩
  /-- The middle towers `I_{U,m}` (extended by zero) are killed. -/
  hi : ∀ u, IsKilledTower (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))
    ((roof u).I ⋙ ComplexShape.embeddingUpNat.extendFunctor _)
  /-- Each roof represents `e_U`: `Q(b) = e_U ≫ Q(a)` (Lemma 5.8.6). -/
  he : ∀ u, (killedQis (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))).Q.map
      (Y := ⟨(roof u).I ⋙ ComplexShape.embeddingUpNat.extendFunctor _, hi u⟩)
      (ObjectProperty.homMk (Functor.whiskerRight (roof u).b
        (ComplexShape.embeddingUpNat.extendFunctor _))) =
    (e u).hom ≫ (killedQis (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R))).Q.map
      (ObjectProperty.homMk (Functor.whiskerRight (roof u).a
        (ComplexShape.embeddingUpNat.extendFunctor _)))
  /-- The tower `Γ(C_m)`. -/
  EG : ℕᵒᵖ ⥤ CosimplicialObject
    (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU))
  /-- Its normalizations `C_m ≅ N Γ(C_m)`. -/
  ιG : C ⟶ EG ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor
  /-- They are normalizations. -/
  nG : ∀ n, IsNormalization (EG.obj n) (ιG.app n)
  /-- The towers `Γ(I_{U,m})`. -/
  EB : ∀ u, ℕᵒᵖ ⥤ CosimplicialObject
    (Sheaf (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)) (ModuleCat.{1} ShU))
  /-- Their normalizations. -/
  ιB : ∀ u, (roof u).I ⟶ EB u ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor
  /-- They are normalizations. -/
  nB : ∀ u n, IsNormalization ((EB u).obj n) ((ιB u).app n)
  /-- The towers `Γ(L_{U,m}) = j_*V_{U,m}`. -/
  EC : ∀ u, ℕᵒᵖ ⥤ CosimplicialObject
    (Sheaf (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)) (ModuleCat.{1} ShU))
  /-- The counits `j^*Γ(L_{U,m}) → V_{U,m}`. -/
  αC : ∀ u, EC u ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⟶
    shiftPos ⋙ towerSheaf (F.chart u) (H u)
  /-- They are right Kan extensions along `j`. -/
  rkeC : ∀ u n, ((EC u).obj n).IsRightKanExtension ((αC u).app n)
  /-- The normalizations `L_{U,m} ≅ N Γ(L_{U,m})`. -/
  ιC : ∀ u, locTowerNat (F.chart u) (H u) ⟶
    EC u ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor
  /-- They are normalizations, split by the counit. -/
  nC : ∀ u n, IsNormalization ((EC u).obj n) ((ιC u).app n) ∧
    (ιC u).app n ≫ semiAltMap ((αC u).app n) = 𝟙 _
  /-- The maps `Γ(a) : Γ(C_m)|_{U₀} → Γ(I_{U,m})`. -/
  Φ : ∀ u, EG ⋙ (Functor.whiskeringRight _ _ _).obj (chartRestrict (F.chart u)) ⟶ EB u
  /-- `Γ(a)` induces `a` on normalized cochains. -/
  hΦ : ∀ u n k, (chartRestrict (F.chart u)).map ((ιG.app n).f k) ≫
      ((Φ u).app n).app (SimplexCategory.mk k) = (((roof u).a.app n).f k) ≫ ((ιB u).app n).f k
  /-- The maps `Γ(b) : Γ(L_{U,m}) → Γ(I_{U,m})`. -/
  Ψ : ∀ u, EC u ⟶ EB u
  /-- `Γ(b)` induces `b` on normalized cochains. -/
  hΨ : ∀ u n k, ((ιC u).app n).f k ≫ ((Ψ u).app n).app (SimplexCategory.mk k) =
      ((roof u).b.app n).f k ≫ ((ιB u).app n).f k

section Sec5sDataHelpers

private theorem sec5s_denormTower.{v, u} {C : Type u} [Category.{v} C] [Abelian C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℕ) :
    ∃ (E : ℕᵒᵖ ⥤ CosimplicialObject C)
      (ι : T ⟶ E ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor),
      ∀ n, IsNormalization (E.obj n) (ι.app n) := by
  let ex (n : ℕᵒᵖ) := (exists_normalization (T.obj n)).1
  let Eobj (n : ℕᵒᵖ) : CosimplicialObject C := (ex n).choose
  let ιapp (n : ℕᵒᵖ) : T.obj n ⟶ semiAlt (deltaJ ⋙ Eobj n) := (ex n).choose_spec.choose
  have hnorm (n : ℕᵒᵖ) : IsNormalization (Eobj n) (ιapp n) := (ex n).choose_spec.choose_spec
  let lift {n m : ℕᵒᵖ} (g : n ⟶ m) :=
    (exists_normalization (T.obj n)).2 (T.map g) (Eobj n) (ιapp n) (Eobj m) (ιapp m)
      (hnorm n) (hnorm m)
  let E : ℕᵒᵖ ⥤ CosimplicialObject C :=
    { obj := Eobj
      map := fun g ↦ (lift g).choose
      map_id := fun n ↦ by
        refine ((lift (𝟙 n)).choose_spec.2 (𝟙 (Eobj n)) ?_).symm
        dsimp only
        rw [Functor.whiskerLeft_id', T.map_id, Category.id_comp]
        exact Category.comp_id _
      map_comp := fun {n m k} g g' ↦ by
        refine ((lift (g ≫ g')).choose_spec.2 ((lift g).choose ≫ (lift g').choose) ?_).symm
        dsimp only
        have hcomp : semiAltMap (Functor.whiskerLeft deltaJ ((lift g).choose ≫ (lift g').choose)) =
            semiAltMap (Functor.whiskerLeft deltaJ (lift g).choose) ≫
              semiAltMap (Functor.whiskerLeft deltaJ (lift g').choose) := rfl
        rw [hcomp, ← Category.assoc, (lift g).choose_spec.1, Category.assoc,
          (lift g').choose_spec.1, ← Category.assoc, ← T.map_comp] }
  let ι : T ⟶ E ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor :=
    { app := ιapp
      naturality := fun _ _ g ↦ ((lift g).choose_spec.1).symm }
  exact ⟨E, ι, hnorm⟩

private theorem sec5s_denormMap.{v, u} {C : Type u} [Category.{v} C] [Abelian C]
    {T T' : ℕᵒᵖ ⥤ CochainComplex C ℕ} (φ : T ⟶ T')
    (E E' : ℕᵒᵖ ⥤ CosimplicialObject C)
    (ι : T ⟶ E ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor)
    (ι' : T' ⟶ E' ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor)
    (hE : ∀ n, IsNormalization (E.obj n) (ι.app n))
    (hE' : ∀ n, IsNormalization (E'.obj n) (ι'.app n)) :
    ∃ Φ : E ⟶ E', ∀ n k,
      (ι.app n).f k ≫ (Φ.app n).app (SimplexCategory.mk k) = (φ.app n).f k ≫ (ι'.app n).f k := by
  let ιa (r : ℕᵒᵖ) : T.obj r ⟶ semiAlt (deltaJ ⋙ E.obj r) := ι.app r
  let ι'a (r : ℕᵒᵖ) : T'.obj r ⟶ semiAlt (deltaJ ⋙ E'.obj r) := ι'.app r
  let lift (n : ℕᵒᵖ) :=
    (exists_normalization (T.obj n)).2 (φ.app n) (E.obj n) (ιa n) (E'.obj n) (ι'a n)
      (hE n) (hE' n)
  let Φ : E ⟶ E' :=
    { app := fun n ↦ (lift n).choose
      naturality := fun {n m} g ↦ by
        obtain ⟨_, -, huniq⟩ := (exists_normalization (T.obj n)).2 (T.map g ≫ φ.app m)
          (E.obj n) (ιa n) (E'.obj m) (ι'a m) (hE n) (hE' m)
        have hιg : T.map g ≫ ιa m =
            ιa n ≫ semiAltMap (Functor.whiskerLeft deltaJ (E.map g)) := ι.naturality g
        have hι'g : T'.map g ≫ ι'a m =
            ι'a n ≫ semiAltMap (Functor.whiskerLeft deltaJ (E'.map g)) := ι'.naturality g
        have h1 : ιa n ≫
            semiAltMap (Functor.whiskerLeft deltaJ (E.map g ≫ (lift m).choose)) =
            (T.map g ≫ φ.app m) ≫ ι'a m := by
          have hc : semiAltMap (Functor.whiskerLeft deltaJ (E.map g ≫ (lift m).choose)) =
              semiAltMap (Functor.whiskerLeft deltaJ (E.map g)) ≫
                semiAltMap (Functor.whiskerLeft deltaJ (lift m).choose) := rfl
          rw [hc]
          calc ιa n ≫
                (semiAltMap (Functor.whiskerLeft deltaJ (E.map g)) ≫
                  semiAltMap (Functor.whiskerLeft deltaJ (lift m).choose))
              = (ιa n ≫ semiAltMap (Functor.whiskerLeft deltaJ (E.map g))) ≫
                  semiAltMap (Functor.whiskerLeft deltaJ (lift m).choose) :=
                (Category.assoc _ _ _).symm
            _ = (T.map g ≫ ιa m) ≫ semiAltMap (Functor.whiskerLeft deltaJ (lift m).choose) := by
                rw [hιg]
            _ = T.map g ≫ (ιa m ≫ semiAltMap (Functor.whiskerLeft deltaJ (lift m).choose)) :=
                Category.assoc _ _ _
            _ = T.map g ≫ φ.app m ≫ ι'a m := by rw [(lift m).choose_spec.1]
            _ = (T.map g ≫ φ.app m) ≫ ι'a m := (Category.assoc _ _ _).symm
        have h2 : ιa n ≫
            semiAltMap (Functor.whiskerLeft deltaJ ((lift n).choose ≫ E'.map g)) =
            (T.map g ≫ φ.app m) ≫ ι'a m := by
          have hc : semiAltMap (Functor.whiskerLeft deltaJ ((lift n).choose ≫ E'.map g)) =
              semiAltMap (Functor.whiskerLeft deltaJ (lift n).choose) ≫
                semiAltMap (Functor.whiskerLeft deltaJ (E'.map g)) := rfl
          rw [hc]
          calc ιa n ≫
                (semiAltMap (Functor.whiskerLeft deltaJ (lift n).choose) ≫
                  semiAltMap (Functor.whiskerLeft deltaJ (E'.map g)))
              = (ιa n ≫ semiAltMap (Functor.whiskerLeft deltaJ (lift n).choose)) ≫
                  semiAltMap (Functor.whiskerLeft deltaJ (E'.map g)) :=
                (Category.assoc _ _ _).symm
            _ = (φ.app n ≫ ι'a n) ≫ semiAltMap (Functor.whiskerLeft deltaJ (E'.map g)) := by
                rw [(lift n).choose_spec.1]
            _ = φ.app n ≫ (ι'a n ≫ semiAltMap (Functor.whiskerLeft deltaJ (E'.map g))) :=
                Category.assoc _ _ _
            _ = φ.app n ≫ (T'.map g ≫ ι'a m) := by rw [← hι'g]
            _ = (φ.app n ≫ T'.map g) ≫ ι'a m := (Category.assoc _ _ _).symm
            _ = (T.map g ≫ φ.app m) ≫ ι'a m := by rw [φ.naturality g]
        exact (huniq _ h1).trans (huniq _ h2).symm }
  exact ⟨Φ, fun n k ↦ congrArg (fun η : T.obj n ⟶ _ ↦ η.f k) (lift n).choose_spec.1⟩

private theorem sec5s_ranJTower.{v, u} {C : Type u} [Category.{v} C] [Abelian C]
    (V : ℕᵒᵖ ⥤ DeltaInj ⥤ C) :
    ∃ (EC : ℕᵒᵖ ⥤ CosimplicialObject C)
      (αC : EC ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⟶ V)
      (ιC : V ⋙ semiAltFunctor ⟶
        EC ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor),
      (∀ n, (EC.obj n).IsRightKanExtension (αC.app n)) ∧
      ∀ n, IsNormalization (EC.obj n) (ιC.app n) ∧ ιC.app n ≫ semiAltMap (αC.app n) = 𝟙 _ := by
  let ex (n : ℕᵒᵖ) := ranJ_exists (V.obj n)
  let Eobj (n : ℕᵒᵖ) : CosimplicialObject C := (ex n).choose
  let αapp (n : ℕᵒᵖ) : deltaJ ⋙ Eobj n ⟶ V.obj n := (ex n).choose_spec.choose
  have hrke (n : ℕᵒᵖ) : (Eobj n).IsRightKanExtension (αapp n) := (ex n).choose_spec.choose_spec
  let EC : ℕᵒᵖ ⥤ CosimplicialObject C :=
    { obj := Eobj
      map := fun {n m} g ↦
        have := hrke m
        (Eobj m).liftOfIsRightKanExtension (αapp m) (Eobj n) (αapp n ≫ V.map g)
      map_id := fun n ↦ by
        have := hrke n
        refine (Eobj n).hom_ext_of_isRightKanExtension (αapp n) _ _ ?_
        rw [Functor.liftOfIsRightKanExtension_fac, V.map_id, Category.comp_id,
          Functor.whiskerLeft_id', Category.id_comp]
      map_comp := fun {n m k} g g' ↦ by
        have := hrke m
        have := hrke k
        refine (Eobj k).hom_ext_of_isRightKanExtension (αapp k) _ _ ?_
        rw [Functor.liftOfIsRightKanExtension_fac, Functor.whiskerLeft_comp, Category.assoc,
          Functor.liftOfIsRightKanExtension_fac, ← Category.assoc,
          Functor.liftOfIsRightKanExtension_fac, Category.assoc, V.map_comp] }
  let αC : EC ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⟶ V :=
    { app := αapp
      naturality := fun {n m} g ↦ by
        have := hrke m
        exact (Eobj m).liftOfIsRightKanExtension_fac (αapp m) (Eobj n) (αapp n ≫ V.map g) }
  let exι (n : ℕᵒᵖ) :=
    have := hrke n
    ranJ_normalized (V.obj n) (Eobj n) (αapp n)
  let ιapp (n : ℕᵒᵖ) : semiAlt (V.obj n) ⟶ semiAlt (deltaJ ⋙ Eobj n) := (exι n).choose
  have hι (n : ℕᵒᵖ) : IsNormalization (Eobj n) (ιapp n) ∧ ιapp n ≫ semiAltMap (αapp n) = 𝟙 _ :=
    (exι n).choose_spec
  let ιC : V ⋙ semiAltFunctor ⟶
      EC ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor :=
    { app := ιapp
      naturality := fun {n m} g ↦ by
        ext k : 1
        let ιf (r : ℕᵒᵖ) (j : ℕ) : (V.obj r).obj (DeltaInj.mk j) ⟶
            (Eobj r).obj (SimplexCategory.mk j) := (ιapp r).f j
        let αf (r : ℕᵒᵖ) (j : ℕ) : (Eobj r).obj (SimplexCategory.mk j) ⟶
            (V.obj r).obj (DeltaInj.mk j) := (αapp r).app (DeltaInj.mk j)
        have hfac : ∀ j : ℕ, (EC.map g).app (SimplexCategory.mk j) ≫ αf m j =
            αf n j ≫ (V.map g).app (DeltaInj.mk j) := fun j ↦
          congrArg (fun η : deltaJ ⋙ Eobj n ⟶ V.obj m ↦ η.app (DeltaInj.mk j)) (αC.naturality g)
        have hsp : ∀ (r : ℕᵒᵖ) (j : ℕ), ιf r j ≫ αf r j = 𝟙 _ := fun r j ↦
          congrArg (fun η : semiAlt (V.obj r) ⟶ semiAlt (V.obj r) ↦ η.f j) (hι r).2
        cases k with
        | zero =>
          have : IsIso (ιf m 0) := (hι m).1.1
          have hinv : αf m 0 ≫ ιf m 0 = 𝟙 _ := by
            have heq : αf m 0 = inv (ιf m 0) := (IsIso.inv_eq_of_hom_inv_id (hsp m 0)).symm
            rw [heq, IsIso.inv_hom_id]
          show (V.map g).app (DeltaInj.mk 0) ≫ ιf m 0 =
            ιf n 0 ≫ (EC.map g).app (SimplexCategory.mk 0)
          calc (V.map g).app (DeltaInj.mk 0) ≫ ιf m 0
              = 𝟙 _ ≫ (V.map g).app (DeltaInj.mk 0) ≫ ιf m 0 := (Category.id_comp _).symm
            _ = (ιf n 0 ≫ αf n 0) ≫ (V.map g).app (DeltaInj.mk 0) ≫ ιf m 0 := by rw [hsp n 0]
            _ = ιf n 0 ≫ (αf n 0 ≫ (V.map g).app (DeltaInj.mk 0)) ≫ ιf m 0 := by
                rw [Category.assoc, Category.assoc]
            _ = ιf n 0 ≫ ((EC.map g).app (SimplexCategory.mk 0) ≫ αf m 0) ≫ ιf m 0 := by
                rw [← hfac 0]
            _ = ιf n 0 ≫ (EC.map g).app (SimplexCategory.mk 0) ≫ (αf m 0 ≫ ιf m 0) := by
                rw [Category.assoc]
            _ = ιf n 0 ≫ (EC.map g).app (SimplexCategory.mk 0) := by
                rw [hinv, Category.comp_id]
        | succ j =>
          show (V.map g).app (DeltaInj.mk (j + 1)) ≫ ιf m (j + 1) =
            ιf n (j + 1) ≫ (EC.map g).app (SimplexCategory.mk (j + 1))
          have hkill : ∀ i : Fin (j + 1),
              (ιf n (j + 1) ≫ (EC.map g).app (SimplexCategory.mk (j + 1))) ≫ (Eobj m).σ i = 0 :=
            fun i ↦ by
              rw [Category.assoc]
              have hnat : (EC.map g).app (SimplexCategory.mk (j + 1)) ≫ (Eobj m).σ i =
                  (Eobj n).σ i ≫ (EC.map g).app (SimplexCategory.mk j) :=
                ((EC.map g).naturality (SimplexCategory.σ i)).symm
              rw [hnat, ← Category.assoc]
              have h0 : ιf n (j + 1) ≫ (Eobj n).σ i = 0 := ((hι n).1.2 j).1 i
              rw [h0, Limits.zero_comp]
          obtain ⟨h, hh, -⟩ := ((hι m).1.2 j).2 _ _ hkill
          let h' : (V.obj n).obj (DeltaInj.mk (j + 1)) ⟶ (V.obj m).obj (DeltaInj.mk (j + 1)) := h
          have hh' : h' ≫ ιf m (j + 1) =
              ιf n (j + 1) ≫ (EC.map g).app (SimplexCategory.mk (j + 1)) := hh
          have hEq : h' = (V.map g).app (DeltaInj.mk (j + 1)) := by
            calc h' = h' ≫ 𝟙 _ := (Category.comp_id h').symm
              _ = h' ≫ (ιf m (j + 1) ≫ αf m (j + 1)) := by rw [hsp m (j + 1)]
              _ = (h' ≫ ιf m (j + 1)) ≫ αf m (j + 1) := (Category.assoc _ _ _).symm
              _ = ιf n (j + 1) ≫ ((EC.map g).app (SimplexCategory.mk (j + 1)) ≫ αf m (j + 1)) := by
                  rw [hh', Category.assoc]
              _ = ιf n (j + 1) ≫ (αf n (j + 1) ≫ (V.map g).app (DeltaInj.mk (j + 1))) := by
                  rw [hfac (j + 1)]
              _ = (ιf n (j + 1) ≫ αf n (j + 1)) ≫ (V.map g).app (DeltaInj.mk (j + 1)) :=
                  (Category.assoc _ _ _).symm
              _ = (V.map g).app (DeltaInj.mk (j + 1)) := by rw [hsp n (j + 1), Category.id_comp]
          rw [← hEq]
          exact hh' }
  exact ⟨EC, αC, ιC, hrke, hι⟩

private theorem sec5s_chartRestrict_preservesFiniteLimits {I : Type 1} (c : FlagChart f I) :
    PreservesFiniteLimits (chartRestrict c) := by
  have := chartRestrict_isContinuous c
  constructor
  intro K _ _
  have : PreservesLimitsOfShape K
      (chartRestrict c ⋙ sheafToPresheaf (Scheme.AffineEtale.topology (fibreSpec c.R))
        (ModuleCat.{1} ShU)) :=
    preservesLimitsOfShape_of_natIso
      ((Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice).sheafPushforwardContinuousCompSheafToPresheafIso
        (ModuleCat.{1} ShU) (Scheme.AffineEtale.topology (fibreSpec c.R))
        (EtaleSite.thickening f 0).smallEtaleTopology).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (chartRestrict c)
    (sheafToPresheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU))

private theorem sec5s_chartRestrict_semiAltD {I : Type 1} (c : FlagChart f I)
    (V : DeltaInj ⥤ Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU))
    (n : ℕ) :
    (chartRestrict c).map (semiAltD V n) = semiAltD (V ⋙ chartRestrict c) n := by
  have := chartRestrict_additive c
  let fa (a : Fin (n + 2)) : V.obj (DeltaInj.mk n) ⟶ V.obj (DeltaInj.mk (n + 1)) :=
    V.map (faceHom (fun _ ↦ ()) a)
  change (chartRestrict c).map (∑ a : Fin (n + 2), ((-1 : ℤ) ^ (a : ℕ)) • fa a) =
    ∑ a : Fin (n + 2), ((-1 : ℤ) ^ (a : ℕ)) • (chartRestrict c).map (fa a)
  rw [Functor.map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Functor.map_zsmul (chartRestrict c)

private def sec5s_chartRestrict_normHom {I : Type 1} (c : FlagChart f I)
    {L : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ}
    {E : CosimplicialObject
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU))}
    (ι : L ⟶ semiAlt (deltaJ ⋙ E)) :
    (letI := chartRestrict_additive c; ((chartRestrict c).mapHomologicalComplex _).obj L) ⟶
      semiAlt (deltaJ ⋙ (E ⋙ chartRestrict c)) where
  f k := (chartRestrict c).map (ι.f k)
  comm' i j hij := by
    have := chartRestrict_additive c
    change i + 1 = j at hij
    subst hij
    have hcomm := congrArg (chartRestrict c).map (ι.comm i (i + 1))
    rw [(chartRestrict c).map_comp, (chartRestrict c).map_comp] at hcomm
    have hd : (chartRestrict c).map ((semiAlt (deltaJ ⋙ E)).d i (i + 1)) =
        (semiAlt (deltaJ ⋙ (E ⋙ chartRestrict c))).d i (i + 1) := by
      dsimp only [semiAlt]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      exact sec5s_chartRestrict_semiAltD c (deltaJ ⋙ E) i
    exact (congrArg ((chartRestrict c).map (ι.f i) ≫ ·) hd.symm).trans hcomm

private theorem sec5s_chartRestrict_isNormalization {I : Type 1} (c : FlagChart f I)
    {L : CochainComplex
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)) ℕ}
    {E : CosimplicialObject
      (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU))}
    {ι : L ⟶ semiAlt (deltaJ ⋙ E)} (hι : IsNormalization E ι) :
    IsNormalization (E ⋙ chartRestrict c) (sec5s_chartRestrict_normHom c ι) := by
  have := chartRestrict_additive c
  have := sec5s_chartRestrict_preservesFiniteLimits c
  constructor
  · have := hι.1
    show IsIso ((chartRestrict c).map (ι.f 0))
    infer_instance
  · intro n
    let ιn : L.X (n + 1) ⟶ E.obj (SimplexCategory.mk (n + 1)) := ι.f (n + 1)
    constructor
    · intro i
      show (chartRestrict c).map ιn ≫ (chartRestrict c).map (E.σ i) = 0
      rw [← (chartRestrict c).map_comp]
      have h0 : ιn ≫ E.σ i = 0 := (hι.2 n).1 i
      rw [h0, (chartRestrict c).map_zero]
    · let Ffin : Fin (n + 1) →
          Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU) :=
        fun _ ↦ E.obj (SimplexCategory.mk n)
      let p : E.obj (SimplexCategory.mk (n + 1)) ⟶ ∏ᶜ Ffin := Pi.lift (fun i ↦ E.σ i)
      have hp : ∀ i : Fin (n + 1), p ≫ Pi.π Ffin i = E.σ i := fun i ↦
        limit.lift_π (Fan.mk (E.obj (SimplexCategory.mk (n + 1))) (fun j : Fin (n + 1) ↦ E.σ j))
          ⟨i⟩
      have hwp : ιn ≫ p = 0 := by
        refine Pi.hom_ext _ _ fun i ↦ ?_
        rw [Category.assoc, hp i, Limits.zero_comp]
        exact (hι.2 n).1 i
      have hex : ∀ {W' : Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU)}
          (g' : W' ⟶ E.obj (SimplexCategory.mk (n + 1))), g' ≫ p = 0 →
            ∃! k : W' ⟶ L.X (n + 1), k ≫ ιn = g' := fun {W'} g' hg' ↦
        (hι.2 n).2 W' g' fun i ↦ by
          have h1 := congrArg (· ≫ Pi.π Ffin i) hg'
          rw [Category.assoc, hp i, Limits.zero_comp] at h1
          exact h1
      let hlim : IsLimit (KernelFork.ofι ιn hwp) :=
        KernelFork.IsLimit.ofι ιn hwp
          (fun g' hg' ↦ (hex g' hg').choose)
          (fun g' hg' ↦ (hex g' hg').choose_spec.1)
          (fun g' hg' m hm ↦ (hex g' hg').choose_spec.2 m hm)
      let hker := (KernelFork.ofι ιn hwp).mapIsLimit hlim (chartRestrict c)
      let hprod := isLimitOfHasProductOfPreservesLimit (chartRestrict c) Ffin
      intro Z g hg
      have hgp : g ≫ (chartRestrict c).map p = 0 := by
        refine Fan.IsLimit.hom_ext hprod _ _ fun i ↦ ?_
        show (g ≫ (chartRestrict c).map p) ≫ (chartRestrict c).map (Pi.π Ffin i) =
          0 ≫ (chartRestrict c).map (Pi.π Ffin i)
        rw [Category.assoc, ← (chartRestrict c).map_comp, hp i, Limits.zero_comp]
        exact hg i
      let l := KernelFork.IsLimit.lift' hker g hgp
      refine ⟨l.1, l.2, fun m hm ↦ ?_⟩
      exact Fork.IsLimit.hom_ext hker (hm.trans l.2.symm)

end Sec5sDataHelpers

/-- Paper: Complete Definitions A.5.8.5–A.5.8.11, pp. 550, 552. For `X` smooth over `S` resolution data exist
(Definition 5.8.5, Lemmas 5.8.4, 5.8.6 and 5.8.8, Dold–Kan). -/
theorem exists_resolutionData (_hf : Smooth f) (F : ResolutionCover f) (M : GlobalModel f) :
    Nonempty (ResolutionData F M) := by
  obtain ⟨C, hC⟩ := exists_reductionTower _hf M
  have hHex : ∀ u : F.κ, ∃ H, IsHatLift (F.chart u) H := fun u ↦ exists_hatLift _hf (F.chart u)
  let H (u : F.κ) := (hHex u).choose
  have hH (u : F.κ) : IsHatLift (F.chart u) (H u) := (hHex u).choose_spec
  have hRoof : ∀ u : F.κ, RoofClaim (F.chart u) (H u) C := fun u ↦
    simultaneousRoof _hf M (F.chart u) (H u) (hH u) C hC
  have hl (u : F.κ) := (hRoof u).choose
  have ha (u : F.κ) := (hRoof u).choose_spec.choose
  let e (u : F.κ) := (hRoof u).choose_spec.choose_spec.1.some
  have hRspec (u : F.κ) := (hRoof u).choose_spec.choose_spec.2 (e u)
  let roof (u : F.κ) := (hRspec u).choose
  have hi (u : F.κ) := (hRspec u).choose_spec.choose
  have he (u : F.κ) := (hRspec u).choose_spec.choose_spec
  obtain ⟨EG, ιG, nG⟩ := sec5s_denormTower C
  have hBex : ∀ u : F.κ, ∃ (EB : ℕᵒᵖ ⥤ CosimplicialObject _)
      (ιB : (roof u).I ⟶ EB ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor),
      ∀ n, IsNormalization (EB.obj n) (ιB.app n) := fun u ↦ sec5s_denormTower (roof u).I
  let EB (u : F.κ) := (hBex u).choose
  let ιB (u : F.κ) := (hBex u).choose_spec.choose
  have nB (u : F.κ) := (hBex u).choose_spec.choose_spec
  have hCex : ∀ u : F.κ, ∃ (EC : ℕᵒᵖ ⥤ CosimplicialObject _)
      (αC : EC ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⟶
        shiftPos ⋙ towerSheaf (F.chart u) (H u))
      (ιC : locTowerNat (F.chart u) (H u) ⟶
        EC ⋙ (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor),
      (∀ n, (EC.obj n).IsRightKanExtension (αC.app n)) ∧
      ∀ n, IsNormalization (EC.obj n) (ιC.app n) ∧ ιC.app n ≫ semiAltMap (αC.app n) = 𝟙 _ :=
    fun u ↦ sec5s_ranJTower (shiftPos ⋙ towerSheaf (F.chart u) (H u))
  let EC (u : F.κ) := (hCex u).choose
  let αC (u : F.κ) := (hCex u).choose_spec.choose
  let ιC (u : F.κ) := (hCex u).choose_spec.choose_spec.choose
  have rkeC (u : F.κ) := (hCex u).choose_spec.choose_spec.choose_spec.1
  have nC (u : F.κ) := (hCex u).choose_spec.choose_spec.choose_spec.2
  have hΦex : ∀ u : F.κ, ∃ Φ : EG ⋙ (Functor.whiskeringRight _ _ _).obj (chartRestrict (F.chart u)) ⟶ EB u,
      ∀ n k, (chartRestrict (F.chart u)).map ((ιG.app n).f k) ≫
        (Φ.app n).app (SimplexCategory.mk k) = (((roof u).a.app n).f k) ≫ ((ιB u).app n).f k := by
    intro u
    have := chartRestrict_additive (F.chart u)
    let ιGres : C ⋙ (chartRestrict (F.chart u)).mapHomologicalComplex _ ⟶
        (EG ⋙ (Functor.whiskeringRight _ _ _).obj (chartRestrict (F.chart u))) ⋙
          (Functor.whiskeringLeft _ _ _).obj deltaJ ⋙ semiAltFunctor :=
      { app := fun n ↦ sec5s_chartRestrict_normHom (F.chart u) (ιG.app n)
        naturality := fun n m g ↦ by
          ext k : 1
          let ιn : (C.obj n).X k ⟶ (EG.obj n).obj (SimplexCategory.mk k) := (ιG.app n).f k
          let ιm : (C.obj m).X k ⟶ (EG.obj m).obj (SimplexCategory.mk k) := (ιG.app m).f k
          show (chartRestrict (F.chart u)).map ((C.map g).f k) ≫
              (chartRestrict (F.chart u)).map ιm =
            (chartRestrict (F.chart u)).map ιn ≫
              (chartRestrict (F.chart u)).map ((EG.map g).app (SimplexCategory.mk k))
          rw [← (chartRestrict (F.chart u)).map_comp, ← (chartRestrict (F.chart u)).map_comp]
          have hnat : (C.map g).f k ≫ ιm = ιn ≫ (EG.map g).app (SimplexCategory.mk k) :=
            congrArg (fun η : C.obj n ⟶ _ ↦ η.f k) (ιG.naturality g)
          exact congrArg (chartRestrict (F.chart u)).map hnat }
    exact sec5s_denormMap (roof u).a _ (EB u) ιGres (ιB u)
      (fun n ↦ sec5s_chartRestrict_isNormalization (F.chart u) (nG n)) (nB u)
  let Φ (u : F.κ) := (hΦex u).choose
  have hΦ (u : F.κ) := (hΦex u).choose_spec
  have hΨex : ∀ u : F.κ, ∃ Ψ : EC u ⟶ EB u,
      ∀ n k, ((ιC u).app n).f k ≫ (Ψ.app n).app (SimplexCategory.mk k) =
        ((roof u).b.app n).f k ≫ ((ιB u).app n).f k := fun u ↦
    sec5s_denormMap (roof u).b (EC u) (EB u) (ιC u) (ιB u) (fun n ↦ (nC u n).1) (nB u)
  let Ψ (u : F.κ) := (hΨex u).choose
  have hΨ (u : F.κ) := (hΨex u).choose_spec
  exact ⟨⟨C, hC, H, hH, roof, hl, ha, e, hi, he, EG, ιG, nG, EB, ιB, nB,
    EC, αC, rkeC, ιC, nC, Φ, hΦ, Ψ, hΨ⟩⟩

end Data

/-! ### Definition 5.8.12: the site with precisions -/

section PrecisionSite

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.8.12, p. 552. The inclusion of `𝒫_X^res` at a fixed precision `p`. -/
@[expose] def atPrec (F : ResolutionCover f) (p : Precision) : ResObj F ⥤ ResObj F × Precision :=
  (𝟭 _).prod' ((Functor.const _).obj p)

/-- Paper: Complete Definition A.5.8.12, p. 552, `def:i46-precision-index`, ADI TeX lines 4988–5003. The topology of
the site with precisions `𝒫_X^prec`: the covering families of `𝒫_X^res` at a fixed precision (in the
pullback of a cover one keeps the precision of the source of the arrow). -/
@[expose] def precTopology (F : ResolutionCover f) : GrothendieckTopology (ResObj F × Precision) :=
  sInf {J | ∀ (p : Precision) (P : ResObj F) (R : Sieve P), R ∈ resTopology F P →
    R.functorPushforward (atPrec F p) ∈ J _}

/-- Paper: Complete Definition A.5.8.12, p. 552 ("sheaves on this site are `H`-diagrams of sheaves on the
preceding site"). A presheaf on `𝒫_X^prec` as an `H`-diagram of presheaves on `𝒫_X^res`
(`H = Precisionᵒᵖ`, arrows reducing the precision). -/
@[expose] def precCurry (F : ResolutionCover f) (E : Type*) [Category* E] :
    ((ResObj F × Precision)ᵒᵖ ⥤ E) ⥤ (Precisionᵒᵖ ⥤ (ResObj F)ᵒᵖ ⥤ E) :=
  (Functor.whiskeringLeft _ _ E).obj
      (CategoryTheory.Prod.swap _ _ ⋙ (prodOpEquiv (ResObj F) Precision).inverse) ⋙
    Functor.curry

/-- Paper: Complete Definition A.5.8.12, p. 552. The sheaves `𝒪^res_{m,N}` on `𝒫_X^res` underlying a sheaf on
`𝒫_X^prec`, as an `H`-diagram (the terms are sheaves, `precLevel_isSheaf`; sheafification is the
identity on them). -/
@[expose] def precLevels (F : ResolutionCover f) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU)) :
    Precisionᵒᵖ ⥤ Sheaf (resTopology F) (ModuleCat.{1} ShU) :=
  (precCurry F _).obj O.obj ⋙ presheafToSheaf (resTopology F) (ModuleCat.{1} ShU)

section Sec5sPrecHelpers

private theorem sec5s_prec_pushforward_iff {F : ResolutionCover f} (p : Precision) (P : ResObj F)
    (R : Sieve P) {Y : ResObj F × Precision} (g : Y ⟶ (atPrec F p).obj P) :
    (R.functorPushforward (atPrec F p)).arrows g ↔ R.arrows g.1 := by
  constructor
  · rintro ⟨W, u, k, hu, rfl⟩
    exact R.downward_closed hu k.1
  · intro hg
    exact ⟨Y.1, g.1, (𝟙 Y.1, g.2), hg,
      Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm⟩

private theorem sec5s_prec_isSheaf_iff.{t} {F : ResolutionCover f}
    (Q : (ResObj F × Precision)ᵒᵖ ⥤ Type t) :
    Presieve.IsSheaf (precTopology F) Q ↔
      ∀ p : Precision, Presieve.IsSheaf (resTopology F) ((atPrec F p).op ⋙ Q) := by
  constructor
  · intro hQ p P R hR y hy
    have hT : R.functorPushforward (atPrec F p) ∈ precTopology F ((atPrec F p).obj P) :=
      (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ hJ p P R hR
    let liftM {Y : ResObj F × Precision} (g : Y ⟶ (atPrec F p).obj P) :
        Y ⟶ (atPrec F p).obj Y.1 := (𝟙 Y.1, g.2)
    let x : Presieve.FamilyOfElements Q (R.functorPushforward (atPrec F p)).arrows :=
      fun Y g hg ↦ Q.map (liftM g).op
        (y g.1 ((sec5s_prec_pushforward_iff p P R g).1 hg))
    have hx : x.Compatible := by
      intro Y₁ Y₂ Z h₁ h₂ g₁ g₂ hg₁ hg₂ comm
      have hfac₁ : h₁ ≫ liftM g₁ = liftM (h₁ ≫ g₁) ≫ (atPrec F p).map h₁.1 :=
        Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _).symm
      have hfac₂ : h₂ ≫ liftM g₂ = liftM (h₂ ≫ g₂) ≫ (atPrec F p).map h₂.1 :=
        Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _).symm
      have hstep : ∀ {Y : ResObj F × Precision} (h : Z ⟶ Y) (g : Y ⟶ (atPrec F p).obj P)
          (hg : (R.functorPushforward (atPrec F p)).arrows g)
          (hfac : h ≫ liftM g = liftM (h ≫ g) ≫ (atPrec F p).map h.1),
          Q.map h.op (x g hg) =
            Q.map (liftM (h ≫ g)).op
              (((atPrec F p).op ⋙ Q).map h.1.op
                (y g.1 ((sec5s_prec_pushforward_iff p P R g).1 hg))) := by
        intro Y h g hg hfac
        change (Q.map (liftM g).op ≫ Q.map h.op) _ = _
        rw [← Q.map_comp, ← op_comp, hfac, op_comp, Q.map_comp]
        rfl
      rw [hstep h₁ g₁ hg₁ hfac₁, hstep h₂ g₂ hg₂ hfac₂]
      have h1 : h₁.1 ≫ g₁.1 = h₂.1 ≫ g₂.1 := congrArg Prod.fst comm
      have h2 : liftM (h₁ ≫ g₁) = liftM (h₂ ≫ g₂) := congrArg liftM comm
      have hyc := hy h₁.1 h₂.1 ((sec5s_prec_pushforward_iff p P R g₁).1 hg₁)
        ((sec5s_prec_pushforward_iff p P R g₂).1 hg₂) h1
      rw [hyc, h2]
    obtain ⟨t, ht, huniq⟩ := hQ _ hT x hx
    refine ⟨t, ?_, ?_⟩
    · intro W u hu
      have hmem : (R.functorPushforward (atPrec F p)).arrows ((atPrec F p).map u) :=
        (sec5s_prec_pushforward_iff p P R ((atPrec F p).map u)).2 hu
      have h1 := ht ((atPrec F p).map u) hmem
      refine h1.trans ?_
      change Q.map (𝟙 (op ((atPrec F p).obj W))) (y u hu) = y u hu
      rw [Q.map_id]
      rfl
    · intro t' ht'
      refine huniq t' fun Y g hg ↦ ?_
      have hfac : liftM g ≫ (atPrec F p).map g.1 = g :=
        Prod.ext (Category.id_comp _) (Category.comp_id _)
      refine (congrArg (fun k ↦ Q.map k.op t') hfac.symm).trans ?_
      refine (congrArg (fun m ↦ m t')
        (Q.map_comp ((atPrec F p).map g.1).op (liftM g).op)).trans ?_
      exact congrArg (Q.map (liftM g).op)
        (ht' g.1 ((sec5s_prec_pushforward_iff p P R g).1 hg))
  · intro hP
    have hle : precTopology F ≤ Sheaf.finestTopologySingle Q := by
      refine sInf_le fun p P R hR Y g ↦ ?_
      refine sec5s_isSheafFor_of_factor Q (atPrec F Y.2) _ (R.pullback g.1)
        (fun {W} u hu ↦ (sec5s_prec_pushforward_iff p P R ((atPrec F Y.2).map u ≫ g)).2 hu)
        (fun {Z} b hb ↦ ⟨Z.1, b.1, (𝟙 Z.1, b.2),
          (sec5s_prec_pushforward_iff p P R (b ≫ g)).1 hb,
          Prod.ext (Category.id_comp _) (Category.comp_id _)⟩)
        (hP Y.2 _ ((resTopology F).pullback_stable g.1 hR))
    intro X T hT
    have := hle _ hT X (𝟙 X)
    rwa [Sieve.pullback_id] at this

end Sec5sPrecHelpers

/-- Paper: Complete Definition A.5.8.12, p. 552 ("sheaves on this site are `H`-diagrams of sheaves on the
preceding site"). For `X` smooth over `S`, a presheaf on `𝒫_X^prec` with values in an arbitrary
category `E` is a sheaf if and only if its value at every precision is a sheaf on `𝒫_X^res`. -/
theorem precLevel_isSheaf_iff (_hf : Smooth f) (F : ResolutionCover f) (E : Type*) [Category* E]
    (P : (ResObj F × Precision)ᵒᵖ ⥤ E) :
    Presheaf.IsSheaf (precTopology F) P ↔
      ∀ p : Precision, Presheaf.IsSheaf (resTopology F) (((precCurry F E).obj P).obj (op p)) := by
  constructor
  · intro hP p X
    have h1 := (sec5s_prec_isSheaf_iff (P ⋙ coyoneda.obj (op X))).1 (hP X) p
    let e : (atPrec F p).op ⋙ P ⋙ coyoneda.obj (op X) ≅
        ((precCurry F E).obj P).obj (op p) ⋙ coyoneda.obj (op X) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    exact Presieve.isSheaf_iso (resTopology F) e h1
  · intro hP X
    refine (sec5s_prec_isSheaf_iff (P ⋙ coyoneda.obj (op X))).2 fun p ↦ ?_
    let e : ((precCurry F E).obj P).obj (op p) ⋙ coyoneda.obj (op X) ≅
        (atPrec F p).op ⋙ P ⋙ coyoneda.obj (op X) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    exact Presieve.isSheaf_iso (resTopology F) e (hP p X)

/-- Paper: Complete Proposition A.5.8.13, p. 553. The projection `πρ : 𝒫_X^prec → (X₀)_ét` (forget the
precision, then project). -/
@[expose] def precProj (F : ResolutionCover f) :
    ResObj F × Precision ⥤ (EtaleSite.thickening f 0).Etale :=
  CategoryTheory.Prod.fst _ _ ⋙ resProj F

/-- Paper: Complete Proposition A.5.8.13, p. 553. `πρ` is continuous. -/
theorem precProj_isContinuous (F : ResolutionCover f) :
    (precProj F).IsContinuous (precTopology F) (EtaleSite.thickening f 0).smallEtaleTopology := by
  refine ⟨fun G ↦ (sec5s_prec_isSheaf_iff ((precProj F).op ⋙ G.obj)).2 fun p ↦ ?_⟩
  have := resProj_isContinuous F
  exact Functor.op_comp_isSheaf_of_types (resProj F) (resTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology G

/-- Paper: Complete Proposition A.5.8.13, p. 553. `πρ` is cocontinuous. -/
theorem precProj_isCocontinuous (F : ResolutionCover f) :
    (precProj F).IsCocontinuous (precTopology F) (EtaleSite.thickening f 0).smallEtaleTopology := by
  refine ⟨fun {Pp} {Sx} hSx ↦ ?_⟩
  have hR : Sx.functorPullback (resProj F) ∈ resTopology F Pp.1 :=
    (resProj_isCocontinuous F).cover_lift hSx
  have hgen : (Sx.functorPullback (resProj F)).functorPushforward (atPrec F Pp.2) ∈
      precTopology F Pp :=
    (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ hJ Pp.2 Pp.1 _ hR
  refine (precTopology F).superset_covering ?_ hgen
  intro Q g hg
  exact (sec5s_prec_pushforward_iff Pp.2 Pp.1 _ g).1 hg

/-- Paper: Complete Proposition A.5.8.13, p. 553. The right Kan extensions defining `(πρ)_*` exist. -/
theorem precProj_hasRan (F : ResolutionCover f) (P : (ResObj F × Precision)ᵒᵖ ⥤ ModuleCat.{1} ShU) :
    (precProj F).op.HasPointwiseRightKanExtension P := by
  infer_instance

/-- Paper: Complete Proposition A.5.8.13, p. 553. The direct image `(πρ)_*` on sheaves of `A`-modules. -/
@[expose] def precDirect (F : ResolutionCover f) :
    Sheaf (precTopology F) (ModuleCat.{1} ShU) ⥤
      Sheaf (EtaleSite.thickening f 0).smallEtaleTopology (ModuleCat.{1} ShU) :=
  letI := precProj_isCocontinuous F
  letI := precProj_hasRan F
  (precProj F).sheafPushforwardCocontinuous (ModuleCat.{1} ShU) (precTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology

/-- Paper: Complete Proposition A.5.8.13, p. 553. `(πρ)_*` is additive (a right adjoint). -/
theorem precDirect_additive (F : ResolutionCover f) : (precDirect F).Additive := by
  have := precProj_isContinuous F
  have := precProj_isCocontinuous F
  have := precProj_hasRan F
  have : (precDirect F).IsRightAdjoint :=
    ((precProj F).sheafAdjunctionCocontinuous (ModuleCat.{1} ShU) (precTopology F)
      (EtaleSite.thickening f 0).smallEtaleTopology).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

end PrecisionSite

/-! ### Definition 5.8.11: the structure module -/

section StructureModule

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.8.11, p. 552, `def:i46-resolved-sheaf`, display (ADI 5.8.9), ADI TeX lines 4976–4986,
with Definition 5.8.12, display (5.8.10), TeX lines 4988–5003. A sheaf `𝒪^res` of `A`-modules on the
site with precisions is the structure module for the resolution data `D` when, at every precision
`(m, N)` and naturally in the precision (reduction along the arrows of `H`):
* its values on the five kinds of fibres are, in the order `G, B_U, C_U, S_U, F_U`, the coefficient
  diagrams `Γ(C_m)`, `Γ(I_{U,m})`, `Γ(L_{U,m})`, `V_{U,m,N}`, `M_{−;m,N}` (isomorphisms `iG, iB, iC,
  iS, iF` of diagrams of presheaves);
* along `G → B_U` the restriction is `Γ(C_m|_{U₀} → I_{U,m})` (`Φ`);
* along `C_U → B_U` it is `Γ(L_{U,m}) → Γ(I_{U,m})` (`Ψ`);
* along `C_U → S_U` it is the counit `j^*Γ(L_{U,m}) → V_{U,m}` followed by the quotient to factorial
  precision `N` (`αC`, `constProj`);
* along `F_U → S_U` it is restriction along `ι_U` (the identification of `V_{U,m,N}` with the
  sheafification of `ι_U^* M_{−;m,N}`, `toSheafify`). -/
@[expose] def IsPrecisionStructure {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU)) : Prop :=
  let P := (precCurry F _).obj O.obj
  ∃ (iG : P ⋙ (Functor.whiskeringLeft _ _ _).obj (gTotal F).op ⋙ curryWords _ _ _ ≅
        precM ⋙ D.EG ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _))
    (iB : ∀ u, P ⋙ (Functor.whiskeringLeft _ _ _).obj (bTotal F u).op ⋙ curryWords _ _ _ ≅
        precM ⋙ D.EB u ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _))
    (iC : ∀ u, P ⋙ (Functor.whiskeringLeft _ _ _).obj (cTotal F u).op ⋙ curryWords _ _ _ ≅
        precM ⋙ D.EC u ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _))
    (iS : ∀ u, P ⋙ (Functor.whiskeringLeft _ _ _).obj (sTotal F u).op ⋙ curryWords _ _ _ ≅
        constSh (F.chart u) (D.H u) ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _))
    (iF : ∀ u, P ⋙ (Functor.whiskeringLeft _ _ _).obj (fTotal F u).op ≅ D.H u),
    (∀ (u : F.κ) (p : Precision) (n : SimplexCategory) (V : (fibreSpec (F.chart u).R).AffineEtale),
      ((iG.hom.app (op p)).app n).app (op ((chartGeom (F.chart u)).obj V)) ≫
          (((D.Φ u).app (precM.obj (op p))).app n).hom.app (op V) =
        O.obj.map (op ((ResHom.BG (𝟙 _) (𝟙 n) : ResObj.ch u (.B V n) ⟶ ResObj.G _ n), 𝟙 p)) ≫
          (((iB u).hom.app (op p)).app n).app (op V)) ∧
    (∀ (u : F.κ) (p : Precision) (n : SimplexCategory) (V : (fibreSpec (F.chart u).R).AffineEtale),
      (((iC u).hom.app (op p)).app n).app (op V) ≫
          (((D.Ψ u).app (precM.obj (op p))).app n).hom.app (op V) =
        O.obj.map (op ((ResHom.ch (ChartHom.BC (𝟙 V) (𝟙 n)) :
            ResObj.ch u (.B V n) ⟶ ResObj.ch u (.C V n)), 𝟙 p)) ≫
          (((iB u).hom.app (op p)).app n).app (op V)) ∧
    (∀ (u : F.κ) (p : Precision) (k : DeltaInj) (V : (fibreSpec (F.chart u).R).AffineEtale),
      O.obj.map (op ((ResHom.ch (ChartHom.SC (𝟙 V) (𝟙 (deltaJ.obj k))) :
            ResObj.ch u (.S V k) ⟶ ResObj.ch u (.C V (deltaJ.obj k))), 𝟙 p)) ≫
          (((iS u).hom.app (op p)).app k).app (op V) =
        (((iC u).hom.app (op p)).app (deltaJ.obj k)).app (op V) ≫
          ((((D.αC u).app (precM.obj (op p))).app k) ≫
            (constProj (F.chart u) (D.H u) p).app k).hom.app (op V)) ∧
    ∀ (u : F.κ) (p : Precision) (k : DeltaInj) (V : (fibreSpec (F.chart u).R).AffineEtale),
      O.obj.map (op (((ResHom.ch (ChartHom.SF (𝟙 V) (𝟙 ((constWords (F.chart u).D.star).obj k))) :
            ResObj.ch u (.S V k) ⟶ ResObj.ch u (.F V ((constWords (F.chart u).D.star).obj k))),
            𝟙 p) : ((ResObj.ch u (.S V k), p) : ResObj F × Precision) ⟶
              (ResObj.ch u (.F V ((constWords (F.chart u).D.star).obj k)), p))) ≫
          (((iS u).hom.app (op p)).app k).app (op V) =
        ((iF u).hom.app (op p)).app (op (V, op ((constWords (F.chart u).D.star).obj k))) ≫
          (toSheafify (Scheme.AffineEtale.topology _)
            (((constPre (F.chart u) (D.H u)).obj (op p)).obj k)).app (op V)

section Sec5sStructHelpers

private theorem sec5s_constProj_nat {I : Type 1} (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    {p₁ p₂ : Precision} (hp : p₁ ⟶ p₂) :
    ((towerSheaf c H).map (shiftPos.map (precM.map hp.op))) ≫ constProj c H p₁ =
      constProj c H p₂ ≫ ((constSh c H).map hp.op) := by
  let Fc := curryWords (fibreSpec c.R).AffineEtale (Word I) (ModuleCat.{1} ShU) ⋙
    (Functor.whiskeringLeft _ _ _).obj (constWords c.D.star) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (presheafToSheaf (Scheme.AffineEtale.topology (fibreSpec c.R)) (ModuleCat.{1} ShU))
  let Dcur := Functor.curry.obj (precPair ⋙ H)
  let m₁ : ℕ+ᵒᵖ := shiftPos.obj (precM.obj (op p₁))
  let m₂ : ℕ+ᵒᵖ := shiftPos.obj (precM.obj (op p₂))
  let u : m₂ ⟶ m₁ := shiftPos.map (precM.map hp.op)
  let N₁ : ℕ+ := ⟨p₁.N, p₁.2.pos⟩
  let N₂ : ℕ+ := ⟨p₂.N, p₂.2.pos⟩
  change Fc.map ((limTower H).map u) ≫
      Fc.map (limit.π (Dcur.obj m₁) (op N₁) ≫ H.map (homOfLE (le_precM_succ p₁)).op) =
    Fc.map (limit.π (Dcur.obj m₂) (op N₂) ≫ H.map (homOfLE (le_precM_succ p₂)).op) ≫
      Fc.map (H.map hp.op)
  rw [← Fc.map_comp, ← Fc.map_comp]
  apply congrArg Fc.map
  let hN : op N₂ ⟶ op N₁ := (homOfLE (Subtype.mk_le_mk.2 (Precision.le_of_hom hp).2)).op
  let π₁ : (limTower H).obj m₁ ⟶ (Dcur.obj m₁).obj (op N₁) := limit.π (Dcur.obj m₁) (op N₁)
  let π₂ : (limTower H).obj m₂ ⟶ (Dcur.obj m₂).obj (op N₂) := limit.π (Dcur.obj m₂) (op N₂)
  let π₂₁ : (limTower H).obj m₂ ⟶ (Dcur.obj m₂).obj (op N₁) := limit.π (Dcur.obj m₂) (op N₁)
  have h1 : (limTower H).map u ≫ π₁ = π₂₁ ≫ (Dcur.map u).app (op N₁) :=
    limMap_π (Dcur.map u) (op N₁)
  have h2 : π₂ ≫ (Dcur.obj m₂).map hN = π₂₁ :=
    limit.w (Dcur.obj m₂) hN
  change (limTower H).map u ≫ (π₁ ≫ H.map (homOfLE (le_precM_succ p₁)).op) =
    (π₂ ≫ H.map (homOfLE (le_precM_succ p₂)).op) ≫ H.map hp.op
  rw [← Category.assoc, h1, ← h2, Category.assoc, Category.assoc, Category.assoc]
  apply congrArg (π₂ ≫ ·)
  let e1 : (m₂, op N₂) ⟶ (m₂, op N₁) := (𝟙 m₂, hN)
  let e2 : (m₂, op N₁) ⟶ (m₁, op N₁) := (u, 𝟙 (op N₁))
  let hp1 : precPair.obj (m₁, op N₁) ⟶ op p₁ := (homOfLE (le_precM_succ p₁)).op
  let hp2 : precPair.obj (m₂, op N₂) ⟶ op p₂ := (homOfLE (le_precM_succ p₂)).op
  change H.map (precPair.map e1) ≫ H.map (precPair.map e2) ≫ H.map hp1 =
    H.map hp2 ≫ H.map hp.op
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp]
  apply congrArg H.map
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

private def sec5s_levelObj {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (p : Precision) : ResObj F → ModuleCat.{1} ShU
  | .G V n => ((D.EG.obj (precM.obj (op p))).obj n).obj.obj (op V)
  | .ch u (.B V n) => (((D.EB u).obj (precM.obj (op p))).obj n).obj.obj (op V)
  | .ch u (.C V n) => (((D.EC u).obj (precM.obj (op p))).obj n).obj.obj (op V)
  | .ch u (.S V k) => (((constSh (F.chart u) (D.H u)).obj (op p)).obj k).obj.obj (op V)
  | .ch u (.F V w) => ((D.H u).obj (op p)).obj (op (V, op w))

private def sec5s_chartMap {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (u : F.κ) (p : Precision) :
    ∀ {P Q : ChartObj (F.chart u)}, ChartHom P Q →
      (sec5s_levelObj D p (.ch u Q) ⟶ sec5s_levelObj D p (.ch u P))
  | _, _, .BB g s =>
    ((((D.EB u).obj (precM.obj (op p))).map s).hom.app (op _)) ≫
      ((((D.EB u).obj (precM.obj (op p))).obj _).obj.map g.op)
  | _, _, .CC g s =>
    ((((D.EC u).obj (precM.obj (op p))).map s).hom.app (op _)) ≫
      ((((D.EC u).obj (precM.obj (op p))).obj _).obj.map g.op)
  | _, _, .BC g s =>
    ((((D.EC u).obj (precM.obj (op p))).map s).hom.app (op _)) ≫
      ((((D.EC u).obj (precM.obj (op p))).obj _).obj.map g.op) ≫
      (((D.Ψ u).app (precM.obj (op p))).app _).hom.app (op _)
  | _, _, .SS g s =>
    ((((constSh (F.chart u) (D.H u)).obj (op p)).map s).hom.app (op _)) ≫
      ((((constSh (F.chart u) (D.H u)).obj (op p)).obj _).obj.map g.op)
  | _, _, .SC (k := k₁) g s =>
    ((((D.EC u).obj (precM.obj (op p))).map s).hom.app (op _)) ≫
      ((((D.EC u).obj (precM.obj (op p))).obj (deltaJ.obj k₁)).obj.map g.op) ≫
      ((((D.αC u).app (precM.obj (op p))).app k₁) ≫
        (constProj (F.chart u) (D.H u) p).app k₁).hom.app (op _)
  | _, _, .SF (k := k₁) g s =>
    ((D.H u).obj (op p)).map (op (g, s.op)) ≫
      (toSheafify (Scheme.AffineEtale.topology _)
        (((constPre (F.chart u) (D.H u)).obj (op p)).obj k₁)).app (op _)
  | _, _, .FF g s =>
    ((D.H u).obj (op p)).map (op (g, s.op))

private def sec5s_levelMap {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (p : Precision) :
    ∀ {P Q : ResObj F}, (P ⟶ Q) → (sec5s_levelObj D p Q ⟶ sec5s_levelObj D p P)
  | _, _, .GG g s =>
    (((D.EG.obj (precM.obj (op p))).map s).hom.app (op _)) ≫
      (((D.EG.obj (precM.obj (op p))).obj _).obj.map g.op)
  | _, _, .BG (u := u) g s =>
    (((D.EG.obj (precM.obj (op p))).map s).hom.app (op _)) ≫
      (((D.EG.obj (precM.obj (op p))).obj _).obj.map g.op) ≫
      (((D.Φ u).app (precM.obj (op p))).app _).hom.app (op _)
  | _, _, .ch a => sec5s_chartMap D _ p a

private def sec5s_precMap {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) :
    ∀ (T : ResObj F) {p₁ p₂ : Precision}, (p₁ ⟶ p₂) →
      (sec5s_levelObj D p₂ T ⟶ sec5s_levelObj D p₁ T)
  | .G V n, _, _, hp => ((D.EG.map (precM.map hp.op)).app n).hom.app (op V)
  | .ch u (.B V n), _, _, hp => (((D.EB u).map (precM.map hp.op)).app n).hom.app (op V)
  | .ch u (.C V n), _, _, hp => (((D.EC u).map (precM.map hp.op)).app n).hom.app (op V)
  | .ch u (.S V k), _, _, hp => (((constSh (F.chart u) (D.H u)).map hp.op).app k).hom.app (op V)
  | .ch u (.F V w), _, _, hp => ((D.H u).map hp.op).app (op (V, op w))

private theorem sec5s_sheafDiag_comp {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    {K : Type*} [Category* K] (E : K ⥤ Sheaf J (ModuleCat.{1} ShU))
    {V₁ V₂ V₃ : B} {k₁ k₂ k₃ : K}
    (g₁ : V₁ ⟶ V₂) (g₂ : V₂ ⟶ V₃) (s₁ : k₂ ⟶ k₁) (s₂ : k₃ ⟶ k₂) :
    ((E.map s₂).hom.app (op V₃) ≫ (E.obj k₂).obj.map g₂.op) ≫
        ((E.map s₁).hom.app (op V₂) ≫ (E.obj k₁).obj.map g₁.op) =
      (E.map (s₂ ≫ s₁)).hom.app (op V₃) ≫ (E.obj k₁).obj.map (g₁ ≫ g₂).op := by
  rw [Category.assoc, ← Category.assoc ((E.obj k₂).obj.map g₂.op),
    (E.map s₁).hom.naturality g₂.op, Category.assoc, ← Category.assoc ((E.map s₂).hom.app _),
    ← (E.obj k₁).obj.map_comp, ← op_comp]
  have hm : (E.map s₂).hom.app (op V₃) ≫ (E.map s₁).hom.app (op V₃) =
      (E.map (s₂ ≫ s₁)).hom.app (op V₃) := by
    rw [E.map_comp]
    rfl
  rw [hm]

private theorem sec5s_sheafDiag_id {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    {K : Type*} [Category* K] (E : K ⥤ Sheaf J (ModuleCat.{1} ShU)) (V : B) (k : K) :
    (E.map (𝟙 k)).hom.app (op V) ≫ (E.obj k).obj.map (𝟙 V).op = 𝟙 ((E.obj k).obj.obj (op V)) := by
  rw [E.map_id, op_id, (E.obj k).obj.map_id]
  exact Category.id_comp _

private theorem sec5s_sheafDiag_nat_app {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    {K : Type*} [Category* K] {E₁ E₂ : K ⥤ Sheaf J (ModuleCat.{1} ShU)} (η : E₁ ⟶ E₂)
    {V₁ V₂ : B} {k₁ k₂ : K} (g : V₁ ⟶ V₂) (s : k₂ ⟶ k₁) :
    ((E₁.map s).hom.app (op V₂) ≫ (E₁.obj k₁).obj.map g.op) ≫ (η.app k₁).hom.app (op V₁) =
      (η.app k₂).hom.app (op V₂) ≫ (E₂.map s).hom.app (op V₂) ≫ (E₂.obj k₁).obj.map g.op := by
  rw [Category.assoc, (η.app k₁).hom.naturality g.op, ← Category.assoc ((E₁.map s).hom.app _)]
  have hn : (E₁.map s).hom.app (op V₂) ≫ (η.app k₁).hom.app (op V₂) =
      (η.app k₂).hom.app (op V₂) ≫ (E₂.map s).hom.app (op V₂) :=
    congrArg (fun m : E₁.obj k₂ ⟶ E₂.obj k₁ ↦ m.hom.app (op V₂)) (η.naturality s)
  rw [hn, Category.assoc]

private theorem sec5s_chartMap_id {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (u : F.κ) (p : Precision) (P : ChartObj (F.chart u)) :
    sec5s_chartMap D u p (ChartHom.id P) = 𝟙 (sec5s_levelObj D p (.ch u P)) := by
  rcases P with ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩
  · exact sec5s_sheafDiag_id ((D.EB u).obj (precM.obj (op p))) V n
  · exact sec5s_sheafDiag_id ((D.EC u).obj (precM.obj (op p))) V n
  · exact sec5s_sheafDiag_id ((constSh (F.chart u) (D.H u)).obj (op p)) V k
  · exact ((D.H u).obj (op p)).map_id (op (V, op w))

private theorem sec5s_chartMap_comp {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (u : F.κ) (p : Precision)
    {P Q R : ChartObj (F.chart u)} (a : ChartHom P Q) (b : ChartHom Q R) :
    sec5s_chartMap D u p b ≫ sec5s_chartMap D u p a =
      sec5s_chartMap D u p (ChartHom.comp a b) := by
  cases a with
  | BB g₁ s₁ =>
    cases b with
    | BB g₂ s₂ => exact sec5s_sheafDiag_comp ((D.EB u).obj (precM.obj (op p))) g₁ g₂ s₁ s₂
    | BC g₂ s₂ =>
      change ((((D.EC u).obj (precM.obj (op p))).map s₂).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map g₂.op ≫
          (((D.Ψ u).app (precM.obj (op p))).app _).hom.app _) ≫
          ((((D.EB u).obj (precM.obj (op p))).map s₁).hom.app _ ≫
            (((D.EB u).obj (precM.obj (op p))).obj _).obj.map g₁.op) =
        (((D.EC u).obj (precM.obj (op p))).map (s₂ ≫ s₁)).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map (g₁ ≫ g₂).op ≫
          (((D.Ψ u).app (precM.obj (op p))).app _).hom.app _
      rw [Category.assoc, Category.assoc,
        ← sec5s_sheafDiag_nat_app ((D.Ψ u).app (precM.obj (op p))) g₁ s₁,
        ← Category.assoc, ← Category.assoc,
        sec5s_sheafDiag_comp ((D.EC u).obj (precM.obj (op p))) g₁ g₂ s₁ s₂, Category.assoc]
  | BC g₁ s₁ =>
    cases b with
    | CC g₂ s₂ =>
      change ((((D.EC u).obj (precM.obj (op p))).map s₂).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map g₂.op) ≫
          ((((D.EC u).obj (precM.obj (op p))).map s₁).hom.app _ ≫
            (((D.EC u).obj (precM.obj (op p))).obj _).obj.map g₁.op ≫
            (((D.Ψ u).app (precM.obj (op p))).app _).hom.app _) =
        (((D.EC u).obj (precM.obj (op p))).map (s₂ ≫ s₁)).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map (g₁ ≫ g₂).op ≫
          (((D.Ψ u).app (precM.obj (op p))).app _).hom.app _
      have hsc := sec5s_sheafDiag_comp ((D.EC u).obj (precM.obj (op p))) g₁ g₂ s₁ s₂
      rw [← Category.assoc ((((D.EC u).obj (precM.obj (op p))).map s₁).hom.app _),
        ← Category.assoc]
      exact (congrArg (· ≫ (((D.Ψ u).app (precM.obj (op p))).app _).hom.app _) hsc).trans
        (Category.assoc _ _ _)
  | CC g₁ s₁ =>
    cases b with
    | CC g₂ s₂ => exact sec5s_sheafDiag_comp ((D.EC u).obj (precM.obj (op p))) g₁ g₂ s₁ s₂
  | @SS V₁ V₂ k₁ k₂ g₁ s₁ =>
    cases b with
    | SS g₂ s₂ => exact sec5s_sheafDiag_comp ((constSh (F.chart u) (D.H u)).obj (op p)) g₁ g₂ s₁ s₂
    | SC g₂ s₂ =>
      let η : deltaJ ⋙ (D.EC u).obj (precM.obj (op p)) ⟶ (constSh (F.chart u) (D.H u)).obj (op p) :=
        (D.αC u).app (precM.obj (op p)) ≫ constProj (F.chart u) (D.H u) p
      change ((((D.EC u).obj (precM.obj (op p))).map s₂).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map g₂.op ≫ (η.app k₂).hom.app (op V₂)) ≫
          ((((constSh (F.chart u) (D.H u)).obj (op p)).map s₁).hom.app (op V₂) ≫
            (((constSh (F.chart u) (D.H u)).obj (op p)).obj k₁).obj.map g₁.op) =
        (((D.EC u).obj (precM.obj (op p))).map (s₂ ≫ deltaJ.map s₁)).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj (deltaJ.obj k₁)).obj.map (g₁ ≫ g₂).op ≫
          (η.app k₁).hom.app (op V₁)
      have hnat := sec5s_sheafDiag_nat_app η g₁ s₁
      have hsc := sec5s_sheafDiag_comp ((D.EC u).obj (precM.obj (op p))) g₁ g₂ (deltaJ.map s₁) s₂
      rw [Category.assoc, Category.assoc, ← hnat, ← Category.assoc, ← Category.assoc]
      exact (congrArg (· ≫ (η.app k₁).hom.app (op V₁)) hsc).trans (Category.assoc _ _ _)
    | @SF _ V₃ _ w₃ g₂ s₂ =>
      let cp := (constPre (F.chart u) (D.H u)).obj (op p)
      let J := Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)
      let g2s2 : (V₂, op ((constWords (F.chart u).D.star).obj k₂)) ⟶ (V₃, op w₃) := (g₂, s₂.op)
      let g12s12 : (V₁, op ((constWords (F.chart u).D.star).obj k₁)) ⟶ (V₃, op w₃) :=
        (g₁ ≫ g₂, (s₂ ≫ (constWords (F.chart u).D.star).map s₁).op)
      let mid1 : (V₂, op ((constWords (F.chart u).D.star).obj k₁)) ⟶
          (V₂, op ((constWords (F.chart u).D.star).obj k₂)) :=
        (𝟙 V₂, ((constWords (F.chart u).D.star).map s₁).op)
      let mid2 : (V₁, op ((constWords (F.chart u).D.star).obj k₁)) ⟶
          (V₂, op ((constWords (F.chart u).D.star).obj k₁)) :=
        (g₁, 𝟙 (op ((constWords (F.chart u).D.star).obj k₁)))
      let ts₂ : ((D.H u).obj (op p)).obj (op (V₂, op ((constWords (F.chart u).D.star).obj k₂))) ⟶
          (((constSh (F.chart u) (D.H u)).obj (op p)).obj k₂).obj.obj (op V₂) :=
        (toSheafify J (cp.obj k₂)).app (op V₂)
      let ts₁V₂ : ((D.H u).obj (op p)).obj (op (V₂, op ((constWords (F.chart u).D.star).obj k₁))) ⟶
          (((constSh (F.chart u) (D.H u)).obj (op p)).obj k₁).obj.obj (op V₂) :=
        (toSheafify J (cp.obj k₁)).app (op V₂)
      let ts₁V₁ : ((D.H u).obj (op p)).obj (op (V₁, op ((constWords (F.chart u).D.star).obj k₁))) ⟶
          (((constSh (F.chart u) (D.H u)).obj (op p)).obj k₁).obj.obj (op V₁) :=
        (toSheafify J (cp.obj k₁)).app (op V₁)
      change (((D.H u).obj (op p)).map g2s2.op ≫ ts₂) ≫
          ((((constSh (F.chart u) (D.H u)).obj (op p)).map s₁).hom.app (op V₂) ≫
            (((constSh (F.chart u) (D.H u)).obj (op p)).obj k₁).obj.map g₁.op) =
        ((D.H u).obj (op p)).map g12s12.op ≫ ts₁V₁
      have hts1 : ts₂ ≫ ((((constSh (F.chart u) (D.H u)).obj (op p)).map s₁).hom.app (op V₂)) =
          ((D.H u).obj (op p)).map mid1.op ≫ ts₁V₂ :=
        (congrArg (fun η : cp.obj k₂ ⟶ _ ↦ η.app (op V₂))
          (toSheafify_naturality J (cp.map s₁))).symm
      have hts2 : ts₁V₂ ≫ ((((constSh (F.chart u) (D.H u)).obj (op p)).obj k₁).obj.map g₁.op) =
          ((D.H u).obj (op p)).map mid2.op ≫ ts₁V₁ :=
        ((toSheafify J (cp.obj k₁)).naturality g₁.op).symm
      rw [Category.assoc, ← Category.assoc ts₂, hts1, Category.assoc, hts2,
        ← Category.assoc, ← Category.assoc]
      apply congrArg (· ≫ ts₁V₁)
      rw [← ((D.H u).obj (op p)).map_comp, ← ((D.H u).obj (op p)).map_comp, ← op_comp, ← op_comp]
      apply congrArg ((D.H u).obj (op p)).map
      apply congrArg op
      exact Prod.ext
        (show g₁ ≫ 𝟙 V₂ ≫ g₂ = g₁ ≫ g₂ by rw [Category.id_comp])
        (show 𝟙 _ ≫ ((constWords (F.chart u).D.star).map s₁).op ≫ s₂.op =
          (s₂ ≫ (constWords (F.chart u).D.star).map s₁).op by rw [Category.id_comp]; rfl)
  | SC g₁ s₁ =>
    cases b with
    | CC g₂ s₂ =>
      change ((((D.EC u).obj (precM.obj (op p))).map s₂).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map g₂.op) ≫
          ((((D.EC u).obj (precM.obj (op p))).map s₁).hom.app _ ≫
            (((D.EC u).obj (precM.obj (op p))).obj _).obj.map g₁.op ≫
            ((((D.αC u).app (precM.obj (op p))).app _) ≫
              (constProj (F.chart u) (D.H u) p).app _).hom.app _) =
        (((D.EC u).obj (precM.obj (op p))).map (s₂ ≫ s₁)).hom.app _ ≫
          (((D.EC u).obj (precM.obj (op p))).obj _).obj.map (g₁ ≫ g₂).op ≫
          ((((D.αC u).app (precM.obj (op p))).app _) ≫
            (constProj (F.chart u) (D.H u) p).app _).hom.app _
      have hsc := sec5s_sheafDiag_comp ((D.EC u).obj (precM.obj (op p))) g₁ g₂ s₁ s₂
      rw [← Category.assoc ((((D.EC u).obj (precM.obj (op p))).map s₁).hom.app _),
        ← Category.assoc]
      exact (congrArg
        (· ≫ ((((D.αC u).app (precM.obj (op p))).app _) ≫
          (constProj (F.chart u) (D.H u) p).app _).hom.app _) hsc).trans (Category.assoc _ _ _)
  | @SF V₁ V₂ k₁ w₂ g₁ s₁ =>
    cases b with
    | @FF _ V₃ _ w₃ g₂ s₂ =>
      let gs₁ : (V₁, op ((constWords (F.chart u).D.star).obj k₁)) ⟶ (V₂, op w₂) := (g₁, s₁.op)
      let gs₂ : (V₂, op w₂) ⟶ (V₃, op w₃) := (g₂, s₂.op)
      let gs₁₂ : (V₁, op ((constWords (F.chart u).D.star).obj k₁)) ⟶ (V₃, op w₃) :=
        (g₁ ≫ g₂, (s₂ ≫ s₁).op)
      let ts : ((D.H u).obj (op p)).obj (op (V₁, op ((constWords (F.chart u).D.star).obj k₁))) ⟶
          (((constSh (F.chart u) (D.H u)).obj (op p)).obj k₁).obj.obj (op V₁) :=
        (toSheafify (Scheme.AffineEtale.topology _)
          (((constPre (F.chart u) (D.H u)).obj (op p)).obj k₁)).app (op V₁)
      change ((D.H u).obj (op p)).map gs₂.op ≫ (((D.H u).obj (op p)).map gs₁.op ≫ ts) =
        ((D.H u).obj (op p)).map gs₁₂.op ≫ ts
      rw [← Category.assoc, ← ((D.H u).obj (op p)).map_comp]
      rfl
  | @FF V₁ V₂ w₁ w₂ g₁ s₁ =>
    cases b with
    | @FF _ V₃ _ w₃ g₂ s₂ =>
      let gs₁ : (V₁, op w₁) ⟶ (V₂, op w₂) := (g₁, s₁.op)
      let gs₂ : (V₂, op w₂) ⟶ (V₃, op w₃) := (g₂, s₂.op)
      let gs₁₂ : (V₁, op w₁) ⟶ (V₃, op w₃) := (g₁ ≫ g₂, (s₂ ≫ s₁).op)
      change ((D.H u).obj (op p)).map gs₂.op ≫ ((D.H u).obj (op p)).map gs₁.op =
        ((D.H u).obj (op p)).map gs₁₂.op
      rw [← ((D.H u).obj (op p)).map_comp]
      rfl

private theorem sec5s_levelMap_id {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (p : Precision) (P : ResObj F) :
    sec5s_levelMap D p (𝟙 P) = 𝟙 (sec5s_levelObj D p P) := by
  cases P with
  | G V n => exact sec5s_sheafDiag_id (D.EG.obj (precM.obj (op p))) V n
  | ch u P₀ => exact sec5s_chartMap_id D u p P₀

private theorem sec5s_levelMap_comp {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (p : Precision) {P Q R : ResObj F} (a : P ⟶ Q) (b : Q ⟶ R) :
    sec5s_levelMap D p b ≫ sec5s_levelMap D p a = sec5s_levelMap D p (a ≫ b) := by
  cases b with
  | @GG W₂ W₃ n₂ n₃ g₂ s₂ =>
    cases a with
    | GG g₁ s₁ => exact sec5s_sheafDiag_comp (D.EG.obj (precM.obj (op p))) g₁ g₂ s₁ s₂
    | @BG u V₁ _ n₁ _ g₁ s₁ =>
      let Φ₁ : ((D.EG.obj (precM.obj (op p))).obj n₁).obj.obj (op ((chartGeom (F.chart u)).obj V₁)) ⟶
          (((D.EB u).obj (precM.obj (op p))).obj n₁).obj.obj (op V₁) :=
        (((D.Φ u).app (precM.obj (op p))).app n₁).hom.app (op V₁)
      have hsc := sec5s_sheafDiag_comp (D.EG.obj (precM.obj (op p))) g₁ g₂ s₁ s₂
      change (((D.EG.obj (precM.obj (op p))).map s₂).hom.app (op W₃) ≫
          ((D.EG.obj (precM.obj (op p))).obj n₂).obj.map g₂.op) ≫
          (((D.EG.obj (precM.obj (op p))).map s₁).hom.app (op W₂) ≫
            ((D.EG.obj (precM.obj (op p))).obj n₁).obj.map g₁.op ≫ Φ₁) =
        ((D.EG.obj (precM.obj (op p))).map (s₂ ≫ s₁)).hom.app (op W₃) ≫
          ((D.EG.obj (precM.obj (op p))).obj n₁).obj.map (g₁ ≫ g₂).op ≫ Φ₁
      rw [← Category.assoc (((D.EG.obj (precM.obj (op p))).map s₁).hom.app (op W₂)),
        ← Category.assoc]
      exact (congrArg (· ≫ Φ₁) hsc).trans (Category.assoc _ _ _)
  | @BG u V₂ W₃ n₂ n₃ g₂ s₂ =>
    cases a with
    | ch a₀ =>
      cases a₀ with
      | @BB V₁ _ n₁ _ g₁ s₁ =>
        let Φ₁ : ((D.EG.obj (precM.obj (op p))).obj n₁).obj.obj (op ((chartGeom (F.chart u)).obj V₁)) ⟶
            (((D.EB u).obj (precM.obj (op p))).obj n₁).obj.obj (op V₁) :=
          (((D.Φ u).app (precM.obj (op p))).app n₁).hom.app (op V₁)
        let Φ₂ : ((D.EG.obj (precM.obj (op p))).obj n₂).obj.obj (op ((chartGeom (F.chart u)).obj V₂)) ⟶
            (((D.EB u).obj (precM.obj (op p))).obj n₂).obj.obj (op V₂) :=
          (((D.Φ u).app (precM.obj (op p))).app n₂).hom.app (op V₂)
        have hΦ : (((D.EG.obj (precM.obj (op p))).map s₁).hom.app (op ((chartGeom (F.chart u)).obj V₂)) ≫
            ((D.EG.obj (precM.obj (op p))).obj n₁).obj.map ((chartGeom (F.chart u)).map g₁).op) ≫ Φ₁ =
            Φ₂ ≫ (((D.EB u).obj (precM.obj (op p))).map s₁).hom.app (op V₂) ≫
              (((D.EB u).obj (precM.obj (op p))).obj n₁).obj.map g₁.op :=
          sec5s_sheafDiag_nat_app ((D.Φ u).app (precM.obj (op p))) g₁ s₁
        have hsc := sec5s_sheafDiag_comp (D.EG.obj (precM.obj (op p)))
          ((chartGeom (F.chart u)).map g₁) g₂ s₁ s₂
        change (((D.EG.obj (precM.obj (op p))).map s₂).hom.app (op W₃) ≫
            ((D.EG.obj (precM.obj (op p))).obj n₂).obj.map g₂.op ≫ Φ₂) ≫
            ((((D.EB u).obj (precM.obj (op p))).map s₁).hom.app (op V₂) ≫
              (((D.EB u).obj (precM.obj (op p))).obj n₁).obj.map g₁.op) =
          ((D.EG.obj (precM.obj (op p))).map (s₂ ≫ s₁)).hom.app (op W₃) ≫
            ((D.EG.obj (precM.obj (op p))).obj n₁).obj.map ((chartGeom (F.chart u)).map g₁ ≫ g₂).op ≫
            Φ₁
        rw [Category.assoc, Category.assoc, ← hΦ, ← Category.assoc, ← Category.assoc]
        exact (congrArg (· ≫ Φ₁) hsc).trans (Category.assoc _ _ _)
  | ch b₀ =>
    cases a with
    | ch a₀ => exact sec5s_chartMap_comp D _ p a₀ b₀

private theorem sec5s_precMap_id {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (T : ResObj F) (p : Precision) :
    sec5s_precMap D T (𝟙 p) = 𝟙 (sec5s_levelObj D p T) := by
  cases T with
  | G V n =>
    dsimp only [sec5s_precMap]
    rw [op_id, precM.map_id, D.EG.map_id]
    rfl
  | ch u Q₀ =>
    rcases Q₀ with ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩
    · dsimp only [sec5s_precMap]
      rw [op_id, precM.map_id, (D.EB u).map_id]
      rfl
    · dsimp only [sec5s_precMap]
      rw [op_id, precM.map_id, (D.EC u).map_id]
      rfl
    · dsimp only [sec5s_precMap]
      rw [op_id, (constSh (F.chart u) (D.H u)).map_id]
      rfl
    · dsimp only [sec5s_precMap]
      rw [op_id, (D.H u).map_id]
      rfl

private theorem sec5s_precMap_comp {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (T : ResObj F) {p₁ p₂ p₃ : Precision}
    (hp₁ : p₁ ⟶ p₂) (hp₂ : p₂ ⟶ p₃) :
    sec5s_precMap D T hp₂ ≫ sec5s_precMap D T hp₁ = sec5s_precMap D T (hp₁ ≫ hp₂) := by
  cases T with
  | G V n =>
    dsimp only [sec5s_precMap]
    rw [op_comp, precM.map_comp, D.EG.map_comp]
    rfl
  | ch u Q₀ =>
    rcases Q₀ with ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩
    · dsimp only [sec5s_precMap]
      rw [op_comp, precM.map_comp, (D.EB u).map_comp]
      rfl
    · dsimp only [sec5s_precMap]
      rw [op_comp, precM.map_comp, (D.EC u).map_comp]
      rfl
    · dsimp only [sec5s_precMap]
      rw [op_comp, (constSh (F.chart u) (D.H u)).map_comp]
      rfl
    · dsimp only [sec5s_precMap]
      rw [op_comp, (D.H u).map_comp]
      rfl

private theorem sec5s_precMap_levelMap_comm {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) {P Q : ResObj F} (a : P ⟶ Q) {p₁ p₂ : Precision} (hp : p₁ ⟶ p₂) :
    sec5s_precMap D Q hp ≫ sec5s_levelMap D p₁ a =
      sec5s_levelMap D p₂ a ≫ sec5s_precMap D P hp := by
  cases a with
  | GG g s => exact (sec5s_sheafDiag_nat_app (D.EG.map (precM.map hp.op)) g s).symm
  | @BG u V₁ W₂ n₁ n₂ g s =>
    let Φ₁ : ((D.EG.obj (precM.obj (op p₁))).obj n₁).obj.obj (op ((chartGeom (F.chart u)).obj V₁)) ⟶
        (((D.EB u).obj (precM.obj (op p₁))).obj n₁).obj.obj (op V₁) :=
      (((D.Φ u).app (precM.obj (op p₁))).app n₁).hom.app (op V₁)
    let Φ₂ : ((D.EG.obj (precM.obj (op p₂))).obj n₁).obj.obj (op ((chartGeom (F.chart u)).obj V₁)) ⟶
        (((D.EB u).obj (precM.obj (op p₂))).obj n₁).obj.obj (op V₁) :=
      (((D.Φ u).app (precM.obj (op p₂))).app n₁).hom.app (op V₁)
    change ((D.EG.map (precM.map hp.op)).app n₂).hom.app (op W₂) ≫
        (((D.EG.obj (precM.obj (op p₁))).map s).hom.app (op W₂) ≫
          ((D.EG.obj (precM.obj (op p₁))).obj n₁).obj.map g.op ≫ Φ₁) =
      (((D.EG.obj (precM.obj (op p₂))).map s).hom.app (op W₂) ≫
        ((D.EG.obj (precM.obj (op p₂))).obj n₁).obj.map g.op ≫ Φ₂) ≫
        (((D.EB u).map (precM.map hp.op)).app n₁).hom.app (op V₁)
    have h1 := (sec5s_sheafDiag_nat_app (D.EG.map (precM.map hp.op)) g s).symm
    have h2 : ((D.EG.map (precM.map hp.op)).app n₁).hom.app (op ((chartGeom (F.chart u)).obj V₁)) ≫
        Φ₁ = Φ₂ ≫ (((D.EB u).map (precM.map hp.op)).app n₁).hom.app (op V₁) :=
      congrArg (fun η : _ ⟶ (D.EB u).obj (precM.obj (op p₁)) ↦ (η.app n₁).hom.app (op V₁))
        ((D.Φ u).naturality (precM.map hp.op))
    rw [← Category.assoc (((D.EG.obj (precM.obj (op p₁))).map s).hom.app (op W₂)),
      ← Category.assoc, h1, Category.assoc, Category.assoc, h2, Category.assoc, Category.assoc]
  | @ch u _ _ a₀ =>
    cases a₀ with
    | BB g s => exact (sec5s_sheafDiag_nat_app ((D.EB u).map (precM.map hp.op)) g s).symm
    | CC g s => exact (sec5s_sheafDiag_nat_app ((D.EC u).map (precM.map hp.op)) g s).symm
    | @BC V₁ V₂ n₁ n₂ g s =>
      change (((D.EC u).map (precM.map hp.op)).app n₂).hom.app (op V₂) ≫
          ((((D.EC u).obj (precM.obj (op p₁))).map s).hom.app (op V₂) ≫
            (((D.EC u).obj (precM.obj (op p₁))).obj n₁).obj.map g.op ≫
            (((D.Ψ u).app (precM.obj (op p₁))).app n₁).hom.app (op V₁)) =
        ((((D.EC u).obj (precM.obj (op p₂))).map s).hom.app (op V₂) ≫
          (((D.EC u).obj (precM.obj (op p₂))).obj n₁).obj.map g.op ≫
          (((D.Ψ u).app (precM.obj (op p₂))).app n₁).hom.app (op V₁)) ≫
          (((D.EB u).map (precM.map hp.op)).app n₁).hom.app (op V₁)
      have h1 := (sec5s_sheafDiag_nat_app ((D.EC u).map (precM.map hp.op)) g s).symm
      have h2 : (((D.EC u).map (precM.map hp.op)).app n₁).hom.app (op V₁) ≫
          (((D.Ψ u).app (precM.obj (op p₁))).app n₁).hom.app (op V₁) =
          (((D.Ψ u).app (precM.obj (op p₂))).app n₁).hom.app (op V₁) ≫
          (((D.EB u).map (precM.map hp.op)).app n₁).hom.app (op V₁) :=
        congrArg (fun η : _ ⟶ (D.EB u).obj (precM.obj (op p₁)) ↦ (η.app n₁).hom.app (op V₁))
          ((D.Ψ u).naturality (precM.map hp.op))
      rw [← Category.assoc ((((D.EC u).obj (precM.obj (op p₁))).map s).hom.app (op V₂)),
        ← Category.assoc, h1, Category.assoc, Category.assoc, h2, Category.assoc, Category.assoc]
    | SS g s => exact (sec5s_sheafDiag_nat_app ((constSh (F.chart u) (D.H u)).map hp.op) g s).symm
    | @SC V₁ V₂ k₁ n₂ g s =>
      change (((D.EC u).map (precM.map hp.op)).app n₂).hom.app (op V₂) ≫
          ((((D.EC u).obj (precM.obj (op p₁))).map s).hom.app (op V₂) ≫
            (((D.EC u).obj (precM.obj (op p₁))).obj (deltaJ.obj k₁)).obj.map g.op ≫
            ((((D.αC u).app (precM.obj (op p₁))).app k₁) ≫
              (constProj (F.chart u) (D.H u) p₁).app k₁).hom.app (op V₁)) =
        ((((D.EC u).obj (precM.obj (op p₂))).map s).hom.app (op V₂) ≫
          (((D.EC u).obj (precM.obj (op p₂))).obj (deltaJ.obj k₁)).obj.map g.op ≫
          ((((D.αC u).app (precM.obj (op p₂))).app k₁) ≫
            (constProj (F.chart u) (D.H u) p₂).app k₁).hom.app (op V₁)) ≫
          (((constSh (F.chart u) (D.H u)).map hp.op).app k₁).hom.app (op V₁)
      have h1 := (sec5s_sheafDiag_nat_app ((D.EC u).map (precM.map hp.op)) g s).symm
      have hα : ((((D.EC u).map (precM.map hp.op)).app (deltaJ.obj k₁)) ≫
          ((D.αC u).app (precM.obj (op p₁))).app k₁) =
          (((D.αC u).app (precM.obj (op p₂))).app k₁ ≫
            ((towerSheaf (F.chart u) (D.H u)).map (shiftPos.map (precM.map hp.op))).app k₁) :=
        congrArg
          (fun η : deltaJ ⋙ (D.EC u).obj (precM.obj (op p₂)) ⟶
              (towerSheaf (F.chart u) (D.H u)).obj (shiftPos.obj (precM.obj (op p₁))) ↦ η.app k₁)
          ((D.αC u).naturality (precM.map hp.op))
      have hcp : ((towerSheaf (F.chart u) (D.H u)).map (shiftPos.map (precM.map hp.op))).app k₁ ≫
          (constProj (F.chart u) (D.H u) p₁).app k₁ =
          (constProj (F.chart u) (D.H u) p₂).app k₁ ≫
            ((constSh (F.chart u) (D.H u)).map hp.op).app k₁ :=
        congrArg
          (fun η : (towerSheaf (F.chart u) (D.H u)).obj (shiftPos.obj (precM.obj (op p₂))) ⟶
              (constSh (F.chart u) (D.H u)).obj (op p₁) ↦ η.app k₁)
          (sec5s_constProj_nat (F.chart u) (D.H u) hp)
      have h2 : (((D.EC u).map (precM.map hp.op)).app (deltaJ.obj k₁)).hom.app (op V₁) ≫
          ((((D.αC u).app (precM.obj (op p₁))).app k₁) ≫
            (constProj (F.chart u) (D.H u) p₁).app k₁).hom.app (op V₁) =
          ((((D.αC u).app (precM.obj (op p₂))).app k₁) ≫
            (constProj (F.chart u) (D.H u) p₂).app k₁).hom.app (op V₁) ≫
          (((constSh (F.chart u) (D.H u)).map hp.op).app k₁).hom.app (op V₁) := by
        have hm : (((D.EC u).map (precM.map hp.op)).app (deltaJ.obj k₁)) ≫
            ((((D.αC u).app (precM.obj (op p₁))).app k₁) ≫
              (constProj (F.chart u) (D.H u) p₁).app k₁) =
            ((((D.αC u).app (precM.obj (op p₂))).app k₁) ≫
              (constProj (F.chart u) (D.H u) p₂).app k₁) ≫
            ((constSh (F.chart u) (D.H u)).map hp.op).app k₁ := by
          rw [← Category.assoc, hα, Category.assoc, hcp, Category.assoc]
        exact congrArg
          (fun m : ((D.EC u).obj (precM.obj (op p₂))).obj (deltaJ.obj k₁) ⟶
              ((constSh (F.chart u) (D.H u)).obj (op p₁)).obj k₁ ↦ m.hom.app (op V₁)) hm
      rw [← Category.assoc ((((D.EC u).obj (precM.obj (op p₁))).map s).hom.app (op V₂)),
        ← Category.assoc, h1, Category.assoc, Category.assoc, h2, Category.assoc, Category.assoc]
    | @SF V₁ V₂ k₁ w₂ g s =>
      let J := Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)
      let gs : (V₁, op ((constWords (F.chart u).D.star).obj k₁)) ⟶ (V₂, op w₂) := (g, s.op)
      let ts₁ : ((D.H u).obj (op p₁)).obj (op (V₁, op ((constWords (F.chart u).D.star).obj k₁))) ⟶
          (((constSh (F.chart u) (D.H u)).obj (op p₁)).obj k₁).obj.obj (op V₁) :=
        (toSheafify J (((constPre (F.chart u) (D.H u)).obj (op p₁)).obj k₁)).app (op V₁)
      let ts₂ : ((D.H u).obj (op p₂)).obj (op (V₁, op ((constWords (F.chart u).D.star).obj k₁))) ⟶
          (((constSh (F.chart u) (D.H u)).obj (op p₂)).obj k₁).obj.obj (op V₁) :=
        (toSheafify J (((constPre (F.chart u) (D.H u)).obj (op p₂)).obj k₁)).app (op V₁)
      change ((D.H u).map hp.op).app (op (V₂, op w₂)) ≫ (((D.H u).obj (op p₁)).map gs.op ≫ ts₁) =
        (((D.H u).obj (op p₂)).map gs.op ≫ ts₂) ≫
          (((constSh (F.chart u) (D.H u)).map hp.op).app k₁).hom.app (op V₁)
      have h1 : ((D.H u).map hp.op).app (op (V₂, op w₂)) ≫
          ((D.H u).obj (op p₁)).map gs.op =
          ((D.H u).obj (op p₂)).map gs.op ≫
            ((D.H u).map hp.op).app (op (V₁, op ((constWords (F.chart u).D.star).obj k₁))) :=
        (((D.H u).map hp.op).naturality gs.op).symm
      have h2 : ((D.H u).map hp.op).app (op (V₁, op ((constWords (F.chart u).D.star).obj k₁))) ≫
          ts₁ = ts₂ ≫ (((constSh (F.chart u) (D.H u)).map hp.op).app k₁).hom.app (op V₁) :=
        congrArg
          (fun η : ((constPre (F.chart u) (D.H u)).obj (op p₂)).obj k₁ ⟶
              (((constSh (F.chart u) (D.H u)).obj (op p₁)).obj k₁).obj ↦ η.app (op V₁))
          (toSheafify_naturality J (((constPre (F.chart u) (D.H u)).map hp.op).app k₁))
      rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
    | @FF V₁ V₂ w₁ w₂ g s =>
      let gs : (V₁, op w₁) ⟶ (V₂, op w₂) := (g, s.op)
      exact (((D.H u).map hp.op).naturality gs.op).symm

private def sec5s_structPre {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) : (ResObj F × Precision)ᵒᵖ ⥤ ModuleCat.{1} ShU where
  obj X := sec5s_levelObj D X.unop.2 X.unop.1
  map g := sec5s_precMap D _ g.unop.2 ≫ sec5s_levelMap D _ g.unop.1
  map_id X := by
    change sec5s_precMap D X.unop.1 (𝟙 X.unop.2) ≫ sec5s_levelMap D X.unop.2 (𝟙 X.unop.1) = 𝟙 _
    rw [sec5s_precMap_id, sec5s_levelMap_id, Category.id_comp]
  map_comp g₁ g₂ := by
    change sec5s_precMap D _ (g₂.unop.2 ≫ g₁.unop.2) ≫ sec5s_levelMap D _ (g₂.unop.1 ≫ g₁.unop.1) =
      (sec5s_precMap D _ g₁.unop.2 ≫ sec5s_levelMap D _ g₁.unop.1) ≫
        (sec5s_precMap D _ g₂.unop.2 ≫ sec5s_levelMap D _ g₂.unop.1)
    rw [← sec5s_precMap_comp, ← sec5s_levelMap_comp, Category.assoc,
      ← Category.assoc (sec5s_precMap D _ g₂.unop.2),
      sec5s_precMap_levelMap_comm, Category.assoc, Category.assoc]

private theorem sec5s_flagSlice_isSheaf.{t} {R : CommAlgCat.{0} S} {I : Type 1}
    (Q : ((fibreSpec R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ Type t)
    (hQ : Presieve.IsSheaf (flagProdTopology R I) Q) (w : Word I) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology (fibreSpec R)) ((flagSlice R I w).op ⋙ Q) := by
  intro V Sv hSv y hy
  have hT : Sv.functorPushforward (flagSlice R I w) ∈ flagProdTopology R I ((flagSlice R I w).obj V) :=
    (GrothendieckTopology.mem_sInf _ _).2 fun J hJ ↦ hJ V w Sv hSv
  have hpf : ∀ {Y : (fibreSpec R).AffineEtale × (Word I)ᵒᵖ} (g : Y ⟶ (flagSlice R I w).obj V),
      (Sv.functorPushforward (flagSlice R I w)).arrows g ↔ Sv.arrows g.1 := fun {Y} g ↦ by
    constructor
    · rintro ⟨_, _, k, hu, rfl⟩
      exact Sv.downward_closed hu k.1
    · intro hg
      exact ⟨Y.1, g.1, (𝟙 Y.1, g.2), hg,
        Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm⟩
  let liftM {Y : (fibreSpec R).AffineEtale × (Word I)ᵒᵖ} (g : Y ⟶ (flagSlice R I w).obj V) :
      Y ⟶ (flagSlice R I w).obj Y.1 := (𝟙 Y.1, g.2)
  let x : Presieve.FamilyOfElements Q (Sv.functorPushforward (flagSlice R I w)).arrows :=
    fun Y g hg ↦ Q.map (liftM g).op (y g.1 ((hpf g).1 hg))
  have hx : x.Compatible := by
    intro Y₁ Y₂ Z h₁ h₂ g₁ g₂ hg₁ hg₂ comm
    have hfac₁ : h₁ ≫ liftM g₁ = liftM (h₁ ≫ g₁) ≫ (flagSlice R I w).map h₁.1 :=
      Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _).symm
    have hfac₂ : h₂ ≫ liftM g₂ = liftM (h₂ ≫ g₂) ≫ (flagSlice R I w).map h₂.1 :=
      Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _).symm
    have hstep : ∀ {Y : (fibreSpec R).AffineEtale × (Word I)ᵒᵖ} (h : Z ⟶ Y)
        (g : Y ⟶ (flagSlice R I w).obj V)
        (hg : (Sv.functorPushforward (flagSlice R I w)).arrows g)
        (hfac : h ≫ liftM g = liftM (h ≫ g) ≫ (flagSlice R I w).map h.1),
        Q.map h.op (x g hg) =
          Q.map (liftM (h ≫ g)).op (((flagSlice R I w).op ⋙ Q).map h.1.op (y g.1 ((hpf g).1 hg))) := by
      intro Y h g hg hfac
      change (Q.map (liftM g).op ≫ Q.map h.op) _ = _
      rw [← Q.map_comp, ← op_comp, hfac, op_comp, Q.map_comp]
      rfl
    rw [hstep h₁ g₁ hg₁ hfac₁, hstep h₂ g₂ hg₂ hfac₂]
    have h1 : h₁.1 ≫ g₁.1 = h₂.1 ≫ g₂.1 := congrArg Prod.fst comm
    have h2 : liftM (h₁ ≫ g₁) = liftM (h₂ ≫ g₂) := congrArg liftM comm
    have hyc := hy h₁.1 h₂.1 ((hpf g₁).1 hg₁) ((hpf g₂).1 hg₂) h1
    rw [hyc, h2]
  obtain ⟨t, ht, huniq⟩ := hQ _ hT x hx
  refine ⟨t, ?_, ?_⟩
  · intro W u hu
    have hmem : (Sv.functorPushforward (flagSlice R I w)).arrows ((flagSlice R I w).map u) :=
      (hpf ((flagSlice R I w).map u)).2 hu
    refine (ht ((flagSlice R I w).map u) hmem).trans ?_
    change Q.map (𝟙 (op ((flagSlice R I w).obj W))) (y u hu) = y u hu
    rw [Q.map_id]
    rfl
  · intro t' ht'
    refine huniq t' fun Y g hg ↦ ?_
    have hfac : liftM g ≫ (flagSlice R I w).map g.1 = g :=
      Prod.ext (Category.id_comp _) (Category.comp_id _)
    refine (congrArg (fun k ↦ Q.map k.op t') hfac.symm).trans ?_
    refine (congrArg (fun m ↦ m t')
      (Q.map_comp ((flagSlice R I w).map g.1).op (liftM g).op)).trans ?_
    exact congrArg (Q.map (liftM g).op) (ht' g.1 ((hpf g).1 hg))

private theorem sec5s_H_slice_isSheaf {I : Type 1} (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (hH : IsHatLift c H) (p : Precision) (w : Word I) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology (fibreSpec c.R))
      ((flagSlice c.R I w).op ⋙ (H.obj (op p) ⋙ forget (ModuleCat.{1} ShU))) := by
  obtain ⟨e⟩ := hH
  have : c.toSite.IsContinuous (flagProdTopology c.R I) (siteTopology f) := c.toSite_isContinuous
  have hsh_seq : Presheaf.IsSheaf (flagProdTopology c.R I) ((seqSystem c).obj (op p)) :=
    ((c.toSite.sheafPushforwardContinuous (ModuleCat.{1} SU) (flagProdTopology c.R I)
      (siteTopology f)).obj ⟨_, structureSystem_isSheaf f (op p)⟩).2
  have hpresSU : PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{1} SU)) := inferInstance
  have hsh_seqT : Presieve.IsSheaf (flagProdTopology c.R I)
      ((seqSystem c).obj (op p) ⋙ forget (ModuleCat.{1} SU)) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf (flagProdTopology c.R I) _ (forget (ModuleCat.{1} SU))
        hsh_seq)
  have hsh_HT : Presieve.IsSheaf (flagProdTopology c.R I)
      (H.obj (op p) ⋙ forget (ModuleCat.{1} ShU)) :=
    Presieve.isSheaf_iso (flagProdTopology c.R I)
      (Functor.isoWhiskerRight (e.app (op p)).symm (forget (ModuleCat.{1} SU))) hsh_seqT
  exact sec5s_flagSlice_isSheaf _ hsh_HT w

private theorem sec5s_structPre_isSheaf (hf : Smooth f) {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) : Presheaf.IsSheaf (precTopology F) (sec5s_structPre D) := by
  refine (precLevel_isSheaf_iff hf F (ModuleCat.{1} ShU) (sec5s_structPre D)).2 fun p ↦ ?_
  have : HasLimitsOfSize.{1, 1} (ModuleCat.{1} ShU) := inferInstance
  have : PreservesLimitsOfSize.{1, 1} (forget (ModuleCat.{1} ShU)) := inferInstance
  have : PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{1} ShU)) := inferInstance
  refine (Presheaf.isSheaf_iff_isSheaf_comp (resTopology F) _ (forget (ModuleCat.{1} ShU))).2 ?_
  refine (isSheaf_iff_isSheaf_of_type _ _).2 ?_
  refine sec5s_isSheaf_of_slices _ (fun n ↦ ?_) (fun u ↦ ⟨fun n ↦ ?_, fun n ↦ ?_, fun k ↦ ?_, fun w ↦ ?_⟩)
  · have hsh : Presieve.IsSheaf (EtaleSite.thickening f 0).smallEtaleTopology
        (((D.EG.obj (precM.obj (op p))).obj n).obj ⋙ forget (ModuleCat.{1} ShU)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf (EtaleSite.thickening f 0).smallEtaleTopology _
          (forget (ModuleCat.{1} ShU)) ((D.EG.obj (precM.obj (op p))).obj n).2)
    let e : (((D.EG.obj (precM.obj (op p))).obj n).obj ⋙ forget (ModuleCat.{1} ShU)) ≅
        (sliceAt (gTotal F) n).op ⋙
          ((precCurry F (ModuleCat.{1} ShU)).obj (sec5s_structPre D)).obj (op p) ⋙
            forget (ModuleCat.{1} ShU) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
        show (forget (ModuleCat.{1} ShU)).map (((D.EG.obj (precM.obj (op p))).obj n).obj.map g) ≫
            𝟙 _ =
          𝟙 _ ≫ (forget (ModuleCat.{1} ShU)).map (sec5s_precMap D (.G V₁.unop n) (𝟙 p) ≫
            (((D.EG.obj (precM.obj (op p))).map (𝟙 n)).hom.app V₁ ≫
              ((D.EG.obj (precM.obj (op p))).obj n).obj.map g))
        rw [Category.comp_id, Category.id_comp]
        apply congrArg (forget (ModuleCat.{1} ShU)).map
        rw [sec5s_precMap_id, Category.id_comp, (D.EG.obj (precM.obj (op p))).map_id]
        exact (Category.id_comp _).symm
    exact Presieve.isSheaf_iso _ e hsh
  · have hsh : Presieve.IsSheaf (Scheme.AffineEtale.topology _)
        ((((D.EB u).obj (precM.obj (op p))).obj n).obj ⋙ forget (ModuleCat.{1} ShU)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)) _
          (forget (ModuleCat.{1} ShU)) (((D.EB u).obj (precM.obj (op p))).obj n).2)
    let e : ((((D.EB u).obj (precM.obj (op p))).obj n).obj ⋙ forget (ModuleCat.{1} ShU)) ≅
        (sliceAt (bTotal F u) n).op ⋙
          ((precCurry F (ModuleCat.{1} ShU)).obj (sec5s_structPre D)).obj (op p) ⋙
            forget (ModuleCat.{1} ShU) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
        show (forget (ModuleCat.{1} ShU)).map ((((D.EB u).obj (precM.obj (op p))).obj n).obj.map g) ≫
            𝟙 _ =
          𝟙 _ ≫ (forget (ModuleCat.{1} ShU)).map (sec5s_precMap D (.ch u (.B V₁.unop n)) (𝟙 p) ≫
            ((((D.EB u).obj (precM.obj (op p))).map (𝟙 n)).hom.app V₁ ≫
              (((D.EB u).obj (precM.obj (op p))).obj n).obj.map g))
        rw [Category.comp_id, Category.id_comp]
        apply congrArg (forget (ModuleCat.{1} ShU)).map
        rw [sec5s_precMap_id, Category.id_comp, ((D.EB u).obj (precM.obj (op p))).map_id]
        exact (Category.id_comp _).symm
    exact Presieve.isSheaf_iso _ e hsh
  · have hsh : Presieve.IsSheaf (Scheme.AffineEtale.topology _)
        ((((D.EC u).obj (precM.obj (op p))).obj n).obj ⋙ forget (ModuleCat.{1} ShU)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)) _
          (forget (ModuleCat.{1} ShU)) (((D.EC u).obj (precM.obj (op p))).obj n).2)
    let e : ((((D.EC u).obj (precM.obj (op p))).obj n).obj ⋙ forget (ModuleCat.{1} ShU)) ≅
        (sliceAt (cTotal F u) n).op ⋙
          ((precCurry F (ModuleCat.{1} ShU)).obj (sec5s_structPre D)).obj (op p) ⋙
            forget (ModuleCat.{1} ShU) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
        show (forget (ModuleCat.{1} ShU)).map ((((D.EC u).obj (precM.obj (op p))).obj n).obj.map g) ≫
            𝟙 _ =
          𝟙 _ ≫ (forget (ModuleCat.{1} ShU)).map (sec5s_precMap D (.ch u (.C V₁.unop n)) (𝟙 p) ≫
            ((((D.EC u).obj (precM.obj (op p))).map (𝟙 n)).hom.app V₁ ≫
              (((D.EC u).obj (precM.obj (op p))).obj n).obj.map g))
        rw [Category.comp_id, Category.id_comp]
        apply congrArg (forget (ModuleCat.{1} ShU)).map
        rw [sec5s_precMap_id, Category.id_comp, ((D.EC u).obj (precM.obj (op p))).map_id]
        exact (Category.id_comp _).symm
    exact Presieve.isSheaf_iso _ e hsh
  · have hsh : Presieve.IsSheaf (Scheme.AffineEtale.topology _)
        ((((constSh (F.chart u) (D.H u)).obj (op p)).obj k).obj ⋙ forget (ModuleCat.{1} ShU)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf (Scheme.AffineEtale.topology (fibreSpec (F.chart u).R)) _
          (forget (ModuleCat.{1} ShU)) (((constSh (F.chart u) (D.H u)).obj (op p)).obj k).2)
    let e : ((((constSh (F.chart u) (D.H u)).obj (op p)).obj k).obj ⋙ forget (ModuleCat.{1} ShU)) ≅
        (sliceAt (sTotal F u) k).op ⋙
          ((precCurry F (ModuleCat.{1} ShU)).obj (sec5s_structPre D)).obj (op p) ⋙
            forget (ModuleCat.{1} ShU) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
        show (forget (ModuleCat.{1} ShU)).map ((((constSh (F.chart u) (D.H u)).obj (op p)).obj k).obj.map g) ≫
            𝟙 _ =
          𝟙 _ ≫ (forget (ModuleCat.{1} ShU)).map (sec5s_precMap D (.ch u (.S V₁.unop k)) (𝟙 p) ≫
            ((((constSh (F.chart u) (D.H u)).obj (op p)).map (𝟙 k)).hom.app V₁ ≫
              (((constSh (F.chart u) (D.H u)).obj (op p)).obj k).obj.map g))
        rw [Category.comp_id, Category.id_comp]
        apply congrArg (forget (ModuleCat.{1} ShU)).map
        rw [sec5s_precMap_id, Category.id_comp, ((constSh (F.chart u) (D.H u)).obj (op p)).map_id]
        exact (Category.id_comp _).symm
    exact Presieve.isSheaf_iso _ e hsh
  · have hsh := sec5s_H_slice_isSheaf (F.chart u) (D.H u) (D.hH u) p w
    let e : ((flagSlice (F.chart u).R (F.I u) w).op ⋙ ((D.H u).obj (op p) ⋙ forget (ModuleCat.{1} ShU))) ≅
        (sliceAt (fTotal F u) w).op ⋙
          ((precCurry F (ModuleCat.{1} ShU)).obj (sec5s_structPre D)).obj (op p) ⋙
            forget (ModuleCat.{1} ShU) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
        let gm : (V₂.unop, op w) ⟶ (V₁.unop, op w) := (g.unop, 𝟙 (op w))
        show (forget (ModuleCat.{1} ShU)).map (((D.H u).obj (op p)).map gm.op) ≫ 𝟙 _ =
          𝟙 _ ≫ (forget (ModuleCat.{1} ShU)).map (sec5s_precMap D (.ch u (.F V₁.unop w)) (𝟙 p) ≫
            ((D.H u).obj (op p)).map gm.op)
        rw [Category.comp_id, Category.id_comp]
        apply congrArg (forget (ModuleCat.{1} ShU)).map
        rw [sec5s_precMap_id]
        exact (Category.id_comp _).symm
    exact Presieve.isSheaf_iso _ e hsh

end Sec5sStructHelpers

/-- Paper: Complete Definition A.5.8.11, p. 552, ADI TeX lines 4976–4986 ("They define one sheaf `𝒪^res_{m,N}` on
`𝒫_X^res`"), and Definition 5.8.12, p. 73. For `X` smooth over `S` and resolution data `D`, the
structure module on the site with precisions exists. -/
theorem exists_precisionStructure (_hf : Smooth f) (F : ResolutionCover f) (M : GlobalModel f)
    (D : ResolutionData F M) : ∃ O, IsPrecisionStructure D O := by
  let O : Sheaf (precTopology F) (ModuleCat.{1} ShU) :=
    ⟨sec5s_structPre D, sec5s_structPre_isSheaf _hf D⟩
  let P := (precCurry F (ModuleCat.{1} ShU)).obj O.obj
  let iG : P ⋙ (Functor.whiskeringLeft _ _ _).obj (gTotal F).op ⋙ curryWords _ _ _ ≅
      precM ⋙ D.EG ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _) :=
    NatIso.ofComponents
      (fun p ↦ NatIso.ofComponents
        (fun n ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
          show (sec5s_precMap D (.G V₁.unop n) (𝟙 p.unop) ≫
              (((D.EG.obj (precM.obj (op p.unop))).map (𝟙 n)).hom.app V₁ ≫
                ((D.EG.obj (precM.obj (op p.unop))).obj n).obj.map g)) ≫ 𝟙 _ =
            𝟙 _ ≫ ((D.EG.obj (precM.obj (op p.unop))).obj n).obj.map g
          rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, Category.id_comp,
            (D.EG.obj (precM.obj (op p.unop))).map_id]
          exact Category.id_comp _)
        fun {n₁ n₂} s ↦ by
          apply NatTrans.ext
          funext V
          cases V with
          | op V =>
            show (sec5s_precMap D (.G V n₁) (𝟙 p.unop) ≫
                (((D.EG.obj (precM.obj (op p.unop))).map s).hom.app (op V) ≫
                  ((D.EG.obj (precM.obj (op p.unop))).obj n₂).obj.map (𝟙 V).op)) ≫ 𝟙 _ =
              𝟙 _ ≫ ((D.EG.obj (precM.obj (op p.unop))).map s).hom.app (op V)
            rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, op_id,
              ((D.EG.obj (precM.obj (op p.unop))).obj n₂).obj.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _))
      fun {p₁ p₂} hp ↦ by
        apply NatTrans.ext
        funext n
        apply NatTrans.ext
        funext V
        cases V with
        | op V =>
          show (sec5s_precMap D (.G V n) hp.unop ≫ sec5s_levelMap D p₂.unop (𝟙 (ResObj.G V n))) ≫
              𝟙 _ = 𝟙 _ ≫ ((D.EG.map (precM.map hp)).app n).hom.app (op V)
          rw [Category.comp_id, Category.id_comp, sec5s_levelMap_id, Category.comp_id]
          rfl
  let iB (u : F.κ) : P ⋙ (Functor.whiskeringLeft _ _ _).obj (bTotal F u).op ⋙ curryWords _ _ _ ≅
      precM ⋙ D.EB u ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _) :=
    NatIso.ofComponents
      (fun p ↦ NatIso.ofComponents
        (fun n ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
          show (sec5s_precMap D (.ch u (.B V₁.unop n)) (𝟙 p.unop) ≫
              ((((D.EB u).obj (precM.obj (op p.unop))).map (𝟙 n)).hom.app V₁ ≫
                (((D.EB u).obj (precM.obj (op p.unop))).obj n).obj.map g)) ≫ 𝟙 _ =
            𝟙 _ ≫ (((D.EB u).obj (precM.obj (op p.unop))).obj n).obj.map g
          rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, Category.id_comp,
            ((D.EB u).obj (precM.obj (op p.unop))).map_id]
          exact Category.id_comp _)
        fun {n₁ n₂} s ↦ by
          apply NatTrans.ext
          funext V
          cases V with
          | op V =>
            show (sec5s_precMap D (.ch u (.B V n₁)) (𝟙 p.unop) ≫
                ((((D.EB u).obj (precM.obj (op p.unop))).map s).hom.app (op V) ≫
                  (((D.EB u).obj (precM.obj (op p.unop))).obj n₂).obj.map (𝟙 V).op)) ≫ 𝟙 _ =
              𝟙 _ ≫ (((D.EB u).obj (precM.obj (op p.unop))).map s).hom.app (op V)
            rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, op_id,
              (((D.EB u).obj (precM.obj (op p.unop))).obj n₂).obj.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _))
      fun {p₁ p₂} hp ↦ by
        apply NatTrans.ext
        funext n
        apply NatTrans.ext
        funext V
        cases V with
        | op V =>
          show (sec5s_precMap D (.ch u (.B V n)) hp.unop ≫
              sec5s_levelMap D p₂.unop (𝟙 (ResObj.ch u (.B V n)))) ≫ 𝟙 _ =
            𝟙 _ ≫ (((D.EB u).map (precM.map hp)).app n).hom.app (op V)
          rw [Category.comp_id, Category.id_comp, sec5s_levelMap_id, Category.comp_id]
          rfl
  let iC (u : F.κ) : P ⋙ (Functor.whiskeringLeft _ _ _).obj (cTotal F u).op ⋙ curryWords _ _ _ ≅
      precM ⋙ D.EC u ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _) :=
    NatIso.ofComponents
      (fun p ↦ NatIso.ofComponents
        (fun n ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
          show (sec5s_precMap D (.ch u (.C V₁.unop n)) (𝟙 p.unop) ≫
              ((((D.EC u).obj (precM.obj (op p.unop))).map (𝟙 n)).hom.app V₁ ≫
                (((D.EC u).obj (precM.obj (op p.unop))).obj n).obj.map g)) ≫ 𝟙 _ =
            𝟙 _ ≫ (((D.EC u).obj (precM.obj (op p.unop))).obj n).obj.map g
          rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, Category.id_comp,
            ((D.EC u).obj (precM.obj (op p.unop))).map_id]
          exact Category.id_comp _)
        fun {n₁ n₂} s ↦ by
          apply NatTrans.ext
          funext V
          cases V with
          | op V =>
            show (sec5s_precMap D (.ch u (.C V n₁)) (𝟙 p.unop) ≫
                ((((D.EC u).obj (precM.obj (op p.unop))).map s).hom.app (op V) ≫
                  (((D.EC u).obj (precM.obj (op p.unop))).obj n₂).obj.map (𝟙 V).op)) ≫ 𝟙 _ =
              𝟙 _ ≫ (((D.EC u).obj (precM.obj (op p.unop))).map s).hom.app (op V)
            rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, op_id,
              (((D.EC u).obj (precM.obj (op p.unop))).obj n₂).obj.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _))
      fun {p₁ p₂} hp ↦ by
        apply NatTrans.ext
        funext n
        apply NatTrans.ext
        funext V
        cases V with
        | op V =>
          show (sec5s_precMap D (.ch u (.C V n)) hp.unop ≫
              sec5s_levelMap D p₂.unop (𝟙 (ResObj.ch u (.C V n)))) ≫ 𝟙 _ =
            𝟙 _ ≫ (((D.EC u).map (precM.map hp)).app n).hom.app (op V)
          rw [Category.comp_id, Category.id_comp, sec5s_levelMap_id, Category.comp_id]
          rfl
  let iS (u : F.κ) : P ⋙ (Functor.whiskeringLeft _ _ _).obj (sTotal F u).op ⋙ curryWords _ _ _ ≅
      constSh (F.chart u) (D.H u) ⋙ (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf _ _) :=
    NatIso.ofComponents
      (fun p ↦ NatIso.ofComponents
        (fun k ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {V₁ V₂} g ↦ by
          show (sec5s_precMap D (.ch u (.S V₁.unop k)) (𝟙 p.unop) ≫
              ((((constSh (F.chart u) (D.H u)).obj (op p.unop)).map (𝟙 k)).hom.app V₁ ≫
                (((constSh (F.chart u) (D.H u)).obj (op p.unop)).obj k).obj.map g)) ≫ 𝟙 _ =
            𝟙 _ ≫ (((constSh (F.chart u) (D.H u)).obj (op p.unop)).obj k).obj.map g
          rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, Category.id_comp,
            ((constSh (F.chart u) (D.H u)).obj (op p.unop)).map_id]
          exact Category.id_comp _)
        fun {k₁ k₂} s ↦ by
          apply NatTrans.ext
          funext V
          cases V with
          | op V =>
            show (sec5s_precMap D (.ch u (.S V k₁)) (𝟙 p.unop) ≫
                ((((constSh (F.chart u) (D.H u)).obj (op p.unop)).map s).hom.app (op V) ≫
                  (((constSh (F.chart u) (D.H u)).obj (op p.unop)).obj k₂).obj.map (𝟙 V).op)) ≫ 𝟙 _ =
              𝟙 _ ≫ (((constSh (F.chart u) (D.H u)).obj (op p.unop)).map s).hom.app (op V)
            rw [Category.comp_id, Category.id_comp, sec5s_precMap_id, op_id,
              (((constSh (F.chart u) (D.H u)).obj (op p.unop)).obj k₂).obj.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _))
      fun {p₁ p₂} hp ↦ by
        apply NatTrans.ext
        funext k
        apply NatTrans.ext
        funext V
        cases V with
        | op V =>
          show (sec5s_precMap D (.ch u (.S V k)) hp.unop ≫
              sec5s_levelMap D p₂.unop (𝟙 (ResObj.ch u (.S V k)))) ≫ 𝟙 _ =
            𝟙 _ ≫ (((constSh (F.chart u) (D.H u)).map hp).app k).hom.app (op V)
          rw [Category.comp_id, Category.id_comp, sec5s_levelMap_id, Category.comp_id]
          rfl
  let iF (u : F.κ) : P ⋙ (Functor.whiskeringLeft _ _ _).obj (fTotal F u).op ≅ D.H u :=
    NatIso.ofComponents
      (fun p ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X₁ X₂} g ↦ by
        show (sec5s_precMap D (.ch u (.F X₁.unop.1 X₁.unop.2.unop)) (𝟙 p.unop) ≫
            ((D.H u).obj (op p.unop)).map g) ≫ 𝟙 _ =
          𝟙 _ ≫ ((D.H u).obj (op p.unop)).map g
        rw [Category.comp_id, Category.id_comp, sec5s_precMap_id]
        exact Category.id_comp _)
      fun {p₁ p₂} hp ↦ by
        apply NatTrans.ext
        funext X
        show (sec5s_precMap D (.ch u (.F X.unop.1 X.unop.2.unop)) hp.unop ≫
            sec5s_levelMap D p₂.unop (𝟙 (ResObj.ch u (.F X.unop.1 X.unop.2.unop)))) ≫ 𝟙 _ =
          𝟙 _ ≫ ((D.H u).map hp).app X
        rw [Category.comp_id, Category.id_comp, sec5s_levelMap_id, Category.comp_id]
        rfl
  refine ⟨O, iG, iB, iC, iS, iF, ?_, ?_, ?_, ?_⟩
  · intro u p n V
    change 𝟙 _ ≫ (((D.Φ u).app (precM.obj (op p))).app n).hom.app (op V) =
      (sec5s_precMap D (.G ((chartGeom (F.chart u)).obj V) n) (𝟙 p) ≫
        (((D.EG.obj (precM.obj (op p))).map (𝟙 n)).hom.app (op ((chartGeom (F.chart u)).obj V)) ≫
          ((D.EG.obj (precM.obj (op p))).obj n).obj.map (𝟙 ((chartGeom (F.chart u)).obj V)).op ≫
          (((D.Φ u).app (precM.obj (op p))).app n).hom.app (op V))) ≫ 𝟙 _
    rw [sec5s_precMap_id, (D.EG.obj (precM.obj (op p))).map_id, op_id,
      ((D.EG.obj (precM.obj (op p))).obj n).obj.map_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
    exact (Category.id_comp _).symm
  · intro u p n V
    change 𝟙 _ ≫ (((D.Ψ u).app (precM.obj (op p))).app n).hom.app (op V) =
      (sec5s_precMap D (.ch u (.C V n)) (𝟙 p) ≫
        ((((D.EC u).obj (precM.obj (op p))).map (𝟙 n)).hom.app (op V) ≫
          (((D.EC u).obj (precM.obj (op p))).obj n).obj.map (𝟙 V).op ≫
          (((D.Ψ u).app (precM.obj (op p))).app n).hom.app (op V))) ≫ 𝟙 _
    rw [sec5s_precMap_id, ((D.EC u).obj (precM.obj (op p))).map_id, op_id,
      (((D.EC u).obj (precM.obj (op p))).obj n).obj.map_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
    exact (Category.id_comp _).symm
  · intro u p k V
    change (sec5s_precMap D (.ch u (.C V (deltaJ.obj k))) (𝟙 p) ≫
        ((((D.EC u).obj (precM.obj (op p))).map (𝟙 (deltaJ.obj k))).hom.app (op V) ≫
          (((D.EC u).obj (precM.obj (op p))).obj (deltaJ.obj k)).obj.map (𝟙 V).op ≫
          ((((D.αC u).app (precM.obj (op p))).app k) ≫
            (constProj (F.chart u) (D.H u) p).app k).hom.app (op V))) ≫ 𝟙 _ =
      𝟙 _ ≫ ((((D.αC u).app (precM.obj (op p))).app k) ≫
        (constProj (F.chart u) (D.H u) p).app k).hom.app (op V)
    rw [sec5s_precMap_id, ((D.EC u).obj (precM.obj (op p))).map_id, op_id,
      (((D.EC u).obj (precM.obj (op p))).obj (deltaJ.obj k)).obj.map_id, Category.id_comp,
      Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  · intro u p k V
    change (sec5s_precMap D (.ch u (.F V ((constWords (F.chart u).D.star).obj k))) (𝟙 p) ≫
        (((D.H u).obj (op p)).map (𝟙 (op (V, op ((constWords (F.chart u).D.star).obj k)))) ≫
          (toSheafify (Scheme.AffineEtale.topology _)
            (((constPre (F.chart u) (D.H u)).obj (op p)).obj k)).app (op V))) ≫ 𝟙 _ =
      𝟙 _ ≫ (toSheafify (Scheme.AffineEtale.topology _)
        (((constPre (F.chart u) (D.H u)).obj (op p)).obj k)).app (op V)
    rw [sec5s_precMap_id, ((D.H u).obj (op p)).map_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
    exact (Category.id_comp _).symm

/-- Paper: Complete Definition A.5.8.12, p. 552, and Proposition 5.8.13, proof, p. 74 ("By (ADI 5.8.10) the value
at `(T, m, N)` is killed by `hᵐ`"). The values of a sheaf `𝒪` on `𝒫_X^prec` at precision `(m, N)` are
killed by `hᵐ`. -/
@[expose] def PrecisionBound (F : ResolutionCover f) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU)) :
    Prop :=
  ∀ (p : Precision) (T : ResObj F), (hShU ^ (p.m : ℕ)) • 𝟙 (O.obj.obj (op (T, p))) = 0

section Sec5sBoundHelpers

open scoped TensorProduct

private theorem sec5s_killed_of_iso {A B : ModuleCat.{1} ShU} (e : A ≅ B) (r : ShU)
    (hB : r • 𝟙 B = 0) : r • 𝟙 A = 0 := by
  calc r • 𝟙 A = r • (e.hom ≫ e.inv) := by rw [e.hom_inv_id]
    _ = e.hom ≫ (r • 𝟙 B) ≫ e.inv := by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    _ = 0 := by rw [hB, Limits.zero_comp, Limits.comp_zero]

private theorem sec5s_killed_of_iso_sheaf {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    {G₁ G₂ : Sheaf J (ModuleCat.{1} ShU)} (e : G₁ ≅ G₂) (r : ShU) (h₂ : r • 𝟙 G₂ = 0) :
    r • 𝟙 G₁ = 0 := by
  calc r • 𝟙 G₁ = r • (e.hom ≫ e.inv) := by rw [e.hom_inv_id]
    _ = e.hom ≫ (r • 𝟙 G₂) ≫ e.inv := by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    _ = 0 := by rw [h₂, Limits.zero_comp, Limits.comp_zero]

private theorem sec5s_killed_of_isNormalization {B : Type 1} [Category.{0} B]
    {J : GrothendieckTopology B}
    {L : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ}
    {E : CosimplicialObject (Sheaf J (ModuleCat.{1} ShU))}
    {ι : L ⟶ semiAlt (deltaJ ⋙ E)} (hι : IsNormalization E ι) (r : ShU)
    (hL : ∀ i : ℕ, r • 𝟙 (L.X i) = 0) (k : SimplexCategory) (V : B) :
    r • 𝟙 ((E.obj k).obj.obj (op V)) = 0 := by
  let Φ₁ : E ⟶ E :=
    { app := fun m ↦ r • 𝟙 (E.obj m)
      naturality := fun _ _ g ↦ by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] }
  let Φ₂ : E ⟶ E := 0
  have h1 : ι ≫ semiAltMap (Functor.whiskerLeft deltaJ Φ₁) = (0 : L ⟶ L) ≫ ι := by
    ext i : 1
    show ι.f i ≫ (r • 𝟙 ((semiAlt (deltaJ ⋙ E)).X i)) = (0 : L.X i ⟶ L.X i) ≫ ι.f i
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp (ι.f i), ← Linear.smul_comp,
      hL i, Limits.zero_comp, Limits.zero_comp]
  have h2 : ι ≫ semiAltMap (Functor.whiskerLeft deltaJ Φ₂) = (0 : L ⟶ L) ≫ ι := by
    ext i : 1
    show ι.f i ≫ 0 = (0 : L.X i ⟶ L.X i) ≫ ι.f i
    rw [Limits.comp_zero, Limits.zero_comp]
  obtain ⟨Φ, -, huniq⟩ := (exists_normalization L).2 (0 : L ⟶ L) E ι E ι hι hι
  have heq : Φ₁ = Φ₂ := (huniq Φ₁ h1).trans (huniq Φ₂ h2).symm
  have happ : Φ₁.app k = Φ₂.app k := congrArg (fun η : E ⟶ E ↦ η.app k) heq
  exact congrArg (fun g : E.obj k ⟶ E.obj k ↦ g.hom.app (op V)) happ

private theorem sec5s_killed_extend_inv {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    (K : CochainComplex (Sheaf J (ModuleCat.{1} ShU)) ℕ) (r : ShU)
    (hK : ∀ i : ℤ, r • 𝟙 (((ComplexShape.embeddingUpNat.extendFunctor _).obj K).X i) = 0)
    (i : ℕ) : r • 𝟙 (K.X i) = 0 :=
  sec5s_killed_of_iso_sheaf
    (K.extendXIso (e := ComplexShape.embeddingUpNat) (i := i) (i' := (i : ℤ)) rfl).symm
    r (hK (i : ℤ))

private theorem sec5s_structureSystem_torsion (hf : Smooth f) (p : Precision) (T : SiteTriple f)
    (x : ((structureSystem f).obj (op p)).obj (op T)) : (h ^ p.m : S) • x = 0 := by
  obtain ⟨-, hkill, e, he, -, -⟩ := structureSystem_spec f hf
  obtain ⟨s, hs, hM⟩ := hkill p T
  obtain ⟨Cs, _, π, hl⟩ := exists_etaleLift T.T hs T.V
  have key : ∀ t : Cs ⊗[T.A] structureModule T.T p.m p.N,
      algebraMap S T.A (h ^ p.m) • t = 0 := by
    intro t
    refine TensorProduct.inductionOn t (fun c y ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hy : (h ^ p.m : S) • y = 0 :=
        structureModule_torsion (R := T.R) ⟨T.A, T.T⟩ p.m p.N y
      rw [← TensorProduct.tmul_smul, algebraMap_smul, hy, TensorProduct.tmul_zero]
    · rw [smul_add, ha, hb, add_zero]
  apply (e (op p) T s Cs π hs hl hM).injective
  rw [he, key, map_zero]

private theorem sec5s_killed_H (hf : Smooth f) {I : Type 1} (c : FlagChart f I)
    (H : Precisionᵒᵖ ⥤ (((fibreSpec c.R).AffineEtale × (Word I)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} ShU))
    (hH : IsHatLift c H) (p : Precision) (V : (fibreSpec c.R).AffineEtale) (w : Word I) :
    (hShU ^ (p.m : ℕ)) • 𝟙 ((H.obj (op p)).obj (op (V, op w))) = 0 := by
  obtain ⟨e⟩ := hH
  let e₀ := (e.app (op p)).app (op (V, op w))
  ext x
  show (hShU ^ (p.m : ℕ)) • x = 0
  have hpow : hShU ^ (p.m : ℕ) = hatIn (hSU ^ (p.m : ℕ)) :=
    (map_pow hatIn hSU p.m).symm
  let A : ModuleCat.{1} SU :=
    (ModuleCat.restrictScalars hatIn).obj ((H.obj (op p)).obj (op (V, op w)))
  let x' : A := x
  have hsmul : (hShU ^ (p.m : ℕ)) • x = (hSU ^ (p.m : ℕ)) • x' := by
    rw [hpow]
    rfl
  have hzero : e₀.hom.hom ((hShU ^ (p.m : ℕ)) • x) = 0 := by
    rw [hsmul, map_smul]
    apply ULift.ext
    show (downSU (hSU ^ (p.m : ℕ))) • (e₀.hom.hom x').down = 0
    have hdown : downSU (hSU ^ (p.m : ℕ)) = (h ^ p.m : S) := by
      rw [map_pow]
      rfl
    rw [hdown]
    exact sec5s_structureSystem_torsion hf p (c.triple V w) (e₀.hom.hom x').down
  have hinj : e₀.inv.hom (e₀.hom.hom ((hShU ^ (p.m : ℕ)) • x)) = (hShU ^ (p.m : ℕ)) • x :=
    congrArg (fun g : A ⟶ A ↦ g.hom ((hShU ^ (p.m : ℕ)) • x)) e₀.hom_inv_id
  rw [← hinj, hzero, map_zero]
  rfl

private theorem sec5s_killed_sheafify {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (P : Bᵒᵖ ⥤ ModuleCat.{1} ShU) (r : ShU) (hP : ∀ V : B, r • 𝟙 (P.obj (op V)) = 0) (V : B) :
    r • 𝟙 (((presheafToSheaf J (ModuleCat.{1} ShU)).obj P).obj.obj (op V)) = 0 := by
  let G := (presheafToSheaf J (ModuleCat.{1} ShU)).obj P
  have hG : (r • 𝟙 G).hom = (0 : G ⟶ G).hom := by
    refine sheafify_hom_ext J (r • 𝟙 G).hom (0 : G ⟶ G).hom G.2 ?_
    ext W : 2
    show (toSheafify J P).app W ≫ (r • 𝟙 (G.obj.obj W)) = (toSheafify J P).app W ≫ 0
    rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp ((toSheafify J P).app W),
      ← Linear.smul_comp, hP W.unop, Limits.zero_comp, Limits.comp_zero]
  exact congrArg (fun η : G.obj ⟶ G.obj ↦ η.app (op V)) hG

end Sec5sBoundHelpers

/-- Paper: Complete Proposition A.5.8.13, proof, p. 553 ("By (ADI 5.8.10) the value at `(T, m, N)` is killed by
`hᵐ`"). For `X` smooth over `S`, the structure module of resolution data is killed by `hᵐ` at every
precision `(m, N)` (all its values are `A_m`-modules: the killed towers `Γ(C_m)`, `Γ(I_{U,m})`,
`Γ(L_{U,m})` and the sequence sheaves at precision `(m, N)`). -/
theorem precisionBound_of_structure (_hf : Smooth f) {F : ResolutionCover f} {M : GlobalModel f}
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (_hO : IsPrecisionStructure D O) : PrecisionBound F O := by
  obtain ⟨iG, iB, iC, iS, iF, -, -, -, -⟩ := _hO
  intro p T
  have hpm : p.m - 1 + 1 = p.m := Nat.sub_add_cancel p.1.pos
  cases T with
  | G V k =>
    obtain ⟨hc, -⟩ := D.hC
    have hL : ∀ i : ℕ, (hShU ^ (p.m : ℕ)) • 𝟙 ((D.C.obj (op (p.m - 1))).X i) = 0 := fun i ↦ by
      rw [← hpm]
      exact sec5s_killed_extend_inv (D.C.obj (op (p.m - 1))) (hShU ^ (p.m - 1 + 1)) (hc (p.m - 1)) i
    have hE := sec5s_killed_of_isNormalization (D.nG (op (p.m - 1))) (hShU ^ (p.m : ℕ)) hL k V
    exact sec5s_killed_of_iso (((iG.app (op p)).app k).app (op V)) _ hE
  | ch u Q₀ =>
    rcases Q₀ with ⟨V, k⟩ | ⟨V, k⟩ | ⟨V, k⟩ | ⟨V, w⟩
    · have hL : ∀ i : ℕ, (hShU ^ (p.m : ℕ)) • 𝟙 (((D.roof u).I.obj (op (p.m - 1))).X i) = 0 :=
        fun i ↦ by
          rw [← hpm]
          exact (D.roof u).kill (p.m - 1) i
      have hE := sec5s_killed_of_isNormalization (D.nB u (op (p.m - 1))) (hShU ^ (p.m : ℕ)) hL k V
      exact sec5s_killed_of_iso ((((iB u).app (op p)).app k).app (op V)) _ hE
    · have hL : ∀ i : ℕ, (hShU ^ (p.m : ℕ)) •
          𝟙 (((locTowerNat (F.chart u) (D.H u)).obj (op (p.m - 1))).X i) = 0 := fun i ↦ by
        rw [← hpm]
        exact sec5s_killed_extend_inv ((locTowerNat (F.chart u) (D.H u)).obj (op (p.m - 1)))
          (hShU ^ (p.m - 1 + 1)) (D.hl u (p.m - 1)) i
      have hE := sec5s_killed_of_isNormalization (D.nC u (op (p.m - 1))).1 (hShU ^ (p.m : ℕ)) hL k V
      exact sec5s_killed_of_iso ((((iC u).app (op p)).app k).app (op V)) _ hE
    · have hS := sec5s_killed_sheafify (Scheme.AffineEtale.topology _)
        (((constPre (F.chart u) (D.H u)).obj (op p)).obj k) (hShU ^ (p.m : ℕ))
        (fun W ↦ sec5s_killed_H _hf (F.chart u) (D.H u) (D.hH u) p W ((constWords _).obj k)) V
      exact sec5s_killed_of_iso ((((iS u).app (op p)).app k).app (op V)) _ hS
    · have hF := sec5s_killed_H _hf (F.chart u) (D.H u) (D.hH u) p V w
      exact sec5s_killed_of_iso (((iF u).app (op p)).app (op (V, op w))) _ hF

end StructureModule

end Masullo.ADI.Globalization
