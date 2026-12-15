module

public import Masullo.AppendixA.Globalisation.TowerResolutions
import Masullo.AppendixA.Globalisation.ResolutionSite_Imports

/-! Complete, Appendix A.

ADI v1, §5.8, pp. 72–73 (TeX lines 4936–4975): the site of resolutions `𝒫_X^res`, Definition
5.8.9 (`def:i46-resolved-site`, TeX 4936–4950), and Lemma 5.8.10 (`lem:i46-resolution-cover`, TeX
4951–4975). The projection `π` to `(X₀)_ét` and its adjunction are in `Sec5s`.

Construction. For a single chart `U` the index category is `G → B_U ← C_U → S_U ← F_U` (arrows in
the direction of the coefficient maps); with several charts one copy per chart, glued at `G`. The
fibre categories are `(X₀)_étᵒᵖ × Δ` at `G`, `(U₀)_étᵒᵖ × Δ` at `B_U, C_U`, `(U₀)_étᵒᵖ × Δ_inj` at
`S_U` and `(U₀)_étᵒᵖ × W_U` at `F_U`, with the transition functors `t_{ik}` of TeX 4972–4975. The
site is the opposite of the total category. We write the site directly (`ResObj`): an arrow
`P → Q` of the site is an arrow `Q → P` of the total category, so
* within an index, an arrow `(V, n) → (V', n')` is a geometric map `V → V'` and a simplex map
  `n' → n` (contravariant in the simplex coordinate);
* over `G → B_U` (site direction `B_U → G`): `(V, n) → (W, n')` is `V → U₀ → X₀ ⟶ W` in `(X₀)_ét`
  and `n' → n`; over `C_U → B_U` the identity functors; over `C_U → S_U` (site direction
  `S_U → C_U`): `(V, k) → (V', n)` is `V → V'` and `n → j(k)` in `Δ`; over `F_U → S_U`:
  `(V, k) → (V', w)` is `V → V'` and `w → ι_U(k)` in `W_U`.
There are no composable pairs of non-identity index arrows, so composition is computed in the
fibres.

Deviation (whole file), as in `Sec5j`–`Sec5m`: over a chart the geometric parameter is an affine
étale `V → U₀` (a dense subsite of `(U₀)_ét`, Mathlib `Scheme.AffineEtale.sheafEquiv`); at `G` it is
an arbitrary étale `X₀`-scheme. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-! ### The part of the site over one chart -/

section ChartPart

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

/-- Paper: Complete Definition A.5.8.9, p. 551. The geometric functor `V ↦ (V → U₀ → X₀)` from the affine étale
site of `U₀` to `(X₀)_ét` (the transition functor `t_{G B_U}` in the geometric parameter). -/
@[expose] def chartGeom (c : FlagChart f I) :
    (fibreSpec c.R).AffineEtale ⥤ (EtaleSite.thickening f 0).Etale :=
  Scheme.AffineEtale.Spec (fibreSpec c.R) ⋙ c.slice

/-- Paper: Complete Definition A.5.8.9, p. 551, display (A.5.8.8). The objects of the site of resolutions over
the four indices `B_U, C_U, S_U, F_U` of a chart: an affine étale `V → U₀` with a simplex `[n] ∈ Δ`
(at `B_U, C_U`), an ordinal `[k] ∈ Δ_inj` (at `S_U`) or a sequence `w ∈ W_U` (at `F_U`). -/
inductive ChartObj (c : FlagChart f I) : Type 1
  | B (V : (fibreSpec c.R).AffineEtale) (n : SimplexCategory)
  | C (V : (fibreSpec c.R).AffineEtale) (n : SimplexCategory)
  | S (V : (fibreSpec c.R).AffineEtale) (k : DeltaInj)
  | F (V : (fibreSpec c.R).AffineEtale) (w : Word I)

/-- Paper: Complete Definition A.5.8.9, p. 551, ADI TeX lines 4936–4950. The arrows of the site of resolutions
between objects over one chart (site direction, opposite to the coefficient maps): within each
index, and over the index arrows `C_U → B_U` (`BC`), `C_U → S_U` (`SC`, via `j : Δ_inj ↪ Δ`) and
`F_U → S_U` (`SF`, via `ι_U : Δ_inj → W_U`). -/
inductive ChartHom {c : FlagChart f I} : ChartObj c → ChartObj c → Type 1
  | BB {V V' : (fibreSpec c.R).AffineEtale} {n n' : SimplexCategory} (g : V ⟶ V') (s : n' ⟶ n) :
      ChartHom (.B V n) (.B V' n')
  | CC {V V' : (fibreSpec c.R).AffineEtale} {n n' : SimplexCategory} (g : V ⟶ V') (s : n' ⟶ n) :
      ChartHom (.C V n) (.C V' n')
  | BC {V V' : (fibreSpec c.R).AffineEtale} {n n' : SimplexCategory} (g : V ⟶ V') (s : n' ⟶ n) :
      ChartHom (.B V n) (.C V' n')
  | SS {V V' : (fibreSpec c.R).AffineEtale} {k k' : DeltaInj} (g : V ⟶ V') (s : k' ⟶ k) :
      ChartHom (.S V k) (.S V' k')
  | SC {V V' : (fibreSpec c.R).AffineEtale} {k : DeltaInj} {n : SimplexCategory} (g : V ⟶ V')
      (s : n ⟶ deltaJ.obj k) : ChartHom (.S V k) (.C V' n)
  | SF {V V' : (fibreSpec c.R).AffineEtale} {k : DeltaInj} {w : Word I} (g : V ⟶ V')
      (s : w ⟶ (constWords c.D.star).obj k) : ChartHom (.S V k) (.F V' w)
  | FF {V V' : (fibreSpec c.R).AffineEtale} {w w' : Word I} (g : V ⟶ V') (s : w' ⟶ w) :
      ChartHom (.F V w) (.F V' w')

/-- Paper: Complete Definition A.5.8.9, p. 551. Identities of the chart part. -/
@[expose] def ChartHom.id {c : FlagChart f I} : ∀ P : ChartObj c, ChartHom P P
  | .B V n => .BB (𝟙 V) (𝟙 n)
  | .C V n => .CC (𝟙 V) (𝟙 n)
  | .S V k => .SS (𝟙 V) (𝟙 k)
  | .F V w => .FF (𝟙 V) (𝟙 w)

/-- Paper: Complete Definition A.5.8.9, p. 551 ("the maps lying over `i → k` are the maps `c → t_{ik}(d)`").
Composition in the chart part, computed in the fibres after applying `j` or `ι_U`. -/
@[expose] def ChartHom.comp {c : FlagChart f I} :
    ∀ {P Q R : ChartObj c}, ChartHom P Q → ChartHom Q R → ChartHom P R
  | _, _, _, .BB g s, .BB g' s' => .BB (g ≫ g') (s' ≫ s)
  | _, _, _, .BB g s, .BC g' s' => .BC (g ≫ g') (s' ≫ s)
  | _, _, _, .BC g s, .CC g' s' => .BC (g ≫ g') (s' ≫ s)
  | _, _, _, .CC g s, .CC g' s' => .CC (g ≫ g') (s' ≫ s)
  | _, _, _, .SS g s, .SS g' s' => .SS (g ≫ g') (s' ≫ s)
  | _, _, _, .SS g s, .SC g' s' => .SC (g ≫ g') (s' ≫ deltaJ.map s)
  | _, _, _, .SC g s, .CC g' s' => .SC (g ≫ g') (s' ≫ s)
  | _, _, _, .SS g s, .SF g' s' => .SF (g ≫ g') (s' ≫ (constWords c.D.star).map s)
  | _, _, _, .SF g s, .FF g' s' => .SF (g ≫ g') (s' ≫ s)
  | _, _, _, .FF g s, .FF g' s' => .FF (g ≫ g') (s' ≫ s)

/-- Paper: Complete Definition A.5.8.9, p. 551. The chart part of the site of resolutions is a category. -/
instance instCategoryChartObjSec5r (c : FlagChart f I) : Category (ChartObj c) where
  Hom := ChartHom
  id := ChartHom.id
  comp := ChartHom.comp
  id_comp f := by
    cases f <;> simp only [ChartHom.id, ChartHom.comp, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id]
  comp_id f := by
    cases f <;> simp only [ChartHom.id, ChartHom.comp, Category.id_comp, Category.comp_id]
  assoc f g h := by
    cases f <;> cases g <;> cases h <;> simp only [ChartHom.comp, Category.assoc,
      CategoryTheory.Functor.map_comp]

/-- Paper: Complete Definition A.5.8.9, p. 551. The geometric parameter `V` of an object over a chart. -/
@[expose] def ChartObj.geom {c : FlagChart f I} : ChartObj c → (fibreSpec c.R).AffineEtale
  | .B V _ => V
  | .C V _ => V
  | .S V _ => V
  | .F V _ => V

/-- Paper: Complete Definition A.5.8.9, p. 551. The geometric component `V → V'` of an arrow over a chart. -/
@[expose] def ChartHom.geom {c : FlagChart f I} : ∀ {P Q : ChartObj c}, ChartHom P Q → (P.geom ⟶ Q.geom)
  | _, _, .BB g _ => g
  | _, _, .CC g _ => g
  | _, _, .BC g _ => g
  | _, _, .SS g _ => g
  | _, _, .SC g _ => g
  | _, _, .SF g _ => g
  | _, _, .FF g _ => g

end ChartPart

/-! ### Definition 5.8.9: the site of resolutions -/

section Site

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.8.9, p. 551, display (A.5.8.8), ADI TeX lines 4936–4950. The objects of the site of
resolutions `𝒫_X^res` for a family of selected charts: at the common index `G` an étale `V → X₀` with
a simplex `[n] ∈ Δ`, and the objects over the four indices of each chart. -/
inductive ResObj (F : ResolutionCover f) : Type 1
  | G (V : (EtaleSite.thickening f 0).Etale) (n : SimplexCategory)
  | ch (u : F.κ) (P : ChartObj (F.chart u))

/-- Paper: Complete Definition A.5.8.9, p. 551, ADI TeX lines 4936–4950. The arrows of `𝒫_X^res` (site direction):
within `G` (`GG`), over the index arrow `G → B_U` of each chart (`BG`: a map `V → U₀ → X₀ ⟶ W` in
`(X₀)_ét` and a simplex map `n' → n`), and within the part over one chart (`ch`). -/
inductive ResHom {F : ResolutionCover f} : ResObj F → ResObj F → Type 1
  | GG {V V' : (EtaleSite.thickening f 0).Etale} {n n' : SimplexCategory} (g : V ⟶ V')
      (s : n' ⟶ n) : ResHom (.G V n) (.G V' n')
  | BG {u : F.κ} {V : (fibreSpec (F.chart u).R).AffineEtale} {W : (EtaleSite.thickening f 0).Etale}
      {n n' : SimplexCategory} (g : (chartGeom (F.chart u)).obj V ⟶ W) (s : n' ⟶ n) :
      ResHom (.ch u (.B V n)) (.G W n')
  | ch {u : F.κ} {P Q : ChartObj (F.chart u)} (a : ChartHom P Q) : ResHom (.ch u P) (.ch u Q)

/-- Paper: Complete Definition A.5.8.9, p. 551. Identities of `𝒫_X^res`. -/
@[expose] def ResHom.id {F : ResolutionCover f} : ∀ P : ResObj F, ResHom P P
  | .G V n => .GG (𝟙 V) (𝟙 n)
  | .ch _ P => .ch (ChartHom.id P)

/-- Paper: Complete Definition A.5.8.9, p. 551. Composition with an arrow `GG` into the index `G`. -/
@[expose] def ResHom.compGG {F : ResolutionCover f} {P : ResObj F}
    {V V' : (EtaleSite.thickening f 0).Etale} {n n' : SimplexCategory} :
    ResHom P (.G V n) → (V ⟶ V') → (n' ⟶ n) → ResHom P (.G V' n')
  | .GG g s, g', s' => .GG (g ≫ g') (s' ≫ s)
  | .BG g s, g', s' => .BG (g ≫ g') (s' ≫ s)

/-- Paper: Complete Definition A.5.8.9, p. 551. Composition with an arrow `BG` over the index arrow
`G → B_U`. -/
@[expose] def ResHom.compBG {F : ResolutionCover f} {P : ResObj F} {u : F.κ}
    {V : (fibreSpec (F.chart u).R).AffineEtale} {W : (EtaleSite.thickening f 0).Etale}
    {n n' : SimplexCategory} :
    ResHom P (.ch u (.B V n)) → ((chartGeom (F.chart u)).obj V ⟶ W) → (n' ⟶ n) →
      ResHom P (.G W n')
  | .ch (.BB g s), g', s' => .BG ((chartGeom _).map g ≫ g') (s' ≫ s)

/-- Paper: Complete Definition A.5.8.9, p. 551. Composition with an arrow over one chart. -/
@[expose] def ResHom.compCh {F : ResolutionCover f} {P : ResObj F} {u : F.κ}
    {Q R : ChartObj (F.chart u)} : ResHom P (.ch u Q) → ChartHom Q R → ResHom P (.ch u R)
  | .ch a, b => .ch (ChartHom.comp a b)

/-- Paper: Complete Definition A.5.8.9, p. 551. Composition in `𝒫_X^res`. -/
@[expose] def ResHom.comp {F : ResolutionCover f} :
    ∀ {P Q R : ResObj F}, ResHom P Q → ResHom Q R → ResHom P R
  | _, _, _, a, .GG g' s' => ResHom.compGG a g' s'
  | _, _, _, a, .BG g' s' => ResHom.compBG a g' s'
  | _, _, _, a, .ch b => ResHom.compCh a b

/-- Paper: Complete Definition A.5.8.9, p. 551 ("in the total category the objects are pairs `(i, c)` ..."). The
site of resolutions is a category (the opposite of the total category). -/
instance instCategoryResObjSec5r (F : ResolutionCover f) : Category (ResObj F) where
  Hom := ResHom
  id := ResHom.id
  comp := ResHom.comp
  id_comp f := by
    rcases f with ⟨g, s⟩ | ⟨g, s⟩ | ⟨a⟩
    · exact congrArg₂ ResHom.GG (Category.id_comp g) (Category.comp_id s)
    · exact congrArg₂ ResHom.BG
        ((congrArg (· ≫ g) ((chartGeom _).map_id _)).trans (Category.id_comp g)) (Category.comp_id s)
    · exact congrArg ResHom.ch ((instCategoryChartObjSec5r _).id_comp a)
  comp_id f := by
    rcases f with ⟨g, s⟩ | ⟨g, s⟩ | ⟨a⟩
    · exact congrArg₂ ResHom.GG (Category.comp_id g) (Category.id_comp s)
    · exact congrArg₂ ResHom.BG (Category.comp_id g) (Category.id_comp s)
    · exact congrArg ResHom.ch ((instCategoryChartObjSec5r _).comp_id a)
  assoc f g h := by
    rcases h with ⟨g₃, s₃⟩ | ⟨g₃, s₃⟩ | ⟨d⟩
    · rcases g with ⟨g₂, s₂⟩ | ⟨g₂, s₂⟩
      · rcases f with ⟨g₁, s₁⟩ | ⟨g₁, s₁⟩
        · exact congrArg₂ ResHom.GG (Category.assoc _ _ _) (Category.assoc _ _ _).symm
        · exact congrArg₂ ResHom.BG (Category.assoc _ _ _) (Category.assoc _ _ _).symm
      · rcases f with _ | _ | ⟨a⟩
        cases a with
        | BB g₁ s₁ =>
          exact congrArg₂ ResHom.BG (Category.assoc _ _ _) (Category.assoc _ _ _).symm
    · rcases g with _ | _ | ⟨b⟩
      rcases f with _ | _ | ⟨a⟩
      cases b with
      | BB g₂ s₂ =>
        cases a with
        | BB g₁ s₁ =>
          exact congrArg₂ ResHom.BG
            (((congrArg (· ≫ g₃) ((chartGeom _).map_comp g₁ g₂))).trans (Category.assoc _ _ _))
            (Category.assoc _ _ _).symm
    · rcases g with _ | _ | ⟨b⟩
      rcases f with _ | _ | ⟨a⟩
      exact congrArg ResHom.ch ((instCategoryChartObjSec5r _).assoc a b d)

/-- Paper: Complete Definition A.5.8.9, p. 551. The fibre at the index `G`, `(X₀)_ét × Δᵒᵖ → 𝒫_X^res`. -/
@[expose] def gTotal (F : ResolutionCover f) :
    (EtaleSite.thickening f 0).Etale × SimplexCategoryᵒᵖ ⥤ ResObj F where
  obj x := .G x.1 x.2.unop
  map g := ResHom.GG g.1 g.2.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.9, p. 551. The fibre at the index `B_U` of the chart `u`. -/
@[expose] def bTotal (F : ResolutionCover f) (u : F.κ) :
    (fibreSpec (F.chart u).R).AffineEtale × SimplexCategoryᵒᵖ ⥤ ResObj F where
  obj x := .ch u (.B x.1 x.2.unop)
  map g := ResHom.ch (ChartHom.BB g.1 g.2.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.9, p. 551. The fibre at the index `C_U` of the chart `u`. -/
@[expose] def cTotal (F : ResolutionCover f) (u : F.κ) :
    (fibreSpec (F.chart u).R).AffineEtale × SimplexCategoryᵒᵖ ⥤ ResObj F where
  obj x := .ch u (.C x.1 x.2.unop)
  map g := ResHom.ch (ChartHom.CC g.1 g.2.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.9, p. 551. The fibre at the index `S_U` of the chart `u`. -/
@[expose] def sTotal (F : ResolutionCover f) (u : F.κ) :
    (fibreSpec (F.chart u).R).AffineEtale × DeltaInjᵒᵖ ⥤ ResObj F where
  obj x := .ch u (.S x.1 x.2.unop)
  map g := ResHom.ch (ChartHom.SS g.1 g.2.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.9, p. 551. The fibre at the index `F_U` of the chart `u`. -/
@[expose] def fTotal (F : ResolutionCover f) (u : F.κ) :
    (fibreSpec (F.chart u).R).AffineEtale × (Word (F.I u))ᵒᵖ ⥤ ResObj F where
  obj x := .ch u (.F x.1 x.2.unop)
  map g := ResHom.ch (ChartHom.FF g.1 g.2.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition A.5.8.9, p. 551. The geometric slice of a fibre at a fixed simplex (or sequence)
`k`. -/
@[expose] def sliceAt {A K E : Type*} [Category* A] [Category* K] [Category* E] (T : A × Kᵒᵖ ⥤ E)
    (k : K) : A ⥤ E :=
  (𝟭 A).prod' ((Functor.const A).obj (op k)) ⋙ T

/-- Paper: Complete Definition A.5.8.9, p. 551. A Grothendieck topology `J` contains the images of the covering
sieves of `JA` in the geometric parameter of the fibre `T`, at every fixed simplex or sequence. -/
@[expose] def GenCovers {A K E : Type*} [Category* A] [Category* K] [Category* E]
    (J : GrothendieckTopology E) (JA : GrothendieckTopology A) (T : A × Kᵒᵖ ⥤ E) : Prop :=
  ∀ (k : K) (V : A) (Sv : Sieve V), Sv ∈ JA V → Sv.functorPushforward (sliceAt T k) ∈ J _

/-- Paper: Complete Definition A.5.8.9, p. 551, ADI TeX lines 4936–4950. The topology of `𝒫_X^res`, generated by the
ordinary étale covering families in the geometric parameter within each fibre (at a fixed index and
a fixed simplex or sequence). -/
@[expose] def resTopology (F : ResolutionCover f) : GrothendieckTopology (ResObj F) :=
  sInf {J | GenCovers J (EtaleSite.thickening f 0).smallEtaleTopology (gTotal F) ∧
    ∀ u, GenCovers J (Scheme.AffineEtale.topology _) (bTotal F u) ∧
      GenCovers J (Scheme.AffineEtale.topology _) (cTotal F u) ∧
      GenCovers J (Scheme.AffineEtale.topology _) (sTotal F u) ∧
      GenCovers J (Scheme.AffineEtale.topology _) (fTotal F u)}

end Site

/-! ### The covering sieves of the site of resolutions -/

section sec5r_Generated

variable {A B E : Type*} [Category* A] [Category* B] [Category* E]

/-- `R` contains the image under `T` of a covering sieve of `V`. -/
private def sec5r_Gen (JA : GrothendieckTopology A) (T : A ⥤ E) (V : A) (R : Sieve (T.obj V)) :
    Prop :=
  ∃ Sv ∈ JA V, Sv.functorPushforward T ≤ R

private theorem sec5r_Gen_pull {JA : GrothendieckTopology A} {T : A ⥤ E} {T' : B ⥤ E} {V : A}
    {V' : B} (φ : T.obj V ⟶ T'.obj V') {R : Sieve (T'.obj V')} {Sv : Sieve V} (hSv : Sv ∈ JA V)
    {Sv' : Sieve V'} (hle : Sv'.functorPushforward T' ≤ R)
    (H : ∀ ⦃U : A⦄ (b : U ⟶ V), Sv b → ∃ (U' : B) (b' : U' ⟶ V') (e : T.obj U ⟶ T'.obj U'),
      Sv' b' ∧ T.map b ≫ φ = e ≫ T'.map b') :
    sec5r_Gen JA T V (R.pullback φ) := by
  refine ⟨Sv, hSv, ?_⟩
  rintro Z k ⟨U, b, c, hb, rfl⟩
  obtain ⟨U', b', e, hb', eq⟩ := H b hb
  exact hle _ ⟨U', b', c ≫ e, hb', by rw [Category.assoc, eq, Category.assoc]⟩

private theorem sec5r_Gen_trans {JA : GrothendieckTopology A} {T : A ⥤ E} {V : A}
    {R Q : Sieve (T.obj V)} (hR : sec5r_Gen JA T V R)
    (h : ∀ ⦃U : A⦄ (a : U ⟶ V), R (T.map a) → sec5r_Gen JA T U (Q.pullback (T.map a))) :
    sec5r_Gen JA T V Q := by
  obtain ⟨Sv, hSv, hle⟩ := hR
  choose W hW hle' using fun (U : A) (a : U ⟶ V) (ha : Sv a) ↦
    h a (hle _ (Sieve.image_mem_functorPushforward T Sv ha))
  refine ⟨Sieve.bind Sv.arrows (fun U a ha ↦ W U a ha),
    JA.bind_covering hSv (fun U a ha ↦ hW U a ha), ?_⟩
  rintro Z k ⟨U, b, e, ⟨M, c, a, ha, hc, rfl⟩, rfl⟩
  have key : Q ((e ≫ T.map c) ≫ T.map a) := hle' M a ha _ ⟨U, c, e, hc, rfl⟩
  rw [T.map_comp, ← Category.assoc]
  exact key

private theorem sec5r_isSheafFor_push {T : A ⥤ E} (Q : Eᵒᵖ ⥤ Type*) {V : A} (Sv : Sieve V)
    (h : Presieve.IsSheafFor (T.op ⋙ Q) Sv.arrows) :
    Presieve.IsSheafFor Q (Sv.functorPushforward T).arrows := by
  intro x hx
  let y : Presieve.FamilyOfElements (T.op ⋙ Q) Sv.arrows := fun U a ha ↦
    x (T.map a) (Sieve.image_mem_functorPushforward T Sv ha)
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    exact hx (T.map g₁) (T.map g₂) _ _ (by rw [← T.map_comp, w, T.map_comp])
  obtain ⟨t, ht, huniq⟩ := h y hy
  refine ⟨t, ?_, fun t' ht' ↦ huniq t' (fun U a ha ↦ ht' _ _)⟩
  rintro Z k ⟨U, a, e, ha, rfl⟩
  have h2 := (Presieve.compatible_iff_sieveCompatible x).1 hx (T.map a) e
    (Sieve.image_mem_functorPushforward T Sv ha)
  rw [h2, op_comp, Q.map_comp]
  exact congrArg (Q.map e.op) (ht a ha)

/-- A functor whose arrows into the image factor through a common geometric arrow preserves
compatible families. -/
private theorem sec5r_compatiblePreserving (K : GrothendieckTopology E) (T : A ⥤ E)
    (H : ∀ {X : E} {Y₁ Y₂ Z : A} (f₁ : X ⟶ T.obj Y₁) (f₂ : X ⟶ T.obj Y₂) (g₁ : Y₁ ⟶ Z)
      (g₂ : Y₂ ⟶ Z), f₁ ≫ T.map g₁ = f₂ ≫ T.map g₂ → ∃ (W : A) (e : X ⟶ T.obj W) (a₁ : W ⟶ Y₁)
        (a₂ : W ⟶ Y₂), a₁ ≫ g₁ = a₂ ≫ g₂ ∧ f₁ = e ≫ T.map a₁ ∧ f₂ = e ≫ T.map a₂) :
    CompatiblePreserving K T := by
  constructor
  intro ℱ Z Sv x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ eq
  obtain ⟨W, e, a₁, a₂, w, rfl, rfl⟩ := H f₁ f₂ g₁ g₂ eq
  have key := hx a₁ a₂ hg₁ hg₂ w
  rw [op_comp, op_comp, ℱ.obj.map_comp, ℱ.obj.map_comp]
  exact congrArg (ℱ.obj.map e.op) key

end sec5r_Generated

section sec5r_Cocontinuity

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {I : Type 1}

private theorem sec5r_mem_smallEtale_iff {Y : Scheme.{0}} (W : Y.Etale) (R : Sieve W) :
    R ∈ Y.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (V : Y.Etale) (g : V ⟶ W) (y : V.left), R g ∧ g.left y = x := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have e : Y.smallEtaleTopology =
      Pretopology.toGrothendieck (C := Y.Etale) Y.smallEtalePretopology :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y le_rfl
  have m := Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) W R
  rw [e]
  refine m.trans (forall_congr' fun x ↦
    ⟨fun ⟨V, g, y, hg, _, hy⟩ ↦ ⟨V, g, y, hg, hy⟩, fun ⟨V, g, y, hg, hy⟩ ↦
      ⟨V, g, y, hg, ?_, hy⟩⟩)
  have hw : g.left ≫ W.hom = V.hom := MorphismProperty.Over.w g
  exact MorphismProperty.of_postcomp _ (W' := @Etale) g.left W.hom W.prop (by rw [hw]; exact V.prop)

private theorem sec5r_slice_cocontinuous (c : FlagChart f I) :
    c.slice.IsCocontinuous (fibreSpec c.R).smallEtaleTopology
      (EtaleSite.thickening f 0).smallEtaleTopology := by
  have : MorphismProperty.IsStableUnderComposition @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  constructor
  intro Y R hR
  rw [sec5r_mem_smallEtale_iff] at hR ⊢
  intro x
  obtain ⟨W, g, w, hg, hx⟩ := hR x
  have hw : g.left ≫ Y.hom ≫ c.toSpecial = W.hom := MorphismProperty.Over.w g
  have e1 : Etale g.left :=
    MorphismProperty.of_postcomp _ (W' := @Etale) g.left (Y.hom ≫ c.toSpecial)
      (MorphismProperty.comp_mem _ _ _ Y.prop c.etale_toSpecial) (by rw [hw]; exact W.prop)
  let W' : (fibreSpec c.R).Etale := MorphismProperty.Over.mk ⊤ (g.left ≫ Y.hom)
    (MorphismProperty.comp_mem _ _ _ e1 Y.prop)
  let g' : W' ⟶ Y := MorphismProperty.Over.homMk g.left rfl
  let e : c.slice.obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans (hw.symm.trans (Category.assoc _ _ _).symm))
  refine ⟨W', g', w, ?_, hx⟩
  have hg' : c.slice.map g' = e.hom ≫ g :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  change R.arrows (c.slice.map g')
  rw [hg']
  exact R.downward_closed hg _

private theorem sec5r_chartGeom_lift (c : FlagChart f I) (V : (fibreSpec c.R).AffineEtale)
    (R : Sieve ((chartGeom c).obj V))
    (hR : R ∈ (EtaleSite.thickening f 0).smallEtaleTopology _) :
    R.functorPullback (chartGeom c) ∈ Scheme.AffineEtale.topology (fibreSpec c.R) V := by
  have := sec5r_slice_cocontinuous c
  have h1 := c.slice.cover_lift (fibreSpec c.R).smallEtaleTopology
    (EtaleSite.thickening f 0).smallEtaleTopology
    (U := (Scheme.AffineEtale.Spec (fibreSpec c.R)).obj V) hR
  exact (Scheme.AffineEtale.Spec (fibreSpec c.R)).cover_lift
    (Scheme.AffineEtale.topology _) (fibreSpec c.R).smallEtaleTopology h1

end sec5r_Cocontinuity

section sec5r_Topology

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- The sieves containing the image of a geometric covering sieve. -/
private def sec5r_sieves (F : ResolutionCover f) : ∀ P : ResObj F, Set (Sieve P)
  | .G V n => {R | sec5r_Gen (EtaleSite.thickening f 0).smallEtaleTopology
      (sliceAt (gTotal F) n) V R}
  | .ch u (.B V n) => {R | sec5r_Gen (Scheme.AffineEtale.topology _) (sliceAt (bTotal F u) n) V R}
  | .ch u (.C V n) => {R | sec5r_Gen (Scheme.AffineEtale.topology _) (sliceAt (cTotal F u) n) V R}
  | .ch u (.S V k) => {R | sec5r_Gen (Scheme.AffineEtale.topology _) (sliceAt (sTotal F u) k) V R}
  | .ch u (.F V w) => {R | sec5r_Gen (Scheme.AffineEtale.topology _) (sliceAt (fTotal F u) w) V R}

private theorem sec5r_top (F : ResolutionCover f) (P : ResObj F) : ⊤ ∈ sec5r_sieves F P := by
  rcases P with ⟨V, n⟩ | ⟨u, ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩⟩ <;>
    exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ ↦ trivial⟩

private theorem sec5r_stable (F : ResolutionCover f) {Y P : ResObj F} (φ : Y ⟶ P) (R : Sieve P)
    (hR : R ∈ sec5r_sieves F P) : R.pullback φ ∈ sec5r_sieves F Y := by
  change ResHom Y P at φ
  cases φ with
  | GG g s =>
    obtain ⟨Sv, hSv, hle⟩ := hR
    refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
      (fun U b hb ↦ ⟨U, b ≫ g, ResHom.GG (𝟙 U) s, hb, ?_⟩)
    change ResHom.GG (b ≫ g) (s ≫ 𝟙 _) = ResHom.GG (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s)
    simp only [Category.comp_id, Category.id_comp]
  | @BG u V W n n' g s =>
    obtain ⟨Sv, hSv, hle⟩ := hR
    refine sec5r_Gen_pull _ (sec5r_chartGeom_lift _ V _
      (GrothendieckTopology.pullback_stable _ g hSv)) hle
      (fun U b hb ↦ ⟨(chartGeom (F.chart u)).obj U, (chartGeom (F.chart u)).map b ≫ g,
        ResHom.BG (𝟙 _) s, hb, ?_⟩)
    change ResHom.BG ((chartGeom (F.chart u)).map b ≫ g) (s ≫ 𝟙 _) =
      ResHom.BG (𝟙 _ ≫ (chartGeom (F.chart u)).map b ≫ g) (𝟙 _ ≫ s)
    simp only [Category.comp_id, Category.id_comp]
  | @ch u P Q a =>
    cases a with
    | @BB V V' n n' g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.BB (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.BB (b ≫ g) (s ≫ 𝟙 _)) =
        ResHom.ch (ChartHom.BB (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [Category.comp_id, Category.id_comp]
    | @CC V V' n n' g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.CC (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.CC (b ≫ g) (s ≫ 𝟙 _)) =
        ResHom.ch (ChartHom.CC (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [Category.comp_id, Category.id_comp]
    | @BC V V' n n' g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.BC (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.BC (b ≫ g) (s ≫ 𝟙 _)) =
        ResHom.ch (ChartHom.BC (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [Category.comp_id, Category.id_comp]
    | @SS V V' k k' g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.SS (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.SS (b ≫ g) (s ≫ 𝟙 _)) =
        ResHom.ch (ChartHom.SS (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [Category.comp_id, Category.id_comp]
    | @SC V V' k n g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.SC (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.SC (b ≫ g) (s ≫ deltaJ.map (𝟙 k))) =
        ResHom.ch (ChartHom.SC (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    | @SF V V' k w g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.SF (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.SF (b ≫ g) (s ≫ (constWords (F.chart u).D.star).map (𝟙 k))) =
        ResHom.ch (ChartHom.SF (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    | @FF V V' w w' g s =>
      obtain ⟨Sv, hSv, hle⟩ := hR
      refine sec5r_Gen_pull _ (GrothendieckTopology.pullback_stable _ g hSv) hle
        (fun U b hb ↦ ⟨U, b ≫ g, ResHom.ch (ChartHom.FF (𝟙 U) s), hb, ?_⟩)
      change ResHom.ch (ChartHom.FF (b ≫ g) (s ≫ 𝟙 _)) =
        ResHom.ch (ChartHom.FF (𝟙 U ≫ b ≫ g) (𝟙 _ ≫ s))
      simp only [Category.comp_id, Category.id_comp]

/-- The topology of `𝒫_X^res`, described explicitly. -/
private def sec5r_topology (F : ResolutionCover f) : GrothendieckTopology (ResObj F) where
  sieves := sec5r_sieves F
  top_mem' := sec5r_top F
  pullback_stable' _ _ R φ hR := sec5r_stable F φ R hR
  transitive' P R hR Q h := by
    rcases P with ⟨V, n⟩ | ⟨u, ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩⟩ <;>
      exact sec5r_Gen_trans hR (fun U a ha ↦ h ha)

private theorem sec5r_genCovers (F : ResolutionCover f) :
    GenCovers (sec5r_topology F) (EtaleSite.thickening f 0).smallEtaleTopology (gTotal F) ∧
    ∀ u, GenCovers (sec5r_topology F) (Scheme.AffineEtale.topology _) (bTotal F u) ∧
      GenCovers (sec5r_topology F) (Scheme.AffineEtale.topology _) (cTotal F u) ∧
      GenCovers (sec5r_topology F) (Scheme.AffineEtale.topology _) (sTotal F u) ∧
      GenCovers (sec5r_topology F) (Scheme.AffineEtale.topology _) (fTotal F u) :=
  ⟨fun _ _ Sv h ↦ ⟨Sv, h, le_rfl⟩, fun _ ↦ ⟨fun _ _ Sv h ↦ ⟨Sv, h, le_rfl⟩,
    fun _ _ Sv h ↦ ⟨Sv, h, le_rfl⟩, fun _ _ Sv h ↦ ⟨Sv, h, le_rfl⟩,
    fun _ _ Sv h ↦ ⟨Sv, h, le_rfl⟩⟩⟩

private theorem sec5r_resTopology_eq (F : ResolutionCover f) :
    resTopology F = sec5r_topology F := by
  refine le_antisymm (sInf_le (sec5r_genCovers F)) (le_sInf fun J hJ P R hR ↦ ?_)
  rcases P with ⟨V, n⟩ | ⟨u, ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩⟩ <;>
    obtain ⟨Sv, hSv, hle⟩ := hR
  · exact J.superset_covering hle (hJ.1 n V Sv hSv)
  · exact J.superset_covering hle ((hJ.2 u).1 n V Sv hSv)
  · exact J.superset_covering hle ((hJ.2 u).2.1 n V Sv hSv)
  · exact J.superset_covering hle ((hJ.2 u).2.2.1 k V Sv hSv)
  · exact J.superset_covering hle ((hJ.2 u).2.2.2 w V Sv hSv)

private theorem sec5r_compatible_g (F : ResolutionCover f) (K : GrothendieckTopology (ResObj F))
    (n : SimplexCategory) : CompatiblePreserving K (sliceAt (gTotal F) n) := by
  refine sec5r_compatiblePreserving _ _ (fun {X Y₁ Y₂ Z} f₁ f₂ g₁ g₂ eq ↦ ?_)
  change ResHom X (.G Y₁ n) at f₁
  change ResHom X (.G Y₂ n) at f₂
  cases f₁ with
  | @GG V _ m _ a₁ s₁ =>
    cases f₂ with
    | GG a₂ s₂ =>
      change ResHom.GG (a₁ ≫ g₁) (𝟙 _ ≫ s₁) = ResHom.GG (a₂ ≫ g₂) (𝟙 _ ≫ s₂) at eq
      injection eq with _ _ _ _ e1 e2
      rw [Category.id_comp, Category.id_comp] at e2
      subst e2
      refine ⟨V, ResHom.GG (𝟙 V) s₁, a₁, a₂, e1, ?_, ?_⟩
      · change ResHom.GG a₁ s₁ = ResHom.GG (𝟙 V ≫ a₁) (𝟙 _ ≫ s₁)
        simp only [Category.id_comp]
      · change ResHom.GG a₂ s₁ = ResHom.GG (𝟙 V ≫ a₂) (𝟙 _ ≫ s₁)
        simp only [Category.id_comp]
  | @BG u V _ m _ a₁ s₁ =>
    cases f₂ with
    | BG a₂ s₂ =>
      change ResHom.BG (a₁ ≫ g₁) (𝟙 _ ≫ s₁) = ResHom.BG (a₂ ≫ g₂) (𝟙 _ ≫ s₂) at eq
      obtain ⟨e1, e2⟩ : a₁ ≫ g₁ = a₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
        injection eq
        exact ⟨by assumption, by assumption⟩
      rw [Category.id_comp, Category.id_comp] at e2
      subst e2
      refine ⟨(chartGeom (F.chart u)).obj V, ResHom.BG (𝟙 _) s₁, a₁, a₂, e1, ?_, ?_⟩
      · change ResHom.BG a₁ s₁ = ResHom.BG (𝟙 _ ≫ a₁) (𝟙 _ ≫ s₁)
        simp only [Category.id_comp]
      · change ResHom.BG a₂ s₁ = ResHom.BG (𝟙 _ ≫ a₂) (𝟙 _ ≫ s₁)
        simp only [Category.id_comp]

private theorem sec5r_compatible_b (F : ResolutionCover f) (K : GrothendieckTopology (ResObj F))
    (u : F.κ) (n : SimplexCategory) : CompatiblePreserving K (sliceAt (bTotal F u) n) := by
  refine sec5r_compatiblePreserving _ _ (fun {X Y₁ Y₂ Z} f₁ f₂ g₁ g₂ eq ↦ ?_)
  change ResHom X (.ch u (.B Y₁ n)) at f₁
  change ResHom X (.ch u (.B Y₂ n)) at f₂
  cases f₁ with
  | @ch _ P _ a₁ =>
    cases f₂ with
    | ch a₂ =>
      cases a₁ with
      | @BB V _ m _ b₁ s₁ =>
        cases a₂ with
        | BB b₂ s₂ =>
          change ResHom.ch (ChartHom.BB (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.BB (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.BB.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.BB (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.BB b₁ s₁) =
              ResHom.ch (ChartHom.BB (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.BB b₂ s₁) =
              ResHom.ch (ChartHom.BB (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]

private theorem sec5r_compatible_c (F : ResolutionCover f) (K : GrothendieckTopology (ResObj F))
    (u : F.κ) (n : SimplexCategory) : CompatiblePreserving K (sliceAt (cTotal F u) n) := by
  refine sec5r_compatiblePreserving _ _ (fun {X Y₁ Y₂ Z} f₁ f₂ g₁ g₂ eq ↦ ?_)
  change ResHom X (.ch u (.C Y₁ n)) at f₁
  change ResHom X (.ch u (.C Y₂ n)) at f₂
  cases f₁ with
  | @ch _ P _ a₁ =>
    cases f₂ with
    | ch a₂ =>
      cases a₁ with
      | @CC V _ m _ b₁ s₁ =>
        cases a₂ with
        | CC b₂ s₂ =>
          change ResHom.ch (ChartHom.CC (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.CC (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.CC.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.CC (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.CC b₁ s₁) =
              ResHom.ch (ChartHom.CC (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.CC b₂ s₁) =
              ResHom.ch (ChartHom.CC (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
      | @BC V _ m _ b₁ s₁ =>
        cases a₂ with
        | BC b₂ s₂ =>
          change ResHom.ch (ChartHom.BC (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.BC (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.BC.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.BC (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.BC b₁ s₁) =
              ResHom.ch (ChartHom.BC (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.BC b₂ s₁) =
              ResHom.ch (ChartHom.BC (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
      | @SC V _ m _ b₁ s₁ =>
        cases a₂ with
        | SC b₂ s₂ =>
          change ResHom.ch (ChartHom.SC (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.SC (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.SC.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.SC (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.SC b₁ s₁) =
              ResHom.ch (ChartHom.SC (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.SC b₂ s₁) =
              ResHom.ch (ChartHom.SC (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]

private theorem sec5r_compatible_s (F : ResolutionCover f) (K : GrothendieckTopology (ResObj F))
    (u : F.κ) (k : DeltaInj) : CompatiblePreserving K (sliceAt (sTotal F u) k) := by
  refine sec5r_compatiblePreserving _ _ (fun {X Y₁ Y₂ Z} f₁ f₂ g₁ g₂ eq ↦ ?_)
  change ResHom X (.ch u (.S Y₁ k)) at f₁
  change ResHom X (.ch u (.S Y₂ k)) at f₂
  cases f₁ with
  | @ch _ P _ a₁ =>
    cases f₂ with
    | ch a₂ =>
      cases a₁ with
      | @SS V _ m _ b₁ s₁ =>
        cases a₂ with
        | SS b₂ s₂ =>
          change ResHom.ch (ChartHom.SS (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.SS (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.SS.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.SS (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.SS b₁ s₁) =
              ResHom.ch (ChartHom.SS (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.SS b₂ s₁) =
              ResHom.ch (ChartHom.SS (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]

private theorem sec5r_compatible_w (F : ResolutionCover f) (K : GrothendieckTopology (ResObj F))
    (u : F.κ) (w : Word (F.I u)) : CompatiblePreserving K (sliceAt (fTotal F u) w) := by
  refine sec5r_compatiblePreserving _ _ (fun {X Y₁ Y₂ Z} f₁ f₂ g₁ g₂ eq ↦ ?_)
  change ResHom X (.ch u (.F Y₁ w)) at f₁
  change ResHom X (.ch u (.F Y₂ w)) at f₂
  cases f₁ with
  | @ch _ P _ a₁ =>
    cases f₂ with
    | ch a₂ =>
      cases a₁ with
      | @SF V _ m _ b₁ s₁ =>
        cases a₂ with
        | SF b₂ s₂ =>
          change ResHom.ch (ChartHom.SF (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.SF (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.SF.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.SF (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.SF b₁ s₁) =
              ResHom.ch (ChartHom.SF (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.SF b₂ s₁) =
              ResHom.ch (ChartHom.SF (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
      | @FF V _ m _ b₁ s₁ =>
        cases a₂ with
        | FF b₂ s₂ =>
          change ResHom.ch (ChartHom.FF (b₁ ≫ g₁) (𝟙 _ ≫ s₁)) =
            ResHom.ch (ChartHom.FF (b₂ ≫ g₂) (𝟙 _ ≫ s₂)) at eq
          obtain ⟨e1, e2⟩ : b₁ ≫ g₁ = b₂ ≫ g₂ ∧ 𝟙 _ ≫ s₁ = 𝟙 _ ≫ s₂ := by
            exact ChartHom.FF.inj (ResHom.ch.inj eq)
          simp only [Category.id_comp] at e2
          subst e2
          refine ⟨V, ResHom.ch (ChartHom.FF (𝟙 V) s₁), b₁, b₂, e1, ?_, ?_⟩
          · change ResHom.ch (ChartHom.FF b₁ s₁) =
              ResHom.ch (ChartHom.FF (𝟙 V ≫ b₁) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]
          · change ResHom.ch (ChartHom.FF b₂ s₁) =
              ResHom.ch (ChartHom.FF (𝟙 V ≫ b₂) (𝟙 _ ≫ s₁))
            simp only [Category.id_comp]

private theorem sec5r_restrict.{v₁, v₂, u₁, u₂} {A : Type u₁} {E : Type u₂} {D : Type*}
    [Category.{v₁} A] [Category.{v₂} E] [Category* D]
    (JA : GrothendieckTopology A) (K : GrothendieckTopology E) (T : A ⥤ E)
    (h₁ : CompatiblePreserving.{max u₁ v₁ u₂ v₂} K T)
    (h₂ : ∀ (V : A) (Sv : Sieve V), Sv ∈ JA V → Sv.functorPushforward T ∈ K _)
    (P : Eᵒᵖ ⥤ D) (hP : Presheaf.IsSheaf K P) : Presheaf.IsSheaf JA (T.op ⋙ P) := by
  have : T.IsContinuous JA K := Functor.isContinuous_of_coverPreserving h₁ ⟨fun hS ↦ h₂ _ _ hS⟩
  exact T.op_comp_isSheaf JA K ⟨P, hP⟩

end sec5r_Topology

/-! ### Lemma 5.8.10: coverings on the site of resolutions -/

section Coverings

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Lemma A.5.8.10, p. 552, `lem:i46-resolution-cover`, ADI TeX lines 4951–4975. For `X` smooth over
`S`, a presheaf on `𝒫_X^res` with values in an arbitrary category `E` (e.g. sets, or `A`-modules) is
a sheaf precisely when it is a sheaf in the geometric parameter at every fixed index and every fixed
simplex or sequence. -/
theorem resolution_isSheaf_iff (_hf : Smooth f) (F : ResolutionCover f) (E : Type*) [Category* E]
    (P : (ResObj F)ᵒᵖ ⥤ E) :
    Presheaf.IsSheaf (resTopology F) P ↔
      (∀ n, Presheaf.IsSheaf (EtaleSite.thickening f 0).smallEtaleTopology
        ((sliceAt (gTotal F) n).op ⋙ P)) ∧
      ∀ u, (∀ n, Presheaf.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (bTotal F u) n).op ⋙ P)) ∧
        (∀ n, Presheaf.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (cTotal F u) n).op ⋙ P)) ∧
        (∀ k, Presheaf.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (sTotal F u) k).op ⋙ P)) ∧
        ∀ w, Presheaf.IsSheaf (Scheme.AffineEtale.topology _) ((sliceAt (fTotal F u) w).op ⋙ P) := by
  have cov := sec5r_genCovers F
  rw [← sec5r_resTopology_eq] at cov
  constructor
  · intro hP
    exact ⟨fun n ↦ sec5r_restrict _ _ _ (sec5r_compatible_g F _ n) (cov.1 n) P hP, fun u ↦
      ⟨fun n ↦ sec5r_restrict _ _ _ (sec5r_compatible_b F _ u n) ((cov.2 u).1 n) P hP,
        fun n ↦ sec5r_restrict _ _ _ (sec5r_compatible_c F _ u n) ((cov.2 u).2.1 n) P hP,
        fun k ↦ sec5r_restrict _ _ _ (sec5r_compatible_s F _ u k) ((cov.2 u).2.2.1 k) P hP,
        fun w ↦ sec5r_restrict _ _ _ (sec5r_compatible_w F _ u w) ((cov.2 u).2.2.2 w) P hP⟩⟩
  · rintro ⟨hG, hch⟩ T
    rw [sec5r_resTopology_eq]
    set Q := P ⋙ coyoneda.obj (op T)
    have base : ∀ (Y : ResObj F) (R : Sieve Y), R ∈ sec5r_sieves F Y →
        ∃ R₀ : Sieve Y, R₀ ≤ R ∧ R₀ ∈ sec5r_sieves F Y ∧ Presieve.IsSheafFor Q R₀.arrows := by
      intro Y R hR
      rcases Y with ⟨V, n⟩ | ⟨u, ⟨V, n⟩ | ⟨V, n⟩ | ⟨V, k⟩ | ⟨V, w⟩⟩ <;>
        obtain ⟨Sv, hSv, hle⟩ := hR
      · exact ⟨_, hle, ⟨Sv, hSv, le_rfl⟩, sec5r_isSheafFor_push Q Sv (hG n T Sv hSv)⟩
      · exact ⟨_, hle, ⟨Sv, hSv, le_rfl⟩, sec5r_isSheafFor_push Q Sv ((hch u).1 n T Sv hSv)⟩
      · exact ⟨_, hle, ⟨Sv, hSv, le_rfl⟩, sec5r_isSheafFor_push Q Sv ((hch u).2.1 n T Sv hSv)⟩
      · exact ⟨_, hle, ⟨Sv, hSv, le_rfl⟩,
          sec5r_isSheafFor_push Q Sv ((hch u).2.2.1 k T Sv hSv)⟩
      · exact ⟨_, hle, ⟨Sv, hSv, le_rfl⟩,
          sec5r_isSheafFor_push Q Sv ((hch u).2.2.2 w T Sv hSv)⟩
    intro Y R hR
    obtain ⟨R₀, hle, hR₀, hsheaf⟩ := base Y R hR
    refine Presieve.isSheafFor_subsieve_aux Q hle hsheaf (fun Z g _ ↦ ?_)
    obtain ⟨R₁, hle₁, -, hsheaf₁⟩ := base Z _ (sec5r_stable F g R₀ hR₀)
    intro x t₁ t₂ h₁ h₂
    exact hsheaf₁.isSeparatedFor (x.restrict hle₁) t₁ t₂
      (Presieve.isAmalgamation_restrict hle₁ x t₁ h₁)
      (Presieve.isAmalgamation_restrict hle₁ x t₂ h₂)

/-- Paper: Complete Lemma A.5.8.10, p. 552, proof ("a cover `{V_{λ,i} → V_i}` pulls back to
`{W_j ×_{V_i} V_{λ,i} → W_j}`"). For `X` smooth over `S`, the generating families form a basis at
the index `G`: a sieve on an object of `𝒫_X^res` over `G` covers if and only if it contains the
image of an étale covering sieve of its geometric parameter, at its own simplex. -/
theorem resTopology_mem_G (_hf : Smooth f) (F : ResolutionCover f)
    (V : (EtaleSite.thickening f 0).Etale) (n : SimplexCategory)
    (R : Sieve ((sliceAt (gTotal F) n).obj V)) :
    R ∈ resTopology F _ ↔
      ∃ Sv ∈ (EtaleSite.thickening f 0).smallEtaleTopology V,
        Sv.functorPushforward (sliceAt (gTotal F) n) ≤ R := by
  rw [sec5r_resTopology_eq]
  exact Iff.rfl

/-- Paper: Complete Lemma A.5.8.10, p. 552, proof. For `X` smooth over `S`, the generating families form a
basis at the four indices `B_U, C_U, S_U, F_U` of every chart: a sieve on an object of the fibre
covers if and only if it contains the image of an étale covering sieve of its affine geometric
parameter, at its own simplex, ordinal or sequence. -/
theorem resTopology_mem_ch (_hf : Smooth f) (F : ResolutionCover f) (u : F.κ)
    (V : (fibreSpec (F.chart u).R).AffineEtale) :
    let JV := Scheme.AffineEtale.topology (fibreSpec (F.chart u).R) V
    (∀ (n : SimplexCategory) (R : Sieve ((sliceAt (bTotal F u) n).obj V)),
      R ∈ resTopology F _ ↔ ∃ Sv ∈ JV, Sv.functorPushforward (sliceAt (bTotal F u) n) ≤ R) ∧
    (∀ (n : SimplexCategory) (R : Sieve ((sliceAt (cTotal F u) n).obj V)),
      R ∈ resTopology F _ ↔ ∃ Sv ∈ JV, Sv.functorPushforward (sliceAt (cTotal F u) n) ≤ R) ∧
    (∀ (k : DeltaInj) (R : Sieve ((sliceAt (sTotal F u) k).obj V)),
      R ∈ resTopology F _ ↔ ∃ Sv ∈ JV, Sv.functorPushforward (sliceAt (sTotal F u) k) ≤ R) ∧
    ∀ (w : Word (F.I u)) (R : Sieve ((sliceAt (fTotal F u) w).obj V)),
      R ∈ resTopology F _ ↔ ∃ Sv ∈ JV, Sv.functorPushforward (sliceAt (fTotal F u) w) ≤ R := by
  intro JV
  rw [sec5r_resTopology_eq]
  exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

end Coverings

end Masullo.ADI.Globalization
