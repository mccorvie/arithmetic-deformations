module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals

/-! Complete, Part II, Chapter 2.

ADIV v1, Definition 4.1.1 and the converse in Theorem 4.1.2. -/

public section
noncomputable section
namespace Masullo.ADIV.PrismaticOpen
open AlgebraicGeometry CategoryTheory Opposite
attribute [local instance] CrystalSpace.smooth
universe u

variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × (ℕ+ × ℕ+)ᵒᵈ
local notation "Tr" => ObjectProperty.FullSubcategory (transportCharts B.toBase B.normalization)
local notation "R" => Functor.op (ObjectProperty.ι (transportCharts B.toBase B.normalization)) ⋙ crystalRings B.toBase B.normalization

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Place a whole chart and its precision
at a fixed simplicial degree in the truncated site. -/
@[reducible, expose] def simplexChart (i : J) (a : ℕ) (ha : a ≤ 2) : Tr :=
  ⟨⟨((i.1, .mk a), i.2), ⊤⟩, rfl, ha⟩

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Substitution on whole charts in the
ring direction, inducing the coefficient map on their affine sections. -/
@[reducible, expose] def simplexArrow {i j : J} (t : i ⟶ j) {a b : ℕ} {ha : a ≤ 2} {hb : b ≤ 2}
    (θ : SimplexCategory.mk a ⟶ .mk b) :
    op (simplexChart B i a ha) ⟶ op (simplexChart B j b hb) :=
  (ObjectProperty.homMk (⟨((t.1, θ), t.2), fun _ _ => trivial⟩ :
    (simplexChart B j b hb).obj ⟶ (simplexChart B i a ha).obj)).op

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Restriction to the degree-zero objects
retains all chart and precision substitutions. -/
@[reducible, expose] def degreeZeroCharts : Jᵒᵖ ⥤ Tr where
  obj i := simplexChart B i.unop 0 (by decide)
  map t := (simplexArrow B t.unop (𝟙 (SimplexCategory.mk 0))).unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The rings on degree-zero charts. -/
@[reducible, expose] def vertexRings := Functor.op (degreeZeroCharts B) ⋙ R
local notation "Rz" => vertexRings B
/-- Paper: Complete Definition II.2.2.2.1, p. 161. Evaluation of the presentation in degree zero. -/
@[reducible, expose] def vertexRestriction := PresheafOfModules.pushforward₀OfCommRingCat.{u} (degreeZeroCharts B) (R)
local notation "res" => vertexRestriction B
/-- Paper: Complete Definition II.2.2.2.1, p. 161. The two inclusions of a vertex on the edge. -/
@[reducible, expose] def vertexInclusion (i : J) (k : Fin 2) := simplexArrow B (𝟙 i) (ha := Nat.zero_le 2) (hb := by decide)
  (SimplexCategory.const (.mk 0) (.mk 1) k)

section
variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]
/-- Paper: Complete Definition II.2.2.2.1, p. 161. Base change of edge transport, using the
canonical tensor associators at the two ends and the specified vertex maps. -/
def pullEdge {p q : S →+* T} (t : T →+* U) (p' q' : S →+* U)
    (hp : t.comp p = p') (hq : t.comp q = q') {M : ModuleCat.{u} S}
    (ε : (ModuleCat.extendScalars p).obj M ≅ (ModuleCat.extendScalars q).obj M) :
    (ModuleCat.extendScalars p').obj M ≅ (ModuleCat.extendScalars q').obj M :=
  eqToIso (congrArg (fun z => (ModuleCat.extendScalars z).obj M) hp.symm) ≪≫
    (ModuleCat.extendScalarsComp p t).app M ≪≫ (ModuleCat.extendScalars t).mapIso ε ≪≫
    ((ModuleCat.extendScalarsComp q t).app M).symm ≪≫
    eqToIso (congrArg (fun z => (ModuleCat.extendScalars z).obj M) hq)
/-- Paper: Complete Definition II.2.2.2.1, p. 161. The two tensor associators of a
commuting scalar square followed by base change of the coefficient. -/
def vertexSquare {V : Type u} [CommRing V] (p : S →+* T) (s : T →+* V)
    (r : S →+* U) (q : U →+* V) (w : s.comp p = q.comp r)
    {L : ModuleCat.{u} S} {L' : ModuleCat.{u} U} (e : (ModuleCat.extendScalars r).obj L ≅ L') :
    (ModuleCat.extendScalars s).obj ((ModuleCat.extendScalars p).obj L) ≅
      (ModuleCat.extendScalars q).obj L' :=
  ((ModuleCat.extendScalarsComp p s).app L).symm ≪≫
    eqToIso (congrArg (fun z => (ModuleCat.extendScalars z).obj L) w) ≪≫
    (ModuleCat.extendScalarsComp r q).app L ≪≫ (ModuleCat.extendScalars q).mapIso e

end


/-- Paper: Complete Definition II.2.2.2.1, p. 161. The scalar map at position k. -/
@[reducible, expose] def vertexScalar (i : J) (k : Fin 2) := ((R).map (vertexInclusion B i k)).hom
/-- Paper: Complete Definition II.2.2.2.1, p. 161. The family of linear edge isomorphisms
before imposing normalization, the cocycle and naturality. -/
@[expose] def EdgeFamily (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat)) : Type u := ∀ i : J, (ModuleCat.extendScalars (vertexScalar B i 1)).obj (M₀.obj (op (op i))) ≅
  (ModuleCat.extendScalars (vertexScalar B i 0)).obj (M₀.obj (op (op i)))

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The pullback of the supplied edge along
any simplex operator is read at its actual pair of vertices. -/
def edgeAt (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat))
    (ε : EdgeFamily B M₀) (i : J) {a : ℕ} (ha : a ≤ 2) (θ : SimplexCategory.mk 1 ⟶ .mk a) :=
  let t := ((R).map (simplexArrow B (𝟙 i) (ha := by decide) (hb := ha) θ)).hom
  let q := fun k : Fin 2 => ((R).map (simplexArrow B (𝟙 i) (ha := Nat.zero_le 2) (hb := ha)
    (SimplexCategory.const (.mk 0) (.mk a) (θ.toOrderHom k)))).hom
  have w (k : Fin 2) : t.comp (vertexScalar B i k) = q k := by
    change ((R).map (vertexInclusion B i k) ≫ (R).map (simplexArrow B (𝟙 i) (ha := by decide) (hb := ha) θ)).hom = _
    rw [← Functor.map_comp]
    rfl
  pullEdge t (q 1) (q 0) (w 1) (w 0) (ε i)

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The degeneracy pulls the edge back to
the identity. On the triple chart the 12 pullback followed by the 01 pullback
equals the 02 pullback. -/
def EdgeLaws (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat))
    (ε : EdgeFamily B M₀) : Prop :=
  ∀ i, edgeAt B M₀ ε i (a := 0) (by decide) (SimplexCategory.σ (n := 0) 0) = Iso.refl _ ∧
    edgeAt B M₀ ε i (a := 2) (by decide) (SimplexCategory.δ (n := 1) 0) ≪≫
      edgeAt B M₀ ε i (a := 2) (by decide) (SimplexCategory.δ (n := 1) 2) =
      edgeAt B M₀ ε i (a := 2) (by decide) (SimplexCategory.δ (n := 1) 1)

/-- Paper: Complete Definition II.2.2.2.1, p. 161. Naturality of the edge under restriction,
enlargement and precision change, tested on the tensor generators. -/
def EdgeNatural (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat))
    (h₀ : FiniteCartesian (Rz) M₀) (ε : EdgeFamily B M₀) : Prop :=
  ∀ {i j : J} (t : i ⟶ j),
    let s := ((R).map (simplexArrow B t (ha := by decide) (hb := by decide) (𝟙 (SimplexCategory.mk 1)))).hom
    let r := ((Rz).map t.op.op).hom
    let P (k : Fin 2) : (ModuleCat.extendScalars s).obj ((ModuleCat.extendScalars (vertexScalar B i k)).obj (M₀.obj (op (op i)))) ≅
        (ModuleCat.extendScalars (vertexScalar B j k)).obj (M₀.obj (op (op j))) :=
      let w : s.comp (vertexScalar B i k) = (vertexScalar B j k).comp r := by
        change ((R).map _ ≫ (R).map _).hom = ((R).map _ ≫ (R).map _).hom
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl
      letI := h₀.2 t.op.op
      vertexSquare (vertexScalar B i k) s r (vertexScalar B j k) w
        (asIso (chartPullback (Rz) M₀ t.op.op))
    (ModuleCat.extendScalars s).mapIso (ε i) ≪≫ P 0 = P 1 ≪≫ ε j

local notation "Conn" => ObjectProperty.FullSubcategory (IsIConnection B.toBase B.normalization)

section TensorGenerators

open ModuleCat

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

/-- The tensor generator `1 ⊗ x` of a scalar extension. -/
@[reducible] private def generator (f : S →+* T) {M : ModuleCat.{u} S} (x : M) :
    (extendScalars f).obj M := (extendRestrictScalarsAdj f).unit.app M x

private theorem extend_hom_ext (f : S →+* T) {M : ModuleCat.{u} S} {N : ModuleCat.{u} T}
    {g h : (extendScalars f).obj M ⟶ N} (w : ∀ x : M, g (generator f x) = h (generator f x)) :
    g = h := by
  apply ((extendRestrictScalarsAdj f).homEquiv M N).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

private theorem map_generator (f : S →+* T) {M N : ModuleCat.{u} S} (g : M ⟶ N) (x : M) :
    (extendScalars f).map g (generator f x) = generator f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

private def scalarComp (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) (M : ModuleCat.{u} S) :
    (extendScalars h).obj M ≅ (extendScalars g).obj ((extendScalars f).obj M) :=
  eqToIso (congrArg (fun z => (extendScalars z).obj M) w.symm) ≪≫
    (extendScalarsComp f g).app M

private theorem scalarComp_generator (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) {M : ModuleCat.{u} S} (x : M) :
    (scalarComp f g h w M).hom (generator h x) = generator g (generator f x) := by
  subst h
  simp only [scalarComp, eqToIso_refl, Iso.refl_trans]
  exact extendScalarsComp_hom_app_one_tmul f g M x

private theorem extend_hom_ext_twice {V : Type u} [CommRing V]
    (p : S →+* T) (s : T →+* V) {L : ModuleCat.{u} S} {N : ModuleCat.{u} V}
    {g h : (extendScalars s).obj ((extendScalars p).obj L) ⟶ N}
    (w : ∀ x : L, g (generator s (generator p x)) = h (generator s (generator p x))) :
    g = h := by
  apply ((extendRestrictScalarsAdj s).homEquiv _ _).injective
  apply extend_hom_ext p
  exact w

private theorem eqToIso_generator {p q : S →+* T} (w : p = q) {L : ModuleCat.{u} S} (x : L) :
    (eqToIso (congrArg (fun z => (extendScalars z).obj L) w)).hom (generator p x) =
      generator q x := by
  subst q
  rfl

private theorem vertexSquare_generator {V : Type u} [CommRing V]
    (p : S →+* T) (s : T →+* V) (r : S →+* U) (q : U →+* V)
    (w : s.comp p = q.comp r) {L : ModuleCat.{u} S} {L' : ModuleCat.{u} U}
    (e : (extendScalars r).obj L ≅ L') (x : L) :
    (vertexSquare p s r q w e).hom (generator s (generator p x)) =
      generator q (e.hom (generator r x)) := by
  have hs : ((extendScalarsComp p s).app L).hom (generator (s.comp p) x) =
      generator s (generator p x) := extendScalarsComp_hom_app_one_tmul p s L x
  have hq : ((extendScalarsComp r q).app L).hom (generator (q.comp r) x) =
      generator q (generator r x) := extendScalarsComp_hom_app_one_tmul r q L x
  have hinv : ((extendScalarsComp p s).app L).inv (generator s (generator p x)) =
      generator (s.comp p) x := by
    rw [← hs]
    exact congrArg (fun f => f (generator (s.comp p) x))
      ((extendScalarsComp p s).app L).hom_inv_id
  have hw := eqToIso_generator w x
  simp only [vertexSquare, Iso.trans_hom, ModuleCat.comp_apply, Iso.symm_hom, hinv,
    Functor.mapIso_hom]
  rw [hw, hq, map_generator]

end TensorGenerators

section InducedPullback

open ModuleCat

variable {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))

private theorem chartPullback_factor {i j k : Cᵒᵖ}
    (p : i ⟶ j) (t : j ⟶ k) (q : i ⟶ k) (h : p ≫ t = q)
    (w : (F.map t).hom.comp (F.map p).hom = (F.map q).hom) :
    (scalarComp (F.map p).hom (F.map t).hom (F.map q).hom w (M.obj i)).hom ≫
        (extendScalars (F.map t).hom).map (chartPullback F M p) ≫ chartPullback F M t =
      chartPullback F M q := by
  apply extend_hom_ext
  intro x
  simp only [ModuleCat.comp_apply, scalarComp_generator, map_generator, chartPullback_one_tmul]
  exact (chartPullback_one_tmul F M t (M.map p x)).trans
    ((M.map_comp_apply p t x).symm.trans (M.congr_map_apply h x))

private theorem induced_pullEdge (hM : FiniteCartesian F M) {i j k : Cᵒᵖ}
    (p₀ p₁ : i ⟶ j) (t : j ⟶ k) (q₀ q₁ : i ⟶ k)
    (h₀ : p₀ ≫ t = q₀) (h₁ : p₁ ≫ t = q₁)
    (w₀ : (F.map t).hom.comp (F.map p₀).hom = (F.map q₀).hom)
    (w₁ : (F.map t).hom.comp (F.map p₁).hom = (F.map q₁).hom) :
    pullEdge (F.map t).hom (F.map q₁).hom (F.map q₀).hom w₁ w₀
      (edgeTransport F M hM p₀ p₁) = edgeTransport F M hM q₀ q₁ := by
  let E := extendScalars (F.map t).hom
  let c₀ := scalarComp (F.map p₀).hom (F.map t).hom (F.map q₀).hom w₀ (M.obj i)
  let c₁ := scalarComp (F.map p₁).hom (F.map t).hom (F.map q₁).hom w₁ (M.obj i)
  let ε := edgeTransport F M hM p₀ p₁
  have h : pullEdge (F.map t).hom (F.map q₁).hom (F.map q₀).hom w₁ w₀ ε =
      c₁ ≪≫ E.mapIso ε ≪≫ c₀.symm := by
    simp only [pullEdge, c₀, c₁, E, scalarComp, Iso.trans_symm, Iso.trans_assoc]
    rfl
  rw [h]
  apply Iso.ext
  have := hM.2 q₀
  rw [← cancel_mono (chartPullback F M q₀), edgeTransport_hom_chartPullback]
  rw [← chartPullback_factor F M p₀ t q₀ h₀ w₀, ← chartPullback_factor F M p₁ t q₁ h₁ w₁]
  change (c₁.hom ≫ E.map ε.hom ≫ c₀.inv) ≫ c₀.hom ≫ _ ≫ _ =
    c₁.hom ≫ E.map (chartPullback F M p₁) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hE := congrArg E.map (edgeTransport_hom_chartPullback F M hM p₀ p₁)
  simp only [Functor.map_comp] at hE
  rw [← Category.assoc (E.map ε.hom), hE]

private theorem chartPullback_square {i j k l : Cᵒᵖ}
    (p : i ⟶ j) (s : j ⟶ l) (r : i ⟶ k) (q : k ⟶ l)
    (h : p ≫ s = r ≫ q)
    (w : (F.map s).hom.comp (F.map p).hom = (F.map q).hom.comp (F.map r).hom)
    [IsIso (chartPullback F M r)] :
    (vertexSquare (F.map p).hom (F.map s).hom (F.map r).hom (F.map q).hom w
      (asIso (chartPullback F M r))).hom ≫ chartPullback F M q =
      (extendScalars (F.map s).hom).map (chartPullback F M p) ≫ chartPullback F M s := by
  apply extend_hom_ext_twice
  intro x
  simp only [ModuleCat.comp_apply, vertexSquare_generator, map_generator, asIso_hom,
    chartPullback_one_tmul]
  exact (chartPullback_one_tmul F M q (M.map r x)).trans
    (((M.map_comp_apply r q x).symm.trans
      (M.congr_map_apply h.symm x)).trans
      ((M.map_comp_apply p s x).trans (chartPullback_one_tmul F M s (M.map p x)).symm))

private theorem edgeTransport_square (hM : FiniteCartesian F M) {i j k l : Cᵒᵖ}
    (p₀ p₁ : i ⟶ j) (s : j ⟶ l) (r : i ⟶ k) (q₀ q₁ : k ⟶ l)
    (h₀ : p₀ ≫ s = r ≫ q₀) (h₁ : p₁ ≫ s = r ≫ q₁)
    (w₀ : (F.map s).hom.comp (F.map p₀).hom = (F.map q₀).hom.comp (F.map r).hom)
    (w₁ : (F.map s).hom.comp (F.map p₁).hom = (F.map q₁).hom.comp (F.map r).hom)
    (e : (extendScalars (F.map r).hom).obj (M.obj i) ≅ M.obj k)
    (he : e.hom = chartPullback F M r) :
    (extendScalars (F.map s).hom).mapIso (edgeTransport F M hM p₀ p₁) ≪≫
      vertexSquare (F.map p₀).hom (F.map s).hom (F.map r).hom (F.map q₀).hom w₀ e =
    vertexSquare (F.map p₁).hom (F.map s).hom (F.map r).hom (F.map q₁).hom w₁ e ≪≫
      edgeTransport F M hM q₀ q₁ := by
  have := hM.2 r
  obtain rfl : e = asIso (chartPullback F M r) := Iso.ext he
  apply Iso.ext
  have := hM.2 q₀
  rw [← cancel_mono (chartPullback F M q₀)]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    edgeTransport_hom_chartPullback, chartPullback_square F M _ _ _ _ h₀,
    chartPullback_square F M _ _ _ _ h₁, ← Functor.map_comp_assoc]

private theorem trans_mapIso_refl {S T : Type u} [CommRing S] [CommRing T] (p₀ p₁ : S →+* T)
    {L : ModuleCat.{u} S} (E : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (e : L ≅ L) (he : e = Iso.refl L) :
    E ≪≫ (extendScalars p₀).mapIso e = (extendScalars p₁).mapIso e ≪≫ E := by
  subst he
  simp only [Functor.mapIso_refl, Iso.trans_refl, Iso.refl_trans]

end InducedPullback

section Compat
open ModuleCat
variable {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat)}

/-- `χ` at the target of `p` restricts to `ψ` at its source. -/
private def Compat {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) (χ : M.obj j ⟶ M'.obj j) :
    Prop := ∀ x, χ (M.map p x) = M'.map p (ψ x)

private theorem compat_iff {i j : Cᵒᵖ} (p : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i)
    (χ : M.obj j ⟶ M'.obj j) :
    Compat F p ψ χ ↔ chartPullback F M p ≫ χ = (extendScalars (F.map p).hom).map ψ ≫ chartPullback F M' p := by
  constructor
  · intro h
    apply extend_hom_ext
    intro x
    simp only [ModuleCat.comp_apply, map_generator, chartPullback_one_tmul]
    exact h x
  · intro h x
    have := congrArg (fun g => g (generator (F.map p).hom x)) h
    simp only [ModuleCat.comp_apply, map_generator, chartPullback_one_tmul] at this
    exact this

private theorem compat_unique {i j : Cᵒᵖ} (p : i ⟶ j) (hp : IsIso (chartPullback F M p))
    {ψ : M.obj i ⟶ M'.obj i} {χ₁ χ₂ : M.obj j ⟶ M'.obj j}
    (h₁ : Compat F p ψ χ₁) (h₂ : Compat F p ψ χ₂) : χ₁ = χ₂ := by
  rw [compat_iff] at h₁ h₂
  rw [← cancel_epi (chartPullback F M p), h₁, h₂]

private theorem compat_exists {i j : Cᵒᵖ} (p : i ⟶ j) (hp : IsIso (chartPullback F M p))
    (ψ : M.obj i ⟶ M'.obj i) : ∃ χ, Compat F p ψ χ :=
  ⟨inv (chartPullback F M p) ≫ (extendScalars (F.map p).hom).map ψ ≫ chartPullback F M' p,
    (compat_iff F p ψ _).2 (by rw [IsIso.hom_inv_id_assoc])⟩

private theorem compat_trans {i j k : Cᵒᵖ} {p : i ⟶ j} {g : j ⟶ k}
    {ψ : M.obj i ⟶ M'.obj i} {χ : M.obj j ⟶ M'.obj j} {ω : M.obj k ⟶ M'.obj k}
    (h₁ : Compat F p ψ χ) (h₂ : Compat F g χ ω) : Compat F (p ≫ g) ψ ω := by
  intro x
  exact (congrArg ω (M.map_comp_apply p g x)).trans ((h₂ _).trans
    ((congrArg (M'.map g) (h₁ x)).trans (M'.map_comp_apply p g (ψ x)).symm))

private theorem compat_of_eq {i j : Cᵒᵖ} {p q : i ⟶ j} (h : p = q)
    {ψ : M.obj i ⟶ M'.obj i} {χ : M.obj j ⟶ M'.obj j} (hp : Compat F p ψ χ) :
    Compat F q ψ χ := h ▸ hp

private theorem compat_id {i : Cᵒᵖ} (ψ : M.obj i ⟶ M'.obj i) : Compat F (𝟙 i) ψ ψ := by
  intro x
  rw [M.map_id_apply, M'.map_id_apply]

private theorem compat_hom (t : M ⟶ M') {i j : Cᵒᵖ} (p : i ⟶ j) :
    Compat F p (t.app i) (t.app j) := fun x => PresheafOfModules.naturality_apply t p x

/-- The edge condition for a coefficient map is a common compatible extension. -/
private theorem edge_iff (hM : FiniteCartesian F M) (hM' : FiniteCartesian F M')
    {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j) (ψ : M.obj i ⟶ M'.obj i) :
    (edgeTransport F M hM p₀ p₁).hom ≫ (extendScalars (F.map p₀).hom).map ψ =
        (extendScalars (F.map p₁).hom).map ψ ≫ (edgeTransport F M' hM' p₀ p₁).hom ↔
      ∃ χ, Compat F p₀ ψ χ ∧ Compat F p₁ ψ χ := by
  have := hM'.2 p₀
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := compat_exists F p₀ (hM.2 p₀) ψ
    refine ⟨χ, hχ, (compat_iff F p₁ ψ χ).2 ?_⟩
    have h' := (compat_iff F p₀ ψ χ).1 hχ
    rw [← edgeTransport_hom_chartPullback F M hM p₀ p₁, Category.assoc, h', ← Category.assoc, h,
      Category.assoc, edgeTransport_hom_chartPullback]
  · rintro ⟨χ, h₀, h₁⟩
    rw [← cancel_mono (chartPullback F M' p₀), Category.assoc, Category.assoc,
      ← (compat_iff F p₀ ψ χ).1 h₀, edgeTransport_hom_chartPullback_assoc,
      edgeTransport_hom_chartPullback, (compat_iff F p₁ ψ χ).1 h₁]

private def homOfCompat (t : ∀ X, M.obj X ⟶ M'.obj X)
    (h : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), Compat F g (t X) (t Y)) : M ⟶ M' where
  app := t
  naturality g := ModuleCat.hom_ext (LinearMap.ext (h g))

end Compat

section Vertices
/-- The chart and precision of an object of the truncated site. -/
private def chartOf (X : (Tr)ᵒᵖ) : J := (X.unop.obj.index.1.1, X.unop.obj.index.2)

/-- The `k`-th vertex of an object of the truncated site. -/
private def vertexTo (X : (Tr)ᵒᵖ) (k : Fin (X.unop.obj.index.1.2.len + 1)) :
    op (simplexChart B (chartOf B X) 0 (by decide)) ⟶ X :=
  (ObjectProperty.homMk (⟨((𝟙 _, SimplexCategory.const _ _ k), 𝟙 _), fun _ _ => trivial⟩ :
    X.unop.obj ⟶ (simplexChart B (chartOf B X) 0 (by decide)).obj)).op

/-- The edge of an object of the truncated site from vertex `0` to vertex `k`. -/
private def edgeTo (X : (Tr)ᵒᵖ) (k : Fin (X.unop.obj.index.1.2.len + 1)) :
    op (simplexChart B (chartOf B X) 1 (by decide)) ⟶ X :=
  (ObjectProperty.homMk (⟨((𝟙 _, SimplexCategory.mkOfLe 0 k (Fin.zero_le _)), 𝟙 _),
    fun _ _ => trivial⟩ : X.unop.obj ⟶ (simplexChart B (chartOf B X) 1 (by decide)).obj)).op

/-- The chart change underlying an arrow of the truncated site. -/
private def chartHom {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) : chartOf B X ⟶ chartOf B Y :=
  (g.unop.hom.indices.1.1, g.unop.hom.indices.2)

private theorem vertexTo_comp {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) :
    vertexTo B X 0 ≫ g = (degreeZeroCharts B).op.map (chartHom B g).op.op ≫
      vertexTo B Y (g.unop.hom.indices.1.2.toOrderHom 0) :=
  rfl

private theorem vertexTo_self (i : J) :
    vertexTo B (op (simplexChart B i 0 (by decide))) 0 = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply (PrismaticOpen.Hom.eq_iff _ _).2
  exact Prod.ext (Prod.ext rfl SimplexCategory.const_eq_id) rfl

private theorem compat_res {M M' : PresheafOfModules.{u} ((R) ⋙ forget₂ _ RingCat)}
    (φ : (res).obj M ⟶ (res).obj M') {i j : (Jᵒᵖ)ᵒᵖ} (τ : i ⟶ j) :
    Compat (R) ((degreeZeroCharts B).op.map τ) (φ.app i) (φ.app j) :=
  fun x => PresheafOfModules.naturality_apply φ τ x

end Vertices


/-- Paper: Complete Definition II.2.2.2.1, p. 161. A degree-zero coefficient map commutes
with the edge transport at every chart and precision exactly when it extends
uniquely to a morphism of cartesian presentations. -/
theorem res_hom_edge (M M' : Conn) (φ : (res).obj M.obj ⟶ (res).obj M'.obj) :
    (∀ i : J,
      (edgeTransport (R) M.obj M.property (vertexInclusion B i 0) (vertexInclusion B i 1)).hom ≫
        (ModuleCat.extendScalars (vertexScalar B i 0)).map (φ.app (op (op i))) =
      (ModuleCat.extendScalars (vertexScalar B i 1)).map (φ.app (op (op i))) ≫
        (edgeTransport (R) M'.obj M'.property (vertexInclusion B i 0) (vertexInclusion B i 1)).hom) ↔
    ∃! t : M ⟶ M', (res).map t.hom = φ := by
  constructor
  · intro hedge
    have hE (i : J) := (edge_iff (R) M.property M'.property _ _ (φ.app (op (op i)))).1 (hedge i)
    have hex (X : (Tr)ᵒᵖ) := compat_exists (R) (vertexTo B X 0) (M.property.2 _)
      (φ.app (op (op (chartOf B X))))
    let t : ∀ X, M.obj.obj X ⟶ M'.obj.obj X := fun X => (hex X).choose
    have ht (X : (Tr)ᵒᵖ) : Compat (R) (vertexTo B X 0) (φ.app (op (op (chartOf B X)))) (t X) :=
      (hex X).choose_spec
    have hv (X : (Tr)ᵒᵖ) (k : Fin (X.unop.obj.index.1.2.len + 1)) :
        Compat (R) (vertexTo B X k) (φ.app (op (op (chartOf B X)))) (t X) := by
      obtain ⟨χ, h₀, h₁⟩ := hE (chartOf B X)
      obtain ⟨ω, hω⟩ := compat_exists (R) (edgeTo B X k) (M.property.2 _) χ
      have e0 : ω = t X :=
        compat_unique (R) (vertexTo B X 0) (M.property.2 _) (compat_trans (R) h₀ hω) (ht X)
      rw [← e0]
      exact compat_trans (R) h₁ hω
    have hnat {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) : Compat (R) g (t X) (t Y) := by
      obtain ⟨ω, hω⟩ := compat_exists (R) g (M.property.2 g) (t X)
      have h1 := compat_trans (R) (ht X) hω
      have h2 := compat_trans (R) (compat_res B φ (chartHom B g).op.op)
        (hv Y (g.unop.hom.indices.1.2.toOrderHom 0))
      have e : ω = t Y := compat_unique (R) _ (M.property.2 _) h1
        (compat_of_eq (R) (vertexTo_comp B g).symm h2)
      rw [← e]
      exact hω
    let T : M ⟶ M' := ObjectProperty.homMk (homOfCompat (R) t hnat)
    have hT : (res).map T.hom = φ := by
      apply PresheafOfModules.hom_ext
      rintro ⟨⟨i⟩⟩
      exact compat_unique (R) (vertexTo B (op (simplexChart B i 0 (by decide))) 0)
        (M.property.2 _) (ht _) (compat_of_eq (R) (vertexTo_self B i).symm (compat_id (R) _))
    refine ⟨T, hT, fun T' hT' => ?_⟩
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    have hX : T'.hom.app (op (simplexChart B (chartOf B X) 0 (by decide))) =
        φ.app (op (op (chartOf B X))) := by
      rw [← hT']
      rfl
    exact compat_unique (R) _ (M.property.2 _) (hX ▸ compat_hom (R) T'.hom (vertexTo B X 0)) (ht X)
  · rintro ⟨T, hT, -⟩ i
    apply (edge_iff (R) M.property M'.property _ _ _).2
    have hX : T.hom.app (op (simplexChart B i 0 (by decide))) = φ.app (op (op i)) := by
      rw [← hT]
      rfl
    exact ⟨T.hom.app _, hX ▸ compat_hom (R) T.hom _, hX ▸ compat_hom (R) T.hom _⟩

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. An identified degree-zero restriction
realizes the prescribed edge in the orientation from position one to zero. -/
def RealizesEdge (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat))
    (ε : EdgeFamily B M₀) (M : Conn) (e : (res).obj M.obj ≅ M₀) : Prop :=
  ∀ i : J, edgeTransport (R) M.obj M.property (vertexInclusion B i 0) (vertexInclusion B i 1) ≪≫
    (ModuleCat.extendScalars (vertexScalar B i 0)).mapIso ((PresheafOfModules.evaluation _ (op (op i))).mapIso e) =
    (ModuleCat.extendScalars (vertexScalar B i 1)).mapIso ((PresheafOfModules.evaluation _ (op (op i))).mapIso e) ≪≫ ε i

section ScalarExtension

open ModuleCat

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]
    {L : ModuleCat.{u} S} {M : ModuleCat.{u} T} {N : ModuleCat.{u} U}

/-- A function exhibiting its target as the indicated extension of scalars. -/
private def BaseMap (p : S →+* T) (a : L → M) : Prop :=
  ∃ e : (extendScalars p).obj L ≅ M, ∀ x, e.hom (generator p x) = a x

private theorem BaseMap.congr {p q : S →+* T} {a : L → M}
    (ha : BaseMap p a) (h : p = q) : BaseMap q a := h ▸ ha

private theorem BaseMap.gen (p : S →+* T) (L : ModuleCat.{u} S) :
    BaseMap p (generator p (M := L)) :=
  ⟨Iso.refl _, fun _ => rfl⟩

private theorem BaseMap.id (p : S →+* S) (h : p = RingHom.id _) (L : ModuleCat.{u} S) :
    BaseMap p (fun x : L => x) := by
  subst p
  exact ⟨(extendScalarsId S).app L, extendScalarsId_hom_app_one_tmul L⟩

private theorem BaseMap.comp {p : S →+* T} {s : T →+* U} {q : S →+* U}
    {a : L → M} {b : M → N} (ha : BaseMap p a) (hb : BaseMap s b) (h : s.comp p = q) :
    BaseMap q (fun x => b (a x)) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨scalarComp p s q h L ≪≫ (extendScalars s).mapIso e ≪≫ d, fun x => ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, scalarComp_generator,
    map_generator, he, hd]

private theorem BaseMap.factor {p : S →+* T} (s : T →+* U) {q : S →+* U}
    {a : L → M} {b : L → N} (ha : BaseMap p a) (hb : BaseMap q b) (h : s.comp p = q) :
    ∃ c : M → N, BaseMap s c ∧ ∀ x, c (a x) = b x := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let i := scalarComp p s q h L ≪≫ (extendScalars s).mapIso e
  let j := i.symm ≪≫ d
  refine ⟨fun y => j.hom (generator s y), ⟨j, fun _ => rfl⟩, fun x => ?_⟩
  have hi : i.hom (generator q x) = generator s (a x) := by
    simp only [i, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, scalarComp_generator,
      map_generator, he]
  dsimp only
  rw [← hi, ← ModuleCat.comp_apply, show i.hom ≫ j.hom = d.hom from i.hom_inv_id_assoc _, hd]

private theorem BaseMap.ext {p : S →+* T} {s : T →+* U}
    {a : L → M} {b c : M → N} (ha : BaseMap p a) (hb : BaseMap s b) (hc : BaseMap s c)
    (h : ∀ x, b (a x) = c (a x)) : b = c := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  obtain ⟨i, hi⟩ := hc
  have hdi : d.hom = i.hom := by
    rw [← cancel_epi ((extendScalars s).map e.hom)]
    apply extend_hom_ext_twice
    intro x
    simp only [ModuleCat.comp_apply, map_generator, he, hd, hi, h]
  funext y
  rw [← hd, ← hi, hdi]

private theorem finiteProjective_extension (p : S →+* T) (L : ModuleCat.{u} S)
    (h : Module.Finite S L ∧ Module.Projective S L) :
    Module.Finite T ((extendScalars p).obj L) ∧ Module.Projective T ((extendScalars p).obj L) := by
  let := p.toAlgebra
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs (Module.Finite T (TensorProduct S T L)),
    inferInstanceAs (Module.Projective T (TensorProduct S T L))⟩

end ScalarExtension

section EdgePairs

open ModuleCat

variable {S T U V : Type u} [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    {L : ModuleCat.{u} S} {N : ModuleCat.{u} U} {p₀ p₁ : S →+* T}
    {E : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L}

/-- The two maps from a vertex module into a common module are related by
the edge if they are induced by one base change from the edge module. -/
private def EdgePair (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (t : T →+* U) (a b : L → N) : Prop :=
  ∃ d : (extendScalars p₀).obj L → N, BaseMap t d ∧
    (∀ x, d (generator p₀ x) = a x) ∧ (∀ x, d (ε.hom (generator p₁ x)) = b x)

private theorem EdgePair.congr {t t' : T →+* U} {a b a' b' : L → N}
    (h : EdgePair E t a b) (ht : t = t') (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) :
    EdgePair E t' a' b' := by
  rw [← ht, ← funext ha, ← funext hb]
  exact h

private theorem EdgePair.unique {t : T →+* U} {a b a' b' : L → N}
    (h : EdgePair E t a b) (h' : EdgePair E t a' b') (h₀ : ∀ x, a x = a' x) :
    ∀ x, b x = b' x := by
  obtain ⟨d, hd, ha, hb⟩ := h
  obtain ⟨d', hd', ha', hb'⟩ := h'
  have he := (BaseMap.gen p₀ L).ext hd hd' fun x => (ha x).trans ((h₀ x).trans (ha' x).symm)
  subst d'
  exact fun x => (hb x).symm.trans (hb' x)

private theorem EdgePair.post {t : T →+* U} {s : U →+* V} {q : T →+* V}
    {a b : L → N} {P : ModuleCat.{u} V} {c : N → P}
    (h : EdgePair E t a b) (hc : BaseMap s c) (w : s.comp t = q) :
    EdgePair E q (fun x => c (a x)) (fun x => c (b x)) := by
  obtain ⟨d, hd, ha, hb⟩ := h
  exact ⟨_, hd.comp hc w, fun x => congrArg c (ha x), fun x => congrArg c (hb x)⟩

private theorem edgePair_pull (t : T →+* U) (q₁ q₀ : S →+* U)
    (w₁ : t.comp p₁ = q₁) (w₀ : t.comp p₀ = q₀)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (e : (extendScalars q₀).obj L ≅ N) :
    EdgePair ε t (fun x => e.hom (generator q₀ x))
      (fun x => (pullEdge t q₁ q₀ w₁ w₀ ε ≪≫ e).hom (generator q₁ x)) := by
  let c₀ := scalarComp p₀ t q₀ w₀ L
  let c₁ := scalarComp p₁ t q₁ w₁ L
  let d := c₀.symm ≪≫ e
  have he : pullEdge t q₁ q₀ w₁ w₀ ε ≪≫ e = c₁ ≪≫ (extendScalars t).mapIso ε ≪≫ d := by
    simp only [pullEdge, c₀, c₁, d, scalarComp, Iso.trans_symm, Iso.trans_assoc]
    rfl
  refine ⟨fun y => d.hom (generator t y), ⟨d, fun _ => rfl⟩, fun x => ?_, fun x => ?_⟩
  all_goals dsimp only
  · rw [← scalarComp_generator p₀ t q₀ w₀, ← ModuleCat.comp_apply,
      show c₀.hom ≫ d.hom = e.hom from c₀.hom_inv_id_assoc _]
  · rw [he]
    simp only [c₁, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply,
      scalarComp_generator, map_generator]

private theorem edgePair_square (s : T →+* V) (r : S →+* U) (q₀ q₁ : U →+* V)
    (w₀ : s.comp p₀ = q₀.comp r) (w₁ : s.comp p₁ = q₁.comp r)
    (e : (extendScalars r).obj L ≅ N)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (ε' : (extendScalars q₁).obj N ≅ (extendScalars q₀).obj N)
    (h : (extendScalars s).mapIso ε ≪≫ vertexSquare p₀ s r q₀ w₀ e =
      vertexSquare p₁ s r q₁ w₁ e ≪≫ ε') :
    EdgePair ε s (fun x => generator q₀ (e.hom (generator r x)))
      (fun x => ε'.hom (generator q₁ (e.hom (generator r x)))) := by
  let d := vertexSquare p₀ s r q₀ w₀ e
  refine ⟨fun y => d.hom (generator s y), ⟨d, fun _ => rfl⟩,
    vertexSquare_generator _ _ _ _ _ _, fun x => ?_⟩
  have hw := congrArg (fun i => i.hom (generator s (generator p₁ x))) h
  simp only [Iso.trans_hom, ModuleCat.comp_apply, Functor.mapIso_hom, map_generator,
    vertexSquare_generator] at hw
  exact hw

private theorem edgePair_exists (t : T →+* U) {q₀ q₁ : S →+* U}
    (w₀ : t.comp p₀ = q₀) (w₁ : t.comp p₁ = q₁)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    {a : L → N} (ha : BaseMap q₀ a) :
    ∃ b : L → N, BaseMap q₁ b ∧ EdgePair ε t a b := by
  obtain ⟨d, hd, e⟩ := (BaseMap.gen p₀ L).factor t ha w₀
  have h₁ : BaseMap p₁ (fun x => ε.hom (generator p₁ x)) := ⟨ε, fun _ => rfl⟩
  exact ⟨_, h₁.comp hd w₁, d, hd, e, fun _ => rfl⟩

private theorem pairs_of_cocycle
    (t₀ t₁ t₂ : T →+* U) (q₀ q₁ q₂ : S →+* U)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (h₀₂ : t₀.comp p₁ = q₂) (h₀₁ : t₀.comp p₀ = q₁)
    (h₂₁ : t₂.comp p₁ = q₁) (h₂₀ : t₂.comp p₀ = q₀)
    (h₁₂ : t₁.comp p₁ = q₂) (h₁₀ : t₁.comp p₀ = q₀)
    (law : pullEdge t₀ q₂ q₁ h₀₂ h₀₁ ε ≪≫ pullEdge t₂ q₁ q₀ h₂₁ h₂₀ ε =
      pullEdge t₁ q₂ q₀ h₁₂ h₁₀ ε) :
    ∃ b c : L → (extendScalars q₀).obj L,
      EdgePair ε t₂ (generator q₀) b ∧ EdgePair ε t₁ (generator q₀) c ∧ EdgePair ε t₀ b c := by
  have h := edgePair_pull t₀ q₂ q₁ h₀₂ h₀₁ ε (pullEdge t₂ q₁ q₀ h₂₁ h₂₀ ε)
  rw [law] at h
  have a := edgePair_pull t₂ q₁ q₀ h₂₁ h₂₀ ε (Iso.refl _)
  have b := edgePair_pull t₁ q₂ q₀ h₁₂ h₁₀ ε (Iso.refl _)
  rw [Iso.trans_refl] at a b
  exact ⟨_, _, a, b, h⟩

end EdgePairs

section Assembly

open ModuleCat
variable {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (A : ∀ X, ModuleCat.{u} (F.obj X)) (f : ∀ {X Y : Cᵒᵖ}, (X ⟶ Y) → A X → A Y)

private def assembleMap
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g)) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    A X ⟶ (restrictScalars (F.map g).hom).obj (A Y) :=
  (extendRestrictScalarsAdj (F.map g).hom).homEquiv _ _ (hf g).choose.hom

private theorem assembleMap_apply
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g)) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : A X) :
    assembleMap F A f hf g x = f g x := (hf g).choose_spec x

private def assemble (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g))
    (hid : ∀ X (x : A X), f (𝟙 X) x = x)
    (hcomp : ∀ {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z) (x : A X), f (g ≫ h) x = f h (f g x)) :
    PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat) where
  obj := A
  map := assembleMap F A f hf
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (assembleMap_apply F A f hf (𝟙 X) x).trans (hid X x))
  map_comp g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change assembleMap F A f hf (g ≫ h) x =
      assembleMap F A f hf h (assembleMap F A f hf g x)
    rw [assembleMap_apply, assembleMap_apply, assembleMap_apply, hcomp]

private theorem assemble_cartesian
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g))
    (hid : ∀ X (x : A X), f (𝟙 X) x = x)
    (hcomp : ∀ {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z) (x : A X), f (g ≫ h) x = f h (f g x))
    (hA : ∀ X, Module.Finite (F.obj X) (A X) ∧ Module.Projective (F.obj X) (A X)) :
    FiniteCartesian F (assemble F A f hf hid hcomp) := by
  refine ⟨hA, fun {X Y} g => ?_⟩
  have he : chartPullback F (assemble F A f hf hid hcomp) g = (hf g).choose.hom := by
    apply extend_hom_ext
    intro x
    exact (chartPullback_one_tmul _ _ g x).trans
      ((assembleMap_apply F A f hf g x).trans ((hf g).choose_spec x).symm)
  rw [he]
  exact (hf g).choose.isIso_hom

private theorem baseMap_of_cartesian (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))
    (hM : FiniteCartesian F M) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    BaseMap (F.map g).hom (fun x : M.obj X => (M.map g x : M.obj Y)) := by
  have := hM.2 g
  exact ⟨asIso (chartPullback F M g), chartPullback_one_tmul F M g⟩

end Assembly

section BaseIso

open ModuleCat
variable {S : Type u} [CommRing S]

private theorem BaseMap.iso {L M : ModuleCat.{u} S} {p : S →+* S}
    {a : L → M} (ha : BaseMap p a) (hp : p = RingHom.id _) :
    ∃ e : L ≅ M, ∀ x, e.hom x = a x := by
  subst p
  obtain ⟨e, he⟩ := ha
  exact ⟨((extendScalarsId S).app L).symm ≪≫ e, he⟩

private theorem iso_of_baseMaps {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (M N : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat)) (v : ∀ i, M.obj i → N.obj i)
    (hv : ∀ i, BaseMap (RingHom.id (F.obj i)) (v i))
    (hr : ∀ {i j : Cᵒᵖ} (g : i ⟶ j) x, N.map g (v i x) = v j (M.map g x)) :
    ∃ e : M ≅ N, ∀ i x, e.hom.app i x = v i x := by
  choose e he using fun i => (hv i).iso rfl
  refine ⟨PresheafOfModules.isoMk e ?_, he⟩
  intro i j g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (he j (M.map g x)).trans ((hr g x).symm.trans (congrArg (N.map g) (he i x).symm))

end BaseIso

section EdgeIso

open ModuleCat

private theorem realizes_of_pair {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat)) (hM : FiniteCartesian F M)
    {i j : Cᵒᵖ} (p₀ p₁ : i ⟶ j)
    {A : ModuleCat.{u} (F.obj i)} (e : A ≅ M.obj i)
    (E : (extendScalars (F.map p₁).hom).obj A ≅ (extendScalars (F.map p₀).hom).obj A)
    (h : EdgePair E (RingHom.id (F.obj j))
      (fun x => (M.map p₀ (e.hom x) : M.obj j)) (fun x => (M.map p₁ (e.hom x) : M.obj j))) :
    edgeTransport F M hM p₀ p₁ ≪≫ (extendScalars (F.map p₀).hom).mapIso e.symm =
      (extendScalars (F.map p₁).hom).mapIso e.symm ≪≫ E := by
  obtain ⟨d, hd, h₀, h₁⟩ := h
  obtain ⟨D, he⟩ := hd.iso rfl
  let P := extendScalars (F.map p₀).hom
  let Q := extendScalars (F.map p₁).hom
  have a : P.map e.hom ≫ chartPullback F M p₀ = D.hom := by
    apply extend_hom_ext
    intro x
    simp only [P, ModuleCat.comp_apply, map_generator, he, h₀, chartPullback_one_tmul]
    rfl
  have b : Q.map e.hom ≫ chartPullback F M p₁ = E.hom ≫ D.hom := by
    apply extend_hom_ext
    intro x
    simp only [Q, ModuleCat.comp_apply, map_generator, he, h₁, chartPullback_one_tmul]
    rfl
  apply Iso.ext
  rw [← cancel_epi (Q.map e.hom), ← cancel_mono D.hom]
  change (Q.map e.hom ≫ (edgeTransport F M hM p₀ p₁).hom ≫ P.map e.inv) ≫ D.hom =
    (Q.map e.hom ≫ Q.map e.inv ≫ E.hom) ≫ D.hom
  rw [Iso.hom_inv_id_map_assoc, ← b, Category.assoc, Category.assoc, ← a,
    Iso.inv_hom_id_map_assoc, edgeTransport_hom_chartPullback]

end EdgeIso

section VertexMaps

open ModuleCat
variable (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat)) (ε : EdgeFamily B M₀)
local notation "L" i:max => M₀.obj (op (op i))
local notation "ρ" f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map (R) f)

private theorem scalar_triangle {X Y Z : (Tr)ᵒᵖ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) : (ρ g).comp (ρ f) = ρ h := by
  rw [← w, Functor.map_comp]
  rfl

private def edgeBetween (X : (Tr)ᵒᵖ) (i j : Fin (X.unop.obj.index.1.2.len + 1)) (h : i ≤ j) :
    op (simplexChart B (chartOf B X) 1 (by decide)) ⟶ X :=
  (ObjectProperty.homMk (⟨((𝟙 _, SimplexCategory.mkOfLe i j h), 𝟙 _),
    fun _ _ => trivial⟩ : X.unop.obj ⟶ (simplexChart B (chartOf B X) 1 (by decide)).obj)).op

private def tripleTo (X : (Tr)ᵒᵖ) (i j : Fin (X.unop.obj.index.1.2.len + 1)) (h : i ≤ j) :
    op (simplexChart B (chartOf B X) 2 (by decide)) ⟶ X :=
  (ObjectProperty.homMk (⟨((𝟙 _, SimplexCategory.mkOfLeComp 0 i j (Fin.zero_le _) h), 𝟙 _),
    fun _ _ => trivial⟩ : X.unop.obj ⟶ (simplexChart B (chartOf B X) 2 (by decide)).obj)).op

private def faceTo (i : J) (k : Fin 3) :=
  simplexArrow B (𝟙 i) (ha := by decide) (hb := by decide) (SimplexCategory.δ (n := 1) k)

private theorem faceTo_tripleTo (X : (Tr)ᵒᵖ) (i j : Fin (X.unop.obj.index.1.2.len + 1)) (h : i ≤ j) :
    faceTo B (chartOf B X) 2 ≫ tripleTo B X i j h = edgeTo B X i ∧
    faceTo B (chartOf B X) 1 ≫ tripleTo B X i j h = edgeTo B X j ∧
    faceTo B (chartOf B X) 0 ≫ tripleTo B X i j h = edgeBetween B X i j h := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply (PrismaticOpen.Hom.eq_iff _ _).2
    exact Prod.ext (Prod.ext rfl (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)) rfl

@[reducible] private def tripleVertex (i : J) (k : Fin 3) :=
  simplexArrow B (𝟙 i) (ha := Nat.zero_le 2) (hb := by decide)
    (SimplexCategory.const (.mk 0) (.mk 2) k)

/-- The three face comparisons have one common middle vertex by the cocycle. -/
private theorem triple_pairs (laws : EdgeLaws B M₀ ε) (i : J) :
    let p := ρ (tripleVertex B i 0)
    let a := generator p (M := L i)
    ∃ b c : (L i) → (extendScalars p).obj (L i),
      EdgePair (ε i) (ρ (faceTo B i 2)) a b ∧
      EdgePair (ε i) (ρ (faceTo B i 1)) a c ∧
      EdgePair (ε i) (ρ (faceTo B i 0)) b c := by
  have law := (laws i).2
  dsimp only [edgeAt] at law
  exact pairs_of_cocycle _ _ _ _ _ _ (ε i) _ _ _ _ _ _ law

private def simplexModule (X : (Tr)ᵒᵖ) : ModuleCat.{u} ((R).obj X) :=
  (extendScalars (ρ (vertexTo B X 0))).obj (L (chartOf B X))

/-- Extend from position zero along each edge out of zero. Pulling back the
triple along the positions `0, i, j` shows that these maps realize every edge,
including when two or all three positions coincide. -/
private theorem vertex_maps (laws : EdgeLaws B M₀ ε) (X : (Tr)ᵒᵖ) :
    ∃ v : Fin (X.unop.obj.index.1.2.len + 1) → (L (chartOf B X)) → simplexModule B M₀ X,
      (∀ i, BaseMap (ρ (vertexTo B X i)) (v i)) ∧
      ∀ i j (h : i ≤ j), EdgePair (ε (chartOf B X)) (ρ (edgeBetween B X i j h)) (v i) (v j) := by
  let a := chartOf B X
  let p := ρ (vertexTo B X 0)
  have hex (k : Fin (X.unop.obj.index.1.2.len + 1)) : ∃ b : (L a) → simplexModule B M₀ X,
      BaseMap (ρ (vertexTo B X k)) b ∧
      EdgePair (ε a) (ρ (edgeTo B X k)) (generator p) b :=
    edgePair_exists (ρ (edgeTo B X k))
      (scalar_triangle B (f := vertexInclusion B a 0) (g := edgeTo B X k) (h := vertexTo B X 0) rfl)
      (scalar_triangle B (f := vertexInclusion B a 1) (g := edgeTo B X k) (h := vertexTo B X k) rfl)
      (ε a) (BaseMap.gen p (L a))
  choose v hv hw using hex
  refine ⟨v, hv, fun i j h => ?_⟩
  let q := ρ (tripleVertex B a 0)
  let t := ρ (tripleTo B X i j h)
  obtain ⟨d, hd, he⟩ := (BaseMap.gen q (L a)).factor t (BaseMap.gen p (L a))
    (scalar_triangle B (f := tripleVertex B a 0) (g := tripleTo B X i j h)
      (h := vertexTo B X 0) rfl)
  obtain ⟨b, c, hb, hc, hbc⟩ := triple_pairs B M₀ ε laws a
  obtain ⟨fi, fj, fij⟩ := faceTo_tripleTo B X i j h
  have hi := (hb.post hd (scalar_triangle B fi)).unique (hw i) he
  have hj := (hc.post hd (scalar_triangle B fj)).unique (hw j) he
  rw [← funext hi, ← funext hj]
  exact hbc.post hd (scalar_triangle B fij)

private def changeEdge {i j : J} (t : i ⟶ j) :=
  simplexArrow B t (ha := by decide) (hb := by decide) (𝟙 (SimplexCategory.mk 1))

private theorem change_pair (h₀ : FiniteCartesian (Rz) M₀) (nat : EdgeNatural B M₀ h₀ ε)
    {i j : J} (t : i ⟶ j) :
    EdgePair (ε i) (ρ (changeEdge B t))
      (fun x => generator (vertexScalar B j 0) (M₀.map t.op.op x : L j))
      (fun x => (ε j).hom (generator (vertexScalar B j 1) (M₀.map t.op.op x : L j))) := by
  have := h₀.2 t.op.op
  have w (k : Fin 2) : (ρ (changeEdge B t)).comp (vertexScalar B i k) =
      (vertexScalar B j k).comp ((Rz).map t.op.op).hom := by
    change ((R).map _ ≫ (R).map _).hom = ((R).map _ ≫ (R).map _).hom
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hs := edgePair_square _ _ _ _ (w 0) (w 1)
    (asIso (chartPullback (Rz) M₀ t.op.op)) (ε i) (ε j) (nat t)
  simp only [asIso_hom, generator, chartPullback_one_tmul] at hs
  exact hs

private theorem edgeTo_comp {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) (k : Fin (X.unop.obj.index.1.2.len + 1)) :
    let θ := g.unop.hom.indices.1.2.toOrderHom
    edgeTo B X k ≫ g = changeEdge B (chartHom B g) ≫
      edgeBetween B Y (θ 0) (θ k) (θ.monotone (Fin.zero_le _)) := by
  intro θ
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply (PrismaticOpen.Hom.eq_iff _ _).2
  exact Prod.ext (Prod.ext rfl (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)) rfl

/-- The comparison defined on the first vertex respects every other vertex.
Compare the two ways of mapping the edge from zero to that vertex. -/
private theorem arrow_map
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.obj.index.1.2.len + 1) →
      (L (chartOf B X)) → simplexModule B M₀ X)
    (h₀ : FiniteCartesian (Rz) M₀) (nat : EdgeNatural B M₀ h₀ ε)
    (hv : ∀ X i, BaseMap (ρ (vertexTo B X i)) (v X i))
    (hw : ∀ X i j (h : i ≤ j),
      EdgePair (ε (chartOf B X)) (ρ (edgeBetween B X i j h)) (v X i) (v X j))
    {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) :
    ∃ f : simplexModule B M₀ X → simplexModule B M₀ Y, BaseMap (ρ g) f ∧
      ∀ k x, f (v X k x) =
        v Y (g.unop.hom.indices.1.2.toOrderHom k) (M₀.map (chartHom B g).op.op x) := by
  let t := chartHom B g
  let θ := g.unop.hom.indices.1.2.toOrderHom
  have hm := (baseMap_of_cartesian (Rz) M₀ h₀ t.op.op).comp (hv Y (θ 0))
    (scalar_triangle B (f := (degreeZeroCharts B).op.map t.op.op)
      (g := vertexTo B Y (θ 0)) rfl)
  obtain ⟨f, hf, h⟩ := (hv X 0).factor (ρ g) hm (scalar_triangle B (vertexTo_comp B g))
  refine ⟨f, hf, fun k => ?_⟩
  have h₁ := (hw X 0 k (Fin.zero_le _)).post hf (scalar_triangle B (edgeTo_comp B g k))
  obtain ⟨d, hd, ha, hb⟩ := hw Y (θ 0) (θ k) (θ.monotone (Fin.zero_le _))
  have h₂ := (change_pair B M₀ ε h₀ nat t).post hd
    (scalar_triangle B (f := changeEdge B t)
      (g := edgeBetween B Y (θ 0) (θ k) (θ.monotone (Fin.zero_le _))) rfl)
  exact fun x => (h₁.unique h₂ (fun y => (h y).trans (ha _).symm) x).trans (hb _)

private theorem scalar_self (F : (Tr)ᵒᵖ ⥤ CommRingCat.{u}) {X : (Tr)ᵒᵖ} {g : X ⟶ X} (h : g = 𝟙 _) :
    (F.map g).hom = RingHom.id _ := by
  rw [h, F.map_id]
  rfl

/-- Composition and identity can be tested on the generators at position zero. -/
private theorem diagram
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.obj.index.1.2.len + 1) →
      (L (chartOf B X)) → simplexModule B M₀ X)
    (h₀ : FiniteCartesian (Rz) M₀) (nat : EdgeNatural B M₀ h₀ ε)
    (hv : ∀ X i, BaseMap (ρ (vertexTo B X i)) (v X i))
    (hw : ∀ X i j (h : i ≤ j),
      EdgePair (ε (chartOf B X)) (ρ (edgeBetween B X i j h)) (v X i) (v X j)) :
    ∃ f : ∀ {X Y : (Tr)ᵒᵖ}, (X ⟶ Y) → simplexModule B M₀ X → simplexModule B M₀ Y,
      (∀ {X Y} (g : X ⟶ Y), BaseMap (ρ g) (f g)) ∧
      (∀ X x, f (𝟙 X) x = x) ∧
      (∀ {X Y Z} (g : X ⟶ Y) (h : Y ⟶ Z) x, f (g ≫ h) x = f h (f g x)) ∧
      ∀ {X Y} (g : X ⟶ Y) k x, f g (v X k x) =
        v Y (g.unop.hom.indices.1.2.toOrderHom k) (M₀.map (chartHom B g).op.op x) := by
  have maps {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) := arrow_map B M₀ ε v h₀ nat hv hw g
  let f {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) := (maps g).choose
  have hf {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) : BaseMap (ρ g) (f g) := (maps g).choose_spec.1
  have ht {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) k x : f g (v X k x) =
      v Y (g.unop.hom.indices.1.2.toOrderHom k) (M₀.map (chartHom B g).op.op x) :=
    (maps g).choose_spec.2 k x
  refine ⟨@f, @hf, ?_, ?_, @ht⟩
  · intro X x
    refine congrFun ((hv X 0).ext (hf (𝟙 X)) (BaseMap.id _ (scalar_self B (R) (g := 𝟙 X) rfl) _) ?_) x
    intro x
    exact (ht (𝟙 X) 0 x).trans (congrArg (v X 0) (M₀.map_id_apply _ x))
  · intro X Y Z g h y
    have hc := (hf g).comp (hf h) (scalar_triangle B (f := g) (g := h) rfl)
    refine congrFun ((hv X 0).ext (hf (g ≫ h)) hc ?_) y
    intro x
    let k := g.unop.hom.indices.1.2.toOrderHom 0
    let l := h.unop.hom.indices.1.2.toOrderHom k
    have w := congrArg (v Z l)
      (M₀.map_comp_apply (chartHom B g).op.op (chartHom B h).op.op x)
    exact (ht (g ≫ h) 0 x).trans (w.trans ((ht h k (M₀.map (chartHom B g).op.op x)).symm.trans
      (congrArg (f h) (ht g 0 x).symm)))

private theorem edgeBetween_self (i : J) :
    edgeBetween B (op (simplexChart B i 1 (by decide))) 0 1 (Fin.zero_le _) = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply (PrismaticOpen.Hom.eq_iff _ _).2
  exact Prod.ext (Prod.ext rfl (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)) rfl

/-- Assemble the maps on tensor generators, retaining the compatible vertex
maps so the original coefficients and transport can be recovered. -/
private theorem cartesian_presentation (h₀ : FiniteCartesian (Rz) M₀) (nat : EdgeNatural B M₀ h₀ ε)
    (laws : EdgeLaws B M₀ ε) :
    ∃ (M : Conn) (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.obj.index.1.2.len + 1) →
      (L (chartOf B X)) → M.obj.obj X),
      (∀ X i, BaseMap (ρ (vertexTo B X i)) (v X i)) ∧
      (∀ X i j (h : i ≤ j),
        EdgePair (ε (chartOf B X)) (ρ (edgeBetween B X i j h)) (v X i) (v X j)) ∧
      ∀ {X Y} (g : X ⟶ Y) k x, M.obj.map g (v X k x) =
        v Y (g.unop.hom.indices.1.2.toOrderHom k) (M₀.map (chartHom B g).op.op x) := by
  choose v hv hw using vertex_maps B M₀ ε laws
  obtain ⟨f, hf, hid, hc, ht⟩ := diagram B M₀ ε v h₀ nat hv hw
  let A := simplexModule B M₀
  let P := assemble (R) A (@f) (@hf) hid (@hc)
  have hP : FiniteCartesian (R) P :=
    assemble_cartesian (R) A (@f) (@hf) hid (@hc) fun X =>
      finiteProjective_extension (ρ (vertexTo B X 0)) _ (h₀.1 (op (op (chartOf B X))))
  have hr {X Y : (Tr)ᵒᵖ} (g : X ⟶ Y) k x :
      P.map g (v X k x) = v Y (g.unop.hom.indices.1.2.toOrderHom k)
        (M₀.map (chartHom B g).op.op x) :=
    (assembleMap_apply (R) A (@f) (@hf) g _).trans (ht g k x)
  exact ⟨⟨P, hP⟩, v, hv, hw, @hr⟩

end VertexMaps

section Identification

open ModuleCat

/-- At a degree-zero object the sole vertex is the identity. The corresponding
base change gives the required isomorphism of coefficient systems. -/
private theorem identify_vertices
    (F : (Tr)ᵒᵖ ⥤ CommRingCat.{u})
    (M₀ : PresheafOfModules.{u} (((degreeZeroCharts B).op ⋙ F) ⋙ forget₂ _ RingCat))
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.obj.index.1.2.len + 1) →
      M₀.obj (op (op (chartOf B X))) → M.obj X)
    (hv : ∀ X i, BaseMap (F.map (vertexTo B X i)).hom (v X i))
    (hr : ∀ {X Y} (g : X ⟶ Y) k x, M.map g (v X k x) =
      v Y (g.unop.hom.indices.1.2.toOrderHom k) (M₀.map (chartHom B g).op.op x)) :
    ∃ E : M₀ ≅ (PresheafOfModules.pushforward₀OfCommRingCat (degreeZeroCharts B) F).obj M, ∀ i x,
      E.hom.app (op (op i)) x = v (op (simplexChart B i 0 (by decide))) 0 x := by
  let w (i : (Jᵒᵖ)ᵒᵖ) : M₀.obj i →
      ((PresheafOfModules.pushforward₀OfCommRingCat (degreeZeroCharts B) F).obj M).obj i :=
    v ((degreeZeroCharts B).op.obj i) 0
  have h (i : (Jᵒᵖ)ᵒᵖ) : BaseMap (RingHom.id (((degreeZeroCharts B).op ⋙ F).obj i)) (w i) := by
    have hi := hv (op (simplexChart B i.unop.unop 0 (by decide))) 0
    exact hi.congr (scalar_self B F (vertexTo_self B i.unop.unop))
  obtain ⟨E, hE⟩ := iso_of_baseMaps ((degreeZeroCharts B).op ⋙ F) M₀
    ((PresheafOfModules.pushforward₀OfCommRingCat (degreeZeroCharts B) F).obj M) w h
    (fun {i j} g x => hr ((degreeZeroCharts B).op.map g) 0 x)
  exact ⟨E, fun i => hE (op (op i))⟩

private theorem identify_edge
    (F : (Tr)ᵒᵖ ⥤ CommRingCat.{u})
    (M₀ : PresheafOfModules.{u} (((degreeZeroCharts B).op ⋙ F) ⋙ forget₂ _ RingCat))
    (ε : ∀ i : J, (extendScalars (F.map (vertexInclusion B i 1)).hom).obj (M₀.obj (op (op i))) ≅
      (extendScalars (F.map (vertexInclusion B i 0)).hom).obj (M₀.obj (op (op i))))
    (M : PresheafOfModules.{u} (F ⋙ forget₂ _ RingCat))
    (v : ∀ X : (Tr)ᵒᵖ, Fin (X.unop.obj.index.1.2.len + 1) →
      M₀.obj (op (op (chartOf B X))) → M.obj X)
    (hw : ∀ X i j (h : i ≤ j),
      EdgePair (ε (chartOf B X)) (F.map (edgeBetween B X i j h)).hom (v X i) (v X j))
    (hr : ∀ {X Y} (g : X ⟶ Y) k x, M.map g (v X k x) =
      v Y (g.unop.hom.indices.1.2.toOrderHom k) (M₀.map (chartHom B g).op.op x))
    (E : M₀ ≅ (PresheafOfModules.pushforward₀OfCommRingCat (degreeZeroCharts B) F).obj M)
    (he : ∀ i x, E.hom.app (op (op i)) x = v (op (simplexChart B i 0 (by decide))) 0 x)
    (i : J) :
    let X := op (simplexChart B i 1 (by decide))
    let a := fun (k : Fin 2) (x : M₀.obj (op (op i))) =>
      (M.map (vertexInclusion B i k) (E.hom.app (op (op i)) x) : M.obj X)
    EdgePair (ε i) (RingHom.id (F.obj X)) (a 0) (a 1) := by
  intro X a
  have h (k : Fin 2) (x : M₀.obj (op (op i))) : a k x = v X k x :=
    (congrArg (M.map (vertexInclusion B i k)) (he i x)).trans
      ((hr (vertexInclusion B i k) 0 x).trans
        (congrArg (v X k) (M₀.map_id_apply (op (op i)) x)))
  have pair := hw (op (simplexChart B i 1 (by decide))) 0 1 (Fin.zero_le _)
  exact pair.congr (scalar_self B F (edgeBetween_self B i)) (fun x => (h 0 x).symm)
    (fun x => (h 1 x).symm)

end Identification

section Presentation

variable (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat)) (ε : EdgeFamily B M₀)

private theorem presentation (h₀ : FiniteCartesian (Rz) M₀) (nat : EdgeNatural B M₀ h₀ ε)
    (laws : EdgeLaws B M₀ ε) :
    ∃ (M : Conn) (e : (res).obj M.obj ≅ M₀), RealizesEdge B M₀ ε M e := by
  obtain ⟨M, v, hv, hw, hr⟩ := cartesian_presentation B M₀ ε h₀ nat laws
  obtain ⟨E, he⟩ := identify_vertices B (R) M₀ M.obj v hv hr
  refine ⟨M, E.symm, fun i => ?_⟩
  let F := PresheafOfModules.evaluation.{u} ((Rz) ⋙ forget₂ _ RingCat) (op (op i))
  exact realizes_of_pair (R) M.obj M.property (vertexInclusion B i 0) (vertexInclusion B i 1)
    (F.mapIso E) (ε i) (identify_edge B (R) M₀ ε M.obj v hw hr E he i)

end Presentation

section Uniqueness

private theorem edge_compare {C D : Type*} [Category* C] [Category* D] (P Q : C ⥤ D)
    {A A' N : C} {a : Q.obj A ≅ P.obj A} {a' : Q.obj A' ≅ P.obj A'} {b : Q.obj N ≅ P.obj N}
    (e : A ≅ N) (e' : A' ≅ N)
    (h : a ≪≫ P.mapIso e = Q.mapIso e ≪≫ b) (h' : a' ≪≫ P.mapIso e' = Q.mapIso e' ≪≫ b) :
    a.hom ≫ P.map (e.hom ≫ e'.inv) = Q.map (e.hom ≫ e'.inv) ≫ a'.hom := by
  have ha := congrArg Iso.hom h
  have ha' := congrArg Iso.hom h'
  simp only [Iso.trans_hom, Functor.mapIso_hom] at ha ha'
  rw [← cancel_mono (P.map e'.hom), Category.assoc, Category.assoc, ha',
    ← P.map_comp, ← Q.map_comp_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id, ha]

variable (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat)) (ε : EdgeFamily B M₀)

private theorem lift_comparison (M M' : Conn) (e : (res).obj M.obj ≅ M₀)
    (e' : (res).obj M'.obj ≅ M₀) (h : RealizesEdge B M₀ ε M e) (h' : RealizesEdge B M₀ ε M' e') :
    ∃! t : M ⟶ M', (res).map t.hom = e.hom ≫ e'.inv := by
  apply (res_hom_edge B M M' _).mp
  intro i
  let F := PresheafOfModules.evaluation.{u} ((Rz) ⋙ forget₂ _ RingCat) (op (op i))
  exact edge_compare (ModuleCat.extendScalars (vertexScalar B i 0))
    (ModuleCat.extendScalars (vertexScalar B i 1)) (F.mapIso e) (F.mapIso e') (h i) (h' i)

private theorem comparison_iso (M M' : Conn) (e : (res).obj M.obj ≅ M₀)
    (e' : (res).obj M'.obj ≅ M₀) (h : RealizesEdge B M₀ ε M e) (h' : RealizesEdge B M₀ ε M' e') :
    ∃! t : M ≅ M', (res).map t.hom.hom ≫ e'.hom = e.hom := by
  obtain ⟨f, hf, uf⟩ := lift_comparison B M₀ ε M M' e e' h h'
  obtain ⟨g, hg, -⟩ := lift_comparison B M₀ ε M' M e' e h' h
  have hfg : f ≫ g = 𝟙 M := by
    apply (lift_comparison B M₀ ε M M e e h h).unique
    · change (res).map (f.hom ≫ g.hom) = _
      rw [Functor.map_comp, hf, hg, Category.assoc, e'.inv_hom_id_assoc]
    · exact ((res).map_id _).trans e.hom_inv_id.symm
  have hgf : g ≫ f = 𝟙 M' := by
    apply (lift_comparison B M₀ ε M' M' e' e' h' h').unique
    · change (res).map (g.hom ≫ f.hom) = _
      rw [Functor.map_comp, hg, hf, Category.assoc, e.inv_hom_id_assoc]
    · exact ((res).map_id _).trans e'.hom_inv_id.symm
  refine ⟨⟨f, g, hfg, hgf⟩, ?_, fun t ht => Iso.ext (uf t.hom ?_)⟩
  · exact (congrArg (· ≫ e'.hom) hf).trans (by rw [Category.assoc, e'.inv_hom_id, Category.comp_id])
  · rw [← ht, Category.assoc, e'.hom_inv_id, Category.comp_id]

end Uniqueness

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. The degree-zero coefficient and its normalized,
natural edge satisfying the triple cocycle extend to a cartesian presentation,
uniquely up to the unique isomorphism inducing the given identification. -/
theorem iConnection_of_transport (M₀ : PresheafOfModules.{u} ((vertexRings B) ⋙ forget₂ _ RingCat))
    (h₀ : FiniteCartesian (Rz) M₀) (ε : EdgeFamily B M₀)
    (_natural : EdgeNatural B M₀ h₀ ε) (_laws : EdgeLaws B M₀ ε) :
    ∃ (M : Conn) (e : (res).obj M.obj ≅ M₀), RealizesEdge B M₀ ε M e ∧
      ∀ (M' : Conn) (e' : (res).obj M'.obj ≅ M₀), RealizesEdge B M₀ ε M' e' →
        ∃! t : M ≅ M', (res).map t.hom.hom ≫ e'.hom = e.hom := by
  obtain ⟨M, e, h⟩ := presentation B M₀ ε h₀ _natural _laws
  exact ⟨M, e, h, fun M' e' h' => comparison_iso B M₀ ε M M' e e' h h'⟩

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. Pulling the induced edge along a simplex
operator gives the comparison between its two image vertices. Thus the
triple identity for pulled edges is the vertex identity edgeTransport_cocycle. -/
theorem edgeTransport_edgeAt (M : Conn) (i : J) {a : ℕ} (ha : a ≤ 2)
    (θ : SimplexCategory.mk 1 ⟶ .mk a) :
    let L := (res).obj M.obj
    let ε := fun j : J => edgeTransport (R) M.obj M.property (vertexInclusion B j 0) (vertexInclusion B j 1)
    let v := fun k : Fin 2 => simplexArrow B (𝟙 i) (ha := Nat.zero_le 2) (hb := ha)
      (SimplexCategory.const (.mk 0) (.mk a) (θ.toOrderHom k))
    edgeAt B L ε i ha θ = edgeTransport (R) M.obj M.property (v 0) (v 1) := by
  dsimp only [edgeAt]
  apply induced_pullEdge
  · rfl
  · rfl

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. The induced transports satisfy the
pulled-back degeneracy and face identities, and commute with chart change. -/
theorem edgeTransport_pullback_laws (M : Conn) :
    let L := (res).obj M.obj
    let ε := fun i : J => edgeTransport (R) M.obj M.property (vertexInclusion B i 0) (vertexInclusion B i 1)
    ∃ h : FiniteCartesian (Rz) L, EdgeNatural B L h ε ∧ EdgeLaws B L ε ∧
      RealizesEdge B L ε M (Iso.refl _) := by
  intro L ε
  refine ⟨⟨fun i => M.property.1 _, fun g => ?_⟩, ?_, ?_, ?_⟩
  · rw [chartPullback_pushforward₀]
    exact M.property.2 _
  · intro i j t
    exact edgeTransport_square (R) M.obj M.property (vertexInclusion B i 0) (vertexInclusion B i 1)
      (simplexArrow B t (ha := by decide) (hb := by decide) (𝟙 (SimplexCategory.mk 1)))
      ((degreeZeroCharts B).op.map t.op.op) (vertexInclusion B j 0) (vertexInclusion B j 1)
      rfl rfl _ _ _ (chartPullback_pushforward₀ (R) (degreeZeroCharts B) M.obj t.op.op)
  · intro i
    have e0 := edgeTransport_edgeAt B M i (a := 2) (by decide) (SimplexCategory.δ 0)
    have e1 := edgeTransport_edgeAt B M i (a := 2) (by decide) (SimplexCategory.δ 1)
    have e2 := edgeTransport_edgeAt B M i (a := 2) (by decide) (SimplexCategory.δ 2)
    refine ⟨(edgeTransport_edgeAt B M i (a := 0) (by decide) _).trans
      (edgeTransport_refl _ _ _ _), ?_⟩
    exact (congrArg₂ (· ≪≫ ·) e0 e2).trans
      ((edgeTransport_cocycle _ _ _ _ _ _).trans e1.symm)
  · intro i
    exact trans_mapIso_refl _ _ _ _ (Functor.mapIso_refl _ _)

end Masullo.ADIV.PrismaticOpen
