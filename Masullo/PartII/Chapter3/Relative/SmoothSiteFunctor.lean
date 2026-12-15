module

public import Masullo.PartII.Chapter3.Crystals.Parameters
import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2. Smooth affine tests, their substitutions and relative de Rham sections. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
namespace RelativeDiagonal
section DeRham
open CategoryTheory.Limits
variable {Z : Scheme.{u}} {R : CommRingCat.{u}} (p : Z ⟶ Spec R)
local notation "baseSheaf" => TopCat.Sheaf.pullback CommRingCat p.base

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Global sections of an inverse-image base
module over an affine base, as a module over the specified base ring. -/
@[expose] def affineBaseSections :
    _root_.SheafOfModules.{u} (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
      ((baseSheaf).obj (Spec R).sheaf)) ⥤ ModuleCat.{u} R :=
  let S := Spec R
  let B := (baseSheaf).obj S.sheaf
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).unit.app S.sheaf
  let h : (⊤ : Z.Opens) ≤ (TopologicalSpace.Opens.map p.base).obj ⊤ := fun _ _ => trivial
  let φ := ((B.presheaf.map (homOfLE h).op).hom.comp
    (((TopCat.Sheaf.forget CommRingCat.{u} _).map η).app (op ⊤)).hom).comp (Scheme.ΓSpecIso _).inv.hom
  SheafOfModules.forget _ ⋙ PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    isTerminalTop.op ⋙ (evaluation _ _).obj (op ⊤) ⋙ ModuleCat.restrictScalars φ

section

private theorem injectiveReplacementUpNat {D : Type*} [Category D] [Abelian D]
    [EnoughInjectives D] (K : CochainComplex D ℕ) :
    ∃ L : CochainComplex D ℕ, (∀ n, Injective (L.X n)) ∧ ∃ t : K ⟶ L, QuasiIso t := by
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, _, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let _ : L.IsStrictlyGE 0 := hLge
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let F := e.extendFunctor D
  let k : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, fun n => hL (n : ℤ), k, ?_⟩
  apply (HomologicalComplex.quasiIso_extendMap_iff k e).mp
  have hk : HomologicalComplex.extendMap k e = s := F.map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. A bounded-below injective resolution of the
relative de Rham complex computes its hypercohomology over the affine base. -/
theorem affineResolution_exists :
    ∃ K : CochainComplex (_root_.SheafOfModules.{u} (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
      ((baseSheaf).obj (Spec R).sheaf))) ℕ, (∀ n, Injective (K.X n)) ∧
      ∃ t : relativeDeRhamComplex p ⟶ K, QuasiIso t := by
  let _ : EnoughInjectives (_root_.SheafOfModules.{u}
      (AlgebraicGeometry.SheafOfModules.underlyingRingSheaf ((baseSheaf).obj (Spec R).sheaf))) :=
    IsGrothendieckAbelian.enoughInjectives
  exact injectiveReplacementUpNat (relativeDeRhamComplex p)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Relative de Rham hypercohomology with its
R-module structure for an arbitrary affine base Spec(R). -/
@[expose] def affineDeRham : DerivedCategory (ModuleCat.{u} R) :=
  letI : (affineBaseSections p).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  DerivedCategory.Q.obj (((affineBaseSections p).mapHomologicalComplex _).obj
    ((affineResolution_exists p).choose.extend ComplexShape.embeddingUpNat))

end DeRham

section SmoothCharts
variable {Y Z : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : Z ⟶ Y)
/-- Paper: Complete Definition II.3.5.1.1, p. 186. A smooth affine test scheme mapping to the
given scheme, with a whole affine chart and its generating set. -/
structure SmoothChart where
  test : Scheme.{u}
  point : test ⟶ Y
  smooth : Smooth (point ≫ g)
  chart : DiagonalChart (point ≫ g)
  whole : chart.U = ⊤

/-- Paper: Complete Definition II.3.5.1.1, p. 186. A substitution on smooth affine charts is
a map over the target whose pullback retains all the named sections. -/
structure SmoothChart.Arrow (C D : SmoothChart g) where
  map : D.test ⟶ C.test
  over : map ≫ C.point = D.point
  lands : D.chart.U ≤ map ⁻¹ᵁ C.chart.U
  members : ∀ x ∈ C.chart.V, map.appLE C.chart.U D.chart.U lands x ∈ D.chart.V

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Postcomposition changes the structure map to
the target while preserving the test scheme, its ring and its generators. -/
def SmoothChart.postcompose (C : SmoothChart (f ≫ g)) : SmoothChart g where
  test := C.test
  point := C.point ≫ f
  smooth := (Category.assoc C.point f g) ▸ C.smooth
  chart := (Category.assoc C.point f g).symm ▸ C.chart
  whole := by simpa using C.whole

/-- Paper: Complete Definition II.3.5.1.1, p. 186. An open of the finite-precision affine
scheme belonging to a smooth test chart over Y. -/
structure SmoothOpen (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) where
  chart : SmoothChart g
  a : SimplexCategory
  m : ℕ+
  r : ℕ+
  W : (Spec (CommRingCat.of (chart.chart.coefficient a.len N m r))).Opens

end SmoothCharts

variable {X Y : Scheme.{u}}
variable (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y) (N : Normalization G)

open CategoryTheory.Limits
section SmoothSite
local notation "B[" i "]" => (DiagonalChart.coefficient (SmoothChart.chart (SmoothOpen.chart i)) (SimplexCategory.len (SmoothOpen.a i)) N (SmoothOpen.m i) (SmoothOpen.r i))
local notation "small[" i "]" => PrismaticOpen.mk
  (Prod.mk (Prod.mk (SmoothChart.chart (SmoothOpen.chart i)) (SmoothOpen.a i))
    (Prod.mk (SmoothOpen.m i) (SmoothOpen.r i))) (SmoothOpen.W i)

/-- Paper: Complete Definition II.3.5.1.1, p. 186. A presentation of the enlarged ringed site.
Morphisms are precisely the substitutions carrying the source open into the
target open. They act by the prescribed polynomial maps before completion.
The covering sieves and all maps on sections are fixed on the chart schemes. -/
structure SmoothSubstitutions where
  [category : Category.{u} (SmoothOpen g N)]
  subst {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart) (θ : t.a ⟶ s.a)
    (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) : B[t] →+* B[s]
  polynomial {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart) (θ : t.a ⟶ s.a)
      (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) :
    ∃ k : t.chart.chart.envelope t.a.len N →+* s.chart.chart.envelope s.a.len N,
      let σ := fun (x : Fin (t.a.len+1) × t.chart.chart.V) =>
        (θ.toOrderHom x.1, (⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩ : s.chart.chart.V))
      k.comp (t.chart.chart.polynomialMap t.a.len N) =
        (s.chart.chart.polynomialMap s.a.len N).comp (MvPolynomial.rename σ).toRingHom ∧
      (subst (s := s) (t := t) h θ hm hr).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp k
  charts {s t : SmoothOpen g N} (h : s ⟶ t) : SmoothChart.Arrow g t.chart s.chart
  simplex {s t : SmoothOpen g N} (h : s ⟶ t) : t.a ⟶ s.a
  precision {s t : SmoothOpen g N} (h : s ⟶ t) : s.m ≤ t.m ∧ s.r ≤ t.r
  carries {s t : SmoothOpen g N} (h : s ⟶ t) :
    s.W ≤ (Spec.map (CommRingCat.ofHom (subst (s := s) (t := t) (charts h) (simplex h) (precision h).1 (precision h).2))) ⁻¹ᵁ t.W
  arrows {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart) (θ : t.a ⟶ s.a)
      (hm : s.m ≤ t.m) (hr : s.r ≤ t.r)
      (lands : s.W ≤ (Spec.map (CommRingCat.ofHom (subst (s := s) (t := t) h θ hm hr))) ⁻¹ᵁ t.W) :
    ∃! k : s ⟶ t, charts k = h ∧ simplex k = θ
  identity (s : SmoothOpen g N) : (charts (𝟙 s)).map = 𝟙 _ ∧ simplex (𝟙 s) = 𝟙 _
  compose {s t w : SmoothOpen g N} (h : s ⟶ t) (k : t ⟶ w) :
    (charts (h ≫ k)).map = (charts h).map ≫ (charts k).map ∧ simplex (h ≫ k) = simplex k ≫ simplex h

/-- Paper: Complete Definition II.3.5.1.1, p. 186. Equip the substitution category with
fixed-chart Zariski covers and ordinary sections on each chart open. -/
structure SmoothSite extends SmoothSubstitutions g N where
  topology : GrothendieckTopology (SmoothOpen g N)
  covers (t : SmoothOpen g N) (S : Sieve t) : S ∈ topology t ↔
    ∀ x ∈ t.W, ∃ (V : (Spec (CommRingCat.of B[t])).Opens) (_ : V ≤ t.W),
      x ∈ V ∧ ∃ k : ({t with W := V} : SmoothOpen g N) ⟶ t, (charts k).map = 𝟙 _ ∧ simplex k = 𝟙 _ ∧ S k
  sheaf : Sheaf topology (CommAlgCat.{u} A)
  sections (t : SmoothOpen g N) : sheaf.obj.obj (op t) ≃ₐ[A] (PrismaticOpen.sections small[t])
  restricts {s t : SmoothOpen g N} (h : s ⟶ t) (x : sheaf.obj.obj (op t)) :
    sections s (sheaf.obj.map h.op x) =
      (Spec.map (CommRingCat.ofHom (subst (s := s) (t := t) (charts h) (simplex h) (precision h).1 (precision h).2))).appLE
        t.W s.W (carries h) (sections t x)

namespace SmoothModel

-- Extend the map on generators first. Uniqueness on the envelope then
-- gives identity and composition at every finite precision.
section
variable {g N} {C D E : SmoothChart g} {a b c : SimplexCategory}

private theorem arrow_ext {h k : SmoothChart.Arrow g C D} (e : h.map = k.map) : h = k := by
  cases h
  cases k
  cases e
  rfl

private theorem app_id {Z : Scheme.{u}} (U : Z.Opens) :
    (𝟙 Z : Z ⟶ Z).appLE U U le_rfl = 𝟙 _ := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Z.presheaf.map_id _

private def refl (C : SmoothChart g) : SmoothChart.Arrow g C C where
  map := 𝟙 _
  over := Category.id_comp _
  lands := le_rfl
  members x hx := by rw [app_id]; exact hx

private def chain (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D E) :
    SmoothChart.Arrow g C E where
  map := k.map ≫ h.map
  over := by rw [Category.assoc, h.over, k.over]
  lands := k.lands.trans (k.map.preimage_mono h.lands)
  members x hx := by
    rw [← Scheme.Hom.appLE_comp_appLE k.map h.map _ D.chart.U _ h.lands k.lands]
    exact k.members _ (h.members _ hx)

private def vars (h : SmoothChart.Arrow g C D) (θ : a ⟶ b) :
    Fin (a.len + 1) × C.chart.V → Fin (b.len + 1) × D.chart.V :=
  fun x => (θ.toOrderHom x.1, ⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩)

private theorem vars_refl (C : SmoothChart g) (a : SimplexCategory) :
    vars (refl C) (𝟙 a) = id := by
  funext x
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only [vars, refl, id]
  rw [app_id]
  rfl

private theorem vars_chain (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D E)
    (θ : a ⟶ b) (η : b ⟶ c) : vars (chain h k) (θ ≫ η) = vars k η ∘ vars h θ := by
  funext x
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only [vars, chain, Function.comp_apply]
  rw [← Scheme.Hom.appLE_comp_appLE k.map h.map _ D.chart.U _ h.lands k.lands]
  rfl

private theorem scalar_pullback (h : SmoothChart.Arrow g C D) :
    openScalars (D.point ≫ g) D.chart.U =
      (h.map.appLE _ _ h.lands).hom.comp (openScalars (C.point ≫ g) C.chart.U) := by
  have e := Scheme.Hom.appLE_comp_appLE h.map (C.point ≫ g) ⊤ C.chart.U D.chart.U le_top h.lands
  rw [← Category.assoc, h.over] at e
  have t := congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ v).hom) e
  simp only [CommRingCat.hom_comp] at t
  exact t.symm

private theorem kernel_vars (h : SmoothChart.Arrow g C D) (θ : a ⟶ b) :
    C.chart.kernel a.len ≤
      (D.chart.kernel b.len).comap (MvPolynomial.rename (vars h θ)).toRingHom := by
  intro p hp
  let v := (h.map.appLE _ _ h.lands).hom
  have e : (D.chart.evaluation b.len) (MvPolynomial.rename (vars h θ) p) =
      v (C.chart.evaluation a.len p) := by
    rw [DiagonalChart.evaluation, MvPolynomial.eval₂Hom_rename, scalar_pullback h,
      RingHom.comp_assoc, DiagonalChart.evaluation, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    rfl
  exact e.trans ((congrArg v (RingHom.mem_ker.mp hp)).trans (map_zero v))

variable (N)

private def liftMap (h : SmoothChart.Arrow g C D) (θ : a ⟶ b) :
    C.chart.envelope a.len N →+* D.chart.envelope b.len N :=
  have := D.smooth
  (diagonalRename N C.chart a D.chart b (vars h θ) (kernel_vars h θ)).choose

private theorem lift_poly (h : SmoothChart.Arrow g C D) (θ : a ⟶ b) :
    (liftMap N h θ).comp (C.chart.polynomialMap a.len N) =
      (D.chart.polynomialMap b.len N).comp (MvPolynomial.rename (vars h θ)).toRingHom :=
  have := D.smooth
  (diagonalRename N C.chart a D.chart b (vars h θ) (kernel_vars h θ)).choose_spec.1

private theorem lift_unique (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    (k : C.chart.envelope a.len N →+* D.chart.envelope b.len N)
    (hk : k.comp (C.chart.polynomialMap a.len N) =
      (D.chart.polynomialMap b.len N).comp (MvPolynomial.rename (vars h θ)).toRingHom) :
    k = liftMap N h θ :=
  have := D.smooth
  (diagonalRename N C.chart a D.chart b (vars h θ) (kernel_vars h θ)).choose_spec.2.1 k hk

private theorem lift_prec (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    C.chart.precisionIdeal a.len N m r ≤
      (D.chart.precisionIdeal b.len N m' r').comap (liftMap N h θ) := by
  have := D.smooth
  exact ((diagonalRename N C.chart a D.chart b (vars h θ)
    (kernel_vars h θ)).choose_spec.2.2 m r).trans
      (Ideal.comap_mono (D.chart.precisionIdeal_le b.len N hm hr))

private def coeff (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    C.chart.coefficient a.len N m r →+* D.chart.coefficient b.len N m' r' :=
  Ideal.quotientMap _ (liftMap N h θ) (lift_prec N h θ hm hr)

private theorem coeff_mk (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    (coeff N h θ hm hr).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp (liftMap N h θ) :=
  rfl

private theorem coeff_scalar (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) (x : A) :
    coeff N h θ hm hr (algebraMap A _ x) = algebraMap A _ x := by
  have e := RingHom.congr_fun (lift_poly N h θ) (algebraMap A _ x)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at e
  exact (RingHom.congr_fun (coeff_mk N h θ hm hr) _).trans
    (congrArg (Ideal.Quotient.mk (D.chart.precisionIdeal b.len N m' r')) e)

-- In particular, any presentation of the site induces this same map.
private theorem coeff_unique (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r)
    (l : C.chart.coefficient a.len N m r →+* D.chart.coefficient b.len N m' r')
    (k : C.chart.envelope a.len N →+* D.chart.envelope b.len N)
    (hk : k.comp (C.chart.polynomialMap a.len N) =
      (D.chart.polynomialMap b.len N).comp (MvPolynomial.rename (vars h θ)).toRingHom)
    (hl : l.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp k) :
    l = coeff N h θ hm hr := by
  apply Ideal.Quotient.ringHom_ext
  obtain rfl := lift_unique N h θ k hk
  exact hl.trans (coeff_mk N h θ hm hr).symm

private theorem coeff_id (C : SmoothChart g) (a : SimplexCategory) (m r : ℕ+) :
    coeff N (refl C) (𝟙 a) (le_refl m) (le_refl r) = RingHom.id _ := by
  symm
  refine coeff_unique N _ _ _ _ _ (RingHom.id _) ?_ rfl
  rw [vars_refl, MvPolynomial.rename_id]
  rfl

private theorem coeff_comp (h : SmoothChart.Arrow g C D) (k : SmoothChart.Arrow g D E)
    (θ : a ⟶ b) (η : b ⟶ c) {m r m' r' m'' r'' : ℕ+}
    (hm : m' ≤ m) (hr : r' ≤ r) (hm' : m'' ≤ m') (hr' : r'' ≤ r') :
    coeff N (chain h k) (θ ≫ η) (hm'.trans hm) (hr'.trans hr) =
      (coeff N k η hm' hr').comp (coeff N h θ hm hr) := by
  symm
  refine coeff_unique N _ _ _ _ _ ((liftMap N k η).comp (liftMap N h θ)) ?_ ?_
  · rw [RingHom.comp_assoc, lift_poly, ← RingHom.comp_assoc, lift_poly,
      RingHom.comp_assoc, vars_chain, ← MvPolynomial.rename_comp_rename]
    rfl
  · rfl

end

section
variable {g N} {s t w : SmoothOpen g N}

local notation "Q[" i "]" => Spec (CommRingCat.of B[i])

private def geom {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart)
    (θ : t.a ⟶ s.a) (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) : Q[s] ⟶ Q[t] :=
  Spec.map (CommRingCat.ofHom (coeff N h θ hm hr))

private theorem geom_id (s : SmoothOpen g N) :
    geom (s := s) (t := s) (refl s.chart) (𝟙 s.a) le_rfl le_rfl = 𝟙 _ := by
  have h : CommRingCat.ofHom (coeff N (refl s.chart) (𝟙 s.a) (le_refl s.m) (le_refl s.r)) =
      𝟙 (CommRingCat.of B[s]) := CommRingCat.hom_ext (coeff_id N s.chart s.a s.m s.r)
  exact (congrArg Spec.map h).trans (Spec.map_id _)

private structure Arrow (s t : SmoothOpen g N) where
  chart : SmoothChart.Arrow g t.chart s.chart
  pos : t.a ⟶ s.a
  hm : s.m ≤ t.m
  hr : s.r ≤ t.r
  carries : s.W ≤ geom (s := s) (t := t) chart pos hm hr ⁻¹ᵁ t.W

private def Arrow.map (h : Arrow s t) : Q[s] ⟶ Q[t] :=
  geom (s := s) (t := t) h.chart h.pos h.hm h.hr

private theorem Arrow.ext {h k : Arrow s t} (e : h.chart.map = k.chart.map)
    (d : h.pos = k.pos) : h = k := by
  have a := arrow_ext e
  cases h
  cases k
  cases a
  cases d
  rfl

private def incl (t : SmoothOpen g N) (V : Q[t].Opens) (h : V ≤ t.W) :
    Arrow {t with W := V} t :=
  ⟨refl t.chart, 𝟙 _, le_rfl, le_rfl, h.trans (by
    change t.W ≤ geom (s := t) (t := t) _ _ _ _ ⁻¹ᵁ t.W
    rw [geom_id, Scheme.Hom.id_preimage])⟩

private theorem geom_comp (h : Arrow s t) (k : Arrow t w) :
    geom (s := s) (t := w) (chain k.chart h.chart) (k.pos ≫ h.pos)
      (h.hm.trans k.hm) (h.hr.trans k.hr) = h.map ≫ k.map := by
  have e : CommRingCat.ofHom (coeff N (chain k.chart h.chart) (k.pos ≫ h.pos)
      (h.hm.trans k.hm) (h.hr.trans k.hr)) =
      CommRingCat.ofHom (coeff N k.chart k.pos k.hm k.hr) ≫
        CommRingCat.ofHom (coeff N h.chart h.pos h.hm h.hr) :=
    CommRingCat.hom_ext (coeff_comp N k.chart h.chart k.pos h.pos k.hm k.hr h.hm h.hr)
  exact (congrArg Spec.map e).trans (Spec.map_comp _ _)

private def compose (h : Arrow s t) (k : Arrow t w) : Arrow s w where
  chart := chain k.chart h.chart
  pos := k.pos ≫ h.pos
  hm := h.hm.trans k.hm
  hr := h.hr.trans k.hr
  carries := by
    rw [geom_comp h k, Scheme.Hom.comp_preimage]
    exact h.carries.trans (h.map.preimage_mono k.carries)

private local instance smoothCategory : Category.{u} (SmoothOpen g N) where
  Hom := Arrow
  id s := incl s s.W le_rfl
  comp := compose
  id_comp _ := Arrow.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := Arrow.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := Arrow.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

-- Keep the indices of the two opens explicit when assembling the site.
private def modelSubst {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart)
    (θ : t.a ⟶ s.a) (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) : B[t] →+* B[s] :=
  coeff N h θ hm hr

private theorem modelPoly {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart)
    (θ : t.a ⟶ s.a) (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) :
    ∃ k : t.chart.chart.envelope t.a.len N →+* s.chart.chart.envelope s.a.len N,
      let σ := fun (x : Fin (t.a.len+1) × t.chart.chart.V) =>
        (θ.toOrderHom x.1, (⟨h.map.appLE _ _ h.lands x.2.val, h.members _ x.2.property⟩ : s.chart.chart.V))
      k.comp (t.chart.chart.polynomialMap t.a.len N) =
        (s.chart.chart.polynomialMap s.a.len N).comp (MvPolynomial.rename σ).toRingHom ∧
      (modelSubst (s := s) (t := t) h θ hm hr).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp k :=
  ⟨liftMap N h θ, lift_poly N h θ, coeff_mk N h θ hm hr⟩

private theorem modelPrec (h : s ⟶ t) : s.m ≤ t.m ∧ s.r ≤ t.r := ⟨h.hm, h.hr⟩

private theorem carries_spec (h : s ⟶ t) :
    s.W ≤ Spec.map (CommRingCat.ofHom (modelSubst (s := s) (t := t) (Arrow.chart h) (Arrow.pos h)
      (modelPrec h).1 (modelPrec h).2)) ⁻¹ᵁ t.W :=
  h.carries

private theorem arrows_spec {s t : SmoothOpen g N} (h : SmoothChart.Arrow g t.chart s.chart)
    (θ : t.a ⟶ s.a) (hm : s.m ≤ t.m) (hr : s.r ≤ t.r)
    (e : s.W ≤ Spec.map (CommRingCat.ofHom (modelSubst (s := s) (t := t) h θ hm hr)) ⁻¹ᵁ t.W) :
    ∃! k : s ⟶ t, k.chart = h ∧ k.pos = θ := by
  refine ⟨Arrow.mk (s := s) (t := t) h θ hm hr e, ⟨rfl, rfl⟩, ?_⟩
  intro k a
  exact Arrow.ext (congrArg SmoothChart.Arrow.map a.1) a.2

private def modelSubstitutions (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) :
    SmoothSubstitutions g N :=
  @SmoothSubstitutions.mk A _ G Y g N smoothCategory
    (@modelSubst A _ G Y g N) (@modelPoly A _ G Y g N)
    (@Arrow.chart A _ G Y g N) (@Arrow.pos A _ G Y g N) (@modelPrec A _ G Y g N)
    (@carries_spec A _ G Y g N) (@arrows_spec A _ G Y g N)
    (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)

-- A covering sieve contains a Zariski cover with every chart index fixed.
private def localCover (t : SmoothOpen g N) (R : Sieve t) : Prop :=
  ∀ x ∈ t.W, ∃ (V : Q[t].Opens) (h : V ≤ t.W), x ∈ V ∧ R (incl t V h)

private theorem localCover_pullback (h : s ⟶ t) {R : Sieve t} (e : localCover t R) :
    localCover s (R.pullback h) := by
  intro x hx
  obtain ⟨V, hV, hxV, hRV⟩ := e _ (h.carries hx)
  let U := s.W ⊓ h.map ⁻¹ᵁ V
  let k : ({s with W := U} : SmoothOpen g N) ⟶ {t with W := V} :=
    ⟨h.chart, h.pos, h.hm, h.hr, inf_le_right⟩
  have hk : incl s U inf_le_left ≫ h = k ≫ incl t V hV :=
    Arrow.ext ((Category.id_comp h.chart.map).trans (Category.comp_id _).symm)
      ((Category.comp_id h.pos).trans (Category.id_comp _).symm)
  refine ⟨U, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  change R (incl s U inf_le_left ≫ h)
  rw [hk]
  exact R.downward_closed hRV k

private def topology (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) :
    GrothendieckTopology (SmoothOpen g N) where
  sieves t := { R | localCover t R }
  top_mem' t x hx := ⟨t.W, le_rfl, hx, trivial⟩
  pullback_stable' := fun {_ _ _} h e => localCover_pullback h e
  transitive' := by
    intro t S hS R hR x hx
    obtain ⟨V, hV, hxV, hSV⟩ := hS x hx
    obtain ⟨U, hU, hxU, hRU⟩ := hR hSV x hxV
    have e : compose (incl {t with W := V} U hU) (incl t V hV) = incl t U (hU.trans hV) :=
      Arrow.ext (Category.id_comp _) (Category.id_comp _)
    exact ⟨U, hU.trans hV, hxU, e ▸ hRU⟩

private theorem spec_appLE_restrict {B C : CommRingCat.{u}} (k : B ⟶ C)
    (V : (Spec B).Opens) (U : (Spec C).Opens) (h : U ≤ Spec.map k ⁻¹ᵁ V) (b : B) :
    (Spec.map k).appLE V U h
      (((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) b) =
    ((Scheme.ΓSpecIso C).inv ≫ (Spec C).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) (k b) := by
  have htop : (Spec.map k).appLE ⊤ ⊤ le_top = (Spec.map k).appTop :=
    (Spec.map k).appLE_eq_app
  have hres := (Spec.map k).appLE_map (U := ⊤) (V := ⊤) le_top
    (homOfLE (le_top : U ≤ ⊤)).op
  rw [htop] at hres
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.map_appLE, ← hres,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, CommRingCat.comp_apply]

private theorem appLE_eq_restriction {Q : Scheme.{u}} {k : Q ⟶ Q} (hk : k = 𝟙 Q)
    {U V : Q.Opens} (h : U ≤ V) (e : U ≤ k ⁻¹ᵁ V) :
    k.appLE V U e = Q.presheaf.map (homOfLE h).op := by
  subst k
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rfl

private theorem appLE_congr_hom {Q R : Scheme.{u}} {k l : Q ⟶ R} (hk : k = l)
    {U : Q.Opens} {V : R.Opens} (e : U ≤ k ⁻¹ᵁ V) (e' : U ≤ l ⁻¹ᵁ V) :
    k.appLE V U e = l.appLE V U e' := by
  subst l
  rfl

private def sectionAlg (B : CommAlgCat.{u} A) (V : (Spec (CommRingCat.of B)).Opens) :
    CommAlgCat.{u} A :=
  let res := (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
    (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  letI := (res.hom.comp (algebraMap A B)).toAlgebra
  CommAlgCat.of A Γ(Spec (CommRingCat.of B), V)

private def ringIso (B : CommAlgCat.{u} A) (V : (Spec (CommRingCat.of B)).Opens) :
    Γ(Spec (CommRingCat.of B), V) ≅
      (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).obj (sectionAlg B V) :=
  Iso.refl _

private def algRestrict {B C : CommAlgCat.{u} A} (k : B →+* C)
    (hk : ∀ x : A, k (algebraMap A B x) = algebraMap A C x)
    (V : (Spec (CommRingCat.of B)).Opens) (U : (Spec (CommRingCat.of C)).Opens)
    (e : U ≤ Spec.map (CommRingCat.ofHom k) ⁻¹ᵁ V) :
    sectionAlg B V ⟶ sectionAlg C U :=
  CommAlgCat.ofHom (R := A) (X := sectionAlg B V) (Y := sectionAlg C U)
    { ((Spec.map (CommRingCat.ofHom k)).appLE V U e).hom with
      commutes' := fun x => by
        have h : CommRingCat.ofHom k (algebraMap A B x) = algebraMap A C x := hk x
        have t := spec_appLE_restrict (CommRingCat.ofHom k) V U e (algebraMap A B x)
        rw [h] at t
        exact t }

private theorem algRestrict_incl (B : CommAlgCat.{u} A) (k : B →+* B)
    (hk : ∀ x : A, k (algebraMap A B x) = algebraMap A B x)
    (hid : Spec.map (CommRingCat.ofHom k) = 𝟙 _)
    {V U : (Spec (CommRingCat.of B)).Opens} (i : op V ⟶ op U)
    (e : U ≤ Spec.map (CommRingCat.ofHom k) ⁻¹ᵁ V) :
    (Spec (CommRingCat.of B)).presheaf.map i ≫ (ringIso B U).hom =
      (ringIso B V).hom ≫ (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map
        (algRestrict (B := B) (C := B) k hk V U e) := by
  have h := appLE_eq_restriction hid (leOfHom i.unop) e
  have hh : (homOfLE (leOfHom i.unop)).op = i := Subsingleton.elim _ _
  rw [hh] at h
  exact h.symm

private def restriction (h : s ⟶ t) :
    sectionAlg B[t] t.W ⟶ sectionAlg B[s] s.W :=
  algRestrict (B := B[t]) (C := B[s]) (coeff N h.chart h.pos h.hm h.hr)
    (coeff_scalar N h.chart h.pos h.hm h.hr) t.W s.W h.carries

private theorem restrict_id (s : SmoothOpen g N) : restriction (𝟙 s) = 𝟙 _ := by
  apply (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective
  exact (appLE_eq_restriction (geom_id s) (le_refl s.W) (Arrow.carries (𝟙 s))).trans
    ((Q[s]).presheaf.map_id _)

private theorem restrict_comp (h : s ⟶ t) (k : t ⟶ w) :
    restriction (h ≫ k) = restriction k ≫ restriction h := by
  apply (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective
  exact (appLE_congr_hom (geom_comp h k) (Arrow.carries (h ≫ k)) _).trans
    (Scheme.Hom.appLE_comp_appLE h.map k.map w.W t.W s.W k.carries h.carries).symm

variable (g N) in
private def presheaf :
    (SmoothOpen g N)ᵒᵖ ⥤ CommAlgCat.{u} A where
  obj t := sectionAlg B[t.unop] t.unop.W
  map h := restriction h.unop
  map_id t := restrict_id t.unop
  map_comp h k := restrict_comp k.unop h.unop

private def fibre (s : SmoothOpen g N) : Q[s].Opens ⥤ SmoothOpen g N where
  obj V := {s with W := V}
  map {U V} k := incl {s with W := V} U (leOfHom k)
  map_id _ := rfl
  map_comp _ _ := by
    apply Arrow.ext
    · exact (Category.id_comp (𝟙 s.chart.test)).symm
    · exact (Category.id_comp (𝟙 s.a)).symm

section
variable (B : CommAlgCat.{u} A) (k : B →+* B)
local notation "Z" => Spec (CommRingCat.of B)

private theorem fixedLE (hid : Spec.map (CommRingCat.ofHom k) = 𝟙 _)
    {V U : (Z).Opensᵒᵖ} (i : V ⟶ U) : U.unop ≤ Spec.map (CommRingCat.ofHom k) ⁻¹ᵁ V.unop := by
  rw [hid, Scheme.Hom.id_preimage]
  exact leOfHom i.unop

-- On one chart the substitution for an inclusion induces the identity
-- on Spec B. Retain k to compare the two restriction functors on the nose.
private def fixed (hk : ∀ x : A, k (algebraMap A B x) = algebraMap A B x)
    (hid : Spec.map (CommRingCat.ofHom k) = 𝟙 _) : (Z).Opensᵒᵖ ⥤ CommAlgCat.{u} A where
  obj V := sectionAlg B V.unop
  map {V U} i := algRestrict (B := B) (C := B) k hk V.unop U.unop
    (fixedLE B k hid i)
  map_id V := by
    apply (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective
    exact (appLE_eq_restriction hid (le_refl V.unop) (fixedLE B k hid (𝟙 V))).trans ((Z).presheaf.map_id _)
  map_comp {V U W} i j := by
    apply (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective
    have h (X Y : (Z).Opensᵒᵖ) (a : X ⟶ Y) (e : Y.unop ≤ Spec.map (CommRingCat.ofHom k) ⁻¹ᵁ X.unop) :
        (Spec.map (CommRingCat.ofHom k)).appLE X.unop Y.unop e = (Z).presheaf.map a :=
      (appLE_eq_restriction hid (leOfHom a.unop) e).trans
        (congrArg (Z).presheaf.map (Subsingleton.elim _ _))
    exact (h V W (i ≫ j) (fixedLE B k hid (i ≫ j))).trans (((Z).presheaf.map_comp i j).trans
      (congrArg₂ (fun a b => a ≫ b) (h V U i (fixedLE B k hid i)).symm (h U W j (fixedLE B k hid j)).symm))

private theorem fixed_sheaf (hk : ∀ x : A, k (algebraMap A B x) = algebraMap A B x)
    (hid : Spec.map (CommRingCat.ofHom k) = 𝟙 _) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (Z).carrier) (fixed B k hk hid) := by
  let J := Opens.grothendieckTopology (Z).carrier
  let I : (Z).presheaf ≅ fixed B k hk hid ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} :=
    NatIso.ofComponents (fun U => ringIso B U.unop) (fun {V U} i =>
      algRestrict_incl B k hk hid (V := V.unop) (U := U.unop) i (fixedLE B k hid i))
  have hQ := (Presheaf.isSheaf_iff_isSheaf_forget J (Z).presheaf (forget CommRingCat.{u})).1
    (Z).sheaf.property
  let F := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
    Under.forget _ ⋙ forget CommRingCat
  let : PreservesLimits (forget (CommAlgCat.{u} A)) := (inferInstance : PreservesLimits F)
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (CommAlgCat.{u} A)),
    isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_iso J (Functor.isoWhiskerRight I (forget CommRingCat.{u}))
    ((isSheaf_iff_isSheaf_of_type J _).1 hQ)

end

private theorem fibre_cover (s : SmoothOpen g N) {R : Sieve s} (h : localCover s R) :
    R.functorPullback (X := s.W) (fibre s) ∈ Opens.grothendieckTopology Q[s].carrier s.W := by
  apply (Opens.mem_grothendieckTopology _).2
  intro x hx
  obtain ⟨V, hV, hxV, hRV⟩ := h x hx
  exact ⟨V, homOfLE hV, hRV, hxV⟩

-- Glue on the chart of the target. To test agreement along an arbitrary
-- substitution, use separatedness on the chart of its source.
private theorem descent_of_restrictions (P : (SmoothOpen g N)ᵒᵖ ⥤ Type u)
    (hp : ∀ (s : SmoothOpen g N) {R : Sieve s}, localCover s R →
      Presieve.IsSheafFor ((fibre s).op ⋙ P)
        (R.functorPullback (X := s.W) (fibre s)).arrows) :
    Presieve.IsSheaf (topology g N) P := by
  intro Y S hS s hs
  have hlocal : localCover Y S := hS
  obtain ⟨t, ht, hunique⟩ := hp Y hlocal
    (s.functorPullback (Z := Y.W) (fibre Y)) (hs.functorPullback (Z := Y.W) (fibre Y))
  have hc := hs.to_sieveCompatible
  -- The arrows on which the glued section agrees with the family form a covering sieve.
  let R : Sieve Y :=
    { arrows := fun _ g => ∃ hg : S g, P.map g.op t = s g hg
      downward_closed := by
        rintro Z T g ⟨hg, ha⟩ k
        exact ⟨S.downward_closed hg k, by
          calc
            P.map (k ≫ g).op t = P.map k.op (P.map g.op t) := by
              rw [op_comp, P.map_comp]
              rfl
            _ = P.map k.op (s g hg) := congrArg (fun x => P.map k.op x) ha
            _ = _ := (hc g k hg).symm⟩ }
  have hR : localCover Y R := by
    intro x hx
    obtain ⟨V, hV, hxV, hSV⟩ := hlocal x hx
    exact ⟨V, hV, hxV, hSV, ht (homOfLE hV) hSV⟩
  refine ⟨t, ?_, fun b hb => hunique b ?_⟩
  · intro Z g hg
    apply (hp Z (localCover_pullback g hR)).isSeparatedFor.ext
    intro U k hk
    let j := incl Z U (leOfHom k)
    obtain ⟨hgj, he⟩ : R (j ≫ g) := hk
    have he' := he.trans (hc g j hg)
    rw [op_comp, P.map_comp] at he'
    exact he'
  · intro V k hk
    exact hb ((fibre Y).map k) hk

private theorem restriction_eq {C : Type (u+1)} [Category.{u} C] {D : Type u} [Category.{u} D]
    (F : D ⥤ C) (P : Cᵒᵖ ⥤ CommAlgCat.{u} A) (Q : Dᵒᵖ ⥤ CommAlgCat.{u} A)
    (ho : ∀ V, P.obj (op (F.obj V)) = Q.obj (op V))
    (hm : ∀ U V (i : U ⟶ V), HEq (P.map (F.map i).op) (Q.map i.op)) :
    F.op ⋙ P = Q :=
  Functor.hext (fun V => ho V.unop) (fun V U i => hm U.unop V.unop i.unop)

private theorem fibre_eq (s : SmoothOpen g N) :
    (fibre s).op ⋙ presheaf g N =
      fixed B[s] (coeff N (refl s.chart) (𝟙 s.a) (le_refl s.m) (le_refl s.r))
        (coeff_scalar N (refl s.chart) (𝟙 s.a) (le_refl s.m) (le_refl s.r)) (geom_id s) := by
  apply restriction_eq
  · intro V
    dsimp only [presheaf, fibre, unop_op, fixed]
  · intro U V i
    dsimp only [unop_op, presheaf, fibre, Quiver.Hom.unop_op, restriction, incl, fixed]
    rfl

private theorem fibre_sheaf (s : SmoothOpen g N) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Q[s].carrier)
      ((fibre s).op ⋙ presheaf g N) := by
  rw [fibre_eq s]
  exact fixed_sheaf B[s] (coeff N (refl s.chart) (𝟙 s.a) (le_refl s.m) (le_refl s.r))
    (coeff_scalar N (refl s.chart) (𝟙 s.a) (le_refl s.m) (le_refl s.r))
    (geom_id s)

-- Use the sheaf condition tested by Hom(E, –) so the category of tests
-- may live in a larger universe than the rings.
private theorem sheaf_on_opens {C : Type (u+1)} [Category.{u} C]
    {D : Type u} [Category.{u} D] (F : D ⥤ C) (P : Cᵒᵖ ⥤ CommAlgCat.{u} A)
    (J : GrothendieckTopology D) (h : Presheaf.IsSheaf J (F.op ⋙ P))
    (E : CommAlgCat.{u} A) {X : D} (R : Sieve X) (hR : R ∈ J X) :
    Presieve.IsSheafFor (F.op ⋙ (P ⋙ coyoneda.obj (op E))) R.arrows :=
  h E R hR

private theorem fibre_isSheaf (s : SmoothOpen g N) (E : CommAlgCat.{u} A)
    {R : Sieve s} (h : localCover s R) :
    Presieve.IsSheafFor
      ((fibre s).op ⋙ (presheaf g N ⋙ coyoneda.obj (op E)))
      (R.functorPullback (X := s.W) (fibre s)).arrows := by
  exact sheaf_on_opens (fibre s) (presheaf g N) _ (fibre_sheaf s) E
    (R.functorPullback (X := s.W) (fibre s)) (fibre_cover s h)

private theorem descent (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) :
    Presheaf.IsSheaf (topology g N) (presheaf g N) := by
  intro E
  let P := presheaf g N ⋙ coyoneda.obj (op E)
  exact descent_of_restrictions P (fun Y _ h => fibre_isSheaf Y E h)

private def site (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) :
    SmoothSite g N where
  toSmoothSubstitutions := modelSubstitutions g N
  topology := topology g N
  covers t R := by
    constructor
    · intro h x hx
      obtain ⟨V, hV, hxV, hR⟩ := h x hx
      exact ⟨V, hV, hxV, incl t V hV, rfl, rfl, hR⟩
    · intro h x hx
      obtain ⟨V, hV, hxV, k, e, d, hk⟩ := h x hx
      have he : k = incl t V hV := Arrow.ext e d
      exact ⟨V, hV, hxV, he ▸ hk⟩
  sheaf := ⟨presheaf g N, descent g N⟩
  sections _ := AlgEquiv.refl
  restricts _ _ := rfl

end
end SmoothModel

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The enlarged site with these substitutions,
fixed-index covers and the ordinary sheaf of rings on chart opens exists. -/
theorem smoothSite_exists : Nonempty (SmoothSite g N) :=
  ⟨SmoothModel.site g N⟩

namespace SmoothModel
section

variable {g N}

private theorem subst_eq (T : SmoothSite g N) {s t : SmoothOpen g N}
    (h : SmoothChart.Arrow g t.chart s.chart) (θ : t.a ⟶ s.a)
    (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) :
    T.subst (s := s) (t := t) h θ hm hr = coeff N h θ hm hr := by
  obtain ⟨k, hk, he⟩ := T.polynomial (s := s) (t := t) h θ hm hr
  exact coeff_unique N h θ hm hr _ k hk he

private theorem hom_ext (T : SmoothSite g N) {s t : SmoothOpen g N} :
    letI := T.category
    ∀ {h k : s ⟶ t}, (T.charts h).map = (T.charts k).map → T.simplex h = T.simplex k → h = k := by
  let _ := T.category
  intro h k e d
  exact (T.arrows (s := s) (t := t) _ _ _ _ (T.carries k)).unique
    ⟨arrow_ext e, d⟩ ⟨rfl, rfl⟩

variable (g) in
@[reducible] private def post (s : SmoothOpen (f ≫ g) N) : SmoothOpen g N :=
  ⟨⟨s.chart.test, s.chart.point ≫ f, s.chart.smooth, s.chart.chart, s.chart.whole⟩,
    s.a, s.m, s.r, s.W⟩

variable (g) in
private def postArrow {s t : SmoothOpen (f ≫ g) N}
    (h : SmoothChart.Arrow (f ≫ g) t.chart s.chart) :
    SmoothChart.Arrow g (post g f t).chart (post g f s).chart where
  map := h.map
  over := by
    change h.map ≫ t.chart.point ≫ f = s.chart.point ≫ f
    rw [← Category.assoc, h.over]
  lands := h.lands
  members := h.members

variable {f} (S : SmoothSite (f ≫ g) N) (T : SmoothSite g N)

-- The map as a morphism of rings depends only on the two diagonal charts
-- and the images of their variables.
private def renamedHom {p : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth p]
    (N : Normalization G) (C : DiagonalChart g) (a : SimplexCategory)
    (D : DiagonalChart p) (b : SimplexCategory)
    (v : Fin (a.len + 1) × C.V → Fin (b.len + 1) × D.V)
    (hv : C.kernel a.len ≤ (D.kernel b.len).comap (MvPolynomial.rename v).toRingHom)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    CommRingCat.of (C.coefficient a.len N m r) ⟶ CommRingCat.of (D.coefficient b.len N m' r') :=
  let k := diagonalRename N C a D b v hv
  CommRingCat.ofHom (Ideal.quotientMap _ k.choose ((k.choose_spec.2.2 m r).trans
    (Ideal.comap_mono (D.precisionIdeal_le b.len N hm hr))))

private theorem coeff_bundled {C D : SmoothChart g} {a b : SimplexCategory}
    (N : Normalization G) (h : SmoothChart.Arrow g C D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    letI := D.smooth
    CommRingCat.ofHom (coeff N h θ hm hr) =
      renamedHom N C.chart a D.chart b (vars h θ) (kernel_vars h θ) hm hr := rfl

private theorem post_subst {s t : SmoothOpen (f ≫ g) N}
    (h : SmoothChart.Arrow (f ≫ g) t.chart s.chart) (θ : t.a ⟶ s.a)
    (hm : s.m ≤ t.m) (hr : s.r ≤ t.r) :
    CommRingCat.ofHom (T.subst (s := post g f s) (t := post g f t) (postArrow g f (s := s) (t := t) h) θ hm hr) =
      CommRingCat.ofHom (S.subst (s := s) (t := t) h θ hm hr) := by
  rw [subst_eq, subst_eq, coeff_bundled, coeff_bundled]
  rfl

private theorem post_map_exists {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ h : s ⟶ t, ∃ k : post g f s ⟶ post g f t,
      (T.charts k).map = (S.charts h).map ∧ T.simplex k = S.simplex h := by
  let _ := S.category
  let _ := T.category
  intro h
  let j := postArrow g f (s := s) (t := t) (S.charts h)
  have e := post_subst S T (s := s) (t := t) (S.charts h) (S.simplex h)
    (S.precision h).1 (S.precision h).2
  have he := S.carries h
  rw [← e] at he
  obtain ⟨k, a, b⟩ := (T.arrows (s := post g f s) (t := post g f t) j (S.simplex h)
    (S.precision h).1 (S.precision h).2 he).exists
  exact ⟨k, congrArg SmoothChart.Arrow.map a, b⟩

@[reducible] private def postFunctor :
    letI := S.category
    letI := T.category
    SmoothOpen (f ≫ g) N ⥤ SmoothOpen g N := by
  let _ := S.category
  let _ := T.category
  exact {
    obj := post g f
    map := fun h => (post_map_exists S T h).choose
    map_id := fun s => hom_ext T
      (((post_map_exists S T (𝟙 s)).choose_spec.1.trans (S.identity s).1).trans
        (T.identity (post g f s)).1.symm)
      (((post_map_exists S T (𝟙 s)).choose_spec.2.trans (S.identity s).2).trans
        (T.identity (post g f s)).2.symm)
    map_comp := by
      intro s t w h k
      apply hom_ext T
      · rw [(post_map_exists S T (h ≫ k)).choose_spec.1, (S.compose h k).1, (T.compose _ _).1,
          (post_map_exists S T h).choose_spec.1, (post_map_exists S T k).choose_spec.1]
      · rw [(post_map_exists S T (h ≫ k)).choose_spec.2, (S.compose h k).2, (T.compose _ _).2,
          (post_map_exists S T h).choose_spec.2, (post_map_exists S T k).choose_spec.2] }

private theorem post_chart {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ h : s ⟶ t, (T.charts ((postFunctor S T).map h)).map = (S.charts h).map :=
  fun h => (post_map_exists S T h).choose_spec.1

private theorem post_pos {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ h : s ⟶ t, T.simplex ((postFunctor S T).map h) = S.simplex h :=
  fun h => (post_map_exists S T h).choose_spec.2

private def actual (T : SmoothSite g N) {s t : SmoothOpen g N} :
    letI := T.category
    (s ⟶ t) → (CommRingCat.of B[t] ⟶ CommRingCat.of B[s]) :=
  fun h => CommRingCat.ofHom (T.subst (s := s) (t := t) (T.charts h)
    (T.simplex h) (T.precision h).1 (T.precision h).2)

private theorem post_ring {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ h : s ⟶ t, actual T ((postFunctor S T).map h) = actual S h := by
  let _ := S.category
  let _ := T.category
  intro h
  have e : T.charts ((postFunctor S T).map h) = postArrow g f (s := s) (t := t) (S.charts h) :=
    arrow_ext (post_chart S T h)
  unfold actual
  rw [e, post_pos]
  exact post_subst S T (s := s) (t := t) _ _ _ _

-- Express naturality with all chart rings bundled. This lets us compare
-- maps on the two sites before applying the forgetful functor.
private def Matches (B C : CommAlgCat.{u} A)
    (V : (Spec (CommRingCat.of B)).Opens) (U : (Spec (CommRingCat.of C)).Opens)
    (k : CommRingCat.of B ⟶ CommRingCat.of C)
    {X Y : CommAlgCat.{u} A} (i : X ≅ sectionAlg B V) (j : Y ≅ sectionAlg C U) (f : X ⟶ Y) :
    Prop :=
  ∃ e : U ≤ Spec.map k ⁻¹ᵁ V, (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map
    (i.inv ≫ f ≫ j.hom) = (Spec.map k).appLE V U e

private theorem square_of_matches (B C : CommAlgCat.{u} A)
    (V : (Spec (CommRingCat.of B)).Opens) (U : (Spec (CommRingCat.of C)).Opens)
    {k l : CommRingCat.of B ⟶ CommRingCat.of C} (he : k = l)
    {X Y X' Y' : CommAlgCat.{u} A}
    {i : X ≅ sectionAlg B V} {j : Y ≅ sectionAlg C U}
    {i' : X' ≅ sectionAlg B V} {j' : Y' ≅ sectionAlg C U}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Matches B C V U k i j f) (hg : Matches B C V U l i' j' g) :
    f ≫ (j ≪≫ j'.symm).hom = (i ≪≫ i'.symm).hom ≫ g := by
  subst l
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  have h := (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map_injective (hf.trans hg.symm)
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id] using congrArg (fun a => i.hom ≫ a ≫ j'.inv) h

private def chartIso (T : SmoothSite g N) (s : SmoothOpen g N) :
    letI := T.category
    T.sheaf.obj.obj (op s) ≅ sectionAlg B[s] s.W :=
  CommAlgCat.isoMk (T.sections s)

private theorem chart_restrict (T : SmoothSite g N) {s t : SmoothOpen g N} :
    letI := T.category
    ∀ h : s ⟶ t, Matches B[t] B[s] t.W s.W (actual T h)
      (chartIso T t) (chartIso T s) (T.sheaf.obj.map h.op) := by
  let _ := T.category
  intro h
  refine ⟨T.carries h, ?_⟩
  apply ConcreteCategory.hom_ext
  intro x
  let y : PrismaticOpen.sections small[t] := x
  have e := T.restricts h ((T.sections t).symm y)
  rw [AlgEquiv.apply_symm_apply] at e
  exact e

private def isoOfMatches {C : Type (u+1)} [Category.{u} C]
    (P Q : Cᵒᵖ ⥤ CommAlgCat.{u} A)
    (B : C → CommAlgCat.{u} A) (W : ∀ s, (Spec (CommRingCat.of (B s))).Opens)
    (k : ∀ {s t : C}, (s ⟶ t) → (CommRingCat.of (B t) ⟶ CommRingCat.of (B s)))
    (i : ∀ t, P.obj (op t) ≅ sectionAlg (B t) (W t))
    (j : ∀ t, Q.obj (op t) ≅ sectionAlg (B t) (W t))
    (hi : ∀ {s t : C} (h : s ⟶ t), Matches (B t) (B s) (W t) (W s) (k h)
      (i t) (i s) (P.map h.op))
    (hj : ∀ {s t : C} (h : s ⟶ t), Matches (B t) (B s) (W t) (W s) (k h)
      (j t) (j s) (Q.map h.op)) : P ≅ Q :=
  NatIso.ofComponents (fun t => i t.unop ≪≫ (j t.unop).symm) (fun {t s} h =>
    square_of_matches (B t.unop) (B s.unop) (W t.unop) (W s.unop) (k := k h.unop) rfl
      (hi h.unop) (hj h.unop))

private theorem post_match {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ h : s ⟶ t, Matches B[t] B[s] t.W s.W (actual S h)
      (chartIso T (post g f t)) (chartIso T (post g f s))
      (T.sheaf.obj.map ((postFunctor S T).map h).op) := by
  let _ := S.category
  let _ := T.category
  intro h
  rw [← post_ring S T h]
  exact chart_restrict T (s := post g f s) (t := post g f t) ((postFunctor S T).map h)

private def post_sheaf :
    letI := S.category
    letI := T.category
    (postFunctor S T).op ⋙ T.sheaf.obj ≅ S.sheaf.obj :=
  letI := S.category
  letI := T.category
  isoOfMatches ((postFunctor S T).op ⋙ T.sheaf.obj) S.sheaf.obj
    (fun s => B[s]) (fun s => s.W) (actual S)
    (fun t => chartIso T (post g f t)) (chartIso S)
    (fun h => post_match S T h) (fun h => chart_restrict S h)

-- A test over Y with a chosen lift of its point is a test over X.
private theorem rebase (u : SmoothOpen g N) (p : u.chart.test ⟶ X)
    (e : p ≫ f = u.chart.point) :
    ∃ v : SmoothOpen (f ≫ g) N, post g f v = u ∧ HEq v.chart.point p := by
  rcases u with ⟨⟨Z, q, sm, C, hC⟩, a, m, r, W⟩
  dsimp only at p e
  subst q
  exact ⟨⟨⟨Z, p, sm, C, hC⟩, a, m, r, W⟩, rfl, HEq.rfl⟩

private theorem lift_arrow {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ h : post g f s ⟶ post g f t, (T.charts h).map ≫ t.chart.point = s.chart.point →
      ∃ k : s ⟶ t, (postFunctor S T).map k = h := by
  let _ := S.category
  let _ := T.category
  intro h he
  let j : SmoothChart.Arrow (f ≫ g) t.chart s.chart :=
    ⟨(T.charts h).map, he, (T.charts h).lands, (T.charts h).members⟩
  have e := post_subst S T (s := s) (t := t) j (T.simplex h)
    (T.precision h).1 (T.precision h).2
  have ej : postArrow g f (s := s) (t := t) j = T.charts h := arrow_ext rfl
  rw [ej] at e
  have lands := T.carries h
  rw [e] at lands
  obtain ⟨k, hk, hθ⟩ := (S.arrows (s := s) (t := t) j (T.simplex h)
    (T.precision h).1 (T.precision h).2 lands).exists
  exact ⟨k, hom_ext T ((post_chart S T k).trans (congrArg SmoothChart.Arrow.map hk))
    ((post_pos S T k).trans hθ)⟩

private theorem post_injective {s t : SmoothOpen (f ≫ g) N} :
    letI := S.category
    letI := T.category
    ∀ {h k : s ⟶ t}, (postFunctor S T).map h = (postFunctor S T).map k → h = k := by
  let _ := S.category
  let _ := T.category
  intro h k e
  apply hom_ext S
  · exact (post_chart S T h).symm.trans ((congrArg (fun u => (T.charts u).map) e).trans
      (post_chart S T k))
  · exact (post_pos S T h).symm.trans ((congrArg T.simplex e).trans (post_pos S T k))

-- A commuting cone in the target lifts because its two composites
-- define the same point of X. This transports compatibility.
private theorem post_compatible :
    letI := S.category
    letI := T.category
    CompatiblePreserving.{u+1} T.topology (postFunctor S T) := by
  let _ := S.category
  let _ := T.category
  constructor
  intro F Z R x hx Y₁ Y₂ U i j h k hh hk e
  have hp : (T.charts i).map ≫ Y₁.chart.point ≫ f = U.chart.point := (T.charts i).over
  obtain ⟨V, rfl, hV⟩ := rebase U ((T.charts i).map ≫ Y₁.chart.point) (by
    rw [Category.assoc, hp])
  have hi : (T.charts i).map ≫ Y₁.chart.point = V.chart.point := (eq_of_heq hV).symm
  have hj : (T.charts j).map ≫ Y₂.chart.point = V.chart.point := by
    have he := congrArg (fun a => (T.charts a).map) e
    dsimp only at he
    rw [(T.compose _ _).1, (T.compose _ _).1, post_chart, post_chart] at he
    have he' := congrArg (fun a => a ≫ Z.chart.point) he
    dsimp only at he'
    rw [Category.assoc, Category.assoc, (S.charts h).over, (S.charts k).over] at he'
    exact he'.symm.trans hi
  obtain ⟨a, rfl⟩ := lift_arrow S T (s := V) (t := Y₁) i hi
  obtain ⟨b, rfl⟩ := lift_arrow S T (s := V) (t := Y₂) j hj
  apply hx a b hh hk
  apply post_injective S T
  rw [Functor.map_comp, Functor.map_comp]
  exact e

private theorem post_covers :
    letI := S.category
    letI := T.category
    CoverPreserving S.topology T.topology (postFunctor S T) := by
  let _ := S.category
  let _ := T.category
  constructor
  intro s R h
  apply (T.covers _ _).2
  intro x hx
  obtain ⟨V, hV, hxV, k, hk, hθ, hR⟩ := (S.covers _ _).1 h x hx
  exact ⟨V, hV, hxV, (postFunctor S T).map k, (post_chart S T k).trans hk,
    (post_pos S T k).trans hθ, Sieve.image_mem_functorPushforward _ _ hR⟩

private theorem post_cocontinuous :
    letI := S.category
    letI := T.category
    (postFunctor S T).IsCocontinuous S.topology T.topology := by
  let _ := S.category
  let _ := T.category
  constructor
  intro s R h
  apply (S.covers _ _).2
  intro x hx
  obtain ⟨V, hV, hxV, k, hk, hθ, hR⟩ := (T.covers _ _).1 h x hx
  have e : (T.charts k).map ≫ s.chart.point = s.chart.point := by rw [hk, Category.id_comp]
  obtain ⟨j, hj⟩ := lift_arrow S T (s := {s with W := V}) (t := s) k e
  refine ⟨V, hV, hxV, j, ?_, ?_, ?_⟩
  · exact (post_chart S T j).symm.trans ((congrArg (fun a => (T.charts a).map) hj).trans hk)
  · exact (post_pos S T j).symm.trans ((congrArg T.simplex hj).trans hθ)
  · change R ((postFunctor S T).map j)
    rw [hj]
    exact hR

end
end SmoothModel

end SmoothSite

section

-- Restriction is left exact. Cocontinuity gives its right adjoint
-- by right Kan extension on presheaves.
private theorem inverseImage {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    (H : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [H.IsContinuous J K] [H.IsCocontinuous J K] :
    ∃ F : Sheaf K (Type (u+1)) ⥤ Sheaf J (Type (u+1)),
      F.IsLeftAdjoint ∧ PreservesFiniteLimits F ∧
      Nonempty (F ⋙ sheafToPresheaf _ _ ≅
        sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj H.op) := by
  refine ⟨H.sheafPushforwardContinuous (Type (u+1)) J K,
    (H.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint, ?_, ⟨Iso.refl _⟩⟩
  infer_instance

end

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Postcomposition induces a geometric
morphism with inverse image given by restriction. It preserves the structure
sheaf of A-algebras. Its action on tests and all arrows is postcomposition
on scheme maps and the identity on positions, precisions and chart opens. -/
theorem smooth_functoriality [Smooth g] [Smooth (f ≫ g)] (_hc : G.IsICrystalline)
    (S : SmoothSite (f ≫ g) N) (T : SmoothSite g N) :
    letI := S.category
    letI := T.category
    ∃ H : SmoothOpen (f ≫ g) N ⥤ SmoothOpen g N,
      (∀ s, (H.obj s).chart = SmoothChart.postcompose g f s.chart ∧ (H.obj s).a = s.a ∧
        (H.obj s).m = s.m ∧ (H.obj s).r = s.r ∧ HEq (H.obj s).W s.W) ∧
      (∀ {s t} (h : s ⟶ t), HEq (T.charts (H.map h)).map (S.charts h).map ∧
        HEq (T.simplex (H.map h)) (S.simplex h)) ∧
      Nonempty (H.op ⋙ T.sheaf.obj ≅ S.sheaf.obj) ∧
      ∃ F : Sheaf T.topology (Type (u+1)) ⥤ Sheaf S.topology (Type (u+1)),
        F.IsLeftAdjoint ∧ PreservesFiniteLimits F ∧
        Nonempty (F ⋙ sheafToPresheaf _ _ ≅
          sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj H.op) := by
  let _ := S.category
  let _ := T.category
  let H := SmoothModel.postFunctor S T
  refine ⟨H, fun s => ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩, ?_, ⟨SmoothModel.post_sheaf S T⟩, ?_⟩
  · intro s t h
    exact ⟨heq_of_eq (SmoothModel.post_chart S T h), heq_of_eq (SmoothModel.post_pos S T h)⟩
  · have : H.IsContinuous S.topology T.topology :=
      Functor.isContinuous_of_coverPreserving (SmoothModel.post_compatible S T)
        (SmoothModel.post_covers S T)
    have : H.IsCocontinuous S.topology T.topology := SmoothModel.post_cocontinuous S T
    exact inverseImage H S.topology T.topology

section

/-- Paper: Complete Theorem II.3.5.1.2 and Example II.3.5.1.3, p. 187. On module sheaves,
restriction along postcomposition has a right adjoint when the source
site is essentially small. The pointwise right Kan extension then uses
limits of essentially small categories of arrows. -/
theorem smooth_module_functoriality (S : SmoothSite (f ≫ g) N) (T : SmoothSite g N) :
    letI := S.category
    letI := T.category
    EssentiallySmall.{u} (SmoothOpen (f ≫ g) N) →
    ∃ H : SmoothOpen (f ≫ g) N ⥤ SmoothOpen g N,
      (∀ s, (H.obj s).chart = SmoothChart.postcompose g f s.chart ∧ (H.obj s).a = s.a ∧
        (H.obj s).m = s.m ∧ (H.obj s).r = s.r ∧ HEq (H.obj s).W s.W) ∧
      (∀ {s t} (h : s ⟶ t), HEq (T.charts (H.map h)).map (S.charts h).map ∧
        HEq (T.simplex (H.map h)) (S.simplex h)) ∧
      ∃ (F : Sheaf T.topology (ModuleCat.{u} A) ⥤ Sheaf S.topology (ModuleCat.{u} A))
        (D : Sheaf S.topology (ModuleCat.{u} A) ⥤ Sheaf T.topology (ModuleCat.{u} A)),
        Nonempty (F ⊣ D) ∧ Nonempty (F ⋙ sheafToPresheaf _ _ ≅
          sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj H.op) := by
  let _ := S.category
  let _ := T.category
  intro hsmall
  let H := SmoothModel.postFunctor S T
  refine ⟨H, fun s => ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩, ?_, ?_⟩
  · intro s t h
    exact ⟨heq_of_eq (SmoothModel.post_chart S T h), heq_of_eq (SmoothModel.post_pos S T h)⟩
  · have : H.IsContinuous S.topology T.topology :=
      Functor.isContinuous_of_coverPreserving (SmoothModel.post_compatible S T)
        (SmoothModel.post_covers S T)
    have : H.IsCocontinuous S.topology T.topology := SmoothModel.post_cocontinuous S T
    have (w : (SmoothOpen g N)ᵒᵖ) :
        HasLimitsOfShape (StructuredArrow w H.op) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    exact ⟨_, _, ⟨H.sheafAdjunctionCocontinuous (ModuleCat.{u} A) S.topology T.topology⟩,
      ⟨Iso.refl _⟩⟩

end

end RelativeDiagonal
end Masullo.ADIV
