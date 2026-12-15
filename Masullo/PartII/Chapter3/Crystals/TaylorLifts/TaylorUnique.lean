module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorIso
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Horizontal
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, p. 20 (`thm:crystal-fibre`, lines 1149–1170),
and Complete II.3.4.1.3 (`2:thm:crystal-fibre`, lines 15099–15115).

Keep the two identifications of Taylor fibres as data. Test the identity on
sections of the fixed module by restricting the two evaluations to the same
self-embedded chart. Descent and horizontality then force the map at every
positive factorial order, and separation forces the completed morphism. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

section Change
variable {C K : Type*} [Category* C] [Category* K]

/-- Retain the actual action on sections when changing the diagram of test objects. -/
private theorem change_on_sections {R : Cᵒᵖ ⥤ RingCat.{u}} {V W : K ⥤ C}
    (a : V.op ≅ W.op) (L : PresheafOfModules.{u} R) (p : V.op ⋙ R ⟶ W.op ⋙ R)
    (hp : p = Functor.whiskerRight a.hom R) :
    ∃ b : (PresheafOfModules.pushforward₀ V R).obj L ≅
        (PresheafOfModules.restrictScalars p).obj ((PresheafOfModules.pushforward₀ W R).obj L),
      ∀ i x, b.hom.app i x = L.map (a.hom.app i) x := by
  subst p
  have hi (i : Kᵒᵖ) : IsIso (L.map (a.hom.app i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (L.presheaf.map (a.hom.app i)))
  let l (i : Kᵒᵖ) := asIso (L.map (a.hom.app i))
  refine ⟨PresheafOfModules.isoMk l ?_, fun _ _ => rfl⟩
  intro i j t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (L.map_comp_apply (V.op.map t) (a.hom.app j) x).symm.trans
    ((L.congr_map_apply (a.hom.naturality t) x).trans
      (L.map_comp_apply (a.hom.app i) (W.op.map t) x))

/-- After cartesian base change the images of old sections generate. -/
private theorem chart_map_ext {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {L : PresheafOfModulesOfCommRing.{u} R} (hL : FiniteCartesian R L)
    {i j : Cᵒᵖ} (p : i ⟶ j) {N : ModuleCat.{u} (R.obj j)} {f g : L.obj j ⟶ N}
    (h : ∀ x, f (L.map p x) = g (L.map p x)) : f = g := by
  have := hL.2 p
  apply (cancel_epi (chartPullback R L p)).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have hx := chartPullback_one_tmul R L p x
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hx
  exact (congrArg f hx).trans ((h x).trans (congrArg g hx).symm)

private theorem cancel_square {X Y Z U : C} (e : X ≅ Y) (a : Z ≅ U) (v : X ⟶ U) :
    e.hom ≫ (e.inv ≫ v ≫ a.inv) ≫ a.hom = v := by
  rw [Category.assoc, e.hom_inv_id_assoc, Category.assoc, a.inv_hom_id, Category.comp_id]

end Change

variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation B)
local notation "O" => crystallineRings (specialFibreSituation B)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Emb" => GlobalCris.EmbeddedChart (GlobalCris.selfEmbedding (specialFibreSituation B))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A Taylor fibre with specified identification
of its associated crystal on X and specified identifications of its reductions
at all factorial orders, natural for all substitutions and truncations. -/
structure TaylorIdentification (D : AdicCharts B) (M : (Sp).X.Modules)
    (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)) where
  finite : FiniteCartesian ((adicFirst B).op.op ⋙ D.rings) T
  crystal : GlobalCris.Crystal Sp
  assoc : GlobalCris.Association crystal M conn
  charts : FactorialCharts B
  compatible : charts.Compatible
  iso : (factorialTower D charts compatible).reduced T ≅ factorialCoefficients charts crystal

/-- Forgetting the choices recovers exactly the Taylor predicate. -/
theorem isTaylorFibre_iff_nonempty_identification (D : AdicCharts B) (M : (Sp).X.Modules)
    (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)) :
    IsTaylorFibre D M conn T ↔ Nonempty (TaylorIdentification D M conn T) := by
  rw [isTaylorFibre_iff_factorialIso]
  exact ⟨fun ⟨hT, E, a, V, hV, ⟨e⟩⟩ => ⟨⟨hT, E, a, V, hV, e⟩⟩,
    fun ⟨A⟩ => ⟨A.finite, A.crystal, A.assoc, A.charts, A.compatible, ⟨A.iso⟩⟩⟩

namespace TaylorIdentification
variable {D : AdicCharts B} {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A : TaylorIdentification D M conn T) (A' : TaylorIdentification D M conn T')

/-- The section of the crystal given by the specified finite-order evaluation. -/
@[expose] def eval (i : Tower) (x : T.obj (op (op i.1))) :
    ((Coeffs).obj A.crystal).obj (op (A.charts.chart.obj (op i))) :=
  A.iso.hom.app (op (op i)) ((factorialTower D A.charts A.compatible).residue T i x)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Test the identity on the fixed module by
pulling sections back to X. Compare any two maps from the same self-embedded
chart which agree on the common factorial quotient. The test uses only the
specified evaluations and the two identifications with sections of M. -/
@[expose] def InducesIdentity (f : T ⟶ T') : Prop :=
  ∀ (c : Emb) (i : Tower) (p : c.level 0 ⟶ A.charts.chart.obj (op i))
    (q : c.level 0 ⟶ A'.charts.chart.obj (op i)),
    (∀ z, p.ring (A.charts.identify i z) = q.ring (A'.charts.identify i z)) →
    ∀ x : T.obj (op (op i.1)),
      A'.assoc.value c (((Coeffs).obj A'.crystal).map q.op
        (A'.eval i (f.app (op (op i.1)) x))) =
      A.assoc.value c (((Coeffs).obj A.crystal).map p.op (A.eval i x))

/-- The square over every factorial quotient, allowing any map of thickenings
which identifies the two copies of that quotient. -/
@[expose] def Realizes (f : T ⟶ T') (g : A.crystal ⟶ A'.crystal) : Prop :=
  ∀ (i : Tower) (k : A'.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i)),
    (∀ z, k.ring (A.charts.identify i z) = A'.charts.identify i z) →
    ∀ x : T.obj (op (op i.1)),
      ((Coeffs).obj A'.crystal).map k.op
        (((Coeffs).map g).app (op (A.charts.chart.obj (op i))) (A.eval i x)) =
      A'.eval i (f.app (op (op i.1)) x)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Lift the horizontal identity through the
two specified associations with the same connection. -/
def identityIso : A.crystal ≅ A'.crystal :=
  horizontalIsoEquiv A.assoc A'.assoc ⟨Iso.refl M, fun _ _ => LinearMap.rTensor_id_apply ..⟩

/-- Characterization of the crystalline comparison on the trivial thickening. -/
theorem identityIso_hom_eq_iff (g : A.crystal ⟶ A'.crystal) :
    (A.identityIso A').hom = g ↔ ∀ (c : Emb) (x),
      A'.assoc.value c (((Coeffs).map g).app (op (c.level 0)) x) = A.assoc.value c x := by
  have hi : (A.identityIso A').hom =
      horizontalHomEquiv A.assoc A'.assoc ⟨𝟙 M, fun _ _ => LinearMap.rTensor_id_apply ..⟩ :=
    horizontalIsoEquiv_hom A.assoc A'.assoc ⟨Iso.refl M, fun _ _ => LinearMap.rTensor_id_apply ..⟩
  rw [hi]
  exact horizontalHomEquiv_eq_iff A.assoc A'.assoc _ g

section Descent

/-- Each object receives a ring map from a factorial chart. Cartesianity
therefore extends finite projectivity from the specified reductions. -/
private theorem finite_coefficients :
    FiniteCartesian O ((Coeffs).obj A.crystal) := by
  let L : PresheafOfModulesOfCommRing.{u} O := (Coeffs).obj A.crystal
  have hc {i j : (GlobalCris.Object Sp)ᵒᵖ} (t : i ⟶ j) : IsIso (chartPullback O L t) := by
    rw [chartPullback_eq]
    exact (GlobalCris.coefficients_isCrystal A.crystal).2 t.unop
  have := A.charts.initial A.compatible
  refine ⟨fun i => ?_, hc⟩
  let a := Classical.arbitrary (CostructuredArrow A.charts.chart.op i)
  let b := (PresheafOfModules.evaluation _ a.left).mapIso A.iso
  have := hc a.hom
  let c := asIso (chartPullback O L a.hom)
  exact ChartDescent.extend_finite ((O).map a.hom).hom
    ((ModuleCat.extendScalars ((O).map a.hom).hom).mapIso b ≪≫ c)
    (((factorialTower D A.charts A.compatible).finiteCartesian A.finite).1 a.left)

/-- Evaluations commute with all changes of chart, simplex and order. -/
theorem eval_natural {i j : Tower} (t : i ⟶ j) (x : T.obj (op (op i.1))) :
    ((Coeffs).obj A.crystal).map (A.charts.chart.map t.op).op (A.eval i x) =
      A.eval j (T.map t.1.op.op x) := by
  let P := factorialTower D A.charts A.compatible
  exact (PresheafOfModules.naturality_apply A.iso.hom t.op.op (P.residue T i x)).symm.trans
    (congrArg (A.iso.hom.app (op (op j))) (P.map_residue T t x))

/-- A section at any fixed order is the evaluation of a completed section. -/
theorem eval_surjective (i : Tower) : Function.Surjective (A.eval i) := by
  let b := (PresheafOfModules.evaluation _ (op (op i))).mapIso A.iso
  exact (ConcreteCategory.bijective_of_isIso b.hom).surjective.comp
    ((factorialTower D A.charts A.compatible).residue_onto T i)

/-- The coefficient comparison acts by restriction along the unique
map of thickenings over each common quotient. -/
private theorem comparison :
    ∃ b : factorialCoefficients A.charts A'.crystal ≅
        (PresheafOfModules.restrictScalars
          (factorialChange D A.charts A'.charts A.compatible A'.compatible)).obj
          (factorialCoefficients A'.charts A'.crystal),
      ∀ (i : Tower) (k : A'.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i)),
        (∀ z, k.ring (A.charts.identify i z) = A'.charts.identify i z) →
        ∀ x, b.hom.app (op (op i)) x = ((Coeffs).obj A'.crystal).map k.op x := by
  obtain ⟨a, ha⟩ := A.charts.comparison_iso A'.charts A.compatible A'.compatible
  have he : factorialChange D A.charts A'.charts A.compatible A'.compatible =
      Functor.whiskerRight (NatIso.op a).hom (GlobalCris.rings Sp) := by
    apply NatTrans.ext
    funext j
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    let i := j.unop.unop
    exact (ha i ((A.charts.identify i).symm x)).symm.trans
      (congrArg (a.hom.app j.unop).ring ((A.charts.identify i).apply_symm_apply x))
  obtain ⟨b, hb⟩ := change_on_sections (NatIso.op a) ((Coeffs).obj A'.crystal) _ he
  refine ⟨b, fun i k hk x => ?_⟩
  have h : a.hom.app (op i) = k := by
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (A.charts.identify i).surjective y
    exact (ha i z).trans (hk z).symm
  subst k
  exact hb (op (op i)) x

/-- Every completed morphism descends to a crystal map, with the prescribed
effect on the evaluations even for independent choices of the two towers. -/
theorem exists_realizes (f : T ⟶ T') :
    ∃ g : A.crystal ⟶ A'.crystal, A.Realizes A' f g := by
  let P := factorialTower D A.charts A.compatible
  let Q := factorialTower D A'.charts A'.compatible
  let F := PresheafOfModules.restrictScalars
    (factorialChange D A.charts A'.charts A.compatible A'.compatible)
  obtain ⟨b, hb⟩ := A.comparison A'
  obtain ⟨l, hl⟩ := P.changeIso_exists Q (factorialRingEquiv A.charts A'.charts)
    (factorialRingEquiv_comp D A.charts A'.charts) T'
  let d := P.reduction.map f ≫ l.hom ≫ F.map A'.iso.hom
  let w := A.iso.inv ≫ d ≫ b.inv
  have := A.charts.initial A.compatible
  have := GlobalCris.coefficients_full Sp
  obtain ⟨v, hv⟩ := (restriction_bijective A.charts.chart O
    (M' := (Coeffs).obj A'.crystal) A.finite_coefficients).surjective w
  obtain ⟨g, rfl⟩ := (Coeffs).map_surjective v
  let r := PresheafOfModules.pushforward₀OfCommRingCat A.charts.chart O
  have hw : A.iso.hom ≫ r.map ((Coeffs).map g) ≫ b.hom =
      P.reduction.map f ≫ l.hom ≫ F.map A'.iso.hom := by
    rw [hv]
    exact cancel_square A.iso b d
  refine ⟨g, fun i k hk x => ?_⟩
  let j := op (op i)
  refine (hb i k hk _).symm.trans ?_
  refine (congrArg (fun t => t.app j (P.residue T i x)) hw).trans ?_
  exact congrArg (A'.iso.hom.app j) ((congrArg (l.hom.app j)
    (P.reduction_map_residue f i x)).trans (hl i _))

end Descent

section Detection

/-- Naturality of the descended map on a pair of evaluations over X. -/
private theorem on_sections {f : T ⟶ T'} {g : A.crystal ⟶ A'.crystal}
    (h : A.Realizes A' f g) (c : Emb) (i : Tower)
    (p : c.level 0 ⟶ A.charts.chart.obj (op i)) (q : c.level 0 ⟶ A'.charts.chart.obj (op i))
    (hpq : ∀ z, p.ring (A.charts.identify i z) = q.ring (A'.charts.identify i z))
    (x : T.obj (op (op i.1))) :
    ((Coeffs).map g).app (op (c.level 0)) (((Coeffs).obj A.crystal).map p.op (A.eval i x)) =
      ((Coeffs).obj A'.crystal).map q.op (A'.eval i (f.app (op (op i.1)) x)) := by
  obtain ⟨a, ha⟩ := A.charts.comparison_iso A'.charts A.compatible A'.compatible
  let k := a.hom.app (op i)
  have hp : p = q ≫ k := by
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (A.charts.identify i).surjective y
    exact (hpq z).trans (congrArg q.ring (ha i z)).symm
  subst p
  exact (PresheafOfModules.naturality_apply ((Coeffs).map g) (q ≫ k).op (A.eval i x)).trans
    ((((Coeffs).obj A'.crystal).map_comp_apply k.op q.op _).trans
      (congrArg (((Coeffs).obj A'.crystal).map q.op) (h i k (ha i) x)))

/-- Maps realizing the identity on sections agree with the horizontal lift.
Over each trivial thickening we can choose a comparison with a factorial
chart by initiality, then test on generators by cartesian base change. -/
private theorem eq_identity_of_realizes {f : T ⟶ T'} {g : A.crystal ⟶ A'.crystal}
    (hf : A.InducesIdentity A' f) (h : A.Realizes A' f g) :
    (A.identityIso A').hom = g := by
  apply (A.identityIso_hom_eq_iff A' g).mpr
  intro c
  have := A'.charts.initial A'.compatible
  let d := Classical.arbitrary (CostructuredArrow A'.charts.chart.op (op (c.level 0)))
  let i := d.left.unop.unop
  let q : c.level 0 ⟶ A'.charts.chart.obj (op i) := d.hom.unop
  obtain ⟨a, ha⟩ := A.charts.comparison_iso A'.charts A.compatible A'.compatible
  let p := q ≫ a.hom.app (op i)
  have hpq : ∀ z, p.ring (A.charts.identify i z) = q.ring (A'.charts.identify i z) :=
    fun z => congrArg q.ring (ha i z)
  let u := (A.identityIso A').hom
  have hu := (A.identityIso_hom_eq_iff A' u).mp rfl c
  have he : ((Coeffs).map g).app (op (c.level 0)) = ((Coeffs).map u).app (op (c.level 0)) := by
    apply chart_map_ext A.finite_coefficients p.op
    intro y
    obtain ⟨x, rfl⟩ := A.eval_surjective i y
    apply (A'.assoc.value c).injective
    exact (congrArg (A'.assoc.value c) (A.on_sections A' h c i p q hpq x)).trans
      ((hf c i p q hpq x).trans (hu _).symm)
  rw [he]
  exact hu

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A morphism induces the identity on the
given connection precisely when all finite-order squares commute with the
crystal map of the horizontal identity, after change of charts. -/
theorem inducesIdentity_iff (f : T ⟶ T') :
    A.InducesIdentity A' f ↔ A.Realizes A' f (A.identityIso A').hom := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := A.exists_realizes A' f
    rw [A.eq_identity_of_realizes A' hf hg]
    exact hg
  · intro h c i p q hpq x
    exact (congrArg (A'.assoc.value c) (A.on_sections A' h c i p q hpq x).symm).trans
      ((A.identityIso_hom_eq_iff A' _).mp rfl c _)

end Detection

section Uniqueness

/-- A given crystal isomorphism lifts to the completed diagonals. On
residues the change of scalars is exactly the restriction of sections. -/
theorem exists_iso_realizes (g : A.crystal ≅ A'.crystal) :
    ∃ e : T ≅ T', A.Realizes A' e.hom g.hom := by
  obtain ⟨b, hb⟩ := A.comparison A'
  let r := PresheafOfModules.pushforward₀OfCommRingCat A.charts.chart O
  let t := r.mapIso ((Coeffs).mapIso g) ≪≫ b
  obtain ⟨e, he⟩ := (factorialCoefficientsIsoEquivOfChange D A.charts A'.charts
    A.compatible A'.compatible A.finite A'.finite A.iso A'.iso).surjective t
  refine ⟨e, fun i k hk x => ?_⟩
  have hs := factorialCoefficientsIsoEquivOfChange_residue D A.charts A'.charts
    A.compatible A'.compatible A.finite A'.finite A.iso A'.iso e i x
  dsimp only at hs
  rw [he] at hs
  exact (hb i k hk _).symm.trans hs

/-- The evaluations on every positive quotient determine a completed
morphism, even if the two identifications use different charts. -/
theorem hom_ext {f f' : T ⟶ T'} {g : A.crystal ⟶ A'.crystal}
    (h : A.Realizes A' f g) (h' : A.Realizes A' f' g) : f = f' := by
  obtain ⟨a, ha⟩ := A.charts.comparison_iso A'.charts A.compatible A'.compatible
  apply PresheafOfModules.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (factorialTower D A'.charts A'.compatible).residue_ext A'.finite i.unop.unop _ _
    fun n => ?_
  let j := (i.unop.unop, OrderDual.toDual n)
  let b := (PresheafOfModules.evaluation _ (op (op j))).mapIso A'.iso
  exact (ConcreteCategory.bijective_of_isIso b.hom).injective
    ((h j (a.hom.app (op j)) (ha j) x).symm.trans (h' j (a.hom.app (op j)) (ha j) x))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Between any two identified Taylor
stratifications of the fixed connection there is a unique isomorphism
inducing the identity on that connection. -/
theorem existsUnique_iso : ∃! e : T ≅ T', A.InducesIdentity A' e.hom := by
  obtain ⟨e, he⟩ := A.exists_iso_realizes A' (A.identityIso A')
  refine ⟨e, (A.inducesIdentity_iff A' _).mpr he, fun e' he' => ?_⟩
  exact Iso.ext (A.hom_ext A' ((A.inducesIdentity_iff A' _).mp he') he)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Uniqueness holds even among all
morphisms of the completed diagrams inducing the identity. -/
theorem existsUnique_hom : ∃! f : T ⟶ T', A.InducesIdentity A' f := by
  obtain ⟨e, he, _⟩ := A.existsUnique_iso A'
  exact ⟨e.hom, he, fun f hf => A.hom_ext A' ((A.inducesIdentity_iff A' _).mp hf)
    ((A.inducesIdentity_iff A' _).mp he)⟩

/-- Every morphism inducing the identity is automatically invertible. -/
theorem isIso_of_inducesIdentity {f : T ⟶ T'} (hf : A.InducesIdentity A' f) : IsIso f := by
  obtain ⟨e, he, _⟩ := A.existsUnique_iso A'
  rw [(A.existsUnique_hom A').unique hf he]
  exact e.isIso_hom

end Uniqueness

section Compatibility

/-- With unchanged identifications the identity map passes the section test. -/
theorem inducesIdentity_id : A.InducesIdentity A (𝟙 T) := by
  intro c i p q hpq x
  have h : p = q := by
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (A.charts.identify i).surjective y
    exact hpq z
  subst q
  rfl

/-- For three independent choices of factorial charts, the two successive
comparisons over M compose to a comparison over M. -/
theorem inducesIdentity_comp
    {T'' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
    (A'' : TaylorIdentification D M conn T'') {f : T ⟶ T'} {g : T' ⟶ T''}
    (hf : A.InducesIdentity A' f) (hg : A'.InducesIdentity A'' g) :
    A.InducesIdentity A'' (f ≫ g) := by
  intro c i p r hpr x
  obtain ⟨a, ha⟩ := A'.charts.comparison_iso A''.charts A'.compatible A''.compatible
  let q := r ≫ a.hom.app (op i)
  have hqr : ∀ z, q.ring (A'.charts.identify i z) = r.ring (A''.charts.identify i z) :=
    fun z => congrArg r.ring (ha i z)
  exact (hg c i q r hqr (f.app (op (op i.1)) x)).trans
    (hf c i p q (fun z => (hpr z).trans (hqr z).symm) x)

/-- The inverse comparison induces the identity with the identifications reversed. -/
theorem inducesIdentity_inv (e : T ≅ T') (he : A.InducesIdentity A' e.hom) :
    A'.InducesIdentity A e.inv := by
  intro c i p q hpq x
  let j := op (op i.1)
  have hx : e.hom.app j (e.inv.app j x) = x :=
    congrArg (fun f : T' ⟶ T' => f.app j x) e.inv_hom_id
  have h := he c i q p (fun z => (hpq z).symm) (e.inv.app j x)
  rw [hx] at h
  exact h.symm

end Compatibility
end TaylorIdentification

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A finite locally free integrable pd
quasi-nilpotent connection admits an identified Taylor stratification,
unique up to unique isomorphism over the identity. One may take
`D := adicCharts B hc` for the completed PD fibre. -/
theorem taylorFibre_exists_unique (D : AdicCharts B) (hc : B.prism.IsICrystalline)
    (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (qc : M.IsQuasicoherent) (int : GlobalCris.Integrable conn)
    (qn : GlobalCris.QuasiNilpotent M conn)
    (lf : ∀ C, let c := specialFibreChart B C
      Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M)) :
    ∃ T, ∃ A : TaylorIdentification D M conn T, ∀ ⦃T'⦄ (A' : TaylorIdentification D M conn T'),
      ∃! e : T ≅ T', A.InducesIdentity A' e.hom := by
  obtain ⟨T, hT⟩ := taylorFibre_exists D hc M conn qc int qn lf
  obtain ⟨A⟩ := (isTaylorFibre_iff_nonempty_identification D M conn T).mp hT
  exact ⟨T, A, fun _ A' => A.existsUnique_iso A'⟩

end Masullo.ADIV
