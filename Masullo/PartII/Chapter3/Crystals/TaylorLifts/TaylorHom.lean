module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorUnique
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Horizontal
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Full faithfulness for identified Taylor stratifications on the special fibre.
Restrict the crystal morphism to the source tower, compare the two evaluations
over the same quotients, and glue by the factorial Hom equivalence. The section
and change-of-chart arguments below adapt private helpers of
`Sec4Lifts_TaylorUnique` to independent connections and arbitrary maps.
-/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

section Change
variable {C K : Type*} [Category* C] [Category* K]

/-- Retain the actual action on sections when changing the diagram of test objects. -/
private theorem change_chart_sections {R : Cᵒᵖ ⥤ RingCat.{u}} {V W : K ⥤ C}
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
private theorem cartesian_map_ext {R : Cᵒᵖ ⥤ CommRingCat.{u}}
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

private theorem homCongr_square {X Y X' Y' : C} (a : X ≅ X') (d : Y ≅ Y') (v : X' ⟶ Y') :
    (a.homCongr d).symm v ≫ d.hom = a.hom ≫ v := by
  rw [Iso.homCongr_symm, Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Category.assoc, d.inv_hom_id, Category.comp_id]

end Change

variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation B)
local notation "O" => crystallineRings (specialFibreSituation B)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Emb" => GlobalCris.EmbeddedChart (GlobalCris.selfEmbedding (specialFibreSituation B))

namespace TaylorIdentification
variable {D : AdicCharts B} {M N : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {conn' : GlobalCris.ZariskiConnection (H := specialFibreSituation B) N}
  {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A : TaylorIdentification D M conn T) (A' : TaylorIdentification D N conn' T')

section Restriction

/-- Each object receives a ring map from a factorial chart. Cartesianity
therefore extends finite projectivity from the specified reductions. -/
private theorem finite_crystal_coefficients :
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

/-- Restriction of the crystal map to the source factorial diagram is bijective. -/
private theorem restriction_bijective_on_crystals :
    Function.Bijective (fun g : A.crystal ⟶ A'.crystal =>
      (PresheafOfModules.pushforward₀OfCommRingCat A.charts.chart O).map ((Coeffs).map g)) := by
  have := A.charts.initial A.compatible
  have := GlobalCris.coefficients_full Sp
  have := GlobalCris.coefficients_faithful Sp
  exact (restriction_bijective A.charts.chart O
    (M' := (Coeffs).obj A'.crystal) A.finite_crystal_coefficients).comp
      ⟨(Coeffs).map_injective, (Coeffs).map_surjective⟩

/-- The coefficient comparison acts by restriction along the unique
map of thickenings over each common quotient. -/
private theorem compare_coefficients :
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
  obtain ⟨b, hb⟩ := change_chart_sections (NatIso.op a) ((Coeffs).obj A'.crystal) _ he
  refine ⟨b, fun i k hk x => ?_⟩
  have h : a.hom.app (op i) = k := by
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (A.charts.identify i).surjective y
    exact (ha i z).trans (hk z).symm
  subst k
  exact hb (op (op i)) x

/-- Transport the target evaluation onto the source tower. Under the
comparison of thickenings its effect on residues is the original evaluation. -/
private theorem target_on_source :
    ∃ d : (factorialTower D A.charts A.compatible).reduced T' ≅
        factorialCoefficients A.charts A'.crystal,
      ∀ (i : Tower) (k : A'.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i)),
        (∀ z, k.ring (A.charts.identify i z) = A'.charts.identify i z) →
        ∀ x : T'.obj (op (op i.1)), ((Coeffs).obj A'.crystal).map k.op
          (d.hom.app (op (op i)) ((factorialTower D A.charts A.compatible).residue T' i x)) =
          A'.eval i x := by
  let P := factorialTower D A.charts A.compatible
  let Q := factorialTower D A'.charts A'.compatible
  let F := PresheafOfModules.restrictScalars
    (factorialChange D A.charts A'.charts A.compatible A'.compatible)
  obtain ⟨b, hb⟩ := A.compare_coefficients A'
  obtain ⟨l, hl⟩ := P.changeIso_exists Q (factorialRingEquiv A.charts A'.charts)
    (factorialRingEquiv_comp D A.charts A'.charts) T'
  refine ⟨l ≪≫ F.mapIso A'.iso ≪≫ b.symm, fun i k hk x => ?_⟩
  let j := op (op i)
  let y := (F.map A'.iso.hom).app j (l.hom.app j (P.residue T' i x))
  have h : b.hom.app j (b.inv.app j y) = y :=
    congrArg (fun f => f.app j y) b.inv_hom_id
  exact (hb i k hk _).symm.trans (h.trans (congrArg (A'.iso.hom.app j) (hl i x)))

/-- Restriction, conjugation by the specified identifications, and gluing
are all bijective. Keep the resulting square on projected sections. -/
private theorem crystalCorrespondence :
    ∃ e : (A.crystal ⟶ A'.crystal) ≃ (T ⟶ T'),
      ∀ (g : A.crystal ⟶ A'.crystal) (i : Tower)
        (k : A'.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i)),
        (∀ z, k.ring (A.charts.identify i z) = A'.charts.identify i z) →
        ∀ x : T.obj (op (op i.1)), ((Coeffs).obj A'.crystal).map k.op
          (((Coeffs).map g).app (op (A.charts.chart.obj (op i))) (A.eval i x)) =
          A'.eval i ((e g).app (op (op i.1)) x) := by
  obtain ⟨d, hd⟩ := A.target_on_source A'
  let P := factorialTower D A.charts A.compatible
  let r := PresheafOfModules.pushforward₀OfCommRingCat A.charts.chart O
  let c := Equiv.ofBijective _ (A.restriction_bijective_on_crystals A')
  let u := (Iso.homCongr A.iso d).symm
  let p := factorialHomEquiv (T := T) D A.charts A.compatible A'.finite
  refine ⟨c.trans (u.trans p.symm), fun g i k hk x => ?_⟩
  let f := p.symm (u (c g))
  have he : P.reduction.map f = u (c g) := p.apply_symm_apply (u (c g))
  have hw : A.iso.hom ≫ r.map ((Coeffs).map g) = P.reduction.map f ≫ d.hom :=
    (homCongr_square A.iso d (c g)).symm.trans (congrArg (· ≫ d.hom) he.symm)
  let j := op (op i)
  refine Eq.trans ?_ (hd i k hk (f.app (op (op i.1)) x))
  exact congrArg (((Coeffs).obj A'.crystal).map k.op)
    ((congrArg (fun t => t.app j (P.residue T i x)) hw).trans
      (congrArg (d.hom.app j) (P.reduction_map_residue f i x)))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Evaluation on factorial quotients gives an
equivalence from crystal morphisms to morphisms of the completed diagrams. -/
def crystalHomEquiv : (A.crystal ⟶ A'.crystal) ≃ (T ⟶ T') :=
  (A.crystalCorrespondence A').choose

/-- The completed map acts on every factorial quotient by the crystal map,
with restriction along any comparison over the specified quotient. -/
theorem crystalHomEquiv_eval (g : A.crystal ⟶ A'.crystal) (i : Tower)
    (k : A'.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i))
    (hk : ∀ z, k.ring (A.charts.identify i z) = A'.charts.identify i z)
    (x : T.obj (op (op i.1))) :
    ((Coeffs).obj A'.crystal).map k.op
      (((Coeffs).map g).app (op (A.charts.chart.obj (op i))) (A.eval i x)) =
      A'.eval i ((A.crystalHomEquiv A' g).app (op (op i.1)) x) :=
  (A.crystalCorrespondence A').choose_spec g i k hk x

end Restriction

section Horizontal
variable {H : GlobalCris.Situation.{u}} {L L' L'' : H.X.Modules}

/-- The horizontality condition of `horizontalHomEquiv`, on every affine
chart. The map on forms is the given module map tensored with the identity. -/
@[expose] def IsHorizontal (d : GlobalCris.ZariskiConnection (H := H) L)
    (d' : GlobalCris.ZariskiConnection (H := H) L') (b : L ⟶ L') : Prop :=
  ∀ (c : GlobalCris.Chart H) (z : c.sections L),
    let bU : c.sections L ⟶ c.sections L' := b.val.app (op c.U.1)
    bU.hom.rTensor (KaehlerDifferential c.A c.base.R) (d.nabla c z) = d'.nabla c (bU z)

/-- Horizontal maps are closed under composition. -/
theorem IsHorizontal.comp {d : GlobalCris.ZariskiConnection (H := H) L}
    {d' : GlobalCris.ZariskiConnection (H := H) L'}
    {d'' : GlobalCris.ZariskiConnection (H := H) L''}
    {b : L ⟶ L'} {b' : L' ⟶ L''} (hb : IsHorizontal d d' b) (hb' : IsHorizontal d' d'' b') :
    IsHorizontal d d'' (b ≫ b') := by
  intro c z
  let u : c.sections L ⟶ c.sections L' := b.val.app (op c.U.1)
  let v : c.sections L' ⟶ c.sections L'' := b'.val.app (op c.U.1)
  let Ω := KaehlerDifferential c.A c.base.R
  exact (LinearMap.rTensor_comp_apply Ω v.hom u.hom (d.nabla c z)).trans
    ((congrArg (v.hom.rTensor Ω) (hb c z)).trans (hb' c (u z)))

end Horizontal

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A completed morphism induces the specified
module map if both section evaluations on each self-embedded chart are
related by that map whenever the two restrictions agree on the quotient. -/
@[expose] def Induces (b : M ⟶ N) (f : T ⟶ T') : Prop :=
  ∀ (c : Emb) (i : Tower) (p : c.level 0 ⟶ A.charts.chart.obj (op i))
    (q : c.level 0 ⟶ A'.charts.chart.obj (op i)),
    (∀ z, p.ring (A.charts.identify i z) = q.ring (A'.charts.identify i z)) →
    ∀ x : T.obj (op (op i.1)),
      A'.assoc.value c (((Coeffs).obj A'.crystal).map q.op
        (A'.eval i (f.app (op (op i.1)) x))) =
      b.val.app (op c.U.1) (A.assoc.value c (((Coeffs).obj A.crystal).map p.op (A.eval i x)))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. For two identified Taylor fibres the
horizontal morphisms correspond to all maps of the completed diagrams. -/
def homEquiv : { b : M ⟶ N // IsHorizontal conn conn' b } ≃ (T ⟶ T') :=
  (horizontalHomEquiv A.assoc A'.assoc).trans (A.crystalHomEquiv A')

/-- Agreement with crystalline transport at every positive factorial order. -/
theorem homEquiv_eval (b : { b : M ⟶ N // IsHorizontal conn conn' b }) (i : Tower)
    (k : A'.charts.chart.obj (op i) ⟶ A.charts.chart.obj (op i))
    (hk : ∀ z, k.ring (A.charts.identify i z) = A'.charts.identify i z)
    (x : T.obj (op (op i.1))) :
    ((Coeffs).obj A'.crystal).map k.op
      (((Coeffs).map (horizontalHomEquiv A.assoc A'.assoc b)).app
        (op (A.charts.chart.obj (op i))) (A.eval i x)) =
      A'.eval i ((A.homEquiv A' b).app (op (op i.1)) x) :=
  A.crystalHomEquiv_eval A' _ i k hk x

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Restriction to the trivial thickening
recovers the given horizontal map on sections, for every pair of choices. -/
theorem homEquiv_induces (b : { b : M ⟶ N // IsHorizontal conn conn' b }) :
    A.Induces A' b.val (A.homEquiv A' b) := by
  intro c i p q hpq x
  obtain ⟨a, ha⟩ := A.charts.comparison_iso A'.charts A.compatible A'.compatible
  let k := a.hom.app (op i)
  have hp : p = q ≫ k := by
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := (A.charts.identify i).surjective y
    exact (hpq z).trans (congrArg q.ring (ha i z)).symm
  subst p
  let g := horizontalHomEquiv A.assoc A'.assoc b
  have h := (PresheafOfModules.naturality_apply ((Coeffs).map g) (q ≫ k).op (A.eval i x)).trans
    ((((Coeffs).obj A'.crystal).map_comp_apply k.op q.op _).trans
      (congrArg (((Coeffs).obj A'.crystal).map q.op) (A.homEquiv_eval A' b i k (ha i) x)))
  exact (congrArg (A'.assoc.value c) h.symm).trans
    ((horizontalHomEquiv_eq_iff A.assoc A'.assoc b g).mp rfl c _)

/-- Every completed morphism induces the horizontal map given by the
inverse equivalence, with the same formula on the trivial thickening. -/
theorem homEquiv_symm_induces (f : T ⟶ T') :
    A.Induces A' ((A.homEquiv A').symm f).val f := by
  have h := A.homEquiv_induces A' ((A.homEquiv A').symm f)
  rwa [Equiv.apply_symm_apply] at h

section Detection

/-- On the trivial thickening the images of all the completed sections
generate after scalar extension. This works for arbitrary module maps on X. -/
private theorem chart_ext (c : Emb) (i : Tower) (p : c.level 0 ⟶ A.charts.chart.obj (op i))
    {b b' : M ⟶ N}
    (h : ∀ x : T.obj (op (op i.1)),
      let y := A.assoc.value c (((Coeffs).obj A.crystal).map p.op (A.eval i x))
      b.val.app (op c.U.1) y = b'.val.app (op c.U.1) y) :
    ∀ z : c.sections M, b.val.app (op c.U.1) z = b'.val.app (op c.U.1) z := by
  let F := ModuleCat.restrictScalars.{u} (c.P.fiber 0).augmentation.toRingHom
  let X : ModuleCat.{u} (c.P.fiber 0).B := ((Coeffs).obj A.crystal).obj (op (c.level 0))
  let u : X ⟶ F.obj (c.sections M) :=
    ModuleCat.ofHom (R := (c.P.fiber 0).B) (X := X) (Y := F.obj (c.sections M)) {
      toFun := fun x => A.assoc.value c x
      map_add' := (A.assoc.value c).map_add
      map_smul' := fun r m => A.assoc.laws.scalar c r m }
  let t (v : M ⟶ N) : c.sections M ⟶ c.sections N := v.val.app (op c.U.1)
  have he : u ≫ F.map (t b) = u ≫ F.map (t b') := by
    apply cartesian_map_ext A.finite_crystal_coefficients p.op
    intro y
    obtain ⟨x, rfl⟩ := A.eval_surjective i y
    exact h x
  intro z
  obtain ⟨x, rfl⟩ := (A.assoc.value c).surjective z
  exact ConcreteCategory.congr_hom he x

/-- The section formula determines the map on X, without assuming either
candidate horizontal. Initiality gives a test over every self-embedded chart. -/
theorem induces_ext {b b' : M ⟶ N} {f : T ⟶ T'} (h : A.Induces A' b f)
    (h' : A.Induces A' b' f) : b = b' := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply TopCat.Presheaf.IsSheaf.section_ext (F := N.val.presheaf) N.isSheaf
  intro x hx
  let V : (Sp).S.scheme.affineOpens :=
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (B.ring ⧸ B.prism.I)))⟩
  obtain ⟨c, hc, hu, _, _⟩ := GlobalCris.framed_chart_within
    (GlobalCris.selfEmbedding Sp) V U.unop x hx (by trivial)
  refine ⟨c.U.1, hu, hc, ?_⟩
  have := A'.charts.initial A'.compatible
  let d := Classical.arbitrary (CostructuredArrow A'.charts.chart.op (op (c.level 0)))
  let i := d.left.unop.unop
  let q : c.level 0 ⟶ A'.charts.chart.obj (op i) := d.hom.unop
  obtain ⟨a, ha⟩ := A.charts.comparison_iso A'.charts A.compatible A'.compatible
  let p := q ≫ a.hom.app (op i)
  have hpq : ∀ z, p.ring (A.charts.identify i z) = q.ring (A'.charts.identify i z) :=
    fun z => congrArg q.ring (ha i z)
  have he := A.chart_ext c i p (b := b) (b' := b') fun y =>
    (h c i p q hpq y).symm.trans (h' c i p q hpq y)
  exact (PresheafOfModules.naturality_apply b.val (homOfLE hu).op z).symm.trans
    ((he _).trans (PresheafOfModules.naturality_apply b'.val (homOfLE hu).op z))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. An arbitrary sheaf map is the underlying
map of the inverse image of a completed morphism precisely when the section
formula holds. In particular the formula forces horizontality. -/
theorem homEquiv_symm_val_eq_iff (f : T ⟶ T') (b : M ⟶ N) :
    ((A.homEquiv A').symm f).val = b ↔ A.Induces A' b f := by
  have h := A.homEquiv_symm_induces A' f
  exact ⟨fun e => e ▸ h, A.induces_ext A' h⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The actual restriction formula
characterizes the completed morphism lifting a given horizontal map. -/
theorem homEquiv_eq_iff (b : { b : M ⟶ N // IsHorizontal conn conn' b }) (f : T ⟶ T') :
    A.homEquiv A' b = f ↔ A.Induces A' b.val f := by
  rw [← Equiv.eq_symm_apply, eq_comm, ← A.homEquiv_symm_val_eq_iff A']
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

/-- Any induced map commutes with both connections. -/
theorem isHorizontal_of_induces {b : M ⟶ N} {f : T ⟶ T'} (h : A.Induces A' b f) :
    IsHorizontal conn conn' b := by
  rw [← (A.homEquiv_symm_val_eq_iff A' f b).mpr h]
  exact ((A.homEquiv A').symm f).property

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A module map is horizontal exactly when
it admits a unique extension to the identified Taylor stratifications. -/
theorem isHorizontal_iff_existsUnique (b : M ⟶ N) :
    IsHorizontal conn conn' b ↔ ∃! f : T ⟶ T', A.Induces A' b f := by
  constructor
  · intro hb
    exact ⟨A.homEquiv A' ⟨b, hb⟩, A.homEquiv_induces A' ⟨b, hb⟩,
      fun f hf => ((A.homEquiv_eq_iff A' ⟨b, hb⟩ f).mpr hf).symm⟩
  · rintro ⟨f, hf, _⟩
    exact A.isHorizontal_of_induces A' hf

end Detection

section Functoriality

/-- For two identifications of one connection this recovers the section
test of `Sec4Lifts_TaylorUnique`. -/
theorem homEquiv_id_eq_iff (A₁ : TaylorIdentification D M conn T') (f : T ⟶ T') :
    A.homEquiv A₁ ⟨𝟙 M, fun _ _ => LinearMap.rTensor_id_apply ..⟩ = f ↔
      A.InducesIdentity A₁ f :=
  A.homEquiv_eq_iff A₁ _ f

/-- With a single identification the horizontal identity lifts to the identity. -/
theorem homEquiv_id :
    A.homEquiv A ⟨𝟙 M, fun _ _ => LinearMap.rTensor_id_apply ..⟩ = 𝟙 T :=
  (A.homEquiv_id_eq_iff A _).mpr A.inducesIdentity_id

/-- Restriction of the identity of a completed diagram is the identity on X. -/
theorem homEquiv_symm_id : ((A.homEquiv A).symm (𝟙 T)).val = 𝟙 M :=
  (A.homEquiv_symm_val_eq_iff A _ _).mpr A.inducesIdentity_id

variable {P : (specialFibreSituation B).X.Modules}
  {conn'' : GlobalCris.ZariskiConnection (H := specialFibreSituation B) P}
  {T'' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (A'' : TaylorIdentification D P conn'' T'')

/-- Composition respects the restriction formula for three independent
choices of charts. Use the comparison to supply a common middle lift. -/
theorem induces_comp {b : M ⟶ N} {b' : N ⟶ P} {f : T ⟶ T'} {g : T' ⟶ T''}
    (hf : A.Induces A' b f) (hg : A'.Induces A'' b' g) :
    A.Induces A'' (b ≫ b') (f ≫ g) := by
  intro c i p r hpr x
  obtain ⟨a, ha⟩ := A'.charts.comparison_iso A''.charts A'.compatible A''.compatible
  let q := r ≫ a.hom.app (op i)
  have hqr : ∀ z, q.ring (A'.charts.identify i z) = r.ring (A''.charts.identify i z) :=
    fun z => congrArg r.ring (ha i z)
  exact (hg c i q r hqr (f.app (op (op i.1)) x)).trans
    (congrArg (b'.val.app (op c.U.1)) (hf c i p q (fun z => (hpr z).trans (hqr z).symm) x))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The Hom equivalences preserve composition
of arbitrary horizontal morphisms, with all three identifications specified. -/
theorem homEquiv_comp (b : { b : M ⟶ N // IsHorizontal conn conn' b })
    (b' : { b' : N ⟶ P // IsHorizontal conn' conn'' b' }) :
    A.homEquiv A'' ⟨b.val ≫ b'.val, b.property.comp b'.property⟩ =
      A.homEquiv A' b ≫ A'.homEquiv A'' b' :=
  (A.homEquiv_eq_iff A'' _ _).mpr
    (A.induces_comp A' A'' (A.homEquiv_induces A' b) (A'.homEquiv_induces A'' b'))

/-- The horizontal map recovered from a composite of completed morphisms
is the composite of the recovered maps on X. -/
theorem homEquiv_symm_comp (f : T ⟶ T') (g : T' ⟶ T'') :
    ((A.homEquiv A'').symm (f ≫ g)).val =
      ((A.homEquiv A').symm f).val ≫ ((A'.homEquiv A'').symm g).val :=
  (A.homEquiv_symm_val_eq_iff A'' _ _).mpr
    (A.induces_comp A' A'' (A.homEquiv_symm_induces A' f) (A'.homEquiv_symm_induces A'' g))

end Functoriality

end TaylorIdentification
end Masullo.ADIV
