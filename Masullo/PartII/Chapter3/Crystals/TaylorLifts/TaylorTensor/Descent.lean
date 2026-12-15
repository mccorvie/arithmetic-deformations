module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Product
import Masullo.PartII.Chapter3.Crystals.SpecialFibre.Helpers
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Closed
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Connection

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Descent for the actual target category of finite cartesian completed
diagrams. In particular the tensor construction applies to every object
of that category. Transfer the universal-list trivializations to an
arbitrarily specified compatible system of factorial charts.
-/

public section
noncomputable section
namespace Masullo.ADIV.TaylorIdentification
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris FibreConnection
open scoped MonoidalCategory TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "Sp" => specialFibreSituation B
local notation "O" => crystallineRings (specialFibreSituation B)
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ

section Change
variable {C K L : Type*} [Category* C] [Category* K] [Category* L] {V W : K ⥤ C} {Y : C}

private def changeArrows (e : V ⟶ W) (Y : C) :
    CostructuredArrow W Y ⥤ CostructuredArrow V Y where
  obj i := CostructuredArrow.mk (e.app i.left ≫ i.hom)
  map {i j} p := CostructuredArrow.homMk p.left (by
    change V.map p.left ≫ e.app j.left ≫ j.hom = e.app i.left ≫ i.hom
    rw [← Category.assoc, e.naturality, Category.assoc, CostructuredArrow.w p])
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl

private theorem trivialize (e : V ≅ W)
    (h : ∀ (F : CostructuredArrow W Y ⥤ L)
      [∀ {i j} (p : i ⟶ j), IsIso (F.map p)],
      ∃ (M : L) (a : ∀ i, F.obj i ≅ M), ∀ {i j} (p : i ⟶ j), F.map p ≫ (a j).hom = (a i).hom)
    (F : CostructuredArrow V Y ⥤ L) [∀ {i j} (p : i ⟶ j), IsIso (F.map p)] :
    ∃ (M : L) (a : ∀ i, F.obj i ≅ M), ∀ {i j} (p : i ⟶ j), F.map p ≫ (a j).hom = (a i).hom := by
  let g := changeArrows e.hom Y
  let f := changeArrows e.inv Y
  let u : 𝟭 _ ≅ f ⋙ g := NatIso.ofComponents (fun i => CostructuredArrow.isoMk (Iso.refl _) (by
    change V.map (𝟙 i.left) ≫ e.hom.app i.left ≫ e.inv.app i.left ≫ i.hom = i.hom
    rw [V.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]))
    (fun p => CostructuredArrow.hom_ext _ _
      ((Category.comp_id p.left).trans (Category.id_comp p.left).symm))
  have : ∀ {i j} (p : i ⟶ j), IsIso ((g ⋙ F).map p) := fun _ => by
    rw [Functor.comp_map]
    infer_instance
  obtain ⟨M, a, ha⟩ := h (g ⋙ F)
  refine ⟨M, fun i => F.mapIso (u.app i) ≪≫ a (f.obj i), fun {i j} p => ?_⟩
  have hn : p ≫ u.hom.app j = u.hom.app i ≫ g.map (f.map p) := u.hom.naturality p
  change F.map p ≫ F.map (u.hom.app j) ≫ (a (f.obj j)).hom =
    F.map (u.hom.app i) ≫ (a (f.obj i)).hom
  rw [← Category.assoc, ← F.map_comp, hn, F.map_comp, Category.assoc]
  exact congrArg (F.map (u.hom.app i) ≫ ·) (ha (f.map p))

end Change

section Presentations
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i))
  (SimplexCategory.len (Prod.snd (Prod.fst i)))

-- The quotient and substitution calculation from Sec4Coefficients_Reduction.
/-- The map from the discrete PD envelope to a specified factorial chart. -/
private def quotientMap (V : FactorialCharts B) (i : Tower) :
    (Env i).object →+* (V.chart.obj (op i)).D.B :=
  (V.identify i).toRingHom.comp (Ideal.Quotient.mk
    ((pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val))

private theorem quotientMap_proj (V : FactorialCharts B) (i : Tower) (x : (Env i).object) :
    V.identify i (RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)
      ((pdSystem (Env i).object.dividedPowers).of x)) = quotientMap V i x := by
  rw [RelativeDiagonal.pdProjection_def]
  rfl

private theorem quotientMap_natural (V : FactorialCharts B) (hV : V.Compatible)
    {i j : Tower} (t : i ⟶ j) (x : (Env i).object) :
    (V.chart.map t.op).ring (quotientMap V i x) = quotientMap V j
      ((DiagonalChart.pdMap_exists (leOfHom t.1.1) t.1.2).exists.choose x) := by
  obtain ⟨_, _, _, _, _, hn⟩ := V.compatible_iff.mp hV
  have h := RingHom.congr_fun (hn t) ((pdSystem (Env i).object.dividedPowers).of x)
  rw [← quotientMap_proj, ← quotientMap_proj]
  rw [RelativeDiagonal.pdProjection_def, RelativeDiagonal.pdProjection_def] at h ⊢
  exact h

private theorem presents (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ P : FibreConnection.Presentation B, P.V = V.chart := by
  obtain ⟨hd, ht, hu, hb, hx, _⟩ := V.compatible_iff.mp hV
  have h (i : Tower) : (Env i).object.dividedPowers.IsDPMorphism
      (V.chart.obj (op i)).D.B.dividedPowers (quotientMap V i) :=
    (hd i).comp _ (RelativeDiagonal.factorialPDBase_powers i.1.1 i.1.2 (OrderDual.ofDual i.2))
  refine ⟨⟨V.chart, fun i => .mk' (h i), ht, fun i =>
    (V.identify i).surjective.comp Ideal.Quotient.mk_surjective, ?_, hb, hu, hx, ?_⟩, rfl⟩
  · intro i
    refine Eq.trans ?_ (Ideal.mk_ker (I := (pdSystem (Env i).object.dividedPowers).level
      (OrderDual.ofDual i.2).val))
    ext x
    exact (map_eq_zero_iff _ (V.identify i).injective)
  · intro i j t g x
    exact (quotientMap_natural V hV t _).trans (congrArg (quotientMap V j)
      ((RingHom.congr_fun (DiagonalChart.pdMap_exists g t.1.2).exists.choose_spec.2
        (MvPolynomial.X x)).trans
          (congrArg (Env j).algebraMap.toRingHom (MvPolynomial.rename_X _ _))))

private theorem arrows (P Q : FibreConnection.Presentation B) :
    ∃ f : Q.V ⟶ P.V, ∀ i x, (f.app (op i)).ring ((P.π i).toRingHom x) = (Q.π i).toRingHom x := by
  choose f hf using fun i : Tower => P.factor (i := i) (T := Q.V.obj (op i))
    ⟨Q.π i, Q.closed i, Q.base i, Q.coord i⟩ (Q.ker i).ge
  refine ⟨⟨fun j => f j.unop, ?_⟩, fun i => RingHom.congr_fun (hf i)⟩
  intro i j t
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := P.surj j.unop z
  exact (congrArg (Q.V.map t).ring (RingHom.congr_fun (hf j.unop) x)).trans
    ((RingHom.congr_fun (Q.natural t.unop) x).trans ((RingHom.congr_fun (hf i.unop) _).symm.trans
      (congrArg (f i.unop).ring (RingHom.congr_fun (P.natural t.unop) x).symm)))

private theorem comparison (P Q : FibreConnection.Presentation B) : Nonempty (P.V ≅ Q.V) := by
  obtain ⟨f, hf⟩ := arrows Q P
  obtain ⟨g, hg⟩ := arrows P Q
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext j
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := P.surj j.unop z
    exact (congrArg (f.app j).ring (hg j.unop x)).trans (hf j.unop x)
  · apply NatTrans.ext
    funext j
    apply GlobalCris.Hom.ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Q.surj j.unop z
    exact (congrArg (g.app j).ring (hf j.unop x)).trans (hg j.unop x)

end Presentations
section Descent

private theorem descent (V : FactorialCharts B) (hV : V.Compatible)
    {L : PresheafOfModulesOfCommRing.{u} (V.chart.op ⋙ O)}
    (hL : FiniteCartesian (V.chart.op ⋙ O) L) :
    ∃ E : GlobalCris.Crystal (Sp), FiniteCrystal E ∧ Nonempty (L ≅ factorialCoefficients V E) := by
  obtain ⟨W, π, hπ, ht, _, ht'⟩ := SpecialFibre.presentation B
  let P : FibreConnection.Presentation B :=
    ⟨W, π, fun i => (hπ i).1, fun i => (hπ i).2.1, fun i => (hπ i).2.2.1,
      fun i => (hπ i).2.2.2.1, fun i => (hπ i).2.2.2.2.choose,
      fun i => (hπ i).2.2.2.2.choose_spec, ht⟩
  obtain ⟨Q, hQ⟩ := presents V hV
  obtain ⟨e⟩ := comparison P Q
  have := V.initial hV
  let a : V.chart.op ≅ W.op := NatIso.op (e ≪≫ eqToIso hQ)
  obtain ⟨M, hM, ⟨v⟩⟩ := ChartDescent.extend_of_trivial V.chart (O) hL
    (fun Y F _ => trivialize a (Y := Y) (fun G hg => @ht' Y.unop _ _ G hg) F)
  obtain ⟨E, rfl⟩ := realize M hM
  exact ⟨E, fun Y => hM.1 (op Y), ⟨v.symm⟩⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Every finite cartesian diagram on the
completed PD charts is realized by a finite projective module on the affine
basis with integrable PD quasi-nilpotent connection. The specified factorial
presentations can be used for the identification itself. -/
theorem ofFiniteCartesian {T : PresheafOfModulesOfCommRing.{u} R} (hT : FiniteCartesian R T)
    (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ (M : (Sp).X.Modules) (d : ZariskiConnection (H := Sp) M) (A : TaylorIdentification D M d T),
      A.charts = V ∧ M.IsQuasicoherent ∧ Integrable d ∧ QuasiNilpotent M d ∧
      ∀ c : Chart Sp, Module.Finite c.base.R (c.sections M) ∧
        Module.Projective c.base.R (c.sections M) := by
  obtain ⟨E, hf, ⟨e⟩⟩ := descent V hV ((factorialTower D V hV).finiteCartesian hT)
  have : IsAffine (Sp).S.scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (B.ring ⧸ B.prism.I))))
  obtain ⟨M, hM, ⟨s⟩⟩ := closedSections_exists E
  obtain ⟨u⟩ := s.glue
  exact ⟨M, u.conn, ⟨hT, E, u.association, V, hV, e⟩, rfl, hM, u.properties.1,
    u.properties.2, s.finite hf⟩

end Descent
end Masullo.ADIV.TaylorIdentification
