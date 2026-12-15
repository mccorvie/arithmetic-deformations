module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Diagram
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction
import Masullo.PartII.Chapter3.Crystals.SpecialFibre.Helpers_Imports
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-!
# Contraction of factorial charts over each open

ADIV v1, Corollary 4.1.5, p. 21. We adapt the lift lists of
Sec4SpecialFibre_Helpers to an arbitrary compatible factorial diagram.
Here an evaluation is required to lie over the specified open. The five
comparison arrows are natural transformations of endofunctors, including
the simultaneous maps of precision, generators and simplices.
-/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory Crystalline Opposite ChartDescent FibreConnection
open scoped AlgebraicGeometry Pointwise
attribute [local instance] CrystalSpace.smooth
universe u
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i))
  (SimplexCategory.len (Prod.snd (Prod.fst i)))

/-- Projection to the closed open, retaining the factorial order. -/
@[expose] public def factorialProjection (B : CrystalSpace.{u}) :
    (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ ⥤ B.scheme.Opensᵒᵖ :=
  CategoryTheory.Prod.fst (DiagonalChart B.toBase × SimplexCategory) ℕ+ᵒᵈ ⋙ chartProjection B.toBase

/-- The factorial chart as a test object for crystalline sections. -/
@[expose] public def factorialTest (V : FactorialCharts B) :
    Tower ⥤ (GlobalCris.Object Sp)ᵒᵖ := opOp _ ⋙ V.chart.op

namespace ChartLists
section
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

private theorem present (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ P : Presentation B, P.V = V.chart := by
  obtain ⟨hd, htop, hu, hb, hx, _⟩ := V.compatible_iff.mp hV
  have hp (i : Tower) : (Env i).object.dividedPowers.IsDPMorphism
      (V.chart.obj (op i)).D.B.dividedPowers (quotientMap V i) :=
    (hd i).comp _ (RelativeDiagonal.factorialPDBase_powers _ _ _)
  refine ⟨⟨V.chart, fun i => .mk' (hp i), htop, fun i =>
    (V.identify i).surjective.comp Ideal.Quotient.mk_surjective, ?_, hb, hu, hx, ?_⟩, rfl⟩
  · intro i
    refine Eq.trans ?_ (Ideal.mk_ker (I := (pdSystem (Env i).object.dividedPowers).level
      (OrderDual.ofDual i.2).val))
    ext x
    exact (V.identify i).map_eq_zero_iff
  · intro i j t h x
    refine (quotientMap_natural V hV t _).trans (congrArg (quotientMap V j) ?_)
    exact (RingHom.congr_fun (DiagonalChart.pdMap_exists h t.1.2).exists.choose_spec.2
      (MvPolynomial.X x)).trans (congrArg (Env j).algebraMap.toRingHom (MvPolynomial.rename_X _ _))

end

section
private theorem scalar_surj (U : (Spec (CommRingCat.of (A₀))).Opens) (h : U = ⊤) :
    Function.Surjective (openScalars (G := B.prism) (𝟙 _) U) := by
  subst U
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp, show homOfLE (le_top : (⊤ : (Spec
    (CommRingCat.of (A₀))).Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective

/-- Pulling base sections back along the structural map recovers the original scalars. -/
private theorem base_open (c : GlobalCris.Chart Sp) (z : A₀) :
    algebraMap c.A c.base.R (openScalars (𝟙 _) c.V.1 z) = openScalars B.toBase c.U.1 z := by
  have h := DividedPowerScheme.appLE_comp_specSectionHom B.scheme (botDPRing (A₀))
    (Sp).f c.V.1 c.U.1 c.over
  have hf : (Sp).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  have h' : (algebraMap c.A c.base.R).comp (DividedPowerScheme.specSectionHom
      (botDPRing (A₀)) c.V.1) = openScalars B.toBase c.U.1 := by
    refine h.trans ?_
    rw [hf]
    rfl
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  exact RingHom.congr_fun h' z

private theorem restrict_scalars {U V : B.scheme.Opens} (h : V ≤ U) :
    (B.scheme.presheaf.map (homOfLE h).op).hom.comp (openScalars B.toBase U) =
      openScalars B.toBase V := by
  have he : ((Scheme.ΓSpecIso _).inv ≫ B.toBase.appTop ≫
      B.scheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫
      B.scheme.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso _).inv ≫ B.toBase.appTop ≫
      B.scheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  exact congrArg CommRingCat.Hom.hom he

/-- A list with values on a possibly smaller closed open. -/
private structure Values (i : Tower) (T : GlobalCris.Object Sp) where
  k : (Env i).object ⟶ T.D.B
  closed : T.chart.U.1 ≤ i.1.1.U
  base : ∀ z : A₀, k.toRingHom ((Env i).structureMap.toRingHom z) =
    algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)
  coord : ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
    T.D.augmentation (k.toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X x))) =
      B.scheme.presheaf.map (homOfLE closed).op x.2.val

private def list (P : Presentation B) (i : Tower) :
    Values i (P.V.obj (op i)) := ⟨P.π i, (P.closed i).le, P.base i, P.coord i⟩

private theorem Values.aug {i : Tower} {T : GlobalCris.Object Sp} (L : Values i T)
    (ε : (Env i).object →+* Γ(B.scheme, i.1.1.U))
    (hk : RingHom.ker ε = (Env i).object.ideal)
    (hp : ε.comp (Env i).algebraMap.toRingHom =
      MvPolynomial.eval₂Hom (openScalars B.toBase i.1.1.U) (fun v => v.2.val)) :
    T.D.augmentation.toRingHom.comp L.k.toRingHom =
      (B.scheme.presheaf.map (homOfLE L.closed).op).hom.comp ε := by
  apply FactorialCharts.augmentation_ext (Env i)
  · exact fun _ hx => T.D.ker_eq.ge (L.k.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hx))
  · exact fun _ hx => RingHom.mem_ker.mpr ((congrArg (B.scheme.presheaf.map
      (homOfLE L.closed).op).hom (RingHom.mem_ker.mp (hk.ge hx))).trans (map_zero _))
  · let r := (B.scheme.presheaf.map (homOfLE L.closed).op).hom
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz := (congrArg T.D.augmentation (L.base z)).trans
        ((T.D.augmentation.commutes _).trans (base_open T.chart z))
      rw [← (Env i).algebraMap_comp] at hz
      exact hz.trans ((RingHom.congr_fun (restrict_scalars (B := B) L.closed) z).symm.trans (congrArg r
        ((RingHom.congr_fun hp (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _))).symm)
    · intro v
      exact (L.coord v).trans (congrArg r
        ((RingHom.congr_fun hp (MvPolynomial.X v)).trans (MvPolynomial.eval₂Hom_X' _ _ _))).symm

private theorem ideal (P : Presentation B) (i : Tower) :
    (P.V.obj (op i)).D.B.ideal = (Env i).object.ideal.map (P.π i).toRingHom := by
  obtain ⟨ε, _, hk, hp⟩ := i.1.1.pdEnvelope_residue i.1.2.len
  have h := (list P i).aug ε hk hp
  let r := B.scheme.presheaf.map (eqToHom (P.closed i)).op
  have hr : Function.Injective r.hom :=
    (B.scheme.presheaf.mapIso (eqToIso (P.closed i)).op).commRingCatIsoToRingEquiv.injective
  refine le_antisymm ?_ (P.π i).isDPMorphism.ideal_comp
  intro b hb
  obtain ⟨x, rfl⟩ := P.surj i b
  have hx : ε x = 0 := hr (((RingHom.congr_fun h x).symm.trans
    (RingHom.mem_ker.mp ((P.V.obj (op i)).D.ker_eq.ge hb))).trans (map_zero r.hom).symm)
  exact Ideal.mem_map_of_mem _ (hk.le (RingHom.mem_ker.mpr hx))

/-- Factor a bounded list through the quotient diagram. -/
private theorem factor (P : Presentation B) {i : Tower} {T : GlobalCris.Object Sp}
    (L : Values i T)
    (hl : (pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val ≤
      RingHom.ker L.k.toRingHom) :
    ∃ f : T ⟶ P.V.obj (op i), f.ring.comp (P.π i).toRingHom = L.k.toRingHom := by
  let q := (P.π i).toRingHom.liftOfSurjective (P.surj i)
    ⟨L.k.toRingHom, (P.ker i).le.trans hl⟩
  have hq : q.comp (P.π i).toRingHom = L.k.toRingHom :=
    RingHom.liftOfSurjective_comp _ _ _
  have h : T.chart.U.1 ≤ (P.V.obj (op i)).chart.U.1 := L.closed.trans (P.closed i).ge
  have hv : T.chart.V.1 ≤ (P.V.obj (op i)).chart.V.1 := le_top.trans (P.top i).ge
  refine ⟨⟨hv, h, q, DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ (ideal P i)
    (P.π i).isDPMorphism (hq.symm ▸ L.k.isDPMorphism), ?_, ?_⟩, hq⟩
  · intro a
    obtain ⟨z, rfl⟩ := scalar_surj (B := B) _ (P.top i) a
    exact (congrArg q (P.base i z).symm).trans ((RingHom.congr_fun hq _).trans
      ((L.base z).trans (congrArg (algebraMap T.chart.A T.D.B)
        (scalar_res (G := B.prism) hv z).symm)))
  · intro b
    obtain ⟨x, rfl⟩ := P.surj i b
    obtain ⟨ε, _, hk, hp⟩ := i.1.1.pdEnvelope_residue i.1.2.len
    have he := RingHom.congr_fun ((list P i).aug ε hk hp) x
    exact (congrArg T.D.augmentation (RingHom.congr_fun hq x)).trans
      ((RingHom.congr_fun (L.aug ε hk hp) x).trans
        ((ConcreteCategory.congr_hom (B.scheme.presheaf.map_comp
          (eqToHom (P.closed i)).op (homOfLE h).op) (ε x)).trans
          (congrArg (B.scheme.presheaf.map (homOfLE h).op) he.symm)))

private def coord (P : Presentation B) (i : Tower) (k : Fin (i.1.2.len+1)) (v : i.1.1.V) :=
  (P.π i).toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X (k,v)))

private theorem ext (P : Presentation B) (i : Tower) {T : GlobalCris.Object Sp} {g h : T ⟶ P.V.obj (op i)}
    (w : ∀ k v, g.ring (coord P i k v) = h.ring (coord P i k v)) : g = h := by
  let f := P.π i ≫ (DividedPowers.DPMorphism.mk' g.pd : (P.V.obj (op i)).D.B ⟶ T.D.B)
  let f' := P.π i ≫ (DividedPowers.DPMorphism.mk' h.pd : (P.V.obj (op i)).D.B ⟶ T.D.B)
  have hb : f.toRingHom.comp (Env i).structureMap.toRingHom =
      f'.toRingHom.comp (Env i).structureMap.toRingHom := by
    apply RingHom.ext
    intro z
    have e := P.base i z
    exact (congrArg g.ring e).trans ((g.base_comm _).trans
      ((h.base_comm _).symm.trans (congrArg h.ring e).symm))
  have he : f = f' := by
    apply envelopeHom_ext (Env i) T.D.B
    · exact DividedPowers.DPMorphism.ext (funext fun x => RingHom.congr_fun hb x)
    · apply MvPolynomial.ringHom_ext
      · rw [← (Env i).algebraMap_comp] at hb
        exact fun z => RingHom.congr_fun hb z
      · exact fun x => w x.1 x.2
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := P.surj i x
  exact congrArg (fun l => l.toRingHom y) he

private theorem lift (P : Presentation B) (i : Tower) (T : GlobalCris.Object Sp) (h : T.chart.U.1 ≤ i.1.1.U)
    (ht : (pdSystem T.D.B.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥)
    (x : Fin (i.1.2.len+1) → i.1.1.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val) :
    ∃ g : T ⟶ P.V.obj (op i), ∀ k v, g.ring (coord P i k v) = x k v := by
  let a := (algebraMap T.chart.A T.D.B).comp (openScalars (G := B.prism) (𝟙 _) T.chart.V.1)
  let b : MvPolynomial (Fin (i.1.2.len+1) × i.1.1.V) (A₀) →+* T.D.B :=
    MvPolynomial.eval₂Hom a (fun v => x v.1 v.2)
  let ε := MvPolynomial.eval₂Hom (openScalars B.toBase i.1.1.U)
    (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val)
  let r := (B.scheme.presheaf.map (homOfLE h).op).hom
  have he : T.D.augmentation.toRingHom.comp b = r.comp ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (T.D.augmentation.commutes (openScalars (G := B.prism) (𝟙 _) T.chart.V.1 z)).trans
        ((base_open T.chart z).trans
          ((RingHom.congr_fun (restrict_scalars (B := B) h) z).symm.trans
            (congrArg r (MvPolynomial.eval₂Hom_C (openScalars B.toBase i.1.1.U)
              (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val) z)).symm))
    · intro v
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact (hx v.1 v.2).trans (congrArg r (MvPolynomial.eval₂Hom_X'
        (openScalars B.toBase i.1.1.U) (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val) v)).symm
  have hK : (RingHom.ker ε).map b ≤ T.D.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← T.D.ker_eq]
    intro z hz
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he z).trans
      ((congrArg r (RingHom.mem_ker.mp hz)).trans (map_zero r)))
  obtain ⟨k, hk, hd⟩ := AffineCharts.envelope_exists (Env i) T.D.B b hK
    (AffineCharts.isDPMorphism_bot _ _)
  have hv (v : Fin (i.1.2.len+1) × i.1.1.V) :
      k ((Env i).algebraMap.toRingHom (MvPolynomial.X v)) = x v.1 v.2 :=
    (RingHom.congr_fun hk _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have hb (z : A₀) : k ((Env i).structureMap.toRingHom z) = a z := by
    rw [← (Env i).algebraMap_comp]
    exact (RingHom.congr_fun hk _).trans (MvPolynomial.eval₂Hom_C _ _ _)
  let L : Values i T := ⟨.mk' hd, h, hb, fun v =>
    (congrArg T.D.augmentation (hv v)).trans (hx _ _)⟩
  obtain ⟨q, hq⟩ := factor P L (fun y hy =>
    RingHom.mem_ker.mpr (Ideal.mem_bot.mp (ht ▸ pd_le hd _ hy)))
  exact ⟨q, fun k v => (RingHom.congr_fun hq _).trans (hv (k,v))⟩

end

section
private def res {C E : DiagonalChart B.toBase} (h : C.Refines E) (v : C.V) : E.V :=
  ⟨B.scheme.presheaf.map (homOfLE h.subset).op v.val, h.members _ v.property⟩

private theorem res_id {C : DiagonalChart B.toBase} (v : C.V) :
    res C.refines_refl v = v :=
  Subtype.ext (ConcreteCategory.congr_hom (B.scheme.presheaf.map_id (op C.U)) v.val)

variable {P : FibreConnection.Presentation B} {W : B.scheme.Opensᵒᵖ}
    {T : GlobalCris.Object (specialFibreSituation B)}
local notation "F" => StructuredArrow.proj W (factorialProjection B) ⋙ opOp _ ⋙ P.V.op
local notation "I" => CostructuredArrow (F) (op T)
local notation "idx" s:max => StructuredArrow.right (CostructuredArrow.left s)

private theorem sub (s : I) : T.chart.U.1 ≤ (idx s).1.1.U :=
  s.hom.unop.openLE.trans (P.closed _).le

private theorem inside (s : I) : (idx s).1.1.U ≤ W.unop := leOfHom s.left.hom.unop

private def val (s : I) (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) : T.D.B :=
  s.hom.unop.ring (coord P (idx s) k v)

private theorem val_over (s : I) (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) :
    T.D.augmentation (val s k v) =
      B.scheme.presheaf.map (homOfLE (sub s)).op v.val :=
  (s.hom.unop.aug_comm _).trans ((congrArg (B.scheme.presheaf.map (homOfLE s.hom.unop.openLE).op)
    (P.coord _ (k,v))).trans (ConcreteCategory.congr_hom (B.scheme.presheaf.map_comp
      (eqToHom (P.closed _)).op (homOfLE s.hom.unop.openLE).op) v.val).symm)

private def step (s t : I) (h : (idx s).1.1.Refines (idx t).1.1)
    (θ : (idx s).1.2 ⟶ (idx t).1.2)
    (hr : OrderDual.ofDual (idx t).2 ≤ OrderDual.ofDual (idx s).2)
    (hx : ∀ k v, val t (θ.toOrderHom k) (res h v) = val s k v) : s ⟶ t :=
  let p : (idx s) ⟶ (idx t) := ((homOfLE h, θ), homOfLE hr)
  CostructuredArrow.homMk (StructuredArrow.homMk p (Subsingleton.elim _ _)) (by
    apply Quiver.Hom.unop_inj
    refine ext P (idx s) (fun k v => ?_)
    exact (congrArg t.hom.unop.ring (P.subst p (k,v))).trans (hx k v))

private theorem step_val {s t : I} (p : s ⟶ t)
    (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) :
    val t (p.left.right.1.2.toOrderHom k) (res (leOfHom p.left.right.1.1) v) =
      val s k v :=
  (congrArg t.hom.unop.ring (P.subst p.left.right (k,v))).symm.trans
    (congrArg (fun g => g.unop.ring (coord P (idx s) k v)) (CostructuredArrow.w p))

private theorem arrow_ext {s t : I} {p q : s ⟶ t}
    (h : p.left.right.1.2 = q.left.right.1.2) : p = q := by
  apply CostructuredArrow.hom_ext
  apply StructuredArrow.hom_ext
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _) h) (Subsingleton.elim _ _)

private def level (T : GlobalCris.Object Sp) : ℕ+ := T.factorial_bound.choose

private def make (P : Presentation B) (T : GlobalCris.Object Sp) (C : DiagonalChart B.toBase)
    (hw : C.U ≤ W.unop) (h : T.chart.U.1 ≤ C.U)
    (a : SimplexCategory) (r : ℕ+) (hr : level T ≤ r) (x : Fin (a.len+1) → C.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val) :
    CostructuredArrow (StructuredArrow.proj W (factorialProjection B) ⋙ opOp _ ⋙ P.V.op) (op T) :=
  let i : Tower := ((C, a), OrderDual.toDual r)
  have ht : (pdSystem T.D.B.dividedPowers).level r.val = ⊥ :=
    le_bot_iff.mp (((pdSystem T.D.B.dividedPowers).anti
      (show (level T).val ≤ r.val from hr)).trans T.factorial_bound.choose_spec.le)
  CostructuredArrow.mk (Y := StructuredArrow.mk (Y := i) (homOfLE hw).op)
    (lift P i T h ht x hx).choose.op

private theorem make_val (P : Presentation B) (T : GlobalCris.Object Sp) (C : DiagonalChart B.toBase)
    (hw : C.U ≤ W.unop) (h : T.chart.U.1 ≤ C.U) (a : SimplexCategory) (r : ℕ+) (hr : level T ≤ r)
    (x : Fin (a.len+1) → C.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val)
    (k : Fin (a.len+1)) (v : C.V) :
    val (make (W := W) P T C hw h a r hr x hx) k v = x k v := by
  have ht : (pdSystem T.D.B.dividedPowers).level r.val = ⊥ :=
    le_bot_iff.mp (((pdSystem T.D.B.dividedPowers).anti
      (show (level T).val ≤ r.val from hr)).trans T.factorial_bound.choose_spec.le)
  exact (lift P ((C,a), OrderDual.toDual r) T h ht x hx).choose_spec k v

private def skip (a : SimplexCategory) : a ⟶ .mk (a.len+1) :=
  SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

private def prepend {a b : SimplexCategory} (θ : a ⟶ b) :
    SimplexCategory.mk (a.len+1) ⟶ .mk (b.len+1) :=
  SimplexCategory.mkHom ⟨Fin.cons 0 (fun i => (θ.toOrderHom i).succ), by
    intro i j hij
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_le.mpr (Fin.succ_pos i)) hij)
      | succ j =>
        simp only [Fin.cons_succ]
        exact Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))⟩

/-- Restrict the generators to the test open and adjoin them to its chosen presentation. -/
private theorem enlargement (E C : DiagonalChart B.toBase) (h : E.U ≤ C.U) :
    ∃ G : DiagonalChart B.toBase, G.U = E.U ∧ E.Refines G ∧ C.Refines G ∧
      ∀ L : DiagonalChart B.toBase, E.Refines L → C.Refines L → G.Refines L := by
  classical
  let f : Γ(B.scheme, C.U) → Γ(B.scheme, E.U) := B.scheme.presheaf.map (homOfLE h).op
  let V := E.V ∪ C.V.image f
  let j : E.V → V := fun i => ⟨i.val, Finset.mem_union_left _ i.property⟩
  have hv : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars B.toBase E.U) (Subtype.val : V → Γ(B.scheme, E.U))) := by
    intro z
    obtain ⟨p, hp⟩ := E.generates z
    refine ⟨MvPolynomial.rename j p, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hp
  refine ⟨⟨E.U, E.affine, V, hv⟩, rfl, ⟨le_rfl, ?_⟩, ⟨h, ?_⟩, ?_⟩
  · intro v hv
    exact (congrArg (fun w => w ∈ V)
      (ConcreteCategory.congr_hom (B.scheme.presheaf.map_id (op E.U)) v)).mpr
        (Finset.mem_union_left _ hv)
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem f hv)
  · intro L e c
    refine ⟨e.subset, fun v hv => ?_⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · exact e.members _ hv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (congrArg (fun z => z ∈ L.V) (ConcreteCategory.congr_hom
        (B.scheme.presheaf.map_comp (homOfLE h).op (homOfLE e.subset).op) w)).mp
          (c.members _ hw)

private def baseChart (T : GlobalCris.Object Sp) : DiagonalChart B.toBase :=
  (diagonalChart_exists (f := B.toBase) B.normalization T.chart.U.1 T.chart.U.2).choose

private theorem base_eq (T : GlobalCris.Object Sp) : (baseChart T).U = T.chart.U.1 :=
  (diagonalChart_exists (f := B.toBase) B.normalization T.chart.U.1 T.chart.U.2).choose_spec

private theorem enlarged (s : I) :
    ∃ G : DiagonalChart B.toBase, G.U = (baseChart T).U ∧
      (baseChart T).Refines G ∧ (idx s).1.1.Refines G ∧
      ∀ L : DiagonalChart B.toBase, (baseChart T).Refines L → (idx s).1.1.Refines L →
        G.Refines L :=
  enlargement (baseChart T) (idx s).1.1 ((base_eq T).le.trans (sub s))

/-- Choose the lift from the restricted section alone. This choice still
commutes with refinements that identify two generators. -/
private def reference (T : GlobalCris.Object Sp) {C : DiagonalChart B.toBase}
    (h : T.chart.U.1 ≤ C.U) (v : C.V) : T.D.B :=
  (T.D.surjective (B.scheme.presheaf.map (homOfLE h).op v.val)).choose

private theorem reference_over (T : GlobalCris.Object Sp) {C : DiagonalChart B.toBase}
    (h : T.chart.U.1 ≤ C.U) (v : C.V) :
    T.D.augmentation (reference T h v) = B.scheme.presheaf.map (homOfLE h).op v.val :=
  (T.D.surjective (B.scheme.presheaf.map (homOfLE h).op v.val)).choose_spec

private theorem reference_res {C E : DiagonalChart B.toBase} (h : C.Refines E)
    (e : T.chart.U.1 ≤ E.U) (v : C.V) :
    reference T e (res h v) = reference T (e.trans h.subset) v :=
  congrArg (fun z => (T.D.surjective z).choose)
    (ConcreteCategory.congr_hom (B.scheme.presheaf.map_comp (homOfLE h.subset).op
      (homOfLE e).op) v.val).symm

private def vertex (P : Presentation B) (T : GlobalCris.Object Sp) (C : DiagonalChart B.toBase)
    (hw : C.U ≤ W.unop) (h : T.chart.U.1 ≤ C.U) (n : ℕ+) (hn : level T ≤ n) :
    CostructuredArrow (StructuredArrow.proj W (factorialProjection B) ⋙ opOp _ ⋙ P.V.op) (op T) :=
  make (W := W) P T C hw h (.mk 0) n hn (fun _ => reference T h) (fun _ => reference_over T h)

private def vertexMap {C E : DiagonalChart B.toBase} (h : C.Refines E)
    {cw : C.U ≤ W.unop} {ew : E.U ≤ W.unop}
    {c : T.chart.U.1 ≤ C.U} {e : T.chart.U.1 ≤ E.U}
    {n m : ℕ+} {hn : level T ≤ n} {hm : level T ≤ m} (hle : m ≤ n) :
    vertex (W := W) P T C cw c n hn ⟶ vertex (W := W) P T E ew e m hm :=
  step _ _ h (𝟙 _) hle (fun k v =>
    (make_val (W := W) P T E ew e (.mk 0) m hm (fun _ => reference T e) (fun _ => reference_over T e)
      k (res h v)).trans ((reference_res h e v).trans
        (make_val (W := W) P T C cw c (.mk 0) n hn (fun _ => reference T c) (fun _ => reference_over T c)
          k v).symm))

private def orderOfTest (s : I) := max (level T) (OrderDual.ofDual (idx s).2)

private def raised (s : I) : I :=
  make (W := W) P T (idx s).1.1 (inside s) (sub s) (idx s).1.2 (orderOfTest s) (le_max_left _ _)
    (val s) (val_over s)

private theorem raised_val (s : I) (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) :
    val (raised s) k v = val s k v :=
  make_val (W := W) P T (idx s).1.1 (inside s) (sub s) (idx s).1.2 (orderOfTest s) (le_max_left _ _)
    (val s) (val_over s) k v

private def longer (s : I) (k : Fin ((idx s).1.2.len+2)) : (idx s).1.1.V → T.D.B :=
  Fin.cons (α := fun _ => (idx s).1.1.V → T.D.B)
    (reference T (C := (idx s).1.1) (sub s)) (val s) k

private theorem longer_over (s : I) (k : Fin ((idx s).1.2.len+2)) (v : (idx s).1.1.V) :
    T.D.augmentation (longer s k v) = B.scheme.presheaf.map (homOfLE (sub s)).op v.val := by
  cases k using Fin.cases with
  | zero => exact reference_over T (C := (idx s).1.1) (sub s) v
  | succ k => exact val_over s k v

private def both (s : I) : I :=
  make (W := W) P T (idx s).1.1 (inside s) (sub s) (.mk ((idx s).1.2.len+1)) (orderOfTest s) (le_max_left _ _)
    (longer s) (longer_over s)

private theorem both_val (s : I) (k : Fin ((idx s).1.2.len+2)) (v : (idx s).1.1.V) :
    val (both s) k v = longer s k v :=
  make_val (W := W) P T (idx s).1.1 (inside s) (sub s) (.mk ((idx s).1.2.len+1)) (orderOfTest s) (le_max_left _ _)
    (longer s) (longer_over s) k v

private theorem raised_le {s t : I} (p : s ⟶ t) : orderOfTest t ≤ orderOfTest s :=
  max_le_max le_rfl (show OrderDual.ofDual (idx t).2 ≤ OrderDual.ofDual (idx s).2 from
    leOfHom p.left.right.2)

private def raiseMap {s t : I} (p : s ⟶ t) : raised s ⟶ raised t :=
  step _ _ (leOfHom p.left.right.1.1) p.left.right.1.2 (raised_le p) (fun k v =>
    (raised_val t _ _).trans ((step_val p k v).trans (raised_val s _ _).symm))

private def bothMap {s t : I} (p : s ⟶ t) : both s ⟶ both t := by
  let h : (idx s).1.1.Refines (idx t).1.1 := leOfHom p.left.right.1.1
  refine step _ _ h (prepend p.left.right.1.2) (raised_le p) ?_
  intro k v
  refine (both_val t _ _).trans (Eq.trans ?_ (both_val s _ _).symm)
  cases k using Fin.cases with
  | zero => exact reference_res (T := T) h (sub t) v
  | succ k => exact step_val p k v

private def raiseFunctor : I ⥤ I where
  obj := raised
  map := raiseMap
  map_id _ := arrow_ext rfl
  map_comp _ _ := arrow_ext rfl

private def bothFunctor : I ⥤ I where
  obj := both
  map := bothMap
  map_id i := by
    apply arrow_ext
    ext k
    cases k using Fin.cases <;> rfl
  map_comp f g := by
    apply arrow_ext
    ext k
    cases k using Fin.cases <;> rfl

private def firstFunctor : I ⥤ I where
  obj s := vertex (W := W) P T (idx s).1.1 (inside s) (sub s) (orderOfTest s) (le_max_left _ _)
  map p := vertexMap (leOfHom p.left.right.1.1) (raised_le p)
  map_id _ := arrow_ext rfl
  map_comp _ _ := arrow_ext rfl

private def unionFunctor (ht : T.chart.U.1 ≤ W.unop) : I ⥤ I where
  obj s := vertex (W := W) P T (enlarged s).choose
    ((enlarged s).choose_spec.1.le.trans ((base_eq T).le.trans ht))
    ((base_eq T).ge.trans (enlarged s).choose_spec.1.ge) (level T) le_rfl
  map {s t} p := vertexMap ((enlarged s).choose_spec.2.2.2 _ (enlarged t).choose_spec.2.1
    (DiagonalChart.Refines.trans (leOfHom p.left.right.1.1) (enlarged t).choose_spec.2.2.1)) le_rfl
  map_id _ := arrow_ext rfl
  map_comp _ _ := arrow_ext rfl

private theorem connect (ht : T.chart.U.1 ≤ W.unop) :
    ∃ o : I, Zigzag (𝟭 (I)) ((Functor.const _).obj o) := by
  let o : I := vertex (W := W) P T (baseChart T) ((base_eq T).le.trans ht) (base_eq T).ge (level T) le_rfl
  let l : (raiseFunctor : I ⥤ I) ⟶ 𝟭 _ :=
    { app := fun s => step _ _ (idx s).1.1.refines_refl (𝟙 _) (le_max_right _ _)
        (fun k v => (congrArg (val s k) (res_id v)).trans (raised_val s k v).symm)
      naturality := fun _ _ p => arrow_ext ((Category.comp_id p.left.right.1.2).trans
        (Category.id_comp _).symm) }
  let a : (raiseFunctor : I ⥤ I) ⟶ bothFunctor :=
    { app := fun s => step _ _ (idx s).1.1.refines_refl (skip _) le_rfl (fun k v =>
        (both_val s k.succ _).trans ((congrArg (val s k) (res_id v)).trans
          (raised_val s k v).symm))
      naturality := fun _ _ _ => arrow_ext rfl }
  let b : (firstFunctor : I ⥤ I) ⟶ bothFunctor :=
    { app := fun s => step _ _ (idx s).1.1.refines_refl (SimplexCategory.const _ _ 0) le_rfl
        (fun k v => (both_val s 0 _).trans ((congrArg (reference T (C := (idx s).1.1) (sub s))
          (res_id v)).trans (make_val (W := W) P T (idx s).1.1 (inside s) (sub s) (.mk 0)
            (orderOfTest s) (le_max_left _ _) _ (fun _ => reference_over T _) k v).symm))
      naturality := fun _ _ _ => arrow_ext rfl }
  let r : (firstFunctor : I ⥤ I) ⟶ unionFunctor ht :=
    { app := fun s => vertexMap (enlarged s).choose_spec.2.2.1 (le_max_left _ _)
      naturality := fun _ _ _ => arrow_ext rfl }
  let j : (Functor.const _).obj o ⟶ unionFunctor ht :=
    { app := fun s => vertexMap (enlarged s).choose_spec.2.1 le_rfl
      naturality := fun _ _ _ => arrow_ext rfl }
  exact ⟨o, (Zigzag.of_inv_hom l a).trans ((Zigzag.of_inv_hom b r).trans (.of_inv j))⟩

end
end ChartLists

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Over an open W the category of
evaluations in any thickening of a subopen contracts to a reference
list of lifts. Thus the assertion holds before passing to components. -/
public theorem factorial_contraction (V : FactorialCharts B) (hv : V.Compatible)
    (W : B.scheme.Opensᵒᵖ) (T : GlobalCris.Object Sp) (ht : T.chart.U.1 ≤ W.unop) :
    let F := StructuredArrow.proj W (factorialProjection B) ⋙ factorialTest V
    ∃ o : CostructuredArrow F (op T), Zigzag (𝟭 _) ((Functor.const _).obj o) := by
  obtain ⟨P, hp⟩ := ChartLists.present V hv
  intro F
  unfold F factorialTest
  rw [← hp]
  exact ChartLists.connect (P := P) ht

/-- The factorial projection agrees with the closed open in GB,
including all restriction maps. -/
public def factorial_closed (V : FactorialCharts B) (hv : V.Compatible) :
    factorialTest V ⋙ (GlobalCris.closedOpen (Sp)).op ≅ factorialProjection B :=
  NatIso.ofComponents (fun i => (eqToIso ((V.compatible_iff.mp hv).2.2.choose i)).op.symm)
    (fun _ => Subsingleton.elim _ _)
end Masullo.ADIV.CoefficientReduction
