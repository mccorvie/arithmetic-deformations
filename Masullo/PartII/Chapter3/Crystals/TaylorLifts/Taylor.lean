module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Core
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Taylor_Imports

/-! Complete, Part II, Chapter 3.

ADIV §4.1. Taylor stratification of an integrable quasi-nilpotent connection. -/

noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

namespace Taylor
section Evaluation
open GlobalCris

variable {H : Situation.{u}} [Smooth H.f]

/-- Use the identity presentation on the given affine open of the smooth scheme. -/
private def embedded (c : Chart H) : EmbeddedChart (selfEmbedding H) :=
  have hsm : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  let P : CrystalPresentation c.base :=
    { P := c.base.R
      ring := inferInstance
      algebra := c.base.alg
      smooth := hsm
      π := AlgHom.id c.A c.base.R
      surjective := Function.surjective_id }
  { toChart := c
    P := P
    ambient := c.U.2.fromSpec
    ambientOpen := IsAffineOpen.isOpenImmersion_fromSpec c.U.2
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec H.f c.V.2 c.U.2 c.over).symm
    square := by
      have hid : CommRingCat.ofHom P.π.toRingHom = 𝟙 (CommRingCat.of c.base.R) := rfl
      have hfst : Spec.map (CommRingCat.ofHom P.π.toRingHom) = 𝟙 (Spec (CommRingCat.of c.base.R)) := by
        rw [hid, Spec.map_id]
      have : IsIso (Spec.map (CommRingCat.ofHom P.π.toRingHom)) := by rw [hfst]; infer_instance
      have : IsIso (selfEmbedding H).j := inferInstanceAs (IsIso (𝟙 H.X))
      exact IsPullback.of_horiz_isIso ⟨by
        rw [hfst]
        exact (Category.id_comp c.U.2.fromSpec).trans (Category.comp_id c.U.2.fromSpec).symm⟩
    finiteType := inferInstance }

private theorem trivial_ideal (c : Chart H) :
    ((embedded c).P.fiber 0).B.ideal = ⊥ := by
  have h : (embedded c).P.envelope.object.ideal = ⊥ := by
    let P := (embedded c).P
    have hk : RingHom.ker P.π.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
    change (compatibleEnvelopeIdeal (embedded c).A (algebraMap (embedded c).A P.P) (RingHom.ker P.π.toRingHom)).carrier = ⊥
    rw [compatibleEnvelopeIdeal_eq_span, hk, eq_bot_iff, Ideal.span_le]
    rintro y ⟨k, x, hk, hx, rfl⟩
    rw [Ideal.mem_bot.mp hx, map_zero, DividedPowers.dpow_eval_zero _ hk.ne']
    exact Submodule.zero_mem ⊥
  exact (congrArg (Ideal.map _) h).trans Ideal.map_bot

private theorem finite_of_semilinear {R S : Type u} [CommRing R] [CommRing S]
    {P : ModuleCat.{u} R} {Q : ModuleCat.{u} S}
    (p : R →+* S) (hp : Function.Bijective p) (e : P ≃+ Q)
    (he : ∀ r x, e (r • x) = p r • e x)
    (hq : Module.Finite S Q ∧ Module.Projective S Q) :
    Module.Finite R P ∧ Module.Projective R P := by
  let a := RingEquiv.ofBijective p hp
  let _ : RingHomInvPair a.toRingHom a.symm.toRingHom := RingHomInvPair.of_ringEquiv a
  let _ : RingHomInvPair a.symm.toRingHom a.toRingHom := RingHomInvPair.of_ringEquiv a.symm
  let b : P ≃ₛₗ[a.toRingHom] Q := { e with map_smul' := he }
  obtain ⟨_, _⟩ := hq
  exact ⟨Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective,
    Module.Projective.of_equiv b.symm⟩

private theorem thickening_arrow (c : Chart H) (X : Cris c.base) :
    Nonempty ((⟨c, X⟩ : Object H) ⟶ (embedded c).level 0) := by
  have hsm : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  obtain ⟨s, hs⟩ := Cris.exists_lift X (AlgHom.id c.A c.base.R) Function.surjective_id
  let Y : Cris c.base := (embedded c).P.fiber 0
  let g : Y.B →ₐ[c.A] X.B := s.comp Y.augmentation
  refine ⟨⟨le_rfl, le_rfl, g.toRingHom, ?_, ?_, ?_⟩⟩
  · change Y.B.dividedPowers.IsDPMorphism X.B.dividedPowers g.toRingHom
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨?_, fun n hn x hx => ?_⟩
    · rw [show Y.B.ideal = ⊥ from trivial_ideal c, Ideal.map_bot]
      exact bot_le
    · have hx' : x = 0 := Ideal.mem_bot.mp ((show Y.B.ideal = ⊥ from trivial_ideal c) ▸ hx)
      rw [hx', map_zero, DividedPowers.dpow_eval_zero _ hn,
        DividedPowers.dpow_eval_zero _ hn, map_zero]
  · intro (a : c.A)
    change g (algebraMap c.A Y.B a) =
      algebraMap c.A X.B (H.S.scheme.presheaf.map (𝟙 (op c.V.1)) a)
    rw [CategoryTheory.Functor.map_id]
    exact g.commutes a
  · intro (b : Y.B)
    change X.augmentation (s (Y.augmentation b)) = H.X.presheaf.map (𝟙 (op c.U.1)) (Y.augmentation b)
    rw [CategoryTheory.Functor.map_id]
    exact AlgHom.congr_fun hs _

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Smoothness gives a retraction of each
affine thickening onto its closed open. Crystalline base change along that
retraction carries finite projectivity of the associated module to the thickening. -/
public theorem finite_on_thickening {E : GlobalCris.Crystal H} {M : H.X.Modules} {conn : ZariskiConnection M}
    (a : Association E M conn) (T : Object H)
    (h : Module.Finite T.chart.base.R (T.chart.sections M) ∧
      Module.Projective T.chart.base.R (T.chart.sections M)) :
    let L : ModuleCat.{u} T.D.B := ((coefficients H).obj E).obj (op T)
    Module.Finite T.D.B L ∧ Module.Projective T.D.B L := by
  let c := embedded T.chart
  let Y := c.P.fiber 0
  let L : ModuleCat.{u} Y.B := ((coefficients H).obj E).obj (op (c.level 0))
  have hp : Function.Bijective Y.augmentation.toRingHom :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Y.ker_eq.trans (trivial_ideal T.chart)), Y.surjective⟩
  have hL := finite_of_semilinear (P := L) (Q := T.chart.sections M)
    Y.augmentation.toRingHom hp (a.value c) (a.laws.scalar c) h
  obtain ⟨f⟩ := thickening_arrow T.chart T.D
  let u := ((ModuleCat.extendRestrictScalarsAdj f.ring).homEquiv L
    (((coefficients H).obj E).obj (op T))).symm (((coefficients H).obj E).map f.op)
  have : IsIso u := (coefficients_isCrystal E).2 f
  exact ChartDescent.extend_finite f.ring (asIso u) hL

end Evaluation

section Factorial
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B

private theorem chart_eq {c d : GlobalCris.Chart (Sp)}
    (hv : c.V.1 = d.V.1) (hu : c.U.1 = d.U.1) : c = d := by
  have h₁ : c.V = d.V := Subtype.ext hv
  have h₂ : c.U = d.U := Subtype.ext hu
  cases c
  cases d
  cases h₁
  cases h₂
  rfl

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Evaluation on all the indicated factorial
quotients is finite projective and cartesian, including the maps varying both
the presentation and the factorial order. -/
public theorem finite_factorial {E : GlobalCris.Crystal (Sp)} {M : (Sp).X.Modules}
    {conn : GlobalCris.ZariskiConnection (H := Sp) M} (a : GlobalCris.Association E M conn)
    (lf : ∀ C, let c := specialFibreChart B C
      Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M))
    (V : FactorialCharts B) (hv : V.Compatible) :
    FiniteCartesian (V.chart.op ⋙ crystallineRings (Sp))
      ((PresheafOfModules.pushforward₀OfCommRingCat V.chart (crystallineRings (Sp))).obj
        ((GlobalCris.coefficients (Sp)).obj E)) := by
  refine ⟨fun i => ?_, fun {i j} g => ?_⟩
  · obtain ⟨_, hv', hU, _⟩ := V.compatible_iff.mp hv
    apply finite_on_thickening a (V.chart.obj i.unop)
    have he : (V.chart.obj i.unop).chart = specialFibreChart B i.unop.unop.1.1 :=
      chart_eq (hv' i.unop.unop) (hU i.unop.unop)
    rw [he]
    exact lf _
  · let L : PresheafOfModules.{u} (crystallineRings (Sp) ⋙ forget₂ _ RingCat) :=
      (GlobalCris.coefficients (Sp)).obj E
    have he := (Equiv.eq_symm_apply _).2
      (chartPullback_homEquiv (crystallineRings (Sp)) L (V.chart.op.map g))
    have hi : IsIso (chartPullback (crystallineRings (Sp)) L (V.chart.op.map g)) := by
      rw [he]
      exact (GlobalCris.coefficients_isCrystal E).2 (V.chart.map g.unop)
    rw [← chartPullback_pushforward₀] at hi
    exact hi

end Factorial

section ScalarLimit
open ChartDescent ModuleCat
variable {R : Type u} [CommRing R] {S : ℕ → CommRingCat.{u}}

/-- Adjacent coordinates that lift together determine a unique element. -/
private def Complete {X : Type u} {Y : ℕ → Type u} (p : ∀ k : ℕ, X → Y k) : Prop :=
  ∀ z : ∀ k, Y k, (∀ k, ∃ x, p k x = z k ∧ p (k+1) x = z (k+1)) →
    ∃! x, ∀ k, p k x = z k

private theorem Complete.ext {X : Type u} {Y : ℕ → Type u} {p : ∀ k : ℕ, X → Y k}
    (h : Complete p) {x y : X} (he : ∀ k, p k x = p k y) : x = y :=
  (h (fun k => p k y) (fun _ => ⟨y, rfl, rfl⟩)).unique he (fun _ => rfl)

private theorem onto_gen {T : Type u} [CommRing T] {q : R →+* T}
    (hq : Function.Surjective q) {P : ModuleCat.{u} R} {N : ModuleCat.{u} T}
    (e : (extendScalars q).obj P ≅ N) :
    Function.Surjective (fun x : P => e.hom (gen q x)) := by
  let _ := q.toAlgebra
  exact e.toLinearEquiv.surjective.comp (TensorProduct.mk_surjective R P T hq)

private theorem reduce_dual {T : Type u} [CommRing T] {q : R →+* T}
    {P : ModuleCat.{u} R} {N : ModuleCat.{u} T}
    (e : (extendScalars q).obj P ≅ N) (d : P ⟶ ModuleCat.of R R) :
    ∃ a : N ⟶ ModuleCat.of T T, ∀ x : P, a (e.hom (gen q x)) = q (d x) := by
  let b : P ⟶ (restrictScalars q).obj (ModuleCat.of T T) :=
    ModuleCat.ofHom (X := P) (Y := (restrictScalars q).obj (ModuleCat.of T T))
      { toFun x := q (d x)
        map_add' x y := (congrArg q (d.hom.map_add x y)).trans (map_add q _ _)
        map_smul' r x := (congrArg q (d.hom.map_smul r x)).trans (map_mul q _ _) }
  let a := ((extendRestrictScalarsAdj q).homEquiv _ _).symm b
  refine ⟨e.inv ≫ a, fun x => ?_⟩
  rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply e.hom e.inv, e.hom_inv_id]
  exact congrArg (fun h => h x) (((extendRestrictScalarsAdj q).homEquiv _ _).apply_symm_apply b)

/-- A finite projective is complete when the scalar ring is. Glue the
coordinates of a finite dual frame, using simultaneous lifts at adjacent orders. -/
private theorem complete_projective {q : ∀ k, R →+* S k}
    (hc : Complete (fun k x => q k x)) {P : ModuleCat.{u} R}
    (hP : Module.Finite R P ∧ Module.Projective R P)
    {N : ∀ k, ModuleCat.{u} (S k)} (e : ∀ k, (extendScalars (q k)).obj P ≅ N k) :
    Complete (fun k (x : P) => (e k).hom (gen (q k) x)) := by
  obtain ⟨_, _⟩ := hP
  obtain ⟨n, b, d, hd⟩ := dual_frame P
  choose a ha using fun k i => reduce_dual (e k) (d i)
  intro z hz
  have coord (i : Fin n) : ∃! r : R, ∀ k, q k r = a k i (z k) := by
    apply hc (fun k => a k i (z k))
    intro k
    obtain ⟨x, hx, hx'⟩ := hz k
    exact ⟨d i x, (ha k i x).symm.trans (congrArg (a k i) hx),
      (ha (k+1) i x).symm.trans (congrArg (a (k+1) i) hx')⟩
  choose r hr using fun i => (coord i).exists
  refine ⟨∑ i, r i • b i, fun k => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, _⟩ := hz k
    let v := ((extendRestrictScalarsAdj (q k)).homEquiv P (N k)) (e k).hom
    change v _ = z k
    apply Eq.trans _ hx
    change v _ = v x
    conv => rhs; rw [← hd x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    exact congrArg (fun s : S k => s • v (b i)) ((hr i k).trans
      ((congrArg (a k i) hx).symm.trans (ha k i x)))
  · refine (hd y).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    apply congrArg (fun s : R => s • b i)
    exact (coord i).unique (fun k => (ha k i y).symm.trans (congrArg (a k i) (hy k))) (hr i)

end ScalarLimit

section Detection
open ChartDescent ModuleCat
variable {R : Type u} [CommRing R] {S : ℕ → CommRingCat.{u}}

/-- A morphism inducing the specified identifications in each quotient is
invertible. For surjectivity, a lift at order k+1 works at order k as well. -/
private theorem iso_of_reductions {q : ∀ k, R →+* S k}
    (hc : Complete (fun k x => q k x)) (hq : ∀ k, Function.Surjective (q k))
    {P Q : ModuleCat.{u} R} (u : P ⟶ Q)
    (hP : Module.Finite R P ∧ Module.Projective R P)
    (hQ : Module.Finite R Q ∧ Module.Projective R Q)
    {N : ∀ k, ModuleCat.{u} (S k)} (e : ∀ k, (extendScalars (q k)).obj Q ≅ N k)
    (step : ∀ k, N (k+1) → N k)
    (w : ∀ k (x : Q), step k ((e (k+1)).hom (gen (q (k+1)) x)) =
      (e k).hom (gen (q k) x))
    (h : ∀ k, ∃ a : (extendScalars (q k)).obj P ≅ N k, ∀ x : P,
      a.hom (gen (q k) x) = (e k).hom (gen (q k) (u x))) : IsIso u := by
  choose a ha using h
  have cp := complete_projective hc hP a
  have cq := complete_projective hc hQ e
  apply (ConcreteCategory.isIso_iff_bijective u).2
  constructor
  · intro x y hxy
    exact cp.ext (fun k => (ha k x).trans
      ((congrArg (fun z : Q => (e k).hom (gen (q k) z)) hxy).trans (ha k y).symm))
  · intro y
    have hpair (k : ℕ) : ∃ x : P, (a k).hom (gen (q k) x) = (e k).hom (gen (q k) y) ∧
        (a (k+1)).hom (gen (q (k+1)) x) = (e (k+1)).hom (gen (q (k+1)) y) := by
      obtain ⟨x, hx⟩ := onto_gen (hq (k+1)) (a (k+1)) ((e (k+1)).hom (gen (q (k+1)) y))
      exact ⟨x, (ha k x).trans ((w k (u x)).symm.trans
        ((congrArg (step k) ((ha (k+1) x).symm.trans hx)).trans (w k y))), hx⟩
    obtain ⟨x, hx, _⟩ := cp (fun k => (e k).hom (gen (q k) y)) hpair
    exact ⟨x, cq.ext fun k => (ha k x).symm.trans (hx k)⟩

/-- Transport a cartesian square to the module obtained by extension at
the completed level. Its value on generators fixes the comparison map. -/
private theorem comparison {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {P : ModuleCat.{u} A} {Q : ModuleCat.{u} B} {L : ModuleCat.{u} C} {N : ModuleCat.{u} D}
    {p : A →+* B} {q : A →+* C} {r : B →+* D} {s : C →+* D}
    (w : s.comp q = r.comp p)
    (a : (extendScalars q).obj P ≅ L) (b : (extendScalars r).obj Q ≅ N)
    (d : (extendScalars s).obj L ≅ N)
    (u : (extendScalars p).obj P ⟶ Q)
    (h : ∀ x : P, d.hom (gen s (a.hom (gen q x))) = b.hom (gen r (u (gen p x)))) :
    ∃ e : (extendScalars r).obj ((extendScalars p).obj P) ≅ N, ∀ y : (extendScalars p).obj P,
      e.hom (gen r y) = b.hom (gen r (u y)) := by
  obtain ⟨i, hi⟩ := comp_iso p r (r.comp p) rfl (M := P) (Iso.refl _)
  obtain ⟨j, hj⟩ := comp_iso q s (r.comp p) w a
  let e := i.symm ≪≫ j ≪≫ d
  let g := ((extendRestrictScalarsAdj r).homEquiv _ N) e.hom
  let g' := u ≫ ((extendRestrictScalarsAdj r).homEquiv _ N) b.hom
  have he : g = g' := by
    refine gen_ext_iso (f := p) (M := P) (Iso.refl _) ?_
    intro x
    change e.hom (gen r (gen p x)) = b.hom (gen r (u (gen p x)))
    refine (congrArg e.hom (hi x).symm).trans ?_
    change (i.hom ≫ i.inv ≫ j.hom ≫ d.hom) (gen (r.comp p) x) = _
    rw [i.hom_inv_id_assoc, ModuleCat.comp_apply, hj, h]
  exact ⟨e, fun y => congrArg (fun f => f y) he⟩

end Detection

section Effectivity
open CategoryTheory.Limits ChartDescent ModuleCat
attribute [local instance] reflectsLimitsOfShape_of_reflectsIsomorphisms

/-- The scalar completeness criterion gives the limit cone required in
the finite projective lifting theorem. -/
private theorem limit_of_complete {D : ℕᵒᵖ ⥤ CommRingCat.{u}} (c : Cone D)
    (hc : Complete (fun k (x : c.pt) => c.π.app (op k) x))
    (hp : ∀ k : ℕ, Function.Surjective (c.π.app (op k))) :
    Nonempty (IsLimit c) := by
  refine Nonempty.map (fun t => isLimitOfReflects (forget CommRingCat) (c := c) t) ?_
  apply (Types.isLimit_iff _).mpr
  intro s hs
  have hpair (k : ℕ) : ∃ x : c.pt, c.π.app (op k) x = s (op k) ∧
      c.π.app (op (k+1)) x = s (op (k+1)) := by
    obtain ⟨x, hx⟩ := hp (k+1) (s (op (k+1)))
    let f := (homOfLE (Nat.le_succ k)).op
    exact ⟨x, (ConcreteCategory.congr_hom (c.w f) x).symm.trans
      ((congrArg (D.map f) hx).trans (hs f)), hx⟩
  obtain ⟨x, hx, hu⟩ := hc (fun k => s (op k)) hpair
  exact ⟨x, fun i => hx i.unop, fun y hy => hu y (fun k => hy (op k))⟩

/-- The idempotent argument of ADIV Lemma 4.1.3 applied to a scalar cone,
retaining compatibility of the identifications on the adjunction units. -/
private theorem effective {D : ℕᵒᵖ ⥤ CommRingCat.{u}} (c : Cone D) (hc : IsLimit c)
    (hn : ∀ k : ℕ, Function.Surjective (D.map (homOfLE (Nat.le_succ k)).op).hom ∧
      RingHom.ker (D.map (homOfLE (Nat.le_succ k)).op).hom ≤ nilradical (D.obj (op (k+1)))) :
    let S := fun k : ℕ => D.obj (op k)
    let q := fun k : ℕ => (show c.pt →+* S k from (c.π.app (op k)).hom)
    let s := fun k : ℕ => (D.map (homOfLE (Nat.le_succ k)).op).hom
    ∀ (M : ∀ k, ModuleCat.{u} (S k)) (t : ∀ k, M (k+1) ⟶ (restrictScalars (s k)).obj (M k)),
      (∀ k, Module.Finite (S k) (M k) ∧ Module.Projective (S k) (M k)) →
      (∀ k, IsIso (((extendRestrictScalarsAdj (s k)).homEquiv _ _).symm (t k))) →
      ∃ P : ModuleCat.{u} c.pt, (Module.Finite c.pt P ∧ Module.Projective c.pt P) ∧
        ∃ e : ∀ k, (extendScalars (q k)).obj P ≅ M k, ∀ k (x : P),
          t k ((e (k+1)).hom (gen (q (k+1)) x)) = (e k).hom (gen (q k) x) := by
  intro S q s M t hf ht
  let N (k : ℕ) : ModuleCat.{u} c.pt := (restrictScalars (q k)).obj (M k)
  let r (k : ℕ) : N (k+1) ⟶ N k :=
    ModuleCat.ofHom (X := N (k+1)) (Y := N k)
      { toFun := t k
        map_add' := map_add (t k).hom
        map_smul' z x := by
          show t k (q (k+1) z • x) = q k z • t k x
          exact ((t k).hom.map_smul (q (k+1) z) (show M (k+1) from x)).trans
            (congrArg (fun a : S k => a • t k x)
              (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ k)).op) z)) }
  let K := Functor.ofOpSequence (X := N) r
  let act (k : ℕ) : Module (S k) (K.obj (op k)) := (M k).isModule
  have scalar (k : ℕ) :
      letI := act k
      letI := (q k).toAlgebra
      IsScalarTower c.pt (S k) (K.obj (op k)) := by
    let _ := act k
    let _ := (q k).toAlgebra
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have step (k : ℕ) (x : K.obj (op (k+1))) :
      t k x = K.map (homOfLE (Nat.le_succ k)).op x := by
    rw [show K.map (homOfLE (Nat.le_succ k)).op = r k from
      Functor.ofOpSequence_map_homOfLE_succ (X := N) r k]
    rfl
  have flat (k : ℕ) : Module.Finite (S k) (M k) ∧ Module.Flat (S k) (M k) :=
    let _ := (hf k).2
    ⟨(hf k).1, Module.Flat.of_projective⟩
  obtain ⟨hfin, hproj, hlim⟩ :=
    finiteProjective_limit_of_finiteFlat_of_isBaseChange D c hc K act scalar t step hn
      (hf 0) flat (fun k => DiagonalChart.scalar_extension_tmul (s k) (t k) (ht k))
  choose e he using hlim
  let a (k : ℕ) : (extendScalars (q k)).obj (limit K) ≅ M k := (e k).toModuleIso
  have ha (k : ℕ) (x : (limit K : ModuleCat.{u} c.pt)) :
      (a k).hom (gen (q k) x) = limit.π K (op k) x :=
    (he k (1 : S k) x).trans (one_smul (S k) (show M k from limit.π K (op k) x))
  refine ⟨limit K, ⟨hfin, hproj⟩, a, fun k x => ?_⟩
  exact (congrArg (t k) (ha (k+1) x)).trans ((step k _).trans
    ((DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (limit.w K (homOfLE (Nat.le_succ k)).op)) x).trans (ha k x).symm))

end Effectivity

section Diagram
open ChartDescent ModuleCat CategoryTheory.Limits
universe v w
variable {J : Type v} [Category.{w} J]
local notation "K" => J × ℕ+ᵒᵈ

@[reducible] private def idx (i : J) (k : ℕ) : K := (i, OrderDual.toDual k.succPNat)

private def vert (i : J) {m n : ℕ} (h : n ≤ m) : idx i m ⟶ idx i n :=
  (𝟙 i, homOfLE (OrderDual.ofDual_le_ofDual.mp (Nat.succ_le_succ h : n.succPNat ≤ m.succPNat)))

@[reducible] private def hor {i j : J} (f : i ⟶ j) (k : ℕ) : idx i k ⟶ idx j k :=
  (f, 𝟙 _)

private theorem square {i j : J} (f : i ⟶ j) {m n : ℕ} (h : n ≤ m) :
    hor f m ≫ vert j h = vert i h ≫ hor f n := by
  apply Prod.ext
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact Subsingleton.elim _ _

variable {R : Jᵒᵖᵒᵖ ⥤ CommRingCat.{u}} {S : (J × ℕ+ᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}}
local notation:max "A[" i "]" => R.obj (op (op i))
local notation:max "B[" i "]" => S.obj (op (op i))

private def levels (S : (J × ℕ+ᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}) (i : J) : ℕᵒᵖ ⥤ CommRingCat.{u} where
  obj k := S.obj (op (op (idx i k.unop)))
  map f := S.map (vert i (leOfHom f.unop)).op.op
  map_id k := by
    have h : vert i (le_refl k.unop) = 𝟙 _ := rfl
    rw [h]
    exact S.map_id _
  map_comp {a b c} f g := by
    have h : vert i (leOfHom (f ≫ g).unop) =
        vert i (leOfHom f.unop) ≫ vert i (leOfHom g.unop) :=
      Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _)
    rw [h]
    exact S.map_comp (vert i (leOfHom f.unop)).op.op (vert i (leOfHom g.unop)).op.op

private structure Projections (R : Jᵒᵖᵒᵖ ⥤ CommRingCat.{u}) (S : (J × ℕ+ᵒᵈ)ᵒᵖᵒᵖ ⥤ CommRingCat.{u}) where
  q (i : K) : R.obj (op (op i.1)) →+* S.obj (op (op i))
  natural {i j : K} (t : i ⟶ j) :
    (S.map t.op.op).hom.comp (q i) = (q j).comp (R.map t.1.op.op).hom
  onto (i : K) : Function.Surjective (q i)
  complete (i : J) : Complete (fun k (x : R.obj (op (op i))) => q (idx i k) x)
  nil (i : J) (k : ℕ) : RingHom.ker (S.map (vert i (Nat.le_succ k)).op.op).hom ≤
    nilradical (S.obj (op (op (idx i (k+1)))))

private def Projections.cone (p : Projections R S) (i : J) : Cone (levels S i) where
  pt := A[i]
  π :=
    { app := fun k => CommRingCat.ofHom (p.q (idx i k.unop))
      naturality := fun {k l} f => by
        have h := p.natural (vert i (leOfHom f.unop))
        change _ = (p.q (idx i l.unop)).comp (R.map (𝟙 (op (op i)))).hom at h
        rw [R.map_id] at h
        exact CommRingCat.hom_ext h.symm }

variable {p : Projections R S} {L : PresheafOfModules.{u} (S ⋙ forget₂ _ RingCat)}

local notation:max "N[" i "]" => L.obj (op (op i))

/-- A finite projective at a completed chart with its specified reductions. -/
private structure Value (p : Projections R S) (L : PresheafOfModules.{u} (S ⋙ forget₂ _ RingCat))
    (i : J) where
  P : ModuleCat.{u} A[i]
  fin : Module.Finite A[i] P ∧ Module.Projective A[i] P
  e (k : ℕ) : (extendScalars (p.q (idx i k))).obj P ≅ L.obj (op (op (idx i k)))
  step (k : ℕ) (x : P) :
    L.map (vert i (Nat.le_succ k)).op.op ((e (k+1)).hom (gen (p.q (idx i (k+1))) x)) =
      (e k).hom (gen (p.q (idx i k)) x)

private theorem value_exists (p : Projections R S) (hL : FiniteCartesian S L) (i : J) :
    Nonempty (Value p L i) := by
  let c := p.cone i
  obtain ⟨hc⟩ := limit_of_complete c (p.complete i) (fun k => p.onto (idx i k))
  have hs (k : ℕ) : Function.Surjective ((levels S i).map (homOfLE (Nat.le_succ k)).op).hom := by
    intro x
    obtain ⟨z, hz⟩ := p.onto (idx i k) x
    exact ⟨p.q (idx i (k+1)) z,
      (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ k)).op) z).trans hz⟩
  have ht (k : ℕ) : IsIso (((extendRestrictScalarsAdj
      (S.map (vert i (Nat.le_succ k)).op.op).hom).homEquiv _ _).symm
        (L.map (vert i (Nat.le_succ k)).op.op)) := by
    have h := hL.2 (vert i (Nat.le_succ k)).op.op
    rw [(Equiv.eq_symm_apply _).2 (chartPullback_homEquiv S L _)] at h
    exact h
  obtain ⟨P, hf, e, he⟩ := effective c hc (fun k => ⟨hs k, p.nil i k⟩)
    (fun k => N[idx i k]) (fun k => L.map (vert i (Nat.le_succ k)).op.op)
    (fun k => hL.1 _) ht
  exact ⟨⟨P, hf, e, he⟩⟩

variable {i j l : J}

private def Value.atOrder (X : Value p L i) (k : ℕ) (x : X.P) : N[idx i k] :=
  (X.e k).hom (gen (p.q (idx i k)) x)

private theorem Value.map_add (X : Value p L i) (k : ℕ) (x y : X.P) :
    X.atOrder k (x + y) = X.atOrder k x + X.atOrder k y :=
  (((extendRestrictScalarsAdj (p.q (idx i k))).homEquiv X.P N[idx i k])
    (X.e k).hom).hom.map_add x y

private theorem Value.map_smul (X : Value p L i) (k : ℕ) (r : A[i]) (x : X.P) :
    X.atOrder k (r • x) = p.q (idx i k) r • X.atOrder k x :=
  (((extendRestrictScalarsAdj (p.q (idx i k))).homEquiv X.P N[idx i k])
    (X.e k).hom).hom.map_smul r x

private theorem Value.complete (X : Value p L i) :
    Complete X.atOrder :=
  complete_projective (R := A[i]) (P := X.P) (S := fun k => B[idx i k]) (q := fun k => p.q (idx i k))
    (N := fun k => N[idx i k]) (p.complete i) X.fin X.e

private theorem Value.ext (X : Value p L i) {x y : X.P}
    (h : ∀ k, X.atOrder k x = X.atOrder k y) : x = y :=
  X.complete.ext h

private theorem diagram_comp (L : PresheafOfModules.{u} (S ⋙ forget₂ _ RingCat))
    {a b c : K} (f : a ⟶ b) (g : b ⟶ c) (x : L.obj (op (op a))) :
    L.map (f ≫ g).op.op x = L.map g.op.op (L.map f.op.op x) :=
  L.map_comp_apply f.op.op g.op.op x

private theorem diagram_id (L : PresheafOfModules.{u} (S ⋙ forget₂ _ RingCat))
    {a : K} (x : L.obj (op (op a))) : L.map (𝟙 a).op.op x = x := by
  change L.map (𝟙 (op (op a))) x = x
  rw [L.map_id]
  rfl

private theorem Value.vertical (X : Value p L i) {n m : ℕ} (h : n ≤ m) (x : X.P) :
    L.map (vert i h).op.op (X.atOrder m x) = X.atOrder n x := by
  induction h with
  | refl => exact diagram_id L _
  | @step m h ih =>
    have hw : vert i (Nat.le.step h) = vert i (Nat.le_succ m) ≫ vert i h :=
      Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _)
    rw [hw, diagram_comp]
    exact (congrArg (L.map (vert i h).op.op) (X.step m x)).trans ih

private theorem Value.lift (X : Value p L i) (z : ∀ k, N[idx i k])
    (hz : ∀ k, L.map (vert i (Nat.le_succ k)).op.op (z (k+1)) = z k) :
    ∃! x : X.P, ∀ k, X.atOrder k x = z k := by
  apply X.complete z
  intro k
  obtain ⟨x, hx⟩ := onto_gen (p.onto (idx i (k+1))) (X.e (k+1)) (z (k+1))
  exact ⟨x, (X.step k x).symm.trans ((congrArg (L.map (vert i (Nat.le_succ k)).op.op) hx).trans
    (hz k)), hx⟩

/-- Glue the images in every quotient. The commuting squares for the
factorial order and the chart map are exactly the matching condition. -/
private theorem lift_map (X : Value p L i) (Y : Value p L j) (f : i ⟶ j) :
    ∃ t : X.P ⟶ (restrictScalars (R.map f.op.op).hom).obj Y.P,
      ∀ (x : X.P) k, Y.atOrder k (t x) = L.map (hor f k).op.op (X.atOrder k x) := by
  let z (x : X.P) (k : ℕ) : N[idx j k] := L.map (hor f k).op.op (X.atOrder k x)
  have hz (x : X.P) (k : ℕ) : L.map (vert j (Nat.le_succ k)).op.op (z x (k+1)) = z x k := by
    let h := Nat.le_succ k
    refine (diagram_comp L (hor f (k+1)) (vert j h) (X.atOrder (k+1) x)).symm.trans ?_
    rw [square, diagram_comp]
    exact congrArg (L.map (hor f k).op.op) (X.step k x)
  choose t ht using fun x => (Y.lift (z x) (hz x)).exists
  refine ⟨ModuleCat.ofHom (X := X.P) (Y := (restrictScalars (R.map f.op.op).hom).obj Y.P)
    { toFun := t, map_add' := ?_, map_smul' := ?_ }, ht⟩
  · intro x y
    refine Y.ext fun k => ?_
    have h : z (x+y) k = z x k + z y k :=
      (congrArg (L.map (hor f k).op.op) (X.map_add k x y)).trans
        ((L.map (hor f k).op.op).hom.map_add _ _)
    exact (ht _ k).trans (h.trans ((congrArg₂ (· + ·) (ht x k).symm (ht y k).symm).trans
      (Y.map_add k _ _).symm))
  · intro r x
    refine Y.ext fun k => ?_
    have h : z (r • x) k = p.q (idx j k) (R.map f.op.op r) • z x k := by
      refine (congrArg (L.map (hor f k).op.op) (X.map_smul k r x)).trans ?_
      exact (L.map_smul (hor f k).op.op (p.q (idx i k) r) (X.atOrder k x)).trans
        (congrArg (fun a : B[idx j k] => a • z x k) (RingHom.congr_fun (p.natural (hor f k)) r))
    exact (ht _ k).trans (h.trans ((congrArg (fun y : N[idx j k] =>
      p.q (idx j k) (R.map f.op.op r) • y) (ht x k).symm).trans
        (Y.map_smul k (R.map f.op.op r) (t x)).symm))

variable (X : (i : J) → Value p L i)

private def transition (f : i ⟶ j) :=
  (lift_map (X i) (X j) f).choose

private theorem horizontal (f : i ⟶ j) (x : (X i).P) (k : ℕ) :
    (X j).atOrder k (transition X f x) = L.map (hor f k).op.op ((X i).atOrder k x) :=
  (lift_map (X i) (X j) f).choose_spec x k

private theorem transition_id (i : J) (x : (X i).P) :
    transition X (𝟙 i) x = x := by
  apply (X i).ext
  intro k
  exact (horizontal X (𝟙 i) x k).trans (diagram_id L _)

private theorem transition_comp (f : i ⟶ j) (g : j ⟶ l) (x : (X i).P) :
    transition X (f ≫ g) x = transition X g (transition X f x) := by
  apply (X l).ext
  intro k
  have hw : hor (f ≫ g) k = hor f k ≫ hor g k :=
    Prod.ext rfl (Subsingleton.elim _ _)
  refine (horizontal X (f ≫ g) x k).trans ?_
  rw [hw, diagram_comp]
  exact (congrArg (L.map (hor g k).op.op) (horizontal X f x k).symm).trans
    (horizontal X g _ k).symm

private def glued : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat) where
  obj i := (X i.unop.unop).P
  map f := transition X f.unop.unop
  map_id i := ModuleCat.hom_ext (LinearMap.ext (transition_id X i.unop.unop))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (transition_comp X f.unop.unop g.unop.unop))

private theorem cartesian (hL : FiniteCartesian S L) (f : i ⟶ j) :
    IsIso (chartPullback R (glued X) f.op.op) := by
  let r := (R.map f.op.op).hom
  let u : (extendScalars r).obj (X i).P ⟶ (X j).P := chartPullback R (glued X) f.op.op
  have hf := extend_finite r (M := (X i).P) (Iso.refl _) (X i).fin
  refine iso_of_reductions (R := A[j]) (P := (extendScalars r).obj (X i).P) (Q := (X j).P)
    (S := fun k => B[idx j k]) (q := fun k => p.q (idx j k))
    (N := fun k => N[idx j k]) (p.complete j) (fun k => p.onto _) u hf
    (X j).fin (X j).e (fun k => L.map (vert j (Nat.le_succ k)).op.op) (X j).step ?_
  intro k
  have := hL.2 (hor f k).op.op
  refine comparison (A := A[i]) (B := A[j]) (C := B[idx i k]) (D := B[idx j k])
    (P := (X i).P) (Q := (X j).P) (L := N[idx i k]) (N := N[idx j k])
    (q := p.q (idx i k)) (r := p.q (idx j k)) (s := (S.map (hor f k).op.op).hom)
    (p := r) (p.natural (hor f k)) ((X i).e k) ((X j).e k)
    (asIso (chartPullback S L (hor f k).op.op)) u ?_
  intro x
  refine (chartPullback_one_tmul S L (hor f k).op.op ((X i).atOrder k x)).trans ?_
  exact (horizontal X f x k).symm.trans (congrArg ((X j).atOrder k)
    (chartPullback_one_tmul R (glued X) f.op.op x).symm)

private def fromSucc {Y : ℕ+ → Type*} (f : ∀ k : ℕ, Y k.succPNat) : ∀ n, Y n
  | ⟨0, h⟩ => False.elim (Nat.not_lt_zero _ h)
  | ⟨k+1, _⟩ => f k

private def reduce (a : K) :
    (extendScalars (p.q a)).obj ((X a.1).P) ≅ N[a] :=
  fromSucc (Y := fun n => (extendScalars (p.q (a.1, OrderDual.toDual n))).obj ((X a.1).P) ≅
    N[(a.1, OrderDual.toDual n)]) (X a.1).e (OrderDual.ofDual a.2)

private theorem idx_surj (a : K) : ∃ (i : J) (m : ℕ), idx i m = a :=
  ⟨a.1, (OrderDual.ofDual a.2).natPred, Prod.ext rfl
    (congrArg OrderDual.toDual (OrderDual.ofDual a.2).succPNat_natPred)⟩

private theorem reduce_natural {a b : K} (t : a ⟶ b) (x : (X a.1).P) :
    L.map t.op.op ((reduce X a).hom (gen (p.q a) x)) =
      (reduce X b).hom (gen (p.q b) (transition X t.1 x)) := by
  obtain ⟨i, m, rfl⟩ := idx_surj a
  obtain ⟨j, n, rfl⟩ := idx_surj b
  have h : n ≤ m := Nat.le_of_succ_le_succ
    (OrderDual.ofDual_le_ofDual.mpr (leOfHom t.2 : (idx i m).2 ≤ (idx j n).2) :
      n.succPNat ≤ m.succPNat)
  have ht : t = vert i h ≫ hor t.1 n :=
    Prod.ext (Category.id_comp t.1).symm (Subsingleton.elim _ _)
  refine (L.congr_map_apply (congrArg (fun f => Quiver.Hom.op (Quiver.Hom.op f)) ht)
    ((X i).atOrder m x)).trans ?_
  refine (diagram_comp L (vert i h) (hor t.1 n) _).trans ?_
  exact (congrArg (L.map (hor t.1 n).op.op) ((X i).vertical h x)).trans
    (horizontal X t.1 x n).symm

private theorem glue (p : Projections R S) (hL : FiniteCartesian S L) :
    ∃ T : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat), FiniteCartesian R T ∧
      ∃ e : ∀ a : K, (extendScalars (p.q a)).obj (T.obj (op (op a.1))) ≅ N[a],
        ∀ {a b : K} (t : a ⟶ b) x,
          L.map t.op.op ((e a).hom (gen (p.q a) x)) =
            (e b).hom (gen (p.q b) (T.map t.1.op.op x)) := by
  let X (i : J) := Classical.choice (value_exists p hL i)
  exact ⟨glued X, ⟨fun i => (X i.unop.unop).fin, fun {_ _} t => cartesian X hL t.unop.unop⟩,
    reduce X, fun {_ _} t => reduce_natural X t⟩

end Diagram

section FactorialRings

private theorem positive_complete {R : Type u} [CommRing R] (F : System R) :
    Complete (fun k (x : F.limit) => x.val (k+1)) := by
  intro z hz
  let y : ∀ k, R ⧸ F.level k
    | 0 => F.step 0 (z 0)
    | k+1 => z k
  have h : y ∈ F.limit := by
    apply TauCeti.mem_ringTowerLimit.mpr
    rintro (_ | k)
    · rfl
    obtain ⟨x, hx, hx'⟩ := hz k
    exact (congrArg (F.step (k+1)) hx'.symm).trans
      ((F.compat x (Nat.le_succ (k+1))).trans hx)
  refine ⟨⟨y, h⟩, fun _ => rfl, fun x hx => Subtype.ext (funext ?_)⟩
  rintro (_ | k)
  · exact (F.compat x (Nat.le_succ 0)).symm.trans (congrArg (F.step 0) (hx 0))
  · exact hx k

private theorem complete_congr {X X' : Type u} {Y Y' : ℕ → Type u}
    {q : ∀ k, X → Y k} (hc : Complete q)
    (a : X' ≃ X) (b : ∀ k, Y k ≃ Y' k) :
    Complete (fun k x => b k (q k (a x))) := by
  intro z hz
  have hpair (k : ℕ) : ∃ x : X, q k x = (b k).symm (z k) ∧
      q (k+1) x = (b (k+1)).symm (z (k+1)) := by
    obtain ⟨x, h, h'⟩ := hz k
    exact ⟨a x, (b k).eq_symm_apply.mpr h, (b (k+1)).eq_symm_apply.mpr h'⟩
  obtain ⟨x, hx, hux⟩ := hc (fun k => (b k).symm (z k)) hpair
  refine ⟨a.symm x, fun k => ?_, fun y hy => a.eq_symm_apply.mpr ?_⟩
  · change b k (q k (a (a.symm x))) = z k
    rw [a.apply_symm_apply]
    exact (b k).eq_symm_apply.mp (hx k)
  · exact hux _ fun k => (b k).eq_symm_apply.mpr (hy k)


open scoped Pointwise in
private theorem kernel_nil {H : GlobalCris.Situation.{u}} {T U : GlobalCris.Object H}
    (f : T ⟶ U) (h : T.chart.U.1 = U.chart.U.1) :
    RingHom.ker f.ring ≤ nilradical U.D.B := by
  have he : homOfLE f.openLE = eqToHom h := Subsingleton.elim _ _
  have hi : Function.Injective (H.X.presheaf.map (homOfLE f.openLE).op) := by
    rw [he]
    exact ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
  intro x hx
  have hx' : x ∈ U.D.B.ideal := by
    rw [← U.D.ker_eq, RingHom.mem_ker]
    apply hi
    exact (f.aug_comm x).symm.trans
      ((congrArg T.D.augmentation (RingHom.mem_ker.mp hx)).trans
        ((map_zero T.D.augmentation).trans
          (map_zero (H.X.presheaf.map (homOfLE f.openLE).op).hom).symm))
  obtain ⟨n, hn⟩ := U.factorial_bound
  refine mem_nilradical.mpr ⟨n, ?_⟩
  rw [← U.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx', ← Ideal.mem_bot, ← hn]
  exact Submodule.smul_mem_pointwise_smul _ _ _
    (U.D.B.dividedPowers.dpow_mem_pdFiltration_of_le le_rfl hx')

variable {B : CrystalSpace.{u}} (D : AdicCharts B) (V : FactorialCharts B)
local notation "Sp" => specialFibreSituation B
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "R" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)
local notation "S" => (V.chart.op ⋙ crystallineRings (Sp))

private def quotient (i : Tower) :
    D.rings.obj (op (op ((adicFirst B).obj i.1))) →+* (V.chart.obj (op i)).D.B :=
  (V.identify i).toRingHom.comp
    ((RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)).comp (D.fibre i.1).toRingHom)

private theorem fibre_natural {i j : J} (t : i ⟶ j) :
    (DiagonalChart.completedPDMap (leOfHom t.1) t.2).comp (D.fibre i).toRingHom =
      (D.fibre j).toRingHom.comp ((R).map t.op.op).hom := by
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := D.onto ((adicFirst B).obj i) z
  have h := RingHom.congr_fun (D.natural ((adicFirst B).map t)) x
  have h₁ := RingHom.congr_fun (D.reduce i) x
  have h₂ := RingHom.congr_fun (D.reduce j)
    (DiagonalChart.completedMap B.normalization (leOfHom t.1) t.2 x)
  exact (congrArg (DiagonalChart.completedPDMap (leOfHom t.1) t.2) h₁).trans
    ((RingHom.congr_fun (DiagonalChart.completedReduction_natural B.normalization
      (leOfHom t.1) t.2) x).trans (h₂.symm.trans (congrArg (D.fibre j) h.symm)))

private theorem quotient_natural (hv : V.Compatible) {i j : Tower} (t : i ⟶ j) :
    ((S).map t.op.op).hom.comp (quotient D V i) =
      (quotient D V j).comp ((R).map t.1.op.op).hom := by
  obtain ⟨_, _, _, _, _, h⟩ := V.compatible_iff.mp hv
  refine RingHom.ext fun x => ?_
  exact (RingHom.congr_fun (h t) (D.fibre i.1 x)).trans
    (congrArg ((V.identify j).toRingHom.comp
      (RelativeDiagonal.pdProjection j.1.1 j.1.2 (OrderDual.ofDual j.2)))
      (RingHom.congr_fun (fibre_natural D t.1) x))

private theorem quotient_onto (i : Tower) : Function.Surjective (quotient D V i) := by
  have hp : Function.Surjective
      (RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)) := by
    rw [RelativeDiagonal.pdProjection_def]
    let F := pdSystem (i.1.1.pdEnvelope i.1.2.len).object.dividedPowers
    intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
      (show (i.1.1.pdEnvelope i.1.2.len).object ⧸ F.level (OrderDual.ofDual i.2).val from z)
    exact ⟨F.of x, hx⟩
  exact (V.identify i).surjective.comp (hp.comp (D.fibre i.1).surjective)

private theorem quotient_complete (i : J) :
    Complete (fun k (x : (R).obj (op (op i))) => quotient D V (idx i k) x) := by
  let F := pdSystem (i.1.pdEnvelope i.2.len).object.dividedPowers
  let b (k : ℕ) : (i.1.pdEnvelope i.2.len).object ⧸ F.level (k+1) ≃
      (V.chart.obj (op (idx i k))).D.B :=
    (V.identify (idx i k)).toEquiv
  have he : (fun k (x : (R).obj (op (op i))) => quotient D V (idx i k) x) =
      fun k x => b k ((show F.limit from D.fibre i x).val (k+1)) := by
    funext k x
    rw [quotient, RelativeDiagonal.pdProjection_def]
    rfl
  rw [he]
  exact complete_congr (positive_complete F) (D.fibre i).toEquiv b

private def projections (hv : V.Compatible) : Projections (R) (S) where
  q := quotient D V
  natural := quotient_natural D V hv
  onto := quotient_onto D V
  complete := quotient_complete D V
  nil i k := by
    obtain ⟨_, _, hU, _⟩ := V.compatible_iff.mp hv
    exact kernel_nil (V.chart.map (vert i (Nat.le_succ k)).op)
      ((hU (idx i k)).trans (hU (idx i (k+1))).symm)

end FactorialRings
end Taylor

variable {B : CrystalSpace.{u}} (D : AdicCharts B)
local notation "Sp" => specialFibreSituation B

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A locally free integrable pd quasi-nilpotent
connection determines a Taylor stratification over the first adic level.
The isomorphisms with the associated GB crystal use the prescribed scalar
maps and intertwine every truncation and substitution. -/
public theorem taylorFibre_of_connection (_hc : B.prism.IsICrystalline)
    (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (_qc : M.IsQuasicoherent) (_int : GlobalCris.Integrable conn) (_qn : GlobalCris.QuasiNilpotent M conn)
    (_lf : ∀ C, let c := specialFibreChart B C
      Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M)) :
    ∃ T, IsTaylorFibre D M conn T := by
  obtain ⟨E, ⟨a⟩⟩ := GlobalCris.associatedCrystal_exists (H := Sp) M _qc conn _qn _int
  obtain ⟨V, hv⟩ := factorialCharts_exists B
  have hL := Taylor.finite_factorial a _lf V hv
  obtain ⟨T, hT, e, he⟩ := Taylor.glue (Taylor.projections D V hv) hL
  refine ⟨T, (isTaylorFibre_iff D M conn T).mpr ?_⟩
  exact ⟨hT, E, a, V, hv, e, fun {_ _} t x => he t x⟩

end Masullo.ADIV
