module

public import Masullo.PartIV.Chapter1.IntermediateQuotientActions
public import Mathlib.CategoryTheory.Galois.ContAction
import Masullo.PartIV.Chapter1.IntermediateQuotientStages_Imports

/-! Complete §IV.1.8 (2026-12-13), finite-stage descent and passage to the limit, pp. 399–400. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F

open FintypeCatDiscrete

variable (a : Generator D) {B : Base D} (Δ : Level D)

section ArrowRestriction

private theorem arrow_eq {Q : Presentation D} {U Z' : X M Q.base}
    {f h : LocalCompletion.Arrow Q U Z'} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases ha
  cases hφ
  rfl

private theorem cyclic_le_dense : (cyclic a B).scalars ≤ (Zv B).scalars :=
  Subgroup.zpowers_le.mpr ⟨a.a, rfl⟩

private def denseArrow {Q : Presentation D} (leDense : Q.scalars ≤ (Zv Q.base).scalars)
    {U Z' : X M Q.base} (f : LocalCompletion.Arrow Q U Z') :
    LocalCompletion.Arrow (Zv Q.base) U Z' :=
  ⟨f.a, leDense f.allowed, f.φ, f.coeff, f.point⟩

private theorem cover_eq_of_pulls {Q : Presentation D} {T R : Cover M Q}
    (halg : T.alg = R.alg)
    (hpull : ∀ {U Z' : X M Q.base} (f : LocalCompletion.Arrow Q U Z'),
      HEq (T.pull f) (R.pull f)) : T = R := by
  obtain ⟨⟨t, tp⟩, td⟩ := T
  obtain ⟨⟨r, rp⟩, rd⟩ := R
  change t = r at halg
  subst r
  have he : @tp = @rp := by
    funext U Z' f
    exact eq_of_heq (hpull f)
  cases he
  rfl

end ArrowRestriction

/-- Paper: Complete IV.1.8.2, p. 398. Restrict a discrete cover to the
cyclic subgroup. Its inherited topology on powers is discrete. -/
theorem existsUnique_cyclicCover (Y : W M B) :
    ∃! T : Cover M (cyclic a B), T.alg = Y.alg ∧
      ∀ {U Z' : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z')
        (h : LocalCompletion.Arrow (Zv B) U Z'), f.a = h.a → f.φ = h.φ →
        HEq (T.pull f) (Y.pull h) := by
  let j := fun {U Z' : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z') ↦
    denseArrow (cyclic_le_dense a) f
  let T : Cover M (cyclic a B) :=
    { alg := Y.alg
      pull := fun f ↦ Y.pull (j f)
      descent :=
        { cartesian := fun f ↦ Y.cartesian (j f)
          identity := fun f ↦ Y.identity (j f)
          composition := fun f h k ↦ Y.composition (j f) (j h) (j k)
          continuous := by
            intro U S x
            have h : DiscreteTopology (cyclic a B).scalars := cyclic_discrete a
            have hS : DiscreteTopology S.group := inferInstance
            let _ := moduleTopology U.test.carrier (Y.alg U).obj
            exact continuous_of_discreteTopology } }
  refine ⟨T, ⟨rfl, ?_⟩, ?_⟩
  · intro U Z' f h ha hφ
    exact heq_of_eq (congrArg (fun k ↦ Y.pull k) (arrow_eq ha hφ : j f = h))
  · rintro R ⟨halg, hpull⟩
    exact cover_eq_of_pulls halg (fun f ↦ hpull f (j f) rfl rfl)

/-- Paper: Complete IV.1.8.2, p. 398. The underlying cyclic cover before unit descent. -/
def cyclicCover (Y : W M B) : Cover M (cyclic a B) := (existsUnique_cyclicCover a Y).exists.choose

/-- Identify the cyclic restriction by its section algebras and scalar pullbacks. -/
theorem cyclicCover_eq (Y : W M B) (T : Cover M (cyclic a B)) (halg : T.alg = Y.alg)
    (hpull : ∀ {U Z' : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z')
      (h : LocalCompletion.Arrow (Zv B) U Z'), f.a = h.a → f.φ = h.φ →
      HEq (T.pull f) (Y.pull h)) : cyclicCover a Y = T :=
  (existsUnique_cyclicCover a Y).unique (existsUnique_cyclicCover a Y).exists.choose_spec
    ⟨halg, hpull⟩

section OriginalArrows

private def originalArrow {U Z' : X M B} (u : gamma0 D)
    (f : LiftArrow a (inclusion D) u U Z') : LocalCompletion.Arrow (Zv B) U Z' :=
  ⟨f.arrow.a, by
    have h₁ := cyclic_le_dense a f.allowed
    have h₂ : (inclusion D u).val ∈ (Zv B).scalars := ⟨u.val, rfl⟩
    simpa only [inv_mul_cancel_right] using (Zv B).scalars.mul_mem h₁ h₂,
    f.arrow.φ, f.arrow.coeff, f.arrow.point⟩

end OriginalArrows

/-- Paper: Complete IV.1.8.3, p. 399. The original Γ₀-action on the
cyclic restriction, specified on every arrow of the underlying family. -/
theorem existsUnique_original (Y : W M B) :
    ∃! ρ : Lift (cyclicCover a Y) (inclusion D),
      ∀ {U Z' : X M B} (u : gamma0 D) (f : LiftArrow a (inclusion D) u U Z')
        (h : LocalCompletion.Arrow (Zv B) U Z'), f.arrow.a = h.a → f.arrow.φ = h.φ →
        HEq (ρ.pull u f) (Y.pull h) := by
  obtain ⟨halg, hpull⟩ := (existsUnique_cyclicCover a Y).exists.choose_spec
  unfold cyclicCover
  generalize (existsUnique_cyclicCover a Y).exists.choose = T at halg hpull ⊢
  obtain ⟨⟨t, tp⟩, td⟩ := T
  obtain ⟨⟨y, yp⟩, yc, yi, ym⟩ := Y
  change t = y at halg
  subst t
  let ρ : Lift (⟨⟨y, tp⟩, td⟩ : Cover M (cyclic a B)) (inclusion D) :=
    { pull := fun u f ↦ yp (originalArrow a u f)
      cartesian := fun u f ↦ yc (originalArrow a u f)
      mul := fun u v f h j ↦ ym (originalArrow a u f) (originalArrow a v h)
        (originalArrow a (u * v) j)
      cyclicPull := fun f h ha hφ ↦ (eq_of_heq (hpull h (originalArrow a 1 f) ha.symm hφ.symm)).symm }
  refine ⟨ρ, ?_, ?_⟩
  · intro U Z' u f h ha hφ
    exact heq_of_eq (congrArg (fun k ↦ yp k) (arrow_eq ha hφ : originalArrow a u f = h))
  · intro σ hσ
    obtain ⟨sp, sc, sm, su⟩ := σ
    have h : @sp = @ρ.pull := by
      funext U Z' u f
      exact eq_of_heq (hσ u f (originalArrow a u f) rfl rfl)
    cases h
    rfl

/-- Paper: Complete IV.1.8.3, p. 399. Action of the discrete units on the cyclic cover. -/
def original (Y : W M B) : Lift (cyclicCover a Y) (inclusion D) :=
  (existsUnique_original a Y).exists.choose

/-- Paper: Complete IV.1.8.3, p. 399. The action uses the original scalar pullback. -/
theorem original_apply (Y : W M B) {U Z' : X M B} (u : gamma0 D)
    (f : LiftArrow a (inclusion D) u U Z') (h : LocalCompletion.Arrow (Zv B) U Z')
    (ha : f.arrow.a = h.a) (hφ : f.arrow.φ = h.φ) :
    HEq ((original a Y).pull u f) (Y.pull h) := by
  exact (existsUnique_original a Y).exists.choose_spec u f h ha hφ

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 399. The full stage
of discrete covers admitting continuous extension to Γ_Δ. -/
@[expose] def occurs (a : Generator D) (Δ : Level D) (M : IntegralModel c) (B : Base D) :
    ObjectProperty (W M B) :=
  fun Y ↦ ∃ σ : Lift (cyclicCover a Y) (first Δ),
    σ.ContinuousAction ∧ ExtendsAction (original a Y) σ

section StageRefinement

open Topology

private theorem levelClosure_mono {R N : Level D} (h : R.group ≤ N.group) : L R ≤ L N :=
  Subgroup.topologicalClosure_mono (Subgroup.map_mono h)

private def levelQuotient {R N : Level D} (h : R.group ≤ N.group) : J R →* J N :=
  QuotientGroup.map R.group N.group (MonoidHom.id _) h

private def levelHom {R N : Level D} (h : R.group ≤ N.group) : unitGroup R →* unitGroup N :=
  (((MonoidHom.id _).prodMap (levelQuotient h)).comp (unitGroup R).subtype).codRestrict _ fun x ↦ by
    apply (mem_unitGroup N _).mpr
    have hx := (mem_unitGroup R x.val).mp x.prop
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective R.group x.val.2
    have hr : changeLevel R x.val.2 = QuotientGroup.mk (inclusion D u) :=
      calc
        _ = changeLevel R (modDelta R u) := congrArg (changeLevel R) hu.symm
        _ = _ := changeLevel_apply R u
    have hn : levelQuotient h x.val.2 = modDelta N u :=
      (congrArg (levelQuotient h) hu.symm).trans rfl
    have hq := congrArg
      (QuotientGroup.map (L R) (L N) (MonoidHom.id _) (levelClosure_mono h)) (hx.trans hr)
    exact hq.trans ((changeLevel_apply N u).symm.trans (congrArg (changeLevel N) hn.symm))

private def levelSlice (R N : Level D) (h : L R ≤ L N) : L R →* unitGroup N :=
  ((L R).subtype.prod (1 : L R →* J N)).codRestrict _ fun x ↦
    (unitGroup_kernel N x.val).mpr (h x.prop)

private theorem levelSlice_openEmbedding (R N : Level D) (h : L R ≤ L N) :
    IsOpenEmbedding (levelSlice R N h) := by
  let f := levelSlice R N h
  have hf : Continuous f := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  have he : IsEmbedding f := by
    apply IsEmbedding.of_comp (g := fun z : unitGroup N ↦ z.val.1) hf
      (continuous_fst.comp continuous_subtypeVal)
    exact IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : Set.range f =
      (Subtype.val : unitGroup N → D.units × J N) ⁻¹'
        ((L R : Set D.units) ×ˢ {(1 : J N)}) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.prop, rfl⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨z.val.1, hx⟩, Subtype.ext (Prod.ext rfl (Eq.symm hz))⟩
  rw [hr]
  exact ((L_open R).prod (isOpen_discrete _)).preimage continuous_subtypeVal

private theorem pull_label_eq {P : Type} [Group P] {q : P →* D.units}
    {T : Cover M (cyclic a B)} (σ : Lift T q) {U Z' : X M B}
    {u v : P} (h : u = v) (f : LocalCompletion.Arrow (⟨B, ⊤⟩ : Presentation D) U Z')
    (hu : f.a * (q u).val⁻¹ ∈ (cyclic a B).scalars)
    (hv : f.a * (q v).val⁻¹ ∈ (cyclic a B).scalars) :
    σ.pull u ⟨f, hu⟩ = σ.pull v ⟨f, hv⟩ := by
  subst v
  rfl

private theorem liftArrow_eq {P : Type} [Group P] {q : P →* D.units}
    {u : P} {U Z' : X M B} {f h : LiftArrow a q u U Z'} (he : f.arrow = h.arrow) : f = h := by
  cases f
  cases h
  cases he
  rfl

private def comapLift {G P : Type} [Group G] [Group P] {q : P →* D.units}
    {T : Cover M (cyclic a B)} (σ : Lift T q) (v : G →* P) : Lift T (q.comp v) where
  pull u f := σ.pull (v u) ⟨f.arrow, f.allowed⟩
  cartesian u f := σ.cartesian (v u) ⟨f.arrow, f.allowed⟩
  mul u w f h j ha hφ := by
    have e := σ.mul (v u) (v w) ⟨f.arrow, f.allowed⟩ ⟨h.arrow, h.allowed⟩
      (⟨j.arrow, by rw [← map_mul]; exact j.allowed⟩) ha hφ
    exact (pull_label_eq a σ (map_mul v u w) j.arrow j.allowed _).trans e
  cyclicPull f h ha hφ := by
    have e := σ.cyclicPull ⟨f.arrow, by rw [← map_one v]; exact f.allowed⟩ h ha hφ
    exact (pull_label_eq a σ (map_one v) f.arrow f.allowed _).trans e

-- Continuity on an open subgroup gives continuity on each left coset by the cocycle law.
private theorem continuous_of_open_orbits {G K V : Type} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace V] [SeparatelyContinuousMul G]
    (j : K →* G) (hj : IsOpenEmbedding j) (act : G → V → V)
    (hm : ∀ x k y, act (x * j k) y = act (j k) (act x y))
    (hc : ∀ y, Continuous (fun k ↦ act (j k) y)) (y : V) :
    Continuous (fun x ↦ act x y) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hEmb := (Homeomorph.mulLeft x).isOpenEmbedding.comp hj
  have h := (hc (act x y)).continuousAt (x := (1 : K))
  have hp : ContinuousAt ((fun u ↦ act u y) ∘ (Homeomorph.mulLeft x ∘ j)) (1 : K) := by
    convert h using 1
    exact funext fun k ↦ hm x k y
  simpa only [Function.comp_apply, Homeomorph.coe_mulLeft, map_one, mul_one] using
    hEmb.continuousAt_iff.mp hp

private theorem comapLift_continuous {G P K : Type} [Group G] [Group P] [Group K]
    [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace K] [IsTopologicalGroup G]
    {q : P →* D.units} {T : Cover M (cyclic a B)} (σ : Lift T q)
    (hσ : σ.ContinuousAction) (v : G →* P) (e : K →* G) (he : IsOpenEmbedding e)
    (hve : IsOpenEmbedding (v.comp e)) : (comapLift a σ v).ContinuousAction := by
  intro U S f ha hf hmul hbase y
  let _ := moduleTopology U.test.carrier (T.alg U).obj
  let S' := S.comap e he.continuous
  let j : S' →* S := (e.comp S'.toSubgroup.subtype).codRestrict _ fun x ↦ x.prop
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j S.isOpen.isOpenEmbedding_subtypeVal
      (he.comp S'.isOpen.isOpenEmbedding_subtypeVal)
  let w := v.comp (e.comp S'.toSubgroup.subtype)
  have hw : IsOpenEmbedding w := hve.comp S'.isOpen.isOpenEmbedding_subtypeVal
  let P' : OpenSubgroup P := ⟨w.range, hw.isOpen_range⟩
  let b : S' ≃* P' := MonoidHom.ofInjective hw.injective
  have hb : Continuous b.symm := by
    apply hw.isEmbedding.continuous_iff.mpr
    exact continuous_subtypeVal.congr fun p ↦ (MonoidHom.apply_ofInjective_symm hw.injective p).symm
  have hq (p : P') : v (j (b.symm p)).val = p.val :=
    MonoidHom.apply_ofInjective_symm hw.injective p
  let f' (p : P') : LiftArrow a q p.val U U :=
    ⟨(f (j (b.symm p))).arrow, by rw [← hq p]; exact (f _).allowed⟩
  have hs (z : (T.alg U).obj) :
      Continuous (fun k : S' ↦ (comapLift a σ v).pull (j k).val (f (j k)) z) := by
    have hc := hσ U P' f'
      (fun p ↦ (ha (j (b.symm p))).trans (congrArg (fun x ↦ (q x).val) (hq p)))
      (by
        have h₁ : j (b.symm (1 : P')) = 1 := (congrArg j (map_one b.symm)).trans (map_one j)
        exact (congrArg (fun k ↦ (f k).arrow.φ) h₁).trans hf)
      (fun p r ↦ by
        have hₘ : j (b.symm (p * r)) = j (b.symm p) * j (b.symm r) :=
          (congrArg j (map_mul b.symm p r)).trans (map_mul j _ _)
        exact (congrArg (fun k ↦ (f k).arrow.φ) hₘ).trans (hmul _ _))
      (fun c ↦ (hbase c).comp (hj.continuous.comp hb)) z
    have hbc : Continuous b := hw.continuous.subtype_mk _
    convert hc.comp hbc using 1
    funext k
    have hk : (b k).val = v (j k).val := rfl
    have hh : j (b.symm (b k)) = j k := congrArg j (b.symm_apply_apply k)
    have hArrow : (f' (b k)).arrow = (f (j k)).arrow :=
      congrArg (fun t ↦ (f t).arrow) hh
    refine RingHom.congr_fun ?_ z
    have hAllowed : (f' (b k)).arrow.a * (q (v (j k).val)).val⁻¹ ∈ (cyclic a B).scalars :=
      hArrow.symm ▸ (f (j k)).allowed
    let gk : LiftArrow a q (v (j k).val) U U := ⟨(f (j k)).arrow, (f (j k)).allowed⟩
    have heq : (⟨(f' (b k)).arrow, hAllowed⟩ : LiftArrow a q (v (j k).val) U U) = gk :=
      liftArrow_eq a hArrow
    exact ((pull_label_eq a σ hk (f' (b k)).arrow (f' (b k)).allowed hAllowed).trans
      (congrArg (σ.pull (v (j k).val)) heq)).symm
  refine continuous_of_open_orbits j hj (fun u z ↦ (comapLift a σ v).pull u.val (f u) z)
    (fun x k z ↦ ?_) hs y
  have hScalar : (f (x * j k)).arrow.a = (f x).arrow.a * (f (j k)).arrow.a := by
    rw [ha, ha, ha]
    exact congrArg Subtype.val (map_mul (q.comp v) x.val (j k).val)
  exact RingHom.congr_fun ((comapLift a σ v).mul x.val (j k).val (f x) (f (j k))
    (f (x * j k)) hScalar (hmul x (j k))) z

private theorem occurs_mono {R N : Level D} (h : R.group ≤ N.group) {Y : W M B}
    (hy : occurs a N M B Y) : occurs a R M B Y := by
  obtain ⟨σ, hc, he⟩ := hy
  let v := levelHom h
  let e := levelSlice R R le_rfl
  have hcomp : v.comp e = levelSlice R N (levelClosure_mono h) := by
    exact MonoidHom.ext fun x ↦ Subtype.ext (Prod.ext rfl (map_one (levelQuotient h)))
  have hvEmb : IsOpenEmbedding (v.comp e) := hcomp ▸ levelSlice_openEmbedding R N (levelClosure_mono h)
  refine ⟨comapLift a σ v, comapLift_continuous a σ hc v e (levelSlice_openEmbedding R R le_rfl) hvEmb, ?_⟩
  intro U Z' u f
  exact (he u f : _)

end StageRefinement

/-- Paper: Complete IV.1.8.3, p. 400. Any two covers occur simultaneously at a common stage. -/
theorem common_stage (Y Y' : W M B)
    (hB : B = generic D ∨ (∃ A : ClosureData D, B = geometric A) ∨ B = special D) :
    ∃ N : Level D, occurs a N M B Y ∧ occurs a N M B Y' := by
  obtain ⟨R, hR⟩ := unitlemma (original a Y) hB
  obtain ⟨N, hN⟩ := unitlemma (original a Y') hB
  exact ⟨⟨R.group ⊓ N.group, inferInstance⟩, occurs_mono a inf_le_left hR,
    occurs_mono a inf_le_right hN⟩

variable {A : ClosureData D} (p : Points M A) (i : Locus)

/-- Paper: Complete IV.1.8.3, p. 399. For X_w membership at a stage
is tested by restriction to S before adjoining the continuous action. -/
@[expose] def atStage (a : Generator D) (Δ : Level D) (M : IntegralModel c) (A : ClosureData D) :
    (i : Locus) → ObjectProperty (W M (base A i))
  | .disc => fun Y ↦ occurs a Δ M (special D) ((restrict M (reduce D)).obj Y)
  | .closed => occurs a Δ M (special D)
  | .arith => occurs a Δ M (generic D)
  | .geom => occurs a Δ M (geometric A)
  | .bar => occurs a Δ M (geometricSpecial D)

/-- Paper: Complete IV.1.8.3, p. 400. Refinement to an intersection
retains the descent data for both objects. -/
theorem refinement (Y Z' : W M (base A i)) (N : Level D)
    (hy : atStage a Δ M A i Y) (hz : atStage a N M A i Z') :
    ∃ R : Level D, R.group = Δ.group ⊓ N.group ∧
      atStage a R M A i Y ∧ atStage a R M A i Z' := by
  let R : Level D := ⟨Δ.group ⊓ N.group, inferInstance⟩
  have hΔ : R.group ≤ Δ.group := inf_le_left
  have hN : R.group ≤ N.group := inf_le_right
  refine ⟨R, rfl, ?_⟩
  cases i <;> exact ⟨occurs_mono a hΔ hy, occurs_mono a hN hz⟩

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 399. θ_Γ acts on
the scalar A-torsor by translation after reduction modulo L_Δ. -/
@[expose] def torsorCharacter : Aut (point p i).fiber →* (D.units ⧸ L Δ) :=
  (QuotientGroup.mk' (L Δ)).comp ((localUnits a).comp (thetaY p i)).toMonoidHom

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 399. The finite
A-torsor comes from the scalar cover killing powers of a and L_Δ.
Its translations on the fibre are those of the projected character. -/
theorem finite_torsor :
    ∃ (N : {N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex})
      (_ : ScalarCover M (D := D) N) (e : (Eˣ ⧸ N.val.toSubgroup) ≃* (D.units ⧸ L Δ)),
      (∀ (n : ℤ) (u : D.units),
        e (QuotientGroup.mk (a.localScalar ^ n * u.val)) = QuotientGroup.mk u) ∧
      ∀ γ, e ((thetaY p i γ).val N) = torsorCharacter a Δ p i γ := by
  obtain ⟨b, hb, -⟩ := local_decomposition a
  let q := QuotientGroup.mk' (L Δ)
  let f := q.comp ((MonoidHom.snd (Multiplicative ℤ) D.units).comp b.symm.toMonoidHom)
  have hf (n : ℤ) (u : D.units) : f (a.localScalar ^ n * u.val) = q u := by
    have h := hb (Multiplicative.ofAdd n) u
    exact congrArg (fun t ↦ q t.2) ((congrArg b.symm h).symm.trans (b.symm_apply_apply _))
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (L Δ) r
    exact ⟨a.localScalar ^ (0 : ℤ) * u.val, (hf 0 u).trans hu⟩
  let : DiscreteTopology (D.units ⧸ L Δ) := QuotientGroup.discreteTopology (L_open Δ)
  have hcont : Continuous f := QuotientGroup.continuous_mk.comp
    (continuous_snd.comp b.symm.continuous)
  let N₀ : OpenNormalSubgroup Eˣ :=
    { toSubgroup := f.ker
      isOpen' := (isOpen_discrete ({1} : Set (D.units ⧸ L Δ))).preimage hcont
      isNormal' := inferInstance }
  let e := QuotientGroup.quotientKerEquivOfSurjective f hsurj
  have hL := L_finite Δ
  have hfinite : Finite (Eˣ ⧸ f.ker) := Finite.of_equiv _ e.symm.toEquiv
  let N : {N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex} :=
    ⟨N₀, Subgroup.finiteIndex_of_finite_quotient⟩
  obtain ⟨C⟩ := scalarCover_nonempty M N
  have he (x : Eˣ) : e (QuotientGroup.mk x) = f x := QuotientGroup.kerLift_mk f x
  let : DiscreteTopology (Eˣ ⧸ N.val.toSubgroup) := QuotientGroup.discreteTopology N₀.isOpen'
  have hsub : Continuous (fun z : Hat Eˣ ↦ z.val) := continuous_subtypeVal
  have hleft : Continuous (fun z : Hat Eˣ ↦ e (z.val N)) :=
    (continuous_of_discreteTopology (f := e)).comp ((continuous_apply N).comp hsub)
  have hright : Continuous (fun z : Hat Eˣ ↦ q (localUnits a z)) :=
    QuotientGroup.continuous_mk.comp (localUnits a).continuous_toFun
  have heq := (denseRange_eta Eˣ).equalizer hleft hright (funext fun x ↦ by
    obtain ⟨⟨n, u⟩, rfl⟩ := b.surjective x
    rw [Function.comp_apply, Function.comp_apply, hb, localUnits_apply]
    exact (he _).trans (hf n.toAdd u))
  exact ⟨N, C, e, fun n u ↦ (he _).trans (hf n u), fun γ ↦ congrFun heq (thetaY p i γ)⟩

/-- Paper: Complete (IV.1.8.3.3), p. 400. The stabilizer with its product subspace topology. -/
@[expose] def stage : Subgroup (Aut (point p i).fiber × J Δ) :=
  matching (torsorCharacter a Δ p i) (changeLevel Δ)

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 399. The finite
J-action uses inverse translation for the diagonal scalar convention. -/
@[expose] def onSheets (x : Aut (point p i).fiber × J Δ) (r : D.units ⧸ L Δ) : D.units ⧸ L Δ :=
  torsorCharacter a Δ p i x.1 * r * (changeLevel Δ x.2)⁻¹

/-- Paper: Complete (IV.1.8.3.3), p. 400. The identity sheet has the stated stabilizer. -/
theorem stage_stabilizer (x : Aut (point p i).fiber × J Δ) :
    x ∈ stage a Δ p i ↔ onSheets a Δ p i x 1 = 1 := by
  rw [stage, mem_matching, onSheets, mul_one, mul_inv_eq_one]

/-- Paper: Complete IV.1.8.3, p. 399. Transitivity on the A-torsor. -/
theorem sheets_transitive (r s : D.units ⧸ L Δ) :
    ∃ x, onSheets a Δ p i x r = s := by
  obtain ⟨j, hj⟩ := changeLevel_surjective Δ (s⁻¹ * r)
  refine ⟨(1, j), ?_⟩
  rw [onSheets, hj, map_one, one_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- Paper: Complete (IV.1.8.3.3) (iv:finitestage), p. 400. The category
of covers at this stage is equivalent over finite sets to continuous
sets for the stabilizer. For X_w perform this calculation on S. -/
theorem finitestage (hi : i ≠ .bar) :
    ∃ e : (atStage a Δ M A i).FullSubcategory ≌
        ContAction FintypeCat.{0} (stage a Δ p i),
      Nonempty (e.functor ⋙ forget₂ _ FintypeCat ≅
        (atStage a Δ M A i).ι ⋙ fiber (point p i)) := by sorry

local notation "Ghat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (gamma0 D))
local notation "intU" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (gamma0 D))

section UnitCompletionIndex

private def levelIndex (N : Level D) : FiniteIndexNormalSubgroup (GrpCat.of (gamma0 D)) :=
  FiniteIndexNormalSubgroup.ofSubgroup N.group

private def unitCoordinate (N : Level D) : Ghat →ₜ* J N where
  toMonoidHom := TauCeti.ProfiniteCompletion.coordinateHom (gamma0 D) (levelIndex N)
  continuous_toFun := TauCeti.ProfiniteCompletion.continuous_coordinateHom (gamma0 D) (levelIndex N)

end UnitCompletionIndex

/-- Paper: Complete IV.1.8.3, p. 400. Projection to a given discrete finite unit quotient. -/
theorem existsUnique_reduceUnits (Δ : Level D) :
    ∃! r : Ghat →ₜ* J Δ, ∀ u, r (intU u) = modDelta Δ u := by
  have hr (u : gamma0 D) : unitCoordinate Δ (intU u) = modDelta Δ u :=
    TauCeti.ProfiniteCompletion.coordinateHom_etaFn (gamma0 D) (levelIndex Δ) u
  exact ⟨unitCoordinate Δ, hr, fun f hf ↦
    TauCeti.ProfiniteCompletion.continuousMonoidHom_ext (gamma0 D) fun u ↦ (hf u).trans (hr u).symm⟩

/-- Paper: Complete IV.1.8.3, p. 400. Canonical finite unit projection. -/
def reduceUnits (Δ : Level D) : Ghat →ₜ* J Δ := (existsUnique_reduceUnits Δ).exists.choose

/-- Paper: Complete IV.1.8.3, p. 400. On the dense subgroup the projection is reduction modulo Δ. -/
theorem reduceUnits_apply (u : gamma0 D) : reduceUnits Δ (intU u) = modDelta Δ u := by
  exact (existsUnique_reduceUnits Δ).exists.choose_spec u

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. The two
monodromies on the full subcategory are precisely the two finite-stage coordinates. -/
theorem stage_coordinates (hi : i ≠ .bar) :
    let j := (atStage a Δ M A i).ι
    let Φ := fiber (point p i)
    ∃! e : Aut (j ⋙ Φ) ≃ₜ* stage a Δ p i, ∀ γ : Aut Φ,
      (e (induced j (Iso.refl (j ⋙ Φ)) γ)).val =
        (rightPi (point p i) γ, reduceUnits Δ (globalUnits a (scalar (point p i) γ))) := by sorry

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. Matching pairs
over Γ before restoring the valuation factor. -/
@[expose] def unitLimit : Subgroup (Aut (point p i).fiber × Ghat) :=
  matching ((localUnits a).comp (thetaY p i)).toMonoidHom (unitMap D).toMonoidHom

/-- Paper: Complete IV.1.8.3, p. 400. Transition between the finite
quotients for an inclusion of subgroups. -/
@[expose] def transition {N N' : Level D} (h : N.group ≤ N'.group) : J N →* J N' :=
  QuotientGroup.map N.group N'.group (MonoidHom.id _) h

/-- Paper: Complete IV.1.8.3, p. 400. Coherent stage coordinates preserve
the P(Y) component and reduce the finite label under every refinement. -/
@[expose] def coherent : Subgroup (∀ N : Level D, stage a N p i) :=
  ⨅ (N : Level D) (N' : Level D) (h : N.group ≤ N'.group),
    let fstN := (stage a N p i).subtype.comp (Pi.evalMonoidHom (fun d ↦ ↥(stage a d p i)) N)
    let sndN := (stage a N' p i).subtype.comp (Pi.evalMonoidHom (fun d ↦ ↥(stage a d p i)) N')
    (((MonoidHom.id (Aut (point p i).fiber)).prodMap (transition h)).comp fstN).eqLocus sndN

section StageLimit

private def indexLevel (N : FiniteIndexNormalSubgroup (GrpCat.of (gamma0 D))) : Level D :=
  ⟨N.toSubgroup, N.isFiniteIndex'⟩

private theorem reduceUnits_coordinate (N : Level D) (x : Ghat) :
    reduceUnits N x = x.val (levelIndex N) := by
  have h : reduceUnits N = unitCoordinate N :=
    TauCeti.ProfiniteCompletion.continuousMonoidHom_ext (gamma0 D) fun u ↦
      (reduceUnits_apply N u).trans
        (TauCeti.ProfiniteCompletion.coordinateHom_etaFn (gamma0 D) (levelIndex N) u).symm
  rw [h]
  exact TauCeti.ProfiniteCompletion.coordinateHom_apply (gamma0 D) (levelIndex N) x

private theorem units_reduction (N : Level D) (x : Ghat) :
    changeLevel N (reduceUnits N x) = QuotientGroup.mk (unitMap D x) := by
  have hleft : Continuous (fun x : Ghat ↦ changeLevel N (reduceUnits N x)) :=
    continuous_of_discreteTopology.comp (reduceUnits N).continuous_toFun
  have hright : Continuous (fun x : Ghat ↦ (QuotientGroup.mk (unitMap D x) : D.units ⧸ L N)) :=
    QuotientGroup.continuous_mk.comp (unitMap D).continuous_toFun
  let : DiscreteTopology (D.units ⧸ L N) := QuotientGroup.discreteTopology (L_open N)
  have he := (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of (gamma0 D))).equalizer
    hleft hright (funext fun u ↦ by
      simp only [Function.comp_apply, reduceUnits_apply, changeLevel_apply, unitMap_apply])
  exact congrFun he x

private theorem units_eq_of_reductions {x y : D.units}
    (h : ∀ N : Level D, (QuotientGroup.mk x : D.units ⧸ L N) = QuotientGroup.mk y) : x = y := by
  have hm : (x.val⁻¹ * y.val) ∈ ⨅ n, TauCeti.unitFiltration E n := by
    apply Subgroup.mem_iInf.mpr
    intro n
    let U : OpenSubgroup D.units :=
      ⟨(TauCeti.unitFiltration E n).comap D.units.subtype,
        (TauCeti.isOpen_unitFiltration (K := E) n).preimage continuous_subtypeVal⟩
    obtain ⟨N, hN⟩ := L_cofinal U
    have hz : x⁻¹ * y ∈ L N := QuotientGroup.eq.mp (h N)
    exact (show x⁻¹ * y ∈ U.toSubgroup from hN ▸ hz)
  rw [TauCeti.iInf_unitFiltration, Subgroup.mem_bot] at hm
  exact Subtype.ext (inv_mul_eq_one.mp hm)

private theorem coherent_iff (s : ∀ N : Level D, stage a N p i) :
    s ∈ coherent a p i ↔
      ∀ (R N : Level D) (h : R.group ≤ N.group),
        ((s R).val.1, transition h (s R).val.2) = (s N).val := by
  rw [coherent]
  constructor
  · intro hs R N h
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hs R) N) h
  · intro hs
    exact Subgroup.mem_iInf.mpr fun R ↦ Subgroup.mem_iInf.mpr fun N ↦
      Subgroup.mem_iInf.mpr fun h ↦ hs R N h

private def projectToStage (N : Level D) : unitLimit a p i →ₜ* stage a N p i := by
  let f := ((MonoidHom.id _).prodMap (reduceUnits N).toMonoidHom).comp (unitLimit a p i).subtype
  have hf (x : unitLimit a p i) : f x ∈ stage a N p i := by
    have hx := (mem_matching _ _ _).mp x.prop
    exact (mem_matching _ _ _).mpr
      ((congrArg (QuotientGroup.mk' (L N)) hx).trans (units_reduction N x.val.2).symm)
  refine ⟨f.codRestrict _ hf, ?_⟩
  have hc : Continuous (fun x : unitLimit a p i ↦ (x.val.1, reduceUnits N x.val.2)) :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((reduceUnits N).continuous_toFun.comp (continuous_snd.comp continuous_subtypeVal))
  exact hc.subtype_mk hf

private def projectToCoherent : unitLimit a p i →ₜ* coherent a p i := by
  let f := MonoidHom.pi fun N ↦ (projectToStage a p i N).toMonoidHom
  have hf (x : unitLimit a p i) : f x ∈ coherent a p i := by
    apply (coherent_iff a p i _).mpr
    intro R N h
    have hx := x.val.2.prop (homOfLE (show levelIndex R ≤ levelIndex N from h))
    refine Prod.ext rfl ?_
    have htransition : transition h (x.val.2.val (levelIndex R)) = x.val.2.val (levelIndex N) := hx
    exact (congrArg (transition h) (reduceUnits_coordinate R x.val.2)).trans
      (htransition.trans (reduceUnits_coordinate N x.val.2).symm)
  refine ⟨f.codRestrict _ hf, ?_⟩
  exact (continuous_pi fun N ↦ (projectToStage a p i N).continuous_toFun).subtype_mk hf

private theorem projectToCoherent_injective : Function.Injective (projectToCoherent a p i) := by
  intro x y he
  have hN (N : Level D) : (x.val.1, reduceUnits N x.val.2) = (y.val.1, reduceUnits N y.val.2) :=
    congrArg (fun z : coherent a p i ↦ (z.val N).val) he
  let topLevel : Level D := ⟨⊤, inferInstance⟩
  have hfirst : x.val.1 = y.val.1 :=
    congrArg (fun q : Aut (point p i).fiber × J topLevel ↦ q.1) (hN topLevel)
  refine Subtype.ext (Prod.ext hfirst ?_)
  apply Subtype.ext
  funext N
  have hn := congrArg Prod.snd (hN (indexLevel N))
  rw [reduceUnits_coordinate, reduceUnits_coordinate] at hn
  exact hn

private theorem projectToCoherent_surjective : Function.Surjective (projectToCoherent a p i) := by
  intro s
  let topLevel : Level D := ⟨⊤, inferInstance⟩
  let g := (s.val topLevel).val.1
  have hs := (coherent_iff a p i s.val).mp s.prop
  have hg (N : Level D) : g = (s.val N).val.1 :=
    (congrArg Prod.fst (hs N topLevel le_top)).symm
  let u : Ghat := ⟨fun N ↦ (s.val (indexLevel N)).val.2, fun R N h ↦
    congrArg Prod.snd (hs (indexLevel R) (indexLevel N) h.le)⟩
  have hu (N : Level D) : reduceUnits N u = (s.val N).val.2 := by
    rw [reduceUnits_coordinate]
    cases N
    rfl
  have hm : (g, u) ∈ unitLimit a p i := by
    apply (mem_matching _ _ _).mpr
    apply units_eq_of_reductions
    intro N
    exact (congrArg (torsorCharacter a N p i) (hg N)).trans
      (((mem_matching _ _ _).mp (s.val N).prop).trans
        ((congrArg (changeLevel N) (hu N).symm).trans (units_reduction N u)))
  refine ⟨⟨(g, u), hm⟩, Subtype.ext (funext fun N ↦ Subtype.ext ?_)⟩
  exact Prod.ext (hg N) (hu N)

end StageLimit

/-- Paper: Complete IV.1.8.3, p. 400. Topological inverse limit with
its actual projections to all P(Y) ×_A J. -/
theorem inverse_limit :
    ∃! e : unitLimit a p i ≃ₜ* coherent a p i, ∀ x N,
      ((e x).val N).val = (x.val.1, reduceUnits N x.val.2) := by
  have hclosed : IsClosed (unitLimit a p i : Set (Aut (point p i).fiber × Ghat)) :=
    isClosed_eq (((localUnits a).comp (thetaY p i)).continuous_toFun.comp continuous_fst)
      ((unitMap D).continuous_toFun.comp continuous_snd)
  let : CompactSpace (unitLimit a p i) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let f := projectToCoherent a p i
  have hb : Function.Bijective f := ⟨projectToCoherent_injective a p i,
    projectToCoherent_surjective a p i⟩
  let e := ContinuousMulEquiv.ofBijectiveOfCompact f.toMonoidHom f.continuous_toFun hb
  have he (x) : e x = f x :=
    congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x
  refine ⟨e, fun x N ↦ congrArg (fun z : coherent a p i ↦ (z.val N).val) (he x), ?_⟩
  intro e' he'
  apply DFunLike.ext
  intro x
  exact Subtype.ext (funext fun N ↦ Subtype.ext
    ((he' x N).trans (congrArg (fun z : coherent a p i ↦ (z.val N).val) (he x)).symm))

section ValuationRestoration

local notation "Zhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
local notation "intZ" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "intD" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ)

private theorem globalUnits_eq_snd (d : Dhat ≃ₜ* Zhat × Ghat)
    (hd : ∀ (n : Multiplicative ℤ) (u : gamma0 D),
      d (intD (a.a ^ n.toAdd * u.val)) = (intZ n, intU u)) (x : Dhat) :
    globalUnits a x = (d x).2 := by
  let f := (ContinuousMonoidHom.snd Zhat Ghat).comp d.toContinuousMonoidHom
  have he : globalUnits a = f := by
    apply TauCeti.ProfiniteCompletion.continuousMonoidHom_ext Fˣ
    intro y
    obtain ⟨e, he, -⟩ := global_decomposition a
    obtain ⟨⟨n, u⟩, rfl⟩ := e.surjective y
    rw [he, globalUnits_apply]
    exact (congrArg Prod.snd (hd n u)).symm
  exact DFunLike.congr_fun he x

private theorem localUnits_eq_snd (b : Hat Eˣ ≃ₜ* Zhat × D.units)
    (hb : ∀ (n : Multiplicative ℤ) (u : D.units),
      b (eta Eˣ (a.localScalar ^ n.toAdd * u.val)) = (intZ n, u)) (x : Hat Eˣ) :
    localUnits a x = (b x).2 := by
  obtain ⟨e, he, -⟩ := local_decomposition a
  have hcont : Continuous (fun y ↦ (b y).2) := continuous_snd.comp b.continuous
  have hη (y : Eˣ) : localUnits a (eta Eˣ y) = (b (eta Eˣ y)).2 := by
    obtain ⟨⟨n, u⟩, rfl⟩ := e.surjective y
    rw [he, localUnits_apply, hb]
  exact congrFun ((denseRange_eta Eˣ).equalizer
    (localUnits a).continuous_toFun hcont (funext hη)) x

private def forgetValuation : middle p i →ₜ* unitLimit a p i := by
  let d := (ContinuousMonoidHom.id (Aut (point p i).fiber)).prodMap (globalUnits a)
  let f := d.toMonoidHom.comp (middle p i).subtype
  have hf (x : middle p i) : f x ∈ unitLimit a p i := by
    have hx := (mem_middle p i x.val).mp x.prop
    apply (mem_matching _ _ _).mpr
    exact (congrArg (localUnits a) hx).trans (units_compatible a x.val.2)
  exact ⟨f.codRestrict _ hf, (d.continuous_toFun.comp continuous_subtypeVal).subtype_mk hf⟩

private theorem forgetValuation_coe (x : middle p i) :
    (forgetValuation a p i x).val = (x.val.1, globalUnits a x.val.2) := rfl

private theorem forgetValuation_bijective : Function.Bijective (forgetValuation a p i) := by
  let hsplit := completed_decomposition a
  let d := hsplit.choose
  let b := hsplit.choose_spec.choose
  let l := hsplit.choose_spec.choose_spec.choose
  have hdUnit := globalUnits_eq_snd a d hsplit.choose_spec.choose_spec.choose_spec.1
  have hbUnit := localUnits_eq_snd a b hsplit.choose_spec.choose_spec.choose_spec.2.1
  have hl (u : gamma0 D) : l (intU u) = inclusion D u :=
    hsplit.choose_spec.choose_spec.choose_spec.2.2.1 u
  have hcomp (x) : b (lambdaV F D.v x) = ((d x).1, l (d x).2) :=
    hsplit.choose_spec.choose_spec.choose_spec.2.2.2 x
  have hlmap : l = unitMap D :=
    (existsUnique_unitMap D).unique hl (unitMap_apply (D := D))
  have hvaluation (x : middle p i) : (d x.val.2).1 = (b (thetaY p i x.val.1)).1 :=
    congrArg Prod.fst ((hcomp x.val.2).symm.trans
      (congrArg b ((mem_middle p i x.val).mp x.prop).symm))
  constructor
  · intro x y he
    have hp := (forgetValuation_coe a p i x).symm.trans
      ((congrArg Subtype.val he).trans (forgetValuation_coe a p i y))
    have hfirst : x.val.1 = y.val.1 :=
      congrArg (fun z : Aut (point p i).fiber × Ghat ↦ z.1) hp
    have hsecond : (d x.val.2).2 = (d y.val.2).2 :=
      (hdUnit x.val.2).symm.trans ((congrArg Prod.snd hp).trans (hdUnit y.val.2))
    apply Subtype.ext
    refine Prod.ext hfirst (d.injective (Prod.ext ?_ hsecond))
    rw [hvaluation x, hvaluation y, hfirst]
  · intro x
    let z := d.symm ((b (thetaY p i x.val.1)).1, x.val.2)
    have hz : d z = ((b (thetaY p i x.val.1)).1, x.val.2) := d.apply_symm_apply _
    have hx : (localUnits a) (thetaY p i x.val.1) = unitMap D x.val.2 :=
      (mem_matching _ _ _).mp x.prop
    have hm : (x.val.1, z) ∈ middle p i := by
      apply (mem_middle p i _).mpr
      apply b.injective
      rw [hcomp, hz, hlmap]
      exact Prod.ext rfl ((hbUnit _).symm.trans hx)
    refine ⟨⟨(x.val.1, z), hm⟩, Subtype.ext ?_⟩
    rw [forgetValuation_coe]
    exact Prod.ext rfl ((hdUnit z).trans (congrArg Prod.snd hz))

end ValuationRestoration

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. Restoring
the unique valuation prescribed by θ_Y gives (IV.1.8.1.2). -/
theorem restore_valuation :
    ∃! e : unitLimit a p i ≃ₜ* middle p i, ∀ x,
      ((e x).val.1, globalUnits a (e x).val.2) = x.val := by
  have hm : IsClosed (middle p i : Set (Aut (point p i).fiber ×
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ))) :=
    isClosed_eq ((thetaY p i).continuous_toFun.comp continuous_fst)
      ((lambdaV F D.v).continuous_toFun.comp continuous_snd)
  let : CompactSpace (middle p i) := isCompact_iff_compactSpace.mp hm.isCompact
  let f := forgetValuation a p i
  let e := ContinuousMulEquiv.ofBijectiveOfCompact f.toMonoidHom f.continuous_toFun
    (forgetValuation_bijective a p i)
  have he (x) : e x = f x := congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x
  have hback (x) : f (e.symm x) = x := (he (e.symm x)).symm.trans (e.apply_symm_apply x)
  refine ⟨e.symm, fun x ↦ (forgetValuation_coe a p i (e.symm x)).symm.trans
    (congrArg Subtype.val (hback x)), ?_⟩
  intro e' he'
  apply DFunLike.ext
  intro x
  apply (forgetValuation_bijective a p i).injective
  exact (Subtype.ext ((forgetValuation_coe a p i (e' x)).trans (he' x))).trans (hback x).symm

end Masullo.PartIV.Chapter1.IntermediateQuotient
