module

public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. Affine descent and the universal factorial thickenings. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
universe u v w

open Crystalline

namespace AffineCharts
open ChartDescent
attribute [local instance] CrystalSpace.smooth
section
/-- Extend a compatible evaluation to the divided power envelope. -/
theorem envelope_exists {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u}) (b : B →+* T)
    (hb : L.map b ≤ T.ideal)
    (ha : R₀.dividedPowers.IsDPMorphism T.dividedPowers (b.comp g)) :
    ∃ k : E.object →+* T, k.comp E.algebraMap.toRingHom = b ∧
      E.object.dividedPowers.IsDPMorphism T.dividedPowers k := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom g hL) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv T a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem envelope_hom_ext {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u})
    {k k' : E.object →+* T}
    (hk : E.object.dividedPowers.IsDPMorphism T.dividedPowers k)
    (hk' : E.object.dividedPowers.IsDPMorphism T.dividedPowers k')
    (h : k.comp E.algebraMap.toRingHom = k'.comp E.algebraMap.toRingHom) : k = k' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hk) (.mk' hk') ?_ h)
  have hcomp : k.comp E.structureMap.toRingHom = k'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

/-- Every homomorphism from a ring with the zero PD ideal is a PD morphism. -/
theorem isDPMorphism_bot {R₀ : Type u} [CommRing R₀] (T : DividedPowerRing.{u})
    (h : (botDPRing R₀) →+* T) :
    (botDPRing R₀).dividedPowers.IsDPMorphism T.dividedPowers h := by
  refine ⟨?_, ?_⟩
  · exact (Ideal.map_bot (f := h)).le.trans bot_le
  · intro n x hx
    have hx0 : x = 0 := Ideal.mem_bot.mp hx
    subst hx0
    by_cases hn : n = 0
    · subst hn
      rw [(botDPRing R₀).dividedPowers.dpow_zero (Ideal.zero_mem _), map_one,
        map_zero, T.dividedPowers.dpow_zero (Ideal.zero_mem _)]
    · rw [(botDPRing R₀).dividedPowers.dpow_eval_zero hn, map_zero,
        T.dividedPowers.dpow_eval_zero hn]

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}

local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization
local notation "W" => unopUnop _ ⋙ Cris.structureFunctor (S := S)

/-- A list evaluated at a particular thickening must be over the base and the
residue, and its evaluation must factor at the specified precision. -/
@[expose] def IsEvaluation (ρ : S.R ≃+* Γ(B.scheme, C.U)) (T : Cris S)
    (a : SimplexCategory) (m r : ℕ+) (k : (C.pdEnvelope a.len).object ⟶ T.B) : Prop :=
  k.toRingHom.comp (C.pdEnvelope a.len).structureMap.toRingHom = algebraMap R₀ T.B ∧
    (ρ.toRingHom.comp T.augmentation.toRingHom).comp
        (k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom) =
      MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun v => v.2.val) ∧
    C.precisionIdeal a.len B.normalization m r ≤
      RingHom.ker (k.toRingHom.comp (C.reduction a.len B.normalization))

/-- The tests indexed by a fixed thickening form the fibre of the chart diagram. -/
structure Test (ρ : S.R ≃+* Γ(B.scheme, C.U)) (T : Cris S) where
  a : SimplexCategory
  m : ℕ+
  r : ℕ+
  k : (C.pdEnvelope a.len).object ⟶ T.B
  good : IsEvaluation (B := B) (C := C) ρ T a m r k

variable {T U : Cris S}

local notation "Test₀" => Test (B := B) (C := C) ρ

/-- The whole chart used for a test. -/
@[expose] def Test.site (s : Test₀ T) : PrismaticOpen B.normalization B.toBase :=
  ⟨((C, s.a), (s.m, s.r)), ⊤⟩

private def Test.x (s : Test₀ T) (i : Fin (s.a.len+1)) (v : C.V) : T.B :=
  s.k.toRingHom ((C.pdEnvelope s.a.len).algebraMap.toRingHom (MvPolynomial.X (i,v)))

private theorem Test.over (s : Test₀ T) (i : Fin (s.a.len+1)) (v : C.V) :
    ρ (T.augmentation (s.x i v)) = v.val :=
  (RingHom.congr_fun s.good.2.1 (MvPolynomial.X (i,v))).trans (MvPolynomial.eval₂Hom_X' _ _ _)

/-- Factor the evaluation through the chosen finite quotient. -/
@[expose] def Test.value (s : Test₀ T) : C.coefficient s.a.len B.normalization s.m s.r →+* T.B :=
  Ideal.Quotient.lift _ (s.k.toRingHom.comp (C.reduction s.a.len B.normalization))
    (fun _ hx => s.good.2.2 hx)

/-- View a test as an evaluation of chart sections in the target thickening. -/
@[expose] def pt (s : Test₀ T) : Point O (CommRingCat.of T.B) :=
  ⟨op s.site, s.value.comp (Scheme.ΓSpecIso _).hom.hom⟩

private theorem test_exists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (v : Fin (a.len+1) → C.V → T.B)
    (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ k : (C.pdEnvelope a.len).object ⟶ T.B,
      k.toRingHom.comp (C.pdEnvelope a.len).structureMap.toRingHom = algebraMap R₀ T.B ∧
      k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom =
        MvPolynomial.eval₂Hom (algebraMap R₀ T.B) (fun i => v i.1 i.2) ∧
      (ρ.toRingHom.comp T.augmentation.toRingHom).comp
        (k.toRingHom.comp (C.pdEnvelope a.len).algebraMap.toRingHom) =
          MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun i => i.2.val) := by
  let D := C.pdEnvelope a.len
  let base : (B.ring ⧸ B.prism.I) →+* T.B := algebraMap R₀ T.B
  let b : MvPolynomial (Fin (a.len+1) × C.V) (B.ring ⧸ B.prism.I) →+* T.B :=
    MvPolynomial.eval₂Hom base (fun i => v i.1 i.2)
  let ε := MvPolynomial.eval₂Hom (openScalars B.toBase C.U)
    (fun i : Fin (a.len+1) × C.V => i.2.val)
  have he : (ρ.toRingHom.comp T.augmentation.toRingHom).comp b = ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (congrArg ρ (T.augmentation.commutes z)).trans (RingHom.congr_fun hρ z)
    · intro i
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hv _ _
  have hK : (RingHom.ker ε).map b ≤ T.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← T.ker_eq]
    intro x hx
    exact RingHom.mem_ker.mpr (ρ.injective (((RingHom.congr_fun he x).trans
      (RingHom.mem_ker.mp hx)).trans (map_zero ρ).symm))
  obtain ⟨k, hk, hd⟩ := envelope_exists D T.B b hK (isDPMorphism_bot _ _)
  refine ⟨DividedPowers.DPMorphism.mk' hd, ?_, hk, ?_⟩
  · change k.comp D.structureMap.toRingHom = _
    rw [← D.algebraMap_comp, ← RingHom.comp_assoc, hk]
    exact RingHom.ext (fun z => MvPolynomial.eval₂Hom_C _ _ z)
  · change (ρ.toRingHom.comp T.augmentation.toRingHom).comp (k.comp D.algebraMap.toRingHom) = ε
    rw [hk]
    exact he

private theorem bound (T : Cris S) : ∃ n : ℕ+, (pdSystem T.B.dividedPowers).level n.val = ⊥ := by
  obtain ⟨m,n,h⟩ := T.bounded
  exact ⟨max m n, factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h⟩

private def level (T : Cris S) := (bound T).choose

private theorem make_test (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (m r : ℕ+) (hr : level T ≤ r)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    ∃ k : (C.pdEnvelope a.len).object ⟶ T.B,
      IsEvaluation (B := B) (C := C) ρ T a m r k ∧
      ∀ i j, k.toRingHom ((C.pdEnvelope a.len).algebraMap.toRingHom
        (MvPolynomial.X (i,j))) = v i j := by
  obtain ⟨k, hb, hk, he⟩ := test_exists hρ T a v hv
  refine ⟨k, ⟨hb, he, ?_⟩, fun i j => (RingHom.congr_fun hk (MvPolynomial.X (i,j))).trans
    (MvPolynomial.eval₂Hom_X' _ _ _)⟩
  let q := C.reduction a.len B.normalization
  change C.precisionIdeal a.len B.normalization m r ≤ RingHom.ker (k.toRingHom.comp q)
  rw [DiagonalChart.precisionIdeal]
  refine sup_le ?_ ?_
  · obtain ⟨e, he⟩ := C.discrete_fibre a.len B.normalization
    intro x hx
    have hx' := Ideal.map_mono (Ideal.pow_le_self m.ne_zero) hx
    show k.toRingHom (C.reduction a.len B.normalization x) = 0
    rw [← he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero, map_zero]
  · intro x hx
    have hl := C.reduction_upper a.len B.normalization r (Ideal.mem_map_of_mem q hx)
    have hh := pd_le k.isDPMorphism r.val hl
    have hz : (pdSystem T.B.dividedPowers).level (level T).val = ⊥ := (bound T).choose_spec
    exact Ideal.mem_bot.mp (hz ▸ (pdSystem T.B.dividedPowers).anti
      (show (level T).val ≤ r.val from hr) hh)

/-- Postcomposition along a thickening map again arises from a test. -/
theorem pt_push (s : Test₀ T) (q : T ⟶ U) :
    (pt s).post (D := CommRingCat.of U.B) q.hom.toRingHom ∈
      Set.range (pt (T := U) (ρ := ρ) (C := C)) := by
  obtain ⟨a,m,r,k,hk⟩ := s
  let f := q.hom.toRingHom
  let D := C.pdEnvelope a.len
  let b := k.toRingHom
  have hd : D.object.dividedPowers.IsDPMorphism U.B.dividedPowers (f.comp b) :=
    q.pd.comp _ k.isDPMorphism
  let l : D.object ⟶ U.B := DividedPowers.DPMorphism.mk' hd
  have hl : l.toRingHom = f.comp b := rfl
  have hg : IsEvaluation (B := B) (C := C) ρ U a m r l := by
    have h₁ : b.comp D.structureMap.toRingHom = algebraMap R₀ T.B := hk.1
    have h₂ : (ρ.toRingHom.comp T.augmentation.toRingHom).comp
        (b.comp D.algebraMap.toRingHom) =
        MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun i => i.2.val) := hk.2.1
    refine ⟨?_, ?_, ?_⟩
    · change l.toRingHom.comp D.structureMap.toRingHom = algebraMap R₀ U.B
      rw [hl, RingHom.comp_assoc, h₁]
      exact RingHom.ext q.hom.commutes
    · have hq : U.augmentation.toRingHom.comp f = T.augmentation.toRingHom :=
        congrArg AlgHom.toRingHom q.over
      apply RingHom.ext
      intro x
      exact (congrArg ρ (RingHom.congr_fun hq (b (D.algebraMap.toRingHom x)))).trans
        (RingHom.congr_fun h₂ x)
    · intro x hx
      have hz : b (C.reduction a.len B.normalization x) = 0 := RingHom.mem_ker.mp (hk.2.2 hx)
      exact (congrArg f hz).trans (map_zero f)
  let t : Test₀ U := ⟨a,m,r,l,hg⟩
  let s : Test₀ T := ⟨a,m,r,k,hk⟩
  have h : t.value = f.comp s.value := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    rfl
  refine ⟨t, ?_⟩
  exact congrArg (fun g : C.coefficient a.len B.normalization m r →+* U.B =>
    Point.mk (R := O) (B := CommRingCat.of U.B) (op s.site)
      (g.comp (Scheme.ΓSpecIso _).hom.hom)) h

/-- The scalar square on global sections of spectra is equivalent to the original ring square. -/
theorem spec_square {A₁ A₂ : CommRingCat.{u}} (f : A₁ ⟶ A₂) {D : Type u} [CommRing D]
    (x : A₁ →+* D) (y : A₂ →+* D) :
    (y.comp (Scheme.ΓSpecIso A₂).hom.hom).comp
      ((Spec.map f).appLE ⊤ ⊤ le_top).hom = x.comp (Scheme.ΓSpecIso A₁).hom.hom ↔
    y.comp f.hom = x := by
  have htop : (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
    (Spec.map f).appLE_eq_app
  have he := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality f)
  change (Scheme.ΓSpecIso A₂).hom.hom.comp (Spec.map f).appTop.hom =
    f.hom.comp (Scheme.ΓSpecIso A₁).hom.hom at he
  rw [htop, RingHom.comp_assoc, he, ← RingHom.comp_assoc]
  constructor
  · intro h
    apply RingHom.ext
    intro z
    have hz : (Scheme.ΓSpecIso A₁).hom.hom ((Scheme.ΓSpecIso A₁).inv z) = z :=
      congrArg (fun k => k z) (Scheme.ΓSpecIso A₁).inv_hom_id
    exact (congrArg (y.comp f.hom) hz.symm).trans ((RingHom.congr_fun h _).trans (congrArg x hz))
  · intro h
    rw [h]

/-- The substitution map on the PD envelopes of two lists in a chart. -/
@[expose] def substPD {a b : SimplexCategory} (C : DiagonalChart B.toBase) (θ : a ⟶ b) :=
  (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose

/-- Substitution takes each variable to the variable at the selected position. -/
theorem subst_X {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1)) (v : C.V) :
    substPD C θ ((C.pdEnvelope a.len).algebraMap.toRingHom (MvPolynomial.X (i,v))) =
      (C.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i,v)) := by
  have h := RingHom.congr_fun (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.2
    (MvPolynomial.X (i,v))
  refine h.trans ((congrArg (C.pdEnvelope b.len).algebraMap.toRingHom
    (MvPolynomial.rename_X _ _)).trans ?_)
  have hv : (⟨(B.scheme.presheaf.map (homOfLE C.refines_refl.subset).op) v.val,
      C.refines_refl.members _ v.property⟩ : C.V) = v := by
    apply Subtype.ext
    exact congrArg (fun k => k v.val) (B.scheme.presheaf.map_id (op C.U))
  exact congrArg (fun w : C.V => (C.pdEnvelope b.len).algebraMap.toRingHom
    (MvPolynomial.X (θ.toOrderHom i,w))) hv

private theorem scalar_iff (s t : Test₀ T) (p : (pt s).i ⟶ (pt t).i) :
    (pt t).map.comp ((O).map p).hom = (pt s).map ↔
      t.k.toRingHom.comp (substPD C p.unop.indices.1.2) = s.k.toRingHom := by
  let θ : s.a ⟶ t.a := p.unop.indices.1.2
  let f := DiagonalChart.coefficientMap B.normalization C.refines_refl θ
    (show t.m ≤ s.m from (leOfHom p.unop.indices.2).1)
    (show t.r ≤ s.r from (leOfHom p.unop.indices.2).2)
  refine (spec_square (CommRingCat.ofHom f) s.value t.value).trans ?_
  let q := C.reduction s.a.len B.normalization
  have h : (t.value.comp f).comp (Ideal.Quotient.mk (C.precisionIdeal s.a.len
      B.normalization s.m s.r)) = (t.k.toRingHom.comp (substPD C θ)).comp q := by
    apply RingHom.ext
    intro x
    exact congrArg t.k.toRingHom (RingHom.congr_fun (DiagonalChart.reduction_natural
      B.normalization C.refines_refl θ) x).symm
  have hs : s.value.comp (Ideal.Quotient.mk (C.precisionIdeal s.a.len B.normalization
      s.m s.r)) = s.k.toRingHom.comp q := Ideal.Quotient.lift_comp_mk _ _ _
  constructor
  · intro he
    obtain ⟨e, he'⟩ := C.discrete_fibre s.a.len B.normalization
    have hq : Function.Surjective q := by
      dsimp only [q]
      rw [← he']
      exact e.surjective.comp Ideal.Quotient.mk_surjective
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := hq z
    exact (RingHom.congr_fun h x).symm.trans
      ((RingHom.congr_fun he (Ideal.Quotient.mk (C.precisionIdeal s.a.len B.normalization s.m s.r) x)).trans (RingHom.congr_fun hs x))
  · intro he
    apply Ideal.Quotient.ringHom_ext
    exact h.trans ((congrArg (fun k => RingHom.comp k q) he).trans hs.symm)

private theorem step_coords (s t : Test₀ T) (p : Step (pt s) (pt t))
    (i : Fin (s.a.len+1)) (v : C.V) :
    t.x (p.p.unop.indices.1.2.toOrderHom i) v = s.x i v := by
  let θ : s.a ⟶ t.a := p.p.unop.indices.1.2
  exact (congrArg t.k.toRingHom (subst_X (C := C) θ i v).symm).trans
    (RingHom.congr_fun ((scalar_iff s t p.p).mp p.comm) _)

private def step (s t : Test₀ T) (θ : s.a ⟶ t.a) (hm : t.m ≤ s.m) (hr : t.r ≤ s.r)
    (hx : ∀ i v, t.x (θ.toOrderHom i) v = s.x i v) : Step (pt s) (pt t) := by
  let p : t.site ⟶ s.site :=
    ⟨((𝟙 C, θ), homOfLE (X := (ℕ+ × ℕ+)ᵒᵈ) (x := (s.m,s.r)) (y := (t.m,t.r)) ⟨hm,hr⟩), fun _ _ => trivial⟩
  refine ⟨p.op, (scalar_iff s t p.op).mpr ?_⟩
  change t.k.toRingHom.comp (substPD C θ) = s.k.toRingHom
  apply envelope_hom_ext _ T.B
    (t.k.isDPMorphism.comp _ (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.1)
    s.k.isDPMorphism
  apply MvPolynomial.ringHom_ext
  · intro z
    have hs := RingHom.congr_fun s.good.1 z
    have ht := RingHom.congr_fun t.good.1 z
    have he := RingHom.congr_fun (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.2
      (MvPolynomial.C z)
    rw [← (C.pdEnvelope s.a.len).algebraMap_comp] at hs
    rw [← (C.pdEnvelope t.a.len).algebraMap_comp] at ht
    exact (congrArg t.k.toRingHom (he.trans (congrArg (C.pdEnvelope t.a.len).algebraMap.toRingHom
      (MvPolynomial.rename_C _ _)))).trans (ht.trans hs.symm)
  · rintro ⟨i,v⟩
    exact (congrArg t.k.toRingHom (subst_X (C := C) θ i v)).trans (hx i v)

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

private def liftVar (ρ : S.R ≃+* Γ(B.scheme, C.U)) (T : Cris S) (v : C.V) : T.B :=
  (T.surjective (ρ.symm v.val)).choose

private theorem over_liftVar (T : Cris S) (v : C.V) :
    ρ (T.augmentation (liftVar (B := B) (C := C) ρ T v)) = v.val :=
  (congrArg ρ (T.surjective (ρ.symm v.val)).choose_spec).trans (ρ.apply_symm_apply _)

private def make (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (m r : ℕ+) (hr : level T ≤ r)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) :
    Test₀ T :=
  ⟨a, m, r, (make_test hρ T a m r hr v hv).choose, (make_test hρ T a m r hr v hv).choose_spec.1⟩

private theorem make_x (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (a : SimplexCategory) (m r : ℕ+) (hr : level T ≤ r)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val)
    (i : Fin (a.len+1)) (j : C.V) :
    (make hρ T a m r hr v hv).x i j = v i j :=
  (make_test hρ T a m r hr v hv).choose_spec.2 i j

/-- Every thickening admits a test with two positions. -/
theorem edge_test (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) : ∃ s : Test₀ T, s.a.len = 1 :=
  ⟨make hρ T (.mk 1) 1 (level T) le_rfl (fun _ => liftVar ρ T)
    (fun _ => over_liftVar T), rfl⟩

private def origin (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) : Test₀ T :=
  make hρ T (.mk 0) 1 (level T) le_rfl (fun _ => liftVar ρ T) (fun _ => over_liftVar T)

private def longer (s : Test₀ T) (i : Fin (s.a.len+2)) : C.V → T.B :=
  Fin.cons (α := fun _ => C.V → T.B) (liftVar (C := C) ρ T) s.x i

private theorem longer_over (s : Test₀ T) (i : Fin (s.a.len+2)) (v : C.V) :
    ρ (T.augmentation (longer s i v)) = v.val := by
  cases i using Fin.cases with
  | zero => exact over_liftVar (ρ := ρ) (C := C) T v
  | succ i => exact s.over i v

/-- Join each list to the chosen vertex. The two outside arrows change
precision and the inside arrows include the old list and the new vertex. -/
private def compareLists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (s : Test₀ T) : Join pt (origin hρ T) s :=
  let r := max (level T) s.r
  let l := make hρ T s.a s.m r (le_max_left _ _) s.x s.over
  let b := make hρ T (.mk 0) s.m r (le_max_left _ _)
    (fun _ => liftVar ρ T) (fun _ => over_liftVar T)
  let u := make hρ T (.mk (s.a.len+1)) s.m r (le_max_left _ _) (longer s) (longer_over s)
  { left := l
    right := b
    both := u
    l := step l s (𝟙 s.a) le_rfl (le_max_right _ _)
      (fun i v => (make_x hρ T s.a s.m r (le_max_left _ _) s.x s.over i v).symm)
    r := step b (origin hρ T) (𝟙 _) s.m.pos (le_max_left _ _)
      (fun i v => (make_x hρ T (.mk 0) 1 (level T) le_rfl
        (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).trans
        (make_x hρ T (.mk 0) s.m r (le_max_left _ _)
          (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).symm)
    a := step l u (skip s.a) le_rfl le_rfl (fun i v =>
      (make_x hρ T (.mk (s.a.len+1)) s.m r (le_max_left _ _) (longer s) (longer_over s)
        i.succ v).trans (make_x hρ T s.a s.m r (le_max_left _ _) s.x s.over i v).symm)
    b := step b u (SimplexCategory.const _ _ 0) le_rfl le_rfl (fun i v =>
      (make_x hρ T (.mk (s.a.len+1)) s.m r (le_max_left _ _) (longer s) (longer_over s)
        0 v).trans (make_x hρ T (.mk 0) s.m r (le_max_left _ _)
          (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).symm) }

/-- Enlarging lists connects the tests over each thickening. -/
theorem linked (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) : Linked (pt (T := T) (ρ := ρ) (C := C)) :=
  joined (compareLists hρ)

private theorem arrow_ext {s t : Test₀ T} {p q : (pt s).i ⟶ (pt t).i}
    (h : p.unop.indices.1.2 = q.unop.indices.1.2) : p = q :=
  Quiver.Hom.unop_inj ((PrismaticOpen.Hom.eq_iff _ _).mpr
    (Prod.ext (Prod.ext (Subsingleton.elim _ _) h) (Subsingleton.elim _ _)))

/-- The compatible comparisons identify all tests over a thickening. -/
theorem fibre (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (T : Cris S) (F : PresheafOfModulesOfCommRing.{u} O) (hF : FiniteCartesian O F) :
    Nonempty (Fibre F (pt (T := T) (ρ := ρ) (C := C))) := by
  apply contracted hF (compareLists hρ)
  intro s t p
  let θ : s.a ⟶ t.a := p.p.unop.indices.1.2
  have hm : t.m ≤ s.m := (leOfHom p.p.unop.indices.2).1
  have hr : max (level T) t.r ≤ max (level T) s.r :=
    max_le_max le_rfl (leOfHom p.p.unop.indices.2).2
  let c := compareLists hρ (T := T)
  have hl (i : Fin (s.a.len+1)) (v : C.V) :
      (c t).left.x (θ.toOrderHom i) v = (c s).left.x i v :=
    (make_x hρ T t.a t.m (max (level T) t.r) (le_max_left _ _) t.x t.over
      (θ.toOrderHom i) v).trans ((step_coords s t p i v).trans
        (make_x hρ T s.a s.m (max (level T) s.r) (le_max_left _ _) s.x s.over i v).symm)
  have hb (i : Fin (s.a.len+2)) (v : C.V) :
      (c t).both.x ((prepend θ).toOrderHom i) v = (c s).both.x i v := by
    refine (make_x hρ T (.mk (t.a.len+1)) t.m (max (level T) t.r) (le_max_left _ _)
      (longer t) (longer_over t) ((prepend θ).toOrderHom i) v).trans
      (Eq.trans ?_ (make_x hρ T (.mk (s.a.len+1)) s.m (max (level T) s.r) (le_max_left _ _)
        (longer s) (longer_over s) i v).symm)
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact step_coords s t p i v
  have hrr (i : Fin 1) (v : C.V) : (c t).right.x i v = (c s).right.x i v :=
    (make_x hρ T (.mk 0) t.m (max (level T) t.r) (le_max_left _ _)
      (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).trans
      (make_x hρ T (.mk 0) s.m (max (level T) s.r) (le_max_left _ _)
        (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).symm
  refine ⟨step _ _ θ hm hr hl, step _ _ (𝟙 _) hm hr hrr, step _ _ (prepend θ) hm hr hb,
    ?_, ?_, ?_, ?_⟩
  · apply arrow_ext
    exact (Category.id_comp θ).trans (Category.comp_id θ).symm
  · apply arrow_ext
    rfl
  · apply arrow_ext
    rfl
  · apply arrow_ext
    exact (Category.id_comp _).symm

end

section Values
variable {K : Type v} [Category.{w} K] {R : Kᵒᵖ ⥤ CommRingCat.{u}}
  {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

/-- Compatible identifications of a crystal with the evaluations of a coefficient,
indexed by a single type of tests over varying thickenings. -/
@[expose] def Values {L : Type*} (T : L → Cris S) (j : L → K)
    (r : ∀ t, R.obj (op (j t)) →+* (T t).B) (F : PresheafOfModulesOfCommRing.{u} R)
    (E : Crystal S) :=
  { value : ∀ t, (ModuleCat.extendScalars (r t)).obj (F.obj (op (j t))) ≅ E.value (T t) //
    ∀ (s t : L) (p : j t ⟶ j s) (q : T s ⟶ T t)
      (_h : (r t).comp (R.map p.op).hom = q.hom.toRingHom.comp (r s)) (x : F.obj (op (j s))),
    ((ModuleCat.extendRestrictScalarsAdj (r t)).homEquiv _ _ (value t).hom) (F.map p.op x) =
      E.obj.map q.op.op (((ModuleCat.extendRestrictScalarsAdj (r s)).homEquiv _ _ (value s).hom) x) }

end Values

section AffineComparison
variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization
local notation "W" => unopUnop _ ⋙ Cris.structureFunctor (S := S)
local notation "Test₀" => Test (B := B) (C := C) ρ
local notation "L" => FibreTest B C S ρ

/-- Forget the indexing by a fixed thickening. -/
@[expose] def Test.raw {T : Cris S} (s : Test₀ T) : L :=
  ⟨⟨s.a, s.m, s.r, T, s.k⟩, isFibreTest_iff.mpr s.good⟩

private def unpack (t : L) : Test₀ t.tuple.thick :=
  ⟨t.tuple.degree, t.tuple.m, t.tuple.r, t.tuple.evaluation, isFibreTest_iff.mp t.compatible⟩

variable [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R]

/-- Reindex the evaluation points by the fibres of the map to thickenings. -/
@[expose] def points (j : L → PrismaticOpen B.normalization B.toBase)
    (r : ∀ t, (O).obj (op (j t)) →+* t.tuple.thick.B) (T : Cris S) (s : Test₀ T) :
    Point O (CommRingCat.of T.B) :=
  ⟨op (j s.raw), r s.raw⟩

variable (j : FibreTest B C S ρ → PrismaticOpen B.normalization B.toBase)
  (r : ∀ t, (PrismaticOpen.crystalRings B.toBase B.normalization).obj (op (j t)) →+* t.tuple.thick.B)

private def evaluations (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (hr : ∀ T, points (B := B) (C := C) (S := S) (ρ := ρ) j r T = pt (T := T) (ρ := ρ) (C := C)) :
    Charts O (W) (fun Y => Test₀ Y.unop.unop) where
  pt Y := points (B := B) (C := C) (S := S) (ρ := ρ) j r Y.unop.unop
  base Y := (edge_test (B := B) (C := C) (S := S) (ρ := ρ) hρ Y.unop.unop).choose
  linked Y := by rw [hr]; exact linked (B := B) (C := C) (S := S) (ρ := ρ) hρ _
  push q s := by rw [hr, hr]; exact pt_push (B := B) (C := C) (S := S) (ρ := ρ) s q.unop.unop

local notation "V" => Values (R := O) (S := S) (fun t : L => t.tuple.thick) j r

private def realize (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (hr : ∀ T, points (B := B) (C := C) (S := S) (ρ := ρ) j r T = pt (T := T) (ρ := ρ) (C := C))
    {F : PresheafOfModulesOfCommRing.{u} O} {E : Crystal S} (P : V F E) :
    Realization (evaluations (B := B) (C := C) (S := S) (ρ := ρ) j r hρ hr) F E.obj where
  e _ i := P.val (Test.raw (B := B) (C := C) (S := S) (ρ := ρ) i)
  compat q i k a x :=
    (P.property (Test.raw (B := B) (C := C) (S := S) (ρ := ρ) i)
      (Test.raw (B := B) (C := C) (S := S) (ρ := ρ) k) a.p.unop q.unop.unop a.comm x).symm

/-- The compatible values on lists of lifts descend to a finite projective crystal. -/
theorem existence (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (hr : ∀ T, points (B := B) (C := C) (S := S) (ρ := ρ) j r T = pt (T := T) (ρ := ρ) (C := C))
    {F : PresheafOfModulesOfCommRing.{u} O} (hF : FiniteCartesian O F) :
    ∃ E : Crystal S, Nonempty (V F E) ∧
      (∀ T : Cris S, Module.Finite T.B (E.value T) ∧ Module.Projective T.B (E.value T)) := by
  have h (Y) : Nonempty (Fibre F ((evaluations (B := B) (C := C) (S := S) (ρ := ρ) j r hρ hr).pt Y)) := by
    change Nonempty (Fibre F (points (B := B) (C := C) (S := S) (ρ := ρ) j r Y.unop.unop))
    rw [hr]
    exact fibre (B := B) (C := C) (S := S) (ρ := ρ) hρ _ _ hF
  obtain ⟨E, hE, ⟨P⟩⟩ := descend (evaluations (B := B) (C := C) (S := S) (ρ := ρ) j r hρ hr) hF h
  let G : Crystal S := ⟨E, fun {_ _} q => by
    have hc := hE.2 q.op.op
    rw [chartPullback_eq] at hc
    exact hc⟩
  refine ⟨G, ⟨⟨fun t => P.e (op (op t.tuple.thick)) (unpack t), ?_⟩⟩, fun T => hE.1 (op (op T))⟩
  intro s t p q hp x
  exact (P.compat q.op.op (unpack s) (unpack t) ⟨p.op, hp⟩ x).symm

/-- Two such descents are uniquely isomorphic over all tests. -/
theorem uniqueness (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (hr : ∀ T, points (B := B) (C := C) (S := S) (ρ := ρ) j r T = pt (T := T) (ρ := ρ) (C := C))
    {F : PresheafOfModulesOfCommRing.{u} O} (hF : FiniteCartesian O F)
    {E E' : Crystal S} (P : V F E) (P' : V F E') :
    ∃! e : E ≅ E', ∀ t : L, (P.1 t).hom ≫
      e.hom.hom.app (op (op t.tuple.thick)) = (P'.1 t).hom := by
  obtain ⟨e, he, _⟩ := ChartDescent.compare hF
    (realize (B := B) (C := C) (S := S) (ρ := ρ) j r hρ hr P) (realize (B := B) (C := C) (S := S) (ρ := ρ) j r hρ hr P')
  refine ⟨ObjectProperty.isoMk _ e, fun t => he (op (op t.tuple.thick)) (unpack t), fun e' he' => ?_⟩
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro Y
  let t : Test₀ Y.unop.unop := (evaluations (B := B) (C := C) (S := S) (ρ := ρ) j r hρ hr).base Y
  exact (cancel_epi (P.val t.raw).hom).mp ((he' t.raw).trans (he Y t).symm)

end AffineComparison

end AffineCharts

namespace FactorialCharts

section
open scoped Pointwise
variable {R₀ : Type u} [CommRing R₀] {S : CrisBase (botDPRing R₀)}

/-- An augmented divided power ring together with its factorial quotient. -/
private theorem quotient_exists (D : DividedPowerRing.{u})
    (a : (botDPRing R₀) →+* D) (b : D →+* S.R)
    (ha : b.comp a = algebraMap (botDPRing R₀) S.R)
    (hs : Function.Surjective b) (hk : RingHom.ker b = D.ideal) (n : ℕ+) :
    ∃ (Y : Cris S) (π : D ⟶ Y.B),
      Function.Surjective π.toRingHom ∧
      RingHom.ker π.toRingHom = (pdSystem D.dividedPowers).level n.val ∧
      π.toRingHom.comp a = algebraMap (botDPRing R₀) Y.B ∧
      Y.augmentation.toRingHom.comp π.toRingHom = b ∧
      Y.B.ideal = D.ideal.map π.toRingHom ∧
      (pdSystem Y.B.dividedPowers).level n.val = ⊥ := by
  let k := truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  have h := truncationIdeal_isSubDPIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  let T := Cris.pdQuotient D (.mk' h)
  let q : D →+* T := Ideal.Quotient.mk k
  have hq : D.dividedPowers.IsDPMorphism T.dividedPowers q :=
    DividedPowers.Quotient.isDPMorphism D.dividedPowers
      ((inf_eq_left.mpr h.isSubideal).symm ▸ h)
  let p : T →+* S.R := Ideal.Quotient.lift k b (fun _ hx =>
    RingHom.mem_ker.mp (hk.symm ▸ h.isSubideal hx))
  have hp : p.comp q = b := rfl
  have hq' : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker p = T.ideal := by
    have hm := RingHom.comap_ker p q
    rw [hp, hk] at hm
    exact (Ideal.map_comap_of_surjective q hq' _).symm.trans (congrArg (Ideal.map q) hm)
  let : Algebra (botDPRing R₀) T := (q.comp a).toAlgebra
  have hc : DividedPowerRing.IsCompatible (botDPRing R₀) T (q.comp a) := by
    have hd := AffineCharts.isDPMorphism_bot T (q.comp a)
    have he : T.ideal + (botDPRing R₀).ideal.map (q.comp a) = T.ideal :=
      Ideal.add_eq_sup.trans (sup_eq_left.mpr hd.ideal_comp)
    show ∃ δ : DividedPowers (T.ideal + (botDPRing R₀).ideal.map (q.comp a)), _
    rw [he]
    exact ⟨_, hd, (DividedPowers.DPMorphism.id _).isDPMorphism⟩
  have ht : (pdSystem T.dividedPowers).level n.val = ⊥ := by
    have hi : T.ideal = D.ideal.map q := rfl
    change (n.val.factorial : T) • T.dividedPowers.pdFiltration n = ⊥
    rw [← hq.map_pdFiltration_eq hi.symm n, ← map_natCast q, ← Ideal.map_pointwise_smul]
    exact Ideal.map_quotient_self _
  let Y : Cris S := {
    B := T
    compatible := hc
    augmentation := { toRingHom := p, commutes' := fun z => RingHom.congr_fun ha z }
    surjective := fun x => by obtain ⟨y, hy⟩ := hs x; exact ⟨q y, hy⟩
    ker_eq := hker
    bounded := ⟨⟨n.val.factorial, Nat.factorial_pos _⟩, n, ht⟩ }
  exact ⟨Y, .mk' hq, hq', Ideal.mk_ker, rfl, hp, rfl, ht⟩

private theorem factor {D T U : DividedPowerRing.{u}}
    (π : D ⟶ T) (hs : Function.Surjective π.toRingHom)
    (hid : T.ideal = D.ideal.map π.toRingHom) (k : D ⟶ U)
    (hk : RingHom.ker π.toRingHom ≤ RingHom.ker k.toRingHom) :
    ∃ q : T →+* U, T.dividedPowers.IsDPMorphism U.dividedPowers q ∧
      q.comp π.toRingHom = k.toRingHom := by
  let p := Ideal.Quotient.lift _ k.toRingHom (fun _ h => RingHom.mem_ker.mp (hk h))
  let r := RingHom.quotientKerEquivOfSurjective hs
  let q := p.comp r.symm.toRingHom
  have he : q.comp π.toRingHom = k.toRingHom := by
    apply RingHom.ext
    intro x
    have hx : r (Ideal.Quotient.mk _ x) = π.toRingHom x :=
      RingHom.quotientKerEquivOfSurjective_apply_mk hs x
    exact congrArg p (r.symm_apply_eq.mpr hx.symm)
  refine ⟨q, DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ hid π.isDPMorphism ?_, he⟩
  rw [he]
  exact k.isDPMorphism

end
/-- Augmentations killing the PD ideal agree if they agree on the original algebra. -/
theorem augmentation_ext {A : DividedPowerRing.{u}} {P : Type u} [CommRing P] {f : A →+* P}
    {L : Ideal P} {hL : A.ideal.map f ≤ L} (E : DividedPowerEnvelope A f L hL)
    {R : Type*} [CommRing R] (u v : E.object →+* R)
    (hu : E.object.ideal ≤ RingHom.ker u) (hv : E.object.ideal ≤ RingHom.ker v)
    (h : u.comp E.algebraMap.toRingHom = v.comp E.algebraMap.toRingHom) : u = v := by
  obtain ⟨_, p, hp, _, _, hker, _⟩ := dividedPowerEnvelope_factorization A f L hL E
  refine RingHom.ext fun d => ?_
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (p d)
  have hd0 : p (d - E.algebraMap.toRingHom q) = 0 := by
    rw [map_sub, ← RingHom.comp_apply p, hp, hq, sub_self]
  have hd : d - E.algebraMap.toRingHom q ∈ RingHom.ker p := RingHom.mem_ker.mpr hd0
  rw [hker] at hd
  have e : d = E.algebraMap.toRingHom q + (d - E.algebraMap.toRingHom q) := by ring
  rw [e, map_add, map_add, RingHom.mem_ker.mp (hu hd), RingHom.mem_ker.mp (hv hd),
    ← RingHom.comp_apply u, ← RingHom.comp_apply v, h]

section
attribute [local instance] CrystalSpace.smooth
variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
  {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "J" => SimplexCategory × ℕ+ᵒᵈ

private structure Rep (C : DiagonalChart B.toBase) (ρ : S.R ≃+* Γ(B.scheme, C.U)) (i : J) where
  Y : Cris S
  π : (C.pdEnvelope i.1.len).object ⟶ Y.B
  surj : Function.Surjective π.toRingHom
  ker : RingHom.ker π.toRingHom =
    (pdSystem (C.pdEnvelope i.1.len).object.dividedPowers).level (OrderDual.ofDual i.2).val
  scalar : π.toRingHom.comp (C.pdEnvelope i.1.len).structureMap.toRingHom = algebraMap R₀ Y.B
  aug : (ρ.toRingHom.comp Y.augmentation.toRingHom).comp
      (π.toRingHom.comp (C.pdEnvelope i.1.len).algebraMap.toRingHom) =
    MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun x => x.2.val)
  ideal : Y.B.ideal = (C.pdEnvelope i.1.len).object.ideal.map π.toRingHom
  bound : (pdSystem Y.B.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥

private theorem rep_exists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (i : J) : Nonempty (Rep C ρ i) := by
  let D := C.pdEnvelope i.1.len
  obtain ⟨ε, hs, hk, hp⟩ := DiagonalChart.pdEnvelope_residue C i.1.len
  let b := ρ.symm.toRingHom.comp ε
  have ha : b.comp D.structureMap.toRingHom = algebraMap R₀ S.R := by
    apply RingHom.ext
    intro z
    rw [← D.algebraMap_comp, RingHom.comp_apply, RingHom.comp_apply]
    apply ρ.injective
    change ρ (ρ.symm (ε _)) = _
    rw [RingEquiv.apply_symm_apply]
    exact (RingHom.congr_fun hp (MvPolynomial.C z)).trans
      ((MvPolynomial.eval₂Hom_C _ _ _).trans (RingHom.congr_fun hρ z).symm)
  obtain ⟨Y, π, hπ, hker, ha', hb, hid, ht⟩ := quotient_exists (S := S) D.object
    D.structureMap.toRingHom b ha (ρ.symm.surjective.comp hs)
    ((RingHom.ker_comp_of_injective ε (f := ρ.symm.toRingHom) ρ.symm.injective).trans hk) (OrderDual.ofDual i.2)
  refine ⟨⟨Y, π, hπ, hker, ha', ?_, hid, ht⟩⟩
  apply RingHom.ext
  intro x
  exact (congrArg ρ (RingHom.congr_fun hb (D.algebraMap.toRingHom x))).trans
    ((ρ.apply_symm_apply _).trans (RingHom.congr_fun hp x))

variable {i j : J}

private def coord (P : Rep C ρ i) (k : Fin (i.1.len+1)) (v : C.V) : P.Y.B :=
  P.π.toRingHom ((C.pdEnvelope i.1.len).algebraMap.toRingHom (MvPolynomial.X (k,v)))

private theorem coord_over (P : Rep C ρ i) (k : Fin (i.1.len+1)) (v : C.V) :
    ρ (P.Y.augmentation (coord P k v)) = v.val :=
  (RingHom.congr_fun P.aug (MvPolynomial.X (k,v))).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem coord_ext (P : Rep C ρ i) {T : Cris S} {g h : P.Y ⟶ T}
    (w : ∀ k v, g.hom (coord P k v) = h.hom (coord P k v)) : g = h := by
  have he : g.hom.toRingHom.comp P.π.toRingHom = h.hom.toRingHom.comp P.π.toRingHom := by
    apply AffineCharts.envelope_hom_ext (C.pdEnvelope i.1.len) T.B
      (g.pd.comp _ P.π.isDPMorphism) (h.pd.comp _ P.π.isDPMorphism)
    apply MvPolynomial.ringHom_ext
    · intro z
      have hb := RingHom.congr_fun P.scalar z
      rw [← (C.pdEnvelope i.1.len).algebraMap_comp] at hb
      change g.hom (P.π.toRingHom _) = h.hom (P.π.toRingHom _)
      exact (congrArg g.hom hb).trans ((g.hom.commutes z).trans
        ((h.hom.commutes z).symm.trans (congrArg h.hom hb).symm))
    · exact fun x => w x.1 x.2
  apply Cris.Hom.ext
  apply AlgHom.toRingHom_injective
  exact RingHom.ext fun x => by
    obtain ⟨y,rfl⟩ := P.surj x
    exact RingHom.congr_fun he y

private theorem coords_exist (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (P : Rep C ρ i) (T : Cris S)
    (ht : (pdSystem T.B.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥)
    (v : Fin (i.1.len+1) → C.V → T.B) (hv : ∀ k a, ρ (T.augmentation (v k a)) = a.val) :
    ∃ g : P.Y ⟶ T, ∀ k a, g.hom (coord P k a) = v k a := by
  obtain ⟨k, hb, hk, he⟩ := AffineCharts.test_exists hρ T i.1 v hv
  have hker : RingHom.ker P.π.toRingHom ≤ RingHom.ker k.toRingHom := by
    rw [P.ker]
    intro x hx
    exact Ideal.mem_bot.mp (ht ▸ pd_le k.isDPMorphism (OrderDual.ofDual i.2).val hx)
  obtain ⟨q, hq, hw⟩ := factor P.π P.surj P.ideal k hker
  have hs : q.comp (algebraMap R₀ P.Y.B) = algebraMap R₀ T.B := by
    rw [← P.scalar, ← RingHom.comp_assoc, hw, hb]
  let g : P.Y.B →ₐ[R₀] T.B := {toRingHom := q, commutes' := RingHom.congr_fun hs}
  have zero {U : Cris S} (m : (C.pdEnvelope i.1.len).object ⟶ U.B) :
      (C.pdEnvelope i.1.len).object.ideal ≤
        RingHom.ker ((ρ.toRingHom.comp U.augmentation.toRingHom).comp m.toRingHom) := by
    intro x hx
    have hu : m.toRingHom x ∈ U.B.ideal :=
      m.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hx)
    have hu := U.ker_eq.ge hu
    exact RingHom.mem_ker.mpr ((congrArg ρ (RingHom.mem_ker.mp hu)).trans (map_zero ρ))
  have ho : T.augmentation.comp g = P.Y.augmentation := by
    have eq := augmentation_ext (C.pdEnvelope i.1.len) _ _ (zero (U := T) k)
      (zero (U := P.Y) P.π) (he.trans P.aug.symm)
    apply AlgHom.toRingHom_injective
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := P.surj x
    apply ρ.injective
    exact (congrArg (ρ.toRingHom.comp T.augmentation.toRingHom)
      (RingHom.congr_fun hw y)).trans (RingHom.congr_fun eq y)
  refine ⟨⟨g, hq, ho⟩, fun j a => ?_⟩
  exact (RingHom.congr_fun hw ((C.pdEnvelope i.1.len).algebraMap.toRingHom (MvPolynomial.X (j,a)))).trans
    ((RingHom.congr_fun hk (MvPolynomial.X (j,a))).trans (MvPolynomial.eval₂Hom_X' _ _ _))

private theorem map_exists (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (P : Rep C ρ i) (Q : Rep C ρ j) (t : i ⟶ j) :
    ∃ g : P.Y ⟶ Q.Y, ∀ k a, g.hom (coord P k a) = coord Q (t.1.toOrderHom k) a := by
  have h : OrderDual.ofDual j.2 ≤ OrderDual.ofDual i.2 := leOfHom t.2
  exact coords_exist hρ P Q.Y (le_bot_iff.mp (((pdSystem Q.Y.B.dividedPowers).anti
    (show (OrderDual.ofDual j.2).val ≤ (OrderDual.ofDual i.2).val from h)).trans Q.bound.le))
    (fun k => coord Q (t.1.toOrderHom k)) (fun k => coord_over Q _)

private def diagram (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U)
    (P : ∀ i : J, Rep C ρ i) : J ⥤ Cris S where
  obj i := (P i).Y
  map {i j} t := (map_exists hρ (P i) (P j) t).choose
  map_id i := coord_ext (P i) (fun k a => (map_exists hρ (P i) (P i) (𝟙 i)).choose_spec k a)
  map_comp {i j l} p q := by
    apply coord_ext (P i)
    intro k a
    exact ((map_exists hρ (P i) (P l) (p ≫ q)).choose_spec k a).trans
      ((congrArg (map_exists hρ (P j) (P l) q).choose.hom
        ((map_exists hρ (P i) (P j) p).choose_spec k a)).trans
          ((map_exists hρ (P j) (P l) q).choose_spec (p.1.toOrderHom k) a)).symm

section
variable {I : Type*} [Category I]

/-- A comparison with a fixed object via two refinements and a common list. -/
private structure Zig (o i : I) where
  left : I
  right : I
  both : I
  l : left ⟶ i
  r : right ⟶ o
  a : left ⟶ both
  b : right ⟶ both

private theorem connected {o : I} (c : ∀ i, Zig o i) : IsConnected I := by
  have : Nonempty I := ⟨o⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h
  have ht (i : I) : F i = F o :=
    (h (c i).l).symm.trans ((h (c i).a).trans ((h (c i).b).symm.trans (h (c i).r)))
  exact fun s t => (ht s).trans (ht t).symm

private theorem contract {D : Type*} [Category D] (F : I ⥤ D)
    [∀ {x y} (p : x ⟶ y), IsIso (F.map p)] {o : I} (c : ∀ i, Zig o i)
    (hc : ∀ i j (p : i ⟶ j),
      ∃ (l : (c i).left ⟶ (c j).left) (r : (c i).right ⟶ (c j).right)
        (b : (c i).both ⟶ (c j).both),
        (c i).l ≫ p = l ≫ (c j).l ∧ (c i).a ≫ b = l ≫ (c j).a ∧
        (c i).b ≫ b = r ≫ (c j).b ∧ (c i).r = r ≫ (c j).r) :
    ∃ (B : D) (e : ∀ i, F.obj i ≅ B), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom := by
  let e i := (asIso (F.map (c i).l)).symm ≪≫ asIso (F.map (c i).a) ≪≫
    (asIso (F.map (c i).b)).symm ≪≫ asIso (F.map (c i).r)
  refine ⟨F.obj o, e, ?_⟩
  intro i j p
  obtain ⟨l, r, b, hl, ha, hb, hr⟩ := hc i j p
  have sq {x y z w : I} (f : x ⟶ y) (g : y ⟶ w) (h : x ⟶ z) (k : z ⟶ w) (hs : f ≫ g = h ≫ k) :
      asIso (F.map f) ≪≫ asIso (F.map g) = asIso (F.map h) ≪≫ asIso (F.map k) :=
    Iso.ext ((F.map_comp f g).symm.trans ((congrArg F.map hs).trans (F.map_comp h k)))
  have eq : asIso (F.map p) ≪≫ e j = e i := ChartDescent.square_chain _ _ _ _ _ _ _ _ _ _ _ _
    (sq _ _ _ _ hl) (sq _ _ _ _ ha) (sq _ _ _ _ hb) ((congrArg F.map hr).trans (F.map_comp _ _))
  exact congrArg Iso.hom eq
end

open AffineCharts (level skip prepend liftVar over_liftVar)

private structure Family (C : DiagonalChart B.toBase) (ρ : S.R ≃+* Γ(B.scheme, C.U)) where
  h : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U
  P : ∀ i : J, Rep C ρ i

variable {T : Cris S}
local notation "I" W:max T:max => CostructuredArrow (Functor.op (Functor.op (diagram (Family.h W) (Family.P W)))) (op (op T))

private def val (W : Family C ρ) (s : I W T) (k : Fin (s.left.unop.unop.1.len+1)) (v : C.V) : T.B :=
  s.hom.unop.unop.hom (coord (W.P s.left.unop.unop) k v)

private theorem val_over (W : Family C ρ) (s : I W T) (k : Fin (s.left.unop.unop.1.len+1)) (v : C.V) :
    ρ (T.augmentation (val W s k v)) = v.val :=
  (congrArg ρ (DFunLike.congr_fun s.hom.unop.unop.over (coord (W.P s.left.unop.unop) k v))).trans
    (coord_over (W.P s.left.unop.unop) k v)

private def step (W : Family C ρ) (s t : I W T) (θ : s.left.unop.unop.1 ⟶ t.left.unop.unop.1)
    (hr : OrderDual.ofDual t.left.unop.unop.2 ≤ OrderDual.ofDual s.left.unop.unop.2)
    (hx : ∀ k v, val W t (θ.toOrderHom k) v = val W s k v) : s ⟶ t :=
  let p : s.left.unop.unop ⟶ t.left.unop.unop := (θ, homOfLE hr)
  CostructuredArrow.homMk p.op.op (by
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    apply coord_ext (W.P s.left.unop.unop)
    intro k v
    exact (congrArg t.hom.unop.unop.hom ((map_exists W.h (W.P _) (W.P _) p).choose_spec k v)).trans
      (hx k v))

private theorem step_coords (W : Family C ρ) (s t : I W T) (p : s ⟶ t) (k : Fin (s.left.unop.unop.1.len+1)) (v : C.V) :
    val W t (p.left.unop.unop.1.toOrderHom k) v = val W s k v := by
  have eq := CostructuredArrow.w p
  exact (congrArg t.hom.unop.unop.hom
    ((map_exists W.h (W.P _) (W.P _) p.left.unop.unop).choose_spec k v)).symm.trans
    (congrArg (fun g => g.unop.unop.hom (coord (W.P s.left.unop.unop) k v)) eq)

private theorem large (T : Cris S) (r : ℕ+) (hr : level T ≤ r) :
    (pdSystem T.B.dividedPowers).level r.val = ⊥ :=
  le_bot_iff.mp (((pdSystem T.B.dividedPowers).anti
    (show (level T).val ≤ r.val from hr)).trans (AffineCharts.bound T).choose_spec.le)

private def make (W : Family C ρ) (T : Cris S) (a : SimplexCategory) (r : ℕ+) (hr : level T ≤ r)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val) : I W T :=
  let j := (a, OrderDual.toDual r)
  CostructuredArrow.mk (Y := op (op j)) (coords_exist W.h (W.P j) T (large T r hr) v hv).choose.op.op

private theorem make_x (W : Family C ρ) (T : Cris S) (a : SimplexCategory) (r : ℕ+) (hr : level T ≤ r)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, ρ (T.augmentation (v i j)) = j.val)
    (i : Fin (a.len+1)) (j : C.V) :
    val W (make W T a r hr v hv) i j = v i j :=
  (coords_exist W.h (W.P (a, OrderDual.toDual r)) T (large T r hr) v hv).choose_spec i j

private def origin (W : Family C ρ) (T : Cris S) : I W T :=
  make W T (.mk 0) (level T) le_rfl (fun _ => liftVar ρ T) (fun _ => over_liftVar T)

private def longer (W : Family C ρ) (s : I W T) (i : Fin (s.left.unop.unop.1.len+2)) : C.V → T.B :=
  Fin.cons (α := fun _ => C.V → T.B) (liftVar (C := C) ρ T) (val W s) i

private theorem longer_over (W : Family C ρ) (s : I W T) (i : Fin (s.left.unop.unop.1.len+2)) (v : C.V) :
    ρ (T.augmentation (longer W s i v)) = v.val := by
  cases i using Fin.cases with
  | zero => exact over_liftVar (ρ := ρ) (C := C) T v
  | succ i => exact val_over W s i v

/-- Increase the precision until a fixed lift can be prepended. -/
private def joinLists (W : Family C ρ) (s : I W T) : Zig (origin W T) s :=
  let a := s.left.unop.unop.1
  let r := max (level T) (OrderDual.ofDual s.left.unop.unop.2)
  let l := make W T a r (le_max_left _ _) (val W s) (val_over W s)
  let b := make W T (.mk 0) r (le_max_left _ _)
    (fun _ => liftVar ρ T) (fun _ => over_liftVar T)
  let u := make W T (.mk (a.len+1)) r (le_max_left _ _) (longer W s) (longer_over W s)
  { left := l
    right := b
    both := u
    l := step W l s (𝟙 a) (le_max_right _ _)
      (fun i v => (make_x W T a r (le_max_left _ _) (val W s) (val_over W s) i v).symm)
    r := step W b (origin W T) (𝟙 _) (le_max_left _ _)
      (fun i v => (make_x W T (.mk 0) (level T) le_rfl
        (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).trans
        (make_x W T (.mk 0) r (le_max_left _ _)
          (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).symm)
    a := step W l u (skip a) le_rfl (fun i v =>
      (make_x W T (.mk (a.len+1)) r (le_max_left _ _) (longer W s) (longer_over W s)
        i.succ v).trans (make_x W T a r (le_max_left _ _) (val W s) (val_over W s) i v).symm)
    b := step W b u (SimplexCategory.const _ _ 0) le_rfl (fun i v =>
      (make_x W T (.mk (a.len+1)) r (le_max_left _ _) (longer W s) (longer_over W s)
        0 v).trans (make_x W T (.mk 0) r (le_max_left _ _)
          (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).symm) }

private theorem arrow_ext (W : Family C ρ) {s t : I W T} {p q : s ⟶ t}
    (h : p.left.unop.unop.1 = q.left.unop.unop.1) : p = q := by
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext h (Subsingleton.elim _ _)

private theorem initial (W : Family C ρ) : (diagram W.h W.P).op.op.Initial :=
  ⟨fun Y => connected (joinLists W (T := Y.unop.unop))⟩

private theorem trivialization (W : Family C ρ) (T : Cris S) {D : Type*} [Category D] (F : I W T ⥤ D)
    [∀ {x y} (p : x ⟶ y), IsIso (F.map p)] :
    ∃ (B : D) (e : ∀ i, F.obj i ≅ B), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom := by
  apply contract F (joinLists W)
  intro s t p
  let a := s.left.unop.unop.1
  let b := t.left.unop.unop.1
  let θ : a ⟶ b := p.left.unop.unop.1
  let m := max (level T) (OrderDual.ofDual s.left.unop.unop.2)
  let n := max (level T) (OrderDual.ofDual t.left.unop.unop.2)
  have hr : n ≤ m := max_le_max le_rfl (leOfHom p.left.unop.unop.2)
  let c := joinLists W (T := T)
  have hl (i : Fin (a.len+1)) (v : C.V) :
      val W (c t).left (θ.toOrderHom i) v = val W (c s).left i v :=
    (make_x W T b n (le_max_left _ _) (val W t) (val_over W t) (θ.toOrderHom i) v).trans
      ((step_coords W s t p i v).trans
        (make_x W T a m (le_max_left _ _) (val W s) (val_over W s) i v).symm)
  have hb (i : Fin (a.len+2)) (v : C.V) :
      val W (c t).both ((prepend θ).toOrderHom i) v = val W (c s).both i v := by
    refine (make_x W T (.mk (b.len+1)) n (le_max_left _ _) (longer W t) (longer_over W t)
      ((prepend θ).toOrderHom i) v).trans (Eq.trans ?_
        (make_x W T (.mk (a.len+1)) m (le_max_left _ _) (longer W s) (longer_over W s) i v).symm)
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact step_coords W s t p i v
  have hrr (i : Fin 1) (v : C.V) : val W (c t).right i v = val W (c s).right i v :=
    (make_x W T (.mk 0) n (le_max_left _ _) (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).trans
      (make_x W T (.mk 0) m (le_max_left _ _) (fun _ => liftVar ρ T) (fun _ => over_liftVar T) i v).symm
  refine ⟨step W _ _ θ hr hl, step W _ _ (𝟙 _) hr hrr, step W _ _ (prepend θ) hr hb,
    ?_, ?_, ?_, ?_⟩
  · apply arrow_ext W
    exact (Category.id_comp θ).trans (Category.comp_id θ).symm
  · apply arrow_ext W
    rfl
  · apply arrow_ext W
    rfl
  · apply arrow_ext W
    exact (Category.id_comp _).symm

/-- The universal lists give factorial quotients with the prescribed substitutions.
The comparison of refinements makes restriction initial and trivializes
every diagram of isomorphisms above a thickening. -/
theorem presentation (hρ : ρ.toRingHom.comp (algebraMap R₀ S.R) = openScalars B.toBase C.U) :
    let D := fun i : J => C.pdEnvelope i.1.len
    ∃ (V : J ⥤ Cris S) (π : ∀ i, (D i).object ⟶ (V.obj i).B),
      (∀ i, let n := OrderDual.ofDual i.2
        Function.Surjective (π i).toRingHom ∧
        RingHom.ker (π i).toRingHom = truncationIdeal (D i).object ⟨n.val.factorial, Nat.factorial_pos _⟩ n ∧
        (π i).toRingHom.comp (D i).structureMap.toRingHom = algebraMap R₀ (V.obj i).B ∧
        (ρ.toRingHom.comp (V.obj i).augmentation.toRingHom).comp
          ((π i).toRingHom.comp (D i).algebraMap.toRingHom) =
            MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun x => x.2.val)) ∧
      (∀ {i j : J} (t : i ⟶ j) (x : Fin (i.1.len+1) × C.V),
        (V.map t).hom ((π i).toRingHom ((D i).algebraMap.toRingHom (MvPolynomial.X x))) =
          (π j).toRingHom ((D j).algebraMap.toRingHom (MvPolynomial.X (t.1.toOrderHom x.1, x.2)))) ∧
      V.op.op.Initial ∧
      ∀ (T : Cris S) {D : Type*} [Category D]
        (F : CostructuredArrow V.op.op (op (op T)) ⥤ D)
        [∀ {x y} (p : x ⟶ y), IsIso (F.map p)],
        ∃ (B : D) (e : ∀ i, F.obj i ≅ B), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom := by
  let W : Family C ρ := ⟨hρ, fun i => (rep_exists hρ i).some⟩
  exact ⟨diagram W.h W.P, fun i => (W.P i).π,
    fun i => ⟨(W.P i).surj, (W.P i).ker, (W.P i).scalar, (W.P i).aug⟩,
    fun {i j} t x => (map_exists W.h (W.P i) (W.P j) t).choose_spec x.1 x.2,
    initial W, fun T {_} _ F _ => trivialization W T F⟩

end
end FactorialCharts

end Masullo.ADIV
