module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleTest
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RestrictionIdeal
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.6.1. The (p,h)-completed single chart represents
one toric lift, with a regular Jackson denominator in each direction. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S D(R) h}) D(R)
local notation "B(" p "," R ")" => AdicCompletion (Ideal.span {(p : D(R)), algebraMap S D(R) h}) D(R)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- A presentation of the single chart with its mapping property. -/
structure Chart (F : ZFrame d R) (p : ℕ) [Fact p.Prime] where
  T : PDTest p
  base : T.J = Ideal.span {T.q - 1}
  ring : B(p,R) ≃+* T.B
  noeth : IsNoetherianRing T.B
  a : Ah(R) →+* T.B
  coeff : ∀ x : D(R), a (algebraMap D(R) Ah(R) x) = ring (algebraMap D(R) B(p,R) x)
  point : Endpoints T F F a a
  reg : ∀ i, IsRegular ((T.q - 1) * a (F.lift.t i))
  exists_map : ∀ {U : PDTest p} (b : Ah(R) →+* U.B),
    b (algebraMap S Ah(R) Polynomial.X) = U.q → (∀ i, delta p (b (F.lift.t i)) = 0) →
    ∃ f : T.B →+* U.B, IsDeltaMap p f ∧ f.comp a = b
  ext : ∀ {U : PDTest p} (f g : T.B →+* U.B),
    f T.q = U.q → f.comp a = g.comp a → f = g

private theorem chart_regular {A : Type} [CommRing A] [Algebra S A]
    (E : EtaleFrame d A) (I : Ideal A) (i : Fin d) :
    IsRegular (algebraMap A (AdicCompletion I A)
      (algebraMap S A h * E.g (MvPolynomial.X i))) := by
  let : Algebra (MvPolynomial (Fin d) S) A := E.g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) S) A := E.etale
  have : IsNoetherianRing A := sec9h_chart_noetherian E
  have hh : h ≠ 0 := by simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hp : algebraMap S (MvPolynomial (Fin d) S) h ≠ 0 :=
    fun h0 => hh (MvPolynomial.C_injective (Fin d) S (h0.trans (map_zero _).symm))
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := A)
    (IsRegular.of_ne_zero (mul_ne_zero hp (MvPolynomial.X_ne_zero i)))
  change IsLeftRegular (E.g (algebraMap S _ h * MvPolynomial.X i)) at hr
  rw [map_mul,E.g.commutes] at hr
  exact isLeftRegular_iff_isRegular.mp
    (Module.Flat.isSMulRegular_of_isRegular (M := AdicCompletion I A)
      (isLeftRegular_iff_isRegular.mp hr))

private theorem gamma_base {B : Type} [CommRing B] [DeltaRing p B] {q : B}
    (hq : DeltaRing.delta p q = 0) (hr : IsRegular (QCrys.qInteger q p))
    (z : B) (hz : z ∈ Ideal.span {q - 1}) :
    QCrys.gamma p q z ∈ Ideal.span {q - 1} := by
  have hmem := Ideal.mem_span_singleton_self (q - 1)
  have hd : DeltaRing.delta p (q - 1) ∈ Ideal.span {q - 1} := by
    have he := DeltaRing.delta_add (p := p) (q - 1) 1
    rw [sub_add_cancel, hq, DeltaRing.delta_one, add_zero] at he
    rw [eq_neg_of_add_eq_zero_left he.symm]
    exact neg_mem (DeltaRing.addCorrection_mem_of_mem_left _ hmem)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [QCrys.gamma_mul hr b (QCrys.sub_one_mem_frobeniusPreimageIdeal hq),
    QCrys.gamma_sub_one hq hr]
  exact sub_mem (Ideal.mul_mem_left _ _ (sub_mem hmem hd))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hmem p (Fact.out : p.Prime).pos))

private theorem chart_closed {B : Type} [CommRing B] [IsNoetherianRing B]
    (I J : Ideal B) [IsAdicComplete I B] :
    (⨅ n : ℕ, J ⊔ I ^ n) = J := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun _ => le_sup_left)
  have hm : J.mkQ x ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule B (B ⧸ J)) := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx n)
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hy, zero_add]
    apply Submodule.smul_top_le_comap_smul_top (I ^ n) J.mkQ
    rwa [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson I (IsAdicComplete.le_jacobson I)] at hm
  exact (Submodule.Quotient.mk_eq_zero J).mp hm

theorem chart_exists : Nonempty (Chart F p) := by
  let D := S ⊗[ℤ] R
  let I := Ideal.span {(p : D), algebraMap S D h}
  let B := AdicCompletion I D
  let a := algebraMap D B
  let q := a (algebraMap S D Polynomial.X)
  have : IsNoetherianRing D := sec9h_chart_noetherian F.lift
  have ⟨hnoeth, hc⟩ := completion_noetherian D I inferInstance I.fg_of_isNoetherianRing
  have hI : I.map a = Ideal.span {(p : B), q - 1} := by
    simp only [I, q, Ideal.map_span, Set.image_pair, map_natCast,
      show h = (Polynomial.X : S) - 1 from rfl, map_sub, map_one]
  have : IsAdicComplete (Ideal.span {(p : B), q - 1}) B := hI ▸ hc
  obtain ⟨hp, hr⟩ := sec9h_test_regular F.lift p
  obtain ⟨φ, hφ, hq, hφt⟩ := sec9h_frob_complete F.lift p
  let : DeltaRing p B := DeltaRing.ofFrobeniusLift hp φ hφ
  have hd (x : B) (hx : φ x = x ^ p) : delta p x = 0 := by
    apply hp.left
    exact ((natCast_mul_delta_ofFrobeniusLift hp φ hφ x).trans (sub_eq_zero.mpr hx)).trans
      (mul_zero _).symm
  let ι := algebraMap D Ah(R)
  have hf : (Ideal.span {algebraMap S D h}).map a ≤ Ideal.span {(p : B), q - 1} := by
    rw [← hI]
    exact Ideal.map_mono (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
  let l := AdicCompletion.liftOfComplete a hf
  have hl (x : D) : l (ι x) = a x := AdicCompletion.liftOfComplete_algebraMap _ _ _
  have hlq : l (algebraMap S Ah(R) Polynomial.X) = q := by
    rw [IsScalarTower.algebraMap_apply S D Ah(R)]
    exact hl _
  have hlt (i : Fin d) : delta p (l (F.lift.t i)) = 0 := by
    rw [EtaleFrame.t, hl]
    exact hd _ (hφt i)
  have hdq := hd _ hq
  let T : PDTest p :=
    { B := B
      q := q
      J := Ideal.span {q-1}
      toric := hdq
      base := Ideal.mem_span_singleton_self _
      complete := inferInstance
      closed := chart_closed _ _
      preg := hp
      regular := hr
      pre := (Ideal.span_singleton_le_iff_mem _).mpr (QCrys.sub_one_mem_frobeniusPreimageIdeal hdq)
      gamma := gamma_base hdq hr }
  refine ⟨T,rfl,RingEquiv.refl _,hnoeth,l,hl,
    ⟨hlq,hlq,fun _ => by rw [sub_self]; exact Ideal.zero_mem _,hlt,hlt⟩,?_,?_,?_⟩
  · intro i
    have hr' := chart_regular F.lift I i
    rw [map_mul,show h = Polynomial.X - 1 from rfl,map_sub,map_one,map_sub,map_one] at hr'
    change IsRegular ((q - 1) * l (ι (F.lift.g (MvPolynomial.X i))))
    rw [hl]
    exact hr'
  · intro U b hb ht
    let := U.complete
    have hmap : I.map (b.comp ι) ≤ I(U) := by
      rw [Ideal.map_span,Set.image_pair,map_natCast,Ideal.span_le,Set.pair_subset_iff]
      refine ⟨Ideal.subset_span (Set.mem_insert ..),?_⟩
      change b (algebraMap D Ah(R) (algebraMap S D (Polynomial.X - 1))) ∈ I(U)
      rw [← IsScalarTower.algebraMap_apply,map_sub,map_one,map_sub,map_one,hb]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    let g := AdicCompletion.liftOfComplete (b.comp ι) hmap
    have hg (x : D) : g (a x) = b (ι x) := AdicCompletion.liftOfComplete_algebraMap _ _ _
    have hgq : g q = U.q := (hg _).trans (by
      rw [show ι (algebraMap S D Polynomial.X) = _ from
        (IsScalarTower.algebraMap_apply S D Ah(R) _).symm, hb])
    refine ⟨g,?_,?_⟩
    · apply single_delta F.lift U g (hd _ hq) (fun i => hd _ (hφt i)) hgq
      intro i
      rw [hg]
      exact ht i
    · apply lift_ext (I(U))
      · rw [RingHom.comp_apply,hlq,hgq]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      · rw [RingHom.comp_apply,hlq,hgq,hb]
      · intro x
        rw [RingHom.comp_apply]
        exact (congrArg g (hl _)).trans (hg _)

  · intro U f g hq' he
    let := U.complete
    have heq : g T.q = U.q := by
      exact (congrArg g hlq.symm).trans ((RingHom.congr_fun he.symm _).trans
        ((congrArg f hlq).trans hq'))
    have aux (u : T.B →+* U.B) (hu : u T.q = U.q) : I.map a ≤ I(U).comap u := by
      rw [← Ideal.map_le_iff_le_comap,hI]
      exact (test_ideal_map (T := T) u hu).le
    refine AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
      (aux f hq') (aux g heq) ?_
    exact RingHom.ext fun x => by
      change f (a x) = g (a x)
      rw [← hl]
      exact RingHom.congr_fun he _

end Masullo.ADII.Scholze.TaylorCrystal
