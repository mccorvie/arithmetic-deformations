module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PrismIdeal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleMap
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7, p. 112. Start at the noetherian single chart
and map its completion into any labelled toric test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing MixedTest
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (F : ZFrame d R) (U : PDTest p)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

private theorem make_test {B : Type} [CommRing B] [DeltaRing p B] [IsNoetherianRing B]
    (q : B) (hq : delta p q = 0) (hp : IsRegular (p : B)) (hr : IsRegular (QCrys.qInteger q p))
    [IsAdicComplete (Ideal.span {(p : B),q-1}) B]
    (a : Ah(R) →+* B) (ha : a (algebraMap S Ah(R) Polynomial.X) = q)
    (ht : ∀ i, delta p (a (F.lift.t i)) = 0)
    (b : Ah(R) →+* U.B) (f : B →+* U.B) (hf : IsDeltaMap p f) (he : f.comp a = b) :
    ∃ (T : PDTest p) (l : Ah(R) →+* T.B) (g : T.B →+* U.B),
      DivisionBound (I(T)) (QCrys.qInteger T.q p) ∧ Endpoints T F F l l ∧
      IsDeltaMap p g ∧ g.comp l = b := by
  have hd := divisionBound_noetherian (Ideal.span {(p : B),q-1}) _ hr
  let T : PDTest p :=
    { B := B
      q := q
      J := QCrys.frobeniusPreimageIdeal p q
      toric := hq
      base := QCrys.sub_one_mem_frobeniusPreimageIdeal hq
      complete := inferInstance
      closed := preimage_closed hq hd
      preg := hp
      regular := hr
      pre := le_rfl
      gamma := fun _ hx => gamma_preimage hq hx }
  exact ⟨T,a,f,hd,⟨ha,ha,fun x => by rw [sub_self]; exact Ideal.zero_mem _,ht,ht⟩,hf,he⟩

theorem single_test (b : Ah(R) →+* U.B)
    (hb : b (algebraMap S Ah(R) Polynomial.X) = U.q)
    (ht : ∀ i, delta p (b (F.lift.t i)) = 0) :
    ∃ (T : PDTest p) (l : Ah(R) →+* T.B) (g : T.B →+* U.B),
      DivisionBound (I(T)) (QCrys.qInteger T.q p) ∧ Endpoints T F F l l ∧
      IsDeltaMap p g ∧ g.comp l = b := by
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
  apply make_test F U q (hd _ hq) hp hr l hlq hlt b g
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

end Masullo.ADII.Scholze.TaylorCrystal.Relative
