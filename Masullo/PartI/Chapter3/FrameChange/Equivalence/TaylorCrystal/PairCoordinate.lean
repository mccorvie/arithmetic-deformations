module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartPair

/-! Complete I.3.5.6.1. Regular Jackson denominator on the actual pair
over the second chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  (C : Chart G p) (A : MixedTest F G p)
local notation "c(" F "," C ")" => (fun i => Chart.a C (EtaleFrame.t (ZFrame.lift F) i))
local notation "x(" F "," A ")" => (fun i => MixedTest.left A (EtaleFrame.t (ZFrame.lift F) i))
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- The same universal envelope, with the two endpoint roles exchanged. -/
@[expose] def reversePair : MixedTest G F p where
  test := A.test
  left := A.right
  right := A.left
  endpoints := ⟨A.endpoints.second,A.endpoints.first,
    fun x => by rw [← neg_sub]; exact neg_mem (A.endpoints.agree x),
    A.endpoints.y,A.endpoints.x⟩
  generated D h₁ h₂ := A.generated D h₂ h₁
  universal U a b h := by
    obtain ⟨f,⟨hd,hi,hb,ha⟩,hu⟩ := A.universal U b a ⟨h.second,h.first,
      fun x => by rw [← neg_sub]; exact neg_mem (h.agree x),h.y,h.x⟩
    exact ⟨f,⟨hd,hi,ha,hb⟩,fun g hg => hu g ⟨hg.1,hg.2.1,hg.2.2.2,hg.2.2.1⟩⟩

theorem Chart.dense (f : C.T.B →+* A.test.B) (hf : IsDeltaMap p f)
    (hfa : f.comp C.a = A.right) (n : ℕ) (z : A.test.B) :
    ∃ x, z - evaluate f (c(F,C)) (x(F,A)) x ∈ I(A.test) ^ n := by
  let c := c(F,C)
  let J := Ideal.span {(↑p), Relative.base C.T c C.T.q - 1}
  obtain ⟨e,he⟩ := C.pair_iso A f hf hfa
  have hp (z) : e (poly C.T c z) = evaluate f c (x(F,A)) z := RingHom.congr_fun he z
  have hq : e (Relative.base C.T c C.T.q) = A.test.q :=
    (hp (MvPolynomial.C C.T.q)).trans ((evaluate_coeff _ _ _ _).trans (C.right_q A hfa))
  have hj : (J ^ n).map e = I(A.test) ^ n := by
    rw [Ideal.map_pow,show J = _ from rfl,Ideal.map_span,Set.image_pair,map_natCast,map_sub,
      map_one,hq]
  obtain ⟨y,rfl⟩ := e.surjective z
  obtain ⟨w,hw⟩ := dense_poly C.T c n y
  refine ⟨w,?_⟩
  rw [← hp,← map_sub,← hj,Ideal.apply_mem_of_equiv_iff]
  exact hw

theorem right_coordinate (i : Fin e) :
    let u := (A.test.q - 1) * A.right (G.lift.t i)
    IsRegular u ∧ DivisionBound (I(A.test)) u := by
  obtain ⟨C⟩ := chart_exists (p := p) G
  obtain ⟨f,hf,hfa⟩ := C.exists_map A.right A.endpoints.second A.endpoints.y
  let c := c(F,C)
  let J := Ideal.span {(↑p), Relative.base C.T c C.T.q - 1}
  obtain ⟨e,he⟩ := C.pair_iso A f hf hfa
  have hb (z) : e (Relative.base C.T c z) = f z :=
    (RingHom.congr_fun he (MvPolynomial.C z)).trans (evaluate_coeff _ _ _ _)
  have hq : e (Relative.base C.T c C.T.q) = A.test.q := (hb _).trans (C.right_q A hfa)
  let b := (C.T.q - 1) * C.a (G.lift.t i)
  have hv : e (Relative.base C.T c b) = (A.test.q - 1) * A.right (G.lift.t i) := by
    rw [hb,show b = _ from rfl,map_mul,map_sub,map_one,C.right_q A hfa,← RingHom.comp_apply,hfa]
  have hj (n : ℕ) : (J ^ n).map e = I(A.test) ^ n := by
    rw [Ideal.map_pow,show J = _ from rfl,Ideal.map_span,Set.image_pair,map_natCast,map_sub,
      map_one,hq]
  dsimp only
  rw [← hv]
  constructor
  · apply isLeftRegular_iff_isRegular.mp
    intro x y h
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    dsimp only at h
    rw [← map_mul,← map_mul] at h
    exact congrArg e ((regular_base C.T c _ (C.reg i)).left (e.injective h))
  · have := C.noeth
    obtain ⟨k,hk⟩ := divisionBound_base C.T c b (divisionBound_noetherian _ _ (C.reg i))
    refine ⟨k,fun n x hx => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [← map_mul,← hj,Ideal.apply_mem_of_equiv_iff] at hx
    rw [← hj,Ideal.apply_mem_of_equiv_iff]
    exact hk n x hx

end Masullo.ADII.Scholze.TaylorCrystal
