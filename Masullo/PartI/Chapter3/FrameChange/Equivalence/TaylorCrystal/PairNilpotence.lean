module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairLeibniz

/-! Complete I.3.5.6.1. Local nilpotence on the dense divided coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative CategoryTheory
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "u(" i ")" => (A.test.q - 1) * A.right (G.lift.t i)
variable (i : Fin e)
local notation "D" => pairD A i
local notation "N(" x ")" => ∃ n : ℕ, D^[n] x = 0

theorem pairD_iterate_scalar (x : A.test.B) (hx : sigma A i x = x) (n : ℕ) (y : A.test.B) :
    D^[n] (x*y) = x * D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pairD_scalar A i x hx,Function.iterate_succ_apply']

theorem pairD_iterate_sigma (n : ℕ) (x : A.test.B) :
    D^[n] (sigma A i x) = A.test.q ^ n * sigma A i (D^[n] x) := by
  induction n with
  | zero => rw [pow_zero,one_mul,Function.iterate_zero_apply,Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pairD_scalar A i _ (by rw [map_pow,sigma_q]),
      pairD_sigma,← mul_assoc,← pow_succ,Function.iterate_succ_apply']

private theorem zero_prod (m n : ℕ) (x y : A.test.B) (hx : D^[m] x = 0)
    (hy : D^[n] y = 0) : D^[m+n] (x*y) = 0 := by
  induction m generalizing x y n with
  | zero =>
    rw [Function.iterate_zero_apply] at hx
    rw [hx,zero_mul,iterate_map_zero]
  | succ m ih =>
    induction n generalizing x y with
    | zero =>
      rw [Function.iterate_zero_apply] at hy
      rw [hy,mul_zero,iterate_map_zero]
    | succ n hj =>
      rw [Function.iterate_succ_apply] at hx hy
      rw [Nat.succ_add,Function.iterate_succ_apply,pairD_mul,iterate_map_add,
        ih _ _ _ hx (Function.iterate_succ_apply D n y |>.trans hy),zero_add]
      rw [← Nat.add_assoc,Nat.add_right_comm m n 1]
      refine hj _ _ ?_ hy
      rw [pairD_iterate_sigma,Function.iterate_succ_apply,hx,map_zero,mul_zero]

private theorem nil_add (x y : A.test.B) (hx : N(x)) (hy : N(y)) : N(x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩
  rw [iterate_map_add,Function.iterate_add_apply D m n y,hn,iterate_map_zero,add_zero,
    add_comm m n,Function.iterate_add_apply,hm,iterate_map_zero]

private theorem nil_mul (x y : A.test.B) (hx : N(x)) (hy : N(y)) : N(x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n,zero_prod A i m n x y hm hn⟩

private theorem nil_pow (x : A.test.B) (hx : N(x)) (n : ℕ) : N(x^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨1,pairD_fixed A i 1 (map_one _)⟩
  | succ n ih => rw [pow_succ]; exact nil_mul A i _ _ ih hx

private theorem nil_coord : N(A.right (G.lift.t i)) := by
  have h : D (A.right (G.lift.t i)) = 1 := by
    apply (right_coordinate A i).1.left
    dsimp only
    rw [pairD_spec,sigma_coord,ite_eq_left rfl,← sub_one_mul,mul_one]
  refine ⟨2,?_⟩
  change D (D _) = 0
  rw [h,pairD_fixed A i 1 (map_one _)]

private theorem nil_divided (y : A.test.B)
    (hy : sigma A i y - y = (A.test.q - 1) * A.right (G.lift.t i) ^ p) : N(y) := by
  have he : D y = A.right (G.lift.t i) ^ (p-1) := by
    apply (right_coordinate A i).1.left
    dsimp only
    rw [pairD_spec,hy,mul_assoc,mul_pow_sub_one (Fact.out : p.Prime).ne_zero]
  obtain ⟨n,hn⟩ := nil_pow A i _ (nil_coord A i) (p-1)
  exact ⟨n+1,by rw [Function.iterate_succ_apply,he,hn]⟩

private theorem nil_frob (x : A.test.B) (hx : N(x)) : N(DeltaRing.frobenius p _ x) := by
  obtain ⟨n,hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at hn
    exact ⟨0,by rw [hn,map_zero,Function.iterate_zero_apply]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hs : sigma A i (QCrys.qInteger A.test.q p) = QCrys.qInteger A.test.q p := by
      rw [QCrys.map_qInteger,sigma_q]
    obtain ⟨k,hk⟩ := nil_mul A i _ _ (nil_mul A i _ _ ⟨1,pairD_fixed A i _ hs⟩
      (nil_pow A i _ (nil_coord A i) (p-1))) (ih _ hn)
    exact ⟨k+1,by rw [Function.iterate_succ_apply,pairD_frobenius,hk]⟩

private theorem nil_delta (x : A.test.B) (hx : N(x)) : N(delta p x) := by
  obtain ⟨m,hm⟩ := nil_frob A i _ hx
  obtain ⟨n,hn⟩ := nil_pow A i _ hx p
  refine ⟨n+m,?_⟩
  have h : D^[n+m] (DeltaRing.frobenius p _ x) = 0 := by
    rw [Function.iterate_add_apply,hm,iterate_map_zero]
  have h' : D^[n+m] (x^p) = 0 := by
    rw [add_comm,Function.iterate_add_apply,hn,iterate_map_zero]
  rw [DeltaRing.frobenius_apply,iterate_map_add,h',zero_add,
    pairD_iterate_scalar A i _ (map_natCast _ _)] at h
  exact A.test.preg.left (h.trans (mul_zero _).symm)

theorem pairD_dense (n : ℕ) (x : A.test.B) :
    ∃ y, (∃ m : ℕ, D^[m] y = 0) ∧ x - y ∈ I(A.test) ^ n :=
  divided_density A i (fun y => N(y)) (nil_add A i) (nil_mul A i)
    (fun y hy => ⟨1,pairD_fixed A i y hy⟩) (nil_coord A i)
    (nil_divided A i) (nil_delta A i) n x

end Masullo.ADII.Scholze.TaylorCrystal
