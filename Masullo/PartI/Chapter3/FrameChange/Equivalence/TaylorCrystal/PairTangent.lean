module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairLog
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentSum
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenChange

/-! Complete I.3.5.7. Logarithmic partials on a mixed pair at the
ordinary diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

variable {m : ℕ} {C : Type} [CommRing C] (f : B.test.B →+* C)
  (k : Bm(R,m) →+* C) (j : Fin e)

local notation "P" => LogData.map (finiteLog R m) k

@[expose] def pairTotal (hp : (P).h = f (B.test.q - 1)) : Tangent f :=
  Tangent.total (pairLog B f P j hp)
    (fun i => pairLog (reversePair B) f P i hp)
    (fun i => k (precPartial G m j (precMap R m (F.lift.t i))))

theorem pairTotal_q (hp : (P).h = f (B.test.q - 1)) :
    (pairTotal B f k j hp).d B.test.q = 0 := by
  have he {d e : ℕ} {F : ZFrame d R} {G : ZFrame e R}
      (A : MixedTest F G p) (a : A.test.B →+* C) (i : Fin e)
      (h : (P).h = a (A.test.q - 1)) : (pairLog A a P i h).d A.test.q = 0 := by
    rw [pairLog_apply]
    exact (P).eval_const _ _ _ (pairD_fixed _ _ _ (sigma_q A i))
  erw [pairTotal,Tangent.total_apply,he,zero_add]
  exact Finset.sum_eq_zero fun i _ => by erw [show (pairLog (reversePair B) f P i hp).d
    B.test.q = 0 from he (reversePair B) f i hp,mul_zero]

private theorem map_chain {K : Type} [CommRing K] {d : ℕ} (f : K →+* C)
    (a b : Fin d → K) (v : Fin d → C) (h : ∀ i, v i = f (b i)) :
    ∑ i, f (a i) * v i = f (∑ i, a i * b i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h,map_mul]

theorem pairTotal_left (hp : (P).h = f (B.test.q - 1))
    (ha : f.comp B.left = k.comp (precMap R m)) (x : Ah(R)) :
    (pairTotal B f k j hp).d (B.left x) =
      k (precPartial G m j (precMap R m x)) := by
  erw [pairTotal,Tangent.total_apply,pairLog_left,zero_add,
    prec_direction_chain F m _ (precPartial_spec G m j).1]
  exact map_chain k (fun i => precPartial G m j (precMap R m (F.lift.t i)))
    (fun i => precPartial F m i (precMap R m x))
    (fun i => (pairLog (reversePair B) f P i hp).d (B.left x))
    (fun i => pairLog_right (reversePair B) f i k ha hp x)

theorem pairTotal_right (hp : (P).h = f (B.test.q - 1))
    (ha : f.comp B.right = k.comp (precMap R m)) (x : Ah(R)) :
    (pairTotal B f k j hp).d (B.right x) =
      k (precPartial G m j (precMap R m x)) := by
  erw [pairTotal,Tangent.total_apply,pairLog_right B f j k ha hp]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)
  have he : (pairLog (reversePair B) f P i hp).d (B.right x) = 0 :=
    pairLog_left (reversePair B) f P i hp x
  erw [he,mul_zero]

variable {L : Type} [CommRing L] [Algebra L C] [IsLocalization.Away (p : L) C]
local notation "ι" => algebraMap L C

theorem pairLog_bound (hp : (P).h = f (B.test.q - 1)) (hf : Uniform p ι f) :
    Uniform p ι (pairLog B f P j hp).d := by
  rw [show ⇑(pairLog B f P j hp).d = _ from funext (pairLog_apply B f P j hp)]
  exact Uniform.eval P f hf _ _

theorem pairTotal_bound (hp : (P).h = f (B.test.q - 1)) (hf : Uniform p ι f) :
    Uniform p ι (pairTotal B f k j hp).d :=
  Tangent.total_bound _ _ _ (pairLog_bound B f k j hp hf)
    (fun i => pairLog_bound (reversePair B) f k i hp hf)

end Masullo.ADII.Scholze.TaylorCrystal
