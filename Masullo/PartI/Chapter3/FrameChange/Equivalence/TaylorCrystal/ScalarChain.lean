module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairTangent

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

theorem pairTotal_eq {L : Type} [CommRing L] [Algebra L C]
    [IsLocalization.Away (p : L) C] [IsNoetherianRing L]
    [IsAdicComplete (Ideal.span {(p : L)}) L]
    (δ : Derivation ℤ C C)
    (hd : ∀ x, δ (k x) = k (precPartial G m j x))
    (hi : ∀ y, ∃ w, δ (algebraMap L C y) = algebraMap L C w)
    (ha : f.comp B.left = k.comp (precMap R m))
    (hb : f.comp B.right = k.comp (precMap R m))
    (hf : Uniform p (algebraMap L C) f)
    (hp : (P).h = f (B.test.q - 1)) :
    (pairTotal B f k j hp).d = (Tangent.after f δ).d := by
  obtain ⟨r,hr⟩ := pairTotal_bound B f k j hp hf
  obtain ⟨s,hs⟩ := Tangent.after_bound f δ hf hi
  obtain ⟨n,hn⟩ := hf
  have hu : IsUnit (p : C) := by
    rw [← map_natCast (algebraMap L C)]
    exact IsLocalization.Away.algebraMap_isUnit _
  have he : (f B.test.q - 1)^m = 0 := by rw [← map_one f,← map_sub,← hp]; exact (P).nil
  apply tangent_ext B f (algebraMap L C) _ _ hu ⟨m,he⟩ (pairTotal_q B f k j hp) _ _ hn hr hs
  · intro x
    rw [pairTotal_left B f k j hp ha]
    change _ = δ (f (B.left x))
    rw [← RingHom.comp_apply,ha,RingHom.comp_apply,hd]
  · intro x
    rw [pairTotal_right B f k j hp hb]
    change _ = δ (f (B.right x))
    rw [← RingHom.comp_apply,hb,RingHom.comp_apply,hd]

end Masullo.ADII.Scholze.TaylorCrystal
