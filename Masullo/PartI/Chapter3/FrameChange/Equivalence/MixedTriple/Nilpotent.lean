module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Lattice
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Rescale
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope

/-! ADII Lemma 9.5.1, pp. 29–30, Complete Lemma I.3.5.7.1, pp. 112–113.
Bounded specialization from the triple at an arbitrary nilpotent thickening
of the ordinary diagonal, with independent substitutions for the lifts.
-/

noncomputable section
namespace Masullo.ADII.Scholze.MixedTriple
open TauCeti
open scoped TensorProduct

-- Use the tensor algebra's ℤ-module on the inner tensor product.
attribute [local instance 2000] Algebra.TensorProduct.instAlgebra Algebra.toModule

local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "P₃(" p "," R ")" => pc(p, (R ⊗[ℤ] R) ⊗[ℤ] R)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

section Rescaled

variable {B : Type} [CommRing B] [IsAdicComplete (pI(p, B)) B]

private theorem specialize_rescaled (E : MixedTriple F G H p) (hp : IsRegular (p : B))
    (a b c : R →+* B) (z : B)
    (hab : ∀ x, a x - b x ∈ pI(p, B)) (hbc : ∀ x, b x - c x ∈ pI(p, B)) :
    ∃ g : E.test.B →+* B, g E.test.q = 1 + p * (p * z) ∧
      (∀ x, g (E.left (constIncl R x)) = a x) ∧
      (∀ x, g (E.middle (constIncl R x)) = b x) ∧
      (∀ x, g (E.right (constIncl R x)) = c x) := by
  let u := join p a b c
  obtain ⟨δ, hF, hG, hH, _⟩ := joint_delta F G H p
  obtain ⟨T, f, v, hf, hJ, hv, hq⟩ := MixedTest.rescaled_test hp u z
  obtain ⟨l, t, w, lt, tw, hl, ht, hw⟩ := endpoints_of_constants T F G H
    (f.comp (first p R)) (f.comp (second p R)) (f.comp (third p R))
    (fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
      apply hJ
      rw [map_sub, join_first, join_second]
      exact hab x)
    (fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
      apply hJ
      rw [map_sub, join_second, join_third]
      exact hbc x)
    (fun i => (hf.map_delta _).symm.trans (by rw [hF, map_zero]))
    (fun i => (hf.map_delta _).symm.trans (by rw [hG, map_zero]))
    (fun i => (hf.map_delta _).symm.trans (by rw [hH, map_zero]))
  obtain ⟨s, ⟨_, _, hs₁, hs₂, hs₃⟩, _⟩ := E.universal T l t w lt tw
  refine ⟨v.comp s, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [RingHom.comp_apply, ← E.ab.first, ← RingHom.comp_apply s E.left, hs₁, lt.first, hq]
  · rw [RingHom.comp_apply, ← RingHom.comp_apply s E.left, hs₁, hl, RingHom.comp_apply,
      ← RingHom.comp_apply, hv, join_first]
  · rw [RingHom.comp_apply, ← RingHom.comp_apply s E.middle, hs₂, ht, RingHom.comp_apply,
      ← RingHom.comp_apply, hv, join_second]
  · rw [RingHom.comp_apply, ← RingHom.comp_apply s E.right, hs₃, hw, RingHom.comp_apply,
      ← RingHom.comp_apply, hv, join_third]

end Rescaled

variable {L C : Type} [CommRing L] [CommRing C] [Algebra L C]
  [IsNoetherianRing L] [IsAdicComplete (pI(p, L)) L]

/-- Paper: Complete Lemma I.3.5.7.1, p. 112. Arbitrary ordinary substitutions
agreeing modulo a nilpotent ideal containing the image of h. -/
public theorem evaluate_thickening (E : MixedTriple F G H p) (hp : IsUnit (p : C))
    (a b c : R →+* L) {J : Ideal L} {n : ℕ} (hJ : J ^ n = ⊥)
    (t : L) (ht : t ∈ J) (hab : ∀ x, a x - b x ∈ J) (hbc : ∀ x, b x - c x ∈ J) :
    let i := algebraMap L C
    ∃ g : E.test.B →+* C, g E.test.q = 1 + i t ∧
      (∀ x, g (E.left (constIncl R x)) = i (a x)) ∧
      (∀ x, g (E.middle (constIncl R x)) = i (b x)) ∧
      (∀ x, g (E.right (constIncl R x)) = i (c x)) ∧
      ∀ z, ∃ y, (p : C) ^ (2 * n) * g z = i y := by
  intro i
  obtain ⟨K, hc, hr, hK, hb⟩ := rescale_ideal hp hJ
  let j := algebraMap L K
  have h (x y : L) (hx : x - y ∈ J) : j x - j y ∈ pI(p, K) := by
    obtain ⟨w, hw⟩ := hK _ hx
    rw [← map_sub]
    exact Ideal.mem_span_singleton.mpr ⟨_, hw⟩
  obtain ⟨z, hz⟩ := hK t ht
  obtain ⟨g, hq, ha, ha', ha''⟩ := E.specialize_rescaled hr (j.comp a) (j.comp b) (j.comp c) z
    (fun x => h _ _ (hab x)) (fun x => h _ _ (hbc x))
  refine ⟨K.val.toRingHom.comp g, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => hb (g x)⟩
  · rw [RingHom.comp_apply, hq, ← hz, map_add, map_one]
    rfl
  · rw [RingHom.comp_apply, ha]
    rfl
  · rw [RingHom.comp_apply, ha']
    rfl
  · rw [RingHom.comp_apply, ha'']
    rfl

end Masullo.ADII.Scholze.MixedTriple
