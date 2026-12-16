module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Test

/-! Complete I.3.5.5.1. Transport exactness on the fibre back from
the Taylor completion to the original rings. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

variable {e : ℕ}

section

variable {X Y X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y']
local notation "I[" p "]" => Fin p ↪o Fin e

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A comparison on coefficients
which is bijective on reduction reflects exactness on the fibre. -/
theorem fibreExact_pull
    {f : X → Y} {D : Fin e → Y → Y} {u : X → X} {v : Y → Y}
    (g : X' →+ Y') (G' : Fin e → Y' →+ Y') (u' : X' →+ X') (v' : Y' →+ Y')
    (p : X →+ X') (q : Y →+ Y')
    (hp : ∀ x, ∃ y z, x = p y + u' z) (hq : ∀ x, ∃ y z, x = q y + v' z)
    (hpu : ∀ x y, p x = u' y → ∃ z, x = u z)
    (hqv : ∀ x, ∃ y, q (v x) = v' y)
    (hdiv : ∀ x y, q x = v' y → ∃ z, x = v z)
    (hf : ∀ x, q (f x) = g (p x)) (hd : ∀ i x, q (D i x) = G' i (q x))
    (hg : ∀ x, g (u' x) = v' (g x)) (hG : ∀ i x, G' i (v' x) = v' (G' i x))
    (h : FibreExact g (fun i => G' i) u' v') : FibreExact f D u v := by
  have hc {n : ℕ} (x : I[n] → Y) (hx : ∀ i, ∃ y, diff D n x i = v y)
      (i : I[n+1]) : ∃ y, diff (fun i => G' i) n (q ∘ x) i = v' y := by
    obtain ⟨y,hy⟩ := hx i
    rw [← diff_map D _ q hd, hy]
    exact hqv y
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨z,hz⟩ := h.1 (p x) (by rw [← hf, hy]; exact hqv y)
    exact (hpu x z hz.symm).imp fun _ h => h.symm
  · intro x hx
    obtain ⟨z,hz⟩ := h.2.1 _ (hc x hx)
    obtain ⟨a,b,rfl⟩ := hp z
    refine ⟨a,fun i => ?_⟩
    obtain ⟨y,hy⟩ := hz i
    apply hdiv _ (y - g b)
    rw [map_sub, hf, map_sub, ← hy, map_add, hg, Function.comp_apply]
    abel
  · intro n x hx
    obtain ⟨z,hz⟩ := h.2.2 n _ (hc x hx)
    choose a b hab using fun i => hq (z i)
    have eq : z = q ∘ a + v' ∘ b := funext hab
    refine ⟨a,fun i => ?_⟩
    obtain ⟨y,hy⟩ := hz i
    apply hdiv _ (y - diff (fun i => G' i) n b i)
    rw [map_sub, diff_map D _ q hd, map_sub, ← hy, eq, diff_add,
      ← diff_map _ _ v' (fun i x => (hG i x).symm), Function.comp_apply]
    abel

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
