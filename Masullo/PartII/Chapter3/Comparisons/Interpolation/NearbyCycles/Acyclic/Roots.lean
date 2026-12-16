module

public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Complete II.3.8.4.1. The root criterion passes to an arbitrary product,
including empty products and factors that are zero rings. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
open Polynomial

/-- Choose a root componentwise. Degree is preserved by evaluation at each
nontrivial factor because the polynomial is monic. -/
theorem root_product {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (h : ∀ i (g : Polynomial (A i)), g.Monic → 1 ≤ g.natDegree → ∃ x, g.eval x = 0)
    (f : Polynomial (∀ i, A i)) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    ∃ x, f.eval x = 0 := by
  have hr (i : ι) : ∃ x : A i, (f.map (Pi.evalRingHom A i)).eval x = 0 := by
    rcases subsingleton_or_nontrivial (A i) with hs | hn
    · exact ⟨0,hs.elim _ _⟩
    exact h i _ (hf.map _) (by rw [hf.natDegree_map]; exact hd)
  choose x hx using hr
  refine ⟨x,funext fun i => ?_⟩
  exact (eval_map_apply (p := f) (Pi.evalRingHom A i) x).symm.trans (hx i)

end Masullo.ADIV.Interpolation.NearbyCycles.Acyclic
