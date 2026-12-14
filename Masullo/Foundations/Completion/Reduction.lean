module

public import Masullo.Foundations.Completion.Tower

@[expose] public section
noncomputable section
namespace Masullo.System
open Ideal.Quotient
variable {R : Type*} [CommRing R] (F : System R) (a : R)

/-- The canonical reduction map, induced by the constant sequence. -/
def reduce : R ⧸ Ideal.span {a} →+* F.limit ⧸ Ideal.span {F.of a} :=
  Ideal.quotientMap _ F.of (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_singleton _)))))

/-- A deeper level is contained in the scalar multiple of each requested level. -/
def Shrinks : Prop :=
  ∀ n, ∃ N, n ≤ N ∧ ∀ x ∈ F.level N, ∃ y ∈ F.level n, a * y = x

theorem regular (ha : Function.Injective (a * ·)) (h : F.Shrinks a) :
    Function.Injective (F.of a * ·) := by
  intro x y e
  apply Subtype.ext
  funext n
  obtain ⟨N, hn, hs⟩ := h n
  obtain ⟨b, hb⟩ := mk_surjective (x.val N)
  obtain ⟨c, hc⟩ := mk_surjective (y.val N)
  have he : Ideal.Quotient.mk (F.level N) a * x.val N = Ideal.Quotient.mk (F.level N) a * y.val N :=
    congrArg (fun z : F.limit => z.val N) e
  rw [← hb, ← hc, ← map_mul, ← map_mul, Ideal.Quotient.eq] at he
  obtain ⟨d, hd, ed⟩ := hs _ he
  rw [← mul_sub] at ed
  rw [← F.compat x hn, ← F.compat y hn, ← hb, ← hc, factor_mk, factor_mk,
    Ideal.Quotient.eq, ← ha ed]
  exact hd

theorem reduce_injective (h : F.Shrinks a) : Function.Injective (F.reduce a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨b, rfl⟩ := mk_surjective z
  rw [reduce, Ideal.quotientMap_mk, eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  obtain ⟨x, hx⟩ := hz
  obtain ⟨N, _, hs⟩ := h 0
  obtain ⟨c, hc⟩ := mk_surjective (x.val N)
  have e : Ideal.Quotient.mk (F.level N) b = Ideal.Quotient.mk (F.level N) a * x.val N :=
    congrArg (fun z : F.limit => z.val N) hx
  rw [← hc, ← map_mul, Ideal.Quotient.eq] at e
  obtain ⟨d, _, hd⟩ := hs _ e
  rw [eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨d+c, by rw [mul_add, hd, sub_add_cancel]⟩

theorem reduce_surjective (ha : Function.Injective (a * ·)) (h : F.Shrinks a) :
    Function.Surjective (F.reduce a) := by
  intro z
  obtain ⟨x, rfl⟩ := mk_surjective z
  choose N hn hs using h
  choose b hb using fun i => mk_surjective (x.val i)
  have diff {i j : ℕ} (hij : i ≤ j) : b j - b i ∈ F.level i := by
    have e := F.compat x hij
    rw [← hb j, ← hb i, factor_mk, Ideal.Quotient.eq] at e
    exact e
  let u := fun i => max (N 0) (N i)
  have div (i : ℕ) : ∃ y, a * y = b (u i) - b (N 0) := by
    obtain ⟨y, _, hy⟩ := hs 0 _ (diff (le_max_left _ (N i)))
    exact ⟨y, hy⟩
  choose y hy using div
  have near (i j : ℕ) (hij : u i ≤ j) : b j - b (u i) ∈ F.level (N i) :=
    F.anti (le_max_right _ _) (diff hij)
  have adj (i : ℕ) : y (i+1) - y i ∈ F.level i := by
    let j := max (u i) (u (i+1))
    have h₁ : b j - b (u i) ∈ F.level (N i) := near i j (le_max_left _ _)
    have h₂ : b j - b (u (i+1)) ∈ F.level (N (i+1)) := near (i+1) j (le_max_right _ _)
    obtain ⟨d, hd, ed⟩ := hs i _ h₁
    obtain ⟨e, he, ee⟩ := hs (i+1) _ h₂
    have eq : y (i+1) - y i = d - e := by
      apply ha
      dsimp only
      rw [mul_sub, mul_sub a d, hy, hy, ed, ee, sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_left]
    rw [eq]
    exact (F.level i).sub_mem hd (F.anti (Nat.le_succ i) he)
  let w : F.limit := ⟨fun i => Ideal.Quotient.mk _ (y i), by
    unfold limit
    rw [TauCeti.mem_ringTowerLimit]
    intro i
    change F.step i (Ideal.Quotient.mk _ (y (i+1))) = Ideal.Quotient.mk _ (y i)
    rw [step, factor_mk, Ideal.Quotient.eq]
    exact adj i⟩
  refine ⟨Ideal.Quotient.mk _ (b (N 0)), ?_⟩
  rw [reduce, Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨w, ?_⟩
  apply Subtype.ext
  funext i
  change x.val i - Ideal.Quotient.mk (F.level i) (b (N 0)) = Ideal.Quotient.mk (F.level i) a * Ideal.Quotient.mk _ (y i)
  rw [← map_mul, hy, map_sub, ← F.compat x ((hn i).trans (le_max_right (N 0) _)),
    ← hb, factor_mk]

end Masullo.System
