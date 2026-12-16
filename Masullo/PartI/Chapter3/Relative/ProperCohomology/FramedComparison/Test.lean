module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Lifting
import TauCeti.RingTheory.AdicCompletion.Pi

/-! Complete I.3.5.5.1. Pointwise test for an augmented column,
independent of the rings used for linearity. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory HomologicalComplex
open scoped Simplicial
variable {e : ℕ} {X Y X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y']
local notation "I[" p "]" => Fin p ↪o Fin e

/-- The formula on coefficients for the vertical differential. -/
@[expose] def diff (D : Fin e → Y → Y) (p : ℕ) (x : I[p] → Y) (I : I[p+1]) : Y :=
  ∑ j : Fin (p+1), (-1 : ℤ)^j.val • D (I j) (x (j.succAboveOrderEmb.trans I))

theorem diff_map (D : Fin e → Y → Y) (D' : Fin e → Y' → Y') (g : Y →+ Y')
    (hg : ∀ i x, g (D i x) = D' i (g x)) (p : ℕ) (x : I[p] → Y) (I : I[p+1]) :
    g (diff D p x I) = diff D' p (g ∘ x) I := by
  simp only [diff, map_sum, map_zsmul, hg, Function.comp_apply]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Exactness of a single
augmented column modulo a parameter. The last two functions are the
parameter actions on the two coefficient groups. -/
@[expose] def FibreExact (f : X → Y) (D : Fin e → Y → Y) (u : X → X) (v : Y → Y) : Prop :=
  (∀ x, (∃ y, f x = v y) → ∃ z, u z = x) ∧
  (∀ x : I[0] → Y, (∀ i, ∃ y, diff D 0 x i = v y) →
    ∃ z, ∀ i, ∃ y, f z - x i = v y) ∧
  (∀ n (x : I[n+1] → Y), (∀ i, ∃ y, diff D (n+1) x i = v y) →
    ∃ z, ∀ i, ∃ y, diff D n z i - x i = v y)

theorem diff_add (D : Fin e → Y →+ Y) (n : ℕ)
    (x y : I[n] → Y) (i : I[n+1]) :
    diff (fun j => D j) n (x+y) i =
      diff (fun j => D j) n x i + diff (fun j => D j) n y i := by
  simp only [diff, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A retraction commuting
with each fibre operator transfers exactness modulo the parameter. -/
theorem fibreExact_retract
    {f : X → Y} {D : Fin e → Y → Y} {u : X → X} {v : Y → Y}
    {f' : X' → Y'} {D' : Fin e → Y' → Y'} {u' : X' → X'} {v' : Y' → Y'}
    (p : X →+ X') (q : Y →+ Y') (i : X' →+ X) (j : Y' →+ Y)
    (hi : ∀ x, p (i x) = x) (hj : ∀ y, q (j y) = y)
    (hpu : ∀ x, p (u x) = u' (p x)) (hqv : ∀ x, q (v x) = v' (q x))
    (hjv : ∀ x, j (v' x) = v (j x))
    (hf : ∀ x, q (f x) = f' (p x)) (hf' : ∀ x, j (f' x) = f (i x))
    (hd : ∀ k x, q (D k x) = D' k (q x)) (hd' : ∀ k x, j (D' k x) = D k (j x))
    (h : FibreExact f D u v) : FibreExact f' D' u' v' := by
  have cyc {n : ℕ} (x : I[n] → Y') (hx : ∀ k, ∃ y, diff D' n x k = v' y) (k : I[n+1]) :
      ∃ y, diff D n (j ∘ x) k = v y := by
    obtain ⟨y,hy⟩ := hx k
    exact ⟨j y, (diff_map _ _ j hd' _ x k).symm.trans ((congrArg j hy).trans (hjv y))⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨z,hz⟩ := h.1 (i x) ⟨j y, (hf' x).symm.trans ((congrArg j hy).trans (hjv _))⟩
    exact ⟨p z, (hpu z).symm.trans ((congrArg p hz).trans (hi x))⟩
  · intro x hx
    obtain ⟨z,hz⟩ := h.2.1 _ (cyc x hx)
    refine ⟨p z, fun k => ?_⟩
    obtain ⟨y,hy⟩ := hz k
    have hq := congrArg q hy
    rw [map_sub, hf, Function.comp_apply, hj, hqv] at hq
    exact ⟨q y,hq⟩
  · intro n x hx
    obtain ⟨z,hz⟩ := h.2.2 n _ (cyc x hx)
    refine ⟨q ∘ z, fun k => ?_⟩
    obtain ⟨y,hy⟩ := hz k
    have hq := congrArg q hy
    rw [map_sub, diff_map _ _ q hd, Function.comp_apply, hj, hqv] at hq
    exact ⟨q y,hq⟩

section
variable {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T]
  {M : ModuleCat.{0} T} {K : CochainComplex (ModuleCat.{0} T) ℕ}
  (D : Fin e → (K ⟶ K))
local notation "single" => CochainComplex.single₀

/-- The test for the strict exterior column reduces to its coefficient formula. -/
theorem exterior_lift (t : T) (hD : ∀ i j n, Function.Commute ((D i).f n) ((D j).f n))
    (n : ℕ) (f : (single _).obj M ⟶ (exterior D hD).flip.X n)
    (g : M → K.X n) (hf : ∀ (x : M) (i : I[0]), f.f 0 x i = g x)
    (hm : IsAdicComplete (Ideal.span {t}) M)
    (hk : IsAdicComplete (Ideal.span {t}) (K.X n)) (hr : IsSMulRegular (K.X n) t)
    (h : FibreExact g (fun i x => (D i).f n x) (t • ·) (t • ·)) :
    QuasiIso f := by
  let C := (exterior D hD).flip.X n
  have he (p : ℕ) (x : I[p] → K.X n) (I : I[p+1]) :
      C.d p (p+1) x I = diff (fun i x => (D i).f n x) p x I := by
    change ((exterior D hD).d p (p+1)).f n x I = _
    rw [exterior_d, exteriorStep_f]
    exact wedge_apply _ _ _ _
  have hc (p : ℕ) : IsAdicComplete (Ideal.span {t}) (C.X p) := by
    change IsAdicComplete (Ideal.span {t}) (I[p] → K.X n)
    infer_instance
  have ht (p : ℕ) : IsSMulRegular (C.X p) t :=
    fun _ _ h => funext fun i => hr (congrFun h i)
  refine column_lift t f hm hc ht ?_ ?_ ?_
  · intro x hx
    let i : I[0] := ⟨⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩, by intro a; exact Fin.elim0 a⟩
    exact h.1 x ⟨0, (hf x i).symm.trans ((congrFun hx i).trans (smul_zero t).symm)⟩
  · intro x hx
    obtain ⟨z,hz⟩ := h.2.1 x (fun i => ⟨0, (he 0 x i).symm.trans
      ((congrFun hx i).trans (smul_zero t).symm)⟩)
    choose w hw using hz
    exact ⟨z,w,funext fun i => (congrArg (· - x i) (hf z i)).trans (hw i)⟩
  · intro p x hx
    obtain ⟨z,hz⟩ := h.2.2 p x (fun i => ⟨0, (he _ x i).symm.trans
      ((congrFun hx i).trans (smul_zero t).symm)⟩)
    choose w hw using hz
    exact ⟨z,w,funext fun i => (congrArg (· - x i) (he p z i)).trans (hw i)⟩

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
