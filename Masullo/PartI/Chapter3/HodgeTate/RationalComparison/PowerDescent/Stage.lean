module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Nerve
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions
import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
ADII v1, Theorem 10.5.1, p. 37, lines 2938–2979.
Complete, Theorem I.3.1.3.1, pp. 76–77, lines 5638–5685.

The constant presentation, its actual block ideal, and the cosimplicial
algebra `D` inside the ambient polynomial rings. The kernel calculation uses
base change of the presentation over the integers, without any diagonal
identification of the blocks in the polynomial rings.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open MvPolynomial
open _root_.Masullo.ADII.Affine
open ToricPresentation (blockIndex)
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "P[" r "," T "]" => MvPolynomial (Fin r) T

section Integral

variable (A : SmoothZ) (W : generatingSets A.obj)

private def value (n : ℕ) (i : Fin ((n+1) * W.val.card)) : A.obj :=
  (W.val.equivFin.symm (finProdFinEquiv.symm i).2).val

private theorem onto (n : ℕ) : Function.Surjective (aeval (R := ℤ) (value A W n)) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  apply top_unique
  rw [← W.property]
  apply Algebra.adjoin_mono
  intro x hx
  refine ⟨finProdFinEquiv (0, W.val.equivFin ⟨x, hx⟩), ?_⟩
  simp only [value, Equiv.symm_apply_apply]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The integral ideal
`Iₙ` is the kernel of simultaneous evaluation of the `n+1` blocks. -/
def relations (n : ℕ) : Ideal P[(n+1)*W.val.card,ℤ] :=
  RingHom.ker (aeval (R := ℤ) (value A W n))

private theorem base_kernel {T ι : Type} [CommRing T] (v : ι → T)
    (hv : Function.Surjective (aeval (R := ℤ) v)) :
    RingHom.ker (aeval (R := S) (fun i => (1 : S) ⊗ₜ[ℤ] v i)) =
      Ideal.span (MvPolynomial.map (algebraMap ℤ S) '' (RingHom.ker (aeval (R := ℤ) v) :
        Set (MvPolynomial ι ℤ))) := by
  let I := RingHom.ker (aeval (R := ℤ) v)
  let G := Algebra.Generators.ofSurjective v hv
  let Q : Algebra.Presentation ℤ T ι I :=
    { toGenerators := G
      relation := fun i => i.val
      span_range_relation_eq_ker := by
        rw [G.ker_eq_ker_aeval_val]
        change Ideal.span (Set.range (Subtype.val : I → MvPolynomial ι ℤ)) = I
        rw [Subtype.range_coe, Ideal.span_eq] }
  have h := Q.span_range_relation_eq_ker_baseChange S
  have hr : Set.range (fun i : I => MvPolynomial.map (algebraMap ℤ S) i.val) =
      MvPolynomial.map (algebraMap ℤ S) '' (I : Set (MvPolynomial ι ℤ)) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩⟩
  rw [← hr]
  exact h.symm

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The actual kernel `J` of
the factorial stage is generated over `ℤ[q]` by the integral block relations. -/
theorem blocks_J (n : ℕ) :
    ((stage A W).blocks n).J =
      Ideal.span (MvPolynomial.map (algebraMap ℤ S) '' (relations A W n : Set _)) := by
  have h : ((stage A W).blocks n).ε =
      aeval (R := S) (fun i => (1 : S) ⊗ₜ[ℤ] value A W n i) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [ToricPresentation.blocks_eval, ToricPresentation.blockEval, aeval_X, aeval_X, stage_eval]
    rfl
  rw [Masullo.ADII.Presentation.J, h]
  exact base_kernel (value A W n) (onto A W n)

/-- Every substitution of blocks carries integral relations to integral relations. -/
theorem relations_map {n l : ℕ} (f : Fin (n+1) → Fin (l+1))
    {x : P[(n+1)*W.val.card,ℤ]} (hx : x ∈ relations A W n) :
    rename (blockIndex f) x ∈ relations A W l := by
  have h : (aeval (R := ℤ) (value A W l)).comp (rename (blockIndex f)) =
      aeval (R := ℤ) (value A W n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, aeval_X, value, blockIndex, Equiv.symm_apply_apply]
  exact (AlgHom.congr_fun h x).trans (RingHom.mem_ker.mp hx)

/-- Differences of any two copies of the same coordinate belong to the kernel. -/
theorem difference_mem {n : ℕ} (p q : Fin (n+1)) (i : Fin W.val.card) :
    X (finProdFinEquiv (q,i)) - X (finProdFinEquiv (p,i)) ∈ relations A W n := by
  apply RingHom.mem_ker.mpr
  simp only [map_sub, aeval_X, value, Equiv.symm_apply_apply, sub_self]

end Integral

section Charts

variable (V : Type) {K : Type} [CommRing V] [Field K] [Algebra V K]
  (A : SmoothZ) (W : generatingSets A.obj) (t : K) {r : ℕ}

/-- The ambient polynomial `f/t`, with integral numerator. -/
@[expose] def divided (t : K) (f : P[r,ℤ]) : P[r,K] :=
  C t⁻¹ * MvPolynomial.map (algebraMap ℤ K) f

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The algebra
`V[Y₀,…,Yₙ][Iₙ/t]` in each degree with all the simplex maps. -/
@[expose] def chart : PolynomialNerve V K W.val.card where
  ring n := Algebra.adjoin V (Set.range X ∪ divided t '' (relations A W n : Set _))
  hasX _ i := Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  relabel {n l} g x hx := by
    let φ : P[(n+1)*W.val.card,K] →ₐ[V] P[(l+1)*W.val.card,K] :=
      (rename (blockIndex g)).restrictScalars V
    have h : Algebra.adjoin V (Set.range X ∪ divided t '' (relations A W n : Set _)) ≤
        (Algebra.adjoin V (Set.range X ∪ divided t '' (relations A W l : Set _))).comap φ := by
      apply Algebra.adjoin_le
      rintro _ (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨_, (rename_X (blockIndex g) i).symm⟩)
      · refine Algebra.subset_adjoin (Or.inr ⟨_, relations_map A W g hy, ?_⟩)
        change divided t (rename _ y) = rename (blockIndex g) (divided t y)
        rw [divided, divided, map_rename, map_mul, rename_C]
    exact h hx

/-- The `n+1`-fold pullback has precisely the variables and the power-substituted
integral fractions as generators, with the same denominator. -/
theorem upstairs_ring (e n : ℕ) :
    ((chart V A W t).upstairs e).ring n =
      Algebra.adjoin V (Set.range X ∪ (expand e ∘ divided (r := (n+1)*W.val.card) t) '' (relations A W n : Set _)) := by
  let D := chart V A W t
  let B := Algebra.adjoin V (Set.range X ∪ (expand e ∘ divided (r := (n+1)*W.val.card) t) '' (relations A W n : Set _))
  have h : D.ring n ≤ B.comap ((expand e).restrictScalars V) := by
    apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
    · change expand e (X i) ∈ B
      rw [expand_X]
      exact B.pow_mem (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)) _
    · exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (⟨y, hy, rfl⟩ | ⟨i, rfl⟩)
    · exact h hy
    · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  · apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact X_mem_cover _ _ _
    · exact Algebra.subset_adjoin (Or.inl ⟨divided t y,
        Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩), rfl⟩)

end Charts
end Masullo.ADII.Hab.PowerDescent
