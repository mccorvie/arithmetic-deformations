module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Graph
public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks
import Mathlib.Data.Fin.Tuple.Take

/-! Complete I.3.5.3.1, p. 102. Finite regular equations on an actual
toric stage. The setup uses the stage's given presentation and its
given lambda structure. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open RingTheory.Sequence MvPolynomial
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S

variable {R : Type} [CommRing R] [Algebra S R] {e k : ℕ}
    {U : ToricPresentation e R} {V : ToricPresentation k R}

/-- Global regular equations for a given finite presentation. -/
structure Equations (U : ToricPresentation e R) where
  xs : List P[e]
  generates : Ideal.ofList xs = U.J
  regular : RelativelyRegular _ xs

private theorem regular_take {B : Type} [CommRing B] (xs : List B)
    (h : IsWeaklyRegular B xs) (n : ℕ) : IsWeaklyRegular B (xs.take n) :=
  ((isWeaklyRegular_append_iff B (xs.take n) (xs.drop n)).mp
    (by rw [List.take_append_drop]; exact h)).1

/-- Turn a finite equation list into the initial segment indexing the
prime-envelope construction. The underlying presentation is unchanged. -/
@[expose] def Equations.setup (q : Equations U) : Setup P[e] R where
  toPresentation := U.toPresentation
  indices := Set.Iio q.xs.length
  lower := IsLowerSet.Iio _
  x i := q.xs.get ⟨i.val, i.property⟩
  generates := by
    refine Eq.trans ?_ q.generates
    unfold Ideal.ofList
    congr 1
    ext x
    change (∃ i : Set.Iio q.xs.length, q.xs.get ⟨i.val, i.property⟩ = x) ↔ x ∈ q.xs
    rw [List.mem_iff_get]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, i.property⟩, hi⟩,
      fun ⟨i, hi⟩ => ⟨⟨i.val, i.isLt⟩, hi⟩⟩
  regular n hn := by
    have h : n ≤ q.xs.length := le_of_not_gt fun h => by
      have hs : q.xs.length < q.xs.length := hn ⟨_, h⟩
      exact lt_irrefl _ hs
    change RelativelyRegular _ (List.ofFn (Fin.take n h q.xs.get))
    rw [Fin.ofFn_take_get]
    refine ⟨regular_take _ q.regular.1 n, fun t => ?_⟩
    rw [List.map_take]
    exact regular_take _ (q.regular.2 t) n

/-- The prime adjunction applies with a finite index set in every case. -/
theorem Equations.finite (q : Equations U) : q.setup.indices.Finite :=
  Set.finite_Iio _

private theorem rel_equiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (u : A ≃ₐ[S] B) (xs : List A)
    (hx : RelativelyRegular _ xs) : RelativelyRegular _ (xs.map u) := by
  refine ⟨(regular_equiv u.toRingEquiv xs).mp hx.1, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let w := Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := K)) u
  simpa only [List.map_map, Function.comp_def, AlgEquiv.coe_toRingEquiv,
    Algebra.TensorProduct.includeRight_apply, w, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq] using (regular_equiv w.toRingEquiv _).mp (hx.2 t)

/-- Change coordinates to a polynomial extension of the original
presentation. The new variables are evaluated at the chosen lifts. -/
def Equations.ofGraph (q : Equations U) {n : ℕ}
    (w : MvPolynomial (Fin n) P[e] ≃ₐ[S] P[k]) (b : Fin n → P[e])
    (hw : V.ε.toRingHom.comp w.toRingEquiv.toRingHom = U.ε.toRingHom.comp (eval b)) :
    Equations V where
  xs := (graph b q.xs).map w
  regular := rel_equiv w _ (graph_relative b _ q.regular)
  generates := by
    let f := w.toRingEquiv.toRingHom
    change Ideal.ofList ((graph b q.xs).map f) = RingHom.ker V.ε.toRingHom
    have he : RingHom.ker (V.ε.toRingHom.comp f) = (RingHom.ker V.ε.toRingHom).comap f := rfl
    rw [← Ideal.map_ofList, graph_generates _ _ U.ε.toRingHom q.generates, ← hw]
    exact (congrArg (Ideal.map f) he).trans (Ideal.map_comap_of_surjective f w.surjective _)

end Masullo.ADII.Scholze.ToricNerve
