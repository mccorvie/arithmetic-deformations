module

public import Masullo.PartI.Chapter1.Envelopes.PrimeAdjunction
import StacksFrontier.RingTheory.MvPolynomial.MonicSequenceRegular
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Complete I.3.5.3.1, p. 102. Adjoining finitely many dependent
labels to a presentation amounts to adjoining graph equations. We
check the equations on the original ring and on every base fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open RingTheory.Sequence MvPolynomial
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

/-- Regularity is invariant under a change of coordinates. -/
theorem regular_equiv (e : A ≃+* B) (xs : List A) :
    IsWeaklyRegular A xs ↔ IsWeaklyRegular B (xs.map e) :=
  e.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun r _ x => map_mul e r x

/-- The equations identifying extra variables with their chosen lifts,
followed by the previous equations in the coefficient ring. -/
@[expose] def graph (b : Fin n → A) (xs : List A) : List (MvPolynomial (Fin n) A) :=
  (List.ofFn fun i => X i - C (b i)) ++ xs.map C

private theorem graph_kernel (b : Fin n → A) :
    Ideal.ofList (List.ofFn fun i => X i - C (b i)) = RingHom.ker (eval b) := by
  let I := Ideal.ofList (List.ofFn fun i => X i - C (b i))
  have hi : I = Ideal.span (Set.range fun i => X i - C (b i)) := by
    unfold I Ideal.ofList
    congr 1
    ext x
    exact List.mem_ofFn
  change I = _
  rw [hi]
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, eval_X, eval_C, sub_self]
  · have he : Ideal.Quotient.mk I = ((Ideal.Quotient.mk I).comp C).comp (eval b) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, eval_C, RingHom.comp_apply]
      · intro i
        rw [RingHom.comp_apply, eval_X, RingHom.comp_apply, Ideal.Quotient.eq, hi]
        exact Ideal.subset_span ⟨i, rfl⟩
    intro x hx
    rw [← hi, ← Ideal.Quotient.eq_zero_iff_mem, he, RingHom.comp_apply,
      RingHom.mem_ker.mp hx, map_zero]

private theorem graph_regular (b : Fin n → A) (xs : List A) (hx : IsWeaklyRegular A xs) :
    IsWeaklyRegular (MvPolynomial (Fin n) A) (graph b xs) := by
  rw [graph, isWeaklyRegular_append_iff]
  constructor
  · simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq] using
      isWeaklyRegular_ofFn_aeval_X_of_monic n (fun i => Polynomial.X - Polynomial.C (b i))
        (fun _ => Polynomial.monic_X_sub_C _)
  · rw [smul_eq_mul, Ideal.mul_top, graph_kernel]
    rw [← isWeaklyRegular_map_algebraMap_iff (MvPolynomial (Fin n) A ⧸ RingHom.ker (eval b))]
    let e := RingHom.quotientKerEquivOfSurjective (f := eval b) (fun x => ⟨C x, eval_C _⟩)
    apply (regular_equiv e _).mpr
    have eh (x : A) : e (algebraMap (MvPolynomial (Fin n) A)
        (MvPolynomial (Fin n) A ⧸ RingHom.ker (eval b)) (C x)) = x :=
      (RingHom.quotientKerEquivOfSurjective_apply_mk _ _).trans (eval_C _)
    simpa only [List.map_map, Function.comp_def, eh, show List.map (fun x : A => x) xs = xs from List.map_id _] using hx

/-- Adjoining graph equations preserves relative regularity. -/
theorem graph_relative [Algebra (Polynomial ℤ) A] (b : Fin n → A) (xs : List A)
    (hx : RelativelyRegular A xs) : RelativelyRegular _ (graph b xs) := by
  refine ⟨graph_regular b xs hx.1, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let f := Algebra.TensorProduct.includeRight (R := Polynomial ℤ) (A := K) (B := A)
  let e := MvPolynomial.rTensorAlgEquiv (R := Polynomial ℤ) (S := K) (N := A) (σ := Fin n)
  have hmap (x : MvPolynomial (Fin n) A) : e ((1 : K) ⊗ₜ[Polynomial ℤ] x) = map f.toRingHom x := by
    ext d
    rw [coeff_rTensorAlgEquiv_tmul, coeff_map]
    rfl
  apply (regular_equiv e.toRingEquiv _).mpr
  simpa only [graph, List.map_append, List.map_map, List.map_ofFn, Function.comp_def,
    AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.includeRight_apply, hmap, map_sub,
    map_X, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f] using
      graph_regular (fun i => f (b i)) _ (hx.2 t)

/-- The old equations and the graph equations generate precisely the
kernel of the resulting presentation. -/
theorem graph_generates (b : Fin n → A) (xs : List A) (f : A →+* B)
    (hx : Ideal.ofList xs = RingHom.ker f) :
    Ideal.ofList (graph b xs) = RingHom.ker (f.comp (eval b)) := by
  have he : (eval b).comp C = RingHom.id A := RingHom.ext fun x => eval_C _
  have ha : RingHom.ker (f.comp (eval b)) = (RingHom.ker f).comap (eval b) := rfl
  have hs : Function.Surjective (eval b) := fun x => ⟨C x, eval_C _⟩
  rw [ha, graph, Ideal.ofList_append, graph_kernel, ← Ideal.map_ofList, hx, sup_comm]
  have h := Ideal.comap_map_of_surjective (eval b) hs ((RingHom.ker f).map C)
  rw [Ideal.map_map, he, Ideal.map_id] at h
  exact h.symm

end Masullo.ADII.Scholze.ToricNerve
