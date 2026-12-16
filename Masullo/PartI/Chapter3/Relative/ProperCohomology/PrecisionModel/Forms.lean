module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Words
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Coefficients
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Jets

/-! The additive Taylor evaluation in every degree. Complete I.3.5.5.1,
p. 108. Only the finite jet seen by the ordered wedge is needed. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]


open RelFrame.Precision (gen gen_smul gen_induction map_gen)
open KaehlerDifferential
variable {B : Type} [CommRing B] (f : AdicCompletion
  (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R) →+* B) (q : ℚ →+* B)
local notation "c" => f.comp (constIncl R)
local notation "X[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n
local notation "Y[" n "]" => Functor.obj (ModuleCat.extendScalars c) X[n]


/-- The form represented by an ordered tuple, including the coefficient
in slot zero. -/
@[expose] def wedge (E : Sm) {n : ℕ} (x : Fin (n+1) → E.obj) :
    ↥(⋀[E.obj]^n (KaehlerDifferential R E.obj)) :=
  x 0 • exteriorPower.ιMulti E.obj n (fun i => D R E.obj (x i.succ))

section

variable (E) {T : Type} [CommRing T] [Algebra E.obj T] [Algebra R T]
    [IsScalarTower R E.obj T] {n : ℕ} (v : Fin n → E.obj →ₐ[R] T)

private theorem wedge_prod (l : T →ₗ[E.obj] ⋀[E.obj]^n (KaehlerDifferential R E.obj))
    (hl : ∀ y : Fin n → E.obj, l (∏ i, v i (y i)) =
      exteriorPower.ιMulti E.obj n (fun i => D R E.obj (y i)))
    (x : Fin (n+1) → E.obj) :
    let u : Fin (n+1) → E.obj →ₐ[R] T := Fin.cons (IsScalarTower.toAlgHom R E.obj T) v
    l (∏ i, u i (x i)) = wedge (R := R) E (n := n) x := by
  intro u
  rw [Fin.prod_univ_succ]
  change l (algebraMap E.obj T (x 0) * ∏ i, v i (x i.succ)) = _
  rw [← Algebra.smul_def, map_smul, hl (fun i => x i.succ)]
  rfl

private theorem lift_points (u : Fin (n+1) → E.obj →ₐ[R] T)
    (hu : ∃ I : Ideal T, IsNilpotent I ∧ ∀ i z, u i z - u 0 z ∈ I)
    (hf : IsNilpotent (f hA)) :
    letI : Algebra R B := (f.comp (constIncl R)).toAlgebra
    let j : T →ₐ[R] B ⊗[R] T := Algebra.TensorProduct.includeRight
    let k : (A) →+* B ⊗[R] T := (algebraMap B (B ⊗[R] T)).comp f
    ∃ w : Points (R := R) E ⦋n⦌ (B ⊗[R] T), (∀ s : S, w.s s = k (algebraMap S (A) s)) ∧
      (∀ r, w.v 0 (algebraMap R E.obj r) = k (constIncl R r)) ∧
      ∀ i z, w.v i z = j (u i z) := by
  let : Algebra R B := (f.comp (constIncl R)).toAlgebra
  intro j k
  have hv (i : Fin (n+1)) (r : R) : j (u i (algebraMap R E.obj r)) = k (constIncl R r) := by
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply R B (B ⊗[R] T)]
    rfl
  obtain ⟨I, ⟨l,hl⟩, hi⟩ := hu
  refine ⟨{ s := k.comp (algebraMap S (A))
            v := fun i => (j.comp (u i)).toRingHom
            over := fun i r => (hv i r).trans (hv 0 r).symm
            nil := hf.map (algebraMap B (B ⊗[R] T))
            near := ⟨I.map j.toRingHom, ⟨l, ?_⟩, ?_⟩ }, fun _ => rfl, hv 0, fun _ _ => rfl⟩
  · rw [← Ideal.map_pow, hl, Ideal.zero_eq_bot, Ideal.map_bot]; rfl
  · intro i z
    change j.toRingHom (u i z) - j.toRingHom (u 0 z) ∈ _
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (hi i z)

end

section
include q

variable (E) in
/-- Paper: ADII v1 (9.3.1), p. 27. Complete (I.3.5.5.2), p. 108.
The evaluation in degree n, for any rational scalar extension killing
a power of h. Its target is the actual extension of relative forms. -/
theorem exists_forms (hf : IsNilpotent (f hA)) (n : ℕ) :
    ∃ g : ((expandedNerve F).obj E).obj ⦋n⦌ →+ ↥(Y[n]),
      Bounded F E ⦋n⦌ g ∧
      (∀ r x, g (scalars F E ⦋n⦌ r * x) = f r • g x) ∧
      ∀ r (x : Fin (n+1) → List E.obj),
        g (word F E r x) = f r • gen c X[n] (wedge E (fun i => (x i).prod)) := by
  obtain ⟨T, _, _, _, _, v, l, ⟨I,hI,hv⟩, hl⟩ := infinitesimalVertices R E.obj n
  let u : Fin (n+1) → E.obj →ₐ[R] T := Fin.cons (IsScalarTower.toAlgHom R E.obj T) v
  have hu : ∃ I : Ideal T, IsNilpotent I ∧ ∀ i z, u i z - u 0 z ∈ I := by
    refine ⟨I, hI, fun i z => ?_⟩
    cases i using Fin.cases with
    | zero => rw [sub_self]; exact I.zero_mem
    | succ j => exact hv j z
  let : Algebra R B := (f.comp (constIncl R)).toAlgebra
  let j : T →ₐ[R] B ⊗[R] T := Algebra.TensorProduct.includeRight
  let k : (A) →+* B ⊗[R] T := (algebraMap B (B ⊗[R] T)).comp f
  let := ((algebraMap B (B ⊗[R] T)).comp q).toAlgebra
  obtain ⟨w, hs, h₀, hw⟩ := lift_points E f u hu hf
  obtain ⟨g, hg, hp⟩ := exists_evaluation F w
  have hsc := evaluation_scalars F w k hs h₀ g hp
  let L : ModuleCat.of R T ⟶ X[n] := ModuleCat.ofHom (l.restrictScalars R)
  let b : B ⊗[R] T →ₗ[B] ↥(Y[n]) := ((ModuleCat.extendScalars c).map L).hom
  have hb (t : T) : b (j t) = gen c X[n] (l t) := rfl
  let a := b.toAddMonoidHom.comp g.toAddMonoidHom
  refine ⟨a, bounded_comp F hg b.toAddMonoidHom, ?_, ?_⟩
  · intro r x
    change b (g _) = f r • b (g x)
    rw [map_mul, hsc]
    exact (congrArg b (Algebra.smul_def (f r) (g x)).symm).trans (map_smul b _ _)
  · intro r x
    change b (g _) = _
    rw [evaluation_word F w g hp, hsc]
    have he : ∏ i, w.v i (x i).prod = j (∏ i, u i (x i).prod) := by
      rw [map_prod]
      exact Finset.prod_congr rfl (fun i _ => hw i _)
    rw [he]
    refine (congrArg b (Algebra.smul_def (f r) _).symm).trans ?_
    rw [map_smul, hb]
    exact congrArg (fun z : ↥(X[n]) => f r • gen c X[n] z)
      (wedge_prod E v l hl (fun i => (x i).prod))

end

end Masullo.ADII.Scholze.RelativeTotal.Precision
