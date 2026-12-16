module

public import Masullo.AppendixA.Relative.Construction.IntegralNerve
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Transition
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Jets

/-! Complete A.7.3.6. Descent of the ordinary jet evaluation. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory Hab RelativeNerve
open RelativeTotal RelativeTotal.Precision MvPolynomial
open scoped TensorProduct Simplicial
open RelFrame.Precision (gen map_gen)
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
variable {B D : Type} [CommRing B] [CommRing D] {m : ℕ}
variable (E : (smoothAlgebras R).FullSubcategory) {n : ℕ}

/-- Independent square-zero increments detect the ordered wedge including
its coefficient in slot zero. -/
theorem jet_vertices (n : ℕ) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra E.obj T) (_ : Algebra R T)
      (_ : IsScalarTower R E.obj T)
      (u : Fin (n+1) → E.obj →ₐ[R] T)
      (l : ModuleCat.of R T ⟶ ((relDeRham R).obj E).X n),
      (∃ I : Ideal T, IsNilpotent I ∧ ∀ i z, u i z - u 0 z ∈ I) ∧
      (∀ i z, (u i z - u 0 z)^2 = 0) ∧
      ∀ x : Fin (n+1) → E.obj, l (∏ i, u i (x i)) = wedge E x := by
  obtain ⟨T, _, _, _, _, v, l, ⟨I,hI,hv⟩, hs, hl⟩ := squareZeroVertices R E.obj n
  let u : Fin (n+1) → E.obj →ₐ[R] T := Fin.cons (IsScalarTower.toAlgHom R E.obj T) v
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    u, ModuleCat.ofHom (l.restrictScalars R), ⟨I,hI,?_⟩, ?_, ?_⟩
  · intro i z
    cases i using Fin.cases with
    | zero => rw [sub_self]; exact I.zero_mem
    | succ j => exact hv j z
  · intro i z
    cases i using Fin.cases with
    | zero => rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
    | succ j => exact hs j z
  · intro x
    change l (∏ i, u i (x i)) = _
    rw [Fin.prod_univ_succ]
    change l (algebraMap E.obj T (x 0) * ∏ i, v i (x i.succ)) = _
    rw [← Algebra.smul_def, map_smul, hl (fun i => x i.succ)]
    rfl

variable {E} {T : Type} [CommRing T] [Algebra R T]
    (u : Fin (n+1) → E.obj →ₐ[R] T)

/-- Extend the vertices from T to the coefficient ring tensored with T. -/
theorem jet_points (f : (A) →+* B)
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

/-- Evaluation of the same presentation commutes with changing the jet ring. -/
theorem poly_map (w : Points (R := R) E ⦋n⦌ B) (v : Points (R := R) E ⦋n⦌ D)
    (g : B →+* D) (hs : ∀ s, v.s s = g (w.s s)) (hv : ∀ i z, v.v i z = g (w.v i z))
    (V : generators F E) :
    poly F v V = g.comp (poly F w V) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [poly, eval₂Hom_C, RingHom.comp_apply, hs]
  · intro k
    obtain ⟨i, rfl⟩ := (indices F V ⦋n⦌).surjective k
    rcases i with i | ⟨j,x⟩ <;>
      simp only [poly, eval₂Hom_X', RingHom.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr, hv]


/-- Change coefficients of the jet before or after applying a linear
functional to the jet. The two resulting maps agree. -/
theorem jet_change (a : R →+* B) (b : B →+* D) (a' : R →+* D) (he : b.comp a = a')
    (M : ModuleCat.{0} R) (l : ModuleCat.of R T ⟶ M) :
    letI := a.toAlgebra
    letI := a'.toAlgebra
    let L : B ⊗[R] T →ₗ[B] ↥((ModuleCat.extendScalars a).obj M) :=
      ((ModuleCat.extendScalars a).map l).hom
    let L' : D ⊗[R] T →ₗ[D] ↥((ModuleCat.extendScalars a').obj M) :=
      ((ModuleCat.extendScalars a').map l).hom
    ∃ ψ : B ⊗[R] T →+* D ⊗[R] T,
      (∀ x, ψ (algebraMap B _ x) = algebraMap D _ (b x)) ∧
      (∀ x : T, ψ (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] x) ∧
      ∀ z, lower a b a' he M (L z) = L' (ψ z) := by
  let := a.toAlgebra
  let := a'.toAlgebra
  intro L L'
  let β : B →ₐ[R] D := { b with commutes' := RingHom.congr_fun he }
  let ψ := Algebra.TensorProduct.map β (AlgHom.id R T)
  refine ⟨ψ.toRingHom, fun x => ?_, fun x => ?_, fun z => ?_⟩
  · exact Algebra.TensorProduct.map_tmul β (AlgHom.id R T) x 1
  · change ψ (1 ⊗ₜ[R] x) = _
    rw [show ψ (1 ⊗ₜ[R] x) = β 1 ⊗ₜ[R] x from rfl, map_one]
  · induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      have hl : L (1 ⊗ₜ[R] y) = gen a M (l y) := rfl
      have hl' : L' (1 ⊗ₜ[R] y) = gen a' M (l y) := rfl
      change lower a b a' he M (L (x ⊗ₜ[R] y)) = L' (b x ⊗ₜ[R] y)
      rw [show x ⊗ₜ[R] y = x • ((1 : B) ⊗ₜ[R] y) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          show b x ⊗ₜ[R] y = b x • ((1 : D) ⊗ₜ[R] y) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul L, map_smul L', hl, hl', down_smul, down_gen]

end Masullo.ADI.Scholze.Construction.IntegralOrbit
