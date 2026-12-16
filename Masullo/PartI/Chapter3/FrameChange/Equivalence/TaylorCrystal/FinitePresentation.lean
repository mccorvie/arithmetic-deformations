module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Presentation
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Polynomial.Quotient

/-! Complete I.3.5.7, p. 112. Polynomial representatives modulo
every power of the joint ideal of the completed presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {d p : ℕ} [Fact p.Prime] (T : PDTest p) (c : Fin d → T.B)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "Q(" T "," c ")" => P(T) ⧸ L(T,c)
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "J(" T "," c ")" => Ideal.span {(p : D(T,c)), base T c (PDTest.q T) - 1}

private theorem reduction_ker {B ι : Type} [CommRing B] (K : Ideal B) :
    (⊥ : Ideal (MvPolynomial ι (B ⧸ K))).comap (MvPolynomial.map (Ideal.Quotient.mk K)) =
      K.map C := by
  ext z
  rw [Ideal.mem_comap,Ideal.mem_bot,mem_map_C_iff]
  constructor
  · intro h i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← coeff_map,h,AddMonoidAlgebra.coeff_zero]
    rfl
  · intro h
    apply MvPolynomial.ext
    intro i
    rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem.mpr (h i),AddMonoidAlgebra.coeff_zero]
    rfl

theorem poly_membership (n : ℕ) (z : P(T)) :
    poly T c z ∈ J(T,c) ^ n ↔
      MvPolynomial.map (Ideal.Quotient.mk (I(T) ^ n)) z ∈
        (L(T,c)).map (MvPolynomial.map (Ideal.Quotient.mk (I(T) ^ n))) := by
  rw [← map_joint,← Ideal.map_pow,poly,RingHom.comp_apply,
    AdicCompletion.algebraMap_mem_map_pow_iff]
  rw [joint, ← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  let ρ := MvPolynomial.map (σ := Fin d × ℕ) (Ideal.Quotient.mk (I(T) ^ n))
  have hρ : Function.Surjective ρ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  rw [← Ideal.mem_comap (f := MvPolynomial.map (Ideal.Quotient.mk (I(T) ^ n))),
    Ideal.comap_map_of_surjective ρ hρ,
    show Ideal.comap ρ ⊥ = _ from reduction_ker (I(T) ^ n),sup_comm]
  rw [show Ideal.comap (Ideal.Quotient.mk (L(T,c))) ⊥ = L(T,c) from Ideal.mk_ker]

theorem dense_poly (n : ℕ) (y : D(T,c)) :
    ∃ z, y - poly T c z ∈ J(T,c) ^ n := by
  obtain ⟨w,hw⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (joint_fg T c) n y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨z,?_⟩
  rw [← map_joint, ← Ideal.map_pow]
  exact hw

end Masullo.ADII.Scholze.TaylorCrystal.Relative
