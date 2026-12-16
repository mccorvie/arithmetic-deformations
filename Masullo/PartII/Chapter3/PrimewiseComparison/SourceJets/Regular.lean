module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Reflection of regularity on the closed fibre under a local flat map. -/

namespace Masullo.ADIV.PrimeComparison.FibreCriterion

open RingTheory Sequence

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A faithfully flat map detects regular sequences on the coefficient rings. -/
public theorem regular_of_faithful [Algebra A B] [Module.FaithfullyFlat A B] (xs : List A)
    (hx : Sequence.IsRegular B (xs.map (algebraMap A B))) :
    Sequence.IsRegular A xs := by
  have hh (i : ℕ) (hi : i < xs.length) :
      IsSMulRegular (B ⧸ (Ideal.ofList (xs.take i)).map (algebraMap A B)) (algebraMap A B xs[i]) := by
    have h := hx.regular_mod_prev i (by simpa using hi)
    rw [List.getElem_map, ← List.map_take, ← Ideal.map_ofList, smul_eq_mul, Ideal.mul_top] at h
    exact h
  constructor
  · constructor
    intro i hi
    rw [smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    let I := Ideal.ofList (xs.take i)
    change y ∈ I
    rw [← I.comap_map_eq_self_of_faithfullyFlat (B := B), Ideal.mem_comap]
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp (hh i hi)
    rw [smul_eq_mul, ← map_mul]
    exact Ideal.mem_map_of_mem _ hy
  · intro h
    rw [smul_eq_mul, Ideal.mul_top] at h
    apply hx.top_ne_smul
    rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList, ← h, Ideal.map_top]

/-- A local flat morphism of local rings detects regularity. -/
public theorem regular_of_flat [IsLocalRing A] [IsLocalRing B] (f : A →+* B)
    (hf : f.Flat) [IsLocalHom f] (xs : List A) (hx : Sequence.IsRegular B (xs.map f)) :
    Sequence.IsRegular A xs := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  let : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  let : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  exact regular_of_faithful (B := B) xs hx

end Masullo.ADIV.PrimeComparison.FibreCriterion
