module

public import Masullo.Foundations.Completion.Reduction
public import TauCeti.RingTheory.DividedPowers.PDFiltration
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
noncomputable section
namespace Masullo
open scoped Pointwise
variable {R S : Type*} [CommRing R] [CommRing S]

namespace System
variable (F : System R)

def factorial : System R where
  level n := (n.factorial : R) • F.level n
  anti := by
    intro i j hij x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hij
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨(d : R) * y, (F.level i).mul_mem_left _ (F.anti hij hy), ?_⟩
    simp only [smul_eq_mul, hd, Nat.cast_mul, mul_assoc]

theorem factorial_shrinks (m : ℕ) (hm : 0 < m) : F.factorial.Shrinks (m : R) := by
  intro n
  let N := n + m * n.factorial
  have hn : n ≤ N := Nat.le_add_right _ _
  refine ⟨N, hn, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨d, hd⟩ : m * n.factorial ∣ N.factorial :=
    Nat.dvd_factorial (Nat.mul_pos hm (Nat.factorial_pos n)) (Nat.le_add_left _ _)
  refine ⟨(n.factorial : R) * ((d : R) * y), ?_, ?_⟩
  · exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (F.level n).mul_mem_left (d : R) (F.anti hn hy), rfl⟩
  · simp only [smul_eq_mul, hd, Nat.cast_mul, mul_assoc]

end System

variable {I : Ideal R} {J : Ideal S}

/-- GB 2.1.4, with the harmless zero-th quotient included. -/
def pdSystem (γ : DividedPowers I) : System R :=
  System.factorial ⟨γ.pdFiltration, γ.pdFiltration_antitone⟩

theorem pd_le {γ : DividedPowers I} {δ : DividedPowers J} {f : R →+* S}
    (hf : DividedPowers.IsDPMorphism γ δ f) (n : ℕ) :
    (pdSystem γ).level n ≤ ((pdSystem δ).level n).comap f := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact (Submodule.mem_smul_pointwise_iff_exists (f _) _ _).mpr
    ⟨f y, hf.map_pdFiltration_le n (Ideal.mem_map_of_mem _ hy), by
      simp only [smul_eq_mul, map_mul, map_natCast]⟩

end Masullo
