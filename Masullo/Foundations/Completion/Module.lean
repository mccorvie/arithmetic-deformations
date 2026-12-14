module

public import Masullo.Foundations.Completion.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section
namespace Masullo.System
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Compatible families of residues for an arbitrary descending module filtration. -/
def sections (K : ℕ → Submodule R M) (h : Antitone K) :
    Submodule R (∀ n, M ⧸ K n) where
  carrier := {x | ∀ n, Submodule.factor (h (Nat.le_succ n)) (x (n+1)) = x n}
  add_mem' hx hy n := by simp [hx n, hy n]
  zero_mem' n := by simp
  smul_mem' a x hx n := by simp [hx n]

variable (F : System R)

/-- GB Def. 2.1.4 applied to the module M. -/
def moduleLimit (M : Type*) [AddCommGroup M] [Module R M] :=
  sections (fun n => F.level n • (⊤ : Submodule R M))
    (fun _ _ h => Submodule.smul_mono (F.anti h) le_rfl)

/-- The module tower for the regular module simplifies to the ring tower. -/
theorem regular_levels : (fun n => F.level n • (⊤ : Submodule R R)) = F.level := by
  funext n
  change F.level n * ⊤ = _
  exact Ideal.mul_top _

theorem regular_sections (x : ∀ n, R ⧸ F.level n) :
    x ∈ sections F.level F.anti ↔ x ∈ F.limit := by
  unfold limit
  rw [TauCeti.mem_ringTowerLimit]
  change (∀ n, Submodule.factor (F.anti (Nat.le_succ n)) (x (n+1)) = x n) ↔
    ∀ n, F.step n (x (n+1)) = x n
  apply forall_congr'
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n+1))
  rw [← ha]
  rfl

end Masullo.System
