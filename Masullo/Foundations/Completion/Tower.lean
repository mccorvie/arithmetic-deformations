module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.RingTheory.TowerLimit

@[expose] public section
noncomputable section
namespace Masullo

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The open ideals need only decrease. See ADII after Theorem 3.3.2. -/
structure System (R : Type*) [CommRing R] where
  level : ℕ → Ideal R
  anti : Antitone level

namespace System
open Ideal.Quotient
variable (F : System R)

def step (n : ℕ) : R ⧸ F.level (n+1) →+* R ⧸ F.level n :=
  factor (F.anti (Nat.le_succ n))

def limit : Subring (∀ n, R ⧸ F.level n) := TauCeti.ringTowerLimit F.step

def of : R →+* F.limit where
  toFun a := ⟨fun n => Ideal.Quotient.mk _ a, by unfold limit; rw [TauCeti.mem_ringTowerLimit]; intro n; rfl⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' a b := Subtype.ext (funext fun _ => map_add _ a b)
  map_mul' a b := Subtype.ext (funext fun _ => map_mul _ a b)

theorem compat (x : F.limit) {i j : ℕ} (h : i ≤ j) :
    factor (F.anti h) (x.val j) = x.val i := by
  induction h with
  | refl =>
    obtain ⟨a, ha⟩ := mk_surjective (x.val i)
    rw [← ha, factor_mk]
  | @step j h ih =>
    have e : F.step j (x.val (j+1)) = x.val j := by
      have E := x.property
      unfold limit at E
      rw [TauCeti.mem_ringTowerLimit] at E
      exact E j
    rw [← ih, ← e]
    obtain ⟨a, ha⟩ := mk_surjective (x.val (j+1))
    rw [← ha, step, factor_mk, factor_mk, factor_mk]

/-- Transport a compatible sequence using a cofinal choice of levels. -/
def map (G : System S) (f : R →+* S) (u : ℕ → ℕ) (hu : Monotone u)
    (h : ∀ n, F.level (u n) ≤ (G.level n).comap f) : F.limit →+* G.limit where
  toFun x := ⟨fun n => Ideal.quotientMap (G.level n) f (h n) (x.val (u n)), by
    unfold limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    change G.step n (Ideal.quotientMap (G.level (n+1)) f _ _) = Ideal.quotientMap (G.level n) f _ _
    rw [← F.compat x (hu (Nat.le_succ n))]
    obtain ⟨a, ha⟩ := mk_surjective (x.val (u (n+1)))
    rw [← ha, step, Ideal.quotientMap_mk, factor_mk, factor_mk, Ideal.quotientMap_mk]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' x y := Subtype.ext (funext fun _ => map_mul _ _ _)

end System
end Masullo
