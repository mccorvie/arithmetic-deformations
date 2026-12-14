module

public import Masullo.Foundations.Completion.Tower

@[expose] public section
noncomputable section
namespace Masullo.System
variable {R S : Type*} [CommRing R] [CommRing S] (F : System R)

theorem map_of (G : System S) (f : R →+* S) (u : ℕ → ℕ) (hu : Monotone u)
    (h : ∀ n, F.level (u n) ≤ (G.level n).comap f) (a : R) :
    F.map G f u hu h (F.of a) = G.of (f a) := by
  apply Subtype.ext
  funext n
  rfl

theorem inverse (G : System R) (u v : ℕ → ℕ) (hu : Monotone u) (hv : Monotone v)
    (h : ∀ n, F.level (u n) ≤ (G.level n).comap (RingHom.id R))
    (k : ∀ n, G.level (v n) ≤ (F.level n).comap (RingHom.id R))
    (e : ∀ n, n ≤ u (v n)) :
    Function.LeftInverse (G.map F (RingHom.id R) v hv k) (F.map G (RingHom.id R) u hu h) := by
  intro x
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ _ (k n) (Ideal.quotientMap _ _ (h (v n)) (x.val (u (v n)))) = x.val n
  rw [← F.compat x (e n)]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (u (v n)))
  rw [← ha, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  rfl

/-- Mutual refinement by increasing indices preserves the inverse limit. -/
def cofinal (G : System R) (u v : ℕ → ℕ) (hu : Monotone u) (hv : Monotone v)
    (h : ∀ n, F.level (u n) ≤ G.level n) (k : ∀ n, G.level (v n) ≤ F.level n)
    (eu : ∀ n, n ≤ u n) (ev : ∀ n, n ≤ v n) : F.limit ≃+* G.limit where
  __ := F.map G (RingHom.id R) u hu h
  invFun := G.map F (RingHom.id R) v hv k
  left_inv := F.inverse G u v hu hv h k (fun n => (ev n).trans (eu _))
  right_inv := G.inverse F v u hv hu k h (fun n => (eu n).trans (ev _))

end Masullo.System
