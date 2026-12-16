module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Extension

/-! Complete II.3.8.4.1. Maps between p-primary groups can be tested on
the subgroup killed by p when the source is p-divisible. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary
universe v

variable {X Y V : Type v} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] {p : ℕ}

private theorem detects (hX : ∀ x : X, ∃ n : ℕ, p^n • x = 0)
    (f : X →+ Y) (h : ∀ x : X, p • x = 0 → f x = 0 → x = 0) : Function.Injective f := by
  suffices ∀ x : X, f x = 0 → x = 0 by
    exact fun a b hab => sub_eq_zero.mp (this _ (by rw [map_sub, hab, sub_self]))
  intro x hx
  obtain ⟨n,hn⟩ := hX x
  induction n generalizing x with
  | zero => simpa only [pow_zero, one_smul] using hn
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    exact h x (ih (p • x) (by rw [map_nsmul, hx, smul_zero]) hn) hx

private theorem onto (hY : ∀ y : Y, ∃ n : ℕ, p^n • y = 0)
    (dX : Function.Surjective (fun x : X => p • x)) (f : X →+ Y)
    (h : ∀ y : Y, p • y = 0 → ∃ x, f x = y) : Function.Surjective f := by
  intro y
  obtain ⟨n,hn⟩ := hY y
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_smul] at hn
    exact ⟨0,(map_zero f).trans hn.symm⟩
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    obtain ⟨a,ha⟩ := ih (p • y) hn
    obtain ⟨x,hx⟩ := dX a
    change p • x = a at hx
    obtain ⟨b,hb⟩ := h (y - f x) (by rw [smul_sub, ← map_nsmul, hx, ha, sub_self])
    exact ⟨x+b, by rw [map_add, hb, add_sub_cancel]⟩

/-- An identification of the subgroups killed by p extends to an isomorphism
of p-primary p-divisible groups. No finiteness of the subgroups is required. -/
public theorem equiv (hp : p.Prime)
    (hX : ∀ x : X, ∃ n : ℕ, p^n • x = 0) (hY : ∀ y : Y, ∃ n : ℕ, p^n • y = 0)
    (dX : Function.Surjective (fun x : X => p • x))
    (dY : Function.Surjective (fun y : Y => p • y))
    (i : V →+ X) (j : V →+ Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (ri : ∀ x : X, p • x = 0 ↔ ∃ v, i v = x)
    (rj : ∀ y : Y, p • y = 0 ↔ ∃ v, j v = y) :
    ∃ e : X ≃+ Y, ∀ v, e (i v) = j v := by
  obtain ⟨f,hf⟩ := extend hp hY dY i j hi
  have hinj : Function.Injective f := by
    apply detects hX
    intro x h hx
    obtain ⟨v,rfl⟩ := (ri x).mp h
    have hv : v = 0 := hj ((hf v).symm.trans (hx.trans (map_zero j).symm))
    rw [hv, map_zero]
  have hsurj : Function.Surjective f := by
    apply onto hY dX
    intro y h
    obtain ⟨v,rfl⟩ := (rj y).mp h
    exact ⟨i v,hf v⟩
  exact ⟨AddEquiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
