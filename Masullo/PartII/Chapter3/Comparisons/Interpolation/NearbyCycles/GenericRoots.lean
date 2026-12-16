module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.RelativeFrobenius
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Complete II.3.8.4.1. Compatible systems of p-power roots on the generic open. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open Perfection

variable {p : ℕ} [hp : Fact p.Prime] {B W : Type*}
    [CommRing B] [CommRing W] [Algebra B W]

local notation:max "c" n:arg => coeffMonoidHom _ p n
local notation "j" => algebraMap B W
local notation "f" => mapMonoidHom p (RingHom.toMonoidHom (algebraMap B W))

private theorem unit_of_initial (x : Perfection W p) (hx : IsUnit (c 0 x)) : IsUnit x := by
  have h (n : ℕ) : IsUnit (c n x) := isUnit_of_dvd_unit (dvd_pow_self _ (pow_ne_zero n hp.out.ne_zero))
    ((coeffMonoidHom_pow_p_pow_self x n).symm ▸ hx)
  choose g hg using fun n => isUnit_iff_exists_inv.mp (h n)
  have hg' (n : ℕ) : g (n+1) ^ p = g n := by
    apply (h n).mul_right_inj.mp
    rw [hg, ← coeffMonoidHom_pow_p' x n, ← mul_pow, hg, one_pow]
  refine isUnit_iff_exists_inv.mpr ⟨⟨g, hg'⟩, extMonoid fun n => ?_⟩
  exact hg n

private theorem lift_integral (hi : Function.Injective (j)) (x : Perfection W p)
    (hx : ∀ n, c n x ∈ (⊥ : Subalgebra B W)) : ∃ y, f y = x := by
  choose g hg using fun n => Algebra.mem_bot.mp (hx n)
  have hg' (n : ℕ) : g (n+1) ^ p = g n := by
    apply hi
    rw [map_pow, hg, hg, coeffMonoidHom_pow_p']
  exact ⟨⟨g, hg'⟩, extMonoid fun n => hg n⟩

private theorem clear_roots (hi : Function.Injective (j))
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) (t : Perfection B p)
    [IsLocalization.Away (c 0 t) W] (x : Perfection W p) :
    ∃ m : ℕ, ∃ y, f y = x * f (t ^ m) := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (c 0 t) (c 0 x)
  refine ⟨m, lift_integral hi _ fun n => hc.mem_of_pow_pow_mem (n := n) ?_⟩
  rw [coeffMonoidHom_pow_p_pow_self, map_mul, map_pow, map_pow, coeffMonoidHom_mapMonoidHom]
  exact Algebra.mem_bot.mpr ⟨a, ha.symm⟩

private def genericMap {A : Type*} [CommMonoid A] (q : A ≃* Perfection B p)
    (t : A) [IsLocalization.Away (c 0 (q t)) W] (hi : Function.Injective (j))
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) :
    (Submonoid.powers t).LocalizationMap (Perfection W p) where
  toFun a := f (q a)
  map_mul' a b := by rw [map_mul, map_mul]
  isLocalizationMap := by
    constructor
    · rintro ⟨a, n, rfl⟩
      change IsUnit (f (q (t ^ n)))
      rw [map_pow, map_pow]
      exact (unit_of_initial _ (IsLocalization.Away.algebraMap_isUnit (S := W) (c 0 (q t)))).pow n
    · intro x
      obtain ⟨m, y, hy⟩ := clear_roots hi hc (q t) x
      refine ⟨⟨q.symm y, t ^ m, m, rfl⟩, ?_⟩
      change x * f (q (t ^ m)) = f (q (q.symm y))
      rw [q.apply_symm_apply, map_pow q, hy]
    · intro a b hab
      refine ⟨1, congrArg (_ * ·) (q.injective (extMonoid fun n => hi ?_))⟩
      exact congrArg (coeffMonoidHom W p n) hab

/-- Localizing a multiplicative perfection gives every compatible system
of roots in the generic ring. A single denominator for the first term
suffices, because root closure then clears all higher terms. -/
public def genericEquiv {A : Type*} [CommRing A] (q : A ≃* Perfection B p)
    (t : A) [IsLocalization.Away (c 0 (q t)) W] (hi : Function.Injective (j))
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) :
    Localization.Away t ≃* Perfection W p :=
  (IsLocalization.toLocalizationMap (Submonoid.powers t) (Localization.Away t)).mulEquivOfLocalizations
    (genericMap q t hi hc)

/-- The multiplicative comparison extends the chosen map on the integral
rings, followed by localization of every coefficient. -/
public theorem genericEquiv_apply {A : Type*} [CommRing A] (q : A ≃* Perfection B p)
    (t : A) [IsLocalization.Away (c 0 (q t)) W] (hi : Function.Injective (j))
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) (x : A) :
    genericEquiv q t hi hc (algebraMap A (Localization.Away t) x) = f (q x) :=
  (IsLocalization.toLocalizationMap (Submonoid.powers t) (Localization.Away t)).mulEquivOfLocalizations_right_inv_apply
    (k := genericMap q t hi hc) (x := x)

/-- Over a p-complete ring the zeroth coordinate of the lifted root
sequence is the sharp map. -/
public theorem roots_zero [Fact (¬IsUnit (p : B))] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (x : PreTilt B p) :
    c 0 ((quotientMulEquiv p (Ideal.span {(p : B)})).symm x) = x.untilt := by
  exact coeff_zero_symm_quotientMulEquiv x

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
