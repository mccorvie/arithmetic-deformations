module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericRoots
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TorsionClosed
import TauCeti.RingTheory.Perfection

/-! Complete II.3.8.4.1. Lift coherent roots through a localization
whose kernel is killed by all roots of the parameter. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
open Perfection
variable {p : ℕ} [hp : Fact p.Prime] {B W : Type*}
    [CommRing B] [CommRing W] [Algebra B W]

local notation:max "c" n:arg => coeffMonoidHom _ p n
local notation "j" => algebraMap B W
local notation "f" => mapMonoidHom p (RingHom.toMonoidHom (algebraMap B W))

/-- Multiplication by each root of the parameter removes the ambiguity in a lift. -/
@[expose] def ClearsKernel (t : Perfection B p) (W : Type*) [CommRing W] [Algebra B W] : Prop :=
  ∀ n (x y : B), algebraMap B W x = algebraMap B W y → c n t * x = c n t * y

private theorem lift_scaled (t : Perfection B p) (ht : ClearsKernel t W) (x : Perfection W p)
    (hx : ∀ n, c n x ∈ (⊥ : Subalgebra B W)) : ∃ y, f y = f t * x := by
  choose g hg using fun n => Algebra.mem_bot.mp (hx n)
  have h (n : ℕ) : (c (n+1) t * g (n+1)) ^ p = c n t * g n := by
    rw [mul_pow,coeffMonoidHom_pow_p']
    apply ht n
    rw [map_pow,hg,hg,coeffMonoidHom_pow_p']
  refine ⟨⟨fun n => c n t * g n,h⟩,extMonoid fun n => ?_⟩
  change j (c n t * g n) = j (c n t) * c n x
  rw [map_mul,hg]

private theorem clear_all (t : Perfection B p) (ht : ClearsKernel t W)
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) [IsLocalization.Away (c 0 t) W]
    (x : Perfection W p) : ∃ m : ℕ, ∃ y, f y = x * f (t ^ m) := by
  obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj (c 0 t) (c 0 x)
  have h (n : ℕ) : c n (x * f (t^m)) ∈ (⊥ : Subalgebra B W) := by
    apply hc.mem_of_pow_pow_mem (n := n)
    rw [coeffMonoidHom_pow_p_pow_self,map_mul,map_pow,map_pow,coeffMonoidHom_mapMonoidHom]
    exact Algebra.mem_bot.mpr ⟨a,ha.symm⟩
  obtain ⟨y,hy⟩ := lift_scaled t ht _ h
  exact ⟨m+1,y,by rw [hy,pow_succ,map_mul,← mul_assoc,mul_comm (f t),mul_assoc,mul_comm (f t)]⟩

private def scaledMap {A : Type*} [CommRing A] (q : A ≃* Perfection B p)
    (t : A) [IsLocalization.Away (c 0 (q t)) W] (ht : ClearsKernel (q t) W)
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) :
    (Submonoid.powers t).LocalizationMap (Perfection W p) where
  toFun a := f (q a)
  map_mul' a b := by rw [map_mul,map_mul]
  isLocalizationMap := by
    constructor
    · rintro ⟨a,n,rfl⟩
      change IsUnit (f (q (t ^ n)))
      rw [map_pow,map_pow]
      apply IsUnit.pow
      exact isUnit_of_map_unit (coeffMonoidHom W p 0) _
        (IsLocalization.Away.algebraMap_isUnit (S := W) (c 0 (q t)))
    · intro x
      obtain ⟨m,y,hy⟩ := clear_all (q t) ht hc x
      refine ⟨⟨q.symm y,t ^ m,m,rfl⟩,?_⟩
      change x * f (q (t ^ m)) = f (q (q.symm y))
      rw [q.apply_symm_apply,map_pow q,hy]
    · intro a b hab
      refine ⟨⟨t,Submonoid.mem_powers _⟩,?_⟩
      change t * a = t * b
      apply q.injective
      rw [map_mul,map_mul]
      apply extMonoid
      intro n
      rw [map_mul,map_mul]
      exact ht n _ _ (congrArg (coeffMonoidHom W p n) hab)

/-- One more factor of the parameter clears the discrepancy between
successive lifts of roots in the generic ring. -/
def scaledEquiv {A : Type*} [CommRing A] (q : A ≃* Perfection B p)
    (t : A) [IsLocalization.Away (c 0 (q t)) W] (ht : ClearsKernel (q t) W)
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) :
    Localization.Away t ≃* Perfection W p :=
  (IsLocalization.toLocalizationMap (Submonoid.powers t) (Localization.Away t)).mulEquivOfLocalizations
    (scaledMap q t ht hc)

theorem scaledEquiv_apply {A : Type*} [CommRing A] (q : A ≃* Perfection B p)
    (t : A) [IsLocalization.Away (c 0 (q t)) W] (ht : ClearsKernel (q t) W)
    (hc : (⊥ : Subalgebra B W).IsPRootClosed p) (x : A) :
    scaledEquiv q t ht hc (algebraMap A (Localization.Away t) x) = f (q x) :=
  (IsLocalization.toLocalizationMap (Submonoid.powers t) (Localization.Away t)).mulEquivOfLocalizations_right_inv_apply
    (k := scaledMap q t ht hc) (x := x)

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
