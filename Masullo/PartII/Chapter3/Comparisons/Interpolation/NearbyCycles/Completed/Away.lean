module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Stages

/-! Complete II.3.8.4.1. The iterated Frobenius criterion persists on
the Laurent open. Neither localization is assumed injective. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory PrimeComparison.ArtinSchreier Perfection

variable (p : Nat.Primes)
    {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (t : R) (f : R →+* S) [Algebra R A] [Algebra S B]
    [IsLocalization.Away t A] [IsLocalization.Away (f t) B]
    (g : A →+* B)
    (comm : ∀ r, g (algebraMap R A r) = algebraMap S B (f r))

local notation "j" => algebraMap R A
local notation "k" => algebraMap S B

include t comm in
private theorem image_away
    (image : ∀ b : S, ∃ n : ℕ, ∃ a : R, b ^ (p.val ^ n) = f a) (y : B) :
    ∃ n : ℕ, ∃ x : A, y ^ (p.val ^ n) = g x := by
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj (f t) y
  obtain ⟨n,a,ha⟩ := image b
  have hu := (IsLocalization.Away.algebraMap_pow_isUnit (S := A) t m).pow (p.val ^ n)
  obtain ⟨x,hx⟩ := (show (j t ^ m) ^ (p.val ^ n) ∣ j a from hu.dvd)
  have hxa : x * (j t ^ m) ^ (p.val ^ n) = j a := (mul_comm _ _).trans hx.symm
  refine ⟨n,x, ?_⟩
  apply (hu.map g).mul_left_inj.mp
  rw [← map_mul g, hxa, comm, ← ha, map_pow k, ← hb, map_pow g, map_pow g, comm, mul_pow]

include t comm in
private theorem kernel_away
    (kernel : ∀ a : R, f a = 0 → ∃ n : ℕ, a ^ (p.val ^ n) = 0) (x : A) (hx : g x = 0) :
    ∃ n : ℕ, x ^ (p.val ^ n) = 0 := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj t x
  have h : k (f a) = k 0 := by rw [← comm, ← ha, map_mul, hx, zero_mul, map_zero]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (f t) h
  obtain ⟨l, hl⟩ := kernel (t ^ m * a) (by rw [map_mul, map_pow, hm, mul_zero])
  have he := congrArg j hl
  rw [map_pow, map_mul, map_pow, ← ha, map_zero, mul_left_comm, ← pow_add, mul_pow] at he
  refine ⟨l, ?_⟩
  apply ((IsLocalization.Away.algebraMap_pow_isUnit (S := A) t (m+n)).pow (p.val^l)).mul_left_inj.mp
  rw [zero_mul]
  exact he

include t comm in
/-- If all elements of the target land in the image after iterating
Frobenius and the kernel is nil, the localized map gives an exact row. -/
public theorem row_away (ha : (p.val : A) = 0) (hb : (p.val : B) = 0)
    (image : ∀ b : S, ∃ n : ℕ, ∃ a : R, b ^ (p.val ^ n) = f a)
    (kernel : ∀ a : R, f a = 0 → ∃ n : ℕ, a ^ (p.val ^ n) = 0) :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val) g := by
  let u := Stacks.ArtinSchreier.frobeniusRingHom A p.property ha
  let v := Stacks.ArtinSchreier.frobeniusRingHom B p.property hb
  refine row_of_iterates u.toAddMonoidHom v.toAddMonoidHom g.toAddMonoidHom
    (fun x => map_pow g x p.val) ?_ ?_
  · intro y
    obtain ⟨n,x,h⟩ := image_away p t f g comm image y
    exact ⟨n,x,(congrFun (pow_iterate p.val n) y).trans h⟩
  · intro x hx
    obtain ⟨n,h⟩ := kernel_away p t f g comm kernel x hx
    exact ⟨n,(congrFun (pow_iterate p.val n) x).trans h⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
