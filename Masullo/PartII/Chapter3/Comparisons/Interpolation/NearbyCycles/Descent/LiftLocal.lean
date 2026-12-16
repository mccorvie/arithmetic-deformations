module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpClopens
public import Mathlib.RingTheory.Jacobson.Radical

/-! Complete II.3.8.4.1. Evaluation of locally constant sections by
a stalkwise formula over the closed fibre. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants

/-- An element has the prescribed value in a neighbourhood of each
prime of the quotient, with the equality in the original ring. -/
@[expose] public def Represents {A B L : Type*} [CommRing A] [CommRing B] [CommRing L]
    (q : A →+* B) (ι : L →+* A) (f : LocallyConstant (PrimeSpectrum B) L) (a : A) : Prop :=
  ∀ x : PrimeSpectrum B, ∃ t : A, q t ∉ x.asIdeal ∧ t * a = t * ι (f x)

variable {A B L : Type*} [CommRing A] [CommRing B] [CommRing L]
    {q : A →+* B} {ι : L →+* A} {f g : LocallyConstant (PrimeSpectrum B) L} {a b : A}

/-- A surjection with kernel in the Jacobson radical detects the
representative uniquely since every maximal ideal lies on the closed fibre. -/
public theorem Represents.unique (ha : Represents q ι f a) (hb : Represents q ι f b)
    (hs : Function.Surjective q) (hk : RingHom.ker q ≤ Ring.jacobson A) : a = b := by
  let K : Ideal A := {
    carrier := {r | r * a = r * b}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy ↦ by
      change (x + y) * a = (x + y) * b
      rw [add_mul, add_mul, show x * a = x * b from hx, show y * a = y * b from hy]
    smul_mem' := fun r x hx ↦ by
      change r * x * a = r * x * b
      rw [mul_assoc, mul_assoc, show x * a = x * b from hx] }
  suffices K = ⊤ by
    have h : 1 ∈ K := this.symm ▸ Submodule.mem_top
    simpa only [one_mul] using (show 1 * a = 1 * b from h)
  by_contra hn
  obtain ⟨M, hm, hM⟩ := Ideal.exists_le_maximal K hn
  let x : PrimeSpectrum B :=
    ⟨M.map q, Ideal.map_isPrime_of_surjective hs (hk.trans (Ring.jacobson_le_of_isMaximal M))⟩
  obtain ⟨s, hs, hsa⟩ := ha x
  obtain ⟨t, ht, htb⟩ := hb x
  have h : s * t ∈ K := by
    change s * t * a = s * t * b
    rw [mul_comm s t, mul_assoc, hsa, ← mul_assoc, mul_comm t s, mul_assoc, ← htb, mul_assoc]
  exact x.isPrime.mul_notMem hs ht ((map_mul q s t) ▸ Ideal.mem_map_of_mem q (hM h))

/-- Addition can be tested on the intersection of the two neighbourhoods. -/
public theorem Represents.add (ha : Represents q ι f a) (hb : Represents q ι g b) :
    Represents q ι (f + g) (a + b) := by
  intro x
  obtain ⟨s, hs, hsa⟩ := ha x
  obtain ⟨t, ht, htb⟩ := hb x
  refine ⟨s * t, by rw [map_mul]; exact x.isPrime.mul_notMem hs ht, ?_⟩
  change s * t * (a + b) = s * t * ι (f x + g x)
  rw [map_add, mul_add, mul_add, mul_assoc s t b, htb, mul_assoc s t (ι (g x)),
    mul_comm s t, mul_assoc, hsa, mul_assoc]

/-- The local criterion is preserved by any square of ring maps. -/
public theorem Represents.map {A' B' : Type*} [CommRing A'] [CommRing B']
    {q' : A' →+* B'} {ι' : L →+* A'} (ha : Represents q ι f a)
    (u : A →+* A') (v : B →+* B') (hu : ∀ r, q' (u r) = v (q r))
    (hi : ∀ l, u (ι l) = ι' l) :
    Represents q' ι' (LocallyConstant.comap (Sharp.pull v) f) (u a) := by
  intro x
  obtain ⟨t, ht, h⟩ := ha (PrimeSpectrum.comap v x)
  refine ⟨u t, by rw [hu]; exact ht, ?_⟩
  change u t * u a = u t * ι' (f (PrimeSpectrum.comap v x))
  rw [← hi, ← map_mul, ← map_mul, h]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
