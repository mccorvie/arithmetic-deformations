module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatchClear

/-! Complete II.3.8.4.1. From two compatible generic-fibre lifts to one
approximation in the ring, controlling both components. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
universe u

open Completed TiltSpread
variable {p : ℕ} {R S A B C T U : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    [CommRing T] [CommRing U]
    {i : R →+* A} {j : R →+* B} {a : A →+* C} {b : B →+* C}
    {f : R →+* S} {g : A →+* T} {h : B →+* U} {l : S →+* T} {r : S →+* U}

local notation:max "K(" D "," q ")" => AdicCompletion (Ideal.span {((q : ℕ) : D)}) D
local notation:max "η(" D "," q ")" => algebraMap D K(D,q)
local notation:max "α(" v "," q ")" => adicHom v (map_natCast v q)
local notation:max "π(" v "," q ")" => punctureMap v (map_natCast v q)

local notation:max "L(" D "," q ")" => Localization.Away (η(D,q) (q : D))
local notation:max "λ₀(" D "," q ")" => algebraMap K(D,q) L(D,q)

private theorem on_leg {z : T} {x : K(A,p)} {n m : ℕ} {w : R}
    (s : Square f i g l)
    (he : (p : K(T,p)) ^ m * α(g,p) x = (p : K(T,p)) ^ n * η(T,p) z)
    (hw : (p : K(A,p)) ^ (n+m+3) ∣ x - η(A,p) (i w)) :
    (p:T) ^ (n+m+3) ∣ (p:T)^m * l (f w) - (p:T)^n * z := by
  have hu := dvd_mul_of_dvd_right (transport g hw) ((p : K(T,p))^m)
  rw [mul_sub, he, show g (i w) = l (f w) from RingHom.congr_fun s.comm.symm w] at hu
  apply reflect
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_natCast]
  exact (dvd_neg.mp (by rw [neg_sub]; exact hu))

/-- If two lifts agree over the punctured overlap, there is an ordinary
numerator approximating them both with three powers to spare. -/
public theorem simultaneous (ch : Charts i j a b) (s : Square f i g l) (t : Square f j h r)
    {e : L(A,p)} {e' : L(B,p)} {m : ℕ} {z : S}
    (he : (p : L(T,p)) ^ m * π(g,p) e = into (p:T) (l z))
    (he' : (p : L(U,p)) ^ m * π(h,p) e' = into (p:U) (r z))
    (heq : π(a,p) e = π(b,p) e') :
    ∃ (n : ℕ) (w : R), (p : T × U) ^ (n+m+3) ∣
      (p : T × U)^m * (l.prod r) (f w) - (p : T × U)^n * (l.prod r) z := by
  obtain ⟨n,x,y,ha,hg,hh⟩ := clear he he' heq
  obtain ⟨w,hx,hy⟩ := glue ch x y ha (n+m+3)
  obtain ⟨c,hc⟩ := on_leg s hg hx
  obtain ⟨d,hd⟩ := on_leg t hh hy
  have hp (i : ℕ) : ((p : T × U)^i).1 = (p:T)^i := map_pow (RingHom.fst T U) (p : T × U) i
  have hq (i : ℕ) : ((p : T × U)^i).2 = (p:U)^i := map_pow (RingHom.snd T U) (p : T × U) i
  refine ⟨n, w, (c,d), Prod.ext ?_ ?_⟩
  · simpa only [Prod.fst_sub, Prod.fst_mul, hp,
      RingHom.prod_apply] using hc
  · simpa only [Prod.snd_sub, Prod.snd_mul, hq,
      RingHom.prod_apply] using hd


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
