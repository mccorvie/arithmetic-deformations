module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TorsionRoot
import TauCeti.RingTheory.DeltaRing.Free

/-! Complete II.3.8.4.1. The prism quotient has p-root closed image after inverting p, including in the presence of torsion. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
open TauCeti
variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)
local notation "B" => T ⧸ P.ideal
local notation "q" => Ideal.Quotient.mk P.ideal
local notation "φ" => DeltaRing.frobenius p T
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})
local notation "U" => ModP T p
local notation "δ" => DeltaRing.delta p


variable {W : Type*} [CommRing W] [Algebra (T ⧸ P.ideal) W]
    [IsLocalization.Away (p:T ⧸ P.ideal) W]
local notation "j" => algebraMap B W
local notation "s" => Ideal.Quotient.mk (Ideal.span {(p:B)})

include D in
theorem kernel_killed (perf : Function.Bijective (φ)) {x : B} (hx : j x = 0) :
    (p:B) * x = 0 := by
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (p:B) (hx.trans (map_zero (j)).symm)
  exact torsion_killed P D perf (hn.trans (mul_zero _))

private theorem vanishes {x : B} (h : (p:B) * x = 0) : j x = 0 := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := W) (p:B)).mul_right_inj.mp
  rw [← map_mul,h,map_zero,mul_zero]

include D in
private theorem correct_root (perf : Function.Bijective (φ)) {x y : B}
    (hx : j (x^p) = j ((p:B) * y)) : ∃ v : B, j v = j x ∧ (p:B) ∣ v^p := by
  have h : j (x^p - (p:B) * y) = 0 := by rw [map_sub,hx,sub_self]
  obtain ⟨z,hz,he⟩ := torsion_root P D perf (kernel_killed P D perf h)
  have h0 : s (p:B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [map_sub,map_mul,h0,zero_mul,sub_zero,map_pow] at he
  refine ⟨x-z,by rw [map_sub,vanishes P hz,sub_zero],?_⟩
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_pow,map_sub]
  rcases subsingleton_or_nontrivial (B ⧸ Ideal.span {(p:B)}) with _ | _
  · exact Subsingleton.elim _ _
  have : CharP (B ⧸ Ideal.span {(p:B)}) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr ((map_natCast (s) p).symm.trans h0)
  rw [sub_pow_char,he,sub_self]

include D in
/-- If a pth power has a representative in the prism quotient, the element
itself has a representative there, even if multiplication by p has a kernel. -/
theorem root_closed_image (perf : Function.Bijective (φ))
    (W : Type*) [CommRing W] [Algebra B W] [IsLocalization.Away (p:B) W] :
    (⊥ : Subalgebra B W).IsPRootClosed p := by
  rw [Subalgebra.isPRootClosed_iff]
  intro x hx
  obtain ⟨z,hz⟩ := Algebra.mem_bot.mp hx
  obtain ⟨r,hr,hf⟩ := relative_frobenius P D perf
  let f := algebraMap B W
  have hu : IsUnit (f r) := isUnit_of_dvd_unit (map_dvd f
    ((dvd_pow_self r hp.out.ne_zero).trans hr.dvd))
    (IsLocalization.Away.algebraMap_isUnit (S := W) (p:B))
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (p:B) x
  obtain ⟨t,ht⟩ := hr.symm.dvd
  have key (m : ℕ) (b : B) (hb : x * (f r)^m = f b) : x ∈ (⊥ : Subalgebra B W) := by
    induction m generalizing b with
    | zero =>
      rw [pow_zero,mul_one] at hb
      exact Algebra.mem_bot.mpr ⟨b,hb.symm⟩
    | succ m ih =>
      have hg : f (b^p) = f ((p:B) * (z * (r^m)^p * t)) := by
        rw [map_pow,← hb,mul_pow,← hz,pow_succ,mul_pow,← map_pow f r p,ht]
        simp only [f,map_mul,map_pow]
        ring
      obtain ⟨v,hv,hd⟩ := correct_root P D perf hg
      obtain ⟨u,hu'⟩ := (frobeniusModPow_injective_iff hr.dvd).mp hf.injective v
        (hr.dvd.trans hd)
      apply ih u
      apply hu.mul_left_inj.mp
      rw [mul_assoc,← pow_succ,hb,← hv,hu',map_mul,mul_comm]
  apply key (p*n) (a*t^n)
  rw [pow_mul,← map_pow,ht,map_mul,mul_pow,← mul_assoc,ha,map_mul,map_pow]

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
