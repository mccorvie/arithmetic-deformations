module

public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Symbols
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateEvaluation
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Separated

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Identify the kernel of the scalar test on the algebraic Adams pullback.
The crystalline coefficient is untwisted and the R factor uses Frobenius. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open HodgeTateEvaluation HodgeTateForms HodgeTateZero Crystalline
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p) (W : CrystallineFibre G R p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "T" => R ⧸ pI R
local notation "qr" => Ideal.Quotient.mk (pI R)

local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "j" => RingHom.comp (π) (algebraMap A B)
local notation "Y" => adamsPullback G R p
local notation "ι" => RingHom.comp (algebraMap C Y) (j)
local notation "r" => pullbackCoordinate G R p
local notation:max "Z" h:arg => Y ⧸ Ideal.span {ι h}
local notation:max "pr" h:arg => Ideal.Quotient.mk (Ideal.span {ι h})
local notation "base" => DividedPowerRing.of S (pI S) W.powers
local notation "E" n:arg => CrystallineFibre.envelope W (X := V) n
  (id : Fin (n+1) × V.generators → Fin (n+1) × V.generators)
local notation "P" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))

include W in
private theorem closed_point (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ e : Z h →+* T,
      (∀ a : A, e (pr h (ι a)) = qr (algebraMap A₀ R (Ideal.Quotient.mk G.I a))) ∧
      ∀ i : V.generators, e (pr h (r i.val)) = qr i.val ^ p.val := by
  -- Take just the coefficient action of closed_classes. It is available
  -- even with no distinguished coordinates on the given chart.
  let v : ULift.{u} (Fin 0) → V.generators := fun i => Fin.elim0 i.down
  obtain ⟨a,hc,hx,_⟩ := closed_classes D W v hD h hI (fun _ => 0)
    (fun i => Fin.elim0 i.down)
  obtain ⟨g,_,_,hg,hb⟩ := pd_augmentation («S» := base)
    W.residue (fun i : V.generators => qr i.val) (E 0) (toric_ideal V W 0) (toric_surjective V W)
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let t := Ideal.Quotient.lift (pI (P 0)) g (by
    change pI (P 0) ≤ RingHom.ker g
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ht])
  refine ⟨t.comp (a 0),fun z => ?_,fun i => ?_⟩
  · rw [RingHom.comp_apply,hc]
    exact (RingHom.congr_fun hb _).trans (W.residue_coeff z)
  · rw [RingHom.comp_apply,hx,map_pow]
    exact congrArg (· ^ p.val) ((RingHom.congr_fun hg (MvPolynomial.X (0,i))).trans
      (MvPolynomial.eval₂Hom_X' _ _ _))

include N V in
private theorem point_injective (h : A) (hI : G.I = Ideal.span {h}) (e : Z h →+* T)
    (hc : ∀ a : A, e (pr h (ι a)) = qr (algebraMap A₀ R (Ideal.Quotient.mk G.I a)))
    (hx : ∀ i : V.generators, e (pr h (r i.val)) = qr i.val ^ p.val) :
    Function.Injective e ∧ ∀ a : R, e (pr h (r a)) = qr a ^ p.val := by
  obtain ⟨hz,c,hc',hy,hext⟩ := closed_coefficients N R p h hI
  have hu (a : A₀) : e (c a) = qr (algebraMap A₀ R a) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hc',hc]
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have he (a : R) : e (pr h (r a)) = qr a ^ p.val := by
    have ha : a ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact hx ⟨a,ha⟩
    | algebraMap a => rw [hy, map_pow, hu]
    | mul a b _ _ i k => rw [map_mul, map_mul, map_mul, i, k, map_mul, mul_pow]
    | add a b _ _ i k =>
      obtain ⟨z,hz'⟩ := exists_add_pow_prime_eq p.property (qr a) (qr b)
      rw [ht, zero_mul, zero_mul, zero_mul, add_zero] at hz'
      rw [map_add, map_add, map_add, i, k, map_add, hz']
  have : Fact p.val.Prime := ⟨p.property⟩
  have := V.smooth
  exact ⟨(frobenius_image p.val c ((pr h).comp (r)) (qr) e hz Ideal.Quotient.mk_surjective
    Ideal.mk_ker hy hu he hext).1, he⟩

private theorem on_base (h : A) (hI : G.I = Ideal.span {h}) (e : Z h →+* T)
    (hc : ∀ a : A, e (pr h (ι a)) = qr (algebraMap A₀ R (Ideal.Quotient.mk G.I a)))
    (z : B) :
    e (pr h (algebraMap C Y (π z))) = W.residue (Ideal.Quotient.mk IB z) := by
  let f := ((e.comp (pr h)).comp (algebraMap C Y)).comp (π)
  have hi : IB ≤ RingHom.ker f := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hI, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    change e (pr h (ι h)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have ht : (p.val : T) = 0 := (map_natCast (qr) _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have he : Ideal.Quotient.lift IB f hi = W.residue := by
    apply coefficient_ext p ht
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (hc a).trans (W.residue_coeff a).symm
  exact RingHom.congr_fun he (Ideal.Quotient.mk IB z)

/-- The closed scalar test on the uncompleted tensor product. Its kernel
consists precisely of the elements divisible by the image of h. -/
theorem pd_scalar_test (hD : D.IsAdamsDiagonal) (h : A) (hI : G.I = Ideal.span {h}) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∃ t : C ⊗[A₀] R →+* T,
      (∀ (z : B) (a : R), t (π z ⊗ₜ[A₀] a) =
        W.residue (Ideal.Quotient.mk IB z) * qr a ^ p.val) ∧
      ∀ x, t x = 0 ↔ ∃ u, x = j h • u := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨e,hc,hx⟩ := closed_point D W hD h hI
  obtain ⟨hi,hr⟩ := point_injective (N := N) (V := V) h hI e hc hx
  let X := C ⊗[A₀] R
  let α := algebraMap X (AdicCompletion (pI X) X)
  let a := algebraMap C X (j h)
  have ha : α a = ι h :=
    (IsScalarTower.algebraMap_apply C X (AdicCompletion (pI X) X) (j h)).symm
  have hd : a ∣ (p.val : X) := by
    simpa only [map_natCast] using
      map_dvd (algebraMap C X) (parameter_dvd (N := N) (p := p) h hI).1
  let t : X →+* T := e.comp ((pr h).comp α)
  refine ⟨t,fun z u => ?_,fun x => ?_⟩
  · have hα : α (π z ⊗ₜ[A₀] u) = algebraMap C Y (π z) * r u := by
      rw [show algebraMap C Y (π z) = α (algebraMap C X (π z)) from
        IsScalarTower.algebraMap_apply C X (AdicCompletion (pI X) X) (π z)]
      change α _ = α _ * α (1 ⊗ₜ[A₀] u)
      rw [← map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change e (pr h (α _)) = _
    rw [hα, map_mul, map_mul, hr, on_base W h hI e hc]
  · have he : t x = 0 ↔ α a ∣ α x := by
      rw [ha]
      have aux (u : Y) : e (pr h u) = 0 ↔ ι h ∣ u := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        exact (show e (pr h u) = 0 ↔ e (pr h u) = e 0 by rw [map_zero]).trans hi.eq_iff
      exact aux (α x)
    rw [he]
    constructor
    · rintro ⟨w,hw⟩
      have hd' : ∃ u, AdicCompletion.of (pI X) X x = a • u :=
        ⟨w, hw.trans (Algebra.smul_def a w).symm⟩
      obtain ⟨z,hz⟩ := (of_divisible_iff hd x).mp hd'
      exact ⟨z,hz.trans (Algebra.smul_def (j h) z).symm⟩
    · rintro ⟨z,rfl⟩
      exact map_dvd α ⟨z,Algebra.smul_def _ _⟩

end Masullo.ADIV.PrimeComparison.HodgeTateCup
