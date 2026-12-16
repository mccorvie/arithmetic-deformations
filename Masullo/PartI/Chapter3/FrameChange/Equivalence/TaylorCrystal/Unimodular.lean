module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.LinearAlgebra.Dual.Defs

/-! Complete I.3.5.7, p. 112. A representative of the unit in the
relative presentation is unimodular over the coefficient ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {A B ι : Type} [CommRing A] [CommRing B]

theorem unimodular (I : Ideal A) (J : Ideal B) (hI : I ≤ Ring.jacobson A)
    (f : A →+* B) (g : A ⧸ I →+* B ⧸ J)
    (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    (hs : Function.Surjective (PrimeSpectrum.comap g))
    (π : MvPolynomial ι A →+* B) (hπ : ∀ a, π (C a) = f a)
    (x : MvPolynomial ι A) (hx : π x = 1) :
    ∃ l : MvPolynomial ι A →ₗ[A] A, l x = 1 := by
  let K : Ideal A := LinearMap.range (LinearMap.applyₗ x)
  change (1 : A) ∈ K
  by_contra hn
  obtain ⟨m,hm,hK⟩ := Ideal.exists_le_maximal K (fun h => hn (by rw [h]; exact Submodule.mem_top))
  have hi : I ≤ m := hI.trans (Ideal.ringJacobson_le_jacobson.trans
    (Ideal.jacobson_eq_self_of_isMaximal (I := m)).le)
  let a := Ideal.Quotient.factor hi
  let P : PrimeSpectrum (A ⧸ I) := ⟨RingHom.ker a,RingHom.ker_isPrime a⟩
  obtain ⟨Q,hQ⟩ := hs P
  let b := (Ideal.Quotient.mk Q.asIdeal).comp (Ideal.Quotient.mk J)
  have hc (r : A) (hr : r ∈ m) : b (π (C r)) = 0 := by
    rw [hπ,RingHom.comp_apply,← hg,Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I r ∈ (PrimeSpectrum.comap g Q).asIdeal
    rw [hQ]
    exact RingHom.mem_ker.mpr (show a (Ideal.Quotient.mk I r) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  have hk : m.map C ≤ RingHom.ker (b.comp π) := Ideal.map_le_iff_le_comap.mpr
    (fun r hr => RingHom.mem_ker.mpr (hc r hr))
  have hx' : x ∈ m.map C := mem_map_C_iff.mpr fun i => hK ⟨lcoeff _ i, rfl⟩
  have hz := RingHom.mem_ker.mp (hk hx')
  rw [RingHom.comp_apply,hx,map_one] at hz
  exact one_ne_zero hz

end Masullo.ADII.Scholze.TaylorCrystal.Relative
