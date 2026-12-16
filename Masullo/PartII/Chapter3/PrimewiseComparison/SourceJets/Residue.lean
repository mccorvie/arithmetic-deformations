module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets.Subdomain
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
import StacksFrontier.RingTheory.Flat.QuotientMap
import Mathlib.RingTheory.Flat.Localization

/-! Flatness on residue polynomials at a prime, over an arbitrary coefficient ring. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.FibreCriterion

open MvPolynomial

universe u v

section

variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]

/-- Test flatness over a localized algebra on the original polynomial ring. -/
public theorem flat_of_equiv_comp (e : A ≃+* B) (g : B →+* T)
    (h : (g.comp e.toRingHom).Flat) : g.Flat := by
  have hf := (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp h
  have he : (g.comp e.toRingHom).comp e.symm.toRingHom = g :=
    RingHom.ext fun x => congrArg g (e.apply_symm_apply x)
  rwa [he] at hf

end

variable {σ : Type v} {A B : Type u} [CommRing A] [CommRing B]

private theorem equiv_C (b : Ideal B) (t : B) :
    quotientEquivQuotientMvPolynomial (σ := σ) b (C (Ideal.Quotient.mk b t)) =
      Ideal.Quotient.mk (b.map C) (C t) :=
  eval₂Hom_C _ _ _

private theorem equiv_X (b : Ideal B) (i : σ) :
    quotientEquivQuotientMvPolynomial b (X i) = Ideal.Quotient.mk (b.map C) (X i) :=
  eval₂Hom_X' ..

/-- The local polynomial fibre over B remains flat over the polynomial
ring over the smaller residue domain. No flatness of A → B is required. -/
public theorem flat_residue (k : A →+* B)
    (z : Ideal (MvPolynomial σ B)) [z.IsPrime]
    {a : Ideal A} {b : Ideal B} (hb : b = z.comap C) (ha : a = b.comap k)
    {T : Type*} [CommRing T] (q : MvPolynomial σ B →+* T)
    (hu : ∀ x, x ∉ z → IsUnit (q x))
    (g : (MvPolynomial σ B ⧸ b.map C) →+* T) (hg : g.Flat)
    (he : ∀ x, g (Ideal.Quotient.mk _ x) = q x)
    (f : (MvPolynomial σ A ⧸ a.map C) →+* T)
    (hf : ∀ x, f (Ideal.Quotient.mk _ x) = q (MvPolynomial.map k x)) : f.Flat := by
  subst a b
  let b := z.comap C
  let a := b.comap k
  let i : A ⧸ a →+* B ⧸ b := Ideal.quotientMap b k le_rfl
  let e := (quotientEquivQuotientMvPolynomial (σ := σ) b).toRingEquiv
  let d := (quotientEquivQuotientMvPolynomial (σ := σ) a).toRingEquiv
  let φ := g.comp e.toRingHom
  have hφ : φ.Flat := (RingHom.Flat.of_bijective e.bijective).comp hg
  have hv (x : B ⧸ b) (hx : x ≠ 0) : IsUnit (φ (C x)) := by
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsUnit (g (quotientEquivQuotientMvPolynomial b (C (Ideal.Quotient.mk b t))))
    rw [equiv_C, he]
    exact hu _ (fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  apply flat_of_equiv_comp d
  have h : f.comp d.toRingHom = φ.comp (MvPolynomial.map i) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.comp_apply, RingHom.comp_apply, map_C]
      change f (quotientEquivQuotientMvPolynomial a (C (Ideal.Quotient.mk a t))) =
        g (quotientEquivQuotientMvPolynomial b (C (Ideal.Quotient.mk b (k t))))
      rw [equiv_C, equiv_C, hf, he, map_C]
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, map_X]
      change f (quotientEquivQuotientMvPolynomial a (X x)) =
        g (quotientEquivQuotientMvPolynomial b (X x))
      rw [equiv_X, equiv_X, hf, he, map_X]
  rw [h]
  exact flat_subdomain σ i Ideal.quotientMap_injective φ hφ hv

end Masullo.ADIV.PrimeComparison.FibreCriterion
