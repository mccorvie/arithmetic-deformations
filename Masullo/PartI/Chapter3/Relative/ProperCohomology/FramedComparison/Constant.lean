module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Operators

/-! Complete I.3.5.5.1. Variables missing from a polynomial relabelling
differentiate to zero on its image, through the prime coproduct and
factorial completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ

open CategoryTheory.Limits ToricPresentation
local notation "P[" n "]" => MvPolynomial (Fin n) S
attribute [local instance] jacksonBase

private theorem fraction_induction {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q)
    (J : Ideal Q) (C : L.Bf J → Prop)
    (prime : ∀ p x, C (L.includeFraction J p x))
    (add : ∀ x y, C x → C y → C (x + y))
    (mul : ∀ x y, C x → C y → C (x * y)) (x : L.Bf J) : C x := by
  let v (z : Σ p : Nat.Primes, L.Ef J p) := L.includeFraction J z.1 z.2
  let A := Algebra.adjoin Q (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict A
    (fun a => Algebra.subset_adjoin ⟨⟨p, a⟩, rfl⟩)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of Q (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  have hk : CommAlgCat.ofHom (A.val.comp k.hom) = 𝟙 (L.Bf J) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (Sigma.ι_comp_desc (fun p => CommAlgCat.ofHom (i p)) p)) a)
  have hx : (k.hom x : L.Bf J) = x := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hk) x
  rw [← hx]
  refine Algebra.adjoin_induction (p := fun y _ => C y) ?_ ?_
    (fun a b _ _ => add a b) (fun a b _ _ => mul a b) (k.hom x).property
  · rintro _ ⟨⟨p, a⟩, rfl⟩
    exact prime p a
  · intro a
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [← (L.includeFraction J p).commutes a]
    exact prime p _

private theorem localized_mk {n m : ℕ} {L : Ambient P[n]} {J : Ideal P[n]}
    {L' : Ambient P[m]} {J' : Ideal P[m]} (g : PresentationMap L J L' J')
    (p : Nat.Primes) (x : P[n]) (s : L.denoms p) :
    g.localized p (Localization.mk x s) =
      Localization.mk (g.toRingHom x) ⟨g.toRingHom s, g.maps_denoms p s.property⟩ := by
  have h := IsLocalization.map_mk' (M := L.denoms p) (T := L'.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L'.denoms p))
    (g := g.toRingHom) (g.maps_denoms p) x s
  exact (congrArg (g.localized p) (Localization.mk_eq_mk'_apply x s)).trans
    (h.trans (Localization.mk_eq_mk'_apply _ _).symm)

private theorem missing {m n : ℕ} (v : Fin n → Fin m) (i : Fin m)
    (hmiss : ∀ j, v j ≠ i) (b : P[n]) : jacksonPolynomial i (MvPolynomial.rename v b) = 0 := by
  have hs : (jacksonShift i).comp (MvPolynomial.rename v (R := S)) = MvPolynomial.rename v := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (hmiss j)]
  have hd := jacksonPolynomial_difference i (MvPolynomial.rename v b)
  rw [show jacksonShift i (MvPolynomial.rename v b) = MvPolynomial.rename v b from
    DFunLike.congr_fun hs b, sub_self, mul_eq_zero] at hd
  exact hd.resolve_left (mul_ne_zero
    (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ))))
    (MvPolynomial.X_ne_zero _))

variable {m n : ℕ} {C C' : Type} [CommRing C] [CommRing C'] [Algebra S C] [Algebra S C']
  (U : ToricPresentation n C) (V : ToricPresentation m C')
  (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (i : Fin m)

private theorem local_zero (hg : ∀ x, jacksonPolynomial i (g.toRingHom x) = 0)
    (p : Nat.Primes) (x : Localization (U.toAmbient.denoms p)) :
    V.toAmbient.jacksonLocalization p i (g.localized p x) = 0 := by
  induction x using Localization.induction_on with
  | H y =>
    erw [localized_mk, (V.toAmbient.exists_jacksonLocalization p i).exists.choose_spec, hg]
    exact Localization.mk_zero _

private theorem fraction_zero (hg : ∀ x, jacksonPolynomial i (g.toRingHom x) = 0)
    (x : U.toAmbient.Bf U.J) :
    fractionPartial V i (fractionalMap g x) = 0 := by
  induction x using fraction_induction U.toAmbient U.J with
  | prime p x =>
    rw [fractionalMap_includeFraction, fractionPartial_prime]
    refine Eq.trans ?_ (map_zero (V.toAmbient.includeFraction V.J p))
    exact congrArg (V.toAmbient.includeFraction V.J p) (Subtype.ext (local_zero U V g i hg p x.val))
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y hx hy => rw [map_mul, fractionPartial_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A derivative in an
omitted coordinate kills the entire image of the completed envelope. -/
theorem envelope_zero (v : Fin n → Fin m)
    (hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom)
    (hmiss : ∀ j, v j ≠ i) (x : U.habiroEnvelope) :
    envelopePartial V i (habiroEnvelopeMap g x) = 0 := by
  apply Subtype.ext
  funext r
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective
    ((show U.fractional.HLimit from x).val (3 * (r+1)))
  have he : ∀ p, jacksonPolynomial i (g.toRingHom p) = 0 := by
    rw [hg]
    exact missing v i hmiss
  have hw := Residue.map U.fractional.HSystem V.fractional.HSystem
    (fractionalMap g) (fractionalMap_H g) hb.symm
  exact (envelopePartial_residue V i r _ _ hw).trans
    ((congrArg (Ideal.Quotient.mk _) (fraction_zero U V g i he b)).trans (map_zero _))

end Masullo.ADII.Scholze.RelativeTotal.Framed
