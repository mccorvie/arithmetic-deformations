module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeSupport
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeRegular
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Complete II.3.8.4.1. The two types of covering objects for a prime
of a valuation domain. Their supported cochains satisfy excision. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSupport
universe u

open CategoryTheory Limits HomologicalComplex ValuativeBase ValuativeUnder ValuativeDetection
variable {B : CommRingCat.{u}} (S : Submonoid B) (m : ℕ)

private theorem acyclic (R : Under B) (h : QuasiIso ((restriction S m).app R)) :
    ((supported S m).obj R).Acyclic := by
  have := epi S m
  let g := restriction S m
  let t := ShortComplex.mk _ _ (kernel.condition g)
  have ht : t.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel g)
    (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g))
  exact (ht.map_of_exact ((evaluation _ _).obj R)).acyclic_X₁ h

private theorem between {K L : CochainComplex AddCommGrpCat.{u} ℕ} (a : K ⟶ L)
    (hk : K.Acyclic) (hl : L.Acyclic) : QuasiIso a := by
  apply (quasiIso_iff _).mpr
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_source_target_iso_zero _ ((exactAt_iff_isZero_homology _ _).mp (hk n)).isoZero
    ((exactAt_iff_isZero_homology _ _).mp (hl n)).isoZero

private theorem quotient_iso {R : Type u} [CommRing R] (I : Ideal R) (h : I = ⊥) :
    IsIso (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  subst I
  exact (RingEquiv.quotientBot R).symm.bijective

/-- When the extended ideal vanishes, reduction is an isomorphism already on rings. -/
public theorem zero (p : Ideal B) (R : Under B) (h : p.map R.hom.hom = ⊥) :
    QuasiIso ((supported S m).map ((toRed p).app R)) := by
  have : IsIso ((Under.forget B).map ((toRed p).app R)) := quotient_iso _ h
  have : IsIso ((toRed p).app R) := isIso_of_reflects_iso _ (Under.forget B)
  infer_instance

variable [IsDomain B] [ValuationRing B] [NeZero m]

private theorem mod_local (p : Ideal B) [p.IsPrime] (R : Under B)
    (h : let I := p.map R.hom.hom
         let T := p.primeCompl.map R.hom.hom
         QuasiIso ((ArcSupport.etale m).map (CommRingCat.ofHom
           (algebraMap (R.right ⧸ I) (Localization (T.map (Ideal.Quotient.mk I))))))) :
    QuasiIso ((restriction p.primeCompl m).app ((red p).obj R)) := by
  let I := p.map R.hom.hom
  have he : (p.primeCompl.map R.hom.hom).map (Ideal.Quotient.mk I) =
      p.primeCompl.map ((Ideal.Quotient.mk I).comp R.hom.hom) :=
    p.primeCompl.map_map (Ideal.Quotient.mk I).toMonoidHom R.hom.hom.toMonoidHom
  change QuasiIso ((ArcSupport.etale m).map (CommRingCat.ofHom
    (algebraMap (R.right ⧸ I) (Localization (p.primeCompl.map ((Ideal.Quotient.mk I).comp R.hom.hom))))))
  rw [← he]
  exact h

/-- On the product of factors in which each denominator stays nonzero,
the kernels of both localization maps are acyclic. -/
public theorem regular (p : Ideal B) [p.IsPrime] {ι : Type u} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, ValuationRing (A i)]
    (hA : ∀ i, IsAbsolutelyIntegrallyClosed (A i)) (b : B ⟶ CommRingCat.of (∀ i, A i))
    (hb : ∀ i s, s ∉ p → b.hom s i ≠ 0) :
    QuasiIso ((supported p.primeCompl m).map ((toRed p).app (Under.mk b))) := by
  obtain ⟨h, h'⟩ := ValuativeRegular.baseChange m p b.hom hA hb
  exact between _ (acyclic _ m _ h) (acyclic _ m _ (mod_local m p _ h'))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSupport
