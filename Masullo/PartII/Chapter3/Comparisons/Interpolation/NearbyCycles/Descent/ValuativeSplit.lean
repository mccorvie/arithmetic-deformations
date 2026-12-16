module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportFormal
public import Mathlib.RingTheory.Valuation.ValuationRing
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValue
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-! Complete II.3.8.4.1, p. 211. Valuative excision for torsion étale cochains
after base change to an absolutely integrally closed valuation domain. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSplit
open CategoryTheory HomologicalComplex
open scoped Pointwise
universe u

section Local
variable {A B : Type u} [CommRing A] [CommRing B]

private theorem constant [IsLocalRing A] {L : Type (u+1)}
    (g : LocallyConstant (PrimeSpectrum A) L) :
    g = LocallyConstant.const _ (g (IsLocalRing.closedPoint A)) := by
  apply DFunLike.ext
  intro x
  exact (IsLocalRing.specializes_closedPoint x).mem_open
    (g.isLocallyConstant.isOpen_fiber (g (IsLocalRing.closedPoint A))) rfl

private theorem functions [IsLocalRing A] [IsLocalRing B] (f : A →+* B)
    (L : Type (u+1)) [AddCommGroup L] :
    IsIso ((Sharp.functions L).map (CommRingCat.ofHom f)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (LocallyConstant.comap (Sharp.pull f) (Z := L))
  constructor
  · intro g h e
    rw [constant g, constant h] at e ⊢
    exact congrArg (LocallyConstant.const (PrimeSpectrum A))
      (DFunLike.congr_fun e (IsLocalRing.closedPoint B))
  · intro g
    exact ⟨LocallyConstant.const _ (g (IsLocalRing.closedPoint B)), (constant g).symm⟩

private theorem localize (m : ℕ) [NeZero m] [PreValuationRing A]
    (h : IsAbsolutelyIntegrallyClosed A) (S : Submonoid A) (hs : 0 ∉ S) :
    QuasiIso ((ArcSupport.etale m).map (CommRingCat.ofHom (algebraMap A (Localization S)))) := by
  have : Nontrivial A := nontrivial_of_ne 0 1 (fun e ↦ hs (e.symm ▸ S.one_mem))
  have : Nontrivial (Localization S) := not_subsingleton_iff_nontrivial.mp
    (mt (IsLocalization.subsingleton_iff (M := S)).mp hs)
  exact RigidValue.compare _ m h (isAbsolutelyIntegrallyClosed_localization A S _ h)
    (functions (algebraMap A (Localization S)) _)

private theorem atUnits (m : ℕ) (S : Submonoid A) (h : S ≤ IsUnit.submonoid A) :
    QuasiIso ((ArcSupport.etale m).map (CommRingCat.ofHom (algebraMap A (Localization S)))) := by
  have : IsIso (CommRingCat.ofHom (algebraMap A (Localization S))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (IsLocalization.atUnits A S (S := Localization S) h).bijective
  infer_instance

end Local

section Algebra
variable {V W : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing W] (p : Ideal V) [p.IsPrime] (f : V →+* W)

/-- Division by a denominator outside the prime preserves the extended ideal. -/
private theorem divide {s : W} (hs : s ∈ p.primeCompl.map f) {x : W}
    (hx : x ∈ p.map f) : ∃ y ∈ p.map f, s * y = x := by
  obtain ⟨t, ht, rfl⟩ := Submonoid.mem_map.mp hs
  suffices h : p.map f ≤ f t • p.map f from
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (h hx)
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  rw [Ideal.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
  rcases ValuationRing.dvd_total t a with ⟨b, hb⟩ | h
  · rw [hb] at ha
    have hb' := (Ideal.IsPrime.mem_or_mem (inferInstance : p.IsPrime) ha).resolve_left ht
    exact ⟨f b, Ideal.mem_map_of_mem f hb', by rw [hb, map_mul]; rfl⟩
  · exact (ht (p.mem_of_dvd h ha)).elim

variable [IsDomain W] [ValuationRing W]

/-- Paper: Complete II.3.8.4.1, p. 211. After base change of a valuation
prime square to an absolutely integrally closed valuation domain, either
the extended ideal vanishes or both horizontal localization maps induce
quasi-isomorphisms on the actual torsion étale cochains. -/
public theorem baseChange (m : ℕ) [NeZero m] (p : Ideal V) [p.IsPrime] (f : V →+* W)
    (hW : IsAbsolutelyIntegrallyClosed W) :
    let I := p.map f
    let S := p.primeCompl.map f
    I = ⊥ ∨ QuasiIso ((ArcSupport.etale m).map
      (CommRingCat.ofHom (algebraMap W (Localization S)))) ∧
      QuasiIso ((ArcSupport.etale m).map (CommRingCat.ofHom
        (algebraMap (W ⧸ I) (Localization (S.map (Ideal.Quotient.mk I)))))) := by
  let I := p.map f
  let S := p.primeCompl.map f
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  by_cases ht : I = ⊤
  · have hu : S ≤ IsUnit.submonoid W := by
      intro s hs
      obtain ⟨y, _, hy⟩ := divide p f hs (x := 1) (show (1 : W) ∈ I by rw [ht]; trivial)
      exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
    refine ⟨atUnits m S hu, atUnits m _ ?_⟩
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hz
    exact (show IsUnit s from hu hs).map (Ideal.Quotient.mk I)
  have hs : 0 ∉ S := by
    intro h
    apply hI
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y, _, hy⟩ := divide p f h hx
    exact Ideal.mem_bot.mpr (hy.symm.trans (zero_mul y))
  refine ⟨localize m hW S hs, localize m (isAbsolutelyIntegrallyClosed_quotient W I hW) _ ?_⟩
  intro h
  obtain ⟨s, hsm, e⟩ := Submonoid.mem_map.mp h
  have hn : s ≠ 0 := fun he ↦ hs (he ▸ hsm)
  obtain ⟨y, hy, hey⟩ := divide p f hsm (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have he : y = 1 := mul_left_cancel₀ hn (hey.trans (mul_one s).symm)
  exact ht ((Ideal.eq_top_iff_one I).mpr (he ▸ hy))

end Algebra
end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeSplit
