module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericSite
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularAssembly

/-! Complete II.3.8.4.1. Pass the integral comparison to derived sections.
This separates étale descent from the local coefficient calculation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Limits TauCeti PrimeComparison DerivedCategory AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

variable (p R) in
/-- Derived sections on the site of marked tests of the sheafified
generic cochains, without identifying these sections with the original affine. -/
@[expose] public def sections : DerivedCategory AddCommGrpCat.{u+1} :=
  (ResidueFibre.derivedSections p R).obj (model p R)

/-- The integral map out of locally constant sections on the tilt. -/
@[expose] public def lift (he : H = Ideal.span {e}) :
    ResidueFibre.constants p R e ⟶ sections p R :=
  (ResidueFibre.derivedSections p R).map (comparison he)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

/-- The comparison of derived sections is an equivalence at every finite level. -/
public theorem lift_pow (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map (lift (p := p) (R := B) he)) :=
  ResidueFibre.right_derived _ (comparison (p := p) (R := B) he) (ResidueFibre.sections p B)
    (FiniteFixed.quasiIso_reduction_pow _ p.val (quasi P he hp) r)

/-- Either side of the local coefficient comparison can now be used for
the remaining recovery of the original étale object. -/
public theorem recovery_iff (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (Z : DerivedCategory AddCommGrpCat.{u+1}) :
    Nonempty (CommonTarget p.val Z (ResidueFibre.constants p B e)) ↔
      Nonempty (CommonTarget p.val Z (sections p B)) := by
  have h := lift_pow (B := B) P he hp 1
  rw [pow_one] at h
  let w := CommonTarget.ofMap _ h
  exact ⟨fun ⟨t⟩ ↦ t.join w, fun ⟨t⟩ ↦ t.join w.reverse⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
