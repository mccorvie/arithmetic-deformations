module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpModel

/-! Complete II.3.8.4.1. A compatible pair of sharp maps for the
prism quotient and its generic fibre, including p-torsion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti Perfection PrismTilt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (P : Prism p A) (D : P.Orientation) (E : Type*) [CommRing E] [Algebra A E]

local notation "B" => A ⧸ P.ideal
local notation "W" => Localization.Away (p : B)
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : A)})
local notation "M" => Model p (Ideal.Quotient.mk P.ideal) (algebraMap (B) (W)) E

private def trivialModel [Subsingleton (B)] [Subsingleton A]
    (hb : P.IsBounded) (hp : Function.Bijective (DeltaRing.frobenius p A)) : M := by
  have : Subsingleton (W) := subsingleton_of_zero_eq_one
    ((map_zero (algebraMap (B) (W))).symm.trans
      ((congrArg (algebraMap (B) (W)) (Subsingleton.elim 0 1)).trans (map_one _)))
  let j := (Ideal.Quotient.mk (Ideal.span {(p : E)})).comp (algebraMap A E)
  have : Subsingleton (ModP E p) := subsingleton_of_zero_eq_one
    ((map_zero j).symm.trans ((congrArg j (Subsingleton.elim 0 1)).trans (map_one j)))
  exact {
    complete := PrimeComparison.boundedPrism_residue_complete P hb ⟨0, Subsingleton.elim _ _⟩
    perfect := PrismTilt.perfect hp
    integral := 1
    reduce := fun x ↦ Subsingleton.elim _ _
    generic := 1
    extend := fun x ↦ Subsingleton.elim _ _
    idem := {
      toFun := fun _ ↦ ⟨1, mul_one _⟩
      invFun := fun _ ↦ ⟨1, mul_one _⟩
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
    idem_apply := fun _ ↦ Subsingleton.elim _ _ }

variable [IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p A)^[n] D.gen))) E]

private def nonzeroModel [Fact (¬IsUnit (p : B))] (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p A)) : M := by
  let := PrimeComparison.boundedPrism_residue_complete P hb D
  let i := (laurent P D hp E).toMulEquiv.trans (genericRootsWithTorsion P D hb hp)
  let e := i.toEquiv.subtypeEquiv (p := IsIdempotentElem) (q := IsIdempotentElem) (fun x => by
    change x * x = x ↔ i x * i x = i x
    rw [← map_mul, i.injective.eq_iff])
  refine {
    complete := by infer_instance
    perfect := PrismTilt.perfect hp
    integral := PreTilt.untilt.comp (equiv P D hp).toMonoidHom
    reduce := fun x ↦ (PreTilt.mk_untilt_eq_coeff_zero _).trans (coeff_equiv P D hp x)
    generic := (coeffMonoidHom _ p 0).comp i.toMonoidHom
    extend := ?_
    idem := e.trans (constantIdempotents (W) p)
    idem_apply := fun x ↦ constantIdempotents_apply (W) p (e x) }
  intro x
  change coeffMonoidHom (W) p 0 (genericRootsWithTorsion P D hb hp
    (laurent P D hp E (Ideal.Quotient.mk _ (algebraMap A E x)))) = _
  rw [laurent_apply]
  exact genericRootsWithTorsion_zero P D hb hp _

/-- Existence of the comparison on the uncompleted generic open. -/
public def prism (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p A)) : M := by
  by_cases h : Nontrivial (B)
  · have : Fact (¬IsUnit (p : B)) := ⟨PrismTilt.nonunit P⟩
    exact nonzeroModel P D E hb hp
  · have := not_nontrivial_iff_subsingleton.mp h
    have : Subsingleton A := by
      refine not_nontrivial_iff_subsingleton.mp (fun hA ↦ ?_)
      apply D.not_isUnit
      have htop : (1 : A) ∈ P.ideal :=
        Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
      rw [D.ideal_eq, Ideal.mem_span_singleton] at htop
      exact isUnit_of_dvd_one htop
    exact trivialModel P E hb hp

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
