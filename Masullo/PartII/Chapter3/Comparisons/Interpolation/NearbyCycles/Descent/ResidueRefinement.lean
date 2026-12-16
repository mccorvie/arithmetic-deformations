module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueClosed
import TauCeti.RingTheory.Perfectoid.Integral.Pi

/-! Complete II.3.8.4.1. Refining an arbitrary perfect marked test by
an arc cover with absolutely integrally closed residue. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory TauCeti Coherent Reflection PrimeComparison Generic PadicTest
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

/-- A test with nonempty generic fibre has an arc refinement within
the category of perfect marked tests. The residue of the new test is
identified with the product of the cells of the chosen cover. -/
public theorem refine_test (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫)
    [Nontrivial (Localization.Away (p.val : ((perfectResidue p R).obj X)))] :
    ∃ (Y : 𝒫) (f : X ⟶ Y), IsArcAt p.val ((perfectResidue p R).map f).hom ∧
      _root_.IsAbsolutelyIntegrallyClosed ((perfectResidue p R).obj Y) ∧
      ∃ (c : PadicTest p.val ((perfectResidue p R).obj X)) (w : ((perfectResidue p R).obj Y) ≃+* c.ProdRing),
        w.toRingHom.comp ((perfectResidue p R).map f).hom = c.structureMap := by
  have : IsAdicComplete (Ideal.span {(p.val : ((perfectResidue p R).obj X))}) ((perfectResidue p R).obj X) :=
    (Sharp.test he X).complete
  let c := coveringTest p.val ((perfectResidue p R).obj X) (nonempty_index p.val ((perfectResidue p R).obj X))
  have : Fact (¬ IsUnit (p.val : c.ProdRing)) := by
    obtain ⟨i⟩ := c.nonempty
    refine ⟨fun h ↦ IsCell.not_isUnit_p (p := p.val) (V := c.Cell i) ?_⟩
    simpa only [map_natCast] using h.map (Pi.evalRingHom c.Cell i)
  let ρ := c.structureMap.comp ((perfectMarking p R).app X).hom
  obtain ⟨Y, w, hw⟩ := Points.exists_realization P hp ρ
  obtain ⟨f, hf, _⟩ := hw.unique hp (X := X) c.structureMap rfl
  refine ⟨Y, f, IsArcAt.of_comp (g := w.toRingHom) ?_,
    isAbsolutelyIntegrallyClosed_of_surjective w.symm.toRingHom w.symm.surjective (closed_test c),
    c, w, hf⟩
  rw [hf]
  exact test_arc p.val ((perfectResidue p R).obj X) _


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
