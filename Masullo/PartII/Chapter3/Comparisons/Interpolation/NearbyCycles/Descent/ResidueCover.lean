module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueRefinement

/-! Complete II.3.8.4.1. The Artin–Schreier sequence on perfect
marked tests admits local solutions along single arc refinements. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory TauCeti Coherent Reflection PrimeComparison Generic PadicTest
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

private theorem trivial_of_idem {A C : Type u} [CommRing A] [CommRing C]
    [Subsingleton C] (w : {a : A // IsIdempotentElem a} ≃ {c : C // IsIdempotentElem c}) :
    Subsingleton A := by
  have h : (⟨0, mul_zero _⟩ : {a : A // IsIdempotentElem a}) = ⟨1, mul_one _⟩ :=
    w.injective (Subsingleton.elim _ _)
  exact subsingleton_of_zero_eq_one (congrArg Subtype.val h)

/-- If the generic open is empty, the closed-fibre Laurent ring is zero. -/
public theorem empty_tilt (he : P.ideal = Ideal.span {e}) (X : 𝒫)
    [Subsingleton (Localization.Away (p.val : ((perfectResidue p R).obj X)))] :
    Subsingleton (ModP (laurentRing e X) p.val) := by
  have : IsAdicComplete (Ideal.span {(p.val : ((perfectResidue p R).obj X))}) ((perfectResidue p R).obj X) :=
    (Sharp.test he X).complete
  obtain ⟨i, _⟩ := Big.punctured_complete p.val ((perfectResidue p R).obj X)
  have : Subsingleton ((Big.punctured p.val).obj ((perfectResidue p R).obj X)) := i.symm.injective.subsingleton
  exact trivial_of_idem (Sharp.test he X).idem

/-- For every perfect marked prism the whole sequence is exact on
a single refinement covering its residue in the arc topology at p. -/
public theorem exact_on_cover (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫) :
    ∃ (Y : 𝒫) (f : X ⟶ Y), IsArcAt p.val ((perfectResidue p R).map f).hom ∧
      (residueSequence p (laurentRing e Y)).ShortExact := by
  cases subsingleton_or_nontrivial (Localization.Away (p.val : ((perfectResidue p R).obj X))) with
  | inl h =>
    have := empty_tilt P he X
    refine ⟨X, 𝟙 X, ?_, (residue_shortExact_iff _ _).mpr (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)⟩
    rw [CategoryTheory.Functor.map_id]
    exact IsArcAt.equiv p.val (RingEquiv.refl ((perfectResidue p R).obj X))
  | inr h =>
    obtain ⟨Y, f, hf, hY, _⟩ := refine_test P he hp X
    exact ⟨Y, f, hf, exact_of_closed he Y hY⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
