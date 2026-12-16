module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularImage

/-! Complete II.3.8.4.1. Derived global sections of the perfect marked site
and the comparison from lifted constants to the completed fibre. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits LiftConstants TauCeti Reflection
attribute [local instance] HasDerivedCategory.standard
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

variable (p R)

/-- Enough injectives with the same coefficient universe as the comparison. -/
public theorem enough :
    EnoughInjectives (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) := by
  have : EssentiallySmall.{u+1} ((tests p R).FullSubcategory)ᵒᵖ := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1} (testTopology p R) AddCommGrpCat.{u+1}
  exact IsGrothendieckAbelian.enoughInjectives

attribute [local instance] enough

/-- Sections are compatible families over all marked tests. -/
@[expose] public def sections : Sheaf (testTopology p R) AddCommGrpCat.{u+1} ⥤
    AddCommGrpCat.{u+1} :=
  sheafToPresheaf (testTopology p R) _ ⋙ lim

attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts in
/-- Limits of additive diagrams give additive global sections. -/
public instance sections_additive : (sections p R).Additive := by
  unfold sections
  infer_instance

/-- Take the bounded below derived functor, then include into the
unbounded category used by the statement of the comparison. -/
@[expose] public def derivedSections :
    CochainComplex.Plus (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) ⥤
      DerivedCategory AddCommGrpCat.{u+1} :=
  DerivedCategory.Plus.Q ⋙ (sections p R).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

variable (e)

/-- The integral sequence of sheaves before placing each term in degree zero. -/
@[expose] public def sheafSequence : ShortComplex (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) :=
  (integralSequence p R e).map (presheafToSheaf (testTopology p R) _)

/-- Integral derived sections of the sheafified locally constant functions. -/
@[expose] public def constants : DerivedCategory AddCommGrpCat.{u+1} :=
  (derivedSections p R).obj (source (sheafSequence p R e))

/-- Integral derived sections of the completed Frobenius fibre. -/
@[expose] public def fixed : DerivedCategory AddCommGrpCat.{u+1} :=
  (derivedSections p R).obj (fibre (sheafSequence p R e))

/-- The canonical comparison on the marked site, after derived sections. -/
@[expose] public def restriction : constants p R e ⟶ fixed p R e :=
  (derivedSections p R).map (comparison (sheafSequence p R e))

variable {p e} (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}

/-- The integral map on derived sections is an equivalence at every
finite level. This does not assume that the Laurent coefficient
presheaf computes its own derived sections. -/
public theorem restriction_pow (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsIso ((PrimeComparison.FiniteFixed.derivedReduction (p.val ^ r)).map (restriction p B e)) :=
  image_pow (exact_reduction (B := B) P he hp) (sections p B) r


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
