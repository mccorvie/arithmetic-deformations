module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectComparison

/-! Complete II.3.8.4.1. The target of integral specialization
is the Frobenius fibre on derived sections over perfect tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory Coherent PrimeComparison ArtinSchreier FiniteFixed
open AlgebraicGeometry CochainComplex
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "U" => ObjectProperty.ι (tests p R)

/-- The integral complex for the restricted additive coefficients. -/
@[expose] public def integral : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (sections he D ((U) ⋙ Global.additive p R e)).extend ComplexShape.embeddingUpNat

/-- Endomorphism induced by Frobenius of the restricted coefficients. -/
@[expose] public def act : integral he D ⟶ integral he D :=
  HomologicalComplex.extendMap (sectionsMap he D _
    (Functor.whiskerLeft (U) (Global.phi p R e))) ComplexShape.embeddingUpNat

/-- The integral fibre on the category of perfect marked prisms. -/
@[expose] public def fixed : DerivedCategory AddCommGrpCat.{u+1} :=
  DerivedCategory.Q.obj (mappingCocone (𝟙 _ - act he D))

/-- Evaluation on the perfected universal terms computes the integral complex. -/
public def complexIso : integral he D ≅ cochains.obj (rings he D ⋙ upper) :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
    (calculate he D ((U) ⋙ Global.additive p R e))

/-- The action matches the Frobenius of the localized perfected rings. -/
public theorem complexIso_comm : act he D ≫ (complexIso he D).hom =
    (complexIso he D).hom ≫ cochains.map (Functor.whiskerRight (action he D) upper) := by
  let G := ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u+1}
  have h := congrArg G.map (calculate_natural he D ((U) ⋙ Global.additive p R e)
    (Functor.whiskerLeft (U) (Global.phi p R e)))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private def fibreChange {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K J : CochainComplex C ℤ} (a : K ⟶ K) (b : J ⟶ J) (i : K ≅ J)
    (h : a ≫ i.hom = i.hom ≫ b) :
    DerivedCategory.Q.obj (mappingCocone (𝟙 _ - a)) ≅
      DerivedCategory.Q.obj (mappingCocone (𝟙 _ - b)) := by
  have hq : QuasiIso (fibreMap a b i.hom h) :=
    BaseOpen.quasiIso_cocone _ _ _ (sub_comm a b i.hom h) (by infer_instance)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr hq
  exact asIso (DerivedCategory.Q.map (fibreMap a b i.hom h))

/-- This identifies the Frobenius fibre of perfect-test sections with
the actual target of the integral diagram map. -/
public def fixedIso : fixed he D ≅ Choices.fixedObject (action he D) :=
  fibreChange _ _ (complexIso he D) (complexIso_comm he D) ≪≫
    (changeUniverseDerived (action he D)).symm

variable {D} (L : RelativeLaurent D e)

/-- The integral arrow from any original presentation to sections on
perfect tests, before imposing any quasi-isomorphism hypothesis. -/
public def restriction : Choices.fixedObject L.frob ⟶ fixed he D :=
  toPerfect he L ≫ (fixedIso he D).inv

private theorem pull_back {m : ℕ} {X Y Z : DerivedCategory AddCommGrpCat.{u+1}}
    (f : X ⟶ Y) (h : IsIso ((FiniteFixed.derivedReduction m).map f))
    (w : CommonTarget m Z Y) : Nonempty (CommonTarget m Z X) := by
  refine ⟨⟨w.target, w.left, f ≫ w.right, w.left_iso, ?_⟩⟩
  have := w.right_iso
  rw [Functor.map_comp]
  infer_instance

/-- Descent on the perfect tests suffices once the specialization
becomes invertible after derived reduction modulo p. -/
public theorem common_of_perfect
    (h : IsIso ((FiniteFixed.derivedReduction p.val).map (toPerfect he L)))
    (hw : let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
      let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
      Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y) (fixed he D))) :
    L.HasCommonTarget := by
  obtain ⟨w⟩ := hw
  exact pull_back (toPerfect he L) h (w.post (fixedIso he D))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
