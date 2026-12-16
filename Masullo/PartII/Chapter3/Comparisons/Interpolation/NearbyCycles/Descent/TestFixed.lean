module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestOrbit
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentUniverse
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonTransport

/-! Complete II.3.8.4.1. Computing the integral Frobenius fibre
by derived sections on the category of bounded marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
open CategoryTheory TauCeti PrimeComparison Coherent AlgebraicTopology
open AlgebraicGeometry ArtinSchreier FiniteFixed CochainComplex
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

local notation "V" => upper ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

section
variable (p R) (e : T)

/-- Additive coefficients in the universe of the required étale comparison. -/
@[expose] public def additive : Test p R ⥤ AddCommGrpCat.{u+1} :=
  coefficients p R e ⋙ V

/-- The coefficient endomorphism on the entire test category. -/
@[expose] public def phi : additive p R e ⟶ additive p R e :=
  Functor.whiskerRight (operation p R e) V

end

section
variable (D : RelativeCech p R) (e : T)

/-- Derived sections computed with the free projective resolution. -/
@[expose] public def integral : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (sections D (additive p R e)).extend ComplexShape.embeddingUpNat

/-- Action of Frobenius on the complex of sections. -/
@[expose] public def act : integral D e ⟶ integral D e :=
  HomologicalComplex.extendMap (sectionsMap D _ (phi p R e)) ComplexShape.embeddingUpNat

/-- Fixed complex expressed entirely through coefficients on the test category. -/
@[expose] public def fixed : DerivedCategory AddCommGrpCat.{u+1} :=
  DerivedCategory.Q.obj (mappingCocone (𝟙 _ - act D e))

end

variable {D : RelativeCech p R} {e : T} (L : RelativeLaurent D e)

private def evalIso : integral D e ≅ cochains.obj (chart D ⋙ coefficients p R e ⋙ upper) :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (sectionsIso D (additive p R e))

private theorem eval_comm : act D e ≫ (evalIso (e := e) (D := D)).hom =
    (evalIso (e := e) (D := D)).hom ≫ cochains.map
      (Functor.whiskerLeft (chart D) (Functor.whiskerRight (operation p R e) upper)) := by
  let G := ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u+1}
  have h := congrArg G.map (sectionsIso_natural D (additive p R e) (phi p R e))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- Integral Laurent cochains agree with the sections computed by the resolution. -/
public def complexIso : cochains.obj (L.rings ⋙ upper) ≅ integral D e :=
  cochains.mapIso (Functor.isoWhiskerRight (orbitIso L) upper) ≪≫ evalIso.symm

/-- Equivariance holds as an equality of cochain maps. -/
public theorem complexIso_comm : cochains.map (Functor.whiskerRight L.frob upper) ≫
    (complexIso L).hom = (complexIso L).hom ≫ act D e := by
  let F := (Functor.whiskeringRight _ _ _).obj upper.{u} ⋙ cochains
  have h := congrArg F.map (orbitIso_comm L)
  rw [Functor.map_comp, Functor.map_comp] at h
  let i := evalIso (D := D) (e := e)
  change F.map L.frob ≫ F.map (orbitIso L).hom ≫ i.inv =
    (F.map (orbitIso L).hom ≫ i.inv) ≫ act D e
  have h' : act D e ≫ i.hom = i.hom ≫
      F.map (Functor.whiskerLeft (chart D) (operation p R e)) := eval_comm
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, h', i.inv_hom_id_assoc]

private def onFibre {C : Type*} [Category* C] [Abelian C] {K J : CochainComplex C ℤ}
    (a : K ⟶ K) (b : J ⟶ J) (i : K ≅ J) (h : a ≫ i.hom = i.hom ≫ b) :
    mappingCocone (𝟙 _ - a) ≅ mappingCocone (𝟙 _ - b) where
  hom := fibreMap a b i.hom h
  inv := fibreMap b a i.inv (by rw [Iso.comp_inv_eq, Category.assoc, h, i.inv_hom_id_assoc])
  hom_inv_id := by rw [← fibreMap_comp]; simp only [i.hom_inv_id, fibreMap_id]
  inv_hom_id := by rw [← fibreMap_comp]; simp only [i.inv_hom_id, fibreMap_id]

/-- The exact object in the affine comparison is the Frobenius fibre on
derived sections, including the change of universe. -/
public def fixedSectionsIso : Choices.fixedObject L.frob ≅ fixed D e :=
  changeUniverseDerived L.frob ≪≫
    DerivedCategory.Q.mapIso (onFibre _ _ (complexIso L) (complexIso_comm L))

/-- The common-target criterion now has no Laurent presentation on its
right side. Both arrows must still be integral and invertible modulo p. -/
public theorem common_iff : L.HasCommonTarget ↔
    let Rhat := AdicCompletion (Ideal.span {(p.val : R)}) R
    let Y := Spec (CommRingCat.of (Localization.Away (p.val : Rhat)))
    Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y) (fixed D e)) :=
  ⟨fun ⟨w⟩ ↦ ⟨w.post (fixedSectionsIso L)⟩, fun ⟨w⟩ ↦ ⟨w.post (fixedSectionsIso L).symm⟩⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
