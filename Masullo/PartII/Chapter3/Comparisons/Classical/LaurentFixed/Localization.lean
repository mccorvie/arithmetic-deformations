module

public import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Transport

/-!
# The two localizations on the lifted coefficient tower

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1816–1838).
Complete, Theorem II.3.8.4.1, p. 211 (`2:thm:p-etale`, lines 17494–17523).

We need only the mod-p case of the comparison between inversion of e
and inversion of its Frobenius orbit. The integral map is not assumed
to be invertible.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory
open TauCeti FiniteFixed
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The actual alternating coface complex
of the Laurent chart, extended by zero to integer degrees. -/
@[expose] def laurentCochains : CochainComplex AddCommGrpCat.{u} ℤ :=
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
  (total.obj (L.laurent ⋙ U)).extend ComplexShape.embeddingUpNat

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The endomorphism induced by the
specified Laurent Frobenius in every Čech degree. -/
@[expose] def laurentFrobenius : L.laurentCochains ⟶ L.laurentCochains :=
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
  HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.frob U))
    ComplexShape.embeddingUpNat

/-- The alternating coface complex with just e inverted. -/
@[expose] def awayCochains : CochainComplex AddCommGrpCat.{u} ℤ :=
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
  (total.obj (L.away ⋙ U)).extend ComplexShape.embeddingUpNat

/-- The integral map of cochains induced by the localization comparison. -/
@[expose] def localizationMap : L.awayCochains ⟶ L.laurentCochains :=
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let total := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}
  HomologicalComplex.extendMap (total.map (Functor.whiskerRight L.comparison U))
    ComplexShape.embeddingUpNat

/-- The map to the Laurent cochains is invertible after derived reduction
and termwise lift at every exponent. Only the first level is used as input. -/
theorem isIso_liftedLocalization (r : ℕ) :
    IsIso (FiniteFixed.lift.{u}.map ((reduction (p.val ^ r)).map L.localizationMap)) := by
  have h : QuasiIso ((reduction (p.val ^ 1)).map L.localizationMap) :=
    L.comparison_quasiIso_modPow 1
  rw [pow_one] at h
  simp only [FiniteFixed.lift, Functor.comp_map, isIso_Q_map_iff_quasiIso,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology]
  exact quasiIso_reduction_pow L.localizationMap p.val h r

/-- Transport of the specified Frobenius after reduction. No integral
Frobenius on the localization inverting only e is used. -/
def awayFrobenius (r : ℕ) :
    let X := FiniteFixed.lift.{u}.obj ((reduction (p.val ^ r)).obj L.awayCochains)
    X ⟶ X :=
  let e := @asIso _ _ _ _ _ (L.isIso_liftedLocalization r)
  e.hom ≫ FiniteFixed.lift.{u}.map ((reduction (p.val ^ r)).map L.laurentFrobenius) ≫ e.inv

/-- The map induced by localization intertwines the two actions. -/
theorem awayFrobenius_comm (r : ℕ) :
    let H := reduction (C := AddCommGrpCat.{u}) (p.val ^ r) ⋙ FiniteFixed.lift.{u}
    L.awayFrobenius r ≫ H.map L.localizationMap =
      H.map L.localizationMap ≫ H.map L.laurentFrobenius := by
  let e := @asIso _ _ _ _ _ (L.isIso_liftedLocalization r)
  let F := FiniteFixed.lift.{u}.map ((reduction (p.val ^ r)).map L.laurentFrobenius)
  change (e.hom ≫ F ≫ e.inv) ≫ e.hom = e.hom ≫ F
  rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The derived reductions with only e inverted, in the universe of
étale cohomology, with their inclusion, projection and boundary. -/
@[expose] def awaySystem :
    PowerSystem (fun r : ℕ =>
      FiniteFixed.lift.{u}.obj ((reduction (p.val ^ r)).obj L.awayCochains)) :=
  (coefficientSystem L.awayCochains p.val).map FiniteFixed.lift.{u}

/-- The successive powers give a distinguished triangle on the
localization inverting just e. -/
theorem awaySystem_distinguished (r : ℕ) :
    L.awaySystem.triangle r ∈ distTriang _ :=
  liftedCoefficients_distinguished L.awayCochains (p.val ^ 1) (p.val ^ r) (p.val ^ (r + 1))
    (by rw [pow_one, pow_succ'])

/-- The specified action is compatible with the entire distinguished
triangle at successive exponents, including the Bockstein. -/
@[expose] def awayTriangleFrobenius (r : ℕ) :
    L.awaySystem.triangle r ⟶ L.awaySystem.triangle r where
  hom₁ := L.awayFrobenius 1
  hom₂ := L.awayFrobenius (r + 1)
  hom₃ := L.awayFrobenius r
  comm₁ := by
    exact (compatible_of_intertwines p.val FiniteFixed.lift.{u} L.localizationMap L.laurentFrobenius
      L.awayFrobenius L.isIso_liftedLocalization L.awayFrobenius_comm r).1
  comm₂ := by
    exact (compatible_of_intertwines p.val FiniteFixed.lift.{u} L.localizationMap L.laurentFrobenius
      L.awayFrobenius L.isIso_liftedLocalization L.awayFrobenius_comm r).2.1
  comm₃ := by
    exact (compatible_of_intertwines p.val FiniteFixed.lift.{u} L.localizationMap L.laurentFrobenius
      L.awayFrobenius L.isIso_liftedLocalization L.awayFrobenius_comm r).2.2

/-- Derived Laurent reductions with the coefficient maps before taking fibres. -/
@[expose] def laurentSystem :
    PowerSystem (fun r : ℕ =>
      FiniteFixed.lift.{u}.obj ((reduction (p.val ^ r)).obj L.laurentCochains)) :=
  (coefficientSystem L.laurentCochains p.val).map FiniteFixed.lift.{u}

/-- The successive Laurent reductions are distinguished after the actual lift. -/
theorem laurentSystem_distinguished (r : ℕ) :
    L.laurentSystem.triangle r ∈ distTriang _ :=
  liftedCoefficients_distinguished L.laurentCochains (p.val ^ 1) (p.val ^ r) (p.val ^ (r + 1))
    (by rw [pow_one, pow_succ'])

/-- Laurent Frobenius as an endomorphism of the entire coefficient triangle. -/
@[expose] def laurentTriangleFrobenius (r : ℕ) :
    L.laurentSystem.triangle r ⟶ L.laurentSystem.triangle r :=
  FiniteFixed.lift.{u}.mapTriangle.map
    (coefficientTriangleMap (p.val ^ 1) (p.val ^ r) (p.val ^ (r + 1))
      (by rw [pow_one, pow_succ']) L.laurentFrobenius)

/-- Inverting the rest of the Frobenius orbit of e induces an isomorphism
of the actual coefficient triangles, with the localization maps as components. -/
@[expose] def localizationTriangleIso (r : ℕ) :
    L.awaySystem.triangle r ≅ L.laurentSystem.triangle r :=
  let e := fun i : ℕ => @asIso _ _ _ _ _ (L.isIso_liftedLocalization i)
  let h := coefficientSystem_naturality p.val FiniteFixed.lift.{u} L.localizationMap r
  Triangle.isoMk _ _ (e 1) (e (r + 1)) (e r) h.1 h.2.1 h.2.2

/-- The isomorphism of coefficient triangles identifies the transported
action with the one induced by the chart's Frobenius. -/
theorem localizationTriangleIso_comm (r : ℕ) :
    L.awayTriangleFrobenius r ≫ (L.localizationTriangleIso r).hom =
      (L.localizationTriangleIso r).hom ≫ L.laurentTriangleFrobenius r :=
  Triangle.hom_ext _ _ (L.awayFrobenius_comm 1) (L.awayFrobenius_comm (r + 1))
    (L.awayFrobenius_comm r)

end Masullo.ADIV.PrimeComparison.LaurentChart
