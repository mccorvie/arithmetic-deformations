module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRestriction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Inversion

/-! Complete II.3.8.4.1. The integral descent map on the perfected
Čech diagram and its precise mod-p test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open TauCeti CategoryTheory PrimeComparison FiniteFixed DerivedCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- The image in the total complex is given by the original restriction
to the perfected universal prism in Čech degree zero. -/
public theorem edge_formula (he : H = Ideal.span {e})
    (D : RelativeCech p R) (q : ℕ) :
    (totalAugmentation (augmentation he D)).f q =
      ((cochains p.val).map ((perfectMarking p R).app ((terms he D).obj ⦋0⦌))).f q ≫
        (doubleComplex (diagram he D)).ιTotal (.up ℕ) 0 q q (Nat.zero_add q) :=
  totalAugmentation_f (augmentation he D) q

/-- Total integral cochains of the generic fibres. -/
@[expose] public def assembled (he : H = Ideal.span {e})
    (D : RelativeCech p R) : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  ((totalCochains _).obj (diagram he D)).extend ComplexShape.embeddingUpNat

/-- The actual cochain descent map on perfect prisms. -/
@[expose] public def edge (he : H = Ideal.span {e})
    (D : RelativeCech p R) :
    (complex p.val).obj (CommRingCat.of R) ⟶ assembled he D :=
  HomologicalComplex.extendMap (totalAugmentation (augmentation he D))
    ComplexShape.embeddingUpNat

/-- Equivalent formulations of descent modulo p, using the scalar cone on
the actual map of complexes or multiplication on its integral cone. -/
public theorem descent_iff (he : H = Ideal.span {e})
    (D : RelativeCech p R) :
    QuasiIso ((reduction p.val).map (edge he D)) ↔
      IsIso (p.val • 𝟙 (Q.obj (CochainComplex.mappingCone (edge he D)))) := by
  rw [← isIso_derivedReduction_map_iff]
  exact Primary.reduction_iff p.val _ (mappingCone_triangle_distinguished (edge he D))

/-- Testing the cochain edge modulo p suffices for all p-power coefficients. -/
public theorem edge_pow (he : H = Ideal.span {e})
    (D : RelativeCech p R) (h : QuasiIso ((reduction p.val).map (edge he D))) (r : ℕ) :
    QuasiIso ((reduction (p.val ^ r)).map (edge he D)) := by
  rw [← isIso_derivedReduction_map_iff] at h ⊢
  exact isIso_derivedReduction_pow _ p.val h r

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
