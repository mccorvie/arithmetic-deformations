module

public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleNerve
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import StacksFrontier.CategoryTheory.Sites.Hypercovering.HomComplexAugmentation
import Masullo.ArithmeticDeformations.II.Sec7g_HyperInjective_Imports

/-!
# Injective abelian sheaves on an affine étale hypercover

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 947 and 951).
For the injective sheaves used in the hypercover spectral sequence, the augmentation
computes the Hom complex from the free abelian sheaves on the represented levels.
Each level represents the entire disjoint union of schemes. The local lifting
conditions give the hypotheses of Stacks Tags 01GE, 09VV and 09VW.
-/

public section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

variable {X : Scheme.{0}} (U : AffineHypercover X)

/-- Paper: Theorem 7.3.1, p. 16. Edges locally cover the fibre product of the
vertex presheaf with itself over the terminal presheaf. The first projection
is the target (`δ 0`), so the source for `localEdge` is the second projection. -/
theorem edgesToFiberProduct_isLocallySurjective :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (edgesToFiberProduct (augmented U)) := by
  constructor
  intro T z
  let a := (augmentation U).app (op ⦋0⦌)
  obtain ⟨R, hR, h⟩ := localEdge U T
    ((pullback.snd a a).app (op T) z) ((pullback.fst a a).app (op T) z)
  refine X.smallEtaleTopology.superset_covering ?_ hR
  intro V p hp
  obtain ⟨e, h₁, h₀⟩ := h V p hp
  let t : ((augmented U).left.obj (op ⦋1⦌)).obj (op V) := e
  refine ⟨t, ?_⟩
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_naturality_right]
  apply pullback.hom_ext
  · rw [Category.assoc, edgesToFiberProduct, pullback.lift_fst, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply]
    exact congrArg yonedaEquiv.symm h₀
  · rw [Category.assoc, edgesToFiberProduct, pullback.lift_snd, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply]
    exact congrArg yonedaEquiv.symm h₁

/-- Paper: Theorem 7.3.1, p. 16. Local boundary fillers make all the matching
maps in degrees at least two locally surjective on the small étale site. -/
theorem matchingMap_isLocallySurjective :
    ∀ n : ℕ, 1 ≤ n → Presheaf.IsLocallySurjective X.smallEtaleTopology
      (((SimplicialObject.coskAdj n).unit.app (K U)).app (op ⦋n + 1⦌)) := by
  apply Matching.isLocallySurjective_of_boundary_lifts
  intro T n b
  obtain ⟨S, hs, hf⟩ := localBoundaryFillers U T n b
  exact X.smallEtaleTopology.superset_covering (S := S) (fun {V} p hp => hf V p hp) hs

/-- Paper: Theorem 7.3.1, p. 16. The free abelian sheaf complex of the
represented nerve has zero homology sheaves in every positive degree. -/
theorem isZero_sheafHomology (i : ℕ) (hi : 0 < i) :
    IsZero (SimplicialObject.sheafHomology X.smallEtaleTopology (K U) i) :=
  isZero_sheafHomology_of_isLocallySurjective_matchingMaps X.smallEtaleTopology (augmented U)
    (augmentation_isLocallySurjective U) (edgesToFiberProduct_isLocallySurjective U)
    (matchingMap_isLocallySurjective U) i hi

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0})

/-- Paper: Theorem 7.3.1, p. 16. Applying Hom into an injective abelian sheaf
to the hypercover complex gives an exact cochain complex in positive degrees. -/
theorem exactAt_freeAbelianSheafHomCx [Injective F] (i : ℕ) (hi : 0 < i) :
    ((freeAbelianSheafHomCx X.smallEtaleTopology (augmented U)).obj F).ExactAt i :=
  ChainComplex.exactAt_homComplexFunctor_obj
    ((SimplicialObject.freeAbelianSheafComplexFunctor X.smallEtaleTopology).obj (K U))
    F i (isZero_sheafHomology U i hi)

/-- Paper: Theorem 7.3.1, p. 16. For an injective abelian sheaf, the augmentation
from sections over the terminal presheaf in degree zero to the ℕ-indexed Hom
complex of the represented hypercover is a quasi-isomorphism. -/
theorem quasiIso_freeAbelianSheafEpsNat [Injective F] :
    QuasiIso (freeAbelianSheafEpsNat X.smallEtaleTopology (augmented U) F) :=
  SimplicialObject.Augmented.quasiIso_freeAbelianSheafEpsNat X.smallEtaleTopology (augmented U)
    (augmentation_isLocallySurjective U) (edgesToFiberProduct_isLocallySurjective U)
    (matchingMap_isLocallySurjective U) F

/-- Paper: Theorem 7.3.1, p. 16. The augmentation for an injective abelian sheaf
is also a quasi-isomorphism after extension by zero to ℤ-indexed cochains. -/
theorem quasiIso_freeAbelianSheafEps [Injective F] :
    QuasiIso (freeAbelianSheafEps X.smallEtaleTopology (augmented U) F) :=
  SimplicialObject.Augmented.quasiIso_freeAbelianSheafEps X.smallEtaleTopology (augmented U)
    (augmentation_isLocallySurjective U) (edgesToFiberProduct_isLocallySurjective U)
    (matchingMap_isLocallySurjective U) F

end Masullo.ADII.Descent.EtaleNerve
