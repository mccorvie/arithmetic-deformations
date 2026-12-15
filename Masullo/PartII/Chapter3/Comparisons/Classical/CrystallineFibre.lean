module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Cochains
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The ordinary crystalline specialization of the completed Adams diagonal. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory AlgebraicTopology HomologicalComplex
open CochainComplex.DerivedExtensionScalars
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Zero

variable {T : Type u} [CommRing T] (I : Ideal T)
local notation "q" => Ideal.Quotient.mk I
local notation "U" R => forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R)
local notation "emb" => ComplexShape.embeddingUpNat

/-- For the zero ideal the quotient map is flat. In particular the derived
comparison does not require a regular generator of the zero ideal. -/
private theorem zero_comparison (hi : I = ⊥) (K : CochainComplex (ModuleCat.{u} T) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app K) := by
  have hf : (q).Flat := RingHom.Flat.of_bijective ((Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hi)
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let : (ModuleCat.extendScalars.{u,u,u} q).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  have h : (quasiIso (ModuleCat.{u} T) (.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{u,0,u} q) := by
    intro X Y f hf
    have : QuasiIso f := hf
    change IsIso (DerivedCategory.Q.map
      (((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)).map f))
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    exact quasiIso_map_of_preservesHomology f (ModuleCat.extendScalars q)
  let L := totalDerivedExtensionScalars.{u,u,0} q
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts L.functor L.comparison h
  exact NatIso.isIso_app_of_isIso L.comparison K

private def zero_fibre (hi : I = ⊥) (D : CosimplicialObject (CommAlgCat.{u} T)) :
    (scalarExtension q).obj (affineComplex D) ≅ affineComplex (D ⋙ cartierFibre I) := by
  let E := ModuleCat.extendScalars.{u,u,u} q
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  let K := (affineCochains T).obj D
  let Z : (D ⋙ cartierFibre I) ⋙ (U (T ⧸ I)) ≅ (D ⋙ (U T)) ⋙ E :=
    NatIso.ofComponents
      (fun a => (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (D.obj a) I).toLinearEquiv.toModuleIso)
      (by
        intro a b f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl)
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso E
  let t := e.app (D ⋙ (U T)) ≪≫ (alternatingCofaceMapComplex _).mapIso Z.symm
  have := zero_comparison I hi (K.extend emb)
  exact @asIso _ _ _ _ ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app (K.extend emb)) this ≪≫
    DerivedCategory.Q.mapIso ((mapHomologicalComplexExtendIso E K emb).symm ≪≫
      ((emb).extendFunctor _).mapIso t)

end Zero

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
variable {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. The raw derived specialization is the
alternating coface complex of the quotients by IB. For a nonzero ideal
the required regularity is that of the original parameter on the actual
jointly completed Adams envelopes. -/
def crystallineFibreIso (D : MarkedDiagram N V p) (hD : D.IsAdamsDiagonal) :
    (scalarExtension (Ideal.Quotient.mk IB)).obj (affineComplex D.algebras) ≅
      affineComplex (D.algebras ⋙ cartierFibre IB) := by
  by_cases hi : G.I = ⊥
  · exact zero_fibre IB (by rw [hi, Ideal.map_bot]) D.algebras
  let h := (N.principal.resolve_left hi).choose
  have hh : IsLeftRegular h := (N.principal.resolve_left hi).choose_spec.1
  have he : G.I = Ideal.span {h} := (N.principal.resolve_left hi).choose_spec.2
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A (CompletedBase G p) :=
    Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  have hb : IsRegular (toCompletedBase G p h) :=
    isLeftRegular_iff_isRegular.mp (hh.isSMulRegular.of_flat (S := CompletedBase G p))
  have hI : IB = Ideal.span {toCompletedBase G p h} := by
    rw [he, Ideal.map_span, Set.image_singleton]
  have hn (a : SimplexCategory) : IsSMulRegular (D.algebras.obj a) (toCompletedBase G p h) :=
    (isSMulRegular_algebraMap_iff (D.algebras.obj a)).mp
      (HodgeTateZero.diagonal_parameter D hD a h hh he).isSMulRegular
  have := isIso_affineFibreComparison IB _ hI hb D.algebras hn
  exact @asIso _ _ _ _ ((affineFibreComparison IB).app D.algebras) this

end Masullo.ADIV.PrimeComparison
