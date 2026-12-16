module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueCone
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Complete II.3.8.4.1. The cone of regular scalar multiplication
maps quasi-isomorphically to its ordinary quotient in degree zero. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u

open PrimeComparison.FiniteFixed
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]

/-- It suffices to know a short exact presentation of the ordinary
quotient, with the inclusion of sheaves as target functor U. -/
public theorem projection (U : B ⥤ A) [U.Additive] {M : A} {N : B} {m : ℕ}
    {π : M ⟶ U.obj N} {w : (m • 𝟙 M) ≫ π = 0}
    (h : (ShortComplex.mk _ _ w).ShortExact) :
    ∃ q : (modFunctor A m).obj ((single₀ A).obj M) ⟶
      (U.mapHomologicalComplex upZ).obj ((CochainComplex.singleFunctor B 0).obj N), QuasiIso q := by
  let H := single A upZ 0
  let S := (ShortComplex.mk _ _ w).map H
  have hs : S.ShortExact := h.map_of_exact H
  let i := (reduction m).mapIso (extendSingleIso emb M 0 0 rfl)
  have he : m • 𝟙 (H.obj M) = S.f := by
    change _ = H.map (m • 𝟙 M)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  let j := eqToIso (congrArg (fun f : H.obj M ⟶ H.obj M ↦ mappingCone f) he)
  let k := (singleMapHomologicalComplex U upZ 0).app N
  have := mappingCone.quasiIso_descShortComplex hs
  refine ⟨i.hom ≫ j.hom ≫ mappingCone.descShortComplex S ≫ k.inv, ?_⟩
  exact quasiIso_comp i.hom _ (hφ' := quasiIso_comp j.hom _ (hφ' :=
    quasiIso_comp (mappingCone.descShortComplex S) k.inv))

/-- A quasi-isomorphism on nonnegative complexes passes to reduction. -/
public theorem mod_quasi (m : ℕ) {K L : CochainComplex A ℕ} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((modFunctor A m).map f) :=
  quasiIso_reduction m _ ((quasiIso_extendMap_iff f emb).mpr hf)

/-- A quasi-isomorphism test after an additive functor can be made
before or after interchanging that functor with reduction. -/
public theorem interchange_iff (F : A ⥤ B) [F.Additive] (m : ℕ)
    {K L : CochainComplex A ℕ} (f : K ⟶ L) :
    QuasiIso ((modFunctor B m).map ((F.mapHomologicalComplex _).map f)) ↔
      QuasiIso ((F.mapHomologicalComplex _).map ((modFunctor A m).map f)) :=
  quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk ((interchange F m).app K)
    ((interchange F m).app L) ((interchange F m).hom.naturality f).symm)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedResidue
