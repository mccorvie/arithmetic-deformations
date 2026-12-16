module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInterchange
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionColumns
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionReduction

/-! Complete II.3.8.4.1. A test for derived reduction of a total map
using only the individual simplices. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u

open HomologicalComplex₂ Preadditive Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

open PrimeComparison.FiniteFixed
local notation "emb" => ComplexShape.embeddingUpNat

/-- Equivalence after derived reduction can be checked before totalizing
a map of cosimplicial nonnegative complexes with divisible terms. -/
public theorem total_reduction {D E : SimplexCategory ⥤ CochainComplex C ℕ}
    (m : ℕ) (f : D ⟶ E) (hd : ∀ a, Divisible m (D.obj a)) (he : ∀ a, Divisible m (E.obj a))
    (h : ∀ a, QuasiIso ((reduction m).map (extendMap (f.app a) emb))) :
    QuasiIso ((reduction m).map (extendMap ((totalCochains C).map f) emb)) := by
  apply (reduction_iff m _ (total_divisible m D hd) (total_divisible m E he)).mpr
  let u := interchange (C := C) m
  have h' := total_map (Functor.whiskerRight f (part m C))
    (fun a ↦ (reduction_iff m _ (hd a) (he a)).mp (h a))
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (u.app D) (u.app E) (u.hom.naturality f).symm)).mpr h'


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
