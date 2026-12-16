module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonArc
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLocalTorsion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcZeroIso

/-! Complete II.3.8.4.1. The required descent condition on generic étale cochains
with finite coefficients and its equivalence to recovery everywhere. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
universe u

open CategoryTheory Limits HomologicalComplex Generic TorsionTotal ArcHigher ArcResolution
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

private theorem zero_part {K L : CochainComplex AddCommGrpCat.{u} ℕ} (m : ℕ)
    (f : K ⟶ L) (h : ArcRelative.Zero f) : ArcRelative.Zero ((part m _).map f) := by
  intro x hx hfx
  let k := (inclusion m AddCommGrpCat.{u}).app K
  let l := (inclusion m AddCommGrpCat.{u}).app L
  have hi : Mono (k.f 0) := inferInstanceAs (Mono (kernel.ι (m • 𝟙 (K.X 0))))
  have eq : f.f 0 (k.f 0 x) = l.f 0 (((part m _).map f).f 0 x) :=
    DFunLike.congr_fun (congrArg (fun u ↦ AddCommGrpCat.Hom.hom (u.f 0))
      ((inclusion m AddCommGrpCat.{u}).naturality f).symm) x
  apply (AddCommGrpCat.mono_iff_injective (k.f 0)).mp hi
  rw [map_zero]
  exact h _ (by rw [← ArcRelative.map_d, hx, map_zero]) (by rw [eq, hfx, map_zero])

/-- Čech descent on all single covering maps for the m-torsion cochains
of the punctured p-adic completion. -/
@[expose] public def GenericDescent (p m : ℕ) : Prop :=
  DescentAt p (cochains.{u} p ⋙ part m _)

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}
  [∀ n, Injective (I.X n)]

/-- Čech descent of the original torsion cochains implies recovery under
derived reduction, for any choice of injective replacement. -/
public theorem recovery_of_descent (m : ℕ) (hm : m ≠ 0) (t : sheaves p ⟶ I) (ht : QuasiIso t)
    (h : GenericDescent.{u} p m) (R : CommRingCat.{u}) :
    QuasiIso ((modCoefficients m).map ((recovery t).app R)) := by
  apply (recovery_iff m hm t R).mpr
  exact global_of_local (Functor.whiskerRight (recovery t) (part m _)) h (arc_torsion I m hm)
    (ArcLocalTorsion.locally_zero m hm t ht) (ArcLocalTorsion.locally_surjective m hm t ht)
    (fun S ↦ zero_part m _ (ArcRelative.zero_of_isIso _ (ArcPatch.integral_zero t ht S))) R

private theorem transfer {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (f : F ⟶ G) (hg : DescentAt p G) (h : ∀ R, QuasiIso (f.app R)) :
    DescentAt p F := by
  intro a ha
  have he : QuasiIso (totalAugmentation (aug G a)) := hg a ha
  have hm := total_map (Functor.whiskerLeft a.cechConerve f)
    (fun i ↦ h (a.cechConerve.obj i))
  apply (quasiIso_iff_comp_right (totalAugmentation (aug F a))
    ((totalCochains _).map (Functor.whiskerLeft a.cechConerve f))).mp
  rw [← square f a]
  exact (quasiIso_iff_comp_right _ (totalAugmentation (aug G a))).mpr (h a.left)

/-- For a fixed coefficient modulus and prime parameter, the descent
test is equivalent to recovery on every affine. -/
public theorem descent_iff_recovery (m : ℕ) (hm : m ≠ 0)
    (t : sheaves p ⟶ I) (ht : QuasiIso t) :
    GenericDescent.{u} p m ↔ ∀ R : CommRingCat.{u},
      QuasiIso ((modCoefficients m).map ((recovery t).app R)) := by
  refine ⟨recovery_of_descent m hm t ht, fun h ↦ ?_⟩
  exact transfer (Functor.whiskerRight (recovery t) (part m _)) (arc_torsion I m hm)
    (fun R ↦ (recovery_iff m hm t R).mp (h R))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
