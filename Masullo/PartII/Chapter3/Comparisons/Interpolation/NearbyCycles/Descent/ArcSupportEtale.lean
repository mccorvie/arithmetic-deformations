module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportFormal
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRestriction
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcProductSections

/-! Complete II.3.8.4.1. Restriction and products for the actual torsion étale
cochains on all affine schemes. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
universe u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry Opposite Generic TorsionTotal

private theorem etale_eval (m i : ℕ) :
    etale.{u} m ⋙ eval _ (.up ℕ) i =
      opOp _ ⋙ Scheme.Spec.op ⋙ (integers.cocomplex.X i).obj ⋙ torsion m _ := by
  rw [← Big.evaluate_eval]
  rfl

/-- Affine étale cochains in this resolution split across a product of rings. -/
public theorem etale_pairs (m : ℕ) : Pairs (etale.{u} m) := by
  intro A B _ _ n
  let e := eval AddCommGrpCat.{u+1} (.up ℕ) n
  change Function.Bijective (fun x ↦
    (((etale m ⋙ e).map (CommRingCat.ofHom (RingHom.fst A B))) x,
     ((etale m ⋙ e).map (CommRingCat.ofHom (RingHom.snd A B))) x))
  unfold e
  rw [etale_eval]
  exact ArcProductSections.torsion_bijective m (integers.cocomplex.X n) A B

/-- The map of complexes restricting to the open where p is invertible is
surjective degreewise, even after passing to m-torsion. -/
public theorem etale_epi (p m : ℕ) (R : CommRingCat.{u}) :
    Epi ((restriction p (etale m)).app R) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  let f := (toAway p).app R
  have : Epi f := epi p R
  have hi : Mono (Scheme.Spec.map f.op) := by infer_instance
  change Epi (((etale m ⋙ eval _ (.up ℕ) n)).map f)
  rw [etale_eval]
  exact ArcRestriction.epi.{_,_,u+1} Scheme.etaleTopology m (integers.cocomplex.X n)
    (Scheme.Spec.map f.op)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSupport
