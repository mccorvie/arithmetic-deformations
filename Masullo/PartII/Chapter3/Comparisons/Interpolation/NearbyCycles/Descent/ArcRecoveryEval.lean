module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecoveryMono

/-! Complete II.3.8.4.1. Degreewise evaluation of the monomorphism on the
cohomology presheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
universe u


open CategoryTheory Limits HomologicalComplex Opposite

private theorem eval_mono {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (S : A ⥤ B) [S.Additive] [S.PreservesHomology] [S.PreservesMonomorphisms]
    {X Y : ShortComplex A} (f : X ⟶ Y) (hf : Mono (ShortComplex.homologyMap f)) :
    Mono (ShortComplex.homologyMap (S.mapShortComplex.map f)) := by
  have h := ShortComplex.mapHomologyIso_hom_naturality f S
  have : Mono (ShortComplex.homologyMap (S.mapShortComplex.map f) ≫ (Y.mapHomologyIso S).hom) :=
    h.symm ▸ (inferInstanceAs (Mono ((X.mapHomologyIso S).hom ≫ S.map (ShortComplex.homologyMap f))))
  exact mono_of_mono _ (Y.mapHomologyIso S).hom

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- Recovery at any affine is injective in any degree whose cohomology
presheaf is separated. -/
public theorem recovery_mono (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t)
    (n : ℕ) (ha : Presheaf.IsSeparated (topology p)
      ((ArcResolution.presheaves.{u} p).homology n)) (R : CommRingCat.{u}) :
    Mono (homologyMap ((ArcResolution.recovery t).app R) n) := by
  let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op R))
  let f := (shortComplexFunctor _ _ n).map (ArcResolution.unit t)
  exact eval_mono E f (unit_mono t ht n ha)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
