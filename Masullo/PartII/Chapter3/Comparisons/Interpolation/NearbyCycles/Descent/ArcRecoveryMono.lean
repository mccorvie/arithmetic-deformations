module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecoveryUnit

/-! Complete II.3.8.4.1. A separated presheaf injects under every map
that becomes invertible after sheafification. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
universe u


open CategoryTheory Limits HomologicalComplex Opposite

private theorem mapped {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (S : A ⥤ B) [S.Additive] [S.PreservesHomology] {X Y : ShortComplex A} (f : X ⟶ Y) :
    ShortComplex.QuasiIso (S.mapShortComplex.map f) ↔
      IsIso (S.map (ShortComplex.homologyMap f)) := by
  rw [ShortComplex.quasiIso_iff]
  exact (MorphismProperty.isomorphisms B).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app (Arrow.mk f))

variable {p : ℕ}
local notation "J" => topology p

private theorem detect {A B : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}} (f : A ⟶ B)
    (h : IsIso ((presheafToSheaf J _).map f)) (ha : Presheaf.IsSeparated J A) : Mono f := by
  have hi := Presheaf.isLocallyInjective_toSheafify'.{u+1,u,u+2,u+1,u+1} J A
  have hm : Mono (toSheafify J A) := by
    rw [NatTrans.mono_iff_mono_app]
    intro X
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro x y e
    exact ha X.unop _ (Presheaf.equalizerSieve_mem.{u+1,u+1,u,u+2,u+1,u+1}
      J (toSheafify J A) x y e) x y (fun _ _ hf ↦ hf)
  have h' : Mono (f ≫ toSheafify J B) := by
    rw [toSheafify_naturality]
    have hi : IsIso (sheafifyMap J f) := inferInstanceAs
      (IsIso ((sheafToPresheaf J _).map ((presheafToSheaf J _).map f)))
    infer_instance
  exact mono_of_mono f (toSheafify J B)

variable {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- Detection on the complex of affine presheaves. -/
public theorem unit_mono (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t)
    (n : ℕ) (ha : Presheaf.IsSeparated J ((ArcResolution.presheaves.{u} p).homology n)) :
    Mono (homologyMap (ArcResolution.unit t) n) := by
  refine detect (homologyMap (ArcResolution.unit t) n) ?_ ha
  let f := (shortComplexFunctor _ _ n).map (ArcResolution.unit t)
  exact (mapped (presheafToSheaf J _) f).mp
    ((quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp (unit_quasi t ht) n))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
