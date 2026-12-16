module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDivision
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! Complete II.3.8.4.1. The map on cohomology presheaves is locally surjective.
Divisibility is detected by a single local preimage. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
universe u

open CategoryTheory Limits HomologicalComplex Opposite

variable {p : ℕ} {R S : CommRingCat.{u}}

private theorem presheaf (m : ℕ) (f : R ⟶ S) (ha : IsArcAt p f.hom) :
    ReflectsDivision m (((ArcResolution.presheaves p).homology 0).map f.op.op) := by
  let K := (ArcResolution.presheaves.{u} p).sc 0
  let E := evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}
  let i := K.mapHomologyIso (E.obj (op (op R)))
  let j := K.mapHomologyIso (E.obj (op (op S)))
  have h : ReflectsDivision m (ShortComplex.homologyMap (K.mapNatTrans (E.map f.op.op))) :=
    along_cover m f ha
  rw [K.homologyMap_mapNatTrans] at h
  refine change_model (i := j.inv) i.symm ?_ h
  change K.homology.map f.op.op ≫ j.inv = i.inv ≫ i.hom ≫ K.homology.map f.op.op ≫ j.inv
  rw [Iso.inv_hom_id_assoc]

private theorem mapped {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (S : A ⥤ B) [S.Additive] [S.PreservesHomology] {X Y : ShortComplex A} (f : X ⟶ Y) :
    ShortComplex.QuasiIso (S.mapShortComplex.map f) ↔
      IsIso (S.map (ShortComplex.homologyMap f)) := by
  rw [ShortComplex.quasiIso_iff]
  exact (MorphismProperty.isomorphisms B).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app (Arrow.mk f))

local notation "J" => topology p
variable {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- Local surjectivity holds in every degree, with no acyclicity
hypothesis on the terms of the resolution. -/
public theorem locally_surjective (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (n : ℕ) :
    Presheaf.IsLocallySurjective J (homologyMap (ArcResolution.unit t) n) := by
  apply GrothendieckTopology.W.isLocallySurjective
  rw [GrothendieckTopology.W_iff]
  let f := (shortComplexFunctor _ _ n).map (ArcResolution.unit t)
  exact (mapped (presheafToSheaf J _) f).mp
    ((quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp (ArcClopen.unit_quasi t ht) n))

/-- The map on the cohomology presheaf reflects division by any m at
each affine. The divisor only needs to lift locally. -/
public theorem on_presheaves (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t) (m : ℕ)
    (R : CommRingCat.{u}) :
    ReflectsDivision m ((homologyMap (ArcResolution.unit t) 0).app (op (op R))) := by
  let f := homologyMap (ArcResolution.unit t) 0
  have hs := locally_surjective t ht 0
  have hm := ArcClopen.unit_mono t ht 0 (ArcClopen.separated_zero p)
  rintro x ⟨y, hy⟩
  obtain ⟨Y, g, ⟨z, hz⟩, ha⟩ := Presheaf.imageSieve_mem J f (U := op (op R)) y
  apply presheaf m g.unop ha x
  refine ⟨z, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp hm (op Y))
  rw [map_nsmul, hz, ← map_nsmul, hy, NatTrans.naturality_apply]
  rfl


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcFinite
