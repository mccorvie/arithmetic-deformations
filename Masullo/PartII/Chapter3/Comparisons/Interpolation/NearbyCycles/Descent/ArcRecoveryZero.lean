module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecoveryEval
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcClopens
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpResult

/-! Complete II.3.8.4.1. Injectivity on zeroth cohomology of the actual affine
arc recovery map for integral generic cochains. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
universe u


open CategoryTheory Limits HomologicalComplex Opposite

variable {p : ℕ} {R S : CommRingCat.{u}}

private theorem constants (f : R ⟶ S) (ha : IsArcAt p f.hom) :
    Mono (homologyMap ((Generic.cochains p).map f) 0) := by
  let L := ULift.{u+1} (ZMod 0)
  let e := Sharp.zero L Generic.integers
  let g := (Big.punctured p).map f
  have h : Mono ((Sharp.functions L).map g) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (injective f ha L)
  have he := e.hom.naturality g
  have : Mono (homologyMap ((Generic.cochains p).map f) 0 ≫ e.hom.app ((Big.punctured p).obj S)) := by
    exact he.symm ▸ inferInstanceAs (Mono (e.hom.app _ ≫ (Sharp.functions L).map g))
  exact mono_of_mono _ (e.hom.app ((Big.punctured p).obj S))

private theorem degree_zero (f : R ⟶ S) (ha : IsArcAt p f.hom) :
    Mono (((ArcResolution.presheaves p).homology 0).map f.op.op) := by
  let K := (ArcResolution.presheaves.{u} p).sc 0
  let E := evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}
  let i := K.mapHomologyIso (E.obj (op (op R)))
  let j := K.mapHomologyIso (E.obj (op (op S)))
  have h : Mono (ShortComplex.homologyMap (K.mapNatTrans (E.map f.op.op))) := constants f ha
  rw [K.homologyMap_mapNatTrans] at h
  have h' : Mono (i.inv ≫ i.hom ≫ K.homology.map f.op.op ≫ j.inv) := by
    have : Mono (i.hom ≫ K.homology.map f.op.op ≫ j.inv) := h
    infer_instance
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h'
  exact mono_of_mono (K.homology.map f.op.op) j.inv

/-- The actual degree-zero integral cohomology presheaf is separated. -/
public theorem separated_zero (p : ℕ) :
    Presheaf.IsSeparated (topology p) ((ArcResolution.presheaves.{u} p).homology 0) := by
  intro X U hU x y h
  obtain ⟨Y, f, hf, ha⟩ := hU
  exact (AddCommGrpCat.mono_iff_injective _).mp (degree_zero f.unop ha) (h Y f hf)

variable {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- No degree-zero integral étale class is lost by the comparison to
the arc resolution, over any affine ring. -/
public theorem recovery_zero (t : ArcResolution.sheaves p ⟶ I) (ht : QuasiIso t)
    (R : CommRingCat.{u}) : Mono (homologyMap ((ArcResolution.recovery t).app R) 0) :=
  recovery_mono t ht 0 (separated_zero p) R


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcClopen
