module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Presentation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.SingleRing
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Orbit
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. Transfer of the empty presentation to any
other relative Laurent presentation of the base ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open CategoryTheory CochainComplex PrimeComparison ArtinSchreier FiniteFixed TauCeti
open HomologicalComplex
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

local notation "R" => CommRingCat.of E
local notation "F" => CommRingCat.ofHom (frobenius p e E)
local notation "φ" => CategoryTheory.Functor.map singleGroup (F)
local notation "ψ" => CategoryTheory.Functor.map cochains (RelativeLaurent.frob L)
local notation "U" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- A single Frobenius-equivariant quasi-isomorphism of integral cochains,
from the ring in degree zero to the selected cosimplicial model. -/
public theorem equivariant (hb : P.IsBounded) :
    ∃ f : singleGroup.obj R ⟶ cochains.obj L.rings, φ ≫ f = f ≫ ψ ∧ QuasiIso f := by
  let D := laurent p P hb e E
  obtain ⟨g, hg, hq⟩ := equivariant_comparison D L
  have hi : QuasiIso (cochains.map g) := (quasiIso_extendMap_iff _ _).mpr hq
  let a : singleGroup.obj R ⟶ cochains.obj D.rings := includeColumn (U) R
  have hf : φ ≫ a = a ≫ cochains.map D.frob :=
    integral_comm R (F)
  have he : cochains.map D.frob ≫ cochains.map g = cochains.map g ≫ ψ := by
    rw [← Functor.map_comp, hg, Functor.map_comp]
  refine ⟨a ≫ cochains.map g, ?_, ?_⟩
  · rw [← Category.assoc, hf, Category.assoc, he, Category.assoc]
  · have : QuasiIso a := quasiIso_includeColumn (U) R
    infer_instance

/-- The chosen map on integral fibres. No completion or coefficient
inversion occurs in its construction. -/
@[expose] public def toFibre (hb : P.IsBounded) :
    singleFibre R (F) ⟶ mappingCocone (𝟙 _ - ψ) :=
  fibreMap _ _ _ (equivariant P E L hb).choose_spec.1

/-- The single fibre computes the unnormalized integral complex. -/
public theorem quasiIso_toFibre (hb : P.IsBounded) : QuasiIso (toFibre P E L hb) :=
  quasiIso_cocone _ _ _ (FiniteFixed.sub_comm _ _ _ (equivariant P E L hb).choose_spec.1)
    (equivariant P E L hb).choose_spec.2

/-- The same comparison on the actual finite fixed-point complexes. -/
@[expose] public def toFixed (hb : P.IsBounded) (m : ℕ) :
    finiteFixedPoints (singleGroup.obj R) (φ) m ⟶
      finiteFixedPoints (cochains.obj L.rings) (ψ) m :=
  fixedMap _ _ m _ (equivariant P E L hb).choose_spec.1

/-- The finite map is precisely the reduction of the map of integral fibres
under the signed cone interchange. -/
public theorem toFixed_comm (hb : P.IsBounded) (m : ℕ) :
    toFixed P E L hb m ≫ (fibreIso (ψ) m).hom =
      (fibreIso (φ) m).hom ≫ (reduction m).map (toFibre P E L hb) :=
  fixedMap_naturality _ _ _ _ (equivariant P E L hb).choose_spec.1

/-- The finite comparison works for every coefficient modulus. -/
public theorem quasiIso_toFixed (hb : P.IsBounded) (m : ℕ) : QuasiIso (toFixed P E L hb m) :=
  (quasiIso_fixedMap_iff _ _ _ (equivariant P E L hb).choose_spec.1 m).mpr
    (quasiIso_reduction m _ (quasiIso_toFibre P E L hb))

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
