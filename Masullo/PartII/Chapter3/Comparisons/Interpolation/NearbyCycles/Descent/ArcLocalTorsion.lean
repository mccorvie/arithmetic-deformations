module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecoveryUnit
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionSections
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLocalTorsionExact
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! Complete II.3.8.4.1. The recovery map on torsion cochains induces
an isomorphism on arc cohomology sheaves. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcLocalTorsion

open CategoryTheory Limits HomologicalComplex Opposite TorsionTotal ArcResolution
universe u

variable {p : ℕ} {I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ}
  [∀ i, Injective (I.X i)]

local notation "N" => ComplexShape.up ℕ
local notation "J" => topology p

/-- Sheafification inverts recovery on the cohomology presheaves of
the complexes of termwise m-torsion. -/
public theorem sheafified (m : ℕ) (hm : m ≠ 0) (t : sheaves p ⟶ I) (ht : QuasiIso t)
    (n : ℕ) : IsIso ((presheafToSheaf J _).map (Functor.whiskerLeft (unopUnop _)
      (Functor.whiskerRight (Functor.whiskerRight (recovery t) (part m AddCommGrpCat.{u+1}))
        (homologyFunctor _ N n)))) :=
  map_torsion_homology m (presheafToSheaf J _) (ArcResolution.unit t)
    (fun X ↦ generic_divisible p m hm X.unop.unop)
    (fun X ↦ arc_divisible (I := I) m hm X.unop.unop) (ArcClopen.unit_quasi t ht) n

section

variable {F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}} (f : F ⟶ G)

private theorem lift
    (h : IsIso ((presheafToSheaf J _).map (Functor.whiskerLeft (unopUnop _) f)))
    (R : CommRingCat.{u}) (y : G.obj R) :
    ∃ (S : CommRingCat.{u}) (g : R ⟶ S), IsArcAt p g.hom ∧
      ∃ x : F.obj S, f.app S x = G.map g y := by
  let a := Functor.whiskerLeft (unopUnop _) f
  have hw : (J).W a := ((J).W_iff a).mpr h
  have := hw.isLocallySurjective
  obtain ⟨S, g, ⟨x, hx⟩, hg⟩ := Presheaf.imageSieve_mem J a (U := op (op R)) y
  exact ⟨S.unop, g.unop, hg, x, hx⟩

private theorem vanish
    (h : IsIso ((presheafToSheaf J _).map (Functor.whiskerLeft (unopUnop _) f)))
    (R : CommRingCat.{u}) (x : F.obj R) (hx : f.app R x = 0) :
    ∃ (S : CommRingCat.{u}) (g : R ⟶ S), IsArcAt p g.hom ∧ F.map g x = 0 := by
  let a := Functor.whiskerLeft (unopUnop _) f
  have hw : (J).W a := ((J).W_iff a).mpr h
  have := hw.isLocallyInjective
  obtain ⟨S, g, he, hg⟩ := Presheaf.equalizerSieve_mem J a (X := op (op R)) x 0
    (hx.trans (map_zero (f.app R).hom).symm)
  change F.map g.unop x = F.map g.unop 0 at he
  exact ⟨S.unop, g.unop, hg, he.trans (map_zero (F.map g.unop).hom)⟩

end

/-- Every class of the torsion resolution lifts to generic torsion cochains
after a single affine arc cover. -/
public theorem locally_surjective (m : ℕ) (hm : m ≠ 0) (t : sheaves p ⟶ I) (ht : QuasiIso t)
    (n : ℕ) (R : CommRingCat.{u}) (y : ((part m _).obj ((sections I).obj R)).homology n) :
    ∃ (S : CommRingCat.{u}) (g : R ⟶ S), IsArcAt p g.hom ∧
      ∃ x : ((part m _).obj ((Generic.cochains p).obj S)).homology n,
        homologyMap ((part m _).map ((recovery t).app S)) n x =
          homologyMap ((part m _).map ((sections I).map g)) n y :=
  lift (Functor.whiskerRight (Functor.whiskerRight (recovery t) (part m _))
    (homologyFunctor _ N n)) (sheafified m hm t ht n) R y

/-- A generic torsion class killed by recovery vanishes after a single
affine arc cover. -/
public theorem locally_zero (m : ℕ) (hm : m ≠ 0) (t : sheaves p ⟶ I) (ht : QuasiIso t)
    (n : ℕ) (R : CommRingCat.{u})
    (x : ((part m _).obj ((Generic.cochains p).obj R)).homology n)
    (hx : homologyMap ((part m _).map ((recovery t).app R)) n x = 0) :
    ∃ (S : CommRingCat.{u}) (g : R ⟶ S), IsArcAt p g.hom ∧
      homologyMap ((part m _).map ((Generic.cochains p).map g)) n x = 0 :=
  vanish (Functor.whiskerRight (Functor.whiskerRight (recovery t) (part m _))
    (homologyFunctor _ N n)) (sheafified m hm t ht n) R x hx

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcLocalTorsion
