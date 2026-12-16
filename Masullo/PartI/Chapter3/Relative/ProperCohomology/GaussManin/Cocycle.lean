module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.SpecialAction
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Contraction

/-! Complete I.3.5.5.2, p. 109. Compute the ordinary connecting cocycle
after pullback to a strict quasi-isomorphic complex. The sign is that of
the differential in the Hom complex, with base differential first. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal GlobalFibre
open AlgebraicGeometry HomologicalComplex KaehlerDifferential
open scoped Simplicial TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => (ObjectProperty.FullSubcategory (smoothAlgebras R))
local notation "T[" E "]" => (Functor.obj (RelativeNerve.normalized F) E)
local notation "K[" E "]" => (Functor.obj (specialModules F ⋙ normalization R) E)
local notation "L[" E "]" => (Functor.obj (relDeRham R) E)

/-- The differential of the graded absolute lift is an F¹-valued map. -/
def obstruction (E : Sm) (n : ℕ) :
    K[E].X n →+ ⋀[E.obj]^(n+1) (KaehlerDifferential ℤ E.obj) :=
  (deRhamDifferential (A := ℤ) n).toAddMonoidHom.comp (specialLift F E n) -
    (specialLift F E (n+1)).comp (K[E].d n (n+1)).hom.toAddMonoidHom

theorem obstruction_apply (E : Sm) (n : ℕ) (x : K[E].X n) :
    obstruction F E n x = baseWedge F E n (fun i => specialLift F E n (specialD F E n i x)) := by
  change deRhamDifferential (A := ℤ) n (specialLift F E n x) -
    specialLift F E (n+1) (K[E].d n (n+1) x) = _
  rw [specialLift_d, add_sub_cancel_left, baseWedge_apply]

theorem obstruction_first (E : Sm) (n : ℕ) (x : K[E].X n) :
    project (n+1) E (obstruction F E n x) = 0 := by
  rw [obstruction_apply, project_baseWedge]

/-- Ordinary connecting cocycle in direction i. First compute dL − Ld,
then read its class modulo F². This definition uses no q-operator. -/
def connecting (E : Sm) (n : ℕ) (i : Fin d) : K[E].X n →+ L[E].X n :=
  (component F E n i).toAddMonoidHom.comp (obstruction F E n)

theorem connecting_apply (E : Sm) (n : ℕ) (i : Fin d) (x : K[E].X n) :
    connecting F E n i x = ((specialToForms F).app E).f n (specialD F E n i x) := by
  change component F E n i (obstruction F E n x) = _
  rw [obstruction_apply, component_baseWedge, specialLift_project]

theorem connecting_natural {E E' : Sm} (g : E ⟶ E') (n : ℕ) (i : Fin d) (x : K[E].X n) :
    ((relDeRham R).map g).f n (connecting F E n i x) =
      connecting F E' n i (((specialModules F ⋙ normalization R).map g).f n x) := by
  rw [connecting_apply, connecting_apply, ← specialD_natural]
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom ((specialToForms F).naturality g).symm n) _

theorem connecting_d (E : Sm) (n m : ℕ) (i : Fin d) (x : K[E].X n) :
    L[E].d n m (connecting F E n i x) =
      connecting F E m i (K[E].d n m x) := by
  rw [connecting_apply, connecting_apply, ← specialD_d]
  exact ConcreteCategory.congr_hom (((specialToForms F).app E).comm n m) _

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
