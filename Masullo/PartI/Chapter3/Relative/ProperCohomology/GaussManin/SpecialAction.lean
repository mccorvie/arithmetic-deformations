module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Specialization
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators

/-! Reduce the normalized Taylor operators on the whole chart complex.
The quotient operators are chain maps, before applying any resolutions. -/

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
local notation "u[" E "]" => (NatTrans.app (RelativeTotal.inclusion R) (Functor.obj (specialModules F) E))
local notation "p[" E "]" => (NatTrans.app (reduction F) E)


theorem reduction_onto (E : Sm) (n : ℕ) (x : K[E].X n) : ∃ z : T[E].X n, p[E].f n z = x := by
  obtain ⟨y, hy⟩ := reduceCochains_surjective F E n x
  let a := HomologicalComplex.Hom.isoApp ((modelIso F).app E) n
  obtain ⟨z, hz⟩ := a.toLinearEquiv.surjective y
  exact ⟨z, (congrArg (((reduceCochains F).app E).f n) hz).trans hy⟩

private theorem inc_injective (E : Sm) (n : ℕ) : Function.Injective (u[E].f n) :=
  fun x y h => Subtype.ext ((RelativeTotal.inclusion_val _ n x).symm.trans
    (h.trans (RelativeTotal.inclusion_val _ n y)))

private theorem stays (E : Sm) (n : ℕ) (i : Fin d) (x : K[E].X n) :
    ∃ y : K[E].X n, u[E].f n y = derivative F n E i (u[E].f n x) := by
  obtain ⟨z, rfl⟩ := reduction_onto F E n x
  exact ⟨_, reduction_D F n E i z⟩

/-- The derivative on the normalized special fibre. -/
def specialD (E : Sm) (n : ℕ) (i : Fin d) : K[E].X n →+ K[E].X n where
  toFun x := (stays F E n i x).choose
  map_zero' := by
    apply inc_injective F E n
    erw [(stays F E n i 0).choose_spec, map_zero, map_zero]
    rfl
  map_add' x y := by
    apply inc_injective F E n
    erw [(stays F E n i _).choose_spec, map_add, map_add, map_add,
      (stays F E n i x).choose_spec, (stays F E n i y).choose_spec]
    rfl

theorem specialD_apply (E : Sm) (n : ℕ) (i : Fin d) (x : K[E].X n) :
    u[E].f n (specialD F E n i x) = derivative F n E i (u[E].f n x) :=
  (stays F E n i x).choose_spec

theorem specialD_reduce (E : Sm) (n : ℕ) (i : Fin d) (x : T[E].X n) :
    specialD F E n i (p[E].f n x) =
      p[E].f n (((normalizedConnection F E).term n).D i x) :=
  inc_injective F E n ((specialD_apply F E n i _).trans (reduction_D F n E i x).symm)

theorem specialD_d (E : Sm) (n : ℕ) (i : Fin d) (m : ℕ) (x : K[E].X n) :
    K[E].d n m (specialD F E n i x) = specialD F E m i (K[E].d n m x) := by
  obtain ⟨z, rfl⟩ := reduction_onto F E n x
  have h (y : T[E].X n) : K[E].d n m (p[E].f n y) = p[E].f m (T[E].d n m y) :=
    (ConcreteCategory.congr_hom (p[E].comm n m) y)
  rw [specialD_reduce, h, h, specialD_reduce, (normalizedConnection F E).comm_d n m i z]

theorem specialD_natural (n : ℕ) {E E' : Sm} (g : E ⟶ E') (i : Fin d) (x : K[E].X n) :
    let u := ((specialModules F ⋙ normalization R).map g).f n
    u (specialD F E n i x) = specialD F E' n i (u x) := by
  intro u
  obtain ⟨z, rfl⟩ := reduction_onto F E n x
  have h (y : T[E].X n) : u (p[E].f n y) =
      p[E'].f n (((RelativeNerve.normalized F).map g).f n y) :=
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom ((reduction F).naturality g) n) y).symm
  rw [specialD_reduce, h, h, specialD_reduce, normalized_natural]

/-- The absolute lift of an arbitrary normalized special cochain. -/
def specialLift (E : Sm) (n : ℕ) : K[E].X n →+ ⋀[E.obj]^n (KaehlerDifferential ℤ E.obj) :=
  (absolute F n E).comp (u[E].f n).hom.toAddMonoidHom

theorem specialLift_d (E : Sm) (n : ℕ) (x : K[E].X n) :
    deRhamDifferential (A := ℤ) n (specialLift F E n x) =
      specialLift F E (n+1) (K[E].d n (n+1) x) +
        ∑ i, dt F n E i (specialLift F E n (specialD F E n i x)) := by
  refine (absolute_d F n E (u[E].f n x)).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (absolute F (n+1) E)
      (ConcreteCategory.congr_hom (u[E].comm n (n+1)) x)
  · exact Finset.sum_congr rfl fun i _ => congrArg (dt F n E i)
      (congrArg (absolute F n E) (specialD_apply F E n i x).symm)

theorem specialLift_natural (n : ℕ) {E E' : Sm} (g : E ⟶ E') (x : K[E].X n) :
    specialLift F E' n (((specialModules F ⋙ normalization R).map g).f n x) =
      pull n g (specialLift F E n x) := by
  have h := (RelativeTotal.inclusion R).naturality ((specialModules F).map g)
  exact (congrArg (absolute F n E')
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x)).trans
      (absolute_map F n g _)

theorem specialLift_project (E : Sm) (n : ℕ) (x : K[E].X n) :
    project n E (specialLift F E n x) = ((specialToForms F).app E).f n x :=
  project_normalized F n E x

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
