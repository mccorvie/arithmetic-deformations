module

public import Masullo.AppendixA.Relative.Construction.AlgebraQuotient

/-! Extension of the external product laws along a quotient. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
open Masullo.ADII.Scholze.RelFrame.Precision (gen gen_smul map_gen gen_induction)
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

variable {A B : CommRingCat.{0}} (π : A →+* B)
local notation "E" => ModuleCat.extendScalars π
local notation "U" => ModuleCat.restrictScalars π
local notation "L" => CategoryTheory.Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "D" => totalDerivedExtensionScalars π
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)

variable (X : ChainAlgebra A)


private theorem gen_heq {I : FintypeCat.{0}} {p q : ℤ} (h : p = q)
    {x : (X.level I).X p} {y : (X.level I).X q} (e : HEq x y) :
    HEq (gen π ((X.level I).X p) x) (gen π ((X.level I).X q) y) := by
  subst q
  rw [eq_of_heq e]

theorem rename_gen (hs : Function.Surjective π) (hx : ComputesLevels π X)
    {I J : FintypeCat.{0}} (u : I ↪ J) (n : ℤ) (x : (X.level I).X n) :
    ((external π X hs hx).rename u).f n (gen π _ x) =
      gen π _ ((X.rename u).f n x) := map_gen π ((X.rename u).f n) x

theorem differential_gen (hs : Function.Surjective π) (hx : ComputesLevels π X)
    (I : FintypeCat.{0}) (n m : ℤ) (x : (X.level I).X n) :
    ((external π X hs hx).level I).d n m (gen π _ x) =
      gen π _ ((X.level I).d n m x) := map_gen π ((X.level I).d n m) x

theorem degree_gen (hs : Function.Surjective π) (hx : ComputesLevels π X)
    (I : FintypeCat.{0}) {n m : ℤ} (h : n = m) (x : (X.level I).X n) :
    (((external π X hs hx).level I).XIsoOfEq h).hom (gen π _ x) =
      gen π _ (((X.level I).XIsoOfEq h).hom x) := by subst m; rfl

theorem external_unit (hs : Function.Surjective π) (hx : ComputesLevels π X) :
    (external π X hs hx).unit = gen π _ X.unit := rfl

theorem external_laws (hs : Function.Surjective π) (hx : ComputesLevels π X) :
    (external π X hs hx).Laws where
  unit_closed := by
    rw [external_unit]
    erw [differential_gen, X.laws.unit_closed, map_zero]
    rfl
  natural := by
    intro I J K T u v p q x y
    obtain ⟨x,rfl⟩ := gen_surj π hs ((X.level I).X p) x
    obtain ⟨y,rfl⟩ := gen_surj π hs ((X.level J).X q) y
    erw [external_mul, rename_gen, rename_gen, rename_gen, external_mul, X.laws.natural]
  left_unit := by
    intro I p x
    obtain ⟨x,rfl⟩ := gen_surj π hs ((X.level I).X p) x
    erw [external_unit, external_mul, rename_gen]
    exact gen_heq π X (zero_add p) (X.laws.left_unit I p x)
  right_unit := by
    intro I p x
    obtain ⟨x,rfl⟩ := gen_surj π hs ((X.level I).X p) x
    erw [external_unit, external_mul, rename_gen]
    exact gen_heq π X (add_zero p) (X.laws.right_unit I p x)
  assoc := by
    intro I J K p q r x y z
    obtain ⟨x,rfl⟩ := gen_surj π hs ((X.level I).X p) x
    obtain ⟨y,rfl⟩ := gen_surj π hs ((X.level J).X q) y
    obtain ⟨z,rfl⟩ := gen_surj π hs ((X.level K).X r) z
    erw [external_mul, external_mul, rename_gen, external_mul, external_mul]
    exact gen_heq π X (add_assoc p q r) (X.laws.assoc I J K p q r x y z)
  comm := by
    intro I J p q x y
    obtain ⟨x,rfl⟩ := gen_surj π hs ((X.level I).X p) x
    obtain ⟨y,rfl⟩ := gen_surj π hs ((X.level J).X q) y
    erw [external_mul, rename_gen, external_mul, ← map_zsmul]
    exact gen_heq π X (add_comm p q) (X.laws.comm I J p q x y)
  leibniz := by
    intro I J p q x y
    obtain ⟨x,rfl⟩ := gen_surj π hs ((X.level I).X p) x
    obtain ⟨y,rfl⟩ := gen_surj π hs ((X.level J).X q) y
    erw [external_mul, differential_gen, differential_gen, differential_gen, external_mul,
      external_mul, degree_gen, degree_gen, X.laws.leibniz, map_add, map_zsmul]
    rfl

/-- Degreewise scalar extension as a strict chain algebra for a surjective
coefficient map whose positive levels compute derived base change. -/
@[expose] def algebra (hs : Function.Surjective π) (hx : ComputesLevels π X) :
    ChainAlgebra B := ⟨external π X hs hx, external_laws π X hs hx⟩

/-- The extension unit respects all operations, including the external
product on different indexing sets. -/
theorem preserves_algebra (hs : Function.Surjective π) (hx : ComputesLevels π X) :
    PreservesAlgebra π X (algebra π X hs hx) (fun I n => gen π ((X.level I).X n)) := by
  exact ⟨fun I n => gen_smul π _, differential_gen π X hs hx, rename_gen π X hs hx,
    rfl, fun I J p q x y => (external_mul π X hs hx I J p q x y).symm⟩

/-- Functoriality of the quotient algebra on a diagram. -/
@[expose] def quotientAlgebra {C : Type*} [Category* C] (G : C ⥤ ChainAlgebra A)
    (hs : Function.Surjective π) (hg : ∀ c, ComputesLevels π (G.obj c)) :
    C ⥤ ChainAlgebra B where
  obj c := algebra π (G.obj c) hs (hg c)
  map {c c'} f := {
    app := fun I => (L).map ((G.map f).app I)
    natural := fun u => by
      exact (Functor.map_comp (L) _ _).symm.trans
        ((congrArg (L).map ((G.map f).natural u)).trans (Functor.map_comp (L) _ _))
    unit := (map_gen π (((G.map f).app emptyI).f 0) (G.obj c).unit).trans
      (congrArg (gen π _) (G.map f).unit)
    mul := fun I J p q x y => by
      obtain ⟨x,rfl⟩ := gen_surj π hs (((G.obj c).level I).X p) x
      obtain ⟨y,rfl⟩ := gen_surj π hs (((G.obj c).level J).X q) y
      change (E).map (((G.map f).app sumI(I,J)).f _) ((external π (G.obj c) hs (hg c)).mul _ _ _ _ _ _) =
        (external π (G.obj c') hs (hg c')).mul I J p q
          ((E).map (((G.map f).app I).f p) _) ((E).map (((G.map f).app J).f q) _)
      rw [external_mul, map_gen, map_gen, map_gen, external_mul, (G.map f).mul] }
  map_id c := by
    apply ChainAlgebra.Hom.ext
    funext I
    dsimp
    rw [G.map_id]
    exact (L).map_id _
  map_comp f g := by
    apply ChainAlgebra.Hom.ext
    funext I
    dsimp
    rw [G.map_comp]
    exact (L).map_comp _ _

end Masullo.ADI.Scholze.Construction
