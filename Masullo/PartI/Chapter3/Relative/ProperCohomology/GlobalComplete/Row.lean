module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestExact
import Masullo.GeneralBases.Sec5
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26, via §7.3. An individual row of
the augmentation may be tested in complexes of abelian groups. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite Masullo.ADII.Descent
open HomologicalComplex₂ Preadditive AlgebraicTopology
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

local notation "upN" => ComplexShape.up ℕ
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "single" => CochainComplex.single₀ ModZ
local notation "row" => Functor.mapHomologicalComplex single upN

private def includeRow (L : CochainComplex ModZ ℕ) : L ⟶ total ((row).obj L) upN :=
  CochainComplex.ofHom (fun p => ιTotal ((row).obj L) upN p 0 p rfl) (fun p => by
    let B : HomologicalComplex₂ ModZ upN upN := (row).obj L
    have hd : (B.X p).d 0 1 = 0 := HomologicalComplex.single_obj_d upN 0 (L.X p) 0 1
    symm
    change B.ιTotal upN p 0 p rfl ≫ (B.total upN).d p (p+1) = _
    rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
      B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) 0 (p+1) rfl,
      B.d₂_eq upN p (show (upN).Rel 0 1 from rfl) (p+1) rfl,
      hd, zero_comp, smul_zero, add_zero]
    exact (one_smul ℤˣ _).trans
      (congrArg (· ≫ _) (CochainComplex.single₀_map_f_zero (L.d p (p+1)))))

variable {B : Type} [CommRing B]
local notation "ModB" => (ModuleCat B : Type 1)
local notation "res" => ModuleCat.restrictScalars (algebraMap ℤ B)
local notation "atDeg(" q ")" => HomologicalComplex.eval ModB upN q ⋙ res ⋙ single

/-- Place just the underlying abelian groups of row `q` in degree zero. -/
@[expose] def singleAugmentation
    {K : CochainComplex ModB ℕ} {D : SimplexCategory ⥤ CochainComplex ModB ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D) (q : ℕ) :
    (Functor.const SimplexCategory).obj ((atDeg(q)).obj K) ⟶ D ⋙ atDeg(q) where
  app i := (atDeg(q)).map (a.app i)
  naturality i j f := by
    have h : a.app i ≫ D.map f = a.app j := (a.naturality f).symm.trans (Category.id_comp _)
    exact (Category.id_comp _).trans
      ((congrArg (atDeg(q)).map h.symm).trans ((atDeg(q)).map_comp _ _))

/-- Exactness of a coefficient row follows by totalizing its abelian
groups placed in degree zero. The comparison preserves the augmentation
itself, including its degree-zero map. -/
theorem quasiIso_row_of_total_single
    {K : CochainComplex ModB ℕ} {D : SimplexCategory ⥤ CochainComplex ModB ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D) (q : ℕ)
    (ha : QuasiIso (totalAugmentation (singleAugmentation a q))) :
    QuasiIso (rowAugmentation a q) := by
  let L := ((res).mapHomologicalComplex upN).obj ((additiveBicomplex D).flip.X q)
  let C := additiveBicomplex (D ⋙ atDeg(q))
  let u : (row).obj L ≅ C :=
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (atDeg(q))).app D
  let e := includeRow L ≫ total.map u.hom upN
  have he (p : ℕ) : e.f p = (u.hom.f p).f 0 ≫ C.ιTotal upN p 0 p rfl :=
    ιTotal_map _ _ u.hom upN p 0 p rfl
  have : QuasiIso e := AffineCris.quasiIso_of_rowEdge L u.hom (fun _ => by infer_instance) e he
  let j := (HomologicalComplex.singleMapHomologicalComplex (res) upN 0).app (K.X q)
  let g := ((res).mapHomologicalComplex upN).map (rowAugmentation a q)
  have h : j.inv ≫ g ≫ e = totalAugmentation (singleAugmentation a q) := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, he, totalAugmentation_f,
      Functor.mapHomologicalComplex_map_f, rowAugmentation_f_zero]
    change 𝟙 _ ≫ (res).map ((a.app ⦋0⦌).f q) ≫ 𝟙 _ ≫ _ =
      (res).map ((a.app ⦋0⦌).f q) ≫ _
    erw [Category.id_comp, Category.id_comp]
  have h' : QuasiIso (j.inv ≫ g ≫ e) := h.symm ▸ ha
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (res)).mp
    ((quasiIso_iff_comp_right g e).mp ((quasiIso_iff_comp_left j.inv (g ≫ e)).mp h'))

end Masullo.ADII.Scholze.Projectivity
