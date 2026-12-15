module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Identity.Acyclic
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.QCAffineSections

/-!
# The sheaf of functions for the identity of an affine scheme

ADII v1, Theorem 9.3.1, p. 26. On the affine étale basis we identify
restriction of the quasi-coherent sheaf of the free module of rank one
with the coordinate rings, including their restriction maps.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent
open scoped TensorProduct

attribute [local instance] relHasSheafCompose
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "Mod₀" R:arg => (ModuleCat R : Type 1)
local notation "forg" R:arg => forget₂ (Mod₀ R) Ab₀
variable (R : Type) [CommRing R]
local notation "A" => CommRingCat.of R
local notation "X" => Spec A
local notation "C" => Scheme.AffineEtale X
local notation "ι" => Scheme.AffineEtale.Spec X
local notation "M" => ModuleCat.of A R
local notation "Q" => qcEtaleSheaf M
local notation "ρ" => relStructure (𝟙 X)

/-- The coordinate rings of affine étale charts over the identity of
`Spec R`, with their actual structure maps and pullbacks. -/
@[expose] def identityChartFunctions : Cᵒᵖ ⥤ Mod₀ R where
  obj U := ModuleCat.of R (relChartRing (𝟙 X) U.unop)
  map g := ModuleCat.ofHom (relChartMap (𝟙 X) g.unop).hom.toLinearMap

section Comparison

private theorem spec_relStructure (V : C) : Spec.map (ρ V) = V.hom :=
  (Scheme.Spec.map_preimage (V.hom ≫ 𝟙 X)).trans (Category.comp_id _)

/-- Every affine étale chart for the identity has an étale structure map. -/
theorem identity_relStructure_etale (V : C) : (ρ V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [spec_relStructure]
  exact V.prop

private def specChartIso (V : C) :
    qcEtaleSpec (identity_relStructure_etale R V) ≅ (ι).obj V :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = Spec.map (ρ V)
    rw [Category.id_comp, spec_relStructure])

private theorem specChartIso_naturality {V W : C} (g : V ⟶ W) :
    qcEtaleSpecMap (identity_relStructure_etale R W) (identity_relStructure_etale R V)
        g.left.unop (relStructure_comp (𝟙 X) g) ≫ (specChartIso R W).hom =
      (specChartIso R V).hom ≫ (ι).map g := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id (Scheme.Spec.map g.left)).trans (Category.id_comp _).symm

private def tensorUnit (V : C) :
    letI := (ρ V).hom.toAlgebra
    (forg R).obj ((identityChartFunctions R).obj (op V)) ≅ AddCommGrpCat.of (V.left.unop ⊗[A] M) :=
  letI := (ρ V).hom.toAlgebra
  (TensorProduct.rid A V.left.unop).symm.toAddEquiv.toAddCommGrpIso

private theorem tensorUnit_naturality {V W : C} (g : V ⟶ W) :
    (identityChartFunctions R ⋙ forg R).map g.op ≫ (tensorUnit R V).hom =
      (tensorUnit R W).hom ≫ qcEtaleTensorMap M g.left.unop (relStructure_comp (𝟙 X) g) := by
  apply AddCommGrpCat.hom_ext
  exact AddMonoidHom.ext fun _ => rfl

private def chartToQC (V : C) :
    (identityChartFunctions R ⋙ forg R).obj (op V) ≅ (Q).obj.obj (op ((ι).obj V)) :=
  tensorUnit R V ≪≫ (qcEtaleSectionsIso M (identity_relStructure_etale R V)).symm ≪≫
    ((Q).obj.mapIso (specChartIso R V).op).symm

private theorem pasteRestriction {D : Type*} [Category* D] (S : Dᵒᵖ ⥤ Ab₀)
    {v w x y : D} {g : x ⟶ y} {f : v ⟶ w} {i : x ≅ v} {j : y ≅ w}
    (h : g ≫ j.hom = i.hom ≫ f) {V W L N : Ab₀}
    {p : W ⟶ V} {a : V ⟶ L} {b : W ⟶ N} {t : N ⟶ L}
    (u : p ≫ a = b ≫ t) {c : L ⟶ S.obj (op x)} {d : N ⟶ S.obj (op y)}
    (k : d ≫ S.map g.op = t ≫ c) :
    p ≫ a ≫ c ≫ S.map i.inv.op = (b ≫ d ≫ S.map j.inv.op) ≫ S.map f.op := by
  have h' : f ≫ j.inv = i.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, u, Category.assoc, ← Category.assoc t, ← k,
    Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, h']

private theorem chartToQC_naturality {V W : C} (g : V ⟶ W) :
    (identityChartFunctions R ⋙ forg R).map g.op ≫ (chartToQC R V).hom =
      (chartToQC R W).hom ≫ (Q).obj.map ((ι).map g).op := by
  exact pasteRestriction (Q).obj (specChartIso_naturality R g)
    (tensorUnit_naturality R g)
    (qcEtaleSectionsIso_inv_naturality M (identity_relStructure_etale R W)
      (identity_relStructure_etale R V) g.left.unop (relStructure_comp (𝟙 X) g))

/-- The chart comparison sends a function `b` to the section associated with
`b ⊗ 1` and commutes with all chart maps. -/
def identityChartFunctionsIso :
    identityChartFunctions R ⋙ forg R ≅ (ι).op ⋙ (Q).obj :=
  NatIso.ofComponents (fun U => chartToQC R U.unop)
    (fun g => chartToQC_naturality R g.unop)

end Comparison

/-- The coordinate modules satisfy the sheaf condition on the affine étale site. -/
theorem identityChartFunctions_isSheaf :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology X) (identityChartFunctions R) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ (identityChartFunctions R) (forg R) ?_
  apply (Presheaf.isSheaf_of_iso_iff (identityChartFunctionsIso R)).mpr
  exact ((Scheme.AffineEtale.sheafEquiv X Ab₀).inverse.obj Q).property

/-- The sheaf of `R`-modules on the small étale site associated to the coordinate rings. -/
def identityFunctionsSheaf : Sheaf (X).smallEtaleTopology (Mod₀ R) :=
  (Scheme.AffineEtale.sheafEquiv X (Mod₀ R)).functor.obj
    ⟨_, identityChartFunctions_isSheaf R⟩

/-- Restriction to the affine basis recovers the coordinate modules naturally. -/
def identityFunctionsRestriction :
    (relRestrictCharts X R).obj (identityFunctionsSheaf R) ≅ identityChartFunctions R :=
  (sheafToPresheaf (Scheme.AffineEtale.topology X) (Mod₀ R)).mapIso
    ((Scheme.AffineEtale.sheafEquiv X (Mod₀ R)).unitIso.symm.app
      ⟨_, identityChartFunctions_isSheaf R⟩)

/-- As an abelian sheaf this is the quasi-coherent sheaf associated to `R`. -/
def identityFunctionsForgetIso :
    (sheafCompose (X).smallEtaleTopology (forg R)).obj (identityFunctionsSheaf R) ≅ Q :=
  let K := (Scheme.AffineEtale.sheafEquiv X Ab₀).inverse
  let L := sheafToPresheaf (Scheme.AffineEtale.topology X) Ab₀
  (K ⋙ L).preimageIso ((Functor.isoWhiskerRight (identityFunctionsRestriction R) (forg R)) ≪≫
    identityChartFunctionsIso R)

/-- Evaluation on the identity chart gives the base ring with its own scalar action. -/
def identityFunctionsSections :
    (identityFunctionsSheaf R).obj.obj (op (Scheme.Etale.mk (𝟙 X))) ≅ ModuleCat.of R R :=
  let U : C := Scheme.AffineEtale.mk (𝟙 X)
  let G := forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (Mod₀ R)
  (identityFunctionsRestriction R).app (op U) ≪≫ G.mapIso (relChartRing_witness (R := R)).some

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Evaluation of any injective resolution of
the function sheaf on any affine étale object has vanishing positive homology.
This uses the small étale site and the original `R`-module coefficients. -/
theorem identityFunctions_isZero (I : InjectiveResolution (identityFunctionsSheaf R))
    (T : (X).Etale) [IsAffine T.left] (n : ℕ) (hn : 0 < n) :
    IsZero (((((sheafSections (X).smallEtaleTopology (Mod₀ R)).obj (op T)).mapHomologicalComplex
      (.up ℕ)).obj I.cocomplex).homology n) := by
  let e := relModuleResolutionHomologyIso I T n ≪≫
    ((Sheaf.cohomologyPresheafFunctor.{0} (X).smallEtaleTopology n) ⋙
      (evaluation _ _).obj (op T)).mapIso (identityFunctionsForgetIso R)
  have h := (isZero_qcEtaleSheaf_H' M T n hn).of_iso e
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp h)

end Masullo.ADII.Scholze
