module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Algebra.Homology.MapTotalComplex
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–947).
Reduction along the completed base augmentation on the first-quadrant
additive complex and its pullbacks. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open AlgebraicTopology HomologicalComplex₂
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
local notation "upN" => ComplexShape.up ℕ
local notation "base" => ModuleCat.extendScalars completedBaseAug
local notation "red" => Functor.mapHomologicalComplex base upN
attribute [local instance] ToricPresentation.affineTensorSigns

section Total

private theorem base_additive : (ModuleCat.extendScalars.{0,0,0} completedBaseAug).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{0} completedBaseAug).left_adjoint_additive

attribute [local instance] base_additive

-- The coproduct comparison goes from the total of the reduced bicomplex
-- to the reduction of the total. Scalar extension is a left adjoint.
private def totalComparison :
    (red).mapHomologicalComplex upN ⋙ totalFunctor (ModuleCat.{0} ℤ) upN upN upN ≅
      totalFunctor (ModuleCat.{0} Sh) upN upN upN ⋙ red :=
  NatIso.ofComponents (fun B => TotalMap.totalIso (c₁₂ := upN) base B)
    (fun {B _} f => TotalMap.totalMap_naturality (c₁₂ := upN) base B f)

/-- Paper: Theorem 7.3.1, p. 16. Reduction of the first-quadrant simple
complex is naturally isomorphic to totalizing the termwise reduction.
The horizontal differential is the alternating sum of cofaces and the
vertical differential has the sign `(-1)^p` in column `p`. -/
def additiveTotalReductionIso :
    additiveTotal Sh ⋙ red ≅
      (Functor.whiskeringRight SimplexCategory _ _).obj red ⋙ additiveTotal ℤ :=
  Functor.isoWhiskerLeft (alternatingCofaceMapComplex _) totalComparison.symm ≪≫
    Functor.isoWhiskerRight
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso red)
      (totalFunctor _ upN upN upN)

/-- The naturality square written with the two simple complex maps. -/
theorem additiveTotalReductionIso_naturality
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ} (f : D ⟶ E) :
    (red).map ((additiveTotal Sh).map f) ≫ (additiveTotalReductionIso.app E).hom =
      (additiveTotalReductionIso.app D).hom ≫
        (additiveTotal ℤ).map (Functor.whiskerRight f red) :=
  additiveTotalReductionIso.hom.naturality f

variable (D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ)

/-- On each summand the inverse comparison is scalar extension of
the corresponding inclusion, with no change of bidegree. -/
theorem ι_additiveTotalReductionIso_inv (p q n : ℕ) (hpq : p + q = n) :
    (additiveBicomplex (D ⋙ red)).ιTotal upN p q n hpq ≫
      (additiveTotalReductionIso.app D).inv.f n =
        (base).map ((additiveBicomplex D).ιTotal upN p q n hpq) := by
  let e : TotalMap.mapBicomplex base (additiveBicomplex D) ≅ additiveBicomplex (D ⋙ red) :=
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso red).app D
  change _ ≫ (total.map e.inv upN ≫ TotalMap.totalMap base (additiveBicomplex D)).f n = _
  rw [HomologicalComplex.comp_f, ← Category.assoc, ιTotal_map]
  have he : (e.inv.f p).f q = 𝟙 _ := rfl
  erw [he, Category.id_comp]
  exact TotalMap.ι_totalMapf (c₁₂ := upN) base (additiveBicomplex D) n p q hpq

/-- Reduction followed by the comparison takes the original inclusion
to the inclusion of the reduced summand. -/
theorem map_ι_additiveTotalReductionIso_hom (p q n : ℕ) (hpq : p + q = n) :
    (base).map ((additiveBicomplex D).ιTotal upN p q n hpq) ≫
      (additiveTotalReductionIso.app D).hom.f n =
        (additiveBicomplex (D ⋙ red)).ιTotal upN p q n hpq := by
  apply (HomologicalComplex.Hom.isoApp (additiveTotalReductionIso.app D) n).eq_comp_inv.mp
  exact (ι_additiveTotalReductionIso_inv D p q n hpq).symm

/-- After reducing the differential out of bidegree `(p,q)`, the coface
term has sign one and the coefficient differential still has sign `(-1)^p`. -/
theorem additiveTotalReductionIso_d (p q : ℕ) :
    (base).map ((additiveBicomplex D).ιTotal upN p q (p+q) rfl ≫
      ((additiveTotal Sh).obj D).d (p+q) (p+q+1)) ≫
      (additiveTotalReductionIso.app D).hom.f (p+q+1) =
    ((additiveBicomplex (D ⋙ red)).d p (p+1)).f q ≫
        (additiveBicomplex (D ⋙ red)).ιTotal upN (p+1) q (p+q+1) (Nat.add_right_comm p 1 q) +
      (-1 : ℤˣ) ^ p • (((additiveBicomplex (D ⋙ red)).X p).d q (q+1) ≫
        (additiveBicomplex (D ⋙ red)).ιTotal upN p (q+1) (p+q+1) (Nat.add_assoc p q 1).symm) := by
  let B := additiveBicomplex (D ⋙ red)
  erw [Functor.map_comp, Category.assoc,
    ← (additiveTotalReductionIso.app D).hom.comm (p+q) (p+q+1),
    ← Category.assoc, map_ι_additiveTotalReductionIso_hom]
  change B.ιTotal upN p q (p+q) rfl ≫ (B.total upN).d (p+q) (p+q+1) = _
  rw [total_d, Preadditive.comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q _ (Nat.add_right_comm p 1 q),
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) _ (Nat.add_assoc p q 1).symm]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ p) • _ = _
  rw [one_smul]

end Total

section Augmentation

variable {D : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ}
    {K : CochainComplex (ModuleCat.{0} Sh) ℕ}

/-- Paper: Theorem 7.3.1, p. 16. Reducing the edge map of an augmented
diagram gives the edge map of the reduced diagram. -/
theorem additiveTotalReductionIso_augmentation (a : (Functor.const SimplexCategory).obj K ⟶ D) :
    (red).map (totalAugmentation a) ≫ (additiveTotalReductionIso.app D).hom =
      totalAugmentation ((Functor.constComp SimplexCategory K red).inv ≫
        Functor.whiskerRight a red) := by
  apply HomologicalComplex.hom_ext
  intro q
  have ha : ((Functor.constComp SimplexCategory K red).inv ≫
      Functor.whiskerRight a red).app ⦋0⦌ = (red).map (a.app ⦋0⦌) :=
    Category.id_comp _
  rw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    totalAugmentation_f, totalAugmentation_f, ha]
  erw [Functor.map_comp, Category.assoc]
  exact congrArg ((base).map ((a.app ⦋0⦌).f q) ≫ ·)
    (map_ι_additiveTotalReductionIso_hom D 0 q q (Nat.zero_add q))

private theorem reduce_totalAugmentation_comp
    {E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D)
    (b : (Functor.const SimplexCategory).obj ((red).obj K) ⟶ E) (g : D ⋙ red ⟶ E)
    (he : ∀ i, (red).map (a.app i) ≫ g.app i = b.app i) :
    (red).map (totalAugmentation a) ≫
        (additiveTotalReductionIso.app D).hom ≫ (additiveTotal ℤ).map g =
      totalAugmentation b := by
  let c := (Functor.constComp SimplexCategory K red).inv ≫ Functor.whiskerRight a red
  have hc : c ≫ g = (Functor.const SimplexCategory).map (𝟙 ((red).obj K)) ≫ b := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    refine NatTrans.ext (funext fun i => ?_)
    have hi : c.app i = (red).map (a.app i) := Category.id_comp _
    rw [NatTrans.comp_app, hi]
    exact he i
  erw [← Category.assoc, additiveTotalReductionIso_augmentation a]
  exact (totalAugmentation_naturality c b (𝟙 _) g hc).trans (Category.id_comp _)

end Augmentation

section Families

attribute [local instance] cochainProducts reducedFamilies_isIso

variable (U : SimplicialObject (FormalCoproduct.{0} Aff))

/-- Paper: Theorem 7.3.1, p. 16. Reduce the total and then use the
canonical product comparison at every level of the simplicial family. -/
def additiveSectionsReductionIso :
    (red).obj (additiveSections cochains U) ≅ additiveSections reduced U :=
  additiveTotalReductionIso.app (U.rightOp ⋙ onFamilies cochains) ≪≫
    (additiveTotal ℤ).mapIso
      (Functor.isoWhiskerLeft U.rightOp (asIso (onFamiliesComparison cochains red)))

/-- The forward map uses the actual projections after scalar extension. -/
theorem additiveSectionsReductionIso_hom :
    (additiveSectionsReductionIso U).hom =
      (additiveTotalReductionIso.app (U.rightOp ⋙ onFamilies cochains)).hom ≫
        (additiveTotal ℤ).map
          (Functor.whiskerLeft U.rightOp (onFamiliesComparison cochains red)) := by
  rfl

/-- In bidegree `(p,q)`, restrict the comparison on sections to the
degree-`q` component of the product comparison at simplicial level `p`. -/
theorem map_ι_additiveSectionsReductionIso_hom (p q n : ℕ) (hpq : p + q = n) :
    (base).map ((additiveBicomplex (U.rightOp ⋙ onFamilies cochains)).ιTotal upN p q n hpq) ≫
      (additiveSectionsReductionIso U).hom.f n =
        ((onFamiliesComparison cochains red).app (U.rightOp.obj ⦋p⦌)).f q ≫
          (additiveBicomplex (U.rightOp ⋙ onFamilies reduced)).ιTotal upN p q n hpq := by
  rw [additiveSectionsReductionIso_hom, HomologicalComplex.comp_f]
  erw [← Category.assoc,
    map_ι_additiveTotalReductionIso_hom (U.rightOp ⋙ onFamilies cochains) p q n hpq]
  let g := Functor.whiskerLeft U.rightOp (onFamiliesComparison cochains red)
  exact ιTotal_map _ _ ((alternatingCofaceMapComplex _).map g) upN p q n hpq

variable {U} {V : SimplicialObject (FormalCoproduct.{0} Aff)}

private theorem comparison_pullback (g : U ⟶ V) :
    Functor.whiskerRight (Functor.whiskerRight g.rightOp (onFamilies cochains)) red ≫
        Functor.whiskerLeft U.rightOp (onFamiliesComparison cochains red) =
      Functor.whiskerLeft V.rightOp (onFamiliesComparison cochains red) ≫
        Functor.whiskerRight g.rightOp (onFamilies reduced) := by
  refine NatTrans.ext (funext fun a => ?_)
  exact (onFamiliesComparison cochains red).naturality (g.rightOp.app a)

/-- Paper: Theorem 7.3.1, p. 16. The comparison intertwines pullback
for every simplicial family map, without a hypercover hypothesis. -/
theorem additiveSectionsReductionIso_naturality (g : U ⟶ V) :
    (red).map (additivePullback cochains g) ≫ (additiveSectionsReductionIso U).hom =
      (additiveSectionsReductionIso V).hom ≫ additivePullback reduced g := by
  have hf := additiveTotalReductionIso_naturality
    (Functor.whiskerRight g.rightOp (onFamilies cochains))
  erw [additiveSectionsReductionIso_hom, additiveSectionsReductionIso_hom,
    ← Category.assoc, hf, Category.assoc, Category.assoc, ← Functor.map_comp,
    comparison_pullback, Functor.map_comp]
  rfl

/-- Paper: Theorem 7.3.1, p. 16. The reduction isomorphism carries
the given affine augmentation to that for the reduced coefficients. -/
theorem additiveSectionsReductionIso_augmentation (A : Sm)
    (W : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    (red).map (totalAugmentation (augmentFamilies cochains A W)) ≫
      (additiveSectionsReductionIso W.U).hom = totalAugmentation (augmentFamilies reduced A W) := by
  rw [additiveSectionsReductionIso_hom]
  exact reduce_totalAugmentation_comp (augmentFamilies cochains A W) (augmentFamilies reduced A W)
    (Functor.whiskerLeft W.U.rightOp (onFamiliesComparison cochains red)) (reduce_augmentation A W)

end Families

end Masullo.ADII.Descent
