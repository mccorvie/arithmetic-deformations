module

public import Masullo.ArithmeticDeformations.II.Sec7g_SiteTest
import Masullo.ArithmeticDeformations.II.Sec7g_KernelTotal
import Masullo.ArithmeticDeformations.II.Sec7g_TestExact_Imports

/-!
# Descent under quasi-isomorphisms and kernels of epimorphisms

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 947 and 951).
We work with the additive augmentation on an arbitrary family of charts.
Its projections determine the map uniquely. Evaluation and products preserve
short exact sequences and quasi-isomorphisms, so the two comparisons of
total augmentations apply without a covering hypothesis.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SiteTest

open CategoryTheory Limits Opposite HomologicalComplex
universe u
variable {C : Type u} [Category.{0} C] {B : Type} [CommRing B]
local notation "Mod" => (ModuleCat B : Type 1)
local notation "Cx" => CochainComplex Mod ℕ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainProducts

variable {X : C} (T : SiteTest X)

section Augmentation

variable (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ)

/-- On a component, a simplex operator first selects the corresponding
factor of the product and then restricts along its chart map. -/
theorem levels_map_π {a b : SimplexCategory} (θ : a ⟶ b) (i : (T.U.obj (op b)).I) :
    (T.levels K).map θ ≫ Pi.π (fun j => evalAt K ((T.U.obj (op b)).obj j)) i =
      Pi.π (fun j => evalAt K ((T.U.obj (op a)).obj j)) ((T.U.map θ.op).f i) ≫
        restrictAlong K ((T.U.map θ.op).φ i) :=
  Pi.lift_comp_π _ _

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. The augmentation of the product
diagram given by restriction from the base to every chart. -/
def augmentation : (Functor.const SimplexCategory).obj (evalAt K X) ⟶ T.levels K where
  app a := Pi.lift (fun i => restrictAlong K (T.π a i))
  naturality a b θ := by
    refine Pi.hom_ext (f := fun j => evalAt K ((T.U.obj (op b)).obj j)) _ _ fun i => ?_
    erw [Category.id_comp, Pi.lift_comp_π, Category.assoc, levels_map_π, ← Category.assoc,
      Pi.lift_comp_π]
    exact (congrArg (fun k => (sectionDiagram K).map k.op) (T.comm θ i).symm).trans
      ((sectionDiagram K).map_comp _ _)

/-- The augmentation projects to the prescribed restriction on each chart. -/
theorem augmentation_π (p : SimplexCategory) (i : (T.U.obj (op p)).I) :
    (T.augmentation K).app p ≫ Pi.π (fun j => evalAt K ((T.U.obj (op p)).obj j)) i =
      restrictAlong K (T.π p i) :=
  Pi.lift_comp_π _ _

/-- The projection equations in the descent predicate determine the augmentation. -/
theorem eq_augmentation (a : (Functor.const SimplexCategory).obj (evalAt K X) ⟶ T.levels K)
    (ha : ∀ (p : SimplexCategory) (i : (T.U.obj (op p)).I),
      a.app p ≫ Pi.π (fun j => evalAt K ((T.U.obj (op p)).obj j)) i =
        restrictAlong K (T.π p i)) :
    a = T.augmentation K := by
  apply NatTrans.ext
  funext p
  exact Pi.hom_ext (f := fun j => evalAt K ((T.U.obj (op p)).obj j)) _ _ fun i =>
    (ha p i).trans (T.augmentation_π K p i).symm

/-- Descent is equivalent to the canonical total augmentation being a quasi-isomorphism. -/
theorem satisfies_iff :
    T.Satisfies K ↔ QuasiIso (totalAugmentation (T.augmentation K)) := by
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [← T.eq_augmentation K a ha]
  · exact fun h => ⟨T.augmentation K, T.augmentation_π K, h⟩

end Augmentation

variable {K L : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ}

section Naturality

/-- Evaluate a cochain map of presheaves on a chart. -/
@[expose] def evalMap (f : K ⟶ L) (Y : C) : evalAt K Y ⟶ evalAt L Y :=
  (((evaluation Cᵒᵖ Mod).obj (op Y)).mapHomologicalComplex upN).map f

/-- A change of coefficients acts on the products of chart sections. -/
def levelsMap (f : K ⟶ L) : T.levels K ⟶ T.levels L :=
  let α : sectionDiagram K ⟶ sectionDiagram L :=
    { app := fun Y => evalMap f Y.unop
      naturality := fun _ _ g => HomologicalComplex.hom_ext _ _ fun n =>
        (f.f n).naturality g }
  Functor.whiskerLeft T.U.rightOp ((FormalCoproduct.evalOp C Cx).map α)

/-- At each simplex the coefficient map is the product of the evaluated maps. -/
theorem levelsMap_app (f : K ⟶ L) (p : SimplexCategory) :
    (T.levelsMap f).app p =
      Limits.Pi.map (fun j => evalMap f ((T.U.obj (op p)).obj j)) := by rfl

/-- Projection of the map on sections to a single chart. -/
theorem levelsMap_app_π (f : K ⟶ L) (p : SimplexCategory) (i : (T.U.obj (op p)).I) :
    (T.levelsMap f).app p ≫ Pi.π (fun j => evalAt L ((T.U.obj (op p)).obj j)) i =
      Pi.π (fun j => evalAt K ((T.U.obj (op p)).obj j)) i ≫
        evalMap f ((T.U.obj (op p)).obj i) :=
  Pi.map_π (fun j => evalMap f ((T.U.obj (op p)).obj j)) i

/-- The augmentations commute with every cochain map of presheaves. -/
theorem augmentation_naturality (f : K ⟶ L) :
    T.augmentation K ≫ T.levelsMap f =
      (Functor.const SimplexCategory).map (evalMap f X) ≫ T.augmentation L := by
  apply NatTrans.ext
  funext p
  refine Pi.hom_ext (f := fun j => evalAt L ((T.U.obj (op p)).obj j)) _ _ fun i => ?_
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, levelsMap_app_π,
    ← Category.assoc, augmentation_π, Category.assoc, augmentation_π]
  exact HomologicalComplex.hom_ext _ _ fun n => (f.f n).naturality (T.π p i).op

end Naturality

section Products

-- Evaluation computes both products and finite colimits degreewise.
-- For modules, the discrete limit preserves finite colimits by AB4*.
private theorem exactProducts (I : Type) :
    HasExactLimitsOfShape (Discrete I) Cx where
  preservesFiniteColimits := by
    constructor
    intro J _ _
    refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => ?_
    exact preservesColimitsOfShape_of_natIso
      (preservesLimitNatIso (J := Discrete I) (eval Mod upN n)).symm

-- Passing to the discrete diagram makes the product maps literally the
-- maps induced by the limit functor.
private theorem shortExact_piMap {I : Type} (S : I → ShortComplex Cx)
    (h : ∀ j, (S j).ShortExact) :
    ∃ w : Limits.Pi.map (fun j => (S j).f) ≫ Limits.Pi.map (fun j => (S j).g) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let s : ShortComplex (Discrete I ⥤ Cx) :=
    { X₁ := Discrete.functor fun j => (S j).X₁
      X₂ := Discrete.functor fun j => (S j).X₂
      X₃ := Discrete.functor fun j => (S j).X₃
      f := Discrete.natTrans fun j => (S j.as).f
      g := Discrete.natTrans fun j => (S j.as).g
      zero := NatTrans.ext (funext fun j => (S j.as).zero) }
  have hm : ∀ j, Mono (s.f.app j) := fun j => (h j.as).mono_f
  have he : ∀ j, Epi (s.g.app j) := fun j => (h j.as).epi_g
  have hs : s.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ fun j => ?_
    have hj := (ShortComplex.exact_iff_isZero_homology _).mp (h j.as).exact
    exact hj.of_iso (s.mapHomologyIso ((evaluation _ _).obj j)).symm
  have := exactProducts (B := B) I
  exact ⟨(s.map lim).zero, hs.map_of_exact lim⟩

-- Homology commutes with the product by exactness on the three terms
-- computing homology in degree n.
private theorem quasiIso_piMap {I : Type} {K L : I → Cx}
    (f : ∀ j, K j ⟶ L j) (hf : ∀ j, QuasiIso (f j)) :
    QuasiIso (Limits.Pi.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := homologyFunctor Mod upN n
  have := Stacks.DerivedProducts.preservesLimitsOfShape_shortComplexHomologyFunctor
    (A := Mod) (I := I)
  have : PreservesLimitsOfShape (Discrete I) H :=
    comp_preservesLimitsOfShape (shortComplexFunctor Mod upN n) (ShortComplex.homologyFunctor Mod)
  have (j : I) : IsIso (H.map (f j)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((hf j).quasiIsoAt n)
  have : IsIso (H.map (Limits.Pi.map f) ≫ piComparison H L) := by
    rw [← Stacks.DerivedProducts.piComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Pi.map f)) (piComparison H L)

end Products

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. A quasi-isomorphism of complexes
of presheaves preserves and reflects descent for the given test. -/
theorem satisfies_iff_of_quasiIso (f : K ⟶ L) (hf : QuasiIso f) :
    T.Satisfies K ↔ T.Satisfies L := by
  have h (Y : C) : QuasiIso (evalMap f Y) :=
    quasiIso_map_of_preservesHomology f ((evaluation Cᵒᵖ Mod).obj (op Y))
  rw [T.satisfies_iff, T.satisfies_iff]
  refine totalAugmentation_quasiIso_iff_of_square _ _ (evalMap f X) (T.levelsMap f)
    (T.augmentation_naturality f) (h X) fun p => ?_
  rw [T.levelsMap_app]
  exact quasiIso_piMap _ fun j => h ((T.U.obj (op p)).obj j)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. If the source and target of
an epimorphism satisfy descent, then so does its kernel. -/
theorem satisfies_kernel (f : K ⟶ L) [Epi f] (hK : T.Satisfies K) (hL : T.Satisfies L) :
    T.Satisfies (kernel f) := by
  let s := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hs : s.ShortExact := { exact := ShortComplex.exact_kernel f }
  let t (Y : C) := s.map (((evaluation Cᵒᵖ Mod).obj (op Y)).mapHomologicalComplex upN)
  have ht (Y : C) : (t Y).ShortExact := hs.map_of_exact _
  have hl (p : SimplexCategory) :
      ∃ w : (T.levelsMap (kernel.ι f)).app p ≫ (T.levelsMap f).app p = 0,
        (ShortComplex.mk _ _ w).ShortExact := by
    rw [T.levelsMap_app, T.levelsMap_app]
    exact shortExact_piMap (fun j => t ((T.U.obj (op p)).obj j)) fun _ => ht _
  choose w hw using hl
  exact (T.satisfies_iff _).mpr
    (totalAugmentation_quasiIso_of_shortExact _ _ _ (evalMap (kernel.ι f) X) (evalMap f X)
      (T.levelsMap (kernel.ι f)) (T.levelsMap f) (T.augmentation_naturality (kernel.ι f))
      (T.augmentation_naturality f) (wK := (t X).zero) (wD := w) (ht X) hw
      ((T.satisfies_iff K).mp hK) ((T.satisfies_iff L).mp hL))

end Masullo.ADII.Descent.SiteTest
