module

public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSite
public import Masullo.ArithmeticDeformations.II.Sec7g_BarYoneda
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSums_Imports

/-!
# Products of sections on the smooth affine site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 947 and 951).
A map from a disconnected test chart to a disjoint union may meet several
summands. The coproduct of the restricted representables maps to the
restricted representable of the disjoint union by a *local* bijection.
Taking maps from their free abelian presheaves into a sheaf therefore
gives the required product, including for empty and infinite families.

`restrictedSectionsOnFamiliesIso` uses restricted sections on each spectrum.
`restrictedSectionsChartFamilyIso` evaluates those factors on the small
charts via Yoneda. Both are natural on the full category of families.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open AffineBar.Representables

section Local

variable {ι : Type} (Y : ι → Scheme.{0})

private theorem sigmaComparison_apply_ι (T : Cᵒᵖ) (i : ι) (a : U.obj T.unop ⟶ Y i) :
    (sigmaComparison (Presheaf.restrictedYoneda U) Y).app T
      ((Sigma.ι (fun j => (Presheaf.restrictedYoneda U).obj (Y j)) i).app T a) =
        a ≫ Sigma.ι Y i :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (ι_comp_sigmaComparison (Presheaf.restrictedYoneda U) Y i) T) a

/-- Every point maps to a summand, and we can lift the map to that summand
on an étale chart through the point. -/
theorem restrictedYoneda_sigmaComparison_isLocallySurjective :
    Presheaf.IsLocallySurjective etaleTopology
      (sigmaComparison (Presheaf.restrictedYoneda U) Y) := by
  constructor
  intro T x
  change U.obj T ⟶ ∐ Y at x
  apply mem_etaleTopology_iff.mpr
  intro t
  obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk Y).surjective (x t)
  rw [sigmaMk_mk] at hy
  obtain ⟨B, f, a, hf, ha, b, hb, _⟩ :=
    exists_etale_chart_lift x (Sigma.ι Y i) inferInstance hy.symm
  exact ⟨B, f, ⟨(Sigma.ι (fun j => (Presheaf.restrictedYoneda U).obj (Y j)) i).app (op B) a,
    (sigmaComparison_apply_ι Y (op B) i a).trans ha.symm⟩, hf, b, hb⟩

/-- Two lifts agree on a nonempty chart by disjointness and monicity.
On an empty chart every sieve covers. -/
theorem restrictedYoneda_sigmaComparison_isLocallyInjective :
    Presheaf.IsLocallyInjective etaleTopology
      (sigmaComparison (Presheaf.restrictedYoneda U) Y) := by
  constructor
  intro T x y h
  have hc := isColimitOfHasCoproductOfPreservesColimit
    ((evaluation Cᵒᵖ (Type)).obj T) (fun i => (Presheaf.restrictedYoneda U).obj (Y i))
  obtain ⟨i, a, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hc x
  obtain ⟨j, b, rfl⟩ := Cofan.inj_jointly_surjective_of_isColimit hc y
  have e : a ≫ Sigma.ι Y i = b ≫ Sigma.ι Y j :=
    (sigmaComparison_apply_ι Y T i a).symm.trans (h.trans (sigmaComparison_apply_ι Y T j b))
  by_cases hij : i = j
  · subst j
    have hab := (cancel_mono (Sigma.ι Y i)).mp e
    subst b
    rw [Presheaf.equalizerSieve_self_eq_top]
    exact etaleTopology.top_mem _
  · have hempty := isEmpty_of_commSq_sigmaι_of_ne ⟨e⟩ hij
    exact mem_etaleTopology_iff.mpr fun t => (hempty.false t).elim

/-- The coproduct comparison for restricted representables becomes an
isomorphism on passing to associated sheaves on smooth charts. -/
theorem restrictedYoneda_sigmaComparison_mem_W :
    etaleTopology.W (sigmaComparison (Presheaf.restrictedYoneda U) Y) :=
  (etaleTopology.W_iff_isLocallyBijective _).mpr
    ⟨restrictedYoneda_sigmaComparison_isLocallyInjective Y,
      restrictedYoneda_sigmaComparison_isLocallySurjective Y⟩

end Local

section Products

private theorem isIso_piLift_of_bijective {ι : Type} {B : ι → AddCommGrpCat.{0}}
    {A : AddCommGrpCat.{0}} (p : ∀ i, A ⟶ B i)
    (h : Function.Bijective (fun (x : A) (i : ι) => p i x)) :
    IsIso (Pi.lift p) := by
  rw [ConcreteCategory.isIso_iff_bijective, ← (Concrete.productEquiv B).comp_bijective]
  have e : (Concrete.productEquiv B) ∘ (Pi.lift p : A ⟶ ∏ᶜ B) =
      (fun (x : A) (i : ι) => p i x) := by
    funext x i
    rw [Function.comp_apply, Concrete.productEquiv_apply_apply]
    exact ConcreteCategory.congr_hom (Pi.lift_comp_π p i) x
  rw [e]
  exact h

private theorem cofan_bijective {A : Type 1} [Category.{0} A]
    {ι : Type} {P : ι → A} {c : Cofan P} (hc : IsColimit c) (F : A) :
    Function.Bijective (fun (g : c.pt ⟶ F) (i : ι) => c.inj i ≫ g) := by
  constructor
  · exact fun f g h => Cofan.IsColimit.hom_ext hc f g (congrFun h)
  · exact fun p => ⟨Cofan.IsColimit.desc hc p, funext (Cofan.IsColimit.fac hc p)⟩

variable (I : Sheaf etaleTopology AddCommGrpCat.{0})

/-- Linearizing the local bijection still induces a bijection on maps into
a sheaf. Restriction along the free summand inclusions gives the tuple of
all component restrictions. -/
private theorem restrict_bijective {ι : Type} (Y : ι → Scheme.{0}) :
    Function.Bijective (fun (x : (restrictedSections U I.obj).obj (op (∐ Y))) (i : ι) =>
      (restrictedSections U I.obj).map (Sigma.ι Y i).op x) := by
  let R := Presheaf.restrictedYoneda U
  let L := (Functor.whiskeringRight Cᵒᵖ (Type) AddCommGrpCat.{0}).obj AddCommGrpCat.free
  have hw := etaleTopology.W_of_preservesSheafification AddCommGrpCat.free
    (sigmaComparison R Y) (restrictedYoneda_sigmaComparison_mem_W Y)
  have hc := isColimitOfHasCoproductOfPreservesColimit L (fun i => R.obj (Y i))
  have h := (cofan_bijective hc I.obj).comp (hw I.obj I.property)
  refine (congrArg Function.Bijective ?_).mp h
  funext x i
  change L.map (Sigma.ι (fun j => R.obj (Y j)) i) ≫ L.map (sigmaComparison R Y) ≫ x =
    L.map (R.map (Sigma.ι Y i)) ≫ x
  rw [← Category.assoc, ← L.map_comp, ι_comp_sigmaComparison]

/-- Paper: Theorem 7.3.1, p. 16. For a sheaf on smooth affine charts,
restriction from a scheme coproduct to its summands is an isomorphism. -/
theorem isIso_restrictedSections_sigma {ι : Type} (Y : ι → Scheme.{0}) :
    IsIso (Pi.lift (fun i => (restrictedSections U I.obj).map (Sigma.ι Y i).op)) :=
  isIso_piLift_of_bijective _ (restrict_bijective I Y)

end Products

local notation "Aff" => smoothRings.FullSubcategoryᵒᵖ
local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)

section Families

variable (I : Sheaf etaleTopology AddCommGrpCat.{0}) (P : FormalCoproduct.{0} Aff)

/-- Paper: Theorem 7.3.1, p. 16. Restrict a section on the realized family
to the individual smooth affine schemes. -/
@[expose] def restrictedSectionsFamilyMap :
    (restrictedSections U I.obj).obj (op (realizeFamily.obj P)) ⟶
      ∏ᶜ fun i => (restrictedSections U I.obj).obj (op ((spec).obj (P.obj i))) :=
  Pi.lift fun i => (restrictedSections U I.obj).map
    (Sigma.ι (fun j => (spec).obj (P.obj j)) i).op

/-- Each coordinate of the canonical map is restriction to that summand. -/
@[reassoc (attr := simp)]
theorem restrictedSectionsFamilyMap_π (i : P.I) :
    restrictedSectionsFamilyMap I P ≫ Pi.π _ i =
      (restrictedSections U I.obj).map (Sigma.ι (fun j => (spec).obj (P.obj j)) i).op :=
  Pi.lift_comp_π _ i

/-- Paper: Theorem 7.3.1, p. 16. The canonical map to the product of
sections of all the components is an isomorphism for every abelian sheaf. -/
instance isIso_restrictedSectionsFamilyMap : IsIso (restrictedSectionsFamilyMap I P) :=
  isIso_restrictedSections_sigma I (fun j => (spec).obj (P.obj j))

/-- The product comparison for a family of smooth affines. -/
def restrictedSectionsFamilyIso :
    (restrictedSections U I.obj).obj (op (realizeFamily.obj P)) ≅
      ∏ᶜ fun i => (restrictedSections U I.obj).obj (op ((spec).obj (P.obj i))) :=
  asIso (restrictedSectionsFamilyMap I P)

/-- The forward map is the canonical product map. -/
theorem restrictedSectionsFamilyIso_hom :
    (restrictedSectionsFamilyIso I P).hom = restrictedSectionsFamilyMap I P := by rfl

/-- The projection at `i` is pullback along the inclusion of summand `i`. -/
@[reassoc (attr := simp)]
theorem restrictedSectionsFamilyIso_hom_π (i : P.I) :
    (restrictedSectionsFamilyIso I P).hom ≫ Pi.π _ i =
      (restrictedSections U I.obj).map (Sigma.ι (fun j => (spec).obj (P.obj j)) i).op :=
  restrictedSectionsFamilyMap_π I P i

/-- Gluing and then restricting recovers the chosen component. -/
@[reassoc (attr := simp)]
theorem restrictedSectionsFamilyIso_inv_map (i : P.I) :
    (restrictedSectionsFamilyIso I P).inv ≫
      (restrictedSections U I.obj).map (Sigma.ι (fun j => (spec).obj (P.obj j)) i).op =
        Pi.π _ i :=
  (Iso.inv_comp_eq _).mpr (restrictedSectionsFamilyIso_hom_π I P i).symm

variable {P} {Q : FormalCoproduct.{0} Aff}

private theorem piLift_naturality {ι κ : Type} {Y : ι → Scheme.{0}} {Z : κ → Scheme.{0}}
    (F : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}) (σ : ι → κ)
    (f : ∀ i, Y i ⟶ Z (σ i)) (g : ∐ Y ⟶ ∐ Z)
    (comm : ∀ i, Sigma.ι Y i ≫ g = f i ≫ Sigma.ι Z (σ i)) :
    F.map g.op ≫ Pi.lift (fun i => F.map (Sigma.ι Y i).op) =
      Pi.lift (fun j => F.map (Sigma.ι Z j).op) ≫ Pi.map' σ (fun i => F.map (f i).op) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Pi.lift_comp_π, Category.assoc, Pi.map'_comp_π,
    Pi.lift_comp_π_assoc, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, comm]

/-- Paper: Theorem 7.3.1, p. 16. Pullback along a map of families reindexes
by the map on indices and pulls back by the indicated affine maps. -/
@[reassoc]
theorem restrictedSectionsFamilyIso_naturality (g : P ⟶ Q) :
    (restrictedSections U I.obj).map (realizeFamily.map g).op ≫
        (restrictedSectionsFamilyIso I P).hom =
      (restrictedSectionsFamilyIso I Q).hom ≫
        Pi.map' g.f (fun i => (restrictedSections U I.obj).map ((spec).map (g.φ i)).op) :=
  piLift_naturality (Y := fun i => (spec).obj (P.obj i)) (Z := fun j => (spec).obj (Q.obj j))
    (restrictedSections U I.obj) g.f (fun i => (spec).map (g.φ i)) (realizeFamily.map g)
    (ι_realizeFamily g)

/-- The comparison as a natural isomorphism on the category of affine
families, ready to restrict to the simplicial diagram of a hypercover. -/
def restrictedSectionsOnFamiliesIso :
    realizeFamily.op ⋙ restrictedSections U I.obj ≅
      onFamilies ((spec).rightOp ⋙ restrictedSections U I.obj) :=
  NatIso.ofComponents (fun P => restrictedSectionsFamilyIso I P.unop)
    (fun g => restrictedSectionsFamilyIso_naturality I g.unop)

theorem restrictedSectionsOnFamiliesIso_app (P : FormalCoproduct.{0} Aff) :
    (restrictedSectionsOnFamiliesIso I).app (op P) = restrictedSectionsFamilyIso I P := by rfl

end Families

section ChartValues

variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{0})

private def chartRepresentableIso (T : C) :
    yoneda.obj T ≅ (Presheaf.restrictedYoneda U).obj (U.obj T) :=
  NatIso.ofComponents
    (fun B => (fullyFaithfulU.homEquiv (X := B.unop) (Y := T)).toIso)
    (fun f => by
      apply ConcreteCategory.hom_ext
      intro g
      exact U.map_comp f.unop g)

private def chartEquiv (T : C) :
    ((Presheaf.restrictedYoneda U).obj (U.obj T) ⋙ AddCommGrpCat.free ⟶ F) ≃+
      F.obj (op T) where
  toEquiv := ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ F).trans
    ((chartRepresentableIso T).symm.homFromEquiv.trans yonedaEquiv)
  map_add' _ _ := rfl

private theorem chartEquiv_apply (T : C)
    (h : (Presheaf.restrictedYoneda U).obj (U.obj T) ⋙ AddCommGrpCat.free ⟶ F) :
    chartEquiv F T h = h.app (op T) (FreeAddCommGroup.of (𝟙 (U.obj T))) := by
  change h.app (op T) (FreeAddCommGroup.of (U.map (𝟙 T))) = _
  rw [U.map_id]

private theorem chartEquiv_pullback {T : C} {X : Scheme.{0}} (f : U.obj T ⟶ X)
    (h : (Presheaf.restrictedYoneda U).obj X ⋙ AddCommGrpCat.free ⟶ F) :
    chartEquiv F T (Functor.whiskerRight
      ((Presheaf.restrictedYoneda U).map f) AddCommGrpCat.free ≫ h) =
        h.app (op T) (FreeAddCommGroup.of f) := by
  rw [chartEquiv_apply]
  apply congrArg (h.app (op T))
  exact (FreeAddCommGroup.map_of_apply
    (f := ((Presheaf.restrictedYoneda U).map f).app (op T)) (𝟙 (U.obj T))).trans
      (congrArg FreeAddCommGroup.of (Category.id_comp f))

private theorem chartEquiv_naturality {A B : C} (f : A ⟶ B)
    (h : (Presheaf.restrictedYoneda U).obj (U.obj B) ⋙ AddCommGrpCat.free ⟶ F) :
    chartEquiv F A (Functor.whiskerRight
      ((Presheaf.restrictedYoneda U).map (U.map f)) AddCommGrpCat.free ≫ h) =
        F.map f.op (chartEquiv F B h) := by
  rw [chartEquiv_pullback, chartEquiv_apply]
  refine Eq.trans ?_ (h.naturality_apply f.op (FreeAddCommGroup.of (𝟙 (U.obj B))))
  apply congrArg (h.app (op A))
  refine Eq.trans ?_ (FreeAddCommGroup.map_of_apply
    (f := ((Presheaf.restrictedYoneda U).obj (U.obj B)).map f.op) (𝟙 (U.obj B))).symm
  exact congrArg FreeAddCommGroup.of (Category.comp_id (U.map f)).symm

/-- On a chart the restricted sections recover the original presheaf,
naturally for all chart morphisms. -/
def restrictedSectionsChartIso : U.op ⋙ restrictedSections U F ≅ F :=
  NatIso.ofComponents (fun T => (chartEquiv F T.unop).toAddCommGrpIso)
    (fun f => ConcreteCategory.hom_ext _ _ (chartEquiv_naturality F f.unop))

/-- The chart comparison evaluates at the identity generator. -/
theorem restrictedSectionsChartIso_hom_apply (T : C)
    (h : (Presheaf.restrictedYoneda U).obj (U.obj T) ⋙ AddCommGrpCat.free ⟶ F) :
    (restrictedSectionsChartIso F).hom.app (op T) h =
      h.app (op T) (FreeAddCommGroup.of (𝟙 (U.obj T))) :=
  chartEquiv_apply F T h

private def specComparison :
    (spec).op ⋙ restrictedSections U F ≅ equiv.inverse.op ⋙ F :=
  Functor.isoWhiskerRight (NatIso.op factorIso) (restrictedSections U F) ≪≫
    Functor.isoWhiskerLeft equiv.inverse.op (restrictedSectionsChartIso F)

variable (I : Sheaf etaleTopology AddCommGrpCat.{0})

/-- Paper: Theorem 7.3.1, p. 16. The comparison with the product of the
actual sheaf values on the small charts chosen for the affine components. -/
def restrictedSectionsChartFamilyIso :
    realizeFamily.op ⋙ restrictedSections U I.obj ≅ onFamilies (equiv.inverse.rightOp ⋙ I.obj) :=
  (restrictedSectionsOnFamiliesIso I).trans
    ((FormalCoproduct.evalOp Aff AddCommGrpCat.{0}).mapIso (specComparison I.obj))

/-- At index `i`, restrict along the chosen chart followed by the inclusion
and use Yoneda on that chart. -/
theorem restrictedSectionsChartFamilyIso_hom_π (P : FormalCoproduct.{0} Aff) (i : P.I) :
    (restrictedSectionsChartFamilyIso I).hom.app (op P) ≫
        Pi.π (fun j => I.obj.obj (op (equiv.inverse.obj (P.obj j)))) i =
      (restrictedSections U I.obj).map
        ((specIso (P.obj i).unop).hom ≫ Sigma.ι (fun j => (spec).obj (P.obj j)) i).op ≫
          (restrictedSectionsChartIso I.obj).hom.app (op (equiv.inverse.obj (P.obj i))) := by
  let a := (specComparison I.obj).hom
  change (((restrictedSectionsOnFamiliesIso I).app (op P)).hom ≫
    Limits.Pi.map (fun j => a.app (op (P.obj j)))) ≫ Pi.π _ i = _
  erw [restrictedSectionsOnFamiliesIso_app, Category.assoc, Pi.map_π, ← Category.assoc,
    restrictedSectionsFamilyIso_hom_π, op_comp, Functor.map_comp, Category.assoc]
  rfl

/-- The projected section evaluates the given transformation at the generator
corresponding to the map of the small chart into the whole disjoint union. -/
theorem restrictedSectionsChartFamilyIso_π_apply (P : FormalCoproduct.{0} Aff) (i : P.I)
    (h : (Presheaf.restrictedYoneda U).obj (realizeFamily.obj P) ⋙ AddCommGrpCat.free ⟶ I.obj) :
    Pi.π (fun j => I.obj.obj (op (equiv.inverse.obj (P.obj j)))) i
        ((restrictedSectionsChartFamilyIso I).hom.app (op P) h) =
      h.app (op (equiv.inverse.obj (P.obj i)))
        (FreeAddCommGroup.of ((specIso (P.obj i).unop).hom ≫
          Sigma.ι (fun j => (spec).obj (P.obj j)) i)) :=
  (ConcreteCategory.congr_hom (restrictedSectionsChartFamilyIso_hom_π I P i) h).trans
    (chartEquiv_pullback I.obj ((specIso (P.obj i).unop).hom ≫
      Sigma.ι (fun j => (spec).obj (P.obj j)) i) h)

/-- Componentwise pullback on the sheaf values, with reindexing. -/
theorem restrictedSectionsChartFamilyIso_naturality {P Q : FormalCoproduct.{0} Aff} (g : P ⟶ Q) :
    (restrictedSections U I.obj).map (realizeFamily.map g).op ≫
        (restrictedSectionsChartFamilyIso I).hom.app (op P) =
      (restrictedSectionsChartFamilyIso I).hom.app (op Q) ≫
        Pi.map' g.f (fun i => I.obj.map (equiv.inverse.map (g.φ i)).op) :=
  (restrictedSectionsChartFamilyIso I).hom.naturality g.op

end ChartValues

end Masullo.ADII.Descent.SmallCharts
