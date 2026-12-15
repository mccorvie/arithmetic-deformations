module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Criterion
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete I.3.5.2.2. Passing a semilinear cochain square to the derived category. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PrimeSquare
open CategoryTheory HomologicalComplex Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem conjugate {C : Type*} [Category* C] {X X' Y Y' : C}
    (e : X ≅ X') (d : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : g ≫ d.inv = e.inv ≫ f) : f ≫ d.hom = e.hom ≫ g := by
  apply (cancel_mono d.inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, h, e.hom_inv_id_assoc]

variable (p : Nat.Primes)
local notation "σ" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "R" => Functor.mapHomologicalComplex σ (ComplexShape.up ℕ)
local notation "Rz" => Functor.mapHomologicalComplex σ (ComplexShape.up ℤ)

section Extension

variable {X Y : CochainComplex (ModuleCat.{0} Sh) ℕ}

private def extendAction (g : X ⟶ (R).obj X) :
    X.extend upN ⟶ (Rz).obj (X.extend upN) :=
  extendMap g upN ≫ (mapHomologicalComplexExtendIso σ X upN).hom

private theorem extendAction_val (g : X ⟶ (R).obj X) (n : ℕ) (x : X.X n) :
    let i := X.extendXIso upN (i := n) (i' := (n : ℤ)) rfl
    i.hom ((extendAction p g).f (n : ℤ) (i.inv x)) = g.f n x := by
  intro i
  have h : (upN).f n = (n : ℤ) := rfl
  rw [extendAction, extendMap_mapHomologicalComplexExtendIso_f σ X g upN h]
  change i.hom (i.inv (g.f n (i.hom (i.inv x)))) = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

private theorem extendAction_square (f : X ⟶ Y) (a : X ⟶ (R).obj X) (b : Y ⟶ (R).obj Y)
    (h : f ≫ b = a ≫ (R).map f) :
    extendMap f upN ≫ extendAction p b = extendAction p a ≫ (Rz).map (extendMap f upN) := by
  have hn := conjugate _ _ _ _ (mapHomologicalComplexExtendIso_inv_naturality σ X f upN)
  rw [extendAction, extendAction, ← Category.assoc, ← extendMap_comp, h, extendMap_comp,
    Category.assoc, hn, Category.assoc]

private theorem localize_square {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    (T : C ⥤ C) (W : D ⥤ D) (η : T ⋙ Q ⟶ Q ⋙ W)
    {K L : C} (f : K ⟶ L) (g : K ⟶ T.obj K) (h : L ⟶ T.obj L)
    (he : f ≫ h = g ≫ T.map f) :
    Q.map f ≫ Q.map h ≫ η.app L = (Q.map g ≫ η.app K) ≫ W.map (Q.map f) := by
  have hn : Q.map (T.map f) ≫ η.app L = η.app K ≫ W.map (Q.map f) := η.naturality f
  rw [← Category.assoc, ← Q.map_comp, he, Q.map_comp, Category.assoc, hn, Category.assoc]

/-- A semilinear action in nonnegative degrees, extended by zero and localized. -/
def derivedAction (a : X ⟶ (R).obj X) :
    (Qh).obj X ⟶ (σ).mapDerivedCategory.obj ((Qh).obj X) :=
  DerivedCategory.Q.map (extendAction p a) ≫
    (σ).mapDerivedCategoryFactors.inv.app (X.extend upN)

/-- A square that commutes before extension commutes after localization. -/
theorem derivedAction_square (f : X ⟶ Y) (a : X ⟶ (R).obj X) (b : Y ⟶ (R).obj Y)
    (h : f ≫ b = a ≫ (R).map f) :
    (Qh).map f ≫ derivedAction p b =
      derivedAction p a ≫ (σ).mapDerivedCategory.map ((Qh).map f) :=
  localize_square DerivedCategory.Q (Rz) (σ).mapDerivedCategory
    (σ).mapDerivedCategoryFactors.inv _ _ _ (extendAction_square p f a b h)

private theorem extendAction_eq (a : X ⟶ (R).obj X)
    (g : X.extend upN ⟶ (Rz).obj (X.extend upN))
    (h : ∀ (n : ℕ) (x : X.X n),
      let i := X.extendXIso upN (i := n) (i' := (n : ℤ)) rfl
      i.hom (g.f (n : ℤ) (i.inv x)) = a.f n x) :
    extendAction p a = g := by
  apply HomologicalComplex.Hom.ext
  funext j
  by_cases hj : ∃ n, (n : ℕ) = (j : ℤ)
  · obtain ⟨n, rfl⟩ := hj
    let i := X.extendXIso upN (i := n) (i' := (n : ℤ)) rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    have he : i.hom ((extendAction p a).f (n : ℤ) (i.inv (i.hom y))) =
        i.hom (g.f (n : ℤ) (i.inv (i.hom y))) :=
      (extendAction_val p a n (i.hom y)).trans (h n (i.hom y)).symm
    have hh := congrArg (fun z => i.inv z) he
    erw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at hh
    exact hh
  · exact (X.isZero_extend_X upN j fun n h => hj ⟨n, h⟩).eq_of_src _ _

end Extension

/-- The action obtained by extending normalized Frobenius is the specified
map on the completed common complex in the derived category. -/
theorem derivedAction_common (F : Frobenius p) (A : smoothRings.FullSubcategory) :
    derivedAction p (F.normalizedMap A) = DerivedCategory.Q.map (F.cochainMap A) ≫
      (σ).mapDerivedCategoryFactors.inv.app
        ((normalize (completedCommon p A)).extend upN) := by
  have he := extendAction_eq p (F.normalizedMap A) (F.cochainMap A)
    (fun n x => Subtype.ext ((F.cochainMap_apply A n x).trans (F.normalizedMap_apply_val A n x).symm))
  rw [derivedAction, he]

local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" q ")" => Functor.mapHomologicalComplex (modulePrimeCompletion q) (ComplexShape.up ℕ)

/-- The action obtained by extending Jackson's operator is the specified
framed map in the derived category. -/
theorem derivedAction_framed {d k : ℕ} {B : Type} [CommRing B] [Algebra S B]
    (F : FramedPresentation d k B) :
    derivedAction p (JacksonFrobenius.cochain p F) =
      DerivedCategory.Q.map (framedJacksonFrobenius p F) ≫
      (σ).mapDerivedCategoryFactors.inv.app (((P(p)).obj ((Hh).obj F.L)).extend upN) := by
  have he := extendAction_eq p (JacksonFrobenius.cochain p F) (framedJacksonFrobenius p F)
    (fun n x => (framedJacksonFrobenius_apply p F n x).trans
      (JacksonFrobenius.cochain_apply p F n x).symm)
  rw [derivedAction, he]
  rfl

end Masullo.ADII.Scholze.PrimeSquare
