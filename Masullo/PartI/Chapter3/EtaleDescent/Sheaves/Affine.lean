module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Hyperdescent
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! §I.3.2.1. Naturality of the diagonal comparisons over affine bases. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.AffinePullbacks

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "SpecF" => smoothRings.ι.op ⋙ Scheme.Spec
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

section Components

variable {X Y : FormalCoproduct.{0} Smᵒᵖ}

private def inc (X : FormalCoproduct.{0} Smᵒᵖ) (i : X.I) :=
  Sigma.ι (fun k => (SpecF).obj (X.obj k)) i

private def proj (X : FormalCoproduct.{0} Smᵒᵖ) (i : X.I) :=
  Pi.π (fun k => common (X.obj k).unop) i

private lemma inc_map (g : X ⟶ Y) (i : X.I) :
    inc X i ≫ realizeFamily.map g = (SpecF).map (g.φ i) ≫ inc Y (g.f i) :=
  Sigma.ι_comp_desc _ _

private lemma map_proj (g : X ⟶ Y) (i : X.I) :
    (onFamilies commonFunctor).map g.op ≫ proj X i =
      proj Y (g.f i) ≫ commonMap (g.φ i).unop :=
  Pi.lift_comp_π _ _

private lemma proj_ext {a : SimplexCategory} {T : CommAlgCat.{0} Sh}
    {p q : T ⟶ ((onFamilies commonFunctor).obj (op X)).obj a}
    (h : ∀ i : X.I, p ≫ (proj X i).app a = q ≫ (proj X i).app a) : p = q :=
  limit_obj_ext (H := Discrete.functor (fun i => common (X.obj i).unop)) (fun i => h i.as)

private lemma component {A B : Sm} (f : B ⟶ A) (g : X ⟶ Y)
    (u : realizeFamily.obj X ⟶ Scheme.Spec.obj (op A.obj))
    (v : realizeFamily.obj Y ⟶ Scheme.Spec.obj (op B.obj))
    (over : realizeFamily.map g ≫ v = u ≫ Scheme.Spec.map f.hom.op) (i : X.I)
    (r : A ⟶ (X.obj i).unop) (s : B ⟶ (Y.obj (g.f i)).unop)
    (hr : Scheme.Spec.map r.hom.op = inc X i ≫ u)
    (hs : Scheme.Spec.map s.hom.op = inc Y (g.f i) ≫ v) :
    f ≫ r = s ≫ (g.φ i).unop := by
  apply ObjectProperty.hom_ext
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  change Scheme.Spec.map (r.hom.op ≫ f.hom.op) =
    Scheme.Spec.map (((g.φ i).unop.hom).op ≫ s.hom.op)
  erw [Functor.map_comp, Functor.map_comp, hr, hs, Category.assoc, ← over,
    ← Category.assoc, inc_map, Category.assoc]

end Components

/-- The component formula in the affine hyperdescent statement. -/
@[expose] def IsAugmentation {A : Sm} (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (η : common A ⟶ diagonal U.U) : Prop :=
  ∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
    let B := ((U.U.obj (op a)).obj i).unop
    let ι := Sigma.ι (fun k => (SpecF).obj ((U.U.obj (op a)).obj k)) i
    let π := Pi.π (fun k => common (((U.U.obj (op a)).obj k).unop)) i
    ∃ f : A ⟶ B, Scheme.Spec.map f.hom.op = ι ≫ U.augmentation.app (op a) ∧
      η.app a ≫ π.app a = (commonMap f).app a

/-- Paper: Theorem I.3.2.1.4, p. 84. Every simplicial map over a map of affines
intertwines the two augmentations, already before passing to cochains. -/
theorem naturality {A B : Sm} (f : B ⟶ A)
    {U : AffineHypercover (Scheme.Spec.obj (op A.obj))}
    {V : AffineHypercover (Scheme.Spec.obj (op B.obj))}
    {η : common A ⟶ diagonal U.U} {θ : common B ⟶ diagonal V.U}
    (hu : IsAugmentation U η) (hv : IsAugmentation V θ) (g : U.U ⟶ V.U)
    (over : Functor.whiskerRight g realizeFamily ≫ V.augmentation =
      U.augmentation ≫ (SimplicialObject.const Scheme).map (Scheme.Spec.map f.hom.op)) :
    commonMap f ≫ η = θ ≫ diagonalMap g := by
  apply NatTrans.ext
  funext a
  apply proj_ext (X := U.U.obj (op a)) (a := a)
  intro i
  let k := g.app (op a)
  obtain ⟨r, hr, pr⟩ := hu a i
  obtain ⟨s, hs, ps⟩ := hv a (k.f i)
  have h := component f k _ _ (NatTrans.congr_app over (op a)) i r s hr hs
  have hk : (diagonalMap g).app a ≫ (proj _ i).app a =
      (proj _ (k.f i)).app a ≫ (commonMap (k.φ i).unop).app a :=
    NatTrans.congr_app (map_proj k i) a
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, hk,
    ← Category.assoc (θ.app a)]
  exact (congrArg ((commonMap f).app a ≫ ·) pr).trans
    ((NatTrans.congr_app ((commonMap_comp f r).symm.trans
      ((congrArg commonMap h).trans (commonMap_comp s (k.φ i).unop))) a).trans
        (congrArg (· ≫ (commonMap (k.φ i).unop).app a) ps.symm))

/-- Paper: Theorem I.3.2.1.4, p. 84. Given the affine hyperdescent comparisons,
the cochain functor computes all the diagonal pullbacks over affine schemes.
The comparisons can be chosen independently at each hypercover. -/
theorem pullbacks (h : ∀ (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))),
    ∃ η : common A ⟶ diagonal U.U, QuasiIso (normalizeMap η) ∧ IsAugmentation U η) :
    ∃ e : ∀ (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))),
        (cochains ⋙ (Qh)).obj A ≅ (Qh).obj (sections U),
      ∀ {A B : Sm} (f : B ⟶ A) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
        (V : AffineHypercover (Scheme.Spec.obj (op B.obj))) (g : U.U ⟶ V.U),
        Functor.whiskerRight g realizeFamily ≫ V.augmentation =
          U.augmentation ≫ (SimplicialObject.const Scheme).map (Scheme.Spec.map f.hom.op) →
        (cochains ⋙ (Qh)).map f ≫ (e A U).hom =
          (e B V).hom ≫ (Qh).map (normalizeMap (diagonalMap g)) := by
  choose η hη aug using h
  have he (A : Sm) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
      IsIso ((Qh).map (normalizeMap (η A U))) := by
    have := (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr (hη A U)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr this
  refine ⟨fun A U => @asIso _ _ _ _ _ (he A U), ?_⟩
  intro A B f U V g over
  let D := normalization ⋙ (Qh)
  exact (D.map_comp _ _).symm.trans ((congrArg D.map
    (naturality f (aug A U) (aug B V) g over)).trans (D.map_comp _ _))

end Masullo.ADII.Descent.AffinePullbacks
