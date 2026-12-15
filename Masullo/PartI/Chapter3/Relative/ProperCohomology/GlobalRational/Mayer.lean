module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). Successive two-open Mayer–Vietoris
fibres as a functor of cospans, including change of coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ

open CategoryTheory.Pretriangulated
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

local notation "Ch(" C ")" => CochainComplex C ℤ
local notation "cs(" C ")" => WalkingCospan ⥤ Ch(C)
local notation "sh" => CategoryTheory.shiftFunctor _ (-1 : ℤ)
local notation "hc(" F ")" => CategoryTheory.Functor.mapHomologicalComplex F upZ

section Cospans

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The difference of restrictions to the overlap. -/
@[expose] def difference (X : cs(C)) :
    X.obj .left ⊞ X.obj .right ⟶ X.obj .one :=
  biprod.desc (X.map WalkingCospan.Hom.inl) (-X.map WalkingCospan.Hom.inr)

private lemma difference_comm {X Y : cs(C)} (u : X ⟶ Y) :
    difference X ≫ u.app .one =
      biprod.map (u.app .left) (u.app .right) ≫ difference Y := by
  ext : 1
  simp [difference, u.naturality]

/-- Functorial mapping cone on the arrow category. -/
@[expose] def coneFunctor (C : Type*) [Category* C] [Abelian C] :
    Arrow Ch(C) ⥤ Ch(C) where
  obj f := mappingCone f.hom
  map {f g} a := mappingCone.map f.hom g.hom a.left a.right (Arrow.w a).symm
  map_id _ := mappingCone.map_id _
  map_comp a b := mappingCone.map_comp _ _ _ _ _ (Arrow.w a).symm _ _ (Arrow.w b).symm

/-- The map from the sum to the overlap, as a functor to arrows. -/
@[expose] def differences (C : Type*) [Category* C] [Abelian C] :
    (cs(C)) ⥤ Arrow Ch(C) where
  obj X := Arrow.mk (difference X)
  map u := Arrow.homMk (biprod.map (u.app .left) (u.app .right)) (u.app .one)
    (by apply biprod.hom_ext' <;> simp [difference, u.naturality])
  map_id X := by
    ext : 1
    · dsimp
      apply biprod.hom_ext' <;> simp
    · rfl
  map_comp f g := by
    ext : 1
    · dsimp
      apply biprod.hom_ext' <;> simp
    · rfl

/-- The homotopy pullback of a pair of restrictions is the shifted cone of
their difference. -/
@[expose] def mayer (C : Type*) [Category* C] [Abelian C] : (cs(C)) ⥤ Ch(C) :=
  differences C ⋙ coneFunctor C ⋙ sh

private lemma biprod_quasi {X Y Z W : Ch(C)} {u : X ⟶ Y} {v : Z ⟶ W}
    (hu : QuasiIso u) (hv : QuasiIso v) : QuasiIso (biprod.map u v) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let e := Q.mapBiprod X Z ≪≫ biprod.mapIso (asIso (Q.map u)) (asIso (Q.map v)) ≪≫
    (Q.mapBiprod Y W).symm
  have he : Q.map (biprod.map u v) = e.hom := by
    rw [← cancel_mono (Q.mapBiprod Y W).hom]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext <;> simp only [Category.assoc, Functor.mapBiprod_hom,
      biprod.lift_fst, biprod.lift_snd, biprod.mapIso_hom, biprod.map_fst, biprod.map_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, asIso_hom, ← Q.map_comp]
  rw [he]
  infer_instance

/-- An objectwise quasi-isomorphism on a cospan induces a quasi-isomorphism
of two-open totals. -/
theorem mayer_quasi {X Y : cs(C)} (u : X ⟶ Y) (hu : ∀ i, QuasiIso (u.app i)) :
    QuasiIso ((mayer C).map u) := by
  have h := biprod_quasi (hu .left) (hu .right)
  have := hu .one
  let a := Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ (difference_comm u))
  have ha := isIso₃_of_isIso₁₂ a (mappingCone_triangle_distinguished _)
    (mappingCone_triangle_distinguished _) (inferInstanceAs (IsIso (Q.map
      (biprod.map (u.app .left) (u.app .right))))) (inferInstanceAs (IsIso (Q.map (u.app .one))))
  exact (quasiIso_shift_iff _ _).mpr ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ha)

end Cospans

section Naturality

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private def diffIso (H : Ch(C) ⥤ Ch(D)) [H.Additive] (X : cs(C)) :
    (differences D).obj (X ⋙ H) ≅ H.mapArrow.obj ((differences C).obj X) :=
  Arrow.isoMk (H.mapBiprod (X.obj .left) (X.obj .right)).symm (Iso.refl _) (by
    change (H.mapBiprod _ _).inv ≫ H.map (difference X) = difference (X ⋙ H) ≫ 𝟙 _
    rw [Functor.mapBiprod_inv, Category.comp_id]
    apply biprod.hom_ext' <;> simp only [difference, biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, ← H.map_comp, Functor.comp_map, Functor.map_neg])

private lemma diffIso_naturality (H : Ch(C) ⥤ Ch(D)) [H.Additive] {X Y : cs(C)}
    (u : X ⟶ Y) :
    (differences D).map (Functor.whiskerRight u H) ≫ (diffIso H Y).hom =
    (diffIso H X).hom ≫ H.mapArrow.map ((differences C).map u) := by
  ext : 1
  · change biprod.map (H.map (u.app .left)) (H.map (u.app .right)) ≫
        (H.mapBiprod (Y.obj .left) (Y.obj .right)).inv =
      (H.mapBiprod (X.obj .left) (X.obj .right)).inv ≫ H.map (biprod.map (u.app .left) (u.app .right))
    apply biprod.hom_ext' <;> simp only [Functor.mapBiprod_inv, biprod.inl_map_assoc, biprod.inr_map_assoc,
      biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      ← H.map_comp, biprod.inl_map, biprod.inr_map]
  · simp [diffIso, differences]

private lemma diffIso_trans {H K : Ch(C) ⥤ Ch(D)} [H.Additive] [K.Additive]
    (a : H ⟶ K) (X : cs(C)) :
    (differences D).map (Functor.whiskerLeft X a) ≫ (diffIso K X).hom =
    (diffIso H X).hom ≫ ((Functor.mapArrowFunctor _ _).map a).app ((differences C).obj X) := by
  ext : 1
  · change biprod.map (a.app (X.obj .left)) (a.app (X.obj .right)) ≫
        (K.mapBiprod (X.obj .left) (X.obj .right)).inv =
      (H.mapBiprod (X.obj .left) (X.obj .right)).inv ≫ a.app (X.obj .left ⊞ X.obj .right)
    apply biprod.hom_ext' <;> simp only [Functor.mapBiprod_inv, biprod.inl_map_assoc, biprod.inr_map_assoc,
      biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, a.naturality]
  · simp [diffIso, differences]

private def coneIso (H : C ⥤ D) [H.Additive] (X : Arrow Ch(C)) :
    (coneFunctor D).obj (hc(H).mapArrow.obj X) ≅ hc(H).obj ((coneFunctor C).obj X) :=
  (mappingCone.mapHomologicalComplexIso X.hom H).symm

private lemma cone_naturality (H : C ⥤ D) [H.Additive] {X Y : Arrow Ch(C)} (u : X ⟶ Y) :
    (coneFunctor D).map (hc(H).mapArrow.map u) ≫ (coneIso H Y).hom =
    (coneIso H X).hom ≫ hc(H).map ((coneFunctor C).map u) := by
  ext n : 1
  dsimp [coneIso, mappingCone.mapHomologicalComplexIso, coneFunctor]
  rw [mappingCone.mapHomologicalComplexXIso_eq Y.hom H n (n+1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq X.hom H n (n+1) rfl,
    mappingCone.ext_from_iff _ (n+1) n rfl]
  constructor <;> simp [mappingCone.map] <;>
    rw [← H.map_comp, ← H.map_comp] <;> congr 1 <;> simp

private lemma cone_trans {H K : C ⥤ D} [H.Additive] [K.Additive] (a : H ⟶ K)
    (X : Arrow Ch(C)) :
    (coneFunctor D).map (((Functor.mapArrowFunctor _ _).map
        (a.mapHomologicalComplex upZ)).app X) ≫ (coneIso K X).hom =
    (coneIso H X).hom ≫
      (a.mapHomologicalComplex upZ).app ((coneFunctor C).obj X) := by
  ext n : 1
  dsimp [coneIso, mappingCone.mapHomologicalComplexIso, coneFunctor]
  rw [mappingCone.mapHomologicalComplexXIso_eq X.hom H n (n+1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq X.hom K n (n+1) rfl,
    mappingCone.ext_from_iff _ (n+1) n rfl]
  constructor <;> simp [mappingCone.map, a.naturality]

private def unshifted (H : C ⥤ D) [H.Additive] (X : cs(C)) :
    (coneFunctor D).obj ((differences D).obj (X ⋙ hc(H))) ≅
    hc(H).obj ((coneFunctor C).obj ((differences C).obj X)) :=
  (coneFunctor D).mapIso (diffIso hc(H) X) ≪≫
    coneIso H ((differences C).obj X)

private lemma unshifted_natural (H : C ⥤ D) [H.Additive] {X Y : cs(C)} (u : X ⟶ Y) :
    (coneFunctor D).map ((differences D).map (Functor.whiskerRight u hc(H))) ≫
        (unshifted H Y).hom = (unshifted H X).hom ≫
          hc(H).map ((coneFunctor C).map ((differences C).map u)) := by
  simp only [unshifted, Iso.trans_hom, Functor.mapIso_hom]
  rw [← (coneFunctor D).map_comp_assoc, diffIso_naturality,
    Functor.map_comp, Category.assoc, cone_naturality, Category.assoc]

private lemma unshifted_trans {H K : C ⥤ D} [H.Additive] [K.Additive]
    (a : H ⟶ K) (X : cs(C)) :
    (coneFunctor D).map ((differences D).map (Functor.whiskerLeft X (a.mapHomologicalComplex upZ))) ≫
        (unshifted K X).hom = (unshifted H X).hom ≫
          (a.mapHomologicalComplex upZ).app ((coneFunctor C).obj ((differences C).obj X)) := by
  simp only [unshifted, Iso.trans_hom, Functor.mapIso_hom]
  rw [← (coneFunctor D).map_comp_assoc, diffIso_trans,
    Functor.map_comp, Category.assoc, cone_trans, Category.assoc]

/-- Commuting an additive functor past a Mayer–Vietoris fibre. -/
def mayerIso (H : C ⥤ D) [H.Additive] (X : cs(C)) :
    (mayer D).obj (X ⋙ hc(H)) ≅ hc(H).obj ((mayer C).obj X) :=
  (sh).mapIso (unshifted H X) ≪≫ (hc(H).commShiftIso (-1 : ℤ)).symm.app _

/-- The comparison is natural in the cospan. -/
theorem mayerIso_natural (H : C ⥤ D) [H.Additive] {X Y : cs(C)} (u : X ⟶ Y) :
    (mayer D).map (Functor.whiskerRight u hc(H)) ≫ (mayerIso H Y).hom =
    (mayerIso H X).hom ≫ hc(H).map ((mayer C).map u) := by
  simp only [mayerIso, mayer, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Functor.comp_map, Functor.comp_obj]
  rw [← (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_comp_assoc, unshifted_natural,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((hc(H).commShiftIso (-1 : ℤ)).inv.naturality _)

/-- Naturality in the functor is what makes all the transition squares commute. -/
theorem mayerIso_trans {H K : C ⥤ D} [H.Additive] [K.Additive] (a : H ⟶ K) (X : cs(C)) :
    (mayer D).map (Functor.whiskerLeft X (a.mapHomologicalComplex upZ)) ≫
      (mayerIso K X).hom =
    (mayerIso H X).hom ≫ (a.mapHomologicalComplex upZ).app ((mayer C).obj X) := by
  simp only [mayerIso, mayer, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Functor.comp_map, Functor.comp_obj]
  rw [← (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_comp_assoc, unshifted_trans, Functor.map_comp, Category.assoc,
    Category.assoc, NatTrans.shift_app, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

end Naturality
end Masullo.ADII.Scholze.Projectivity.GlobalRational
