module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Complete II.3.8.4.1, p. 211. Ring-level base change for the valuative
descent argument. Localization and reduction are functorial on algebras
over the fixed base, and their naturality squares are pushouts. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeBase
universe u
open CategoryTheory Limits
variable {B : CommRingCat.{u}}

section Localization
variable (S : Submonoid B)

private theorem map_submonoid {R T : Under B} (a : R ⟶ T) :
    (S.map R.hom.hom).map a.right.hom = S.map T.hom.hom := by
  rw [← Under.w a]
  exact S.map_map a.right.hom.toMonoidHom R.hom.hom.toMonoidHom

/-- Every algebra morphism carries denominators to denominators. -/
public theorem loc_le {R T : Under B} (a : R ⟶ T) :
    S.map R.hom.hom ≤ (S.map T.hom.hom).comap a.right.hom :=
  Submonoid.map_le_iff_le_comap.mp (map_submonoid S a).le

/-- Localize each algebra at the image of the submonoid of the base. -/
@[expose] public def loc : Under B ⥤ Under B where
  obj R := Under.mk (R.hom ≫ CommRingCat.ofHom
    (algebraMap R.right (Localization (S.map R.hom.hom))))
  map {R T} a := Under.homMk (CommRingCat.ofHom
    (IsLocalization.map (Localization (S.map T.hom.hom)) a.right.hom (loc_le S a))) (by
      dsimp only [Under.mk_hom]
      rw [Category.assoc, ← Under.w_assoc a]
      exact congrArg (R.hom ≫ ·) (CommRingCat.hom_ext (IsLocalization.map_comp
        (S := Localization (S.map R.hom.hom)) (Q := Localization (S.map T.hom.hom))
        (loc_le S a))))
  map_id R := Under.UnderMorphism.ext (CommRingCat.hom_ext (RingHom.ext fun x ↦
    IsLocalization.map_id (S := Localization (S.map R.hom.hom)) (M := S.map R.hom.hom) x))
  map_comp {R T U} a b := Under.UnderMorphism.ext (CommRingCat.hom_ext
    (IsLocalization.map_comp_map
      (S := Localization (S.map R.hom.hom)) (Q := Localization (S.map T.hom.hom))
      (W := Localization (S.map U.hom.hom)) (loc_le S a) (loc_le S b)).symm)

/-- The canonical maps to the localizations as morphisms over the base. -/
@[expose] public def toLoc : 𝟭 (Under B) ⟶ loc S where
  app R := Under.homMk (CommRingCat.ofHom
    (algebraMap R.right (Localization (S.map R.hom.hom)))) rfl
  naturality R T a := Under.UnderMorphism.ext
    (CommRingCat.hom_ext (IsLocalization.map_comp
        (S := Localization (S.map R.hom.hom)) (Q := Localization (S.map T.hom.hom))
        (loc_le S a)).symm)

/-- A localization map is an epimorphism after forgetting the base. -/
public theorem loc_epi (R : Under B) : Epi ((toLoc S).app R).right :=
  IsLocalization.epi (S.map R.hom.hom) (Localization (S.map R.hom.hom))

/-- Localization commutes with base change along any morphism of algebras. -/
public theorem loc_pushout {R T : Under B} (a : R ⟶ T) :
    IsPushout ((toLoc S).app R).right a.right ((loc S).map a).right ((toLoc S).app T).right := by
  have : IsLocalization ((S.map R.hom.hom).map a.right.hom)
      (Localization (S.map T.hom.hom)) := by
    rw [map_submonoid S a]
    infer_instance
  exact (CommRingCat.isPushout_of_isLocalization a.right.hom
    (Rₘ := Localization (S.map R.hom.hom)) (Sₘ := Localization (S.map T.hom.hom))
    ((loc S).map a).right.hom (IsLocalization.map_comp
        (S := Localization (S.map R.hom.hom)) (Q := Localization (S.map T.hom.hom))
        (loc_le S a)) (S.map R.hom.hom)).flip

end Localization

section Reduction
variable (p : Ideal B)

private theorem map_ideal {R T : Under B} (a : R ⟶ T) :
    (p.map R.hom.hom).map a.right.hom = p.map T.hom.hom := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, Under.w a]

/-- Every algebra morphism carries the extended ideal into the extended ideal. -/
public theorem red_le {R T : Under B} (a : R ⟶ T) :
    p.map R.hom.hom ≤ (p.map T.hom.hom).comap a.right.hom :=
  Ideal.map_le_iff_le_comap.mp (map_ideal p a).le

/-- Reduce each algebra modulo the extension of the ideal of the base. -/
@[expose] public def red : Under B ⥤ Under B where
  obj R := Under.mk (R.hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (p.map R.hom.hom)))
  map {R T} a := Under.homMk (CommRingCat.ofHom
    (Ideal.quotientMap (p.map T.hom.hom) a.right.hom (red_le p a))) (by
      dsimp only [Under.mk_hom]
      rw [Category.assoc, ← Under.w_assoc a]
      rfl)
  map_id R := Under.UnderMorphism.ext (CommRingCat.hom_ext
    (Ideal.Quotient.ringHom_ext (I := p.map R.hom.hom) rfl))
  map_comp {R T U} a b := Under.UnderMorphism.ext (CommRingCat.hom_ext
    (Ideal.Quotient.ringHom_ext (I := p.map R.hom.hom) rfl))

/-- The quotient maps as morphisms over the base. -/
@[expose] public def toRed : 𝟭 (Under B) ⟶ red p where
  app R := Under.homMk (CommRingCat.ofHom (Ideal.Quotient.mk (p.map R.hom.hom))) rfl
  naturality _ _ _ := Under.UnderMorphism.ext rfl

private theorem red_ext {R : Under B} {W : CommRingCat.{u}}
    {f g : ((red p).obj R).right ⟶ W}
    (h : ((toRed p).app R).right ≫ f = ((toRed p).app R).right ≫ g) : f = g :=
  CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (congrArg CommRingCat.Hom.hom h))

/-- Reduction commutes with base change along any morphism of algebras. -/
public theorem red_pushout {R T : Under B} (a : R ⟶ T) :
    IsPushout ((toRed p).app R).right a.right ((red p).map a).right ((toRed p).app T).right := by
  have w : ((toRed p).app R).right ≫ ((red p).map a).right =
      a.right ≫ ((toRed p).app T).right := rfl
  have lift (s : PushoutCocone ((toRed p).app R).right a.right) :
      ∃ f : ((red p).obj T).right ⟶ s.pt, ((toRed p).app T).right ≫ f = s.inr := by
    have hk : p.map T.hom.hom ≤ RingHom.ker s.inr.hom := by
      rw [← map_ideal p a, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
        ← CommRingCat.hom_comp, ← s.condition]
      intro x hx
      change s.inl.hom (Ideal.Quotient.mk (p.map R.hom.hom) x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact map_zero s.inl.hom
    exact ⟨CommRingCat.ofHom (Ideal.Quotient.lift _ s.inr.hom
      (fun _ hx => RingHom.mem_ker.mp (hk hx))), rfl⟩
  choose l hl using lift
  refine IsPushout.mk ⟨w⟩ ⟨PushoutCocone.IsColimit.mk w l ?_ hl ?_⟩
  · intro s
    apply red_ext p (R := R)
    rw [← Category.assoc, w, Category.assoc, hl, s.condition]
  · intro s f _ e
    exact red_ext p (R := T) (e.trans (hl s).symm)

end Reduction
end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeBase
