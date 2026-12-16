module

public import Masullo.AppendixA.Relative.ProjectivityCore
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp

/-! Compatibility with a common coefficient target for the comparisons
of Complete A.7.3.6. No flatness is required at the common target. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit

open CategoryTheory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

local notation "D(" f ")" => totalDerivedExtensionScalars f
local notation "α(" f "," g ")" => totalDerivedExtensionScalarsComp f g
variable {R A B C T : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    (i : R →+* A) (f : A →+* B) (u : B →+* C) (g : A →+* C) (h : u.comp f = g)
    (X : DerivedCategory (ModuleCat.{0} A)) (Y : DerivedCategory (ModuleCat.{0} R))
    (e : (D(f)).functor.obj X ⟶ (D(f.comp i)).functor.obj Y)

/-- Cancellation of the canonical composition isomorphism. -/
theorem pull_square (e' : (D(g)).functor.obj X ⟶ (D(g.comp i)).functor.obj Y) :
    pullCmp i f u g h X Y e = e' ↔
      (D(u)).functor.map e ≫ (α(f.comp i,u)).hom.app Y ≫
        eqToHom (congrArg (fun a => (D(a)).functor.obj Y)
          (show u.comp (f.comp i) = g.comp i from congrArg (fun a => RingHom.comp a i) h)) =
      (α(f,u)).hom.app X ≫ eqToHom (congrArg (fun a => (D(a)).functor.obj X) h) ≫ e' := by
  subst g
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, pullCmp,
    ← cancel_epi ((α(f,u)).hom.app X), Iso.hom_inv_id_app_assoc]

private theorem pull_square_rfl :
    (D(u)).functor.map e ≫ (α(f.comp i,u)).hom.app Y =
    (α(f,u)).hom.app X ≫ pullCmp i f u (u.comp f) rfl X Y e := by
  rw [pullCmp, Iso.hom_inv_id_app_assoc]

/-- Pullback of a comparison along a composite equals iterated
pullback under the canonical derived associativity isomorphisms. -/
theorem pull_trans (v : C →+* T) (k : B →+* T) (hk : v.comp u = k)
    (a : A →+* T) (ha : v.comp g = a) (hb : k.comp f = a) :
    pullCmp i g v a ha X Y (pullCmp i f u g h X Y e) =
      pullCmp i f k a hb X Y e := by
  subst g k a
  apply (pull_square i _ _ _ rfl X Y _ _).mpr
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  apply (cancel_epi ((D(v)).functor.map ((α(f,u)).hom.app X))).mp
  erw [← Category.assoc, ← Functor.map_comp, ← pull_square_rfl,
    Functor.map_comp, Category.assoc, totalDerivedExtensionScalarsComp_assoc,
    ← Category.assoc, (α(u,v)).hom.naturality e, Category.assoc,
    pull_square_rfl i f (v.comp u) X Y e, ← Category.assoc,
    ← totalDerivedExtensionScalarsComp_assoc, Category.assoc]
  rfl

end Masullo.ADI.Scholze.Construction.IntegralOrbit
