module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Model

/-!
Identifying the linear actions through the public isomorphisms on
complexes. The compatibility condition concerns one base at a time,
before deriving. The action on sheafification units suffices for all base rings.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

section
universe v t

private theorem commutes_cast {R : Type u} [CommRing R] {E : Type*} [Category* E] [Preadditive E] {X Y : E}
    (a : R →+* End X) (b : R →+* End Y) (f : X ⟶ Y) (z : ℤ) :
    f ≫ (b z).asHom = (a z).asHom ≫ f := by
  rw [map_intCast, map_intCast, ← zsmul_one, ← zsmul_one]
  change f ≫ (z • 𝟙 Y) = (z • 𝟙 X) ≫ f
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

variable {C : Type t} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Type u} [CommRing R] [UnivLE.{max t v, u+1}]

local notation "V" => underlying R J

private def linearize {F G : Sheaf J (ModuleCat.{u+1} R)}
    (f : (V).obj F ⟶ (V).obj G)
    (hf : ∀ r, f ≫ (action G r).asHom = (action F r).asHom ≫ f) : F ⟶ G :=
  ObjectProperty.homMk
    { app A := ModuleCat.homMk (f.hom.app A) fun r =>
        NatTrans.congr_app (congrArg (fun i => i.hom) (hf r)) A
      naturality _ _ k := (ab R).map_injective (f.hom.naturality k) }

variable {X Y : CochainComplex.Plus (Sheaf J (ModuleCat.{u+1} R))}
  (e : (underlying R J).mapCochainComplexPlus.obj X ≅
    (underlying R J).mapCochainComplexPlus.obj Y)

/-- The underlying chain isomorphism intertwines the scalar actions. -/
def Equivariant : Prop := ∀ (i : ℤ) (r : R),
  e.hom.hom.f i ≫ (action (Y.obj.X i) r).asHom =
    (action (X.obj.X i) r).asHom ≫ e.hom.hom.f i

/-- No condition on the action is needed if every scalar is an integer. -/
theorem equivariant_of_int (hi : Function.Surjective (Int.castRingHom R)) : Equivariant e := by
  intro i r
  obtain ⟨z, rfl⟩ := hi r
  exact commutes_cast (action (X.obj.X i)) (action (Y.obj.X i)) (e.hom.hom.f i) z

private def liftHom (he : Equivariant e) : X.obj ⟶ Y.obj where
  f i := linearize (e.hom.hom.f i) (he i)
  comm' i k _ := by
    apply (forgetAction.{u+1} J R).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact e.hom.hom.comm i k

private theorem liftHom_map (he : Equivariant e) :
    ((V).mapHomologicalComplex _).map (liftHom e he) = e.hom.hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  rfl

/-- Reconstruct the linear isomorphism degree by degree. -/
def liftIso (he : Equivariant e) : X ≅ Y := by
  have : (V).ReflectsIsomorphisms := reflectsForgetAction.{u+1} J R
  have : IsIso (((V).mapHomologicalComplex _).map (liftHom e he)) := by
    rw [liftHom_map]
    exact (ObjectProperty.ι _).map_isIso e.hom
  have := isIso_of_reflects_iso (liftHom e he) ((V).mapHomologicalComplex _)
  exact ObjectProperty.isoMk _ (asIso (liftHom e he))

theorem liftIso_map (he : Equivariant e) :
    (V).mapCochainComplexPlus.map (liftIso e he).hom = e.hom :=
  ObjectProperty.hom_ext _ (liftHom_map e he)

end

section

variable (S : GlobalCrystallineSituation.{u})
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)
local notation "ep" => Iso.trans (complexForget hO) (Iso.symm (modelForget hO))

/-- The two descriptions of the same scalar action, expressed through
the public forgetful identifications of the sheaf complexes. -/
@[expose] def ActionCompatible : Prop := Equivariant (ep)

/-- The scalar action on both presentations is induced by multiplication by
the section of the base scalar on each thickening. -/
theorem actionCompatible : ActionCompatible S :=
  fun i a => (modelForget_action hO a i).symm

theorem actionCompatible_of_int (hi : Function.Surjective (Int.castRingHom Γ(S.S.scheme, ⊤))) :
    ActionCompatible S :=
  equivariant_of_int (ep) hi

/-- The linear presentation of the actual crystalline de Rham complex. -/
def presentation (hs : ActionCompatible S) : complex hO ≅ model hO :=
  liftIso (ep) hs

theorem presentation_forget (hs : ActionCompatible S) :
    (underlying Γ(S.S.scheme, ⊤) (smallTopology S)).mapCochainComplexPlus.map
        (presentation S hs).hom ≫ (modelForget hO).hom = (complexForget hO).hom := by
  erw [show presentation S hs = liftIso (ep) hs from rfl, liftIso_map (ep) hs]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
