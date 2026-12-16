module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenForms
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Step
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Lift

/-! Comparing pullback on the open PD forms with geometric pullback of ordinary forms. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition CrystallineThickening

universe u

section Pullback

variable {S T : GlobalCrystallineSituation.{u}} (σ : SiteChange S T)
  (A : CrystallineThickening S)

local notation "j" => smallChangeBase S T (SiteChange.base σ) (SiteChange.fibre σ) (SiteChange.comm σ)
local notation "A'" => Functor.obj j A

/-- The universal transition carries each divided-power generator to the
generator of the same functions over the smaller base. -/
theorem exterior_gen (d : ℕ) (x : Fin (d+1) → crysFormRing T (A').obj) :
    exterior σ A d (crysGen T (A').obj d x) =
      crysGen S A.obj d (sameRing σ A ∘ x) := by
  unfold crysGen
  rw [map_smulₛₗ, exterior_wedge]
  exact congrArg ((sameRing σ A (x 0)) • ·)
    (congrArg (exteriorPower.ιMulti _ d) (funext fun i => omegaLinear_d σ A (x i.succ)))

/-- Applying the base change of exterior powers after a PD pullback
takes generators to the images of all their functions. -/
theorem exterior_pull {B : CrystallineThickening T} (l : A' ⟶ B) {d : ℕ}
    (x : Fin (d+1) → crysFormRing T B.obj) :
    exterior σ A d (GlobalCrystallineSituation.crysFormMap T l.hom (crysGen T B.obj d x)) =
      crysGen S A.obj d (fun i => sameRing σ A (GlobalCrystallineSituation.crysRingMap T l.hom (x i))) := by
  exact (congrArg (exterior σ A d) (GlobalCrystallineSituation.crysFormMap_crysGen T l.hom x)).trans
    (exterior_gen σ A d _)

private theorem open_square {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : X.Opens) (V : Y.Opens) (h : U ≤ f ⁻¹ᵁ V)
    (k : U.toScheme ⟶ V.toScheme) (hk : k ≫ V.ι = U.ι ≫ f) :
    openTopRes V ≫ k.appTop = f.appLE V U h ≫ openTopRes U := by
  have ht : k.appTop = k.appLE ⊤ ⊤ le_top := k.app_eq_appLE
  unfold openTopRes
  erw [ht, Scheme.Hom.appLE_comp_appLE k V.ι V ⊤ ⊤ V.ι_preimage_self.ge le_top, Scheme.Hom.appLE_comp_appLE]
  congr 1

private theorem arrow_comp {P Q : CrystallineThickening T} (b : P ⟶ Q)
    (U₀ : P.obj.thickening.target.scheme.Opens) (V₀ : Q.obj.thickening.target.scheme.Opens)
    (i : U₀ ≤ b.hom.targetHom.hom ⁻¹ᵁ V₀) :
    (restrictOpenLE P i ≫ restrictOpenMap b V₀) ≫ Q.restrictOpenHom V₀ =
      P.restrictOpenHom U₀ ≫ b := by
  rw [Category.assoc, restrictOpenMap_restrictOpenHom, restrictOpenLE_restrictOpenHom_assoc]

variable {B : CrystallineThickening T}
  (a : (smallChangeBase S T σ.base σ.fibre σ.comm).obj A ⟶ B)
  (U : A.obj.thickening.target.scheme.Opens) (V : B.obj.thickening.target.scheme.Opens)

/-- The map of the restricted crystalline thickenings covering the given
map of ambient schemes. -/
@[expose] def openArrow (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V) :
    (j).obj (A.restrictOpen U) ⟶ B.restrictOpen V :=
  restrictOpenLE (A') h ≫ restrictOpenMap a V

/-- Restricting an ordinary function to a chart commutes with PD pullback. -/
theorem openArrow_apply (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V)
    (x : Γ(B.obj.thickening.target.scheme, V)) :
    sameRing σ (A.restrictOpen U) (GlobalCrystallineSituation.crysRingMap T (openArrow σ A a U V h).hom
      (openEquiv B V x)) =
    openEquiv A U (a.hom.targetHom.hom.appLE V U h x) := by
  have hk : openArrow σ A a U V h ≫ B.restrictOpenHom V = (A').restrictOpenHom U ≫ a := by
    exact arrow_comp a U V h
  exact ConcreteCategory.congr_hom (open_square a.hom.targetHom.hom U V h
    (openArrow σ A a U V h).hom.targetHom.hom
    (congrArg (fun l => l.hom.targetHom.hom) hk)) x

/-- Changing sites and pulling back the generators of the affine PD complex
agrees with the scheme-theoretic map on all the functions. -/
theorem openArrow_gen (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V)
    {d : ℕ} (x : Fin (d+1) → Γ(B.obj.thickening.target.scheme, V)) :
    exterior σ (A.restrictOpen U) d (GlobalCrystallineSituation.crysFormMap T (i := d) (openArrow σ A a U V h).hom
      (crysGen T (B.obj.restrictOpen V) d (openEquiv B V ∘ x))) =
    crysGen S (A.obj.restrictOpen U) d
      (fun i => openEquiv A U (a.hom.targetHom.hom.appLE V U h (x i))) := by
  refine (exterior_pull σ (A.restrictOpen U) (openArrow σ A a U V h) (openEquiv B V ∘ x)).trans ?_
  exact congrArg (crysGen S _ d) (funext fun i => openArrow_apply σ A a U V h (x i))

variable {R L : Type u} [CommRing R] [CommRing L]
  (e : R ≃+* Γ(S.S.scheme, ⊤)) (e' : L ≃+* Γ(T.S.scheme, ⊤))

/-- The map on PD forms of an open, before adjoining the structure coefficient. -/
@[expose] def openAction (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V) (d : ℕ) :
    pdTerm (B.obj.restrictOpen V) e' d →+ pdTerm (A.obj.restrictOpen U) e d :=
  (exterior σ (A.restrictOpen U) d).toAddMonoidHom.comp
    (GlobalCrystallineSituation.crysFormMap T (i := d) (openArrow σ A a U V h).hom)

/-- Formula on generators, expressed in arbitrary base coordinates. -/
theorem openAction_gen (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V)
    {d : ℕ} (x : Fin (d+1) → Γ(B.obj.thickening.target.scheme, V)) :
    openAction σ A a U V e e' h d
        (crysGen T (B.obj.restrictOpen V) d (openEquiv B V ∘ x)) =
      (crysGen S (A.obj.restrictOpen U) d
        (fun i => openEquiv A U (a.hom.targetHom.hom.appLE V U h (x i))) :
          pdTerm (A.obj.restrictOpen U) e d) :=
  openArrow_gen σ A a U V h x

end Pullback

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
