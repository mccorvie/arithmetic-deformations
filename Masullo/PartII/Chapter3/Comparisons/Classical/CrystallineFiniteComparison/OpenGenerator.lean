module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.GeometricStep

/-! Compatibility on the actual crystalline opens of the chosen liftings. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

section Generators

open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition

variable {S T : GlobalCrystallineSituation.{u}} (A : CrystallineThickening S)
  {R L : Type u} [CommRing R] [CommRing L] (e : R ≃+* Γ(S.S.scheme, ⊤))
  (U : A.obj.thickening.target.scheme.Opens)

/-- The generator of PD forms defined by an ordered tuple of functions on the open. -/
public def openGenerator (d : ℕ) (x : Fin (d+1) → Γ(A.obj.thickening.target.scheme, U)) :
    pdTerm (A.obj.restrictOpen U) e d :=
  crysGen S (A.obj.restrictOpen U) d (openEquiv A U ∘ x)

variable (σ : SiteChange S T) {B : CrystallineThickening T}
  (a : (smallChangeBase S T σ.base σ.fibre σ.comm).obj A ⟶ B)
  (V : B.obj.thickening.target.scheme.Opens) (e' : L ≃+* Γ(T.S.scheme, ⊤))

/-- Pullback and base change on generators, with ambient sections as coordinates. -/
public theorem openGenerator_pull (h : U ≤ a.hom.targetHom.hom ⁻¹ᵁ V)
    {d : ℕ} (x : Fin (d+1) → Γ(B.obj.thickening.target.scheme, V)) :
    openAction σ A a U V e e' h d (openGenerator B e' V d x) =
      openGenerator A e U d (fun i => a.hom.targetHom.hom.appLE V U h (x i)) := by
  exact openAction_gen σ A a U V e e' h x

variable (Z : Situation07MW S)

/-- The open comparison sends ordinary wedges to the corresponding generators. -/
public theorem openComparison_generator {J : Type u} [Category.{u} J] (r : J ⥤ Z.Y.Opensᵒᵖ)
    (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (D : J ⥤ CommAlgCat.{u} R)
    (t : ∀ c, D.obj c ≃+* Γ(Z.Y, (r.obj c).unop))
    (ht : ∀ c (x : R), t c (algebraMap R (D.obj c) x) =
      (Z.toBase.appLE ⊤ (r.obj c).unop le_top) (e x))
    (hn : ∀ {c d} (f : c ⟶ d) (x : D.obj c),
      t d (D.map f x) = Z.Y.presheaf.map (r.map f) (t c x)) (c : J) (n : ℕ) (x : Fin (n+1) → D.obj c) :
    ((openComparison e Z r hr D t ht hn).hom.app c).f n (wedge R x) =
      openGenerator Z.crystallineThickening e (r.obj c).unop n (t c ∘ x) := by
  exact openComparison_wedge e Z r hr D t ht hn c n x

end Generators

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
