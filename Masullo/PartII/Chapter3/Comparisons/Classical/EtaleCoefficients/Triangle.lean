module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections

/-! The coefficient triangle for ADIV Theorem 5.5.1, both on right derived
sections and on the particular resolution models used in the affine statement. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Category Limits Pretriangulated
attribute [local instance] HasDerivedCategory.standard enoughInjectives

universe u

variable (η : Scheme.{u}) (p r : ℕ)

/-- Derived multiplication by `p` from level `r` to level `r + 1`. -/
@[expose] def includeMap : value η (p ^ r) ⟶ value η (p ^ (r + 1)) :=
  (derivedSections η).map (sheafSequence η p r).f

/-- Derived reduction from level `r + 1` to coefficients modulo `p`. -/
@[expose] def reduceMap : value η (p ^ (r + 1)) ⟶ value η p :=
  (derivedSections η).map (sheafSequence η p r).g

/-- Reduction on derived sections along the tower of coefficients. -/
@[expose] def transitionMap {r s : ℕ} (h : r ≤ s) : value η (p ^ s) ⟶ value η (p ^ r) :=
  (derivedSections η).map (sheafTransition η p h).τ₁

variable [NeZero p]

/-- The Bockstein obtained by deriving the extension of constant étale
sheaves with middle term `ℤ/p^(r+1)`. -/
@[expose] def boundary : value η p ⟶ (value η (p ^ r))⟦(1 : ℤ)⟧ :=
  derivedBoundary (sections η (Scheme.Etale.mk (𝟙 η))) (sheafSequence_shortExact η p r)

/-- Compatibility of the Bocksteins for all transitions down the tower. -/
theorem boundary_transition {r s : ℕ} (h : r ≤ s) :
    boundary η p s ≫ (transitionMap η p h)⟦(1 : ℤ)⟧' = boundary η p r := by
  have ht : boundary η p s ≫ (transitionMap η p h)⟦(1 : ℤ)⟧' =
      (derivedSections η).map (sheafTransition η p h).τ₃ ≫ boundary η p r :=
    derivedBoundary_naturality (sections η (Scheme.Etale.mk (𝟙 η)))
      (sheafSequence_shortExact η p s) (sheafSequence_shortExact η p r)
      (sheafTransition η p h)
  have hg := congrArg (fun f : coefficients η p ⟶ coefficients η p =>
    (derivedSections η).map f) (sheafTransition_τ₃ η p h)
  exact ht.trans ((congrArg (· ≫ boundary η p r)
    (hg.trans ((derivedSections η).map_id _))).trans (id_comp _))

/-- The canonical successive coefficient triangle in `D(Ab)`. -/
@[expose] def triangle : Triangle (DerivedCategory AddCommGrpCat.{u+1}) :=
  Triangle.mk (includeMap η p r) (reduceMap η p r) (boundary η p r)

theorem triangle_distinguished :
    triangle η p r ∈ distTriang (DerivedCategory AddCommGrpCat.{u+1}) :=
  derivedTriangle_distinguished (sections η (Scheme.Etale.mk (𝟙 η)))
    (sheafSequence_shortExact η p r)

section Models

variable {η} {O₁ O₂ O₃ : η.Etale}
  (I₁ : InjectiveResolution (coefficients η (p ^ r)))
  (I₂ : InjectiveResolution (coefficients η (p ^ (r + 1))))
  (I₃ : InjectiveResolution (coefficients η p))

/-- The connecting map on chosen resolutions, from sections with coefficients
modulo `p` to the shift of sections with coefficients modulo `p^r`. -/
@[expose] def modelBoundary (h₁ : IsTerminal O₁) (h₃ : IsTerminal O₃) :
    model I₃ O₃ ⟶ (model I₁ O₁)⟦(1 : ℤ)⟧ :=
  (modelIso I₃ h₃).hom ≫ boundary η p r ≫ (modelIso I₁ h₁).inv⟦(1 : ℤ)⟧'

section

private theorem shift_cancel {C : Type*} [Category* C] [HasShift C ℤ] {X Y Z W : C}
    (a : X ≅ Y) (b : Z ≅ W) (δ : W ⟶ Y⟦(1 : ℤ)⟧) :
    (b.hom ≫ δ ≫ a.inv⟦(1 : ℤ)⟧') ≫ a.hom⟦(1 : ℤ)⟧' = b.hom ≫ δ := by
  rw [assoc, assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, comp_id]

private theorem shift_change {C : Type*} [Category* C] [HasShift C ℤ] {X X' Y Z Z' W : C}
    (a : X ≅ Y) (a' : X' ≅ Y) (b : Z ≅ W) (b' : Z' ≅ W) (δ : W ⟶ Y⟦(1 : ℤ)⟧) :
    (b.hom ≫ δ ≫ a.inv⟦(1 : ℤ)⟧') ≫ (a ≪≫ a'.symm).hom⟦(1 : ℤ)⟧' =
      (b ≪≫ b'.symm).hom ≫ b'.hom ≫ δ ≫ a'.inv⟦(1 : ℤ)⟧' := by
  rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
    ← assoc, shift_cancel, assoc, assoc, Iso.inv_hom_id_assoc]

end

theorem modelBoundary_comp (h₁ : IsTerminal O₁) (h₃ : IsTerminal O₃) :
    modelBoundary p r I₁ I₃ h₁ h₃ ≫ (modelIso I₁ h₁).hom⟦(1 : ℤ)⟧' =
      (modelIso I₃ h₃).hom ≫ boundary η p r :=
  shift_cancel (modelIso I₁ h₁) (modelIso I₃ h₃) (boundary η p r)

/-- Any lifts of the identities between two sets of resolutions commute
with the connecting maps, even when the terminal charts change. -/
theorem modelBoundary_change {O₁' O₃' : η.Etale}
    {I₁' : InjectiveResolution (coefficients η (p ^ r))}
    {I₃' : InjectiveResolution (coefficients η p)}
    (h₁ : IsTerminal O₁) (h₃ : IsTerminal O₃) (h₁' : IsTerminal O₁') (h₃' : IsTerminal O₃')
    (a : I₁.Hom I₁' (𝟙 _)) (b : I₃.Hom I₃' (𝟙 _)) :
    modelBoundary p r I₁ I₃ h₁ h₃ ≫ (modelMap h₁ h₁' a)⟦(1 : ℤ)⟧' =
      modelMap h₃ h₃' b ≫ modelBoundary p r I₁' I₃' h₁' h₃' := by
  rw [modelMap_id, modelMap_id]
  exact shift_change (modelIso I₁ h₁) (modelIso I₁' h₁') (modelIso I₃ h₃)
    (modelIso I₃' h₃') (boundary η p r)

/-- The first two maps are given by cochain lifts. Each of the three vertices
may use its own terminal chart. -/
@[expose] def modelTriangle (h₁ : IsTerminal O₁) (h₂ : IsTerminal O₂) (h₃ : IsTerminal O₃) :
    Triangle (DerivedCategory AddCommGrpCat.{u+1}) :=
  Triangle.mk (modelMap h₁ h₂ (lift I₁ I₂ (sheafSequence η p r).f))
    (modelMap h₂ h₃ (lift I₂ I₃ (sheafSequence η p r).g))
    (modelBoundary p r I₁ I₃ h₁ h₃)

/-- The three comparisons assemble to an isomorphism of triangles. -/
def modelTriangleIso (h₁ : IsTerminal O₁) (h₂ : IsTerminal O₂) (h₃ : IsTerminal O₃) :
    modelTriangle p r I₁ I₂ I₃ h₁ h₂ h₃ ≅ triangle η p r :=
  Triangle.isoMk _ _ (modelIso I₁ h₁) (modelIso I₂ h₂) (modelIso I₃ h₃)
    (modelIso_naturality h₁ h₂ (lift I₁ I₂ (sheafSequence η p r).f))
    (modelIso_naturality h₂ h₃ (lift I₂ I₃ (sheafSequence η p r).g))
    (modelBoundary_comp p r I₁ I₃ h₁ h₃)

theorem modelTriangle_distinguished (h₁ : IsTerminal O₁) (h₂ : IsTerminal O₂)
    (h₃ : IsTerminal O₃) :
    modelTriangle p r I₁ I₂ I₃ h₁ h₂ h₃ ∈ distTriang (DerivedCategory AddCommGrpCat.{u+1}) :=
  isomorphic_distinguished _ (triangle_distinguished η p r) _
    (modelTriangleIso p r I₁ I₂ I₃ h₁ h₂ h₃)

end Models

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
