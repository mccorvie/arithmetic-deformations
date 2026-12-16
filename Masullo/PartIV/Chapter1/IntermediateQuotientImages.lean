module

public import Masullo.PartIV.Chapter1.IntermediateQuotientCompletion
public import Masullo.PartIV.Chapter1.IntermediateQuotientSpecialization
import Masullo.PartIV.Chapter1.IntermediateQuotientImages_Imports

/-! Complete §IV.1.8 (2026-12-13), the image table and the continuous comparison, p. 401. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "K" => D.w.w.adicCompletion H
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Ehat" => Hat Eˣ
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

local notation "GH" => Gal(AlgebraicClosure H / H)
variable {A : ClosureData D} (p : Points M A) (b : Above A) (w : Reduction D)

section Global

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete (IV.1.8.5.2) (iv:mapstable), p. 401, row 1.
The geometric generic group before completion loses its root inertia. -/
theorem image_global_geometric :
    Set.range (fun γ ↦ arithPiToProd F H H Ω (genericPiMap F H H (AlgebraicClosure H) Ω γ)) =
      ({1} : Set GH) ×ˢ (Set.univ : Set Dhat) := by
  have hrange := (iInf_arithPi_range_eq F H Ω).2
  let f := arithPiToProd F H H Ω
  have hf := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1.surjective
  ext ⟨s, d⟩
  constructor
  · rintro ⟨γ, hγeq⟩
    have hγ : genericPiMap F H H (AlgebraicClosure H) Ω γ ∈
        (arithPiToGal F H H Ω).toMonoidHom.ker := by
      rw [← hrange]
      exact ⟨γ, rfl⟩
    exact ⟨(congrArg Prod.fst hγeq).symm.trans (MonoidHom.mem_ker.mp hγ), Set.mem_univ _⟩
  · rintro ⟨hs, _⟩
    obtain ⟨β, hβ⟩ := hf (s, d)
    have hβker : β ∈ (arithPiToGal F H H Ω).toMonoidHom.ker :=
      (congrArg Prod.fst hβ).trans (Set.mem_singleton_iff.mp hs)
    rw [← hrange] at hβker
    obtain ⟨γ, hγ⟩ := hβker
    exact ⟨γ, (congrArg f hγ).trans hβ⟩

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 2. From 𝒳_H to 𝒳. -/
theorem image_global_arithmetic (M : IntegralModel c) :
    Set.range (fun γ ↦ globalCoordinates M Ω (genericToIntegralPi M H Ω γ)) =
      (Set.univ : Set ΠB) ×ˢ (Set.univ : Set Dhat) := by
  have h : Function.Surjective (globalCoordinates M Ω) :=
    (integralPiToProd_spec M Ω).1.surjective
  rw [Set.univ_prod_univ]
  exact Set.range_eq_univ.mpr (h.comp (arithToIntegralPi_H_surjective M Ω))

end Global

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 3. W_C to the larger
generic locus by the composite through W_η. -/
theorem image_geom_large :
    Set.range ((decompositionMap b p).comp (fromC p)) =
      ({1} : Set GH) ×ˢ (Set.univ : Set Dhat) := by
  have h (γ : Aut (fiber p.pc)) : decompositionMap b p (fromC p γ) = (1, scalar p.pc γ) := by
    have hpair := (intergroup_apply p .arith (fromC p γ)).symm.trans (generic_horizontal p γ)
    have hr : rightPi (point p .arith) (fromC p γ) = p.fromC (rightPi p.pc γ) :=
      congrArg Prod.fst hpair
    have hc := (congrArg p.genericProjection hr).trans
      (p.geometric_coefficients (rightPi p.pc γ))
    have hd := congrArg Prod.snd hpair
    exact Prod.ext ((congrArg (jw b) hc).trans (map_one (jw b))) hd
  ext ⟨s, d⟩
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨(congrArg Prod.fst ((h γ).symm.trans hγ)).symm, Set.mem_univ _⟩
  · rintro ⟨hs, _⟩
    have hd : (1, d) ∈ Set.range (leftPi b.reduction p .geom) := by
      rw [left_image]
      exact ⟨⟨1, map_one _⟩, Set.mem_univ _⟩
    obtain ⟨γ, hγ⟩ := hd
    have hscalar := congrArg Prod.snd hγ
    exact ⟨γ, (h γ).trans (Prod.ext hs.symm hscalar)⟩

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 4. W_η to the larger generic locus. -/
theorem image_arith_large :
    Set.range (decompositionMap b p) =
      (decompositionGroup b : Set GH) ×ˢ (Set.univ : Set Dhat) := by
  ext ⟨s, d⟩
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨p.genericProjection (rightPi (point p .arith) γ),
      congrArg Prod.fst hγ⟩, Set.mem_univ _⟩
  · rintro ⟨⟨t, ht⟩, _⟩
    obtain ⟨e⟩ := localComparison p
    let γ₀ := e.overK.symm (1, t)
    have h₀ : p.genericProjection γ₀ = t :=
      (e.coefficientsK γ₀).symm.trans (congrArg Prod.snd (e.overK.apply_symm_apply (1, t)))
    obtain ⟨δ, hδ⟩ := thetaC_surjective p
      ((thetaY p .arith γ₀)⁻¹ * lambdaV F D.v d)
    let γ := γ₀ * p.fromC δ
    have htγ : p.genericProjection γ = t := by
      exact (map_mul _ _ _).trans (by rw [h₀, p.geometric_coefficients δ, mul_one])
    have hd : thetaY p .arith γ = lambdaV F D.v d := by
      have hδ' : thetaY p .arith (p.fromC δ) =
          (thetaY p .arith γ₀)⁻¹ * lambdaV F D.v d := hδ
      exact (map_mul _ _ _).trans (by rw [hδ', mul_inv_cancel_left])
    let x : middle p .arith := ⟨(γ, d), (mem_middle p .arith (γ, d)).2 hd⟩
    refine ⟨(intergroup p .arith).symm x, ?_⟩
    rw [decomposition_apply b e x]
    exact Prod.ext ((congrArg (jw b) ((e.coefficientsK γ).trans htγ)).trans ht) rfl

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 5. W_C to 𝒳. -/
theorem image_geom :
    Set.range (leftPi w p .geom) = ({1} : Set ΠB) ×ˢ (Set.univ : Set Dhat) := by
  rw [left_image]
  congr 1
  exact Set.range_eq_singleton (coefficient_geom w p)

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 5. W on the geometric special fibre to 𝒳. -/
theorem image_bar :
    Set.range (leftPi w p .bar) = ({1} : Set ΠB) ×ˢ (Set.univ : Set Dhat) := by
  rw [left_image]
  congr 1
  exact Set.range_eq_singleton (coefficient_bar w p)

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 6. W_η to 𝒳. -/
theorem image_arith :
    Set.range (leftPi w p .arith) = (residualGroup w : Set ΠB) ×ˢ (Set.univ : Set Dhat) := by
  obtain ⟨e⟩ := localComparison p
  rw [left_image]
  congr 1
  change Set.range (coefficient w p .arith) = Set.range (delta w)
  have h : ∀ γ, coefficient w p .arith γ = delta w (res A (e.overK γ).2) :=
    coefficient_arith w p e
  rw [funext h]
  exact ((res_surjective A).comp (Prod.snd_surjective.comp e.overK.surjective)).range_comp _

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 6. W_w to 𝒳. -/
theorem image_disc :
    Set.range (leftPi w p .disc) = (residualGroup w : Set ΠB) ×ˢ (Set.univ : Set Dhat) := by
  obtain ⟨e⟩ := localComparison p
  rw [left_image]
  congr 1
  change Set.range (coefficient w p .disc) = Set.range (delta w)
  rw [funext (coefficient_disc w p e)]
  exact (Prod.snd_surjective.comp e.overV.surjective).range_comp _

/-- Paper: Complete (IV.1.8.5.2), p. 401, row 6. W_s to 𝒳. -/
theorem image_closed :
    Set.range (leftPi w p .closed) = (residualGroup w : Set ΠB) ×ˢ (Set.univ : Set Dhat) := by
  obtain ⟨e⟩ := localComparison p
  rw [left_image]
  congr 1
  change Set.range (coefficient w p .closed) = Set.range (delta w)
  rw [funext (coefficient_closed w p e)]
  exact (Prod.snd_surjective.comp e.overSpecial.surjective).range_comp _

/-- Paper: Complete IV.1.8.5, p. 401. Passing from the large locus to 𝒳
restricts the coefficient to the extension unramified at every finite place. -/
theorem discrete_specialization (γ : Aut (fiber (point p .arith))) :
    letI := maximalUnramifiedExtension_normal (H := H)
    let x := decompositionMap b p γ
    leftPi b.reduction p .closed (arithSpec p γ) =
      (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) x.1, x.2) := by
  let _ := maximalUnramifiedExtension_normal (H := H)
  obtain ⟨e⟩ := localComparison p
  have h := arithSpec_apply p e γ
  have hcoeff : (e.overSpecial (rightPi (point p .closed) (arithSpec p γ))).2 =
      res A (e.overK (rightPi (point p .arith) γ)).2 :=
    congrArg (fun u ↦ u.1.2) h
  have hscalar := congrArg Prod.snd h
  refine Prod.ext ?_ hscalar
  show coefficient b.reduction p .closed (rightPi (point p .closed) (arithSpec p γ)) =
    AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H)
      (jw b (p.genericProjection (rightPi (point p .arith) γ)))
  exact (coefficient_closed b.reduction p e (rightPi (point p .closed) (arithSpec p γ))).trans
    ((congrArg (delta b.reduction) (hcoeff.trans (congrArg (res A)
      (e.coefficientsK (rightPi (point p .arith) γ))))).trans
      (jw_unramified b (p.genericProjection (rightPi (point p .arith) γ))).symm)

/-- Paper: Complete IV.1.8.5, p. 401. Continuous comparison into the
quotient of the large generic group with scalar factor the local completion. -/
@[expose] def continuousMap (b : Above A) (p : Points M A) :
    Aut p.η →ₜ* GH × Ehat :=
  ((jw b).comp p.genericProjection).prod (thetaY p .arith)

/-- Paper: Complete IV.1.8.5, p. 401. Continuity at v on the large
locus is tested on its completed family, before extending the action. -/
@[expose] def largeAtV (M : IntegralModel c) (D : Place g) : ObjectProperty (LargeGenericCover M) :=
  fun Y ↦ (largeFamily (B := generic D) (Or.inl rfl) Y).ContinuousAction

section

private theorem large_lift (M : IntegralModel c) (D : Place g) :
    ∃ T : (largeAtV M D).FullSubcategory ⥤ Cover M (Zη D),
      Nonempty (T ⋙ right M (generic D) ≅
        (largeAtV M D).ι ⋙ largePull M (B := generic D) (Or.inl rfl)) := by
  let R := (denseMap (generic D)).restrict M
  let _ : R.IsEquivalence := dense M (B := generic D) (Or.inr (Or.inl rfl))
  let forgetDescent : Cover M (Zv (generic D)) ⥤ W M (generic D) :=
    { obj := fun Y ↦ ⟨Y.toFamily, Y.descent.cartesian, Y.descent.identity, Y.descent.composition⟩
      map := fun f ↦ ⟨f.app, f.natural⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let L : (largeAtV M D).FullSubcategory ⥤ Cover M (Zv (generic D)) :=
    { obj := fun Y ↦
        let Z := largeObj (B := generic D) (Or.inl rfl) Y.obj
        ⟨Z.toFamily, ⟨Z.cartesian, Z.identity, Z.composition, Y.property⟩⟩
      map := fun f ↦ ⟨fun U ↦ f.hom.app (toLarge (Or.inl rfl) U), large_natural (Or.inl rfl) f.hom⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  refine ⟨L ⋙ R.inv, ⟨?_⟩⟩
  exact Functor.associator L R.inv (R ⋙ forgetDescent) ≪≫
    Functor.isoWhiskerLeft L ((Functor.associator R.inv R forgetDescent).symm ≪≫
      Functor.isoWhiskerRight R.asEquivalence.counitIso forgetDescent ≪≫ forgetDescent.leftUnitor)

private theorem induced_pullback_factorization {C₀ C₁ C₂ C₃ : Type 1}
    [Category.{1} C₀] [Category.{1} C₁] [Category.{1} C₂] [Category.{1} C₃]
    (j : C₀ ⥤ C₁) (L : C₁ ⥤ C₂) (R : C₃ ⥤ C₂) (T : C₀ ⥤ C₃)
    {Φ : C₁ ⥤ FintypeCat.{0}} {Ψ : C₂ ⥤ FintypeCat.{0}}
    (a : Φ ≅ L ⋙ Ψ) (ρ : T ⋙ R ≅ j ⋙ L) :
    ∃ path : j ⋙ Φ ≅ T ⋙ (R ⋙ Ψ), ∀ γ : Aut Ψ,
      induced T path (induced R (Iso.refl (R ⋙ Ψ)) γ) =
        induced j (Iso.refl (j ⋙ Φ)) (induced L a γ) := by
  let path := Functor.isoWhiskerLeft j a ≪≫ (Functor.associator j L Ψ).symm ≪≫
    Functor.isoWhiskerRight ρ.symm Ψ ≪≫ Functor.associator T R Ψ
  refine ⟨path, fun γ ↦ ?_⟩
  simp only [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  have hn := γ.asIso.hom.naturality (ρ.inv.app X)
  simp only [path, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Iso.symm_inv,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc]
  rw [reassoc_of% hn, ← Ψ.map_comp_assoc, Iso.inv_hom_id_app, Ψ.map_id ((j ⋙ L).obj X)]
  exact congrArg (fun f ↦ a.hom.app (j.obj X) ≫ γ.asIso.hom.app (L.obj (j.obj X)) ≫ f)
    (Category.id_comp (a.inv.app (j.obj X)))

end

section Quotient

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete IV.1.8.5, p. 401. Identification of the continuous
quotient of the large generic group. Only the scalar factor changes. -/
theorem large_quotient (M : IntegralModel c) (D : Place g) :
    let j := (largeAtV M D).ι
    let Φ := largeGenericFiberFunctor M Ω
    let q := induced j (Iso.refl (j ⋙ Φ))
    Function.Surjective q ∧ ∃! e : Aut (j ⋙ Φ) ≃ₜ* GH × Hat (D.v.adicCompletion F)ˣ, ∀ γ,
      e (q γ) = ((largeCoordinates Ω M γ).1, lambdaV F D.v (largeCoordinates Ω M γ).2) :=
  by sorry

/-- Paper: Complete IV.1.8.5, p. 401. Extension of the completed
permutation actions on the large locus induces the continuous comparison.
The equality on all loops specifies the same quotient coordinates as above. -/
theorem continuous_pullback :
    let j := (largeAtV M D).ι
    let Φ := largeGenericFiberFunctor M Ω
    ∃ (T : (largeAtV M D).FullSubcategory ⥤ Cover M (Zη D))
      (_ : T ⋙ right M (generic D) ≅ j ⋙ largePull M (B := generic D) (Or.inl rfl))
      (path : j ⋙ Φ ≅ T ⋙ p.η) (e : Aut (j ⋙ Φ) ≃ₜ* GH × Ehat),
      (∀ γ, e (induced j (Iso.refl (j ⋙ Φ)) γ) =
        ((largeCoordinates Ω M γ).1, lambdaV F D.v (largeCoordinates Ω M γ).2)) ∧
      ∀ γ, e (induced T path γ) = continuousMap b p γ := by
  intro j Φ
  let L := largePull M (B := generic D) (Or.inl rfl)
  let R := right M (generic D)
  obtain ⟨T, ⟨ρ⟩⟩ := large_lift M D
  obtain ⟨a, ha⟩ := decomposition b Ω p
  obtain ⟨path, hpath⟩ := induced_pullback_factorization j L R T a ρ
  obtain ⟨_, e, he, _⟩ := large_quotient Ω M D
  refine ⟨T, ρ, path, e, he, fun γ ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := right_surjective p .arith γ
  let f : Aut p.η →ₜ* Aut (j ⋙ Φ) := induced T path
  have hfactor := (congrArg f hδ).symm.trans (hpath δ)
  have hcompat : continuousMap b p (rightPi (point p .arith) δ) =
      ((decompositionMap b p δ).1, lambdaV F D.v (decompositionMap b p δ).2) :=
    Prod.ext rfl (compatibility p .arith δ)
  calc
    e (induced T path γ) =
        ((largeCoordinates Ω M (induced L a δ)).1,
          lambdaV F D.v (largeCoordinates Ω M (induced L a δ)).2) :=
      (congrArg e hfactor).trans (he (induced L a δ))
    _ = ((decompositionMap b p δ).1, lambdaV F D.v (decompositionMap b p δ).2) :=
      congrArg (Prod.map id (lambdaV F D.v)) (ha δ)
    _ = continuousMap b p γ := hcompat.symm.trans (congrArg (continuousMap b p) hδ)

end Quotient

/-- Paper: Complete IV.1.8.5, p. 401. Quotient by continuity commutes with completion. -/
theorem continuous_square (γ : Aut (fiber (point p .arith))) :
    continuousMap b p (rightPi (point p .arith) γ) =
      ((decompositionMap b p γ).1, lambdaV F D.v (decompositionMap b p γ).2) := by
  exact Prod.ext rfl (compatibility p .arith γ)

/-- Paper: Complete IV.1.8.5, p. 401. Coefficient specialization in
continuous coordinates also leaves the full scalar coordinate unchanged. -/
theorem continuous_specialization (γ : Aut p.η) :
    letI := maximalUnramifiedExtension_normal (H := H)
    let x := continuousMap b p γ
    localAtV b.reduction p .closed (p.specialize γ) =
      (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) x.1, x.2) := by
  let _ := maximalUnramifiedExtension_normal (H := H)
  have hspec := p.specialize_spec γ
  have hcoeff := p.coefficient_residue γ
  have hjw := jw_unramified b (p.genericProjection γ)
  refine Prod.ext ?_ (congrArg (theta p) hspec)
  show delta b.reduction (p.integralProjection (p.fromS (p.specialize γ))) =
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (jw b (p.genericProjection γ))
  exact (congrArg (fun z ↦ delta b.reduction (p.integralProjection z)) hspec).trans
    ((congrArg (delta b.reduction) hcoeff).trans hjw.symm)

/-- Paper: Complete IV.1.8.5, p. 401. Continuous image in row 3. -/
theorem continuous_geom_large :
    Set.range ((continuousMap b p).comp p.fromC) =
      ({1} : Set GH) ×ˢ (Set.univ : Set Ehat) := by
  have h (γ : Aut p.pc.fiber) : continuousMap b p (p.fromC γ) = (1, thetaC p γ) := by
    have hcoeff := congrArg (jw b) (p.geometric_coefficients γ)
    exact Prod.ext (hcoeff.trans (map_one (jw b))) rfl
  ext ⟨s, d⟩
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨(congrArg Prod.fst ((h γ).symm.trans hγ)).symm, Set.mem_univ _⟩
  · rintro ⟨hs, _⟩
    obtain ⟨γ, hγ⟩ := thetaC_surjective p d
    exact ⟨γ, (h γ).trans (Prod.ext hs.symm hγ)⟩

section

private theorem range_after_scalar_quotient {α β X Y Z : Type*}
    {f : α → X × Y} {k : β → X × Z} {q : α → β} {l : Y → Z} {S : Set X}
    (hq : Function.Surjective q) (hl : Function.Surjective l)
    (h : ∀ a, k (q a) = Prod.map id l (f a))
    (hf : Set.range f = S ×ˢ Set.univ) :
    Set.range k = S ×ˢ Set.univ := by
  have heq : k ∘ q = Prod.map id l ∘ f := funext h
  rw [← hq.range_comp k, heq, Set.range_comp, hf, Set.prodMap_image_prod,
    Set.image_id, Set.image_univ, Set.range_eq_univ.mpr hl]

end

/-- Paper: Complete IV.1.8.5, p. 401. Continuous image in row 4. -/
theorem continuous_arith_large :
    Set.range (continuousMap b p) =
      (decompositionGroup b : Set GH) ×ˢ (Set.univ : Set Ehat) := by
  exact range_after_scalar_quotient (right_surjective p .arith)
    (lambdaV_surjective D.v) (continuous_square p b) (image_arith_large p b)

section

private theorem localAtV_range_of_left_image (i : Locus) (S : Set ΠB)
    (h : Set.range (leftPi w p i) = S ×ˢ (Set.univ : Set Dhat)) :
    Set.range (localAtV w p i) = S ×ˢ (Set.univ : Set Ehat) := by
  exact range_after_scalar_quotient (f := leftPi w p i) (right_surjective p i)
    (lambdaV_surjective D.v)
    (fun γ ↦ Prod.ext rfl (compatibility p i γ)) h

end

/-- Paper: Complete IV.1.8.5, p. 401. Continuous images in row 5. -/
theorem continuous_geometric (i : Locus) (hi : i = .geom ∨ i = .bar) :
    Set.range (localAtV w p i) = ({1} : Set ΠB) ×ˢ (Set.univ : Set Ehat) := by
  apply localAtV_range_of_left_image p w i
  rcases hi with rfl | rfl
  · exact image_geom p w
  · exact image_bar p w

/-- Paper: Complete IV.1.8.5, p. 401. Continuous images in row 6. -/
theorem continuous_arithmetic (i : Locus) (hi : i = .arith ∨ i = .disc ∨ i = .closed) :
    Set.range (localAtV w p i) = (residualGroup w : Set ΠB) ×ˢ (Set.univ : Set Ehat) := by
  apply localAtV_range_of_left_image p w i
  rcases hi with rfl | rfl | rfl
  · exact image_arith p w
  · exact image_disc p w
  · exact image_closed p w

/-- Paper: Complete IV.1.8.5, p. 401. The signed scalar coordinate,
with arithmetic reciprocity and the negative degree of the residue action. -/
theorem continuous_formula (e : Pinned p) (σ : GE) (s : GK) :
    continuousMap b p (e.overK.symm (σ, s)) =
      (jw b s, (localReciprocity F D.v).symm (ab σ) * xiPowers c D ((degree D (res A s))⁻¹)) :=
  by
  have h := e.coefficientsK (e.overK.symm (σ, s))
  rw [e.overK.apply_symm_apply] at h
  exact Prod.ext (congrArg (jw b) h.symm) (scalar_arithmetic e σ s)

/-- Paper: Complete IV.1.8.5, p. 401. Kernel with target the large
generic locus, before quotienting out finite-place inertia. -/
theorem continuous_kernel (e : Pinned p) :
    (continuousMap b p).toMonoidHom.ker.map e.overK.toMulEquiv.toMonoidHom =
      (commutator GE).topologicalClosure.prod (⊥ : Subgroup GK) := by
  ext ⟨σ, s⟩
  rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, Subgroup.mem_prod, Subgroup.mem_bot]
  have hσ : ab σ = 1 ↔ σ ∈ (commutator GE).topologicalClosure := QuotientGroup.eq_one_iff _
  constructor
  · intro h
    have hvalue := (continuous_formula p b e σ s).symm.trans h
    have hs : s = 1 :=
      (jw_injective b) ((congrArg Prod.fst hvalue).trans (map_one (jw b)).symm)
    have hd : (localReciprocity F D.v).symm (ab σ) = 1 := by
      simpa only [hs, map_one, inv_one, mul_one, Prod.snd_one] using congrArg Prod.snd hvalue
    exact ⟨hσ.mp ((localReciprocity F D.v).symm.injective
      (hd.trans (map_one (localReciprocity F D.v).symm).symm)), hs⟩
  · rintro ⟨hcomm, rfl⟩
    exact (continuous_formula p b e σ 1).trans (by
      simp only [hσ.mpr hcomm, map_one, inv_one, mul_one, Prod.one_eq_mk])

end Masullo.PartIV.Chapter1.IntermediateQuotient
