module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.FormsBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp

/-! Complete, Part II, Chapter 3.

ADIV v1, §5.4, p. 32 (Complete II.3.8.3.5, p. 210).
The affine de Rham specialization through the ordinary crystalline fibre.

Both the smooth lift over S and the Adams pullback over C come from R.
The comparison of forms uses the canonical tensor product base change
along the induced map from S to C. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable (p : Nat.Primes)
local notation "pIdeal" T => Ideal.span {(p.val : T)}
local notation "pComp" T => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)
local notation "η" T => completionUnit (pIdeal T) (Submodule.fg_span_singleton _)

section Completion

private theorem pCompletion_reflection (T : Type u) [CommRing T] :
    (∀ X, IsDerivedComplete (pIdeal T) ((pComp T).obj X)) ∧
    ∀ X E, IsDerivedComplete (pIdeal T) E → Function.Bijective
      (fun g : (pComp T).obj X ⟶ E => (η T).app X ≫ g) := by
  let h : (pIdeal T).FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection T
    (completionGenerators (pIdeal T) h).val
  rw [(completionGenerators (pIdeal T) h).property] at H
  exact H

variable {T U : Type u} [CommRing T] [CommRing U]

private def scalarAdjunction (f : T →+* U) :
    scalarExtension f ⊣ (ModuleCat.restrictScalars.{u} f).mapDerivedCategory :=
  let D := totalDerivedExtensionScalars.{u,u,0} f
  @derivedExtensionScalarsAdjunction.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived

-- On maps to a complete complex the extension of the unit is already universal.
private theorem precomp_extended_unit (f : T →+* U) (X : DerivedCategory (ModuleCat.{u} T))
    (Y : DerivedCategory (ModuleCat.{u} U)) (hY : IsDerivedComplete (pIdeal U) Y) :
    Function.Bijective (fun g : (scalarExtension f).obj ((pComp T).obj X) ⟶ Y =>
      (scalarExtension f).map ((η T).app X) ≫ g) := by
  let a := scalarAdjunction f
  have h : IsDerivedComplete (pIdeal T) ((ModuleCat.restrictScalars f).mapDerivedCategory.obj Y) := by
    rw [isDerivedComplete_restrictScalars_iff, Ideal.map_span, Set.image_singleton, map_natCast]
    exact hY
  apply (Function.Bijective.of_comp_iff' (a.homEquiv X Y).bijective _).mp
  simp only [Function.comp_def, a.homEquiv_naturality_left]
  exact ((pCompletion_reflection p T).2 X _ h).comp (a.homEquiv _ Y).bijective

/-- Derived p-completion after scalar extension inverts the source completion unit. -/
public theorem isIso_pCompletion_scalarExtension_unit (f : T →+* U)
    (X : DerivedCategory (ModuleCat.{u} T)) :
    IsIso ((pComp U).map ((scalarExtension f).map ((η T).app X))) := by
  let L := scalarExtension f
  let m := L.map ((η T).app X)
  let F := pComp U
  have H := pCompletion_reflection p U
  have test (Y : DerivedCategory (ModuleCat.{u} U)) (hY : IsDerivedComplete (pIdeal U) Y) :
      Function.Bijective (fun g : F.obj (L.obj ((pComp T).obj X)) ⟶ Y => F.map m ≫ g) := by
    apply (Function.Bijective.of_comp_iff' (H.2 (L.obj X) Y hY) _).mp
    have hn (g : F.obj (L.obj ((pComp T).obj X)) ⟶ Y) :
        (η U).app (L.obj X) ≫ F.map m ≫ g = m ≫ (η U).app _ ≫ g :=
      ((η U).naturality_assoc m g).symm
    simp only [Function.comp_def, hn]
    exact (precomp_extended_unit p f X Y hY).comp (H.2 _ Y hY)
  obtain ⟨g, hg : F.map m ≫ _ = 𝟙 _⟩ := (test _ (H.1 (L.obj X))).surjective (𝟙 _)
  refine ⟨g, hg, (test _ (H.1 _)).injective ?_⟩
  change F.map m ≫ g ≫ F.map m = F.map m ≫ 𝟙 _
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

private def scalarExtensionComp {W : Type u} [CommRing W] (f : T →+* U) (g : U →+* W)
    {k : T →+* W} (hk : g.comp f = k) :
    scalarExtension f ⋙ scalarExtension g ≅ scalarExtension k := by
  subst k
  exact totalDerivedExtensionScalarsComp.{u,0} f g

end Completion

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local instance instPrimeAdamsDeRham : Fact p.val.Prime := ⟨p.property⟩

section Coefficients

open TauCeti

private theorem frobenius_coeff (N : Normalization G) (a : A) :
    completedFrobenius p N (toCompletedBase G p a) = toCompletedBase G p (G.phi p a) := by
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  apply e.injective
  show e (e.symm (DeltaRing.frobenius p.val _ (e (algebraMap A _ a)))) =
    e (algebraMap A _ (G.phi p a))
  rw [e.apply_symm_apply, e.commutes, e.commutes, DeltaRing.frobenius_apply,
    G.completedDeltaRing_apply p (N.bounded p) a]
  simp only [GlobalPrism.phi, G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p a,
    map_add, map_pow, map_mul, map_natCast]

/-- The de Rham coefficient map factors through the crystalline base. Its
restriction along the ordinary map from A/I is exactly the Adams residue. -/
public theorem adams_deRham_factorization (N : Normalization G) :
    ∃ b : S →+* C, b.comp (Ideal.Quotient.mk IB) =
      (Ideal.Quotient.mk J).comp (completedFrobenius p N) ∧
      b.comp ρ = completedResidue G p := by
  let f := (Ideal.Quotient.mk J).comp (completedFrobenius p N)
  have h (a : A) : f (toCompletedBase G p a) = completedResidue G p (Ideal.Quotient.mk G.I a) := by
    rw [RingHom.comp_apply, frobenius_coeff, completedResidue_mk]
    rfl
  have hk : IB ≤ RingHom.ker f := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact RingHom.mem_ker.mpr ((h a).trans
      ((congrArg (completedResidue G p) (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero _)))
  let b := Ideal.Quotient.lift IB f (fun _ hx => hk hx)
  refine ⟨b, RingHom.ext fun x => ?_, RingHom.ext fun x => ?_⟩
  · exact Ideal.Quotient.lift_mk IB f (fun _ hx => hk hx)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, Ideal.quotientMap_mk]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (h a)

end Coefficients

section Affine

variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R}

/-- Paper: Complete §II.3.8.3. The completed de Rham comparison extends prismatic
coefficients along π ∘ φ. The underlying formal affine is the Adams pullback,
whose algebraic smooth model uses σₚ. -/
public theorem affine_deRham (D : MarkedDiagram (G := G) (R := R) N V p) (_hD : D.IsAdamsDiagonal) :
    let K := affineComplex (@MarkedDiagram.algebras A _ G R rRing rAlgebra N V p D)
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let T : Type u := TensorProduct A₀ C R
    Nonempty ((pComp C).obj ((scalarExtension ((Ideal.Quotient.mk J).comp (completedFrobenius p N))).obj K) ≅
      (pComp C).obj (DerivedCategory.Q.obj
        ((KaehlerDifferential.deRhamComplex C T).extend ComplexShape.embeddingUpNat))) := by
  let := (ρ).toAlgebra
  let := (completedResidue G p).toAlgebra
  obtain ⟨b, hb, hσ⟩ := adams_deRham_factorization p N
  obtain ⟨e⟩ := affine_crystalline_poincare D _hD
  let K := affineComplex D.algebras
  let Y := DerivedCategory.Q.obj
    ((KaehlerDifferential.deRhamComplex S (TensorProduct A₀ S R)).extend ComplexShape.embeddingUpNat)
  let i := (scalarExtensionComp (Ideal.Quotient.mk IB) b hb).app K
  -- The intermediate completion of Y can be removed inside the final completion.
  have h := isIso_pCompletion_scalarExtension_unit p b Y
  let u := @asIso _ _ _ _ ((pComp C).map ((scalarExtension b).map ((η S).app Y))) h
  exact ⟨(pComp C).mapIso (i.symm ≪≫ (scalarExtension b).mapIso e) ≪≫ u.symm ≪≫
    (pComp C).mapIso (crystallineLift_deRhamBaseChangeIso p V b hσ)⟩

end Affine

end Masullo.ADIV.PrimeComparison
