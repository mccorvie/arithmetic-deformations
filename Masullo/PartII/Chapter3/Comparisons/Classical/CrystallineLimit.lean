module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLimit.Projection
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineSource
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePerfect
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits

/-!
# The global source at finite crystalline precision

ADIV v1, Theorem 5.3.1, pp. 30–31, equation (5.3.1).
Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.3).

We compute sections on the completed diagram of all pairs first. At each
precision the perfect map A → S/pᵐ allows us to pass through that derived
limit. The resulting diagram uses ordinary extension on every chart.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory (Q)
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G)

local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk IB
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "red" m:arg => Ideal.Quotient.mk (pIdeal S ^ m)
local notation:max "aRed" m:arg => RingHom.comp (red m) (RingHom.comp π aB)
local notation "P" => PrismaticOpen.completedDiagram f N
local notation:max "finite" m:arg => P ⋙ ModuleCat.extendScalars (aRed m)
local notation:max "pComp" T:arg => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)

section

-- Keep a single choice of the site identification for every prime and
-- precision. The comparison on the diagram is the map induced by the unit.
private def siteResolution : InjectiveResolution P :=
  (PrismaticOpen.site_sections f N).choose

private def siteIso :
    PrismaticOpen.RGamma f N ≅
      Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj (siteResolution f N).cochainComplex) :=
  (PrismaticOpen.site_sections f N).choose_spec.some

private theorem limitComparison_isIso (m : ℕ) (K : InjectiveResolution (finite m)) :
    IsIso (DiagramLimit.comparison (aRed m) P (siteResolution f N) K) :=
  DiagramLimit.comparison_isIso (aRed m) P (siteResolution f N) K
    (crystallineSourceMod_perfect p N m)
    (fun i => crystallineSourceMod_chart_comparison p N i.1 i.2.len m)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Derived extension of the global site
cohomology along A → S/pᵐ is the derived limit over all chart and simplex
pairs of the ordinary finite extensions of the completed envelopes. -/
public def crystallineSourceMod_limitIso (m : ℕ) (K : InjectiveResolution (finite m)) :
    (scalarExtension (aRed m)).obj (PrismaticOpen.RGamma f N) ≅
      Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex) :=
  letI := limitComparison_isIso p f N m K
  (scalarExtension (aRed m)).mapIso (siteIso f N) ≪≫
    asIso (DiagramLimit.comparison (aRed m) P (siteResolution f N) K)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The ordinary diagram simultaneously models
the vertexwise derived extensions and computes the finite global source.
An injective resolution exists even when the indexing category is empty. -/
public theorem crystallineSourceMod_limit (m : ℕ) :
    let F := finite m
    Nonempty (P ⋙ DerivedCategory.singleFunctor _ 0 ⋙ scalarExtension (aRed m) ≅
      F ⋙ DerivedCategory.singleFunctor _ 0) ∧
    ∃ K : InjectiveResolution F, Nonempty
      ((scalarExtension (aRed m)).obj (PrismaticOpen.RGamma f N) ≅
        Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex)) := by
  intro F
  let := CoefficientReduction.diagram_injectives
    (DiagonalChart f × SimplexCategory) (S ⧸ pIdeal S ^ m)
  let K := InjectiveResolution.of F
  exact ⟨⟨crystallineSourceMod_diagramIso p N f m⟩, K, ⟨crystallineSourceMod_limitIso p f N m K⟩⟩

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. Reduction of the crystalline source
Kₚ(X) ⊗ᴸ_B S to S/pᵐ has the same derived-limit model. -/
public def crystallineSourceRGammaMod_limitIso (m : ℕ) (K : InjectiveResolution (finite m)) :
    let Y := PrismaticOpen.RGamma f N
    let Z := (pComp B).obj ((scalarExtension aB).obj Y)
    (scalarExtension (red m)).obj ((scalarExtension π).obj Z) ≅
      Q.obj ((lim.mapHomologicalComplex (.up ℤ)).obj K.cochainComplex) :=
  crystallineSourceRGammaModIso p f N m ≪≫ crystallineSourceMod_limitIso p f N m K

variable {m n : ℕ}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reduction from precision m to n commutes
with the global comparison, using the transition induced on the ordinary
diagrams by the quotient S/pᵐ → S/pⁿ. -/
public theorem crystallineSourceMod_limitIso_transition (hmn : n ≤ m)
    (K : InjectiveResolution (finite m)) (H : InjectiveResolution (finite n)) :
    let s := Ideal.Quotient.factorPow (pIdeal S) hmn
    (scalarExtension s).map (crystallineSourceMod_limitIso p f N m K).hom ≫
        DiagramLimit.transition (aRed m) s P K H =
      (totalDerivedExtensionScalarsComp.{u,0} (aRed m) s).hom.app (PrismaticOpen.RGamma f N) ≫
        (crystallineSourceMod_limitIso p f N n H).hom := by
  intro s
  let e := totalDerivedExtensionScalarsComp.{u,0} (aRed m) s
  let g := (siteIso f N).hom
  have h := DiagramLimit.comparison_transition (aRed m) s P (siteResolution f N) K H
  change (scalarExtension s).map ((scalarExtension (aRed m)).map g ≫
    DiagramLimit.comparison (aRed m) P (siteResolution f N) K) ≫ _ =
      e.hom.app _ ≫ (scalarExtension (aRed n)).map g ≫
        DiagramLimit.comparison (aRed n) P (siteResolution f N) H
  erw [Functor.map_comp, Category.assoc, h]
  exact e.hom.naturality_assoc g _

/-- In particular the map on the finite limits themselves is invertible
after derived extension from S/pᵐ to S/pⁿ. -/
public theorem crystallineSourceMod_limitTransition_isIso (hmn : n ≤ m)
    (K : InjectiveResolution (finite m)) (H : InjectiveResolution (finite n)) :
    IsIso (DiagramLimit.transition (aRed m) (Ideal.Quotient.factorPow (pIdeal S) hmn) P K H) := by
  let s := Ideal.Quotient.factorPow (pIdeal S) hmn
  apply (isIso_comp_left_iff
    ((scalarExtension s).map (crystallineSourceMod_limitIso p f N m K).hom) _).mp
  erw [crystallineSourceMod_limitIso_transition p f N hmn K H]
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso ((totalDerivedExtensionScalarsComp.{u,0} (aRed m) s).hom.app
      (PrismaticOpen.RGamma f N))))
    (inferInstanceAs (IsIso (crystallineSourceMod_limitIso p f N n H).hom))

/-- The same square for the reductions of the source Kₚ(X) ⊗ᴸ_B S,
using the derived transitivity isomorphism over S. -/
public theorem crystallineSourceRGammaMod_limitIso_transition (hmn : n ≤ m)
    (K : InjectiveResolution (finite m)) (H : InjectiveResolution (finite n)) :
    let s := Ideal.Quotient.factorPow (pIdeal S) hmn
    let Y := PrismaticOpen.RGamma f N
    let Z := (pComp B).obj ((scalarExtension aB).obj Y)
    (scalarExtension s).map (crystallineSourceRGammaMod_limitIso p f N m K).hom ≫
        DiagramLimit.transition (aRed m) s P K H =
      (totalDerivedExtensionScalarsComp.{u,0} (red m) s).hom.app ((scalarExtension π).obj Z) ≫
        (crystallineSourceRGammaMod_limitIso p f N n H).hom := by
  intro s Y Z
  have h := crystallineSourceModIso_transition p N hmn Y
  have e := crystallineSourceMod_limitIso_transition p f N hmn K H
  dsimp only [crystallineSourceRGammaMod_limitIso, crystallineSourceRGammaModIso, Iso.trans_hom,
    Iso.app_hom]
  erw [Functor.map_comp, Category.assoc, e, ← Category.assoc, h, Category.assoc]
  rfl

end

end Masullo.ADIV.PrimeComparison
