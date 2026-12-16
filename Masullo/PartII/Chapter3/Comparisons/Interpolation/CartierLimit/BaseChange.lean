module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Complete
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Counit
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Cokernel
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineSource
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat

/-!
# Base change of completed sections to the Cartier quotient

Use the restriction of an injective resolution on the Adams side to
compare the two scalar rings. The completed counit identifies the actual
derived sections, before we extend scalars to the Cartier quotient.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeComparison DerivedCategory
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

local notation "pc" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation "η" T => completionUnit (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "J" => Ideal.map aB (G.J p)
local notation "π" => Ideal.Quotient.mk J
local notation "C" => B ⧸ J
local notation "aC" => RingHom.comp π aB
local notation "res" => ModuleCat.restrictScalars aB

private theorem unit_iso {T : Type u} [CommRing T] {Y : DerivedCategory (ModuleCat.{u} T)}
    (hc : IsDerivedComplete (Ideal.span {(p.val : T)}) Y) : IsIso ((η T).app Y) := by
  have H := DerivedCompletion.derivedCompletion_isReflection T
    (completionGenerators (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)).val
  rw [(completionGenerators (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)).property] at H
  obtain ⟨g, hg : (η T).app Y ≫ _ = 𝟙 Y⟩ := (H.2 Y Y hc).surjective (𝟙 Y)
  refine ⟨g, hg, (H.2 Y _ (H.1 Y)).injective ?_⟩
  change (η T).app Y ≫ g ≫ (η T).app Y = (η T).app Y ≫ 𝟙 _
  erw [← Category.assoc, hg, Category.comp_id]
  exact Category.id_comp _

private theorem coefficient_coker (hb : G.BoundedAtPrime p) :
    letI := (toCompletedBase G p).toAlgebra
    Function.Bijective (fun x : B ⧸ (Algebra.linearMap A B).range => p.val • x) := by
  let prop : Algebra A B → Prop := fun alg =>
    letI := alg
    Function.Bijective (fun x : B ⧸ (Algebra.linearMap A B).range => p.val • x)
  apply (congrArg prop (show (toCompletedBase G p).toAlgebra = instCompletedBaseAlgebra G p from
    toAlgebra_algebraMap)).mpr
  change Function.Bijective (fun x : B ⧸ (Algebra.linearMap A B).range => p.val • x)
  let K := Ideal.span {(p.val : A)} ⊔ G.I
  let e := (completedBaseEquiv G p).toLinearEquiv
  have h : (Algebra.linearMap A B).range.map e.toLinearMap =
      (AdicCompletion.of K A).range := by
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun r => (completedBaseEquiv G p).commutes r)
  let q := Submodule.Quotient.equiv _ _ e h
  have hc := base_coker p G hb
  have eq : (fun x : B ⧸ (Algebra.linearMap A B).range => p.val • x) =
      q.symm ∘ (fun x => p.val • x) ∘ q := by
    ext x
    simp only [Function.comp_apply, map_nsmul, LinearEquiv.symm_apply_apply]
  rw [eq]
  exact q.symm.bijective.comp (hc.comp q.bijective)

private theorem base_flat (G : GlobalPrism A) (h : IsNoetherianRing A) :
    (toCompletedBase G p).Flat := by
  exact RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv)

variable [Smooth f]

/-- The Adams diagram over the completed base is recovered by flat extension
of its restricted sections and derived p-completion. -/
public theorem adams_base_change :
    Nonempty ((pc B).obj ((scalarExtension aB).obj (derivedRow (adamsModules f N p ⋙ res))) ≅
      derivedRow (adamsModules f N p)) := by
  let D := adamsModules f N p
  let R := InjectiveResolution.of D
  have ha := base_flat p G N.noetherian
  let e := (restrict_row_model aB ha D R).some
  let c := (completed_counit p aB ha (coefficient_coker p (N.bounded p))
    ((lim.mapHomologicalComplex _).obj R.cochainComplex)).some
  let u := @asIso _ _ _ _ _ (unit_iso p (adams_sections_complete f N p))
  exact ⟨(pc B).mapIso ((scalarExtension aB).mapIso e) ≪≫ c ≪≫
    (pc B).mapIso (derivedRow_resolution D R).some.symm ≪≫ u.symm⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Comparison of the
Cartier fibre of the integral Adams complex with the completed derived
extension of the factorial site sections. -/
public theorem adams_cartier_limit :
    Nonempty ((scalarExtension π).obj (derivedRow (adamsModules f N p)) ≅
      (pc C).obj ((scalarExtension aC).obj (derivedRow (PrismaticOpen.completedDiagram f N)))) := by
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  have hJ : J = ⊥ ∨ ∃ d : B, IsRegular d ∧ J = Ideal.span {d} := by
    refine Or.inr ⟨toCompletedBase G p (N.d p),
      isLeftRegular_iff_isRegular.mp ((N.denom_regular p 0).isSMulRegular.of_flat (S := B)), ?_⟩
    rw [← N.generates p, Ideal.map_span, Set.image_singleton]
  let U := derivedRow (adamsModules f N p ⋙ res)
  let q := pCompletionQuotientIso p J hJ
  let b := totalDerivedExtensionScalarsComp.{u,0} aB π
  exact ⟨(scalarExtension π).mapIso (adams_base_change f N p).some.symm ≪≫
    q.app ((scalarExtension aB).obj U) ≪≫ (pc C).mapIso (b.app U) ≪≫
    (adams_extension_rows f N p aC).some⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
