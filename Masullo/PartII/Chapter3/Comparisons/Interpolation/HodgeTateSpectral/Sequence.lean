module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.FormsBase
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Factorial
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Sheaf
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineSource
import Masullo.PartII.Chapter3.Comparisons.Classical.AdamsDeRham
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat

/-!
# The Hodge–Tate sequence on affine charts

The complex on the chart category uses Čech–Alexander resolutions.
Its cohomology diagrams are the completed relative forms, oriented by
the normalized equation. We derive the limit of this complex using its
canonical truncations. The remaining comparison concerns the Cartier fibre of the Adams limit.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeComparison
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

namespace HodgeTateSpectral

section Tensor

variable {R : Type u} [CommRing R]

private def trivializePower {M : Type u} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (k : ℕ) : TensorPower R k M ≃ₗ[R] R := by
  induction k with
  | zero => exact PiTensorProduct.isEmptyEquiv (Fin 0)
  | succ k ih =>
    exact TensorPower.mulEquiv.symm ≪≫ₗ
      TensorProduct.congr ih (PiTensorProduct.subsingletonEquiv (0 : Fin 1) ≪≫ₗ e) ≪≫ₗ
      TensorProduct.rid R R

private def insertLine (M L : ModuleCat.{u} R) (e : L ≃ₗ[R] R) :
    M ≅ ModuleCat.of R (M ⊗[R] L) :=
  ((TensorProduct.rid R M).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl R M) e.symm).toModuleIso

end Tensor

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "pComp" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation "L" => ModuleCat.of C (Ideal.Cotangent J)

private def orientation (n : ℤ) : linePower L n ≃ₗ[C] C := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact LinearEquiv.refl C C
    | succ n => exact trivializePower (HodgeTateForms.conormal N p).symm (n + 1)
  | negSucc n => exact HodgeTateCup.contractPower N p (n + 1)

variable [Smooth f]

section Site

open CochainComplex.DerivedExtensionScalars
local notation "π" => Ideal.Quotient.mk J
local notation "aC" => RingHom.comp π (toCompletedBase G p)
local notation "res" => ModuleCat.restrictScalars (toCompletedBase G p)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The actual abutment
complex of §6 is the derived p-completion of the direct scalar extension
of the site limit along A → C. We use the quotient comparison of §5.3
with the Cartier ideal J and its regular generator. -/
public theorem site_cartier :
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))
    Nonempty ((scalarExtension π).obj K ≅
      (pComp C).obj ((scalarExtension aC).obj (derivedRow (PrismaticOpen.completedDiagram f N)))) := by
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  have hJ : J = ⊥ ∨ ∃ d : B, IsRegular d ∧ J = Ideal.span {d} := by
    refine Or.inr ⟨toCompletedBase G p (N.d p),
      isLeftRegular_iff_isRegular.mp ((N.denom_regular p 0).isSMulRegular.of_flat (S := B)), ?_⟩
    rw [← N.generates p, Ideal.map_span, Set.image_singleton]
  let e := pCompletionQuotientIso p J hJ
  let b := totalDerivedExtensionScalarsComp.{u,0} (toCompletedBase G p) π
  exact ⟨e.app ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N)) ≪≫
    (pComp C).mapIso (b.app (PrismaticOpen.RGamma f N) ≪≫
      (scalarExtension aC).mapIso (derivedRow_site f N).some.symm)⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The same direct
completed scalar extension, applied at each chart and simplex, identifies
the factorial diagram with the restriction of the Adams diagram after
that extension. This is natural for both kinds of substitutions. -/
public theorem site_cartier_vertices :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let T := scalarExtension aC ⋙ (pComp C)
    Nonempty ((PrismaticOpen.completedDiagram f N ⋙ S) ⋙ T ≅
      ((adamsModules f N p ⋙ res) ⋙ S) ⋙ T) := by
  intro S T
  let U := PrismaticOpen.completedDiagram f N ⋙ S
  let η := completionUnit (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)
  let t := Functor.whiskerRight (Functor.whiskerLeft U η) T
  have : IsIso t := (NatTrans.isIso_iff_isIso_app _).mpr fun i =>
    isIso_pCompletion_scalarExtension_unit p aC (U.obj i)
  exact ⟨asIso t ≪≫ Functor.isoWhiskerRight (completed_diagrams f N p).some T⟩

end Site

/-- The sequence with arbitrary identified models for the abutment and rows. -/
public theorem sequence_of_comparisons (n : ℤ)
    (T : DerivedCategory (ModuleCat.{u} C))
    (W : ℕ → DerivedCategory (ModuleCat.{u} C))
    (hT : Nonempty (derivedDiagram (chartCochains f N p) ≅ T))
    (hW : ∀ j, Nonempty (derivedRow (chartForms f N p j) ≅ W j)) :
    let H := fun i : ℕ => DerivedCategory.homologyFunctor (ModuleCat.{u} C) (i : ℤ)
    let target := fun d : ℕ => (H d).obj T ⊗[C] linePower L n
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u} C),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
        ModuleCat.of C ((H i).obj (W j) ⊗[C] linePower L (n-j)))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule C (target d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
          Nonempty ((E.page r (by omega)).X (i,j) ≅
            ModuleCat.of C (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  intro H target
  obtain ⟨E, h₂, hF⟩ := diagram_sequence (chartCochains f N p) (chartForms f N p)
    (fun j => ⟨chartFormsIso f N p j⟩) (fun d => ModuleCat.of C (target d))
    (fun d => ⟨(H d).mapIso hT.some ≪≫ insertLine _ _ (orientation N p n)⟩)
  exact ⟨E, fun i j => ⟨(h₂ i j).some ≪≫ (H i).mapIso (hW j).some ≪≫
    insertLine _ _ (orientation N p (n-j))⟩, hF⟩

end HodgeTateSpectral

end Masullo.ADIV.Interpolation
