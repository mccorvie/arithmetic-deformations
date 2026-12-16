module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Sequence

/-! Two reductions of the Hodge–Tate spectral sequence. -/

noncomputable section
namespace Masullo.ADIV.Interpolation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeComparison
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

namespace HodgeTateSpectral

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "pComp" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation "L" => ModuleCat.of C (Ideal.Cotangent J)

variable [Smooth f]

private theorem sequence_with_models (n : ℤ)
    {T : DerivedCategory (ModuleCat.{u} C)}
    {W : ℕ → DerivedCategory (ModuleCat.{u} C)}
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
  exact sequence_of_comparisons f N p n T W hT hW

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The convergent Hodge–Tate
sequence for the derived Cartier fibre of the limit of the Adams diagonals. Its second page
uses derived p-completed hypercohomology of the relative forms on the
Adams pullback, with conormal weight `n-j`. In total
degree `d` the filtration on the weight-`n` group is finite, and its quotients
are the entries on every page starting with `d+2`. -/
public theorem chart_spectralSequence (n : ℤ) :
    let g := pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    let Ω := relativeDeRhamComplex g
    let H := fun i : ℕ => DerivedCategory.homologyFunctor (ModuleCat.{u} C) (i : ℤ)
    let T := (scalarExtension (Ideal.Quotient.mk J)).obj (derivedRow (adamsModules f N p))
    let target := fun d : ℕ => (H d).obj T ⊗[C] linePower L n
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u} C),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
        ModuleCat.of C ((H i).obj ((pComp C).obj (resolvedHypercohomology g
          ((CochainComplex.single₀ _).obj (Ω.X j)))) ⊗[C] linePower L (n-j)))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule C (target d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
          Nonempty ((E.page r (by omega)).X (i,j) ≅
            ModuleCat.of C (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  intro g Ω H T target
  exact sequence_with_models f N p n (T := T)
    (W := fun j => (pComp C).obj (resolvedHypercohomology g ((CochainComplex.single₀ _).obj (Ω.X j))))
    ⟨(chart_cartier f N p).some.symm ≪≫
      (scalarExtension (Ideal.Quotient.mk J)).mapIso (integral_evaluation f N p).some⟩
    (fun j => ⟨(forms_completion f N p j).some.symm ≪≫
      (pComp C).mapIso (forms_descent f N p j).some⟩)

end HodgeTateSpectral

open HodgeTateSpectral

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "pComp" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Reduction to the
primewise comparison on the Cartier fibre and an unfolding equality for the two
presentations of sections. The next theorem discharges the second input. -/
public theorem hodgeTate_spectralSequence_of_chart_descent [Smooth f] (n : ℤ) :
    let J := Ideal.map (toCompletedBase G p) (G.J p)
    let C := B ⧸ J
    let g := pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    let Ω := relativeDeRhamComplex g
    let L := ModuleCat.of C J.Cotangent
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))
    let Kbar := (scalarExtension (Ideal.Quotient.mk J)).obj K
    let target := fun d : ℕ => ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (d : ℤ)).obj Kbar)
      ⊗[C] linePower L n
    Nonempty ((scalarExtension (Ideal.Quotient.mk J)).obj (derivedRow (adamsModules f N p)) ≅
      (pComp C).obj ((scalarExtension ((Ideal.Quotient.mk J).comp (toCompletedBase G p))).obj
        (derivedRow (PrismaticOpen.completedDiagram f N)))) →
    formHypercohomology g = resolvedHypercohomology g →
    ∃ E : SpectralSequence (ModuleCat.{u} C) (fun r => ComplexShape.spectralSequenceNat (r,1-r)) 2,
      (∀ i j : ℕ, let forms := (CochainComplex.single₀ _).obj (Ω.X j)
        let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (i : ℤ)).obj
          ((pComp C).obj (formHypercohomology g forms))
        Nonempty ((E.page 2).X (i,j) ≅ ModuleCat.of C (H ⊗[C] linePower L (n-j)))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule C (target d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d →
          Nonempty ((E.page (d+2)).X (i,j) ≅
            ModuleCat.of C (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  intro J C g Ω L K Kbar target hK hΩ
  let e : (scalarExtension (Ideal.Quotient.mk J)).obj (derivedRow (adamsModules f N p)) ≅ Kbar :=
    hK.some ≪≫ (site_cartier f N p).some.symm
  obtain ⟨E, h₂, hF⟩ := sequence_with_models f N p n (T := Kbar)
    (W := fun j => (pComp C).obj (formHypercohomology g ((CochainComplex.single₀ _).obj (Ω.X j))))
    ⟨(chart_cartier f N p).some.symm ≪≫
      (scalarExtension (Ideal.Quotient.mk J)).mapIso (integral_evaluation f N p).some ≪≫ e⟩
    (fun j => ⟨(forms_completion f N p j).some.symm ≪≫ (pComp C).mapIso
      ((forms_descent f N p j).some ≪≫ eqToIso (congrFun hΩ.symm _))⟩)
  refine ⟨E, h₂, fun d => ?_⟩
  obtain ⟨F, ha, h₀, hd, h⟩ := hF d
  exact ⟨F, ha, h₀, hd, fun i j hij => h i j hij _ le_rfl⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. It suffices to compare
the Cartier fibre of the Adams diagram with the completed site complex.
The presentation of the hypercohomology of forms requires no hypothesis. -/
public theorem hodgeTate_spectralSequence_of_cartier_limit [Smooth f] (n : ℤ) :
    let J := Ideal.map (toCompletedBase G p) (G.J p)
    let C := B ⧸ J
    let g := pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))
    let Ω := relativeDeRhamComplex g
    let L := ModuleCat.of C J.Cotangent
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))
    let Kbar := (scalarExtension (Ideal.Quotient.mk J)).obj K
    let target := fun d : ℕ => ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (d : ℤ)).obj Kbar)
      ⊗[C] linePower L n
    Nonempty ((scalarExtension (Ideal.Quotient.mk J)).obj (derivedRow (adamsModules f N p)) ≅
      (pComp C).obj ((scalarExtension ((Ideal.Quotient.mk J).comp (toCompletedBase G p))).obj
        (derivedRow (PrismaticOpen.completedDiagram f N)))) →
    ∃ E : SpectralSequence (ModuleCat.{u} C) (fun r => ComplexShape.spectralSequenceNat (r,1-r)) 2,
      (∀ i j : ℕ, let forms := (CochainComplex.single₀ _).obj (Ω.X j)
        let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (i : ℤ)).obj
          ((pComp C).obj (formHypercohomology g forms))
        Nonempty ((E.page 2).X (i,j) ≅ ModuleCat.of C (H ⊗[C] linePower L (n-j)))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule C (target d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d →
          Nonempty ((E.page (d+2)).X (i,j) ≅
            ModuleCat.of C (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  intro J C g Ω L K Kbar target hK
  exact hodgeTate_spectralSequence_of_chart_descent f N p n hK
    (formHypercohomology_eq_resolved g)

end Masullo.ADIV.Interpolation
