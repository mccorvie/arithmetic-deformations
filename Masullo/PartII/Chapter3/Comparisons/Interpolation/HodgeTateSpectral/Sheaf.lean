module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Pullback
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Descent
import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.Over
import StacksFrontier.AlgebraicGeometry.AffineCohomologyGlue.AffineOpenVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.RestrictScalarsCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# The algebraic rows via sheaf hypercohomology

Take the resolution used for the forms and evaluate on the whole pullback.
The chart refinements and the change of scalars for affine vanishing
follow the construction of the chart site. The pullbacks of the opens suffice for descent by the
filtered refinement criterion, without a basis assertion on the pullback.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry PrimeComparison
open scoped AlgebraicGeometry Classical
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Evaluation
variable {T : Type u} [CommRing T] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of T))

open Stacks.Cohomology.ModuleComparison in
private theorem local_acyclic (U : Y.Opens) (hU : IsAffineOpen U) (j : ℕ) :
    letI : EnoughInjectives (_root_.SheafOfModules.{u} (formBaseRing g)) :=
      IsGrothendieckAbelian.enoughInjectives
    let F := _root_.SheafOfModules.evaluation.{u} (formBaseRing g) (op U)
    letI : F.Additive := ⟨by intros; rfl⟩
    F.rightAcyclic ((relativeDeRhamComplex g).X j) := by
  let : EnoughInjectives (_root_.SheafOfModules.{u} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  intro F
  let : F.Additive := ⟨by intros; rfl⟩
  let ψ := AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := inverseImageStructureMap g)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived F _).mpr
  intro n hn
  let M := g.relativeDifferentialForms (j : ℤ)
  have : M.IsQuasicoherent := g.isQuasicoherent_relativeDifferentialForms j
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup (formBaseRing g) U n _).mpr
  exact (Stacks.Cohomology.AffineOpen.isZero_hgroup_of_isAffineOpen Y M U hU n hn).of_iso
    (hgroupRestrictScalarsIso ψ U n M)

private theorem descent {I : Type u} [Preorder I] (r : I ⥤ Y.Opensᵒᵖ)
    (hf : ∀ y : Y, IsFiltered {i : I // y ∈ (r.obj i).unop})
    (ha : ∀ i, IsAffineOpen (X := Y) (r.obj i).unop) (j : ℕ) :
    Nonempty (derivedRow (r ⋙ (sectionsPresheaf g).obj ((relativeDeRhamComplex g).X j)) ≅
      resolvedHypercohomology g ((CochainComplex.single₀ _).obj ((relativeDeRhamComplex g).X j))) := by
  let : EnoughInjectives (_root_.SheafOfModules.{u} (formBaseRing g)) :=
    IsGrothendieckAbelian.enoughInjectives
  let M := (relativeDeRhamComplex g).X j
  let h := formResolution g ((CochainComplex.single₀ _).obj M)
  have := h.choose_spec.2.choose_spec
  exact cover_descent r (formBaseRing g) (globalAction g) M h.choose hf
    (fun i => local_acyclic g _ (ha i) j) h.choose_spec.1 h.choose_spec.2.choose

end Evaluation

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

private theorem chart_neighborhood [Smooth f] (N : Normalization G) (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ C : DiagonalChart f, x ∈ C.U ∧ C.U ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (a := x) hx V.isOpen
  obtain ⟨C, rfl⟩ := diagonalChart_exists (f := f) N U hU
  exact ⟨C, hxU, hUV⟩

/-- On an affine subopen we can include the restrictions of both sets
of generators in a single finite presentation. -/
private theorem chart_refinement (C D E : DiagonalChart f) (h : E.U ≤ C.U ⊓ D.U) :
    ∃ H : DiagonalChart f, H.U = E.U ∧ C.Refines H ∧ D.Refines H := by
  let a : Γ(X, C.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_left)).op
  let b : Γ(X, D.U) → Γ(X, E.U) := X.presheaf.map (homOfLE (h.trans inf_le_right)).op
  let V := E.V ∪ (C.V.image a ∪ D.V.image b)
  let j : E.V → V := fun i => ⟨i.val, Finset.mem_union_left _ i.property⟩
  have hv : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars f E.U) (Subtype.val : V → Γ(X, E.U))) := by
    intro z
    obtain ⟨p, hp⟩ := E.generates z
    refine ⟨MvPolynomial.rename j p, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hp
  refine ⟨⟨E.U, E.affine, V, hv⟩, rfl, ⟨h.trans inf_le_left, ?_⟩, ⟨h.trans inf_le_right, ?_⟩⟩
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a hv))
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hv))


variable (N : Normalization G) (p : Nat.Primes) [Smooth f]
local notation "b₀" => Spec.map (CommRingCat.ofHom (completedResidue G p))
local notation "g" => pullback.snd f b₀

include N in
private theorem filtered (x : (pullback f b₀).carrier) :
    IsFiltered {U : DiagonalChart f // x ∈ ((pullbackOpens f p).obj U).unop} where
  nonempty := by
    obtain ⟨C, hC, _⟩ := chart_neighborhood f N ⊤ (pullback.fst f b₀ x) trivial
    exact ⟨⟨C, hC⟩⟩
  cocone_objs C D := by
    let y := pullback.fst f b₀ x
    obtain ⟨E, hx, he⟩ :=
      chart_neighborhood f N (C.val.U ⊓ D.val.U) y ⟨C.property, D.property⟩
    obtain ⟨H, hH, hi, hj⟩ := chart_refinement f C.val D.val E he
    exact ⟨⟨H, show y ∈ H.U by rwa [hH]⟩, homOfLE hi, homOfLE hj, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

include N in
/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Derived sections of
the algebraic forms on the Adams pullback are the derived limit of the
uncompleted forms on the original charts. -/
public theorem forms_descent (j : ℕ) :
    Nonempty (derivedRow (algebraicForms f p j) ≅
      resolvedHypercohomology g ((CochainComplex.single₀ _).obj ((relativeDeRhamComplex g).X j))) :=
  ⟨derivedRowIso (algebraicForms_sections f p j).some ≪≫
    (descent g (pullbackOpens f p) (filtered f N p) (pullback_affine f p) j).some⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
