module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Universal
public import Mathlib.RingTheory.Regular.RegularSequence
import Masullo.PartI.Chapter1.TaylorModel.Presentations.Classical
import Masullo.PartI.Chapter3.Absolute.Frobenius.Comparison
import Masullo.PartI.Chapter3.Absolute.Frobenius.Finite
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import StacksFrontier.Examples.Completion.CompleteModuleCategory
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Regular.Pair

/-! Theorem I.3.2.4.1 and Proposition I.3.5.2.2. Regularity of the
coefficients on the four arrows of (I.3.2.4.1). Only finite presentations
are required to have h-complete terms. -/

noncomputable section
namespace Masullo.ADII.Scholze.AffineCompletion

open CategoryTheory Limits Masullo.ADII.Affine RingTheory.Sequence
open scoped Pointwise Simplicial
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "t" => algebraMap S Sh h
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)

/-- The normalized map from the coefficientwise joint completion unit. -/
@[expose] public def jointUnit (p : Nat.Primes) (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    normalize D ⟶ normalize (D ⋙ primeCompletionFunctor p) :=
  normalizeMap ((Functor.rightUnitor D).inv ≫ Functor.whiskerLeft D (completionUnit p))

section Coefficients

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (p : Nat.Primes)
  (U : ToricPresentation e R)

private theorem parameter_eq :
    (parameter (coefficient U) : U.coeff) = algebraMap S U.coeff h := by
  change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S h) = _
  exact congrArg (OrderRing.localD _ _).HSystem.of
    ((AdicCompletion.mapₐ_of _ _ h).trans
      ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ h)))

/-- Degree zero is a product over the single empty wedge. Its completeness
gives completeness of the coefficient ring with its completed scalar action. -/
public theorem coefficient_complete :
    IsAdicComplete (Ideal.span {t}) (coefficient U) := by
  let s : U.coeff →ₗ[S] ((Fin 0 ↪o Fin e) → U.coeff) := LinearMap.pi fun _ => LinearMap.id
  let r : ((Fin 0 ↪o Fin e) → U.coeff) →ₗ[S] U.coeff := LinearMap.proj OrderEmbedding.ofIsEmpty
  have hc : IsAdicComplete (Ideal.span {h}) U.coeff :=
    Stacks.Examples.isAdicComplete_of_retraction s r rfl
      (AdicCompletion.of_bijective_iff.mp (U.termwise_h_complete _ (Or.inr (Or.inr rfl)) 0))
  rw [← IsAdicComplete.span_algebraMap_iff («S» := (coefficient U : Type))]
  rw [← IsAdicComplete.span_algebraMap_iff («S» := (U.coeff : Type)), ← parameter_eq U] at hc
  exact hc

private theorem coefficient_regular_h :
    Function.Injective (parameter (coefficient U) * ·) := by
  intro x y hxy
  apply Comparison.coefficient_regular U
  change (t) • x = (t) • y
  rw [Algebra.smul_def, Algebra.smul_def]
  exact hxy

private theorem weak_of_pair {M : ModuleCat.{0} Sh} (a : Sh)
    (hr : PrimeAction.PairRegular t a M) : IsWeaklyRegular M [t, a] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff]
  refine ⟨hr.regular, fun x y he => ?_⟩
  obtain ⟨z, hz⟩ := hr.cancel x y he.symm
  exact ⟨z, Submodule.mem_top, hz.symm⟩

private theorem regular_of_complete {M : Type} [AddCommGroup M] [Module Sh M]
    (a : Sh) (hc : IsAdicComplete (Ideal.span {t}) M) (hr : IsWeaklyRegular M [t, a]) :
    IsSMulRegular M a := by
  refine IsSMulRegular.of_injective (AdicCompletion.of (Ideal.span {t}) M)
    (AdicCompletion.of_injective _ _) ?_
  apply AdicCompletion.isSMulRegular_of_forall_isSMulRegular_quotient
  intro n
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow n 1

/-- Multiplication by p is injective on the actual coefficient algebra.
Cancellation modulo h lifts modulo every power of h. -/
public theorem coefficient_regular : IsSMulRegular (coefficient U) (p.val : Sh) :=
  regular_of_complete _ (coefficient_complete U)
    (weak_of_pair _ (PrimeAction.coefficient_comparison p _ (coefficient_regular_h U)
      (PrimeAction.cancel_mod U p)).source)

private theorem coeff_regular : IsSMulRegular U.coeff (p.val : S) := by
  intro x y he
  apply coefficient_regular p U
  change (p.val : S) • x = (p.val : S) • y at he
  change (p.val : Sh) • (show coefficient U from x) = (p.val : Sh) • (show coefficient U from y)
  rw [Algebra.smul_def, Algebra.smul_def, map_natCast] at he ⊢
  exact he

/-- The finite normalized completion unit identifies residues modulo (h,p).
This uses the natural retract onto the codegeneracy kernels. -/
public theorem finite_comparison (n : ℕ) :
    PrimeAction.PairComparison t (p.val : Sh) ((jointUnit p (finiteCech U)).f n) :=
  PrimeAction.normalize_comparison _ _ n
    (PrimeAction.coefficient_comparison p _ (coefficient_regular_h (U.blocks n))
      (PrimeAction.cancel_mod (U.blocks n) p))

/-- The pair (h,p) is weakly regular on each normalized finite Čech term. -/
public theorem finite_pair (n : ℕ) :
    IsWeaklyRegular ((normalize (finiteCech U)).X n) [t, (p.val : Sh)] :=
  weak_of_pair _ (finite_comparison p U n).source

end Coefficients

section Presentation

attribute [local instance] ToricPresentation.affineTensorSigns

private theorem regular_coproduct {ι : Type} [Finite ι] (F : ι → ModuleCat.{0} S)
    {a : S} (hF : ∀ i, IsSMulRegular (F i) a) : IsSMulRegular ((∐ F) : ModuleCat.{0} S) a := by
  let e := ((biproduct.isoCoproduct F).symm ≪≫ ModuleCat.biproductIsoPi F).toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective (IsSMulRegular.pi hF)

private theorem regular_total (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ))
    {r : S} (hr : ∀ a b, IsSMulRegular ((B.X a).X b) r) (n : ℕ) :
    IsSMulRegular ((B.total (.up ℕ)).X n) r := by
  let π := ComplexShape.π (.up ℕ) (.up ℕ) (.up ℕ)
  let ι := π ⁻¹' ({n} : Set ℕ)
  have hsum (i : ι) : i.val.1 + i.val.2 = n := i.property
  let fst : ι → Fin (n+1) := fun i => ⟨i.val.1, by have := hsum i; omega⟩
  have : Finite ι := Finite.of_injective fst (by
    intro i j hij
    have he : i.val.1 = j.val.1 := congrArg Fin.val hij
    exact Subtype.ext (Prod.ext he (by have := hsum i; have := hsum j; omega)))
  let F : ι → ModuleCat.{0} S := B.toGradedObject.mapObjFun π n
  exact regular_coproduct F (fun i => hr i.val.1 i.val.2)

private theorem regular_hCompletion (p : Nat.Primes) (M : ModuleCat.{0} S)
    (hc : Function.Bijective (AdicCompletion.of Ih M)) (hr : IsSMulRegular M (p.val : S)) :
    IsSMulRegular (ToricPresentation.hCompletion.obj M) (p.val : Sh) := by
  let e := LinearEquiv.ofBijective (AdicCompletion.of Ih M) hc
  change IsSMulRegular (AdicCompletion Ih M) (p.val : Sh)
  simpa only [map_natCast] using (isSMulRegular_algebraMap_iff Sh).mpr
    ((e.isSMulRegular_congr _).mp hr)

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (p : Nat.Primes)
  (U : ToricPresentation e R)

/-- All Jackson terms are p-regular, including the empty products. -/
public theorem jackson_regular (n : ℕ) :
    IsSMulRegular (((Hh).obj U.K).X n) (p.val : Sh) := by
  apply regular_hCompletion p _ (U.termwise_h_complete _ (Or.inr (Or.inr rfl)) n)
  change IsSMulRegular ((Fin n ↪o Fin e) → U.coeff) (p.val : S)
  exact IsSMulRegular.pi (fun _ : Fin n ↪o Fin e => coeff_regular p U)

/-- The total terms are finite sums of products of normalized submodules
in the starred coefficients. The complex may have infinitely many columns. -/
public theorem total_regular (n : ℕ) :
    IsSMulRegular (((Hh).obj U.affineTotal).X n) (p.val : Sh) := by
  apply regular_hCompletion p _ (U.termwise_h_complete _ (Or.inr (Or.inl rfl)) n)
  refine regular_total U.bicomplex (fun a b => ?_) n
  have hr : IsSMulRegular (normalizedCoeff U.starred a) (p.val : S) :=
    IsSMulRegular.of_injective (normalizedCoeff U.starred a).subtype Subtype.val_injective
      (coeff_regular p (U.blocks (a+1)))
  exact IsSMulRegular.pi (fun _ : Fin b ↪o Fin e => hr)

/-- Normalized cochains in the original presentation, with completed scalars. -/
public theorem cech_regular (n : ℕ) :
    IsSMulRegular (((Hh).obj (normalizedCochains U.cech)).X n) (p.val : Sh) := by
  apply regular_hCompletion p _ (U.termwise_h_complete _ (Or.inl rfl) n)
  exact IsSMulRegular.of_injective (normalizedCoeff U.cech n).subtype Subtype.val_injective
    (coeff_regular p (U.blocks n))

end Presentation

section Common

private theorem regular_colimit {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{0} Sh) {c : Cocone F} (hc : IsColimit c)
    {a : Sh} (hr : ∀ i, IsSMulRegular (F.obj i) a) : IsSMulRegular c.pt a := by
  intro x y hxy
  obtain ⟨i, u, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  obtain ⟨j, v, rfl⟩ := Concrete.isColimit_exists_rep F hc y
  have hs : c.ι.app i (a • u) = c.ι.app j (a • v) :=
    ((c.ι.app i).hom.toLinearMap.map_smul a u).trans
      (hxy.trans ((c.ι.app j).hom.toLinearMap.map_smul a v).symm)
  obtain ⟨k, f, g, he⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ hs
  have he' : a • (F.map f).hom u = a • (F.map g).hom v :=
    ((F.map f).hom.toLinearMap.map_smul a u).symm.trans
      (he.trans ((F.map g).hom.toLinearMap.map_smul a v))
  exact Concrete.isColimit_rep_eq_of_exists F u v ⟨k, f, g, hr k he'⟩

/-- The filtered colimit is p-regular even without termwise h-completeness.
An equality of multiples occurs at some common finite stage. -/
public theorem common_regular (p : Nat.Primes) (A : SmoothZ) (n : ℕ) :
    IsSMulRegular ((common A).obj ⦋n⦌) (p.val : Sh) := by
  let := generatingSets_filtered A
  let E := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌
  exact regular_colimit (stages A ⋙ E) (isColimitOfPreserves E (colimit.isColimit (stages A)))
    (fun i => coefficient_regular p ((stage A i).blocks n))

/-- The joint kernel of codegeneracies inherits regularity from the common algebra. -/
public theorem cochains_regular (p : Nat.Primes) (A : SmoothZ) (n : ℕ) :
    IsSMulRegular ((cochains.obj A).X n) (p.val : Sh) :=
  IsSMulRegular.of_injective (normalizedTerm (common A) n).subtype Subtype.val_injective
    (common_regular p A n)

end Common

end Masullo.ADII.Scholze.AffineCompletion
