module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Derived
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-! Complete I.3.5.3.1, p. 102. A comparison satisfying the joint
reduction test becomes invertible after derived extension and completion
along a compatible pair in the target. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory Limits PrimeAction DerivedCompletion
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {R B : Type} [CommRing R] [CommRing B]
local notation "D(" A ")" => DerivedCategory (ModuleCat A)
local notation "Q(" A ")" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat A)) DerivedCategory.Q

/-- The reduction test at the source suffices as long as the image of
its ideal is contained in the ideal of derived completion at the target. -/
theorem isIso_extended_pair (g : R →+* B) (t a : R) {n : ℕ} (b : Fin n → B)
    (hle : (Ideal.span {t,a}).map g ≤ Ideal.span (Set.range b))
    {K L : CochainComplex (ModuleCat.{0} R) ℕ} (u : K ⟶ L)
    (hu : ∀ i, PairComparison t a (u.f i)) :
    IsIso ((derivedCompletionFunctor B b).map
      ((totalDerivedExtensionScalars.{0,0,0} g).functor.map ((Q(R)).map u))) := by
  let T := totalDerivedExtensionScalars.{0,0,0} g
  let X := T.functor.obj ((Q(R)).obj K)
  let Y := T.functor.obj ((Q(R)).obj L)
  let v := T.functor.map ((Q(R)).map u)
  have hv (Z : D(B)) (hz : IsDerivedComplete (Ideal.span (Set.range b)) Z) :
      Function.Bijective (fun k : Y ⟶ Z => v ≫ k) := by
    have hr : IsDerivedComplete (Ideal.span {t,a})
        ((ModuleCat.restrictScalars g).mapDerivedCategory.obj Z) :=
      (isDerivedComplete_restrictScalars_iff R B g _ Z).mpr fun r h => hz r (hle h)
    let e := T.adjunction.homEquiv
    apply (Function.Bijective.of_comp_iff' (e ((Q(R)).obj K) Z).bijective _).mp
    have he : (e ((Q(R)).obj K) Z ∘ fun k : Y ⟶ Z => v ≫ k) =
        ((fun k => (Q(R)).map u ≫ k) ∘ e ((Q(R)).obj L) Z) :=
      funext fun k => T.adjunction.homEquiv_naturality_left _ k
    rw [he]
    exact (universal_joint t a u hu _ hr).comp (e _ Z).bijective
  let F := derivedCompletionFunctor B b
  let η := derivedCompletionUnit B b
  obtain ⟨hc, he⟩ := derivedCompletion_isReflection B b
  have test (Z) (hz : IsDerivedComplete (Ideal.span (Set.range b)) Z) :
      Function.Bijective (fun k : F.obj Y ⟶ Z => F.map v ≫ k) := by
    apply (Function.Bijective.of_comp_iff' (he X Z hz) _).mp
    have h : (fun k : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ k) = fun k => v ≫ η.app Y ≫ k :=
      funext fun k => by rw [← Category.assoc, ← η.naturality, Category.assoc]; rfl
    change Function.Bijective (fun k : F.obj Y ⟶ Z => η.app X ≫ F.map v ≫ k)
    rw [h]
    exact (hv Z hz).comp (he Y Z hz)
  obtain ⟨w, hw : F.map v ≫ _ = 𝟙 _⟩ := (test _ (hc X)).surjective (𝟙 _)
  refine ⟨w, hw, (test _ (hc Y)).injective ?_⟩
  change F.map v ≫ w ≫ F.map v = F.map v ≫ 𝟙 _
  rw [← Category.assoc, hw, Category.id_comp, Category.comp_id]

end Masullo.ADII.Scholze.ToricNerve
