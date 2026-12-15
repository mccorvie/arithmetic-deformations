module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Torsion

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. The algebraic projectivity criterion in
one degree. The input concerns derived reductions, while the output describes
ordinary reduction of the cohomology module and a lift of the identity. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory DerivedCategory
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable {A R : Type} [CommRing A] [CommRing R] (ι : R →+* A) (π : A →+* R) (t : A)
  (K : DerivedCategory (ModuleCat.{0} A)) (i : ℤ) (P : ModuleCat.{0} R)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)
local notation "adj(" f ")" => ModuleCat.extendRestrictScalarsAdj f

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For a split principal augmentation of a
complete ring, the isomorphism on the derived fibre induces a canonical
isomorphism on the ordinary fibre. It lifts to an isomorphism over the whole
ring after a choice of section. Precision zero in the Koszul tower means
exponent one. Only `P` is assumed finite projective. -/
theorem cohomology_lift (hπ : π.comp ι = RingHom.id R)
    (hker : RingHom.ker π = Ideal.span {t}) [IsAdicComplete (Ideal.span {t}) A]
    [Module.Flat ℤ R] [Module.Finite R P] [Module.Projective R P]
    (hc : IsDerivedCompleteAt K t)
    (e : precision t K i 0 ≅ (ModuleCat.restrictScalars π).obj P)
    [Module.Flat ℤ (precision t K (i+1) 0)]
    (hprev : ∀ n, Function.Surjective (rationalReduction t K (i-1) n))
    (hcur : ∀ n, Function.Surjective (rationalReduction t K i n)) :
    let q := toPrecision t K i 0 ≫ e.hom
    IsIso (((adj(π)).homEquiv ((H i).obj K) P).symm q) ∧
    ∃ u : (ModuleCat.extendScalars ι).obj P ≅ (H i).obj K,
      ∀ p : P, q (u.hom ((adj(ι)).unit.app P p)) = p := by
  have hflat : Module.Flat ℤ P := Module.Flat.trans ℤ R P
  have : Module.Flat ℤ (precision t K i 0) :=
    Module.Flat.of_linearEquiv (M := P) e.toLinearEquiv.toAddEquiv.toIntLinearEquiv
  let q := toPrecision t K i 0 ≫ e.hom
  have hs : Function.Surjective q :=
    e.toLinearEquiv.surjective.comp (toPrecision_surjective t K hc i hcur 0)
  have hk (x : (H i).obj K) (hx : q x = 0) : ∃ y, t • y = x := by
    have hx' : toPrecision t K i 0 x = 0 := e.toLinearEquiv.injective
      (hx.trans (map_zero e.hom.hom).symm)
    simpa only [Nat.zero_add, pow_one] using (toPrecision_eq_zero_iff t K i 0 x).mp hx'
  have hp : Function.Surjective π := fun r => ⟨ι r, DFunLike.congr_fun hπ r⟩
  have ht : π t = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.subset_span rfl)
  exact ⟨isIso_specialFibre t π hp ht q hs hk, exists_liftIso ι π t hπ hker q hs hk
    (regular_of_rationalReduction t K hc (i-1) i (sub_add_cancel i 1) hprev)
    (recurrence_injective t K hc i)⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Finite projectivity and the special fibre
in a single degree, assuming rational surjectivity in just two degrees. -/
theorem finite_projective (hπ : π.comp ι = RingHom.id R)
    (hker : RingHom.ker π = Ideal.span {t}) [IsAdicComplete (Ideal.span {t}) A]
    [Module.Flat ℤ R] [Module.Finite R P] [Module.Projective R P]
    (hc : IsDerivedCompleteAt K t)
    (e : precision t K i 0 ≅ (ModuleCat.restrictScalars π).obj P)
    [Module.Flat ℤ (precision t K (i+1) 0)]
    (hprev : ∀ n, Function.Surjective (rationalReduction t K (i-1) n))
    (hcur : ∀ n, Function.Surjective (rationalReduction t K i n)) :
    Module.Finite A ((H i).obj K) ∧ Module.Projective A ((H i).obj K) ∧
    Nonempty ((ModuleCat.extendScalars π).obj ((H i).obj K) ≅ P) := by
  obtain ⟨hf, u, _⟩ := cohomology_lift ι π t K i P hπ hker hc e hprev hcur
  let : Algebra R A := ι.toAlgebra
  have : Module.Finite A ((ModuleCat.extendScalars ι).obj P) :=
    inferInstanceAs (Module.Finite A (A ⊗[R] P))
  have : Module.Projective A ((ModuleCat.extendScalars ι).obj P) :=
    inferInstanceAs (Module.Projective A (A ⊗[R] P))
  exact ⟨Module.Finite.of_surjective u.hom.hom u.toLinearEquiv.surjective,
    Module.Projective.of_equiv u.toLinearEquiv,
    ⟨asIso (((adj(π)).homEquiv ((H i).obj K) P).symm (toPrecision t K i 0 ≫ e.hom))⟩⟩

end Masullo.ADII.Scholze.Projectivity
