module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Normalized
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Universal
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete I.3.5.3.1, p. 102. The regular-pair test for termwise
completion on normalized cochains. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory ModuleCat PrimeAction Hab.PeriodNormalization
open scoped Pointwise Simplicial

variable {A R : Type} [CommRing A] [CommRing R] (t a : A)
local notation "I" => Ideal.span {(t : A), a}

/-- The unit of ordinary termwise completion. -/
@[expose] def unit (J : Ideal A) : 𝟭 (ModuleCat.{0} A) ⟶ complete J where
  app M := ModuleCat.ofHom (AdicCompletion.of J M)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (AdicCompletion.map_of J f.hom x).symm)

private theorem pair_mem (M : ModuleCat.{0} A) (x : M) :
    x ∈ I • (⊤ : Submodule A M) ↔ ∃ y z : M, x = t • y + a • z := by
  rw [Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
    Submodule.ideal_span_singleton_smul]
  constructor
  · intro h
    obtain ⟨_, ⟨y, _, rfl⟩, _, ⟨z, _, rfl⟩, he⟩ := Submodule.mem_sup.mp h
    exact ⟨y, z, he.symm⟩
  · rintro ⟨y, z, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨y, Submodule.mem_top, rfl⟩, _, ⟨z, Submodule.mem_top, rfl⟩, rfl⟩

private theorem eval_zero (M : ModuleCat.{0} A) (z : AdicCompletion I M) :
    AdicCompletion.eval I M 1 z = 0 ↔ ∃ y w : (complete I).obj M, z = t • y + a • w := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
    (Submodule.fg_span (Set.toFinite _)), pow_one]
  exact pair_mem t a ((complete I).obj M) z

/-- The completion map induces an isomorphism on the ordinary joint
quotient, which computes reduction on regular terms. -/
theorem unit_pair (M : ModuleCat.{0} A) (hM : PairRegular t a M)
    (hc : PairRegular t a ((complete I).obj M)) : PairComparison t a ((unit I).app M) := by
  refine ⟨hM, hc, ?_, ?_⟩
  · intro (z : AdicCompletion I M)
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.val 1)
    refine ⟨x, (eval_zero t a M (z - AdicCompletion.of I M x)).mp ?_⟩
    rw [map_sub, sub_eq_zero]
    exact hx.symm
  · intro x b c h
    have he := (eval_zero t a M (AdicCompletion.of I M x)).mpr ⟨b,c,h⟩
    have hx : x ∈ (I ^ 1) • (⊤ : Submodule A M) := Submodule.Quotient.mk_eq_zero _ |>.mp he
    rw [pow_one] at hx
    exact (pair_mem t a M x).mp hx

/-- A comparison of terms can transport the regular-pair condition. -/
theorem regular_iso {M N : ModuleCat.{0} A} (e : M ≅ N) (hN : PairRegular t a N) :
    PairRegular t a M := by
  let f := e.toLinearEquiv
  constructor
  · intro x y he
    apply f.injective
    apply hN.regular
    dsimp only at he ⊢
    rw [← map_smul, ← map_smul, he]
  · intro x y he
    obtain ⟨z, hz⟩ := hN.cancel (f x) (f y) (by rw [← map_smul, ← map_smul, he])
    exact ⟨f.symm z, f.injective (by rw [map_smul, f.apply_symm_apply, hz])⟩

private theorem regular_kernel (X : CosimplicialObject (ModuleCat.{0} A))
    (hx : ∀ n : ℕ, PairRegular t a (X.obj ⦋n⦌)) (n : ℕ) :
    PairRegular t a (ModuleCat.of A (jointKernel X n)) := by
  constructor
  · intro x y he
    exact Subtype.ext ((hx n).regular (congrArg Subtype.val he))
  · intro (x : jointKernel X n) (y : jointKernel X n) he
    obtain ⟨z, hz⟩ := (hx n).cancel x.val y.val (congrArg Subtype.val he)
    have hm : z ∈ jointKernel X n := by
      cases n with
      | zero => exact Submodule.mem_top
      | succ n =>
        have h := x.property
        simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at h ⊢
        intro i
        apply (hx n).regular
        dsimp only
        rw [← map_smul, ← hz, h i, smul_zero]
    exact ⟨⟨z, hm⟩, Subtype.ext hz⟩

/-- Regularity after additive scalar change in every cosimplicial degree
implies regularity after scalar change on the original normalized terms. -/
theorem regular_normalize (G : ModuleCat.{0} R ⥤ ModuleCat.{0} A) [G.Additive]
    (X : CosimplicialObject (ModuleCat.{0} R))
    (hX : ∀ n : ℕ, PairRegular t a (G.obj (X.obj ⦋n⦌))) (n : ℕ) :
    PairRegular t a (G.obj ((normalizedComplex X).X n)) :=
  regular_iso t a ((HomologicalComplex.eval _ _ n).mapIso ((moduleNormalizationIso G).app X))
    (regular_kernel t a (X ⋙ G) hX n)

end Masullo.ADII.Scholze.ToricNerve
