module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Completion
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.Completeness
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Reduction of natural-number cochain complexes at all principal powers. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory HomologicalComplex

universe u
variable {S : Type u} [CommRing S] (s : S) (m : ℕ)

local notation "I" => Ideal.span (singleton s : Set S)
local notation "q" => Ideal.Quotient.mk (I ^ m)
local notation "E" => ModuleCat.extendScalars q
local notation "emb" => ComplexShape.embeddingUpNat
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

private theorem reduction_unit (M : ModuleCat.{u} S) :
    Function.Surjective ((η).app M) ∧
    ∀ x y : M, (η).app M x = (η).app M y ↔ x - y ∈ (I ^ m • ⊤ : Submodule S M) := by
  let e : ((E ⋙ ModuleCat.restrictScalars q).obj M) ≃ₗ[S]
      (M ⧸ (I ^ m • (⊤ : Submodule S M))) :=
    TensorProduct.quotTensorEquivQuotSMul M (I ^ m)
  have he (x : M) : e ((η).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ x
  constructor
  · intro z
    obtain ⟨x,hx⟩ := Submodule.mkQ_surjective _ (e z)
    exact ⟨x,e.injective ((he x).trans hx)⟩
  · intro x y
    rw [← e.injective.eq_iff, he, he, Submodule.Quotient.eq]

private theorem complete_unit (M : ModuleCat.{u} S) :
    IsIso ((E).map (ModuleCat.ofHom (AdicCompletion.of I M))) := by
  let H := ModuleCat.of S (AdicCompletion I M)
  let u : M ⟶ H := ModuleCat.ofHom (AdicCompletion.of I M)
  have h (x : M) : (E).map u ((η).app M x) = (η).app H (AdicCompletion.of I M x) := rfl
  have he (x y : H) : (η).app H x = (η).app H y ↔
      AdicCompletion.eval I M m x = AdicCompletion.eval I M m y := by
    rw [(reduction_unit s m H).2]
    change x - y ∈ (I ^ m • ⊤ : Submodule S (AdicCompletion I M)) ↔ _
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
  change IsIso ((E).map u)
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := (reduction_unit s m M).1 x
    obtain ⟨b, rfl⟩ := (reduction_unit s m M).1 y
    have hab := (he _ _).mp ((h a).symm.trans (hxy.trans (h b)))
    rw [AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq] at hab
    exact (reduction_unit s m M).2 a b |>.mpr hab
  · intro y
    obtain ⟨x, rfl⟩ := (reduction_unit s m H).1 y
    obtain ⟨a,ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I M m x)
    exact ⟨(η).app M a, (h a).trans ((he _ _).mpr ((AdicCompletion.eval_of ..).trans ha))⟩

/-- Classical termwise completion induces an isomorphism at every precision. -/
public theorem completed_reduction (K : CochainComplex (ModuleCat.{u} S) ℕ) :
    IsIso (((E).mapHomologicalComplex (.up ℕ)).map (principalCochainUnit s K)) := by
  have h (i : ℕ) : IsIso ((((E).mapHomologicalComplex (.up ℕ)).map
        (principalCochainUnit s K)).f i) := complete_unit s m (K.X i)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem extend_reg (K : CochainComplex (ModuleCat.{u} S) ℕ)
    (h : ∀ n, IsSMulRegular (K.X n) s) (i : ℤ) : IsSMulRegular ((K.extend emb).X i) (s ^ m) := by
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ((K.extendXIso emb hn).toLinearEquiv.isSMulRegular_congr _).mpr ((h n).pow m)
  · have : Subsingleton ((K.extend emb).X i) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X emb i (fun n e => hi ⟨n, e⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

/-- A quasi-isomorphism between complexes of s-regular modules remains a
quasi-isomorphism after ordinary reduction to S/(s)ᵐ, with quotient scalars. -/
public theorem quasiIso_reduction {K L : CochainComplex (ModuleCat.{u} S) ℕ}
    (g : K ⟶ L) [QuasiIso g] (h : ∀ n, IsSMulRegular (K.X n) s)
    (h' : ∀ n, IsSMulRegular (L.X n) s) :
    QuasiIso (((E).mapHomologicalComplex (.up ℕ)).map g) := by
  have := (quasiIso_extendMap_iff g emb).mpr inferInstance
  have hq := quasiIso_extendScalars_of_regular (I ^ m) (s ^ m) (Ideal.span_singleton_pow _ _)
    (extendMap g emb) (extend_reg s m K h) (extend_reg s m L h')
  let e := fun Y => mapHomologicalComplexExtendIso E Y emb
  exact (quasiIso_extendMap_iff _ emb).mp
    ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e K).symm (e L).symm
      (mapHomologicalComplexExtendIso_inv_naturality E K g emb).symm)).mp hq)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
