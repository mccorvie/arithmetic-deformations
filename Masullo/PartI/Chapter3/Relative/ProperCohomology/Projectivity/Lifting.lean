module

public import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part I, Chapter 3.

ADII v1, proof of Theorem 9.3.1, p. 27. Lifting a projective special fibre.
We use the recurrence criterion for derived completeness to sum the lifts. In particular
there is no finiteness or separatedness hypothesis on the module being studied. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory DerivedCompleteRecurrence
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

section Recurrences

variable {A : Type} [CommRing A] {M N : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- A subset on which division by `t` can be continued indefinitely vanishes
when the homogeneous recurrence has only the zero solution. -/
theorem eq_zero_of_divisible (t : A) (hi : Function.Injective (recurrence (M := M) t))
    (D : M → Prop) (step : ∀ x, D x → ∃ y, D y ∧ t • y = x)
    (x : M) (hx : D x) : x = 0 := by
  choose div hd he using fun a : Subtype D => step a.1 a.2
  let next : Subtype D → Subtype D := fun a => ⟨div a, hd a⟩
  let u : ℕ → M := fun n => (next^[n] ⟨x, hx⟩).1
  have hz : recurrence t u = 0 := by
    funext n
    rw [recurrence_apply]
    apply sub_eq_zero.mpr
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact (he _).symm
  exact congrFun (hi (hz.trans (map_zero _).symm)) 0

private theorem surj_of_recurrence (t : A) (g : N →ₗ[A] M)
    (hi : Function.Injective (recurrence (M := M) t))
    (hs : Function.Surjective (recurrence (M := N) t))
    (step : ∀ x, ∃ y z, x - t • z = g y) : Function.Surjective g := by
  choose digit rest hstep using step
  intro x
  let u : ℕ → M := fun n => rest^[n] x
  obtain ⟨v, hv⟩ := hs (fun n => digit (u n))
  have he : recurrence t u = recurrence t (fun n => g (v n)) := by
    funext n
    rw [recurrence_map_apply, hv, recurrence_apply]
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact hstep _
  exact ⟨v 0, (congrFun (hi he) 0).symm⟩

private theorem bijective_of_lift_mod (t : A) (g : N →ₗ[A] M)
    (hi : Function.Injective (recurrence (M := M) t))
    (hc : IsAdicComplete (Ideal.span {t}) N)
    (hr : IsSMulRegular M t)
    (hk : ∀ y, g y = 0 → ∃ z, t • z = y)
    (step : ∀ x, ∃ y z, x - t • z = g y) : Function.Bijective g := by
  have hd := (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A
    (Ideal.span {t}) N).1 hc
  have hb : Function.Bijective (recurrence (M := N) t) :=
    (isDerivedCompleteModule_iff_forall_bijective_recurrence _ _).mp hd t
      (Ideal.subset_span rfl)
  refine ⟨?_, surj_of_recurrence t g hi hb.2 step⟩
  rw [injective_iff_map_eq_zero]
  apply eq_zero_of_divisible t hb.1 (fun y => g y = 0)
  intro y hy
  obtain ⟨z, rfl⟩ := hk y hy
  rw [map_smul] at hy
  exact ⟨z, isSMulRegular_iff_right_eq_zero_of_smul.mp hr _ hy, rfl⟩

end Recurrences

section Lifts

variable {A R : Type} [CommRing A] [CommRing R] {M : ModuleCat.{0} A} {P : ModuleCat.{0} R}

/-- Every tensor at the augmentation is a single pure tensor with coefficient one. -/
private theorem one_tensor_of_surjective (π : A →+* R) (hp : Function.Surjective π)
    (v : (ModuleCat.extendScalars π).obj M) :
    ∃ x : M, (ModuleCat.extendRestrictScalarsAdj π).unit.app M x = v := by
  let : Algebra A R := π.toAlgebra
  change ∃ x : M, (1 : R) ⊗ₜ[A] x = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨a, rfl⟩ := hp r
    refine ⟨a • x, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add u v hu hv =>
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    exact ⟨x + y, TensorProduct.tmul_add ..⟩

/-- The canonical special fibre isomorphism is induced by the specified reduction map. -/
theorem isIso_specialFibre (t : A) (π : A →+* R) (hp : Function.Surjective π) (ht : π t = 0)
    (q : M ⟶ (ModuleCat.restrictScalars π).obj P) (hs : Function.Surjective q)
    (hk : ∀ x, q x = 0 → ∃ y, t • y = x) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj π).homEquiv M P).symm q) := by
  let g := ((ModuleCat.extendRestrictScalarsAdj π).homEquiv M P).symm q
  let u := (ModuleCat.extendRestrictScalarsAdj π).unit.app M
  have hu (x : M) : g (u x) = q x :=
    congrArg (fun f : M ⟶ (ModuleCat.restrictScalars π).obj P => f x)
      (((ModuleCat.extendRestrictScalarsAdj π).homEquiv M P).apply_symm_apply q)
  change IsIso g
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨x, rfl⟩ := one_tensor_of_surjective π hp v
    obtain ⟨y, rfl⟩ := hk x ((hu x).symm.trans hv)
    change u (t • y) = 0
    rw [map_smul, ModuleCat.restrictScalars.smul_def, ht, zero_smul]
    rfl
  · intro z
    obtain ⟨x, hx⟩ := hs z
    exact ⟨u x, (hu x).trans hx⟩

private theorem tensor_mod (ι : R →+* A) (π : A →+* R) (t : A)
    (hπ : π.comp ι = RingHom.id R) (hker : RingHom.ker π = Ideal.span {t})
    (x : (ModuleCat.extendScalars ι).obj P) :
    ∃ (p : P) (y : (ModuleCat.extendScalars ι).obj P),
      x = (let z : (ModuleCat.extendScalars ι).obj P :=
        (ModuleCat.extendRestrictScalarsAdj ι).unit.app P p
        z + t • y) := by
  let : Algebra R A := ι.toAlgebra
  revert x
  change ∀ x : A ⊗[R] P, ∃ (p : P) (y : A ⊗[R] P), x = (1 : A) ⊗ₜ[R] p + t • y
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    have ha : a - ι (π a) ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hπ, RingHom.id_apply, sub_self]
    rw [hker, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    refine ⟨π a • p, b ⊗ₜ[R] p, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
      smul_eq_mul, ← TensorProduct.add_tmul]
    exact congrArg (fun z : A => z ⊗ₜ[R] p) ((sub_eq_iff_eq_add'.mp hb))
  | add x y hx hy =>
    obtain ⟨p, u, rfl⟩ := hx
    obtain ⟨q, v, rfl⟩ := hy
    exact ⟨p + q, u + v, by rw [TensorProduct.tmul_add, smul_add, add_add_add_comm]⟩

private theorem lift_section (ι : R →+* A) (π : A →+* R) (hπ : π.comp ι = RingHom.id R)
    [Module.Projective R P] (q : M ⟶ (ModuleCat.restrictScalars π).obj P)
    (hs : Function.Surjective q) :
    ∃ g : (ModuleCat.extendScalars ι).obj P ⟶ M,
      ∀ p : P, q (g ((ModuleCat.extendRestrictScalarsAdj ι).unit.app P p)) = p := by
  let : Module R M := Module.compHom M ι
  let q' : M →ₗ[R] P :=
    { toFun := fun x => q x
      map_add' := fun x y => q.hom.map_add x y
      map_smul' := fun r x => by
        exact (q.hom.map_smul (ι r) x).trans
          (congrArg (fun a : R => a • (show P from q x)) (DFunLike.congr_fun hπ r)) }
  obtain ⟨s, h⟩ := q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let g := ((ModuleCat.extendRestrictScalarsAdj ι).homEquiv P M).symm (ModuleCat.ofHom s)
  refine ⟨g, fun p => ?_⟩
  have hg : g ((ModuleCat.extendRestrictScalarsAdj ι).unit.app P p) = s p :=
    congrArg (fun f : P ⟶ (ModuleCat.restrictScalars ι).obj M => f p)
      (((ModuleCat.extendRestrictScalarsAdj ι).homEquiv P M).apply_symm_apply (ModuleCat.ofHom s))
  rw [hg]
  exact DFunLike.congr_fun h p

/-- For a split principal augmentation of a complete ring, a regular module with
no nonzero infinitely divisible sequences and finite projective fibre is extended
from that fibre. The isomorphism lifts the identity with respect to `q`. -/
theorem exists_liftIso (ι : R →+* A) (π : A →+* R) (t : A)
    (hπ : π.comp ι = RingHom.id R) (hker : RingHom.ker π = Ideal.span {t})
    [IsAdicComplete (Ideal.span {t}) A] [Module.Finite R P] [Module.Projective R P]
    (q : M ⟶ (ModuleCat.restrictScalars π).obj P) (hs : Function.Surjective q)
    (hk : ∀ x, q x = 0 → ∃ y, t • y = x) (hr : IsSMulRegular M t)
    (hi : Function.Injective (recurrence (M := M) t)) :
    ∃ e : (ModuleCat.extendScalars ι).obj P ≅ M,
      ∀ p : P, q (e.hom ((ModuleCat.extendRestrictScalarsAdj ι).unit.app P p)) = p := by
  obtain ⟨g, hg⟩ := lift_section ι π hπ q hs
  let u : P →+ (ModuleCat.extendScalars ι).obj P :=
    ((ModuleCat.extendRestrictScalarsAdj ι).unit.app P).hom.toAddMonoidHom
  have ht : π t = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.subset_span rfl)
  have hc : IsAdicComplete (Ideal.span {t}) ((ModuleCat.extendScalars ι).obj P) := by
    let : Algebra R A := ι.toAlgebra
    exact IsAdicComplete.of_finite_projective (Ideal.span {t}) (A ⊗[R] P)
  have hb : Function.Bijective g := by
    apply bijective_of_lift_mod t g.hom hi hc hr
    · intro x hx
      obtain ⟨p, y, he⟩ := tensor_mod ι π t hπ hker x
      change x = u p + t • y at he
      have h0 : q (g x) = 0 := by rw [show g x = 0 from hx, map_zero]
      rw [he, map_add, map_smul, map_add, map_smul, ModuleCat.restrictScalars.smul_def,
        ht, zero_smul] at h0
      have hp : p = 0 := (hg p).symm.trans ((add_zero _).symm.trans h0)
      rw [hp, map_zero, zero_add] at he
      exact ⟨y, he.symm⟩
    · intro x
      obtain ⟨z, hz⟩ := hk (x - g (u (q x))) (by rw [map_sub]; exact sub_eq_zero.mpr (hg _).symm)
      exact ⟨u (q x), z, by rw [hz, sub_sub_cancel]⟩
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr hb
  exact ⟨asIso g, hg⟩

end Lifts

end Masullo.ADII.Scholze.Projectivity
