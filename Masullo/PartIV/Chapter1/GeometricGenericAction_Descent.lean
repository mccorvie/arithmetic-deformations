module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Etale.Basic
import Masullo.PartIV.Chapter1.GeometricGenericAction_Descent_Imports

/-! Galois descent by evaluation for Complete IV.1.2.3.1, pp. 381–382. -/

noncomputable section

namespace Masullo.PartIV.Chapter1.GeometricDescent

open scoped TensorProduct
open Module

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable (X : Type*) [MulAction Gal(L/K) X]

/-- Paper: Complete Theorem IV.1.2.3.1, p. 382. The algebra of Galois-equivariant
functions. In the geometric application the Galois action on the domain is
through inverse parameter lifts. -/
@[expose] public def functions : Subalgebra K (X → L) where
  carrier := { f | ∀ (σ : Gal(L/K)) (x : X), f (σ • x) = σ (f x) }
  add_mem' := fun {f g} hf hg σ x ↦ by
    rw [Pi.add_apply, Pi.add_apply, hf, hg, map_add]
  mul_mem' := fun {f g} hf hg σ x ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, hf, hg, map_mul]
  algebraMap_mem' := fun a σ _ ↦ (σ.commutes a).symm

variable [IsGalois K L]

-- Normalize a relation at one nonzero coefficient. Its Galois conjugates differ from
-- it by shorter relations, so the normalized coefficients already belong to K.
private theorem independent {ι : Type*} (v : ι → X → L)
    (hv : ∀ i, v i ∈ functions K L X) (hi : LinearIndependent K v) :
    LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro a ha j hj
    by_contra hj0
    let b := fun i ↦ a i / a j
    have bj : b j = 1 := div_self hj0
    have hb : ∑ i ∈ s, b i • v i = 0 := by
      simp only [b, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, ha, smul_zero]
    have hfix (i) (his : i ∈ s) : b i ∈ Set.range (algebraMap K L) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      have hc : ∑ i ∈ s, σ (b i) • v i = 0 := by
        ext x
        obtain ⟨y, rfl⟩ := MulAction.surjective σ x
        have e := congrArg σ (congrFun hb y)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          map_sum, map_mul, map_zero] at e ⊢
        exact (Finset.sum_congr rfl fun i _ ↦ congrArg (σ (b i) * ·) (hv i σ y)).trans e
      by_cases he : i = j
      · rw [he, bj, map_one]
      have hd : ∑ k ∈ s.erase j, (σ (b k) - b k) • v k = 0 := by
        rw [Finset.sum_erase _ (by rw [bj, map_one, sub_self, zero_smul])]
        simp only [sub_smul, Finset.sum_sub_distrib, hc, hb, sub_self]
      exact sub_eq_zero.mp (ih _ (Finset.erase_ssubset hj) _ hd i (Finset.mem_erase.mpr ⟨he, his⟩))
    choose! c hc using hfix
    have hsum : ∑ i ∈ s, c i • v i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i hi' ↦ ?_) hb
      rw [← algebraMap_smul L (c i), hc i hi']
    have hz := linearIndependent_iff'.mp hi s c hsum j hj
    exact zero_ne_one (α := L) (by rw [← bj, ← hc j hj, hz, map_zero])

private theorem dim_bound [Finite X] :
    Module.Finite K (functions K L X) ∧ finrank K (functions K L X) ≤ Nat.card X := by
  let b := Module.Free.chooseBasis K (functions K L X)
  let i := (functions K L X).val.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have h := independent K L X (i ∘ b) (fun j ↦ (b j).property)
    (b.linearIndependent.map' i (LinearMap.ker_eq_bot.mpr hi))
  let := Fintype.ofFinite X
  have := h.finite
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex K (functions K L X))
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [finrank_eq_card_basis b, Nat.card_eq_fintype_card, ← finrank_pi L (ι := X)]
  exact h.fintype_card_le_finrank

/-- A finite Galois set gives a finite étale algebra in characteristic zero. -/
public theorem finite_etale [Finite X] [CharZero K] :
    Module.Finite K (functions K L X) ∧ Algebra.Etale K (functions K L X) := by
  let A := functions K L X
  have : Module.Finite K A := (dim_bound K L X).1
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have : IsReduced A := isReduced_of_injective A.val Subtype.val_injective
  let (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  refine ⟨‹_›, ⟨(Algebra.FormallyEtale.iff_exists_algEquiv_prod K A).mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩
  exact ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi A).restrictScalars K,
    fun _ ↦ inferInstance⟩

section Etale

variable [IsAlgClosed L] (A : Type*) [CommRing A] [Algebra K A] [Algebra.Etale K A]
  [Module.Finite K A]

omit [IsGalois K L] in
private theorem point_count : Nat.card (A →ₐ[K] L) = finrank K A := by
  let B := L ⊗[K] A
  let e := (Algebra.TensorProduct.liftEquivRight K L A L).trans
    (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L B)
  have : Finite (PrimeSpectrum B) := Finite.of_surjective _ e.surjective
  let := Fintype.ofFinite (PrimeSpectrum B)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ← finrank_pi L,
    ← (Algebra.FormallyEtale.equivPiOfIsSepClosed L B).toLinearEquiv.finrank_eq]
  exact finrank_baseChange

omit [IsGalois K L] in
/-- Geometric points of a finite étale algebra distinguish its elements. -/
public theorem separate {a b : A} (h : ∀ x : A →ₐ[K] L, x a = x b) : a = b := by
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed L (L ⊗[K] A)
  apply Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective
  apply e.injective
  funext p
  exact h (((Pi.evalAlgHom L _ p).comp e.toAlgHom).restrictScalars K |>.comp
    Algebra.TensorProduct.includeRight)

local instance postcompose : MulAction Gal(L/K) (A →ₐ[K] L) where
  smul σ x := σ.toAlgHom.comp x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Evaluation identifies an étale algebra with the equivariant functions on its points. -/
private theorem evaluation :
    ∃ e : A ≃ₐ[K] functions K L (A →ₐ[K] L), ∀ a (x : A →ₐ[K] L), (e a).val x = x a := by
  let d := functions K L (A →ₐ[K] L)
  let ev := (AlgHom.pi (fun x : A →ₐ[K] L ↦ x)).codRestrict d (fun _ _ _ ↦ rfl)
  have hinj : Function.Injective ev := fun a b h ↦ separate K L A
    (fun x ↦ congrArg (fun f : d ↦ f.val x) h)
  obtain ⟨hf, hle⟩ := dim_bound K L (A →ₐ[K] L)
  rw [point_count] at hle
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := ev.toLinearMap) hinj) hle
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ev.toLinearMap) he).mp hinj
  exact ⟨AlgEquiv.ofBijective ev ⟨hinj, hs⟩, fun _ _ ↦ rfl⟩

/-- Maps on geometric points commuting with postcomposition descend to algebra maps. -/
public theorem pullback {B : Type*} [CommRing B] [Algebra K B]
    (p : (A →ₐ[K] L) → (B →ₐ[K] L))
    (hp : ∀ (σ : Gal(L/K)) x, p (σ.toAlgHom.comp x) = σ.toAlgHom.comp (p x)) :
    ∃ u : B →ₐ[K] A, ∀ x b, x (u b) = p x b := by
  obtain ⟨e, he⟩ := evaluation K L A
  let g := (AlgHom.pi p).codRestrict (functions K L (A →ₐ[K] L))
    (fun b σ x ↦ DFunLike.congr_fun (hp σ x) b)
  refine ⟨e.symm.toAlgHom.comp g, fun x b ↦ ?_⟩
  change x (e.symm (g b)) = _
  rw [← he, e.apply_symm_apply]
  rfl

end Etale

-- A value fixed by the stabilizer extends equivariantly over its orbit and by zero elsewhere.
private theorem extend (x : X) (w : L)
    (hw : w ∈ IntermediateField.fixedField (MulAction.stabilizer Gal(L/K) x)) :
    ∃ f : functions K L X, f.val x = w ∧
      ∀ y ∉ MulAction.orbit Gal(L/K) x, f.val y = 0 := by
  classical
  let f (y : X) := if hy : ∃ σ : Gal(L/K), σ • x = y then hy.choose w else 0
  have hv (σ : Gal(L/K)) : f (σ • x) = σ w := by
    have h : ∃ τ : Gal(L/K), τ • x = σ • x := ⟨σ, rfl⟩
    rw [show f (σ • x) = h.choose w from dite_eq_left h]
    have hm : σ⁻¹ * h.choose ∈ MulAction.stabilizer Gal(L/K) x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, h.choose_spec, inv_smul_smul]
    exact (σ.symm_apply_eq.mp ((IntermediateField.mem_fixedField_iff _ _).mp hw _ hm))
  have hz (y) (h : y ∉ MulAction.orbit Gal(L/K) x) : f y = 0 := dite_eq_right h
  refine ⟨⟨f, ?_⟩, (one_smul Gal(L/K) x ▸ hv 1 : f x = w), hz⟩
  intro σ y
  by_cases h : y ∈ MulAction.orbit Gal(L/K) x
  · obtain ⟨τ, rfl⟩ := h
    rw [← mul_smul, hv, hv]
    rfl
  · rw [hz y h, map_zero, hz]
    rintro ⟨τ, ht⟩
    exact h ⟨σ⁻¹ * τ, by dsimp only at ht ⊢; rw [mul_smul, ht, inv_smul_smul]⟩

/-- Evaluation exhausts, without repetitions, the points of the descended algebra. -/
public theorem points [Finite X] [CharZero K] [IsAlgClosed L]
    (hs : ∀ x : X, IsClosed (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K))) :
    Function.Bijective (fun x : X ↦ (Pi.evalAlgHom K (fun _ : X ↦ L) x).comp
      (functions K L X).val) := by
  obtain ⟨hf, he⟩ := finite_etale K L X
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (functions K L X →ₐ[K] L)
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  have hi : Function.Injective (fun x : X ↦ (Pi.evalAlgHom K (fun _ : X ↦ L) x).comp
      (functions K L X).val) := by
    intro x y h
    have hh (f : functions K L X) : f.val x = f.val y := DFunLike.congr_fun h f
    obtain ⟨f, hf, hz⟩ := extend K L X x 1 (one_mem _)
    have hy : y ∈ MulAction.orbit Gal(L/K) x := by
      by_contra h'
      exact one_ne_zero (hf.symm.trans ((hh f).trans (hz y h')))
    obtain ⟨σ, rfl⟩ := hy
    let S : ClosedSubgroup Gal(L/K) := ⟨MulAction.stabilizer Gal(L/K) x, hs x⟩
    symm
    change σ ∈ S.toSubgroup
    rw [← InfiniteGalois.fixingSubgroup_fixedField S, IntermediateField.mem_fixingSubgroup_iff]
    intro w hw
    obtain ⟨g, hg, _⟩ := extend K L X x w hw
    rw [← hg, ← g.property, hh g]
  refine ⟨hi, le_antisymm (Nat.card_le_card_of_injective _ hi) ?_⟩
  rw [point_count]
  exact (dim_bound K L X).2

end Masullo.PartIV.Chapter1.GeometricDescent
