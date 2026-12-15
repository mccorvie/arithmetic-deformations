module

public import StacksFrontier.LinearAlgebra.ExteriorPower.Koszul
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Exactness of the cochain Koszul complex for commuting operators admitting
primitives that commute with the other operators. -/
noncomputable section
namespace Masullo.ADIV.SlotKoszul
open scoped TensorProduct Classical
open exteriorPower
universe u
variable {B M ι : Type u} [CommRing B] [AddCommGroup M] [Module B M] [Fintype ι]
local notation "Ω" p:arg => (⋀[B]^(p) (ι →₀ B))
local notation "e" i:arg => (Finsupp.single i (1 : B))
local notation "c" i:arg => contraction (Finsupp.lapply (R := B) (M := B) i)
local notation "W" i:arg => wedgeLeft (e i)

variable (D H : ι → M →ₗ[B] M)
  (d : ∀ p : ℕ, M ⊗[B] (⋀[B]^p (ι →₀ B)) →ₗ[B] M ⊗[B] (⋀[B]^(p+1) (ι →₀ B)))

private theorem cartan (i j : ι) (p : ℕ) (w : Ω (p+1)) :
    (c i) (p+1) ((W j) (p+1) w) + (W j) p ((c i) p w) =
      if j = i then w else 0 := by
  have h := LinearMap.congr_fun
    (contraction_comp_wedgeLeft_add_wedgeLeft_comp_contraction
      (Finsupp.lapply (R := B) (M := B) i) (e j) p) w
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.lapply_apply, Finsupp.single_apply] at h
  rw [h, ite_smul, one_smul, zero_smul]

private def step (i : ι) (p : ℕ) :
    M ⊗[B] Ω (p+1) →ₗ[B] M ⊗[B] Ω p :=
  TensorProduct.map (H i) ((c i) p)

private def remainder (i : ι) (p : ℕ) :
    M ⊗[B] Ω (p+1) →ₗ[B] M ⊗[B] Ω (p+1) :=
  LinearMap.id - (step H i (p+1)).comp (d (p+1)) - (d p).comp (step H i p)

private theorem remainder_tmul
    (hd : ∀ p x w, d p (x ⊗ₜ w) = ∑ i, D i x ⊗ₜ[B] (W i) p w)
    (hp : ∀ i x, D i (H i x) = x)
    (hc : ∀ i j, i ≠ j → ∀ x, D j (H i x) = H i (D j x))
    (i : ι) (p : ℕ) (x : M) (w : Ω (p+1)) :
    remainder H d i p (x ⊗ₜ w) =
      (x - H i (D i x)) ⊗ₜ[B] (c i) (p+1) ((W i) (p+1) w) := by
  simp only [remainder, step, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    hd, TensorProduct.map_tmul, map_sum]
  rw [← sub_add_eq_sub_sub, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [hp, TensorProduct.sub_tmul]
    have hi := cartan i i p w
    rw [ite_eq_left rfl] at hi
    have hz := congrArg (fun y => x ⊗ₜ[B] y) hi
    rw [TensorProduct.tmul_add] at hz
    exact sub_eq_of_eq_add (by rw [← hz]; abel)
  · intro j _ hj
    rw [hc i j (Ne.symm hj), ← TensorProduct.tmul_add, cartan, ite_eq_right hj,
      TensorProduct.tmul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

private theorem contracted_word (i : ι) (p : ℕ) (v : Fin (p+1) → ι) :
    let w := ιMulti B (p+1) fun k => e (v k)
    (c i) (p+1) ((W i) (p+1) w) = if ∃ k, v k = i then 0 else w := by
  intro w
  split
  · next h =>
    obtain ⟨k,hk⟩ := h
    have hz : (W i) (p+1) w = 0 := by
      unfold w
      rw [wedgeLeft_ιMulti]
      apply (ιMulti B (p+2)).map_eq_zero_of_eq _ _ (Ne.symm (Fin.succ_ne_zero k))
      simp only [Fin.cons_zero, Fin.cons_succ, hk]
    rw [hz, map_zero]
  · next h =>
    have hz : (c i) p w = 0 := by
      unfold w
      rw [contraction_ιMulti]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finsupp.lapply_apply, Finsupp.single_eq_of_ne (fun hk => h ⟨k, hk.symm⟩),
        zero_smul, smul_zero]
    have hi := cartan i i p w
    rwa [hz, map_zero, add_zero, ite_eq_left rfl] at hi

private theorem eliminate
    (hd : ∀ p x w, d p (x ⊗ₜ w) = ∑ i, D i x ⊗ₜ[B] (W i) p w)
    (hsq : ∀ p z, d (p+1) (d p z) = 0)
    (hp : ∀ i x, D i (H i x) = x)
    (hc : ∀ i j, i ≠ j → ∀ x, D j (H i x) = H i (D j x))
    (p : ℕ) (S : Finset ι) :
    ∃ P : M ⊗[B] Ω (p+1) →ₗ[B] M ⊗[B] Ω (p+1),
      (∀ z, d (p+1) z = 0 → ∃ y, d p y = z - P z) ∧
      ∀ (x : M) (v : Fin (p+1) → ι), ∃ a : M,
        P (x ⊗ₜ ιMulti B (p+1) (fun k => e (v k))) =
          a ⊗ₜ[B] ιMulti B (p+1) (fun k => e (v k)) ∧
          ∀ k, v k ∈ S → a = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id, fun z _ => ⟨0, by rw [map_zero, LinearMap.id_apply, sub_self]⟩,
      fun x v => ⟨x,rfl,fun k hk => (Finset.notMem_empty _ hk).elim⟩⟩
  | @insert i S _ ih =>
    obtain ⟨P, hP, hw⟩ := ih
    refine ⟨(remainder H d i p).comp P, ?_, ?_⟩
    · intro z hz
      obtain ⟨y,hy⟩ := hP z hz
      have h0 := hsq p y
      rw [hy, map_sub, hz, zero_sub, neg_eq_zero] at h0
      refine ⟨y + step H i p (P z), ?_⟩
      rw [map_add, hy, LinearMap.comp_apply, remainder, LinearMap.sub_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, h0, map_zero, sub_zero, LinearMap.comp_apply]
      abel
    · intro x v
      obtain ⟨a, ha, hz⟩ := hw x v
      rw [LinearMap.comp_apply, ha, remainder_tmul D H d hd hp hc, contracted_word]
      split
      · exact ⟨0, by rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul], fun _ _ => rfl⟩
      · next h =>
        refine ⟨_, rfl, fun k hk => ?_⟩
        rw [hz k ((Finset.mem_insert.mp hk).resolve_left (fun he => h ⟨k,he⟩)), map_zero,
          map_zero, sub_zero]

/-- Every closed positive-degree form is exact. The primitive used in one
direction has to commute only with the derivatives in the other directions. -/
public theorem positive
    (hd : ∀ p x w, d p (x ⊗ₜ w) = ∑ i, D i x ⊗ₜ[B] (W i) p w)
    (hsq : ∀ p z, d (p+1) (d p z) = 0)
    (hp : ∀ i x, D i (H i x) = x)
    (hc : ∀ i j, i ≠ j → ∀ x, D j (H i x) = H i (D j x))
    (p : ℕ) (z : M ⊗[B] Ω (p+1)) (hz : d (p+1) z = 0) : ∃ y, d p y = z := by
  obtain ⟨P,hP,hw⟩ := eliminate D H d hd hsq hp hc p Finset.univ
  obtain ⟨y,hy⟩ := hP z hz
  suffices P = 0 by rw [this, LinearMap.zero_apply, sub_zero] at hy; exact ⟨_,hy⟩
  have hs : Submodule.span B (Set.range fun i : ι => e i) = ⊤ := by
    rw [← Set.image_univ, ← Finsupp.supported_eq_span_single, Finsupp.supported_univ]
  apply TensorProduct.ext'
  intro x w
  let t := TensorProduct.mk B M (Ω (p+1)) x
  suffices P.comp t = 0 from LinearMap.congr_fun this w
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (ιMulti_span_of_span B (p+1) _ hs)]
  rintro ⟨_, a, h, rfl⟩
  choose v hv using fun k => h (Set.mem_range_self (f := a) k)
  change P (x ⊗ₜ[B] ιMulti B (p+1) a) = 0
  obtain ⟨b,hb,hz'⟩ := hw x v
  rw [← funext hv, hb, hz' 0 (Finset.mem_univ _), TensorProduct.zero_tmul]

/-- In degree zero the tensor with the empty wedge is an isomorphism. -/
public def emptyEquiv (B M ι : Type u) [CommRing B] [AddCommGroup M] [Module B M] :
    M ⊗[B] (⋀[B]^0 (ι →₀ B)) ≃ₗ[B] M :=
  (TensorProduct.congr (LinearEquiv.refl B M) (zeroEquiv B (ι →₀ B))).trans
    (TensorProduct.rid B M)

/-- Evaluation on a pure tensor with the empty wedge. -/
public theorem empty_apply (x : M) :
    emptyEquiv B M ι (x ⊗ₜ[B] ιMulti B 0 Fin.elim0) = x := by
  rw [emptyEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, zeroEquiv_ιMulti,
    LinearEquiv.refl_apply, TensorProduct.rid_tmul, one_smul]

/-- A closed coefficient is in the joint kernel. -/
public theorem closed
    (hd : ∀ p x w, d p (x ⊗ₜ w) = ∑ i, D i x ⊗ₜ[B] (W i) p w)
    (x : M) (hx : d 0 (x ⊗ₜ ιMulti B 0 Fin.elim0) = 0) (i : ι) : D i x = 0 := by
  let w : Ω 0 := ιMulti B 0 Fin.elim0
  have h := congrArg (TensorProduct.map (LinearMap.id (R := B) (M := M)) ((c i) 0)) hx
  rw [hd, map_zero, map_sum, Finset.sum_eq_single i] at h
  · have h1 := LinearMap.congr_fun (contraction_comp_wedgeLeft_zero
      (Finsupp.lapply (R := B) (M := B) i) (e i)) w
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.single_eq_same, one_smul,
      LinearMap.id_apply, w] at h1
    rw [TensorProduct.map_tmul, LinearMap.id_apply, h1] at h
    rw [← empty_apply (ι := ι) (B := B) (D i x), h, map_zero]
  · intro j _ hj
    have h1 := LinearMap.congr_fun (contraction_comp_wedgeLeft_zero
      (Finsupp.lapply (R := B) (M := B) i) (e j)) w
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.single_eq_of_ne' hj,
      zero_smul, LinearMap.zero_apply, w] at h1
    rw [TensorProduct.map_tmul, h1, TensorProduct.tmul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim
end Masullo.ADIV.SlotKoszul
