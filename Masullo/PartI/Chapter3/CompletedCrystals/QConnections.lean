module

public import Masullo.PartI.Chapter3.Relative.FramedComplex
import Masullo.PartI.Chapter3.CompletedCrystals.QConnections_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §9.4, p. 28 (TeX lines 1925–1963). Finite projective coefficients and
divided power quasi-nilpotence: `q`-connections on finite projective `A`-modules,
`A = R⟦h⟧`, their dilations, the quasi-nilpotence condition (9.4.1), the category
`𝒬_x(R)`, and its unit and tensor objects. The symmetric monoidal structure of
`𝒬_x(R)` and Theorem 9.4.1 are stated in `Sec9h`, after the finite logarithm of
Lemma 9.4.2 (`Sec9g`) which pins down the canonical change of frame.

Model: `A = hat(S ⊗ R)` for an étale frame `F : ZFrame d R`; `γᵢ = F.lift.shift i` and
`∂_{q,i} = F.lift.partialOp i` (Sec6d, Sec9e). The ring `hat(S ⊗ R)` is identified with
`R⟦h⟧ = PowerSeries R` and `𝒬_x(R)` with the framed category `Site.Frame.Connection` of
Theorem 8.3.1 (`Sec8f`) in `Sec9i` (`constLiftEquiv`, `toSiteEquiv`). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A

variable {d : ℕ} {R : Type} [CommRing R]

/-! ### Private helpers (generic ring) -/

section Sec9fGeneric

variable {A : Type} [CommRing A] {M N : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- The tensor operator on simple tensors, as a biadditive map. -/
private def sec9f_bihom (c : A) (DM : M →+ M) (DN : N →+ N) : M →+ N →+ M ⊗[A] N :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk'
      (fun w => DM v ⊗ₜ[A] w + v ⊗ₜ[A] DN w + c • (DM v ⊗ₜ[A] DN w))
      (fun w w' => by
        simp only [map_add, TensorProduct.tmul_add, smul_add]
        abel))
    (fun v v' => by
      ext w
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, TensorProduct.add_tmul,
        smul_add]
      abel)

private theorem sec9f_bihom_apply (c : A) (DM : M →+ M) (DN : N →+ N) (v : M) (w : N) :
    sec9f_bihom c DM DN v w = DM v ⊗ₜ[A] w + v ⊗ₜ[A] DN w + c • (DM v ⊗ₜ[A] DN w) := rfl

/-- The twisted Leibniz rule on a simple tensor, in both variables. -/
private theorem sec9f_bihom_smul (c : A) (σ δ : A → A) (DM : M →+ M) (DN : N →+ N)
    (hc : ∀ f, c * δ f = σ f - f)
    (hM : ∀ f v, DM (f • v) = δ f • v + σ f • DM v)
    (hN : ∀ f w, DN (f • w) = δ f • w + σ f • DN w) (f : A) (v : M) (w : N) :
    sec9f_bihom c DM DN (f • v) w =
        δ f • (v ⊗ₜ[A] w) + σ f • sec9f_bihom c DM DN v w ∧
      sec9f_bihom c DM DN v (f • w) =
        δ f • (v ⊗ₜ[A] w) + σ f • sec9f_bihom c DM DN v w := by
  have key : ∀ X : M ⊗[A] N, f • X + c • δ f • X = σ f • X := fun X => by
    rw [smul_smul, hc, sub_smul]; abel
  constructor
  · simp only [sec9f_bihom_apply, hM, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      smul_add]
    rw [← key (v ⊗ₜ[A] DN w), smul_comm (σ f) c]
    abel
  · simp only [sec9f_bihom_apply, hN, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      smul_add]
    rw [← key (DM v ⊗ₜ[A] w), smul_comm (σ f) c]
    abel

/-- Existence and uniqueness of the tensor operator. -/
private theorem sec9f_exists_tensorD (c : A) (σ δ : A → A) (DM : M →+ M) (DN : N →+ N)
    (hc : ∀ f, c * δ f = σ f - f)
    (hM : ∀ f v, DM (f • v) = δ f • v + σ f • DM v)
    (hN : ∀ f w, DN (f • w) = δ f • w + σ f • DN w) :
    ∃! T : M ⊗[A] N →+ M ⊗[A] N, ∀ v w,
      T (v ⊗ₜ w) = DM v ⊗ₜ w + v ⊗ₜ DN w + c • (DM v ⊗ₜ DN w) := by
  refine ⟨TensorProduct.liftAddHom (sec9f_bihom c DM DN) (fun r m n => ?_), fun v w => ?_,
    fun T' hT' => ?_⟩
  · rw [(sec9f_bihom_smul c σ δ DM DN hc hM hN r m n).1,
      (sec9f_bihom_smul c σ δ DM DN hc hM hN r m n).2]
  · rw [TensorProduct.liftAddHom_tmul, sec9f_bihom_apply]
  · refine DFunLike.ext _ _ fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul v w => rw [hT', TensorProduct.liftAddHom_tmul, sec9f_bihom_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The twisted Leibniz rule of a tensor operator. -/
private theorem sec9f_tensor_leibniz (c : A) (σ δ : A → A) (DM : M →+ M) (DN : N →+ N)
    (hc : ∀ f, c * δ f = σ f - f)
    (hM : ∀ f v, DM (f • v) = δ f • v + σ f • DM v)
    (hN : ∀ f w, DN (f • w) = δ f • w + σ f • DN w)
    (T : M ⊗[A] N →+ M ⊗[A] N)
    (hT : ∀ v w, T (v ⊗ₜ w) = DM v ⊗ₜ w + v ⊗ₜ DN w + c • (DM v ⊗ₜ DN w))
    (f : A) (x : M ⊗[A] N) : T (f • x) = δ f • x + σ f • T x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [TensorProduct.smul_tmul', hT, hT, ← sec9f_bihom_apply, ← sec9f_bihom_apply,
      (sec9f_bihom_smul c σ δ DM DN hc hM hN f v w).1]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]
    abel

/-- Two tensor operators commute when their factors do. -/
private theorem sec9f_tensor_comm (c₁ c₂ : A) (D₁ D₂ : M →+ M) (E₁ E₂ : N →+ N)
    (T₁ T₂ : M ⊗[A] N →+ M ⊗[A] N)
    (h₁ : ∀ v w, T₁ (v ⊗ₜ w) = D₁ v ⊗ₜ w + v ⊗ₜ E₁ w + c₁ • (D₁ v ⊗ₜ E₁ w))
    (h₂ : ∀ v w, T₂ (v ⊗ₜ w) = D₂ v ⊗ₜ w + v ⊗ₜ E₂ w + c₂ • (D₂ v ⊗ₜ E₂ w))
    (hT₁ : ∀ y, T₁ (c₂ • y) = c₂ • T₁ y) (hT₂ : ∀ y, T₂ (c₁ • y) = c₁ • T₂ y)
    (hD : ∀ v, D₁ (D₂ v) = D₂ (D₁ v)) (hE : ∀ w, E₁ (E₂ w) = E₂ (E₁ w))
    (x : M ⊗[A] N) : T₁ (T₂ x) = T₂ (T₁ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [h₁, h₂, map_add, hT₁, hT₂, hD, hE, smul_add]
    rw [smul_comm c₂ c₁]
    abel
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Iterates of an additive operator preserve a stable submodule. -/
private theorem sec9f_iterate_mem (J : Submodule A (M ⊗[A] N)) (T : M ⊗[A] N →+ M ⊗[A] N)
    (hJ : ∀ x ∈ J, T x ∈ J) (k : ℕ) (x : M ⊗[A] N) (hx : x ∈ J) : (⇑T)^[k] x ∈ J := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih _ (hJ x hx)

/-- If all simple tensors of iterates of total order at least `k` lie in a stable
submodule containing `c • _`, so does the `k`-th iterate of the tensor operator. -/
private theorem sec9f_iterate_tmul_mem (c : A) (DM : M →+ M) (DN : N →+ N)
    (T : M ⊗[A] N →+ M ⊗[A] N)
    (hT : ∀ v w, T (v ⊗ₜ w) = DM v ⊗ₜ w + v ⊗ₜ DN w + c • (DM v ⊗ₜ DN w))
    (J : Submodule A (M ⊗[A] N)) (hJ : ∀ x ∈ J, T x ∈ J) (hcJ : ∀ y, c • y ∈ J) (k : ℕ) :
    ∀ (v : M) (w : N), (∀ a b, k ≤ a + b → (⇑DM)^[a] v ⊗ₜ[A] (⇑DN)^[b] w ∈ J) →
      (⇑T)^[k] (v ⊗ₜ w) ∈ J := by
  induction k with
  | zero => intro v w h; exact h 0 0 le_rfl
  | succ k ih =>
    intro v w h
    rw [Function.iterate_succ_apply, hT, iterate_map_add, iterate_map_add]
    refine J.add_mem (J.add_mem (ih _ _ fun a b hab => ?_) (ih _ _ fun a b hab => ?_))
      (sec9f_iterate_mem J T hJ k _ (hcJ _))
    · rw [← Function.iterate_succ_apply]; exact h (a + 1) b (by omega)
    · rw [← Function.iterate_succ_apply]; exact h a (b + 1) (by omega)

/-- Quasi-nilpotence modulo a stable ideal passes to tensor operators. -/
private theorem sec9f_tensor_qn (I : Ideal A) (c : A) (hcI : c ∈ I) (σ δ : A → A)
    (hσ : ∀ a ∈ I, σ a ∈ I) (hδ : ∀ a ∈ I, δ a ∈ I) (DM : M →+ M) (DN : N →+ N)
    (T : M ⊗[A] N →+ M ⊗[A] N)
    (hT : ∀ v w, T (v ⊗ₜ w) = DM v ⊗ₜ w + v ⊗ₜ DN w + c • (DM v ⊗ₜ DN w))
    (hTL : ∀ f x, T (f • x) = δ f • x + σ f • T x)
    (hM : ∀ v, ∃ K : ℕ, ∀ k, K ≤ k → (⇑DM)^[k] v ∈ I • (⊤ : Submodule A M))
    (hN : ∀ w, ∃ K : ℕ, ∀ k, K ≤ k → (⇑DN)^[k] w ∈ I • (⊤ : Submodule A N))
    (x : M ⊗[A] N) :
    ∃ K : ℕ, ∀ k, K ≤ k → (⇑T)^[k] x ∈ I • (⊤ : Submodule A (M ⊗[A] N)) := by
  have hJ : ∀ x ∈ I • (⊤ : Submodule A (M ⊗[A] N)), T x ∈ I • (⊤ : Submodule A (M ⊗[A] N)) := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
    · rw [hTL]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul (hδ a ha) Submodule.mem_top)
        (Submodule.smul_mem_smul (hσ a ha) Submodule.mem_top)
    · rw [map_add]; exact Submodule.add_mem _ hx hy
  have hl : ∀ (m : M) (w : N), m ∈ I • (⊤ : Submodule A M) →
      m ⊗ₜ[A] w ∈ I • (⊤ : Submodule A (M ⊗[A] N)) := by
    intro m w hm
    refine Submodule.smul_induction_on hm (fun a ha y _ => ?_) (fun x y hx hy => ?_)
    · rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy
  have hr : ∀ (v : M) (n : N), n ∈ I • (⊤ : Submodule A N) →
      v ⊗ₜ[A] n ∈ I • (⊤ : Submodule A (M ⊗[A] N)) := by
    intro v n hn
    refine Submodule.smul_induction_on hn (fun a ha y _ => ?_) (fun x y hx hy => ?_)
    · rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    obtain ⟨Kv, hKv⟩ := hM v
    obtain ⟨Kw, hKw⟩ := hN w
    refine ⟨Kv + Kw, fun k hk => sec9f_iterate_tmul_mem c DM DN T hT _ hJ
      (fun y => Submodule.smul_mem_smul hcI Submodule.mem_top) k v w fun a b hab => ?_⟩
    rcases Nat.lt_or_ge a Kv with ha | ha
    · exact hr _ _ (hKw b (by omega))
    · exact hl _ _ (hKv a ha)
  | add x y hx hy =>
    obtain ⟨Kx, hKx⟩ := hx
    obtain ⟨Ky, hKy⟩ := hy
    refine ⟨max Kx Ky, fun k hk => ?_⟩
    rw [iterate_map_add]
    exact Submodule.add_mem _ (hKx k (le_trans (le_max_left _ _) hk))
      (hKy k (le_trans (le_max_right _ _) hk))

end Sec9fGeneric

/-! ### Private helpers (adic completeness) -/

section Sec9fComplete

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

/-- `c • D` raises the adic order when `D` is twisted-Leibniz for operators preserving
the powers of the ideal. -/
private theorem sec9f_smul_D_mem (J : Ideal A) (c : A) (hc : c ∈ J) (σ δ : A → A)
    (hσ : ∀ (n : ℕ) (r : A), r ∈ J ^ n → σ r ∈ J ^ n)
    (hδ : ∀ (n : ℕ) (r : A), r ∈ J ^ n → δ r ∈ J ^ n) (D : M →+ M)
    (hD : ∀ f v, D (f • v) = δ f • v + σ f • D v) (n : ℕ) (v : M)
    (hv : v ∈ J ^ n • (⊤ : Submodule A M)) :
    c • D v ∈ J ^ (n + 1) • (⊤ : Submodule A M) := by
  have h1 : D v ∈ J ^ n • (⊤ : Submodule A M) := by
    refine Submodule.smul_induction_on hv (fun r hr u _ => ?_) (fun x y hx hy => ?_)
    · rw [hD]
      exact Submodule.add_mem _ (Submodule.smul_mem_smul (hδ n r hr) Submodule.mem_top)
        (Submodule.smul_mem_smul (hσ n r hr) Submodule.mem_top)
    · rw [map_add]; exact Submodule.add_mem _ hx hy
  have h2 := Submodule.smul_mem_smul hc h1
  rwa [← Submodule.mul_smul, ← pow_succ'] at h2

/-- A perturbation of the identity raising the adic order is injective on a Hausdorff
module. -/
private theorem sec9f_injective_of_hausdorff (J : Ideal A) [IsHausdorff J M] (E : M →+ M)
    (hE : ∀ (n : ℕ) (v : M), v ∈ J ^ n • (⊤ : Submodule A M) →
      E v ∈ J ^ (n + 1) • (⊤ : Submodule A M)) :
    Function.Injective ⇑(AddMonoidHom.id M + E) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have hu' : u = -E u := eq_neg_of_add_eq_zero_left hu
  have hmem : ∀ n, u ∈ J ^ n • (⊤ : Submodule A M) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
    | succ n ih => rw [hu']; exact Submodule.neg_mem _ (hE n u ih)
  exact IsHausdorff.haus inferInstance u fun n => SModEq.zero.mpr (hmem n)

/-- A perturbation of the identity raising the adic order is surjective on a complete
module. -/
private theorem sec9f_surjective_of_adicComplete (J : Ideal A) [IsAdicComplete J M] (E : M →+ M)
    (hE : ∀ (n : ℕ) (v : M), v ∈ J ^ n • (⊤ : Submodule A M) →
      E v ∈ J ^ (n + 1) • (⊤ : Submodule A M)) :
    Function.Surjective ⇑(AddMonoidHom.id M + E) := by
  have hmono : ∀ {m n : ℕ}, m ≤ n →
      J ^ n • (⊤ : Submodule A M) ≤ J ^ m • (⊤ : Submodule A M) :=
    fun h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  intro w
  let f : ℕ → M := fun n => Nat.rec 0 (fun _ x => w - E x) n
  have hfs : ∀ n, f (n + 1) = w - E (f n) := fun n => rfl
  have hstep : ∀ n, f (n + 1) - f n ∈ J ^ n • (⊤ : Submodule A M) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
    | succ n ih =>
      have key : f (n + 1 + 1) - f (n + 1) = -E (f (n + 1) - f n) := by
        rw [map_sub]
        calc f (n + 1 + 1) - f (n + 1) = (w - E (f (n + 1))) - (w - E (f n)) := rfl
          _ = -(E (f (n + 1)) - E (f n)) := by abel
      rw [key]
      exact Submodule.neg_mem _ (hE n _ ih)
  have hcauchy : ∀ m n, m ≤ n → f n - f m ∈ J ^ m • (⊤ : Submodule A M) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact Submodule.zero_mem _
    | succ n hmn ih =>
      have : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by abel
      rw [this]
      exact Submodule.add_mem _ (hmono hmn (hstep n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := J) inferInstance (f := f)
    (fun {m n} hmn => (SModEq.sub_mem.mpr (hcauchy m n hmn)).symm)
  refine ⟨L, ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := J) inferInstance _ fun n => SModEq.zero.mpr ?_
  have hLn : f n - L ∈ J ^ n • (⊤ : Submodule A M) := SModEq.sub_mem.mp (hL n)
  have key : (AddMonoidHom.id M + E) L - w = -(f n - L) - E (f n - L) - (f (n + 1) - f n) := by
    rw [map_sub, hfs n, AddMonoidHom.add_apply, AddMonoidHom.id_apply]; abel
  rw [key]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ hLn)
    (hmono (Nat.le_succ n) (hE n _ hLn))) (hstep n)

/-- Nakayama: a semilinear additive map over a surjective ring map which is the identity
modulo an ideal in the Jacobson radical is surjective on a finite module. -/
private theorem sec9f_semilinear_surjective (J : Ideal A) (hJ : J ≤ Ring.jacobson A)
    [Module.Finite A M] (σ : A → A) (hσ : Function.Surjective σ) (G : M →+ M)
    (hG : ∀ f v, G (f • v) = σ f • G v)
    (hmod : ∀ v, G v - v ∈ J • (⊤ : Submodule A M)) : Function.Surjective G := by
  let P : Submodule A M :=
    { carrier := Set.range G
      add_mem' := fun {x y} hx hy => by
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add G a b⟩
      zero_mem' := ⟨0, map_zero G⟩
      smul_mem' := fun f x hx => by
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨g, rfl⟩ := hσ f
        exact ⟨g • v, hG g v⟩ }
  have hle : (⊤ : Submodule A M) ≤ P :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ fun v _ =>
      Submodule.mem_sup.mpr ⟨G v, ⟨v, rfl⟩, -(G v - v), Submodule.neg_mem _ (hmod v), by abel⟩
  intro w
  exact hle Submodule.mem_top

end Sec9fComplete

/-! ### Private helpers (étale frames) -/

section Sec9fFrame

variable {e : ℕ} {B : Type} [CommRing B] [Algebra S B] (E : EtaleFrame e B)

/-- The twisted Leibniz rule of the Jackson derivatives. -/
private theorem sec9f_partial_mul (i : Fin e) (f v : hat(B)) :
    E.partialOp i (f * v) = E.partialOp i f * v + E.shift i f * E.partialOp i v := by
  have h1 := E.partial_difference i (f * v)
  have h2 := E.partial_difference i f
  have h3 := E.partial_difference i v
  rw [map_mul (E.shift i)] at h1
  refine E.ht_regular i ?_
  beta_reduce
  linear_combination h1 - v * h2 - E.shift i f * h3

/-- The Jackson derivative of its own coordinate is one. -/
private theorem sec9f_partial_t (i : Fin e) : E.partialOp i (E.t i) = 1 := by
  have h1 := E.partial_difference i (E.t i)
  rw [E.shift_t, ite_eq_left rfl] at h1
  have hh : algebraMap S hat(B) h = algebraMap S hat(B) Polynomial.X - 1 :=
    (congrArg (algebraMap S hat(B)) (rfl : (h : S) = Polynomial.X - 1)).trans
      ((map_sub (algebraMap S hat(B)) Polynomial.X 1).trans
        (congrArg (fun z => algebraMap S hat(B) Polynomial.X - z)
          (map_one (algebraMap S hat(B)))))
  refine E.ht_regular i ?_
  beta_reduce
  rw [h1, mul_one, hh, sub_mul, one_mul]

/-- The `i`-th Jackson derivative and dilation of `h tⱼ` for `j ≠ i`. -/
private theorem sec9f_partial_ht (i j : Fin e) (hij : j ≠ i) :
    E.partialOp i (algebraMap S hat(B) h * E.t j) = 0 ∧
      E.shift i (algebraMap S hat(B) h * E.t j) = algebraMap S hat(B) h * E.t j := by
  have hs : E.shift i (algebraMap S hat(B) h * E.t j) = algebraMap S hat(B) h * E.t j := by
    rw [map_mul, AlgHom.commutes, E.shift_t, ite_eq_right hij]
  refine ⟨E.ht_regular i ?_, hs⟩
  beta_reduce
  rw [E.partial_difference, hs, sub_self, mul_zero]

/-- The ideal `(n, h)` is stable under the dilations and the Jackson derivatives. -/
private theorem sec9f_ideal_stable (i : Fin e) (n : ℕ) (a : hat(B))
    (ha : a ∈ Ideal.span {((n : ℕ) : hat(B)), algebraMap S hat(B) h}) :
    E.shift i a ∈ Ideal.span {((n : ℕ) : hat(B)), algebraMap S hat(B) h} ∧
      E.partialOp i a ∈ Ideal.span {((n : ℕ) : hat(B)), algebraMap S hat(B) h} := by
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.mp ha
  have hn : ((n : ℕ) : hat(B)) ∈ Ideal.span {((n : ℕ) : hat(B)), algebraMap S hat(B) h} :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hh : algebraMap S hat(B) h ∈ Ideal.span {((n : ℕ) : hat(B)), algebraMap S hat(B) h} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  constructor
  · rw [map_add, map_mul, map_mul, map_natCast, AlgHom.commutes]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ hh)
  · have e1 : x * ((n : ℕ) : hat(B)) = n • x := by rw [nsmul_eq_mul, mul_comm]
    have e2 : y * algebraMap S hat(B) h = h • y := by rw [Algebra.smul_def, mul_comm]
    rw [e1, e2, map_add, map_nsmul, map_smul, nsmul_eq_mul, Algebra.smul_def]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hn) (Ideal.mul_mem_right _ _ hh)

/-- An étale algebra over the toric base is Noetherian. -/
private theorem sec9f_noetherian {e : ℕ} {B : Type} [CommRing B] [Algebra S B]
    (E : EtaleFrame e B) : IsNoetherianRing B := by
  let : Algebra (MvPolynomial (Fin e) S) B := E.g.toRingHom.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin e) S) B := E.etale
  exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin e) S) B

/-- The completed étale algebra is Noetherian and `h`-adically complete. -/
private theorem sec9f_complete {e : ℕ} {B : Type} [CommRing B] [Algebra S B]
    (E : EtaleFrame e B) :
    IsNoetherianRing hat(B) ∧ IsAdicComplete (Ideal.span {algebraMap S hat(B) h}) hat(B) := by
  have hB := sec9f_noetherian E
  have hmap : (hIdeal(B)).map (algebraMap B hat(B)) = Ideal.span {algebraMap S hat(B) h} := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  have key := completion_noetherian B (hIdeal(B)) inferInstance (Submodule.fg_span_singleton _)
  rw [hmap] at key
  exact key

/-- The powers of `(h)` are stable under the dilations and the Jackson derivatives. -/
private theorem sec9f_pow_stable (i : Fin e) (n : ℕ) (r : hat(B))
    (hr : r ∈ Ideal.span {algebraMap S hat(B) h} ^ n) :
    E.shift i r ∈ Ideal.span {algebraMap S hat(B) h} ^ n ∧
      E.partialOp i r ∈ Ideal.span {algebraMap S hat(B) h} ^ n := by
  rw [Ideal.span_singleton_pow] at hr ⊢
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have hh : algebraMap S hat(B) h ^ n ∈ Ideal.span {algebraMap S hat(B) h ^ n} :=
    Ideal.mem_span_singleton_self _
  constructor
  · rw [map_mul, map_pow, AlgHom.commutes]
    exact Ideal.mul_mem_left _ _ hh
  · have e2 : x * algebraMap S hat(B) h ^ n = (h ^ n) • x := by
      rw [Algebra.smul_def, map_pow, mul_comm]
    rw [e2, map_smul, Algebra.smul_def, map_pow]
    exact Ideal.mul_mem_right _ _ hh

/-- The lifted dilations are surjective, by `h`-adic completeness. -/
private theorem sec9f_shift_surjective (i : Fin e) : Function.Surjective (E.shift i) := by
  have hc := (sec9f_complete E).2
  have hs := sec9f_surjective_of_adicComplete (Ideal.span {algebraMap S hat(B) h})
    ((DistribSMul.toAddMonoidHom hat(B) (algebraMap S hat(B) h * E.t i)).comp
      (E.partialOp i).toAddMonoidHom)
    (fun n v hv => sec9f_smul_D_mem _ _
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (E.shift i) (E.partialOp i)
      (fun n r hr => (sec9f_pow_stable E i n r hr).1)
      (fun n r hr => (sec9f_pow_stable E i n r hr).2) (E.partialOp i).toAddMonoidHom
      (fun f v => sec9f_partial_mul E i f v) n v hv)
  intro w
  obtain ⟨v, hv⟩ := hs w
  refine ⟨v, ?_⟩
  have hd := E.partial_difference i v
  rw [← hv]
  have h3 : E.shift i v = v + algebraMap S hat(B) h * E.t i * E.partialOp i v :=
    eq_add_of_sub_eq' hd.symm
  exact h3

end Sec9fFrame

/-! ### q-connections -/

/-- Paper: ADII §9.4, p. 28. A `q`-connection on an `A`-module `M` in the frame `F`:
commuting additive operators `Dᵢ` with the twisted Leibniz rule
`Dᵢ(fv) = ∂_{q,i}(f)v + γᵢ(f)Dᵢ(v)` for `f ∈ A`. The manuscript asks for
`Ŝ`-linear operators; this follows from the Leibniz rule, since the Jackson
derivatives kill and the dilations fix the image of the base. -/
structure QConnection (F : ZFrame d R) (M : Type) [AddCommGroup M] [Module hat(S ⊗[ℤ] R) M] where
  /-- The operators `Dᵢ`. -/
  D : Fin d → M →+ M
  /-- The operators in distinct directions commute. -/
  comm : ∀ i j (v : M), D i (D j v) = D j (D i v)
  /-- The twisted Leibniz rule. -/
  leibniz : ∀ i (f : hat(S ⊗[ℤ] R)) (v : M),
    D i (f • v) = F.lift.partialOp i f • v + F.lift.shift i f • D i v

namespace QConnection

variable {F : ZFrame d R} {M : Type} [AddCommGroup M] [Module hat(S ⊗[ℤ] R) M]

/-- Paper: ADII §9.4, p. 28. The dilation `Gᵢ = 1 + h xᵢ Dᵢ`. -/
@[expose] def dilation (C : QConnection F M) (i : Fin d) : M →+ M :=
  AddMonoidHom.id M +
    (DistribSMul.toAddMonoidHom M (algebraMap S hat(S ⊗[ℤ] R) h * F.lift.t i)).comp (C.D i)

section Sec9fDilation

private theorem sec9f_dilation_apply (C : QConnection F M) (i : Fin d) (v : M) :
    C.dilation i v = v + (algebraMap S hat(S ⊗[ℤ] R) h * F.lift.t i) • C.D i v := rfl

end Sec9fDilation

/-- Paper: ADII §9.4, p. 28. The dilation is semilinear for `γᵢ`:
`Gᵢ(fv) = γᵢ(f)Gᵢ(v)`. -/
theorem dilation_smul (C : QConnection F M) (i : Fin d) (f : hat(S ⊗[ℤ] R)) (v : M) :
    C.dilation i (f • v) = F.lift.shift i f • C.dilation i v := by
  have hd := F.lift.partial_difference i f
  rw [sec9f_dilation_apply, sec9f_dilation_apply, C.leibniz, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, hd, sub_smul,
    mul_comm (F.lift.shift i f) (algebraMap S hat(S ⊗[ℤ] R) h * F.lift.t i)]
  abel

/-- Paper: ADII §9.4, p. 28. On a finite module the dilation is invertible, by `h`-adic
completeness. -/
theorem dilation_bijective [Module.Finite hat(S ⊗[ℤ] R) M] (C : QConnection F M) (i : Fin d) :
    Function.Bijective (C.dilation i) := by
  obtain ⟨hno, hc⟩ := sec9f_complete F.lift
  have hJ : Ideal.span {algebraMap S hat(S ⊗[ℤ] R) h} ≤ Ring.jacobson hat(S ⊗[ℤ] R) :=
    IsAdicComplete.le_jacobson _
  have hH : IsHausdorff (Ideal.span {algebraMap S hat(S ⊗[ℤ] R) h}) M :=
    IsHausdorff.of_le_jacobson _ M hJ
  have hcJ : algebraMap S hat(S ⊗[ℤ] R) h * F.lift.t i ∈
      Ideal.span {algebraMap S hat(S ⊗[ℤ] R) h} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨sec9f_injective_of_hausdorff (Ideal.span {algebraMap S hat(S ⊗[ℤ] R) h}) _
    (fun n v hv => sec9f_smul_D_mem _ _ hcJ (F.lift.shift i) (F.lift.partialOp i)
      (fun n r hr => (sec9f_pow_stable F.lift i n r hr).1)
      (fun n r hr => (sec9f_pow_stable F.lift i n r hr).2) (C.D i) (C.leibniz i) n v hv),
    sec9f_semilinear_surjective _ hJ (F.lift.shift i) (sec9f_shift_surjective F.lift i)
      (C.dilation i) (C.dilation_smul i) (fun v => ?_)⟩
  rw [sec9f_dilation_apply, add_sub_cancel_left]
  exact Submodule.smul_mem_smul hcJ Submodule.mem_top

/-- Paper: ADII §9.4, (9.4.1), p. 28. Divided power quasi-nilpotence of the special fibre:
for each section `v`, direction `i` and `n ≥ 1`, the reduced iterates `D̄ᵢᵏ(v)` lie in
`n! M₀` for every sufficiently large `k`, where `M₀ = M/hM`. Equivalently
`Dᵢᵏ(v) ∈ n!M + hM`, stated here as membership in `(n!, h) • M`. -/
@[expose] def QuasiNilpotent (C : QConnection F M) : Prop :=
  ∀ (v : M) (i : Fin d) (n : ℕ), 1 ≤ n → ∃ K : ℕ, ∀ k, K ≤ k →
    (⇑(C.D i))^[k] v ∈
      (Ideal.span {((n.factorial : ℕ) : hat(S ⊗[ℤ] R)), algebraMap S hat(S ⊗[ℤ] R) h}) •
        (⊤ : Submodule hat(S ⊗[ℤ] R) M)

end QConnection

/-! ### The unit object -/

/-- Paper: ADII §9.4, p. 28. The unit `q`-connection: `A` itself with `Dᵢ = ∂_{q,i}`. The
twisted Leibniz rule is that of the Jackson derivatives. -/
theorem unit_leibniz (F : ZFrame d R) (i : Fin d) (f v : hat(S ⊗[ℤ] R)) :
    F.lift.partialOp i (f • v) = F.lift.partialOp i f • v + F.lift.shift i f • F.lift.partialOp i v :=
  sec9f_partial_mul F.lift i f v

/-- Paper: ADII §9.4, p. 28. The unit `q`-connection on `A`. -/
@[expose] def QConnection.unit (F : ZFrame d R) : QConnection F hat(S ⊗[ℤ] R) where
  D i := (F.lift.partialOp i).toAddMonoidHom
  comm i j v := F.lift.partial_commute i j v
  leibniz := unit_leibniz F

section Sec9fTaylor

open scoped PowerSeries

/-- A derivation of a formally unramified algebra that vanishes on the base is zero. -/
private theorem sec9f_derivation_ext {P A W : Type*} [CommRing P] [CommRing A] [CommRing W]
    [Algebra P A] [Algebra A W] [Algebra.FormallyUnramified P A]
    (E : Derivation ℤ A W) (hE : ∀ p : P, E (algebraMap P A p) = 0) :
    E = 0 := by
  let : Module P W := Module.compHom W (algebraMap P A)
  let : IsScalarTower P A W := ⟨fun p a w => by
    change (p • a) • w = algebraMap P A p • (a • w)
    rw [Algebra.smul_def p a, mul_smul]⟩
  let E' : Derivation P A W :=
    { toFun := E
      map_add' := map_add E
      map_smul' := fun p a => by
        change E (p • a) = p • E a
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero]
        rfl
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  ext a
  change E' a = 0
  rw [← E'.liftKaehlerDifferential_comp_D,
    Subsingleton.elim (KaehlerDifferential.D P A a) 0, map_zero]

/-- The translation of one polynomial coordinate lifts to the étale algebra by
formal smoothness and completeness of the power-series ring. -/
private theorem sec9f_exists_taylor {ι A : Type*} [CommRing A]
    (g : MvPolynomial ι ℤ →+* A) (hg : g.Etale) (i : ι) [DecidableEq ι] :
    ∃ T : A →+* PowerSeries A,
      (∀ a, PowerSeries.constantCoeff (T a) = a) ∧
      ∀ j, T (g (MvPolynomial.X j)) =
        PowerSeries.C (g (MvPolynomial.X j)) + (if j = i then PowerSeries.X else 0) := by
  let P := MvPolynomial ι ℤ
  let b : P →+* PowerSeries A :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun j =>
      PowerSeries.C (g (MvPolynomial.X j)) + (if j = i then PowerSeries.X else 0)
  let c : PowerSeries A →+* A := PowerSeries.constantCoeff
  let I : Ideal (PowerSeries A) := Ideal.span {PowerSeries.X}
  have hI : RingHom.ker c = I := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact PowerSeries.X_dvd_iff.symm
  have hbX (j : ι) : b (MvPolynomial.X j) =
      PowerSeries.C (g (MvPolynomial.X j)) + (if j = i then PowerSeries.X else 0) :=
    MvPolynomial.eval₂Hom_X' _ _ j
  have hb : c.comp b = g := by
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz : (MvPolynomial.C z : P) = (z : P) := map_intCast MvPolynomial.C z
      rw [RingHom.comp_apply, show b (MvPolynomial.C z) = Int.castRingHom _ z from
        MvPolynomial.eval₂Hom_C _ _ _, hz]
      exact map_intCast c z |>.trans (map_intCast g z).symm
    · intro j
      rw [RingHom.comp_apply, hbX, map_add]
      change PowerSeries.constantCoeff (PowerSeries.C _) + c _ = _
      rw [PowerSeries.constantCoeff_C]
      split <;> simp only [c, PowerSeries.constantCoeff_X, map_zero, add_zero]
  let : Algebra P A := g.toAlgebra
  let : Algebra P (PowerSeries A) := b.toAlgebra
  let : Algebra.Etale P A := hg
  let e : (PowerSeries A ⧸ I) ≃+* A :=
    (Ideal.quotEquivOfEq hI.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := c) (fun a =>
        ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩))
  have he (f : PowerSeries A) : e (Ideal.Quotient.mk I f) = c f := rfl
  let s : A →ₐ[P] (PowerSeries A ⧸ I) :=
    { e.symm.toRingHom with
      commutes' := fun p => e.injective (by
        change e (e.symm (g p)) = e (Ideal.Quotient.mk I (b p))
        rw [e.apply_symm_apply, he]
        exact (RingHom.congr_fun hb p).symm) }
  obtain ⟨T, hT⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s
  refine ⟨T.toRingHom, fun a => ?_, fun j => ?_⟩
  · have eq := AlgHom.congr_fun hT a
    change Ideal.Quotient.mk I (T a) = e.symm a at eq
    rw [← he]
    exact (congrArg e eq).trans (e.apply_symm_apply a)
  · exact (T.commutes (MvPolynomial.X j)).trans (hbX j)

/-- Intertwining two derivations along a ring homomorphism can be checked on the
étale coordinates. The codomain carries the module structure induced by the map. -/
private theorem sec9f_derivation_semiconj {ι A W : Type*} [CommRing A] [CommRing W] [Algebra ℤ W]
    (g : MvPolynomial ι ℤ →+* A) (hg : g.Etale) (T : A →+* W)
    (D : Derivation ℤ A A) (E : Derivation ℤ W W)
    (h : ∀ j, T (D (g (MvPolynomial.X j))) = E (T (g (MvPolynomial.X j)))) :
    Function.Semiconj T D E := by
  let P := MvPolynomial ι ℤ
  let : Algebra P A := g.toAlgebra
  let : Algebra.Etale P A := hg
  let : Algebra A W := T.toAlgebra
  let : Algebra P W := (T.comp g).toAlgebra
  let : IsScalarTower P A W := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℤ A W := ⟨fun z a w => by
    simp only [Algebra.smul_def (R := A), map_zsmul, smul_mul_assoc]⟩
  let E₁ : Derivation ℤ A W :=
    { toFun := fun x => E (T x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun z x => by
        change E (T (z • x)) = z • E (T x)
        rw [map_zsmul, map_zsmul]
      map_one_eq_zero' := by
        change E (T 1) = 0
        rw [map_one, E.map_one_eq_zero]
      leibniz' := fun x y => by
        change E (T (x * y)) = T x * E (T y) + T y * E (T x)
        rw [map_mul, E.leibniz, smul_eq_mul, smul_eq_mul] }
  let E₂ := (Algebra.linearMap A W).compDer D
  have eq : E₂.compAlgebraMap P = E₁.compAlgebraMap P :=
    MvPolynomial.derivation_ext h
  have hzero : E₂ - E₁ = 0 := sec9f_derivation_ext (P := P) (E₂ - E₁) fun p =>
    sub_eq_zero.mpr (congrArg (fun e : Derivation ℤ P W => e p) eq)
  exact fun x => congrArg (fun e : Derivation ℤ A W => e x) (sub_eq_zero.mp hzero)

/-- The constant term of the formal derivative of order `n` is `n!` times
the corresponding Taylor coefficient. -/
private theorem sec9f_taylor_iterate {ι A : Type*} [CommRing A]
    (g : MvPolynomial ι ℤ →+* A) (hg : g.Etale) (i : ι) [DecidableEq ι]
    (D : Derivation ℤ A A) (hD : ∀ j, D (g (MvPolynomial.X j)) = if j = i then 1 else 0)
    (n : ℕ) (a : A) :
    ∃ y : A, (⇑D)^[n] a = (n.factorial : A) * y := by
  obtain ⟨T, hT₀, hTX⟩ := sec9f_exists_taylor g hg i
  let E : Derivation ℤ (PowerSeries A) (PowerSeries A) :=
    (PowerSeries.derivative (R := A)).restrictScalars ℤ
  have hcomm : Function.Semiconj T D E := sec9f_derivation_semiconj g hg T D E (by
    intro j
    change T (D (g (MvPolynomial.X j))) = PowerSeries.derivative (T (g (MvPolynomial.X j)))
    rw [hTX, hD, map_add, PowerSeries.derivative_C, zero_add]
    split <;> simp only [PowerSeries.derivative_X, map_one, map_zero])
  refine ⟨PowerSeries.coeff n (T a), ?_⟩
  rw [← hT₀ ((⇑D)^[n] a), hcomm.iterate_right n a]
  exact PowerSeries.constantCoeff_iterate_derivative (T a) n

end Sec9fTaylor

section Sec9fUnitReduction

local notation "red(" A ")" => A ⧸ hIdeal(A)

/-- Evaluation at `q = 1` identifies the reduced chart of the constant lift
with the original étale chart. -/
private theorem sec9f_reduced_coordinates {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) :
    ∃ g : MvPolynomial (Fin d) ℤ →+* red(S ⊗[ℤ] R), g.Etale ∧
      ∀ j, g (MvPolynomial.X j) = AdicCompletion.evalOneₐ _ (F.lift.t j) := by
  let B := S ⊗[ℤ] R
  let e : B ≃+* Polynomial R :=
    ((Algebra.TensorProduct.comm ℤ S R).trans (polyEquivTensor ℤ R).symm).toRingEquiv
  have he (p : S) (r : R) : e (p ⊗ₜ[ℤ] r) = r • p.map (algebraMap ℤ R) := rfl
  let J : Ideal (Polynomial R) := Ideal.span {Polynomial.X - Polynomial.C (1 : R)}
  have hJ : J = (hIdeal(B)).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    have hh : e (algebraMap S (S ⊗[ℤ] R) h) = Polynomial.X - Polynomial.C 1 := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, he, one_smul,
        h, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.C_1]
    exact congrArg (fun a : Polynomial R => Ideal.span {a}) hh.symm
  let q := Ideal.quotientEquiv (hIdeal(B)) J e hJ
  let u : red(B) ≃+* R := q.trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : R)).toRingEquiv
  refine ⟨u.symm.toRingHom.comp F.x.toRingHom, .stableUnderComposition _ _ F.etale
    (.of_bijective u.symm.bijective), fun j => ?_⟩
  change u.symm (F.x (MvPolynomial.X j)) = AdicCompletion.evalOneₐ _ (F.lift.t j)
  rw [RingEquiv.symm_apply_eq]
  have hred : AdicCompletion.evalOneₐ (hIdeal(B)) (F.lift.t j) =
      Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X j)) := by
    rw [EtaleFrame.t, F.lift_g_X]
    exact AdicCompletion.evalOneₐ_of _ _
  rw [hred]
  change F.x (MvPolynomial.X j) = Polynomial.quotientSpanXSubCAlgEquiv (1 : R)
    (q (Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[ℤ] F.x (MvPolynomial.X j))))
  rw [show q (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk J (e _) from
    Ideal.quotientEquiv_mk _ _ _ _ _, he, Polynomial.map_one, Polynomial.smul_eq_C_mul,
    mul_one, Polynomial.quotientSpanXSubCAlgEquiv_mk, Polynomial.eval_C]

/-- The kernel of reduction on the completion is the principal ideal generated by `h`. -/
private theorem sec9f_evalOne_ker {B : Type*} [CommRing B] [Algebra S B] :
    RingHom.ker (AdicCompletion.evalOneₐ (hIdeal(B))).toRingHom = hIdeal(hat(B)) := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
    Ideal.map_span, Set.image_singleton]
  exact congrArg (fun a : hat(B) => Ideal.span {a})
    (IsScalarTower.algebraMap_apply S B (hat(B)) h).symm

/-- Paper: Complete Example I.3.5.7.4, p. 115. The unit object satisfies (I.3.4.1.2): iterated reduced
derivatives `∂ᵢᵏ = k! ∂ᵢ^{[k]}` are divisible by `k!` on an étale algebra over
`ℤ[x]`. -/
theorem QConnection.unit_quasiNilpotent (F : ZFrame d R) : (QConnection.unit F).QuasiNilpotent := by
  classical
  intro v i n _
  let B := S ⊗[ℤ] R
  let ρ := AdicCompletion.evalOneₐ (hIdeal(B))
  obtain ⟨g, hg, hgX⟩ := sec9f_reduced_coordinates F
  obtain ⟨D, hD, hDX⟩ := F.lift.reduced_partial i
  have hcoord (j : Fin d) : D (g (MvPolynomial.X j)) = if j = i then 1 else 0 := by
    rw [hgX, hDX]
  have hcomm : Function.Semiconj ρ ((QConnection.unit F).D i) D := fun x => (hD x).symm
  refine ⟨n, fun k hk => ?_⟩
  let w := (⇑((QConnection.unit F).D i))^[k] v
  obtain ⟨y, hy⟩ := sec9f_taylor_iterate g hg i D hcoord k (ρ v)
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hk
  obtain ⟨z, hz⟩ := AdicCompletion.evalOneₐ_surjective (hIdeal(B)) ((m : red(B)) * y)
  have hmem : w - (n.factorial : hat(B)) * z ∈ hIdeal(hat(B)) := by
    rw [← sec9f_evalOne_ker, RingHom.mem_ker]
    change ρ (w - (n.factorial : hat(B)) * z) = 0
    rw [map_sub, map_mul, map_natCast, hz, hcomm.iterate_right k v]
    exact sub_eq_zero.mpr (hy.trans (by rw [hm, Nat.cast_mul, mul_assoc]))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact Ideal.mem_span_pair.mpr ⟨z, a, by
    rw [mul_comm z, ha, add_sub_cancel]⟩

end Sec9fUnitReduction

/-! ### Tensor products -/

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The tensor `q`-connection: the dilation on
a simple tensor is `Gᵢ(v) ⊗ Gᵢ(w)`, i.e.
`Dᵢ(v ⊗ w) = Dᵢv ⊗ w + v ⊗ Dᵢw + h xᵢ Dᵢv ⊗ Dᵢw`; the twisted Leibniz rule makes this
balanced, so it defines a unique additive operator. -/
theorem exists_tensorD {F : ZFrame d R} {M N : Type} [AddCommGroup M] [Module hat(S ⊗[ℤ] R) M]
    [AddCommGroup N] [Module hat(S ⊗[ℤ] R) N] (CM : QConnection F M) (CN : QConnection F N)
    (i : Fin d) :
    ∃! T : M ⊗[hat(S ⊗[ℤ] R)] N →+ M ⊗[hat(S ⊗[ℤ] R)] N, ∀ v w,
      T (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
        (algebraMap S _ h * F.lift.t i) • (CM.D i v ⊗ₜ CN.D i w) :=
  sec9f_exists_tensorD (algebraMap S _ h * F.lift.t i) (F.lift.shift i) (F.lift.partialOp i)
    (CM.D i) (CN.D i) (F.lift.partial_difference i) (CM.leibniz i) (CN.leibniz i)

section Tensor

variable {F : ZFrame d R} {M N : Type} [AddCommGroup M] [Module hat(S ⊗[ℤ] R) M]
  [AddCommGroup N] [Module hat(S ⊗[ℤ] R) N]

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The tensor operator `Dᵢ` on `M ⊗_A N`. -/
def tensorD (CM : QConnection F M) (CN : QConnection F N) (i : Fin d) :
    M ⊗[hat(S ⊗[ℤ] R)] N →+ M ⊗[hat(S ⊗[ℤ] R)] N :=
  (exists_tensorD CM CN i).exists.choose

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. Characterizing lemma of the tensor operator on
simple tensors. -/
theorem tensorD_tmul (CM : QConnection F M) (CN : QConnection F N) (i : Fin d) (v : M) (w : N) :
    tensorD CM CN i (v ⊗ₜ w) = CM.D i v ⊗ₜ w + v ⊗ₜ CN.D i w +
      (algebraMap S _ h * F.lift.t i) • (CM.D i v ⊗ₜ CN.D i w) :=
  (exists_tensorD CM CN i).exists.choose_spec v w

section Sec9fTensorSmul

private theorem sec9f_tensorD_smul (CM : QConnection F M) (CN : QConnection F N) (i : Fin d)
    (f : hat(S ⊗[ℤ] R)) (x : M ⊗[hat(S ⊗[ℤ] R)] N) :
    tensorD CM CN i (f • x) = F.lift.partialOp i f • x + F.lift.shift i f • tensorD CM CN i x :=
  sec9f_tensor_leibniz _ (F.lift.shift i) (F.lift.partialOp i) (CM.D i) (CN.D i)
    (F.lift.partial_difference i) (CM.leibniz i) (CN.leibniz i) (tensorD CM CN i)
    (tensorD_tmul CM CN i) f x

end Sec9fTensorSmul

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The tensor operators in distinct directions
commute. -/
theorem tensorD_comm (CM : QConnection F M) (CN : QConnection F N) (i j : Fin d)
    (x : M ⊗[hat(S ⊗[ℤ] R)] N) : tensorD CM CN i (tensorD CM CN j x) = tensorD CM CN j (tensorD CM CN i x) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · refine sec9f_tensor_comm _ _ (CM.D i) (CM.D j) (CN.D i) (CN.D j) _ _ (tensorD_tmul CM CN i)
      (tensorD_tmul CM CN j) (fun y => ?_) (fun y => ?_) (CM.comm i j) (CN.comm i j) x
    · rw [sec9f_tensorD_smul, (sec9f_partial_ht F.lift i j hij.symm).1,
        (sec9f_partial_ht F.lift i j hij.symm).2, zero_smul, zero_add]
    · rw [sec9f_tensorD_smul, (sec9f_partial_ht F.lift j i hij).1,
        (sec9f_partial_ht F.lift j i hij).2, zero_smul, zero_add]

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The tensor operators satisfy the twisted
Leibniz rule. -/
theorem tensorD_leibniz (CM : QConnection F M) (CN : QConnection F N) (i : Fin d)
    (f : hat(S ⊗[ℤ] R)) (x : M ⊗[hat(S ⊗[ℤ] R)] N) :
    tensorD CM CN i (f • x) = F.lift.partialOp i f • x + F.lift.shift i f • tensorD CM CN i x :=
  sec9f_tensorD_smul CM CN i f x

/-- Paper: Complete proof of Lemma I.3.4.1.1, p. 91. The tensor product `q`-connection. -/
@[expose] def QConnection.tensor (CM : QConnection F M) (CN : QConnection F N) :
    QConnection F (M ⊗[hat(S ⊗[ℤ] R)] N) where
  D := tensorD CM CN
  comm := tensorD_comm CM CN
  leibniz := tensorD_leibniz CM CN

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Condition (I.3.4.1.2) is stable under tensor products:
modulo `h` the tensor operator is the ordinary tensor derivative, and `D̄ᵏ(v ⊗ w)` is a
binomial sum of `D̄ᵃv ⊗ D̄ᵏ⁻ᵃw`. -/
theorem QConnection.tensor_quasiNilpotent (CM : QConnection F M) (CN : QConnection F N)
    (hM : CM.QuasiNilpotent) (hN : CN.QuasiNilpotent) : (CM.tensor CN).QuasiNilpotent := by
  intro x i n hn
  exact sec9f_tensor_qn
    (Ideal.span {((n.factorial : ℕ) : hat(S ⊗[ℤ] R)), algebraMap S hat(S ⊗[ℤ] R) h})
    (algebraMap S hat(S ⊗[ℤ] R) h * F.lift.t i)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (F.lift.shift i) (F.lift.partialOp i)
    (fun a ha => (sec9f_ideal_stable F.lift i _ a ha).1)
    (fun a ha => (sec9f_ideal_stable F.lift i _ a ha).2)
    (CM.D i) (CN.D i) (tensorD CM CN i) (tensorD_tmul CM CN i) (tensorD_leibniz CM CN i)
    (fun v => hM v i n hn) (fun w => hN w i n hn) x

end Tensor

/-! ### The category `𝒬_x(R)` -/

/-- Paper: ADII §9.4, p. 28. An object of `𝒬_x(R)`: a finite projective `A`-module with a
`q`-connection in the frame `x` satisfying (9.4.1). -/
structure QObj (F : ZFrame d R) where
  /-- The underlying `A`-module. -/
  M : ModuleCat.{0} hat(S ⊗[ℤ] R)
  /-- The module is finite. -/
  finite : Module.Finite hat(S ⊗[ℤ] R) M
  /-- The module is projective. -/
  projective : Module.Projective hat(S ⊗[ℤ] R) M
  /-- The `q`-connection. -/
  conn : QConnection F M
  /-- Divided power quasi-nilpotence of the special fibre. -/
  qn : conn.QuasiNilpotent

namespace QObj

variable {F : ZFrame d R}

/-- Paper: ADII §9.4, p. 28. Morphisms of `𝒬_x(R)`: `A`-linear horizontal maps. -/
@[ext] structure Hom (X Y : QObj F) where
  /-- The underlying `A`-linear map. -/
  f : X.M →ₗ[hat(S ⊗[ℤ] R)] Y.M
  /-- The map commutes with every `Dᵢ`. -/
  horizontal : ∀ i v, f (X.conn.D i v) = Y.conn.D i (f v)

instance instCategoryQObjSec9f : Category (QObj F) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp u w := ⟨w.f ∘ₗ u.f, fun i v => by
    rw [LinearMap.comp_apply, u.horizontal, w.horizontal, LinearMap.comp_apply]⟩

/-- Paper: ADII §9.4, p. 28. Characterizing lemma: the underlying map of a composite. -/
theorem comp_f {X Y Z : QObj F} (u : X ⟶ Y) (w : Y ⟶ Z) :
    Hom.f (u ≫ w) = (Hom.f w) ∘ₗ (Hom.f u) := rfl

/-- Paper: ADII §9.4, p. 28. Characterizing lemma: the underlying map of an identity. -/
theorem id_f (X : QObj F) : Hom.f (𝟙 X) = LinearMap.id := rfl

/-- Paper: Complete Example I.3.5.7.4, p. 115. The unit object `A` with `Dᵢ = ∂_{q,i}`. -/
@[expose] def unit (F : ZFrame d R) : QObj F where
  M := ModuleCat.of _ hat(S ⊗[ℤ] R)
  finite := Module.Finite.self hat(S ⊗[ℤ] R)
  projective := @Module.Projective.of_free _ _ _ _ _ (Module.Free.self hat(S ⊗[ℤ] R))
  conn := QConnection.unit F
  qn := QConnection.unit_quasiNilpotent F

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The tensor product of two finite projective modules is
finite. -/
theorem tensor_finite (X Y : QObj F) :
    Module.Finite hat(S ⊗[ℤ] R) (X.M ⊗[hat(S ⊗[ℤ] R)] Y.M) := by
  have := X.finite
  have := Y.finite
  infer_instance

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The tensor product of two finite projective modules is
projective. -/
theorem tensor_projective (X Y : QObj F) :
    Module.Projective hat(S ⊗[ℤ] R) (X.M ⊗[hat(S ⊗[ℤ] R)] Y.M) := by
  have := X.projective
  have := Y.projective
  infer_instance

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The tensor product in `𝒬_x(R)`. -/
@[expose] def tensor (X Y : QObj F) : QObj F where
  M := ModuleCat.of _ (X.M ⊗[hat(S ⊗[ℤ] R)] Y.M)
  finite := tensor_finite X Y
  projective := tensor_projective X Y
  conn := X.conn.tensor Y.conn
  qn := QConnection.tensor_quasiNilpotent X.conn Y.conn X.qn Y.qn

end QObj

/-- Paper: ADII §9.4, p. 28. Joint non-vacuity witness for `𝒬_x(R)`: on the polynomial
frame of `ℤ[x]` the unit object is nonzero, and its operator is not the zero map. -/
theorem qObj_witness :
    Nontrivial (QObj.unit (ZFrame.polynomial 1)).M ∧
      (QObj.unit (ZFrame.polynomial 1)).conn.D 0 ≠ 0 := by
  have hw := ZFrame.polynomial_witness 1 0
  have hnt : Nontrivial hat(S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) := ⟨⟨_, _, hw.2⟩⟩
  refine ⟨hnt, fun h0 => ?_⟩
  have h1 := sec9f_partial_t (ZFrame.polynomial 1).lift 0
  have h2 := DFunLike.congr_fun h0 ((ZFrame.polynomial 1).lift.t 0)
  exact one_ne_zero (α := hat(S ⊗[ℤ] MvPolynomial (Fin 1) ℤ)) (h1.symm.trans h2)

end Masullo.ADII.Scholze
