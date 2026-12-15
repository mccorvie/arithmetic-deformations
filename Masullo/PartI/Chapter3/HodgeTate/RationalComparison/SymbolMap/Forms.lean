module

public import StacksFrontier.RingTheory.DeRham.Complex

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

An algebra acting on a complex whose differential has order at most one
acts by differential forms as well. The map on one-forms is induced by the
commutator with the differential. Its alternating products give the comparison
in every degree when applied to a closed vector of degree zero. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.SymbolMap

open KaehlerDifferential

variable {k B : Type} [Field k] [CharZero k] [CommRing B] [Algebra k B]

section Derivation

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module B M] [Module B N] [IsScalarTower k B M] [IsScalarTower k B N]

private def bracket (d : M →ₗ[k] N)
    (h : ∀ (a b : B) (x : M), d (a • b • x) - a • d (b • x) = b • (d (a • x) - a • d x))
    (a : B) : M →ₗ[B] N where
  toFun x := d (a • x) - a • d x
  map_add' x y := by rw [smul_add, map_add, map_add, smul_add, add_sub_add_comm]
  map_smul' b x := h a b x

private def bracketDerivation (d : M →ₗ[k] N)
    (h : ∀ (a b : B) (x : M), d (a • b • x) - a • d (b • x) = b • (d (a • x) - a • d x)) :
    Derivation k B (M →ₗ[B] N) where
  toFun := bracket d h
  map_add' a b := by
    ext x
    change d ((a+b) • x) - (a+b) • d x = _ + _
    rw [add_smul, map_add, add_smul, add_sub_add_comm]
    rfl
  map_smul' c a := by
    ext x
    change d ((c • a) • x) - (c • a) • d x = c • (d (a • x) - a • d x)
    rw [smul_assoc, smul_assoc, map_smul, smul_sub]
  map_one_eq_zero' := by
    ext x
    change d ((1 : B) • x) - (1 : B) • d x = 0
    rw [one_smul, one_smul, sub_self]
  leibniz' a b := by
    ext x
    change d ((a*b) • x) - (a*b) • d x =
      a • (d (b • x) - b • d x) + b • (d (a • x) - a • d x)
    rw [mul_smul, mul_smul, ← h a b x, smul_sub]
    abel

end Derivation

section Products

variable {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
  [∀ n, Module B (M n)] [∀ n, IsScalarTower k B (M n)]
  (d : ∀ n, M n →ₗ[k] M (n+1))

private def FirstOrder : Prop :=
  ∀ (n : ℕ) (a b : B) (x : M n),
    d n (a • b • x) - a • d n (b • x) = b • (d n (a • x) - a • d n x)

private def op (h : FirstOrder (B := B) d) (n : ℕ) :
    Ω[B⁄k] →ₗ[B] M n →ₗ[B] M (n+1) :=
  (bracketDerivation (d n) (h n)).liftKaehlerDifferential

private theorem op_D (h : FirstOrder (B := B) d) (n : ℕ) (a : B) (x : M n) :
    op d h n (D k B a) x = d n (a • x) - a • d n x := by
  rw [op, Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem op_closed (h : FirstOrder (B := B) d)
    (hd : ∀ n x, d (n+1) (d n x) = 0) (n : ℕ) (a : B) (x : M n) :
    d (n+1) (op d h n (D k B a) x) = -op d h (n+1) (D k B a) (d n x) := by
  rw [op_D, map_sub, hd, zero_sub, op_D, hd, smul_zero, sub_zero]

private theorem op_D_anti (h : FirstOrder (B := B) d)
    (hd : ∀ n x, d (n+1) (d n x) = 0) (n : ℕ) (a b : B) (x : M n) :
    op d h (n+1) (D k B a) (op d h n (D k B b) x) =
      -op d h (n+1) (D k B b) (op d h n (D k B a) x) := by
  rw [op_D d h (n+1) a, ← map_smul, op_closed d h hd, op_closed d h hd, smul_neg,
    op_D d h n a, map_sub, map_smul (op d h (n+1) (D k B b))]
  abel

private theorem op_anti (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (n : ℕ) (a b : Ω[B⁄k]) (x : M n) :
    op d h (n+1) a (op d h n b x) = -op d h (n+1) b (op d h n a x) := by
  have mem (z : Ω[B⁄k]) : z ∈ Submodule.span B (Set.range (D k B)) := by
    rw [span_range_derivation]
    trivial
  induction mem a using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨a, rfl⟩ := ha
    induction mem b using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨b, rfl⟩ := hb
      exact op_D_anti d h hd n a b x
    | zero => simp only [map_zero, LinearMap.zero_apply, neg_zero]
    | add u v _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, neg_add]
    | smul c u _ hu => simp only [map_smul, LinearMap.smul_apply, hu, smul_neg]
  | zero => simp only [map_zero, LinearMap.zero_apply, neg_zero]
  | add u v _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, neg_add]
  | smul c u _ hu => simp only [map_smul, LinearMap.smul_apply, hu, smul_neg]

private theorem op_square (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (n : ℕ) (a : Ω[B⁄k]) (x : M n) :
    op d h (n+1) a (op d h n a x) = 0 := by
  have he := op_anti d h hd n a a x
  have hz : (2 : k) • op d h (n+1) a (op d h n a x) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact he
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

private def product (h : FirstOrder (B := B) d) (u : M 0) :
    ∀ n : ℕ, (Fin n → Ω[B⁄k]) → M n
  | 0, _ => u
  | n+1, v => op d h n (v 0) (product h u n (Fin.tail v))

private theorem op_product (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (u : M 0) (n : ℕ) (v : Fin n → Ω[B⁄k]) (i : Fin n) :
    op d h n (v i) (product d h u n v) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact op_square d h hd n _ _
    | succ i =>
      rw [product, op_anti d h hd]
      have hz : op d h n (v i.succ) (product d h u n (Fin.tail v)) = 0 := ih (Fin.tail v) i
      rw [hz, map_zero, neg_zero]

private theorem product_alt (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (u : M 0) (n : ℕ) (v : Fin n → Ω[B⁄k]) (i j : Fin n) (hv : v i = v j) (hne : i ≠ j) :
    product d h u n v = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [product]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hne rfl).elim
    · rw [hv]
      exact op_product d h hd u n (Fin.tail v) _
    · rw [← hv]
      exact op_product d h hd u n (Fin.tail v) _
    · rename_i i j
      rw [ih (Fin.tail v) i j hv (fun e => hne (congrArg Fin.succ e)), map_zero]

private def wedge (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (u : M 0) (n : ℕ) : AlternatingMap B Ω[B⁄k] (M n) (Fin n) := by
  refine ⟨MultilinearMap.mk' (product d h u n) ?_ ?_, product_alt d h hd u n⟩
  · intro v i a b
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        simp only [product, Function.update_self, Fin.tail_update_zero, map_add, LinearMap.add_apply]
      | succ i =>
        simp only [product, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ,
          ih, map_add]
  · intro v i c a
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        simp only [product, Function.update_self, Fin.tail_update_zero, map_smul,
          LinearMap.smul_apply, RingHom.id_apply]
      | succ i =>
        simp only [product, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ,
          ih, map_smul]

private theorem product_closed (h : FirstOrder (B := B) d)
    (hd : ∀ n x, d (n+1) (d n x) = 0) (u : M 0) (hu : d 0 u = 0)
    (n : ℕ) (b : Fin n → B) :
    d n (product d h u n (fun i => D k B (b i))) = 0 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [product, op_D, map_sub, hd]
    have ht : d n (product d h u n (Fin.tail fun i => D k B (b i))) = 0 :=
      ih (Fin.tail b)
    rw [ht, smul_zero, map_zero, sub_zero]

private def forms (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (u : M 0) (n : ℕ) : ⋀[B]^n Ω[B⁄k] →ₗ[B] M n :=
  exteriorPower.alternatingMapLinearEquiv (wedge d h hd u n)

private theorem forms_ι (h : FirstOrder (B := B) d) (hd : ∀ n x, d (n+1) (d n x) = 0)
    (u : M 0) (n : ℕ) (v : Fin n → Ω[B⁄k]) :
    forms d h hd u n (exteriorPower.ιMulti B n v) = product d h u n v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem forms_d_generator (h : FirstOrder (B := B) d)
    (hd : ∀ n x, d (n+1) (d n x) = 0) (u : M 0) (hu : d 0 u = 0)
    (n : ℕ) (b : Fin (n+1) → B) :
    d n (forms d h hd u n (b 0 • exteriorPower.ιMulti B n (fun i => D k B (b i.succ)))) =
      forms d h hd u (n+1) (exteriorPower.ιMulti B (n+1) (fun i => D k B (b i))) := by
  rw [map_smul, forms_ι, forms_ι, product, op_D]
  have ht : d n (product d h u n (Fin.tail fun i => D k B (b i))) = 0 :=
    product_closed d h hd u hu n (Fin.tail b)
  rw [ht, smul_zero, sub_zero]
  rfl

private theorem forms_d (h : FirstOrder (B := B) d)
    (hd : ∀ n x, d (n+1) (d n x) = 0) (u : M 0) (hu : d 0 u = 0)
    (n : ℕ) (x : ⋀[B]^n Ω[B⁄k]) :
    d n (forms d h hd u n x) =
      forms d h hd u (n+1) (deRhamDifferential (A := k) n x) := by
  suffices hh : ∀ a : B, d n (forms d h hd u n (a • x)) =
      forms d h hd u (n+1) (deRhamDifferential (A := k) n (a • x)) by
    simpa only [one_smul] using hh 1
  have mem : x ∈ Submodule.span B (exteriorPower.ιMulti B n ''
      {v : Fin n → Ω[B⁄k] | Set.range v ⊆ Set.range (D k B)}) := by
    rw [exteriorPower.ιMulti_span_of_span B n _ (span_range_derivation k B)]
    trivial
  induction mem using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    choose b hb using fun i => hv (Set.mem_range_self i)
    intro a
    have hg := forms_d_generator d h hd u hu n (Fin.cons a b)
    rw [← deRhamDifferential_smul_ιMulti_D] at hg
    simpa only [Fin.cons_zero, Fin.cons_succ, hb] using hg
  | zero => intro a; simp only [smul_zero, map_zero]
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add, map_add, map_add, hx, hy, map_add, map_add]
  | smul b x _ hx =>
    intro a
    rw [← mul_smul]
    exact hx _

end Products

/-- A first-order square-zero differential and a closed vector induce linear
maps on all exterior powers. They are linear over the coefficient algebra
and intertwine the de Rham differential with the given differential. -/
theorem exists_form_maps {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
    (F : ∀ n, B →ₐ[k] Module.End k (M n)) (d : ∀ n, M n →ₗ[k] M (n+1))
    (h : ∀ n a b x, d n (F n a (F n b x)) - F (n+1) a (d n (F n b x)) =
      F (n+1) b (d n (F n a x) - F (n+1) a (d n x)))
    (hd : ∀ n x, d (n+1) (d n x) = 0) (u : M 0) (hu : d 0 u = 0) :
    ∃ θ : ∀ n : ℕ, ⋀[B]^n Ω[B⁄k] →ₗ[k] M n,
      (∀ n (a : B) x, θ n (a • x) = F n a (θ n x)) ∧
      (∀ v : Fin 0 → Ω[B⁄k], θ 0 (exteriorPower.ιMulti B 0 v) = u) ∧
      ∀ n x, d n (θ n x) = θ (n+1) (deRhamDifferential (A := k) n x) := by
  let modB : ∀ n, Module B (M n) := fun n => Module.compHom _ (F n).toRingHom
  let tower : ∀ n, IsScalarTower k B (M n) := fun n =>
    IsScalarTower.of_algebraMap_smul fun a x => by
      change F n (algebraMap k B a) x = a • x
      rw [AlgHom.commutes]
      rfl
  have h' : FirstOrder (B := B) d := h
  refine ⟨fun n => (forms d h' hd u n).restrictScalars k, ?_, ?_, forms_d d h' hd u hu⟩
  · exact fun n a x => map_smul (forms d h' hd u n) a x
  · exact fun v => forms_ι d h' hd u 0 v

end Masullo.ADII.Hab.SymbolMap
