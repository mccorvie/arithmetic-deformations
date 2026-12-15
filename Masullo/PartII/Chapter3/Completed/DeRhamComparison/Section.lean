module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Cartan
public import Mathlib.RingTheory.Kaehler.Basic

/-! The section on differential forms induced by a ring section. -/
noncomputable section
namespace Masullo.ADIV.SlotKoszul
open scoped Classical
open exteriorPower
open ExteriorAlgebra (powMapₛₗ powMapₛₗ_ιMulti powMapₛₗ_eq_comp powMapₛₗ_eq_self)
universe u
variable {R S B M ι : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing M]
    [Algebra R B] [Algebra R M] [Algebra S B] [Fintype ι]
    (D : ι → M →ₗ[R] M) (ε : M →ₐ[R] B) (s : B →ₐ[R] M)
local notation "e" => (fun j : ι => Finsupp.single j (1 : M))
local notation "d" => KaehlerDifferential.D S B

private theorem lift_grad
    (hS : ∀ a : S, ∃ r : R, algebraMap S B a = algebraMap R B r)
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x) :
    ∃ v : Ω[B⁄S] →ₛₗ[s.toRingHom] (ι →₀ M), ∀ b, v (d b) = grad D (s b) := by
  let : Module B (ι →₀ M) := Module.compHom _ s.toRingHom
  let : Module S (ι →₀ M) := Module.compHom _ (algebraMap S B)
  let : IsScalarTower S B (ι →₀ M) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : B →ₗ[S] (ι →₀ M) :=
    { toFun := fun b => grad D (s b)
      map_add' := fun a b => by
        ext i
        rw [map_add, Finsupp.add_apply, grad_eval, grad_eval, grad_eval, map_add]
      map_smul' := fun a b => by
        obtain ⟨r,hr⟩ := hS a
        change grad D (s (a • b)) = s (algebraMap S B a) • grad D (s b)
        rw [Algebra.smul_def, hr, ← Algebra.smul_def, map_smul, s.commutes]
        ext i
        rw [Finsupp.smul_apply, grad_eval, grad_eval, map_smul, Algebra.smul_def, smul_eq_mul] }
  let g : Derivation S B (ι →₀ M) := Derivation.mk' f (fun a b => by
    change grad D (s (a*b)) = s a • grad D (s b) + s b • grad D (s a)
    ext i
    rw [map_mul, grad_eval, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      grad_eval, grad_eval, hD, smul_eq_mul, smul_eq_mul])
  let u := g.liftKaehlerDifferential
  exact ⟨{ toFun := u, map_add' := map_add _, map_smul' := map_smul u },
    fun b => g.liftKaehlerDifferential_comp_D b⟩

private theorem split_diff (y : ι → B)
    (hs : ∀ b, ε (s b) = b)
    (hd : ∀ x, d (ε x) = ∑ i, ε (D i x) • d (y i))
    (v : Ω[B⁄S] →ₛₗ[s.toRingHom] (ι →₀ M)) (hv : ∀ b, v (d b) = grad D (s b)) :
    ∃ u : (ι →₀ M) →ₛₗ[ε.toRingHom] Ω[B⁄S], (∀ i, u (e i) = d (y i)) ∧
      ∀ a, u (v a) = a := by
  let u : (ι →₀ M) →ₛₗ[ε.toRingHom] Ω[B⁄S] :=
    { toFun := fun z => ∑ i, ε (z i) • d (y i)
      map_add' := fun a b => by simp only [Finsupp.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        simp only [Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
        rfl }
  refine ⟨u, fun i => ?_, fun a => ?_⟩
  · change ∑ j, ε (Finsupp.single i 1 j) • d (y j) = _
    rw [Finset.sum_eq_single i, Finsupp.single_eq_same, map_one, one_smul]
    · intro j _ hj
      rw [Finsupp.single_eq_of_ne hj, map_zero, zero_smul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hm : a ∈ Submodule.span B (Set.range (d)) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem a h =>
    obtain ⟨b,rfl⟩ := h
    rw [hv]
    change ∑ i, ε (grad D (s b) i) • d (y i) = _
    simp only [grad_eval, ← hd, hs]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ h k => rw [map_add, map_add, h, k]
  | smul b a _ h =>
    rw [map_smulₛₗ v, map_smulₛₗ u, h]
    exact congrArg (· • a) (hs b)

/-- On every exterior power, substitution of the gradients of the lifted
generators is a right inverse to reduction of coefficients and forms. -/
public theorem graded_section {T : Type u} [AddCommGroup T] [Module R T]
    (hS : ∀ a : S, ∃ r : R, algebraMap S B a = algebraMap R B r)
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (y : ι → B) (hs : ∀ b, ε (s b) = b) (hd : ∀ x, d (ε x) = ∑ i, ε (D i x) • d (y i))
    (p : ℕ) (t : (⋀[B]^p Ω[B⁄S]) →+ T) (ht : Function.Bijective t)
    (ht' : ∀ r w, t (algebraMap R B r • w) = r • t w)
    (a : (⋀[M]^p (ι →₀ M)) →ₗ[R] T)
    (ha : ∀ x (w : Fin p → ι), a (x • ιMulti M p (e ∘ w)) = t (ε x • ιMulti B p (d ∘ y ∘ w))) :
    ∃ b : T →ₗ[R] (⋀[M]^p (ι →₀ M)), (∀ z, a (b z) = z) ∧
      ∀ x (w : Fin p → ι), b (a (x • ιMulti M p (e ∘ w))) =
        s (ε x) • ιMulti M p (grad D ∘ s ∘ y ∘ w) := by
  obtain ⟨v,hv⟩ := lift_grad D s hS hD
  obtain ⟨u,hu,huv⟩ := split_diff D ε s y hs hd v hv
  let l := powMapₛₗ p s.toRingHom v
  let m := powMapₛₗ p ε.toRingHom u
  have he (z : ⋀[M]^p (ι →₀ M)) : a z = t (m z) := by
    induction z using word_induction with
    | hz => rw [map_zero, map_zero, map_zero]
    | ha _ _ h k => rw [map_add, map_add, map_add, h, k]
    | hw x w =>
      rw [ha, map_smulₛₗ m]
      unfold m
      rw [powMapₛₗ_ιMulti]
      simp only [Function.comp_apply, hu, Function.comp_def]
      rfl
  let j := AddEquiv.ofBijective t ht
  let b : T →ₗ[R] (⋀[M]^p (ι →₀ M)) :=
    { toFun := fun z => l (j.symm z)
      map_add' := fun _ _ => by rw [map_add, map_add]
      map_smul' := fun r z => by
        have h : j.symm (r • z) = algebraMap R B r • j.symm z := by
          apply j.injective
          rw [j.apply_symm_apply]
          exact ((ht' r (j.symm z)).trans (congrArg (r • ·) (j.apply_symm_apply z))).symm
        rw [h, map_smulₛₗ l, ← IsScalarTower.algebraMap_smul M]
        exact congrArg (· • l (j.symm z)) (s.commutes r) }
  have hb (z) : b (t z) = l z := congrArg l (j.symm_apply_apply z)
  refine ⟨b, ?_, fun x w => ?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := ht.surjective z
    rw [hb, he]
    apply congrArg t
    let id' : Ω[B⁄S] →ₛₗ[RingHom.id B] Ω[B⁄S] := LinearMap.id
    exact (powMapₛₗ_eq_comp p v u id' (fun r => (hs r).symm) (fun x => (huv x).symm) w).symm.trans
      (powMapₛₗ_eq_self p id' (fun _ => rfl) (fun _ => rfl) w)
  rw [ha, hb, map_smulₛₗ l]
  unfold l
  rw [powMapₛₗ_ιMulti]
  simp only [Function.comp_apply, hv, Function.comp_def]
  rfl
end Masullo.ADIV.SlotKoszul
