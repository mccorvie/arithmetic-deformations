module

public import Masullo.AppendixA.Graphs.ModuleBasis
public import Masullo.PartI.Chapter1.Jackson.PolynomialComplex
import Masullo.AppendixA.Graphs.JacksonMaps.QuasiIso_Imports

/-! Complete, Appendix A.

ADI v1, Proposition 3.2.2, pp. 11–12. Divided power coordinates for either
projection of a graph.

The contraction works in the original ordered exterior basis. For each coordinate
outside the chosen block, subtract a boundary to remove all wedges containing that
coordinate. If the differential already belongs to the block, the remaining
coefficients now lie in the kernel of the corresponding derivative.

The coefficient calculation takes place first modulo h. In the normal variable
`u = Xⱼ - v(ε(Xⱼ))` the derivative lowers the divided power index by one, so raising
that index integrates without disturbing the previous kernels. The h-adic argument
in `Contraction.lift_kernels` lifts these primitives and the kernels together. -/

noncomputable section
namespace Masullo.ADI.Graph
open CategoryTheory Masullo.ADII
open scoped Classical TensorProduct Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace Contraction
local notation "Ih" => (Ideal.span (singleton Masullo.ADII.h) : Ideal (Polynomial ℤ))

section
variable {U V : Type} [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
  {k : ℕ}

private theorem mem_pow (n : ℕ) (x : U) :
    h ^ n • x ∈ (Ih ^ n • ⊤ : Submodule S U) := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- Successively correct a primitive modulo powers of h. Every correction is in the
prescribed kernels, and separatedness keeps the limit in those kernels. -/
private theorem lift_primitive [IsPrecomplete Ih U] [IsHausdorff Ih U] [IsHausdorff Ih V]
    (f : U →ₗ[S] V) (P : V → Prop) (D : Fin k → U →ₗ[S] U) (s : Finset (Fin k))
    (step : ∀ z, P z → ∃ y w, (∀ j ∈ s, D j y = 0) ∧ P w ∧ z = f y + h • w)
    (z : V) (hz : P z) : ∃ y, (∀ j ∈ s, D j y = 0) ∧ f y = z := by
  have hs (v : Subtype P) : ∃ (y : U) (w : Subtype P),
      (∀ j ∈ s, D j y = 0) ∧ v.val = f y + h • w.val := by
    obtain ⟨y, w, hy, hw, he⟩ := step _ v.property
    exact ⟨y, ⟨w, hw⟩, hy, he⟩
  choose lift next hker hnext using hs
  let residual (n : ℕ) := next^[n] (⟨z, hz⟩ : Subtype P)
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, h ^ i • lift (residual i)
  have hsum (n : ℕ) : f (partialSum n) + h ^ n • (residual n).val = z := by
    induction n with
    | zero =>
      simp only [partialSum, Finset.range_zero, Finset.sum_empty, map_zero, pow_zero, one_smul,
        zero_add, residual, Function.iterate_zero_apply]
    | succ n ih =>
      have hr : residual (n+1) = next (residual n) := Function.iterate_succ_apply' _ _ _
      have ht : partialSum (n+1) = partialSum n + h ^ n • lift (residual n) :=
        Finset.sum_range_succ _ _
      rw [ht, map_add, map_smul, pow_succ, mul_smul, hr]
      change f (partialSum n) + h ^ n • f (lift (residual n)) + _ = z
      rw [add_assoc, ← smul_add, ← hnext, ih]
  have hsucc (n : ℕ) : partialSum n ≡ partialSum (n+1) [SMOD (Ih ^ n • ⊤ : Submodule S U)] := by
    apply SModEq.symm
    have ht : partialSum (n+1) = partialSum n + h ^ n • lift (residual n) :=
      Finset.sum_range_succ _ _
    rw [SModEq.sub_mem, ht, add_sub_cancel_left]
    exact mem_pow n _
  let seq := AdicCompletion.AdicCauchySequence.mk Ih U partialSum hsucc
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete Ih U) seq.property
  refine ⟨y, fun j hj ↦ ?_, ?_⟩
  · apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
    intro n
    have ha : D j (partialSum n) ≡ D j y [SMOD (Ih ^ n • ⊤ : Submodule S U)] := by
      refine (SModEq.map (hy n) (D j)).mono ?_
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have hz' : D j (partialSum n) = 0 := by
      simp only [partialSum, map_sum, map_smul, hker _ j hj, smul_zero, Finset.sum_const_zero]
    rwa [SModEq.comm, ← hz']
  · apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
    intro n
    have ha : f (partialSum n) ≡ f y [SMOD (Ih ^ n • ⊤ : Submodule S V)] := by
      refine (SModEq.map (hy n) f).mono ?_
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    have hb : z ≡ f (partialSum n) [SMOD (Ih ^ n • ⊤ : Submodule S V)] := by
      rw [SModEq.sub_mem, ← hsum n, add_sub_cancel_left]
      exact mem_pow n _
    exact ha.symm.trans hb.symm

private theorem inj_of_reduction [IsHausdorff Ih U] (f : U →ₗ[S] V)
    (reg : IsSMulRegular V h) (hf : ∀ x, f x = 0 → ∃ t, x = h • t) :
    Function.Injective f := by
  have aux (n : ℕ) (x : U) (hx : f x = 0) : ∃ y, x = h ^ n • y := by
    induction n generalizing x with
    | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨t, rfl⟩ := hf x hx
      rw [map_smul] at hx
      obtain ⟨y, rfl⟩ := ih t (reg (hx.trans (smul_zero _).symm))
      exact ⟨y, by rw [pow_succ', mul_smul]⟩
  intro x y he
  apply IsHausdorff.eq_iff_smodEq (I := Ih).mpr
  intro n
  obtain ⟨z, hz⟩ := aux n (x-y) (by rw [map_sub, he, sub_self])
  rw [SModEq.sub_mem, hz]
  exact mem_pow n z

variable {F : Type} [AddCommGroup F] (ρ : V →+ F) (D : Fin k → V →ₗ[S] V)

/-- Simultaneous constants in the directions already removed. -/
private def K (s : Finset (Fin k)) (x : V) : Prop := ∀ j ∈ s, D j x = 0

/-- Representatives of simultaneous constants on the special fibre. -/
private def K₀ (s : Finset (Fin k)) (x : V) : Prop := ∀ j ∈ s, ρ (D j x) = 0

private theorem divide_error (reg : IsSMulRegular V h)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (s : Finset (Fin k)) (x y : V) (hx : K D s x) (hy : K D s y) (he : ρ x = ρ y) :
    ∃ w, K D s w ∧ x = y + h • w := by
  obtain ⟨w, hw⟩ := (ker (x-y)).mp (by rw [map_sub, he, sub_self])
  refine ⟨w, fun j hj ↦ reg ?_, by rw [← hw, add_sub_cancel]⟩
  change h • D j w = h • (0 : V)
  rw [← map_smul, ← hw, map_sub, hx j hj, hy j hj, sub_self, smul_zero]

/-- An equation in one new direction can be solved inside the previous kernels.
Simultaneously lift the common kernels themselves from precision one. -/
private theorem lift_kernels [IsAdicComplete Ih V] (reg : IsSMulRegular V h)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (comm : ∀ i j, Function.Commute (D i) (D j))
    (t : Finset (Fin k))
    (integrate : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, K₀ ρ D s x →
      ∃ y, K₀ ρ D s y ∧ ρ (D i y) = ρ x)
    (s : Finset (Fin k)) (hs : s ⊆ t) :
    (∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x) ∧
    ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x := by
  have solve (s : Finset (Fin k)) (hs : s ⊆ t)
      (lift : ∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x) :
      ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x := by
    refine fun i hi hni ↦ lift_primitive (D i) (K D s) D s ?_
    intro x hx
    obtain ⟨u, hu, he⟩ := integrate s hs i hi hni x fun j hj ↦ by rw [hx j hj, map_zero]
    obtain ⟨y, hy, hρ⟩ := lift u hu
    obtain ⟨z, hz⟩ := (ker (y-u)).mp (by rw [map_sub, hρ, sub_self])
    have he' : ρ (D i y) = ρ x := by
      rw [← he, ← sub_eq_zero, ← map_sub, ← map_sub, hz, map_smul]
      exact (ker _).mpr ⟨_, rfl⟩
    obtain ⟨w, hw, h⟩ := divide_error ρ D reg ker s x (D i y) hx
      (fun j hj ↦ by rw [comm j i, hy j hj, map_zero]) he'.symm
    exact ⟨y, w, hy, hw, h⟩
  suffices hl : ∀ x, K₀ ρ D s x → ∃ y, K D s y ∧ ρ y = ρ x from ⟨hl, solve s hs hl⟩
  induction s using Finset.induction_on with
  | empty => exact fun x _ ↦ ⟨x, fun j hj ↦ (Finset.notMem_empty j hj).elim, rfl⟩
  | @insert i s hi ih =>
    have ht := Finset.insert_subset_iff.mp hs
    intro x hx
    obtain ⟨y, hy, he⟩ := ih ht.2 x fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨u, hu⟩ := (ker (y-x)).mp (by rw [map_sub, he, sub_self])
    have hz : ρ (D i y) = 0 := by
      rw [← hx i (Finset.mem_insert_self _ _), ← sub_eq_zero, ← map_sub, ← map_sub, hu, map_smul]
      exact (ker _).mpr ⟨_, rfl⟩
    obtain ⟨z, hZ⟩ := (ker _).mp hz
    have hz' : K D s z := by
      intro j hj
      apply reg
      change h • D j z = h • (0 : V)
      rw [← map_smul, ← hZ, comm j i, hy j hj, map_zero, smul_zero]
    obtain ⟨w, hw, hew⟩ := solve s ht.2 (ih ht.2) i ht.1 hi z hz'
    refine ⟨y - h • w, fun j hj ↦ ?_, ?_⟩
    · rw [map_sub, map_smul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hew, hZ, sub_self]
      · rw [hy j hj, hw j hj, smul_zero, sub_self]
    · rw [map_sub, (ker _).mpr ⟨w, rfl⟩, sub_zero, he]

end

section Wedges
variable {k r : ℕ} {V : Type} [AddCommGroup V] [Module S V]
local notation "W" b:arg => (Fin b ↪o Fin k)

private theorem omit_range (J : W (r+1)) (j : Fin (r+1)) :
    Set.range J = insert (J j) (Set.range (j.succAboveOrderEmb.trans J)) := by
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    by_cases h : l = j
    · exact Or.inl (by rw [h])
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
      exact Or.inr ⟨m, rfl⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨j, rfl⟩
    · exact ⟨j.succAbove m, rfl⟩

private theorem omit_avoids (J : W (r+1)) (j : Fin (r+1)) :
    J j ∉ Set.range (j.succAboveOrderEmb.trans J) := by
  rintro ⟨m, hm⟩
  exact j.succAbove_ne m (J.injective hm)

private theorem insert_coord (I : W r) (i : Fin k) (hi : i ∉ Set.range I) :
    ∃ (J : W (r+1)) (j : Fin (r+1)), J j = i ∧ j.succAboveOrderEmb.trans J = I := by
  let s := Finset.univ.image I
  have hs : (s : Set (Fin k)) = Set.range I := by
    rw [show s = Finset.univ.image I from rfl, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hc : (insert i s).card = r + 1 := by
    rw [Finset.card_insert_of_notMem (by change i ∉ (s : Set _); rwa [hs])]
    rw [show s = Finset.univ.image I from rfl, Finset.card_image_of_injective _ I.injective,
      Finset.card_univ, Fintype.card_fin]
  let J := (insert i s).orderEmbOfFin hc
  have hJ : Set.range J = insert i (Set.range I) := by
    rw [Finset.range_orderEmbOfFin _ hc, Finset.coe_insert, hs]
  obtain ⟨j, hj⟩ : i ∈ Set.range J := hJ.symm ▸ Set.mem_insert _ _
  refine ⟨J, j, hj, OrderEmbedding.eq_of_range_eq ?_⟩
  have hJ' := omit_range J j
  rw [hJ, hj] at hJ'
  have hne := omit_avoids J j
  rw [hj] at hne
  ext x
  by_cases h : x = i
  · subst x; simp only [hne, hi]
  · have := Set.ext_iff.mp hJ' x
    simpa only [Set.mem_insert_iff, h, false_or] using this.symm

private def Avoid (s : Finset (Fin k)) (ω : W r → V) : Prop :=
  ∀ I j, I j ∈ s → ω I = 0

variable (D : Fin k → V →ₗ[S] V)
local notation "δ" => jacksonDifferential D

private theorem d_hit (ω : W r → V) (J : W (r+1)) (j : Fin (r+1))
    (hω : ∀ I : W r, J j ∈ Set.range I → ω I = 0) :
    δ r ω J = (-1 : ℤ) ^ j.val • D (J j) (ω (j.succAboveOrderEmb.trans J)) := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_eq_single j (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hl)
  rw [hω _ ⟨m, congrArg J hm⟩, map_zero, smul_zero]

private theorem kernels_of_avoid (s : Finset (Fin k)) (ω : W r → V)
    (ha : Avoid s ω) (hb : Avoid s (δ r ω)) (I : W r) : K D s (ω I) := by
  intro i hi
  by_cases h : i ∈ Set.range I
  · obtain ⟨j, rfl⟩ := h
    rw [ha I j hi, map_zero]
  obtain ⟨J, j, hj, hI⟩ := insert_coord I i h
  have hd := hb J j (hj.symm ▸ hi)
  rw [d_hit D ω J j (by rintro L ⟨l, hl⟩; exact ha L l (by rw [hl, hj]; exact hi)),
    hI, hj] at hd
  exact (IsUnit.neg (isUnit_one (M := ℤ)) |>.pow j.val).smul_eq_zero.mp hd

/-- Integrate the coefficient of each wedge containing i, with the sign of its
position. The primitive itself uses only wedges omitting i. -/
private theorem remove_coord (s : Finset (Fin k)) (i : Fin k)
    (solve : ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x)
    (ω : W (r+1) → V) (ha : Avoid s ω) (hb : Avoid s (δ (r+1) ω)) :
    ∃ η : W r → V, Avoid (insert i s) (ω - δ r η) := by
  have chooseVal (I : W r) : ∃ y : V, K D s y ∧
      (i ∈ Set.range I → y = 0) ∧ (∀ l, I l ∈ s → y = 0) ∧
      ∀ (J : W (r+1)) (j : Fin (r+1)), J j = i → j.succAboveOrderEmb.trans J = I →
        (-1 : ℤ) ^ j.val • D i y = ω J := by
    by_cases h : i ∈ Set.range I
    · refine ⟨0, fun _ _ ↦ map_zero _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun J j hj hJ ↦ ?_⟩
      exact (omit_avoids J j (by rw [hj, hJ]; exact h)).elim
    obtain ⟨J, j, hj, rfl⟩ := insert_coord I i h
    have huniq (L : W (r+1)) (l : Fin (r+1)) (hl : L l = i)
        (he : l.succAboveOrderEmb.trans L = j.succAboveOrderEmb.trans J) : L = J := by
      apply OrderEmbedding.eq_of_range_eq
      rw [omit_range L l, omit_range J j, he, hl, hj]
    by_cases hz : ω J = 0
    · refine ⟨0, fun _ _ ↦ map_zero _, fun _ ↦ rfl, fun _ _ ↦ rfl, fun L l hl he ↦ ?_⟩
      rw [huniq L l hl he, hz, map_zero, smul_zero]
    obtain ⟨y, hy, hD⟩ := solve (ω J) (kernels_of_avoid D s ω ha hb J)
    refine ⟨(-1 : ℤ) ^ j.val • y, fun l hl ↦ by rw [map_zsmul, hy l hl, smul_zero],
      fun he ↦ (h he).elim, fun l hl ↦ (hz (ha J (j.succAbove l) hl)).elim, ?_⟩
    intro L l hl he
    have e := huniq L l hl he
    subst L
    have hlj : l = j := J.injective (hl.trans hj.symm)
    rw [hlj, map_zsmul, hD, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  choose η hη using chooseVal
  refine ⟨η, fun J j hj ↦ ?_⟩
  rw [Pi.sub_apply, d_hit D η J j (by
    intro I hI
    rcases Finset.mem_insert.mp hj with he | he
    · exact (hη I).2.1 (he ▸ hI)
    · obtain ⟨l, hl⟩ := hI
      exact (hη I).2.2.1 l (by rw [hl]; exact he))]
  rcases Finset.mem_insert.mp hj with he | he
  · rw [he, (hη _).2.2.2 J j he rfl, sub_self]
  · rw [ha J j he, (hη _).1 _ he, smul_zero, sub_self]

end Wedges

section Homology
open ShortComplex
variable {A B : ShortComplex (ModuleCat.{0} S)}

private theorem represent (A : ShortComplex (ModuleCat.{0} S)) (x : A.homology) :
    ∃ a : A.X₂, A.g a = 0 ∧ A.homologyι x = A.pOpcycles a := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective A.homologyπ).mp inferInstance x
  refine ⟨A.iCycles y, ?_, ?_⟩
  · rw [← ModuleCat.comp_apply, A.iCycles_g]; rfl
  · rw [← ModuleCat.comp_apply, A.homology_π_ι, ModuleCat.comp_apply]

private theorem image_class (φ : A ⟶ B) (x : A.homology) (a : A.X₂)
    (e : A.homologyι x = A.pOpcycles a) :
    B.homologyι (homologyMap φ x) = B.pOpcycles (φ.τ₂ a) := by
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply, e,
    ← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply]

private theorem short_iso (φ : A ⟶ B)
    (inject : ∀ a, ∀ b, φ.τ₂ a = B.f b → ∃ c, A.f c = a)
    (surject : ∀ b, B.g b = 0 → ∃ a, A.g a = 0 ∧ ∃ c, B.f c = b - φ.τ₂ a) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff]
  have hi : Mono (homologyMap φ) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, _, ha⟩ := represent A x
    have h := image_class φ x a ha
    rw [hx, map_zero] at h
    obtain ⟨b, hb⟩ := (B.moduleCat_pOpcycles_eq_zero_iff _).mp h.symm
    apply (ModuleCat.mono_iff_injective A.homologyι).mp inferInstance
    rw [ha, map_zero, A.moduleCat_pOpcycles_eq_zero_iff]
    exact inject a b hb.symm
  have he : Epi (homologyMap φ) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨b, hb, hy⟩ := represent B y
    obtain ⟨a, ha, c, hc⟩ := surject b hb
    let z : A.cycles := A.moduleCatCyclesIso.inv ⟨a, ha⟩
    have hz : A.homologyι (A.homologyπ z) = A.pOpcycles a := by
      rw [← ModuleCat.comp_apply, A.homology_π_ι, ModuleCat.comp_apply]
      exact congrArg _ (A.moduleCatCyclesIso_inv_iCycles_apply ⟨a, ha⟩)
    refine ⟨A.homologyπ z, (ModuleCat.mono_iff_injective B.homologyι).mp inferInstance ?_⟩
    rw [image_class φ _ _ hz, hy, eq_comm, B.moduleCat_pOpcycles_eq_iff]
    exact ⟨c, hc⟩
  exact isIso_of_mono_of_epi _

/-- A degreewise injection is a quasi-isomorphism if every cycle in its quotient
can be reduced to zero by subtracting a boundary. -/
private theorem quasi_of_quotient {C E : CochainComplex (ModuleCat.{0} S) ℕ}
    (f : C ⟶ E) (inj : ∀ r, Function.Injective (f.f r))
    (reduce : ∀ r (ω : E.X r), (∃ x, f.f (r+1) x = E.d r (r+1) ω) →
      ∃ x y, E.d (r-1) r y = ω - f.f r x) : QuasiIso f := by
  have dd (i j k : ℕ) (y : E.X i) : E.d j k (E.d i j y) = 0 := by
    rw [← ModuleCat.comp_apply, E.d_comp_d]; rfl
  have back (r : ℕ) (ω : E.X r) (x : C.X (r+1)) (hx : f.f (r+1) x = E.d r (r+1) ω) :
      ∃ a, C.d r (r+1) a = x := by
    obtain ⟨a, b, hb⟩ := reduce r ω ⟨x, hx⟩
    refine ⟨a, inj _ ?_⟩
    have h := dd (r-1) r (r+1) b
    rw [hb, map_sub, sub_eq_zero, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply] at h
    exact h.symm.trans hx.symm
  rw [_root_.quasiIso_iff]
  intro r
  refine (quasiIsoAt_iff' f (r-1) r (r+1) ?_ (by simp)).mpr (short_iso _ ?_ ?_)
  · cases r with
    | zero => exact CochainComplex.prev_nat_zero
    | succ r => exact CochainComplex.prev_nat_succ r
  · change ∀ a b, f.f r a = E.d (r-1) r b → ∃ c, C.d (r-1) r c = a
    cases r with
    | zero =>
      intro a b he
      change f.f 0 a = E.d 0 0 b at he
      rw [E.shape 0 0 (by simp)] at he
      exact ⟨0, by rw [map_zero]; apply inj 0; rw [map_zero, he]; rfl⟩
    | succ r => exact fun a b he ↦ back r b a he
  · change ∀ b, E.d r (r+1) b = 0 → ∃ a, C.d r (r+1) a = 0 ∧
      ∃ c, E.d (r-1) r c = b - f.f r a
    intro b hb
    obtain ⟨a, c, hc⟩ := reduce r b ⟨0, by rw [map_zero, hb]⟩
    refine ⟨a, inj _ ?_, c, hc⟩
    have h := dd (r-1) r (r+1) c
    rw [hc, map_sub, hb, sub_eq_zero, ← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply] at h
    rw [map_zero, ← h]

end Homology

section
variable {k n : ℕ} {V U F : Type} [AddCommGroup V] [Module S V] [AddCommGroup U] [Module S U]
  [AddCommGroup F] {C : CochainComplex (ModuleCat.{0} S) ℕ}
local notation "W" b:arg => (Fin b ↪o Fin k)
variable (D : Fin k → V →ₗ[S] V)
local notation "δ" => jacksonDifferential D

private theorem eliminate (comm : ∀ i j, Function.Commute (D i) (D j)) (t : Finset (Fin k))
    (solve : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, K D s x → ∃ y, K D s y ∧ D i y = x)
    (r : ℕ) (ω : W (r+1) → V) (hb : Avoid t (δ (r+1) ω)) :
    ∃ η : W r → V, Avoid t (ω - δ r η) := by
  suffices ∀ s ⊆ t, ∃ η : W r → V, Avoid s (ω - δ r η) from this t Finset.Subset.rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
  | @insert i s hi ih =>
    obtain ⟨hit, hst⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨η, hη⟩ := ih hst
    have hδ : δ (r+1) (ω - δ r η) = δ (r+1) ω := by
      rw [map_sub, ← LinearMap.comp_apply, jacksonDifferential_sq D comm,
        LinearMap.zero_apply, sub_zero]
    obtain ⟨ψ, hψ⟩ := remove_coord D s i (solve s hst i hit hi) _ hη
      (by rw [hδ]; exact fun J j hj ↦ hb J j (hst hj))
    exact ⟨η + ψ, by rw [map_add, ← sub_sub]; exact hψ⟩

/-- Paper: Complete Proposition A.3.2.2, p. 468. For an inclusion of a coordinate block, it suffices
to integrate each complementary derivative modulo h, respecting any previous kernels,
and to identify the simultaneous constants and the kernel of reduction. -/
private theorem quasiIso (comm : ∀ i j, Function.Commute (D i) (D j))
    [IsAdicComplete Ih U] [IsAdicComplete Ih V] (reg : IsSMulRegular V h)
    (ρ : V →+ F) (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (v : Fin n ↪o Fin k) (t : Finset (Fin k)) (ht : ∀ i, i ∈ t ↔ i ∉ Set.range v)
    (L : U →ₗ[S] V) (hoff : ∀ x, ∀ i ∈ t, D i (L x) = 0)
    (hinj : ∀ x, ρ (L x) = 0 → ∃ y, x = h • y)
    (hconst : ∀ x, (∀ i ∈ t, ρ (D i x) = 0) → ∃ y, ρ (L y) = ρ x)
    (integrate : ∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, (∀ j ∈ s, ρ (D j x) = 0) →
      ∃ y, (∀ j ∈ s, ρ (D j y) = 0) ∧ ρ (D i y) = ρ x)
    (f : C ⟶ jacksonComplex D comm) (src : ∀ r, C.X r ≃ ((Fin r ↪o Fin n) → U))
    (on : ∀ r x (J : Fin r ↪o Fin n), f.f r x (J.trans v) = L (src r x J))
    (off : ∀ r x (I : W r), (¬ ∃ J : Fin r ↪o Fin n, I = J.trans v) → f.f r x I = 0) :
    QuasiIso f := by
  have hL := inj_of_reduction L reg fun x hx ↦ hinj x (by rw [hx, map_zero])
  have onto (z : V) (hz : K D t z) : ∃ x, L x = z := by
    suffices ∃ x, (∀ j ∈ (∅ : Finset (Fin k)), (0 : U →ₗ[S] U) x = 0) ∧ L x = z from
      ⟨this.choose, this.choose_spec.2⟩
    refine lift_primitive L (K D t) (fun _ ↦ 0) ∅ ?_ z hz
    intro u hu
    obtain ⟨y, hy⟩ := hconst u fun j hj ↦ by rw [hu j hj, map_zero]
    obtain ⟨w, hw, he⟩ := divide_error ρ D reg ker t u (L y) hu (hoff y) hy.symm
    exact ⟨y, w, fun _ _ ↦ rfl, hw, he⟩
  have avoid (r : ℕ) (x : C.X r) : Avoid t (f.f r x : W r → V) := by
    intro I j hj
    refine off r x I ?_
    rintro ⟨J, rfl⟩
    exact (ht _).mp hj ⟨J j, rfl⟩
  have image (r : ℕ) (ω : W r → V) (ha : Avoid t ω) (hb : Avoid t (δ r ω)) :
      ∃ x, f.f r x = ω := by
    choose u hu using fun I ↦ onto (ω I) (kernels_of_avoid D t ω ha hb I)
    refine ⟨(src r).symm (fun J ↦ u (J.trans v)), funext fun I ↦ ?_⟩
    by_cases hI : ∃ J : Fin r ↪o Fin n, I = J.trans v
    · obtain ⟨J, rfl⟩ := hI
      rw [on, Equiv.apply_symm_apply, hu]
    · rw [off _ _ _ hI]
      by_contra hne
      have hmem (j : Fin r) : I j ∈ Set.range v := by
        by_contra hj
        exact hne (ha I j ((ht _).mpr hj)).symm
      choose g hg using hmem
      refine hI ⟨OrderEmbedding.ofStrictMono g ?_, DFunLike.ext _ _ fun j ↦ (hg j).symm⟩
      intro i j hij
      rw [← v.lt_iff_lt, hg, hg]
      exact I.strictMono hij
  have hd (r : ℕ) : (jacksonComplex D comm).d r (r+1) = ModuleCat.ofHom (δ r) :=
    CochainComplex.of_d (fun b ↦ ModuleCat.of S (W b → V))
      (fun b ↦ ModuleCat.ofHom (δ b)) r
  refine quasi_of_quotient f (fun r x y he ↦ (src r).injective (funext fun J ↦ hL ?_)) ?_
  · rw [← on, ← on, he]
  intro r ω hω
  obtain ⟨u, hu⟩ := hω
  rw [hd] at hu
  have hb : Avoid t (δ r ω) := hu ▸ avoid (r+1) u
  cases r with
  | zero =>
    obtain ⟨x, hx⟩ := image 0 ω (fun _ j ↦ Fin.elim0 j) hb
    exact ⟨x, 0, by rw [map_zero, hx, sub_self]⟩
  | succ r =>
    change W (r+1) → V at ω
    obtain ⟨η, hη⟩ := eliminate D comm t
      (fun s hs ↦ (lift_kernels ρ D reg ker comm t integrate s hs).2) r ω hb
    have hδ : δ (r+1) (ω - δ r η) = δ (r+1) ω := by
      rw [map_sub, ← LinearMap.comp_apply, jacksonDifferential_sq D comm,
        LinearMap.zero_apply, sub_zero]
    obtain ⟨x, hx⟩ := image (r+1) _ hη (by rw [hδ]; exact hb)
    refine ⟨x, η, ?_⟩
    change (jacksonComplex D comm).d r (r+1) η = _
    rw [hd, hx]
    exact (sub_sub_cancel ω (δ r η)).symm

end
end Contraction

section Divided
variable {F : Type} [CommRing F] {ι : Type} (γ : DividedPowers (⊤ : Ideal F))
  (B : Subring F) (g : ι → F) (s : Set ι)

/-- Finite sums of products of the indicated divided powers, with integral coefficients in B. -/
private inductive Generated : F → Prop
  | base {x} : x ∈ B → Generated x
  | add {x y} : Generated x → Generated y → Generated (x+y)
  | times (i) : i ∈ s → ∀ n, ∀ {x}, Generated x → Generated (γ.dpow n (g i) * x)

private theorem gen_mul {x y : F} (hx : Generated γ B g s x) (hy : Generated γ B g s y) :
    Generated γ B g s (x*y) := by
  induction hx with
  | @base x hx =>
    induction hy with
    | base hy => exact .base (B.mul_mem hx hy)
    | add _ _ h₁ h₂ => rw [mul_add]; exact .add h₁ h₂
    | times i hi n _ ih => rw [mul_left_comm]; exact .times i hi n ih
  | add _ _ h₁ h₂ => rw [add_mul]; exact .add h₁ h₂
  | times i hi n _ ih => rw [mul_assoc]; exact .times i hi n ih

private def dpRing : Subring F where
  carrier := {x | Generated γ B g s x}
  zero_mem' := .base B.zero_mem
  one_mem' := .base B.one_mem
  add_mem' := .add
  mul_mem' := gen_mul γ B g s
  neg_mem' {x} hx := by
    rw [← neg_one_mul]
    exact gen_mul γ B g s (.base (B.neg_mem B.one_mem)) hx

private theorem dp_base {x : F} (hx : x ∈ B) : x ∈ dpRing γ B g s :=
  Generated.base hx

private theorem dp_gen {i : ι} (hi : i ∈ s) (n : ℕ) :
    γ.dpow n (g i) ∈ dpRing γ B g s := by
  simpa only [mul_one] using!
    (Generated.times (γ := γ) (B := B) (g := g) i hi n (.base B.one_mem))

private theorem dp_le (T : Subring F) (hb : B ≤ T)
    (hg : ∀ i ∈ s, ∀ n, γ.dpow n (g i) ∈ T) : dpRing γ B g s ≤ T := by
  intro x hx
  change Generated γ B g s x at hx
  induction hx with
  | base h => exact hb h
  | add _ _ h₁ h₂ => exact T.add_mem h₁ h₂
  | times i hi n _ ih => exact T.mul_mem (hg i hi n) ih

/-- Containing the divided powers of the generators suffices for the whole ideal. -/
private theorem dp_ideal {A : Type} [CommRing A] (π : A →+* F) (T : Subring F)
    (hπ : ∀ x, π x ∈ T) (p : ι → A)
    (hp : ∀ i ∈ s, ∀ n, γ.dpow n (π (p i)) ∈ T)
    (x : A) (hx : x ∈ Ideal.span (p '' s)) : ∀ n, γ.dpow n (π x) ∈ T := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact hp i hi
  | zero =>
    intro n
    rw [map_zero]
    by_cases hn : n = 0
    · rw [hn, γ.dpow_zero Submodule.mem_top]; exact T.one_mem
    · rw [γ.dpow_eval_zero hn]; exact T.zero_mem
  | add x y _ _ hx hy =>
    intro n
    rw [map_add, γ.dpow_add Submodule.mem_top Submodule.mem_top]
    exact T.sum_mem fun k _ ↦ T.mul_mem (hx k.1) (hy k.2)
  | smul a x _ hx =>
    intro n
    rw [smul_eq_mul, map_mul, γ.dpow_mul Submodule.mem_top]
    exact T.mul_mem (T.pow_mem (hπ a) n) (hx n)

private theorem mixed_ring {A : Type} [CommRing A] [Fintype ι] [Algebra A F] (p : ι → F) :
    let M := Submodule.span A (Set.range (fun ν : ι → ℕ ↦ ∏ i, γ.dpow (ν i) (p i)))
    ∀ x, x ∈ M ↔ x ∈ dpRing γ (algebraMap A F).range p Set.univ := by
  intro M x
  let T := dpRing γ (algebraMap A F).range p Set.univ
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨ν, rfl⟩ := h
      exact T.prod_mem fun i _ ↦ dp_gen _ _ _ _ (Set.mem_univ i) _
    | zero => exact T.zero_mem
    | add _ _ _ _ h₁ h₂ => exact T.add_mem h₁ h₂
    | smul a x _ h =>
      rw [Algebra.smul_def]
      exact T.mul_mem (dp_base _ _ _ _ ⟨a, rfl⟩) h
  · intro hx
    change Generated γ (algebraMap A F).range p Set.univ x at hx
    induction hx with
    | base hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 : (1 : F) ∈ M :=
        Submodule.subset_span ⟨fun _ ↦ 0, by simp only [γ.dpow_zero Submodule.mem_top,
          Finset.prod_const_one]⟩
      simpa only [Algebra.smul_def, mul_one] using M.smul_mem a h1
    | add _ _ h₁ h₂ => exact M.add_mem h₁ h₂
    | @times i _ n x hx ih =>
      clear hx
      induction ih using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨ν, rfl⟩ := h
        let μ := Function.update ν i (n + ν i)
        have hm : (∏ j, γ.dpow (μ j) (p j)) ∈ M := Submodule.subset_span ⟨μ, rfl⟩
        have he : ∏ j ∈ Finset.univ.erase i, γ.dpow (ν j) (p j) =
            ∏ j ∈ Finset.univ.erase i, γ.dpow (μ j) (p j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [show μ j = ν j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
        have heq : γ.dpow n (p i) * (∏ j, γ.dpow (ν j) (p j)) =
            (n+ν i).choose n • (∏ j, γ.dpow (μ j) (p j)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
            γ.mul_dpow Submodule.mem_top, he, mul_assoc, nsmul_eq_mul,
            ← Finset.mul_prod_erase _ (fun j ↦ γ.dpow (μ j) (p j)) (Finset.mem_univ i),
            show μ i = n + ν i from Function.update_self _ _ _]
        rw [heq]
        exact M.nsmul_mem hm _
      | zero => rw [mul_zero]; exact M.zero_mem
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact M.add_mem h₁ h₂
      | smul a y _ h => rw [mul_smul_comm]; exact M.smul_mem a h

/-- Collect terms according to the exponent of just one divided variable. -/
private theorem expand_one (i : ι) {x : F} (hx : x ∈ dpRing γ B g s) :
    ∃ c : ℕ → F, (∀ n, c n ∈ dpRing γ B g (s \ {i})) ∧
      ∃ N, ∀ m ≥ N, x = ∑ j ∈ Finset.range m, γ.dpow j (g i) * c j := by
  let T := dpRing γ B g (s \ {i})
  change Generated γ B g s x at hx
  suffices ∀ k, ∃ c : ℕ → F, (∀ n, c n ∈ T) ∧ ∃ N, ∀ m ≥ N,
      γ.dpow k (g i) * x = ∑ j ∈ Finset.range m, γ.dpow j (g i) * c j by
    simpa only [γ.dpow_zero Submodule.mem_top, one_mul] using this 0
  induction hx with
  | @base x hx =>
    intro k
    refine ⟨fun n ↦ if n = k then x else 0, fun n ↦ ?_, k+1, fun m hm ↦ ?_⟩
    · dsimp only
      split
      · exact dp_base _ _ _ _ hx
      · exact T.zero_mem
    · dsimp only
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hm), ite_eq_left rfl]
      intro j _ hj
      rw [ite_eq_right hj, mul_zero]
  | add _ _ h₁ h₂ =>
    intro k
    obtain ⟨c, hc, N, hn⟩ := h₁ k
    obtain ⟨d, hd, M, hm⟩ := h₂ k
    refine ⟨fun n ↦ c n + d n, fun n ↦ T.add_mem (hc n) (hd n),
      max N M, fun m h ↦ ?_⟩
    rw [mul_add, hn _ (le_of_max_le_left h), hm _ (le_of_max_le_right h)]
    simp only [mul_add, Finset.sum_add_distrib]
  | @times l hl n x _ ih =>
    intro k
    obtain ⟨r, hr, a, he⟩ : ∃ (r : F), r ∈ T ∧ ∃ a, γ.dpow k (g i) * γ.dpow n (g l) =
        r * γ.dpow a (g i) := by
      by_cases h : l = i
      · subst l
        exact ⟨_, natCast_mem T _, k+n, γ.mul_dpow Submodule.mem_top⟩
      · exact ⟨_, dp_gen γ B g (s \ {i}) ⟨hl, h⟩ n, k, mul_comm _ _⟩
    obtain ⟨c, hc, N, hn⟩ := ih a
    refine ⟨fun j ↦ r * c j, fun j ↦ T.mul_mem hr (hc j), N, fun m hm ↦ ?_⟩
    rw [← mul_assoc, he, mul_assoc, hn _ hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

end Divided

section Derivative
variable {F : Type} [CommRing F] [Algebra ℚ F] {V : Type} [AddCommGroup V] [Module S V]

/-- The reduced operator is additive on the integral image. Extend it additively to the
ambient rational fibre to allow unrestricted rewriting of sums. Only its restriction to
that image will be used. -/
private theorem reduced_operator (ρ : V →+ F) (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (D : V →ₗ[S] V) : ∃ δ : F →+ F, ∀ x, δ (ρ x) = ρ (D x) := by
  let : DivisibleBy F ℤ :=
    { div := fun x n ↦ (n : ℚ)⁻¹ • x
      div_zero := fun x ↦ by rw [Int.cast_zero, inv_zero, zero_smul]
      div_cancel := fun x hn ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (Int.cast_ne_zero.mpr hn)] }
  let r := ρ.toIntLinearMap
  let f := (ρ.comp D.toAddMonoidHom).toIntLinearMap
  have hk : r.ker ≤ f.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := (ker x).mp hx
    change ρ (D (h • y)) = 0
    rw [map_smul]
    exact (ker _).mpr ⟨_, rfl⟩
  let g := (r.ker.liftQ f hk).comp r.quotKerEquivRange.symm.toLinearMap
  obtain ⟨δ, hδ⟩ := (Module.Baer.of_divisible F).injective.out r.range.subtype
    r.range.injective_subtype g
  refine ⟨δ.toAddMonoidHom, fun x ↦ ?_⟩
  have he := hδ (r.quotKerEquivRange (Submodule.Quotient.mk x))
  rw [show g _ = _ from LinearMap.comp_apply _ _ _, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at he
  exact he

end Derivative

section Integration
variable {F ι : Type} [CommRing F] [Algebra ℚ F] (γ : DividedPowers (⊤ : Ideal F))
  (B : Subring F) (g : ι → F) (s : Set ι)

/-- The ordinary product rule for multiplication by x forces the divided power
rule on all its powers, by cancellation in the rational ambient ring. -/
private theorem lower (δ : F →+ F) (T : Subring F) (x c : F)
    (hx : ∀ n, γ.dpow n x ∈ T)
    (hd : ∀ z ∈ T, δ (x*z) = c*z + x*δ z)
    (y : F) (hy : y ∈ T) (hz : δ y = 0) (n : ℕ) :
    δ (γ.dpow (n+1) x * y) = c * (γ.dpow n x * y) := by
  have step (m : ℕ) : x * γ.dpow m x = ((m+1 : ℕ) : F) * γ.dpow (m+1) x := by
    simpa only [γ.dpow_one Submodule.mem_top, Nat.add_comm 1 m, Nat.choose_one_right] using
      γ.mul_dpow (x := x) (m := 1) (n := m) Submodule.mem_top
  induction n with
  | zero =>
    rw [γ.dpow_one Submodule.mem_top, hd y hy, hz, mul_zero, add_zero,
      γ.dpow_zero Submodule.mem_top, one_mul]
  | succ n ih =>
    have hu : IsUnit (((n+1+1 : ℕ) : F)) := by
      rw [← map_natCast (algebraMap ℚ F)]
      exact (isUnit_iff_ne_zero.mpr (by positivity)).map _
    apply hu.mul_right_inj.mp
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← step,
      mul_assoc, hd _ (T.mul_mem (hx _) hy), ih, mul_left_comm x c, ← mul_assoc x, step]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem dp_mono {s t : Set ι} (hst : s ⊆ t) : dpRing γ B g s ≤ dpRing γ B g t :=
  dp_le γ B g s _ (fun _ hx ↦ dp_base _ _ _ _ hx)
    (fun _ hi n ↦ dp_gen _ _ _ _ (hst hi) n)

private theorem kernel_series (δ : F →+ F) (x : F) (T : Subring F)
    (hz : ∀ y ∈ T, δ y = 0)
    (hd : ∀ y ∈ T, ∀ n, δ (γ.dpow (n+1) x * y) = γ.dpow n x * y)
    (c : ℕ → F) (hc : ∀ n, c n ∈ T) (m : ℕ)
    (he : δ (∑ j ∈ Finset.range m, γ.dpow j x * c j) = 0) :
    (∑ j ∈ Finset.range m, γ.dpow j x * c j) ∈ T := by
  have deriv (b : ℕ → F) (hb : ∀ n, b n ∈ T) (k : ℕ) :
      δ (∑ j ∈ Finset.range (k+1), γ.dpow j x * b j) =
        ∑ j ∈ Finset.range k, γ.dpow j x * b (j+1) := by
    rw [Finset.sum_range_succ', map_add, γ.dpow_zero Submodule.mem_top, one_mul,
      hz _ (hb _), add_zero, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hd _ (hb _) _
  have zero (k : ℕ) (b : ℕ → F) (hb : ∀ n, b n ∈ T)
      (h : (∑ j ∈ Finset.range k, γ.dpow j x * b j) = 0) : ∀ j < k, b j = 0 := by
    induction k generalizing b with
    | zero => exact fun _ hj ↦ (Nat.not_lt_zero _ hj).elim
    | succ k ih =>
      have h' := deriv b hb k
      rw [h, map_zero] at h'
      have ht := ih (fun j ↦ b (j+1)) (fun j ↦ hb _) h'.symm
      rintro (_ | j) hj
      · rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun j hj ↦ by
          rw [ht j (Finset.mem_range.mp hj), mul_zero]), zero_add,
          γ.dpow_zero Submodule.mem_top, one_mul] at h
        exact h
      · exact ht j (Nat.lt_of_succ_lt_succ hj)
  cases m with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact T.zero_mem
  | succ k =>
    rw [deriv c hc k] at he
    have ht := zero k (fun j ↦ c (j+1)) (fun _ ↦ hc _) he
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun j hj ↦ by
      rw [ht j (Finset.mem_range.mp hj), mul_zero]), zero_add,
      γ.dpow_zero Submodule.mem_top, one_mul]
    exact hc _

/-- On any subset of the remaining directions, the kernel consists of the terms
omitting i. Raising the i-index gives a primitive without using any new direction. -/
private theorem integrate_one [DecidableEq ι] (δ : F →+ F) (i : ι) (hi : i ∈ s)
    (hb : ∀ y ∈ B, δ y = 0)
    (hd : ∀ j ∈ s, ∀ z ∈ dpRing γ B g s, δ (g j * z) =
      (if j = i then (1 : F) else 0)*z + g j * δ z)
    (x : F) (hx : x ∈ dpRing γ B g s) :
    (δ x = 0 ↔ x ∈ dpRing γ B g (s \ {i})) ∧
      ∃ y ∈ dpRing γ B g s, δ y = x := by
  let T := dpRing γ B g s
  let U := dpRing γ B g (s \ {i})
  have le : U ≤ T := dp_mono γ B g Set.sdiff_subset
  have hl (j : ι) (hj : j ∈ s) (y : F) (hy : y ∈ T) (hz : δ y = 0) (n : ℕ) :=
    lower γ δ T (g j) _ (dp_gen γ B g s hj) (hd j hj) y hy hz n
  have hz (y : F) (hy : y ∈ U) : δ y = 0 := by
    change Generated γ B g (s \ {i}) y at hy
    induction hy with
    | base hy => exact hb _ hy
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | @times j hj n y hy ih =>
      cases n with
      | zero => rw [γ.dpow_zero Submodule.mem_top, one_mul, ih]
      | succ n =>
        rw [hl j hj.1 y (le hy) ih n, ite_eq_right (show j ≠ i from hj.2), zero_mul]
  have hd' (y : F) (hy : y ∈ U) (n : ℕ) :
      δ (γ.dpow (n+1) (g i) * y) = γ.dpow n (g i) * y := by
    rw [hl i hi y (le hy) (hz y hy), ite_eq_left rfl, one_mul]
  obtain ⟨c, hc, N, hN⟩ := expand_one γ B g s i hx
  refine ⟨⟨fun he ↦ ?_, hz x⟩, ∑ j ∈ Finset.range N, γ.dpow (j+1) (g i) * c j, ?_, ?_⟩
  · rw [hN N le_rfl] at he ⊢
    exact kernel_series γ δ (g i) U hz hd' c hc N he
  · exact T.sum_mem fun j _ ↦ T.mul_mem (dp_gen γ B g s hi _) (le (hc j))
  · rw [map_sum, hN N le_rfl]
    exact Finset.sum_congr rfl fun j _ ↦ hd' _ (hc _) _

end Integration

section Constants
variable {k : ℕ} {F : Type} [CommRing F] [Algebra ℚ F]
  {V : Type} [AddCommGroup V] [Module S V]

private theorem fibre_test (γ : DividedPowers (⊤ : Ideal F))
    (B : Subring F) (g : Fin k → F) (t : Finset (Fin k))
    (ρ : V →+ F) (hr : ∀ x, x ∈ Set.range ρ ↔ x ∈ dpRing γ B g t)
    (D : Fin k → V →ₗ[S] V)
    (deriv : ∀ i ∈ t, ∃ δ : F →+ F, (∀ x, δ (ρ x) = ρ (D i x)) ∧
      (∀ y ∈ B, δ y = 0) ∧ ∀ j ∈ t, ∀ z ∈ Set.range ρ, δ (g j * z) =
        (if j = i then (1 : F) else 0)*z + g j * δ z) :
    (∀ x, (∀ i ∈ t, ρ (D i x) = 0) → ρ x ∈ B) ∧
    (∀ s ⊆ t, ∀ i ∈ t, i ∉ s → ∀ x, (∀ j ∈ s, ρ (D j x) = 0) →
      ∃ y, (∀ j ∈ s, ρ (D j y) = 0) ∧ ρ (D i y) = ρ x) := by
  let R (s : Finset (Fin k)) := dpRing γ B g ((t : Set (Fin k)) \ ↑s)
  have step (s : Finset (Fin k)) (i : Fin k) (hi : i ∈ t) (hni : i ∉ s)
      (x : V) (hx : ρ x ∈ R s) :
      (ρ (D i x) = 0 ↔ ρ x ∈ R (insert i s)) ∧ ∃ y, ρ y ∈ R s ∧ ρ (D i y) = ρ x := by
    obtain ⟨δ, hδ, hb, hd⟩ := deriv i hi
    have le : R s ≤ dpRing γ B g t := dp_mono γ B g Set.sdiff_subset
    obtain ⟨he, z, hz, h⟩ := integrate_one γ B g ((t : Set (Fin k)) \ ↑s) δ i
      ⟨hi, hni⟩ hb (fun j hj a ha ↦ hd j hj.1 a ((hr _).mpr (le ha))) (ρ x) hx
    have hs : ((t : Set (Fin k)) \ ↑s) \ {i} =
        (t : Set (Fin k)) \ ↑(insert i s) := by
      ext j
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_insert]
      tauto
    rw [hs, hδ] at he
    obtain ⟨y, rfl⟩ := (hr z).mpr (le hz)
    exact ⟨he, y, hz, (hδ y).symm.trans h⟩
  have test (s : Finset (Fin k)) (hs : s ⊆ t) (x : V) :
      (∀ i ∈ s, ρ (D i x) = 0) ↔ ρ x ∈ R s := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show R ∅ = dpRing γ B g t by simp only [R, Finset.coe_empty, Set.sdiff_empty]]
      exact ⟨fun _ ↦ (hr _).mp ⟨x, rfl⟩, fun _ i hi ↦ (Finset.notMem_empty i hi).elim⟩
    | @insert i s hni ih =>
      obtain ⟨hi, hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.forall_mem_insert, ih hs]
      constructor
      · exact fun h ↦ (step s i hi hni x h.2).1.mp h.1
      · intro h
        have hx : ρ x ∈ R s := dp_mono γ B g
          (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr (Finset.subset_insert i s))) h
        exact ⟨(step s i hi hni x hx).1.mpr h, hx⟩
  constructor
  · intro x hx
    have h := (test t Finset.Subset.rfl x).mp hx
    simp only [R, Set.sdiff_self] at h
    exact dp_le γ B g ∅ B le_rfl (fun _ hi ↦ (Set.notMem_empty _ hi).elim) h
  · intro s hs i hi hni x hx
    obtain ⟨y, hy, he⟩ := (step s i hi hni x ((test s hs x).mp hx)).2
    exact ⟨y, (test s hs y).mpr hy, he⟩

end Constants

section Coordinates
open MvPolynomial
variable {k n : ℕ} (v : Fin n ↪o Fin k) (ε : P[k] →ₐ[S] P[n])

private def normal (j : Fin k) : P[k] := X j - rename v (ε (X j))

private theorem normal_span (he : ε.comp (rename v) = AlgHom.id S _)
    (t : Finset (Fin k)) (ht : ∀ i, i ∈ t ↔ i ∉ Set.range v) :
    RingHom.ker ε.toRingHom = Ideal.span (normal v ε '' (t : Set _)) := by
  let I := Ideal.span (normal v ε '' (t : Set _))
  have h (x : P[n]) : ε (rename v x) = x := AlgHom.congr_fun he x
  have hv (i : Fin n) : ε (X (v i)) = X i := by rw [← rename_X, h]
  let m := Ideal.Quotient.mkₐ S I
  have hm : m.comp ((rename v).comp ε) = m := by
    refine algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    by_cases hj : j ∈ Set.range v
    · obtain ⟨i, rfl⟩ := hj
      rw [hv, rename_X]
    · exact (sub_eq_zero.mp (by
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, (ht j).mpr hj, rfl⟩) :
          m (X j) - m (rename v (ε (X j))) = 0)).symm
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (Ideal.span_le.mpr ?_)
  · have h₁ := AlgHom.congr_fun hm x
    have h₂ : ε x = 0 := RingHom.mem_ker.mp hx
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h₂, map_zero, map_zero] at h₁
    exact h₁.symm
  · rintro _ ⟨i, _, rfl⟩
    apply RingHom.mem_ker.mpr
    change ε (normal v ε i) = 0
    rw [normal, map_sub, h, sub_self]

private theorem normal_ring {F : Type} [CommRing F] (γ : DividedPowers (⊤ : Ideal F))
    (π : P[k] →+* F) (t : Finset (Fin k)) (ht : ∀ i, i ∈ t ↔ i ∉ Set.range v)
    {ι : Type} (p : ι → P[k])
    (hp : Ideal.span (Set.range p) = Ideal.span (normal v ε '' (t : Set _))) :
    dpRing γ π.range (π ∘ p) Set.univ =
      dpRing γ (π.comp (rename v).toRingHom).range (π ∘ normal v ε) t := by
  let B := (π.comp (rename v).toRingHom).range
  let T := dpRing γ B (π ∘ normal v ε) t
  have hb (x : P[n]) : π (rename v x) ∈ T := dp_base γ B _ _ ⟨x, rfl⟩
  have ha (x : P[k]) : π x ∈ T := by
    induction x using MvPolynomial.induction_on with
    | C c => simpa only [rename_C] using hb (C c)
    | add _ _ h₁ h₂ => rw [map_add]; exact T.add_mem h₁ h₂
    | mul_X x j h =>
      rw [map_mul]
      apply T.mul_mem h
      by_cases hj : j ∈ Set.range v
      · obtain ⟨i, rfl⟩ := hj
        rw [← rename_X]
        exact hb _
      · have h₁ : γ.dpow 1 (π (normal v ε j)) ∈ T :=
          dp_gen γ B (π ∘ normal v ε) t ((ht _).mpr hj) 1
        rw [γ.dpow_one Submodule.mem_top, normal, map_sub] at h₁
        exact (sub_add_cancel _ _ : π (X j) - π (rename v (ε (X j))) +
          π (rename v (ε (X j))) = π (X j)) ▸ T.add_mem h₁ (hb _)
  refine le_antisymm (dp_le γ _ _ _ T (by rintro _ ⟨x, rfl⟩; exact ha x) ?_)
    (dp_le γ B _ _ _ (by rintro _ ⟨x, rfl⟩; exact dp_base _ _ _ _ ⟨rename v x, rfl⟩) ?_)
  · intro i _ n
    apply dp_ideal γ (t : Set _) π T ha (normal v ε)
      (fun j hj ↦ dp_gen γ B (π ∘ normal v ε) t hj) (p i) _ n
    rw [← hp]
    exact Ideal.subset_span ⟨i, rfl⟩
  · intro i hi n
    refine dp_ideal γ Set.univ π _ (fun x ↦ dp_base γ π.range (π ∘ p) Set.univ ⟨x, rfl⟩) p
      (fun j hj ↦ dp_gen γ π.range (π ∘ p) Set.univ hj) (normal v ε i) ?_ n
    rw [Set.image_univ, hp]
    exact Ideal.subset_span ⟨i, hi, rfl⟩

end Coordinates

section Completion
variable {A M : Type} [CommRing A] [Algebra S A] [AddCommGroup M] [Module A M]
  [Module S M] [IsScalarTower S A M]

private theorem h_complete :
    IsAdicComplete (Ideal.span {h}) (AdicCompletion (hIdeal A) M) := by
  apply (IsAdicComplete.map_algebraMap_iff («S» := A)
    (Ideal.span {h}) (AdicCompletion (hIdeal A) M)).mp
  rw [Ideal.map_span, Set.image_singleton]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private theorem approximate (x : AdicCompletion (hIdeal A) M) :
    ∃ z : M, ∃ y, x = AdicCompletion.of (hIdeal A) M z + h • y := by
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (hIdeal A) M 1 x)
  have hI : (hIdeal A).FG := Submodule.fg_span_singleton _
  have hx : x - AdicCompletion.of (hIdeal A) M z ∈
      (hIdeal A) ^ 1 • (⊤ : Submodule A (AdicCompletion (hIdeal A) M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, hz, sub_self]
  rw [pow_one] at hx
  change _ ∈ (Ideal.span {algebraMap S A h} : Ideal A) •
    (⊤ : Submodule A (AdicCompletion (hIdeal A) M)) at hx
  rw [Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, _, hy⟩ := hx
  exact ⟨z, y, by rw [← IsScalarTower.algebraMap_smul A, hy, add_sub_cancel]⟩

private theorem h_regular [Module.Flat S A] (N : Submodule A (Localization (scalarDenoms A))) :
    IsSMulRegular (AdicCompletion (hIdeal A) N) h := by
  let L := Localization (scalarDenoms A)
  have hh : h ≠ 0 := by simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hr : IsSMulRegular L h := Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hh)
  have hs : IsSMulRegular N (algebraMap S A h) := by
    intro x y he
    have he' : algebraMap S A h • x = algebraMap S A h • y := he
    rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul] at he'
    exact Subtype.ext (hr (congrArg (fun z : N ↦ z.val) he'))
  intro x y he
  apply hs.adicCompletion
  change algebraMap S A h • x = algebraMap S A h • y
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  exact he

end Completion

section Factor
open MvPolynomial
variable {n k : ℕ}
local notation "T" => (P[k] ⧸ hIdeal P[k])
local notation "F" => (T ⊗[ℤ] ℚ)
local notation "U" => AdicCompletion (hIdeal P[n]) P[n]

private def toFibre (k : ℕ) : P[k] →+* ((P[k] ⧸ hIdeal P[k]) ⊗[ℤ] ℚ) :=
  (algebraMap (P[k] ⧸ hIdeal P[k]) _).comp (Ideal.Quotient.mk _)

private theorem toFibre_h : toFibre k (C h) = 0 := by
  have he : Ideal.Quotient.mk (hIdeal P[k]) (C h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [toFibre, RingHom.comp_apply, he, map_zero]

private theorem toFibre_dvd (ε : P[k] →ₐ[S] P[n]) (p : P[k]) (hp : toFibre k p = 0) :
    C h ∣ ε p := by
  let σ := (Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1)
  let b := ε p
  let R := MvPolynomial (Fin n) ℚ
  let f : P[k] →+* R := (MvPolynomial.map σ).comp ε.toRingHom
  have hσ : σ h = 0 := by
    simp only [σ, RingHom.comp_apply, Polynomial.coe_evalRingHom, h,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  have hf : f (C h) = 0 := by
    change MvPolynomial.map σ (ε (C h)) = 0
    rw [algHom_C, algebraMap_eq, map_C, hσ, C_0]
  let g := Ideal.Quotient.lift (hIdeal P[k]) f (by
    change hIdeal P[k] ≤ RingHom.ker f
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr hf)
  let u : F →+* R := (Algebra.TensorProduct.lift g.toIntAlgHom (algebraMap ℚ R).toIntAlgHom
    (fun _ _ ↦ Commute.all _ _)).toRingHom
  have hb : MvPolynomial.map σ b = 0 := by
    have hu : u (toFibre k p) = f p * (algebraMap ℚ R) 1 := rfl
    rw [hp, map_zero, map_one, mul_one] at hu
    exact hu.symm
  have hc (m : Fin n →₀ ℕ) : h ∣ b.coeff m := by
    have hm := congrArg (fun z : R ↦ z.coeff m) hb
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, σ,
      RingHom.comp_apply] at hm
    have he : b.coeff m ∈ RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) :=
      RingHom.mem_ker.mpr (Int.cast_eq_zero.mp hm)
    simpa only [Polynomial.ker_evalRingHom, map_one, h, Ideal.mem_span_singleton] using he
  change C h ∣ b
  rw [b.as_sum]
  apply Finset.dvd_sum
  intro m _
  obtain ⟨r, hr⟩ := hc m
  exact ⟨monomial m r, by rw [hr, C_mul_monomial]⟩

private theorem factor_kernel {V : Type} [AddCommGroup V] [Module S V]
    (ρ : V →+ F) (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y) (L : U →ₗ[S] V)
    (v : Fin n ↪o Fin k) (ε : P[k] →ₐ[S] P[n])
    (he : ε.comp (rename v) = AlgHom.id S _)
    (hL : ∀ p, ρ (L (AdicCompletion.of (hIdeal P[n]) _ p)) = toFibre k (rename v p))
    (x : U) (hx : ρ (L x) = 0) : ∃ y, x = h • y := by
  obtain ⟨p, y, rfl⟩ := approximate x
  rw [map_add, map_smul, map_add, (ker _).mpr ⟨L y, rfl⟩, add_zero, hL] at hx
  have hd := toFibre_dvd ε _ hx
  rw [show ε (rename v p) = p from AlgHom.congr_fun he p] at hd
  obtain ⟨q, rfl⟩ := hd
  refine ⟨AdicCompletion.of _ _ q + y, ?_⟩
  rw [smul_add, ← IsScalarTower.algebraMap_smul P[n] h (AdicCompletion.of _ _ q),
    ← map_smul, smul_eq_mul, algebraMap_eq]

end Factor

section GraphFibre
attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem gamma_eq {T : Type} [CommRing T]
    (γ : DividedPowers (⊤ : Ideal (T ⊗[ℤ] ℚ))) (n : ℕ) (x : T ⊗[ℤ] ℚ) :
    rationalGamma n x = γ.dpow n x := by
  rw [DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul _ γ Submodule.mem_top,
    Ring.inverse_eq_inv', Algebra.smul_def, mul_comm]
  rfl

private theorem fibre_range {k : ℕ} :
    (algebraMap (P[k] ⧸ hIdeal P[k]) ((P[k] ⧸ hIdeal P[k]) ⊗[ℤ] ℚ)).range =
    (toFibre k).range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩

variable {d e n : ℕ} (a : Fin e → P[d])
local notation "A" => P[d+e]
local notation "T" => (A ⧸ hIdeal A)
local notation "F" => (T ⊗[ℤ] ℚ)
local notation "H" => AdicCompletion (hIdeal A) (span a)
local notation "π" => toFibre (d+e)
local notation "inc" => AdicCompletion.of (hIdeal A) (span a)

private theorem graph_fibre (γ : DividedPowers (⊤ : Ideal F)) :
    ∃ ρ : H →+ F, (∀ x, ρ x = 0 ↔ ∃ y, x = h • y) ∧
      (∀ b : A, ∀ x, ρ (b • x) = π b * ρ x) ∧
      (∀ p, ρ (inc (polynomial a p)) = π p) ∧
      ∀ x, x ∈ Set.range ρ ↔ x ∈ dpRing γ (π).range (π ∘ equation a) Set.univ := by
  obtain ⟨ρ, hsm, hk, hr, hb⟩ := special_fibre a
  have sm (b : A) (x : H) : ρ (b • x) = π b * ρ x := by
    rw [hsm, Algebra.smul_def]
    rfl
  refine ⟨ρ, fun x ↦ ?_, sm, fun p ↦ ?_, fun x ↦ ?_⟩
  · rw [hk]
    exact exists_congr fun _ ↦ by rw [IsScalarTower.algebraMap_smul]
  · have hp : polynomial a p = p • basisVector a (fun _ ↦ 0) := by
      apply Subtype.ext
      simp only [polynomial, Submodule.coe_smul, basisVector, mixed, symbol,
        Presentation.power_zero, Finset.prod_const_one, Algebra.smul_def, mul_one]
    rw [hp, map_smul, sm, hb]
    simp only [gamma_eq γ, γ.dpow_zero Submodule.mem_top, Finset.prod_const_one, mul_one]
  · rw [hr]
    simp only [gamma_eq γ]
    rw [← fibre_range]
    exact mixed_ring γ («A» := T) (π ∘ equation a) x


private theorem jackson_variable {k : ℕ} (i j : Fin k) :
    jacksonPolynomial i (MvPolynomial.X j) = if j = i then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, ← pow_one (MvPolynomial.X i : P[k]), jacksonPolynomial_X_pow]
    simp only [qInt_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
      map_one, mul_one]
  · have hm (m : Fin k →₀ ℕ) (b : S) : jacksonPolynomial i (MvPolynomial.monomial m b) =
        qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) b :=
      Finsupp.lsum_single S (fun d : Fin k →₀ ℕ =>
        qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m b
    rw [ite_eq_right hj, MvPolynomial.X, hm, Finsupp.single_eq_of_ne' hj, qInt_eq_sum,
      Finset.range_zero, Finset.sum_empty, zero_smul]

private theorem normal_derivative
    (ρ : H →+ F) (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (sm : ∀ b : A, ∀ x, ρ (b • x) = π b * ρ x)
    (v : Fin n ↪o Fin (d+e)) (ε : A →ₐ[S] P[n]) (i : Fin (d+e))
    (hrename : ∀ p : P[n], jacksonPolynomial i (MvPolynomial.rename v p) = 0)
    (D : H →ₗ[S] H)
    (hD : ∀ (p : A) (z : span a), D (p • inc z) =
      jacksonPolynomial i p • inc z + jacksonShift i p • D (inc z))
    (δ : F →+ F) (hδ : ∀ x, δ (ρ x) = ρ (D x))
    (j : Fin (d+e)) (z : F) (hz : z ∈ Set.range ρ) :
    δ (π (normal v ε j) * z) =
      (if j = i then (1 : F) else 0)*z + π (normal v ε j) * δ z := by
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨u, y, rfl⟩ := approximate x
  rw [map_add, (hk _).mpr ⟨y, rfl⟩, add_zero, ← sm, hδ, hD, map_add, sm, sm, hδ]
  have hs (p : A) : π (jacksonShift i p) = π p := by
    have he := congrArg π (jacksonPolynomial_difference i p)
    rw [map_mul, map_mul, toFibre_h, zero_mul, zero_mul, map_sub] at he
    exact sub_eq_zero.mp he.symm
  have hn : jacksonPolynomial i (normal v ε j) = if j = i then 1 else 0 := by
    rw [normal, map_sub, hrename, sub_zero, jackson_variable]
  rw [hs, hn, apply_ite π, map_one, map_zero]

local notation "U" => AdicCompletion (hIdeal P[n]) P[n]

/-- Paper: Complete Proposition A.3.2.2, p. 468. In the special fibre use the equations
`Xⱼ - v(ε(Xⱼ))` for the coordinates outside the chosen block. Their divided powers
give the same integral fibre since these equations generate the same graph ideal.
The contraction integrates one normal derivative at a time. -/
public theorem quasiIso_block (v : Fin n ↪o Fin (d+e)) (ε : A →ₐ[S] P[n])
    (he : ε.comp (MvPolynomial.rename v) = AlgHom.id S _)
    (hker : RingHom.ker ε.toRingHom = RingHom.ker (augment a).toRingHom)
    (D : Fin (d+e) → H →ₗ[S] H) (comm : ∀ i j, Function.Commute (D i) (D j))
    (hD : ∀ i (p : A) (z : span a), D i (p • inc z) =
      jacksonPolynomial i p • inc z + jacksonShift i p • D i (inc z))
    (hrename : ∀ i ∉ Set.range v, ∀ p : P[n],
      jacksonPolynomial i (MvPolynomial.rename v p) = 0)
    (L : U →ₗ[S] H) (hL : ∀ p, L (algebraMap P[n] U p) =
      inc (polynomial a (MvPolynomial.rename v p)))
    (hoff : ∀ i ∉ Set.range v, (D i).comp L = 0)
    {C : CochainComplex (ModuleCat.{0} S) ℕ} (f : C ⟶ jacksonComplex D comm)
    (src : ∀ r, C.X r ≃ ((Fin r ↪o Fin n) → U))
    (on : ∀ r x (J : Fin r ↪o Fin n), f.f r x (J.trans v) = L (src r x J))
    (off : ∀ r x (I : Fin r ↪o Fin (d+e)),
      (¬ ∃ J : Fin r ↪o Fin n, I = J.trans v) → f.f r x I = 0) : QuasiIso f := by
  let t := Finset.univ.filter (fun i ↦ i ∉ Set.range v)
  have ht (i : Fin (d+e)) : i ∈ t ↔ i ∉ Set.range v := Finset.mem_filter.trans
    (and_iff_right (Finset.mem_univ _))
  let γ := DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal F)
  obtain ⟨ρ, hk, sm, hp, hr⟩ := graph_fibre a γ
  let B := ((π).comp (MvPolynomial.rename v).toRingHom).range
  let g := π ∘ normal v ε
  have hgen : Ideal.span (Set.range (equation a)) = Ideal.span (normal v ε '' (t : Set _)) :=
    (ker_augment a).symm.trans (hker.symm.trans (normal_span v ε he t ht))
  have hR (x : F) : x ∈ Set.range ρ ↔ x ∈ dpRing γ B g t := by
    rw [hr, normal_ring v ε γ π t ht _ hgen]
  have hpoly (p : P[n]) : ρ (L (algebraMap P[n] U p)) = π (MvPolynomial.rename v p) := by
    rw [hL, hp]
  have hzero (x : U) (i : Fin (d+e)) (hi : i ∈ t) : D i (L x) = 0 :=
    LinearMap.congr_fun (hoff _ ((ht _).mp hi)) x
  have test := fibre_test γ B g t ρ hR D (by
    intro i hi
    obtain ⟨δ, hδ⟩ := reduced_operator ρ hk (D i)
    refine ⟨δ, hδ, ?_, fun j _ ↦ normal_derivative a ρ hk sm v ε i
      (hrename i ((ht i).mp hi)) (D i) (hD i) δ hδ j⟩
    rintro _ ⟨p, rfl⟩
    change δ (π (MvPolynomial.rename v p)) = 0
    rw [← hpoly, hδ, hzero _ i hi, map_zero])
  have : IsAdicComplete (Ideal.span {h}) U := h_complete
  have : IsAdicComplete (Ideal.span {h}) H := h_complete
  refine Contraction.quasiIso D comm (h_regular (span a)) ρ hk v t ht L hzero
    (factor_kernel ρ hk L v ε he ?_) ?_ test.2 f src on off
  · intro p
    rw [show AdicCompletion.of (hIdeal P[n]) P[n] p = algebraMap P[n] U p by
      rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]]
    exact hpoly p
  · intro x hx
    obtain ⟨p, he⟩ := test.1 x hx
    exact ⟨algebraMap P[n] U p, (hpoly p).trans he⟩

end GraphFibre
end Masullo.ADI.Graph
