module

public import Masullo.PartIV.Chapter1.FamilyTestRing
public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Basic
public import TauCeti.RingTheory.Valuation.Continuous.Basic
import Masullo.PartIV.Chapter1.FamilyTest_Imports

/-! Complete, Part IV, Chapter 1, Section IV.1.3.1 (pp. 383–384):
"Specializing to the order in the parameter — An analytic test for a family".

This module and its public imports formalize:
1. The normalized spectral norm `‖b‖_i = sup_x ρ^{v_x(b) / v_x(u_i)}` (eq. (IV.1.3.1.1) /
   `iv:normalize`, p. 383) realized via `RankOneSpectrum S u ρ`, its ultrametric and scaling
   properties (`‖u_i * b‖_i = ρ * ‖b‖_i`), and topological equivalence with `S`.
2. Countably infinite admissible families `AdmissibleFamily M ρ` of uniform complete Tate rings
   mapping to the tower `X` with `h_1 = u_i` a topologically nilpotent unit, satisfying
   conditions (a) and (b) (p. 383), together with subfamilies, cofinite tails, and maps of
   families `FamilyHom`.
3. The bounded product `P = ∏^{bd}_i A_i`, the vanishing ideal `I = {(b_i) ∈ P : ‖b_i‖_i → 0}`,
   the isometric embedding `H((h)) ↪ P / I` (`h ↦ ū`), and the pullback ring
   `R = P ×_{P/I} H((h))` (eq. (IV.1.3.1.2) / `iv:family`, pp. 383–384) as a complete uniform
   Tate test over `(B, B)` mapping to `X` and recovering the horizontal point `T` modulo `I`.
4. Lemma IV.1.3.1.1 (`iv:tail`, p. 384): extension of sections of a finite étale cover over `R`
   from `R / I = H((h))` to all but finitely many members, uniqueness up to discarding finitely
   many more, compatibility with subfamilies and maps of families, and representability of the
   finite étale scheme of isomorphisms between two finite étale `R`-algebras.
5. Admissibility / sheaf property of `R` (p. 384) for fixed-place families and
   varying-residue-characteristic families: least-order unit criterion and rational-cover tail
   containment.
6. Sanity checks and joint witness statements. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.3.1 (part 3): Lemma IV.1.3.1.1 (`iv:tail`) and admissibility/sheafiness of `R` (p. 384) -/

section TailExtensionAndSheafiness

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

section TailComparison

private theorem family_eq_of_member_eq {A B : AdmissibleFamily M ρ}
    (h : A.member = B.member) : A = B := by
  cases A
  cases B
  rw [AdmissibleFamily.mk.injEq]
  exact h

private def restrictFamily (A B : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite)
    (h : ∀ i, (A.subfamily σ hσ).member i = B.member i) :
    FamilyTestRing A →+* FamilyTestRing B :=
  (RingEquiv.cast (R := fun C : AdmissibleFamily M ρ ↦ FamilyTestRing C)
    (family_eq_of_member_eq (funext h))).toRingHom.comp
    (subfamilyRingHom A σ hσ)

private theorem restrictFamily_proj (A B : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite)
    (h : ∀ i, (A.subfamily σ hσ).member i = B.member i) (f : FamilyTestRing A) (i : ℕ) :
    HEq ((familyTestProj B i).toRingHom (restrictFamily A B σ hσ h f))
      ((familyTestProj A (σ i)).toRingHom f) := by
  unfold restrictFamily
  generalize family_eq_of_member_eq (funext h) = H₀
  subst B
  exact heq_of_eq ((subfamilyRingHom_spec A σ hσ).1 f i)

private theorem restrictFamily_boundary (A B : AdmissibleFamily M ρ) (σ : ℕ → ℕ)
    (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite)
    (h : ∀ i, (A.subfamily σ hσ).member i = B.member i) (f : FamilyTestRing A) :
    (familyTestToHorizontal B).toRingHom (restrictFamily A B σ hσ h f) =
      (familyTestToHorizontal A).toRingHom f := by
  unfold restrictFamily
  generalize family_eq_of_member_eq (funext h) = H₀
  subst B
  exact RingHom.congr_fun (subfamilyRingHom_spec A σ hσ).2 f

private theorem family_ring_ext (A : AdmissibleFamily M ρ) {x y : FamilyTestRing A}
    (h : ∀ i, (familyTestProj A i).toRingHom x = (familyTestProj A i).toRingHom y) : x = y :=
  Subtype.ext (Subtype.ext (funext h))

private theorem tail_tendsto (N : ℕ) :
    Filter.Tendsto (fun i : ℕ ↦ i + N) Filter.cofinite Filter.cofinite :=
  Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat N

private theorem tail_proj (A : AdmissibleFamily M ρ) (N : ℕ) (f : FamilyTestRing A) (i : ℕ) :
    (familyTestProj (A.tail N) i).toRingHom (tailRingHom A N f) =
      (familyTestProj A (i + N)).toRingHom f :=
  (subfamilyRingHom_spec A (fun i ↦ i + N) (tail_tendsto N)).1 f i

private theorem tail_boundary (A : AdmissibleFamily M ρ) (N : ℕ) (f : FamilyTestRing A) :
    (familyTestToHorizontal (A.tail N)).toRingHom (tailRingHom A N f) =
      (familyTestToHorizontal A).toRingHom f :=
  RingHom.congr_fun (subfamilyRingHom_spec A (fun i ↦ i + N) (tail_tendsto N)).2 f

private theorem tail_proj_heq (A : AdmissibleFamily M ρ) (j K : ℕ) (hj : j ≤ K)
    (f : FamilyTestRing A) (i : ℕ) :
    HEq ((familyTestProj (A.tail j) (i + (K - j))).toRingHom (tailRingHom A j f))
      ((familyTestProj A (i + K)).toRingHom f) := by
  rw [tail_proj]
  exact congr_arg_heq (fun n ↦ (familyTestProj A n).toRingHom f) (by omega)

private theorem tail_member_eq (A : AdmissibleFamily M ρ) {j K : ℕ} (hj : j ≤ K) (i : ℕ) :
    ((A.tail j).subfamily (fun n ↦ n + (K - j)) (tail_tendsto _)).member i = (A.tail K).member i :=
  congrArg A.member (by omega : i + (K - j) + j = i + K)

private def restrictTail (A : AdmissibleFamily M ρ) {j K : ℕ} (hj : j ≤ K) :
    FamilyTestRing (A.tail j) →+* FamilyTestRing (A.tail K) :=
  restrictFamily (A.tail j) (A.tail K) _ _ (tail_member_eq A hj)

private theorem restrictTail_proj (A : AdmissibleFamily M ρ) {j K : ℕ} (hj : j ≤ K)
    (x : FamilyTestRing (A.tail j)) (i : ℕ) :
    HEq ((familyTestProj (A.tail K) i).toRingHom (restrictTail A hj x))
      ((familyTestProj (A.tail j) (i + (K - j))).toRingHom x) :=
  restrictFamily_proj _ _ _ _ (tail_member_eq A hj) x i

private theorem restrictTail_boundary (A : AdmissibleFamily M ρ) {j K : ℕ} (hj : j ≤ K)
    (x : FamilyTestRing (A.tail j)) :
    (familyTestToHorizontal (A.tail K)).toRingHom (restrictTail A hj x) =
      (familyTestToHorizontal (A.tail j)).toRingHom x :=
  restrictFamily_boundary _ _ _ _ (tail_member_eq A hj) x

private theorem restrictTail_tail (A : AdmissibleFamily M ρ) {j K : ℕ} (hj : j ≤ K)
    (x : FamilyTestRing A) : restrictTail A hj (tailRingHom A j x) = tailRingHom A K x := by
  apply family_ring_ext (A.tail K)
  intro i
  have hp := (restrictTail_proj A hj (tailRingHom A j x) i).trans (tail_proj_heq A j K hj x i)
  exact eq_of_heq (hp.trans (heq_of_eq (tail_proj A K x i)).symm)

/-- An idempotent of zero boundary value has zero projection at every sufficiently late member. -/
private theorem family_idempotent_eventually_zero (A : AdmissibleFamily M ρ)
    (x : FamilyTestRing A) (hx : IsIdempotentElem x)
    (hzero : (familyTestToHorizontal A).toRingHom x = 0) :
    ∀ᶠ i in Filter.cofinite, (familyTestProj A i).toRingHom x = 0 := by
  have hlim : Filter.Tendsto (fun i ↦ A.memberNorm i (x.val.val i)) Filter.cofinite (nhds 0) :=
    ((familyTestToHorizontal_spec A).2.2 x).mp hzero
  filter_upwards [hlim.eventually_lt_const zero_lt_one] with i hi
  let S := (A.member i).test
  let v := (A.member i).pt.coord 1
  let a := (familyTestProj A i).toRingHom x
  have hnorm := normalizedSpectralNorm_spec S v (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  apply (hnorm.2.2.2.2.2.2.1 a).mp
  have hval (p : RankOneSpectrum S v ρ) : p.seminorm a = 0 := by
    have hp : p.seminorm a ≤ A.memberNorm i a := le_csSup (hnorm.1 a) ⟨p, rfl⟩
    have he := (hx.map (familyTestProj A i).toRingHom).map p.seminorm
    have hs : p.seminorm a * p.seminorm a = p.seminorm a := he.eq
    rcases mul_eq_zero.mp (show p.seminorm a * (p.seminorm a - 1) = 0 by linarith) with hz | hz
    · exact hz
    · exact (not_lt_of_ge (le_trans (by linarith : 1 ≤ p.seminorm a) hp) hi).elim
  refine le_antisymm ?_ (hnorm.2.1 a)
  by_cases h : Nonempty (RankOneSpectrum S v ρ)
  · obtain ⟨p⟩ := h
    exact csSup_le ⟨_, ⟨p, rfl⟩⟩ (fun _ ⟨q, hq⟩ ↦ hq ▸ (hval q).le)
  · have hr : Set.range (fun p : RankOneSpectrum S v ρ ↦ p.seminorm a) = ∅ := by
      ext y
      exact ⟨fun ⟨p, _⟩ ↦ (h ⟨p⟩).elim, False.elim⟩
    exact (congrArg sSup hr).trans Real.sSup_empty |>.le

/-- The diagonal of an étale algebra detects disagreement by an idempotent in the boundary kernel. -/
private theorem family_maps_eventually_agree {R E : Type u} [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] (A : AdmissibleFamily M ρ)
    (base : R →+* FamilyTestRing A) (s t : E →+* FamilyTestRing A)
    (hs : ∀ r, s (algebraMap R E r) = base r) (ht : ∀ r, t (algebraMap R E r) = base r)
    (h : ∀ e, (familyTestToHorizontal A).toRingHom (s e) =
      (familyTestToHorizontal A).toRingHom (t e)) :
    ∀ᶠ i in Filter.cofinite, ∀ e,
      (familyTestProj A i).toRingHom (s e) = (familyTestProj A i).toRingHom (t e) := by
  let : Algebra R (FamilyTestRing A) := base.toAlgebra
  let s' : E →ₐ[R] FamilyTestRing A := { s with commutes' := hs }
  let t' : E →ₐ[R] FamilyTestRing A := { t with commutes' := ht }
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  let : Algebra R (HorizontalField H) := (π.comp base).toAlgebra
  let π' : FamilyTestRing A →ₐ[R] HorizontalField H := { π with commutes' := fun _ ↦ rfl }
  let d := Algebra.FormallyUnramified.equalizerIdempotent s' t'
  have heq : π'.comp s' = π'.comp t' := AlgHom.ext h
  have hd : π d = 1 := by
    change π' d = 1
    rw [Algebra.FormallyUnramified.map_equalizerIdempotent, heq,
      Algebra.FormallyUnramified.equalizerIdempotent_self]
  have hz : π (1 - d) = 0 := by rw [map_sub, map_one, hd, sub_self]
  filter_upwards [family_idempotent_eventually_zero A (1 - d)
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent s' t').one_sub hz] with i hi
  intro e
  let p : FamilyTestRing A →+* (A.member i).test.carrier := (familyTestProj A i).toRingHom
  have hp : p d = 1 := by
    have hm := p.map_sub 1 d
    rw [p.map_one] at hm
    exact (sub_eq_zero.mp (hm.symm.trans hi)).symm
  have hm : p (s e * d) = p (t e * d) := congrArg p
    (Algebra.FormallyUnramified.apply_mul_equalizerIdempotent s' t' e)
  rw [p.map_mul, p.map_mul, hp, mul_one, mul_one] at hm
  exact hm

end TailComparison

/-- Paper: Complete Lemma IV.1.3.1.1 (`iv:tail`), part 2 (uniqueness), p. 384. Any two tail
extensions of the same section `s₀` over `R / I = H((h))` coincide after discarding finitely many
more indices. -/
theorem tail_section_unique (Fam : AdmissibleFamily M ρ)
    (E : Type u) [CommRing E] [Algebra (FamilyTestRing Fam) E]
    [Module.Finite (FamilyTestRing Fam) E] [Algebra.Etale (FamilyTestRing Fam) E]
    (N₁ N₂ : ℕ)
    (s₁ : @AlgHom (FamilyTestRing Fam) E (FamilyTestRing (Fam.tail N₁)) _ _ _ _
        (tailRingHom Fam N₁).toAlgebra)
    (s₂ : @AlgHom (FamilyTestRing Fam) E (FamilyTestRing (Fam.tail N₂)) _ _ _ _
        (tailRingHom Fam N₂).toAlgebra)
    (hagree : ∀ e : E,
      (familyTestToHorizontal (Fam.tail N₁)).toRingHom (s₁.toFun e) =
        (familyTestToHorizontal (Fam.tail N₂)).toRingHom (s₂.toFun e)) :
    ∃ (N : ℕ) (h₁ : N₁ ≤ N) (h₂ : N₂ ≤ N),
      ∀ (i : ℕ) (e : E),
        (familyTestProj (Fam.tail N₁) (i + (N - N₁))).toRingHom (s₁.toFun e) =
          cast (by
            have hidx : i + (N - N₁) + N₁ = i + (N - N₂) + N₂ := by omega
            dsimp only [AdmissibleFamily.tail, AdmissibleFamily.subfamily]
            rw [hidx])
            ((familyTestProj (Fam.tail N₂) (i + (N - N₂))).toRingHom (s₂.toFun e)) := by
  let K := max N₁ N₂
  let B := Fam.tail K
  let : Algebra (FamilyTestRing Fam) (FamilyTestRing (Fam.tail N₁)) :=
    (tailRingHom Fam N₁).toAlgebra
  let : Algebra (FamilyTestRing Fam) (FamilyTestRing (Fam.tail N₂)) :=
    (tailRingHom Fam N₂).toAlgebra
  have h₁ : N₁ ≤ K := le_max_left ..
  have h₂ : N₂ ≤ K := le_max_right ..
  let r₁ := restrictTail Fam h₁
  let r₂ := restrictTail Fam h₂
  have hevent := family_maps_eventually_agree B (tailRingHom Fam K)
    (r₁.comp s₁.toRingHom) (r₂.comp s₂.toRingHom)
    (fun f ↦ (congrArg r₁ (s₁.commutes f)).trans (restrictTail_tail Fam h₁ f))
    (fun f ↦ (congrArg r₂ (s₂.commutes f)).trans (restrictTail_tail Fam h₂ f)) (fun e ↦
      (restrictTail_boundary Fam h₁ _).trans ((hagree e).trans (restrictTail_boundary Fam h₂ _).symm))
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hevent
  obtain ⟨L, hL⟩ := hevent
  refine ⟨L + K, by omega, by omega, fun i e ↦ eq_of_heq ?_⟩
  have hidx (j : ℕ) (hj : j ≤ K) : i + (L + K - j) = (i + L) + (K - j) := by omega
  have hresult := (restrictTail_proj Fam h₁ (s₁.toFun e) (i + L)).symm.trans
    ((heq_of_eq (hL (i + L) (by omega) e)).trans (restrictTail_proj Fam h₂ (s₂.toFun e) (i + L)))
  have hshift (j : ℕ) (hj : j ≤ K) (x : FamilyTestRing (Fam.tail j)) :=
    congr_arg_heq (fun k ↦ (familyTestProj (Fam.tail j) k).toRingHom x) (hidx j hj)
  exact (hshift N₁ h₁ _).trans (hresult.trans
    ((hshift N₂ h₂ _).symm.trans (cast_heq _ _).symm))

/-- Paper: Complete Lemma IV.1.3.1.1 (`iv:tail`), part 3 (subfamily compatibility), p. 384.
The tail sections are compatible with restriction to any subfamily `σ : ℕ → ℕ` tending to
infinity: after discarding finitely many indices, restricting an extension on `Fam` along `σ`
agrees with any extension on `Fam.subfamily σ`. -/
theorem tail_section_subfamily_compat (Fam : AdmissibleFamily M ρ)
    (σ : ℕ → ℕ) (hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite)
    (E : Type u) [CommRing E] [Algebra (FamilyTestRing Fam) E]
    [Module.Finite (FamilyTestRing Fam) E] [Algebra.Etale (FamilyTestRing Fam) E]
    (N₁ N₂ : ℕ)
    (s₁ : @AlgHom (FamilyTestRing Fam) E (FamilyTestRing (Fam.tail N₁)) _ _ _ _
        (tailRingHom Fam N₁).toAlgebra)
    (s₂ : @AlgHom (FamilyTestRing Fam) E (FamilyTestRing ((Fam.subfamily σ hσ).tail N₂)) _ _ _ _
        ((tailRingHom (Fam.subfamily σ hσ) N₂).comp (subfamilyRingHom Fam σ hσ)).toAlgebra)
    (hagree : ∀ e : E,
      (familyTestToHorizontal (Fam.tail N₁)).toRingHom (s₁.toFun e) =
        (familyTestToHorizontal ((Fam.subfamily σ hσ).tail N₂)).toRingHom (s₂.toFun e)) :
    ∃ (N : ℕ) (h₂ : N₂ ≤ N) (hσN : ∀ j ≥ N, N₁ ≤ σ j),
      ∀ (i : ℕ) (hi : N ≤ i) (e : E),
        (familyTestProj (Fam.tail N₁) (σ i - N₁)).toRingHom (s₁.toFun e) =
          cast (by
            have h1 : σ i - N₁ + N₁ = σ i := Nat.sub_add_cancel (hσN i hi)
            have h2 : i - N₂ + N₂ = i := Nat.sub_add_cancel (le_trans h₂ hi)
            dsimp only [AdmissibleFamily.tail, AdmissibleFamily.subfamily]
            rw [h1, h2])
            ((familyTestProj ((Fam.subfamily σ hσ).tail N₂) (i - N₂)).toRingHom (s₂.toFun e)) := by
  let A := Fam.subfamily σ hσ
  have hσ' : Filter.Tendsto σ Filter.atTop Filter.atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hσ
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hσ'.eventually (Filter.eventually_ge_atTop N₁))
  let K := max K₀ N₂
  let B := A.tail K
  have hK : N₂ ≤ K := le_max_right ..
  have hσK (i : ℕ) : N₁ ≤ σ (i + K) := hK₀ _ (by omega)
  let τ₁ := fun i : ℕ ↦ σ (i + K) - N₁
  have ht₁ : Filter.Tendsto τ₁ Filter.cofinite Filter.cofinite := by
    rw [Nat.cofinite_eq_atTop, Filter.tendsto_atTop]
    intro n
    filter_upwards [(hσ'.comp (Filter.tendsto_add_atTop_nat K)).eventually
      (Filter.eventually_ge_atTop (n + N₁))] with i hi
    exact Nat.le_sub_of_add_le hi
  have hm₁ (i : ℕ) : ((Fam.tail N₁).subfamily τ₁ ht₁).member i = B.member i :=
    congrArg Fam.member (Nat.sub_add_cancel (hσK i))
  let r₁ := restrictFamily (Fam.tail N₁) B τ₁ ht₁ hm₁
  let r₂ := restrictTail A hK
  let base := (tailRingHom A K).comp (subfamilyRingHom Fam σ hσ)
  let : Algebra (FamilyTestRing Fam) (FamilyTestRing (Fam.tail N₁)) :=
    (tailRingHom Fam N₁).toAlgebra
  let : Algebra (FamilyTestRing Fam) (FamilyTestRing (A.tail N₂)) :=
    ((tailRingHom A N₂).comp (subfamilyRingHom Fam σ hσ)).toAlgebra
  have hb₁ (f : FamilyTestRing Fam) : r₁ (tailRingHom Fam N₁ f) = base f := by
    apply family_ring_ext B
    intro i
    apply eq_of_heq
    refine (restrictFamily_proj (Fam.tail N₁) B τ₁ ht₁ hm₁ _ i).trans ?_
    dsimp only [base, RingHom.comp_apply]
    rw [tail_proj, tail_proj, (subfamilyRingHom_spec Fam σ hσ).1]
    exact congr_arg_heq (fun k ↦ (familyTestProj Fam k).toRingHom f) (Nat.sub_add_cancel (hσK i))
  have hb₂ (f : FamilyTestRing Fam) :
      r₂ (tailRingHom A N₂ (subfamilyRingHom Fam σ hσ f)) = base f :=
    restrictTail_tail A hK _
  have hevent := family_maps_eventually_agree B base (r₁.comp s₁.toRingHom) (r₂.comp s₂.toRingHom)
    (fun f ↦ (congrArg r₁ (s₁.commutes f)).trans (hb₁ f))
    (fun f ↦ (congrArg r₂ (s₂.commutes f)).trans (hb₂ f)) (fun e ↦
      (restrictFamily_boundary _ _ _ _ hm₁ _).trans
        ((hagree e).trans (restrictTail_boundary A hK _).symm))
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hevent
  obtain ⟨L, hL⟩ := hevent
  refine ⟨L + K, by omega, fun i hi ↦ hK₀ i (by omega), fun i hi e ↦ eq_of_heq ?_⟩
  have hidx : i - K + K = i := by omega
  have hleft : σ i - N₁ = τ₁ (i - K) := by dsimp only [τ₁]; rw [hidx]
  have hright : i - K + (K - N₂) = i - N₂ := by omega
  exact (congr_arg_heq (fun k ↦ (familyTestProj (Fam.tail N₁) k).toRingHom (s₁.toFun e)) hleft).trans
    ((restrictFamily_proj _ _ _ _ hm₁ (s₁.toFun e) (i - K)).symm.trans
      ((heq_of_eq (hL (i - K) (by omega) e)).trans
        ((restrictTail_proj A hK (s₂.toFun e) (i - K)).trans
          ((congr_arg_heq (fun k ↦ (familyTestProj (A.tail N₂) k).toRingHom (s₂.toFun e)) hright).trans
            (cast_heq _ _).symm))))

section TailMap

private theorem tail_surjective (A : AdmissibleFamily M ρ) (N : ℕ) :
    Function.Surjective (tailRingHom A N) := by
  intro y
  have hsurj : Function.Surjective
      ((familyTestToHorizontal A).toRingHom : FamilyTestRing A →+* HorizontalField H) :=
    (familyTestToHorizontal_spec A).2.1
  obtain ⟨x, hx⟩ := hsurj ((familyTestToHorizontal (A.tail N)).toRingHom y)
  let v (i : ℕ) : (A.member i).test.carrier :=
    if hi : N ≤ i then
      cast (congrArg (fun n ↦ (A.member n).test.carrier) (Nat.sub_add_cancel hi)) (y.val.val (i - N))
    else x.val.val i
  have hv (i : ℕ) (hi : N ≤ i) : HEq (v i) (y.val.val (i - N)) := by
    dsimp only [v]
    rw [dite_eq_left hi]
    exact cast_heq ..
  have hv' (i : ℕ) : v (i + N) = y.val.val i := by
    apply eq_of_heq
    exact (hv (i + N) (by omega)).trans (congr_arg_heq y.val.val (Nat.add_sub_cancel i N))
  have hbounded : ∃ C : ℝ, ∀ i : ℕ, A.memberNorm i (v i) ≤ C := by
    obtain ⟨Cx, hx⟩ := x.val.property
    obtain ⟨Cy, hy⟩ := y.val.property
    refine ⟨max Cx Cy, fun i ↦ ?_⟩
    by_cases hi : N ≤ i
    · have hn := (hy (i - N)).trans (le_max_right Cx Cy)
      have he := Nat.sub_add_cancel hi
      rw [← he] at ⊢
      -- Use the tail indexing identity to compare the same member norm.
      rw [hv']
      exact hn
    · exact (by simpa only [v, dite_eq_right hi] using hx i : A.memberNorm i (v i) ≤ Cx).trans
        (le_max_left _ _)
  let p : BoundedProduct A := ⟨v, hbounded⟩
  have hyzero : (y - tailRingHom A N x).val ∈ vanishingIdeal (A.tail N) := by
    apply ((familyTestToHorizontal_spec (A.tail N)).2.2 _).mp
    let π : FamilyTestRing (A.tail N) →+* HorizontalField H := (familyTestToHorizontal (A.tail N)).toRingHom
    exact (π.map_sub y (tailRingHom A N x)).trans
      (sub_eq_zero.mpr ((tail_boundary A N x).trans hx).symm)
  have hz : p - x.val ∈ vanishingIdeal A := by
    change Filter.Tendsto (fun i ↦ A.memberNorm i (v i - x.val.val i)) Filter.cofinite (nhds 0)
    have hlim : Filter.Tendsto (fun i ↦ (A.tail N).memberNorm i
        ((y - tailRingHom A N x).val.val i)) Filter.cofinite (nhds 0) := hyzero
    rw [Nat.cofinite_eq_atTop, ← Filter.tendsto_add_atTop_iff_nat N]
    rw [Nat.cofinite_eq_atTop] at hlim
    refine hlim.congr (fun i ↦ ?_)
    have hxi : (tailRingHom A N x).val.val i = x.val.val (i + N) := tail_proj A N x i
    change A.memberNorm (i + N) (y.val.val i - (tailRingHom A N x).val.val i) = _
    rw [hxi, hv']; rfl
  have hp : p ∈ familyTestSubring A := by
    refine ⟨(familyTestToHorizontal A).toRingHom x, (familyTestToHorizontal_spec A).1 x |>.trans ?_⟩
    exact Ideal.Quotient.eq.mpr (by simpa only [neg_sub] using (vanishingIdeal A).neg_mem hz)
  refine ⟨⟨p, hp⟩, family_ring_ext (A.tail N) fun i ↦ ?_⟩
  exact (tail_proj A N ⟨p, hp⟩ i).trans (hv' i)

private theorem memberHom_heq {A B : AdmissibleFamily M ρ} (Φ : FamilyHom A B)
    {i j : ℕ} (h : i = j) {x : (A.member i).test.carrier} {y : (A.member j).test.carrier}
    (hxy : HEq x y) : HEq ((Φ.memberHom i).toRingHom x) ((Φ.memberHom j).toRingHom y) := by
  subst j
  exact heq_of_eq (congrArg (Φ.memberHom i).toRingHom (eq_of_heq hxy))

private def shiftedFamilyProj (A : AdmissibleFamily M ρ) {j K : ℕ} (hj : j ≤ K) (i : ℕ)
    (x : FamilyTestRing (A.tail j)) : (A.member (i + K)).test.carrier :=
  cast (congrArg (fun n ↦ (A.member n).test.carrier) (by omega : i + (K - j) + j = i + K))
    ((familyTestProj (A.tail j) (i + (K - j))).toRingHom x)

/-- A family map descends after discarding at least as many target members as source members. -/
private theorem familyHom_descends_to_tail {A B : AdmissibleFamily M ρ} (Φ : FamilyHom A B)
    {j K : ℕ} (hj : j ≤ K) :
    ∃ r : FamilyTestRing (A.tail j) →+* FamilyTestRing (B.tail K),
      (∀ f, r (tailRingHom A j f) = tailRingHom B K (Φ.toRingHom f)) ∧
      (∀ x i, (familyTestProj (B.tail K) i).toRingHom (r x) =
        (Φ.memberHom (i + K)).toRingHom (shiftedFamilyProj A hj i x)) ∧
      (∀ x, (familyTestToHorizontal (B.tail K)).toRingHom (r x) =
        Φ.boundaryMap ((familyTestToHorizontal (A.tail j)).toRingHom x)) := by
  let m := (tailRingHom B K).comp Φ.toRingHom
  have heval (i : ℕ) (f : FamilyTestRing A) :
      shiftedFamilyProj A hj i (tailRingHom A j f) = (familyTestProj A (i + K)).toRingHom f :=
    eq_of_heq ((cast_heq _ _).trans (tail_proj_heq A j K hj f i))
  have hk : RingHom.ker (tailRingHom A j) ≤ RingHom.ker m := by
    intro f hf
    apply family_ring_ext (B.tail K)
    intro i
    have hz : tailRingHom A j f = 0 := hf
    have hp := heval i f
    rw [hz] at hp
    have he : shiftedFamilyProj A hj i 0 = 0 := by
      have h0 := heval i 0
      rw [(tailRingHom A j).map_zero] at h0
      exact h0.trans ((familyTestProj A (i + K)).toRingHom.map_zero)
    rw [he] at hp
    dsimp only [m, RingHom.comp_apply]
    rw [tail_proj, Φ.proj_comm, ← hp, (Φ.memberHom (i + K)).toRingHom.map_zero]
    exact ((familyTestProj (B.tail K) i).toRingHom.map_zero).symm
  let r := (tailRingHom A j).liftOfSurjective (tail_surjective A j) ⟨m, hk⟩
  have hr (f : FamilyTestRing A) : r (tailRingHom A j f) = m f := RingHom.liftOfSurjective_comp_apply ..
  refine ⟨r, hr, ?_, ?_⟩
  · intro x i
    obtain ⟨f, rfl⟩ := tail_surjective A j x
    rw [hr, heval]
    dsimp only [m, RingHom.comp_apply]
    rw [tail_proj, Φ.proj_comm]
  · intro x
    obtain ⟨f, rfl⟩ := tail_surjective A j x
    rw [hr, tail_boundary]
    exact (tail_boundary B K (Φ.toRingHom f)).trans (RingHom.congr_fun Φ.boundary_comm f)

end TailMap

/-- Paper: Complete Lemma IV.1.3.1.1 (`iv:tail`), part 4 (compatibility with maps of families),
p. 384. Given a map of families `Φ : FamilyHom Fam₁ Fam₂` inducing `Φ.boundaryMap` modulo `I`,
a finite étale `R₁`-algebra `E₁`, a finite étale `R₂`-algebra `E₂` with a compatible map
`α : E₁ →+* E₂` over `Φ.toRingHom`, and tail sections `s₁`, `s₂` whose boundary reductions
intertwine `Φ.boundaryMap`, their member projections agree via `Φ.memberHom i` for all
sufficiently large `i`. -/
theorem tail_section_map_compat {Fam₁ Fam₂ : AdmissibleFamily M ρ}
    (Φ : FamilyHom Fam₁ Fam₂)
    (E₁ E₂ : Type u) [CommRing E₁] [CommRing E₂]
    [Algebra (FamilyTestRing Fam₁) E₁] [Algebra (FamilyTestRing Fam₂) E₂]
    [Module.Finite (FamilyTestRing Fam₁) E₁] [Algebra.Etale (FamilyTestRing Fam₁) E₁]
    [Module.Finite (FamilyTestRing Fam₂) E₂] [Algebra.Etale (FamilyTestRing Fam₂) E₂]
    (α : E₁ →+* E₂)
    (hα : α.comp (algebraMap (FamilyTestRing Fam₁) E₁) =
      (algebraMap (FamilyTestRing Fam₂) E₂).comp Φ.toRingHom)
    (N₁ N₂ : ℕ)
    (s₁ : @AlgHom (FamilyTestRing Fam₁) E₁ (FamilyTestRing (Fam₁.tail N₁)) _ _ _ _
        (tailRingHom Fam₁ N₁).toAlgebra)
    (s₂ : @AlgHom (FamilyTestRing Fam₂) E₂ (FamilyTestRing (Fam₂.tail N₂)) _ _ _ _
        (tailRingHom Fam₂ N₂).toAlgebra)
    (hboundary : ∀ e : E₁,
      (familyTestToHorizontal (Fam₂.tail N₂)).toRingHom (s₂.toFun (α e)) =
        Φ.boundaryMap ((familyTestToHorizontal (Fam₁.tail N₁)).toRingHom (s₁.toFun e))) :
    ∃ (N : ℕ) (h₁ : N₁ ≤ N) (h₂ : N₂ ≤ N),
      ∀ (i : ℕ) (e : E₁),
        cast (by
            have hidx₂ : i + (N - N₂) + N₂ = i + N := by omega
            dsimp only [AdmissibleFamily.tail, AdmissibleFamily.subfamily]
            rw [hidx₂])
          ((familyTestProj (Fam₂.tail N₂) (i + (N - N₂))).toRingHom (s₂.toFun (α e))) =
          (Φ.memberHom (i + N)).toRingHom
            (cast (by
              have hidx₁ : i + (N - N₁) + N₁ = i + N := by omega
              dsimp only [AdmissibleFamily.tail, AdmissibleFamily.subfamily]
              rw [hidx₁])
              ((familyTestProj (Fam₁.tail N₁) (i + (N - N₁))).toRingHom (s₁.toFun e))) := by
  let K := max N₁ N₂
  have h₁ : N₁ ≤ K := le_max_left ..
  have h₂ : N₂ ≤ K := le_max_right ..
  let B := Fam₂.tail K
  let b₁ := (tailRingHom Fam₂ K).comp Φ.toRingHom
  obtain ⟨r₁, hr₁, hproj₁, hb₁⟩ := familyHom_descends_to_tail Φ h₁
  let r₂ := restrictTail Fam₂ h₂
  let : Algebra (FamilyTestRing Fam₁) (FamilyTestRing (Fam₁.tail N₁)) :=
    (tailRingHom Fam₁ N₁).toAlgebra
  let : Algebra (FamilyTestRing Fam₂) (FamilyTestRing (Fam₂.tail N₂)) :=
    (tailRingHom Fam₂ N₂).toAlgebra
  have hevent := family_maps_eventually_agree B b₁ (r₁.comp s₁.toRingHom)
    (r₂.comp (s₂.toRingHom.comp α)) (fun f ↦ (congrArg r₁ (s₁.commutes f)).trans (hr₁ f))
    (fun f ↦ (congrArg (r₂ ∘ s₂.toRingHom) (RingHom.congr_fun hα f)).trans
      ((congrArg r₂ (s₂.commutes (Φ.toRingHom f))).trans (restrictTail_tail Fam₂ h₂ (Φ.toRingHom f)))) (fun e ↦
      (hb₁ _).trans ((hboundary e).symm.trans (restrictTail_boundary Fam₂ h₂ _).symm))
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hevent
  obtain ⟨L, hL⟩ := hevent
  refine ⟨L + K, by omega, by omega, fun i e ↦ ?_⟩
  have hidx (j : ℕ) (hj : j ≤ K) : i + (L + K - j) = (i + L) + (K - j) := by omega
  have hshift₁ : i + (L + K) = (i + L) + K := by omega
  have hx := hL (i + L) (by omega) e
  have hleft := restrictTail_proj Fam₂ h₂ (s₂.toFun (α e)) (i + L)
  have hright := hproj₁ (s₁.toFun e) (i + L)
  apply eq_of_heq
  refine (cast_heq _ _).trans ((congr_arg_heq
    (fun k ↦ (familyTestProj (Fam₂.tail N₂) k).toRingHom (s₂.toFun (α e))) (hidx N₂ h₂)).trans
      (hleft.symm.trans ((heq_of_eq hx.symm).trans ?_)))
  refine (heq_of_eq hright).trans (memberHom_heq Φ hshift₁.symm ?_)
  dsimp only [shiftedFamilyProj]
  exact (cast_heq _ _).trans ((congr_arg_heq
    (fun k ↦ (familyTestProj (Fam₁.tail N₁) k).toRingHom (s₁.toFun e)) (hidx N₁ h₁).symm).trans
      (cast_heq _ _).symm)

/-! ### Affine form of the finite étale internal Hom

Apply Stacks Tag 0BL7 over `Spec R`. The scheme representing maps is finite over the
base, hence affine. The order of the source and target reverses on passing to rings.
We keep naturality on pure tensors so that both composite identities can be tested on
the universal pair of maps. -/

section AffineHom

open AlgebraicGeometry CategoryTheory.Limits

variable {R A B S T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R S] [Algebra R T]

@[reducible] private def overSpec (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Over (Spec (CommRingCat.of R)) := Over.mk (Spec.algebraMap R A)

private def specEquiv : (A →ₐ[R] B) ≃ (overSpec R B ⟶ overSpec R A) :=
  Spec.homEquivAlgHom.symm.trans
    { toFun := fun f ↦ Over.homMk f.val f.property
      invFun := fun f ↦ ⟨f.left, f.w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem specEquiv_left (f : A →ₐ[R] B) :
    (specEquiv f).left = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

private theorem specEquiv_comp (f : A →ₐ[R] B) (g : B →ₐ[R] S) :
    specEquiv (g.comp f) = specEquiv g ≫ specEquiv f := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specEquiv_left, specEquiv_left, specEquiv_left]
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

private def specTensor (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    overSpec R (S ⊗[R] A) ≅ overSpec R S ⨯ overSpec R A :=
  Over.isoMk ((pullbackSpecIso R S A).symm ≪≫
    (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).symm) (by
      let p : overSpec R S ⨯ overSpec R A ⟶ overSpec R S := prod.fst
      rw [← p.w]
      erw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, ← Category.assoc
        (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).inv, Over.prodLeftIsoPullback_inv_fst,
        ← Category.assoc, pullbackSpecIso_inv_fst]
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R S))
        (CommRingCat.ofHom (algebraMap S (S ⊗[R] A)))).symm)

private theorem specTensor_fst :
    (specTensor R S A).hom ≫ prod.fst = specEquiv Algebra.TensorProduct.includeLeft := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specEquiv_left]
  change ((pullbackSpecIso R S A).inv ≫ (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).inv) ≫ _ = _
  erw [Category.assoc, Over.prodLeftIsoPullback_inv_fst, pullbackSpecIso_inv_fst]
  rfl

private theorem specTensor_snd :
    (specTensor R S A).hom ≫ prod.snd = specEquiv Algebra.TensorProduct.includeRight := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specEquiv_left]
  change ((pullbackSpecIso R S A).inv ≫ (Over.prodLeftIsoPullback (overSpec R S) (overSpec R A)).inv) ≫ _ = _
  erw [Category.assoc, Over.prodLeftIsoPullback_inv_snd, pullbackSpecIso_inv_snd]
  rfl

private def specProd (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    overSpec R (S ⊗[R] A) ≅ overSpec R A ⨯ overSpec R S :=
  specTensor R S A ≪≫ prod.braiding _ _

private theorem specProd_map (φ : S →ₐ[R] T) :
    specEquiv (Algebra.TensorProduct.map φ (AlgHom.id R A)) ≫ (specProd R S A).hom =
      (specProd R T A).hom ≫ prod.map (𝟙 _) (specEquiv φ) := by
  apply prod.hom_ext
  · simp only [specProd, Iso.trans_hom, Category.assoc, prod.braiding, prod.lift_fst, prod.map_fst,
      Category.comp_id, specTensor_snd, ← specEquiv_comp]
    congr 1
    ext
    simp
  · simp only [specProd, Iso.trans_hom, Category.assoc, prod.braiding, prod.lift_snd, prod.map_snd,
      prod.lift_snd_assoc, specTensor_fst, ← specEquiv_comp]
    rw [← Category.assoc, specTensor_fst, ← specEquiv_comp]
    congr 1

private theorem affine_overSpec (W : Over (Spec (CommRingCat.of R)))
    [IsFinite W.hom] [Etale W.hom] :
    ∃ (I : Type u) (_ : CommRing I) (_ : Algebra R I),
      Module.Finite R I ∧ Algebra.Etale R I ∧ Nonempty (overSpec R I ≅ W) := by
  have := isAffine_of_isAffineHom W.hom
  obtain ⟨f, hf⟩ := Spec.map_surjective (W.left.isoSpec.inv ≫ W.hom)
  let : Algebra R Γ(W.left, ⊤) := f.hom.toAlgebra
  refine ⟨Γ(W.left, ⊤), inferInstance, inferInstance, ?_, ?_, ⟨Over.isoMk W.left.isoSpec.symm hf.symm⟩⟩
  · apply RingHom.finite_algebraMap.mp
    change f.hom.Finite
    rw [← IsFinite.SpecMap_iff, hf]
    infer_instance
  · apply RingHom.etale_algebraMap.mp
    change f.hom.Etale
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hf]
    infer_instance

private theorem overSpec_finite [Module.Finite R A] : IsFinite (overSpec R A).hom :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R A))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)

private theorem overSpec_etale [Algebra.Etale R A] : Etale (overSpec R A).hom :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap R A))).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

/-- A finite étale coordinate ring for maps after arbitrary scalar extension. -/
private structure MapRep (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] where
  I : Type u
  [ring : CommRing I]
  [alg : Algebra R I]
  [finite : Module.Finite R I]
  [etale : Algebra.Etale R I]
  e : ∀ (S : Type u) [CommRing S] [Algebra R S],
    (I →ₐ[R] S) ≃ (S ⊗[R] A →ₐ[S] S ⊗[R] B)
  natural : ∀ {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
      (φ : S →ₐ[R] T) (x : I →ₐ[R] S) (a : A),
      Algebra.TensorProduct.map φ (AlgHom.id R B) (e S x (1 ⊗ₜ[R] a)) =
        e T (φ.comp x) (1 ⊗ₜ[R] a)

attribute [local instance] MapRep.ring MapRep.alg MapRep.finite MapRep.etale

private theorem mapRep_nonempty [Module.Finite R A] [Module.Finite R B]
    [Algebra.Etale R A] [Algebra.Etale R B] : Nonempty (MapRep R A B) := by
  have := overSpec_finite (R := R) (A := A)
  have := overSpec_finite (R := R) (A := B)
  have := overSpec_etale (R := R) (A := A)
  have := overSpec_etale (R := R) (A := B)
  obtain ⟨W, _, _, ⟨w⟩⟩ := Stacks.FundamentalGroup.exists_finiteEtale_internalHom _
    (overSpec R B) (overSpec R A)
  obtain ⟨I, _, _, _, _, ⟨i⟩⟩ := affine_overSpec W
  let e (S : Type u) [CommRing S] [Algebra R S] :
      (I →ₐ[R] S) ≃ (A →ₐ[R] S ⊗[R] B) :=
    specEquiv.trans (((Iso.refl _).homCongr i).trans
      ((w.app (op (overSpec R S))).toEquiv.trans
        (((specProd R S B).symm.homCongr (Iso.refl _)).trans specEquiv.symm)))
  refine ⟨{ I := I
            e := fun S _ _ ↦ (e S).trans (AlgHom.liftEquiv ..)
            natural := ?_ }⟩
  intro S T _ _ _ _ φ x a
  have he {U : Type u} [CommRing U] [Algebra R U] (y : I →ₐ[R] U) :
      specEquiv (e U y) = (specProd R U B).hom ≫
        w.hom.app (op (overSpec R U)) (specEquiv y ≫ i.hom) := by
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Iso.homCongr_apply,
      Iso.refl_inv, Category.id_comp]
    rfl
  have h : (Algebra.TensorProduct.map φ (AlgHom.id R B)).comp (e S x) =
      e T (φ.comp x) := by
    have hn := types_congr_hom (w.hom.naturality (specEquiv φ).op)
      (show overSpec R S ⟶ W from specEquiv x ≫ i.hom)
    change w.hom.app (op (overSpec R T)) (specEquiv φ ≫ specEquiv x ≫ i.hom) =
      prod.map (𝟙 _) (specEquiv φ) ≫ w.hom.app (op (overSpec R S)) (specEquiv x ≫ i.hom) at hn
    apply specEquiv.injective
    rw [specEquiv_comp, he, he, specEquiv_comp, Category.assoc, hn,
      ← Category.assoc, specProd_map, Category.assoc]
  simpa only [Equiv.trans_apply, AlgHom.liftEquiv_tmul, one_smul] using
    (show Algebra.TensorProduct.map φ (AlgHom.id R B) (e S x a) = e T (φ.comp x) a from
      AlgHom.congr_fun h a)

open Algebra.TensorProduct Algebra.FormallyUnramified

private theorem MapRep.natural_apply (p : MapRep R A B) (φ : S →ₐ[R] T)
    (x : p.I →ₐ[R] S) (z : S ⊗[R] A) :
    Algebra.TensorProduct.map φ (AlgHom.id R B) (p.e S x z) =
      p.e T (φ.comp x) (Algebra.TensorProduct.map φ (AlgHom.id R A) z) := by
  induction z with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul s a =>
    rw [show s ⊗ₜ[R] a = (s ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] a) by rw [tmul_mul_tmul, mul_one, one_mul]]
    simp only [map_mul, map_one, p.natural, map_tmul, AlgHom.id_apply,
      show ∀ (U : Type u) [CommRing U] [Algebra R U] (y : p.I →ₐ[R] U) (t : U),
        p.e U y (t ⊗ₜ[R] 1) = t ⊗ₜ[R] (1 : B) from fun U _ _ y t ↦ (p.e U y).commutes t]

/-- The clopen locus on which a pair of maps composes to the identity. -/
private def compLocus (p : MapRep R A B) (q : MapRep R B A) (d : MapRep R A A)
    (x : p.I →ₐ[R] S) (y : q.I →ₐ[R] S) : S :=
  equalizerIdempotent ((d.e S).symm ((q.e S y).comp (p.e S x)))
    ((d.e S).symm (AlgHom.id S _))

private theorem compLocus_idem (p : MapRep R A B) (q : MapRep R B A) (d : MapRep R A A)
    (x : p.I →ₐ[R] S) (y : q.I →ₐ[R] S) : IsIdempotentElem (compLocus p q d x y) :=
  isIdempotentElem_equalizerIdempotent _ _

private theorem compLocus_iff (p : MapRep R A B) (q : MapRep R B A) (d : MapRep R A A)
    (x : p.I →ₐ[R] S) (y : q.I →ₐ[R] S) (φ : S →ₐ[R] T) :
    IsUnit (φ (compLocus p q d x y)) ↔
      (q.e T (φ.comp y)).comp (p.e T (φ.comp x)) = AlgHom.id T _ := by
  have hi := (compLocus_idem p q d x y).map φ
  rw [show IsUnit (φ (compLocus p q d x y)) ↔ φ (compLocus p q d x y) = 1 from
    ⟨fun h ↦ (IsIdempotentElem.iff_eq_one_of_isUnit h).mp hi, fun h ↦ h ▸ isUnit_one⟩,
    compLocus, map_equalizerIdempotent, equalizerIdempotent_eq_one_iff, ← (d.e T).injective.eq_iff]
  have h₁ : d.e T (φ.comp ((d.e S).symm ((q.e S y).comp (p.e S x)))) =
      (q.e T (φ.comp y)).comp (p.e T (φ.comp x)) := by
    apply Algebra.TensorProduct.ext_ring
    refine AlgHom.ext fun a ↦ ?_
    change d.e T _ (1 ⊗ₜ[R] a) = q.e T _ (p.e T _ (1 ⊗ₜ[R] a))
    rw [← d.natural, Equiv.apply_symm_apply, AlgHom.comp_apply, q.natural_apply, p.natural]
  rw [h₁]
  apply iff_of_eq
  congr 1
  apply Algebra.TensorProduct.ext_ring
  refine AlgHom.ext fun a ↦ ?_
  change d.e T _ (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] a
  rw [← d.natural, Equiv.apply_symm_apply, AlgHom.id_apply, map_tmul, map_one, AlgHom.id_apply]

private def idempotentPoints (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {C : Type u} [CommRing C] [Algebra R C] (e : C) (he : IsIdempotentElem e) :
    (Localization.Away e →ₐ[R] S) ≃ {x : C →ₐ[R] S // IsUnit (x e)} where
  toFun x := ⟨x.comp (IsScalarTower.toAlgHom R C _),
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e).map x⟩
  invFun x := IsLocalization.Away.liftAlgHom e x.property
  left_inv x := AlgHom.ext fun z ↦ by
    obtain ⟨c, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
      (S := Localization.Away e) e he z
    exact IsLocalization.Away.lift_eq e (g := (x.comp (IsScalarTower.toAlgHom R C _)).toRingHom)
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e).map x) c
  right_inv x := Subtype.ext (AlgHom.ext fun c ↦ IsLocalization.Away.lift_eq e
    (g := x.val.toRingHom) x.property c)

private def isoPoints (p : MapRep R A B) (q : MapRep R B A)
    (S : Type u) [CommRing S] [Algebra R S] :
    {x : p.I ⊗[R] q.I →ₐ[R] S //
      (q.e S (x.comp includeRight)).comp (p.e S (x.comp includeLeft)) = AlgHom.id S _ ∧
      (p.e S (x.comp includeLeft)).comp (q.e S (x.comp includeRight)) = AlgHom.id S _} ≃
    (S ⊗[R] A ≃ₐ[S] S ⊗[R] B) where
  toFun x := AlgEquiv.ofAlgHom _ _ x.property.2 x.property.1
  invFun f := ⟨productMap ((p.e S).symm f.toAlgHom) ((q.e S).symm f.symm.toAlgHom), by
    rw [productMap_left, productMap_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨AlgHom.ext f.symm_apply_apply, AlgHom.ext f.apply_symm_apply⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Algebra.TensorProduct.ext
    · rw [productMap_left, Equiv.symm_apply_eq]
      rfl
    · change (productMap _ _).comp includeRight = x.val.comp includeRight
      rw [productMap_right, Equiv.symm_apply_eq]
      rfl
  right_inv f := by
    apply AlgEquiv.ext
    intro z
    change p.e S ((productMap _ _).comp includeLeft) z = _
    rw [productMap_left, Equiv.apply_symm_apply]
    rfl

end AffineHom

section IsomRepresentation

attribute [local instance] MapRep.ring MapRep.alg MapRep.finite MapRep.etale

/-- Paper: Complete IV.1.3.2, p. 384 (and IV.1.1.3(ii), p. 379). For any two finite étale algebras
`E₁, E₂` over a commutative ring `R`, the functor of base-changed algebra isomorphisms
`S ↦ (S ⊗_R E₁ ≃ₐ[S] S ⊗_R E₂)` is represented by a finite étale `R`-algebra `IsomAlg`. -/
theorem finiteEtale_isom_representable {R : Type u} [CommRing R]
    (E₁ E₂ : Type u) [CommRing E₁] [CommRing E₂] [Algebra R E₁] [Algebra R E₂]
    [Module.Finite R E₁] [Algebra.Etale R E₁] [Module.Finite R E₂] [Algebra.Etale R E₂] :
    ∃ (I : Type u) (_ : CommRing I) (_ : Algebra R I),
      Module.Finite R I ∧ Algebra.Etale R I ∧
      ∃ e : ∀ (S : Type u) [CommRing S] [Algebra R S],
          (I →ₐ[R] S) ≃ ((S ⊗[R] E₁) ≃ₐ[S] (S ⊗[R] E₂)),
        ∀ {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
          (φ : S →ₐ[R] T) (x : I →ₐ[R] S) (r : E₁),
          Algebra.TensorProduct.map φ (AlgHom.id R E₂) (e S x (1 ⊗ₜ[R] r)) =
            e T (φ.comp x) (1 ⊗ₜ[R] r) := by
  obtain ⟨p⟩ := mapRep_nonempty (R := R) (A := E₁) (B := E₂)
  obtain ⟨q⟩ := mapRep_nonempty (R := R) (A := E₂) (B := E₁)
  obtain ⟨d₁⟩ := mapRep_nonempty (R := R) (A := E₁) (B := E₁)
  obtain ⟨d₂⟩ := mapRep_nonempty (R := R) (A := E₂) (B := E₂)
  let C := p.I ⊗[R] q.I
  let l : p.I →ₐ[R] C := Algebra.TensorProduct.includeLeft
  let r : q.I →ₐ[R] C := Algebra.TensorProduct.includeRight
  let e := compLocus p q d₁ l r * compLocus q p d₂ r l
  have he := (compLocus_idem p q d₁ l r).mul (compLocus_idem q p d₂ r l)
  have : Algebra.Etale R C := Algebra.Etale.comp R p.I C
  let I := Localization.Away e
  refine ⟨I, inferInstance, inferInstance, ?_, inferInstance, ?_⟩
  · exact Module.Finite.of_surjective (IsScalarTower.toAlgHom R C I).toLinearMap
      (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he)
  · refine ⟨fun S _ _ ↦ (idempotentPoints R S e he).trans
      ((Equiv.subtypeEquiv (Equiv.refl _) ?_).trans (isoPoints p q S)), ?_⟩
    · intro x
      rw [show x e = _ from map_mul x _ _, IsUnit.mul_iff,
        compLocus_iff, compLocus_iff]
      rfl
    · intro S T _ _ _ _ φ x a
      exact p.natural φ ((x.comp (IsScalarTower.toAlgHom R C I)).comp l) a

end IsomRepresentation

/-- Paper: Complete IV.1.3.1, p. 384 ("fixed place case"). An admissible family lying over a
single finite place `w` of `H` in mixed characteristic, where on each member ring `A_i` constants
have the `w`-adic absolute value up to a positive exponent rescaling on every rank-one point. -/
@[expose] def IsFixedPlaceFamily (Fam : AdmissibleFamily M ρ)
    (w : HeightOneSpectrum (𝓞 H)) : Prop :=
  ∀ (i : ℕ) (x : RankOneSpectrum (Fam.member i).test ((Fam.member i).pt.coord 1) ρ),
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (b : 𝓞 H) (hb : b ≠ 0),
        x.seminorm ((Fam.member i).test.algebraMapB b) =
          c ^ (-(WithZero.unzero (w.intValuation_ne_zero b hb) : ℤ))

/-- Paper: Complete IV.1.3.1, p. 384 ("varying residue characteristic case"). An admissible family
in which every fixed nonzero constant `b ∈ B = 𝓞_H` eventually has normalized spectral norm `1`
together with its inverse. -/
@[expose] def IsVaryingResidueCharFamily (Fam : AdmissibleFamily M ρ) : Prop :=
  ∀ b : 𝓞 H, b ≠ 0 →
    ∀ᶠ i in Filter.cofinite,
      Fam.memberNorm i ((Fam.member i).test.algebraMapB b) = 1 ∧
      Fam.memberNorm i (Ring.inverse ((Fam.member i).test.algebraMapB b)) = 1

section TailUnits

open Filter Topology

private theorem real_sSup_le_of_nonneg {s : Set ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x ∈ s, x ≤ b) : sSup s ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simpa only [Real.sSup_empty] using hb
  · exact csSup_le h hs

private theorem family_norm_pow_le (A : AdmissibleFamily M ρ) (x : FamilyTestRing A)
    (q : ℝ) (hq : 0 ≤ q) (hx : ∀ i, A.memberNorm i (x.val.val i) ≤ q) (n : ℕ) :
    BoundedProduct.norm A (x ^ n).val ≤ q ^ n := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  let S := (A.member i).test
  let v := (A.member i).pt.coord 1
  let a := x.val.val i
  have hs := (normalizedSpectralNorm_spec S v (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).1 a
  change sSup (Set.range fun p : RankOneSpectrum S v ρ ↦ p.seminorm (a ^ n)) ≤ q ^ n
  apply real_sSup_le_of_nonneg (pow_nonneg hq n)
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [map_pow]
  exact pow_le_pow_left₀ (apply_nonneg p.seminorm a) ((le_csSup hs ⟨p, rfl⟩).trans (hx i)) _

private theorem family_small_isTopologicallyNilpotent (A : AdmissibleFamily M ρ)
    (x : FamilyTestRing A) (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hx : ∀ i, A.memberNorm i (x.val.val i) ≤ q) : IsTopologicallyNilpotent x := by
  change Tendsto (fun n : ℕ ↦ x ^ n) atTop (nhds (0 : familyTestSubring A))
  apply tendsto_subtype_rng.mpr
  refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  change BoundedProduct.norm A ((x ^ n).val - 0) < ε
  rw [sub_zero]
  exact (family_norm_pow_le A x q hq hx n).trans_lt hn

private theorem tail_isUnit_of_boundary_ne_zero (A : AdmissibleFamily M ρ)
    (f : FamilyTestRing A) (hf : (familyTestToHorizontal A).toRingHom f ≠ 0) :
    ∃ N, IsUnit (tailRingHom A N f) := by
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  obtain ⟨g, hg⟩ := (show Function.Surjective π from (familyTestToHorizontal_spec A).2.1) (π f)⁻¹
  let x : FamilyTestRing A := 1 - f * g
  have hx : π x = 0 := by dsimp only [x]; rw [map_sub, map_one, map_mul, hg, mul_inv_cancel₀ hf, sub_self]
  have hlim : Tendsto (fun i ↦ A.memberNorm i (x.val.val i)) cofinite (nhds 0) :=
    ((familyTestToHorizontal_spec A).2.2 x).mp hx
  have hevent := hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at hevent
  obtain ⟨N, hN⟩ := hevent
  have hsmall : ∀ i, (A.tail N).memberNorm i ((tailRingHom A N x).val.val i) ≤ 1 / 2 := by
    intro i
    have hi : (tailRingHom A N x).val.val i = x.val.val (i + N) := tail_proj A N x i
    rw [hi]
    exact (hN (i + N) (Nat.le_add_left N i)).le
  have ht := family_small_isTopologicallyNilpotent (A.tail N) (tailRingHom A N x) (1 / 2)
    (by norm_num) (by norm_num) hsmall
  have hu := ht.isUnit_one_sub
  have hm : 1 - tailRingHom A N x = tailRingHom A N f * tailRingHom A N g := by
    dsimp only [x]
    rw [map_sub, map_one, sub_sub_cancel, map_mul]
  rw [hm] at hu
  exact ⟨N, isUnit_of_mul_isUnit_left hu⟩

end TailUnits

/-- Paper: Complete IV.1.3.1, p. 384 (admissibility / sheaf property of `R`, step 1). For any
finite tuple of elements `(f_j)_{j ∈ J}` and `g` generating the unit ideal in `R`, some generator
has nonzero reduction in `H((h))`, and any generator of least `h`-order becomes a unit in the tail
ring `R_N = FamilyTestRing (Fam.tail N)` after finitely many omissions. -/
theorem familyTest_leastOrder_eventually_unit (Fam : AdmissibleFamily M ρ)
    {ι : Type*} [Fintype ι] (f : ι → FamilyTestRing Fam)
    (hgen : Ideal.span (Set.range f) = ⊤) :
    (∃ j : ι, (familyTestToHorizontal Fam).toRingHom (f j) ≠ 0) ∧
    ∀ j₀ : ι,
      (familyTestToHorizontal Fam).toRingHom (f j₀) ≠ 0 →
      (∀ j : ι, (familyTestToHorizontal Fam).toRingHom (f j) ≠ 0 →
        (HorizontalField.toLaurentSeries H
          ((familyTestToHorizontal Fam).toRingHom (f j₀))).order ≤
        (HorizontalField.toLaurentSeries H
          ((familyTestToHorizontal Fam).toRingHom (f j))).order) →
      ∃ N : ℕ, IsUnit (tailRingHom Fam N (f j₀)) := by
  let π : FamilyTestRing Fam →+* HorizontalField H := (familyTestToHorizontal Fam).toRingHom
  refine ⟨?_, fun j₀ hj₀ _ ↦ tail_isUnit_of_boundary_ne_zero Fam (f j₀) hj₀⟩
  by_contra! h
  have hker : Ideal.span (Set.range f) ≤ RingHom.ker π :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j)
  rw [hgen] at hker
  exact one_ne_zero ((map_one π).symm.trans (hker (show (1 : FamilyTestRing Fam) ∈ ⊤ from trivial)))

section RationalTail

open Filter Topology

private theorem member_norm_spec (A : AdmissibleFamily M ρ) (i : ℕ) :
    (∀ a, 0 ≤ A.memberNorm i a) ∧
    (∀ a b, A.memberNorm i (a + b) ≤ max (A.memberNorm i a) (A.memberNorm i b)) ∧
    (∀ a b, A.memberNorm i (a * b) ≤ A.memberNorm i a * A.memberNorm i b) ∧
    (∀ a, A.memberNorm i (-a) = A.memberNorm i a) ∧ A.memberNorm i 0 = 0 := by
  have h := normalizedSpectralNorm_spec (A.member i).test ((A.member i).pt.coord 1) (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, (h.2.2.2.2.2.2.1 0).mpr rfl⟩

private theorem member_norm_le_sup (A : AdmissibleFamily M ρ) (p : BoundedProduct A) (i : ℕ) :
    A.memberNorm i (p.val i) ≤ BoundedProduct.norm A p :=
  le_csSup (p.property.imp fun _ h ↦ by rintro _ ⟨j, rfl⟩; exact h j) ⟨i, rfl⟩

private theorem boundary_norm_le (A : AdmissibleFamily M ρ) (f : FamilyTestRing A) :
    horizontalNorm H ρ ((familyTestToHorizontal A).toRingHom f) ≤ BoundedProduct.norm A f.val := by
  have hq := congrArg (quotientNorm A) ((familyTestToHorizontal_spec A).1 f)
  refine ((familyBoundaryMap_spec A).2.2.1 _).symm.le.trans (hq.le.trans ?_)
  refine csInf_le ⟨0, fun r ⟨p, _, hr⟩ ↦ ?_⟩ ⟨f.val, rfl, rfl⟩
  rw [hr]
  exact ((member_norm_spec A 0).1 (p.val 0)).trans (member_norm_le_sup A p 0)

private theorem eventually_norm_lt_of_boundary (A : AdmissibleFamily M ρ) (f : FamilyTestRing A)
    {r : ℝ} (hr : 0 < r) (h : horizontalNorm H ρ ((familyTestToHorizontal A).toRingHom f) < r) :
    ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) < r := by
  have hq := congrArg (quotientNorm A) ((familyTestToHorizontal_spec A).1 f)
  have hqr := hq.symm.le.trans_lt (((familyBoundaryMap_spec A).2.2.1 _).le.trans_lt h)
  let s : Set ℝ := {t | ∃ p : BoundedProduct A,
    Ideal.Quotient.mk (vanishingIdeal A) p = Ideal.Quotient.mk (vanishingIdeal A) f.val ∧
    t = BoundedProduct.norm A p}
  have hs : s.Nonempty := ⟨_, f.val, rfl, rfl⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpr⟩ := exists_lt_of_csInf_lt hs hqr
  have hz : f.val - p ∈ vanishingIdeal A := Ideal.Quotient.eq.mp hp.symm
  have hlim : Tendsto (fun i ↦ A.memberNorm i ((f.val - p).val i)) cofinite (nhds 0) := hz
  filter_upwards [hlim.eventually_lt_const hr] with i hi
  have htriangle := (member_norm_spec A i).2.1 (f.val.val i - p.val i) (p.val i)
  rw [sub_add_cancel] at htriangle
  exact htriangle.trans_lt (max_lt hi ((member_norm_le_sup A p i).trans_lt hpr))

/-- The elements whose projections lie in the member unit balls outside a finite set. -/
private def eventualBall (A : AdmissibleFamily M ρ) : Subring (FamilyTestRing A) where
  carrier := {f | ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) ≤ 1}
  zero_mem' := by
    change ∀ᶠ i in cofinite, A.memberNorm i 0 ≤ 1
    exact Filter.Eventually.of_forall fun i ↦ (member_norm_spec A i).2.2.2.2.le.trans zero_le_one
  one_mem' := by
    change ∀ᶠ i in cofinite, A.memberNorm i 1 ≤ 1
    exact Filter.Eventually.of_forall fun i ↦
      real_sSup_le_of_nonneg (s := Set.range (fun p : RankOneSpectrum (A.member i).test
        ((A.member i).pt.coord 1) ρ ↦ p.seminorm 1)) zero_le_one
        (fun _ ⟨p, hp⟩ ↦ hp ▸ (map_one p.seminorm).le)
  add_mem' {f g} hf hg := by
    change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) ≤ 1 at hf
    change ∀ᶠ i in cofinite, A.memberNorm i (g.val.val i) ≤ 1 at hg
    change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i + g.val.val i) ≤ 1
    filter_upwards [hf, hg] with i hfi hgi
    exact ((member_norm_spec A i).2.1 _ _).trans (max_le hfi hgi)
  mul_mem' {f g} hf hg := by
    change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) ≤ 1 at hf
    change ∀ᶠ i in cofinite, A.memberNorm i (g.val.val i) ≤ 1 at hg
    change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i * g.val.val i) ≤ 1
    filter_upwards [hf, hg] with i hfi hgi
    exact ((member_norm_spec A i).2.2.1 _ _).trans
      ((mul_le_of_le_one_right ((member_norm_spec A i).1 _) hgi).trans hfi)
  neg_mem' {f} hf := by
    change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) ≤ 1 at hf
    exact hf.mono fun i hi ↦ ((member_norm_spec A i).2.2.2.1 _).trans_le hi

private theorem eventualBall_of_boundary_eq (A : AdmissibleFamily M ρ) {f g : FamilyTestRing A}
    (heq : (familyTestToHorizontal A).toRingHom f = (familyTestToHorizontal A).toRingHom g)
    (hg : g ∈ eventualBall A) : f ∈ eventualBall A := by
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  have hz : (f - g).val ∈ vanishingIdeal A :=
    ((familyTestToHorizontal_spec A).2.2 (f - g)).mp ((π.map_sub f g).trans (sub_eq_zero.mpr heq))
  have hlim : Tendsto (fun i ↦ A.memberNorm i ((f - g).val.val i)) cofinite (nhds 0) := hz
  change ∀ᶠ i in cofinite, A.memberNorm i (g.val.val i) ≤ 1 at hg
  change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) ≤ 1
  filter_upwards [hg, hlim.eventually_lt_const zero_lt_one] with i hgi hi
  have htriangle := (member_norm_spec A i).2.1 (f.val.val i - g.val.val i) (g.val.val i)
  rw [sub_add_cancel] at htriangle
  exact htriangle.trans (max_le hi.le hgi)

private theorem eventualBall_fraction (A : AdmissibleFamily M ρ) (a b : 𝓞 H) (hb : b ≠ 0)
    (h : ∀ᶠ i in cofinite, A.memberNorm i ((A.member i).test.algebraMapB a *
        Ring.inverse ((A.member i).test.algebraMapB b)) ≤ 1) :
    algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H a / algebraMap (𝓞 H) H b) ∈
      (eventualBall A).map (familyTestToHorizontal A).toRingHom := by
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  let k : 𝓞 H →+* FamilyTestRing A := (familyTest A).algebraMapB
  have hπ (d : 𝓞 H) : π (k d) = algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H d) :=
    RingHom.congr_fun (familyTestToHorizontal A).commutes d
  obtain ⟨f, hf⟩ := (show Function.Surjective π from (familyTestToHorizontal_spec A).2.1)
    (algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H a / algebraMap (𝓞 H) H b))
  let e := f * k b - k a
  have he : π e = 0 := by
    dsimp only [e]
    rw [map_sub, map_mul, hf, hπ, hπ, ← map_mul,
      div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).mpr hb), sub_self]
  have hm : Tendsto (fun i ↦ A.memberNorm i (e.val.val i)) cofinite (nhds 0) :=
    ((familyTestToHorizontal_spec A).2.2 e).mp he
  refine ⟨f, ?_, hf⟩
  change ∀ᶠ i in cofinite, A.memberNorm i (f.val.val i) ≤ 1
  filter_upwards [h, (A.cond_a b hb).1, (A.cond_a b hb).2.2.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    hm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with i hi hu hinv herror
  let S := (A.member i).test
  let u := Ring.inverse (S.algebraMapB b)
  have hbase : f.val.val i = S.algebraMapB a * u + e.val.val i * u := by
    change _ = _ + (f.val.val i * S.algebraMapB b - S.algebraMapB a) * u
    rw [sub_mul, ← add_sub_assoc, add_comm (S.algebraMapB a * u), add_sub_cancel_right,
      mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hspec := member_norm_spec A i
  have herr := (hspec.2.2.1 (e.val.val i) u).trans
    (mul_le_mul herror.le hinv.le (hspec.1 u) (by norm_num))
  rw [hbase]
  exact (hspec.2.1 _ _).trans (max_le hi (herr.trans (by norm_num)))

private theorem fixed_fraction_norm_le (A : AdmissibleFamily M ρ)
    {w : HeightOneSpectrum (𝓞 H)} (hw : IsFixedPlaceFamily A w)
    (a b : 𝓞 H) (ha : a ≠ 0) (hb : b ≠ 0) (hab : w.intValuation a ≤ w.intValuation b) :
    ∀ᶠ i in cofinite, A.memberNorm i ((A.member i).test.algebraMapB a *
        Ring.inverse ((A.member i).test.algebraMapB b)) ≤ 1 := by
  filter_upwards [(A.cond_a b hb).1] with i hu
  let S := (A.member i).test
  let v := (A.member i).pt.coord 1
  let ab := S.algebraMapB a * Ring.inverse (S.algebraMapB b)
  change sSup (Set.range (fun x : RankOneSpectrum S v ρ ↦ x.seminorm ab)) ≤ 1
  apply real_sSup_le_of_nonneg zero_le_one
  rintro _ ⟨x, rfl⟩
  obtain ⟨q, hq, hq', hval⟩ := hw i x
  have hn : WithZero.unzero (w.intValuation_ne_zero a ha) ≤ WithZero.unzero (w.intValuation_ne_zero b hb) := by
    apply WithZero.coe_le_coe.mp
    simpa only [WithZero.coe_unzero] using hab
  have hab' : x.seminorm (S.algebraMapB a) ≤ x.seminorm (S.algebraMapB b) := by
    rw [hval a ha, hval b hb]
    exact zpow_right_anti₀ hq hq'.le (neg_le_neg hn)
  have hinv : x.seminorm (S.algebraMapB b) * x.seminorm (Ring.inverse (S.algebraMapB b)) = 1 := by
    have h := congrArg x.seminorm (Ring.mul_inverse_cancel _ hu)
    rwa [map_mul, map_one] at h
  calc
    x.seminorm ab = x.seminorm (S.algebraMapB a) * x.seminorm (Ring.inverse (S.algebraMapB b)) := map_mul ..
    _ ≤ 1 := hinv ▸ mul_le_mul_of_nonneg_right hab' (apply_nonneg _ _)

private theorem eventualBall_constant_or_inv (A : AdmissibleFamily M ρ)
    (hk : (∃ w, IsFixedPlaceFamily A w) ∨ IsVaryingResidueCharFamily A) (a : H) (ha : a ≠ 0) :
    let C := algebraMap H (HorizontalField H)
    let B := (eventualBall A).map (familyTestToHorizontal A).toRingHom
    C a ∈ B ∨ C a⁻¹ ∈ B := by
  obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (𝓞 H) a
  have hc' : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hb' : b ≠ 0 := by
    rintro rfl
    exact ha (by rw [map_zero, zero_div])
  rcases hk with ⟨w, hw⟩ | hv
  · rcases le_total (w.intValuation b) (w.intValuation c) with h | h
    · exact Or.inl (eventualBall_fraction A b c hc' (fixed_fraction_norm_le A hw b c hb' hc' h))
    · exact Or.inr (by rw [inv_div]; exact eventualBall_fraction A c b hb' (fixed_fraction_norm_le A hw c b hc' hb' h))
  · refine Or.inl (eventualBall_fraction A b c hc' ?_)
    filter_upwards [hv b hb', hv c hc'] with i hb hc
    exact ((member_norm_spec A i).2.2.1 _ _).trans (by rw [hb.1, hc.2, one_mul])

open scoped WithZero in
private def orderValuation (H : Type u) [Field H] : Valuation (HorizontalField H) ℤᵐ⁰ :=
  (Valued.v (R := LaurentSeries H)).comap (HorizontalField.toLaurentSeries H).toRingHom

private theorem horizontalNorm_lt_one_iff (A : AdmissibleFamily M ρ) (f : HorizontalField H) :
    horizontalNorm H ρ f < 1 ↔ orderValuation H f < 1 := by
  by_cases hf : f = 0
  · simp only [hf, horizontalNorm, ite_true, map_zero, zero_lt_one]
  have hval := TauCeti.LaurentSeries.valuation_eq_exp_neg_order
    ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr hf)
  change _ ↔ Valued.v (HorizontalField.toLaurentSeries H f) < 1
  rw [hval, WithZero.exp_lt_one_iff, neg_lt_zero]
  simpa only [horizontalNorm, ite_eq_right hf] using zpow_lt_one_iff_right_of_lt_one₀ A.hρ₀ A.hρ₁

private theorem orderValuation_le_one (A : AdmissibleFamily M ρ) (f : HorizontalField H)
    (hf : horizontalNorm H ρ f ≤ 1) : orderValuation H f ≤ 1 := by
  by_cases hz : f = 0
  · rw [hz, map_zero]; exact zero_le_one
  have ho := (zpow_le_one_iff_right_of_lt_one₀ A.hρ₀ A.hρ₁).mp
    (by simpa only [horizontalNorm, ite_eq_right hz] using hf)
  change Valued.v (HorizontalField.toLaurentSeries H f) ≤ 1
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order
    ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr hz),
    WithZero.exp_le_one_iff, neg_nonpos]
  exact ho

private theorem eventualBall_of_orderValuation_lt_one (A : AdmissibleFamily M ρ)
    (f : HorizontalField H) (hf : orderValuation H f < 1) :
    f ∈ (eventualBall A).map (familyTestToHorizontal A).toRingHom := by
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  obtain ⟨x, hx⟩ := (show Function.Surjective π from (familyTestToHorizontal_spec A).2.1) f
  have hn := (horizontalNorm_lt_one_iff A f).mpr hf
  refine ⟨x, ?_, hx⟩
  exact (eventually_norm_lt_of_boundary A x zero_lt_one (hx ▸ hn)).mono (fun _ h ↦ h.le)

private theorem orderValuation_le_one_of_eventualBall (A : AdmissibleFamily M ρ)
    (f : HorizontalField H) (hf : f ∈ (eventualBall A).map (familyTestToHorizontal A).toRingHom) :
    orderValuation H f ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := hf
  change ∀ᶠ i in cofinite, A.memberNorm i (x.val.val i) ≤ 1 at hx
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at hx
  obtain ⟨N, hN⟩ := hx
  have hsmall : BoundedProduct.norm (A.tail N) (tailRingHom A N x).val ≤ 1 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hi : (tailRingHom A N x).val.val i = x.val.val (i + N) := tail_proj A N x i
    rw [hi]
    exact hN (i + N) (Nat.le_add_left ..)
  apply orderValuation_le_one A
  exact (congrArg (horizontalNorm H ρ) (tail_boundary A N x)).symm.le.trans
    ((boundary_norm_le (A.tail N) (tailRingHom A N x)).trans hsmall)

private theorem orderValuation_one_decomposition (f : HorizontalField H) (hf : orderValuation H f = 1) :
    ∃ a : H, a ≠ 0 ∧ orderValuation H (f - algebraMap H (HorizontalField H) a) < 1 := by
  have hle : Valued.v (R := LaurentSeries H) (HorizontalField.toLaurentSeries H f) ≤ 1 := hf.le
  obtain ⟨g, hg⟩ := (LaurentSeries.val_le_one_iff_eq_coe H _).mp hle
  let a := PowerSeries.constantCoeff g
  have hf' : f = HorizontalField.ofPowerSeries H g := (HorizontalField.toLaurentSeries H).injective hg.symm
  have hne : a ≠ 0 := by
    intro ha
    have hsmall := (TauCeti.LaurentSeries.valuation_coe_lt_one_iff (g := g)).mpr ha
    exact (not_lt_of_ge hf.ge) ((congrArg (Valued.v (R := LaurentSeries H)) hg).symm.le.trans_lt hsmall)
  refine ⟨a, hne, ?_⟩
  rw [hf', HorizontalField.algebraMap_eq, ← map_sub]
  apply (TauCeti.LaurentSeries.valuation_coe_lt_one_iff (g := g - PowerSeries.C a)).mpr
  rw [map_sub, PowerSeries.constantCoeff_C, sub_self]

private theorem orderValuation_constant (a : H) (ha : a ≠ 0) :
    orderValuation H (algebraMap H (HorizontalField H) a) = 1 := by
  exact TauCeti.LaurentSeries.valuation_coe_of_isUnit
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [PowerSeries.constantCoeff_C]; exact isUnit_iff_ne_zero.mpr ha))

/-- The image of the eventual unit ball is a valuation ring of the horizontal field. -/
private def eventualBall_valuationSubring (A : AdmissibleFamily M ρ)
    (hk : (∃ w, IsFixedPlaceFamily A w) ∨ IsVaryingResidueCharFamily A) :
    ValuationSubring (HorizontalField H) where
  toSubring := (eventualBall A).map (familyTestToHorizontal A).toRingHom
  mem_or_inv_mem' f := by
    let B := (eventualBall A).map (familyTestToHorizontal A).toRingHom
    change f ∈ B ∨ f⁻¹ ∈ B
    rcases lt_trichotomy (orderValuation H f) 1 with h | h | h
    · exact Or.inl (eventualBall_of_orderValuation_lt_one A f h)
    · obtain ⟨a, ha, hd⟩ := orderValuation_one_decomposition f h
      rcases eventualBall_constant_or_inv A hk a ha with hc | hc
      · exact Or.inl ((sub_add_cancel f _).subst (B.add_mem (eventualBall_of_orderValuation_lt_one A _ hd) hc))
      · refine Or.inr ((sub_add_cancel f⁻¹ _).subst (B.add_mem (eventualBall_of_orderValuation_lt_one A _ ?_) hc))
        let C := algebraMap H (HorizontalField H)
        have hf : f ≠ 0 := fun hf ↦ by simp only [hf, map_zero, zero_ne_one] at h
        have heq : f⁻¹ - C a⁻¹ = -(f⁻¹ * C a⁻¹ * (f - C a)) := by
          rw [map_inv₀]
          field_simp [hf, (map_ne_zero_iff _ (RingHom.injective C)).mpr ha]
          ring
        rw [heq, Valuation.map_neg, map_mul, map_mul, map_inv₀, h, inv_one, orderValuation_constant _ (inv_ne_zero ha),
          one_mul, one_mul]
        exact hd
    · refine Or.inr (eventualBall_of_orderValuation_lt_one A _ ?_)
      rwa [map_inv₀, inv_lt_one₀ (zero_lt_one.trans h)]

private theorem eventualBall_valuation_lt (A : AdmissibleFamily M ρ)
    (hk : (∃ w, IsFixedPlaceFamily A w) ∨ IsVaryingResidueCharFamily A) {x y : HorizontalField H}
    (hxy : orderValuation H x < orderValuation H y) :
    (eventualBall_valuationSubring A hk).valuation x < (eventualBall_valuationSubring A hk).valuation y := by
  let B := eventualBall_valuationSubring A hk
  have hy : y ≠ 0 := fun hy ↦ by rw [hy, map_zero] at hxy; exact not_lt_zero hxy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy)
  apply (div_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).mp
  rw [← map_div₀, ← B.mem_nonunits_iff, B.mem_nonunits_iff_or]
  refine Or.inr fun hi ↦ ?_
  have hi' := orderValuation_le_one_of_eventualBall A _ hi
  have hh : orderValuation H (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))]
    exact hxy
  rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)))] at hi'
  exact (not_lt_of_ge hi') hh

private theorem rational_tail_of_eventual_ratios (A : AdmissibleFamily M ρ) (N : ℕ)
    (num : Finset (FamilyTestRing A)) (den : FamilyTestRing A) (hu : IsUnit (tailRingHom A N den))
    (h : ∀ f ∈ num,
      tailRingHom A N f * (hu.unit⁻¹ : (FamilyTestRing (A.tail N))ˣ).val ∈ eventualBall (A.tail N)) :
    ∃ (K : ℕ) (hv : IsUnit (tailRingHom A K den)), ∀ f ∈ num,
      tailRingHom A K f * (hv.unit⁻¹ : (FamilyTestRing (A.tail K))ˣ).val ∈ familyTestPlus (A.tail K) := by
  let z (f : FamilyTestRing A) := tailRingHom A N f * (hu.unit⁻¹ : (FamilyTestRing (A.tail N))ˣ).val
  have hevent : ∀ᶠ i in cofinite, ∀ f ∈ num, (A.tail N).memberNorm i ((z f).val.val i) ≤ 1 :=
    (eventually_all_finset num).mpr (fun f hf ↦ h f hf)
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at hevent
  obtain ⟨L, hL⟩ := hevent
  let K := L + N
  let B := A.tail K
  have hK : N ≤ K := by omega
  let r := restrictTail A hK
  have hr (f : FamilyTestRing A) := restrictTail_tail A hK f
  have hv : IsUnit (tailRingHom A K den) := hr den ▸ hu.map r
  have huv : Units.map r hu.unit = hv.unit := Units.ext
    (((Units.coe_map (r : FamilyTestRing (A.tail N) →* FamilyTestRing B) hu.unit).trans
      (congrArg r hu.unit_spec)).trans ((hr den).trans hv.unit_spec.symm))
  refine ⟨K, hv, fun f hf ↦ ?_⟩
  have hrz : r (z f) = tailRingHom A K f * (hv.unit⁻¹ : (FamilyTestRing B)ˣ).val := by
    have hinv : r (hu.unit⁻¹ : (FamilyTestRing (A.tail N))ˣ).val = (hv.unit⁻¹ : (FamilyTestRing B)ˣ).val :=
      ((Units.coe_map (r : FamilyTestRing (A.tail N) →* FamilyTestRing B) hu.unit⁻¹).symm.trans
        (congrArg Units.val (((Units.map (r : FamilyTestRing (A.tail N) →* FamilyTestRing B)).map_inv hu.unit).trans
          (congrArg Inv.inv huv))))
    exact (r.map_mul _ _).trans (congrArg₂ (· * ·) (hr f) hinv)
  rw [← hrz]
  change BoundedProduct.norm B (r (z f)).val ≤ 1
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  have hp := restrictTail_proj A hK (z f) i
  have hnorm {j k : ℕ} (hjk : j = k) {x : (A.member j).test.carrier} {y : (A.member k).test.carrier}
      (hxy : HEq x y) : A.memberNorm j x = A.memberNorm k y := by
    subst k
    exact congrArg (A.memberNorm j) (eq_of_heq hxy)
  exact (hnorm (by omega : i + K = i + (K - N) + N) hp).trans_le (hL _ (by omega) f hf)

private theorem rational_tail_of_boundary_ratios (A : AdmissibleFamily M ρ)
    (num : Finset (FamilyTestRing A)) (den : FamilyTestRing A)
    (hd : (familyTestToHorizontal A).toRingHom den ≠ 0)
    (h : let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
      ∀ f ∈ num, π f / π den ∈ (eventualBall A).map π) :
    ∃ (N : ℕ) (hu : IsUnit (tailRingHom A N den)), ∀ f ∈ num,
      tailRingHom A N f * (hu.unit⁻¹ : (FamilyTestRing (A.tail N))ˣ).val ∈ familyTestPlus (A.tail N) := by
  obtain ⟨N, hu⟩ := tail_isUnit_of_boundary_ne_zero A den hd
  let π₀ : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  let z (f : FamilyTestRing A) := tailRingHom A N f * (hu.unit⁻¹ : (FamilyTestRing (A.tail N))ˣ).val
  have hz (f : FamilyTestRing A) : (familyTestToHorizontal (A.tail N)).toRingHom (z f) =
      π₀ f / π₀ den := by
    let π : FamilyTestRing (A.tail N) →+* HorizontalField H := (familyTestToHorizontal (A.tail N)).toRingHom
    have hunit : π (hu.unit⁻¹ : (FamilyTestRing (A.tail N))ˣ).val = (π hu.unit.val)⁻¹ :=
      map_units_inv π hu.unit
    have hden := congrArg Inv.inv ((show π (tailRingHom A N den) = _ from tail_boundary A N den))
    exact (π.map_mul (tailRingHom A N f) _).trans
      (congrArg₂ (· * ·) (tail_boundary A N f) ((hunit.trans (congrArg (fun d ↦ (π d)⁻¹) hu.unit_spec)).trans hden))
  refine rational_tail_of_eventual_ratios A N num den hu (fun f hf ↦ ?_)
  obtain ⟨g, hg, hπ⟩ := h f hf
  have hgt : tailRingHom A N g ∈ eventualBall (A.tail N) := by
    change ∀ᶠ i in cofinite, A.memberNorm i (g.val.val i) ≤ 1 at hg
    change ∀ᶠ i in cofinite, (A.tail N).memberNorm i ((tailRingHom A N g).val.val i) ≤ 1
    filter_upwards [(tail_tendsto N).eventually hg] with i hi
    have hp : (tailRingHom A N g).val.val i = g.val.val (i + N) := tail_proj A N g i
    rwa [hp]
  exact eventualBall_of_boundary_eq _ ((hz f).trans (hπ.symm.trans (tail_boundary A N g).symm)) hgt

end RationalTail

/-! ### Lifting a standard étale point

Work in a standard étale neighbourhood of the kernel of the section. The simple root
and the inverse derivative both lift to the family ring as elements. Multiplication by
a tail idempotent makes the two errors small enough for a contraction in that ring.
After the correction, the least-order unit criterion inverts the denominators on a tail. -/

section TailLifting

open Filter Topology Polynomial

/-- A polynomial has a continuous divided difference, including on the diagonal. -/
private theorem continuous_divided_difference {R : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (f : R[X]) :
    ∃ D : R × R → R, Continuous D ∧ (∀ x y, eval x f - eval y f = D (x, y) * (x - y)) ∧
      ∀ x, D (x, x) = eval x (derivative f) := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨fun _ ↦ 0, continuous_const, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨D, hD, he, hd⟩ := hp
    obtain ⟨E, hE, hf, hc⟩ := hq
    refine ⟨D + E, hD.add hE, fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [eval_add, eval_add, Pi.add_apply, add_mul, ← he, ← hf]
      abel
    · rw [Pi.add_apply, hd, hc, map_add, eval_add]
  | monomial n a h =>
    obtain ⟨D, hD, he, hd⟩ := h
    let p := C a * X ^ n
    have hp : Continuous fun x ↦ eval x p := by
      simpa only [coe_aeval_eq_eval] using (p.continuous_aeval (A := R))
    refine ⟨fun z ↦ D z * z.1 + eval z.2 p, (hD.mul continuous_fst).add (hp.comp continuous_snd),
      fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [pow_succ, ← mul_assoc, eval_mul, eval_mul (x := y), eval_X, eval_X]
      change eval x p * x - eval y p * y = (D (x, y) * x + eval y p) * (x - y)
      have h : eval x p - eval y p = D (x, y) * (x - y) := he x y
      linear_combination x * h
    · dsimp only
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, eval_add, hd]
      rw [eval_mul (q := X), eval_X]

/-- A fixed point on the closed part of a fibre where the Lipschitz constant is at most 1/2. -/
private theorem fixed_in_fibre {R : Type u} [MetricSpace R] [CompleteSpace R]
    (x : R) (s : Set R) (hs : IsClosed s) (hx : x ∈ s)
    (r : ℝ) (hr : 0 < r) (F : R → R) (hF : Set.MapsTo F s s)
    (hsmall : dist (F x) x ≤ r / 2)
    (hlip : ∀ y ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r,
      dist (F y) (F z) ≤ 1 / 2 * dist y z) :
    ∃ y ∈ s, F y = y := by
  have hx' := Metric.mem_closedBall_self (x := x) hr.le
  have hm : Set.MapsTo F (s ∩ Metric.closedBall x r) (s ∩ Metric.closedBall x r) := by
    rintro y ⟨hy, hy'⟩
    refine ⟨hF hy, (dist_triangle (F y) (F x) x).trans ?_⟩
    have h := hlip y hy' x hx'
    have : dist y x ≤ r := hy'
    linarith
  have hc : ContractingWith ⟨1 / 2, by norm_num⟩ (hm.restrict _ _ _) :=
    ⟨by change (1 : ℝ) / 2 < 1; norm_num, LipschitzWith.of_dist_le_mul fun y z ↦ hlip y y.property.2 z z.property.2⟩
  obtain ⟨y, hy, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (hs.inter Metric.isClosed_closedBall).isComplete hm hc (x := x) ⟨hx, hx'⟩ (edist_ne_top _ _)
  exact ⟨y, hy.1, hfix⟩

/-- Freeze the inverse derivative at the given point, then truncate the correction so the
constant and linear errors are small. The iteration stays in the prescribed fibre. -/
private theorem corrected_root {R K : Type u} [NormedCommRing R] [CompleteSpace R]
    [Field K] [TopologicalSpace K] [T2Space K] (π : R →+* K) (hπ : Continuous π)
    (f : R[X]) (x b : R) (hf : π (eval x f) = 0) (hb : π (1 - b * eval x (derivative f)) = 0)
    (p : ℕ → R) (hp : ∀ n, ‖p n‖ ≤ 1) (hi : ∀ n, IsIdempotentElem (p n))
    (ht : ∀ a, π a = 0 → Tendsto (fun n ↦ p n * a) atTop (𝓝 0)) :
    ∃ n y, π y = π x ∧ p n * (b * eval y f) = 0 := by
  obtain ⟨D, hD, he, hd⟩ := continuous_divided_difference f
  let L := fun z ↦ 1 - b * D z
  have hL : Continuous L := continuous_const.sub (continuous_const.mul hD)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hL.continuousAt (x := (x, x)))
    (1 / 4) (by norm_num)
  have hl : π (L (x, x)) = 0 := by dsimp only [L]; rwa [hd]
  have hx : π (b * eval x f) = 0 := by rw [map_mul, hf, mul_zero]
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp (ht _ hl) (1 / 4) (by norm_num)).and
    (Metric.tendsto_nhds.mp (ht _ hx) (δ / 2 / 2) (by positivity))).exists
  rw [dist_zero_right] at hn hn'
  let F := fun y ↦ x + p n * (y - x - b * eval y f)
  have hmap : Set.MapsTo F {y | π y = π x} {y | π y = π x} := by
    intro y hy
    have hxy : π (eval y f) = π (eval x f) := by
      rw [← sub_eq_zero, ← map_sub, he, map_mul, map_sub, show π y = π x from hy,
        sub_self, mul_zero]
    change π (F y) = π x
    dsimp only [F]
    rw [map_add, map_mul, map_sub, map_sub, map_mul, hxy, hf, show π y = π x from hy,
      sub_self, mul_zero, sub_zero, mul_zero, add_zero]
  have hs : dist (F x) x ≤ δ / 2 / 2 := by
    simpa only [F, dist_eq_norm, add_sub_cancel_left, sub_self, zero_sub, mul_neg, norm_neg]
      using hn'.le
  have hlip (y) (hy : y ∈ Metric.closedBall x (δ / 2)) (z) (hz : z ∈ Metric.closedBall x (δ / 2)) :
      dist (F y) (F z) ≤ 1 / 2 * dist y z := by
    have hdist : dist (y, z) (x, x) < δ := by
      rw [Prod.dist_eq]
      exact (max_le (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hz)).trans_lt
        (half_lt_self hδ)
    have hsmall : ‖p n * L (y, z)‖ ≤ 1 / 2 := by
      have h := hclose hdist
      rw [dist_eq_norm] at h
      calc
        _ = ‖p n * (L (y, z) - L (x, x)) + p n * L (x, x)‖ := by rw [mul_sub _ (L (y, z)), sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ 1 * (1 / 4) + 1 / 4 := add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul (hp n) h.le (norm_nonneg _) zero_le_one)) hn.le
        _ = _ := by norm_num
    have hdiff : F y - F z = p n * L (y, z) * (y - z) := by
      dsimp only [F, L]
      linear_combination -p n * b * he y z
    rw [dist_eq_norm, dist_eq_norm, hdiff]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  obtain ⟨y, hy, hfix⟩ := fixed_in_fibre x _ (isClosed_eq hπ continuous_const) rfl
    (δ / 2) (by positivity) F hmap hs hlip
  refine ⟨n, y, hy, ?_⟩
  dsimp only [F] at hfix
  linear_combination -p n * hfix + (y - x - b * eval y f) * (hi n).eq

@[instance_reducible] private def tailNormedRing (A : AdmissibleFamily M ρ) :
    NormedCommRing (FamilyTestRing A) :=
  { instCommRingFamilyTestRing A,
      (inferInstanceAs (MetricSpace (familyTestSubring A)) : MetricSpace (FamilyTestRing A)) with
    norm x := BoundedProduct.norm A x.val
    dist_eq x y := by
      show BoundedProduct.norm A (x.val - y.val) = BoundedProduct.norm A (-x.val + y.val)
      rw [add_comm, ← sub_eq_add_neg]
      exact (boundedProduct_metric_axioms A).2.1 _ _
    norm_mul_le x y := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have h := normalizedSpectralNorm_spec _ _ (A.isUnit_h i)
        ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
      exact (h.2.2.2.1 (x.val.val i) (y.val.val i)).trans
        (mul_le_mul (member_norm_le_sup A x.val i) (member_norm_le_sup A y.val i) (h.2.1 _)
          ((h.2.1 _).trans (member_norm_le_sup A x.val i))) }

attribute [local instance] tailNormedRing

private theorem exists_cutoff (A : AdmissibleFamily M ρ) (n : ℕ) :
    ∃ p : FamilyTestRing A, (familyTestToHorizontal A).toRingHom p = 1 ∧ ‖p‖ ≤ 1 ∧
      ∀ i, p.val.val i = if n ≤ i then 1 else 0 := by
  let v (i : ℕ) : (A.member i).test.carrier := if n ≤ i then 1 else 0
  have hv (i) : A.memberNorm i (v i) ≤ 1 := by
    dsimp only [v]
    split
    · exact (member_norm_le_sup A 1 i).trans (familyTestPlus_axioms A).1
    · rw [(member_norm_spec A i).2.2.2.2]; exact zero_le_one
  let q : BoundedProduct A := ⟨v, 1, hv⟩
  have hq : q - 1 ∈ vanishingIdeal A := by
    change Tendsto (fun i ↦ A.memberNorm i (v i - 1)) cofinite (𝓝 0)
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with i hi
    simp only [v, ite_eq_left hi, sub_self, (member_norm_spec A i).2.2.2.2]
  have hmem : q ∈ familyTestSubring A :=
    ⟨1, by rw [map_one]; exact (Ideal.Quotient.eq.mpr hq).symm⟩
  let p : FamilyTestRing A := ⟨q, hmem⟩
  refine ⟨p, ?_, csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hv), fun _ ↦ rfl⟩
  have he := ((familyTestToHorizontal_spec A).2.2 (p - 1)).mpr hq
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  change π (p - 1) = 0 at he
  rwa [map_sub, map_one, sub_eq_zero] at he

private theorem cutoff_tendsto (A : AdmissibleFamily M ρ) (p : ℕ → FamilyTestRing A)
    (hp : ∀ n i, (p n).val.val i = if n ≤ i then 1 else 0)
    (a : FamilyTestRing A) (ha : (familyTestToHorizontal A).toRingHom a = 0) :
    Tendsto (fun n ↦ p n * a) atTop (𝓝 0) := by
  have ht : Tendsto (fun i ↦ A.memberNorm i (a.val.val i)) cofinite (𝓝 0) :=
    ((familyTestToHorizontal_spec A).2.2 a).mp ha
  rw [Nat.cofinite_eq_atTop] at ht
  refine (Metric.tendsto_nhds (α := FamilyTestRing A)).mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (half_pos hε))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change BoundedProduct.norm A (p n * a).val ≤ _
  refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun i ↦ ?_)
  change A.memberNorm i ((p n).val.val i * a.val.val i) ≤ _
  rw [hp]
  split
  · rename_i h
    rw [one_mul]; exact (hN i (hn.trans h)).le
  · rw [zero_mul, (member_norm_spec A i).2.2.2.2]; exact (half_pos hε).le

private theorem root_on_factor (A : AdmissibleFamily M ρ) (f : (FamilyTestRing A)[X])
    (x b : FamilyTestRing A)
    (hf : (familyTestToHorizontal A).toRingHom (eval x f) = 0)
    (hb : (familyTestToHorizontal A).toRingHom ((1 : FamilyTestRing A) - b * eval x (derivative f)) = 0) :
    ∃ y d : FamilyTestRing A, (familyTestToHorizontal A).toRingHom y =
      (familyTestToHorizontal A).toRingHom x ∧ (familyTestToHorizontal A).toRingHom d ≠ 0 ∧
        d * eval y f = 0 := by
  choose p hπ hn hp using exists_cutoff A
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  have hi (n) : IsIdempotentElem (p n) := by
    apply family_ring_ext A
    intro i
    change (p n).val.val i * (p n).val.val i = (p n).val.val i
    rw [hp]
    split <;> simp
  have hcont : Continuous π := (familyTestToHorizontal A).continuous_toRingHom
  obtain ⟨n, y, hy, he⟩ := corrected_root π hcont
    f x b hf hb p hn hi (cutoff_tendsto A p hp)
  refine ⟨y, p n * b, hy, ?_, (mul_assoc _ _ _).trans he⟩
  change π (p n * b) ≠ 0
  change π (1 - b * eval x (derivative f)) = 0 at hb
  rw [map_sub, map_one, map_mul, sub_eq_zero] at hb
  rw [map_mul]
  exact mul_ne_zero (by rw [show π (p n) = 1 from hπ n]; exact one_ne_zero)
    (left_ne_zero_of_mul (hb.symm.trans_ne one_ne_zero))

end TailLifting

section EtaleLifting

open Polynomial

private theorem standard_lift {R E T K : Type u} [CommRing R] [CommRing E] [CommRing T]
    [Field K] [Algebra R E] [Algebra R T] [Algebra R K]
    (P : StandardEtalePresentation R E) (s : E →ₐ[R] K)
    (π : T →ₐ[R] K) (y : T) (hy : π y = s P.x) (h : P.HasMap y) :
    ∃ t : E →ₐ[R] T, ∀ z, π (t z) = s z := by
  let t := (P.lift y h).comp P.equivRing.toAlgHom
  have ht : π.comp t = s := by
    apply P.hom_ext
    simp only [AlgHom.comp_apply, t, AlgEquiv.coe_toAlgHom, P.equivRing_x,
      StandardEtalePair.lift_X, hy]
  exact ⟨t, AlgHom.congr_fun ht⟩

private theorem lift_standard_tail (A : AdmissibleFamily M ρ)
    (E : Type u) [CommRing E] [Algebra (FamilyTestRing A) E]
    [Algebra.IsStandardEtale (FamilyTestRing A) E]
    (s : @AlgHom (FamilyTestRing A) E (HorizontalField H) _ _ _ _
        (@RingHom.toAlgebra (FamilyTestRing A) (HorizontalField H) _ _
          (familyTestToHorizontal A).toRingHom)) :
    ∃ (N : ℕ)
      (t : @AlgHom (FamilyTestRing A) E (FamilyTestRing (A.tail N)) _ _ _ _
        (tailRingHom A N).toAlgebra),
        ∀ z : E, (familyTestToHorizontal (A.tail N)).toRingHom (t.toFun z) = s.toFun z := by
  let R := FamilyTestRing A
  let K := HorizontalField H
  let π : R →+* K := (familyTestToHorizontal A).toRingHom
  let : Algebra R K := π.toAlgebra
  have hπ : Function.Surjective π := (familyTestToHorizontal_spec A).2.1
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := E)
  have hs := P.hasMap.map s
  obtain ⟨x, hx⟩ := hπ (s P.x)
  have heval (y : R) (f : R[X]) : π (eval y f) = aeval (π y) f := by
    rw [← coe_aeval_eq_eval]
    exact (aeval_algebraMap_apply K y f).symm
  have hder : π (eval x (derivative P.f)) ≠ 0 := by
    rw [heval, hx]
    exact hs.isUnit_derivative_f.ne_zero
  obtain ⟨b, hb⟩ := hπ (π (eval x (derivative P.f)))⁻¹
  have hf : π (eval x P.f) = 0 := by rw [heval, hx]; exact hs.1
  have hlin : π (1 - b * eval x (derivative P.f)) = 0 := by
    rw [map_sub, map_one, map_mul, hb, inv_mul_cancel₀ hder, sub_self]
  obtain ⟨y, d, hy, hd, he⟩ := root_on_factor A P.f x b hf hlin
  have hg : π (eval y P.g) ≠ 0 := by
    rw [heval, show π y = π x from hy, hx]
    exact hs.2.ne_zero
  obtain ⟨N, hunit⟩ := tail_isUnit_of_boundary_ne_zero A (d * eval y P.g)
    (show π (d * eval y P.g) ≠ 0 by rw [map_mul]; exact mul_ne_zero hd hg)
  rw [map_mul, IsUnit.mul_iff] at hunit
  let T := FamilyTestRing (A.tail N)
  let : Algebra R T := (tailRingHom A N).toAlgebra
  let ψ : T →ₐ[R] K := { (familyTestToHorizontal (A.tail N)).toRingHom with
    commutes' := tail_boundary A N }
  have hmap (f : R[X]) : aeval (tailRingHom A N y) f = tailRingHom A N (eval y f) := by
    rw [← coe_aeval_eq_eval]
    exact aeval_algebraMap_apply T y f
  refine ⟨N, standard_lift P s ψ (tailRingHom A N y)
    ((tail_boundary A N y).trans (hy.trans hx)) ⟨?_, ?_⟩⟩
  · rw [hmap]
    apply hunit.1.mul_right_inj.mp
    rw [← map_mul, he, map_zero, mul_zero]
  · rw [hmap]
    exact hunit.2

end EtaleLifting

/-- Paper: Complete Lemma IV.1.3.1.1 (`iv:tail`), part 1 (existence), p. 384 ("Extension to all
but finitely many members"). Given a finite étale algebra `E` over `R = FamilyTestRing Fam`, any
section `s₀ : E →ₐ[R] H((h))` over `R / I = H((h))` extends to a section over the tail family
`Fam.tail N` after discarding finitely many indices. -/
theorem tail_section_exists (Fam : AdmissibleFamily M ρ)
    (E : Type u) [CommRing E] [Algebra (FamilyTestRing Fam) E]
    [Module.Finite (FamilyTestRing Fam) E] [Algebra.Etale (FamilyTestRing Fam) E]
    (s₀ : @AlgHom (FamilyTestRing Fam) E (HorizontalField H) _ _ _ _
        (@RingHom.toAlgebra (FamilyTestRing Fam) (HorizontalField H) _ _
          (familyTestToHorizontal Fam).toRingHom)) :
    ∃ (N : ℕ)
      (s : @AlgHom (FamilyTestRing Fam) E (FamilyTestRing (Fam.tail N)) _ _ _ _
        (tailRingHom Fam N).toAlgebra),
        ∀ e : E, (familyTestToHorizontal (Fam.tail N)).toRingHom (s.toFun e) = s₀.toFun e := by
  let R := FamilyTestRing Fam
  let K := HorizontalField H
  let : Algebra R K := (@RingHom.toAlgebra R K _ _ (familyTestToHorizontal Fam).toRingHom)
  let ψ : E →ₐ[R] K := s₀
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨g, hg, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker ψ)
  have hu : IsUnit (ψ g) := isUnit_iff_ne_zero.mpr (fun h ↦ hg (RingHom.mem_ker.mpr h))
  let ψ' : Localization.Away g →ₐ[R] K := IsLocalization.Away.liftAlgHom g hu
  obtain ⟨N, t, ht⟩ := lift_standard_tail Fam _ ψ'
  let : Algebra R (FamilyTestRing (Fam.tail N)) := (tailRingHom Fam N).toAlgebra
  refine ⟨N, t.comp (IsScalarTower.toAlgHom R E _), fun z ↦ ?_⟩
  exact (ht (algebraMap E (Localization.Away g) z)).trans
    (IsLocalization.Away.lift_eq g (g := ψ.toRingHom) hu z)

/-- Paper: Complete IV.1.3.1, p. 384 (admissibility / sheaf property of `R`, step 2). For either
a fixed-place family or a varying-residue-characteristic family, any finite rational covering of
`Spa(R, R⁺)` (covering all continuous valuations bounded by `1` on `R⁺` with `0 < v(u) < 1`,
in particular the `w`-adic refinement of the order valuation in the fixed-place case and the
order valuation in the varying case) has a member `(T_α, g_α)` whose rational domain contains an
entire cofinite tail `Fam.tail N` (i.e. `g_α` is a unit on `Fam.tail N` and each `f / g_α` lies
in `familyTestPlus (Fam.tail N)`). -/
theorem familyTest_rationalCover_contains_tail (Fam : AdmissibleFamily M ρ)
    (hkind : (∃ w : HeightOneSpectrum (𝓞 H), IsFixedPlaceFamily Fam w) ∨
      IsVaryingResidueCharFamily Fam)
    {α : Type*} [Fintype α] [Nonempty α]
    (num : α → Finset (FamilyTestRing Fam)) (den : α → FamilyTestRing Fam)
    (hunit : ∀ a : α, Ideal.span (insert (den a) (num a : Set (FamilyTestRing Fam))) = ⊤)
    (hcover : ∀ {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation (FamilyTestRing Fam) Γ₀),
      v.IsContinuous →
      (∀ r ∈ familyTestPlus Fam, v r ≤ 1) →
      v ⟨BoundedProduct.u Fam, by
        change Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.u Fam) ∈
          Set.range (familyBoundaryMap Fam)
        exact ⟨HorizontalField.ofPowerSeries H PowerSeries.X, (familyBoundaryMap_spec Fam).1⟩⟩ ≠ 0 →
      v ⟨BoundedProduct.u Fam, by
        change Ideal.Quotient.mk (vanishingIdeal Fam) (BoundedProduct.u Fam) ∈
          Set.range (familyBoundaryMap Fam)
        exact ⟨HorizontalField.ofPowerSeries H PowerSeries.X, (familyBoundaryMap_spec Fam).1⟩⟩ < 1 →
      ∃ a : α, v (den a) ≠ 0 ∧ ∀ r ∈ num a, v r ≤ v (den a)) :
    ∃ (a : α) (N : ℕ) (hu : IsUnit (tailRingHom Fam N (den a))),
      ∀ r ∈ num a,
        tailRingHom Fam N r * (hu.unit⁻¹ : (FamilyTestRing (Fam.tail N))ˣ).val ∈
          familyTestPlus (Fam.tail N) := by
  let B := eventualBall_valuationSubring Fam hkind
  let π : FamilyTestRing Fam →+* HorizontalField H := (familyTestToHorizontal Fam).toRingHom
  let v := B.valuation.comap π
  have hv0 : (orderValuation H).IsContinuous := by
    have hcont := Valued.continuous_valuation_of_surjective (LaurentSeries.valuation_surjective H)
    exact (Valuation.isContinuous_of_continuous hcont).comap
      (show Continuous (HorizontalField.toLaurentSeries H) from continuous_id)
  have hv : v.IsContinuous := (hv0.of_lt_imp_lt (v := B.valuation)
    (fun x hx ↦ (Valuation.zero_iff _).mpr ((Valuation.zero_iff _).mp hx))
    (fun _ _ ↦ eventualBall_valuation_lt Fam hkind)).comap (familyTestToHorizontal Fam).continuous_toRingHom
  have hvplus : ∀ f ∈ familyTestPlus Fam, v f ≤ 1 := by
    intro f hf
    apply (B.valuation_le_one_iff _).mpr
    refine ⟨f, ?_, rfl⟩
    change ∀ᶠ i in Filter.cofinite, Fam.memberNorm i (f.val.val i) ≤ 1
    exact Filter.Eventually.of_forall (fun i ↦ (member_norm_le_sup Fam f.val i).trans hf)
  let x : FamilyTestRing Fam := ⟨BoundedProduct.u Fam,
    ⟨HorizontalField.ofPowerSeries H PowerSeries.X, (familyBoundaryMap_spec Fam).1⟩⟩
  have hx : π x = HorizontalField.ofPowerSeries H PowerSeries.X :=
    (familyBoundaryMap_spec Fam).2.2.2 (((familyTestToHorizontal_spec Fam).1 x).trans (familyBoundaryMap_spec Fam).1.symm)
  have hval : orderValuation H (π x) < 1 := by
    rw [hx]
    exact (TauCeti.LaurentSeries.valuation_coe_lt_one_iff (g := PowerSeries.X)).mpr PowerSeries.constantCoeff_X
  have hx0 : v x ≠ 0 := by
    change B.valuation (π x) ≠ 0
    apply (Valuation.ne_zero_iff _).mpr
    rw [hx]
    exact (map_ne_zero_iff _ (fun _ _ h ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := H) h)).mpr
      PowerSeries.X_ne_zero
  have hx1 : v x < 1 := by
    change B.valuation (π x) < 1
    exact (eventualBall_valuation_lt Fam hkind (y := 1) (hval.trans_eq (map_one _).symm)).trans_eq (map_one _)
  obtain ⟨a, ha, hnum⟩ := hcover v hv hvplus hx0 hx1
  have hden : π (den a) ≠ 0 := fun h ↦ ha ((congrArg B.valuation h).trans (map_zero _))
  refine ⟨a, rational_tail_of_boundary_ratios Fam (num a) (den a) hden ?_⟩
  change ∀ f ∈ num a, π f / π (den a) ∈ (eventualBall Fam).map π
  intro f hf
  apply (B.valuation_le_one_iff _).mp
  have hp : 0 < B.valuation (π (den a)) := pos_iff_ne_zero.mpr ha
  have hle : B.valuation (π f) ≤ B.valuation (π (den a)) := hnum f hf
  exact (map_div₀ B.valuation (π f) (π (den a))).le.trans ((div_le_one₀ hp).mpr hle)

/-- Paper: Complete IV.1.3.1, p. 384. Distinct rational primes give the residue
characteristics of the successive members at every normalized rank-one point. -/
@[expose] def DistinctPlaces (A : AdmissibleFamily M ρ) : Prop :=
  ∃ p : ℕ → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧
    ∀ x : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ,
      x.seminorm (p i) < 1

section DistinctPrimeNorms

private theorem rankOne_int_le_one {B : Type u} [CommRing B]
    {S : UniformTateTest B} {v : S.carrier} (x : RankOneSpectrum S v ρ) (m : ℤ) :
    x.seminorm (m : S.carrier) ≤ 1 :=
  x.le_one_on_plus _ (intCast_mem S.plus m)

private theorem rankOne_nat_eq_one {B : Type u} [CommRing B]
    {S : UniformTateTest B} {v : S.carrier} (x : RankOneSpectrum S v ρ)
    {p n : ℕ} (hp : x.seminorm (p : S.carrier) < 1) (hcop : p.Coprime n) :
    x.seminorm (n : S.carrier) = 1 := by
  have hle := rankOne_int_le_one x (n : ℤ)
  rw [Int.cast_natCast] at hle
  refine hle.antisymm (le_of_not_gt (fun hn ↦ ?_))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg x.seminorm _) hp
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (sub_pos.mpr hn)).exists
  let r := p ^ k
  have hc : r.Coprime n := hcop.pow_left k
  have hpn : (1 : S.carrier) = (r : S.carrier) * (Nat.gcdA r n : S.carrier) +
      (n : S.carrier) * (Nat.gcdB r n : S.carrier) := by
    have hh : (1 : ℤ) = (r : ℤ) * Nat.gcdA r n + (n : ℤ) * Nat.gcdB r n := by
      rw [← Nat.cast_one, ← hc.gcd_eq_one, Nat.gcd_eq_gcd_ab]
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : S.carrier)) hh
  have hbound (s : ℕ) (m : ℤ) :
      x.seminorm ((s : S.carrier) * (m : S.carrier)) ≤ x.seminorm (s : S.carrier) := by
    rw [map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (rankOne_int_le_one x m)
  have hsum := (map_add_le_add x.seminorm _ _).trans
    (add_le_add (hbound r (Nat.gcdA r n)) (hbound n (Nat.gcdB r n)))
  rw [← hpn, map_one] at hsum
  dsimp only [r] at hsum
  rw [Nat.cast_pow, map_pow] at hsum
  linarith

end DistinctPrimeNorms

/-- Paper: Complete IV.1.3.1, p. 384. With pairwise distinct residue characteristics,
every nonzero integral constant and its inverse eventually have norm one. -/
theorem distinct_eventual (A : AdmissibleFamily M ρ) (h : DistinctPlaces A) :
    IsVaryingResidueCharFamily A := by
  obtain ⟨p, hpinj, hp⟩ := h
  intro b hb
  let n := (Algebra.norm ℤ b).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hb)
  obtain ⟨c, hc⟩ : b ∣ (n : 𝓞 H) := by
    dsimp only [n]
    rw [← Ideal.absNorm_span_singleton, ← Ideal.mem_span_singleton]
    exact Ideal.absNorm_mem _
  have hlarge : ∀ᶠ i in Filter.cofinite, n < p i :=
    (Set.Finite.preimage hpinj.injOn (Set.finite_Iic n)).eventually_cofinite_notMem.mono
      (fun i hi ↦ lt_of_not_ge hi)
  have hone := ((A.cond_a 1 one_ne_zero).2.1).eventually_const_lt
    (show (0 : ℝ) < 1 by exact zero_lt_one)
  filter_upwards [hlarge, (A.cond_a b hb).1, hone] with i hi hu hpos
  let S := (A.member i).test
  let v := (A.member i).pt.coord 1
  let a := S.algebraMapB b
  have hspec : Nonempty (RankOneSpectrum S v ρ) := by
    by_contra! hempty
    have hr : Set.range (fun x : RankOneSpectrum S v ρ ↦ x.seminorm (S.algebraMapB 1)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨x, _⟩ ↦ hempty.false x)
    change 0 < sSup (Set.range (fun x : RankOneSpectrum S v ρ ↦ x.seminorm (S.algebraMapB 1))) at hpos
    rw [hr, Real.sSup_empty] at hpos
    exact lt_irrefl _ hpos
  have ha (x : RankOneSpectrum S v ρ) : x.seminorm a = 1 := by
    have hcop := (hp i).1.coprime_iff_not_dvd.mpr (fun hd ↦ (not_le_of_gt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd))
    have hm := rankOne_nat_eq_one x ((hp i).2 x) hcop
    have hbc : (n : S.carrier) = a * S.algebraMapB c := by
      simpa only [map_natCast, map_mul] using congrArg S.algebraMapB hc
    rw [hbc, map_mul] at hm
    have hle := x.le_one_on_plus a (S.map_mem_plus b)
    refine hle.antisymm ?_
    calc
      1 = x.seminorm a * x.seminorm (S.algebraMapB c) := hm.symm
      _ ≤ x.seminorm a := mul_le_of_le_one_right (apply_nonneg _ _) (x.le_one_on_plus _ (S.map_mem_plus c))
  have hainv (x : RankOneSpectrum S v ρ) : x.seminorm (Ring.inverse a) = 1 := by
    have hh := congrArg x.seminorm (Ring.mul_inverse_cancel a hu)
    rwa [map_mul, map_one, ha, one_mul] at hh
  have hnorm (z : S.carrier) (hz : ∀ x : RankOneSpectrum S v ρ, x.seminorm z = 1) :
      A.memberNorm i z = 1 := by
    have hr : Set.range (fun x : RankOneSpectrum S v ρ ↦ x.seminorm z) = {1} := by
      ext t
      constructor
      · rintro ⟨x, rfl⟩; exact Set.mem_singleton_iff.mpr (hz x)
      · intro ht
        obtain ⟨x⟩ := hspec
        exact ⟨x, (hz x).trans (Set.mem_singleton_iff.mp ht).symm⟩
    exact (congrArg sSup hr).trans (csSup_singleton 1)
  exact ⟨hnorm a ha, hnorm (Ring.inverse a) hainv⟩

/-- Sheafiness of Tau Ceti's presentation-indexed structure presheaf for every pair of
definition contained in the given ring of integral elements. This spells out the condition
of `Huber.IsSheafyForEveryPresentation` using its underlying presheaf. -/
@[expose] def IsSheafyWithIntegralElements {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Huber.IsHuberRing A] (Aplus : Subring A) : Prop :=
  Huber.IsRingOfIntegralElements Aplus ∧
    ∀ (P : Huber.PairOfDefinition A), P.ringOfDefinition ≤ Aplus →
      Presheaf.IsSheaf (_root_.Opens.grothendieckTopology
        ↥(ValuationSpectrum.spa Aplus)) (ValuationSpectrum.presentationLimitPresheaf P Aplus)

/-! ### Boundary points of the family spectrum

A point outside every member kills each finite-support idempotent. Its support is
closed, so it also kills the vanishing ideal. The valuation subring given by the
eventual unit ball then forces the traces of any two opens on this boundary to be
comparable. -/

section BoundaryPoints

open ValuationSpectrum Filter Topology _root_.TopologicalSpace
attribute [local instance] tailNormedRing

private def cut (A : AdmissibleFamily M ρ) (n : ℕ) : FamilyTestRing A :=
  (exists_cutoff A n).choose

private theorem cut_apply (A : AdmissibleFamily M ρ) (n i : ℕ) :
    (cut A n).val.val i = if n ≤ i then 1 else 0 :=
  (exists_cutoff A n).choose_spec.2.2 i

private def single (A : AdmissibleFamily M ρ) (i : ℕ) := cut A i - cut A (i + 1)

private theorem single_apply (A : AdmissibleFamily M ρ) (i j : ℕ) :
    (single A i).val.val j = if i = j then 1 else 0 := by
  change (cut A i).val.val j - (cut A (i + 1)).val.val j = _
  rw [cut_apply, cut_apply]
  split_ifs <;> first | omega | simp

private theorem single_idem (A : AdmissibleFamily M ρ) (i : ℕ) : IsIdempotentElem (single A i) := by
  apply family_ring_ext A
  intro j
  change (single A i).val.val j * (single A i).val.val j = _
  change _ = (single A i).val.val j
  rw [single_apply]
  split <;> simp

private def unitLocus {R : Type u} [CommRing R] [TopologicalSpace R] (L : Subring R) (e : R) :
    Opens ↥(spa L) := ⟨_, isOpen_setOf_notMem_supp L e⟩

private theorem mem_unitLocus {R : Type u} [CommRing R] [TopologicalSpace R] {L : Subring R}
    {e : R} {v : ↥(spa L)} : v ∈ unitLocus L e ↔ v.val.valuation e ≠ 0 := by
  change e ∉ v.val.supp ↔ _
  rw [supp_eq_valuation_supp, Valuation.mem_supp_iff]

private theorem mem_complement {R : Type u} [CommRing R] [TopologicalSpace R] {L : Subring R}
    {e : R} (he : IsIdempotentElem e) {v : ↥(spa L)} :
    v ∈ unitLocus L (1 - e) ↔ v ∉ unitLocus L e := by
  rw [mem_unitLocus, mem_unitLocus, not_not]
  constructor
  · intro h
    have h0 : v.val.valuation (1 - e) * v.val.valuation e = 0 := by
      rw [← map_mul, sub_mul, one_mul, he.eq, sub_self, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left h
  · intro h h'
    have := v.val.valuation.map_add (1 - e) e
    rw [sub_add_cancel, map_one] at this
    simp only [h, h', max_self, not_le.mpr zero_lt_one] at this

private theorem boundary_cut (A : AdmissibleFamily M ρ)
    (v : ↥(spa (familyTestPlus A))) (hv : ∀ i, v ∉ unitLocus (familyTestPlus A) (single A i))
    (n : ℕ) : v.val.valuation (cut A n) = 1 := by
  induction n with
  | zero =>
    have h : cut A 0 = 1 := by
      apply family_ring_ext A
      intro i
      exact (cut_apply A 0 i).trans (ite_eq_left (Nat.zero_le _))
    rw [h, map_one]
  | succ n h =>
    have hz := hv n
    rw [mem_unitLocus, not_not] at hz
    have hl : v.val.valuation (cut A n - cut A (n + 1)) = 0 := hz
    have he := v.val.valuation.map_eq_of_sub_lt (x := cut A n) (y := cut A (n + 1))
      (by rw [← neg_sub, Valuation.map_neg, hl, h]; exact zero_lt_one)
    exact he.trans h

private theorem boundary_vanish (A : AdmissibleFamily M ρ)
    (v : ↥(spa (familyTestPlus A))) (hv : ∀ i, v ∉ unitLocus (familyTestPlus A) (single A i))
    (a : FamilyTestRing A) (ha : (familyTestToHorizontal A).toRingHom a = 0) :
    v.val.valuation a = 0 := by
  have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp v.property).1
  have ht := cutoff_tendsto A (cut A) (cut_apply A) a ha
  have ht' : Tendsto (fun n ↦ a - cut A n * a) atTop (𝓝 a) :=
    by simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub ht
  apply (Valuation.mem_supp_iff _ _).mp
  apply hc.isClosed_supp.mem_of_tendsto ht'
  apply Eventually.of_forall
  intro n
  change a - cut A n * a ∈ v.val.valuation.supp
  rw [Valuation.mem_supp_iff, ← one_sub_mul]
  have he : IsIdempotentElem (cut A n) := by
    apply family_ring_ext A
    intro i
    change (cut A n).val.val i * (cut A n).val.val i = (cut A n).val.val i
    rw [cut_apply]; split <;> simp
  have hz : v.val.valuation (1 - cut A n) = 0 := by
    have hh := congrArg v.val.valuation (show (1 - cut A n) * cut A n = 0 by
      rw [sub_mul, one_mul, he.eq, sub_self])
    rwa [map_mul, boundary_cut A v hv, mul_one, map_zero] at hh
  rw [map_mul, hz, zero_mul]

private theorem boundary_le (A : AdmissibleFamily M ρ)
    (v : ↥(spa (familyTestPlus A))) (hv : ∀ i, v ∉ unitLocus (familyTestPlus A) (single A i))
    (a b : FamilyTestRing A) (h : ∃ z ∈ eventualBall A,
      (familyTestToHorizontal A).toRingHom (a - z * b) = 0) :
    v.val.valuation a ≤ v.val.valuation b := by
  obtain ⟨z, hz, he⟩ := h
  change ∀ᶠ i in cofinite, A.memberNorm i (z.val.val i) ≤ 1 at hz
  rw [Nat.cofinite_eq_atTop, eventually_atTop] at hz
  obtain ⟨n, hn⟩ := hz
  have hm : cut A n * z ∈ familyTestPlus A := by
    change BoundedProduct.norm A (cut A n * z).val ≤ 1
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun i ↦ ?_)
    change A.memberNorm i ((cut A n).val.val i * z.val.val i) ≤ _
    rw [cut_apply]
    split
    · rw [one_mul]; exact hn i (by assumption)
    · rw [zero_mul, (member_norm_spec A i).2.2.2.2]; exact zero_le_one
  have hle := valuation_le_one_of_mem_spa v.property hm
  rw [map_mul, boundary_cut A v hv, one_mul] at hle
  have hh := v.val.valuation.map_add (a - z * b) (z * b)
  rw [sub_add_cancel, boundary_vanish A v hv _ he, map_mul] at hh
  exact hh.trans (max_le zero_le (mul_le_of_le_one_left zero_le hle))

private def offMembers (A : AdmissibleFamily M ρ) : Set ↥(spa (familyTestPlus A)) :=
  {v | ∀ i, v ∉ unitLocus (familyTestPlus A) (single A i)}

private theorem boundary_total (A : AdmissibleFamily M ρ)
    (hk : (∃ w, IsFixedPlaceFamily A w) ∨ IsVaryingResidueCharFamily A)
    (a b : FamilyTestRing A) :
    (∀ v ∈ offMembers A, v.val.valuation a ≤ v.val.valuation b) ∨
    (∀ v ∈ offMembers A, v.val.valuation b ≤ v.val.valuation a) := by
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  by_cases hb : π b = 0
  · exact Or.inr fun v hv ↦ (boundary_vanish A v hv b hb).le.trans zero_le
  by_cases ha : π a = 0
  · exact Or.inl fun v hv ↦ (boundary_vanish A v hv a ha).le.trans zero_le
  rcases (eventualBall_valuationSubring A hk).mem_or_inv_mem (π a / π b) with h | h
  · obtain ⟨z, hz, he⟩ := (show π a / π b ∈ (eventualBall A).map π from h)
    left
    refine fun v hv ↦ boundary_le A v hv a b ⟨z, hz, ?_⟩
    change π (a - z * b) = 0
    rw [map_sub, map_mul, he, div_mul_cancel₀ _ hb, sub_self]
  · rw [inv_div] at h
    obtain ⟨z, hz, he⟩ := (show π b / π a ∈ (eventualBall A).map π from h)
    right
    refine fun v hv ↦ boundary_le A v hv b a ⟨z, hz, ?_⟩
    change π (b - z * a) = 0
    rw [map_sub, map_mul, he, div_mul_cancel₀ _ ha, sub_self]

private theorem boundary_positive (A : AdmissibleFamily M ρ)
    {v w : ↥(spa (familyTestPlus A))} (hv : v ∈ offMembers A) (hw : w ∈ offMembers A)
    {a : FamilyTestRing A} (ha : 0 < v.val.valuation a) : 0 < w.val.valuation a := by
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  have hn : π a ≠ 0 := fun h ↦ ha.ne' (boundary_vanish A v hv a h)
  obtain ⟨b, hb⟩ := (show Function.Surjective π from (familyTestToHorizontal_spec A).2.1) (π a)⁻¹
  have hz : π (1 - a * b) = 0 := by rw [map_sub, map_one, map_mul, hb, mul_inv_cancel₀ hn, sub_self]
  have he := w.val.valuation.map_add (1 - a * b) (a * b)
  rw [sub_add_cancel, map_one, boundary_vanish A w hw _ hz, map_mul] at he
  by_contra! h
  rw [le_antisymm h zero_le, zero_mul, max_self] at he
  exact not_le_of_gt zero_lt_one he

private theorem crossing_inequality (A : AdmissibleFamily M ρ)
    (_P : Huber.PairOfDefinition (FamilyTestRing A))
    {v w : ↥(spa (familyTestPlus A))} (hv : v ∈ offMembers A) (hw : w ∈ offMembers A)
    (U : Opens ↥(spa (familyTestPlus A))) (h : v ∈ U) (h' : w ∉ U) :
    ∃ a b, v.val.valuation a ≤ v.val.valuation b ∧ 0 < v.val.valuation b ∧
      w.val.valuation b < w.val.valuation a := by
  by_contra! hn
  -- Boundary points have the same support, so it suffices to test basic opens of Spv.
  have hs : w ⤳ v := by
    apply (subtype_specializes_iff w v).mpr
    refine specializes_of_forall_mem_basicOpen fun a b hab ↦ ?_
    obtain ⟨hle, hne⟩ := (mem_basicOpen_iff_valuation a b v.val).mp hab
    have hb := pos_iff_ne_zero.mpr hne
    exact (mem_basicOpen_iff_valuation a b w.val).mpr
      ⟨hn a b hle hb, (boundary_positive A hv hw hb).ne'⟩
  exact h' (hs.mem_open U.isOpen h)

/-- The traces of opens on the boundary form a chain, also for opens omitting the
refinement of the order valuation. -/
private theorem boundary_chain (A : AdmissibleFamily M ρ)
    (hk : (∃ w, IsFixedPlaceFamily A w) ∨ IsVaryingResidueCharFamily A)
    (P : Huber.PairOfDefinition (FamilyTestRing A)) (U V : Opens ↥(spa (familyTestPlus A))) :
    (∀ v ∈ offMembers A, v ∈ U → v ∈ V) ∨ (∀ v ∈ offMembers A, v ∈ V → v ∈ U) := by
  by_contra! h
  obtain ⟨⟨v, hv, hvU, hvV⟩, ⟨w, hw, hwV, hwU⟩⟩ := h
  obtain ⟨a, b, ha, hb, hw'⟩ := crossing_inequality A P hv hw U hvU hwU
  obtain ⟨c, d, hc, hd, hv'⟩ := crossing_inequality A P hw hv V hwV hvV
  rcases boundary_total A hk (a * d) (b * c) with h | h
  · have h' := h w hw
    rw [map_mul, map_mul] at h'
    exact (mul_lt_mul_of_pos_right hw' hd).not_ge (h'.trans (mul_le_mul_of_nonneg_left hc zero_le))
  · have h' := h v hv
    rw [map_mul, map_mul] at h'
    exact (mul_lt_mul_of_pos_left hv' hb).not_ge (h'.trans (mul_le_mul_of_nonneg_right ha zero_le))

end BoundaryPoints

/-! ### Gluing with finitely many exceptional members

On a compact open, choose a finite subcover and a member of it having maximal trace
on the boundary. The complement of this open in the compact set lies in finitely many
member spectra. Inductively split these off and glue there by the member sheaf axioms.
All arguments are made after applying `Hom(E, -)` for an arbitrary test object `E`. -/

section Gluing

open _root_.TopologicalSpace
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Type (u + 1)} [Category.{u} C] {E : C}
    {L : (Opens X)ᵒᵖ ⥤ C} {ι : Type u} {U : ι → Opens X}

private def res {W V : Opens X} (h : V ≤ W) (s : E ⟶ L.obj (op W)) :
    E ⟶ L.obj (op V) := s ≫ L.map (homOfLE h).op

private theorem res_res {W V Z : Opens X} (h : V ≤ W) (k : Z ≤ V) (s : E ⟶ L.obj (op W)) :
    res k (res h s) = res (k.trans h) s := by
  simp only [res, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private theorem res_id {W : Opens X} (s : E ⟶ L.obj (op W)) : res le_rfl s = s := by
  simp [res]

private def Agrees (s : ∀ i, E ⟶ L.obj (op (U i))) {W : Opens X} (z : E ⟶ L.obj (op W)) : Prop :=
  ∀ i V (h : V ≤ W) (k : V ≤ U i), res h z = res k (s i)

private theorem Agrees.restrict {s : ∀ i, E ⟶ L.obj (op (U i))} {W V : Opens X}
    {z : E ⟶ L.obj (op W)} (hz : Agrees s z) (h : V ≤ W) : Agrees s (res h z) :=
  fun i Z a b ↦ (res_res h a z).trans (hz i Z (a.trans h) b)

/-- The projection to one member splits off a factor of the presheaf on every open.
The first coordinate is restriction away from that member. -/
private def SplitsOff (L : (Opens X)ᵒᵖ ⥤ C) (D : Opens X)
    (G : (Opens Y)ᵒᵖ ⥤ C) : Prop :=
  ∃ (f : TopCat.of Y ⟶ TopCat.of X) (α : L ⟶ (Opens.map f).op ⋙ G),
    ∀ (E : C) (W : Opens X), Function.Bijective
      (fun z : E ⟶ L.obj (op W) ↦
        (res (inf_le_left (b := D)) z, z ≫ α.app (op W)))

private theorem glue_on_factor {G : (Opens Y)ᵒᵖ ⥤ C}
    (hG : Presheaf.IsSheaf (_root_.Opens.grothendieckTopology Y) G)
    (f : TopCat.of Y ⟶ TopCat.of X) (α : L ⟶ (Opens.map f).op ⋙ G)
    (s : ∀ i, E ⟶ L.obj (op (U i)))
    (hs : ∀ i j V (h : V ≤ U i) (k : V ≤ U j), res h (s i) = res k (s j))
    (W : Opens X) (hc : ∀ x ∈ W, ∃ i, x ∈ U i) :
    ∃! z : E ⟶ G.obj (op ((Opens.map f).obj W)),
      ∀ i V (h : V ≤ W) (k : V ≤ U i),
        z ≫ G.map ((Opens.map f).map (homOfLE h)).op = res k (s i) ≫ α.app (op V) := by
  let B := Opens.map f
  let v (i) := W ⊓ U i
  let a (i) : B.obj (v i) ⟶ B.obj W := B.map (homOfLE inf_le_left)
  let t (i) : E ⟶ G.obj (op (B.obj (v i))) :=
    res (inf_le_right (a := W)) (s i) ≫ α.app (op (v i))
  have ht (i V) (h : V ≤ v i) :
      t i ≫ G.map (B.map (homOfLE h)).op =
        res (h.trans inf_le_right) (s i) ≫ α.app (op V) := by
    have hn := α.naturality (homOfLE h).op
    dsimp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] at hn
    unfold t B
    rw [Category.assoc, ← hn, ← Category.assoc]
    exact congrArg (· ≫ α.app _) (res_res _ _ _)
  have hcover : Sieve.ofArrows _ a ∈ _root_.Opens.grothendieckTopology Y (B.obj W) := by
    intro y hy
    obtain ⟨i, hi⟩ := hc (f y) hy
    exact ⟨_, a i, Sieve.ofArrows_mk _ a i, hy, hi⟩
  have hcompat : ∀ ⦃Z : Opens Y⦄ ⦃i j : ι⦄ (b : Z ⟶ B.obj (v i)) (c : Z ⟶ B.obj (v j)),
      b ≫ a i = c ≫ a j → t i ≫ G.map b.op = t j ≫ G.map c.op := by
    intro Z i j b c _
    have h : Z ≤ B.obj (v i ⊓ v j) := fun y hy ↦ ⟨b.le hy, c.le hy⟩
    rw [show b = homOfLE h ≫ B.map (homOfLE inf_le_left) from Subsingleton.elim _ _,
      show c = homOfLE h ≫ B.map (homOfLE inf_le_right) from Subsingleton.elim _ _,
      op_comp, op_comp, G.map_comp, G.map_comp, ← Category.assoc, ← Category.assoc (t j),
      ht, ht, hs i j _ _ (inf_le_right.trans inf_le_right)]
  obtain ⟨z, hz, hu⟩ := hG.existsUnique_amalgamation_ofArrows a hcover t hcompat
  refine ⟨z, fun i V h k ↦ ?_, fun y hy ↦ hu y fun i ↦ hy i _ inf_le_left inf_le_right⟩
  have hv : V ≤ v i := le_inf h k
  rw [← ht i V hv, ← hz, Category.assoc, ← G.map_comp, ← op_comp]
  exact congrArg (fun b : B.obj V ⟶ B.obj W ↦ z ≫ G.map b.op) (Subsingleton.elim _ _)

private theorem glue_split {G : (Opens Y)ᵒᵖ ⥤ C}
    (hG : Presheaf.IsSheaf (_root_.Opens.grothendieckTopology Y) G)
    (s : ∀ i, E ⟶ L.obj (op (U i)))
    (hs : ∀ i j V (h : V ≤ U i) (k : V ≤ U j), res h (s i) = res k (s j))
    (W D : Opens X) (hc : ∀ x ∈ W, ∃ i, x ∈ U i)
    (hD : SplitsOff L D G)
    (h : ∃! z : E ⟶ L.obj (op (W ⊓ D)), Agrees s z) :
    ∃! z : E ⟶ L.obj (op W), Agrees s z := by
  obtain ⟨f, α, he⟩ := hD
  obtain ⟨y, hy, hu⟩ := h
  obtain ⟨t, ht, hv⟩ := glue_on_factor hG f α s hs W hc
  obtain ⟨z, hz⟩ := (he E W).2 (y, t)
  have hz₁ : res (inf_le_left (b := D)) z = y := congrArg Prod.fst hz
  have hz₂ : z ≫ α.app (op W) = t := congrArg Prod.snd hz
  refine ⟨z, fun i V a b ↦ (he E V).1 (Prod.ext ?_ ?_), fun w hw ↦ (he E W).1 ?_⟩
  · change res _ (res a z) = res _ (res b (s i))
    rw [res_res, ← res_res (inf_le_left (b := D)) (inf_le_inf a le_rfl),
      hz₁, res_res]
    exact hy _ _ _ _
  · change res a z ≫ α.app _ = res b (s i) ≫ α.app _
    rw [← ht i V a b, ← hz₂, res, Category.assoc, Category.assoc, α.naturality]
    rfl
  · rw [hz]
    refine Prod.ext (hu _ (hw.restrict _)) (hv _ fun i V a b ↦ ?_)
    rw [← hw i V a b, res, Category.assoc, Category.assoc, α.naturality]
    rfl

private theorem finite_exceptions
    (D : ℕ → Opens X) (hD : ∀ i, IsOpen ((D i : Set X)ᶜ))
    (hchain : ∀ V W : Opens X,
      (∀ x, (∀ n, x ∈ D n) → x ∈ V → x ∈ W) ∨ (∀ x, (∀ n, x ∈ D n) → x ∈ W → x ∈ V))
    (U : ι → Opens X) [Nonempty ι] (W : Opens X)
    (hw : IsCompact (W : Set X)) (hc : ∀ x ∈ W, ∃ i, x ∈ U i) :
    ∃ (i : ι) (t : Finset ℕ), ∀ x ∈ W, (∀ n ∈ t, x ∈ D n) → x ∈ U i := by
  classical
  obtain ⟨s, hs⟩ := hw.elim_finite_subcover (fun i ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) (fun x hx ↦ Set.mem_iUnion.mpr (hc x hx))
  have hmax (s : Finset ι) : ∃ i, ∀ j ∈ s, ∀ x, (∀ n, x ∈ D n) → x ∈ U j → x ∈ U i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert j t _ ih =>
      obtain ⟨i, hi⟩ := ih
      rcases hchain (U i) (U j) with h | h
      · refine ⟨j, fun k hk x hx h' ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact h'
        · exact h x hx (hi k hk x hx h')
      · refine ⟨i, fun k hk x hx h' ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact h x hx h'
        · exact hi k hk x hx h'
  obtain ⟨i, hi⟩ := hmax s
  have hsub : (W : Set X) \ U i ⊆ ⋃ n, (D n : Set X)ᶜ := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp (hs hx)
    by_contra h'
    exact hx' (hi j hj x (fun n ↦ Classical.byContradiction fun hn ↦ h' (Set.mem_iUnion.mpr ⟨n, hn⟩)) h)
  obtain ⟨t, ht⟩ := (hw.diff (U i).isOpen).elim_finite_subcover _ hD hsub
  refine ⟨i, t, fun x hx h ↦ ?_⟩
  by_contra hn
  obtain ⟨n, hn, h'⟩ := Set.mem_iUnion₂.mp (ht ⟨hx, hn⟩)
  exact h' (h n hn)

private theorem glue_compact
    (D : ℕ → Opens X) (hD : ∀ i, IsOpen ((D i : Set X)ᶜ))
    (hchain : ∀ V W : Opens X,
      (∀ x, (∀ n, x ∈ D n) → x ∈ V → x ∈ W) ∨ (∀ x, (∀ n, x ∈ D n) → x ∈ W → x ∈ V))
    (hfactor : ∀ i, ∃ (Y : Type u) (_ : TopologicalSpace Y) (G : (Opens Y)ᵒᵖ ⥤ C),
      Presheaf.IsSheaf (_root_.Opens.grothendieckTopology Y) G ∧ SplitsOff L (D i) G)
    (s : ∀ i, E ⟶ L.obj (op (U i))) [Nonempty ι]
    (hs : ∀ i j V (h : V ≤ U i) (k : V ≤ U j), res h (s i) = res k (s j))
    (W : Opens X) (hw : IsCompact (W : Set X)) (hc : ∀ x ∈ W, ∃ i, x ∈ U i) :
    ∃! z : E ⟶ L.obj (op W), Agrees s z := by
  obtain ⟨i, t, ht⟩ := finite_exceptions D hD hchain U W hw hc
  clear hw
  induction t using Finset.induction_on generalizing W with
  | empty =>
    have hi : W ≤ U i := fun x hx ↦ ht x hx (by simp)
    refine ⟨res hi (s i), fun j V h k ↦ (res_res hi h _).trans (hs i j V _ k), fun z hz ↦ ?_⟩
    exact (res_id z).symm.trans (hz i W le_rfl hi)
  | @insert n t _ ih =>
    obtain ⟨Y, _, G, hG, he⟩ := hfactor n
    apply glue_split hG s hs W (D n) hc he
    refine ih _ (fun x hx ↦ hc x hx.1) (fun x hx h ↦ ht x hx.1 fun m hm ↦ ?_)
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hx.2
    · exact h m hm

end Gluing

section RationalCompactness
open ValuationSpectrum Filter Topology
variable {E : Type u} [CommRing E]

/-- Taking each comparison along an ultrafilter gives a limit in the valuation spectrum. -/
private theorem spv_ultrafilter_limit (F : Ultrafilter (Spv E)) :
    ∃ v : Spv E, ↑F ≤ 𝓝 v ∧ ∀ a b, v.toValuativeRel.vle a b ↔
      ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b := by
  let v : Spv E := ⟨{
    vle := fun a b ↦ ∀ᶠ w : Spv E in F, w.toValuativeRel.vle a b
    vle_total := fun a b ↦ Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_total a b)
    vle_trans := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_trans hw.1 hw.2
    vle_add := fun h k ↦ (h.and k).mono fun w hw ↦ w.toValuativeRel.vle_add hw.1 hw.2
    mul_vle_mul_left := fun h c ↦ h.mono fun w hw ↦ w.toValuativeRel.mul_vle_mul_left hw c
    vle_mul_cancel := fun h k ↦ ((Ultrafilter.eventually_not.mpr h).and k).mono
      fun w hw ↦ w.toValuativeRel.vle_mul_cancel hw.1 hw.2
    not_vle_one_zero := Ultrafilter.eventually_not.mp
      (Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.not_vle_one_zero)
    vle_mul_comm := Eventually.of_forall fun w : Spv E ↦ w.toValuativeRel.vle_mul_comm }⟩
  refine ⟨v, ?_, fun _ _ ↦ Iff.rfl⟩
  rw [instTopologicalSpace_eq_generateFrom, TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ ?_
  rintro _ ⟨hv, a, b, rfl⟩
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b v).mp hv
  apply le_principal_iff.mpr
  exact (Eventually.and hle (Ultrafilter.eventually_not.mpr hne)).mono
    fun w hw ↦ (mem_basicOpen_iff a b w).mpr hw

/-- Restricting to an ideal only discards values below every retained nonzero value. -/
private theorem spv_specializes_restrict (v : Spv E) (I : Ideal E)
    (hfg : ∃ J : Ideal E, J.FG ∧ I.radical = J.radical) :
    v ⤳ restrictToIdeal v I hfg := by
  refine specializes_of_forall_mem_basicOpen fun a b h ↦ ?_
  obtain ⟨hle, hne⟩ := (mem_basicOpen_iff a b _).mp h
  have hb : v.valuation.restrictToIdeal I hfg b ≠ 0 :=
    fun hz ↦ hne ((vle_restrictToIdeal v I hfg b 0).mpr (.inl hz))
  refine (mem_basicOpen_iff_valuation a b v).mpr ⟨?_, fun hz ↦
    hb (v.valuation.restrictToIdeal_apply_of_eq_zero I hfg hz)⟩
  rcases (vle_restrictToIdeal v I hfg a b).mp hle with ha | ⟨_, hab⟩
  · exact le_of_not_gt fun hba ↦ v.valuation.restrictToIdeal_ne_zero_of_le I hfg hb hba.le ha
  · exact (valuation_le_iff v a b).mpr hab

/-- Restrict the comparison limit to make it continuous. Openness of the numerator
ideal ensures that restriction preserves the nonzero denominator. -/
private theorem compact_spaBasicOpen [TopologicalSpace E] [IsTopologicalRing E]
    (P : Huber.PairOfDefinition E) (J : Subring E) {T : Finset E} (s : E)
    (hT : IsOpen (Ideal.span (T : Set E) : Set E)) :
    IsCompact (spaBasicOpen J T s : Set ↥(spa J)) := by
  have hset : (spaBasicOpen J T s : Set ↥(spa J)) = Subtype.val ⁻¹' rationalSubset J T s :=
    Set.ext fun _ ↦ mem_spaBasicOpen
  rw [hset]
  refine IsInducing.subtypeVal.isCompact_preimage' ?_ (by
    rw [Subtype.range_coe]; exact rationalSubset_subset_spa _ _ _)
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun F hF ↦ ?_
  have he := (show ∀ᶠ w : Spv E in F, w ∈ rationalSubset J T s from hF).mono
    fun w hw ↦ (mem_rationalSubset_iff J T s w).mp hw
  obtain ⟨v, hv, hcmp⟩ := spv_ultrafilter_limit F
  let I := P.extendedIdealOfDefinition
  have hfg : ∃ K : Ideal E, K.FG ∧ I.radical = K.radical :=
    ⟨I, P.fg_extendedIdealOfDefinition, rfl⟩
  have hs := spv_specializes_restrict v I hfg
  have hle (t : E) (ht : t ∈ T) : v.toValuativeRel.vle t s :=
    (hcmp t s).mpr (he.mono fun _ hw ↦ hw.2.1 t ht)
  have hne : ¬ v.toValuativeRel.vle s 0 :=
    mt (hcmp s 0).mp (Ultrafilter.eventually_not.mp (he.mono fun _ hw ↦ hw.2.2))
  have hden : v.valuation.restrictToIdeal I hfg s ≠ 0 :=
    v.valuation.restrictToIdeal_ne_zero_of_isAdmissible I hfg
      ((P.le_radical_of_isOpen hT).trans (Ideal.radical_mono
        (Ideal.span_mono (Set.subset_insert s (T : Set E)))))
      (fun hz ↦ hne ((valuation_le_iff v s 0).mp (by rw [hz, map_zero])))
      (fun t ht ↦ (valuation_le_iff v t s).mpr (hle t ht))
  refine ⟨restrictToIdeal v I hfg, (mem_rationalSubset_iff _ _ _ _).mpr
    ⟨(mem_spa_iff _ _).mpr ⟨?_, ?_⟩, fun t ht ↦
      (vle_restrictToIdeal v I hfg t s).mpr (.inr ⟨hden, hle t ht⟩), ?_⟩, hv.trans hs⟩
  · refine isContinuous_of_mem_spvOfIdeal_of_forall_vlt_one P
      (restrictToIdeal_mem_spvOfIdeal v I hfg) fun a ha ↦ ?_
    refine vlt_of_specializes hs ?_
      (Or.inr (restrictToIdeal v I hfg).toValuativeRel.not_vle_one_zero)
    intro h
    obtain ⟨w, hw, hw'⟩ := (he.and ((hcmp _ _).mp h)).exists
    exact not_vle_one_of_isContinuous_of_mem_idealOfDefinition P ((mem_spa_iff _ _).mp hw.1).1 ha hw'
  · intro a ha
    refine (vle_restrictToIdeal v I hfg a 1).mpr (Or.inr ⟨by rw [map_one]; exact one_ne_zero, ?_⟩)
    exact (hcmp _ _).mpr (he.mono fun w hw ↦ ((mem_spa_iff _ _).mp hw.1).2 a ha)
  · intro h
    exact ((vle_restrictToIdeal v I hfg s 0).mp h).elim hden fun h' ↦ hne h'.2

end RationalCompactness

section PresentationGluing

open ValuationSpectrum _root_.TopologicalSpace Huber Huber.PairOfDefinition
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {P : Huber.PairOfDefinition R} {J : Subring R} {E : CompleteSeparatedTopCommRingCat.{u}}

private theorem empty_completion (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) (i : PresentationIndex (P := P) J ⊥) :
    Subsingleton i.pres.completionLocObj := by
  let p := i.pres
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower
  have hempty : rationalSubset J p.num p.den = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact i.le_open (show (⟨v, rationalSubset_subset_spa _ _ _ hv⟩ : ↥(spa J)) ∈
      spaBasicOpen J p.num p.den from mem_spaBasicOpen.mpr hv)
  have h := isRingOfIntegralElements_completedPlusSubring P J (fun j _ ↦ hP j.property)
    (fun _ h ↦ mem_powerBoundedSubring.mp (hJ.le_powerBoundedSubring h))
    p.num p.den _ p.hasDenominatorPower
  have := (spa_eq_empty_iff_subsingleton _ h).mp
    (spa_completedPlusSubring_eq_empty_of_rationalSubset_eq_empty P J p.num p.den _
      p.hasDenominatorPower hempty)
  exact Function.Injective.subsingleton (ConcreteCategory.bijective_of_isIso
    p.completionLocObjCommRingCatIso.hom).1

private theorem empty_maps (B : CompleteSeparatedTopCommRingCat.{u}) [Subsingleton B] :
    ∃! _z : E ⟶ B, True := by
  let f : E →+* B := { toFun := fun _ ↦ 0
                       map_zero' := rfl
                       map_one' := Subsingleton.elim _ _
                       map_mul' := fun _ _ ↦ Subsingleton.elim _ _
                       map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨ObjectProperty.homMk (⟨f, continuous_const⟩ : E.obj ⟶ B.obj), trivial, fun z _ ↦ ?_⟩
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _

private theorem empty_section (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) :
    ∃! _z : E ⟶ (presentationLimitPresheaf P J).obj (op ⊥), True := by
  rw [presentationLimitPresheaf_obj]
  let app (i : PresentationIndex (P := P) J ⊥) : E ⟶ i.pres.completionLocObj :=
    have := empty_completion hJ hP i
    (empty_maps _).choose
  have hu (i : PresentationIndex (P := P) J ⊥) (f g : E ⟶ i.pres.completionLocObj) : f = g :=
    have := empty_completion hJ hP i
    (empty_maps _).unique (show True from trivial) (show True from trivial)
  have hn : ∀ {i j : PresentationIndex (P := P) J ⊥} (f : i ⟶ j),
      app i ≫ Presentation.restrictionHom f.le = app j := fun {_ j} _ ↦ hu j _ _
  refine ⟨eqToHom (presentationIndexCone_pt J ⊥ E app hn).symm ≫
    presentationLimitLift J ⊥ (presentationIndexCone J ⊥ E app hn), trivial, fun z _ ↦ ?_⟩
  exact presentationLimit_hom_ext_toPresentation fun i ↦ hu i _ _

private def leg {W : Opens ↥(spa J)} (i : PresentationIndex (P := P) J W) :
    (presentationLimitPresheaf P J).obj (op W) ⟶ i.pres.completionLocObj :=
  eqToHom (presentationLimitPresheaf_obj P J (op W)) ≫ presentationLimitπToPresentation J W i

private theorem leg_res {W V : Opens ↥(spa J)} (h : V ≤ W)
    (i : PresentationIndex (P := P) J V) :
    (presentationLimitPresheaf P J).map (homOfLE h).op ≫ leg i =
      leg (P := P) (J := J) ⟨i.pres, i.isOpen_span, i.le_open.trans h⟩ := by
  simp [leg]
  congr 1
  have he : (presentationIndexRestrict h).obj i =
      (⟨i.pres, i.isOpen_span, i.le_open.trans h⟩ : PresentationIndex (P := P) J W) :=
    PresentationIndex.ext (presentationIndexRestrict_obj_pres h i)
  simpa only [eqToHom_refl, Category.comp_id] using
    (presentationLimitπToPresentation_comp_eqToHom_congr he
      (congrArg Presentation.completionLocObj (presentationIndexRestrict_obj_pres h i)) rfl)

private theorem leg_ext {W : Opens ↥(spa J)} {x y : E ⟶ (presentationLimitPresheaf P J).obj (op W)}
    (h : ∀ i : PresentationIndex (P := P) J W, x ≫ leg i = y ≫ leg i) : x = y := by
  apply (cancel_mono (eqToHom (presentationLimitPresheaf_obj P J (op W)))).mp
  apply presentationLimit_hom_ext_toPresentation
  intro i
  rw [Category.assoc, Category.assoc]
  exact h i

private theorem leg_refine {W : Opens ↥(spa J)} {i j : PresentationIndex (P := P) J W} (h : i ≤ j) :
    leg i ≫ Presentation.restrictionHom h = leg j := by
  rw [leg, Category.assoc, presentationLimitπ_comp_restriction h]
  rfl

private theorem leg_lift {W : Opens ↥(spa J)}
    (t : ∀ i : PresentationIndex (P := P) J W, E ⟶ i.pres.completionLocObj)
    (ht : ∀ {i j : PresentationIndex (P := P) J W} (h : i ≤ j),
      t i ≫ Presentation.restrictionHom h = t j) :
    ∃ z : E ⟶ (presentationLimitPresheaf P J).obj (op W), ∀ i, z ≫ leg i = t i := by
  have hn : ∀ {i j : PresentationIndex (P := P) J W} (f : i ⟶ j),
      t i ≫ Presentation.restrictionHom f.le = t j := fun {_ _} f ↦ ht f.le
  refine ⟨(eqToHom (presentationIndexCone_pt J W E t hn).symm ≫
    presentationLimitLift J W (presentationIndexCone J W E t hn)) ≫
    eqToHom (presentationLimitPresheaf_obj P J (op W)).symm, fun i ↦ ?_⟩
  simp [leg]

/-- Assemble the unique solutions on compact rational opens using the defining limit. -/
private theorem glue_presentations {ι : Type u} {U : ι → Opens ↥(spa J)}
    (s : ∀ i, E ⟶ (presentationLimitPresheaf P J).obj (op (U i))) (W : Opens ↥(spa J))
    (h : ∀ V ≤ W, IsCompact (V : Set ↥(spa J)) →
      ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op V), Agrees s z) :
    ∃! z : E ⟶ (presentationLimitPresheaf P J).obj (op W), Agrees s z := by
  let V (i : PresentationIndex (P := P) J W) := spaBasicOpen J i.pres.num i.pres.den
  let j (i : PresentationIndex (P := P) J W) : PresentationIndex (P := P) J (V i) :=
    ⟨i.pres, i.isOpen_span, le_rfl⟩
  have hh (i : PresentationIndex (P := P) J W) :=
    h (V i) i.le_open (compact_spaBasicOpen P J i.pres.den i.isOpen_span)
  choose z hz hu using fun i ↦ (show ∃ z, Agrees s z ∧
    ∀ y, Agrees s y → y = z from hh i)
  let t := fun i ↦ z i ≫ leg (j i)
  have ht {i k : PresentationIndex (P := P) J W} (hik : i ≤ k) :
      t i ≫ Presentation.restrictionHom hik = t k := by
    have hl : V k ≤ V i := fun _ hv ↦ mem_spaBasicOpen.mpr
      (rationalSubset_subset_rationalSubset_of_le J (show i.pres ≤ k.pres from hik) (mem_spaBasicOpen.mp hv))
    let m : PresentationIndex (P := P) J (V i) := ⟨k.pres, k.isOpen_span, hl⟩
    have he := hu k _ ((hz i).restrict hl)
    change (z i ≫ leg (j i)) ≫ Presentation.restrictionHom (show j i ≤ m from hik) =
      z k ≫ leg (j k)
    rw [Category.assoc, leg_refine (show j i ≤ m from hik), ← he, res, Category.assoc, leg_res]
  obtain ⟨y, hy⟩ := leg_lift t ht
  refine ⟨y, fun a Z hZ k ↦ leg_ext fun i ↦ ?_, fun w hw ↦ leg_ext fun i ↦ ?_⟩
  · let l : PresentationIndex (P := P) J W := ⟨i.pres, i.isOpen_span, i.le_open.trans hZ⟩
    have he : z l = res (i.le_open.trans k) (s a) :=
      (res_id _).symm.trans (hz l a _ le_rfl (i.le_open.trans k))
    rw [res, Category.assoc, leg_res, hy]
    change z l ≫ leg (j l) = _
    rw [he, res, res, Category.assoc, Category.assoc, leg_res, leg_res]
  · have he := hu i _ (hw.restrict i.le_open)
    rw [hy]
    change w ≫ leg i = z i ≫ leg (j i)
    rw [← he, res, Category.assoc, leg_res]

private theorem sheaf_from_factors (hJ : IsRingOfIntegralElements J)
    (hP : P.ringOfDefinition ≤ J) (D : ℕ → Opens ↥(spa J))
    (hD : ∀ i, IsOpen ((D i : Set ↥(spa J))ᶜ))
    (hchain : ∀ V W : Opens ↥(spa J),
      (∀ x, (∀ n, x ∈ D n) → x ∈ V → x ∈ W) ∨ (∀ x, (∀ n, x ∈ D n) → x ∈ W → x ∈ V))
    (hfactor : ∀ i, ∃ (Y : Type u) (_ : TopologicalSpace Y)
      (G : (Opens Y)ᵒᵖ ⥤ CompleteSeparatedTopCommRingCat.{u}),
      Presheaf.IsSheaf (_root_.Opens.grothendieckTopology Y) G ∧
        SplitsOff (presentationLimitPresheaf P J) (D i) G) :
    Presheaf.IsSheaf (_root_.Opens.grothendieckTopology ↥(spa J))
      (presentationLimitPresheaf P J) := by
  intro E W S hS
  obtain ⟨ι, U, π, rfl⟩ := S.exists_eq_ofArrows
  have hc (x) (hx : x ∈ W) : ∃ i, x ∈ U i := by
    obtain ⟨V, a, ⟨_, b, _, ⟨i⟩, _⟩, hxV⟩ := hS x hx
    exact ⟨i, b.le hxV⟩
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro s hs
  change ∀ i, E ⟶ (presentationLimitPresheaf P J).obj (op (U i)) at s
  have hs' : ∀ i j V (h : V ≤ U i) (k : V ≤ U j), res h (s i) = res k (s j) :=
    fun i j V h k ↦ hs i j V (homOfLE h) (homOfLE k) (Subsingleton.elim _ _)
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hw : W = ⊥ := eq_bot_iff.mpr fun x hx ↦ he.false (hc x hx).choose |>.elim
    subst W
    obtain ⟨z, _, hu⟩ := empty_section (E := E) hJ hP
    exact ⟨z, fun i ↦ he.false i |>.elim, fun y _ ↦ hu y trivial⟩
  | inr he =>
    obtain ⟨z, hz, hu⟩ := glue_presentations s W fun V hV hw ↦
      glue_compact D hD hchain hfactor s hs' V hw (fun x hx ↦ hc x (hV hx))
    have ha (i) : π i = homOfLE (π i).le := Subsingleton.elim _ _
    refine ⟨z, fun i ↦ ?_, fun y hy ↦ hu y fun i V h k ↦ ?_⟩
    · change z ≫ (presentationLimitPresheaf P J).map (π i).op = _
      rw [ha i]
      exact (hz i _ (π i).le le_rfl).trans (res_id (s i))
    · have hres : res (π i).le y = s i := by
        unfold res
        rw [← ha i]
        exact hy i
      rw [← hres, res_res]

end PresentationGluing

/-! ### Splitting a completed localization along an idempotent

The two factors will be the restriction away from a member and the completed
localization of that member at the projected presentation. First work with the
universal property of a single completed localization. -/

section LocalizationFactors

open ValuationSpectrum _root_.TopologicalSpace Huber Huber.PairOfDefinition
variable {R S : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsTateRing S]
    {P : PairOfDefinition R} {Q : PairOfDefinition S} {J : Subring R} {K : Subring S}
    {E B C : CompleteSeparatedTopCommRingCat.{u}}

/-- Properties of the structure map needed below, transported to the ring underlying
the object of the presentation diagram. -/
private structure Localizes (p : P.Presentation) (B : TopCommRingCat.{u})
    (a : TopCommRingCat.of R ⟶ B) : Prop where
  hub : IsHuberRing B
  unit : IsUnit (a.val p.den)
  pb : ∀ t ∈ p.num, IsPowerBounded (a.val t * ↑unit.unit⁻¹)
  ext : ∀ {T : Type u} [CommRing T] [TopologicalSpace T] [T2Space T] (f g : B →+* T),
    Continuous f → Continuous g → f.comp a.val = g.comp a.val → f = g
  lift : ∀ {T : Type u} [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [NonarchimedeanRing T] [CompleteSpace T] [T0Space T] (f : R →+* T),
    Continuous f → ∀ h : IsUnit (f p.den), (∀ t ∈ p.num, IsPowerBounded (f t * ↑h.unit⁻¹)) →
      ∃ g : B →+* T, Continuous g ∧ g.comp a.val = f

private def locMap (p : P.Presentation) : TopCommRingCat.of R ⟶ p.completionLocObj.obj := by
  letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  exact (⟨_, continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower⟩ :
    TopCommRingCat.of R ⟶ TopCommRingCat.of
      (UniformSpace.Completion (Localization.Away p.den))) ≫
    eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm

private theorem localizes (p : P.Presentation) :
    Localizes p p.completionLocObj.obj (locMap p) := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have transport (X Y : TopCommRingCat.{u}) (e : X = Y) (a : TopCommRingCat.of R ⟶ X)
      (h : Localizes p X a) : Localizes p Y (a ≫ eqToHom e) := by subst Y; exact h
  apply transport
  have hu := isUnit_toCompletionLoc_of_dvd P p.num p.den _ p.hasDenominatorPower dvd_rfl
  refine ⟨isHuberRing_completion_locTopology P p.num p.den _ p.hasDenominatorPower, hu,
    fun t ht ↦ ?_, fun f g ↦ ?_, fun f hf h hpb ↦ ?_⟩
  · exact isPowerBounded_toCompletionLoc_mul_unit_inv P p.num p.den _ p.hasDenominatorPower
      (mul_one _).symm hu (by simpa only [mul_one, Finset.mem_coe] using ht)
  · exact completion_locTopology_ringHom_ext_of_continuous P p.num p.den _ p.hasDenominatorPower f g
  · exact (existsUnique_continuous_ringHom_completion_locTopology P p.num p.den _
      p.hasDenominatorPower hf.continuousAt h hpb).exists

private theorem loc_res {p q : P.Presentation} (h : p ≤ q) :
    (Presentation.restrictionHom h).hom.val.comp (locMap p).val = (locMap q).val := by
  suffices locMap p ≫ (Presentation.restrictionHom h).hom = locMap q from congrArg Subtype.val this
  obtain ⟨r, hr, ht⟩ := Presentation.le_def.mp h
  rw [Presentation.restrictionHom_eq h r hr ht, restrictionObjHom_eq_completionLocObjHom,
    completionLocObjHom_hom]
  unfold locMap
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc]
  congr 1
  exact Subtype.ext (restrictionRingHom_comp_toCompletionLoc P _ _ _ _ _ _ _ _ r hr ht)

/-- Projection to the factor cut out by `e`. The continuous section need not preserve one. -/
private def Factor (f : B ⟶ C) (e : B.obj) : Prop :=
  f.hom.val e = 1 ∧ ∃ g : C.obj → B.obj, Continuous g ∧
    (∀ x, g (f.hom.val x) = e * x) ∧ Function.Surjective f.hom.val

private theorem factor_of_quotient {f : B ⟶ C} {e : B.obj}
    (hf : f.hom.val e = 1) (I : Ideal B.obj) (hi : ∀ x, x ∈ I ↔ e * x = 0)
    (g : C.obj →+* B.obj ⧸ I) (hg : Continuous g)
    (hgf : g.comp f.hom.val = Ideal.Quotient.mk I) (hinj : Function.Injective g) : Factor f e := by
  let q := Ideal.Quotient.mk I
  have hs : Function.Surjective f.hom.val := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g y)
    exact ⟨x, hinj ((DFunLike.congr_fun hgf x).trans hx)⟩
  let j (y : B.obj ⧸ I) := (Ideal.Quotient.mk_surjective y).choose
  let u (y : B.obj ⧸ I) := e * j y
  have hu (x : B.obj) : u (q x) = e * x := by
    have h : q (j (q x) - x) = 0 := by
      rw [map_sub, show q (j (q x)) = q x from (Ideal.Quotient.mk_surjective _).choose_spec, sub_self]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact (hi _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hc : Continuous u := by
    apply (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr
    rw [show u ∘ q = (e * ·) from funext hu]
    exact continuous_const.mul continuous_id
  exact ⟨hf, u ∘ g, hc.comp hg, fun x ↦
    (congrArg u (DFunLike.congr_fun hgf x)).trans (hu x), hs⟩

/-- Identify the target localization with the quotient of the source by the annihilator
of the image of `e`. In that quotient the new denominator equals the old one, and each
new numerator is zero or an old numerator. This gives the inverse by universality. -/
private theorem make_factor {p : P.Presentation} {q : Q.Presentation}
    (f : p.completionLocObj ⟶ q.completionLocObj) (π : R →+* S)
    (hπ : Topology.IsQuotientMap π) (hf : f.hom.val.comp (locMap p).val = (locMap q).val.comp π)
    {e : R} (he : IsIdempotentElem e) (he' : (locMap q).val (π e) = 1)
    (hk : ∀ x, π x = 0 → e * x = 0) (hd : q.den = π (p.den * e))
    (hn : ∀ t ∈ q.num, ∃ x, π x = t ∧ (e * x = 0 ∨ ∃ y ∈ p.num, e * x = e * y)) :
    Factor f ((locMap p).val e) := by
  let B := p.completionLocObj.obj
  let a : R →+* B := (locMap p).val
  let b := (locMap q).val
  let c := a e
  have hc : IsIdempotentElem c := he.map a
  have hfc : f.hom.val c = 1 := (DFunLike.congr_fun hf e).trans he'
  let I : Ideal B := (LinearMap.mulLeft B c).ker
  have hi (x : B) : x ∈ I ↔ c * x = 0 := Iff.rfl
  have hI : IsClosed (I : Set B) := isClosed_eq (continuous_const.mul continuous_id) continuous_const
  have : IsHuberRing B := (localizes p).hub
  let _ := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let _ := IsTopologicalAddGroup.rightUniformSpace (B ⧸ I)
  have : IsUniformAddGroup (B ⧸ I) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (B ⧸ I) := QuotientAddGroup.completeSpace_right _ I.toAddSubgroup
  have : T1Space (B ⧸ I) := (QuotientAddGroup.t1Space_iff (N := I.toAddSubgroup)).mpr hI
  let m := Ideal.Quotient.mk I
  have hm : m c = 1 := by
    rw [← sub_eq_zero, ← map_one m, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hi,
      mul_sub, hc.eq, mul_one, sub_self]
  have hker : RingHom.ker π ≤ RingHom.ker (m.comp a) := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hi _).mpr
      (show a e * a x = 0 by rw [← map_mul, hk x hx, map_zero]))
  let u := RingHom.liftOfSurjective π hπ.surjective ⟨m.comp a, hker⟩
  have hu (x : R) : u (π x) = m (a x) := RingHom.liftOfSurjective_comp_apply ..
  have huc : Continuous u := hπ.continuous_iff.mpr (by
    rw [show u ∘ π = m ∘ a from funext hu]
    exact (QuotientRing.isOpenQuotientMap_mk I).continuous.comp (locMap p).property)
  have hd' : u q.den = m (a p.den) := by rw [hd, hu, map_mul, map_mul, show m (a e) = 1 from hm, mul_one]
  have hv : IsUnit (u q.den) := hd'.symm ▸ ((localizes p).unit.map m)
  have hb (t) (ht : t ∈ q.num) : IsPowerBounded (u t * ↑hv.unit⁻¹) := by
    obtain ⟨x, rfl, h⟩ := hn t ht
    have hx (x : R) : u (π x) = m (a (e * x)) := by
      rw [hu, map_mul, map_mul, show m (a e) = 1 from hm, one_mul]
    rcases h with h | ⟨y, hy, h⟩
    · rw [hx, h, map_zero, map_zero, zero_mul]
      exact isPowerBounded_zero
    rw [hx, h, ← hx, hu]
    have hv' : hv.unit = Units.map m.toMonoidHom (localizes p).unit.unit := Units.ext hd'
    rw [hv', ← map_inv, Units.coe_map]
    change IsPowerBounded (m (a y) * m ↑(localizes p).unit.unit⁻¹)
    rw [← map_mul]
    exact ((localizes p).pb y hy).quotientMk I
  obtain ⟨g, hg, hgb⟩ := (localizes q).lift u huc hv hb
  have hgf : g.comp f.hom.val = m := by
    apply (localizes p).ext _ _ (hg.comp f.hom.property) (QuotientRing.isOpenQuotientMap_mk I).continuous
    rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hgb]
    exact RingHom.ext hu
  refine factor_of_quotient hfc I hi g hg hgf ?_
  have hif : I ≤ RingHom.ker f.hom.val := by
    intro x hx
    have h := congrArg f.hom.val ((hi x).mp hx)
    rw [map_mul, hfc, one_mul, map_zero] at h
    exact h
  let k := Ideal.Quotient.lift I f.hom.val hif
  have hkc : Continuous k :=
    (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr f.hom.property
  have hkg : k.comp g = RingHom.id _ := by
    apply (localizes q).ext _ _ (hkc.comp hg) continuous_id
    rw [RingHom.comp_assoc, hgb]
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hπ.surjective x
    rw [RingHom.comp_apply, hu]
    exact DFunLike.congr_fun hf y
  exact Function.LeftInverse.injective (g := k) fun x ↦ DFunLike.congr_fun hkg x

private theorem factor_pair {D : CompleteSeparatedTopCommRingCat.{u}} {e : B.obj}
    {f : B ⟶ C} {g : B ⟶ D} (hf : Factor f (1 - e)) (hg : Factor g e) (E : CompleteSeparatedTopCommRingCat.{u}) :
    Function.Bijective (fun z : E ⟶ B ↦ (z ≫ f, z ≫ g)) := by
  obtain ⟨hf, u, hu, uf, sf⟩ := hf
  obtain ⟨hg, v, hv, vg, sg⟩ := hg
  let w := f.hom.val.prod g.hom.val
  let t (p : C.obj × D.obj) := u p.1 + v p.2
  have ht : Continuous t := (hu.comp continuous_fst).add (hv.comp continuous_snd)
  have htw : Function.LeftInverse t w := fun x ↦ by
    change u (f.hom.val x) + v (g.hom.val x) = x
    rw [uf, vg, ← add_mul, sub_add_cancel, one_mul]
  have hwt : Function.RightInverse t w := by
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := sf x
    obtain ⟨y, rfl⟩ := sg y
    have hf' : f.hom.val e = 0 := by simpa using hf
    change w (u (f.hom.val x) + v (g.hom.val y)) = _
    rw [uf, vg]
    apply Prod.ext
    · change f.hom.val _ = f.hom.val x
      rw [map_add, map_mul, hf, one_mul, map_mul, hf', zero_mul, add_zero]
    · change g.hom.val _ = g.hom.val y
      rw [map_add, map_mul, map_sub, map_one, hg, sub_self, zero_mul, zero_add, map_mul, hg, one_mul]
  constructor
  · intro x y h
    apply ConcreteCategory.hom_ext
    intro a
    exact htw.injective (Prod.ext
      (DFunLike.congr_fun (congrArg (fun k ↦ k.hom.val) (congrArg Prod.fst h)) a)
      (DFunLike.congr_fun (congrArg (fun k ↦ k.hom.val) (congrArg Prod.snd h)) a))
  · rintro ⟨x, y⟩
    let i : C.obj × D.obj →+* B.obj := RingHom.inverse w t htw hwt
    let z : E ⟶ B := ObjectProperty.homMk (⟨i.comp (x.hom.val.prod y.hom.val),
      ht.comp (x.hom.property.prodMk y.hom.property)⟩ : E.obj ⟶ B.obj)
    exact ⟨z, Prod.ext (ConcreteCategory.hom_ext _ _ fun a ↦ congrArg Prod.fst
      (hwt (x.hom.val a, y.hom.val a))) (ConcreteCategory.hom_ext _ _ fun a ↦ congrArg Prod.snd
      (hwt (x.hom.val a, y.hom.val a)))⟩

private theorem loc_push {p : P.Presentation} {q : Q.Presentation} (π : R →+* S)
    (hc : Continuous π) (hd : π p.den = q.den) (hn : ∀ t ∈ p.num, π t = 0 ∨ π t ∈ q.num) :
    ∃ f : p.completionLocObj ⟶ q.completionLocObj,
      f.hom.val.comp (locMap p).val = (locMap q).val.comp π := by
  let _ := IsTopologicalAddGroup.rightUniformSpace q.completionLocObj.obj
  have : IsUniformAddGroup q.completionLocObj.obj := isUniformAddGroup_of_addCommGroup
  have := (localizes q).hub
  let b := (locMap q).val
  have hu : IsUnit ((b.comp π) p.den) := by rw [RingHom.comp_apply, hd]; exact (localizes q).unit
  have hv : hu.unit = (localizes q).unit.unit := Units.ext (congrArg b hd)
  have hb (t) (ht : t ∈ p.num) : IsPowerBounded ((b.comp π) t * ↑hu.unit⁻¹) := by
    rw [RingHom.comp_apply, hv]
    rcases hn t ht with h | h
    · rw [h, map_zero, zero_mul]
      exact isPowerBounded_zero
    exact (localizes q).pb _ h
  obtain ⟨f, hf, he⟩ := (localizes p).lift _ ((locMap q).property.comp hc) hu hb
  exact ⟨ObjectProperty.homMk (⟨f, hf⟩ : p.completionLocObj.obj ⟶ q.completionLocObj.obj), he⟩

private theorem loc_ext {p : P.Presentation} {f g : p.completionLocObj ⟶ C}
    (h : f.hom.val.comp (locMap p).val = g.hom.val.comp (locMap p).val) : f = g :=
  InducedCategory.hom_ext (Subtype.ext ((localizes p).ext _ _ f.hom.property g.hom.property h))

/-- A quotient of topological rings identifying `S` with the factor of `R` cut out by
`e`, including surjectivity on the chosen rings of integral elements. -/
private structure Projection (J : Subring R) (K : Subring S) (e : R) where
  π : R →+* S
  quot : Topology.IsQuotientMap π
  plus : J.map π = K
  idem : IsIdempotentElem e
  one : π e = 1
  ker : ∀ x, π x = 0 → e * x = 0

namespace Projection

variable {e : R}

private theorem plus_mem (a : Projection J K e) (x : R) (h : x ∈ J) : a.π x ∈ K :=
  a.plus.le (show a.π x ∈ J.map a.π from ⟨x, h, rfl⟩)

private def point (a : Projection J K e) : TopCat.of ↥(spa K) ⟶ TopCat.of ↥(spa J) :=
  TopCat.ofHom ⟨_, continuous_spaComap a.π a.quot.continuous J K a.plus_mem⟩

private theorem point_val (a : Projection J K e) (w : ↥(spa K)) :
    (a.point w).val = comap a.π w.val :=
  spaComap_val a.π a.quot.continuous J K a.plus_mem w

private theorem point_surj (a : Projection J K e) {v : ↥(spa J)} (h : v.val.valuation e ≠ 0) :
    ∃ w : ↥(spa K), a.point w = v := by
  let I := RingHom.ker a.π
  have hI : I ≤ v.val.supp := by
    intro x hx
    rw [supp_eq_valuation_supp, Valuation.mem_supp_iff]
    exact (mul_eq_zero.mp (by rw [← map_mul, a.ker x hx, map_zero] :
      v.val.valuation e * v.val.valuation x = 0)).resolve_left h
  let m := Ideal.Quotient.mk I
  let u := RingHom.liftOfSurjective a.π a.quot.surjective
    ⟨m, show I ≤ RingHom.ker m by rw [Ideal.mk_ker]⟩
  have hu : u.comp a.π = m := RingHom.liftOfSurjective_comp ..
  have hc : Continuous u := a.quot.continuous_iff.mpr (by
    rw [show u ∘ a.π = m from congrArg DFunLike.coe hu]
    exact (QuotientRing.isOpenQuotientMap_mk I).continuous)
  let w := comap u (quotientLift I hI)
  have hw : comap a.π w = v.val := by
    unfold w
    rw [comap_comap, hu]; exact comap_quotientLift I hI
  have hw' : w ∈ spa K := by
    rw [← a.plus]
    exact (mem_spa_map_iff a.quot.continuous J
      (((mem_spa_iff _ _).mp v.property).1.quotientLift I hI |>.comap hc)).mpr
        (hw.symm ▸ v.property : comap a.π w ∈ spa J)
  exact ⟨⟨w, hw'⟩, Subtype.ext ((a.point_val _).trans hw)⟩

private def back (a : Projection J K e) (x : S) := (a.quot.surjective x).choose * e

private theorem π_back (a : Projection J K e) (x : S) : a.π (a.back x) = x := by
  rw [back, map_mul, a.one, mul_one, (a.quot.surjective x).choose_spec]

private theorem back_π (a : Projection J K e) (x : R) : a.back (a.π x) = x * e := by
  have h := a.ker ((a.quot.surjective (a.π x)).choose - x)
    (by rw [map_sub, (a.quot.surjective _).choose_spec, sub_self])
  rw [mul_comm, sub_mul, sub_eq_zero] at h
  exact h

private theorem back_mul (a : Projection J K e) (x y : S) : a.back (x * y) = a.back x * a.back y := by
  obtain ⟨x, rfl⟩ := a.quot.surjective x
  obtain ⟨y, rfl⟩ := a.quot.surjective y
  rw [← map_mul, back_π, back_π, back_π, mul_mul_mul_comm x e y e, a.idem.eq]

/- The extra numerator `1 - τ 1` gives an open numerator ideal in the ambient ring.
Including zero makes multiplication by a lifted cofactor preserve refinement. -/
open scoped Classical in
private def splitNum (τ : S → R) (T : Finset S) : Finset R :=
  insert 0 (insert (1 - τ 1) (T.image τ))

private theorem mem_splitNum {τ : S → R} {T : Finset S} {x : R} :
    x ∈ splitNum τ T ↔ x = 0 ∨ x = 1 - τ 1 ∨ ∃ y ∈ T, τ y = x := by
  classical
  simp only [splitNum, Finset.mem_insert, Finset.mem_image]

private theorem open_splitNum (τ : S → R) (h0 : τ 0 = 0)
    (hadd : ∀ x y, τ (x + y) = τ x + τ y) (hmul : ∀ x y, τ (x * y) = τ x * τ y)
    (T : Finset S) (hT : IsOpen (Ideal.span (T : Set S) : Set S)) :
    IsOpen (Ideal.span (splitNum τ T : Set R) : Set R) := by
  let I := Ideal.span (splitNum τ T : Set R)
  let L : Ideal S := {
    carrier := {x | τ x ∈ I}
    zero_mem' := by change τ 0 ∈ I; rw [h0]; exact I.zero_mem
    add_mem' := fun {x y} hx hy ↦ by change τ (x + y) ∈ I; rw [hadd]; exact I.add_mem hx hy
    smul_mem' := fun x y hy ↦ by
      change τ (x * y) ∈ I
      rw [hmul]
      exact I.mul_mem_left _ hy }
  have hl : Ideal.span (T : Set S) ≤ L := Ideal.span_le.mpr fun x hx ↦
    Ideal.subset_span (mem_splitNum.mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩)))
  rw [IsTateRing.eq_top_of_isOpen hT] at hl
  have h : τ 1 ∈ I := hl Submodule.mem_top
  have h' : 1 - τ 1 ∈ I := Ideal.subset_span (mem_splitNum.mpr (Or.inr (Or.inl rfl)))
  have htop := (Ideal.eq_top_iff_one I).mpr (by simpa only [sub_add_cancel] using I.add_mem h' h)
  change IsOpen (I : Set R)
  rw [htop, Submodule.top_coe]
  exact isOpen_univ

private theorem split_mono {P' : PairOfDefinition S} {p q : P'.Presentation} (h : p ≤ q)
    (τ : S → R) (hmul : ∀ x y, τ (x * y) = τ x * τ y)
    {s t : P.Presentation} (sn : s.num = splitNum τ p.num) (sd : s.den = τ p.den)
    (tn : t.num = splitNum τ q.num) (td : t.den = τ q.den) : s ≤ t := by
  obtain ⟨r, hr, hn⟩ := Presentation.le_def.mp h
  refine Presentation.le_def.mpr ⟨τ r, by rw [td, hr, hmul, sd], fun x hx ↦ ?_⟩
  rw [sn, mem_splitNum] at hx
  rw [tn, mem_splitNum]
  rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
  · exact Or.inl (zero_mul _)
  · exact Or.inl (by rw [sub_mul, one_mul, ← hmul, one_mul, sub_self])
  · exact Or.inr (Or.inr ⟨_, hn y hy, hmul _ _⟩)

variable {W : Opens ↥(spa J)}
open scoped Classical

private theorem map_mem (a : Projection J K e) (T : Finset R) (s : R) (w : ↥(spa K)) :
    a.point w ∈ spaBasicOpen J T s ↔ w ∈ spaBasicOpen K (T.image a.π) (a.π s) := by
  rw [mem_spaBasicOpen, mem_spaBasicOpen, point_val, ← comap_preimage_rationalSubset_inter_spa a.π
    a.quot.continuous a.plus_mem]
  exact ⟨fun h ↦ ⟨h, w.property⟩, fun h ↦ h.1⟩

/-- Project a presentation to the member by applying the quotient map to its entries. -/
private def down (a : Projection J K e) (Q : PairOfDefinition S) (i : PresentationIndex (P := P) J W) :
    PresentationIndex (P := Q) K ((Opens.map a.point).obj W) := by
  have ho : IsOpen (Ideal.span (i.pres.num.image a.π : Set S) : Set S) := by
    rw [Finset.coe_image, ← Ideal.map_span, IsTateRing.eq_top_of_isOpen i.isOpen_span,
      Ideal.map_top, Submodule.top_coe]
    exact isOpen_univ
  exact ⟨⟨_, _, hasDenominatorPower_of_isOpen_span Q _ (a.π i.pres.den) _ ho⟩, ho,
    fun w h ↦ i.le_open ((a.map_mem _ _ w).mpr h)⟩

private theorem down_mono (a : Projection J K e) {i j : PresentationIndex (P := P) J W} (h : i ≤ j) :
    a.down Q i ≤ a.down Q j := by
  obtain ⟨r, hr, hn⟩ := Presentation.le_def.mp (show i.pres ≤ j.pres from h)
  apply Presentation.le_def.mpr
  refine ⟨a.π r, show a.π j.pres.den = a.π i.pres.den * _ by rw [hr, map_mul], ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show y ∈ i.pres.num.image a.π from hy)
  exact Finset.mem_image.mpr ⟨_, hn x hx, map_mul _ _ _⟩

private theorem back_one (a : Projection J K e) : a.back 1 = e := by rw [← map_one a.π, back_π, one_mul]

private theorem back_open (a : Projection J K e) (T : Finset S) (h : IsOpen (Ideal.span (T : Set S) : Set S)) :
    IsOpen (Ideal.span (splitNum a.back T : Set R) : Set R) := by
  apply open_splitNum a.back _ _ a.back_mul T h
  · rw [← map_zero a.π, back_π, zero_mul]
  · intro x y
    obtain ⟨x, rfl⟩ := a.quot.surjective x
    obtain ⟨y, rfl⟩ := a.quot.surjective y
    rw [← map_add, back_π, back_π, back_π, add_mul]

private theorem den_ne {T : Finset R} {s : R} {v : ↥(spa J)}
    (h : v ∈ spaBasicOpen J T s) : v.val.valuation s ≠ 0 := by
  have h' := ((mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp h)).2.2
  rw [← valuation_le_iff, map_zero, not_le] at h'
  exact h'.ne'

private theorem up_le (a : Projection J K e) (j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)) :
    spaBasicOpen J (splitNum a.back j.pres.num) (a.back j.pres.den) ≤ W := by
  intro v hv
  have he : v.val.valuation e ≠ 0 := fun h ↦ den_ne hv (by rw [back, map_mul, h, mul_zero])
  obtain ⟨w, rfl⟩ := a.point_surj he
  apply j.le_open
  rw [a.map_mem, π_back] at hv
  rw [mem_spaBasicOpen, mem_rationalSubset_iff] at hv ⊢
  exact ⟨w.property, fun t ht ↦ hv.2.1 t (Finset.mem_image.mpr
    ⟨a.back t, mem_splitNum.mpr (.inr (.inr ⟨t, ht, rfl⟩)), a.π_back t⟩), hv.2.2⟩

/-- Lift a member presentation by extending by zero outside the member. -/
private def up (a : Projection J K e) (P : PairOfDefinition R)
    (j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)) :
    PresentationIndex (P := P) J W :=
  ⟨⟨_, _, hasDenominatorPower_of_isOpen_span P _ (a.back j.pres.den) _
    (a.back_open _ j.isOpen_span)⟩, a.back_open _ j.isOpen_span, a.up_le j⟩

private theorem up_mono (a : Projection J K e) {i j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)}
    (h : i ≤ j) : a.up P i ≤ a.up P j :=
  split_mono (show i.pres ≤ j.pres from h) a.back a.back_mul
    (s := (a.up P i).pres) (t := (a.up P j).pres) rfl rfl rfl rfl

private theorem le_up_down (a : Projection J K e) (i : PresentationIndex (P := P) J W) : i ≤ a.up P (a.down Q i) := by
  apply Presentation.le_def.mpr
  refine ⟨e, a.back_π i.pres.den, fun t ht ↦ ?_⟩
  exact mem_splitNum.mpr (.inr (.inr ⟨_, Finset.mem_image_of_mem a.π ht, a.back_π t⟩))

private theorem cut_le (d : R) (i : PresentationIndex (P := P) J W) :
    spaBasicOpen J (splitNum (· * d) i.pres.num) (i.pres.den * d) ≤ W ⊓ unitLocus J d := by
  intro v hv
  have hn := den_ne hv
  rw [map_mul] at hn
  have hdv := right_ne_zero_of_mul hn
  refine ⟨i.le_open ?_, mem_unitLocus.mpr hdv⟩
  have hv' := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hv)
  rw [mem_spaBasicOpen, mem_rationalSubset_iff]
  refine ⟨v.property, fun t ht ↦ ?_, ?_⟩
  · have h := hv'.2.1 (t * d) (mem_splitNum.mpr (.inr (.inr ⟨t, ht, rfl⟩)))
    rw [← valuation_le_iff, map_mul, map_mul, mul_le_mul_iff_left₀ (pos_of_ne_zero hdv)] at h
    exact (valuation_le_iff _ _ _).mp h
  · rw [← valuation_le_iff, map_zero, not_le]
    exact pos_of_ne_zero (left_ne_zero_of_mul hn)

private theorem cut_mul (hd : IsIdempotentElem e) (x y : R) : x * y * e = x * e * (y * e) := by
  rw [mul_mul_mul_comm x e, hd.eq]

/-- Restrict a presentation to the clopen where `d` is invertible. We use `d = 1 - e`. -/
private def away (d : R) (hd : IsIdempotentElem d) (i : PresentationIndex (P := P) J W) :
    PresentationIndex (P := P) J (W ⊓ unitLocus J d) := by
  have ho := open_splitNum (· * d) (zero_mul _) (fun _ _ ↦ add_mul _ _ _)
    (cut_mul hd) _ i.isOpen_span
  exact ⟨⟨_, _, hasDenominatorPower_of_isOpen_span P _ (i.pres.den * d) _ ho⟩, ho,
    cut_le d i⟩

private theorem away_mono {d : R} (hd : IsIdempotentElem d)
    {i j : PresentationIndex (P := P) J W} (h : i ≤ j) : away d hd i ≤ away d hd j :=
  split_mono (show i.pres ≤ j.pres from h) (· * d) (cut_mul hd)
    (s := (away d hd i).pres) (t := (away d hd j).pres) rfl rfl rfl rfl

private theorem le_away {d : R} (hd : IsIdempotentElem d) (i : PresentationIndex (P := P) J W) :
    i.pres ≤ (away d hd i).pres :=
  Presentation.le_def.mpr ⟨d, rfl, fun t ht ↦ mem_splitNum.mpr (.inr (.inr ⟨t, ht, rfl⟩))⟩

private theorem away_factor {d : R} (hd : IsIdempotentElem d) (i : PresentationIndex (P := P) J W) :
    Factor (Presentation.restrictionHom (le_away hd i)) ((locMap i.pres).val d) := by
  let b := (locMap (away d hd i).pres).val
  have hunit : IsUnit (b (i.pres.den * d)) := (localizes _).unit
  rw [map_mul] at hunit
  have hb := (IsIdempotentElem.iff_eq_one_of_isUnit (isUnit_of_mul_isUnit_right hunit)).mp
    (hd.map b)
  refine make_factor _ (RingHom.id R) Topology.IsQuotientMap.id (loc_res _) hd hb
    (fun x hx ↦ by rw [show x = 0 from hx, mul_zero]) rfl ?_
  intro t ht
  refine ⟨t, rfl, ?_⟩
  rcases mem_splitNum.mp ht with rfl | rfl | ⟨y, hy, rfl⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl (by rw [one_mul, mul_sub, mul_one, hd.eq, sub_self])
  · exact Or.inr ⟨y, hy, by rw [mul_comm y, ← mul_assoc, hd.eq]⟩

private theorem up_num (a : Projection J K e) (j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W))
    (t : R) (ht : t ∈ splitNum a.back j.pres.num) : a.π t = 0 ∨ a.π t ∈ j.pres.num := by
  rcases mem_splitNum.mp ht with rfl | rfl | ⟨x, hx, rfl⟩
  · exact Or.inl (map_zero _)
  · exact Or.inl (by rw [map_sub, map_one, π_back, sub_self])
  · exact Or.inr (by rwa [π_back])

private theorem send_exists (a : Projection J K e) (P : PairOfDefinition R)
    (j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)) :
    ∃ f : (a.up P j).pres.completionLocObj ⟶ j.pres.completionLocObj,
      f.hom.val.comp (locMap (a.up P j).pres).val = (locMap j.pres).val.comp a.π :=
  loc_push a.π a.quot.continuous (a.π_back j.pres.den) (a.up_num j)

private def send (a : Projection J K e) (P : PairOfDefinition R)
    (j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)) :
    (a.up P j).pres.completionLocObj ⟶ j.pres.completionLocObj := (a.send_exists P j).choose

private theorem send_natural (a : Projection J K e) {i j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)}
    (h : i ≤ j) :
    a.send P i ≫ Presentation.restrictionHom h =
      Presentation.restrictionHom (a.up_mono h) ≫ a.send P j := by
  apply loc_ext
  change ((Presentation.restrictionHom h).hom.val.comp (a.send P i).hom.val).comp _ =
    ((a.send P j).hom.val.comp (Presentation.restrictionHom (a.up_mono h)).hom.val).comp _
  rw [RingHom.comp_assoc, RingHom.comp_assoc, loc_res, send, send,
    (a.send_exists P i).choose_spec, (a.send_exists P j).choose_spec, ← RingHom.comp_assoc, loc_res]

private def proj (a : Projection J K e) (Q : PairOfDefinition S) (i : PresentationIndex (P := P) J W) :
    i.pres.completionLocObj ⟶ (a.down Q i).pres.completionLocObj :=
  Presentation.restrictionHom (a.le_up_down i) ≫ a.send P (a.down Q i)

private theorem proj_spec (a : Projection J K e) (Q : PairOfDefinition S) (i : PresentationIndex (P := P) J W) :
    (a.proj Q i).hom.val.comp (locMap i.pres).val =
      (locMap (a.down Q i).pres).val.comp a.π := by
  change ((a.send P (a.down Q i)).hom.val.comp
    (Presentation.restrictionHom (a.le_up_down i)).hom.val).comp _ = _
  rw [RingHom.comp_assoc, loc_res]
  exact (a.send_exists P _).choose_spec

private theorem proj_factor (a : Projection J K e) (Q : PairOfDefinition S) (i : PresentationIndex (P := P) J W) :
    Factor (a.proj Q i) ((locMap i.pres).val e) := by
  refine make_factor _ a.π a.quot (a.proj_spec Q i) a.idem
    (by rw [a.one, map_one]) a.ker (by rw [map_mul, a.one, mul_one]; rfl) ?_
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show t ∈ i.pres.num.image a.π from ht)
  exact ⟨x, rfl, .inr ⟨x, hx, rfl⟩⟩

private theorem proj_natural (a : Projection J K e) {i j : PresentationIndex (P := P) J W} (h : i ≤ j) :
    Presentation.restrictionHom h ≫ a.proj Q j =
      a.proj Q i ≫ Presentation.restrictionHom (a.down_mono h) := by
  rw [proj, proj, Category.assoc, send_natural, ← Category.assoc, ← Category.assoc,
    Presentation.restrictionHom_comp, Presentation.restrictionHom_comp]

private theorem split_at (a : Projection J K e) (Q : PairOfDefinition S) (i : PresentationIndex (P := P) J W)
    (E : CompleteSeparatedTopCommRingCat.{u}) :
    Function.Bijective (fun z : E ⟶ i.pres.completionLocObj ↦
      (z ≫ Presentation.restrictionHom (le_away a.idem.one_sub i), z ≫ a.proj Q i)) := by
  have hf := away_factor a.idem.one_sub i
  rw [map_sub, map_one] at hf
  exact factor_pair hf (a.proj_factor Q i) E

/-- Projecting a lifted presentation may add zero to the numerator set. The resulting
refinement has a left inverse compatible with the projection. -/
private theorem send_eq (a : Projection J K e) (P : PairOfDefinition R)
    (j : PresentationIndex (P := Q) K ((Opens.map a.point).obj W)) :
    ∃ (h : j ≤ a.down Q (a.up P j))
      (r : (a.down Q (a.up P j)).pres.completionLocObj ⟶ j.pres.completionLocObj),
      Presentation.restrictionHom h ≫ r = 𝟙 _ ∧ a.proj Q (a.up P j) ≫ r = a.send P j := by
  let k := a.down Q (a.up P j)
  have hd : k.pres.den = j.pres.den := a.π_back _
  have h : j ≤ k := by
    apply Presentation.le_def.mpr
    refine ⟨1, hd.trans (mul_one _).symm, fun t ht ↦ ?_⟩
    rw [mul_one]
    exact Finset.mem_image.mpr ⟨a.back t, mem_splitNum.mpr (.inr (.inr ⟨t, ht, rfl⟩)), a.π_back t⟩
  have hn (x) (hx : x ∈ k.pres.num) : x = 0 ∨ x ∈ j.pres.num := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp
      (show x ∈ (a.up P j).pres.num.image a.π from hx)
    exact a.up_num j y hy
  obtain ⟨r, hr⟩ := loc_push (p := k.pres) (q := j.pres) (RingHom.id S) continuous_id hd hn
  refine ⟨h, r, loc_ext ?_, loc_ext ?_⟩
  · change (r.hom.val.comp (Presentation.restrictionHom h).hom.val).comp _ = (locMap j.pres).val
    rw [RingHom.comp_assoc, loc_res]
    exact hr
  · change (r.hom.val.comp (a.proj Q (a.up P j)).hom.val).comp _ = _
    rw [RingHom.comp_assoc, proj_spec, ← RingHom.comp_assoc, hr]
    exact (a.send_exists P j).choose_spec.symm

/-! ### Passing from the two factors to the presentation limit

The map to the member is specified at each member presentation by its lift. Conversely,
`split_at` recovers a section at each ambient presentation from the two coordinates.
Uniqueness at each presentation makes these sections compatible with refinement. -/

private theorem app_exists (a : Projection J K e) (P : PairOfDefinition R) (Q : PairOfDefinition S)
    (W : Opens ↥(spa J)) :
    ∃ f : (presentationLimitPresheaf P J).obj (op W) ⟶
      (presentationLimitPresheaf Q K).obj (op ((Opens.map a.point).obj W)),
      ∀ j, f ≫ leg j = leg (a.up P j) ≫ a.send P j := by
  apply leg_lift
  intro i j h
  rw [Category.assoc, send_natural, ← Category.assoc, leg_refine]

private def arrow (a : Projection J K e) (P : PairOfDefinition R) (Q : PairOfDefinition S) :
    presentationLimitPresheaf P J ⟶ (Opens.map a.point).op ⋙ presentationLimitPresheaf Q K where
  app W := (a.app_exists P Q W.unop).choose
  naturality := by
    rintro ⟨W⟩ ⟨V⟩ f
    have h : V ≤ W := f.unop.le
    have he : f = (homOfLE h).op := Subsingleton.elim _ _
    rw [he]
    apply leg_ext
    intro j
    have hv : (Opens.map a.point).obj V ≤ (Opens.map a.point).obj W :=
      ((Opens.map a.point).map (homOfLE h)).le
    change _ = (_ ≫ (presentationLimitPresheaf Q K).map (homOfLE hv).op) ≫ _
    rw [Category.assoc, Category.assoc, leg_res hv, (a.app_exists P Q W).choose_spec,
      (a.app_exists P Q V).choose_spec, ← Category.assoc, leg_res]
    rfl

private theorem arrow_leg (a : Projection J K e) (P : PairOfDefinition R) (Q : PairOfDefinition S)
    (i : PresentationIndex (P := P) J W) :
    (a.arrow P Q).app (op W) ≫ leg (a.down Q i) = leg i ≫ a.proj Q i := by
  rw [proj, ← Category.assoc, leg_refine]
  exact (a.app_exists P Q W).choose_spec _

private theorem split_inj (a : Projection J K e) (P : PairOfDefinition R) (Q : PairOfDefinition S)
    {x y : E ⟶ (presentationLimitPresheaf P J).obj (op W)}
    (h₁ : res (inf_le_left (b := unitLocus J (1 - e))) x = res inf_le_left y)
    (h₂ : x ≫ (a.arrow P Q).app (op W) = y ≫ (a.arrow P Q).app (op W)) : x = y := by
  apply leg_ext
  intro i
  apply (a.split_at Q i E).1
  apply Prod.ext
  · let k := away _ a.idem.one_sub i
    let j : PresentationIndex (P := P) J W := ⟨k.pres, k.isOpen_span, k.le_open.trans inf_le_left⟩
    have h : i ≤ j := le_away a.idem.one_sub i
    change (x ≫ leg i) ≫ Presentation.restrictionHom h = (y ≫ leg i) ≫ Presentation.restrictionHom h
    rw [Category.assoc, Category.assoc, leg_refine]
    have := congrArg (· ≫ leg k) h₁
    rw [res, res, Category.assoc, Category.assoc, leg_res] at this
    exact this
  · have := congrArg (· ≫ leg (a.down Q i)) h₂
    rw [Category.assoc, Category.assoc, arrow_leg] at this
    exact (Category.assoc _ _ _).trans (this.trans (Category.assoc _ _ _).symm)

private theorem assemble (a : Projection J K e) (P : PairOfDefinition R) (Q : PairOfDefinition S)
    (y : E ⟶ (presentationLimitPresheaf P J).obj (op (W ⊓ unitLocus J (1 - e))))
    (z : E ⟶ (presentationLimitPresheaf Q K).obj (op ((Opens.map a.point).obj W))) :
    ∃ x : E ⟶ (presentationLimitPresheaf P J).obj (op W),
      ∀ i : PresentationIndex (P := P) J W,
        (x ≫ leg i) ≫ Presentation.restrictionHom (le_away a.idem.one_sub i) =
          y ≫ leg (away _ a.idem.one_sub i) ∧
        (x ≫ leg i) ≫ a.proj Q i = z ≫ leg (a.down Q i) := by
  have ht (i : PresentationIndex (P := P) J W) := (a.split_at Q i E).2
    (y ≫ leg (away _ a.idem.one_sub i), z ≫ leg (a.down Q i))
  choose t h using ht
  have ht' (i) := congrArg Prod.fst (h i)
  have ht'' (i) := congrArg Prod.snd (h i)
  dsimp only at ht' ht''
  have hn {i j : PresentationIndex (P := P) J W} (k : i ≤ j) :
      t i ≫ Presentation.restrictionHom k = t j := by
    apply (a.split_at Q j E).1
    rw [h]
    apply Prod.ext
    · dsimp only
      have l := away_mono a.idem.one_sub k
      have he : Presentation.restrictionHom k ≫ Presentation.restrictionHom (le_away a.idem.one_sub j) =
          Presentation.restrictionHom (le_away a.idem.one_sub i) ≫ Presentation.restrictionHom l := by
        rw [Presentation.restrictionHom_comp, Presentation.restrictionHom_comp]
      rw [Category.assoc, he, ← Category.assoc, ht', Category.assoc, leg_refine]
    · dsimp only
      rw [Category.assoc, proj_natural, ← Category.assoc, ht'', Category.assoc, leg_refine]
  obtain ⟨x, hx⟩ := leg_lift t hn
  exact ⟨x, fun i ↦ by rw [hx]; exact ⟨ht' i, ht'' i⟩⟩

private theorem splits (a : Projection J K e) (hK : IsRingOfIntegralElements K) (hQ : Q.ringOfDefinition ≤ K)
    (P : PairOfDefinition R) :
    SplitsOff (presentationLimitPresheaf P J) (unitLocus J (1 - e))
      (presentationLimitPresheaf Q K) := by
  refine ⟨a.point, a.arrow P Q, fun E W ↦ ⟨fun _ _ h ↦
    a.split_inj P Q (congrArg Prod.fst h) (congrArg Prod.snd h), ?_⟩⟩
  rintro ⟨y, z⟩
  obtain ⟨x, hx⟩ := a.assemble P Q y z
  refine ⟨x, Prod.ext ?_ ?_⟩
  · apply leg_ext
    intro j
    let i : PresentationIndex (P := P) J W := ⟨j.pres, j.isOpen_span, j.le_open.trans inf_le_left⟩
    have hem : spaBasicOpen K (a.down Q i).pres.num (a.down Q i).pres.den ≤ ⊥ := by
      intro w hw
      have hm := (j.le_open ((a.map_mem _ _ w).mpr hw)).2
      have hn := (mem_complement a.idem).mp hm
      apply hn
      rw [mem_unitLocus]
      intro h
      have h' : (a.point w).val.valuation e ≤ (a.point w).val.valuation 0 := by rw [map_zero, h]
      have ht := (valuation_le_iff _ _ _).mp h'
      rw [point_val, comap_vle, ← valuation_le_iff, a.one, map_one, map_zero, map_zero] at ht
      exact one_ne_zero (le_antisymm ht zero_le)
    have : Subsingleton (a.down Q i).pres.completionLocObj :=
      empty_completion hK hQ ⟨_, (a.down Q i).isOpen_span, hem⟩
    dsimp only [res]
    rw [Category.assoc, leg_res]
    apply (a.split_at Q i E).1
    apply Prod.ext
    · have l : j ≤ away _ a.idem.one_sub i := le_away a.idem.one_sub i
      change (x ≫ leg i) ≫ _ = (y ≫ leg j) ≫ Presentation.restrictionHom l
      rw [(hx i).1, Category.assoc, leg_refine]
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  · apply leg_ext
    intro j
    obtain ⟨h, r, hr, hs⟩ := a.send_eq P j
    change (x ≫ (a.app_exists P Q W).choose) ≫ leg j = z ≫ leg j
    rw [Category.assoc, (a.app_exists P Q W).choose_spec, ← hs, ← Category.assoc,
      ← Category.assoc, (hx _).2, ← leg_refine h, Category.assoc, Category.assoc, hr, Category.comp_id]

end Projection

end LocalizationFactors

section MemberFactors

open ValuationSpectrum Filter Topology
attribute [local instance] tailNormedRing

private theorem supported_lift (A : AdmissibleFamily M ρ) (i : ℕ)
    (y : (A.member i).test.carrier) :
    ∃ x : FamilyTestRing A, (familyTestProj A i).toRingHom x = y ∧ ‖x‖ ≤ A.memberNorm i y := by
  let v (j : ℕ) : (A.member j).test.carrier := if h : i = j then h ▸ y else 0
  have hv (j) : A.memberNorm j (v j) ≤ A.memberNorm i y := by
    by_cases h : i = j
    · subst j; simp only [v, dite_true, le_refl]
    · rw [show v j = 0 from dite_eq_right h, (member_norm_spec A j).2.2.2.2]
      exact (member_norm_spec A i).1 _
  let q : BoundedProduct A := ⟨v, _, hv⟩
  have hq : q ∈ vanishingIdeal A := by
    change Tendsto (fun j ↦ A.memberNorm j (v j)) cofinite (𝓝 0)
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with j hj
    rw [show v j = 0 from dite_eq_right hj.ne, (member_norm_spec A j).2.2.2.2]
  have hmem : q ∈ familyTestSubring A :=
    ⟨0, by rw [map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem.mpr hq).symm⟩
  exact ⟨⟨q, hmem⟩, show v i = y from dite_eq_left rfl,
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hv)⟩

private theorem member_quotient (A : AdmissibleFamily M ρ) (i : ℕ) :
    IsQuotientMap ((familyTestProj A i).toRingHom : FamilyTestRing A → (A.member i).test.carrier) := by
  let π : FamilyTestRing A →+* (A.member i).test.carrier := (familyTestProj A i).toRingHom
  suffices IsOpenQuotientMap π from this.isQuotientMap
  refine ⟨fun y ↦ (supported_lift A i y).imp fun _ h ↦ h.1, (familyTestProj_axioms A i).1,
    (IsTopologicalAddGroup.isOpenMap_iff_nhds_zero (f := π)).mpr ?_⟩
  intro U hU
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (show π ⁻¹' U ∈ 𝓝 0 from hU)
  have h := normalizedSpectralNorm_spec (A.member i).test _ (A.isUnit_h i)
    ((A.member i).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁
  refine (h.2.2.2.2.2.2.2 U).mpr ⟨ε, hε, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hn⟩ := supported_lift A i y
  rw [← hx]
  exact hs (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hn.trans_lt hy))

/-- Paper: Complete IV.1.3.1, p. 384. A sequence supported on one index splits the
projection to that member. Its norm is at most the norm of the prescribed coordinate. -/
private theorem split_single_member (A : AdmissibleFamily M ρ)
    (hm : ∀ i, (A.member i).test.plus =
      Huber.powerBoundedSubring (A.member i).test.carrier)
    (P : Huber.PairOfDefinition (FamilyTestRing A))
    (i : ℕ) (Q : Huber.PairOfDefinition (A.member i).test.carrier)
    (hK : Huber.IsRingOfIntegralElements (A.member i).test.plus)
    (hQ : Q.ringOfDefinition ≤ (A.member i).test.plus) :
    SplitsOff (presentationLimitPresheaf P (familyTestPlus A))
      (unitLocus (familyTestPlus A) (1 - single A i))
      (presentationLimitPresheaf Q (A.member i).test.plus) := by
  let π : FamilyTestRing A →+* (A.member i).test.carrier := (familyTestProj A i).toRingHom
  have hp : (familyTestPlus A).map π = (A.member i).test.plus := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← compatiblePlus_eq_of_powerBounded A hm] at hx
      exact (familyTestProj_axioms A i).2 x hx
    · intro y hy
      obtain ⟨x, hx, hn⟩ := supported_lift A i y
      refine ⟨x, hn.trans ?_, hx⟩
      exact Real.iSup_le (fun v : RankOneSpectrum (A.member i).test ((A.member i).pt.coord 1) ρ ↦
        v.le_one_on_plus _ hy) zero_le_one
  have he : π (single A i) = 1 := (single_apply A i i).trans (ite_eq_left rfl)
  have hk (x) (hx : π x = 0) : single A i * x = 0 := by
    apply family_ring_ext A
    intro j
    change (single A i).val.val j * x.val.val j = 0
    rw [single_apply]
    split
    · subst j; rw [one_mul]; exact hx
    · exact zero_mul _
  let a : Projection (familyTestPlus A) (A.member i).test.plus (single A i) :=
    ⟨π, member_quotient A i, hp, single_idem A i, he, hk⟩
  exact a.splits hK hQ P

end MemberFactors

/-- Paper: Complete IV.1.3.1, p. 384. The family ring with its unit ball is sheafy
when the members are sheafy with their unit balls and the fixed-place or eventual
norm condition holds. -/
theorem familyTest_sheafy (A : AdmissibleFamily M ρ)
    (hm : ∀ i, (A.member i).test.plus =
      Huber.powerBoundedSubring (A.member i).test.carrier)
    (hs : ∀ i, IsSheafyWithIntegralElements (A.member i).test.plus)
    (hk : (∃ w, IsFixedPlaceFamily A w) ∨ IsVaryingResidueCharFamily A) :
    IsSheafyWithIntegralElements (familyTestPlus A) := by
  have hJ : Huber.IsRingOfIntegralElements (familyTestPlus A) := by
    rw [← compatiblePlus_eq_of_powerBounded A hm]
    exact ⟨(familyTest A).isOpen_plus, (familyTest A).isIntegrallyClosedIn_plus,
      (familyTest A).le_powerBounded⟩
  refine ⟨hJ, fun P hP ↦ ?_⟩
  let D := fun i ↦ unitLocus (familyTestPlus A) (1 - single A i)
  have hd (v : ↥(ValuationSpectrum.spa (familyTestPlus A))) (i : ℕ) :
      v ∈ D i ↔ v ∉ unitLocus (familyTestPlus A) (single A i) :=
    mem_complement (single_idem A i)
  apply sheaf_from_factors hJ hP D
  · intro i
    have he : ((D i : Set ↥(ValuationSpectrum.spa (familyTestPlus A)))ᶜ) =
        (unitLocus (familyTestPlus A) (single A i) : Set ↥(ValuationSpectrum.spa (familyTestPlus A))) := by
      ext x
      simp only [Set.mem_compl_iff, SetLike.mem_coe, hd, not_not]
    rw [he]
    exact (unitLocus _ _).isOpen
  · intro U V
    simp only [hd]
    exact boundary_chain A hk P U V
  · intro i
    obtain ⟨Q, hQ⟩ := Huber.exists_pairOfDefinition_ringOfDefinition_le
      (A.member i).test.isOpen_plus
    exact ⟨_, _, _, (hs i).2 Q hQ, split_single_member A hm P i Q (hs i).1 hQ⟩

/-- Paper: Complete Lemma IV.1.3.1.1, p. 384. For the identity algebra on the family ring,
the boundary projection and tail projection supply the sections for existence and uniqueness.
The identity reindexing and identity map of families supply the compatibility hypotheses. -/
theorem tail_section_identity_witness (A : AdmissibleFamily M ρ) :
    let R := FamilyTestRing A
    let σ := (id : ℕ → ℕ)
    let hσ : Filter.Tendsto σ Filter.cofinite Filter.cofinite := Filter.tendsto_id
    let Φ := FamilyHom.id A
    let α := RingHom.id R
    Module.Finite R R ∧ Algebra.Etale R R ∧
    ∃ (N : ℕ) (s : @AlgHom R R (FamilyTestRing (A.tail N)) _ _ _ _
        (tailRingHom A N).toAlgebra)
      (t : @AlgHom R R (FamilyTestRing ((A.subfamily σ hσ).tail N)) _ _ _ _
        ((tailRingHom (A.subfamily σ hσ) N).comp (subfamilyRingHom A σ hσ)).toAlgebra),
      (∀ f : R, s.toFun f = tailRingHom A N f) ∧
      (∀ f : R, (familyTestToHorizontal (A.tail N)).toRingHom (s.toFun f) =
        (familyTestToHorizontal A).toRingHom f) ∧
      (∀ f : R, (familyTestToHorizontal ((A.subfamily σ hσ).tail N)).toRingHom (t.toFun f) =
        (familyTestToHorizontal (A.tail N)).toRingHom (s.toFun f)) ∧
      (∀ f : R, (familyTestToHorizontal (A.tail N)).toRingHom (s.toFun (α f)) =
        Φ.boundaryMap ((familyTestToHorizontal (A.tail N)).toRingHom (s.toFun f))) ∧
      α.comp (algebraMap R R) = (algebraMap R R).comp Φ.toRingHom := by
  let R := FamilyTestRing A
  let σ := (id : ℕ → ℕ)
  let A' := A.subfamily σ Filter.tendsto_id
  let p := tailRingHom A 0
  let q := (tailRingHom A' 0).comp (subfamilyRingHom A σ Filter.tendsto_id)
  let : Algebra R (FamilyTestRing (A.tail 0)) := p.toAlgebra
  let : Algebra R (FamilyTestRing (A'.tail 0)) := q.toAlgebra
  let s : R →ₐ[R] FamilyTestRing (A.tail 0) := { p with commutes' := fun _ ↦ rfl }
  let t : R →ₐ[R] FamilyTestRing (A'.tail 0) := { q with commutes' := fun _ ↦ rfl }
  refine ⟨inferInstance, inferInstance, 0, s, t, fun _ ↦ rfl, tail_boundary A 0, ?_, fun _ ↦ rfl, rfl⟩
  intro f
  exact (tail_boundary A' 0 (subfamilyRingHom A σ Filter.tendsto_id f)).trans
    ((RingHom.congr_fun (subfamilyRingHom_spec A σ Filter.tendsto_id).2 f).trans
      (tail_boundary A 0 f).symm)

/-- Paper: Complete IV.1.3.1, p. 384. The single rational domain with numerator
and denominator one covers the spectrum and restricts to the same domain on every tail. -/
theorem familyTest_rationalCover_identity_witness (A : AdmissibleFamily M ρ) :
    Ideal.span ({1} : Set (FamilyTestRing A)) = ⊤ ∧
    (∀ {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation (FamilyTestRing A) Γ₀), v (1 : FamilyTestRing A) ≠ 0 ∧ v 1 ≤ v 1) ∧
    ∀ N, IsUnit (tailRingHom A N 1) ∧ tailRingHom A N 1 ∈ familyTestPlus (A.tail N) := by
  refine ⟨Ideal.span_singleton_one, fun v ↦ ⟨?_, le_rfl⟩, fun N ↦ ?_⟩
  · exact (v.map_one).trans_ne one_ne_zero
  · rw [(tailRingHom A N).map_one]
    exact ⟨isUnit_one, (familyTestPlus (A.tail N)).one_mem⟩

end TailExtensionAndSheafiness

/-! ### Sanity checks and joint witness statements -/

section NonVacuityWitness

/-- Joint-hypothesis non-vacuity and sanity witness for §IV.1.3.1 (proved outright, standard axioms only):
1. `0 < (1/2 : ℝ) < 1`;
2. `normalizedSpectralNorm` vanishes at `0` on every `UniformTateTest B` and `u : S.carrier`;
3. `horizontalNorm ℚ (1/2)` evaluates genuinely to `0` at `0`, `1` at `1`, and `1/2` at `X`
   (witnessing that the `f = 0` totalization branch does not collapse nonzero elements). -/
theorem familyTest_nonvacuous :
    let ρ : ℝ := 1 / 2
    let z : HorizontalField ℚ := HorizontalField.ofPowerSeries ℚ PowerSeries.X
    0 < ρ ∧ ρ < 1 ∧
    (∀ {B : Type u} [CommRing B] (S : UniformTateTest B) (u : S.carrier),
      normalizedSpectralNorm S u ρ 0 = 0) ∧
    horizontalNorm ℚ ρ 0 = 0 ∧
    horizontalNorm ℚ ρ 1 = 1 ∧
    horizontalNorm ℚ ρ z = 1 / 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro B _ S u
    unfold normalizedSpectralNorm
    have hset : (Set.range fun x : RankOneSpectrum S u (1 / 2 : ℝ) ↦ x.seminorm 0) ⊆ {0} := by
      rintro _ ⟨x, rfl⟩
      simp
    rcases Set.eq_empty_or_nonempty
        (Set.range fun x : RankOneSpectrum S u (1 / 2 : ℝ) ↦ x.seminorm 0) with hem | hne
    · rw [hem, Real.sSup_empty]
    · have heq : (Set.range fun x : RankOneSpectrum S u (1 / 2 : ℝ) ↦ x.seminorm 0) = {0} :=
        Set.Subset.antisymm hset (fun y hy ↦ by
          rcases hne with ⟨a, ha⟩
          have ha0 : a = 0 := Set.mem_singleton_iff.mp (hset ha)
          rw [Set.mem_singleton_iff.mp hy, ← ha0]
          exact ha)
      rw [heq, csSup_singleton]
  · simp [horizontalNorm]
  · have h1 : (1 : HorizontalField ℚ) ≠ 0 := one_ne_zero
    simp [horizontalNorm, h1]
  · have hz_ne : HorizontalField.ofPowerSeries ℚ PowerSeries.X ≠ 0 := by
      intro h
      have hc := congrArg (fun f : HorizontalField ℚ ↦ (HorizontalField.toLaurentSeries ℚ f).coeff 1) h
      change (HahnSeries.embDomain Nat.castOrderEmbedding
        (HahnSeries.toPowerSeries.symm (PowerSeries.X : PowerSeries ℚ))).coeff
          (Nat.castOrderEmbedding 1) = 0 at hc
      rw [HahnSeries.embDomain_coeff] at hc
      change PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℚ) = 0 at hc
      rw [PowerSeries.coeff_X] at hc
      simp at hc
    have hord : (HorizontalField.toLaurentSeries ℚ
        (HorizontalField.ofPowerSeries ℚ PowerSeries.X)).order = 1 := by
      have hX : HorizontalField.toLaurentSeries ℚ
          (HorizontalField.ofPowerSeries ℚ PowerSeries.X) =
          HahnSeries.single (1 : ℤ) (1 : ℚ) := by
        ext n
        cases n with
        | ofNat m =>
          change (HahnSeries.embDomain Nat.castOrderEmbedding
            (HahnSeries.toPowerSeries.symm (PowerSeries.X : PowerSeries ℚ))).coeff
              (Nat.castOrderEmbedding m) = (HahnSeries.single (1 : ℤ) (1 : ℚ)).coeff (m : ℤ)
          rw [HahnSeries.embDomain_coeff, HahnSeries.coeff_single]
          change PowerSeries.coeff m (PowerSeries.X : PowerSeries ℚ) = _
          rw [PowerSeries.coeff_X]
          by_cases hm : m = 1
          · subst hm; simp
          · simp [hm]
        | negSucc m =>
          change (HahnSeries.embDomain Nat.castOrderEmbedding _).coeff (Int.negSucc m) =
            (HahnSeries.single (1 : ℤ) (1 : ℚ)).coeff (Int.negSucc m)
          rw [HahnSeries.embDomain_of_notMem_range (by rintro ⟨k, hk⟩; cases hk),
            HahnSeries.coeff_single_of_ne (by omega)]
      rw [hX, HahnSeries.order_single one_ne_zero]
    simp [horizontalNorm, hz_ne, hord]

/-- Sanity check for `AdmissibleFamily`: taking a cofinite tail `Fam.tail N` shifts the index by
`N` and preserves both `IsFixedPlaceFamily` and `IsVaryingResidueCharFamily`. -/
theorem admissibleFamily_tail_preserves_kind
    {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {r : ℝ}
    (Fam : AdmissibleFamily M r) (N : ℕ) :
    (Fam.tail N).member 0 = Fam.member N ∧
    (∀ w, IsFixedPlaceFamily Fam w → IsFixedPlaceFamily (Fam.tail N) w) ∧
    (IsVaryingResidueCharFamily Fam → IsVaryingResidueCharFamily (Fam.tail N)) := by
  refine ⟨by change Fam.member (0 + N) = Fam.member N; simp, ?_, ?_⟩
  · intro w hfix i x
    exact hfix (i + N) x
  · intro hvar b hb
    exact (Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat N).eventually (hvar b hb)

end NonVacuityWitness

end Masullo.PartIV.Chapter1
