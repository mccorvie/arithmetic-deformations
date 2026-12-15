module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSmoothCartier.Forms
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.DeRham
import Mathlib.Algebra.Module.BigOperators

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (`thm:p-ht`), and Complete,
Theorem II.3.8.3.1, p. 209 (`2:thm:p-ht`). Classical Cartier spanning
on the characteristic-p fibre of a smooth algebra, given a section
of its presentation by a root algebra. The quotient map takes every
coefficient of the root algebra to a sum of monomials in p-th powers.
These are differential constants, so the retraction applies to the
ordinary de Rham complex in all degrees. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateSmoothCartier

open KaehlerDifferential exteriorPower HodgeTateCartier MvPolynomial

universe u

section Coefficients

variable (S : Type u) {L W : Type u} [CommRing S] [CommRing L] [Algebra S L]
    (p : ℕ) (x : W → L)

/-- A scalar, a monomial in p-th powers and a wedge of the one-forms
`xᵢ^(p-1) dxᵢ`. The monomial is recorded by a list with repetitions. -/
@[expose] def cartierSymbol (j : ℕ) (t : S × List W × (Fin j → W)) :
    ⋀[L]^j Ω[L⁄S] :=
  (algebraMap S L t.1 * (t.2.1.map (fun i => x i ^ p)).prod) •
    ιMulti L j (fun k => x (t.2.2 k) ^ (p-1) • D S L (x (t.2.2 k)))

private def coefficient (c : S × List W) : L :=
  algebraMap S L c.1 * (c.2.map (fun i => x i ^ p)).prod

private theorem expand {Z : Type u} [CommRing Z] [Algebra S Z]
    (y : W → Z) (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (g : Z →ₐ[S] L) (hg : ∀ i, g (y i) = x i ^ p) (z : Z) :
    ∃ l : List (S × List W), g z = (l.map (coefficient S p x)).sum := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hy
  obtain ⟨P, rfl⟩ := hy z
  induction P using MvPolynomial.induction_on with
  | C s =>
    refine ⟨[(s, [])], ?_⟩
    rw [aeval_C, g.commutes, List.map_singleton, List.sum_singleton, coefficient,
      List.map_nil, List.prod_nil, mul_one]
  | add P Q hP hQ =>
    obtain ⟨l, hl⟩ := hP
    obtain ⟨m, hm⟩ := hQ
    exact ⟨l ++ m, by rw [map_add, map_add, hl, hm, List.map_append, List.sum_append]⟩
  | mul_X P i hP =>
    obtain ⟨l, hl⟩ := hP
    refine ⟨l.map (fun c => (c.1, i :: c.2)), ?_⟩
    rw [map_mul, aeval_X, map_mul, hg, hl, ← smul_eq_mul, List.sum_smul,
      List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, coefficient, smul_eq_mul, List.map_cons, List.prod_cons,
      mul_assoc, mul_comm (x i ^ p)]

private theorem d_coefficient (hpS : (p : S) = 0) (c : S × List W) :
    D S L (coefficient S p x c) = 0 := by
  have hpow (a : L) : D S L (a ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S, hpS, zero_smul]
  have hprod (l : List W) : D S L (l.map (fun i => x i ^ p)).prod = 0 := by
    induction l with
    | nil => exact Derivation.map_one_eq_zero _
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, Derivation.leibniz, hpow, ih, smul_zero, smul_zero,
        add_zero]
  rw [coefficient, Derivation.leibniz, Derivation.map_algebraMap, hprod, smul_zero,
    smul_zero, add_zero]

private theorem scaled_wedge_closed {j : ℕ} (v : Fin j → L) (a : L) (ha : D S L a = 0) :
    deRhamDifferential j (a • ιMulti L j (fun i => v i ^ (p-1) • D S L (v i))) = 0 := by
  rw [AlternatingMap.map_smul_univ, smul_smul]
  let c := a * ∏ i, v i ^ (p-1)
  let u := Fin.cons (α := fun _ => L) c v
  let w := fun i => D S L (u i)
  let F := (ιMulti L (j+1) (M := Ω[L⁄S])).toMultilinearMap.toLinearMap w 0
  have hF (i : Fin j) : F (D S L (v i)) = 0 := by
    apply (ιMulti L (j+1)).map_eq_zero_of_eq
      (Function.update w 0 (D S L (v i))) _ (Fin.succ_ne_zero i)
    rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero i)]
    simp only [w, u, Fin.cons_succ]
  have hprod (s : Finset (Fin j)) : F (D S L (∏ i ∈ s, v i ^ (p-1))) = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Derivation.map_one_eq_zero, map_zero]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz, map_add, map_smul, ih, map_smul,
        Derivation.leibniz_pow, map_nsmul, map_smul, hF]
      simp only [smul_zero, add_zero]
  have hc : F (D S L c) = 0 := by
    unfold c
    rw [Derivation.leibniz, map_add, map_smul, hprod, ha, smul_zero, smul_zero,
      map_zero, add_zero]
  have h := deRhamDifferential_smul_ιMulti_D (A := S) j u
  simp only [u, Fin.cons_zero, Fin.cons_succ] at h
  refine h.trans ?_
  have he : F (w 0) = ιMulti L (j+1) w := by
    unfold F
    rw [MultilinearMap.toLinearMap_apply, Function.update_eq_self]
    rfl
  exact he.symm.trans hc

/-- Every symbol is closed, even for repeated coordinates or an empty wedge.
This implication uses only the characteristic of the base. -/
theorem cartierSymbol_closed (hpS : (p : S) = 0) (j : ℕ)
    (t : S × List W × (Fin j → W)) :
    deRhamDifferential j (cartierSymbol S p x j t) = 0 :=
  scaled_wedge_closed S p (fun k => x (t.2.2 k)) _ (d_coefficient S p x hpS (t.1, t.2.1))

end Coefficients

section RootDifferential

variable {Z W : Type u} [CommRing Z] [Fintype W] [LinearOrder W]
    (p : ℕ) [Fact p.Prime] (y : W → Z)

local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y

/-- The differential used by the root integration theorem is the ordinary
de Rham differential. Its argument is the output degree. -/
theorem formDTo_succ (hz : (p : Z) = 0) (j : ℕ) :
    formDTo p y (partials p y hz) hz (j+1) =
      deRhamDifferential (A := Z) (B := U) j := by
  refine deRhamDifferential_unique j _ fun b => ?_
  have h := formDTo_ιMulti p y (partials p y hz) hz (partials_apply p y hz)
    (b 0) (Fin.tail b)
  rw [Fin.cons_self_tail] at h
  exact h

private theorem mapForms_boundary (hz : (p : Z) = 0)
    {S L : Type u} [CommRing S] [CommRing L] [Algebra S L]
    (q : U →+* L) (hq : ∀ z, D S L (q (algebraMap Z U z)) = 0)
    (j : ℕ) (η : ⋀[U]^(j-1) Ω[U⁄Z]) :
    mapForms Z S q hq j (formDTo p y (partials p y hz) hz j η) =
      ((deRhamComplex S L).d (j-1) j).hom (mapForms Z S q hq (j-1) η) := by
  cases j with
  | zero =>
    rw [formDTo_zero, LinearMap.zero_apply, map_zero,
      (deRhamComplex S L).shape (0-1) 0 (by simp)]
    rfl
  | succ j =>
    rw [formDTo_succ]
    erw [deRhamComplex_d (A := S) (B := L) j]
    exact mapForms_d Z S q hq j η

end RootDifferential

section Retraction

variable {S L Z W : Type u} [CommRing S] [CommRing L] [CommRing Z]
    [Algebra S L] [Algebra S Z] (p : ℕ) (x : W → L) (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "r" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "b" => algebraMap Z U

private theorem expand_root (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (hx : ∀ i, q (r i) = x i) (z : Z) :
    ∃ l : List (S × List W), q (b z) = (l.map (coefficient S p x)).sum := by
  refine expand S p x y hy (q.comp (IsScalarTower.toAlgHom S Z U)) (fun i => ?_) z
  change q (b (y i)) = x i ^ p
  rw [← rootBasis_mk_X_pow, map_pow, map_pow, hx]

/-- The quotient to the smooth algebra kills the differentials of
all root coefficients, even when those coefficients are not in `S`. -/
theorem root_constants (hpS : (p : S) = 0) (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (z : Z) : D S L (q (b z)) = 0 := by
  obtain ⟨l, hl⟩ := expand_root p (fun i => q (r i)) y hy q (fun _ => rfl) z
  rw [hl]
  clear hl
  induction l with
  | nil => exact map_zero _
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, d_coefficient _ _ _ hpS, zero_add]

private theorem section_constants (σ : L →ₐ[S] U) (s : S) :
    D Z U (σ (algebraMap S L s)) = 0 := by
  rw [σ.commutes, IsScalarTower.algebraMap_apply S Z U, Derivation.map_algebraMap]

private theorem map_cartier_term (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (hx : ∀ i, q (r i) = x i) (hq : ∀ z, D S L (q (b z)) = 0)
    (j : ℕ) (v : Fin j → W) (z : Z) :
    ∃ l : List (S × List W × (Fin j → W)),
      mapForms Z S q.toRingHom hq j (z • ιMulti U j
        (fun k => (r (v k)) ^ (p-1) • D Z U (r (v k)))) =
        (l.map (cartierSymbol S p x j)).sum := by
  obtain ⟨l, hl⟩ := expand_root p x y hy q hx z
  refine ⟨l.map (fun c => (c.1, c.2, v)), ?_⟩
  rw [← algebraMap_smul U z, mapForms_smul, mapForms_wedge]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow, hx, hl,
    List.sum_smul, List.map_map]
  rfl

private theorem map_cartierForm [Fintype W] [LinearOrder W]
    (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (hx : ∀ i, q (r i) = x i) (hq : ∀ z, D S L (q (b z)) = 0)
    (j : ℕ) (z : Set.powersetCard W j → Z) :
    ∃ l : List (S × List W × (Fin j → W)),
      mapForms Z S q.toRingHom hq j (cartierForm p y j z) =
        (l.map (cartierSymbol S p x j)).sum := by
  classical
  rw [cartierForm, map_sum]
  induction (Finset.univ : Finset (Set.powersetCard W j)) using Finset.induction_on with
  | empty => exact ⟨[], by rw [Finset.sum_empty]; rfl⟩
  | @insert t s ht ih =>
    obtain ⟨l, hl⟩ := map_cartier_term p x y hy q hx hq j
      (Set.powersetCard.ofFinEmbEquiv.symm t) (z t)
    obtain ⟨m, hm⟩ := ih
    refine ⟨l ++ m, ?_⟩
    rw [Finset.sum_insert ht, hm, List.map_append, List.sum_append, ← hl]
    rfl

/-- Classical Cartier spanning on the smooth quotient, in every degree.
Here `q` sends each root to its specified coordinate in `L`, and `σ`
is any algebra section, as supplied by smoothness for a nilpotent
thickening. There is no requirement on the values of `σ` on coordinates.
The incoming arrow in degree zero is zero. -/
theorem spans_of_root_retract [Finite W] [Fact p.Prime] (hpS : (p : S) = 0)
    (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (σ : L →ₐ[S] U) (hσ : Function.LeftInverse q σ)
    (hx : ∀ i, q (r i) = x i) (j : ℕ)
    (ω : ⋀[L]^j Ω[L⁄S]) (hω : deRhamDifferential j ω = 0) :
    ∃ (l : List (S × List W × (Fin j → W))) (η : ⋀[L]^(j-1) Ω[L⁄S]),
      ω = (l.map (cartierSymbol S p x j)).sum +
        (show ↥(⋀[L]^j Ω[L⁄S]) from ((deRhamComplex S L).d (j-1) j).hom η) := by
  let : Fintype W := Fintype.ofFinite W
  let e := Fintype.equivFin W
  let : LinearOrder W := LinearOrder.lift' e e.injective
  have hz : (p : Z) = 0 := (map_natCast (algebraMap S Z) p).symm.trans (by rw [hpS, map_zero])
  have hσ' := section_constants p y σ
  have hq := root_constants p y hpS hy q
  have hc : formDTo p y (partials p y hz) hz (j+1)
      (mapForms S Z σ.toRingHom hσ' j ω) = 0 := by
    rw [formDTo_succ, ← mapForms_d, hω, map_zero]
  obtain ⟨z, ⟨ξ, hξ⟩, _⟩ := root_integrate_forms p y (partials p y hz) hz
    (partials_apply p y hz) j _ hc
  obtain ⟨l, hl⟩ := map_cartierForm p x y hy q hx hq j z
  refine ⟨l, mapForms Z S q.toRingHom hq (j-1) ξ, ?_⟩
  have h := congrArg (mapForms Z S q.toRingHom hq j) hξ
  rw [mapForms_retract S Z _ _ _ _ hσ, map_add, hl, add_comm,
    mapForms_boundary p y hz q.toRingHom hq] at h
  exact h

/-- Positive-degree spanning with the primitive in the preceding exterior
power, in the list format of the PD spanning criterion. -/
theorem spans_succ_of_root_retract [Finite W] [Fact p.Prime] (hpS : (p : S) = 0)
    (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (σ : L →ₐ[S] U) (hσ : Function.LeftInverse q σ)
    (hx : ∀ i, q (r i) = x i) (n : ℕ)
    (ω : ⋀[L]^(n+1) Ω[L⁄S]) (hω : deRhamDifferential (n+1) ω = 0) :
    ∃ (l : List (S × List W × (Fin (n+1) → W))) (η : ⋀[L]^n Ω[L⁄S]),
      ω = (l.map (cartierSymbol S p x (n+1))).sum + deRhamDifferential n η := by
  obtain ⟨l, η, he⟩ := spans_of_root_retract p x y hpS hy q σ hσ hx (n+1) ω hω
  erw [deRhamComplex_d (A := S) (B := L) n] at he
  exact ⟨l, η, he⟩

/-- In degree zero the kernel of the universal derivation consists of
sums of scalar multiples of monomials in the p-th powers. -/
theorem spans_zero_of_root_retract [Finite W] [Fact p.Prime] (hpS : (p : S) = 0)
    (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (q : U →ₐ[S] L) (σ : L →ₐ[S] U) (hσ : Function.LeftInverse q σ)
    (hx : ∀ i, q (r i) = x i) (a : L) (ha : D S L a = 0) :
    ∃ l : List (S × List W),
      a = (l.map (fun c => algebraMap S L c.1 * (c.2.map (fun i => x i ^ p)).prod)).sum := by
  let v := fun _ : Fin 1 => a
  let ω := a • ιMulti L 0 (fun i => D S L (v i.succ))
  have hc : deRhamDifferential 0 ω = 0 :=
    (deRhamDifferential_smul_ιMulti_D (A := S) 0 v).trans
      ((ιMulti L 1).map_coord_zero 0 ha)
  obtain ⟨l, η, he⟩ := spans_of_root_retract p x y hpS hy q σ hσ hx 0 ω hc
  rw [(deRhamComplex S L).shape (0-1) 0 (by simp)] at he
  have h : ω = (l.map (cartierSymbol S p x 0)).sum := he.trans (add_zero _)
  refine ⟨l.map (fun t => (t.1, t.2.1)), ?_⟩
  have eq := congrArg (zeroEquiv L Ω[L⁄S]) h
  simpa only [ω, map_smul, zeroEquiv_ιMulti, smul_eq_mul, mul_one, map_list_sum,
    List.map_map, Function.comp_def, cartierSymbol] using eq

end Retraction

end Masullo.ADIV.PrimeComparison.HodgeTateSmoothCartier
