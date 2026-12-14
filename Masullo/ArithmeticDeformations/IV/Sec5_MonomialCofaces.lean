module

public import Masullo.ArithmeticDeformations.IV.Sec5_RootBasis
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Module.Equiv.Basic

/-! ADIV v1, Theorem 5.1.2, pp. 28–29 (`thm:p-comparison`, lines 1572–1626).

Vertex-indexed monomial bases and coface single-term formulas for the two
reduced models appearing in the crystalline comparison:

1. The polynomial ring `MvPolynomial ((α × W) × ℕ) R` (matching the target of
   `freePDModPEquiv` in `Sec5_FreePD`, where `α = Fin (n + 1)` and `j : ℕ`
   indexes the `(j + 1)`-st δ-iterate), identified `R`-linearly with
   `((α →₀ ((W × ℕ) →₀ ℕ)) →₀ R)`.
2. The restricted root quotient `MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y`
   (matching the target of `RelativeFrob.modPEquiv`, where `α = Fin (n + 1)` and
   `j : ℕ` starts at `0`), identified `R`-linearly with
   `((α →₀ ((W × ℕ) →₀ ZMod p)) →₀ R)` via `rootBasisCurry`.

Both equivalences restrict cleanly to any base commutative ring `B` with
`[Algebra B R]`, transport across ring equivalences compatible with `algebraMap B`,
send constants to `Finsupp.single 0`, and send `single s x` to
`single (Finsupp.mapDomain ρ s) (b x)` under a coefficient map `b` and an
(injective, on the root quotient) vertex relabelling `ρ`. All constructions work
in universe `Type u`, including when `W` is empty. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open MvPolynomial

universe u

section VertexIndex

/-- Reassociate and curry finitely supported exponent vectors on `(α × W) × ℕ`
into vertex-indexed vectors `α →₀ ((W × ℕ) →₀ N)`. -/
def vertexIndexEquiv (α : Type) (W : Type u) (N : Type) [AddCommMonoid N] :
    (((α × W) × ℕ) →₀ N) ≃+ (α →₀ ((W × ℕ) →₀ N)) :=
  (Finsupp.domCongr (Equiv.prodAssoc α W ℕ)).trans Finsupp.curryAddEquiv

theorem vertexIndexEquiv_single (α : Type) (W : Type u) (N : Type) [AddCommMonoid N]
    (a : α) (w : W) (j : ℕ) (c : N) :
    vertexIndexEquiv α W N (Finsupp.single ((a, w), j) c) =
      Finsupp.single a (Finsupp.single (w, j) c) := by
  change Finsupp.curry (Finsupp.equivMapDomain (Equiv.prodAssoc α W ℕ)
    (Finsupp.single ((a, w), j) c)) = Finsupp.single a (Finsupp.single (w, j) c)
  rw [Finsupp.equivMapDomain_single, Equiv.prodAssoc_apply, Finsupp.curry_single]

theorem vertexIndexEquiv_symm_single_single (α : Type) (W : Type u) (N : Type) [AddCommMonoid N]
    (a : α) (w : W) (j : ℕ) (c : N) :
    (vertexIndexEquiv α W N).symm (Finsupp.single a (Finsupp.single (w, j) c)) =
      Finsupp.single ((a, w), j) c := by
  rw [AddEquiv.symm_apply_eq, vertexIndexEquiv_single]

theorem vertexIndexEquiv_apply_apply (α : Type) (W : Type u) (N : Type) [AddCommMonoid N]
    (e : ((α × W) × ℕ) →₀ N) (a : α) (w : W) (j : ℕ) :
    vertexIndexEquiv α W N e a (w, j) = e ((a, w), j) := by
  change Finsupp.curry (Finsupp.equivMapDomain (Equiv.prodAssoc α W ℕ) e) a (w, j) =
    e ((a, w), j)
  rw [Finsupp.curry_apply, Finsupp.equivMapDomain_apply, Equiv.prodAssoc_symm_apply]

theorem vertexIndexEquiv_symm_apply (α : Type) (W : Type u) (N : Type) [AddCommMonoid N]
    (s : α →₀ ((W × ℕ) →₀ N)) (a : α) (w : W) (j : ℕ) :
    (vertexIndexEquiv α W N).symm s ((a, w), j) = s a (w, j) := by
  have h := vertexIndexEquiv_apply_apply α W N ((vertexIndexEquiv α W N).symm s) a w j
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

theorem vertexIndexEquiv_mapDomain {α₁ α₂ : Type} {W : Type u} {N : Type} [AddCommMonoid N]
    (ρ : α₁ → α₂) (e : ((α₁ × W) × ℕ) →₀ N) :
    vertexIndexEquiv α₂ W N (e.mapDomain (Prod.map (Prod.map ρ id) id)) =
      (vertexIndexEquiv α₁ W N e).mapDomain ρ := by
  induction e using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, map_zero, map_zero, Finsupp.mapDomain_zero]
  | add e₁ e₂ he₁ he₂ =>
    rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, he₁, he₂]
  | single t c =>
    rcases t with ⟨⟨a, w⟩, j⟩
    rw [Finsupp.mapDomain_single, Prod.map_apply, Prod.map_apply, id_eq, id_eq,
      vertexIndexEquiv_single, vertexIndexEquiv_single, Finsupp.mapDomain_single]

theorem vertexIndexEquiv_symm_mapDomain {α₁ α₂ : Type} {W : Type u} {N : Type} [AddCommMonoid N]
    (ρ : α₁ → α₂) (s : α₁ →₀ ((W × ℕ) →₀ N)) :
    (vertexIndexEquiv α₂ W N).symm (s.mapDomain ρ) =
      ((vertexIndexEquiv α₁ W N).symm s).mapDomain (Prod.map (Prod.map ρ id) id) := by
  apply (vertexIndexEquiv α₂ W N).injective
  rw [AddEquiv.apply_symm_apply, vertexIndexEquiv_mapDomain, AddEquiv.apply_symm_apply]

end VertexIndex

section RingEquivHelper

private def ringEquivToLinearEquiv (B : Type u) [CommRing B]
    {D T : Type u} [CommRing D] [CommRing T] [Algebra B D] [Algebra B T]
    (e : D ≃+* T) (he : ∀ b : B, e (algebraMap B D b) = algebraMap B T b) :
    D ≃ₗ[B] T where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' b x := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, he]

end RingEquivHelper

section PolynomialBasis

/-- The `R`-module basis of `MvPolynomial ((α × W) × ℕ) R` indexed by vertex-labelled
monomial exponents `α →₀ ((W × ℕ) →₀ ℕ)`. -/
def polyVertexBasis (α : Type) (W R : Type u) [CommRing R] :
    Module.Basis (α →₀ ((W × ℕ) →₀ ℕ)) R (MvPolynomial ((α × W) × ℕ) R) :=
  (MvPolynomial.basisMonomials ((α × W) × ℕ) R).reindex (vertexIndexEquiv α W ℕ).toEquiv

/-- The `R`-linear equivalence `MvPolynomial ((α × W) × ℕ) R ≃ₗ[R] ((α →₀ ((W × ℕ) →₀ ℕ)) →₀ R)`.
Matches the polynomial side of `freePDModPEquiv` when `α = Fin (n + 1)`. -/
def polyVertexEquiv (α : Type) (W R : Type u) [CommRing R] :
    MvPolynomial ((α × W) × ℕ) R ≃ₗ[R] ((α →₀ ((W × ℕ) →₀ ℕ)) →₀ R) :=
  (polyVertexBasis α W R).repr

theorem polyVertexBasis_repr (α : Type) (W R : Type u) [CommRing R] :
    (polyVertexBasis α W R).repr = polyVertexEquiv α W R := by
  rfl

theorem polyVertexBasis_apply (α : Type) (W R : Type u) [CommRing R]
    (s : α →₀ ((W × ℕ) →₀ ℕ)) :
    polyVertexBasis α W R s = MvPolynomial.monomial ((vertexIndexEquiv α W ℕ).symm s) 1 := by
  rw [polyVertexBasis, Module.Basis.reindex_apply, MvPolynomial.coe_basisMonomials]
  rfl

theorem polyVertexBasis_zero (α : Type) (W R : Type u) [CommRing R] :
    polyVertexBasis α W R 0 = 1 := by
  rw [polyVertexBasis_apply, map_zero, ← MvPolynomial.one_def]

theorem polyVertexEquiv_monomial (α : Type) (W R : Type u) [CommRing R]
    (e : ((α × W) × ℕ) →₀ ℕ) (r : R) :
    polyVertexEquiv α W R (MvPolynomial.monomial e r) =
      Finsupp.single (vertexIndexEquiv α W ℕ e) r := by
  have h1 : MvPolynomial.monomial e r = r • polyVertexBasis α W R (vertexIndexEquiv α W ℕ e) := by
    rw [polyVertexBasis_apply, AddEquiv.symm_apply_apply, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [h1, map_smul, ← polyVertexBasis_repr, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]

theorem polyVertexEquiv_symm_single (α : Type) (W R : Type u) [CommRing R]
    (s : α →₀ ((W × ℕ) →₀ ℕ)) (r : R) :
    (polyVertexEquiv α W R).symm (Finsupp.single s r) =
      MvPolynomial.monomial ((vertexIndexEquiv α W ℕ).symm s) r := by
  apply (polyVertexEquiv α W R).injective
  rw [LinearEquiv.apply_symm_apply, polyVertexEquiv_monomial, AddEquiv.apply_symm_apply]

theorem polyVertexEquiv_C (α : Type) (W R : Type u) [CommRing R] (r : R) :
    polyVertexEquiv α W R (MvPolynomial.C r) = Finsupp.single 0 r := by
  rw [MvPolynomial.C_apply, polyVertexEquiv_monomial, map_zero]

theorem polyVertexEquiv_symm_single_zero (α : Type) (W R : Type u) [CommRing R] (r : R) :
    (polyVertexEquiv α W R).symm (Finsupp.single 0 r) = MvPolynomial.C r := by
  rw [polyVertexEquiv_symm_single, map_zero, ← MvPolynomial.C_apply]

theorem polyVertexEquiv_X (α : Type) (W R : Type u) [CommRing R] (a : α) (w : W) (j : ℕ) :
    polyVertexEquiv α W R (MvPolynomial.X ((a, w), j)) =
      Finsupp.single (Finsupp.single a (Finsupp.single (w, j) 1)) 1 := by
  rw [MvPolynomial.X, polyVertexEquiv_monomial, vertexIndexEquiv_single]

theorem polyVertexEquiv_eval_zero (α : Type) (W R : Type u) [CommRing R]
    (f : MvPolynomial ((α × W) × ℕ) R) :
    MvPolynomial.eval 0 f = polyVertexEquiv α W R f 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_monomial, polyVertexEquiv_monomial,
      Finsupp.single_apply]
    by_cases h : e = 0
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (map_zero _)]
    · have h' : vertexIndexEquiv α W ℕ e ≠ 0 := fun hz =>
        h ((vertexIndexEquiv α W ℕ).injective (hz.trans (map_zero _).symm))
      rw [ite_eq_right h, ite_eq_right h']
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, map_add, Finsupp.add_apply, hf₁, hf₂]

/-- Applying a coefficient ring map `b` and a vertex relabelling `ρ` to a single
vertex-indexed polynomial term maps `single s x` to `single (Finsupp.mapDomain ρ s) (b x)`. -/
theorem rename_map_polyVertexEquiv_symm_single
    {α₁ α₂ : Type} {W R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (b : R₁ →+* R₂) (ρ : α₁ → α₂) (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    MvPolynomial.rename (Prod.map (Prod.map ρ id) id)
      (MvPolynomial.map b ((polyVertexEquiv α₁ W R₁).symm (Finsupp.single s x))) =
      (polyVertexEquiv α₂ W R₂).symm (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  rw [polyVertexEquiv_symm_single, MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
    ← vertexIndexEquiv_symm_mapDomain, polyVertexEquiv_symm_single]

/-- Forward form of `rename_map_polyVertexEquiv_symm_single`. -/
theorem polyVertexEquiv_rename_map_symm_single
    {α₁ α₂ : Type} {W R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (b : R₁ →+* R₂) (ρ : α₁ → α₂) (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    polyVertexEquiv α₂ W R₂
      (MvPolynomial.rename (Prod.map (Prod.map ρ id) id)
        (MvPolynomial.map b ((polyVertexEquiv α₁ W R₁).symm (Finsupp.single s x)))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) := by
  rw [rename_map_polyVertexEquiv_symm_single, LinearEquiv.apply_symm_apply]

/-- Any ring homomorphism between the two polynomial rings acting by `b` on constants
and by `ρ` on the vertex coordinate of each variable sends `single s x` to
`single (Finsupp.mapDomain ρ s) (b x)`. -/
theorem map_polyVertexEquiv_symm_single
    {α₁ α₂ : Type} {W R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    {b : R₁ →+* R₂} {ρ : α₁ → α₂}
    (g : MvPolynomial ((α₁ × W) × ℕ) R₁ →+* MvPolynomial ((α₂ × W) × ℕ) R₂)
    (hC : ∀ r, g (MvPolynomial.C r) = MvPolynomial.C (b r))
    (hX : ∀ a w j, g (MvPolynomial.X ((a, w), j)) = MvPolynomial.X ((ρ a, w), j))
    (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    g ((polyVertexEquiv α₁ W R₁).symm (Finsupp.single s x)) =
      (polyVertexEquiv α₂ W R₂).symm (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  have hg : g = (MvPolynomial.rename (Prod.map (Prod.map ρ id) id)).toRingHom.comp
      (MvPolynomial.map b) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [hC, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.map_C, MvPolynomial.rename_C]
    · rintro ⟨⟨a, w⟩, j⟩
      rw [hX, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.map_X, MvPolynomial.rename_X, Prod.map_apply, Prod.map_apply, id_eq, id_eq]
  rw [hg, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    rename_map_polyVertexEquiv_symm_single]

/-- Forward form of `map_polyVertexEquiv_symm_single`. -/
theorem polyVertexEquiv_map_symm_single
    {α₁ α₂ : Type} {W R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    {b : R₁ →+* R₂} {ρ : α₁ → α₂}
    (g : MvPolynomial ((α₁ × W) × ℕ) R₁ →+* MvPolynomial ((α₂ × W) × ℕ) R₂)
    (hC : ∀ r, g (MvPolynomial.C r) = MvPolynomial.C (b r))
    (hX : ∀ a w j, g (MvPolynomial.X ((a, w), j)) = MvPolynomial.X ((ρ a, w), j))
    (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    polyVertexEquiv α₂ W R₂ (g ((polyVertexEquiv α₁ W R₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) := by
  rw [map_polyVertexEquiv_symm_single g hC hX, LinearEquiv.apply_symm_apply]

/-- Transport `polyVertexEquiv` across a ring equivalence `e : D ≃+* MvPolynomial ((α × W) × ℕ) R`
compatible with the `B`-algebra structure maps, producing a `B`-linear equivalence
`D ≃ₗ[B] ((α →₀ ((W × ℕ) →₀ ℕ)) →₀ R)`. -/
def polyVertexEquivOfRingEquiv (B : Type u) [CommRing B]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (e : D ≃+* MvPolynomial ((α × W) × ℕ) R)
    (he : ∀ b : B, e (algebraMap B D b) = MvPolynomial.C (algebraMap B R b)) :
    D ≃ₗ[B] ((α →₀ ((W × ℕ) →₀ ℕ)) →₀ R) :=
  (ringEquivToLinearEquiv B e fun b => (he b).trans (MvPolynomial.algebraMap_apply b).symm).trans
    ((polyVertexEquiv α W R).restrictScalars B)

theorem polyVertexEquivOfRingEquiv_apply (B : Type u) [CommRing B]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (e : D ≃+* MvPolynomial ((α × W) × ℕ) R)
    (he : ∀ b : B, e (algebraMap B D b) = MvPolynomial.C (algebraMap B R b)) (z : D) :
    polyVertexEquivOfRingEquiv B e he z = polyVertexEquiv α W R (e z) := by
  rfl

theorem polyVertexEquivOfRingEquiv_symm_apply (B : Type u) [CommRing B]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (e : D ≃+* MvPolynomial ((α × W) × ℕ) R)
    (he : ∀ b : B, e (algebraMap B D b) = MvPolynomial.C (algebraMap B R b))
    (t : (α →₀ ((W × ℕ) →₀ ℕ)) →₀ R) :
    (polyVertexEquivOfRingEquiv B e he).symm t = e.symm ((polyVertexEquiv α W R).symm t) := by
  rfl

theorem polyVertexEquivOfRingEquiv_of_C (B : Type u) [CommRing B]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (e : D ≃+* MvPolynomial ((α × W) × ℕ) R)
    (he : ∀ b : B, e (algebraMap B D b) = MvPolynomial.C (algebraMap B R b))
    {c : R → D} (hc : ∀ x, e (c x) = MvPolynomial.C x) (x : R) :
    polyVertexEquivOfRingEquiv B e he (c x) = Finsupp.single 0 x := by
  rw [polyVertexEquivOfRingEquiv_apply, hc, polyVertexEquiv_C]

theorem polyVertexEquivOfRingEquiv_symm_single_zero (B : Type u) [CommRing B]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (e : D ≃+* MvPolynomial ((α × W) × ℕ) R)
    (he : ∀ b : B, e (algebraMap B D b) = MvPolynomial.C (algebraMap B R b))
    {c : R → D} (hc : ∀ x, e (c x) = MvPolynomial.C x) (x : R) :
    (polyVertexEquivOfRingEquiv B e he).symm (Finsupp.single 0 x) = c x := by
  apply (polyVertexEquivOfRingEquiv B e he).injective
  rw [LinearEquiv.apply_symm_apply, polyVertexEquivOfRingEquiv_of_C B e he hc]

theorem polyVertexEquivOfRingEquiv_eval_zero (B : Type u) [CommRing B]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (e : D ≃+* MvPolynomial ((α × W) × ℕ) R)
    (he : ∀ b : B, e (algebraMap B D b) = MvPolynomial.C (algebraMap B R b)) (z : D) :
    MvPolynomial.eval 0 (e z) = polyVertexEquivOfRingEquiv B e he z 0 :=
  polyVertexEquiv_eval_zero α W R (e z)

/-- Single-term coface formula after transporting along polynomial ring equivalences,
matching `freePDModPEquiv_reindex`. -/
theorem polyVertexEquivOfRingEquiv_map_symm_single (B : Type u) [CommRing B]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (e₁ : D₁ ≃+* MvPolynomial ((α₁ × W) × ℕ) R₁)
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) = MvPolynomial.C (algebraMap B R₁ b))
    (e₂ : D₂ ≃+* MvPolynomial ((α₂ × W) × ℕ) R₂)
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) = MvPolynomial.C (algebraMap B R₂ b))
    (b : R₁ →+* R₂) (g : D₁ → D₂) (ρ : α₁ → α₂)
    (hg : ∀ z, e₂ (g z) = MvPolynomial.rename (Prod.map (Prod.map ρ id) id)
      (MvPolynomial.map b (e₁ z)))
    (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    polyVertexEquivOfRingEquiv B e₂ he₂
      (g ((polyVertexEquivOfRingEquiv B e₁ he₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) := by
  rw [polyVertexEquivOfRingEquiv_apply, polyVertexEquivOfRingEquiv_symm_apply, hg,
    e₁.apply_symm_apply, polyVertexEquiv_rename_map_symm_single]

/-- Inverse-side form of `polyVertexEquivOfRingEquiv_map_symm_single`. -/
theorem map_polyVertexEquivOfRingEquiv_symm_single (B : Type u) [CommRing B]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (e₁ : D₁ ≃+* MvPolynomial ((α₁ × W) × ℕ) R₁)
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) = MvPolynomial.C (algebraMap B R₁ b))
    (e₂ : D₂ ≃+* MvPolynomial ((α₂ × W) × ℕ) R₂)
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) = MvPolynomial.C (algebraMap B R₂ b))
    (b : R₁ →+* R₂) (g : D₁ → D₂) (ρ : α₁ → α₂)
    (hg : ∀ z, e₂ (g z) = MvPolynomial.rename (Prod.map (Prod.map ρ id) id)
      (MvPolynomial.map b (e₁ z)))
    (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    g ((polyVertexEquivOfRingEquiv B e₁ he₁).symm (Finsupp.single s x)) =
      (polyVertexEquivOfRingEquiv B e₂ he₂).symm (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  apply (polyVertexEquivOfRingEquiv B e₂ he₂).injective
  rw [LinearEquiv.apply_symm_apply,
    polyVertexEquivOfRingEquiv_map_symm_single B e₁ he₁ e₂ he₂ b g ρ hg]

/-- Generator-level coface formula for a ring homomorphism transported across
polynomial ring equivalences. -/
theorem polyVertexEquivOfRingEquiv_map_symm_single_of_ringHom (B : Type u) [CommRing B]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (e₁ : D₁ ≃+* MvPolynomial ((α₁ × W) × ℕ) R₁)
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) = MvPolynomial.C (algebraMap B R₁ b))
    (e₂ : D₂ ≃+* MvPolynomial ((α₂ × W) × ℕ) R₂)
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) = MvPolynomial.C (algebraMap B R₂ b))
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (g : D₁ →+* D₂)
    (hC : ∀ r, e₂ (g (e₁.symm (MvPolynomial.C r))) = MvPolynomial.C (b r))
    (hX : ∀ a w j, e₂ (g (e₁.symm (MvPolynomial.X ((a, w), j)))) = MvPolynomial.X ((ρ a, w), j))
    (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    polyVertexEquivOfRingEquiv B e₂ he₂
      (g ((polyVertexEquivOfRingEquiv B e₁ he₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) :=
  polyVertexEquiv_map_symm_single (e₂.toRingHom.comp (g.comp e₁.symm.toRingHom)) hC hX s x

/-- Inverse-side form of `polyVertexEquivOfRingEquiv_map_symm_single_of_ringHom`. -/
theorem map_polyVertexEquivOfRingEquiv_symm_single_of_ringHom (B : Type u) [CommRing B]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (e₁ : D₁ ≃+* MvPolynomial ((α₁ × W) × ℕ) R₁)
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) = MvPolynomial.C (algebraMap B R₁ b))
    (e₂ : D₂ ≃+* MvPolynomial ((α₂ × W) × ℕ) R₂)
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) = MvPolynomial.C (algebraMap B R₂ b))
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (g : D₁ →+* D₂)
    (hC : ∀ r, e₂ (g (e₁.symm (MvPolynomial.C r))) = MvPolynomial.C (b r))
    (hX : ∀ a w j, e₂ (g (e₁.symm (MvPolynomial.X ((a, w), j)))) = MvPolynomial.X ((ρ a, w), j))
    (s : α₁ →₀ ((W × ℕ) →₀ ℕ)) (x : R₁) :
    g ((polyVertexEquivOfRingEquiv B e₁ he₁).symm (Finsupp.single s x)) =
      (polyVertexEquivOfRingEquiv B e₂ he₂).symm (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  apply (polyVertexEquivOfRingEquiv B e₂ he₂).injective
  rw [LinearEquiv.apply_symm_apply,
    polyVertexEquivOfRingEquiv_map_symm_single_of_ringHom B e₁ he₁ e₂ he₂ g hC hX]

end PolynomialBasis

section RootQuotientBasis

private theorem map_rootIdeal_renameEquiv {σ τ R : Type u} [CommRing R]
    (p : ℕ) (e : σ ≃ τ) (y : σ → R) :
    (rootIdeal p y).map (MvPolynomial.renameEquiv R e).toRingHom =
      rootIdeal p (y ∘ e.symm) := by
  rw [rootIdeal, rootIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  have hgen : ∀ i : σ,
      (MvPolynomial.renameEquiv R e).toRingHom (MvPolynomial.X i ^ p - MvPolynomial.C (y i)) =
        MvPolynomial.X (e i) ^ p - MvPolynomial.C (y i) := fun i => by
    change MvPolynomial.rename e (MvPolynomial.X i ^ p - MvPolynomial.C (y i)) = _
    rw [map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_C]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, by rw [Equiv.symm_apply_apply, hgen]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨e.symm j, by rw [hgen, Equiv.apply_symm_apply]⟩

/-- Reassociate variables in the restricted root quotient from `(α × W) × ℕ` to
`α × (W × ℕ)`, matching `rootBasisCurry` in `Sec5_RootBasis`. -/
def rootAssocEquiv (p : ℕ) {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) :
    (MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) ≃ₐ[R]
      (MvPolynomial (α × (W × ℕ)) R ⧸ rootIdeal p (y ∘ (Equiv.prodAssoc α W ℕ).symm)) :=
  Ideal.quotientEquivAlg (rootIdeal p y) (rootIdeal p (y ∘ (Equiv.prodAssoc α W ℕ).symm))
    (MvPolynomial.renameEquiv R (Equiv.prodAssoc α W ℕ))
    (map_rootIdeal_renameEquiv p (Equiv.prodAssoc α W ℕ) y).symm

theorem rootAssocEquiv_mk (p : ℕ) {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (q : MvPolynomial ((α × W) × ℕ) R) :
    rootAssocEquiv p y (Ideal.Quotient.mk (rootIdeal p y) q) =
      Ideal.Quotient.mk (rootIdeal p (y ∘ (Equiv.prodAssoc α W ℕ).symm))
        (MvPolynomial.rename (Equiv.prodAssoc α W ℕ) q) := by
  rfl

theorem rootAssocEquiv_symm_mk (p : ℕ) {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (q : MvPolynomial (α × (W × ℕ)) R) :
    (rootAssocEquiv p y).symm
      (Ideal.Quotient.mk (rootIdeal p (y ∘ (Equiv.prodAssoc α W ℕ).symm)) q) =
      Ideal.Quotient.mk (rootIdeal p y)
        (MvPolynomial.rename (Equiv.prodAssoc α W ℕ).symm q) := by
  rfl

theorem rootAssocEquiv_mk_X (p : ℕ) {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (a : α) (w : W) (j : ℕ) :
    rootAssocEquiv p y (Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.X ((a, w), j))) =
      Ideal.Quotient.mk (rootIdeal p (y ∘ (Equiv.prodAssoc α W ℕ).symm))
        (MvPolynomial.X (a, (w, j))) := by
  rw [rootAssocEquiv_mk, MvPolynomial.rename_X, Equiv.prodAssoc_apply]

theorem rootAssocEquiv_symm_mk_X (p : ℕ) {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (a : α) (w : W) (j : ℕ) :
    (rootAssocEquiv p y).symm
      (Ideal.Quotient.mk (rootIdeal p (y ∘ (Equiv.prodAssoc α W ℕ).symm))
        (MvPolynomial.X (a, (w, j)))) =
      Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.X ((a, w), j)) := by
  rw [rootAssocEquiv_symm_mk, MvPolynomial.rename_X, Equiv.prodAssoc_symm_apply]

/-- The `R`-module basis of `MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y` indexed by
vertex-labelled restricted exponent vectors `α →₀ ((W × ℕ) →₀ ZMod p)`. -/
def rootVertexBasis (p : ℕ) [Fact p.Prime] {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) :
    Module.Basis (α →₀ ((W × ℕ) →₀ ZMod p)) R
      (MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) :=
  (rootBasisCurry p (y ∘ (Equiv.prodAssoc α W ℕ).symm)).map
    (rootAssocEquiv p y).symm.toLinearEquiv

/-- The `R`-linear equivalence
`(MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) ≃ₗ[R] ((α →₀ ((W × ℕ) →₀ ZMod p)) →₀ R)`.
Matches `RelativeFrob.modPEquiv` when `α = Fin (n + 1)`. -/
def rootVertexEquiv (p : ℕ) [Fact p.Prime] {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) :
    (MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) ≃ₗ[R]
      ((α →₀ ((W × ℕ) →₀ ZMod p)) →₀ R) :=
  (rootVertexBasis p y).repr

theorem rootVertexBasis_repr (p : ℕ) [Fact p.Prime] {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) :
    (rootVertexBasis p y).repr = rootVertexEquiv p y := by
  rfl

theorem rootVertexEquiv_apply (p : ℕ) [Fact p.Prime] {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (z : MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) :
    rootVertexEquiv p y z =
      (rootBasisCurry p (y ∘ (Equiv.prodAssoc α W ℕ).symm)).repr (rootAssocEquiv p y z) := by
  rfl

theorem rootVertexBasis_apply_eq_symm (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (s : α →₀ ((W × ℕ) →₀ ZMod p)) :
    rootVertexBasis p y s =
      (rootAssocEquiv p y).symm (rootBasisCurry p (y ∘ (Equiv.prodAssoc α W ℕ).symm) s) := by
  rfl

theorem rootVertexBasis_apply (p : ℕ) [Fact p.Prime] {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (s : α →₀ ((W × ℕ) →₀ ZMod p)) :
    rootVertexBasis p y s =
      Ideal.Quotient.mk (rootIdeal p y)
        (MvPolynomial.monomial (rootExponent p ((vertexIndexEquiv α W (ZMod p)).symm s)) 1) := by
  rw [rootVertexBasis_apply_eq_symm, rootBasisCurry_apply, rootBasis_apply,
    rootAssocEquiv_symm_mk, MvPolynomial.rename_monomial]
  congr 3
  rw [← rootExponent_mapDomain p (Equiv.prodAssoc α W ℕ).symm.injective]
  refine congrArg (rootExponent p) ?_
  ext ⟨⟨a, w⟩, j⟩
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    vertexIndexEquiv_symm_apply]
  exact Finsupp.uncurry_apply_pair s a (w, j)

theorem rootVertexBasis_zero (p : ℕ) [Fact p.Prime] {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) :
    rootVertexBasis p y 0 = 1 := by
  rw [rootVertexBasis_apply_eq_symm, rootBasisCurry_zero, map_one]

theorem rootVertexEquiv_symm_single (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (s : α →₀ ((W × ℕ) →₀ ZMod p)) (r : R) :
    (rootVertexEquiv p y).symm (Finsupp.single s r) = r • rootVertexBasis p y s := by
  apply (rootVertexEquiv p y).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, ← rootVertexBasis_repr, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem rootVertexEquiv_symm_single_eq_assoc (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R]
    (y : (α × W) × ℕ → R) (s : α →₀ ((W × ℕ) →₀ ZMod p)) (r : R) :
    (rootVertexEquiv p y).symm (Finsupp.single s r) =
      (rootAssocEquiv p y).symm (r • rootBasisCurry p (y ∘ (Equiv.prodAssoc α W ℕ).symm) s) := by
  rw [rootVertexEquiv_symm_single, rootVertexBasis_apply_eq_symm, map_smul]

theorem rootVertexEquiv_algebraMap (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R] (y : (α × W) × ℕ → R) (r : R) :
    rootVertexEquiv p y (algebraMap R (MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) r) =
      Finsupp.single 0 r := by
  have h1 : algebraMap R (MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) r =
      r • rootVertexBasis p y 0 := by
    rw [rootVertexBasis_zero, Algebra.smul_def, mul_one]
  rw [h1, map_smul, ← rootVertexBasis_repr, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]

theorem rootVertexEquiv_mk_C (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R] (y : (α × W) × ℕ → R) (r : R) :
    rootVertexEquiv p y (Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.C r)) =
      Finsupp.single 0 r :=
  rootVertexEquiv_algebraMap p y r

theorem rootVertexEquiv_symm_single_zero (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R] (y : (α × W) × ℕ → R) (r : R) :
    (rootVertexEquiv p y).symm (Finsupp.single 0 r) =
      algebraMap R (MvPolynomial ((α × W) × ℕ) R ⧸ rootIdeal p y) r := by
  apply (rootVertexEquiv p y).injective
  rw [LinearEquiv.apply_symm_apply, rootVertexEquiv_algebraMap]

theorem rootVertexEquiv_symm_single_zero_mk_C (p : ℕ) [Fact p.Prime]
    {α : Type} {W R : Type u} [CommRing R] (y : (α × W) × ℕ → R) (r : R) :
    (rootVertexEquiv p y).symm (Finsupp.single 0 r) =
      Ideal.Quotient.mk (rootIdeal p y) (MvPolynomial.C r) :=
  rootVertexEquiv_symm_single_zero p y r

/-- Coface reindexing formula for vertex-labelled root basis vectors, obtained
by reassociating variables and applying `map_rootBasisCurry_of_injective`. -/
theorem map_rootVertexBasis_of_injective (p : ℕ) [Fact p.Prime]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {α₁ α₂ : Type} {W : Type u}
    {y₁ : (α₁ × W) × ℕ → R₁} {y₂ : (α₂ × W) × ℕ → R₂}
    {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) →+*
      (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂))
    (hX : ∀ a w j, g (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.X ((a, w), j))) =
      Ideal.Quotient.mk (rootIdeal p y₂) (MvPolynomial.X ((ρ a, w), j)))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) :
    g (rootVertexBasis p y₁ s) = rootVertexBasis p y₂ (Finsupp.mapDomain ρ s) := by
  let g' : (MvPolynomial (α₁ × (W × ℕ)) R₁ ⧸ rootIdeal p (y₁ ∘ (Equiv.prodAssoc α₁ W ℕ).symm)) →+*
      (MvPolynomial (α₂ × (W × ℕ)) R₂ ⧸ rootIdeal p (y₂ ∘ (Equiv.prodAssoc α₂ W ℕ).symm)) :=
    (rootAssocEquiv p y₂).toRingHom.comp (g.comp (rootAssocEquiv p y₁).symm.toRingHom)
  have hX' : ∀ a (wj : W × ℕ),
      g' (Ideal.Quotient.mk _ (MvPolynomial.X (a, wj))) =
        Ideal.Quotient.mk _ (MvPolynomial.X (ρ a, wj)) := by
    intro a ⟨w, j⟩
    change rootAssocEquiv p y₂ (g ((rootAssocEquiv p y₁).symm
      (Ideal.Quotient.mk _ (MvPolynomial.X (a, (w, j)))))) = _
    rw [rootAssocEquiv_symm_mk_X, hX, rootAssocEquiv_mk_X]
  have hmap := map_rootBasisCurry_of_injective p hρ g' hX' s
  apply (rootAssocEquiv p y₂).injective
  have hright : rootAssocEquiv p y₂ (rootVertexBasis p y₂ (Finsupp.mapDomain ρ s)) =
      rootBasisCurry p (y₂ ∘ (Equiv.prodAssoc α₂ W ℕ).symm) (Finsupp.mapDomain ρ s) := by
    rw [rootVertexBasis_apply_eq_symm, AlgEquiv.apply_symm_apply]
  have hleft : rootAssocEquiv p y₂ (g (rootVertexBasis p y₁ s)) =
      g' (rootBasisCurry p (y₁ ∘ (Equiv.prodAssoc α₁ W ℕ).symm) s) := rfl
  exact hleft.trans (hmap.trans hright.symm)

/-- Coface reindexing formula for scaled vertex-labelled root basis vectors, obtained
by reassociating variables and applying `map_smul_rootBasisCurry_of_injective`. -/
theorem map_smul_rootVertexBasis_of_injective (p : ℕ) [Fact p.Prime]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {α₁ α₂ : Type} {W : Type u}
    {y₁ : (α₁ × W) × ℕ → R₁} {y₂ : (α₂ × W) × ℕ → R₂}
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) →+*
      (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂))
    (hC : ∀ r, g (algebraMap R₁ (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) r) =
      algebraMap R₂ (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂) (b r))
    (hX : ∀ a w j, g (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.X ((a, w), j))) =
      Ideal.Quotient.mk (rootIdeal p y₂) (MvPolynomial.X ((ρ a, w), j)))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    g (x • rootVertexBasis p y₁ s) =
      b x • rootVertexBasis p y₂ (Finsupp.mapDomain ρ s) := by
  let g' : (MvPolynomial (α₁ × (W × ℕ)) R₁ ⧸ rootIdeal p (y₁ ∘ (Equiv.prodAssoc α₁ W ℕ).symm)) →+*
      (MvPolynomial (α₂ × (W × ℕ)) R₂ ⧸ rootIdeal p (y₂ ∘ (Equiv.prodAssoc α₂ W ℕ).symm)) :=
    (rootAssocEquiv p y₂).toRingHom.comp (g.comp (rootAssocEquiv p y₁).symm.toRingHom)
  have hC' : ∀ r, g' (algebraMap R₁ _ r) = algebraMap R₂ _ (b r) := fun r => by
    change rootAssocEquiv p y₂ (g ((rootAssocEquiv p y₁).symm (algebraMap R₁ _ r))) = _
    rw [(rootAssocEquiv p y₁).symm.commutes, hC, (rootAssocEquiv p y₂).commutes]
  have hX' : ∀ a (wj : W × ℕ),
      g' (Ideal.Quotient.mk _ (MvPolynomial.X (a, wj))) =
        Ideal.Quotient.mk _ (MvPolynomial.X (ρ a, wj)) := by
    intro a ⟨w, j⟩
    change rootAssocEquiv p y₂ (g ((rootAssocEquiv p y₁).symm
      (Ideal.Quotient.mk _ (MvPolynomial.X (a, (w, j)))))) = _
    rw [rootAssocEquiv_symm_mk_X, hX, rootAssocEquiv_mk_X]
  have hmap := map_smul_rootBasisCurry_of_injective p hρ g' hC' hX' s x
  apply (rootAssocEquiv p y₂).injective
  have hright : rootAssocEquiv p y₂ (b x • rootVertexBasis p y₂ (Finsupp.mapDomain ρ s)) =
      b x • rootBasisCurry p (y₂ ∘ (Equiv.prodAssoc α₂ W ℕ).symm) (Finsupp.mapDomain ρ s) := by
    rw [map_smul, rootVertexBasis_apply_eq_symm, AlgEquiv.apply_symm_apply]
  have hleft : rootAssocEquiv p y₂ (g (x • rootVertexBasis p y₁ s)) =
      g' (x • rootBasisCurry p (y₁ ∘ (Equiv.prodAssoc α₁ W ℕ).symm) s) := by
    rw [rootVertexBasis_apply_eq_symm, ← map_smul (rootAssocEquiv p y₁).symm]
    rfl
  exact hleft.trans (hmap.trans hright.symm)

/-- Single-term coface formula for `rootVertexEquiv.symm`. -/
theorem map_rootVertexEquiv_symm_single_of_injective (p : ℕ) [Fact p.Prime]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {α₁ α₂ : Type} {W : Type u}
    {y₁ : (α₁ × W) × ℕ → R₁} {y₂ : (α₂ × W) × ℕ → R₂}
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) →+*
      (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂))
    (hC : ∀ r, g (algebraMap R₁ (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) r) =
      algebraMap R₂ (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂) (b r))
    (hX : ∀ a w j, g (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.X ((a, w), j))) =
      Ideal.Quotient.mk (rootIdeal p y₂) (MvPolynomial.X ((ρ a, w), j)))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    g ((rootVertexEquiv p y₁).symm (Finsupp.single s x)) =
      (rootVertexEquiv p y₂).symm (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  rw [rootVertexEquiv_symm_single, rootVertexEquiv_symm_single,
    map_smul_rootVertexBasis_of_injective p hρ g hC hX]

/-- Forward single-term coface formula for `rootVertexEquiv`. -/
theorem rootVertexEquiv_map_symm_single_of_injective (p : ℕ) [Fact p.Prime]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {α₁ α₂ : Type} {W : Type u}
    {y₁ : (α₁ × W) × ℕ → R₁} {y₂ : (α₂ × W) × ℕ → R₂}
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) →+*
      (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂))
    (hC : ∀ r, g (algebraMap R₁ (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) r) =
      algebraMap R₂ (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂) (b r))
    (hX : ∀ a w j, g (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.X ((a, w), j))) =
      Ideal.Quotient.mk (rootIdeal p y₂) (MvPolynomial.X ((ρ a, w), j)))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    rootVertexEquiv p y₂ (g ((rootVertexEquiv p y₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) := by
  rw [map_rootVertexEquiv_symm_single_of_injective p hρ g hC hX, LinearEquiv.apply_symm_apply]

/-- Specialization of `rootVertexEquiv_map_symm_single_of_injective` to `rootMap`. -/
theorem rootVertexEquiv_rootMap_symm_single_of_injective (p : ℕ) [Fact p.Prime]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {α₁ α₂ : Type} {W : Type u}
    {y₁ : (α₁ × W) × ℕ → R₁} {y₂ : (α₂ × W) × ℕ → R₂}
    (b : R₁ →+* R₂) {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (hy : ∀ a w j, b (y₁ ((a, w), j)) = y₂ ((ρ a, w), j))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    rootVertexEquiv p y₂
      (rootMap p b (Prod.map (Prod.map ρ (id : W → W)) (id : ℕ → ℕ))
        (fun ⟨⟨a, w⟩, j⟩ => hy a w j)
        ((rootVertexEquiv p y₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) :=
  rootVertexEquiv_map_symm_single_of_injective p hρ
    (rootMap p b (Prod.map (Prod.map ρ (id : W → W)) (id : ℕ → ℕ))
      (fun ⟨⟨a, w⟩, j⟩ => hy a w j))
    (rootMap_algebraMap p b (Prod.map (Prod.map ρ (id : W → W)) (id : ℕ → ℕ))
      (fun ⟨⟨a, w⟩, j⟩ => hy a w j))
    (fun a w j => rootMap_mk_X p b (Prod.map (Prod.map ρ (id : W → W)) (id : ℕ → ℕ))
      (fun ⟨⟨a', w'⟩, j'⟩ => hy a' w' j') ((a, w), j)) s x

/-- Transport `rootVertexEquiv` across a ring equivalence
`e : D ≃+* (MvPolynomial ((α × W) × ℕ) R ⧸ I)` where `I = rootIdeal p y` (for instance
`RelativeFrob.modPEquiv`, where `hI` is `rfl`) and `e` is compatible with `algebraMap B`.
Produces a `B`-linear equivalence `D ≃ₗ[B] ((α →₀ ((W × ℕ) →₀ ZMod p)) →₀ R)`. -/
def rootVertexEquivOfRingEquiv (B : Type u) [CommRing B] (p : ℕ) [Fact p.Prime]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (y : (α × W) × ℕ → R) {I : Ideal (MvPolynomial ((α × W) × ℕ) R)}
    (hI : I = rootIdeal p y)
    (e : D ≃+* (MvPolynomial ((α × W) × ℕ) R ⧸ I))
    (he : ∀ b : B, e (algebraMap B D b) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap B R b))) :
    D ≃ₗ[B] ((α →₀ ((W × ℕ) →₀ ZMod p)) →₀ R) :=
  (ringEquivToLinearEquiv B (e.trans (Ideal.quotEquivOfEq hI)) fun b => by
    rw [RingEquiv.trans_apply, he, Ideal.quotEquivOfEq_mk]
    rfl).trans ((rootVertexEquiv p y).restrictScalars B)

theorem rootVertexEquivOfRingEquiv_apply (B : Type u) [CommRing B] (p : ℕ) [Fact p.Prime]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (y : (α × W) × ℕ → R) {I : Ideal (MvPolynomial ((α × W) × ℕ) R)}
    (hI : I = rootIdeal p y)
    (e : D ≃+* (MvPolynomial ((α × W) × ℕ) R ⧸ I))
    (he : ∀ b : B, e (algebraMap B D b) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap B R b))) (z : D) :
    rootVertexEquivOfRingEquiv B p y hI e he z =
      rootVertexEquiv p y (Ideal.quotEquivOfEq hI (e z)) := by
  rfl

theorem rootVertexEquivOfRingEquiv_symm_apply (B : Type u) [CommRing B] (p : ℕ) [Fact p.Prime]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (y : (α × W) × ℕ → R) {I : Ideal (MvPolynomial ((α × W) × ℕ) R)}
    (hI : I = rootIdeal p y)
    (e : D ≃+* (MvPolynomial ((α × W) × ℕ) R ⧸ I))
    (he : ∀ b : B, e (algebraMap B D b) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap B R b)))
    (t : (α →₀ ((W × ℕ) →₀ ZMod p)) →₀ R) :
    (rootVertexEquivOfRingEquiv B p y hI e he).symm t =
      e.symm ((Ideal.quotEquivOfEq hI).symm ((rootVertexEquiv p y).symm t)) := by
  rfl

theorem rootVertexEquivOfRingEquiv_of_C (B : Type u) [CommRing B] (p : ℕ) [Fact p.Prime]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (y : (α × W) × ℕ → R) {I : Ideal (MvPolynomial ((α × W) × ℕ) R)}
    (hI : I = rootIdeal p y)
    (e : D ≃+* (MvPolynomial ((α × W) × ℕ) R ⧸ I))
    (he : ∀ b : B, e (algebraMap B D b) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap B R b)))
    {c : R → D} (hc : ∀ x, e (c x) = Ideal.Quotient.mk I (MvPolynomial.C x)) (x : R) :
    rootVertexEquivOfRingEquiv B p y hI e he (c x) = Finsupp.single 0 x := by
  rw [rootVertexEquivOfRingEquiv_apply, hc, Ideal.quotEquivOfEq_mk, rootVertexEquiv_mk_C]

theorem rootVertexEquivOfRingEquiv_symm_single_zero (B : Type u) [CommRing B]
    (p : ℕ) [Fact p.Prime]
    {α : Type} {W D R : Type u} [CommRing D] [CommRing R] [Algebra B D] [Algebra B R]
    (y : (α × W) × ℕ → R) {I : Ideal (MvPolynomial ((α × W) × ℕ) R)}
    (hI : I = rootIdeal p y)
    (e : D ≃+* (MvPolynomial ((α × W) × ℕ) R ⧸ I))
    (he : ∀ b : B, e (algebraMap B D b) =
      Ideal.Quotient.mk I (MvPolynomial.C (algebraMap B R b)))
    {c : R → D} (hc : ∀ x, e (c x) = Ideal.Quotient.mk I (MvPolynomial.C x)) (x : R) :
    (rootVertexEquivOfRingEquiv B p y hI e he).symm (Finsupp.single 0 x) = c x := by
  apply (rootVertexEquivOfRingEquiv B p y hI e he).injective
  rw [LinearEquiv.apply_symm_apply, rootVertexEquivOfRingEquiv_of_C B p y hI e he hc]

/-- Single-term coface formula after transporting along root quotient ring equivalences. -/
theorem rootVertexEquivOfRingEquiv_map_symm_single_of_injective (B : Type u) [CommRing B]
    (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (y₁ : (α₁ × W) × ℕ → R₁) {I₁ : Ideal (MvPolynomial ((α₁ × W) × ℕ) R₁)}
    (hI₁ : I₁ = rootIdeal p y₁)
    (e₁ : D₁ ≃+* (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ I₁))
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) =
      Ideal.Quotient.mk I₁ (MvPolynomial.C (algebraMap B R₁ b)))
    (y₂ : (α₂ × W) × ℕ → R₂) {I₂ : Ideal (MvPolynomial ((α₂ × W) × ℕ) R₂)}
    (hI₂ : I₂ = rootIdeal p y₂)
    (e₂ : D₂ ≃+* (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ I₂))
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) =
      Ideal.Quotient.mk I₂ (MvPolynomial.C (algebraMap B R₂ b)))
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : D₁ →+* D₂)
    (hC : ∀ r, e₂ (g (e₁.symm (Ideal.Quotient.mk I₁ (MvPolynomial.C r)))) =
      Ideal.Quotient.mk I₂ (MvPolynomial.C (b r)))
    (hX : ∀ a w j, e₂ (g (e₁.symm (Ideal.Quotient.mk I₁ (MvPolynomial.X ((a, w), j))))) =
      Ideal.Quotient.mk I₂ (MvPolynomial.X ((ρ a, w), j)))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    rootVertexEquivOfRingEquiv B p y₂ hI₂ e₂ he₂
      (g ((rootVertexEquivOfRingEquiv B p y₁ hI₁ e₁ he₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) := by
  let e₁' := e₁.trans (Ideal.quotEquivOfEq hI₁)
  let e₂' := e₂.trans (Ideal.quotEquivOfEq hI₂)
  let g' : (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ rootIdeal p y₁) →+*
      (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ rootIdeal p y₂) :=
    e₂'.toRingHom.comp (g.comp e₁'.symm.toRingHom)
  have hC' : ∀ r, g' (algebraMap R₁ _ r) = algebraMap R₂ _ (b r) := fun r => by
    change Ideal.quotEquivOfEq hI₂
      (e₂ (g (e₁.symm ((Ideal.quotEquivOfEq hI₁).symm
        (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.C r)))))) = _
    rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk, hC, Ideal.quotEquivOfEq_mk]
    rfl
  have hX' : ∀ a w j,
      g' (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.X ((a, w), j))) =
        Ideal.Quotient.mk (rootIdeal p y₂) (MvPolynomial.X ((ρ a, w), j)) := fun a w j => by
    change Ideal.quotEquivOfEq hI₂
      (e₂ (g (e₁.symm ((Ideal.quotEquivOfEq hI₁).symm
        (Ideal.Quotient.mk (rootIdeal p y₁) (MvPolynomial.X ((a, w), j))))))) = _
    rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk, hX, Ideal.quotEquivOfEq_mk]
  exact rootVertexEquiv_map_symm_single_of_injective p hρ g' hC' hX' s x

/-- Inverse-side form of `rootVertexEquivOfRingEquiv_map_symm_single_of_injective`. -/
theorem map_rootVertexEquivOfRingEquiv_symm_single_of_injective (B : Type u) [CommRing B]
    (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (y₁ : (α₁ × W) × ℕ → R₁) {I₁ : Ideal (MvPolynomial ((α₁ × W) × ℕ) R₁)}
    (hI₁ : I₁ = rootIdeal p y₁)
    (e₁ : D₁ ≃+* (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ I₁))
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) =
      Ideal.Quotient.mk I₁ (MvPolynomial.C (algebraMap B R₁ b)))
    (y₂ : (α₂ × W) × ℕ → R₂) {I₂ : Ideal (MvPolynomial ((α₂ × W) × ℕ) R₂)}
    (hI₂ : I₂ = rootIdeal p y₂)
    (e₂ : D₂ ≃+* (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ I₂))
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) =
      Ideal.Quotient.mk I₂ (MvPolynomial.C (algebraMap B R₂ b)))
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : D₁ →+* D₂)
    (hC : ∀ r, e₂ (g (e₁.symm (Ideal.Quotient.mk I₁ (MvPolynomial.C r)))) =
      Ideal.Quotient.mk I₂ (MvPolynomial.C (b r)))
    (hX : ∀ a w j, e₂ (g (e₁.symm (Ideal.Quotient.mk I₁ (MvPolynomial.X ((a, w), j))))) =
      Ideal.Quotient.mk I₂ (MvPolynomial.X ((ρ a, w), j)))
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    g ((rootVertexEquivOfRingEquiv B p y₁ hI₁ e₁ he₁).symm (Finsupp.single s x)) =
      (rootVertexEquivOfRingEquiv B p y₂ hI₂ e₂ he₂).symm
        (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  apply (rootVertexEquivOfRingEquiv B p y₂ hI₂ e₂ he₂).injective
  rw [LinearEquiv.apply_symm_apply,
    rootVertexEquivOfRingEquiv_map_symm_single_of_injective B p y₁ hI₁ e₁ he₁ y₂ hI₂ e₂ he₂
      hρ g hC hX]

/-- Generator-level coface formula for `rootVertexEquivOfRingEquiv`, matching
`RelativeFrob.modPEquiv_coeff`, `RelativeFrob.modPEquiv_variable`, and
`RelativeFrob.existsUnique_reindex`. -/
theorem rootVertexEquivOfRingEquiv_map_symm_single_of_generators (B : Type u) [CommRing B]
    (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (y₁ : (α₁ × W) × ℕ → R₁) {I₁ : Ideal (MvPolynomial ((α₁ × W) × ℕ) R₁)}
    (hI₁ : I₁ = rootIdeal p y₁)
    (e₁ : D₁ ≃+* (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ I₁))
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) =
      Ideal.Quotient.mk I₁ (MvPolynomial.C (algebraMap B R₁ b)))
    (y₂ : (α₂ × W) × ℕ → R₂) {I₂ : Ideal (MvPolynomial ((α₂ × W) × ℕ) R₂)}
    (hI₂ : I₂ = rootIdeal p y₂)
    (e₂ : D₂ ≃+* (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ I₂))
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) =
      Ideal.Quotient.mk I₂ (MvPolynomial.C (algebraMap B R₂ b)))
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : D₁ →+* D₂)
    (c₁ : R₁ → D₁) (c₂ : R₂ → D₂)
    (hc₁ : ∀ r, e₁ (c₁ r) = Ideal.Quotient.mk I₁ (MvPolynomial.C r))
    (hc₂ : ∀ r, e₂ (c₂ r) = Ideal.Quotient.mk I₂ (MvPolynomial.C r))
    (hgc : ∀ r, g (c₁ r) = c₂ (b r))
    (v₁ : (α₁ × W) → ℕ → D₁) (v₂ : (α₂ × W) → ℕ → D₂)
    (hv₁ : ∀ a w j, e₁ (v₁ (a, w) j) = Ideal.Quotient.mk I₁ (MvPolynomial.X ((a, w), j)))
    (hv₂ : ∀ a w j, e₂ (v₂ (a, w) j) = Ideal.Quotient.mk I₂ (MvPolynomial.X ((a, w), j)))
    (hgv : ∀ a w j, g (v₁ (a, w) j) = v₂ (ρ a, w) j)
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    rootVertexEquivOfRingEquiv B p y₂ hI₂ e₂ he₂
      (g ((rootVertexEquivOfRingEquiv B p y₁ hI₁ e₁ he₁).symm (Finsupp.single s x))) =
      Finsupp.single (Finsupp.mapDomain ρ s) (b x) := by
  refine rootVertexEquivOfRingEquiv_map_symm_single_of_injective B p y₁ hI₁ e₁ he₁ y₂ hI₂ e₂ he₂
    hρ g (fun r => ?_) (fun a w j => ?_) s x
  · rw [e₁.symm_apply_eq.mpr (hc₁ r).symm, hgc, hc₂]
  · rw [e₁.symm_apply_eq.mpr (hv₁ a w j).symm, hgv, hv₂]

/-- Inverse-side form of `rootVertexEquivOfRingEquiv_map_symm_single_of_generators`. -/
theorem map_rootVertexEquivOfRingEquiv_symm_single_of_generators (B : Type u) [CommRing B]
    (p : ℕ) [Fact p.Prime]
    {α₁ α₂ : Type} {W D₁ D₂ R₁ R₂ : Type u}
    [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
    [Algebra B D₁] [Algebra B D₂] [Algebra B R₁] [Algebra B R₂]
    (y₁ : (α₁ × W) × ℕ → R₁) {I₁ : Ideal (MvPolynomial ((α₁ × W) × ℕ) R₁)}
    (hI₁ : I₁ = rootIdeal p y₁)
    (e₁ : D₁ ≃+* (MvPolynomial ((α₁ × W) × ℕ) R₁ ⧸ I₁))
    (he₁ : ∀ b : B, e₁ (algebraMap B D₁ b) =
      Ideal.Quotient.mk I₁ (MvPolynomial.C (algebraMap B R₁ b)))
    (y₂ : (α₂ × W) × ℕ → R₂) {I₂ : Ideal (MvPolynomial ((α₂ × W) × ℕ) R₂)}
    (hI₂ : I₂ = rootIdeal p y₂)
    (e₂ : D₂ ≃+* (MvPolynomial ((α₂ × W) × ℕ) R₂ ⧸ I₂))
    (he₂ : ∀ b : B, e₂ (algebraMap B D₂ b) =
      Ideal.Quotient.mk I₂ (MvPolynomial.C (algebraMap B R₂ b)))
    {b : R₁ →+* R₂} {ρ : α₁ → α₂} (hρ : Function.Injective ρ)
    (g : D₁ →+* D₂)
    (c₁ : R₁ → D₁) (c₂ : R₂ → D₂)
    (hc₁ : ∀ r, e₁ (c₁ r) = Ideal.Quotient.mk I₁ (MvPolynomial.C r))
    (hc₂ : ∀ r, e₂ (c₂ r) = Ideal.Quotient.mk I₂ (MvPolynomial.C r))
    (hgc : ∀ r, g (c₁ r) = c₂ (b r))
    (v₁ : (α₁ × W) → ℕ → D₁) (v₂ : (α₂ × W) → ℕ → D₂)
    (hv₁ : ∀ a w j, e₁ (v₁ (a, w) j) = Ideal.Quotient.mk I₁ (MvPolynomial.X ((a, w), j)))
    (hv₂ : ∀ a w j, e₂ (v₂ (a, w) j) = Ideal.Quotient.mk I₂ (MvPolynomial.X ((a, w), j)))
    (hgv : ∀ a w j, g (v₁ (a, w) j) = v₂ (ρ a, w) j)
    (s : α₁ →₀ ((W × ℕ) →₀ ZMod p)) (x : R₁) :
    g ((rootVertexEquivOfRingEquiv B p y₁ hI₁ e₁ he₁).symm (Finsupp.single s x)) =
      (rootVertexEquivOfRingEquiv B p y₂ hI₂ e₂ he₂).symm
        (Finsupp.single (Finsupp.mapDomain ρ s) (b x)) := by
  apply (rootVertexEquivOfRingEquiv B p y₂ hI₂ e₂ he₂).injective
  rw [LinearEquiv.apply_symm_apply,
    rootVertexEquivOfRingEquiv_map_symm_single_of_generators B p y₁ hI₁ e₁ he₁ y₂ hI₂ e₂ he₂
      hρ g c₁ c₂ hc₁ hc₂ hgc v₁ v₂ hv₁ hv₂ hgv]

end RootQuotientBasis

end Masullo.ADIV.PrimeComparison
