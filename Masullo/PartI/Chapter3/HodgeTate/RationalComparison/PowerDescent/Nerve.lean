module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Basis
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Cochains
public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
ADII v1, Theorem 10.5.1, pp. 37–38, lines 2962–3005.
Complete, Theorem I.3.1.3.1, p. 77, lines 5672–5703.

Power descent for arbitrary rings of polynomial fractions stable under the
simplex substitutions. Each of the `n+1` blocks carries its own label in
`Fin r → Fin e`. A coface introduces a new block with all exponents zero.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open CategoryTheory AlgebraicTopology MvPolynomial
open ToricPresentation (blockIndex)
open scoped Simplicial

local notation "P[" n "," r "," K "]" => MvPolynomial (Fin ((n+1)*r)) K

/-- A system of polynomial subalgebras, with the variables and all block
substitutions. In particular the two vertices of an arrow have separate variables. -/
structure PolynomialNerve (V K : Type) [CommRing V] [CommRing K] [Algebra V K] (r : ℕ) where
  ring (n : ℕ) : Subalgebra V P[n,r,K]
  hasX (n : ℕ) (i : Fin ((n+1)*r)) : X i ∈ ring n
  relabel {n l : ℕ} (f : Fin (n+1) → Fin (l+1)) (x : P[n,r,K]) :
    x ∈ ring n → rename (blockIndex f) x ∈ ring l

namespace PolynomialNerve

variable {V K : Type} [CommRing V] [CommRing K] [Algebra V K] {r e n l : ℕ}
    (D : PolynomialNerve V K r)

local notation "C[" Z "]" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat V)) Z)

/-- The algebra map on functions for a map of vertex sets. -/
def subst (f : Fin (n+1) → Fin (l+1)) : D.ring n →ₐ[V] D.ring l :=
  (((rename (blockIndex f)).restrictScalars V).comp (D.ring n).val).codRestrict _
    (fun x => D.relabel f _ x.property)

/-- On the ambient polynomial ring, substitution renames whole blocks. -/
theorem subst_val (f : Fin (n+1) → Fin (l+1)) (x : D.ring n) :
    (D.subst f x).val = rename (blockIndex f) x.val := by rfl

/-- Functions on the affine nerve, with their cosimplicial module structure. -/
@[expose] def modules : CosimplicialObject (ModuleCat.{0} V) where
  obj a := ModuleCat.of V (D.ring a.len)
  map f := ModuleCat.ofHom (D.subst f.toOrderHom).toLinearMap
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h : blockIndex (e := r) (SimplexCategory.Hom.toOrderHom (𝟙 a)) = id := by
      funext t
      simp only [blockIndex, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
        id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
    exact (D.subst_val _ x).trans (by rw [h, rename_id_apply]; rfl)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h : blockIndex (e := r) (SimplexCategory.Hom.toOrderHom (f ≫ g)) =
        blockIndex g.toOrderHom ∘ blockIndex f.toOrderHom := by
      funext t
      simp only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply,
        SimplexCategory.comp_toOrderHom, OrderHom.comp_coe]
    exact (D.subst_val _ x).trans (by rw [h, ← rename_rename]; rfl)

/-- The vertexwise change of objects by the power substitution. -/
@[expose] def upstairs (e : ℕ) : PolynomialNerve V K r where
  ring n := cover (D.ring n) e
  hasX n := X_mem_cover _ _
  relabel {n l} f x hx := by
    let φ : P[n,r,K] →ₐ[V] P[l,r,K] := (rename (blockIndex f)).restrictScalars V
    have h : cover (D.ring n) e ≤ (cover (D.ring l) e).comap φ := by
      rw [cover]
      apply Algebra.adjoin_le
      rintro _ (⟨y, hy, rfl⟩ | ⟨i, rfl⟩)
      · change rename (blockIndex f) (expand e y) ∈ cover (D.ring l) e
        rw [rename_expand]
        exact Algebra.subset_adjoin (Or.inl ⟨_, D.relabel f y hy, rfl⟩)
      · change rename (blockIndex f) (X i) ∈ cover (D.ring l) e
        rw [rename_X]
        exact X_mem_cover _ _ _
    exact h hx

local notation "T[" n "," r "," e "]" => (Fin (n+1) → Fin r → Fin e)
local notation "I[" n "," r "," e "]" => (Fin ((n+1)*r) → Fin e)

private def flat (n r e : ℕ) : T[n,r,e] ≃ I[n,r,e] where
  toFun b t := b (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  invFun b p j := b (finProdFinEquiv (p,j))
  left_inv b := by
    funext p j
    simp only [Equiv.symm_apply_apply]
  right_inv b := by
    funext t
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

private theorem flat_apply (b : T[n,r,e]) (p : Fin (n+1)) (j : Fin r) :
    flat n r e b (finProdFinEquiv (p,j)) = b p j := by
  simp only [flat, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

private theorem inj_block (i : Fin (n+2)) :
    Function.Injective (blockIndex (e := r) i.succAbove) := by
  intro x y h
  apply finProdFinEquiv.symm.injective
  have he := finProdFinEquiv.injective h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext ((Fin.strictMono_succAbove i).injective h₁) h₂

variable [NeZero e]

private def insert (i : Fin (n+2)) (b : T[n,r,e]) : T[n+1,r,e] :=
  Fin.insertNth (α := fun _ => Fin r → Fin e) i 0 b

private theorem residue_face (i : Fin (n+2)) (b : T[n,r,e]) :
    (residue (flat n r e b)).mapDomain (blockIndex i.succAbove) =
      residue (flat (n+1) r e (insert i b)) := by
  ext t
  obtain ⟨⟨p, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  by_cases hp : p = i
  · subst p
    have h : finProdFinEquiv (i,j) ∉ Set.range (blockIndex (e := r) i.succAbove) := by
      rintro ⟨x, hx⟩
      exact Fin.succAbove_ne _ _ (congrArg Prod.fst (finProdFinEquiv.injective hx))
    rw [Finsupp.mapDomain_of_notMem_range _ _ h, residue_apply, flat_apply, insert,
      Fin.insertNth_apply_same]
    rfl
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hp
  have h : blockIndex i.succAbove (finProdFinEquiv (k,j)) = finProdFinEquiv (i.succAbove k,j) := by
    rw [blockIndex, Equiv.symm_apply_apply]
  rw [← h, Finsupp.mapDomain_apply_of_injective (inj_block i), h, residue_apply,
    residue_apply, flat_apply, flat_apply, insert, Fin.insertNth_apply_succAbove]

private theorem term_face (i : Fin (n+2)) (b : T[n,r,e]) (x : D.ring n) :
    (D.upstairs e).subst i.succAbove (power _ e x * basisVector _ (flat n r e b)) =
      power _ e (D.subst i.succAbove x) * basisVector _ (flat (n+1) r e (insert i b)) := by
  apply Subtype.ext
  erw [subst_val, Subalgebra.coe_mul, power_val, basisVector_val, map_mul, rename_expand,
    rename_monomial, residue_face, Subalgebra.coe_mul, power_val, subst_val, basisVector_val]

private def vertexCoords (n e : ℕ) [NeZero e] :
    cover (D.ring n) e ≃ₗ[V] (T[n,r,e] → D.ring n) :=
  (coordinates _ _ (D.hasX n)).trans
    (LinearEquiv.piCongrLeft' V (fun _ => ↥(D.ring n)) (flat n r e).symm)

private theorem vertex_term (b c : T[n,r,e]) (x : D.ring n) :
    D.vertexCoords n e (power _ e x * basisVector _ (flat n r e b)) c =
      if c = b then x else 0 := by
  change coordinates _ e (D.hasX n) _ (flat n r e c) = _
  simp only [coordinates_term, Pi.single_apply, Equiv.apply_eq_iff_eq]

private theorem sum_terms (x : cover (D.ring n) e) :
    ∑ b : T[n,r,e], power _ e (D.vertexCoords n e x b) * basisVector _ (flat n r e b) = x := by
  apply (D.vertexCoords n e).injective
  funext c
  simp only [map_sum, Finset.sum_apply, vertex_term, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem eq_insert (i : Fin (n+2)) (b : T[n,r,e]) (c : T[n+1,r,e]) :
    c = insert i b ↔ c i = 0 ∧ c ∘ i.succAbove = b :=
  Fin.eq_insertNth_iff

private theorem vertex_face (i : Fin (n+2)) (x : cover (D.ring n) e) (c : T[n+1,r,e]) :
    D.vertexCoords (n+1) e ((D.upstairs e).subst i.succAbove x) c =
      if c i = 0 then D.subst i.succAbove (D.vertexCoords n e x (c ∘ i.succAbove)) else 0 := by
  let F : cover (D.ring n) e →ₐ[V] cover (D.ring (n+1)) e := (D.upstairs e).subst i.succAbove
  have h (b : T[n,r,e]) (y : D.ring n) :
      D.vertexCoords (n+1) e (F (power _ e y * basisVector _ (flat n r e b))) c =
        if c = insert i b then D.subst i.succAbove y else 0 := by
    exact (congrArg (fun z : cover (D.ring (n+1)) e => D.vertexCoords (n+1) e z c)
      (D.term_face i b y)).trans (D.vertex_term _ _ _)
  change D.vertexCoords (n+1) e (F x) c = _
  conv_lhs => rw [← D.sum_terms x]
  simp only [map_sum, Finset.sum_apply, h, eq_insert]
  by_cases hc : c i = 0
  · simp only [hc, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [hc, false_and, ite_false, Finset.sum_const_zero]

/-- The bounded monomial decomposition on all simplices, with one independent
tuple of remainders at each vertex. -/
def vertexBasis (e : ℕ) [NeZero e] :
    VertexBasis (Fin r → Fin e) D.modules (D.upstairs e).modules where
  coord n := D.vertexCoords n e
  face _ i x c := D.vertex_face i x c

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The power map on
the entire alternating complex is a chain homotopy equivalence. -/
def descent (e : ℕ) [NeZero e] :
    HomotopyEquiv C[D.modules] C[(D.upstairs e).modules] :=
  (D.vertexBasis e).equivalence

/-- Pullback is exactly ambient substitution by the indicated powers, on all elements. -/
theorem descent_hom (e : ℕ) [NeZero e] (n : ℕ) (x : D.ring n) :
    ((D.descent e).hom.f n).hom x = power _ e x := by
  let E := D.vertexBasis e
  apply (E.coord n).injective
  funext b
  rw [descent, VertexBasis.equivalence_hom]
  refine (E.pullback_apply n x b).trans ?_
  have h := D.vertex_term (0 : T[n,r,e]) b x
  rw [show flat n r e 0 = 0 from rfl, basisVector_zero, mul_one] at h
  exact h.symm

/-- The inverse acts by keeping the exponents divisible by the power in
every variable in every block. -/
theorem descent_inv (n : ℕ) (x : cover (D.ring n) e) :
    ((D.descent e).inv.f n).hom x = projection _ e (D.hasX n) x := by
  rw [descent, VertexBasis.equivalence_inv]
  refine ((D.vertexBasis e).project_apply n x).trans ?_
  exact (projection_apply _ (D.hasX n) x).symm

local notation "F[" g "]" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars g)
  (ComplexShape.up ℕ))

/-- The same homotopies after arbitrary scalar extension, without flatness. -/
def baseChange (e : ℕ) [NeZero e] {W : Type} [CommRing W] (g : V →+* W) :
    HomotopyEquiv (F[g].obj C[D.modules]) (F[g].obj C[(D.upstairs e).modules]) := by
  have : Limits.PreservesBinaryBiproducts (ModuleCat.extendScalars.{0} g) :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ModuleCat.extendScalars.{0} g).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact (ModuleCat.extendScalars g).mapHomotopyEquiv (D.descent e)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Reduction modulo any
power of the scalar, in particular modulo `t` and `t²`, preserves descent. -/
def reduction (e : ℕ) [NeZero e] (t : V) (s : ℕ) :
    let g := Ideal.Quotient.mk (Ideal.span {t ^ s})
    HomotopyEquiv (F[g].obj C[D.modules]) (F[g].obj C[(D.upstairs e).modules]) :=
  D.baseChange e _

/-- The actual pullback after base change is a quasi-isomorphism. -/
theorem quasiIso_baseChange (e : ℕ) [NeZero e] {W : Type} [CommRing W] (g : V →+* W) :
    QuasiIso (F[g].map (D.descent e).hom) :=
  (D.baseChange e g).quasiIso_hom

end PolynomialNerve
end Masullo.ADII.Hab.PowerDescent
