module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Nerve

/-!
ADII v1, Theorem 10.5.1, pp. 37–38, lines 2969–3005.
Complete, Theorem I.3.1.3.1, p. 77, lines 5684–5699.

The Cartesian property in terms of points with values in an arbitrary
commutative algebra. A point of the pulled-back nerve amounts to a point
of the old nerve together with independent lifts of all its vertices.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open MvPolynomial

variable {σ V K T : Type} [Fintype σ] [DecidableEq σ] [CommRing V] [CommRing K]
  [CommRing T] [Algebra V K] [Algebra V T] {e : ℕ} [NeZero e]

private def ev (x : σ → T) (a : σ →₀ ℕ) : T := ∏ i, x i ^ a i

private theorem ev_zero (x : σ → T) : ev x 0 = 1 := by
  simp only [ev, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]

private theorem ev_single (x : σ → T) (i : σ) : ev x (Finsupp.single i 1) = x i := by
  rw [ev, Finset.prod_eq_single i, Finsupp.single_eq_same, pow_one]
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, pow_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem ev_add (x : σ → T) (a b : σ →₀ ℕ) : ev x (a+b) = ev x a * ev x b := by
  simp only [ev, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem ev_smul (x : σ → T) (e : ℕ) (a : σ →₀ ℕ) :
    ev x (e • a) = ev (fun i => x i ^ e) a := by
  simp only [ev, Finsupp.smul_apply, smul_eq_mul, pow_mul]

variable (D : Subalgebra V (MvPolynomial σ K))

/-- Coordinate in the power cover before taking its power. -/
def root (e : ℕ) (i : σ) : cover D e := ⟨X i, X_mem_cover D e i⟩

/-- The roots satisfy the required equations over the original algebra. -/
theorem root_pow (e : ℕ) (hX : ∀ i, X i ∈ D) (i : σ) :
    root D e i ^ e = power D e ⟨X i, hX i⟩ := by
  apply Subtype.ext
  rw [power_val, expand_X, Subalgebra.coe_pow]
  rfl

private theorem basis_ev (b : σ → Fin e) :
    basisVector D b = ev (root D e) (residue b) := by
  apply Subtype.ext
  rw [basisVector_val, ← prod_X_pow_eq_monomial]
  change _ = (cover D e).val (∏ i, root D e i ^ residue b i)
  rw [map_prod]
  change _ = ∏ i, (root D e i ^ residue b i).val
  simp only [Subalgebra.coe_pow, root]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

private theorem terms (hX : ∀ i, X i ∈ D) (z : cover D e) :
    z = ∑ b, power D e (coordinates D e hX z b) * basisVector D b := by
  apply (coordinates D e hX).injective
  funext c
  simp only [map_sum, Finset.sum_apply, coordinates_term, Pi.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private def liftAdd (hX : ∀ i, X i ∈ D) (f : D →ₐ[V] T) (x : σ → T)
    (e : ℕ) [NeZero e] : cover D e →+ T where
  toFun z := ∑ b, f (coordinates D e hX z b) * ev x (residue b)
  map_zero' := by
    simp only [map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  map_add' z w := by
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem lift_basis (hX : ∀ i, X i ∈ D) (f : D →ₐ[V] T) (x : σ → T)
    (d : D) (b : σ → Fin e) :
    liftAdd D hX f x e (power D e d * basisVector D b) = f d * ev x (residue b) := by
  change (∑ c, f (coordinates D e hX (power D e d * basisVector D b) c) * ev x (residue c)) = _
  rw [coordinates_term, Finset.sum_eq_single b, Pi.single_eq_same]
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc, map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ b)).elim

private theorem lift_ev (hX : ∀ i, X i ∈ D) (f : D →ₐ[V] T) (x : σ → T)
    (hx : ∀ i, x i ^ e = f ⟨X i, hX i⟩) (d : D) (a : σ →₀ ℕ) :
    liftAdd D hX f x e (power D e d * ev (root D e) a) = f d * ev x a := by
  obtain ⟨k, b, rfl⟩ := split_exponent e a
  let y : σ → D := fun i => ⟨X i, hX i⟩
  have h (i : σ) : root D e i ^ e = power D e (y i) := root_pow D e hX i
  have h' (i : σ) : x i ^ e = f (y i) := hx i
  rw [ev_add, ev_smul, ← basis_ev, ev_add x, ev_smul]
  have hp : ev (fun i => root D e i ^ e) k = power D e (ev y k) := by
    simp only [ev, map_prod, map_pow, h]
  have hf : ev (fun i => x i ^ e) k = f (ev y k) := by
    simp only [ev, map_prod, map_pow, h']
  rw [hp, hf, ← mul_assoc, ← map_mul, lift_basis, map_mul, mul_assoc]

private theorem lift_mul (hX : ∀ i, X i ∈ D) (f : D →ₐ[V] T) (x : σ → T)
    (hx : ∀ i, x i ^ e = f ⟨X i, hX i⟩) (z w : cover D e) :
    liftAdd D hX f x e (z * w) = liftAdd D hX f x e z * liftAdd D hX f x e w := by
  rw [terms D hX z, terms D hX w, Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [lift_basis, lift_basis, mul_mul_mul_comm, ← map_mul, basis_ev, basis_ev, ← ev_add,
    lift_ev D hX f x hx, map_mul, ev_add, mul_mul_mul_comm]


/-- Maps out of the cover agree as soon as they agree on the original algebra
and the chosen roots. -/
theorem cover_ext (hX : ∀ i, X i ∈ D) {g h : cover D e →ₐ[V] T}
    (hp : ∀ d, g (power D e d) = h (power D e d))
    (hr : ∀ i, g (root D e i) = h (root D e i)) : g = h := by
  apply AlgHom.ext
  intro z
  rw [terms D hX z]
  simp only [map_sum, map_mul, hp, basis_ev, ev, map_prod, map_pow, hr]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The finite free extension
is the base change of the polynomial power substitution. A lift is exactly a
choice of a root for each coordinate, over any test algebra. -/
theorem cover_lift (hX : ∀ i, X i ∈ D) (f : D →ₐ[V] T) (x : σ → T)
    (hx : ∀ i, x i ^ e = f ⟨X i, hX i⟩) :
    ∃! g : cover D e →ₐ[V] T, (∀ d, g (power D e d) = f d) ∧ (∀ i, g (root D e i) = x i) := by
  let l := liftAdd D hX f x e
  have hp (d : D) : l (power D e d) = f d := by
    simpa only [ev_zero, mul_one] using lift_ev D hX f x hx d 0
  have hr (i : σ) : l (root D e i) = x i := by
    simpa only [ev_single, map_one, one_mul] using
      lift_ev D hX f x hx 1 (Finsupp.single i 1)
  let g : cover D e →ₐ[V] T :=
    { l with
      map_one' := by
        change l 1 = 1
        simpa only [map_one] using hp 1
      map_mul' := lift_mul D hX f x hx
      commutes' := fun v => by
        change l _ = _
        simpa only [AlgHom.commutes] using hp (algebraMap V D v) }
  refine ⟨g, ⟨hp, hr⟩, ?_⟩
  rintro g' ⟨hp', hr'⟩
  exact cover_ext D hX (fun d => (hp' d).trans (hp d).symm) (fun i => (hr' i).trans (hr i).symm)

namespace PolynomialNerve

variable {r n l : ℕ} (N : PolynomialNerve V K r)

/-- The power map respects every block substitution, also when vertices coincide. -/
theorem subst_power (e : ℕ) (α : Fin (n+1) → Fin (l+1)) (a : N.ring n) :
    (N.upstairs e).subst α (power _ e a) = power _ e (N.subst α a) := by
  apply Subtype.ext
  erw [subst_val, power_val, power_val, subst_val, rename_expand]

/-- Substitution at a vertex selects exactly its block of roots. -/
theorem subst_root (e : ℕ) (α : Fin (n+1) → Fin (l+1)) (i : Fin ((n+1)*r)) :
    (N.upstairs e).subst α (root _ e i) = root _ e (ToricPresentation.blockIndex α i) := by
  apply Subtype.ext
  erw [subst_val]
  exact rename_X _ _


/-- The pullback on functions along a single vertex of a simplex. -/
@[expose] def vertex (p : Fin (n+1)) : N.ring 0 →ₐ[V] N.ring n :=
  N.subst (fun _ => p)

private theorem vertex_index (p : Fin (n+1)) (i : Fin r) :
    ToricPresentation.blockIndex (e := r) (fun _ : Fin (0+1) => p)
      (finProdFinEquiv ((0 : Fin (0+1)), i)) = finProdFinEquiv (p,i) := by
  simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply]

private theorem vertex_root (e : ℕ) (p : Fin (n+1)) (i : Fin r) :
    (N.upstairs e).vertex p (root _ e (finProdFinEquiv ((0 : Fin (0+1)), i))) =
      root _ e (finProdFinEquiv (p,i)) := by
  rw [vertex]
  erw [subst_root, vertex_index]

private theorem vertex_var (p : Fin (n+1)) (i : Fin r) :
    N.vertex p ⟨X (finProdFinEquiv ((0 : Fin (0+1)), i)), N.hasX 0 _⟩ =
      ⟨X (finProdFinEquiv (p,i)), N.hasX n _⟩ := by
  apply Subtype.ext
  rw [vertex, subst_val, rename_X, vertex_index]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The Cartesian
square for arrows and its higher analogues. Given a simplex downstairs,
each of its vertices can be lifted independently. There is a unique simplex
upstairs inducing those data. This holds over every test algebra. -/
theorem cartesian (e : ℕ) [NeZero e] (f : N.ring n →ₐ[V] T)
    (g : Fin (n+1) → cover (N.ring 0) e →ₐ[V] T)
    (h : ∀ p d, g p (power _ e d) = f (N.vertex p d)) :
    ∃! F : cover (N.ring n) e →ₐ[V] T,
      (∀ d, F (power _ e d) = f d) ∧ (∀ p z, F ((N.upstairs e).vertex p z) = g p z) := by
  let x := fun j : Fin ((n+1)*r) =>
    let t := (finProdFinEquiv (m := n+1) (n := r)).symm j
    g t.1 (root _ e (finProdFinEquiv ((0 : Fin (0+1)), t.2)))
  have hx (p : Fin (n+1)) (i : Fin r) :
      x (finProdFinEquiv (p,i)) = g p (root _ e (finProdFinEquiv ((0 : Fin (0+1)), i))) := by
    simp only [x, Equiv.symm_apply_apply]
  have he (j : Fin ((n+1)*r)) : x j ^ e = f ⟨X j, N.hasX n j⟩ := by
    obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [hx, ← map_pow, root_pow _ e (N.hasX 0), h, vertex_var]
  obtain ⟨F, ⟨hF, hFr⟩, huniq⟩ := cover_lift _ (N.hasX n) f x he
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · intro p z
    suffices hh : F.comp ((N.upstairs e).vertex p) = g p from AlgHom.congr_fun hh z
    apply cover_ext _ (N.hasX 0)
    · intro a
      exact (congrArg F (N.subst_power e (fun _ => p) a)).trans ((hF _).trans (h p a).symm)
    · intro j
      obtain ⟨⟨q, i⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [show q = 0 by omega]
      exact (congrArg F (N.vertex_root e p i)).trans ((hFr _).trans (hx p i))
  · rintro F' ⟨hF', hv⟩
    apply huniq
    refine ⟨hF', ?_⟩
    intro j
    obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    erw [hx, ← vertex_root, hv]

end PolynomialNerve
end Masullo.ADII.Hab.PowerDescent
