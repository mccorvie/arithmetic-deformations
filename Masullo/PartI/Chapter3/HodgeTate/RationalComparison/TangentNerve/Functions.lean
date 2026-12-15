module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Projective
public import Masullo.PartI.Chapter1.TaylorModel.TangentNerve.Quotient
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
Complete, Theorem I.1.6.3.1, p. 44 (1:thm:hab-independence, lines 3124–3138).
ADII v1, Theorem 10.5.1, p. 38 (thm:hab-rat, lines 3007–3038).

We check the function model against the symmetric algebra of the dual.
Over a rational algebra even with zero divisors, evaluation is faithful on
finite projective modules. To prove this, embed the coordinate algebra as
a retract of an ordinary polynomial algebra.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open AdditiveBar

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
variable {i : T →ₗ[K] E} {n : ℤ}
variable {f g : E → List E → K}
local notation "Q[" j "," r "]" => ((Fin ((r)+1) → E) ⧸ diagonal (j) (r))
local notation "O[" M "]" => SymmetricAlgebra K (Module.Dual K (M))
variable {r : ℕ}

/-- Evaluate the coordinate algebra at a point of the module. -/
def value (x : E) : O[E] →ₐ[K] K :=
  SymmetricAlgebra.lift (Module.Dual.eval K E x)

theorem value_ι (x : E) (l : Module.Dual K E) :
    value x (SymmetricAlgebra.ι K _ l) = l x :=
  SymmetricAlgebra.lift_ι_apply _ _

section Representation

open MvPolynomial
variable {d : ℕ}
local notation "V" => (Fin d → K)

private theorem eval_faithful [Algebra ℚ K] {a b : MvPolynomial (Fin d) K}
    (h : ∀ x, eval x a = eval x b) : a = b := by
  induction d with
  | zero =>
    obtain ⟨x, rfl⟩ := (isEmptyRingEquiv K (Fin 0)).symm.surjective a
    obtain ⟨y, rfl⟩ := (isEmptyRingEquiv K (Fin 0)).symm.surjective b
    simp only [isEmptyRingEquiv_symm_apply, eval_C] at h ⊢
    rw [h 0]
  | succ d ih =>
    apply (finSuccEquiv K d).injective
    ext j : 2
    apply ih
    intro x
    have he := Vector.eval_ext (p := (finSuccEquiv K d a).map (eval x))
      (q := (finSuccEquiv K d b).map (eval x)) (fun t => by
        rw [← eval_eq_eval_mv_eval', ← eval_eq_eval_mv_eval', h])
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, he]

private def inFrame (u : V →ₗ[K] E) : Module.Dual K E →ₗ[K] MvPolynomial (Fin d) K where
  toFun l := ∑ j, (l (u (Pi.basisFun K (Fin d) j))) • X j
  map_add' l k := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c l := by
    simp only [LinearMap.smul_apply, smul_smul, RingHom.id_apply, Finset.smul_sum, smul_eq_mul]

private theorem basisExpansion (u : V →ₗ[K] E) (l : Module.Dual K E) (x : V) :
    ∑ j, l (u (Pi.basisFun K (Fin d) j)) * x j = l (u x) := by
  have h := congrArg (fun y => l (u y)) ((Pi.basisFun K (Fin d)).sum_repr x)
  simp only [map_sum, Pi.basisFun_repr, map_smul, smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h

private theorem inFrame_eval (u : V →ₗ[K] E) (x : V) (p : O[E]) :
    eval x (SymmetricAlgebra.lift (inFrame u) p) = value (u x) p := by
  have eq : (aeval x).comp (SymmetricAlgebra.lift (inFrame u)) = value (u x) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro l
    change aeval x (SymmetricAlgebra.lift (inFrame u) (SymmetricAlgebra.ι K _ l)) =
      value (u x) (SymmetricAlgebra.ι K _ l)
    rw [value_ι, SymmetricAlgebra.lift_ι_apply]
    simp only [inFrame, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, aeval_X,
      smul_eq_mul, basisExpansion]
  exact DFunLike.congr_fun eq p

private def substitute (v : E →ₗ[K] V) : MvPolynomial (Fin d) K →ₐ[K] O[E] :=
  aeval (fun j => SymmetricAlgebra.ι K _ ((LinearMap.proj j).comp v))

private theorem substitute_eval (v : E →ₗ[K] V) (x : E) (p : MvPolynomial (Fin d) K) :
    value x (substitute v p) = eval (v x) p := by
  rw [substitute, comp_aeval_apply]
  simp only [value_ι, LinearMap.comp_apply, LinearMap.proj_apply, aeval_eq_eval]

private theorem substitute_lift (u : V →ₗ[K] E) (v : E →ₗ[K] V) (h : u.comp v = LinearMap.id) :
    (substitute v).comp (SymmetricAlgebra.lift (inFrame u)) = AlgHom.id K O[E] := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change substitute v (SymmetricAlgebra.lift (inFrame u) (SymmetricAlgebra.ι K _ l)) =
    SymmetricAlgebra.ι K _ l
  rw [SymmetricAlgebra.lift_ι_apply]
  simp only [inFrame, LinearMap.coe_mk, AddHom.coe_mk, substitute, map_sum, map_smul,
    aeval_X]
  simp only [← map_smul (SymmetricAlgebra.ι K _), ← map_sum (SymmetricAlgebra.ι K _)]
  apply congrArg (SymmetricAlgebra.ι K _)
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, basisExpansion]
  exact congrArg l (LinearMap.congr_fun h x)

/-- Evaluation on all points is faithful, including for nonreduced rational algebras. -/
theorem value_ext [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E]
    {p q : O[E]} (h : ∀ x : E, value x p = value x q) : p = q := by
  obtain ⟨d, u, v, _, _, he⟩ := Module.Finite.exists_comp_eq_id_of_projective K E
  have hp : SymmetricAlgebra.lift (inFrame u) p = SymmetricAlgebra.lift (inFrame u) q :=
    eval_faithful fun x => by rw [inFrame_eval, inFrame_eval, h]
  have hh := congrArg (substitute v) hp
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, substitute_lift u v he] at hh
  exact hh

theorem value_family {m : ℕ} {x : (Fin m → K) → E} (hx : Family x) (p : O[E]) :
    Scalar (fun a => value (x a) p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact scalarConst _
  | ι l => simp only [value_ι]; exact hx l
  | mul a b ha hb => simp only [map_mul]; exact scalarMul ha hb
  | add a b ha hb =>
    simp only [map_add]
    simpa only [zero_sub, sub_neg_eq_add] using scalarSub ha (scalarSub (scalarConst 0) hb)

/-- Polynomial-family tests characterize precisely the symmetric algebra functions. -/
theorem represented [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E] (F : E → K)
    (hF : ∀ {m : ℕ} (x : (Fin m → K) → E), Family x → Scalar (fun a => F (x a))) :
    ∃! p : O[E], ∀ x : E, value x p = F x := by
  obtain ⟨d, u, v, _, _, he⟩ := Module.Finite.exists_comp_eq_id_of_projective K E
  have hf : Family (id : (Fin d → K) → (Fin d → K)) :=
    family_pi fun j => ⟨X j, fun a => eval_X _⟩
  obtain ⟨p, hp⟩ := hF _ (hf.map u)
  have hh (x : E) : value x (substitute v p) = F x := by
    rw [substitute_eval, hp]
    exact congrArg F (LinearMap.congr_fun he x)
  exact ⟨_, hh, fun q hq => value_ext fun x => (hq x).trans (hh x).symm⟩

end Representation


section OnQuotient

variable (p : E →ₗ[K] T)

/-- Lift an orbit linearly by setting its initial tangent coordinate to zero. -/
def liftTuple (h : p.comp i = LinearMap.id) (r : ℕ) : Q[i,r] →ₗ[K] (Fin (r+1) → E) :=
  (diagonal i r).liftQ (LinearMap.id - LinearMap.pi fun _ => i.comp (p.comp (LinearMap.proj 0)))
    (by
      rintro _ ⟨t, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext a
      change i t - i (p (i t)) = 0
      rw [show p (i t) = t from LinearMap.congr_fun h t, sub_self])

theorem liftTuple_spec (h : p.comp i = LinearMap.id) (z : Q[i,r]) :
    (diagonal i r).mkQ (liftTuple p h r z) = z := by
  obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
  apply (quotient_eq _ _ _).mpr
  have e (a) : liftTuple p h r ((diagonal i r).mkQ y) a = y a - i (p (y 0)) := by rfl
  constructor
  · funext a
    rw [diff, e, e, sub_sub_sub_cancel_right, diff]
  · exact ⟨-p (y 0), by rw [e, map_neg, sub_eq_add_neg]⟩

theorem projective_quotient [Module.Projective K E] (h : p.comp i = LinearMap.id) (r : ℕ) :
    Module.Projective K Q[i,r] :=
  Module.Projective.of_split (liftTuple p h r) (diagonal i r).mkQ
    (LinearMap.ext fun z => liftTuple_spec p h z)

private theorem poly_vertices (hf : Cochain i n f) {m : ℕ}
    (y : (Fin m → K) → Fin (r+1) → E) (hy : Family y) :
    Scalar (fun a => vertices f (y a)) := by
  let l := List.ofFn fun j : Fin r => fun a => diff (y a) j
  have hl : ∀ x ∈ l, Family x := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact hy.map ((LinearMap.proj j.succ : (Fin (r+1) → E) →ₗ[K] E) -
      (LinearMap.proj j.castSucc : (Fin (r+1) → E) →ₗ[K] E))
  have h := hf.poly (fun a => y a 0) (hy.map (LinearMap.proj 0)) l hl
  simpa only [l, vertices, List.map_ofFn, Function.comp_def] using h

variable [Module.Finite K E] [Module.Projective K E] [Algebra ℚ K]

/-- Every polynomial cochain is a unique element of the coordinate ring of
the actual quotient, tested on arbitrary lifts. -/
theorem Cochain.represented (h : p.comp i = LinearMap.id) (hf : Cochain i n f) (r : ℕ) :
    ∃! a : O[Q[i,r]], ∀ y : Fin (r+1) → E,
      value ((diagonal i r).mkQ y) a = vertices f y := by
  let := projective_quotient p h r
  obtain ⟨a, ha, _⟩ := TangentNerve.represented (descend hf r) (by
    intro m x hx
    have he (b : Fin m → K) : descend hf r (x b) = vertices f (liftTuple p h r (x b)) := by
      rw [← descend_mk hf, liftTuple_spec]
    simp only [he]
    exact poly_vertices hf _ (hx.map (liftTuple p h r)))
  refine ⟨a, fun y => (ha _).trans (descend_mk _ _), fun b hb => value_ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective z
  rw [hb, ha, descend_mk]

end OnQuotient


section Expansion

private theorem family_tuple {m d : ℕ} (y : (Fin m → K) → Fin d → E)
    (h : ∀ j, Family (fun a => y a j)) : Family y := by
  classical
  have hs (s : Finset (Fin d)) : Family (fun a => ∑ j ∈ s, Pi.single j (y a j)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fun _ => scalarConst _
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((h j).map (LinearMap.single K (fun _ : Fin d => E) j)).add ih
  have he : (fun a => ∑ j, Pi.single j (y a j)) = y := by
    funext a j
    simp [Finset.sum_apply, Pi.single_apply]
  exact he ▸ hs Finset.univ

private theorem family_path {m : ℕ} {b : (Fin m → K) → E} (hb : Family b)
    {x : (Fin m → K) → Fin r → E} (hx : ∀ j, Family (fun a => x a j)) :
    Family (fun a => path (b a) (x a)) := by
  apply family_tuple
  intro j
  induction j using Fin.induction with
  | zero => simpa only [path_zero] using hb
  | succ j ih =>
    simp only [path_step]
    exact ih.add (hx j)

/-- The usual normalization condition in the coordinate algebra. -/
@[expose] def Normalized (i : T →ₗ[K] E) (r : ℕ) (a : O[Q[i,r]]) : Prop :=
  ∀ (y : Fin (r+1) → E) (j : Fin r), y j.succ = y j.castSucc →
    value ((diagonal i r).mkQ y) a = 0

/-- Expand a function on the quotient at an initial vertex and successive increments. -/
def expand (i : T →ₗ[K] E) (r : ℕ) (a : O[Q[i,r]]) (b : E) (xs : List E) : K :=
  if h : xs.length = r then
    value ((diagonal i r).mkQ (path b (xs.get ∘ Fin.cast h.symm))) a
  else 0

theorem expand_ofFn (a : O[Q[i,r]]) (b : E) (x : Fin r → E) :
    expand i r a b (List.ofFn x) = value ((diagonal i r).mkQ (path b x)) a := by
  rw [expand, dite_eq_left (List.length_ofFn (f := x))]
  have he : (List.ofFn x).get ∘ Fin.cast (List.length_ofFn (f := x)).symm = x := by
    funext j
    simp
  rw [he]

theorem vertices_expand (a : O[Q[i,r]]) (y : Fin (r+1) → E) :
    vertices (expand i r a) y = value ((diagonal i r).mkQ y) a := by
  rw [vertices, expand_ofFn, path_diff]

theorem expand_cochain {a : O[Q[i,r]]} (ha : Normalized i r a) :
    Cochain i r (expand i r a) where
  degree b xs h := by rw [expand, dite_eq_right (by omega)]
  normal b xs hz := by
    by_cases h : xs.length = r
    · subst r
      have he := expand_ofFn (i := i) a b xs.get
      rw [List.ofFn_get] at he
      rw [he]
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hz
      exact ha _ j (by rw [path_step, hj, add_zero])
    · rw [expand, dite_eq_right h]
  invariant t b xs := by
    rw [expand, expand]
    split
    next h =>
      have he : (diagonal i r).mkQ (path (b + i t) (xs.get ∘ Fin.cast h.symm)) =
          (diagonal i r).mkQ (path b (xs.get ∘ Fin.cast h.symm)) := by
        rw [quotient_eq, diff_path, diff_path, path_zero, path_zero]
        exact ⟨rfl, t, rfl⟩
      rw [he]
    next => rfl
  poly := by
    intro m b hb l hl
    by_cases h : l.length = r
    · subst r
      let x := fun (t : Fin m → K) j => l.get j t
      have hx : ∀ j, Family (fun t => x t j) := fun j => hl _ (List.get_mem l j)
      have he (t : Fin m → K) : l.map (· t) = List.ofFn (x t) := by
        simpa only [Function.comp_def, List.ofFn_get] using
          (List.map_ofFn (f := l.get) (g := fun z => z t))
      simp only [he, expand_ofFn]
      exact value_family ((family_path (x := x) hb hx).map (diagonal i l.length).mkQ) a
    · have hz (t : Fin m → K) : (l.map (· t)).length ≠ r := by rwa [List.length_map]
      simp only [expand, dite_eq_right (hz _)]
      exact scalarConst _

/-- Every normalized polynomial function gives a cochain and every cochain
comes from exactly one such function. -/
theorem expand_unique [Algebra ℚ K] [Module.Finite K E] [Module.Projective K E]
    (p : E →ₗ[K] T) (h : p.comp i = LinearMap.id) (hf : Cochain i r f) :
    ∃! a : O[Q[i,r]], Normalized i r a ∧ expand i r a = f := by
  obtain ⟨a, ha, hu⟩ := hf.represented p h r
  have hn : Normalized i r a := fun y j e => (ha y).trans (vertices_repeat hf y j e)
  refine ⟨a, ⟨hn, cochain_ext (expand_cochain hn) hf (fun y => ?_)⟩, ?_⟩
  · rw [vertices_expand, ha]
  · rintro a' ⟨_, he⟩
    exact hu a' fun y => by rw [← he, vertices_expand]

/-- Expansion as a linear map, extended by zero outside its arity. -/
@[expose] def expansion (i : T →ₗ[K] E) (r : ℕ) : O[Q[i,r]] →ₗ[K] (E → List E → K) where
  toFun := expand i r
  map_add' a b := by
    funext z l
    simp only [Pi.add_apply, expand]
    split <;> simp
  map_smul' c a := by
    funext z l
    simp only [Pi.smul_apply, RingHom.id_apply, expand]
    split <;> simp

theorem expansion_apply (a : O[Q[i,r]]) : expansion i r a = expand i r a := by rfl

end Expansion

end Masullo.ADII.Hab.TangentNerve
