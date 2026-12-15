module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TangentNerve.Coordinates

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2960–3038).
Complete, Theorem I.3.1.3.1, p. 77 (1:thm:hab-rat, lines 5680–5730).

On the normal model, the initial vertex and all ambient increments are
independent polynomial coordinates over the degree-zero ring. This gives
an algebra comparison with the translation chart of PowerDescent.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TangentNerve

open MvPolynomial

variable {K : Type*} [CommRing K]
variable {T E : Type*} [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
local notation "O[" M "]" => SymmetricAlgebra K (Module.Dual K (M))

section PolynomialExtension

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (e : E ≃ₗ[K] T × (σ → K))
local notation "P" => MvPolynomial σ O[T]

private def initial : E →ₗ[K] T := (LinearMap.fst _ _ _).comp e.toLinearMap

private def param (j : σ) : Module.Dual K E :=
  (LinearMap.proj j).comp ((LinearMap.snd _ _ _).comp e.toLinearMap)

private def base : O[T] →ₐ[K] O[E] :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι K _).comp (initial e).dualMap)

private def fromPoly : P →ₐ[K] O[E] :=
  aevalTower (base e) (fun j => SymmetricAlgebra.ι K _ (param e j))

private def incl : T →ₗ[K] E := e.symm.toLinearMap.comp (LinearMap.inl _ _ _)

private def dir (j : σ) : E := e.symm (0, Pi.basisFun K σ j)

private def linPart : Module.Dual K E →ₗ[K] P :=
  ((IsScalarTower.toAlgHom K O[T] P).toLinearMap.comp
    ((SymmetricAlgebra.ι K _).comp (incl e).dualMap)) +
  ∑ j : σ, (Module.Dual.eval K E (dir e j)).smulRight (X j)

private def toPoly : O[E] →ₐ[K] P := SymmetricAlgebra.lift (linPart e)

private theorem toPoly_ι (l : Module.Dual K E) :
    toPoly e (SymmetricAlgebra.ι K _ l) =
      C (SymmetricAlgebra.ι K _ (l.comp (incl e))) + ∑ j, l (dir e j) • (X j : P) := by
  rw [toPoly, SymmetricAlgebra.lift_ι_apply, linPart, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

private theorem linear_decomp (l : Module.Dual K E) :
    (l.comp (incl e)).comp (initial e) + ∑ j, l (dir e j) • param e j = l := by
  apply LinearMap.ext
  intro x
  have hx : incl e (initial e x) + ∑ j, param e j x • dir e j = x := by
    apply e.injective
    simp only [incl, initial, param, dir, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply,
      map_add, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    have h := (Pi.basisFun K σ).sum_repr (e x).2
    simp only [Pi.basisFun_repr] at h
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using h
  have h := congrArg l hx
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)).trans h

private theorem right_inverse (p : O[E]) : fromPoly e (toPoly e p) = p := by
  suffices (fromPoly e).comp (toPoly e) = AlgHom.id K O[E] from DFunLike.congr_fun this p
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change fromPoly e (toPoly e (SymmetricAlgebra.ι K _ l)) = SymmetricAlgebra.ι K _ l
  rw [toPoly_ι, fromPoly]
  simp only [map_add, aevalTower_C, map_sum, map_smul, aevalTower_X, base,
    SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  rw [show (initial e).dualMap (l.comp (incl e)) = (l.comp (incl e)).comp (initial e) from rfl]
  simpa only [map_add, map_sum, map_smul] using
    congrArg (SymmetricAlgebra.ι K (Module.Dual K E)) (linear_decomp e l)

private theorem left_base (p : O[T]) : toPoly e (base e p) = C p := by
  suffices (toPoly e).comp (base e) = IsScalarTower.toAlgHom K O[T] P from DFunLike.congr_fun this p
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change toPoly e (base e (SymmetricAlgebra.ι K _ l)) = C (SymmetricAlgebra.ι K _ l)
  have hz (j : σ) : initial e (dir e j) = 0 := by simp [initial, dir]
  have hi : (l.comp (initial e)).comp (incl e) = l := by
    apply LinearMap.ext
    intro x
    simp [incl, initial]
  rw [base, SymmetricAlgebra.lift_ι_apply]
  change toPoly e (SymmetricAlgebra.ι K _ (l.comp (initial e))) = _
  rw [toPoly_ι, hi]
  simp only [LinearMap.comp_apply, hz, map_zero, zero_smul, Finset.sum_const_zero, add_zero]

private theorem left_var (j : σ) :
    toPoly e (SymmetricAlgebra.ι K _ (param e j)) = X j := by
  have hz : (param e j).comp (incl e) = 0 := by
    apply LinearMap.ext
    intro x
    simp [incl, param]
  rw [toPoly_ι, hz, map_zero, map_zero, zero_add]
  have h (k : σ) : param e j (dir e k) = if j = k then 1 else 0 := by
    simp [param, dir, Pi.basisFun_apply, Pi.single_apply]
  simp [h, ite_smul]

private theorem left_inverse (p : P) : toPoly e (fromPoly e p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [fromPoly, aevalTower_C, left_base]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a j ha => rw [map_mul, map_mul, ha, fromPoly, aevalTower_X, left_var]

end PolynomialExtension


section Ambient

variable {d : ℕ}
local notation "V" => (Fin d → K)
variable (i : T →ₗ[K] (Fin d → K))
local notation "N[" r "]" => ((Fin ((r)+1) → V) ⧸ diagonal i (r))

private def tuples (r : ℕ) : N[r] →ₗ[K] N[0] × (Fin r × Fin d → K) :=
  (select i (fun _ : Fin (0+1) => (0 : Fin (r+1)))).prod
    (LinearMap.pi (fun j : Fin r × Fin d => (LinearMap.proj j.2).comp (difference i j.1)))

private theorem tuples_mk (r : ℕ) (y : Fin (r+1) → V) :
    tuples i r ((diagonal i r).mkQ y) =
      ((diagonal i 0).mkQ (fun _ => y 0), fun j => diff y j.1 j.2) := by
  apply Prod.ext
  · exact select_mk _ _
  · funext j
    exact congrFun (difference_mk (i := i) j.1 y) j.2

/-- Initial orbit and arbitrary successive ambient increments, without a splitting. -/
def tupleEquiv (r : ℕ) : N[r] ≃ₗ[K] N[0] × (Fin r × Fin d → K) :=
  LinearEquiv.ofBijective (tuples i r) (by
    constructor
    · intro a b e
      obtain ⟨y, rfl⟩ := (diagonal i r).mkQ_surjective a
      obtain ⟨z, rfl⟩ := (diagonal i r).mkQ_surjective b
      rw [tuples_mk, tuples_mk, Prod.mk.injEq, quotient_eq] at e
      exact (quotient_eq i y z).mpr ⟨funext fun j => funext fun k => congrFun e.2 (j,k), e.1.2⟩
    · rintro ⟨a, x⟩
      obtain ⟨y, rfl⟩ := (diagonal i 0).mkQ_surjective a
      refine ⟨(diagonal i r).mkQ (path (y 0) (fun j k => x (j,k))), ?_⟩
      rw [tuples_mk, diff_path, path_zero]
      have he : (fun _ : Fin (0+1) => y 0) = y :=
        funext fun j => congrArg y (by omega)
      rw [he])

theorem tupleEquiv_mk (r : ℕ) (y : Fin (r+1) → V) :
    tupleEquiv i r ((diagonal i r).mkQ y) =
      ((diagonal i 0).mkQ (fun _ => y 0), fun j => diff y j.1 j.2) :=
  tuples_mk i r y

/-- The coordinate algebra is polynomial in the translation variables over degree zero. -/
def translationEquiv (r : ℕ) :
    MvPolynomial (Fin r × Fin d) O[N[0]] ≃ₐ[K] O[N[r]] :=
  AlgEquiv.ofAlgHom (fromPoly (tupleEquiv i r)) (toPoly (tupleEquiv i r))
    (AlgHom.ext (right_inverse _)) (AlgHom.ext (left_inverse _))

theorem translationEquiv_C (r : ℕ) (c : O[N[0]]) :
    translationEquiv i r (C c) = reindex i (fun _ => (0 : Fin (r+1))) c := by
  change fromPoly (tupleEquiv i r) (C c) = _
  rw [fromPoly, aevalTower_C]
  rfl

theorem translationEquiv_X {r : ℕ} (j : Fin r × Fin d) :
    translationEquiv i r (X j) = coordinate i j.1 (LinearMap.proj j.2) := by
  change fromPoly (tupleEquiv i r) (X j) = _
  rw [fromPoly, aevalTower_X]
  rfl

end Ambient

end Masullo.ADII.Hab.TangentNerve
