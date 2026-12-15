module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Projective

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Separation of base-changed exterior powers by the minors of finite
families of linear forms, without freeness or flatness of the base change. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open scoped TensorProduct

universe u

variable {k R S M : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [AddCommGroup M] [Module R M]

section Reconstruction

variable {P I : Type u} [AddCommGroup P] [Module k P] [Module R P] [IsScalarTower k R P]
    [Fintype I]

private theorem reconstruct (l : I → P →ₗ[R] R) (b : I → P)
    (hs : ∀ v : P, ∑ i, l i v • b i = v)
    (a : S) (x : S ⊗[k] P)
    (hx : ∀ i, ∃ z, (((l i).restrictScalars k).baseChange S) x = a • z) :
    ∃ z, x = a • z := by
  let c (i : I) := ((l i).restrictScalars k).baseChange S
  let d (i : I) := ((LinearMap.toSpanSingleton R P (b i)).restrictScalars k).baseChange S
  have he (u : S ⊗[k] P) : ∑ i, d i (c i u) = u := by
    induction u using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, Finset.sum_add_distrib, hv, hw]
    | tmul s v =>
      simp only [d, c, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, ← TensorProduct.tmul_sum, hs]
  choose t ht using hx
  refine ⟨∑ i, d i (t i), (he x).symm.trans ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, ← ht]

end Reconstruction

/-- A coefficient of the map on exterior powers is a minor of the
matrix of the given family of linear forms. -/
theorem minor_apply {L : Type u} [LinearOrder L] [Fintype L]
    (n : ℕ) (g : M →ₗ[R] (L → R)) (s : Set.powersetCard L n) (v : Fin n → M) :
    (((Pi.basisFun R L).exteriorPower n).coord s).comp (exteriorPower.map n g)
        (exteriorPower.ιMulti R n v) =
      (Matrix.of (fun i j => g (v i) (Set.powersetCard.ofFinEmbEquiv.symm s j))).det := by
  rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, Module.Basis.coord_apply,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Function.comp_apply, Module.Basis.coord_apply, Pi.basisFun_repr]

/-- A finite projective module is a summand of a finite free module.
After exterior power and scalar extension it is therefore enough to
test divisibility on the minors of families of linear forms. -/
theorem exterior_test [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) [Module k (⋀[R]^n M)] [IsScalarTower k R (⋀[R]^n M)]
    (a : S) (x : S ⊗[k] (⋀[R]^n M))
    (hx : ∀ {L : Type u} [LinearOrder L] [Fintype L] (g : M →ₗ[R] (L → R))
      (s : Set.powersetCard L n), ∃ z,
        ((((Pi.basisFun R L).exteriorPower n).coord s).comp
          (exteriorPower.map n g) |>.restrictScalars k |>.baseChange S) x = a • z) :
    ∃ z, x = a • z := by
  obtain ⟨m,f₀,g₀,_,_,hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let L := ULift.{u} (Fin m)
  let e : (Fin m → R) ≃ₗ[R] (L → R) := LinearEquiv.funCongrLeft R R Equiv.ulift
  let f := f₀.comp e.symm.toLinearMap
  let g := e.toLinearMap.comp g₀
  have hg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change f₀ (e.symm (e (g₀ v))) = v
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, hfg, LinearMap.id_apply]
  let b := (Pi.basisFun R L).exteriorPower n
  let F := exteriorPower.map n f
  let D := exteriorPower.map n g
  refine reconstruct (fun s => (b.coord s).comp D) (fun s => F (b s)) ?_ a x (hx g)
  intro v
  have hs := congrArg F (b.sum_repr (D v))
  rw [map_sum] at hs
  simp only [map_smul] at hs
  have hf : F (D v) = v := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hg, exteriorPower.map_id]
    rfl
  exact hs.trans hf

end Masullo.ADIV.PrimeComparison.HodgeTateCup
