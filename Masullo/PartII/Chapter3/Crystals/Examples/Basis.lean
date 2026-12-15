module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Nilpotent.Basic

/-! Lifting and comparing frames of finite projective modules. -/
noncomputable section
namespace Masullo.ADIV.Torus
open CategoryTheory Module
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B]

section
variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private theorem onto [Module.Finite A N] {I : Ideal A} (h : I ≤ Ring.jacobson A)
    (l : M →ₗ[A] N) (hl : ∀ y, ∃ x, y - l x ∈ I • (⊤ : Submodule A N)) :
    Function.Surjective l := by
  apply l.surjective_of_surjective_comp_mkQ I h
  intro z
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x,hx⟩ := hl y
  refine ⟨x, Eq.symm ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- Uniqueness of the two coefficients of a vector in a frame. -/
public theorem two_eq (b : Basis (Fin 2) A M) {a d c e : A}
    (h : a • b 0 + d • b 1 = c • b 0 + e • b 1) : a = c ∧ d = e := by
  have he := congrArg b.repr h
  simp only [map_add, map_smul, Basis.repr_self] at he
  constructor
  · simpa using DFunLike.congr_fun he 0
  · simpa using DFunLike.congr_fun he 1

private theorem lift_aux [Module.Finite A M] [Projective A M]
    {P : Type} [AddCommGroup P] [Module B P] {φ : A →+* B} (hs : Function.Surjective φ)
    (hI : RingHom.ker φ ≤ Ring.jacobson A) (f : M →ₛₗ[φ] P) (hf : Function.Surjective f)
    (hk : ∀ v, f v = 0 → v ∈ RingHom.ker φ • (⊤ : Submodule A M)) (b : Basis (Fin 2) B P) :
    ∃ a : Basis (Fin 2) A M, ∀ i, f (a i) = b i := by
  obtain ⟨x,hx⟩ := hf (b 0)
  obtain ⟨y,hy⟩ := hf (b 1)
  let l : A × A →ₗ[A] M := (LinearMap.fst A A A).smulRight x + (LinearMap.snd A A A).smulRight y
  have hl (u : A × A) : f (l u) = φ u.1 • b 0 + φ u.2 • b 1 := by
    change f (u.1 • x + u.2 • y) = _
    rw [map_add, map_smulₛₗ, map_smulₛₗ, hx, hy]
  have hsur : Function.Surjective l := by
    refine onto hI l fun v => ?_
    obtain ⟨a,ha⟩ := hs (b.repr (f v) 0)
    obtain ⟨d,hd⟩ := hs (b.repr (f v) 1)
    refine ⟨(a,d), hk _ ?_⟩
    rw [map_sub, hl, ha, hd, sub_eq_zero]
    simpa only [Fin.sum_univ_two] using (b.sum_repr (f v)).symm
  obtain ⟨s,hs'⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have he (m : M) : l (s m) = m := LinearMap.congr_fun hs' m
  have hs : Function.Surjective s := by
    refine onto hI s fun u => ⟨l u, ?_⟩
    obtain ⟨ha,hd⟩ := two_eq b ((hl (u - s (l u))).symm.trans (by
      rw [map_sub, he, sub_self, map_zero, zero_smul, zero_smul, add_zero]) :
      _ = (0 : B) • b 0 + (0 : B) • b 1)
    let v := u - s (l u)
    have hv : v = v.1 • ((1,0) : A × A) + v.2 • ((0,1) : A × A) := by
      ext <;> simp
    change v ∈ RingHom.ker φ • (⊤ : Submodule A (A × A))
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem_smul (show v.1 ∈ RingHom.ker φ from ha) Submodule.mem_top)
      (Submodule.smul_mem_smul (show v.2 ∈ RingHom.ker φ from hd) Submodule.mem_top)
  let e := LinearEquiv.ofBijective l ⟨by
    intro u v huv
    obtain ⟨p,rfl⟩ := hs u
    obtain ⟨q,rfl⟩ := hs v
    rw [he, he] at huv
    rw [huv], hsur⟩
  refine ⟨(Basis.finTwoProd A).map e, fun i => ?_⟩
  rw [Basis.map_apply]
  change f (l _) = _
  rw [hl]
  fin_cases i <;> simp

end

section
variable {M : ModuleCat.{0} A} {P : ModuleCat.{0} B} (φ : A →+* B)
    (e : (ModuleCat.extendScalars φ).obj M ≅ P)

/-- Restriction obtained from an isomorphism after scalar extension. -/
@[expose] public def restrict : M →ₛₗ[φ] P :=
  let g := ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv M P) e.hom
  { toFun := g
    map_add' := g.hom.map_add
    map_smul' := g.hom.map_smul }

/-- Transport of a basis along scalar extension. -/
public theorem pushBasis (b : Basis (Fin 2) A M) :
    ∃ a : Basis (Fin 2) B P, ∀ i, a i = restrict φ e (b i) := by
  let := φ.toAlgebra
  let h : B ⊗[A] M ≃ₗ[B] P := e.toLinearEquiv
  refine ⟨(b.baseChange B).map h, fun i => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply]
  rfl

/-- Paper: Complete Example II.3.4.2.4, p. 185. A frame lifts through a surjection
with nil kernel when the module upstairs is finite projective. -/
public theorem liftBasis [Module.Finite A M] [Projective A M]
    (hs : Function.Surjective φ) (hn : ∀ x ∈ RingHom.ker φ, IsNilpotent x) (b : Basis (Fin 2) B P) :
    ∃ a : Basis (Fin 2) A M, ∀ i, restrict φ e (a i) = b i := by
  have hI : RingHom.ker φ ≤ Ring.jacobson A := fun x hx =>
    Ring.mem_jacobson_iff.mpr fun y => by
      rw [add_comm]
      exact (hn _ ((RingHom.ker φ).mul_mem_right y hx)).isUnit_one_add
  let := φ.toAlgebra
  let I := RingHom.ker φ
  let d := RingHom.quotientKerEquivOfSurjective hs
  let d' : (A ⧸ I) ≃ₐ[A] B :=
    { __ := d
      map_smul' := fun x y => (d.map_mul (Ideal.Quotient.mk I x) y).trans
        (congrArg (· * d y) (RingHom.quotientKerEquivOfSurjective_apply_mk hs x)) }
  let a : B ⊗[A] M ≃ₗ[B] P := e.toLinearEquiv
  let c := (d'.toLinearEquiv.rTensor M).toAddEquiv.trans a.toAddEquiv
  let i := TensorProduct.mk A (A ⧸ I) M 1
  have hc (v : M) : c (i v) = restrict φ e v := by
    change a ((d'.toLinearEquiv.rTensor M) ((1 : A ⧸ I) ⊗ₜ[A] v)) = _
    rw [LinearEquiv.rTensor_tmul]
    exact congrArg (fun w => a (w ⊗ₜ[A] v)) d'.map_one
  refine lift_aux hs hI _ ?_ ?_ b
  · have hi : Function.Surjective i := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add u v hu hv =>
        obtain ⟨x, rfl⟩ := hu
        obtain ⟨y, rfl⟩ := hv
        exact ⟨x+y, i.map_add _ _⟩
      | tmul y v =>
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨t • v, ?_⟩
        change (1 : A ⧸ I) ⊗ₜ[A] (t • v) = _
        rw [← TensorProduct.smul_tmul]
        exact congrArg (· ⊗ₜ[A] v) (by rw [Algebra.smul_def, mul_one]; rfl)
    intro y
    obtain ⟨v, hv⟩ := hi (c.symm y)
    exact ⟨v, (hc v).symm.trans ((congrArg c hv).trans (c.apply_symm_apply y))⟩
  · intro v hv
    rw [← hc, map_eq_zero_iff c c.injective] at hv
    have hi : i.ker = I • ⊤ := LinearMap.ker_tensorProductMk _
    exact hi.le (LinearMap.mem_ker.mpr hv)

end

end Masullo.ADIV.Torus
