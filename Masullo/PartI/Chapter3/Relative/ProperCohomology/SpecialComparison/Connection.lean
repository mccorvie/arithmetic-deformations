module

public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.DerivationLimit
import Masullo.PartI.Chapter1.TaylorModel.DeRham.CurvatureContinuous_Imports

/-! Relative extension of the coefficient differential for Complete
I.3.5.5.1, pp. 107–108. This adapts ADII Sec7f_Connection, Sec7f_Curvature
and Sec7f_CurvatureContinuous. The connection and exterior powers now use a
general coefficient ring S. Additive maps stay bundled as ℤ-linear maps
until scalar linearity is used. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open scoped TensorProduct
open KaehlerDifferential
open Crystalline (leftWedge)
open exteriorPower (ιMulti)
open CategoryTheory

/-- Paper: ADII Proposition 7.2.2, p. 15. The input for the vertical differential is a
connection over `S` for the action of the distinguished ring `A` on `M`. -/
structure Connection (S A M : Type) [CommRing S] [CommRing A] [Algebra S A] [AddCommGroup M] [Module A M] where
  /-- The coefficient derivative, with the module factor first. -/
  toLinearMap : M →ₗ[ℤ] M ⊗[A] Ω[A⁄S]
  /-- Moving a scalar out of the coefficient produces its ordinary differential. -/
  leibniz : ∀ (a : A) (x : M),
    toLinearMap (a • x) = a • toLinearMap x + x ⊗ₜ[A] D S A a

variable {S : Type} [CommRing S]
namespace Connection

variable {A M : Type} [CommRing A] [Algebra S A] [AddCommGroup M] [Module A M]

local notation "Ω^[" R "," q "]" => (⋀[R]^q (Ω[R⁄S]))

open Stacks.DeRham.DifferentialDescent in
/-- Paper: ADII Proposition 7.2.2, p. 15. Extend the connection using the ordinary de Rham
differential. The balanced lift uses the identity quotient of Kähler differentials. -/
def d (c : Connection S A M) (q : ℕ) :
    M ⊗[A] Ω^[A,q] →ₗ[ℤ] M ⊗[A] Ω^[A,q+1] :=
  (Crystalline.connectionFormAddMap (LinearMap.id (R := A) (M := Ω[A⁄S]))
    (sourceDeRham S A).d Function.surjective_id (sourceDeRham S A).gen
    ⟨c.toLinearMap.toAddMonoidHom, c.leibniz⟩ q).toIntLinearMap

/-- The differential sends `x ⊗ ω` to `∇ x ∧ ω + x ⊗ dω`. The one-form coming
from the coefficient is wedged on the left of `ω`. -/
theorem d_tmul (c : Connection S A M) (q : ℕ) (x : M) (ω : Ω^[A,q]) :
    c.d q (x ⊗ₜ[A] ω) = TensorProduct.map LinearMap.id ((leftWedge q).flip ω)
      (c.toLinearMap x) + x ⊗ₜ[A] deRhamDifferential (A := S) q ω := by
  rfl

/-- The same Leibniz rule holds in every degree. Scalars can be moved
to the coefficient before differentiating a simple tensor. -/
theorem d_smul (c : Connection S A M) (q : ℕ) (a : A) (z : M ⊗[A] Ω^[A,q]) :
    c.d q (a • z) = a • c.d q z + TensorProduct.map LinearMap.id (leftWedge q (D S A a)) z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [smul_add, map_add, hu, hv, map_add, map_add, smul_add, add_add_add_comm]
  | tmul x ω =>
    rw [TensorProduct.smul_tmul', d_tmul, c.leibniz, map_add, map_smul, TensorProduct.map_tmul,
      LinearMap.flip_apply, LinearMap.id_apply, d_tmul, smul_add, TensorProduct.smul_tmul',
      TensorProduct.map_tmul, LinearMap.id_apply, add_right_comm]

section Generators

private theorem tensor_ext_of_span {V P I : Type} [AddCommGroup V] [Module A V]
    [AddCommGroup P] {s : I → V} (hs : Submodule.span A (Set.range s) = ⊤)
    {f g : M ⊗[A] V →ₗ[ℤ] P} (h : ∀ x i, f (x ⊗ₜ[A] s i) = g (x ⊗ₜ[A] s i)) :
    f = g := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul x v =>
    have hv : v ∈ Submodule.span A (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction generalizing x with
    | mem _ hi =>
      obtain ⟨i, rfl⟩ := hi
      apply h
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add u v _ _ hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | smul a v _ hv => rw [← TensorProduct.smul_tmul, hv]

/-- To compare additive maps out of the degree-`q` term, it suffices to compare
them on tensors with wedges of exact differentials. Scalars go into `M`. -/
theorem ext_ιMulti_D {P : Type} [AddCommGroup P] {q : ℕ}
    {f g : M ⊗[A] Ω^[A,q] →ₗ[ℤ] P}
    (h : ∀ (x : M) (a : Fin q → A),
      f (x ⊗ₜ[A] ιMulti A q (fun i => D S A (a i))) =
      g (x ⊗ₜ[A] ιMulti A q (fun i => D S A (a i)))) : f = g :=
  tensor_ext_of_span (Crystalline.span_range_ιMulti_eq_top (D S A)
    (span_range_derivation S A) q) h

private theorem closed_ιMulti_D (q : ℕ) (a : Fin q → A) :
    deRhamDifferential (A := S) q (ιMulti A q (fun i => D S A (a i))) = 0 := by
  have h := deRhamDifferential_smul_ιMulti_D (A := S) (B := A) q (Fin.cons 1 a)
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul] at h
  rw [h]
  exact (ιMulti A (q+1)).map_coord_zero (i := 0) (by
    rw [Fin.cons_zero, Derivation.map_one_eq_zero])

/-- On a wedge of exact differentials only the coefficient is differentiated. -/
theorem d_tmul_ιMulti_D (c : Connection S A M) (q : ℕ) (x : M) (a : Fin q → A) :
    c.d q (x ⊗ₜ[A] ιMulti A q (fun i => D S A (a i))) =
      TensorProduct.map LinearMap.id ((leftWedge q).flip
        (ιMulti A q fun i => D S A (a i))) (c.toLinearMap x) := by
  rw [d_tmul, closed_ιMulti_D, TensorProduct.tmul_zero, add_zero]

/-- For a scalar times a wedge of exact forms, the second term is the wedge
obtained by inserting the differential of that scalar at the front. -/
theorem d_tmul_smul_ιMulti_D (c : Connection S A M) (q : ℕ) (x : M) (a : Fin (q+1) → A) :
    c.d q (x ⊗ₜ[A] (a 0 • ιMulti A q fun i => D S A (a i.succ))) =
      a 0 • c.d q (x ⊗ₜ[A] ιMulti A q fun i => D S A (a i.succ)) +
        x ⊗ₜ[A] ιMulti A (q+1) (fun i => D S A (a i)) := by
  rw [d_tmul, deRhamDifferential_smul_ιMulti_D q a, map_smul, TensorProduct.map_smul_right,
    LinearMap.smul_apply, d_tmul_ιMulti_D]

end Generators

section Curvature

open exteriorPower (oneEquiv unitDegZero degCongr wedgeMul)

/-- Under the standard identifications in degrees zero and one, the extension
recovers the given connection. -/
theorem d_zero_tmul (c : Connection S A M) (x : M) :
    c.d 0 (x ⊗ₜ[A] unitDegZero A Ω[A⁄S]) =
      TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄S]).symm.toLinearMap (c.toLinearMap x) := by
  have h : unitDegZero A Ω[A⁄S] = ιMulti A 0 (fun i => D S A (Fin.elim0 i)) :=
    congrArg (ιMulti A 0) (Subsingleton.elim _ _)
  rw [h, d_tmul_ιMulti_D]
  have hw : (leftWedge 0).flip (ιMulti A 0 fun i => D S A (Fin.elim0 i)) =
      (oneEquiv A Ω[A⁄S]).symm.toLinearMap := by
    refine LinearMap.ext fun η => (oneEquiv A Ω[A⁄S]).injective ?_
    rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti, exteriorPower.oneEquiv_ιMulti,
      Fin.cons_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [hw]

private theorem wedge_swap (η : Ω[A⁄S]) (z : M ⊗[A] Ω[A⁄S]) :
    TensorProduct.map LinearMap.id (leftWedge 1 η)
        (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄S]).symm.toLinearMap z) +
      TensorProduct.map LinearMap.id ((leftWedge 1).flip (ιMulti A 1 fun _ => η)) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add, map_add, map_add, add_add_add_comm, hu, hv, add_zero]
  | tmul x ξ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
      LinearEquiv.coe_toLinearMap, exteriorPower.oneEquiv_symm_apply]
    rw [← TensorProduct.tmul_add]
    suffices h : leftWedge 1 η (ιMulti A 1 fun _ => ξ) +
        leftWedge 1 ξ (ιMulti A 1 fun _ => η) = 0 by rw [h, TensorProduct.tmul_zero]
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_zero, Crystalline.leftWedge_coe,
      Crystalline.leftWedge_coe, Crystalline.coe_ιMulti_one, Crystalline.coe_ιMulti_one,
      ExteriorAlgebra.ι_add_mul_swap]

/-- Curvature is the composite of the original connection and its extension to
one-forms. The two terms involving the differential of a scalar cancel, so this
composite is already linear over the distinguished ring. -/
def curvature (c : Connection S A M) : M →ₗ[A] M ⊗[A] Ω^[A,2] where
  toFun x := c.d 1 (TensorProduct.map LinearMap.id
    (oneEquiv A Ω[A⁄S]).symm.toLinearMap (c.toLinearMap x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    rw [RingHom.id_apply, c.leibniz, map_add,
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower.oneEquiv_symm_apply, map_add, d_smul, d_tmul_ιMulti_D c 1 x (fun _ => a),
      add_assoc, wedge_swap, add_zero]

theorem curvature_apply (c : Connection S A M) (x : M) :
    c.curvature x = c.d 1 (TensorProduct.map LinearMap.id
      (oneEquiv A Ω[A⁄S]).symm.toLinearMap (c.toLinearMap x)) := by rfl

/-- Flatness asks only for vanishing curvature on coefficients. -/
@[expose] def IsFlat (c : Connection S A M) : Prop := c.curvature = 0

/-- The pointwise test for flatness uses only the given connection and the
degree-one differential, with no quantification over higher degrees. -/
theorem isFlat_iff_forall (c : Connection S A M) :
    c.IsFlat ↔ ∀ x, c.d 1 (TensorProduct.map LinearMap.id
      (oneEquiv A Ω[A⁄S]).symm.toLinearMap (c.toLinearMap x)) = 0 := by
  simp only [IsFlat, LinearMap.ext_iff, curvature_apply, LinearMap.zero_apply]

/-- To check flatness it suffices to check curvature on an `A`-spanning set
of coefficients. -/
theorem isFlat_of_span (c : Connection S A M) {s : Set M} (hs : Submodule.span A s = ⊤)
    (h : ∀ x ∈ s, c.curvature x = 0) : c.IsFlat :=
  LinearMap.ext_on hs (fun x hx => h x hx)

/-- Equivalently, the first two differentials compose to zero. -/
theorem isFlat_iff (c : Connection S A M) : c.IsFlat ↔ c.d 1 ∘ₗ c.d 0 = 0 := by
  have h (x : M) (a : Fin 0 → A) :
      (c.d 1 ∘ₗ c.d 0) (x ⊗ₜ[A] ιMulti A 0 (fun i => D S A (a i))) = c.curvature x := by
    have he : ιMulti A 0 (fun i => D S A (a i)) = unitDegZero A Ω[A⁄S] :=
      congrArg (ιMulti A 0) (Subsingleton.elim _ _)
    rw [he, LinearMap.comp_apply, d_zero_tmul, curvature_apply]
  constructor
  · intro hc
    refine ext_ιMulti_D fun x a => ?_
    rw [h, show c.curvature = 0 from hc, LinearMap.zero_apply, LinearMap.zero_apply]
  · intro hc
    refine LinearMap.ext fun x => ?_
    rw [← h x Fin.elim0, hc, LinearMap.zero_apply, LinearMap.zero_apply]

private theorem leftWedge_D (q : ℕ) (a : Fin q → A) (b : A) :
    leftWedge q (D S A b) (ιMulti A q fun i => D S A (a i)) =
      ιMulti A (q+1) (fun i => D S A ((Fin.cons b a : Fin (q+1) → A) i)) := by
  rw [Crystalline.leftWedge_ιMulti]
  apply congrArg (ιMulti A (q+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Associativity with a fixed right factor, placing two initial one-forms
before the given wedge. -/
private theorem wedge_assoc (q : ℕ) (ω : Ω^[A,q]) (η ξ : Ω[A⁄S]) :
    leftWedge (q+1) η (leftWedge q ξ ω) =
      degCongr (Nat.add_comm 2 q) (wedgeMul 2 q
        (leftWedge 1 η ((oneEquiv A Ω[A⁄S]).symm ξ)) ω) := by
  apply Subtype.ext
  rw [exteriorPower.coe_degCongr, exteriorPower.wedgeMul_apply_coe,
    Crystalline.leftWedge_coe, Crystalline.leftWedge_coe, Crystalline.leftWedge_coe,
    exteriorPower.oneEquiv_symm_apply, Crystalline.coe_ιMulti_one, mul_assoc]

/-- Wedging a two-form on the right by a fixed `q`-form, with the target indexed
as for two successive differentials. -/
def wedgeTwo (q : ℕ) (ω : Ω^[A,q]) : Ω^[A,2] →ₗ[A] Ω^[A,q+2] :=
  (degCongr (Nat.add_comm 2 q)).toLinearMap ∘ₗ (wedgeMul 2 q).flip ω

theorem wedgeTwo_apply (q : ℕ) (ω : Ω^[A,q]) (η : Ω^[A,2]) :
    wedgeTwo q ω η = degCongr (Nat.add_comm 2 q) (wedgeMul 2 q η ω) := by rfl

/-- Wedging on the right by a wedge of exact differentials commutes with
the differential on coefficient-valued one-forms. Check on `x ⊗ db`. -/
private theorem d_wedge_ιMulti_D (c : Connection S A M) (q : ℕ) (a : Fin q → A)
    (z : M ⊗[A] Ω[A⁄S]) :
    let ω := ιMulti A q fun i => D S A (a i)
    c.d (q+1) (TensorProduct.map LinearMap.id ((leftWedge q).flip ω) z) =
      TensorProduct.map LinearMap.id (wedgeTwo q ω)
        (c.d 1 (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄S]).symm.toLinearMap z)) := by
  let ω := ιMulti A q fun i => D S A (a i)
  suffices h : c.d (q+1) ∘ₗ
      (TensorProduct.map LinearMap.id ((leftWedge q).flip ω)).restrictScalars ℤ =
      (TensorProduct.map LinearMap.id (wedgeTwo q ω)).restrictScalars ℤ ∘ₗ
        c.d 1 ∘ₗ (TensorProduct.map LinearMap.id
          (oneEquiv A Ω[A⁄S]).symm.toLinearMap).restrictScalars ℤ from
    LinearMap.congr_fun h z
  refine tensor_ext_of_span (span_range_derivation S A) fun x b => ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, ω]
  rw [leftWedge_D, d_tmul_ιMulti_D, exteriorPower.oneEquiv_symm_apply,
    d_tmul_ιMulti_D c 1 x (fun _ => b)]
  rw [TensorProduct.map_map, LinearMap.id_comp]
  congr 2
  refine LinearMap.ext fun η => ?_
  rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, wedgeTwo_apply,
    ← leftWedge_D, ← exteriorPower.oneEquiv_symm_apply, wedge_assoc]

/-- On generators, the square is curvature wedged with the given form. -/
theorem d_d_tmul_ιMulti_D (c : Connection S A M) (q : ℕ) (x : M) (a : Fin q → A) :
    c.d (q+1) (c.d q (x ⊗ₜ[A] ιMulti A q (fun i => D S A (a i)))) =
      TensorProduct.map LinearMap.id (wedgeTwo q (ιMulti A q fun i => D S A (a i)))
        (c.curvature x) := by
  rw [d_tmul_ιMulti_D, curvature_apply]
  exact d_wedge_ιMulti_D c q a (c.toLinearMap x)

/-- Paper: ADII Proposition 7.2.2, p. 15. Flatness on the coefficients makes the
vertical differential square to zero in every degree. -/
theorem d_comp_d (c : Connection S A M) (hc : c.IsFlat) (q : ℕ) :
    c.d (q+1) ∘ₗ c.d q = 0 := by
  refine ext_ιMulti_D fun x a => ?_
  rw [LinearMap.comp_apply, d_d_tmul_ιMulti_D, show c.curvature = 0 from hc,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Curvature
end Connection

namespace Connection
open Crystalline KaehlerDifferential
open exteriorPower (oneEquiv ιMulti)
open scoped TensorProduct

section Wedge

variable {A C : Type} [CommRing A] [Algebra S A] [CommRing C] [Algebra A C]
local notation "Ω²" => (⋀[A]^2 (Ω[A⁄S]))

/-- Extend the wedge of one-forms to coefficients in `C`. Fixing the second
argument first matches the order of factors in `d_tmul`. -/
private def wedge : C ⊗[A] Ω[A⁄S] →ₗ[C] C ⊗[A] Ω[A⁄S] →ₗ[C] C ⊗[A] Ω² :=
  (LinearMap.liftBaseChange C (LinearMap.baseChangeHom A C _ _ ∘ₗ
    (leftWedge 1).flip ∘ₗ (oneEquiv A Ω[A⁄S]).symm.toLinearMap)).flip

private theorem wedge_tmul (u : C ⊗[A] Ω[A⁄S]) (y : C) (η : Ω[A⁄S]) :
    wedge u (y ⊗ₜ[A] η) =
      y • ((leftWedge 1).flip ((oneEquiv A Ω[A⁄S]).symm η)).baseChange C u :=
  rfl

private theorem wedge_pure (x y : C) (ξ η : Ω[A⁄S]) :
    wedge (x ⊗ₜ[A] ξ) (y ⊗ₜ[A] η) =
      (y * x) ⊗ₜ[A] leftWedge 1 ξ (ιMulti A 1 (fun _ => η)) := by
  rw [wedge_tmul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    LinearMap.flip_apply, exteriorPower.oneEquiv_symm_apply]

private theorem wedge_swap_add (u v : C ⊗[A] Ω[A⁄S]) :
    wedge u v + wedge v u = 0 := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [LinearMap.map_add₂, map_add, add_add_add_comm, ha, hb, add_zero]
  | tmul x ξ =>
    induction v using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, LinearMap.map_add₂, add_add_add_comm, ha, hb, add_zero]
    | tmul y η =>
      rw [wedge_pure, wedge_pure, mul_comm y x, ← TensorProduct.tmul_add]
      suffices h : leftWedge 1 ξ (ιMulti A 1 fun _ => η) +
          leftWedge 1 η (ιMulti A 1 fun _ => ξ) = 0 by rw [h, TensorProduct.tmul_zero]
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_zero, leftWedge_coe, leftWedge_coe,
        coe_ιMulti_one, coe_ιMulti_one, ExteriorAlgebra.ι_add_mul_swap]

private theorem wedge_self (u : C ⊗[A] Ω[A⁄S]) : wedge u u = 0 := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [LinearMap.map_add₂, map_add, map_add, ha, hb, zero_add, add_zero, wedge_swap_add]
  | tmul x ξ =>
    rw [wedge_pure]
    suffices h : leftWedge 1 ξ (ιMulti A 1 fun _ => ξ) = 0 by rw [h, TensorProduct.tmul_zero]
    apply Subtype.ext
    rw [Submodule.coe_zero, leftWedge_coe, coe_ιMulti_one, ExteriorAlgebra.ι_sq_zero]

variable (c : Connection S A C)

/-- The degree-one differential with input written in Kähler differentials. -/
private def dOne : C ⊗[A] Ω[A⁄S] →ₗ[ℤ] C ⊗[A] Ω² :=
  c.d 1 ∘ₗ ((oneEquiv A Ω[A⁄S]).symm.toLinearMap.baseChange C).restrictScalars ℤ

private theorem dOne_tmul (y : C) (η : Ω[A⁄S]) :
    c.dOne (y ⊗ₜ[A] η) =
      ((leftWedge 1).flip ((oneEquiv A Ω[A⁄S]).symm η)).baseChange C (c.toLinearMap y) +
        y ⊗ₜ[A] deRhamDifferential (A := S) 1 ((oneEquiv A Ω[A⁄S]).symm η) :=
  c.d_tmul 1 y _

private theorem curvature_eq_dOne (x : C) :
    c.curvature x = c.dOne (c.toLinearMap x) :=
  c.curvature_apply x

/-- For a derivation on the coefficients the extra term in the Leibniz rule
on one-forms is the wedge with the derivative of the multiplier. -/
private theorem dOne_smul
    (h : ∀ x y : C, c.toLinearMap (x * y) = x • c.toLinearMap y + y • c.toLinearMap x)
    (x : C) (u : C ⊗[A] Ω[A⁄S]) :
    c.dOne (x • u) = x • c.dOne u + wedge (c.toLinearMap x) u := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [smul_add, map_add, ha, hb, map_add, smul_add, map_add, add_add_add_comm]
  | tmul y η =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, dOne_tmul, h, map_add, map_smul, map_smul,
      dOne_tmul, smul_add, TensorProduct.smul_tmul', smul_eq_mul, wedge_tmul, add_right_comm]

end Wedge

section Coefficients

variable {A C : Type} [CommRing A] [Algebra S A] [CommRing C] [Algebra A C] (c : Connection S A C)

/-- Curvature satisfies the product rule when the connection is a derivation.
The two cross terms cancel by antisymmetry. -/
theorem curvature_mul
    (h : ∀ x y : C, c.toLinearMap (x * y) = x • c.toLinearMap y + y • c.toLinearMap x)
    (x y : C) : c.curvature (x * y) = x • c.curvature y + y • c.curvature x := by
  rw [curvature_eq_dOne, h, map_add, dOne_smul c h, dOne_smul c h, add_add_add_comm,
    wedge_swap_add, add_zero, curvature_eq_dOne, curvature_eq_dOne]

end Coefficients

/-- A horizontal coefficient has zero curvature. -/
theorem curvature_eq_zero_of_horizontal {A M : Type} [CommRing A] [Algebra S A] [AddCommGroup M]
    [Module A M] (c : Connection S A M) {x : M} (hx : c.toLinearMap x = 0) :
    c.curvature x = 0 := by
  rw [curvature_apply, hx, map_zero, map_zero]

section DividedPowers

variable {A : Type} [CommRing A] [Algebra S A] {C : DividedPowerRing.{0}} [Algebra A C]
  (c : Connection S A C)
  (δ : DividedPowerDerivation ℤ C (algebraMap ℤ C) (C ⊗[A] Ω[A⁄S]))

section

private theorem pd_leibniz (h : ∀ x, c.toLinearMap x = δ x) (x y : C) :
    c.toLinearMap (x * y) = x • c.toLinearMap y + y • c.toLinearMap x := by
  rw [h, δ.leibniz, h, h]

end

/-- The distinguished copy of `A` has zero curvature, since curvature is
`A`-linear and the derivative kills the unit. -/
theorem curvature_algebraMap (h : ∀ x, c.toLinearMap x = δ x) (a : A) :
    c.curvature (algebraMap A C a) = 0 := by
  have h1 : c.toLinearMap 1 = 0 := (h 1).trans δ.toDerivation.map_one_eq_zero
  rw [Algebra.algebraMap_eq_smul_one, map_smul, c.curvature_eq_zero_of_horizontal h1, smul_zero]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Differentiating the divided
power rule again yields the same rule for curvature. The additional term
contains the wedge of the derivative of `x` with itself. -/
theorem curvature_map_dpow (h : ∀ x, c.toLinearMap x = δ x)
    (k : ℕ) (hk : 0 < k) (x : C) (hx : x ∈ C.ideal) :
    c.curvature (C.dividedPowers.dpow k x) =
      C.dividedPowers.dpow (k - 1) x • c.curvature x := by
  by_cases h1 : k = 1
  · rw [h1, C.dividedPowers.dpow_one hx, Nat.sub_self, C.dividedPowers.dpow_zero hx, one_smul]
  have hk' : 0 < k - 1 := Nat.sub_pos_of_lt (lt_of_le_of_ne hk (Ne.symm h1))
  rw [curvature_eq_dOne, h, δ.map_dpow k hk x hx, dOne_smul c (c.pd_leibniz δ h),
    h, δ.map_dpow _ hk' x hx, LinearMap.map_smul₂, wedge_self, smul_zero, add_zero,
    curvature_eq_dOne, h]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The curvature of a connection
given by a PD derivation is a PD derivation into coefficient-valued two-forms,
with the action of `C` through the first tensor factor. -/
def curvaturePDDerivation (h : ∀ x, c.toLinearMap x = δ x) :
    DividedPowerDerivation ℤ C (algebraMap ℤ C) (C ⊗[A] (⋀[A]^2 Ω[A⁄S])) where
  toDerivation := Derivation.mk' (c.curvature.restrictScalars ℤ)
    (c.curvature_mul (c.pd_leibniz δ h))
  map_ringHom' n := c.curvature_eq_zero_of_horizontal ((h _).trans (δ.map_ringHom n))
  map_dpow' := c.curvature_map_dpow δ h

@[simp] theorem curvaturePDDerivation_apply (h : ∀ x, c.toLinearMap x = δ x) (x : C) :
    c.curvaturePDDerivation δ h x = c.curvature x := by rfl

end DividedPowers
end Connection

open Affine.ClassicalCech
open scoped TensorProduct
open KaehlerDifferential Crystalline PDVertical

variable {D : DividedPowerRing.{0}} {A : Type} [CommRing A] [Algebra S A] [Algebra A (pdCompletion D)]

namespace Connection

local notation "Ω^[" R "," q "]" => (⋀[R]^q (Ω[R⁄S]))

section

/-- Applying a linear map on the form factor preserves the coefficient filtration. -/
private theorem tensor_map_mem_moduleLevel {M N : Type}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) {n : ℕ} {z : pdCompletion D ⊗[A] M}
    (hz : z ∈ moduleLevel D _ n) :
    TensorProduct.map LinearMap.id f z ∈ moduleLevel D _ n := by
  have h := map_moduleLevel (f.baseChange (pdCompletion D)) (n := n)
    (fun _ ha => ha) (SModEq.zero.mpr hz)
  rw [map_zero, SModEq.zero] at h
  exact h

private theorem d_tmul_mem_moduleLevel (c : Connection S A (pdCompletion D)) {n : ℕ}
    (hc : ∀ x ∈ RingHom.ker (pdProjection D (n + 1)), c.toLinearMap x ∈ moduleLevel D _ n)
    {x : pdCompletion D} (hx : x ∈ RingHom.ker (pdProjection D (n + 1)))
    (q : ℕ) (ω : Ω^[A,q]) :
    c.d q (x ⊗ₜ[A] ω) ∈ moduleLevel D _ n := by
  rw [d_tmul]
  refine Submodule.add_mem _ (tensor_map_mem_moduleLevel _ (hc x hx)) ?_
  have hx' : x ∈ RingHom.ker (pdProjection D n) := by
    rw [RingHom.mem_ker, ← (pdProjection_isLimit D).τ_π, RingHom.mem_ker.mp hx, map_zero]
  rw [← mul_one x, ← smul_eq_mul, ← TensorProduct.smul_tmul']
  exact Submodule.smul_mem_smul hx' Submodule.mem_top

end

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. The coefficient estimate extends to
every form degree. On a simple tensor absorb the scalar from the projection
kernel into the coefficient before applying the Leibniz formula. -/
theorem d_mem_moduleLevel (c : Connection S A (pdCompletion D)) {n : ℕ}
    (hc : ∀ x ∈ RingHom.ker (pdProjection D (n + 1)), c.toLinearMap x ∈ moduleLevel D _ n)
    (q : ℕ) {z : pdCompletion D ⊗[A] Ω^[A,q]} (hz : z ∈ moduleLevel D _ (n + 1)) :
    c.d q z ∈ moduleLevel D _ n := by
  refine Submodule.smul_induction_on hz (fun a ha w hw => ?_) (fun x y hx hy => ?_)
  · clear hw
    induction w using TensorProduct.inductionOn with
    | tmul x ω =>
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      exact d_tmul_mem_moduleLevel c hc (Ideal.mul_mem_right x _ ha) q ω
    | add x y hx hy =>
      rw [smul_add, map_add]
      exact Submodule.add_mem _ hx hy
  · rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- If the coefficient derivative loses at most one level, curvature loses at
most two, including the identification of one-forms with exterior degree one. -/
theorem curvature_congr_of_mem (c : Connection S A (pdCompletion D))
    (hc : ∀ n, ∀ x ∈ RingHom.ker (pdProjection D (n + 1)), c.toLinearMap x ∈ moduleLevel D _ n)
    (n : ℕ) {x y : pdCompletion D}
    (h : pdProjection D (n + 2) x = pdProjection D (n + 2) y) :
    c.curvature x ≡ c.curvature y [SMOD moduleLevel D _ n] := by
  rw [SModEq.sub_mem, ← map_sub, curvature_apply]
  refine c.d_mem_moduleLevel (hc n) 1 (tensor_map_mem_moduleLevel _ (hc (n + 1) _ ?_))
  rw [RingHom.mem_ker, map_sub, h, sub_self]

variable (c : Connection S A (pdCompletion D))
  (d : letI := Module.compHom (pdCompletion D ⊗[A] Ω[A⁄S]) (toPDCompletion D).toRingHom
       DividedPowerDerivation ℤ D (algebraMap ℤ D) (pdCompletion D ⊗[A] Ω[A⁄S]))
  [Module.Finite (pdCompletion D) (pdCompletion D ⊗[A] Ω[A⁄S])]
  [Module.Projective (pdCompletion D) (pdCompletion D ⊗[A] Ω[A⁄S])]

/-- At order `n`, the curvature of the completed derivation depends only on
the residue of the coefficient at order `n + 2`. -/
theorem curvature_congr_of_limitDerivation
    (hc : c.toLinearMap = (limitDerivation D d).toLinearMap)
    (n : ℕ) {x y : pdCompletion D}
    (h : pdProjection D (n + 2) x = pdProjection D (n + 2) y) :
    c.curvature x ≡ c.curvature y [SMOD moduleLevel D _ n] := by
  refine c.curvature_congr_of_mem ?_ n h
  intro m a ha
  rw [hc]
  exact limitDerivation_mem D d m ha

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. Curvature of the connection
induced by the completed PD derivation is continuous for the projection kernels. -/
theorem curvature_continuous_of_limitDerivation
    (hc : c.toLinearMap = (limitDerivation D d).toLinearMap) :
    ModuleContinuous D D c.curvature :=
  fun n => ⟨n + 2, fun _ _ => c.curvature_congr_of_limitDerivation d hc n⟩

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. To obtain a flat connection on
the completion it suffices to check vanishing curvature on the original ring.
The target is the exterior square over the completion of the given finite
projective module of coefficient-valued one-forms. -/
theorem isFlat_of_limitDerivation
    (hc : c.toLinearMap = (limitDerivation D d).toLinearMap)
    (h : ∀ a : D, c.curvature (toPDCompletion D a) = 0) :
    c.IsFlat := by
  let e := (exteriorPower.baseChangeEquiv A Ω[A⁄S] (pdCompletion D) 2).symm
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv' e
  exact continuous_semilinear_ext (c.curvature_continuous_of_limitDerivation d hc)
    (fun n => ⟨n, fun _ _ _ => SModEq.refl _⟩) h

end Connection

end Masullo.ADII.Scholze.SpecialComparison
