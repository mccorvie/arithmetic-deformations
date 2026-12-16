module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Flat
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Columns

/-! The continuous vertical differential on all relative forms.
This supplies the entire differential in the staircase argument. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open KaehlerDifferential
local notation "Ω(" E "," n ")" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "V(" E "," n ")" => Z(E,⦋n⦌)

open AlgebraicTopology HomologicalComplex
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "X(" E ")" => Functor.obj (diagonalModules F) E
local notation "DR(" E ")" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)

open scoped TensorProduct
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) X(E)
local notation "C" => Functor.obj (diagonalAlgebras F) E

attribute [local instance] lastAlgebra lastTower
local notation "L(" n "," q ")" => V(E,n) ⊗[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)] Ω(E,q)
local notation "u₀" => exteriorPower.ιMulti (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
  0 (Fin.elim0 : Fin 0 → KaehlerDifferential R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R))

open Affine.ClassicalCech (pdCompletion toPDCompletion pdProjection)
open Affine.ClassicalCech.PDVertical
local notation "P(" k ")" => pdCompletion D(E,k)
local notation "W(" k ")" => P(k) ⊗[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]
  (KaehlerDifferential R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R))

attribute [local instance] distinguishedAlgebra smooth_relative
local notation "s(" k "," i ")" => Presentation.substitution (Presentation.refl (identity F E))
  (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (i : Fin (k+2))))

section Linear

variable {B M N : Type} [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
    [AddCommGroup N] [Module B N]

/-- The connection form differential is linear over the relative base. -/
@[expose] def Connection.relative (c : Connection R B M) (q : ℕ) :
    M ⊗[B] ⋀[B]^q (KaehlerDifferential R B) →ₗ[R]
      M ⊗[B] ⋀[B]^(q+1) (KaehlerDifferential R B) where
  toFun := c.d q
  map_add' := map_add _
  map_smul' r z := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul B r z, c.d_smul,
      Derivation.map_algebraMap, map_zero, TensorProduct.map_zero_right,
      LinearMap.zero_apply, add_zero, IsScalarTower.algebraMap_smul]

private theorem commute (c : Connection R B M) (e : Connection R B N) (u : M →ₗ[B] N)
    (h : ∀ x, (u.rTensor _) (c.toLinearMap x) = e.toLinearMap (u x))
    (q : ℕ) (z : M ⊗[B] ⋀[B]^q (KaehlerDifferential R B)) :
    e.d q ((u.rTensor _) z) = (u.rTensor _) (c.d q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x w =>
    rw [LinearMap.rTensor_tmul, Connection.d_tmul, Connection.d_tmul,
      ← h, map_add, LinearMap.rTensor_tmul]
    simp only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]

end Linear

/-- The distinguished connection on the R-algebra with its original action. -/
@[expose] def slot (n : ℕ) : Connection R E.obj V(E,n) := connection F E n

private theorem commute_before (n q : ℕ) (i : Fin (n+1)) (x : V(E,n)) (w : Ω(E,q)) :
    (slot F E (n+1)).d q (before F E n i x ⊗ₜ[E.obj] w) =
      ((before F E n i).rTensor _) ((slot F E n).d q (x ⊗ₜ[E.obj] w)) :=
  commute (slot F E n) (slot F E (n+1)) (before F E n i) (connection_before F E n i)
    q (x ⊗ₜ[E.obj] w)

private theorem row_sum (n q : ℕ) (x : L(n,q)) :
    row F E n q x = (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
      ((before F E n i).rTensor Ω(E,q)) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, hx, hy]
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  | tmul x w =>
    rw [row_tmul, horizontal_apply, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
    simp only [LinearMap.rTensor_tmul, ← TensorProduct.smul_tmul']

private theorem row_comm (n q : ℕ) (x : L(n,q)) :
    (slot F E (n+1)).d q (row F E n q x) = row F E n (q+1) ((slot F E n).d q x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x w =>
    rw [row_sum, row_sum, map_zsmul, map_sum]
    apply congrArg
    exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans
      (congrArg ((-1 : ℤ)^i.val • ·) (commute_before F E n q i x w))

private theorem slot_base (q : ℕ) (w : Ω(E,q)) :
    (slot F E 0).d q (start F E q w) =
      start F E (q+1) (deRhamDifferential (A := R) q w) := by
  have h : (slot F E 0).toLinearMap 1 = 0 := (distinguishedD F E 0).toDerivation.map_one_eq_zero
  rw [start_apply, start_apply, Connection.d_tmul, h, map_zero, zero_add]

private theorem slot_relative (n q : ℕ) (x : V(E,n)) (w : Ω(E,q)) :
    (slot F E (n+1)).d q (old F E n x ⊗ₜ[E.obj] w) =
      old F E n x ⊗ₜ[E.obj] deRhamDifferential (A := R) q w := by
  have h : (slot F E (n+1)).toLinearMap (old F E n x) = 0 := connection_old F E n x
  rw [Connection.d_tmul, h, map_zero, zero_add]

private theorem to_columnLevel (n q k : ℕ) {z : P(n) ⊗[E.obj] Ω(E,q)}
    (hz : z ∈ moduleLevel D(E,n) _ k) : z ∈ columnLevel F E n q k := by
  refine Submodule.smul_induction_on hz (fun a ha w hw => ?_)
    (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  clear hw
  induction w using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [smul_add]
    exact Submodule.add_mem _ hu hv
  | tmul x w =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    refine Submodule.subset_span ⟨a*x, w, ?_, rfl⟩
    exact (Affine.ClassicalCech.pdProjection_apply D(E,n) k (a*x)).symm.trans
      (RingHom.mem_ker.mp (Ideal.mul_mem_right x _ ha))

private theorem slot_level (n q k : ℕ) (x : V(E,n)) (w : Ω(E,q))
    (hx : readLevel D(E,n) (k+1) x = 0) :
    (slot F E n).d q (x ⊗ₜ[E.obj] w) ∈ columnLevel F E n (q+1) k := by
  apply to_columnLevel F E n (q+1) k
  refine (connection F E n).d_mem_moduleLevel (fun a ha =>
    limitDerivation_mem D(E,n) (M := W(n)) (envelopeD F E n) k ha) q ?_
  change P(n) at x
  have h : x ∈ RingHom.ker (pdProjection D(E,n) (k+1)) := RingHom.mem_ker.mpr
    ((Affine.ClassicalCech.pdProjection_apply D(E,n) _ _).trans hx)
  have he : x • ((1 : P(n)) ⊗ₜ[E.obj] w) = x ⊗ₜ[E.obj] w := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact he ▸ Submodule.smul_mem_smul h (Submodule.mem_top (x := (1 : P(n)) ⊗ₜ[E.obj] w))

/-- Paper: Complete I.3.5.5.1, pp. 107–108. The last-copy differential
on relative forms, continuous with loss of at most one level. -/
def vertical : LastDifferential F E where
  diff n q := (slot F E n).relative q
  square n q x := LinearMap.congr_fun
    ((slot F E n).d_comp_d (connection_flat F E n) q) x
  comm := row_comm F E
  base := slot_base F E
  relative := slot_relative F E
  continuous n q k := ⟨k+1, slot_level F E (n+1) q k⟩

theorem vertical_apply (n q : ℕ) (z : L(n,q)) :
    (vertical F E).diff n q z = (slot F E n).d q z := by rfl

end Masullo.ADII.Scholze.SpecialComparison
