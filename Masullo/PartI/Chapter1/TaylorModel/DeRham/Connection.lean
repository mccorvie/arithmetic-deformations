module

public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge

/-!
# Proposition I.1.7.2.1, p. 50. The vertical differential with coefficients

In the proof of Proposition I.1.7.2.1, the distinguished copy of the
ring acts on the coefficient module, and the ordinary forms follow it in the tensor
product. This file treats the algebraic extension of a given connection, independently
of completion and of the construction of the partial derivation on the envelope.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech

open scoped TensorProduct
open KaehlerDifferential
open Crystalline (leftWedge)
open exteriorPower (ιMulti)
open CategoryTheory

/-- Paper: Proposition I.1.7.2.1, p. 50. The input for the vertical differential is a
connection over `ℤ` for the action of the distinguished ring `A` on `M`. -/
structure Connection (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] where
  /-- The coefficient derivative, with the module factor first. -/
  toLinearMap : M →ₗ[ℤ] M ⊗[A] Ω[A⁄ℤ]
  /-- Moving a scalar out of the coefficient produces its ordinary differential. -/
  leibniz : ∀ (a : A) (x : M),
    toLinearMap (a • x) = a • toLinearMap x + x ⊗ₜ[A] D ℤ A a

namespace Connection

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

local notation "Ω^[" R "," q "]" => (⋀[R]^q (Ω[R⁄ℤ]))

open Stacks.DeRham.DifferentialDescent in
/-- Paper: Proposition I.1.7.2.1, p. 50. Extend the connection using the ordinary de Rham
differential. The balanced lift uses the identity quotient of Kähler differentials. -/
def d (c : Connection A M) (q : ℕ) :
    M ⊗[A] Ω^[A,q] →ₗ[ℤ] M ⊗[A] Ω^[A,q+1] :=
  (Crystalline.connectionFormAddMap (LinearMap.id (R := A) (M := Ω[A⁄ℤ]))
    (sourceDeRham ℤ A).d Function.surjective_id (sourceDeRham ℤ A).gen
    ⟨c.toLinearMap.toAddMonoidHom, c.leibniz⟩ q).toIntLinearMap

/-- The differential sends `x ⊗ ω` to `∇ x ∧ ω + x ⊗ dω`. The one-form coming
from the coefficient is wedged on the left of `ω`. -/
theorem d_tmul (c : Connection A M) (q : ℕ) (x : M) (ω : Ω^[A,q]) :
    c.d q (x ⊗ₜ[A] ω) = TensorProduct.map LinearMap.id ((leftWedge q).flip ω)
      (c.toLinearMap x) + x ⊗ₜ[A] deRhamDifferential (A := ℤ) q ω := by
  rfl

/-- The same Leibniz rule holds in every degree. Scalars can be moved
to the coefficient before differentiating a simple tensor. -/
theorem d_smul (c : Connection A M) (q : ℕ) (a : A) (z : M ⊗[A] Ω^[A,q]) :
    c.d q (a • z) = a • c.d q z + TensorProduct.map LinearMap.id (leftWedge q (D ℤ A a)) z := by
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
      f (x ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i))) =
      g (x ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i)))) : f = g :=
  tensor_ext_of_span (Crystalline.span_range_ιMulti_eq_top (D ℤ A)
    (span_range_derivation ℤ A) q) h

private theorem closed_ιMulti_D (q : ℕ) (a : Fin q → A) :
    deRhamDifferential (A := ℤ) q (ιMulti A q (fun i => D ℤ A (a i))) = 0 := by
  have h := deRhamDifferential_smul_ιMulti_D (A := ℤ) (B := A) q (Fin.cons 1 a)
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul] at h
  rw [h]
  exact (ιMulti A (q+1)).map_coord_zero (i := 0) (by
    rw [Fin.cons_zero, Derivation.map_one_eq_zero])

/-- On a wedge of exact differentials only the coefficient is differentiated. -/
theorem d_tmul_ιMulti_D (c : Connection A M) (q : ℕ) (x : M) (a : Fin q → A) :
    c.d q (x ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i))) =
      TensorProduct.map LinearMap.id ((leftWedge q).flip
        (ιMulti A q fun i => D ℤ A (a i))) (c.toLinearMap x) := by
  rw [d_tmul, closed_ιMulti_D, TensorProduct.tmul_zero, add_zero]

/-- For a scalar times a wedge of exact forms, the second term is the wedge
obtained by inserting the differential of that scalar at the front. -/
theorem d_tmul_smul_ιMulti_D (c : Connection A M) (q : ℕ) (x : M) (a : Fin (q+1) → A) :
    c.d q (x ⊗ₜ[A] (a 0 • ιMulti A q fun i => D ℤ A (a i.succ))) =
      a 0 • c.d q (x ⊗ₜ[A] ιMulti A q fun i => D ℤ A (a i.succ)) +
        x ⊗ₜ[A] ιMulti A (q+1) (fun i => D ℤ A (a i)) := by
  rw [d_tmul, deRhamDifferential_smul_ιMulti_D q a, map_smul, TensorProduct.map_smul_right,
    LinearMap.smul_apply, d_tmul_ιMulti_D]

end Generators

section Curvature

open exteriorPower (oneEquiv unitDegZero degCongr wedgeMul)

/-- Under the standard identifications in degrees zero and one, the extension
recovers the given connection. -/
theorem d_zero_tmul (c : Connection A M) (x : M) :
    c.d 0 (x ⊗ₜ[A] unitDegZero A Ω[A⁄ℤ]) =
      TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap (c.toLinearMap x) := by
  have h : unitDegZero A Ω[A⁄ℤ] = ιMulti A 0 (fun i => D ℤ A (Fin.elim0 i)) :=
    congrArg (ιMulti A 0) (Subsingleton.elim _ _)
  rw [h, d_tmul_ιMulti_D]
  have hw : (leftWedge 0).flip (ιMulti A 0 fun i => D ℤ A (Fin.elim0 i)) =
      (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap := by
    refine LinearMap.ext fun η => (oneEquiv A Ω[A⁄ℤ]).injective ?_
    rw [LinearMap.flip_apply, Crystalline.leftWedge_ιMulti, exteriorPower.oneEquiv_ιMulti,
      Fin.cons_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [hw]

private theorem wedge_swap (η : Ω[A⁄ℤ]) (z : M ⊗[A] Ω[A⁄ℤ]) :
    TensorProduct.map LinearMap.id (leftWedge 1 η)
        (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap z) +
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
def curvature (c : Connection A M) : M →ₗ[A] M ⊗[A] Ω^[A,2] where
  toFun x := c.d 1 (TensorProduct.map LinearMap.id
    (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap (c.toLinearMap x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    rw [RingHom.id_apply, c.leibniz, map_add,
      map_smul, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower.oneEquiv_symm_apply, map_add, d_smul, d_tmul_ιMulti_D c 1 x (fun _ => a),
      add_assoc, wedge_swap, add_zero]

theorem curvature_apply (c : Connection A M) (x : M) :
    c.curvature x = c.d 1 (TensorProduct.map LinearMap.id
      (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap (c.toLinearMap x)) := by rfl

/-- Flatness asks only for vanishing curvature on coefficients. -/
@[expose] def IsFlat (c : Connection A M) : Prop := c.curvature = 0

/-- The pointwise test for flatness uses only the given connection and the
degree-one differential, with no quantification over higher degrees. -/
theorem isFlat_iff_forall (c : Connection A M) :
    c.IsFlat ↔ ∀ x, c.d 1 (TensorProduct.map LinearMap.id
      (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap (c.toLinearMap x)) = 0 := by
  simp only [IsFlat, LinearMap.ext_iff, curvature_apply, LinearMap.zero_apply]

/-- To check flatness it suffices to check curvature on an `A`-spanning set
of coefficients. -/
theorem isFlat_of_span (c : Connection A M) {s : Set M} (hs : Submodule.span A s = ⊤)
    (h : ∀ x ∈ s, c.curvature x = 0) : c.IsFlat :=
  LinearMap.ext_on hs (fun x hx => h x hx)

/-- Equivalently, the first two differentials compose to zero. -/
theorem isFlat_iff (c : Connection A M) : c.IsFlat ↔ c.d 1 ∘ₗ c.d 0 = 0 := by
  have h (x : M) (a : Fin 0 → A) :
      (c.d 1 ∘ₗ c.d 0) (x ⊗ₜ[A] ιMulti A 0 (fun i => D ℤ A (a i))) = c.curvature x := by
    have he : ιMulti A 0 (fun i => D ℤ A (a i)) = unitDegZero A Ω[A⁄ℤ] :=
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
    leftWedge q (D ℤ A b) (ιMulti A q fun i => D ℤ A (a i)) =
      ιMulti A (q+1) (fun i => D ℤ A ((Fin.cons b a : Fin (q+1) → A) i)) := by
  rw [Crystalline.leftWedge_ιMulti]
  apply congrArg (ιMulti A (q+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Associativity with a fixed right factor, placing two initial one-forms
before the given wedge. -/
private theorem wedge_assoc (q : ℕ) (ω : Ω^[A,q]) (η ξ : Ω[A⁄ℤ]) :
    leftWedge (q+1) η (leftWedge q ξ ω) =
      degCongr (Nat.add_comm 2 q) (wedgeMul 2 q
        (leftWedge 1 η ((oneEquiv A Ω[A⁄ℤ]).symm ξ)) ω) := by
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
private theorem d_wedge_ιMulti_D (c : Connection A M) (q : ℕ) (a : Fin q → A)
    (z : M ⊗[A] Ω[A⁄ℤ]) :
    let ω := ιMulti A q fun i => D ℤ A (a i)
    c.d (q+1) (TensorProduct.map LinearMap.id ((leftWedge q).flip ω) z) =
      TensorProduct.map LinearMap.id (wedgeTwo q ω)
        (c.d 1 (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap z)) := by
  let ω := ιMulti A q fun i => D ℤ A (a i)
  suffices h : c.d (q+1) ∘ₗ
      (TensorProduct.map LinearMap.id ((leftWedge q).flip ω)).restrictScalars ℤ =
      (TensorProduct.map LinearMap.id (wedgeTwo q ω)).restrictScalars ℤ ∘ₗ
        c.d 1 ∘ₗ (TensorProduct.map LinearMap.id
          (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap).restrictScalars ℤ from
    LinearMap.congr_fun h z
  refine tensor_ext_of_span (span_range_derivation ℤ A) fun x b => ?_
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
theorem d_d_tmul_ιMulti_D (c : Connection A M) (q : ℕ) (x : M) (a : Fin q → A) :
    c.d (q+1) (c.d q (x ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i)))) =
      TensorProduct.map LinearMap.id (wedgeTwo q (ιMulti A q fun i => D ℤ A (a i)))
        (c.curvature x) := by
  rw [d_tmul_ιMulti_D, curvature_apply]
  exact d_wedge_ιMulti_D c q a (c.toLinearMap x)

/-- Paper: Proposition I.1.7.2.1, p. 50. Flatness on the coefficients makes the
vertical differential square to zero in every degree. -/
theorem d_comp_d (c : Connection A M) (hc : c.IsFlat) (q : ℕ) :
    c.d (q+1) ∘ₗ c.d q = 0 := by
  refine ext_ιMulti_D fun x a => ?_
  rw [LinearMap.comp_apply, d_d_tmul_ιMulti_D, show c.curvature = 0 from hc,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Curvature

/-- Paper: Proposition I.1.7.2.1, p. 50. The column associated with a flat connection,
as a cochain complex of abelian groups. -/
@[expose] def complex (c : Connection A M) (hc : c.IsFlat) :
    CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℤ (M ⊗[A] Ω^[A,q]))
    (fun q => ModuleCat.ofHom (c.d q)) (fun q => ModuleCat.hom_ext (c.d_comp_d hc q))

@[simp] theorem complex_X (c : Connection A M) (hc : c.IsFlat) (q : ℕ) :
    (c.complex hc).X q = ModuleCat.of ℤ (M ⊗[A] Ω^[A,q]) := rfl

@[simp] theorem complex_d (c : Connection A M) (hc : c.IsFlat) (q : ℕ) :
    (c.complex hc).d q (q+1) = ModuleCat.ofHom (c.d q) := by
  apply CochainComplex.of_d

section Pullback

variable {B C : Type} [CommRing B] [CommRing C]

section

/-- Read a linear map to a restricted module as a semilinear map. -/
private def semilinear [Algebra A B] {V : Type} [AddCommGroup V] [Module B V]
    [Module A V] [IsScalarTower A B V] (u : M →ₗ[A] V) : M →ₛₗ[algebraMap A B] V where
  toFun := u
  map_add' := map_add u
  map_smul' a x := (map_smul u a x).trans (IsScalarTower.algebraMap_smul B a (u x)).symm

private def formsLinear (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (q : ℕ) :
    Ω^[A,q] →ₗ[A] Ω^[B,q] :=
  exteriorPower.alternatingMapLinearEquiv
    (({ (ιMulti B q (M := Ω[B⁄ℤ])).toMultilinearMap.restrictScalars A with
        map_eq_zero_of_eq' := fun v _ _ h hij => (ιMulti B q).map_eq_zero_of_eq v h hij } :
      Ω[B⁄ℤ] [⋀^Fin q]→ₗ[A] Ω^[B,q]).compLinearMap (KaehlerDifferential.map ℤ ℤ A B))

end

/-- The semilinear Kähler map for an explicit ring homomorphism. -/
def mapKaehler (f : A →+* B) : Ω[A⁄ℤ] →ₛₗ[f] Ω[B⁄ℤ] :=
  letI := f.toAlgebra
  semilinear (B := B) (KaehlerDifferential.map ℤ ℤ A B)

@[simp] theorem mapKaehler_D (f : A →+* B) (a : A) :
    mapKaehler f (D ℤ A a) = D ℤ B (f a) := by
  let := f.toAlgebra
  exact KaehlerDifferential.map_D ℤ ℤ A B a

theorem mapKaehler_algebraMap [Algebra A B] (η : Ω[A⁄ℤ]) :
    mapKaehler (algebraMap A B) η = KaehlerDifferential.map ℤ ℤ A B η := by
  suffices h : mapKaehler (algebraMap A B) =
      semilinear (B := B) (KaehlerDifferential.map ℤ ℤ A B) from LinearMap.congr_fun h η
  refine LinearMap.ext_on (span_range_derivation ℤ A) ?_
  rintro _ ⟨a, rfl⟩
  rw [mapKaehler_D]
  exact (KaehlerDifferential.map_D ℤ ℤ A B a).symm

/-- Pull back the ordinary forms along an arbitrary ring homomorphism. -/
def mapForms (f : A →+* B) (q : ℕ) : Ω^[A,q] →ₛₗ[f] Ω^[B,q] :=
  letI := f.toAlgebra
  semilinear (B := B) (formsLinear A B q)

theorem mapForms_ιMulti (f : A →+* B) (q : ℕ) (η : Fin q → Ω[A⁄ℤ]) :
    mapForms f q (ιMulti A q η) = ιMulti B q (fun i => mapKaehler f (η i)) := by
  let := f.toAlgebra
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

theorem mapForms_ιMulti_D (f : A →+* B) (q : ℕ) (a : Fin q → A) :
    mapForms f q (ιMulti A q (fun i => D ℤ A (a i))) =
      ιMulti B q (fun i => D ℤ B (f (a i))) := by
  simp only [mapForms_ιMulti, mapKaehler_D]

@[simp] theorem mapKaehler_id :
    mapKaehler (RingHom.id A) = LinearMap.id := by
  refine LinearMap.ext_on (span_range_derivation ℤ A) ?_
  rintro _ ⟨a, rfl⟩
  rw [mapKaehler_D, RingHom.id_apply, LinearMap.id_apply]

@[simp] theorem mapForms_id (q : ℕ) :
    mapForms (RingHom.id A) q = LinearMap.id := by
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A q Ω[A⁄ℤ]) ?_
  rintro _ ⟨η, rfl⟩
  simp only [mapForms_ιMulti, mapKaehler_id, LinearMap.id_apply]

theorem mapKaehler_comp {f : A →+* B} {g : B →+* C} {h : A →+* C}
    [RingHomCompTriple f g h] :
    mapKaehler h = mapKaehler g ∘ₛₗ mapKaehler f := by
  refine LinearMap.ext_on (span_range_derivation ℤ A) ?_
  rintro _ ⟨a, rfl⟩
  rw [LinearMap.comp_apply, mapKaehler_D, mapKaehler_D, mapKaehler_D,
    RingHomCompTriple.comp_apply]

theorem mapForms_comp {f : A →+* B} {g : B →+* C} {h : A →+* C}
    [RingHomCompTriple f g h] (q : ℕ) :
    mapForms h q = mapForms g q ∘ₛₗ mapForms f q := by
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A q Ω[A⁄ℤ]) ?_
  rintro _ ⟨η, rfl⟩
  rw [LinearMap.comp_apply, mapForms_ιMulti, mapForms_ιMulti, mapForms_ιMulti,
    mapKaehler_comp (f := f) (g := g)]
  rfl

theorem mapForms_leftWedge (f : A →+* B) (q : ℕ) (η : Ω[A⁄ℤ]) (ω : Ω^[A,q]) :
    mapForms f (q+1) (leftWedge q η ω) =
      leftWedge q (mapKaehler f η) (mapForms f q ω) := by
  suffices h : mapForms f (q+1) ∘ₛₗ leftWedge q η =
      leftWedge q (mapKaehler f η) ∘ₛₗ mapForms f q from LinearMap.congr_fun h ω
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A q Ω[A⁄ℤ]) ?_
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Crystalline.leftWedge_ιMulti,
    mapForms_ιMulti, mapForms_ιMulti, Crystalline.leftWedge_ιMulti]
  apply congrArg (ιMulti B (q+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Ordinary pullback commutes with the differential, without smoothness assumptions. -/
theorem mapForms_d (f : A →+* B) (q : ℕ) (ω : Ω^[A,q]) :
    mapForms f (q+1) (deRhamDifferential (A := ℤ) q ω) =
      deRhamDifferential (A := ℤ) q (mapForms f q ω) := by
  suffices h : (mapForms f (q+1)).toAddMonoidHom.toIntLinearMap ∘ₗ
      deRhamDifferential (A := ℤ) q = deRhamDifferential (A := ℤ) q ∘ₗ
        (mapForms f q).toAddMonoidHom.toIntLinearMap from LinearMap.congr_fun h ω
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (D ℤ A) (span_range_derivation ℤ A) q) ?_
  rintro _ ⟨a, rfl⟩
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.toAddMonoidHom_coe]
  rw [deRhamDifferential_smul_ιMulti_D q a, mapForms_ιMulti_D, map_smulₛₗ,
    mapForms_ιMulti_D]
  exact (deRhamDifferential_smul_ιMulti_D (A := ℤ) q (f ∘ a)).symm

variable {N P : Type} [AddCommGroup N] [Module B N] [AddCommGroup P] [Module C P]
  {f : A →+* B} {g : B →+* C} {h : A →+* C}
  {c : Connection A M} {c' : Connection B N} {c'' : Connection C P}

/-- The degreewise map, applying the given semilinear map to the coefficient
and the canonical pullback along its ring map to the form. -/
def map (u : M →ₛₗ[f] N) (q : ℕ) :
    M ⊗[A] Ω^[A,q] →ₗ[ℤ] N ⊗[B] Ω^[B,q] :=
  (TensorProduct.map u (mapForms f q)).toAddMonoidHom.toIntLinearMap

theorem map_apply (u : M →ₛₗ[f] N) (q : ℕ) (z : M ⊗[A] Ω^[A,q]) :
    map u q z = TensorProduct.map u (mapForms f q) z := by rfl

theorem map_tmul (u : M →ₛₗ[f] N) (q : ℕ) (x : M) (ω : Ω^[A,q]) :
    map u q (x ⊗ₜ[A] ω) = u x ⊗ₜ[B] mapForms f q ω := by
  rw [map_apply, TensorProduct.map_tmul]

@[simp] theorem map_id (q : ℕ) :
    map (LinearMap.id (R := A) (M := M)) q = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  rw [map_apply, mapForms_id, TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]

theorem map_comp [RingHomCompTriple f g h] (u : M →ₛₗ[f] N) (v : N →ₛₗ[g] P) (q : ℕ) :
    map (v ∘ₛₗ u) q = map v q ∘ₗ map u q := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, map_apply, map_apply, map_apply,
    mapForms_comp (f := f) (g := g), TensorProduct.map_map]

/-- A semilinear map is horizontal if it preserves the coefficient connection,
using the canonical Kähler map for the change of rings. -/
@[expose] def IsHorizontal (c : Connection A M) (c' : Connection B N)
    (u : M →ₛₗ[f] N) : Prop :=
  ∀ x, TensorProduct.map u (mapKaehler f) (c.toLinearMap x) = c'.toLinearMap (u x)

theorem isHorizontal_id (c : Connection A M) : c.IsHorizontal c LinearMap.id := by
  intro x
  rw [mapKaehler_id, TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]

theorem IsHorizontal.comp [RingHomCompTriple f g h] {u : M →ₛₗ[f] N} {v : N →ₛₗ[g] P}
    (hv : c'.IsHorizontal c'' v) (hu : c.IsHorizontal c' u) :
    c.IsHorizontal c'' (v ∘ₛₗ u) := by
  intro x
  rw [mapKaehler_comp (f := f) (g := g), ← TensorProduct.map_map, hu x, hv, LinearMap.comp_apply]

/-- Paper: Proposition I.1.7.2.1, p. 50. Semilinear maps preserving the given
connections commute with the vertical differential in every degree. -/
theorem map_d {u : M →ₛₗ[f] N} (hu : c.IsHorizontal c' u) (q : ℕ) :
    map u (q+1) ∘ₗ c.d q = c'.d q ∘ₗ map u q := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x ω =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, d_tmul, map_add, map_tmul,
      map_tmul, d_tmul, mapForms_d, ← hu x, map_apply, TensorProduct.map_map,
      TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    have hw : mapForms f (q+1) ∘ₛₗ (leftWedge q).flip ω =
        (leftWedge q).flip (mapForms f q ω) ∘ₛₗ mapKaehler f :=
      LinearMap.ext fun η => mapForms_leftWedge f q η ω
    rw [hw]

/-- A linear map over the same ring is horizontal exactly when its tensor with
the identity preserves the coefficient derivative. -/
theorem isHorizontal_iff_linear {L : Type} [AddCommGroup L] [Module A L]
    (c : Connection A M) (e : Connection A L) (u : M →ₗ[A] L) :
    c.IsHorizontal e u ↔
      ∀ x, TensorProduct.map u LinearMap.id (c.toLinearMap x) = e.toLinearMap (u x) := by
  simp only [IsHorizontal, mapKaehler_id]

/-- Naturality for a linear map over a fixed ring, directly in terms of tensoring
with the identity in each degree. -/
theorem map_d_linear {L : Type} [AddCommGroup L] [Module A L]
    {e : Connection A L} (u : M →ₗ[A] L)
    (hu : ∀ x, TensorProduct.map u LinearMap.id (c.toLinearMap x) = e.toLinearMap (u x))
    (q : ℕ) (z : M ⊗[A] Ω^[A,q]) :
    TensorProduct.map u LinearMap.id (c.d q z) =
      e.d q (TensorProduct.map u LinearMap.id z) := by
  simpa only [LinearMap.comp_apply, map_apply, mapForms_id] using
    LinearMap.congr_fun (map_d ((isHorizontal_iff_linear c e u).mpr hu) q) z

/-- Paper: Proposition I.1.7.2.1, p. 50. A horizontal map induces a cochain map
on the columns of the two flat connections. -/
def complexMap (hc : c.IsFlat) (hc' : c'.IsFlat) {u : M →ₛₗ[f] N}
    (hu : c.IsHorizontal c' u) : c.complex hc ⟶ c'.complex hc' :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (map u q)) fun q => by
    rw [complex_d, complex_d]
    exact ModuleCat.hom_ext (map_d hu q)

@[simp] theorem complexMap_f (hc : c.IsFlat) (hc' : c'.IsFlat) {u : M →ₛₗ[f] N}
    (hu : c.IsHorizontal c' u) (q : ℕ) :
    (complexMap hc hc' hu).f q = ModuleCat.ofHom (map u q) := by rfl

@[simp] theorem complexMap_id (hc : c.IsFlat) :
    complexMap hc hc (isHorizontal_id c) = 𝟙 (c.complex hc) := by
  refine HomologicalComplex.Hom.ext (funext fun q => ?_)
  rw [complexMap_f, map_id, HomologicalComplex.id_f]
  rfl

/-- Composition is strict. The scalar maps form the same composition triple
as in the composition of the two semilinear maps. -/
theorem complexMap_comp [RingHomCompTriple f g h] (hc : c.IsFlat) (hc' : c'.IsFlat)
    (hc'' : c''.IsFlat) {u : M →ₛₗ[f] N} {v : N →ₛₗ[g] P}
    (hu : c.IsHorizontal c' u) (hv : c'.IsHorizontal c'' v) :
    complexMap hc hc'' (hv.comp hu) = complexMap hc hc' hu ≫ complexMap hc' hc'' hv := by
  refine HomologicalComplex.Hom.ext (funext fun q => ?_)
  rw [HomologicalComplex.comp_f, complexMap_f, complexMap_f, complexMap_f, map_comp]
  rfl

end Pullback

end Connection

end Masullo.ADII.Affine.ClassicalCech
