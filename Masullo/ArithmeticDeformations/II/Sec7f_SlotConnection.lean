module

public import Masullo.ArithmeticDeformations.II.Sec7f_LastDerivation
public import Masullo.ArithmeticDeformations.II.Sec7f_DerivationLimit
public import Masullo.ArithmeticDeformations.II.Sec7f_Vertical
public import Masullo.ArithmeticDeformations.II.Sec7f_OldRow

/-!
# The connection in the last copy of the completed classical nerve

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, lines 898–916).
We first differentiate into one-forms with completed coefficients, then extend
from the PD envelope by continuity. The last vertex acts through `star`.
Relabellings fixing that vertex are horizontal when they keep every other
vertex separate from it. A map missing that vertex has horizontal image.

`slotConnections` leaves flatness as its only input.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Crystalline ToricPresentation PDVertical KaehlerDifferential
open scoped TensorProduct Simplicial
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "E(" A "," k ")" => DividedPowerEnvelope.object (envelope A k)
local notation "V(" A "," k ")" => pdCompletion E(A,k)

section Construction

variable (A : SmoothZ) (k : ℕ)

local notation "W" => (V(A,k) ⊗[A.obj] Ω[A.obj⁄ℤ])

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Start with the ordinary
differential in the last factor, with coefficients in the completed nerve. -/
@[expose] def slotBaseDerivation :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    letI := Module.compHom W (toPDCompletion E(A,k)).toRingHom
    letI := Module.compHom W (vertex A (Fin.last k))
    Derivation ℤ A.obj W :=
  letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
  (TensorProduct.mk A.obj V(A,k) Ω[A.obj⁄ℤ] 1).compDer (D ℤ A.obj)

/-- The derivation on the distinguished factor has unit coefficient. -/
theorem slotBaseDerivation_apply (a : A.obj) :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    slotBaseDerivation A k a = (1 : V(A,k)) ⊗ₜ[A.obj] D ℤ A.obj a := rfl

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The PD extension to the
ordinary envelope, with all old copies constant. -/
@[expose] def slotEnvelopeDerivation :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    letI := Module.compHom W (toPDCompletion E(A,k)).toRingHom
    DividedPowerDerivation ℤ E(A,k) (algebraMap ℤ E(A,k)) W :=
  letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
  letI := Module.compHom W (toPDCompletion E(A,k)).toRingHom
  lastDerivation A k (M := W) (slotBaseDerivation A k)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The PD derivation on the
factorial completion. Smoothness makes the base change of Ω finite projective. -/
@[expose] def slotPDDerivation :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    DividedPowerDerivation ℤ V(A,k) (algebraMap ℤ V(A,k)) W :=
  letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
  letI : Algebra.Smooth ℤ A.obj := A.property
  limitPDDerivation E(A,k) (M := W) (slotEnvelopeDerivation A k)

/-- Agreement of the completed partial derivation with its prescribed values. -/
theorem slotPDDerivation_of (x : E(A,k)) :
    slotPDDerivation A k (toPDCompletion E(A,k) x) = slotEnvelopeDerivation A k x := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  have : Algebra.Smooth ℤ A.obj := A.property
  exact limitDerivation_of E(A,k) (M := W) (slotEnvelopeDerivation A k) x

/-- On the completed image of a vertex, only the distinguished vertex contributes. -/
theorem slotPDDerivation_vertex (i : Fin (k+1)) (a : A.obj) :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    slotPDDerivation A k (toPDCompletion E(A,k) (vertex A i a)) =
      if i = Fin.last k then (1 : V(A,k)) ⊗ₜ[A.obj] D ℤ A.obj a else 0 := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  let _ := Module.compHom W (toPDCompletion E(A,k)).toRingHom
  rw [slotPDDerivation_of]
  exact lastDerivation_vertex A k (M := W) (slotBaseDerivation A k) i a

/-- Differentiating the distinguished scalar yields its ordinary differential. -/
theorem slotPDDerivation_star (a : A.obj) :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    slotPDDerivation A k (star A k a) = (1 : V(A,k)) ⊗ₜ[A.obj] D ℤ A.obj a :=
  (slotPDDerivation_vertex A k (Fin.last k) a).trans (ite_eq_left rfl)

end Construction

section Leibniz

private theorem connection_leibniz {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (δ : Derivation ℤ S (S ⊗[R] Ω[R⁄ℤ]))
    (h : ∀ a, δ (algebraMap R S a) = (1 : S) ⊗ₜ[R] D ℤ R a) (a : R) (x : S) :
    δ (a • x) = a • δ x + x ⊗ₜ[R] D ℤ R a := by
  rw [Algebra.smul_def, δ.leibniz, h, IsScalarTower.algebraMap_smul S,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Leibniz

section Connection

variable (A : SmoothZ) (k : ℕ)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Differentiation in the last copy
of the completed nerve, as a connection for that copy's scalar action. -/
@[expose] def slotConnection : Connection A.obj (slot A k) where
  toLinearMap :=
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    (slotPDDerivation A k).toDerivation.toLinearMap
  leibniz := by
    let : Algebra A.obj V(A,k) := (star A k).toAlgebra
    exact connection_leibniz (R := A.obj) (S := V(A,k)) (slotPDDerivation A k).toDerivation
      (slotPDDerivation_star A k)

/-- The connection is the underlying map of the completed PD derivation. -/
theorem slotConnection_apply (x : V(A,k)) :
    (slotConnection A k).toLinearMap x = slotPDDerivation A k x := rfl

/-- On the original envelope the connection is the partial PD derivation. -/
theorem slotConnection_of (x : E(A,k)) :
    (slotConnection A k).toLinearMap (toPDCompletion E(A,k) x) = slotEnvelopeDerivation A k x :=
  slotPDDerivation_of A k x

/-- Formula for the connection on every vertex, also in degree zero. -/
theorem slotConnection_vertex (i : Fin (k+1)) (a : A.obj) :
    (slotConnection A k).toLinearMap ((pdSystem E(A,k).dividedPowers).of (vertex A i a)) =
      if i = Fin.last k then
        (show slot A k from (1 : complete E(A,k))) ⊗ₜ[A.obj] D ℤ A.obj a else 0 :=
  slotPDDerivation_vertex A k i a

/-- On the last vertex the connection is the universal differential with unit coefficient. -/
theorem slotConnection_star (a : A.obj) :
    (slotConnection A k).toLinearMap (star A k a) =
      (show slot A k from (1 : complete E(A,k))) ⊗ₜ[A.obj] D ℤ A.obj a :=
  slotPDDerivation_star A k a

/-- Every earlier vertex is constant for the connection. -/
theorem slotConnection_vertex_ne_last (i : Fin (k+1)) (hi : i ≠ Fin.last k) (a : A.obj) :
    (slotConnection A k).toLinearMap ((pdSystem E(A,k).dividedPowers).of (vertex A i a)) = 0 :=
  (slotConnection_vertex A k i a).trans (ite_eq_right hi)

/-- The coefficient of a constant form is horizontal. -/
theorem slotConnection_one :
    (slotConnection A k).toLinearMap (1 : complete E(A,k)) = 0 := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  exact (slotPDDerivation A k).toDerivation.map_one_eq_zero

local notation "W" => (V(A,k) ⊗[A.obj] Ω[A.obj⁄ℤ])

/-- The coefficient connection is exactly the continuous extension of the
partial PD derivation on the envelope. -/
theorem slotConnection_eq_limitDerivation :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    letI : Algebra.Smooth ℤ A.obj := A.property
    (slotConnection A k).toLinearMap =
      (limitDerivation E(A,k) (M := W) (slotEnvelopeDerivation A k)).toLinearMap := rfl

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The divided-power chain rule
for the connection on the completed ideal. -/
theorem slotConnection_dpow (j : ℕ) (x : V(A,k)) (hx : x ∈ V(A,k).ideal) :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    (slotConnection A k).toLinearMap (V(A,k).dividedPowers.dpow (j+1) x) =
      V(A,k).dividedPowers.dpow j x • (show W from (slotConnection A k).toLinearMap x) := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  exact (slotPDDerivation A k).map_dpow (j+1) (Nat.succ_pos j) x hx

/-- Paper: ADII v1, Proposition 7.2.2, pp. 15–16. Precision at order `n+1`
suffices to compute the connection at order `n`. -/
theorem slotConnection_congr (n : ℕ) {x y : V(A,k)}
    (h : pdProjection E(A,k) (n+1) x = pdProjection E(A,k) (n+1) y) :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    (slotConnection A k).toLinearMap x ≡ (slotConnection A k).toLinearMap y
      [SMOD moduleLevel E(A,k) W n] := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  have : Algebra.Smooth ℤ A.obj := A.property
  exact limitDerivation_congr E(A,k) (M := W) (slotEnvelopeDerivation A k) n h

/-- Continuity for the original projection kernels and the induced module filtration. -/
theorem slotConnection_continuous :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    ModuleContinuous E(A,k) E(A,k) (N := W) (slotConnection A k).toLinearMap :=
  fun n ↦ ⟨n+1, fun _ _ ↦ slotConnection_congr A k n⟩

end Connection

section Semilinear

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R T] [Algebra S U] {f : R →+* S}

/-- The tensor map on one-forms is semilinear also over the coefficient rings. -/
private def mapOneForms (φ : T →+* U) (v : T →ₛₗ[f] U) (hv : ∀ x, v x = φ x) :
    (T ⊗[R] Ω[R⁄ℤ]) →ₛₗ[φ] (U ⊗[S] Ω[S⁄ℤ]) where
  toFun := TensorProduct.map v (Connection.mapKaehler f)
  map_add' := map_add _
  map_smul' t z := by
    induction z using TensorProduct.inductionOn with
    | tmul x ω =>
      rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, hv, hv, map_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

private theorem mapOneForms_D (φ : T →+* U) (v : T →ₛₗ[f] U) (hv : ∀ x, v x = φ x) (a : R) :
    mapOneForms φ v hv ((1 : T) ⊗ₜ[R] D ℤ R a) = (1 : U) ⊗ₜ[S] D ℤ S (f a) := by
  change TensorProduct.map v (Connection.mapKaehler f) _ = _
  rw [TensorProduct.map_tmul, hv, map_one, Connection.mapKaehler_D]

end Semilinear

section Comparison

variable {P Q : DividedPowerRing.{0}} {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module (pdCompletion P) M] [Module (pdCompletion Q) N]

/-- Restrict a semilinear map on completed modules along the canonical PD maps. -/
private def restrictCompletion (φ : P ⟶ Q) (F : M →ₛₗ[completionRingHom φ] N) :
    letI := Module.compHom M (toPDCompletion P).toRingHom
    letI := Module.compHom N (toPDCompletion Q).toRingHom
    M →ₛₗ[φ.toRingHom] N :=
  letI := Module.compHom M (toPDCompletion P).toRingHom
  letI := Module.compHom N (toPDCompletion Q).toRingHom
  { toFun := F
    map_add' := F.map_add
    map_smul' := fun a x ↦ by
      change F (toPDCompletion P a • x) = toPDCompletion Q (φ.toRingHom a) • F x
      rw [map_smulₛₗ, completionRingHom_of] }

end Comparison

section Naturality

variable {A B : SmoothZ} {k l : ℕ} (f : A ⟶ B) (u : Fin (k+1) → Fin (l+1))

/-- Simultaneous relabelling and change of smooth ring on the completed
coefficient modules, with the last factor acting on each side. -/
@[expose] def slotReindex (hlast : u (Fin.last k) = Fin.last l) :
    slot A k →ₛₗ[f.hom.hom] slot B l where
  toFun := map f u
  map_add' := map_add _
  map_smul' a x := by
    have hs : map f u (star A k a) = star B l (f.hom.hom a) :=
      (pdMap_of (reindex f u).isDPMorphism _).trans
        (congrArg (pdSystem E(B,l).dividedPowers).of
          ((reindex_vertex f u _ a).trans (congrArg (fun j ↦ vertex B j (f.hom.hom a)) hlast)))
    let z : complete E(A,k) := x
    change map f u (star A k a * z) = star B l (f.hom.hom a) * map f u z
    rw [map_mul, hs]

/-- The semilinear map acts by the completed map of the classical nerve. -/
theorem slotReindex_apply (hlast : u (Fin.last k) = Fin.last l) (x : slot A k) :
    slotReindex f u hlast x = map f u x := rfl

local notation "W₁" => (V(A,k) ⊗[A.obj] Ω[A.obj⁄ℤ])
local notation "W₂" => (V(B,l) ⊗[B.obj] Ω[B.obj⁄ℤ])

/-- The compatibility on the prescribed differentials passes first to the
ordinary PD envelopes and then to their completions. -/
private theorem slotPDDerivation_natural
    (hlast : u (Fin.last k) = Fin.last l)
    (hold : ∀ i, i ≠ Fin.last k → u i ≠ Fin.last l) :
    letI : Algebra A.obj V(A,k) := (star A k).toAlgebra
    letI : Algebra B.obj V(B,l) := (star B l).toAlgebra
    ∀ (F : W₁ →ₛₗ[completionRingHom (reindex f u)] W₂),
      (∀ a, F (slotBaseDerivation A k a) = slotBaseDerivation B l (f.hom.hom a)) →
      ∀ x : V(A,k), F (slotPDDerivation A k x) =
        slotPDDerivation B l (completionRingHom (reindex f u) x) := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  let : Algebra B.obj V(B,l) := (star B l).toAlgebra
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth ℤ B.obj := B.property
  intro F h x
  refine limitDerivation_natural (M := W₁) (N := W₂) (reindex f u) F
    (slotEnvelopeDerivation A k) (slotEnvelopeDerivation B l) ?_ x
  let _ := Module.compHom W₁ (toPDCompletion E(A,k)).toRingHom
  let _ := Module.compHom W₂ (toPDCompletion E(B,l)).toRingHom
  exact lastDerivation_natural f u hlast hold (restrictCompletion (reindex f u) F)
    (slotBaseDerivation A k) (slotBaseDerivation B l) h

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Simultaneously changing the
algebra and relabelling the vertices is horizontal whenever the last vertex
is preserved and every old vertex stays old. -/
theorem slotConnection_natural (hlast : u (Fin.last k) = Fin.last l)
    (hold : ∀ i, i ≠ Fin.last k → u i ≠ Fin.last l) :
    (slotConnection A k).IsHorizontal (slotConnection B l) (slotReindex f u hlast) := by
  let : Algebra A.obj V(A,k) := (star A k).toAlgebra
  let : Algebra B.obj V(B,l) := (star B l).toAlgebra
  let v : V(A,k) →ₛₗ[f.hom.hom] V(B,l) := slotReindex f u hlast
  let φ : V(A,k) →+* V(B,l) := completionRingHom (reindex f u)
  have hv (x : V(A,k)) : v x = φ x := rfl
  exact slotPDDerivation_natural f u hlast hold (mapOneForms φ v hv) (mapOneForms_D φ v hv)

/-- Horizontal relabellings in a fixed algebra. -/
theorem slotConnection_map (A : SmoothZ) (u : Fin (k+1) → Fin (l+1))
    (hlast : u (Fin.last k) = Fin.last l)
    (hold : ∀ i, i ≠ Fin.last k → u i ≠ Fin.last l) :
    (slotConnection A k).IsHorizontal (slotConnection A l) (slotMap A u hlast) :=
  slotConnection_natural (𝟙 A) u hlast hold

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Extending an arbitrary
relabelling of the old vertices by the identity on the last vertex is horizontal. -/
theorem slotConnection_old (A : SmoothZ) {n m : ℕ} (g : Fin (n+1) → Fin (m+1)) :
    (slotConnection A (n+1)).IsHorizontal (slotConnection A (m+1))
      (slotMap A (keepStar g) (by rw [keepStar, Fin.lastCases_last])) := by
  apply slotConnection_map
  intro i
  refine Fin.lastCases ?_ (fun j _ ↦ ?_) i
  · exact fun h ↦ (h rfl).elim
  · rw [keepStar, Fin.lastCases_castSucc]
    exact Fin.castSucc_ne_last _

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The last-slot connection is
natural for all maps of smooth rings in every degree. -/
theorem slotConnection_pull (k : ℕ) :
    (slotConnection A k).IsHorizontal (slotConnection B k) (slotPull f k) :=
  slotConnection_natural f (id : Fin (k+1) → _) rfl (fun _ h ↦ h)

end Naturality

section Constants

/-- Vanishing after a PD map persists under continuous extension. -/
private theorem limit_zero_on_image {P Q : DividedPowerRing.{0}} (φ : P ⟶ Q)
    {N : Type} [AddCommGroup N] [Module (pdCompletion Q) N]
    [Module.Finite (pdCompletion Q) N] [Module.Projective (pdCompletion Q) N]
    (d : letI := Module.compHom N (toPDCompletion Q).toRingHom
         DividedPowerDerivation ℤ Q (algebraMap ℤ Q) N)
    (h : ∀ a : P, d (φ.toRingHom a) = 0) (x : pdCompletion P) :
    limitDerivation Q d (completionRingHom φ x) = 0 := by
  refine Eq.symm (continuous_semilinear_compare
    (fun n ↦ ⟨n, completionRingHom_projection_zero φ n⟩)
    (0 : pdCompletion P →ₛₗ[completionRingHom φ] N)
    (f := fun _ ↦ (0 : pdCompletion P)) (fun n ↦ ⟨n, fun _ _ _ ↦ .refl _⟩)
    (limitDerivation_continuous Q d) ?_ x)
  intro a
  rw [completionRingHom_of, limitDerivation_of, h, LinearMap.zero_apply]

variable {A B : SmoothZ} {k l : ℕ}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The connection kills the
entire completed image of any relabelling avoiding the distinguished copy. -/
theorem slotConnection_zero_on_image (f : A ⟶ B) (u : Fin (k+1) → Fin (l+1))
    (hold : ∀ i, u i ≠ Fin.last l) (x : complete E(A,k)) :
    (slotConnection B l).toLinearMap (map f u x) = 0 := by
  let : Algebra B.obj V(B,l) := (star B l).toAlgebra
  have : Algebra.Smooth ℤ B.obj := B.property
  let N := V(B,l) ⊗[B.obj] Ω[B.obj⁄ℤ]
  refine limit_zero_on_image (reindex f u) (N := N) (slotEnvelopeDerivation B l) ?_ x
  let _ := Module.compHom N (toPDCompletion E(B,l)).toRingHom
  exact lastDerivation_zero_on_image f u hold (N := N) (slotBaseDerivation B l)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Adjoining the distinguished
copy makes every completed old coefficient horizontal. -/
theorem slotConnection_oldSlot (A : SmoothZ) (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    (slotConnection A (p+1)).toLinearMap (oldSlot A p x) = 0 := by
  rw [oldSlot_apply]
  exact slotConnection_zero_on_image (𝟙 A) Fin.castSucc Fin.castSucc_ne_last x

end Constants

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The last-slot connections with
their horizontal maps, given the vanishing of curvature on coefficients. -/
@[expose] def slotConnections (flat : ∀ A k, (slotConnection A k).IsFlat) : SlotConnections where
  conn := slotConnection
  flat := flat
  one := slotConnection_one
  old A := slotConnection_old A
  pull f := slotConnection_pull f

end Masullo.ADII.Affine.ClassicalCech
