module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Distinguished
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Transport

/-! Flatness and coface identities of the actual connection. Test curvature
as a PD derivation on the tensor vertices, then use continuity. -/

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

theorem connection_flat (n : ℕ) : (connection F E n).IsFlat := by
  let δ := distinguishedD F E n
  let c := connection F E n
  have h : ∀ x, c.toLinearMap x = δ x := fun _ => rfl
  refine c.isFlat_of_limitDerivation (envelopeD F E n) rfl (fun a => ?_)
  rw [← c.curvaturePDDerivation_apply δ h]
  refine (identity F E).zero_on_completion _ (fun i x => ?_) a
  rw [Connection.curvaturePDDerivation_apply]
  by_cases hi : i = Fin.last n
  · subst i
    exact c.curvature_algebraMap δ h x
  · exact c.curvature_eq_zero_of_horizontal ((distinguishedD_vertex F E n i x).trans
      (ite_eq_right hi))

private def beforeLinear (n : ℕ) (i : Fin (n+1)) : P(n) →ₗ[E.obj] P(n+1) := before F E n i

private def beforeMap (n : ℕ) (i : Fin (n+1)) :
    W(n) →ₛₗ[completionRingHom s(n,i.castSucc)] W(n+1) where
  toFun := (beforeLinear F E n i).rTensor (KaehlerDifferential R E.obj)
  map_add' := map_add _
  map_smul' a z := by
    change P(n) at a
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul x w =>
      change ((beforeLinear F E n i).rTensor _) (a • (x ⊗ₜ[E.obj] w)) =
        (completionRingHom s(n,i.castSucc) a : P(n+1)) •
          ((beforeLinear F E n i).rTensor _) (x ⊗ₜ[E.obj] w)
      erw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul']
      exact congrArg (fun y : P(n+1) => y ⊗ₜ[E.obj] w) (map_mul (completionRingHom s(n,i.castSucc)) a x)

/-- Cofaces before the last copy preserve the connection. -/
theorem connection_before (n : ℕ) (i : Fin (n+1)) (x : V(E,n)) :
    ((before F E n i).rTensor (KaehlerDifferential R E.obj))
        ((connection F E n).toLinearMap x) =
      (connection F E (n+1)).toLinearMap (before F E n i x) := by
  let θ := SimplexCategory.δ i.castSucc
  refine (identity F E).transport (Presentation.substitution (identity F E).refl θ.toOrderHom)
    (beforeMap F E n i) (envelopeD F E n) (envelopeD F E (n+1)) ?_ x
  intro j a
  erw [Presentation.substitution_vertex, envelopeD_vertex, envelopeD_vertex]
  change _ = if i.castSucc.succAbove j = Fin.last (n+1) then
    (1 : P(n+1)) ⊗ₜ[E.obj] D R E.obj a else 0
  by_cases hj : j = Fin.last n
  · rw [ite_eq_left hj, ite_eq_left (hj.symm ▸ Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i))]
    exact congrArg (fun y : P(n+1) => y ⊗ₜ[E.obj] D R E.obj a)
      (map_one (completionRingHom s(n,i.castSucc)))
  · rw [ite_eq_right hj, ite_eq_right (Fin.succAbove_ne_last _ hj), map_zero]

/-- The coface omitting the distinguished copy has horizontal image. -/
theorem connection_old (n : ℕ) (x : V(E,n)) :
    (connection F E (n+1)).toLinearMap (old F E n x) = 0 := by
  let θ := SimplexCategory.δ (Fin.last (n+1))
  let φ := Presentation.substitution (identity F E).refl θ.toOrderHom
  refine Eq.symm ((identity F E).transport φ
    (0 : W(n) →ₛₗ[completionRingHom φ] W(n+1))
    (envelopeD F E n) (envelopeD F E (n+1)) ?_ x)
  intro j a
  dsimp only [φ]
  erw [Presentation.substitution_vertex, envelopeD_vertex F E (n+1)]
  exact (ite_eq_right (show (Fin.last (n+1)).succAbove j ≠ Fin.last (n+1) by
    rw [Fin.succAbove_last_apply]
    exact Fin.castSucc_ne_last _)).symm

end Masullo.ADII.Scholze.SpecialComparison
