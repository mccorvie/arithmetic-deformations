module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! Complete I.3.5.3.1, p. 102. The module and ring versions of
termwise completion agree on extension of the coefficient ideal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory ModuleCat

variable {R : Type} [CommRing R] (I : Ideal R)

/-- Termwise completion of modules along the coefficient ideal. -/
@[expose] def complete : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (AdicCompletion I M)
  map f := ofHom ((AdicCompletion.map I f.hom).restrictScalars R)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (AdicCompletion.map_id I M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (AdicCompletion.map_comp I f.hom g.hom).symm

instance completeAdditive : (complete I).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun φ => φ x) (map_add (AdicCompletion.map I) f.hom g.hom)

/-- For a finitely generated ideal, maps between completions are
determined by their restrictions to the uncompleted source. -/
theorem complete_ext (hI : I.FG) {M N : ModuleCat.{0} R}
    {f g : (complete I).obj M ⟶ (complete I).obj N}
    (h : ∀ x : M, f (AdicCompletion.of I M x) = g (AdicCompletion.of I M x)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : AdicCompletion I M)
  apply AdicCompletion.ext
  intro n
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((x : AdicCompletion I M).val n)
  have hx : (x : AdicCompletion I M) - AdicCompletion.of I M v ∈ I ^ n • (⊤ : Submodule R (AdicCompletion I M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hv.symm
  have ht (k : (complete I).obj M ⟶ (complete I).obj N) :
      (k x : AdicCompletion I N).val n = (k (AdicCompletion.of I M v) : AdicCompletion I N).val n := by
    let l : AdicCompletion I M →ₗ[R] AdicCompletion I N := k.hom
    have hmem : l ((x : AdicCompletion I M) - AdicCompletion.of I M v) ∈ I ^ n • (⊤ : Submodule R (AdicCompletion I N)) := by
      exact Submodule.smul_comap_le_comap_smul l ⊤ (I ^ n)
        (by rw [Submodule.comap_top]; exact hx)
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker,
      map_sub, map_sub, sub_eq_zero] at hmem
    exact hmem
  exact (ht f).trans ((congrArg (fun z : AdicCompletion I N => z.val n) (h v)).trans (ht g).symm)

section Extended

variable (B : Type) [CommRing B] [Algebra R B]

/-- Compare coordinates in the two completions by restriction of scalars.
This specializes the coordinate construction of TauCeti's
`AdicCompletion.mapAlgebraMapLinearEquiv` to an explicitly given ideal. -/
private def coordinate (J : Ideal B) (hJ : I.map (algebraMap R B) = J) (n : ℕ) :
    (B ⧸ (I ^ n • ⊤ : Submodule R B)) ≃ₗ[R] (B ⧸ (J ^ n • ⊤ : Submodule B B)) :=
  Submodule.quotEquivOfEqRestrictScalars _ _ (by
    rw [← hJ, ← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
      Submodule.restrictScalars_top])

/-- Scalar restriction identifies the completion of the underlying
module with the completion for the extended ideal. -/
def extended (J : Ideal B) (hJ : I.map (algebraMap R B) = J) :
    AdicCompletion I B ≃ₗ[R] AdicCompletion J B where
  toFun x := ⟨fun n => coordinate I B J hJ n (x.val n), fun {m n} h => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    dsimp only
    rw [← x.property h, ← hb]
    have hi : AdicCompletion.transitionMap I B h (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk b := rfl
    have hj : AdicCompletion.transitionMap J B h (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk b := rfl
    simp only [coordinate, Submodule.quotEquivOfEqRestrictScalars_mk, hi, hj]⟩
  invFun x := ⟨fun n => (coordinate I B J hJ n).symm (x.val n), fun {m n} h => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    dsimp only
    rw [← x.property h, ← hb]
    have hi : AdicCompletion.transitionMap I B h (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk b := rfl
    have hj : AdicCompletion.transitionMap J B h (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk b := rfl
    simp only [coordinate, Submodule.quotEquivOfEqRestrictScalars_symm_mk, hi, hj]⟩
  map_add' x y := AdicCompletion.ext fun n => map_add (coordinate I B J hJ n) _ _
  map_smul' r x := AdicCompletion.ext fun n => map_smul (coordinate I B J hJ n) _ _
  left_inv x := AdicCompletion.ext fun n => (coordinate I B J hJ n).symm_apply_apply _
  right_inv x := AdicCompletion.ext fun n => (coordinate I B J hJ n).apply_symm_apply _

/-- On ordinary elements the comparison is the canonical ring map. -/
theorem extended_of (J : Ideal B) (hJ : I.map (algebraMap R B) = J) (x : B) :
    extended I B J hJ (AdicCompletion.of I B x) = algebraMap B (AdicCompletion J B) x := by
  apply AdicCompletion.ext
  intro n
  exact Submodule.quotEquivOfEqRestrictScalars_mk _ _ _ x

end Extended
end Masullo.ADII.Scholze.ToricNerve
