module

public import StacksFrontier.RingTheory.DeRham.Complex
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Maps on ordinary de Rham forms for the smooth retract of the root algebra.
The base of the source need only map to elements killed by the target
derivation. In particular the two maps of a retraction can use different
rings of constants. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateSmoothCartier

open KaehlerDifferential exteriorPower

universe u

section Maps

variable (S T : Type u) {A B : Type u} [CommRing S] [CommRing T] [CommRing A] [CommRing B]
    [Algebra S A] [Algebra T B]

private def along [Algebra A B] [Algebra S B] [IsScalarTower S A B]
    (h : ∀ s, D T B (algebraMap S B s) = 0) : Derivation S A Ω[B⁄T] where
  toFun a := D T B (algebraMap A B a)
  map_add' a b := by rw [map_add, map_add]
  map_smul' s a := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      Derivation.leibniz, h, smul_zero, add_zero, algebraMap_smul]
    rfl
  map_one_eq_zero' := by
    change D T B (algebraMap A B 1) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    change D T B (algebraMap A B (a * b)) = _
    rw [map_mul, Derivation.leibniz, algebraMap_smul, algebraMap_smul]
    rfl

variable (f : A →+* B)

/-- A map of relative forms along a homomorphism taking base elements
to constants. The homomorphism need not act between the bases. -/
def mapForms (hf : ∀ s, D T B (f (algebraMap S A s)) = 0) (j : ℕ) :
    (⋀[A]^j Ω[A⁄S]) →+ (⋀[B]^j Ω[B⁄T]) :=
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra S B := (f.comp (algebraMap S A)).toAlgebra
  let _ : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  (mapTower (S := B) j (along S T (A := A) (B := B) hf).liftKaehlerDifferential).toAddMonoidHom

/-- Scalar action on the induced map of forms. -/
theorem mapForms_smul (hf : ∀ s, D T B (f (algebraMap S A s)) = 0) (j : ℕ)
    (a : A) (ω : ⋀[A]^j Ω[A⁄S]) :
    mapForms S T f hf j (a • ω) = f a • mapForms S T f hf j ω := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra S B := (f.comp (algebraMap S A)).toAlgebra
  let _ : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := mapTower (S := B) j (along S T (A := A) (B := B) hf).liftKaehlerDifferential
  exact (g.map_smul a ω).trans (algebraMap_smul B a (g ω)).symm

/-- The induced map carries a wedge of multiples of exact differentials
to the corresponding wedge in the target. -/
theorem mapForms_wedge (hf : ∀ s, D T B (f (algebraMap S A s)) = 0) (j : ℕ)
    (c v : Fin j → A) :
    mapForms S T f hf j (ιMulti A j (fun i => c i • D S A (v i))) =
      ιMulti B j (fun i => f (c i) • D T B (f (v i))) := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra S B := (f.comp (algebraMap S A)).toAlgebra
  let _ : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let δ := along S T (A := A) (B := B) hf
  change mapTower (S := B) j δ.liftKaehlerDifferential _ = _
  rw [mapTower_ιMulti]
  apply congrArg (ιMulti B j)
  funext i
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  exact (algebraMap_smul B (c i) (δ (v i))).symm

private theorem mapForms_exact (hf : ∀ s, D T B (f (algebraMap S A s)) = 0) (j : ℕ)
    (v : Fin j → A) :
    mapForms S T f hf j (ιMulti A j (fun i => D S A (v i))) =
      ιMulti B j (fun i => D T B (f (v i))) := by
  simpa only [map_one, one_smul] using mapForms_wedge S T f hf j (fun _ => 1) v

private theorem forms_ext {M : Type u} [AddCommGroup M] (j : ℕ)
    (F G : (⋀[A]^j Ω[A⁄S]) →+ M)
    (h : ∀ b : Fin (j+1) → A, F (b 0 • ιMulti A j (fun i => D S A (b i.succ))) =
      G (b 0 • ιMulti A j (fun i => D S A (b i.succ)))) :
    ∀ ω, F ω = G ω := by
  have he : F.toIntLinearMap = G.toIntLinearMap := by
    refine LinearMap.ext_on (_root_.Crystalline.span_range_smul_ιMulti_eq_top
      (R := ℤ) (D S A) (span_range_derivation S A) j) ?_
    rintro _ ⟨b, rfl⟩
    exact h b
  exact LinearMap.congr_fun he

/-- The map on relative forms commutes with the ordinary de Rham differential. -/
theorem mapForms_d (hf : ∀ s, D T B (f (algebraMap S A s)) = 0) (j : ℕ)
    (ω : ⋀[A]^j Ω[A⁄S]) :
    mapForms S T f hf (j+1) (deRhamDifferential j ω) =
      deRhamDifferential j (mapForms S T f hf j ω) := by
  refine forms_ext S j ((mapForms S T f hf (j+1)).comp
      (deRhamDifferential (A := S) (B := A) j).toAddMonoidHom)
    ((deRhamDifferential (A := T) (B := B) j).toAddMonoidHom.comp (mapForms S T f hf j))
    (fun b => ?_) ω
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    deRhamDifferential_smul_ιMulti_D, mapForms_smul, mapForms_exact]
  exact (deRhamDifferential_smul_ιMulti_D (A := T) j (fun i => f (b i))).symm

/-- A retraction on algebras induces a retraction on forms in every degree
as soon as both homomorphisms preserve differential constants. -/
theorem mapForms_retract (g : B →+* A)
    (hf : ∀ s, D T B (f (algebraMap S A s)) = 0)
    (hg : ∀ t, D S A (g (algebraMap T B t)) = 0)
    (h : Function.LeftInverse g f) (j : ℕ) (ω : ⋀[A]^j Ω[A⁄S]) :
    mapForms T S g hg j (mapForms S T f hf j ω) = ω := by
  refine forms_ext S j ((mapForms T S g hg j).comp (mapForms S T f hf j))
    (AddMonoidHom.id _) (fun b => ?_) ω
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, mapForms_smul, mapForms_exact, h _]

end Maps

end Masullo.ADIV.PrimeComparison.HodgeTateSmoothCartier
