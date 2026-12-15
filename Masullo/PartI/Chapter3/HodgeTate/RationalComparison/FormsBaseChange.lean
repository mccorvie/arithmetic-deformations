module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NaturalForms
import StacksFrontier.Homology.PseudoCoherent.Relative.Composition
import StacksFrontier.RingTheory.DeRham.Basic

/-!
# Scalar extension of the affine de Rham diagram

ADII v1, Theorem 10.5.1, p. 37 (`thm:hab-rat`, lines 2906–2925).
Complete, Theorem I.3.1.3.1, p. 76 (`1:thm:hab-rat`, lines 5596–5625).

At order one the integral comparison has target `Affine.deRham`. We identify
its termwise extension to `k` with relative forms on `k ⊗[ℤ] A`. This step
works over every commutative ring.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.NaturalForms

open CategoryTheory Masullo.ADII.Affine KaehlerDifferential
open exteriorPower (ιMulti)
open scoped TensorProduct ChangeOfRings

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Ext[" k "]" => ModuleCat.extendScalars (algebraMap ℤ k)

variable (k : Type) [CommRing k]

section Forms

variable (A B : Type) [CommRing A] [CommRing B] [Algebra k B] [Algebra A B]

/-- Apply the Kähler map for the square over `ℤ → k` in each slot. -/
private def wedgeMap (n : ℕ) : ⋀[A]^n (Ω[A⁄ℤ]) →ₗ[A] ⋀[B]^n (Ω[B⁄k]) :=
  exteriorPower.alternatingMapLinearEquiv
    (({ (ιMulti B n (M := Ω[B⁄k])).toMultilinearMap.restrictScalars A with
        map_eq_zero_of_eq' := fun v _ _ h hij => (ιMulti B n).map_eq_zero_of_eq v h hij } :
      Ω[B⁄k] [⋀^Fin n]→ₗ[A] ⋀[B]^n (Ω[B⁄k])).compLinearMap (map ℤ k A B))

private theorem wedgeMap_ιMulti (n : ℕ) (v : Fin n → Ω[A⁄ℤ]) :
    wedgeMap k A B n (ιMulti A n v) = ιMulti B n (fun i => map ℤ k A B (v i)) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

variable [Algebra.IsPushout ℤ k A B]

private theorem wedgeMap_baseChange (n : ℕ) :
    IsBaseChange k ((wedgeMap k A B n).restrictScalars ℤ) :=
  (isBaseChange_exteriorPower_and_deRhamDifferential_comm (wedgeMap k A B)
    (wedgeMap_ιMulti k A B)).1 n

private theorem wedgeMap_d (n : ℕ) (v : ⋀[A]^n (Ω[A⁄ℤ])) :
    wedgeMap k A B (n + 1) (deRhamDifferential n v) =
      deRhamDifferential n (wedgeMap k A B n v) :=
  (isBaseChange_exteriorPower_and_deRhamDifferential_comm (wedgeMap k A B)
    (wedgeMap_ιMulti k A B)).2 n v

private def termIso (n : ℕ) :
    Ext[k].obj ((deRhamComplex ℤ A).X n) ≅ (deRhamComplex k B).X n :=
  PseudoCoherence.extendScalarsAlgebraMapObjIso ((deRhamComplex ℤ A).X n) ≪≫
    (wedgeMap_baseChange k A B n).equiv.toModuleIso

private theorem termIso_tmul (n : ℕ) (s : k) (v : ⋀[A]^n (Ω[A⁄ℤ])) :
    (termIso k A B n).hom (s ⊗ₜ[ℤ, algebraMap ℤ k] v) = s • wedgeMap k A B n v :=
  (wedgeMap_baseChange k A B n).equiv_tmul s v

private theorem termIso_comm (n : ℕ) :
    (termIso k A B n).hom ≫ (deRhamComplex k B).d n (n + 1) =
      Ext[k].map ((deRhamComplex ℤ A).d n (n + 1)) ≫ (termIso k A B (n + 1)).hom := by
  rw [deRhamComplex_d, deRhamComplex_d]
  refine ModuleCat.ExtendScalars.hom_ext fun v => ?_
  have h (p : ℕ) (w : ⋀[A]^p (Ω[A⁄ℤ])) :=
    (termIso_tmul k A B p 1 w).trans (one_smul k _)
  exact (congrArg (deRhamDifferential (A := k) (B := B) n) (h n v)).trans
    ((wedgeMap_d k A B n v).symm.trans (h (n + 1) (deRhamDifferential n v)).symm)

end Forms

local notation "DR[" k "]" =>
  (deRham ⋙ Functor.mapHomologicalComplex Ext[k] (ComplexShape.up ℕ))

section

attribute [local instance] Algebra.TensorProduct.rightAlgebra

-- The abstract square uses the integer algebra of a ring. On the tensor
-- product this agrees with the algebra obtained from its left factor.
private theorem tensor_pushout (A : Type) [CommRing A] :
    letI : Algebra ℤ (k ⊗[ℤ] A) := Ring.toIntAlgebra _
    Algebra.IsPushout ℤ k A (k ⊗[ℤ] A) := by
  convert (TensorProduct.isPushout (R := ℤ) (S := k) (T := A)) using 1
  exact Subsingleton.elim _ _

attribute [local instance] tensor_pushout

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. At order one, identify
the scalar extension of the integral de Rham complex with the complex of
relative forms over `k`. -/
def baseChangeIso (A : SmoothZ) :
    DR[k].obj A ≅ deRhamComplexOver k A :=
  HomologicalComplex.Hom.isoOfComponents (termIso k A.obj (k ⊗[ℤ] A.obj)) (by
    rintro n _ (rfl : n + 1 = _)
    exact termIso_comm k A.obj (k ⊗[ℤ] A.obj) n)

/-- The comparison sends a scalar times an integral elementary wedge to
the same wedge after applying `a ↦ 1 ⊗ a`, with coefficient `s ⊗ b`. -/
theorem baseChangeIso_hom_tmul (A : SmoothZ) (n : ℕ) (s : k) (b : A.obj)
    (x : Fin n → A.obj) :
    (baseChangeIso k A).hom.f n
        (s ⊗ₜ[ℤ, algebraMap ℤ k] (b • ιMulti A.obj n (fun i => D ℤ A.obj (x i)))) =
      (s ⊗ₜ[ℤ] b) • ιMulti (k ⊗[ℤ] A.obj) n
        (fun i => D k (k ⊗[ℤ] A.obj) ((1 : k) ⊗ₜ[ℤ] x i)) := by
  refine (termIso_tmul k A.obj (k ⊗[ℤ] A.obj) n s
    (b • ιMulti A.obj n (fun i => D ℤ A.obj (x i)))).trans ?_
  rw [map_smul, wedgeMap_ιMulti, ← algebraMap_smul (k ⊗[ℤ] A.obj) b, ← smul_assoc]
  simp only [map_D, Algebra.TensorProduct.right_algebraMap_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
  rfl

end

section Naturality

variable {A B : SmoothZ}

/-- It suffices to compare the two maps on one-tensors of integral generators.
The adjunction first removes extension of scalars, leaving an equality on the
integral exterior power. -/
private theorem naturality (f : A ⟶ B) (v : deRhamComplexOver k A ⟶ deRhamComplexOver k B)
    (hv : let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
          ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
            v.f n (b • ιMulti (k ⊗[ℤ] A.obj) n (fun i => D k (k ⊗[ℤ] A.obj) (x i))) =
              g b • ιMulti (k ⊗[ℤ] B.obj) n (fun i => D k (k ⊗[ℤ] B.obj) (g (x i)))) :
    DR[k].map f ≫ (baseChangeIso k B).hom = (baseChangeIso k A).hom ≫ v := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ((ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ k)).homEquiv
    ((deRhamComplex ℤ A.obj).X n) ((deRhamComplexOver k B).X n)).injective ?_
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
    (D ℤ A.obj) (span_range_derivation ℤ A.obj) n) ?_
  rintro _ ⟨b, rfl⟩
  let x (i : Fin n) := b i.succ
  let t (z : (deRhamComplex ℤ B.obj).X n) :=
    (baseChangeIso k B).hom.f n ((1 : k) ⊗ₜ[ℤ, algebraMap ℤ k] z)
  exact ((congrArg t (deRhamMap_smul_ιMulti_D f n (b 0) x)).trans
    (baseChangeIso_hom_tmul k B n 1 (f.hom.hom (b 0)) (fun i => f.hom.hom (x i)))).trans
      ((congrArg (v.f n) (baseChangeIso_hom_tmul k A n 1 (b 0) x)).trans
        (hv n ((1 : k) ⊗ₜ[ℤ] b 0) (fun i => (1 : k) ⊗ₜ[ℤ] x i))).symm

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Take the functor in
`exists_D` to be the termwise extension of `Affine.deRham`. Under
`baseChangeIso` every arrow acts by pullback on the coefficient and every
argument of a differential, including arbitrary elements of the tensor product. -/
theorem baseChangeIso_map (f : A ⟶ B) :
    let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
    let v := (baseChangeIso k A).inv ≫ DR[k].map f ≫ (baseChangeIso k B).hom
    ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
      v.f n (b • ιMulti (k ⊗[ℤ] A.obj) n (fun i => D k (k ⊗[ℤ] A.obj) (x i))) =
        g b • ιMulti (k ⊗[ℤ] B.obj) n (fun i => D k (k ⊗[ℤ] B.obj) (g (x i))) := by
  obtain ⟨F, ω, h⟩ := exists_D k
  have e := naturality k f ((ω A).inv ≫ F.map f ≫ (ω B).hom) (h f)
  dsimp only
  rw [e, Iso.inv_hom_id_assoc]
  exact h f

end Naturality

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The scalar extension of the
integral diagram is naturally isomorphic to any diagram with the object
identifications and pullback formula of `exists_D`. Its component at `A`
is `baseChangeIso k A` followed by the inverse of `ω A`. -/
@[expose] def baseChangeNatIso (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
    (ω : ∀ A, F.obj A ≅ deRhamComplexOver k A)
    (h : ∀ {A B : SmoothZ} (f : A ⟶ B),
      let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
      let v := (ω A).inv ≫ F.map f ≫ (ω B).hom
      ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
        v.f n (b • ιMulti (k ⊗[ℤ] A.obj) n (fun i => D k (k ⊗[ℤ] A.obj) (x i))) =
          g b • ιMulti (k ⊗[ℤ] B.obj) n (fun i => D k (k ⊗[ℤ] B.obj) (g (x i)))) :
    DR[k] ≅ F :=
  NatIso.ofComponents (fun A => baseChangeIso k A ≪≫ (ω A).symm) (by
    intro A B f
    have e := naturality k f ((ω A).inv ≫ F.map f ≫ (ω B).hom) (h f)
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, e]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])

end Masullo.ADII.Hab.NaturalForms
