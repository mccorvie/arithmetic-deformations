module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Basic

/-! ADII 9.3.1, p. 27. Complete I.3.5.5.1, p. 108. Test the ordinary
formal diagonal by independent displacements. The wedge and square-zero
step are adapted from ADIV Sec5b_CrystallineForms_Jets. Here the
induction tracks a nilpotent ideal and needs no factorial regularity. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open TrivSqZeroExt
open scoped TensorProduct

universe u

section Wedge

variable {L M T : Type u} [CommRing L] [AddCommGroup M] [Module L M]
    [AddCommGroup T] [Module L T] {n : ℕ}

private def prepend (l : T →ₗ[L] ⋀[L]^n M) :
    T ⊗[L] M →ₗ[L] ⋀[L]^(n+1) M :=
  TensorProduct.lift (LinearMap.mk₂ L (fun t m =>
    ⟨ExteriorAlgebra.ι L m * (l t : ExteriorAlgebra L M), by
      have h : ExteriorAlgebra.ι L m ∈ ⋀[L]^1 M := by
        simpa only [pow_one] using LinearMap.mem_range_self (ExteriorAlgebra.ι L) m
      rw [add_comm]
      exact SetLike.mul_mem_graded h (l t).property⟩)
    (fun a b m => Subtype.ext (by simp only [map_add, Submodule.coe_add, mul_add]))
    (fun r t m => Subtype.ext (by simp only [map_smul, Submodule.coe_smul_of_tower,
      mul_smul_comm]))
    (fun t a b => Subtype.ext (by simp only [map_add, Submodule.coe_add, add_mul]))
    (fun r t m => Subtype.ext (by simp only [map_smul, Submodule.coe_smul_of_tower,
      smul_mul_assoc])))

private theorem prepend_apply (l : T →ₗ[L] ⋀[L]^n M) (t : T)
    (w : Fin (n+1) → M) (h : l t = exteriorPower.ιMulti L n (fun i => w i.succ)) :
    prepend l (t ⊗ₜ[L] w 0) = exteriorPower.ιMulti L (n+1) w := by
  apply Subtype.ext
  change ExteriorAlgebra.ι L (w 0) * (l t : ExteriorAlgebra L M) = _
  rw [h, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply]
  rfl

end Wedge

section Extension

variable {S L T : Type u} [CommRing S] [CommRing L] [CommRing T]
    [Algebra S L] [Algebra L T] [Algebra S T] [IsScalarTower S L T]

local notation "Ω" => KaehlerDifferential S L
local notation "M" => T ⊗[L] Ω
local notation "J" => TrivSqZeroExt T M
local notation "D" => KaehlerDifferential.D S L

private instance tensorCentral : IsCentralScalar T M := by
  constructor
  intro r z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | tmul t m =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    exact congrArg (fun a => a ⊗ₜ[L] m) (mul_comm t r)

private def displaced : L →ₐ[S] J where
  toFun x := ⟨algebraMap L T x, 1 ⊗ₜ[L] D x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change (1 : T) ⊗ₜ[L] D 0 = 0
    rw [map_zero, TensorProduct.tmul_zero])
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change (1 : T) ⊗ₜ[L] D 1 = 0
    rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero])
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (by
    change (1 : T) ⊗ₜ[L] D (x+y) = (1 : T) ⊗ₜ[L] D x + (1 : T) ⊗ₜ[L] D y
    rw [map_add, TensorProduct.tmul_add])
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change (1 : T) ⊗ₜ[L] D (x*y) =
      algebraMap L T x • ((1 : T) ⊗ₜ[L] D y) + MulOpposite.op (algebraMap L T y) • ((1 : T) ⊗ₜ[L] D x)
    rw [op_smul_eq_smul, Derivation.leibniz, TensorProduct.tmul_add, algebraMap_smul, algebraMap_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul])
  commutes' x := TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply S L T x).symm (by
    change (1 : T) ⊗ₜ[L] D (algebraMap S L x) = 0
    rw [Derivation.map_algebraMap, TensorProduct.tmul_zero])

private theorem displaced_prod {n : ℕ} (v : Fin n → L →ₐ[S] T)
    (l : T →ₗ[L] ⋀[L]^n Ω)
    (hl : ∀ y : Fin n → L, l (∏ i, v i (y i)) = exteriorPower.ιMulti L n (fun i => D (y i)))
    (y : Fin (n+1) → L) :
    let w : Fin (n+1) → L →ₐ[S] J := Fin.cons displaced
      (fun i => (inlAlgHom S T M).comp (v i))
    prepend l (snd (∏ i, w i (y i))) =
      exteriorPower.ιMulti L (n+1) (fun i => D (y i)) := by
  intro w
  let t := ∏ i, v i (y i.succ)
  have h : ∏ i : Fin n, w i.succ (y i.succ) = inl t := by
    change _ = (inlHom T M) (∏ i, v i (y i.succ))
    rw [map_prod]
    rfl
  rw [Fin.prod_univ_succ, h, mul_comm, inl_mul_eq_smul, snd_smul]
  change prepend l (t • ((1 : T) ⊗ₜ[L] D (y 0))) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact prepend_apply l t (fun i => D (y i)) (hl _)


private theorem nilpotent_preimage (I : Ideal T) (hI : IsNilpotent I) :
    IsNilpotent (I.comap (fstHom T T M)) := by
  obtain ⟨n, hn⟩ := hI
  have hle : I.comap (fstHom T T M) ^ n ≤ kerIdeal T M := by
    rw [kerIdeal, ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    exact bot_unique ((Ideal.pow_right_mono Ideal.map_comap_le _).trans hn.le)
  refine ⟨n*2, ?_⟩
  rw [pow_mul]
  exact bot_unique ((Ideal.pow_right_mono hle _).trans (kerIdeal_sq T M).le)

/-- Vertex zero is constant. Each other vertex has one independent
square-zero increment. On a product, the top coefficient followed by
alternation extracts the ordered wedge, with no factorial factor. -/
theorem infinitesimalVertices (S L : Type u) [CommRing S] [CommRing L] [Algebra S L] (n : ℕ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra L T) (_ : Algebra S T)
      (_ : IsScalarTower S L T)
      (v : Fin n → L →ₐ[S] T) (l : T →ₗ[L] ⋀[L]^n (KaehlerDifferential S L)),
      (∃ I : Ideal T, IsNilpotent I ∧ ∀ i z, v i z - algebraMap L T z ∈ I) ∧
      ∀ y : Fin n → L, l (∏ i, v i (y i)) =
        exteriorPower.ιMulti L n (fun i => KaehlerDifferential.D S L (y i)) := by
  induction n with
  | zero =>
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Fin.elim0,
      (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm.toLinearMap,
      ⟨⊥, ⟨1, by rw [pow_one]; rfl⟩, fun i => Fin.elim0 i⟩, fun y => ?_⟩
    apply (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm_apply_eq.mpr
    rw [exteriorPower.zeroEquiv_ιMulti, Fin.prod_univ_zero]
  | succ n ih =>
    obtain ⟨T, _, _, _, _, v, l, ⟨I,hI,hv⟩, hl⟩ := ih
    let U := T ⊗[L] KaehlerDifferential S L
    refine ⟨TrivSqZeroExt T U, inferInstance, inferInstance, inferInstance, inferInstance,
      Fin.cons displaced (fun i => (inlAlgHom S T U).comp (v i)),
      (prepend l).comp ((sndHom T U).restrictScalars L),
      ⟨I.comap (fstHom T T U), nilpotent_preimage I hI, ?_⟩, displaced_prod v l hl⟩
    intro i z
    cases i using Fin.cases with
    | zero =>
      change algebraMap L T z - algebraMap L T z ∈ I
      rw [sub_self]
      exact Ideal.zero_mem _
    | succ j => exact hv j z

/-- For the integral precision comparison, each displacement separately
has square zero. This controls the images of divided powers without
requiring the cochain degree factorial to be a unit. -/
theorem squareZeroVertices (S L : Type u) [CommRing S] [CommRing L] [Algebra S L] (n : ℕ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra L T) (_ : Algebra S T)
      (_ : IsScalarTower S L T)
      (v : Fin n → L →ₐ[S] T) (l : T →ₗ[L] ⋀[L]^n (KaehlerDifferential S L)),
      (∃ I : Ideal T, IsNilpotent I ∧ ∀ i z, v i z - algebraMap L T z ∈ I) ∧
      (∀ i z, (v i z - algebraMap L T z) ^ 2 = 0) ∧
      ∀ y : Fin n → L, l (∏ i, v i (y i)) =
        exteriorPower.ιMulti L n (fun i => KaehlerDifferential.D S L (y i)) := by
  induction n with
  | zero =>
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Fin.elim0,
      (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm.toLinearMap,
      ⟨⊥, ⟨1, by rw [pow_one]; rfl⟩, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, fun y => ?_⟩
    apply (exteriorPower.zeroEquiv L (KaehlerDifferential S L)).symm_apply_eq.mpr
    rw [exteriorPower.zeroEquiv_ιMulti, Fin.prod_univ_zero]
  | succ n ih =>
    obtain ⟨T, _, _, _, _, v, l, ⟨I,hI,hv⟩, hs, hl⟩ := ih
    let U := T ⊗[L] KaehlerDifferential S L
    refine ⟨TrivSqZeroExt T U, inferInstance, inferInstance, inferInstance, inferInstance,
      Fin.cons displaced (fun i => (inlAlgHom S T U).comp (v i)),
      (prepend l).comp ((sndHom T U).restrictScalars L),
      ⟨I.comap (fstHom T T U), nilpotent_preimage I hI, ?_⟩, ?_, displaced_prod v l hl⟩
    · intro i z
      cases i using Fin.cases with
      | zero =>
        change algebraMap L T z - algebraMap L T z ∈ I
        rw [sub_self]
        exact Ideal.zero_mem _
      | succ j => exact hv j z
    · intro i z
      cases i using Fin.cases with
      | zero =>
        let x := displaced (S := S) (L := L) (T := T) z - algebraMap L (TrivSqZeroExt T U) z
        have hx : x ∈ kerIdeal T U := by
          change algebraMap L T z - algebraMap L T z = 0
          rw [sub_self]
        have hy : x ^ 2 ∈ kerIdeal T U ^ 2 := by
          rw [pow_two, pow_two]
          exact Ideal.mul_mem_mul hx hx
        rw [kerIdeal_sq, Ideal.mem_bot] at hy
        exact hy
      | succ j =>
        change ((inlHom T U) (v j z) - (inlHom T U) (algebraMap L T z)) ^ 2 = 0
        rw [← map_sub, ← map_pow, hs, map_zero]

end Extension

end Masullo.ADII.Scholze.RelativeTotal.Precision
