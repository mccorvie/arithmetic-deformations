module

public import Masullo.PartIV.Chapter1.GenericFibrePoint
import Masullo.PartIV.Chapter1.GenericFibreCovers_Imports

/-! Complete IV.1.2.1–2, pp. 379–381. Equivariant covers and coefficient base change. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.1 (cont.) & Remark IV.1.2.1.1: Covers of `𝒳_K = [T_K / D]` and `T_K^+` (p. 380) -/

section EquivariantGenericCovers

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), pp. 379–380. An object of `FEt(𝒳_K)` for
`𝒳_K = [T_K / D]`: a finite étale (i.e. finite separable) `K((z))`-algebra together with a
`D = Fˣ`-action by ring automorphisms lifting `z ↦ a · z` on `K((z))`. -/
structure EquivariantGenericCover (F K : Type u) [Field F] [Field K] [Algebra F K] :
    Type (u + 1) where
  alg : CommAlgCat.FiniteEtale.{u} (HorizontalField K)
  act : ∀ _ : Fˣ, alg.obj ≃+* alg.obj
  act_algebraMap : ∀ (a : Fˣ) (f : HorizontalField K),
    act a (algebraMap (HorizontalField K) alg.obj f) =
      algebraMap (HorizontalField K) alg.obj
        (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) f)
  act_one : ∀ e : alg.obj, act 1 e = e
  act_mul : ∀ (a b : Fˣ) (e : alg.obj), act (a * b) e = act b (act a e)

namespace EquivariantGenericCover

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A `D`-equivariant morphism in `FEt(𝒳_K)` (geometric variance: contravariant on algebras). -/
@[ext]
structure Hom (E₁ E₂ : EquivariantGenericCover F K) where
  toAlgHom : E₂.alg.obj →ₐ[HorizontalField K] E₁.alg.obj
  comm : ∀ (a : Fˣ) (e : E₂.alg.obj), E₁.act a (toAlgHom e) = toAlgHom (E₂.act a e)

instance instCategoryEquivariantGenericCover : Category (EquivariantGenericCover F K) where
  Hom := Hom
  id E := ⟨AlgHom.id (HorizontalField K) E.alg.obj, fun _ _ ↦ rfl⟩
  comp f g := ⟨f.toAlgHom.comp g.toAlgHom, fun a e ↦ by
    change _ = f.toAlgHom (g.toAlgHom _)
    rw [← g.comm a e, ← f.comm a]
    rfl⟩
  id_comp _ := Hom.ext (AlgHom.ext fun _ ↦ rfl)
  comp_id _ := Hom.ext (AlgHom.ext fun _ ↦ rfl)
  assoc _ _ _ := Hom.ext (AlgHom.ext fun _ ↦ rfl)

end EquivariantGenericCover

section TensorActionHelpers

private theorem scale_map_horizontalField {K L : Type u} [Field K] [Field L]
    (i : K →+* L) (a : Kˣ) (f : HorizontalField K) :
    zScaleEquiv (Units.map i.toMonoidHom a) (HorizontalField.map i f) =
      HorizontalField.map i (zScaleEquiv a f) := by
  apply (HorizontalField.toLaurentSeries L).injective
  ext n
  rw [zScaleEquiv_coeff]
  change ((Units.map i.toMonoidHom a ^ n : Lˣ) : L) *
      i ((HorizontalField.toLaurentSeries K f).coeff n) =
    i ((HorizontalField.toLaurentSeries K (zScaleEquiv a f)).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem zScaleEquiv_one_apply {K : Type u} [Field K] (f : HorizontalField K) :
    zScaleEquiv (1 : Kˣ) f = f := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]

private theorem zScaleEquiv_mul_apply {K : Type u} [Field K] (a b : Kˣ)
    (f : HorizontalField K) :
    zScaleEquiv (a * b) f = zScaleEquiv b (zScaleEquiv a f) := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, mul_zpow, Units.val_mul,
    mul_comm (↑(a ^ n) : K) (↑(b ^ n) : K), mul_assoc]

private theorem tensorRingHom_ext {R A B C : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [Semiring C]
    [Algebra R A] [Algebra R B] {f g : A ⊗[R] B →+* C}
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem existsUnique_semilinearTensorEquiv {R A B : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
    (ρ : R ≃+* R) (σ : A ≃+* A) (τ : B ≃+* B)
    (hσ : ∀ r, σ (algebraMap R A r) = algebraMap R A (ρ r))
    (hτ : ∀ r, τ (algebraMap R B r) = algebraMap R B (ρ r)) :
    ∃! e : A ⊗[R] B ≃+* A ⊗[R] B, ∀ a b, e (a ⊗ₜ b) = σ a ⊗ₜ τ b := by
  let f := Algebra.TensorProduct.mapRingHom ρ.toRingHom σ.toRingHom τ.toRingHom
    (RingHom.ext hσ) (RingHom.ext hτ)
  have hσ' (r : R) : σ.symm (algebraMap R A r) = algebraMap R A (ρ.symm r) := by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, hσ, RingEquiv.apply_symm_apply]
  have hτ' (r : R) : τ.symm (algebraMap R B r) = algebraMap R B (ρ.symm r) := by
    apply τ.injective
    rw [RingEquiv.apply_symm_apply, hτ, RingEquiv.apply_symm_apply]
  let g := Algebra.TensorProduct.mapRingHom ρ.symm.toRingHom σ.symm.toRingHom τ.symm.toRingHom
    (RingHom.ext hσ') (RingHom.ext hτ')
  have hf (a : A) (b : B) : f (a ⊗ₜ b) = σ a ⊗ₜ τ b :=
    Algebra.TensorProduct.mapRingHom_tmul ..
  have hg (a : A) (b : B) : g (a ⊗ₜ b) = σ.symm a ⊗ₜ τ.symm b :=
    Algebra.TensorProduct.mapRingHom_tmul ..
  have hgf : g.comp f = RingHom.id _ := tensorRingHom_ext fun a b ↦ by
    rw [RingHom.comp_apply, hf, hg, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    rfl
  have hfg : f.comp g = RingHom.id _ := tensorRingHom_ext fun a b ↦ by
    rw [RingHom.comp_apply, hg, hf, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rfl
  refine ⟨RingEquiv.ofRingHom f g hfg hgf, hf, fun e he ↦ ?_⟩
  exact RingEquiv.toRingHom_injective (tensorRingHom_ext fun a b ↦ (he a b).trans (hf a b).symm)

end TensorActionHelpers

section CoverFunctors

variable (F : Type u) [Field F]

theorem existsUnique_genericBaseChangeAct {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁) (a : Fˣ) :
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    ∃! ψ : (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj) ≃+*
        (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj),
      ∀ (f : HorizontalField K₂) (e : E.alg.obj),
        ψ (f ⊗ₜ[HorizontalField K₁] e) =
          zScaleEquiv (Units.map (algebraMap F K₂).toMonoidHom a) f ⊗ₜ[HorizontalField K₁]
            E.act a e := by
  let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
    (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
  let i := algebraMap K₁ K₂
  have ha : Units.map i.toMonoidHom (Units.map (algebraMap F K₁).toMonoidHom a) =
      Units.map (algebraMap F K₂).toMonoidHom a := by
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply F K₁ K₂ (a : F)).symm
  refine existsUnique_semilinearTensorEquiv
    (zScaleEquiv (Units.map (algebraMap F K₁).toMonoidHom a)).toRingEquiv
    (zScaleEquiv (Units.map (algebraMap F K₂).toMonoidHom a)).toRingEquiv (E.act a)
    (fun f ↦ ?_) (E.act_algebraMap a)
  change zScaleEquiv (Units.map (algebraMap F K₂).toMonoidHom a) (HorizontalField.map i f) =
    HorizontalField.map i (zScaleEquiv (Units.map (algebraMap F K₁).toMonoidHom a) f)
  rw [← ha, scale_map_horizontalField]

/-- The semilinear `D`-action on the base-changed algebra `K₂((z)) ⊗_{K₁((z))} E`. -/
def genericBaseChangeAct {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁) (a : Fˣ) :
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj) ≃+*
      (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj) :=
  (existsUnique_genericBaseChangeAct F E a).exists.choose

section BaseChangeActionFormula

/-- The action on a base-changed cover applies the parameter substitution and the original
cover action to the two factors of a pure tensor. -/
theorem genericBaseChangeAct_tmul {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁) (a : Fˣ) (f : HorizontalField K₂) (e : E.alg.obj) :
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    genericBaseChangeAct F E a (f ⊗ₜ[HorizontalField K₁] e) =
      zScaleEquiv (Units.map (algebraMap F K₂).toMonoidHom a) f ⊗ₜ[HorizontalField K₁]
        E.act a e :=
  (existsUnique_genericBaseChangeAct F E a).exists.choose_spec f e

end BaseChangeActionFormula

theorem genericBaseChangeAct_algebraMap {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁) (a : Fˣ) (f : HorizontalField K₂) :
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    genericBaseChangeAct F E a
        (algebraMap (HorizontalField K₂) (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj) f) =
      algebraMap (HorizontalField K₂) (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj)
        (zScaleEquiv (Units.map (algebraMap F K₂).toMonoidHom a) f) := by
  let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
    (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    genericBaseChangeAct_tmul, map_one]
  rfl

theorem genericBaseChangeAct_one {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁)
    (e : letI := (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
      HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj) :
    genericBaseChangeAct F E 1 e = e := by
  let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
    (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
  induction e using TensorProduct.inductionOn with
  | tmul f r =>
    rw [genericBaseChangeAct_tmul, map_one, zScaleEquiv_one_apply, E.act_one]
  | add x y hx hy => rw [map_add, hx, hy]

theorem genericBaseChangeAct_mul {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    (E : EquivariantGenericCover F K₁) (a b : Fˣ)
    (e : letI := (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
      HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj) :
    genericBaseChangeAct F E (a * b) e =
      genericBaseChangeAct F E b (genericBaseChangeAct F E a e) := by
  let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
    (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
  induction e using TensorProduct.inductionOn with
  | tmul f r =>
    rw [genericBaseChangeAct_tmul, genericBaseChangeAct_tmul, genericBaseChangeAct_tmul,
      map_mul, zScaleEquiv_mul_apply, E.act_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem genericBaseChangeAct_comm {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
    {E₁ E₂ : EquivariantGenericCover F K₁} (u : E₁ ⟶ E₂) (a : Fˣ)
    (e : letI := (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
      HorizontalField K₂ ⊗[HorizontalField K₁] E₂.alg.obj) :
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    genericBaseChangeAct F E₁ a
        (Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂))
          u.toAlgHom e) =
      Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂))
        u.toAlgHom (genericBaseChangeAct F E₂ a e) := by
  let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
    (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
  induction e using TensorProduct.inductionOn with
  | tmul f r =>
    rw [Algebra.TensorProduct.map_tmul, genericBaseChangeAct_tmul, genericBaseChangeAct_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply, u.comm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Paper: Complete IV.1.2.1–IV.1.2.4, pp. 380–382. Change-of-coefficients pullback functor
`FEt(𝒳_{K₁}) ⥤ FEt(𝒳_{K₂})` along a field extension `K₁ ↪ K₂` over `F`. -/
@[expose] def genericCoverBaseChange (K₁ K₂ : Type u) [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂] :
    EquivariantGenericCover F K₁ ⥤ EquivariantGenericCover F K₂ where
  obj E :=
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    { alg := CommAlgCat.FiniteEtale.of (HorizontalField K₂)
        (HorizontalField K₂ ⊗[HorizontalField K₁] E.alg.obj)
      act := genericBaseChangeAct F E
      act_algebraMap := genericBaseChangeAct_algebraMap F E
      act_one := genericBaseChangeAct_one F E
      act_mul := genericBaseChangeAct_mul F E }
  map {E₁ E₂} u :=
    letI : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    { toAlgHom := Algebra.TensorProduct.map
        (AlgHom.id (HorizontalField K₂) (HorizontalField K₂)) u.toAlgHom
      comm := genericBaseChangeAct_comm F u }
  map_id E := EquivariantGenericCover.Hom.ext <| AlgHom.ext fun e ↦ by
    let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    change Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂))
      (AlgHom.id (HorizontalField K₁) E.alg.obj) e = e
    induction e using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => rw [map_add, hx, hy]
  map_comp u v := EquivariantGenericCover.Hom.ext <| AlgHom.ext fun e ↦ by
    let _ : Algebra (HorizontalField K₁) (HorizontalField K₂) :=
      (HorizontalField.map (algebraMap K₁ K₂)).toAlgebra
    change Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂))
        (u.toAlgHom.comp v.toAlgHom) e =
      Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂)) u.toAlgHom
        (Algebra.TensorProduct.map (AlgHom.id (HorizontalField K₂) (HorizontalField K₂))
          v.toAlgHom e)
    induction e using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem existsUnique_genericTensorAct (K : Type u) [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ) (a : Fˣ) :
    let α_a : P.V.unop.obj →ₐ[K] P.V.unop.obj := ((P.ρ a).asHom.unop).hom.hom
    ∃! ψ : (HorizontalField K ⊗[K] P.V.unop.obj) ≃+* (HorizontalField K ⊗[K] P.V.unop.obj),
      ∀ (f : HorizontalField K) (r : P.V.unop.obj),
        ψ (f ⊗ₜ[K] r) =
          zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) f ⊗ₜ[K] α_a r := by
  intro α_a
  let iso := (P.ρAut a).asIso.unop
  let β : P.V.unop.obj ≃ₐ[K] P.V.unop.obj :=
    { iso.hom.hom.hom with
      invFun := iso.inv.hom.hom
      left_inv := fun x ↦ congrArg
        (fun f : P.V.unop ⟶ P.V.unop ↦ f.hom x) iso.hom_inv_id
      right_inv := fun x ↦ congrArg
        (fun f : P.V.unop ⟶ P.V.unop ↦ f.hom x) iso.inv_hom_id }
  let ψ := (Algebra.TensorProduct.congr (zScaleEquiv
    (Units.map (algebraMap F K).toMonoidHom a)) β).toRingEquiv
  refine ⟨ψ, fun _ _ ↦ rfl, fun θ hθ ↦ ?_⟩
  exact RingEquiv.toRingHom_injective (tensorRingHom_ext hθ)

/-- The semilinear `D`-action on `K((z)) ⊗_K C` for a finite étale `K`-scheme with `D`-action. -/
def genericTensorAct (K : Type u) [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ) (a : Fˣ) :
    (HorizontalField K ⊗[K] P.V.unop.obj) ≃+* (HorizontalField K ⊗[K] P.V.unop.obj) :=
  (existsUnique_genericTensorAct F K P a).exists.choose

section TensorActionFormula

/-- The action on a pure tensor of a pulled-back coefficient cover is diagonal. -/
theorem genericTensorAct_tmul (K : Type u) [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ) (a : Fˣ)
    (f : HorizontalField K) (r : P.V.unop.obj) :
    genericTensorAct F K P a (f ⊗ₜ[K] r) =
      zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) f ⊗ₜ[K]
        ((P.ρ a).asHom.unop).hom.hom r :=
  (existsUnique_genericTensorAct F K P a).exists.choose_spec f r

end TensorActionFormula

theorem genericTensorAct_algebraMap (K : Type u) [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ) (a : Fˣ) (f : HorizontalField K) :
    genericTensorAct F K P a
        (algebraMap (HorizontalField K) (HorizontalField K ⊗[K] P.V.unop.obj) f) =
      algebraMap (HorizontalField K) (HorizontalField K ⊗[K] P.V.unop.obj)
        (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) f) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    genericTensorAct_tmul, map_one]
  rfl

theorem genericTensorAct_one (K : Type u) [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ)
    (e : HorizontalField K ⊗[K] P.V.unop.obj) :
    genericTensorAct F K P 1 e = e := by
  induction e using TensorProduct.inductionOn with
  | tmul f r =>
    rw [genericTensorAct_tmul, map_one, zScaleEquiv_one_apply, map_one]
    rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem genericTensorAct_mul (K : Type u) [Field K] [Algebra F K]
    (P : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ) (a b : Fˣ)
    (e : HorizontalField K ⊗[K] P.V.unop.obj) :
    genericTensorAct F K P (a * b) e =
      genericTensorAct F K P b (genericTensorAct F K P a e) := by
  induction e using TensorProduct.inductionOn with
  | tmul f r =>
    rw [genericTensorAct_tmul, genericTensorAct_tmul, genericTensorAct_tmul,
      map_mul (Units.map (algebraMap F K).toMonoidHom), zScaleEquiv_mul_apply,
      map_mul (P.ρ), End.mul_asHom]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem genericTensorAct_comm (K : Type u) [Field K] [Algebra F K]
    {P₁ P₂ : Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ} (u : P₁ ⟶ P₂) (a : Fˣ)
    (e : HorizontalField K ⊗[K] P₂.V.unop.obj) :
    let uAlg : P₂.V.unop.obj →ₐ[K] P₁.V.unop.obj := u.hom.unop.hom.hom
    genericTensorAct F K P₁ a
        (Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K)) uAlg e) =
      Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K)) uAlg
        (genericTensorAct F K P₂ a e) := by
  intro uAlg
  induction e using TensorProduct.inductionOn with
  | tmul f r =>
    have h := congrArg (fun v ↦ v.unop.hom.hom r) (u.comm a)
    rw [Algebra.TensorProduct.map_tmul, genericTensorAct_tmul, genericTensorAct_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply]
    exact congrArg (fun y ↦ zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) f ⊗ₜ[K] y) h
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Paper: Complete IV.1.2.2, Proposition IV.1.2.2.1, p. 380. Pullback functor
`FEt(Spec K)^D ⥤ FEt(𝒳_K)` sending `(C, α)` to `C((z)) = K((z)) ⊗_K C` with diagonal `D`-action. -/
@[expose] def genericPullback (K : Type u) [Field K] [Algebra F K] :
    Action (CommAlgCat.FiniteEtale.{u} K)ᵒᵖ Fˣ ⥤ EquivariantGenericCover F K where
  obj P :=
    { alg := CommAlgCat.FiniteEtale.of (HorizontalField K) (HorizontalField K ⊗[K] P.V.unop.obj)
      act := genericTensorAct F K P
      act_algebraMap := genericTensorAct_algebraMap F K P
      act_one := genericTensorAct_one F K P
      act_mul := genericTensorAct_mul F K P }
  map {P₁ P₂} u :=
    let uAlg : P₂.V.unop.obj →ₐ[K] P₁.V.unop.obj := u.hom.unop.hom.hom
    { toAlgHom :=
        Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K)) uAlg
      comm := genericTensorAct_comm F K u }
  map_id P := EquivariantGenericCover.Hom.ext <| AlgHom.ext fun e ↦ by
    change Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K))
      (AlgHom.id K P.V.unop.obj) e = e
    induction e using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => rw [map_add, hx, hy]
  map_comp u v := EquivariantGenericCover.Hom.ext <| AlgHom.ext fun e ↦ by
    change Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K))
        (u.hom.unop.hom.hom.comp v.hom.unop.hom.hom) e =
      Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K))
        u.hom.unop.hom.hom
        (Algebra.TensorProduct.map (AlgHom.id (HorizontalField K) (HorizontalField K))
          v.hom.unop.hom.hom e)
    induction e using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

section LogParameter

private theorem scale_ofPowerSeries {K : Type u} [Field K] (a : Kˣ) (f : PowerSeries K) :
    zScaleEquiv a (HorizontalField.ofPowerSeries K f) =
      HorizontalField.ofPowerSeries K (f.rescale (a : K)) := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, HorizontalField.toLaurentSeries_ofPowerSeries,
    HorizontalField.toLaurentSeries_ofPowerSeries]
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_rescale, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n =>
    have hneg (p : PowerSeries K) :
        (HahnSeries.ofPowerSeries ℤ K p).coeff (Int.negSucc n) = 0 := by
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨k, hk⟩
      cases hk
    rw [hneg, hneg, mul_zero]

/-- Preserving the valuation subring preserves the valuation comparisons that define the topology. -/
private theorem continuous_of_preserves_powerSeries {K : Type u} [Field K]
    (e : HorizontalField K ≃ₐ[K] HorizontalField K)
    (he : ∀ x, e x ∈ HorizontalField.powerSeriesSubring K ↔ x ∈ HorizontalField.powerSeriesSubring K) :
    Continuous e := by
  let ρ : K⸨X⸩ ≃+* K⸨X⸩ := e.toRingEquiv
  let v := Valued.v (R := K⸨X⸩)
  have hmem (x : K⸨X⸩) : x ∈ HorizontalField.powerSeriesSubring K ↔ v x ≤ 1 :=
    (HorizontalField.mem_powerSeriesSubring_iff K x).trans
      (LaurentSeries.val_le_one_iff_eq_coe K x).symm
  have hv : v.IsEquiv (v.comap ρ.toRingHom) := Valuation.isEquiv_of_val_le_one fun x ↦
    (hmem x).symm.trans ((he x).symm.trans (hmem (ρ x)))
  change Continuous ρ
  refine continuous_of_continuousAt_zero ρ ?_
  intro U hU
  rw [map_zero] at hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
  obtain ⟨x, hx⟩ := LaurentSeries.valuation_surjective K
    (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
  have hx' : v.restrict x = γ.val :=
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
      ((Valuation.embedding_restrict v x).trans hx)
  have hxne : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx'
    exact γ.ne_zero hx'.symm
  have hyne : v.restrict (ρ.symm x) ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, map_eq_zero, map_eq_zero]
    exact hxne
  refine Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ hyne, fun y hy ↦ hγ ?_⟩
  change v.restrict (ρ y) < γ.val
  rw [← hx', Valuation.restrict_lt_iff]
  have hy' : v y < v (ρ.symm x) := v.restrict_lt_iff.mp hy
  have h := hv.lt_iff_lt.mp hy'
  change v (ρ y) < v (ρ (ρ.symm x)) at h
  rwa [ρ.apply_symm_apply] at h

private theorem continuous_of_powerSeries_formulas {K : Type u} [Field K]
    (e : HorizontalField K ≃ₐ[K] HorizontalField K)
    (he : ∀ p : PowerSeries K, e (HorizontalField.ofPowerSeries K p) ∈
      HorizontalField.powerSeriesSubring K)
    (hi : ∀ p : PowerSeries K, e.symm (HorizontalField.ofPowerSeries K p) ∈
      HorizontalField.powerSeriesSubring K) : Continuous e := by
  apply continuous_of_preserves_powerSeries
  intro x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := (HorizontalField.mem_powerSeriesSubring_iff K _).mp hx
    rw [← e.symm_apply_apply x, ← hp]
    exact hi p
  · intro hx
    obtain ⟨p, rfl⟩ := (HorizontalField.mem_powerSeriesSubring_iff K _).mp hx
    exact he p

/-- Extend inverse substitutions on the power series ring to its fraction field. -/
private theorem exists_laurent_subst_equiv {K : Type u} [Field K]
    {p q : PowerSeries K} (hp : PowerSeries.HasSubst p) (hq : PowerSeries.HasSubst q)
    (hpq : p.subst q = PowerSeries.X) (hqp : q.subst p = PowerSeries.X) :
    ∃ e : HorizontalField K ≃ₐ[K] HorizontalField K,
      (∀ f : PowerSeries K, e (HorizontalField.ofPowerSeries K f) =
        HorizontalField.ofPowerSeries K (f.subst p)) ∧
      (∀ f : PowerSeries K, e.symm (HorizontalField.ofPowerSeries K f) =
        HorizontalField.ofPowerSeries K (f.subst q)) := by
  let s : PowerSeries K →ₐ[K] PowerSeries K := PowerSeries.substAlgHom hp
  let t : PowerSeries K →ₐ[K] PowerSeries K := PowerSeries.substAlgHom hq
  let σ : PowerSeries K ≃ₐ[K] PowerSeries K := AlgEquiv.ofAlgHom s t
    (AlgHom.ext fun f ↦ by
      change s (t f) = f
      simp only [s, t, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_comp_subst_apply hq hp, hqp, PowerSeries.X_subst])
    (AlgHom.ext fun f ↦ by
      change t (s f) = f
      simp only [s, t, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_comp_subst_apply hp hq, hpq, PowerSeries.X_subst])
  let ρ : HorizontalField K ≃+* HorizontalField K :=
    IsFractionRing.ringEquivOfRingEquiv (K := K⸨X⸩) (L := K⸨X⸩) σ.toRingEquiv
  have hρ (f : PowerSeries K) : ρ (HorizontalField.ofPowerSeries K f) =
      HorizontalField.ofPowerSeries K (f.subst p) := by
    change IsFractionRing.ringEquivOfRingEquiv (K := K⸨X⸩) (L := K⸨X⸩) σ.toRingEquiv
      (algebraMap (PowerSeries K) K⸨X⸩ f) = algebraMap (PowerSeries K) K⸨X⸩ (f.subst p)
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap (PowerSeries K) K⸨X⸩)
      (congrFun (PowerSeries.coe_substAlgHom hp) f)
  let e : HorizontalField K ≃ₐ[K] HorizontalField K := AlgEquiv.ofCommutes ρ fun k ↦ by
    rw [HorizontalField.algebraMap_eq, hρ, PowerSeries.subst_C]
    rfl
  refine ⟨e, hρ, fun f ↦ e.injective ?_⟩
  rw [AlgEquiv.apply_symm_apply]
  have h := hρ (f.subst q)
  rw [PowerSeries.subst_comp_subst_apply hq hp, hqp, PowerSeries.X_subst] at h
  exact h.symm

private theorem exists_equivariant_log_parameter
    {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} (c : CoherentGenerators g) :
    ∃ e : HorizontalField H ≃ₐ[H] HorizontalField H,
      e (HorizontalField.ofPowerSeries H PowerSeries.X) =
        HorizontalField.ofPowerSeries H (idealLog c) ∧
      ∀ (a : Fˣ) (f : HorizontalField H),
        e (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
          horizontalActionEquiv c a (e f) := by
  let p := idealLog c
  have hp₁ : p.coeff 1 = 1 := idealLog_linear c
  have hp₀ : p.constantCoeff = 0 := idealLog_constantCoeff c
  have hpU : IsUnit (p.coeff 1) := hp₁ ▸ isUnit_one
  let q := p.substInvOfIsUnit hpU
  have hp : PowerSeries.HasSubst p := .of_constantCoeff_zero' hp₀
  have hq : PowerSeries.HasSubst q := .substInvOfIsUnit _ _
  obtain ⟨e, he, hi⟩ := exists_laurent_subst_equiv hp hq
    (PowerSeries.subst_substInvOfIsUnit_right p hp₀ hpU)
    (PowerSeries.subst_substInvOfIsUnit_left p hp₀ hpU)
  have heX : e (HorizontalField.ofPowerSeries H PowerSeries.X) =
      HorizontalField.ofPowerSeries H (idealLog c) := by
    rw [he, PowerSeries.subst_X hp]
  refine ⟨e, heX, fun a f ↦ ?_⟩
  let b := Units.map (algebraMap F H).toMonoidHom a
  let t := (e.symm.trans (zScaleEquiv b)).trans e
  have hr (r : PowerSeries H) : t (HorizontalField.ofPowerSeries H r) =
      HorizontalField.ofPowerSeries H
        (PowerSeries.subst p (PowerSeries.rescale (b : H) (r.subst q))) := by
    simp only [t, AlgEquiv.trans_apply, hi, scale_ofPowerSeries, he]
  have ht (r : PowerSeries H) : t (HorizontalField.ofPowerSeries H r) ∈
      HorizontalField.powerSeriesSubring H :=
    (HorizontalField.mem_powerSeriesSubring_iff H _).mpr ⟨_, (hr r).symm⟩
  have ht' (r : PowerSeries H) : t.symm (HorizontalField.ofPowerSeries H r) ∈
      HorizontalField.powerSeriesSubring H := by
    refine (HorizontalField.mem_powerSeriesSubring_iff H _).mpr
      ⟨PowerSeries.subst p (PowerSeries.rescale (↑(b⁻¹)) (r.subst q)), ?_⟩
    have hz (x : HorizontalField H) : (zScaleEquiv b).symm x = zScaleEquiv b⁻¹ x := rfl
    change _ = e ((zScaleEquiv b).symm (e.symm (HorizontalField.ofPowerSeries H r)))
    rw [hi, hz, scale_ofPowerSeries, he]
  have htX : t (HorizontalField.ofPowerSeries H PowerSeries.X) =
      HorizontalField.ofPowerSeries H (horizontalActionSeries c a) := by
    rw [hr, PowerSeries.subst_X hq, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' _) hp,
      PowerSeries.subst_smul hp, PowerSeries.subst_X hp]
    rfl
  have ht_eq : t = horizontalActionEquiv c a :=
    (existsUnique_horizontalActionEquiv c a).unique
      ⟨continuous_of_powerSeries_formulas t ht ht', ht, htX⟩
      ⟨horizontalActionEquiv_continuous c a,
        fun r ↦ horizontalActionEquiv_mem_plus c a _ ⟨r, trivial, rfl⟩,
        horizontalActionEquiv_X c a⟩
  rw [← ht_eq]
  simp only [t, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

end LogParameter

section TransportFiniteEtale

/-- Transport the base algebra structure along a ring isomorphism on the same carrier. -/
private def transportFiniteEtale {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (S : CommAlgCat.FiniteEtale A) : CommAlgCat.FiniteEtale B :=
  let _ : Algebra B A := e.symm.toRingHom.toAlgebra
  let _ : Algebra B S.obj := ((algebraMap A S.obj).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower B A S.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j : B ≃ₐ[B] A := AlgEquiv.ofCommutes e.symm fun _ ↦ rfl
  have : Module.Finite B A := Module.Finite.equiv j.toLinearEquiv
  have : Algebra.Etale B A := Algebra.Etale.of_equiv j
  have : Module.Finite B S.obj := Module.Finite.trans A S.obj
  have : Algebra.Etale B S.obj := Algebra.Etale.comp B A S.obj
  CommAlgCat.FiniteEtale.of B S.obj

private theorem transportFiniteEtale_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (S : CommAlgCat.FiniteEtale A) (b : B) :
    algebraMap B (transportFiniteEtale e S).obj b = algebraMap A S.obj (e.symm b) := rfl

private def transportFiniteEtaleHom {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {S T : CommAlgCat.FiniteEtale A} (f : S.obj →ₐ[A] T.obj) :
    (transportFiniteEtale e S).obj →ₐ[B] (transportFiniteEtale e T).obj :=
  { f.toRingHom with
    commutes' := fun b ↦ f.commutes (e.symm b) }

private def restoreFiniteEtaleHom {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {S T : CommAlgCat.FiniteEtale A}
    (f : (transportFiniteEtale e S).obj →ₐ[B] (transportFiniteEtale e T).obj) :
    S.obj →ₐ[A] T.obj :=
  { f.toRingHom with
    commutes' := fun a ↦ by
      have h := f.commutes (e a)
      rw [transportFiniteEtale_algebraMap, transportFiniteEtale_algebraMap,
        RingEquiv.symm_apply_apply] at h
      exact h }

end TransportFiniteEtale

section CompareCovers

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)
variable (e : HorizontalField H ≃ₐ[H] HorizontalField H)

private def changeCoverParameter
    (he : ∀ (a : Fˣ) (f : HorizontalField H),
      e (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
        horizontalActionEquiv c a (e f)) :
    EquivariantGenericCover F H ⥤ EquivariantHorizontalCover c where
  obj E :=
    { alg := transportFiniteEtale e.toRingEquiv E.alg
      act := E.act
      act_algebraMap := fun a f ↦ by
        change E.act a (algebraMap _ E.alg.obj (e.symm f)) =
          algebraMap _ E.alg.obj (e.symm (horizontalActionEquiv c a f))
        rw [E.act_algebraMap]
        apply congrArg (algebraMap _ E.alg.obj)
        apply e.injective
        rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      act_one := E.act_one
      act_mul := E.act_mul }
  map f := ⟨transportFiniteEtaleHom e.toRingEquiv f.toAlgHom, f.comm⟩
  map_id E := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)
  map_comp f g := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)

private def changeCoverParameter_fullyFaithful
    (he : ∀ (a : Fˣ) (f : HorizontalField H),
      e (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
        horizontalActionEquiv c a (e f)) : (changeCoverParameter c e he).FullyFaithful where
  preimage f := ⟨restoreFiniteEtaleHom e.toRingEquiv f.toAlgHom, f.comm⟩
  map_preimage _ := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)
  preimage_map _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)

private def changeCoverParameter_objIso
    (he : ∀ (a : Fˣ) (f : HorizontalField H),
      e (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
        horizontalActionEquiv c a (e f))
    (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) :
    (changeCoverParameter c e he).obj ((genericPullback F H).obj P) ≅
      (horizontalPullback c).obj P := by
  let T := HorizontalField H ⊗[H] P.V.unop.obj
  let V := (changeCoverParameter c e he).obj ((genericPullback F H).obj P)
  let W := (horizontalPullback c).obj P
  let j₀ := Algebra.TensorProduct.congr e (AlgEquiv.refl : P.V.unop.obj ≃ₐ[H] P.V.unop.obj)
  have h_tmul (f : HorizontalField H) (r : P.V.unop.obj) :
      j₀ (f ⊗ₜ[H] r) = e f ⊗ₜ[H] r := rfl
  let j : V.alg.obj ≃ₐ[HorizontalField H] W.alg.obj :=
    AlgEquiv.ofCommutes j₀.toRingEquiv fun f ↦ by
      change j₀ (e.symm f ⊗ₜ[H] (1 : P.V.unop.obj)) = f ⊗ₜ[H] (1 : P.V.unop.obj)
      rw [h_tmul, AlgEquiv.apply_symm_apply]
  have hj (a : Fˣ) (x : V.alg.obj) : W.act a (j x) = j (V.act a x) := by
    change horizontalTensorAct c P a (j₀ x) = j₀ (genericTensorAct F H P a x)
    have h (y : T) : horizontalTensorAct c P a (j₀ y) = j₀ (genericTensorAct F H P a y) := by
      induction y using TensorProduct.inductionOn with
      | tmul f r =>
        rw [h_tmul, horizontalTensorAct_tmul, genericTensorAct_tmul, h_tmul, he]
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    exact h x
  refine ⟨⟨j.symm.toAlgHom, fun a x ↦ ?_⟩, ⟨j.toAlgHom, hj⟩, ?_, ?_⟩
  · apply j.injective
    exact (hj a (j.symm x)).symm.trans (by
      rw [AlgEquiv.apply_symm_apply]
      exact (j.apply_symm_apply _).symm)
  · exact EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun x ↦ j.symm_apply_apply x)
  · exact EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun x ↦ j.apply_symm_apply x)

end CompareCovers

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), p. 379. Under the change of parameter `z = ℓ(h)`,
the arithmetic generic fibre `FEt(𝒳_H)` is equivalent to `FEt([T / D])` (`EquivariantHorizontalCover c`). -/
theorem arithmeticGeneric_equiv_horizontal {H : Type u} [NumberField F] [Field H] [NumberField H]
    [Algebra F H] {g : Ground F H} (c : CoherentGenerators g) :
    Nonempty (EquivariantGenericCover F H ≌ EquivariantHorizontalCover c) := by
  obtain ⟨e, -, he⟩ := exists_equivariant_log_parameter c
  let C := changeCoverParameter c e he
  have hff : C.FullyFaithful := changeCoverParameter_fullyFaithful c e he
  have hor := horizontalPullback_isEquivalence c
  have : C.IsEquivalence :=
    { faithful := hff.faithful
      full := hff.full
      essSurj := ⟨fun W ↦ by
        obtain ⟨P, ⟨i⟩⟩ := hor.essSurj.mem_essImage W
        exact ⟨(genericPullback F H).obj P,
          ⟨(changeCoverParameter_objIso c e he P).trans i⟩⟩⟩ }
  exact ⟨C.asEquivalence⟩

end CoverFunctors

end EquivariantGenericCovers

end Masullo.PartIV.Chapter1
