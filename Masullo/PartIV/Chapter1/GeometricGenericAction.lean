module

public import Masullo.PartIV.Chapter1.GeometricScalarLifts
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.GroupTheory.Torsion
import Masullo.PartIV.Chapter1.GeometricGenericAction_Imports

/-! Complete IV.1.2.3, pp. 381–382. The geometric fibre action and fundamental group. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite FintypeCatDiscrete
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.3 (part 3): Theorem IV.1.2.3.1 (The geometric generic fibre, pp. 381–382) -/

section HorizontalSelfMap

private theorem horizontal_map_self (k : Type u) [Field k] :
    HorizontalField.map (algebraMap k k) = RingHom.id (HorizontalField k) := by
  ext f
  apply (HorizontalField.toLaurentSeries k).injective
  ext n
  rfl

end HorizontalSelfMap

section GeometricGenericFibreTheorem

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Every `k((z))`-algebra homomorphism from a finite étale `k((z))`-algebra into `Ω` lands inside
the Puiseux separable closure `L = puiseuxField r ⊆ Ω`. -/
theorem finiteEtale_algHom_mem_puiseuxField {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : CommAlgCat.FiniteEtale.{u} (HorizontalField (AlgebraicClosure H)))
    (x : @AlgHom (HorizontalField (AlgebraicClosure H)) E.obj Ω _ _ _ _
        ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
          (HorizontalField.map (algebraMap (AlgebraicClosure H) (AlgebraicClosure H)))).toAlgebra)
    (e : E.obj) :
    x e ∈ puiseuxField r := by
  let R := HorizontalField (AlgebraicClosure H)
  let x₀ : E.obj →+* Ω := @AlgHom.toRingHom R E.obj Ω _ _ _ _
    (((algebraMap R Ω).comp (HorizontalField.map
      (algebraMap (AlgebraicClosure H) (AlgebraicClosure H)))).toAlgebra) x
  let x₁ : E.obj →ₐ[R] Ω :=
    { x₀ with
      commutes' := fun f ↦ by
        have h := @AlgHom.commutes R E.obj Ω _ _ _ _
          (((algebraMap R Ω).comp (HorizontalField.map
            (algebraMap (AlgebraicClosure H) (AlgebraicClosure H)))).toAlgebra) x f
        change x₀ (algebraMap R E.obj f) =
          algebraMap R Ω (HorizontalField.map (algebraMap (AlgebraicClosure H)
            (AlgebraicClosure H)) f) at h
        rwa [horizontal_map_self, RingHom.id_apply] at h }
  have he : IsIntegral (puiseuxField r) (x₁ e) :=
    ((IsIntegral.of_finite (HorizontalField (AlgebraicClosure H)) e).map x₁).tower_top
  let _ : IsAlgClosed (puiseuxField r) := puiseuxField_isAlgClosed r
  obtain ⟨p, hp, hz⟩ := he
  have hroot : (p.map (algebraMap (puiseuxField r) Ω)).IsRoot (x₁ e) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hz
  obtain ⟨y, hy⟩ := (IsAlgClosed.splits p).mem_range_of_isRoot hp.ne_zero hroot
  exact hy ▸ y.property

theorem puiseuxAut_symm_zScale {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) (γ : ScalarLift F H)
    (f : HorizontalField (AlgebraicClosure H)) :
    ((puiseuxAut F H r γ).symm
      (algebraMap (HorizontalField (AlgebraicClosure H)) (puiseuxField r)
        (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar) f)) : Ω) =
      algebraMap (HorizontalField (AlgebraicClosure H)) Ω
        (HorizontalField.map (algebraMap (AlgebraicClosure H) (AlgebraicClosure H)) f) := by
  rw [horizontal_map_self, RingHom.id_apply, ← (puiseuxAut_spec F H r γ).1 f,
    RingEquiv.symm_apply_apply]
  rfl

/-- Construct an `R`-algebra homomorphism `A →ₐ[R] B` targeting an explicit `Algebra R B`
instance without colliding with another `Algebra R B` instance in the local context. -/
@[expose] def mkAlgHomWith {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] (algB : Algebra R B) (f : A →+* B)
    (hcomm : ∀ r, f (algebraMap R A r) = algB.algebraMap r) :
    @AlgHom R A B _ _ _ _ algB :=
  letI := algB
  { f with commutes' := hcomm }

@[expose] def algHomWith_toRingHom {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] (algB : Algebra R B) (f : @AlgHom R A B _ _ _ _ algB) : A →+* B :=
  @AlgHom.toRingHom R A B _ _ _ _ algB f

theorem algHomWith_ext {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] (algB : Algebra R B) {f g : @AlgHom R A B _ _ _ _ algB}
    (h : ∀ a, algHomWith_toRingHom algB f a = algHomWith_toRingHom algB g a) : f = g := by
  let _ := algB
  exact AlgHom.ext h

theorem algHomWith_commutes {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] (algB : Algebra R B) (f : @AlgHom R A B _ _ _ _ algB) (r : R) :
    algHomWith_toRingHom algB f (algebraMap R A r) = algB.algebraMap r := by
  let _ := algB
  exact f.commutes r

/-- Paper: Complete Theorem IV.1.2.3.1 (`iv:geompi`), p. 381. The action of a lift
`γ ∈ \widetilde{D}` of `a ∈ D` on a geometric point `x : E → L ⊆ Ω` of an equivariant cover `E`
of `T_k`: `γ • x = γ⁻¹ ∘ x ∘ τ_a`. -/
@[expose] def geomGenericPointAct {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : EquivariantGenericCover F (AlgebraicClosure H)) (γ : ScalarLift F H)
    (x : ((genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E).obj) :
    ((genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E).obj :=
  let k := AlgebraicClosure H
  let x' : @AlgHom (HorizontalField k) E.alg.obj Ω _ _ _ _
      (((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap k k))).toAlgebra) :=
    x
  let toRing : E.alg.obj →+* Ω :=
    { toFun := fun e ↦
        ((puiseuxAut F H r γ).symm
          ⟨x' (E.act γ.scalar e),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar e)⟩ : Ω)
      map_one' := by
        have h1 : (⟨x' (E.act γ.scalar 1),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar 1)⟩ : puiseuxField r) = 1 := by
          apply Subtype.ext
          change x' (E.act γ.scalar 1) = 1
          rw [map_one, map_one]
        rw [h1, map_one]; rfl
      map_mul' := fun e₁ e₂ ↦ by
        have hm : (⟨x' (E.act γ.scalar (e₁ * e₂)),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar (e₁ * e₂))⟩ :
            puiseuxField r) =
          ⟨x' (E.act γ.scalar e₁),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar e₁)⟩ *
          ⟨x' (E.act γ.scalar e₂),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar e₂)⟩ := by
          apply Subtype.ext
          change x' (E.act γ.scalar (e₁ * e₂)) = x' (E.act γ.scalar e₁) * x' (E.act γ.scalar e₂)
          rw [map_mul, map_mul]
        rw [hm, map_mul]; rfl
      map_zero' := by
        have h0 : (⟨x' (E.act γ.scalar 0),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar 0)⟩ : puiseuxField r) = 0 := by
          apply Subtype.ext
          change x' (E.act γ.scalar 0) = 0
          rw [map_zero, map_zero]
        rw [h0, map_zero]; rfl
      map_add' := fun e₁ e₂ ↦ by
        have ha : (⟨x' (E.act γ.scalar (e₁ + e₂)),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar (e₁ + e₂))⟩ :
            puiseuxField r) =
          ⟨x' (E.act γ.scalar e₁),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar e₁)⟩ +
          ⟨x' (E.act γ.scalar e₂),
            finiteEtale_algHom_mem_puiseuxField H r E.alg x' (E.act γ.scalar e₂)⟩ := by
          apply Subtype.ext
          change x' (E.act γ.scalar (e₁ + e₂)) = x' (E.act γ.scalar e₁) + x' (E.act γ.scalar e₂)
          rw [map_add, map_add]
        rw [ha, map_add]; rfl }
  mkAlgHomWith
    (((algebraMap (HorizontalField k) Ω).comp (HorizontalField.map (algebraMap k k))).toAlgebra)
    toRing
    (fun f ↦ by
      have halg : groundToAlgClosure F H = algebraMap F k := by
        ext a
        exact (IsScalarTower.algebraMap_apply F H k a).symm
      have hmap_id : HorizontalField.map (algebraMap k k) = RingHom.id (HorizontalField k) := by
        ext y
        apply (HorizontalField.toLaurentSeries k).injective
        ext n
        rfl
      have hsub : (⟨x' (E.act γ.scalar (algebraMap (HorizontalField k) E.alg.obj f)),
          finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩ : puiseuxField r) =
        algebraMap (HorizontalField k) (puiseuxField r)
          (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar) f) := by
        apply Subtype.ext
        change algHomWith_toRingHom _ x'
            (E.act γ.scalar (algebraMap (HorizontalField k) E.alg.obj f)) =
          algebraMap (HorizontalField k) Ω
            (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar) f)
        rw [E.act_algebraMap, algHomWith_commutes _ x']
        change algebraMap (HorizontalField k) Ω
            (HorizontalField.map (algebraMap k k)
              (zScaleEquiv (Units.map (algebraMap F k).toMonoidHom γ.scalar) f)) = _
        rw [hmap_id, RingHom.id_apply, halg]
      change ((puiseuxAut F H r γ).symm
        ⟨x' (E.act γ.scalar (algebraMap (HorizontalField k) E.alg.obj f)),
          finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩ : Ω) = _
      rw [hsub]
      exact puiseuxAut_symm_zScale F H r γ f)

section LiftIdentity

private theorem puiseuxAut_one {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    puiseuxAut F H r 1 = RingEquiv.refl (puiseuxField r) := by
  refine (existsUnique_puiseuxAut F H r 1).unique (puiseuxAut_spec F H r 1) ⟨?_, ?_⟩
  · intro f
    change algebraMap _ (puiseuxField r) f =
      algebraMap _ (puiseuxField r) (zScaleEquiv
        (Units.map (groundToAlgClosure F H).toMonoidHom 1) f)
    rw [map_one]
    congr 1
    apply (HorizontalField.toLaurentSeries (AlgebraicClosure H)).injective
    ext n
    rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]
  · intro n
    change r.root n = algebraMap _ Ω
      (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H)) 1) * r.root n
    rw [map_one, map_one, one_mul]

end LiftIdentity

theorem geomGenericPointAct_one {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : EquivariantGenericCover F (AlgebraicClosure H))
    (x : ((genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E).obj) :
    geomGenericPointAct F H r E 1 x = x := by
  let k := AlgebraicClosure H
  let x' : @AlgHom (HorizontalField k) E.alg.obj Ω _ _ _ _
      (((algebraMap (HorizontalField k) Ω).comp
        (HorizontalField.map (algebraMap k k))).toAlgebra) := x
  apply algHomWith_ext
    (((algebraMap (HorizontalField k) Ω).comp
      (HorizontalField.map (algebraMap k k))).toAlgebra)
  intro e
  change ((puiseuxAut F H r 1).symm
    ⟨x' (E.act 1 e), finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩ : Ω) = x' e
  rw [puiseuxAut_one]
  exact congrArg x' (E.act_one e)

section LiftComposition

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)

private theorem zScaleEquiv_mul_apply (a b : kˣ) (f : R) :
    zScaleEquiv (a * b) f = zScaleEquiv b (zScaleEquiv a f) := by
  apply (HorizontalField.toLaurentSeries k).injective
  ext n
  rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, mul_zpow, Units.val_mul,
    mul_comm ((a ^ n : kˣ) : k) ((b ^ n : kˣ) : k), mul_assoc]

private theorem puiseuxAut_mul {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (r : CompatibleZRoots k Ω) (γ δ : ScalarLift F H) :
    puiseuxAut F H r (γ * δ) = (puiseuxAut F H r γ).trans (puiseuxAut F H r δ) := by
  have hγ := puiseuxAut_spec F H r γ
  have hδ := puiseuxAut_spec F H r δ
  refine (existsUnique_puiseuxAut F H r (γ * δ)).unique
    (puiseuxAut_spec F H r (γ * δ)) ⟨?_, ?_⟩
  · intro f
    simp only [RingEquiv.trans_apply, hγ.1, hδ.1,
      show (γ * δ).scalar = γ.scalar * δ.scalar from rfl,
      map_mul, zScaleEquiv_mul_apply H]
  · intro n
    let root : puiseuxField r := ⟨r.root n, le_iSup (fun m : ℕ+ ↦
      IntermediateField.adjoin R {r.root m}) n
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩
    let c : k →+* puiseuxField r := (algebraMap R (puiseuxField r)).comp (algebraMap k R)
    have hrootγ : puiseuxAut F H r γ root = c (γ.coord n : k) * root :=
      Subtype.ext (hγ.2 n)
    have hrootδ : puiseuxAut F H r δ root = c (δ.coord n : k) * root :=
      Subtype.ext (hδ.2 n)
    have hconst (a : k) : puiseuxAut F H r δ (c a) = c a := by
      have ha := hδ.1 (algebraMap k R a)
      rw [AlgEquiv.commutes] at ha
      exact ha
    have h := congrArg (fun y : puiseuxField r ↦ (y : Ω))
      (show puiseuxAut F H r δ (puiseuxAut F H r γ root) =
          c ((γ * δ).coord n : k) * root by
        rw [hrootγ, map_mul, hconst, hrootδ, ← mul_assoc, ← map_mul]
        rfl)
    exact h

end LiftComposition

theorem geomGenericPointAct_mul {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : EquivariantGenericCover F (AlgebraicClosure H)) (γ₁ γ₂ : ScalarLift F H)
    (x : ((genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E).obj) :
    geomGenericPointAct F H r E (γ₁ * γ₂) x =
      geomGenericPointAct F H r E γ₁ (geomGenericPointAct F H r E γ₂ x) := by
  let k := AlgebraicClosure H
  let x' : @AlgHom (HorizontalField k) E.alg.obj Ω _ _ _ _
      (((algebraMap (HorizontalField k) Ω).comp
        (HorizontalField.map (algebraMap k k))).toAlgebra) := x
  apply algHomWith_ext
    (((algebraMap (HorizontalField k) Ω).comp
      (HorizontalField.map (algebraMap k k))).toAlgebra)
  intro e
  change ((puiseuxAut F H r (γ₁ * γ₂)).symm
    ⟨x' (E.act (γ₁.scalar * γ₂.scalar) e), _⟩ : Ω) =
      ((puiseuxAut F H r γ₁).symm
        ⟨((puiseuxAut F H r γ₂).symm
          ⟨x' (E.act γ₂.scalar (E.act γ₁.scalar e)), _⟩ : Ω), _⟩ : Ω)
  rw [puiseuxAut_mul, RingEquiv.symm_trans_apply]
  have hsub :
      (⟨x' (E.act (γ₁.scalar * γ₂.scalar) e),
        finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩ : puiseuxField r) =
      ⟨x' (E.act γ₂.scalar (E.act γ₁.scalar e)),
        finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩ :=
    Subtype.ext (congrArg x' (E.act_mul γ₁.scalar γ₂.scalar e))
  exact congrArg (fun y : puiseuxField r ↦
    ((puiseuxAut F H r γ₁).symm ((puiseuxAut F H r γ₂).symm y) : Ω)) hsub

section OrbitContinuity

open Filter
open scoped Topology

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)

private theorem continuous_of_finite_evaluation {A B I C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [Finite B] [DiscreteTopology B]
    [TopologicalSpace C] [T2Space C] (f : A → B) (eval : B → I → C)
    (hinj : Function.Injective eval) (h : ∀ i, Continuous (fun a ↦ eval (f a) i)) :
    Continuous f :=
  ((continuous_of_discreteTopology (f := eval)).isClosedEmbedding hinj).isInducing.continuous_iff.mpr
    (continuous_pi_iff.mpr h)

private theorem puiseuxField_mem_stage {Ω : Type u} [Field Ω] [Algebra R Ω]
    (r : CompatibleZRoots k Ω) (w : puiseuxField r) :
    ∃ n : ℕ+, (w : Ω) ∈ IntermediateField.adjoin R {r.root n} := by
  let stage (n : ℕ+) := IntermediateField.adjoin R {r.root n}
  have hle (n m : ℕ+) : stage n ≤ stage (n * m) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, ← r.root_pow n m]
    exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) _
  have hdir : Directed (· ≤ ·) stage := by
    intro n m
    exact ⟨n * m, hle n m, mul_comm m n ▸ hle m n⟩
  have hw : (w : Ω) ∈ (↑(⨆ n, stage n) : Set Ω) := w.property
  rw [IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hw
  exact hw

private theorem scalar_eq_of_coord_eq {γ δ : ScalarLift F H} {n : ℕ+}
    (h : γ.coord n = δ.coord n) : γ.scalar = δ.scalar := by
  have hγ := γ.coord_pow 1 n
  have hδ := δ.coord_pow 1 n
  rw [one_mul, γ.coord_one] at hγ
  rw [one_mul, δ.coord_one] at hδ
  exact Units.map_injective (groundToAlgClosure F H).injective (hγ.symm.trans (h ▸ hδ))

private theorem puiseuxAut_eq_of_coord_eq {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (r : CompatibleZRoots k Ω) {γ δ : ScalarLift F H} {n : ℕ+}
    (h : γ.coord n = δ.coord n) (w : puiseuxField r)
    (hw : (w : Ω) ∈ IntermediateField.adjoin R {r.root n}) :
    puiseuxAut F H r γ w = puiseuxAut F H r δ w := by
  let stage := IntermediateField.adjoin R {r.root n}
  have hle : stage ≤ puiseuxField r :=
    le_iSup (fun m : ℕ+ ↦ IntermediateField.adjoin R {r.root m}) n
  let incl : stage →+* puiseuxField r := (IntermediateField.inclusion hle).toRingHom
  let g := (puiseuxAut F H r γ).toRingHom.comp incl
  let d := (puiseuxAut F H r δ).toRingHom.comp incl
  have heq (v : Ω) (hv : v ∈ stage) : g ⟨v, hv⟩ = d ⟨v, hv⟩ := by
    induction hv using IntermediateField.adjoin_induction R with
    | mem v hv =>
        obtain rfl := Set.mem_singleton_iff.mp hv
        apply Subtype.ext
        exact ((puiseuxAut_spec F H r γ).2 n).trans
          (h ▸ ((puiseuxAut_spec F H r δ).2 n).symm)
    | algebraMap v =>
        have hγ := (puiseuxAut_spec F H r γ).1 v
        rw [scalar_eq_of_coord_eq F H h] at hγ
        exact hγ.trans ((puiseuxAut_spec F H r δ).1 v).symm
    | add a b ha hb h₁ h₂ =>
        exact (map_add g ⟨a, ha⟩ ⟨b, hb⟩).trans
          ((congrArg₂ (· + ·) h₁ h₂).trans (map_add d _ _).symm)
    | inv a ha h₁ =>
        exact (map_inv₀ g ⟨a, ha⟩).trans ((congrArg Inv.inv h₁).trans (map_inv₀ d _).symm)
    | mul a b ha hb h₁ h₂ =>
        exact (map_mul g ⟨a, ha⟩ ⟨b, hb⟩).trans
          ((congrArg₂ (· * ·) h₁ h₂).trans (map_mul d _ _).symm)
  exact heq w hw

private theorem puiseuxAut_inv {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (r : CompatibleZRoots k Ω) (γ : ScalarLift F H) :
    puiseuxAut F H r γ⁻¹ = (puiseuxAut F H r γ).symm := by
  apply RingEquiv.ext
  intro w
  apply (puiseuxAut F H r γ).injective
  have h := DFunLike.congr_fun (puiseuxAut_mul F H r γ⁻¹ γ) w
  rw [inv_mul_cancel, puiseuxAut_one, RingEquiv.trans_apply] at h
  rw [RingEquiv.apply_symm_apply]
  exact h.symm

private theorem geomGenericPointAct_continuous_orbit {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra R Ω] (r : CompatibleZRoots k Ω) (E : EquivariantGenericCover F k)
    (x : ((genericFiberFunctor F H k Ω).obj E).obj) :
    Continuous (fun γ ↦ geomGenericPointAct F H r E γ x) := by
  let X := ((genericFiberFunctor F H k Ω).obj E).obj
  let _ : TopologicalSpace Ω := ⊥
  let _ : DiscreteTopology Ω := ⟨rfl⟩
  let pointMap := (algebraMap R Ω).comp (HorizontalField.map (algebraMap k k))
  let eval (y : X) : E.alg.obj → Ω := algHomWith_toRingHom pointMap.toAlgebra y
  let x' : @AlgHom R E.alg.obj Ω _ _ _ _ pointMap.toAlgebra := x
  apply continuous_of_finite_evaluation _ eval (fun _ _ heq ↦
    algHomWith_ext pointMap.toAlgebra (fun e ↦ congrFun heq e))
  intro e
  rw [continuous_iff_continuousAt]
  intro γ
  let w : puiseuxField r := ⟨x' (E.act γ.scalar e),
    finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩
  obtain ⟨n, hn⟩ := puiseuxField_mem_stage H r w
  let _ : TopologicalSpace kˣ := ⊥
  let _ : DiscreteTopology kˣ := ⟨rfl⟩
  have hcoord : Continuous (fun δ : ScalarLift F H ↦ δ.coord n) :=
    (continuous_apply n).comp continuous_induced_dom
  have hnear : ∀ᶠ δ in 𝓝 γ, δ.coord n = γ.coord n := by
    have ht := hcoord.continuousAt (x := γ)
    rw [ContinuousAt, nhds_discrete kˣ] at ht
    exact Filter.tendsto_pure.mp ht
  refine (continuousAt_const (y := eval (geomGenericPointAct F H r E γ x) e)).congr ?_
  filter_upwards [hnear] with δ hδ
  have hs := scalar_eq_of_coord_eq F H hδ
  have hw : (⟨x' (E.act δ.scalar e), finiteEtale_algHom_mem_puiseuxField H r E.alg x' _⟩ :
      puiseuxField r) = w :=
    Subtype.ext (congrArg (fun a ↦ x' (E.act a e)) hs)
  have hInv := puiseuxAut_eq_of_coord_eq F H r (γ := δ⁻¹) (δ := γ⁻¹)
    (congrArg Inv.inv hδ) w hn
  rw [puiseuxAut_inv, puiseuxAut_inv] at hInv
  change ((puiseuxAut F H r γ).symm w : Ω) = ((puiseuxAut F H r δ).symm _ : Ω)
  rw [hw, hInv]

end OrbitContinuity

theorem geomGenericPointAct_isContinuous {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : EquivariantGenericCover F (AlgebraicClosure H)) :
    let actObj : Action FintypeCat.{u} (ScalarLift F H) :=
      { V := (genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E
        ρ :=
          { toFun := fun γ ↦ End.of (FintypeCat.homMk (geomGenericPointAct F H r E γ))
            map_one' := by
              ext x
              exact geomGenericPointAct_one F H r E x
            map_mul' := fun γ₁ γ₂ ↦ by
              ext x
              exact geomGenericPointAct_mul F H r E γ₁ γ₂ x } }
    Action.IsContinuous actObj := by
  dsimp only
  constructor
  change Continuous (fun p : ScalarLift F H ×
    ((genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E).obj ↦
      geomGenericPointAct F H r E p.1 p.2)
  exact continuous_prod_of_discrete_right.mpr (geomGenericPointAct_continuous_orbit F H r E)

/-- Paper: Complete Theorem IV.1.2.3.1 (`iv:geompi`), p. 381. The functor sending an equivariant
finite étale cover of `𝒳_k` to its geometric fibre as a finite continuous `\widetilde{D}`-set. -/
@[expose] def geomGenericFiberAction (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    EquivariantGenericCover F (AlgebraicClosure H) ⥤
      ContAction FintypeCat.{u} (ScalarLift F H) where
  obj E :=
    ⟨{ V := (genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E
       ρ :=
         { toFun := fun γ ↦ End.of (FintypeCat.homMk (geomGenericPointAct F H r E γ))
           map_one' := by
             ext x
             exact geomGenericPointAct_one F H r E x
           map_mul' := fun γ₁ γ₂ ↦ by
             ext x
             exact geomGenericPointAct_mul F H r E γ₁ γ₂ x } },
      geomGenericPointAct_isContinuous F H r E⟩
  map {E₁ E₂} u :=
    { hom :=
        { hom := (genericFiberFunctor F H (AlgebraicClosure H) Ω).map u
          comm := fun γ ↦ by
            ext x
            let k := AlgebraicClosure H
            let x' : @AlgHom (HorizontalField k) E₁.alg.obj Ω _ _ _ _
                (((algebraMap (HorizontalField k) Ω).comp
                  (HorizontalField.map (algebraMap k k))).toAlgebra) := x
            apply algHomWith_ext
              (((algebraMap (HorizontalField k) Ω).comp
                (HorizontalField.map (algebraMap k k))).toAlgebra)
            intro e
            change ((puiseuxAut F H r γ).symm
              ⟨x' (E₁.act γ.scalar (u.toAlgHom e)), _⟩ : Ω) =
              ((puiseuxAut F H r γ).symm
                ⟨x' (u.toAlgHom (E₂.act γ.scalar e)), _⟩ : Ω)
            congr 2
            apply Subtype.ext
            exact congrArg x' (u.comm γ.scalar e) } }
  map_id _ := rfl
  map_comp _ _ := rfl

open scoped PreGaloisCategory in
theorem scalarLiftToGeomPi_continuous (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    let actIso (γ : ScalarLift F H) :
        genericFiberFunctor F H (AlgebraicClosure H) Ω ≅
          genericFiberFunctor F H (AlgebraicClosure H) Ω :=
      NatIso.ofComponents
        (fun E ↦ FintypeCat.equivEquivIso
          { toFun := geomGenericPointAct F H r E γ
            invFun := geomGenericPointAct F H r E γ⁻¹
            left_inv := fun x ↦ by
              rw [← geomGenericPointAct_mul, inv_mul_cancel, geomGenericPointAct_one]
            right_inv := fun x ↦ by
              rw [← geomGenericPointAct_mul, mul_inv_cancel, geomGenericPointAct_one] })
        (fun {E₁ E₂} u ↦ by
          ext x
          let k := AlgebraicClosure H
          let x' : @AlgHom (HorizontalField k) E₁.alg.obj Ω _ _ _ _
              (((algebraMap (HorizontalField k) Ω).comp
                (HorizontalField.map (algebraMap k k))).toAlgebra) := x
          apply algHomWith_ext
            (((algebraMap (HorizontalField k) Ω).comp
              (HorizontalField.map (algebraMap k k))).toAlgebra)
          intro e
          change ((puiseuxAut F H r γ).symm
            ⟨x' (u.toAlgHom (E₂.act γ.scalar e)), _⟩ : Ω) =
            ((puiseuxAut F H r γ).symm
              ⟨x' (E₁.act γ.scalar (u.toAlgHom e)), _⟩ : Ω)
          congr 2
          apply Subtype.ext
          exact congrArg x' (u.comm γ.scalar e).symm)
    Continuous (fun γ : ScalarLift F H ↦ Aut.of (actIso γ)) := by
  dsimp only
  rw [continuous_induced_rng, continuous_pi_iff]
  intro E
  apply continuous_of_finite_evaluation _ (fun s x ↦ s.asIso.hom x)
  · intro a b h
    ext x
    exact congrFun h x
  · exact geomGenericPointAct_continuous_orbit F H r E

/-- Paper: Complete Theorem IV.1.2.3.1, p. 381. The canonical continuous homomorphism
`\widetilde{D} → Π_{\overline H}` realizing the action `x ↦ γ⁻¹ ∘ x ∘ τ_a` on geometric fibres. -/
@[expose] def scalarLiftToGeomPi (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    ScalarLift F H →ₜ* Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω) where
  toFun γ :=
    Aut.of (NatIso.ofComponents
      (fun E ↦ FintypeCat.equivEquivIso
        { toFun := geomGenericPointAct F H r E γ
          invFun := geomGenericPointAct F H r E γ⁻¹
          left_inv := fun x ↦ by
            rw [← geomGenericPointAct_mul, inv_mul_cancel, geomGenericPointAct_one]
          right_inv := fun x ↦ by
            rw [← geomGenericPointAct_mul, mul_inv_cancel, geomGenericPointAct_one] })
      (fun {E₁ E₂} u ↦ by
        ext x
        let k := AlgebraicClosure H
        let x' : @AlgHom (HorizontalField k) E₁.alg.obj Ω _ _ _ _
            (((algebraMap (HorizontalField k) Ω).comp
              (HorizontalField.map (algebraMap k k))).toAlgebra) := x
        apply algHomWith_ext
          (((algebraMap (HorizontalField k) Ω).comp
            (HorizontalField.map (algebraMap k k))).toAlgebra)
        intro e
        change ((puiseuxAut F H r γ).symm
          ⟨x' (u.toAlgHom (E₂.act γ.scalar e)), _⟩ : Ω) =
          ((puiseuxAut F H r γ).symm
            ⟨x' (E₁.act γ.scalar (u.toAlgHom e)), _⟩ : Ω)
        congr 2
        apply Subtype.ext
        exact congrArg x' (u.comm γ.scalar e).symm))
  map_one' := by
    ext E x
    exact geomGenericPointAct_one F H r E x
  map_mul' γ₁ γ₂ := by
    ext E x
    exact geomGenericPointAct_mul F H r E γ₁ γ₂ x
  continuous_toFun := scalarLiftToGeomPi_continuous F H Ω r

/-- Paper: Complete Theorem IV.1.2.3.1, eq. (IV.1.2.3.3), p. 381. The natural continuous inertia
homomorphism `I_z → Π_{\overline H}` obtained by restricting `scalarLiftToGeomPi` to `I_z`. -/
@[expose] def inertiaToGeomPi (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    ParameterInertia H →ₜ* Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω) :=
  (scalarLiftToGeomPi F H Ω r).comp (ParameterInertia.toScalarLift F H)

section AlgebraicClosure
variable {k Ω : Type u} [Field k] [Field Ω]
variable [Algebra (HorizontalField k) Ω]
local notation "R" => HorizontalField k

private theorem parameterRoot_pow (r : CompatibleZRoots k Ω) (n : ℕ+) :
    r.root n ^ (n : ℕ) = algebraMap R Ω (HorizontalField.ofPowerSeries k PowerSeries.X) := by
  have h := r.root_pow 1 n
  rwa [one_mul, r.root_one] at h

private theorem puiseuxField_le_algebraicClosure (r : CompatibleZRoots k Ω) :
    puiseuxField r ≤ algebraicClosure R Ω := by
  change (⨆ n : ℕ+, IntermediateField.adjoin R {r.root n}) ≤ _
  refine iSup_le fun n ↦ IntermediateField.adjoin_le_iff.mpr ?_
  intro v hv
  obtain rfl := Set.mem_singleton_iff.mp hv
  apply mem_algebraicClosure_iff'.mpr
  refine ⟨Polynomial.X ^ (n : ℕ) - Polynomial.C (HorizontalField.ofPowerSeries k PowerSeries.X),
    Polynomial.monic_X_pow_sub_C _ n.ne_zero, ?_⟩
  change Polynomial.aeval (r.root n)
    (Polynomial.X ^ (n : ℕ) - Polynomial.C (HorizontalField.ofPowerSeries k PowerSeries.X)) = 0
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, parameterRoot_pow r n, sub_self]

private theorem puiseuxField_isAlgebraic (r : CompatibleZRoots k Ω) :
    Algebra.IsAlgebraic R (puiseuxField r) := by
  refine ⟨fun w ↦ ?_⟩
  exact (IntermediateField.isIntegral_iff.mpr
    (mem_algebraicClosure_iff'.mp (puiseuxField_le_algebraicClosure r w.property))).isAlgebraic

private theorem puiseuxField_isAlgClosure [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω]
    (r : CompatibleZRoots k Ω) : IsAlgClosure R (puiseuxField r) :=
  ⟨puiseuxField_isAlgClosed r, puiseuxField_isAlgebraic r⟩

end AlgebraicClosure

section GeometricDescent

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
variable (r : CompatibleZRoots (AlgebraicClosure H) Ω)
local notation "L" => puiseuxField r
open scoped LaurentSeries

private def parameterRoot (n : ℕ+) : L :=
  ⟨r.root n, le_iSup (fun m : ℕ+ ↦ IntermediateField.adjoin R {r.root m}) n
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩

private theorem parameterRoot_ne_zero (n : ℕ+) : parameterRoot H r n ≠ 0 := by
  intro hn
  have hz : HorizontalField.ofPowerSeries k PowerSeries.X ≠ 0 := by
    intro h
    have h' := congrArg (fun y : R ↦ (HorizontalField.toLaurentSeries k y).coeff ((1 : ℕ) : ℤ)) h
    rw [ofPowerSeries_coeff_nat (m := 1), PowerSeries.coeff_one_X, map_zero,
      HahnSeries.coeff_zero] at h'
    exact one_ne_zero h'
  have hp := parameterRoot_pow r n
  have ht : r.root n = 0 := congrArg (fun y : L ↦ (y : Ω)) hn
  rw [ht, zero_pow n.ne_zero] at hp
  exact ((map_ne_zero (algebraMap R Ω)).2 hz) hp.symm

-- The ratio of two n-th roots of z belongs to the algebraically closed
-- constant field. The root compatibilities then recover all inertia coordinates.
private theorem inertia_surjective (σ : L ≃ₐ[R] L) :
    ∃ i : ParameterInertia H,
      puiseuxAut F H r (ParameterInertia.toScalarLift F H i) = σ.toRingEquiv := by
  let t := parameterRoot H r
  let _ : Algebra k L := ((algebraMap R L).comp (algebraMap k R)).toAlgebra
  let q (n : ℕ+) : L := σ (t n) / t n
  have hpow (n : ℕ+) : t n ^ (n : ℕ) =
      algebraMap R L (HorizontalField.ofPowerSeries k PowerSeries.X) :=
    Subtype.ext (parameterRoot_pow r n)
  have hq (n : ℕ+) : q n ^ (n : ℕ) = 1 := by
    change (σ (t n) / t n) ^ (n : ℕ) = 1
    rw [div_pow, ← map_pow, hpow, AlgEquiv.commutes, div_self]
    rw [← hpow]
    exact pow_ne_zero _ (parameterRoot_ne_zero H r n)
  have hqr (n : ℕ+) : ∃ c : k, algebraMap k L c = q n := by
    let p : Polynomial k := Polynomial.X ^ (n : ℕ) - Polynomial.C 1
    have hp := Polynomial.monic_X_pow_sub_C (1 : k) n.ne_zero
    have hroot : (p.map (algebraMap k L)).IsRoot (q n) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      change Polynomial.aeval (q n) (Polynomial.X ^ (n : ℕ) - Polynomial.C 1) = 0
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hq, map_one, sub_self]
    exact (IsAlgClosed.splits p).mem_range_of_isRoot hp.ne_zero hroot
  choose c hc using hqr
  have hcn (n : ℕ+) : c n ^ (n : ℕ) = 1 := by
    apply (algebraMap k L).injective
    rw [map_pow, hc, hq, map_one]
  have hne (n : ℕ+) : c n ≠ 0 := by
    intro h
    exact zero_ne_one ((zero_pow n.ne_zero).symm.trans (h ▸ hcn n))
  let i : ParameterInertia H :=
    { coord := fun n ↦ ⟨Units.mk0 (c n) (hne n), (mem_rootsOfUnity _ _).mpr
        (Units.ext (hcn n))⟩
      compat := fun n m ↦ by
        apply Units.ext
        apply (algebraMap k L).injective
        have htm : t (n * m) ^ (m : ℕ) = t n := Subtype.ext (r.root_pow n m)
        change algebraMap k L (c (n * m) ^ (m : ℕ)) = algebraMap k L (c n)
        rw [map_pow, hc, hc]
        change (σ (t (n * m)) / t (n * m)) ^ (m : ℕ) = σ (t n) / t n
        rw [div_pow, ← map_pow, htm] }
  refine ⟨i, (existsUnique_puiseuxAut F H r (ParameterInertia.toScalarLift F H i)).unique
    (puiseuxAut_spec F H r _) ⟨?_, ?_⟩⟩
  · intro f
    change σ (algebraMap R L f) =
      algebraMap R L (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom 1) f)
    rw [AlgEquiv.commutes, map_one]
    congr 1
    apply (HorizontalField.toLaurentSeries k).injective
    ext n
    rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]
  · intro n
    have hs : σ (t n) = algebraMap k L (c n) * t n := by
      rw [hc]
      exact (div_mul_cancel₀ _ (parameterRoot_ne_zero H r n)).symm
    change (σ (t n) : Ω) = algebraMap R Ω (algebraMap k R (c n)) * r.root n
    rw [hs]
    rfl

private theorem inertia_injective :
    Function.Injective (fun i : ParameterInertia H ↦
      puiseuxAut F H r (ParameterInertia.toScalarLift F H i)) := by
  intro i j h
  dsimp only at h
  apply ParameterInertia.ext
  funext n
  apply Subtype.ext
  apply Units.ext
  let embed := (algebraMap R Ω).comp (algebraMap k R)
  apply embed.injective
  have hi := (puiseuxAut_spec F H r (ParameterInertia.toScalarLift F H i)).2 n
  have hj := (puiseuxAut_spec F H r (ParameterInertia.toScalarLift F H j)).2 n
  rw [h] at hi
  have hn : r.root n ≠ 0 := fun hz ↦ parameterRoot_ne_zero H r n (Subtype.ext hz)
  exact mul_right_cancel₀ hn (hi.symm.trans hj)

local notation "G" => ScalarLift F H
local notation "J" => ParameterInertia.toScalarLift F H
local notation "P" => puiseuxAut F H r
local notation "T" => genericFiberFunctor F H k Ω
local notation "U" => geomGenericFiberAction F H Ω r

private def inertiaGal : ParameterInertia H ≃* Gal(L/R) := by
  let f : ParameterInertia H → Gal(L/R) := fun i ↦
    AlgEquiv.ofCommutes (P (J i)) (fun a ↦ by
      rw [(puiseuxAut_spec F H r _).1]
      change algebraMap R L (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom 1) a) = _
      rw [map_one]
      congr 1
      apply (HorizontalField.toLaurentSeries k).injective
      ext n
      rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul])
  have hf : Function.Bijective f := by
    refine ⟨fun i j h ↦ inertia_injective F H r (congrArg AlgEquiv.toRingEquiv h), ?_⟩
    intro σ
    obtain ⟨i, hi⟩ := inertia_surjective F H r σ
    exact ⟨i, AlgEquiv.toRingEquiv_injective hi⟩
  refine { Equiv.ofBijective f hf with map_mul' := fun i j ↦ ?_ }
  apply AlgEquiv.ext
  intro w
  change P (J (i * j)) w = P (J i) (P (J j) w)
  rw [mul_comm, map_mul, puiseuxAut_mul, RingEquiv.trans_apply]

private theorem inertiaGal_symm_continuous :
    Continuous (inertiaGal F H r).symm := by
  have := puiseuxField_isAlgebraic r
  let _ : TopologicalSpace kˣ := ⊥
  have _ : DiscreteTopology kˣ := ⟨rfl⟩
  let e := inertiaGal F H r
  rw [continuous_induced_rng, continuous_pi_iff]
  intro n
  let coord : Gal(L/R) →* kˣ :=
    { toFun := fun σ ↦ (e.symm σ).coord n
      map_one' := by rw [map_one]; rfl
      map_mul' := fun σ τ ↦ by rw [map_mul]; rfl }
  change Continuous coord
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, nhds_discrete kˣ, map_one, Filter.tendsto_pure]
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := R) (parameterRoot H r n)).mem_nhds
    (Subgroup.one_mem _)] with σ hσ
  have he : P (J (e.symm σ)) (parameterRoot H r n) = parameterRoot H r n := by
    change e (e.symm σ) _ = _
    rw [e.apply_symm_apply]
    exact hσ
  have h := (puiseuxAut_spec F H r (J (e.symm σ))).2 n
  change (P (J (e.symm σ)) (parameterRoot H r n) : Ω) = _ at h
  rw [he] at h
  apply Units.ext
  let emb := (algebraMap R Ω).comp (algebraMap k R)
  apply emb.injective
  rw [Units.val_one, map_one]
  have hn : r.root n ≠ 0 := fun hz ↦ parameterRoot_ne_zero H r n (Subtype.ext hz)
  exact mul_right_cancel₀ hn (h.symm.trans (one_mul (r.root n)).symm)

-- Postcomposition on points corresponds to the *inverse* parameter lift.
private def galoisLift : Gal(L/R) →* G :=
  ((J).toMonoidHom.comp (inertiaGal F H r).symm.toMonoidHom)⁻¹

private theorem galoisLift_spec (σ : Gal(L/R)) :
    (P (galoisLift F H r σ)).symm = σ.toRingEquiv := by
  let e := inertiaGal F H r
  change (P (J (e.symm σ))⁻¹).symm = _
  rw [puiseuxAut_inv, RingEquiv.symm_symm]
  exact congrArg AlgEquiv.toRingEquiv (e.apply_symm_apply σ)

private def puiseuxPoints (E : EquivariantGenericCover F k) :
    ((T).obj E).obj ≃ (E.alg.obj →ₐ[R] L) := by
  let m := (algebraMap R Ω).comp (HorizontalField.map (algebraMap k k))
  have hm (a : R) : m a = algebraMap R Ω a := by
    simp only [m, RingHom.comp_apply, horizontal_map_self, RingHom.id_apply]
  let f (x : ((T).obj E).obj) : E.alg.obj →ₐ[R] L :=
    { (algHomWith_toRingHom m.toAlgebra x).codRestrict (puiseuxField r)
        (finiteEtale_algHom_mem_puiseuxField H r E.alg x) with
      commutes' := fun a ↦ Subtype.ext ((algHomWith_commutes m.toAlgebra x a).trans (hm a)) }
  let g (y : E.alg.obj →ₐ[R] L) : ((T).obj E).obj :=
    mkAlgHomWith m.toAlgebra ((puiseuxField r).val.comp y).toRingHom (fun a ↦ by
      change (y (algebraMap R E.alg.obj a) : Ω) = m a
      rw [AlgHom.commutes, hm]
      rfl)
  exact ⟨f, g, fun _ ↦ algHomWith_ext m.toAlgebra (fun _ ↦ rfl), fun _ ↦ AlgHom.ext fun _ ↦ rfl⟩

local notation "pt" => puiseuxPoints F H r
local notation "act" => geomGenericPointAct F H r

private theorem point_act (E : EquivariantGenericCover F k) (γ : G) (x : ((T).obj E).obj)
    (a : E.alg.obj) :
    pt E (act E γ x) a = (P γ).symm (pt E x (E.act γ.scalar a)) := rfl

private theorem point_galois (E : EquivariantGenericCover F k) (σ : Gal(L/R))
    (x : ((T).obj E).obj) :
    pt E (act E (galoisLift F H r σ) x) = σ.toAlgHom.comp (pt E x) := by
  apply AlgHom.ext
  intro a
  rw [point_act, galoisLift_spec]
  change σ (pt E x (E.act (1 : Fˣ)⁻¹ a)) = _
  rw [inv_one, E.act_one]
  rfl

private theorem horizontal_charZero : CharZero R := by
  constructor
  intro a b h
  apply (show Function.Injective (Nat.cast : ℕ → k) from Nat.cast_injective)
  apply (algebraMap k R).injective
  rwa [map_natCast, map_natCast]

private theorem point_separate (E : EquivariantGenericCover F k) {a b : E.alg.obj}
    (h : ∀ x, pt E x a = pt E x b) : a = b := by
  have := puiseuxField_isAlgClosed r
  apply GeometricDescent.separate R L E.alg.obj
  intro y
  obtain ⟨x, rfl⟩ := (pt E).surjective y
  exact h x

private theorem point_faithful : (U).Faithful := by
  constructor
  intro E B f g h
  apply EquivariantGenericCover.Hom.ext
  apply AlgHom.ext
  intro b
  apply point_separate F H r E
  intro x
  exact congrArg (fun m : (U).obj E ⟶ (U).obj B ↦ pt B (m.hom.hom x) b) h

private theorem point_full : (U).Full := by
  have := horizontal_charZero H
  have := puiseuxField_isAlgClosure r
  have := puiseuxField_isAlgClosed r
  have := IsAlgClosure.isGalois R L
  constructor
  intro E B v
  let v₀ : ((T).obj E).obj → ((T).obj B).obj := v.hom.hom
  let p (x : E.alg.obj →ₐ[R] L) := pt B (v₀ ((pt E).symm x))
  have hv (γ : G) (x : ((T).obj E).obj) :
      v₀ (act E γ x) = act B γ (v₀ x) :=
    ConcreteCategory.congr_hom (v.hom.comm γ) x
  have hp (σ : Gal(L/R)) (x : E.alg.obj →ₐ[R] L) :
      p (σ.toAlgHom.comp x) = σ.toAlgHom.comp (p x) := by
    obtain ⟨y, rfl⟩ := (pt E).surjective x
    dsimp only [p]
    rw [← point_galois, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hv, point_galois]
  obtain ⟨f, hf⟩ := GeometricDescent.pullback R L E.alg.obj p hp
  have he (x : ((T).obj E).obj) (b : B.alg.obj) :
      pt E x (f b) = pt B (v₀ x) b := by
    rw [hf]
    dsimp only [p]
    rw [Equiv.symm_apply_apply]
  have hc (a : Fˣ) (b : B.alg.obj) : E.act a (f b) = f (B.act a b) := by
    obtain ⟨γ, rfl⟩ := ScalarLift.proj_surjective F H a
    apply point_separate F H r E
    intro x
    apply (P γ).symm.injective
    change (P γ).symm (pt E x (E.act γ.scalar (f b))) = _
    rw [← point_act, he, hv, point_act, he]
    rfl
  refine ⟨⟨f, hc⟩, ObjectProperty.hom_ext _ (Action.Hom.ext ?_)⟩
  ext x
  apply (pt B).injective
  exact AlgHom.ext (fun b ↦ he x b)

section DescendedAction
variable (X : Type u) [MulAction (ScalarLift F H) X]
  [MulAction Gal((puiseuxField r)/(HorizontalField (AlgebraicClosure H))) X]
local notation "A" => GeometricDescent.functions R L X

-- The formula on p. 382 defines an action of the lifts on functions.
-- Equivariance makes inertia act trivially, so it factors through the scalars.
private theorem descended_action (hX : ∀ (σ : Gal(L/R)) (x : X), σ • x = galoisLift F H r σ • x) :
    ∃ τ : Fˣ → (A ≃+* A),
      (∀ (γ : G) (f : A) (x : X), (τ γ.scalar f).val x = P γ (f.val (γ • x))) ∧
      (∀ f, τ 1 f = f) ∧ (∀ a b f, τ (a * b) f = τ b (τ a f)) := by
  let op (γ : G) (f : A) : A :=
    ⟨fun x ↦ P γ (f.val (γ • x)), by
      intro σ x
      have hc : γ • (σ • x) = σ • (γ • x) := by
        rw [hX, hX, ← mul_smul, ← mul_smul, mul_comm]
      have he := galoisLift_spec F H r σ
      have hcomm := (puiseuxAut_mul F H r γ (galoisLift F H r σ)).symm.trans
        ((congrArg P (mul_comm _ _)).trans (puiseuxAut_mul F H r _ _))
      have hsym := congrArg RingEquiv.symm hcomm
      have hs := DFunLike.congr_fun hsym (P γ (f.val (γ • x)))
      rw [RingEquiv.symm_trans_apply, RingEquiv.symm_trans_apply, RingEquiv.symm_apply_apply, he] at hs
      change P γ (f.val (γ • (σ • x))) = σ (P γ (f.val (γ • x)))
      rw [hc, f.property]
      exact (P γ).eq_symm_apply.mp hs.symm⟩
  have one (f : A) : op 1 f = f := by
    apply Subtype.ext
    funext x
    change P 1 (f.val ((1 : G) • x)) = _
    rw [puiseuxAut_one, one_smul]
    rfl
  have mul (γ δ : G) (f : A) : op (γ * δ) f = op δ (op γ f) := by
    apply Subtype.ext
    funext x
    change P (γ * δ) (f.val ((γ * δ) • x)) = _
    rw [puiseuxAut_mul, mul_smul]
    rfl
  have ker (γ : G) (h : γ.scalar = 1) (f : A) : op γ f = f := by
    obtain ⟨i, hi⟩ := show γ⁻¹ ∈ (J).toMonoidHom.range by
      rw [(ParameterInertia.toScalarLift_spec F H).2.1, MonoidHom.mem_ker, map_inv]
      exact (congrArg Inv.inv h).trans inv_one
    let σ := inertiaGal F H r i
    have hγ : galoisLift F H r σ = γ := by
      change (J ((inertiaGal F H r).symm (inertiaGal F H r i)))⁻¹ = _
      rw [MulEquiv.symm_apply_apply]
      exact (congrArg Inv.inv hi).trans (inv_inv γ)
    apply Subtype.ext
    funext x
    change P γ (f.val (γ • x)) = f.val x
    apply (P γ).eq_symm_apply.mp
    rw [← hγ, galoisLift_spec, ← hX, f.property]
    rfl
  choose s hs using ScalarLift.proj_surjective F H
  have eq (γ : G) (f : A) : op (s γ.scalar) f = op γ f := by
    have hk : (γ⁻¹ * s γ.scalar).scalar = 1 := by
      change γ.scalar⁻¹ * ScalarLift.proj F H (s γ.scalar) = _
      rw [hs, inv_mul_cancel]
    have hh := mul (γ⁻¹ * s γ.scalar) γ f
    rwa [ker _ hk, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at hh
  let τ (a : Fˣ) : A ≃+* A :=
    { toFun := op (s a)
      invFun := op (s a)⁻¹
      left_inv := fun f ↦ by rw [← mul, mul_inv_cancel, one]
      right_inv := fun f ↦ by rw [← mul, inv_mul_cancel, one]
      map_add' := fun f g ↦ Subtype.ext (funext fun x ↦ map_add (P (s a)) _ _)
      map_mul' := fun f g ↦ Subtype.ext (funext fun x ↦ map_mul (P (s a)) _ _) }
  refine ⟨τ, fun γ f x ↦ congrArg (fun z : A ↦ z.val x) (eq γ f),
    fun f ↦ (eq 1 f).trans (one f), ?_⟩
  intro a b f
  have hh := eq (s a * s b) f
  change op (s (ScalarLift.proj F H (s a * s b))) f = _ at hh
  rw [map_mul, hs, hs, mul] at hh
  exact hh

end DescendedAction

private theorem point_essSurj : (U).EssSurj := by
  have := horizontal_charZero H
  have := puiseuxField_isAlgClosure r
  have := puiseuxField_isAlgClosed r
  have := IsAlgClosure.isGalois R L
  constructor
  intro Y
  let X := Y.obj.V.obj
  let _ : MulAction G X := inferInstanceAs (MulAction G (ToType Y.obj))
  let _ : MulAction Gal(L/R) X := MulAction.compHom X (galoisLift F H r)
  have hs (x : X) : IsClosed (MulAction.stabilizer Gal(L/R) x : Set Gal(L/R)) := by
    have hc : Continuous (galoisLift F H r) :=
      ((J).continuous.comp (inertiaGal_symm_continuous F H r)).inv
    have : ContinuousSMul G X := Y.property
    exact isClosed_eq ((continuous_id.smul continuous_const).comp hc) continuous_const
  let A := GeometricDescent.functions R L X
  obtain ⟨hf, he⟩ := GeometricDescent.finite_etale R L X
  obtain ⟨τ, ht, h1, hm⟩ := descended_action F H r X (fun _ _ ↦ rfl)
  have ha (a : Fˣ) (f : R) : τ a (algebraMap R A f) =
      algebraMap R A (zScaleEquiv (Units.map (algebraMap F k).toMonoidHom a) f) := by
    obtain ⟨γ, rfl⟩ := ScalarLift.proj_surjective F H a
    apply Subtype.ext
    funext x
    change (τ γ.scalar _).val x = _
    rw [ht]
    have halg : groundToAlgClosure F H = algebraMap F k := by
      ext b
      exact (IsScalarTower.algebraMap_apply F H k b).symm
    have h := (puiseuxAut_spec F H r γ).1 f
    rw [halg] at h
    exact h
  let E : EquivariantGenericCover F k :=
    ⟨CommAlgCat.FiniteEtale.of R A, τ, ha, h1, hm⟩
  let e : X ≃ (E.alg.obj →ₐ[R] L) :=
    Equiv.ofBijective _ (GeometricDescent.points R L X hs)
  let i := e.trans (pt E).symm
  have hi (x : X) : pt E (i x) = e x := (pt E).apply_symm_apply _
  refine ⟨E, ⟨(ObjectProperty.isoMk _ (Action.mkIso (M := Y.obj) (N := ((U).obj E).obj)
    (FintypeCat.equivEquivIso i) ?_)).symm⟩⟩
  intro γ
  ext x
  change i (γ • (x : X)) = act E γ (i x)
  apply (pt E).injective
  apply AlgHom.ext
  intro f
  rw [hi, point_act, hi]
  change (f : A).val (γ • x) = (P γ).symm ((τ γ.scalar f).val x)
  rw [ht, RingEquiv.symm_apply_apply]

end GeometricDescent

/-- Paper: Complete Theorem IV.1.2.3.1 (`iv:geompi`), part 1, p. 381 ("The geometric generic
fibre"). The finite étale covers of `𝒳_k` are equivalent to the finite continuous
`\widetilde{D}`-sets.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem geomGenericFiberAction_isEquivalence (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (geomGenericFiberAction F H Ω r).IsEquivalence :=
  ⟨point_faithful F H r, point_full F H r, point_essSurj F H r⟩

section Completion

open ProfiniteGrp

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)
variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
variable (r : CompatibleZRoots (AlgebraicClosure H) Ω)

-- Evaluate at the identity sheet of each scalar quotient. This fixes the
-- sign of the scalar projection for the given action on geometric points.
private theorem projection_scalar (γ : ScalarLift F H) :
    genericPiToScalar F H k Ω (scalarLiftToGeomPi F H Ω r γ) =
      ProfiniteCompletion.etaFn (GrpCat.of Fˣ) γ.scalar := by
  apply Subtype.ext
  funext N
  let G := (GrpCat.of Fˣ) ⧸ N.toSubgroup
  let E := scalarQuotientCover F k N
  let m := ProfiniteCompletion.etaFn (GrpCat.of Fˣ) γ.scalar
  let algMap := (algebraMap R Ω).comp (HorizontalField.map (algebraMap k k))
  let evalAt (s : G) : @AlgHom R E.alg.obj Ω _ _ _ _ algMap.toAlgebra :=
    @AlgHom.comp R E.alg.obj R Ω _ _ _ _ _ _ algMap.toAlgebra
      (@Algebra.ofId R Ω _ _ algMap.toAlgebra) (Pi.evalAlgHom R _ s)
  have heval : geomGenericPointAct F H r E γ (evalAt 1) = evalAt (m.val N) := by
    apply algHomWith_ext algMap.toAlgebra
    intro f
    have halg : groundToAlgClosure F H = algebraMap F k := by
      ext a
      exact (IsScalarTower.algebraMap_apply F H k a).symm
    let a := Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar
    have hx :
        (⟨evalAt 1 (E.act γ.scalar f), finiteEtale_algHom_mem_puiseuxField H r E.alg (evalAt 1) _⟩ :
          puiseuxField r) =
        algebraMap R (puiseuxField r) (zScaleEquiv a (f (m.val N))) := by
      apply Subtype.ext
      change algebraMap R Ω
        (HorizontalField.map (algebraMap k k)
          (zScaleEquiv (Units.map (algebraMap F k).toMonoidHom γ.scalar)
            (f (QuotientGroup.mk γ.scalar * 1)))) =
        algebraMap R Ω (zScaleEquiv a (f (QuotientGroup.mk γ.scalar)))
      rw [horizontal_map_self, RingHom.id_apply, mul_one]
      exact congrArg (fun j : F →+* k ↦
        algebraMap R Ω (zScaleEquiv (Units.map j.toMonoidHom γ.scalar)
          (f (QuotientGroup.mk γ.scalar)))) halg.symm
    change ((puiseuxAut F H r γ).symm
      ⟨evalAt 1 (E.act γ.scalar f), finiteEtale_algHom_mem_puiseuxField H r E.alg (evalAt 1) _⟩ : Ω) =
        algebraMap R Ω (HorizontalField.map (algebraMap k k) (f (m.val N)))
    rw [hx]
    exact puiseuxAut_symm_zScale F H r γ (f (m.val N))
  have hs : evalAt (m.val N) =
      evalAt ((genericPiToScalar F H k Ω (scalarLiftToGeomPi F H Ω r γ)).val N) := by
    rw [← heval]
    exact genericPiToScalar_spec F H k Ω (scalarLiftToGeomPi F H Ω r γ) N
  classical
  by_contra hn
  let f : G → R := fun s ↦ if s = m.val N then 1 else 0
  have h := congrArg (fun x ↦ algHomWith_toRingHom algMap.toAlgebra x (f : E.alg.obj)) hs
  change algMap (f (m.val N)) =
    algMap (f ((genericPiToScalar F H k Ω (scalarLiftToGeomPi F H Ω r γ)).val N)) at h
  have hv := algMap.injective h
  have hne : ((genericPiToScalar F H k Ω (scalarLiftToGeomPi F H Ω r γ)).val N) ≠ m.val N := hn
  have hf₁ : f (m.val N) = 1 := ite_eq_left rfl
  have hf₂ : f ((genericPiToScalar F H k Ω (scalarLiftToGeomPi F H Ω r γ)).val N) = 0 :=
    ite_eq_right hne
  exact one_ne_zero (hf₁.symm.trans (hv.trans hf₂))

include r in
private theorem projection_surjective :
    Function.Surjective (genericPiToScalar F H k Ω) := by
  let ρ := genericPiToScalar F H k Ω
  have hclosed : IsClosed (Set.range (fun g ↦ ρ g)) :=
    (isCompact_range ρ.continuous_toFun).isClosed
  change Function.Surjective (fun g ↦ ρ g)
  rw [← Set.range_eq_univ, ← hclosed.closure_eq]
  exact ((ProfiniteCompletion.denseRange (G := GrpCat.of Fˣ)).mono (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨γ, hγ⟩ := ScalarLift.proj_surjective F H a
    exact ⟨scalarLiftToGeomPi F H Ω r γ, (projection_scalar F H Ω r γ).trans
      (congrArg (ProfiniteCompletion.etaFn (GrpCat.of Fˣ)) hγ)⟩)).closure_eq

private theorem inertia_range_le_ker :
    (inertiaToGeomPi F H Ω r).toMonoidHom.range ≤ (genericPiToScalar F H k Ω).toMonoidHom.ker := by
  rintro _ ⟨i, rfl⟩
  change genericPiToScalar F H k Ω
    (scalarLiftToGeomPi F H Ω r (ParameterInertia.toScalarLift F H i)) = 1
  rw [projection_scalar]
  rfl

local notation "T" => genericFiberFunctor F H k Ω
local notation "U" => geomGenericFiberAction F H Ω r
local notation "α" => scalarLiftToGeomPi F H Ω r
local notation "J" => ParameterInertia.toScalarLift F H
local notation "ι" => inertiaToGeomPi F H Ω r
local notation "ρ" => genericPiToScalar F H k Ω
local notation "m" => Nat.card (CommGroup.torsion Fˣ)
local notation "Q" => ProfiniteCompletion.completion (GrpCat.of (Fˣ ⧸ CommGroup.torsion Fˣ))

private theorem completed_decomposition :
    (∀ x y : Aut (T), x * y = y * x) ∧ Function.Injective (ι) ∧
    (ρ).toMonoidHom.ker ≤ (ι).toMonoidHom.range ∧
    ∃ e : Aut (T) ≃ₜ* ParameterInertia H × Q,
      ∀ x : ParameterInertia H, e (ι x) = (x ^ m, 1) := by
  have := geomGenericFiberAction_isEquivalence F H Ω r
  have hd : DenseRange (α) := GeometricCompletion.dense (U) (α) (fun _ _ _ ↦ rfl)
  obtain ⟨s, i, t, hs, ht, hN, hG, hJ, hf⟩ := GeometricScalars.decomposition F H
  have hi : Function.Injective (fun x ↦ α (i x)) :=
    GeometricCompletion.injective_retract (U) (α) (fun _ _ _ ↦ rfl) i t ht
  obtain ⟨hc, e, he, hk⟩ := GeometricCompletion.product (α) hd
    (ScalarLift.proj F H) (ρ) (projection_scalar F H Ω r) (CommGroup.torsion Fˣ)
    s i hi hs hN (fun g ↦ ⟨_, _, hG g⟩)
  refine ⟨hc, ?_, ?_, e, ?_⟩
  · intro x y hxy
    change α (J x) = α (J y) at hxy
    rw [← hJ, ← hJ] at hxy
    apply (ParameterInertia.toScalarLift_spec F H).1
    rw [← hJ, ← hJ, hi hxy]
  · intro b hb
    obtain ⟨x, hx, hp⟩ := hk b hb
    have hr : i x ∈ (J).toMonoidHom.range := by
      rw [(ParameterInertia.toScalarLift_spec F H).2.1]
      exact hp
    obtain ⟨z, hz⟩ := hr
    exact ⟨z, (congrArg (α) hz).trans hx.symm⟩
  · intro x
    change e (α (J x)) = _
    rw [← hJ, he]

end Completion

/-- Paper: Complete Theorem IV.1.2.3.1 (`iv:geompi`), eq. (IV.1.2.3.3) (`iv:geomseq`), p. 381.
There is a natural short exact sequence of abelian profinite groups
`1 → I_z → Π_{\overline H} →[ρ] \widehat{D} → 1`.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem geomGenericPi_exact_seq (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (∀ x y : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω), x * y = y * x) ∧
    Function.Injective (inertiaToGeomPi F H Ω r) ∧
    Function.Surjective (genericPiToScalar F H (AlgebraicClosure H) Ω) ∧
    (inertiaToGeomPi F H Ω r).toMonoidHom.range =
      (genericPiToScalar F H (AlgebraicClosure H) Ω).toMonoidHom.ker := by
  obtain ⟨hcomm, hinj, hker, _⟩ := completed_decomposition F H Ω r
  exact ⟨hcomm, hinj, projection_surjective F H Ω r,
    le_antisymm (inertia_range_le_ker F H Ω r) hker⟩

/-- Paper: Complete Theorem IV.1.2.3.1 (`iv:geompi`), eq. (IV.1.2.3.4) (`iv:geomsplit`), p. 381.
With `m = |μ(F)|` the number of roots of unity of `F`, there is a noncanonical isomorphism of
profinite groups `Π_{\overline H} ≃ \widehat{ℤ}(1) × \widehat{D / μ(F)}` under which the image
of `I_z` is `m \widehat{ℤ}(1)` (the subgroup of `m`-th powers in `ParameterInertia H`) in the
first factor.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem geomGenericPi_split_iso (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    ∃ e : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω) ≃ₜ*
        ParameterInertia H ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Fˣ ⧸ CommGroup.torsion Fˣ)),
      Set.range (fun x : ParameterInertia H ↦ e (inertiaToGeomPi F H Ω r x)) =
        { p | (∃ y : ParameterInertia H, y ^ Nat.card (CommGroup.torsion Fˣ) = p.1) ∧
              p.2 = 1 } := by
  obtain ⟨_, _, _, e, he⟩ := completed_decomposition F H Ω r
  refine ⟨e, Set.ext fun p ↦ ?_⟩
  constructor
  · rintro ⟨x, rfl⟩
    dsimp only
    rw [he]
    exact ⟨⟨x, rfl⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, hp⟩
    exact ⟨y, (he y).trans (Prod.ext hy hp.symm)⟩

end GeometricGenericFibreTheorem

section GeometricPaperSpecializations

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Theorem IV.1.2.3.1, pp. 381–382. The geometric fibre functor gives the equivalence with finite continuous lift-group actions.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem geomGenericFiberAction_isEquivalence_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (geomGenericFiberAction F H Ω r).IsEquivalence :=
  geomGenericFiberAction_isEquivalence F H Ω r

/-- Paper: Complete Theorem IV.1.2.3.1, pp. 381–382. The parameter inertia is the kernel of the scalar projection.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem geomGenericPi_exact_seq_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (∀ x y : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω), x * y = y * x) ∧
    Function.Injective (inertiaToGeomPi F H Ω r) ∧
    Function.Surjective (genericPiToScalar F H (AlgebraicClosure H) Ω) ∧
    (inertiaToGeomPi F H Ω r).toMonoidHom.range =
      (genericPiToScalar F H (AlgebraicClosure H) Ω).toMonoidHom.ker :=
  geomGenericPi_exact_seq F H Ω r

/-- Paper: Complete Theorem IV.1.2.3.1, pp. 381–382. The product decomposition sends parameter inertia to the indicated power subgroup.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem geomGenericPi_split_iso_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    ∃ e : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω) ≃ₜ*
        ParameterInertia H ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Fˣ ⧸ CommGroup.torsion Fˣ)),
      Set.range (fun x : ParameterInertia H ↦ e (inertiaToGeomPi F H Ω r x)) =
        { p | (∃ y : ParameterInertia H, y ^ Nat.card (CommGroup.torsion Fˣ) = p.1) ∧
              p.2 = 1 } :=
  geomGenericPi_split_iso F H Ω r

end GeometricPaperSpecializations

end Masullo.PartIV.Chapter1
