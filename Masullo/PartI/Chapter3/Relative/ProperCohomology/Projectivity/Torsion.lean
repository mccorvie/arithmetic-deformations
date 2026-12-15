module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Lifting
public import StacksFrontier.Homology.DerivedComplete.PrincipalTorsionTower

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27. The principal Koszul tower and its Bocksteins.
For a complex `K` we use the cones of `t^(n+1)`. The boundary between two adjacent
precisions factors through the boundary to `H^(i+1)(K)` followed by reduction modulo
`t`. Rational surjectivity kills this composite because its target is torsion-free.
Thus all power torsion is divisible by `t`, and derived completeness kills it. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Pretriangulated DerivedCategory PrincipalTorsionTower
open DerivedCompleteRecurrence
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] derivedHomologyFunctorLinear

variable {A : Type} [CommRing A] (t : A) (K : DerivedCategory (ModuleCat.{0} A))
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)

/-- Cohomology of the derived reduction modulo `t^(n+1)`, in the Stacks principal
Koszul model. For a regular parameter this computes derived tensor with the quotient. -/
@[expose] def precision (i : ℤ) (n : ℕ) : ModuleCat.{0} A :=
  (H i).obj ((principalDerivedTensorSystem A t K).obj ⟨n⟩)

/-- The transition from exponent `n+2` to `n+1`. -/
@[expose] def reduction (i : ℤ) (n : ℕ) : precision t K i (n+1) ⟶ precision t K i n :=
  (H i).map ((principalDerivedTensorSystem A t K).map (homOfLE (Nat.le_succ n)).op)

/-- The map on cohomology induced by the quotient at precision `n+1`. -/
@[expose] def toPrecision (i : ℤ) (n : ℕ) : (H i).obj K ⟶ precision t K i n :=
  (H i).map (Q.objObjPreimageIso K).inv ≫
    (H i).map (Q.map (CochainComplex.mappingCone.inr (t ^ (n+1) • 𝟙 (Q.objPreimage K))))

section Triangles

private def triangle (n : ℕ) : Triangle (DerivedCategory (ModuleCat.{0} A)) :=
  Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (t ^ (n+1) • 𝟙 (Q.objPreimage K)))

private theorem distinguished (n : ℕ) : triangle t K n ∈ distTriang _ :=
  DerivedCategory.mappingCone_triangle_distinguished _

private def transition (n : ℕ) : triangle t K (n+1) ⟶ triangle t K n :=
  Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap _ _
    (t • 𝟙 (Q.objPreimage K)) (𝟙 _) (by
      simp only [Linear.comp_smul, Category.comp_id, smul_smul, pow_succ',
        mul_comm]))

private theorem reduction_eq (i : ℤ) (n : ℕ) :
    reduction t K i n = (H i).map (transition t K n).hom₃ := by
  dsimp only [reduction, principalDerivedTensorSystem, principalComplexSystem, Functor.comp_map]
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

private theorem scalar (i : ℤ) (a : A) :
    (H i).map (Q.map (a • 𝟙 (Q.objPreimage K))) =
      a • 𝟙 ((H i).obj (Q.obj (Q.objPreimage K))) := by
  rw [Functor.map_smul, Functor.map_smul, Q.map_id, (H i).map_id]

private theorem scalar_apply (i : ℤ) (n : ℕ) (x : (H i).obj (Q.obj (Q.objPreimage K))) :
    (H i).map (triangle t K n).mor₁ x = t ^ (n+1) • x := by
  change (H i).map (Q.map (t ^ (n+1) • 𝟙 (Q.objPreimage K))) x = _
  rw [scalar]
  rfl

/-- Boundary of the triangle for multiplication by `t^(n+1)`, transported
back to the given object of the derived category. -/
def boundary (i j : ℤ) (hij : i + 1 = j) (n : ℕ) :
    precision t K i n ⟶ (H j).obj K :=
  (H 0).homologySequenceδ (triangle t K n) i j hij ≫ (H j).map (Q.objObjPreimageIso K).hom

/-- Naturality of the boundary under a transition in the Koszul tower. -/
theorem boundary_reduction (i j : ℤ) (hij : i + 1 = j) (n : ℕ)
    (x : precision t K i (n+1)) :
    boundary t K i j hij n (reduction t K i n x) =
      t • boundary t K i j hij (n+1) x := by
  let δ (m : ℕ) : precision t K i m ⟶ (H j).obj (Q.obj (Q.objPreimage K)) :=
    (H 0).homologySequenceδ (triangle t K m) i j hij
  have he : reduction t K i n ≫ δ n =
      δ (n+1) ≫ (H j).map (Q.map (t • 𝟙 (Q.objPreimage K))) := by
    rw [reduction_eq]
    exact (H 0).homologySequenceδ_naturality (transition t K n) i j hij
  rw [scalar] at he
  change (H j).map (Q.objObjPreimageIso K).hom ((reduction t K i n ≫ δ n) x) =
    t • (H j).map (Q.objObjPreimageIso K).hom (δ (n+1) x)
  rw [he, ← map_smul]
  rfl

/-- Exactness of the cone triangle on the source of reduction. This direction
does not require any control of torsion or any completeness hypothesis. -/
theorem toPrecision_eq_zero_iff (i : ℤ) (n : ℕ) (x : (H i).obj K) :
    toPrecision t K i n x = 0 ↔ ∃ y, t ^ (n+1) • y = x := by
  let e := (H i).mapIso (Q.objObjPreimageIso K)
  let f := (H i).map (triangle t K n).mor₁
  let g := (H i).map (triangle t K n).mor₂
  change g (e.inv x) = 0 ↔ _
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      ((H 0).homologySequence_exact₂ (triangle t K n) (distinguished t K n) i) _ hx
    change f y = e.inv x at hy
    have he := (scalar_apply t K i n y).symm.trans hy
    exact ⟨e.hom y, ((e.hom.hom.map_smul _ _).symm.trans (congrArg e.hom he)).trans
      (Iso.inv_hom_id_apply e x)⟩
  · rintro ⟨y, rfl⟩
    rw [map_smul, ← scalar_apply t K i n]
    have hz : f ≫ g = 0 := (H 0).homologySequence_comp _ (distinguished t K n) i
    change (f ≫ g) (e.inv y) = 0
    rw [hz]
    rfl

/-- Exactly the classes killed by the indicated power occur as boundaries. -/
theorem mem_boundary_iff (i j : ℤ) (hij : i + 1 = j) (n : ℕ)
    (x : (H j).obj K) :
    (∃ y, boundary t K i j hij n y = x) ↔ t ^ (n+1) • x = 0 := by
  let e := (H j).mapIso (Q.objObjPreimageIso K)
  let f := (H j).map (triangle t K n).mor₁
  let δ : precision t K i n ⟶ (H j).obj (Q.obj (Q.objPreimage K)) :=
    (H 0).homologySequenceδ (triangle t K n) i j hij
  constructor
  · rintro ⟨y, rfl⟩
    have hz : δ ≫ f = 0 := (H 0).homologySequenceδ_comp _ (distinguished t K n) i j hij
    change t ^ (n+1) • e.hom (δ y) = 0
    rw [← map_smul, ← scalar_apply t K j n]
    change e.hom ((δ ≫ f) y) = 0
    rw [hz]
    exact map_zero e.hom.hom
  · intro hx
    have hf : f (e.inv x) = 0 := by
      dsimp only [f]
      rw [scalar_apply, ← map_smul, hx, map_zero]
      rfl
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      ((H 0).homologySequence_exact₁ _ (distinguished t K n) i j hij) _ hf
    exact ⟨y, (congrArg e.hom hy).trans (Iso.inv_hom_id_apply e x)⟩

private theorem lift_of_boundary_zero (i : ℤ) (n : ℕ) (x : precision t K i n)
    (hx : boundary t K i (i+1) rfl n x = 0) :
    ∃ y, toPrecision t K i n y = x := by
  let e := (H i).mapIso (Q.objObjPreimageIso K)
  let e' := (H (i+1)).mapIso (Q.objObjPreimageIso K)
  let δ : precision t K i n ⟶ (H (i+1)).obj (Q.obj (Q.objPreimage K)) :=
    (H 0).homologySequenceδ (triangle t K n) i (i+1) rfl
  have he : δ x = 0 := by
    apply (ModuleCat.mono_iff_injective e'.hom).mp inferInstance
    rw [map_zero]
    exact hx
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((H 0).homologySequence_exact₃ _ (distinguished t K n) i (i+1) rfl) _ he
  refine ⟨e.hom y, ?_⟩
  change (H i).map (triangle t K n).mor₂ (e.inv (e.hom y)) = x
  exact (congrArg ((H i).map (triangle t K n).mor₂)
    (Iso.hom_inv_id_apply e y)).trans hy

/-- The reduction maps are compatible at successive precisions. -/
theorem toPrecision_reduction (i : ℤ) (n : ℕ) :
    toPrecision t K i (n+1) ≫ reduction t K i n = toPrecision t K i n := by
  have he := (transition t K n).comm₂
  rw [show (transition t K n).hom₂ = 𝟙 _ from Q.map_id _] at he
  have hcomp := he.trans (Category.id_comp (triangle t K n).mor₂)
  rw [reduction_eq]
  let v := (H i).map (Q.objObjPreimageIso K).inv
  change (v ≫ (H i).map (triangle t K (n+1)).mor₂) ≫ _ = v ≫ (H i).map (triangle t K n).mor₂
  rw [Category.assoc]
  exact congrArg (fun f : (H i).obj (Q.obj (Q.objPreimage K)) ⟶ precision t K i n => v ≫ f)
    (((H i).map_comp (triangle t K (n+1)).mor₂ (transition t K n).hom₃).symm.trans
      (congrArg (H i).map hcomp))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The obstruction to lifting a class
one more step is precisely its boundary reduced to the special fibre.
This assertion does not require completeness or flatness. -/
theorem mem_reduction_iff (i : ℤ) (n : ℕ) (x : precision t K i n) :
    (∃ y, reduction t K i n y = x) ↔
      toPrecision t K (i+1) 0 (boundary t K i (i+1) rfl n x) = 0 := by
  rw [toPrecision_eq_zero_iff, pow_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (boundary_reduction t K i (i+1) rfl n y).symm⟩
  · rintro ⟨z, hz⟩
    have hz' : t ^ (n+1+1) • z = 0 := by
      rw [pow_succ t (n+1), mul_smul, hz]
      exact (mem_boundary_iff t K i (i+1) rfl n _).mp ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (mem_boundary_iff t K i (i+1) rfl (n+1) z).mpr hz'
    have hb : boundary t K i (i+1) rfl n (x - reduction t K i n y) = 0 := by
      rw [map_sub, boundary_reduction, hy, hz, sub_self]
    obtain ⟨w, hw⟩ := lift_of_boundary_zero t K i n _ hb
    have hw' : reduction t K i n (toPrecision t K i (n+1) w) = toPrecision t K i n w :=
      congrArg (fun f : (H i).obj K ⟶ precision t K i n => f w) (toPrecision_reduction t K i n)
    exact ⟨toPrecision t K i (n+1) w + y, by rw [map_add, hw', hw, sub_add_cancel]⟩

end Triangles

/-- A transition on cohomology after tensoring over the integers with `ℚ`. -/
@[expose] def rationalReduction (i : ℤ) (n : ℕ) :
    ℚ ⊗[ℤ] precision t K i (n+1) →ₗ[ℤ] ℚ ⊗[ℤ] precision t K i n :=
  LinearMap.lTensor ℚ (reduction t K i n).hom.toAddMonoidHom.toIntLinearMap

section Rational

private theorem vanish_of_rational_surj {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module.Flat ℤ W]
    (f : U →ₗ[ℤ] V) (g : V →ₗ[ℤ] W) (hs : Function.Surjective (f.lTensor ℚ))
    (hz : ∀ x, g (f x) = 0) (x : V) : g x = 0 := by
  let a := Algebra.linearMap ℤ ℚ
  have ha : Function.Injective a := Int.cast_injective
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := W) a ha
  suffices (1 : ℚ) ⊗ₜ[ℤ] g x = 0 by
    have he : (1 : ℤ) ⊗ₜ[ℤ] g x = 0 := hi (by
      rw [LinearMap.rTensor_tmul, map_zero, show a 1 = 1 from map_one (algebraMap ℤ ℚ)]
      exact this)
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.lid ℤ W) he
  have hgf : g.comp f = 0 := LinearMap.ext hz
  obtain ⟨y, hy⟩ := hs ((1 : ℚ) ⊗ₜ[ℤ] x)
  rw [← LinearMap.lTensor_tmul, ← hy, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgf,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- The Bockstein with values in the special fibre vanishes integrally. -/
theorem bockstein_zero (i j : ℤ) (hij : i + 1 = j) (n : ℕ)
    [Module.Flat ℤ (precision t K j 0)] (hs : Function.Surjective (rationalReduction t K i n))
    (x : precision t K i n) :
    toPrecision t K j 0 (boundary t K i j hij n x) = 0 := by
  apply vanish_of_rational_surj (reduction t K i n).hom.toAddMonoidHom.toIntLinearMap
    (boundary t K i j hij n ≫ toPrecision t K j 0).hom.toAddMonoidHom.toIntLinearMap hs _ x
  intro y
  change toPrecision t K j 0 (boundary t K i j hij n (reduction t K i n y)) = 0
  rw [boundary_reduction, toPrecision_eq_zero_iff, pow_one]
  exact ⟨_, rfl⟩

end Rational

/-- Derived completeness at a single parameter gives uniqueness of the
inhomogeneous recurrence on each cohomology module. -/
theorem recurrence_injective (hc : IsDerivedCompleteAt K t) (i : ℤ) :
    Function.Injective (recurrence (M := (H i).obj K) t) := by
  have : IsIso (oneSubSmulShift K t) := hc
  exact ((isIso_oneSubSmulShift_moduleCat_iff _ t).mp
    ((isIso_homology_map_oneSubSmulShift_iff A K t i).mp inferInstance)).1

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Torsion control in one degree. Only the
rational transitions in the preceding degree and integral torsion-freeness
of the given degree of the special fibre are needed. No boundedness or
finite generation of any cohomology module is required. -/
theorem regular_of_rationalReduction (hc : IsDerivedCompleteAt K t)
    (i j : ℤ) (hij : i + 1 = j) [Module.Flat ℤ (precision t K j 0)]
    (hs : ∀ n, Function.Surjective (rationalReduction t K i n)) :
    IsSMulRegular ((H j).obj K) t := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  let D : (H j).obj K → Prop := fun x => ∃ n : ℕ, t ^ (n+1) • x = 0
  have hd : ∀ x, D x → ∃ y, D y ∧ t • y = x := by
    rintro x ⟨n, hn⟩
    obtain ⟨z, hz⟩ := (mem_boundary_iff t K i j hij n x).mpr hn
    have hu := bockstein_zero t K i j hij n (hs n) z
    rw [hz, toPrecision_eq_zero_iff, pow_one] at hu
    obtain ⟨y, hy⟩ := hu
    exact ⟨y, ⟨n+1, by rw [pow_succ _ (n+1), mul_smul, hy, hn]⟩, hy⟩
  exact fun x hx => eq_zero_of_divisible t (recurrence_injective t K hc j) D hd x
    ⟨0, by simpa only [Nat.zero_add, pow_one] using hx⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Reduction of cohomology onto every derived
precision is surjective. Together with `toPrecision_eq_zero_iff` this identifies
the latter with ordinary reduction modulo the same power. -/
theorem toPrecision_surjective (hc : IsDerivedCompleteAt K t) (i : ℤ)
    [Module.Flat ℤ (precision t K (i+1) 0)]
    (hs : ∀ n, Function.Surjective (rationalReduction t K i n)) (n : ℕ) :
    Function.Surjective (toPrecision t K i n) :=
  fun x => lift_of_boundary_zero t K i n x
    (isSMulRegular_iff_right_eq_zero_of_smul.mp
      ((regular_of_rationalReduction t K hc i (i+1) rfl hs).pow (n+1)) _
      ((mem_boundary_iff t K i (i+1) rfl n _).mp ⟨x, rfl⟩))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For each individual transition, integral
surjectivity follows from rational surjectivity and integer flatness of
the next special fibre group. No completeness is needed. -/
theorem reduction_surjective (i : ℤ) (n : ℕ)
    [Module.Flat ℤ (precision t K (i+1) 0)]
    (hs : Function.Surjective (rationalReduction t K i n)) :
    Function.Surjective (reduction t K i n) :=
  fun x => (mem_reduction_iff t K i n x).mpr (bockstein_zero t K i (i+1) rfl n hs x)

end Masullo.ADII.Scholze.Projectivity
