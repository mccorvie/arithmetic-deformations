module

public import Masullo.AppendixA.Relative.Construction.Classes
public import StacksFrontier.RingTheory.DeRham.WedgeLeibniz

/-! Differential forms as representatives of integer-graded cohomology classes. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.Form

open CategoryTheory HomologicalComplex KaehlerDifferential
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
variable {p q n : ℕ}
local notation "emb" => ComplexShape.embeddingUpNat
local notation "DR" => deRhamComplex R B
local notation "K" => HomologicalComplex.extend (DR) emb
local notation "Ω[" i "]" => ⋀[B]^i (KaehlerDifferential R B)
local notation "δ[" i "]" => deRhamDifferential (A := R) (B := B) i

variable (R B) in
/-- Identify actual forms with the nonnegative terms of the integer extension. -/
@[expose] def put (n : ℕ) : Ω[n] ≃ₗ[R] (K).X n :=
  ((DR).extendXIso emb (ComplexShape.embeddingUpNat_f n)).toLinearEquiv.symm

theorem put_d (x : Ω[n]) :
    (K).d n (↑(n+1 : ℕ)) (put R B n x) = put R B (n+1) (δ[n] x) := by
  rw [extend_d_eq _ _ (ComplexShape.embeddingUpNat_f n) (ComplexShape.embeddingUpNat_f (n+1)),
    ModuleCat.comp_apply, ModuleCat.comp_apply, deRhamComplex_d]
  change put R B (n+1) (δ[n] ((put R B n).symm (put R B n x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem closed {x : Ω[n]} {a : (K).homology n} (h : IsClassOf a (put R B n x)) :
    δ[n] x = 0 := by
  apply (put R B (n+1)).injective
  rw [map_zero, ← put_d]
  exact class_closed h _

/-- Exact forms in the extended de Rham complex, including degree zero. -/
@[expose] def ExactForm (x : Ω[n]) : Prop :=
  ∃ t, (K).d ((n:ℤ)-1) n t = put R B n x

theorem exact_sub {x y : Ω[n]} {a : (K).homology n} (h : IsClassOf a (put R B n x))
    (k : IsClassOf a (put R B n y)) : ExactForm (x-y) := by
  unfold ExactForm
  rw [map_sub]
  exact (class_eq h k).mp rfl

theorem exact_zero : ExactForm (0 : Ω[n]) := ⟨0, by rw [map_zero, map_zero]⟩

theorem exact_zero_iff {x : Ω[0]} (h : ExactForm x) : x = 0 := by
  obtain ⟨t, ht⟩ := h
  have e := (DR).isZero_extend_X emb ((↑(0:ℕ) : ℤ)-1) (fun i hi => by
    change (i : ℤ) = _ at hi
    omega)
  rw [e.eq_of_src ((K).d _ _) 0] at ht
  exact (put R B 0).injective (ht.symm.trans (map_zero _).symm)

theorem exact_succ {x : Ω[n+1]} : ExactForm x ↔ ∃ y : Ω[n], δ[n] y = x := by
  unfold ExactForm
  rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨y,rfl⟩ := (put R B n).surjective t
    exact ⟨y, (put R B (n+1)).injective ((put_d y).symm.trans ht)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_, put_d y⟩

theorem ExactForm.add {x y : Ω[n]} (hx : ExactForm x) (hy : ExactForm y) : ExactForm (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨u+v, by rw [map_add, hu, hv, map_add]⟩

theorem ExactForm.smul {x : Ω[n]} (hx : ExactForm x) (r : R) : ExactForm (r • x) := by
  obtain ⟨u,hu⟩ := hx
  exact ⟨r • u, by rw [map_smul, hu, map_smul]⟩

theorem ExactForm.congr {x : Ω[p]} {y : Ω[q]} (hx : ExactForm x) (he : p=q)
    (hxy : (x : ExteriorAlgebra B (Ω[B⁄R])) = y) : ExactForm y := by
  subst q
  exact (Subtype.ext hxy : x = y) ▸ hx

theorem ExactForm.wedge_left {x : Ω[p]} {y : Ω[q]} (hx : ExactForm x) (hy : δ[q] y = 0) :
    ExactForm (exteriorPower.wedgeMul p q x y) := by
  cases p with
  | zero =>
    rw [exact_zero_iff hx, map_zero, LinearMap.zero_apply]
    exact exact_zero
  | succ p =>
    obtain ⟨u,rfl⟩ := exact_succ.mp hx
    refine ExactForm.congr (exact_succ.mpr ⟨exteriorPower.wedgeMul p q u y, rfl⟩)
      (show p+q+1=p+1+q by omega) ?_
    rw [coe_deRhamDifferential_wedgeMul, hy, Submodule.coe_zero, mul_zero, mul_zero, add_zero,
      exteriorPower.wedgeMul_apply_coe]

theorem ExactForm.wedge_right {x : Ω[p]} {y : Ω[q]} (hy : ExactForm y) (hx : δ[p] x = 0) :
    ExactForm (exteriorPower.wedgeMul p q x y) := by
  cases q with
  | zero =>
    rw [exact_zero_iff hy, map_zero]
    exact exact_zero
  | succ q =>
    obtain ⟨u,rfl⟩ := exact_succ.mp hy
    have he : ExactForm (δ[p+q] (exteriorPower.wedgeMul p q x u)) :=
      exact_succ.mpr ⟨_,rfl⟩
    rw [deRhamDifferential_wedgeMul, hx, map_zero, LinearMap.zero_apply, map_zero, zero_add] at he
    have hz := he.smul ((-1 : R)^p)
    rw [← algebraMap_smul B ((-1 : R)^p), map_pow, map_neg, map_one, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hz
    exact hz

/-- A cochain congruent to a specified representative modulo boundaries
is another representative of that very class. -/
theorem of_exact_sub {x y : Ω[n]} {a : (K).homology n}
    (h : IsClassOf a (put R B n x)) (he : ExactForm (x-y)) :
    IsClassOf a (put R B n y) := by
  obtain ⟨t,ht⟩ := he
  rw [map_sub] at ht
  have hy : (K).d n ((n:ℤ)+1) (put R B n y) = 0 := by
    have hz := ConcreteCategory.congr_hom ((K).d_comp_d ((n:ℤ)-1) n ((n:ℤ)+1)) t
    change (K).d _ _ ((K).d _ _ t) = 0 at hz
    rw [ht, map_sub, class_closed h, zero_sub, neg_eq_zero] at hz
    exact hz
  obtain ⟨b,hb⟩ := exists_class hy
  rw [(class_eq h hb).mpr ⟨t,ht⟩]
  exact hb

/-- The product class is independent of the two chosen form representatives. -/
theorem wedge_congr {x x' : Ω[p]} {y y' : Ω[q]} {a : (K).homology p}
    {b : (K).homology q} {z : (K).homology (↑(p+q : ℕ))}
    (hx : IsClassOf a (put R B p x)) (hx' : IsClassOf a (put R B p x'))
    (hy : IsClassOf b (put R B q y)) (hy' : IsClassOf b (put R B q y'))
    (hz : IsClassOf z (put R B (p+q) (exteriorPower.wedgeMul p q x y))) :
    IsClassOf z (put R B (p+q) (exteriorPower.wedgeMul p q x' y')) := by
  apply of_exact_sub hz
  have e := ((exact_sub hx hx').wedge_left (closed hy)).add
    ((exact_sub hy hy').wedge_right (closed hx'))
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel] at e
  exact e

end Masullo.ADI.Scholze.Construction.Form
