module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Overlap
import Mathlib.Algebra.DualNumber
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. First order maps over a bounded evaluation are
determined by the two endpoints. This is the dual number form of the
ordinary first infinitesimal neighbourhood argument. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti MixedTest TrivSqZeroExt
variable {A L C : Type} [CommRing A] [CommRing L] [CommRing C]

/-- A tangent vector along a specified specialization. -/
structure Tangent (f : A →+* C) where
  d : A →+ C
  rule : ∀ x y, d (x*y) = f x * d y + d x * f y

private def tangentMap (f : A →+* C) (u : Tangent f) : A →+* DualNumber C where
  toFun x := ⟨f x,u.d x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero u.d)
  map_one' := by
    refine TrivSqZeroExt.ext (map_one f) ?_
    change u.d 1 = 0
    have he := u.rule 1 1
    rw [mul_one,map_one f,one_mul,mul_one] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  map_add' x y := TrivSqZeroExt.ext (map_add f x y) (map_add u.d x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x y) (u.rule x y)

private def tangentRing (j : L →+* C) : DualNumber L →+* DualNumber C where
  toFun x := ⟨j x.fst,j x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero j) (map_zero j)
  map_one' := TrivSqZeroExt.ext (map_one j) (map_zero j)
  map_add' x y := TrivSqZeroExt.ext (map_add j _ _) (map_add j _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul j _ _) ?_
    change j (x.fst*y.snd + x.snd*y.fst) = j x.fst*j y.snd + j x.snd*j y.fst
    rw [map_add,map_mul,map_mul]

private theorem tangent_finite : Module.Finite L (DualNumber L) := by
  let e : (L × L) ≃ₗ[L] DualNumber L :=
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun x => (x.fst,x.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

private theorem tangent_complete (p : ℕ) [IsNoetherianRing L]
    [IsAdicComplete (Ideal.span {(p : L)}) L] :
    IsAdicComplete (Ideal.span {(p : DualNumber L)}) (DualNumber L) := by
  have := tangent_finite (L := L)
  have he : Ideal.span {(p : DualNumber L)} =
      (Ideal.span {(p : L)}).map (algebraMap L (DualNumber L)) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [he, IsAdicComplete.map_algebraMap_iff]
  exact IsAdicComplete.of_finite _ _

private theorem tangent_bound (f : A →+* C) (u : Tangent f) (j : L →+* C)
    {n m p : ℕ} (hf : ∀ x, ∃ y, (p : C)^n * f x = j y)
    (hu : ∀ x, ∃ y, (p : C)^m * u.d x = j y) (x : A) :
    ∃ y, (p : DualNumber C)^(n+m) * tangentMap f u x = tangentRing j y := by
  obtain ⟨a,ha⟩ := hf x
  obtain ⟨b,hb⟩ := hu x
  refine ⟨⟨(p : L)^m*a,(p : L)^n*b⟩,?_⟩
  rw [← inl_natCast (R := C),inl_pow,inl_mul_eq_smul]
  refine TrivSqZeroExt.ext ?_ ?_
  · change (p : C)^(n+m) * f x = j ((p : L)^m*a)
    rw [add_comm,pow_add,mul_assoc,ha,map_mul,map_pow,map_natCast]
  · change (p : C)^(n+m) * u.d x = j ((p : L)^n*b)
    rw [pow_add,mul_assoc,hb,map_mul,map_pow,map_natCast]

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}

/-- Two bounded infinitesimal evaluations over the same ordinary
evaluation coincide if they agree on each of the two lifts. -/
theorem tangent_ext (B : MixedTest F G p) (f : B.test.B →+* C) (j : L →+* C)
    [IsNoetherianRing L] [IsAdicComplete (Ideal.span {(p : L)}) L]
    (u v : Tangent f) (hp : IsUnit (p : C)) (hn : IsNilpotent (f B.test.q - 1))
    (hq : u.d B.test.q = 0)
    (hl : ∀ x, u.d (B.left x) = v.d (B.left x))
    (hr : ∀ x, u.d (B.right x) = v.d (B.right x))
    {n k l : ℕ} (hf : ∀ x, ∃ y, (p : C)^n * f x = j y)
    (hu : ∀ x, ∃ y, (p : C)^k * u.d x = j y)
    (hv : ∀ x, ∃ y, (p : C)^l * v.d x = j y) : u.d = v.d := by
  have := tangent_finite (L := L)
  have : IsNoetherianRing (DualNumber L) := isNoetherian_of_tower L inferInstance
  have := tangent_complete (L := L) p
  let := (tangentRing j).toAlgebra
  have he : tangentMap f u = tangentMap f v := by
    refine B.bounded_ext (L := DualNumber L) (show IsUnit (p : DualNumber C) from isUnit_iff_isUnit_fst.mpr hp)
      ?_ ?_ (fun x => TrivSqZeroExt.ext rfl (hl _)) (fun x => TrivSqZeroExt.ext rfl (hr _))
      (tangent_bound f u j hf hu) (tangent_bound f v j hf hv)
    · rw [← B.endpoints.first]
      exact TrivSqZeroExt.ext rfl (hl _)
    · obtain ⟨m,hm⟩ := hn
      have h : tangentMap f u B.test.q = inl (f B.test.q) := TrivSqZeroExt.ext rfl hq
      exact ⟨m,by rw [h,← inl_one,← inl_sub,inl_pow,hm,inl_zero]⟩
  exact AddMonoidHom.ext fun x => congrArg TrivSqZeroExt.snd (RingHom.congr_fun he x)

end Masullo.ADII.Scholze.TaylorCrystal
