module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixTransition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Integral

import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.FrameEvaluation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Factorial

/-! Complete I.3.5.7. At a newly inverted prime the previous comparison is already integral, on both sides. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h

private theorem unit_of_away {p N : ℕ} (hp : p.Prime) (hn : ¬p ∣ N)
    (A : Type) [CommRing A] [IsAdicComplete (pI(p,A)) A] : IsUnit (N : A) := by
  have h := (Nat.isCoprime_iff_coprime.mpr
    (hp.coprime_iff_not_dvd.mpr hn).symm).map (Int.castRingHom A)
  simp only [map_natCast] at h
  obtain ⟨a,b,he⟩ := h
  apply isUnit_of_mul_isUnit_right (x := a)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [show a * (N : A) - 1 = -(b * p) by rw [← he,sub_add_eq_sub_sub,sub_self,zero_sub]]
  exact IsAdicComplete.le_jacobson (pI(p,A))
    (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

private theorem recover {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (i : B →+* C) (hi : Function.Injective i) (h : ∀ x, ∃ y, f x = i y) :
    ∃ g : A →+* B, i.comp g = f := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_one' := hi (by rw [← hg, map_one, map_one])
           map_mul' := fun x y => hi (by rw [map_mul i, ← hg, ← hg, ← hg, map_mul])
           map_zero' := hi (by rw [← hg, map_zero, map_zero])
           map_add' := fun x y => hi (by rw [map_add i, ← hg, ← hg, ← hg, map_add]) },
    RingHom.ext fun x => (hg x).symm⟩

private theorem away_action {A T L : Type} [CommRing A] [CommRing T] [CommRing L]
    [Algebra A T] [Algebra A L] [Algebra T L] [IsScalarTower A T L] {N : ℕ}
    (hu : IsUnit (N : L)) : Nonempty (Localization.Away (N : T) →ₐ[A] L) := by
  have h : IsUnit (algebraMap T L (N : T)) := by rwa [map_natCast]
  let f : Localization.Away (N : T) →+* L := IsLocalization.Away.lift _ h
  refine ⟨{ f with commutes' := fun z => ?_ }⟩
  rw [IsScalarTower.algebraMap_apply A T (Localization.Away (N : T)),
    IsScalarTower.algebraMap_apply A T L]
  exact IsLocalization.Away.lift_eq _ h _

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  (D : MixedTriple F F G p) {m : ℕ}

/-- Before the first denominator divisible by p, the open ring acts
on the integral lattice. -/
theorem integral_open (hn : ¬p ∣ (m+1).factorial) :
    ∃ l : Bm(R,m) →ₐ[Ah(R)] L(R,m,p),
      (IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)).comp l = D.openAlg m := by
  have := complete_p p Am(R,m)
  have hu := unit_of_away (Fact.out : p.Prime) hn L(R,m,p)
  obtain ⟨l⟩ := away_action (A := Ah(R)) (T := Am(R,m)) hu
  exact ⟨l,D.openAlg_unique m _⟩

/-- Before order p the mixed diagonal itself is defined on the lattice. -/
theorem integral_diagonal (hm : m < p) :
    ∃ f : B.test.B →+* L(R,m,p), ι(R,m,p).comp f = B.diagonal m ∧
      f.comp B.left = π(R,m,p) ∧ f.comp B.right = π(R,m,p) := by
  have hi := completed_injective F m p
  let U := mixedTriple F F G p
  obtain ⟨hl,_,hr,_⟩ := U.diagonal_spec m
  have h := U.diagonal_pair m B U.ac hl hr
  obtain ⟨f,hf⟩ := recover (B.diagonal m) _ hi (fun x => by
    rw [← h]
    exact U.diagonal_integral hm _)
  refine ⟨f,hf,?_,?_⟩
  · exact RingHom.ext fun a => hi (RingHom.congr_fun (show ι(R,m,p).comp (f.comp B.left) =
      r(R,m,p) by rw [← RingHom.comp_assoc,hf,(B.diagonal_spec m).1]) a)
  · exact RingHom.ext fun a => hi (RingHom.congr_fun (show ι(R,m,p).comp (f.comp B.right) =
      r(R,m,p) by rw [← RingHom.comp_assoc,hf,(B.diagonal_spec m).2.1]) a)

end Masullo.ADII.Scholze.TaylorCrystal
