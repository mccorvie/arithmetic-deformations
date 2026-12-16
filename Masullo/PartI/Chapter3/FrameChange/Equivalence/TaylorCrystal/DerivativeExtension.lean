module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentCompletion

/-! Complete I.3.5.7. On inverting the completion parameter, the
derivative prescribed over the dense subring preserves the lattice. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti TrivSqZeroExt MixedTest
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "V(" B ")" => TrivSqZeroExt B B
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
/-- The graph of a derivation is a section of the first projection. -/
@[expose] def tangentGraph [Algebra ℤ B] (D : Derivation ℤ B B) : B →+* TrivSqZeroExt B B where
  toFun x := (x, D x)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero D)
  map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero
  map_add' x y := TrivSqZeroExt.ext rfl (map_add D x y)
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change D (x * y) = x • D y + MulOpposite.op y • D x
    rw [op_smul_eq_smul, D.leibniz]

private theorem as_derivation [Algebra ℤ B] (s : B →+* V(B)) (hsec : ∀ x, (s x).fst = x) :
    ∃ D : Derivation ℤ B B, tangentGraph D = s := by
  let D : Derivation ℤ B B :=
    { toFun := fun x => (s x).snd
      map_add' := fun x y => congrArg TrivSqZeroExt.snd (map_add s x y)
      map_smul' := fun z x => by
        rw [Algebra.smul_def z x, eq_intCast, ← zsmul_eq_mul, map_zsmul]
        rfl
      map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one s)
      leibniz' := fun x y => by
        change (s (x * y)).snd = x • (s y).snd + y • (s x).snd
        rw [map_mul, snd_mul, op_smul_eq_smul, hsec, hsec] }
  exact ⟨D, RingHom.ext fun x => TrivSqZeroExt.ext (hsec x).symm rfl⟩

theorem tangent_extend [Algebra ℤ C] (p : ℕ) [IsNoetherianRing pc(p,A)] [Algebra pc(p,A) C]
    [IsLocalization.Away (p : pc(p,A)) C] (u : A →+* V(pc(p,A)))
    (hu : ∀ x, (u x).fst = algebraMap A pc(p,A) x) :
    ∃ δ : Derivation ℤ C C,
      (∀ x, δ (algebraMap pc(p,A) C (algebraMap A pc(p,A) x)) =
        algebraMap pc(p,A) C (u x).snd) ∧
      (∀ z, ∃ w, δ (algebraMap pc(p,A) C z) = algebraMap pc(p,A) C w) := by
  obtain ⟨f,hf,he⟩ := tangent_completion p u hu
  obtain ⟨g,hg,h⟩ := tangent_away (C := C) p f hf
  obtain ⟨δ,hδ⟩ := as_derivation g hg
  have hs (x) : δ (algebraMap pc(p,A) C x) = algebraMap pc(p,A) C (f x).snd := by
    have hh : tangentGraph δ (algebraMap pc(p,A) C x) =
        tangentMap (algebraMap pc(p,A) C) (f x) := by
      rw [hδ]
      exact RingHom.congr_fun h _
    exact congrArg TrivSqZeroExt.snd hh
  refine ⟨δ,fun x => ?_,fun z => ⟨_,hs z⟩⟩
  rw [hs, show f (algebraMap A pc(p,A) x) = u x from RingHom.congr_fun he x]

end Masullo.ADII.Scholze.TaylorCrystal
