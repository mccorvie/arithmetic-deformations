module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DerivativeExtension
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap

import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Evaluation

/-! Complete I.3.5.7. The ordinary partial extends to the overlap and preserves its p-adic lattice. -/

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

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

local notation "am(" R "," m ")" =>
  RingHom.comp (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)) (algebraMap (S ⊗[ℤ] R) Ah(R))
local notation "i(" R "," m ")" => algebraMap Am(R,m) Bm(R,m)
local notation "l(" R "," m "," p ")" => algebraMap Am(R,m) L(R,m,p)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} (G : ZFrame e R)

private theorem coordinates (m : ℕ) (j : Fin e) :
    precPartial G m j (i(R,m) (am(R,m) (algebraMap S (S ⊗[ℤ] R) h))) = 0 ∧
    ∀ k, precPartial G m j (i(R,m) (am(R,m) (G.lift.g (MvPolynomial.X k)))) =
      if k = j then 1 else 0 := by
  rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  exact precPartial_spec G m j

private theorem compare_partial {C : Type} [CommRing C] [Algebra ℤ C] (m : ℕ) (j : Fin e)
    (f : Bm(R,m) →+* C) (δ : Derivation ℤ C C)
    (hh : δ (f (i(R,m) (am(R,m) (algebraMap S (S ⊗[ℤ] R) h)))) = 0)
    (ht : ∀ k, δ (f (i(R,m) (am(R,m) (G.lift.g (MvPolynomial.X k))))) =
      if k = j then 1 else 0) :
    ∀ x, δ (f x) = f (precPartial G m j x) := by
  let v : Fin e → C := fun k => if k = j then 1 else 0
  have h : (tangentGraph δ).comp f =
      (tangentMap f).comp (tangentGraph (precPartial G m j)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((m+1).factorial : Am(R,m)))
    apply (truncated_tangent G m (f.comp i(R,m)) v).unique
    · exact ⟨fun x => rfl,hh,ht⟩
    refine ⟨fun x => rfl,?_,fun k => ?_⟩
    · exact (congrArg f (coordinates G m j).1).trans (map_zero _)
    · have hc : f (if k = j then (1 : Bm(R,m)) else 0) = v k := by
        simp only [v,apply_ite f,map_one,map_zero]
      exact (congrArg f ((coordinates G m j).2 k)).trans hc
  exact fun x => congrArg TrivSqZeroExt.snd (RingHom.congr_fun h x)

private theorem open_coefficient (D : MixedTriple F F G p) (m : ℕ) :
    (D.openAlg m).toRingHom.comp i(R,m) = ι(R,m,p).comp l(R,m,p) := by
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext fun a => ((D.openAlg m).commutes a).trans
    (RingHom.congr_fun (structure_eq R m p).symm a)

/-- The ordinary frame derivative on the overlap, preserving its closed lattice. -/
theorem overlap_derivative (D : MixedTriple F F G p) (m : ℕ) (j : Fin e) :
    ∃ δ : Derivation ℤ C(R,m,p) C(R,m,p),
      (∀ x, δ (D.openAlg m x) = D.openAlg m (precPartial G m j x)) ∧
      (∀ z, ∃ w, δ (ι(R,m,p) z) = ι(R,m,p) w) := by
  have := noetherian F m p
  obtain ⟨u,⟨hu,hh,ht⟩,_⟩ := truncated_tangent G m l(R,m,p)
    (fun k => if k = j then 1 else 0)
  obtain ⟨δ,hδ,hi⟩ := tangent_extend (C := C(R,m,p)) p u hu
  refine ⟨δ,compare_partial G m j (D.openAlg m).toRingHom δ ?_ ?_,hi⟩
  · rw [← RingHom.comp_apply,open_coefficient,RingHom.comp_apply,hδ,hh,map_zero]
  · intro k
    rw [← RingHom.comp_apply,open_coefficient,RingHom.comp_apply,hδ,ht,apply_ite ι(R,m,p),map_one,map_zero]

end Masullo.ADII.Scholze.TaylorCrystal
