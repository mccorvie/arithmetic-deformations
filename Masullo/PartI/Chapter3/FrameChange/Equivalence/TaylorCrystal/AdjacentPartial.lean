module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.OverlapDerivative
public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition

/-! Complete I.3.5.7. Reduction of the Jacobian matrix on the widened intersection. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
variable {d e : ℕ} {R : Type} [CommRing R]

open TauCeti MixedTest
local notation "am(" R "," m ")" =>
  RingHom.comp (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m)) (algebraMap (S ⊗[ℤ] R) Ah(R))
local notation "i(" R "," m ")" => algebraMap Am(R,m) Bm(R,m)

variable (G : ZFrame e R)

private theorem coordinate_values (m : ℕ) (j : Fin e) :
    precPartial G m j (i(R,m) (am(R,m) (algebraMap S (S ⊗[ℤ] R) h))) = 0 ∧
    ∀ k, precPartial G m j (i(R,m) (am(R,m) (G.lift.g (MvPolynomial.X k)))) =
      if k = j then 1 else 0 := by
  rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  exact precPartial_spec G m j

/-- The two tangent vectors on the common order agree by uniqueness
of the infinitesimal lift through the étale chart. -/
theorem adjacent_partial (m : ℕ) (j : Fin e) (x : Ah(R)) :
    precNext R m (precPartial G (m+1) j (precMap R (m+1) x)) =
    precWiden R m (precPartial G m j (precMap R m x)) := by
  let a := (precNext R m).toRingHom
  let b := (precWiden R m).toRingHom
  let r : Am(R,m+1) →+* Am(R,m) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
  let u := (tangentMap a).comp ((tangentGraph (precPartial G (m+1) j)).comp i(R,m+1))
  let v := (tangentMap b).comp ((tangentGraph (precPartial G m j)).comp (i(R,m).comp r))
  have huv : u = v := by
    apply (truncated_tangent G (m+1) (a.comp i(R,m+1))
      (fun k => if k = j then 1 else 0)).unique
    · refine ⟨fun _ => rfl,?_,fun k => ?_⟩
      · exact (congrArg a (coordinate_values G (m+1) j).1).trans (map_zero _)
      · exact (congrArg a ((coordinate_values G (m+1) j).2 k)).trans
          (by simp only [apply_ite a,map_one,map_zero])
    · refine ⟨?_,?_,fun k => ?_⟩
      · intro z
        obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
        exact (precNext_precMap R m y).symm
      · exact (congrArg b (coordinate_values G m j).1).trans (map_zero _)
      · exact (congrArg b ((coordinate_values G m j).2 k)).trans
          (by simp only [apply_ite b,map_one,map_zero])
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun huv (Ideal.Quotient.mk _ x))

end Masullo.ADII.Scholze.TaylorCrystal
