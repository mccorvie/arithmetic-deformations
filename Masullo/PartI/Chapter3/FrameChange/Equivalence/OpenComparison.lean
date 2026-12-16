module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence

/-! Complete I.3.5.6.1, pp. 110, 114–115. At each order the open
comparison required of a canonical change identifies the Jackson
operators on its target with a specific transported connection. -/

noncomputable section
namespace Masullo.ADII.Scholze
open CategoryTheory QObj
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

variable {d e : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} {G : ZFrame e R}

/-- The finite logarithmic identity in the canonical change condition
is equivalent to horizontality on the open part of the gluing diagram. -/
public theorem open_horizontal_iff (m : ℕ) (X : QObj F) (Y : QObj G)
    (f : precTensor R m Y.M →ₗ[Bm(R, m)] precTensor R m X.M) (j : Fin e) :
    (∀ w, f ((precBaseChange G m Y).D j w) =
      ((precBaseChange F m X).changeFrame G).D j (f w)) ↔
    ∀ w, f (logOp G m j ((precBaseChange G m Y).D j) w) =
      ∑ i, precPartial G m j (precMap R m (F.lift.t i)) •
        logOp F m i ((precBaseChange F m X).D i) (f w) := by
  rw [logOp_horizontal_iff]
  simp only [PrecQConnection.changeFrame_log]

/-- The prescribed open connection is the one carried by every canonical
change on finite-precision tensors. -/
public theorem CanonicalFrameChange.open_horizontal (P : CanonicalFrameChange F G)
    (m : ℕ) (X : QObj F) (j : Fin e) (w : precTensor R m (P.equiv.functor.obj X).M) :
    P.precIso m X ((precBaseChange G m (P.equiv.functor.obj X)).D j w) =
      ((precBaseChange F m X).changeFrame G).D j (P.precIso m X w) :=
  (open_horizontal_iff m X _ (P.precIso m X).toLinearMap j).mpr (P.isLog.1 m X j) w

private theorem translation :
    ∃ G : ZFrame 1 (MvPolynomial (Fin 1) ℤ),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  let f : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + 1
  let g : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - 1
  have hgf : g.comp f = AlgHom.id _ _ := by
    ext i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one,
      sub_add_cancel, AlgHom.id_apply]
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext i
    simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one,
      add_sub_cancel_right, AlgHom.id_apply]
  have hf : Function.Bijective f := Function.bijective_iff_has_inverse.mpr
    ⟨g, AlgHom.congr_fun hgf, AlgHom.congr_fun hfg⟩
  exact ⟨⟨f, RingHom.Etale.of_bijective hf⟩, MvPolynomial.aeval_X _ _⟩

/-- Paper: Complete I.3.5.6.1 and Example I.3.5.7.2, pp. 110, 113.
For the actual translated frame on the line, the open change is invertible
at every order. At order two it gives a nonzero operator on the scalar
module. This tests the open calculation only. -/
public theorem open_translation_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let U := unit F
    ∃ G : ZFrame 1 R,
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      (∀ (m : ℕ) (X : QObj F),
        let C := precBaseChange F m X
        let D := C.changeFrame G
        logOp G m 0 (D.D 0) = logOp F m 0 (C.D 0) ∧ D.changeFrame F = C) ∧
      ((precBaseChange F 2 U).changeFrame G).D 0 ≠ 0 ∧
      precOf (M := U.M) 2 (1 : Ah(R)) ≠ 0 := by
  intro R F U
  obtain ⟨G, hG⟩ := translation
  have : Nontrivial (precTensor R 2 U.M) := precTensor_witness.1
  refine ⟨G, hG, ?_, PrecQConnection.operator_ne_zero _ _, precTensor_witness.2⟩
  intro m X C D
  exact ⟨PrecQConnection.translated_log hG m C,
    (PrecQConnection.changeFrame_comp G F C).trans C.changeFrame_self⟩

end Masullo.ADII.Scholze
