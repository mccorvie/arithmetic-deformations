module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SquareExists
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.BaseAverage

/-! Complete I.3.5.7, p. 112. Linear averages on the actual overlap
and approximation by sums of products of the two pullbacks. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative MvPolynomial
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  {A : MixedTest G H p} {E : MixedTriple F G H p}
  {Z : (framed F p).FullSubcategory} {a : pair A ⟶ Z.obj}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem average_exists (A : MixedTest G H p) (E : MixedTriple F G H p) :
    ∃ r : E.test.B →+ A.test.B, r 1 = 1 ∧ ∀ x y, r (A.toTest E.bc x * y) = x * r y := by
  let := (A.toTest E.bc).toAlgebra
  obtain ⟨r,hr⟩ := linear_retraction A E
  exact ⟨r.toAddMonoidHom,hr,fun x y => r.map_smul x y⟩

theorem Square.average (D : Square A E a) (r : E.test.B →+ A.test.B)
    (hr : ∀ x y, r (A.toTest E.bc x * y) = x * r y) :
    ∃ L : D.W.obj.test.B →+ Z.obj.test.B,
      (∀ x y, L (D.i.hom.map x * y) = x * L y) ∧
      ∀ y : E.test.B, L (D.j.hom.map y) = a.map (r y) := by
  let := (A.toTest E.bc).toAlgebra
  let := D.i.hom.map.toAlgebra
  let := Z.obj.test.complete
  let l : E.test.B →ₗ[A.test.B] A.test.B := { r with map_smul' := hr }
  let c := fun i => A.left (F.lift.t i)
  have hk (x) (hx : x ∈ integral A.test.preg A.test.q c) : tripleEval A E x = 0 := by
    obtain ⟨e,he⟩ := triple_iso A E
    rw [← he,RingHom.comp_apply,Relative.poly,RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero,map_zero]
  obtain ⟨L,hL⟩ := base_average (I(A.test)) (I(E.test)) (I(Z.obj.test)) (I(D.W.obj.test))
    a.map D.j.hom.map (map_pair A E) (test_ideal_map a.map a.toric)
    (test_ideal_map D.j.hom.map D.j.hom.toric) (tripleEval A E) D.poly
    (evaluate_coeff _ _ _) D.coeff D.change (triple_dense A E) D.dense _ hk D.ker l
  exact ⟨L.toAddMonoidHom,fun x y => L.map_smul x y,hL⟩

theorem Square.induct (D : Square A E a) (n : ℕ) (P : D.W.obj.test.B → Prop)
    (hm : ∀ z (y : E.test.B), P (D.i.hom.map z * D.j.hom.map y))
    (ha : ∀ x y, P x → P y → P (x+y))
    (hi : ∀ y ∈ I(D.W.obj.test) ^ n, P y)
    (y : D.W.obj.test.B) : P y := by
  obtain ⟨x,hx⟩ := D.dense n y
  have aux (x) : P (D.poly x) := by
    induction x using MvPolynomial.induction_on' with
    | add x y h k => rw [map_add]; exact ha _ _ h k
    | monomial s z =>
      have he : monomial s z = C z * MvPolynomial.map a.map (monomial s 1) := by
        rw [map_monomial,map_one,C_mul',smul_monomial,smul_eq_mul,mul_one]
      rw [he,map_mul,D.coeff,D.change]
      exact hm _ _
  exact (sub_add_cancel y (D.poly x)) ▸ ha _ _ (hi _ hx) (aux x)

end Masullo.ADII.Scholze.TaylorCrystal
