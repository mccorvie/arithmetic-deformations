module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SourceShift
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairLog
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient

/-! Complete I.3.5.7. The two independent infinitesimal directions
on the integral module on a mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F)
  (B : MixedTest F G p) (D : MixedTriple F F G p)

structure Direction (M : Type) [AddCommGroup M] [Module B.test.B M] (i : Fin e) where
  op : M →+ M
  rule : ∀ a x, op (a • x) = pairD B i a • x + sigma B i a • op x

theorem sigma_reverse (i : Fin d) :
    sigma (reversePair B) i = (leftShift B i).map := by
  let A := reversePair B
  let f := leftShift B i
  apply (A.universal _ _ _ (shift_right A.endpoints i)).unique
    (A.toTest_spec (shift_right A.endpoints i))
  exact ⟨f.delta,f.ideal,leftShift_right B i,leftShift_left B i⟩

local notation "s(" i ")" => (B.test.q - 1) * B.left (F.lift.t i)
local notation "t(" j ")" => (B.test.q - 1) * B.right (G.lift.t j)

theorem left_difference (i : Fin d) (x : X.M) :
    pairMove X B (leftShift B i) (gen B.left X.M x) - gen B.left X.M x =
      s(i) • gen B.left X.M (X.conn.D i x) := by
  rw [source_move_left]
  let u := algebraMap S Ah(R) h * F.lift.t i
  have he : B.left u = s(i) := by
    unfold u; rw [map_mul]
    exact congrArg (· * B.left (F.lift.t i)) (mixed_h (reversePair B))
  have hf : gen B.left X.M (x + u • X.conn.D i x) = gen B.left X.M x +
      B.left u • gen B.left X.M (X.conn.D i x) := by
    let g := ((extendRestrictScalarsAdj B.left).unit.app X.M).hom
    exact (map_add g _ _).trans (congrArg (g x + ·) (map_smul g u (X.conn.D i x)))
  exact (congrArg (· - gen B.left X.M x) hf).trans (by rw [he,add_sub_cancel_left])

variable (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
local notation "V₁" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E

theorem right_difference (j : Fin e) (v : V₁) :
    pairMove X B (rightShift B j) (η v) - η v =
      t(j) • η ((system p X).singleD H A E j v) := by
  rw [target_move_right,System.shiftSingle_eq,map_add,targetGen_smul,
    ← RingHom.comp_apply,(H.right_spec B).2,map_mul,mixed_h,add_sub_cancel_left]

theorem left_operator (i : Fin d) :
    letI : Module (reversePair B).test.B ((extendScalars B.left).obj X.M) :=
      inferInstanceAs (Module B.test.B ((extendScalars B.left).obj X.M))
    ∃ L : Direction (reversePair B) ((extendScalars B.left).obj X.M) i,
      (∀ x, L.op (gen B.left X.M x) = gen B.left X.M (X.conn.D i x)) ∧
      (∀ y, L.op (η y) = 0) := by
  let : Module (reversePair B).test.B ((extendScalars B.left).obj X.M) :=
    inferInstanceAs (Module B.test.B ((extendScalars B.left).obj X.M))
  have : Module.Projective B.test.B ((extendScalars B.left).obj X.M) := (system p X).projective (sourcePair B)
  have hs : IsSMulRegular ((extendScalars B.left).obj X.M) (s(i)) :=
    Module.Flat.isSMulRegular_of_isRegular (right_coordinate (reversePair B) i).1
  obtain ⟨L,hL,hr⟩ := quotient_exists B.left X.M (sigma (reversePair B) i) _
    (pairD (reversePair B) i) (pairMove X B (leftShift B i)) hs (pairD_spec (reversePair B) i)
    (fun a x => by rw [sigma_reverse]; exact pairMove_smul _ _ _ _ _)
    (fun x => ⟨_,left_difference X B i x⟩)
  refine ⟨⟨L,hr⟩,fun x => hs ((hL _).trans (left_difference X B i x)),fun v => ?_⟩
  apply hs
  beta_reduce
  exact (hL _).trans (by rw [target_move_left,sub_self,smul_zero])

theorem right_operator (j : Fin e) :
    ∃ J : Direction B ((extendScalars B.left).obj X.M) j,
      (∀ x, J.op (gen B.left X.M x) = 0) ∧
      (∀ y, J.op (η y) = η ((system p X).singleD H A E j y)) := by
  have : Module.Projective B.test.B ((extendScalars B.left).obj X.M) := (system p X).projective (sourcePair B)
  have hs : IsSMulRegular ((extendScalars B.left).obj X.M) (t(j)) :=
    Module.Flat.isSMulRegular_of_isRegular (right_coordinate B j).1
  obtain ⟨J,hJ,hr⟩ := quotient_exists B.left X.M (sigma B j) _
    (pairD B j) (pairMove X B (rightShift B j)) hs (pairD_spec B j)
    (pairMove_smul _ _ _) (fun x => ⟨0,by rw [source_move_right,sub_self,smul_zero]⟩)
  refine ⟨⟨J,hr⟩,fun x => ?_,fun v => hs ((hJ _).trans (right_difference X B D H A E j v))⟩
  apply hs
  beta_reduce
  exact (hJ _).trans (by rw [source_move_right,sub_self,smul_zero])

end Masullo.ADII.Scholze.TaylorCrystal
