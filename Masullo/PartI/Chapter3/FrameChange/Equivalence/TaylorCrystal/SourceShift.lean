module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairMove

/-! Complete I.3.5.7. The source restriction on a mixed pair has the
prescribed Taylor dilation on the left and is stationary on the right. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F)
  (B : MixedTest F G p)
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

private theorem source_transport (a : pair B ⟶ pair B) {b : Ah →+* B.test.B}
    (hb : a.map.comp B.left = b) (c : Endpoints B.test F F B.left b) (v : X.M) :
    pairMove X B a (gen B.left X.M v) =
      pdTaylorTransport B.test B.left b c X (gen b X.M v) := by
  subst b
  exact res_gen X (X := sourcePair B) (Y := sourcePair B) (ObjectProperty.homMk a) v

private theorem source_diag : Endpoints B.test F F B.left B.left :=
  ⟨B.endpoints.first,B.endpoints.first,fun _ => by rw [sub_self]; exact B.test.J.zero_mem,
    B.endpoints.x,B.endpoints.x⟩

theorem source_move_right (j : Fin e) (v : X.M) :
    pairMove X B (rightShift B j) (gen B.left X.M v) = gen B.left X.M v := by
  rw [source_transport X B _ (sigma_left B j) (source_diag B),pdTaylorTransport_diag]
  rfl

theorem source_move_left (i : Fin d) (v : X.M) :
    pairMove X B (leftShift B i) (gen B.left X.M v) = gen B.left X.M (X.conn.dilation i v) := by
  let c := shift_right (source_diag B) i
  rw [source_transport X B _ (leftShift_left B i) c]
  exact (pdTaylorTransport_dilation (source_diag B) X i c v).trans
    (congrArg (fun u => u (gen B.left X.M (X.conn.dilation i v)))
      (pdTaylorTransport_diag (source_diag B) X))

end Masullo.ADII.Scholze.TaylorCrystal
