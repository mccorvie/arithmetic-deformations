module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SourceShift
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleConnection
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Evaluate
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule

/-! Complete I.3.5.6.1. Both universal dilation identities for a mixed
comparison in horizontal coordinates on the target chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F) (Y : QObj G)
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

local notation "S" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "η" => targetGen X B D H A E

variable (k : (extendScalars H.a).obj Y.M ≅ (system p X).single H A E)

/-- The mixed comparison induced by chart coordinates. -/
@[expose] def chartComparison : (extendScalars B.right).obj Y.M ≅ (extendScalars B.left).obj X.M :=
  (through (H.right B) (H.right_spec B).2 Y.M).symm ≪≫
    (extendScalars (H.right B)).mapIso k ≪≫ mixedIso X B D H A E

theorem chartComparison_gen (v : Y.M) :
    (chartComparison X Y B D H A E k).hom (gen B.right Y.M v) = η (k.hom (gen H.a Y.M v)) := by
  have hv : (through (H.right B) (H.right_spec B).2 Y.M).inv (gen B.right Y.M v) =
      gen (H.right B) _ (gen H.a Y.M v) := by
    rw [← through_gen (H.right B) (H.right_spec B).2 Y.M v,Iso.hom_inv_id_apply]
  change (mixedIso X B D H A E).hom ((extendScalars (H.right B)).map k.hom
    ((through (H.right B) (H.right_spec B).2 Y.M).inv (gen B.right Y.M v))) = _
  rw [hv]
  rfl

private theorem source_fixed (j : Fin e) (x : (extendScalars B.left).obj X.M) :
    moved B.left (sigma B j) (sigma_left B j) X.M x = pairMove X B (rightShift B j) x := by
  refine gen_induct B.left X.M (fun z =>
    moved B.left (sigma B j) (sigma_left B j) X.M z = pairMove X B (rightShift B j) z) ?_ ?_ x
  · intro v w hv hw
    rw [map_add,map_add,hv,hw]
  · intro b v
    rw [moved_scalar,pairMove_smul,moved_gen,source_move_right]
    rfl

private theorem shift_chart
    (hk : ∀ j v, (system p X).singleD H A E j (k.hom (gen H.a Y.M v)) =
      k.hom (gen H.a Y.M (Y.conn.D j v))) (j : Fin e) (v : Y.M) :
    (system p X).shiftSingle H A E j (k.hom (gen H.a Y.M v)) =
      k.hom (gen H.a Y.M (Y.conn.dilation j v)) := by
  let c := algebraMap S Ah h * G.lift.t j
  have he : gen H.a Y.M (Y.conn.dilation j v) =
      gen H.a Y.M v + H.a c • gen H.a Y.M (Y.conn.D j v) := by
    rw [← gen_scalar]
    exact ((extendRestrictScalarsAdj H.a).unit.app Y.M).hom.map_add v (c • Y.conn.D j v)
  rw [System.shiftSingle_eq,hk,he,map_add,map_smul]

theorem comparison_right
    (hk : ∀ j v, (system p X).singleD H A E j (k.hom (gen H.a Y.M v)) =
      k.hom (gen H.a Y.M (Y.conn.D j v)))
    (u : (extendScalars B.right).obj Y.M ≅ (extendScalars B.left).obj X.M)
    (he : ∀ v, u.hom (gen B.right Y.M v) = η (k.hom (gen H.a Y.M v)))
    (j : Fin e) (v : Y.M) :
    changeScalars (sigma B j) (sigma_left B j) X.M (u.hom (gen B.right Y.M v)) =
      u.hom (gen B.right Y.M (Y.conn.dilation j v)) := by
  refine (source_fixed X B j _).trans ?_
  rw [he,target_move_right,shift_chart X Y H A E k hk,he]

private theorem target_fixed
    (u : (extendScalars B.right).obj Y.M ≅ (extendScalars B.left).obj X.M)
    (he : ∀ v, u.hom (gen B.right Y.M v) = η (k.hom (gen H.a Y.M v)))
    (i : Fin d) (x : (extendScalars B.right).obj Y.M) :
    u.hom (moved B.right (leftShift B i).map (leftShift_right B i) Y.M x) =
      pairMove X B (leftShift B i) (u.hom x) := by
  let s : B.test.B →+* B.test.B := (leftShift B i).map
  have hs : s.comp B.right = B.right := leftShift_right B i
  refine gen_induct B.right Y.M (fun z =>
    u.hom (moved B.right s hs Y.M z) =
      pairMove X B (leftShift B i) (u.hom z)) ?_ ?_ x
  · intro v w hv hw
    rw [map_add,map_add,map_add,map_add,hv,hw]
  · intro b v
    rw [moved_scalar B.right s hs,moved_gen,map_smul,map_smul,pairMove_smul,he,target_move_left]
    rfl

theorem comparison_left
    (u : (extendScalars B.right).obj Y.M ≅ (extendScalars B.left).obj X.M)
    (he : ∀ v, u.hom (gen B.right Y.M v) = η (k.hom (gen H.a Y.M v)))
    (i : Fin d) (v : X.M) :
    changeScalars (leftShift B i).map (leftShift_right B i) Y.M (u.inv (gen B.left X.M v)) =
      u.inv (gen B.left X.M (X.conn.dilation i v)) := by
  apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
  refine (target_fixed X Y B D H A E k u he i _).trans ?_
  rw [Iso.inv_hom_id_apply,source_move_left,Iso.inv_hom_id_apply]

theorem comparison_dilation (Φ : QObj F ⥤ QObj G)
    (w : ∀ X : QObj F, (extendScalars H.a).obj (Φ.obj X).M ≅ (system p X).single H A E)
    (hw : ∀ X j v, (system p X).singleD H A E j ((w X).hom (gen H.a (Φ.obj X).M v)) =
      (w X).hom (gen H.a (Φ.obj X).M ((Φ.obj X).conn.D j v)))
    (u : (Φ ⋙ QObj.forget G) ⋙ extendScalars B.right ≅ QObj.forget F ⋙ extendScalars B.left)
    (he : ∀ X v, u.hom.app X (gen B.right (Φ.obj X).M v) =
      targetGen X B D H A E ((w X).hom (gen H.a (Φ.obj X).M v))) :
    B.Dilation u := by
  intro X
  constructor
  · intro j v
    exact ((B.specialize_gen u (shift_right B.endpoints j) (sigma B j)
      (sigma_delta B j) (rightShift B j).ideal (sigma_left B j) (sigma_right B j) X).1 v).trans
      (comparison_right X (Φ.obj X) B D H A E (w X) (hw X) (u.app X) (he X) j v)
  · intro i v
    exact ((B.specialize_gen u (shift_left B.endpoints i) (leftShift B i).map
      (leftShift B i).delta (leftShift B i).ideal (leftShift_left B i) (leftShift_right B i) X).2 v).trans
      (comparison_left X (Φ.obj X) B D H A E (w X) (u.app X) (he X) i v)

end Masullo.ADII.Scholze.TaylorCrystal
