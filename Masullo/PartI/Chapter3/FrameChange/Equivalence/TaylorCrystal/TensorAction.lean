module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorWitness
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorTransition

/-! Complete I.3.5.6.1. The action of a mixed comparison on tensor sections. -/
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
open QObj
open MonoidalCategory
namespace TensorSection
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  {Φ : QObj F ⥤ QObj G}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {B : MixedTest F G p} {D : MixedTriple F F G p}

namespace Witness
variable (W : Witness Φ b B D) (X Y : QObj F)

@[expose] def put (v : (Φ.obj X).M) := (W.iso X).hom (gen B.right (Φ.obj X).M v)

private def act (i : Fin d) :
    (extendScalars B.left).obj X.M →+ (extendScalars B.left).obj X.M :=
  (W.iso X).hom.hom.toAddMonoidHom.comp
    ((moved B.right (leftShift B i).map (leftShift_right B i) (Φ.obj X).M).comp
      (W.iso X).inv.hom.toAddMonoidHom)

private theorem act_gen (i : Fin d) (v : X.M) :
    W.act X i (gen B.left X.M v) = gen B.left X.M (X.conn.dilation i v) :=
  (congrArg (W.iso X).hom (W.left X i v)).trans (Iso.inv_hom_id_apply _ _)

private theorem act_smul (i : Fin d) (z : B.test.B) (x : (extendScalars B.left).obj X.M) :
    W.act X i (z • x) = (show B.test.B from (leftShift B i).map z) • W.act X i x := by
  let f : B.test.B →+* B.test.B := (leftShift B i).map
  have hf : f.comp B.right = B.right := leftShift_right B i
  let g := moved B.right f hf (Φ.obj X).M
  change (W.iso X).hom (g ((W.iso X).inv (z • x))) = f z • (W.iso X).hom (g ((W.iso X).inv x))
  rw [map_smul,moved_scalar,map_smul]

private theorem act_put (i : Fin d) (v : (Φ.obj X).M) :
    W.act X i (W.put X v) = W.put X v := by
  let f : B.test.B →+* B.test.B := (leftShift B i).map
  have hf : f.comp B.right = B.right := leftShift_right B i
  change (W.iso X).hom (moved B.right f hf (Φ.obj X).M
    ((W.iso X).inv ((W.iso X).hom (gen B.right (Φ.obj X).M v)))) = _
  rw [Iso.hom_inv_id_apply,moved_gen]
  rfl

theorem dilation_pair (i : Fin d) (v : X.M) (w : Y.M) :
    (X ⊗ Y).conn.dilation i (v ⊗ₜ[Ah(R)] w) =
      X.conn.dilation i v ⊗ₜ[Ah(R)] Y.conn.dilation i w := by
  let c := algebraMap S Ah(R) h * F.lift.t i
  change v ⊗ₜ[Ah(R)] w + c • tensorD X.conn Y.conn i (v ⊗ₜ[Ah(R)] w) =
    (v + c • X.conn.D i v) ⊗ₜ[Ah(R)] (w + c • Y.conn.D i w)
  simp only [tensorD_tmul,TensorProduct.add_tmul,TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_add,c]
  abel

theorem fixed_product (v : (Φ.obj X).M) (w : (Φ.obj Y).M) :
    PairInvariant.Fixed B (Φ.obj (X ⊗ Y)).M
      ((W.iso (X ⊗ Y)).inv (mul X.M Y.M B.left (W.put X v) (W.put Y w))) := by
  intro i
  apply (ModuleCat.mono_iff_injective (W.iso (X ⊗ Y)).hom).mp inferInstance
  let f : B.test.B →+* B.test.B := (leftShift B i).map
  have h := semilinear X.M Y.M B.left B.left f (W.act X i) (W.act Y i) (W.act (X ⊗ Y) i)
    (W.act_smul X i) (W.act_smul Y i) (W.act_smul (X ⊗ Y) i)
    (fun x y => by
      rw [W.act_gen X,W.act_gen Y,mul_gen]
      exact (W.act_gen (X ⊗ Y) i _).trans (congrArg (gen B.left (X ⊗ Y).M)
        (dilation_pair X Y i x y))) (W.put X v) (W.put Y w)
  rw [act_put,act_put] at h
  exact h.trans (Iso.inv_hom_id_apply _ _).symm

end Witness
end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
