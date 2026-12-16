module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorFormula

/-! Complete I.3.5.6.1. Horizontality of the tensor constraint. -/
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

variable {fiber : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}

private theorem horiz (X Y : QObj G) (u : X.M →ₗ[Ah(R)] Y.M)
    (hu : ∀ j v, u (X.conn.dilation j v) = Y.conn.dilation j (u v)) (j : Fin e) (v : X.M) :
    u (X.conn.D j v) = Y.conn.D j (u v) := by
  have := Y.projective
  have : Module.Flat Ah(R) Y.M := Module.Flat.of_projective
  have hr : IsRegular (u(R) * G.lift.t j) :=
    (Commute.isRegular_iff (fun a => mul_comm _ a)).mpr (G.lift.ht_regular j)
  apply Module.Flat.isSMulRegular_of_isRegular (M := Y.M) hr
  apply add_left_cancel (a := u v)
  dsimp only
  rw [← map_smul,← map_add]
  exact hu j v

theorem product_horizontal (ht : MixedTransport F G Φ b)
    (X Y : QObj F) {μ} (hu : Product Φ b X Y μ) (j : Fin e)
    (v : (Φ.obj X ⊗ Φ.obj Y).M) :
    μ ((Φ.obj X ⊗ Φ.obj Y).conn.D j v) = (Φ.obj (X ⊗ Y)).conn.D j (μ v) := by
  refine horiz (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y)) μ ?_ j v
  intro i x
  change (Φ.obj X).M ⊗[Ah(R)] (Φ.obj Y).M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    let l : (Φ.obj X ⊗ Φ.obj Y).M →ₗ[Ah(R)] (Φ.obj (X ⊗ Y)).M := μ
    let s := (Φ.obj X ⊗ Φ.obj Y).conn.dilation i
    let t := (Φ.obj (X ⊗ Y)).conn.dilation i
    exact ((congrArg l (map_add s x y)).trans (map_add l _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans ((congrArg t (map_add l x y)).trans (map_add t _ _)).symm)
  | tmul x y =>
    refine put_ext ht (X ⊗ Y) _ _ fun p hp A T W => ?_
    erw [Witness.dilation_pair, W.put_product X Y hu]
    symm
    refine (W.right (X ⊗ Y) i _).symm.trans ?_
    change moved A.left (sigma A i) (sigma_left A i) (X ⊗ Y).M (W.put (X ⊗ Y) (μ (x ⊗ₜ[Ah(R)] y))) = _
    erw [W.put_product X Y hu]
    refine (moved_mul X.M Y.M A.left (sigma A i) (sigma_left A i) _ _).trans ?_
    unfold Witness.put
    rw [W.right,W.right]


theorem unit_horizontal (ht : MixedTransport F G Φ b)
    (ε : Ah(R) →ₗ[Ah(R)] (Φ.obj (unit F)).M)
    (hu : ∀ m, b m (unit F) (precOf m (ε 1)) = precOf (M := (unit F).M) m (1 : Ah(R)))
    (j : Fin e) (v : Ah(R)) :
    ε ((unit G).conn.D j v) = (Φ.obj (unit F)).conn.D j (ε v) := by
  refine horiz (unit G) (Φ.obj (unit F)) ε ?_ j v
  intro i x
  have he : (Φ.obj (unit F)).conn.dilation i (ε 1) = ε 1 := by
    refine put_ext ht (unit F) _ _ fun p hp A T W => ?_
    refine (W.right (unit F) i _).symm.trans ?_
    change moved A.left (sigma A i) (sigma_left A i) (unit F).M (W.put (unit F) (ε 1)) = _
    rw [W.put_one _ hu]
    exact moved_gen _ _ _ _ _
  change Ah(R) at x
  erw [← mul_one x,← smul_eq_mul,QConnection.dilation_smul,map_smul,map_smul,
    QConnection.dilation_smul,he,Witness.dilation_one]
  rfl

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
