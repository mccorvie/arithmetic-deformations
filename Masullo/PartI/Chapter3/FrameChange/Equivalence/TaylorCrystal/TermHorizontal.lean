module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TermGen
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ExpRelation

/-! Complete I.3.5.7. Logarithmic partials on a mixed pair at the
ordinary diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

variable {m : ℕ} {C M N : Type} [CommRing C]
  [AddCommGroup M] [Module B.test.B M] [AddCommGroup N] [Module C N]
  (f : B.test.B →+* C) (g : M →+ N) (k : Bm(R,m) →+* C)
  {j : Fin e} (J : Direction B M j)

local notation "P" => LogData.map (finiteLog R m) k

attribute [local instance] reverseModule
variable (L : (i : Fin d) → Direction (reversePair B) M i)
  {I : Type} [AddCommGroup I] [Module Ah(R) I]
  (η : I →+ M) (u : Bm(R,m) ⊗[Ah(R)] I →+ N)
  (U : N →+ N)

local notation "ι(" x ")" => (1 : Bm(R,m)) ⊗ₜ[Ah(R)] x

private theorem term_prec
    (Y : QConnection G I) (T : PrecQConnection G m (Bm(R,m) ⊗[Ah(R)] I))
    (ht : ∀ i b v, T.D i (b ⊗ₜ[Ah(R)] v) =
        precJackson G m i b ⊗ₜ[Ah(R)] v + precShift G m i b ⊗ₜ[Ah(R)] Y.D i v)
    (hu : ∀ b x, u (b • x) = k b • u x)
    (ha : ∀ v, u ι(v) = g (η v))
    (hs : ∀ a v, η (a • v) = B.right a • η v)
    (hd : ∀ v, J.op (η v) = η (Y.D j v))
    (v : I) : term B g k J (η v) = u (logOp G m j (T.D j) ι(v)) :=
  term_gen B g k J η (fun y => ι(y)) u hu ha (hs _)
    (precision_smul _) _ _ hd (precision_gen G Y T ht j) v

private theorem source_log {W : Type} [AddCommGroup W] [Module Bm(R,m) W]
    (T : PrecQConnection F m W) (w : W) (u : W →+ N)
    (hu : ∀ b x, u (b • x) = k b • u x) (x : M)
    (hz : J.op x = 0)
    (hd : ∀ i, term (reversePair B) g k (L i) x = u (logOp F m i (T.D i) w)) :
    totalTerm B g k J L x = u (logOp G m j ((T.changeFrame G).D j) w) := by
  rw [PrecQConnection.changeFrame_log G T j,totalTerm_apply,term_zero B g k J _ hz,zero_add]
  erw [map_sum u]
  apply Finset.sum_congr rfl
  intro i _
  rw [hu,hd]

theorem source_ordinary
    (Y : QConnection F I) (T : PrecQConnection F m (Bm(R,m) ⊗[Ah(R)] I))
    (ht : ∀ i b v, T.D i (b ⊗ₜ[Ah(R)] v) =
        precJackson F m i b ⊗ₜ[Ah(R)] v + precShift F m i b ⊗ₜ[Ah(R)] Y.D i v)
    (hu : ∀ b x, u (b • x) = k b • u x)
    (ha : ∀ v, u ι(v) = g (η v))
    (hs : ∀ a v, η (a • v) = B.left a • η v)
    (hd : ∀ i v, (L i).op (η v) = η (Y.D i v))
    (hz : ∀ v, J.op (η v) = 0)
    (hU : ∀ x, U (g x) = totalTerm B g k J L x) (x : Bm(R,m) ⊗[Ah(R)] I) :
    U (u x) = u (logOp G m j ((T.changeFrame G).D j) x) := by
  suffices U.comp u = u.comp (logOp G m j ((T.changeFrame G).D j)) from
    DFunLike.congr_fun this x
  refine prec_test (fun v => ?_) k
  change U (u ι(v)) = u (logOp G m j ((T.changeFrame G).D j) ι(v))
  rw [ha,hU]
  refine source_log B g k J L T ι(v) u hu _ (hz v) fun i => ?_
  exact term_prec (reversePair B) g k (L i) η u Y T ht hu ha hs (hd i) v

theorem target_ordinary
    (Y : QConnection G I) (T : PrecQConnection G m (Bm(R,m) ⊗[Ah(R)] I))
    (ht : ∀ i b v, T.D i (b ⊗ₜ[Ah(R)] v) =
        precJackson G m i b ⊗ₜ[Ah(R)] v + precShift G m i b ⊗ₜ[Ah(R)] Y.D i v)
    (hu : ∀ b x, u (b • x) = k b • u x)
    (ha : ∀ v, u ι(v) = g (η v))
    (hs : ∀ a v, η (a • v) = B.right a • η v)
    (hd : ∀ v, J.op (η v) = η (Y.D j v))
    (hz : ∀ i v, (L i).op (η v) = 0)
    (hU : ∀ x, U (g x) = totalTerm B g k J L x) (x : Bm(R,m) ⊗[Ah(R)] I) :
    U (u x) = u (logOp G m j (T.D j) x) := by
  suffices U.comp u = u.comp (logOp G m j (T.D j)) from DFunLike.congr_fun this x
  refine prec_test (fun v => ?_) k
  change U (u ι(v)) = u (logOp G m j (T.D j) ι(v))
  rw [ha,hU,totalTerm_apply,term_prec B g k J η u Y T ht hu ha hs hd v]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)
  erw [term_zero (reversePair B) _ _ _ _ (hz i v),smul_zero]

end Masullo.ADII.Scholze.TaylorCrystal
