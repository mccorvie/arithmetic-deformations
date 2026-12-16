module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ModuleChain
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.OverlapExtension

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

theorem term_gen {I W : Type} [AddCommGroup I] [Module Ah(R) I]
    [AddCommGroup W] [Module Bm(R,m) W]
    (η : I →+ M) (ι : I → W) (e : W →+ N)
    (he : ∀ b x, e (b • x) = k b • e x)
    (ha : ∀ x, e (ι x) = g (η x))
    (hη : ∀ x, η (G.lift.t j • x) = B.right (G.lift.t j) • η x)
    (hι : ∀ x, ι (G.lift.t j • x) = precMap R m (G.lift.t j) • ι x)
    (D : I →+ I) (T : W →+ W)
    (hd : ∀ x, J.op (η x) = η (D x))
    (ht : ∀ x, T (ι x) = ι (D x))
    (v : I) : term B g k J (η v) = e (logOp G m j T (ι v)) := by
  refine Eq.trans ?_ (finiteLog_eval G m j k e he ι _ D T hι ht (g.comp η) ha v)
  have hu (n : ℕ) : (fun y => B.right (G.lift.t j) • J.op y)^[n] (η v) =
      η ((fun y => G.lift.t j • D y)^[n] v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hd,Function.iterate_succ_apply' _ _ v,hη]
  simp only [term,LogData.eval_apply,hu,hd,AddMonoidHom.comp_apply]

theorem precision_smul {I : Type} [AddCommGroup I] [Module Ah(R) I] (a : Ah(R)) (x : I) :
    (1 : Bm(R,m)) ⊗ₜ[Ah(R)] (a • x) =
      precMap R m a • ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] x) := by
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,TensorProduct.smul_tmul',smul_eq_mul]
  rfl

theorem prec_test {W : Type} [AddCommGroup W] [Module C W]
    {I : Type} [AddCommGroup I] [Module Ah(R) I]
    {u v : Bm(R,m) ⊗[Ah(R)] I →+ W}
    (h : ∀ x, u ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] x) = v ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] x))
    (k : Bm(R,m) →+* C) : u = v := by
  apply tensor_test (C := C) _ h
  intro b
  obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj ((m+1).factorial : Am(R,m)) b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hn : IsUnit (algebraMap Am(R,m) Bm(R,m) ((m+1).factorial : Am(R,m))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_natCast] at hn hz
  refine ⟨(m+1).factorial ^ n,a,?_,?_⟩
  · rw [Nat.cast_pow,← map_natCast k]
    exact (hn.map k).pow n
  · rw [Nat.cast_pow,mul_comm]
    exact hz

theorem precision_gen {I : Type} [AddCommGroup I] [Module Ah(R) I]
    (G : ZFrame e R) (Y : QConnection G I)
    (T : PrecQConnection G m (Bm(R,m) ⊗[Ah(R)] I))
    (ht : ∀ i b v, T.D i (b ⊗ₜ[Ah(R)] v) =
        precJackson G m i b ⊗ₜ[Ah(R)] v + precShift G m i b ⊗ₜ[Ah(R)] Y.D i v)
    (j : Fin e) (v : I) :
    T.D j ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] v) = (1 : Bm(R,m)) ⊗ₜ[Ah(R)] Y.D j v := by
  have hj : G.lift.partialOp j 1 = 0 := by
    apply G.lift.ht_regular j
    beta_reduce
    rw [G.lift.partial_difference,map_one,sub_self,mul_zero]
  have h : precJackson G m j 1 = 0 := by
    rw [← map_one (precMap R m),precJackson_precMap,hj,map_zero]
  rw [ht,h,map_one,TensorProduct.zero_tmul,zero_add]

end Masullo.ADII.Scholze.TaylorCrystal
