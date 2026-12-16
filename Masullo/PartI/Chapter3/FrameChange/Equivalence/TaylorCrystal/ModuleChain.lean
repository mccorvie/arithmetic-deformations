module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ScalarChain
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairOperator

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

@[expose] def term : M →+ N :=
  (P).eval g (B.right (G.lift.t j)) J.op

theorem term_rule (hg : ∀ a x, g (a • x) = f a • g x)
    (hp : (P).h = f (B.test.q - 1)) (a : B.test.B) (x : M) :
    term B g k J (a • x) = (pairLog B f P j hp).d a • g x + f a • term B g k J x := by
  rw [pairLog_apply]
  exact mixed_rule B f P j hp g hg J.op J.rule a x

theorem term_zero (x : M) (hx : J.op x = 0) : term B g k J x = 0 :=
  (P).eval_const _ _ _ hx

private theorem combine {d : ℕ} (u : M →+ N) (v : Fin d → M →+ N)
    (a : B.test.B) (x : M) (c : Fin d → C) (d₀ : C) (d₁ : Fin d → C)
    (hu : u (a • x) = d₀ • g x + f a • u x)
    (hv : ∀ i, v i (a • x) = d₁ i • g x + f a • v i x) :
    u (a • x) + ∑ i, c i • v i (a • x) =
      (d₀ + ∑ i, c i * d₁ i) • g x + f a • (u x + ∑ i, c i • v i x) := by
  simp only [hu,hv,smul_add,add_smul,Finset.smul_sum,Finset.sum_smul,
    Finset.sum_add_distrib,mul_smul]
  rw [add_add_add_comm]
  exact congrArg (_ + ·) (congrArg (_ + ·)
    (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _))

local instance reverseModule : Module (reversePair B).test.B M :=
  inferInstanceAs (Module B.test.B M)
variable (L : (i : Fin d) → Direction (reversePair B) M i)
local notation "c(" i ")" => k (precPartial G m j (precMap R m (F.lift.t i)))

def totalTerm : M →+ N :=
  term B g k J + ∑ i, c(i) • term (reversePair B) g k (L i)

theorem totalTerm_apply (x : M) :
    totalTerm B g k J L x =
      term B g k J x + ∑ i, c(i) • term (reversePair B) g k (L i) x := by
  simp only [totalTerm,AddMonoidHom.add_apply,AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply]

theorem totalTerm_rule (hg : ∀ a x, g (a • x) = f a • g x)
    (hp : (P).h = f (B.test.q - 1)) (a : B.test.B) (x : M) :
    totalTerm B g k J L (a • x) =
      (pairTotal B f k j hp).d a • g x + f a • totalTerm B g k J L x := by
  rw [totalTerm_apply,totalTerm_apply]
  erw [pairTotal,Tangent.total_apply]
  exact combine B f g _ (fun i => term (reversePair B) g k (L i)) a x
    (fun i => c(i)) _ (fun i => (pairLog (reversePair B) f P i hp).d a)
    (term_rule B f g k J hg hp a x)
    (fun i => term_rule (reversePair B) f g k (L i) hg hp a x)

end Masullo.ADII.Scholze.TaylorCrystal
