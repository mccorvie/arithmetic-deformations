module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Constants

/-! Specialize the layer calculations along a specified family of coefficient
maps. Isolating the ring identities here keeps the completed base abstract. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory
open scoped TensorProduct Pointwise
open RelFrame.Precision (gen gen_smul gen_induction map_gen)

variable {P : Type} [CommRing P] (t : P)
local notation "Q[" n "]" => P ⧸ (Ideal.span (singleton t : Set P) ^ n)
local notation "B[" n "]" => (Q[n]) ⊗[ℤ] ℚ
local notation "π[" n "]" => Ideal.Quotient.mk (Ideal.span (singleton t : Set P) ^ n)
local notation "f[" n "]" => RingHom.comp (algebraMap (Q[n]) (B[n])) (π[n])
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

variable {R : Type} [CommRing R] (j : R →+* P)
local notation "c(" a "," n ")" => RingHom.comp (a n) j
local notation "pc(" a "," m "," n "," b "," e ")" =>
  lower (c(a,m)) b (c(a,n)) (congrArg (fun u => RingHom.comp u j) e)

theorem filtration (a : ∀ m : ℕ, P →+* B[m]) (ha : a = fun n => f[n])
    (m n : ℕ) (b : B[m] →+* B[n]) (e : b.comp (a m) = a n)
    (U : ModuleCat.{0} P) (V : ModuleCat.{0} R) :
    Function.Surjective (lower (a m) b (a n) e U) ∧
    (∀ x, lower (a m) b (a n) e U x = 0 ↔ ∃ y, a m (t ^ n) • y = x) ∧
    (∀ x, pc(a,m,n,b,e) V x = 0 ↔ ∃ y, a m (t ^ n) • y = x) := by
  subst a
  exact ⟨reduce_surj t U m n _ (down_gen (f[m]) b (f[n]) e U),
    reduce_ker t U m n _ (down_gen (f[m]) b (f[n]) e U),
    constant_ker t j V m n b e⟩

theorem annihilators (a : ∀ m : ℕ, P →+* B[m]) (ha : a = fun n => f[n])
    (m : ℕ) (b : B[m+1] →+* B[1]) (e : b.comp (a (m+1)) = a 1)
    (U : ModuleCat.{0} P) (V : ModuleCat.{0} R)
    (ht : IsRegular t) (hu : IsSMulRegular U t) (hv : Module.Flat R V) :
    (∀ x, a (m+1) (t ^ m) • x = 0 ↔ lower (a (m+1)) b (a 1) e U x = 0) ∧
    (∀ x, a (m+1) (t ^ m) • x = 0 ↔ pc(a,m+1,1,b,e) V x = 0) := by
  subst a
  exact ⟨reduce_ann t U m hu _ (down_gen (f[m+1]) b (f[1]) e U),
    constant_ann t j V m ht hv b e⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
