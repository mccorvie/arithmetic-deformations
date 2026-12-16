module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules

/-! Complete I.3.5.7. Clearing integer denominators simultaneously on two tensor factors. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
variable {d e : ℕ} {R : Type} [CommRing R]

open QObj
variable {F : ZFrame d R} (X : QObj F)

private theorem extend {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {x : B} {k : ℕ} {v : A} (hx : k • x = f v)
    (l : ℕ) : (k*l) • x = f (l • v) := by
  rw [mul_comm,mul_smul,hx,map_nsmul]

private theorem combine {A B T : Type} [AddCommGroup A] [AddCommGroup B] [CommRing T]
    (f : A →+ B) {x y : B} (hx : ∃ n : ℕ, IsUnit (n : T) ∧ ∃ v, n • x = f v)
    (hy : ∃ n : ℕ, IsUnit (n : T) ∧ ∃ v, n • y = f v) :
    ∃ n : ℕ, IsUnit (n : T) ∧ ∃ v, n • (x+y) = f v := by
  obtain ⟨n,hn,v,hv⟩ := hx
  obtain ⟨k,hk,w,hw⟩ := hy
  refine ⟨n*k,by rw [Nat.cast_mul]; exact hn.mul hk,k • v + n • w,?_⟩
  rw [smul_add,extend f hv k,mul_comm n k,extend f hw n,map_add]

private theorem clear_tmul {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {b : B} {a : A} {k : ℕ} (v : M)
    (hb : k • b = algebraMap A B a) : k • (b ⊗ₜ[A] v) = (1 : B) ⊗ₜ[A] (a • v) := by
  have he : k • (b ⊗ₜ[A] v) = (k • b) ⊗ₜ[A] v :=
    (map_nsmul ((TensorProduct.mk A B M).flip v) k b).symm
  rw [he,hb,← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]

private theorem clear_one (m : ℕ) (x : Bm(R,m) ⊗[Ah(R)] X.M) :
    ∃ n : ℕ, IsUnit (n : Bm(R,m)) ∧ ∃ v : X.M, n • x = precOf m v := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact combine (T := Bm(R,m)) (TensorProduct.mk Ah(R) Bm(R,m) X.M 1).toAddMonoidHom hx hy
  | tmul b v =>
    obtain ⟨n,a',ha⟩ := IsLocalization.Away.surj ((m+1).factorial : Am(R,m)) b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a'
    let k := (m+1).factorial ^ n
    have hb : k • b = precMap R m a := by
      rw [nsmul_eq_mul,mul_comm,precMap,RingHom.comp_apply,← ha,map_natCast,Nat.cast_pow]
    have hk : IsUnit (k : Bm(R,m)) := by
      rw [Nat.cast_pow]
      apply IsUnit.pow
      simpa only [map_natCast] using
        (IsLocalization.Away.algebraMap_isUnit ((m+1).factorial : Am(R,m)) :
          IsUnit (algebraMap Am(R,m) Bm(R,m) ((m+1).factorial : Am(R,m))))
    exact ⟨k,hk,a • v,clear_tmul (a := a) (b := b) v hb⟩

theorem clear_two (m : ℕ) (x : precTensor R (m+1) X.M) (y : precTensor R m X.M) :
    ∃ n : ℕ, IsUnit (n : Bt(R,m)) ∧ ∃ v w : X.M,
      n • x = precOf (m+1) v ∧ n • y = precOf m w := by
  obtain ⟨k,hk,v,hv⟩ := clear_one X (m+1) x
  obtain ⟨l,hl,w,hw⟩ := clear_one X m y
  refine ⟨k*l,?_,l • v,k • w,?_,?_⟩
  · simpa only [map_natCast,Nat.cast_mul] using
      (hk.map (precNext R m)).mul (hl.map (precWiden R m))
  · exact extend (TensorProduct.mk Ah(R) Bm(R,m+1) X.M 1).toAddMonoidHom hv l
  · rw [mul_comm]
    exact extend (TensorProduct.mk Ah(R) Bm(R,m) X.M 1).toAddMonoidHom hw k

end Masullo.ADII.Scholze.TaylorCrystal
