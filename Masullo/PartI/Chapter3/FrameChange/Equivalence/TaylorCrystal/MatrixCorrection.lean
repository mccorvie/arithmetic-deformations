module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LocalChoice
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ReflectOpen

/-! Complete I.3.5.7. Reflection of integrality in normalized local coordinates. -/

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

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

private theorem congruent_generators {A B C M : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [AddCommGroup M] [Module A M]
    (k : B →ₐ[A] C) (f : C ⊗[A] M →ₗ[A] C ⊗[A] M) (h : A)
    (hf : ∀ z, ∃ w, f z - z = h • w)
    (x : B ⊗[A] M) (v : M) (hb : ∃ w, x = 1 ⊗ₜ[A] v + h • w) :
    ∃ w, f (k.toLinearMap.rTensor M x) - 1 ⊗ₜ[A] v = h • w := by
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,hz⟩ := hf (1 ⊗ₜ[A] v)
  refine ⟨z + f (k.toLinearMap.rTensor M y),?_⟩
  rw [map_add,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one,
    map_smul,map_add,map_smul,smul_add,← hz]
  abel

theorem reflect_smul {A B C L M : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    [Algebra A B] [Algebra A C] [Algebra A L] [AddCommGroup M] [Module A M]
    (k : B →ₐ[A] C) (j : L →ₐ[A] C)
    (b : B ⊗[A] M ≃ₗ[B] B ⊗[A] M) (f : C ⊗[A] M →ₗ[A] C ⊗[A] M)
    (hf : ∃ g : C ⊗[A] M →ₗ[C] C ⊗[A] M, ∀ z, g z = f z)
    (h : A) (n : ℕ) (hn : algebraMap A C (h ^ n) = 0)
    (h1 : ∀ z, ∃ w, f z - z = h • w)
    (hb : ∀ v : M, ∃ w, b (1 ⊗ₜ[A] v) = 1 ⊗ₜ[A] v + h • w)
    (hi : ∀ v : M, f (k.toLinearMap.rTensor M (b (1 ⊗ₜ[A] v))) ∈
      LinearMap.range (j.toLinearMap.rTensor M))
    (x : B ⊗[A] M) (hx : f (k.toLinearMap.rTensor M (b x)) ∈
      LinearMap.range (j.toLinearMap.rTensor M)) :
    k.toLinearMap.rTensor M x ∈ LinearMap.range (j.toLinearMap.rTensor M) := by
  obtain ⟨g,hg⟩ := hf
  apply reflect_open k j b g h n hn
  · intro v
    rw [hg]
    exact hi v
  · intro v
    rw [hg]
    exact congruent_generators k f h h1 _ v (hb v)
  · rw [hg]
    exact hx

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {M : ModuleCat.{0} Ah(R)}
  (V : LocalChoice F G M p)

private theorem subtract_map {A C D : Type} [CommRing A] [AddCommGroup C] [AddCommGroup D]
    [Module A C] [Module A D] (h : A) (f : C →ₗ[A] D)
    (g : C →ₗ[A] C) (k : D →ₗ[A] D)
    (hk : ∀ y, f y = 0 → ∃ w, y = h^1 • w)
    (hr : ∀ y, f (g y) = k (f y))
    (h1 : ∀ y, h^0 • k y = h^0 • y) (z : C) :
    ∃ w, g z - z = h • w := by
  rw [pow_one] at hk
  simp only [pow_zero,one_smul] at h1
  exact hk _ (by rw [map_sub,hr,h1,sub_self])

theorem matrix_correction (B : MixedTest F G p)
    (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)
    (h1 : ∀ z, u(R)^0 • inverseMatrix B ε 1 z = u(R)^0 • z)
    (m : ℕ) (hm : 1 ≤ m) (z : C(R,m,p) ⊗[Ah(R)] M) :
    ∃ w, inverseMatrix B ε m z - z = u(R) • w := by
  obtain ⟨_,g,_,_,hk,hr⟩ := matrix_transition B ε hm
  exact subtract_map (u(R)) (g.toLinearMap.rTensor M) (inverseMatrix B ε m)
    (inverseMatrix B ε 1) hk hr h1 z

end Masullo.ADII.Scholze.TaylorCrystal
