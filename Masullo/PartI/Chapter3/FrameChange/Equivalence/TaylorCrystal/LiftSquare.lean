module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.GoodMatrix

/-! Complete I.3.5.7. Lift a local integral vector through a reduction square. -/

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

theorem integral_mod_of_square {A L K U V M : Type} [CommRing A] [CommRing L] [CommRing K]
    [CommRing U] [CommRing V] [Algebra A L] [Algebra A K] [Algebra A U] [Algebra A V]
    [AddCommGroup M] [Module A M] (i : L →ₐ[A] U) (j : K →ₐ[A] V)
    (t : L →ₐ[A] K) (g : U →ₐ[A] V) (ht : Function.Surjective t)
    (hs : g.toRingHom.comp i.toRingHom = j.toRingHom.comp t.toRingHom)
    (a : A) (hk : ∀ z, g.toLinearMap.rTensor M z = 0 → ∃ w, z = a • w)
    (x : U ⊗[A] M) (hx : g.toLinearMap.rTensor M x ∈ LinearMap.range (j.toLinearMap.rTensor M)) :
    ∃ y, ∃ w, x - i.toLinearMap.rTensor M y = a • w := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,hy⟩ := LinearMap.rTensor_surjective M (g := t.toLinearMap) ht z
  have he : g.comp i = j.comp t := AlgHom.ext (RingHom.congr_fun hs)
  refine ⟨y,hk _ ?_⟩
  rw [map_sub,tensor_alg_comp,he,← tensor_alg_comp,hy,hz,sub_self]

end Masullo.ADII.Scholze.TaylorCrystal
