module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RoundOpen

/-! Complete I.3.5.7. Lifting the comparison with the identity to an isomorphism of integral objects. -/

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


namespace RoundTrip
open QObj
variable {d e : ℕ} {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {Φ : QObj F ⥤ QObj G} {Ψ : QObj G ⥤ QObj F}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {c : ∀ m (Y : QObj G), precTensor R m (Ψ.obj Y).M ≃ₗ[Bm(R,m)] precTensor R m Y.M}
  {u : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}
  {v : ∀ Y : QObj G, (Ψ.obj Y).M ≃ₗ[Ah(R)] Y.M}

theorem bijective (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (X : QObj F) (f : (Ψ.obj (Φ.obj X)).M →ₗ[Ah(R)] X.M)
    (hf : ∀ m z, precOf m (f z) = b m X (c m (Φ.obj X) (precOf m z))) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    refine (Ψ.obj (Φ.obj X)).precOf_ext fun m => ?_
    apply (c m (Φ.obj X)).injective
    apply (b m X).injective
    rw [← hf,← hf,hxy]
  · have := X.finite
    have := isAdicComplete_base R
    apply LinearMap.surjective_of_surjective_comp_mkQ f (hIdeal(Ah(R)))
      (IsAdicComplete.le_jacobson _)
    intro z
    obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x,rfl⟩ := (u X).surjective w
    obtain ⟨y,rfl⟩ := (v (Φ.obj X)).surjective x
    refine ⟨y,?_⟩
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
      ← pow_one (hIdeal(Ah(R))),← precOf_eq_iff,hf,k.precIso_one,h.precIso_one]

theorem component (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (X : QObj F)
    (hi : ∀ z : (Ψ.obj (Φ.obj X)).M, ∃ w : X.M,
      ∀ m, precOf m w = b m X (c m (Φ.obj X) (precOf m z))) :
    ∃ f : Ψ.obj (Φ.obj X) ≅ X, ∀ m z,
      precOf m (f.hom.f z) = b m X (c m (Φ.obj X) (precOf m z)) := by
  let g := fun m => (b m X).toLinearMap.comp (c m (Φ.obj X)).toLinearMap
  obtain ⟨f,hf,-⟩ := X.existsUnique_precTensorMap (M := (Ψ.obj (Φ.obj X)).M)
    g (compatible h k X) (fun m z => (hi z).imp fun w hw => hw m)
  have he (m z) : precOf m (f z) = b m X (c m (Φ.obj X) (precOf m z)) := by
    rw [← precTensorMap_precOf,hf]
    rfl
  have hd (i z) : f ((Ψ.obj (Φ.obj X)).conn.D i z) = X.conn.D i (f z) := by
    apply horizontal_of_prec_log (X := Ψ.obj (Φ.obj X)) (Y := X) f _ i z
    intro m j w
    rw [hf]
    exact (logOp_horizontal_iff F m (precBaseChange F m (Ψ.obj (Φ.obj X)))
      (precBaseChange F m X) (g m) j).mp (horizontal h k X m j) w
  exact ⟨isoMk (LinearEquiv.ofBijective f (bijective h k X f he)) hd,he⟩

end RoundTrip
end Masullo.ADII.Scholze.TaylorCrystal
