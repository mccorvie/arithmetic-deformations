module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Lifting
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Composition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenComparison

/-! Complete I.3.5.7. The composition of two changes in opposite directions preserves the original open connection. -/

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

theorem compatible (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (X : QObj F) (m : ℕ) (w : (Ψ.obj (Φ.obj X)).M) :
    (precNext R m).toLinearMap.rTensor X.M (b (m+1) X (c (m+1) (Φ.obj X) (precOf (m+1) w))) =
    (precWiden R m).toLinearMap.rTensor X.M (b m X (c m (Φ.obj X) (precOf m w))) :=
  (localized_transition_iff (M := (Φ.obj X).M) (N := X.M) (precNext R m) (precWiden R m)
    (b (m+1) X) (b m X) (h.2.2.2 m X) _ _).mpr (k.2.2.2 m (Φ.obj X) w)

theorem horizontal (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (X : QObj F) (m : ℕ) (i : Fin d) (x : precTensor R m (Ψ.obj (Φ.obj X)).M) :
    b m X (c m (Φ.obj X) ((precBaseChange F m (Ψ.obj (Φ.obj X))).D i x)) =
      (precBaseChange F m X).D i (b m X (c m (Φ.obj X) x)) := by
  have h₁ := (open_horizontal_iff m (Φ.obj X) (Ψ.obj (Φ.obj X))
    (c m (Φ.obj X)).toLinearMap i).mpr (k.1 m (Φ.obj X) i) x
  have h₂ := (PrecQConnection.changeFrame_horizontal_iff F (precBaseChange G m (Φ.obj X))
    ((precBaseChange F m X).changeFrame G) (b m X).toLinearMap).mpr
    (fun j => (open_horizontal_iff m X (Φ.obj X) (b m X).toLinearMap j).mpr (h.1 m X j))
    i (c m (Φ.obj X) x)
  rw [PrecQConnection.changeFrame_comp,PrecQConnection.changeFrame_self] at h₂
  exact (congrArg (b m X) h₁).trans h₂

theorem natural (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    {X Y : QObj F} (f : X ⟶ Y) (m : ℕ) (x : precTensor R m (Ψ.obj (Φ.obj X)).M) :
    b m Y (c m (Φ.obj Y) (precTensorMap m (Ψ.map (Φ.map f)).f x)) =
      precTensorMap m f.f (b m X (c m (Φ.obj X) x)) := by
  rw [k.2.1,h.2.1]

end RoundTrip
end Masullo.ADII.Scholze.TaylorCrystal
