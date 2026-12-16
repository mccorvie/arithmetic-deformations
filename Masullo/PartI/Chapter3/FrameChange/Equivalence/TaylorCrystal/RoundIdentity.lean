module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RoundLinear
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RoundTest

/-! Complete I.3.5.7. Integral comparison of the round trip with the identity, natural in the source object. -/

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

/-- On each primewise pair the two comparisons give a fixed representative.
The arithmetic lifting criterion then supplies an integral vector. -/
theorem integral (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (hΦ : MixedTransport F G Φ b) (hΨ : MixedTransport G F Ψ c)
    (X : QObj F) (z : (Ψ.obj (Φ.obj X)).M) :
    ∃ w : X.M, ∀ m, precOf m w = b m X (c m (Φ.obj X) (precOf m z)) := by
  apply PairInvariant.lift G X _ (fun m => compatible h k X m z)
  intro p hp
  let B := mixedTest G F p
  let D := mixedTriple G G F p
  let D' := mixedTriple F F G p
  obtain ⟨W⟩ := TensorSection.witness_exists Ψ c B D hΨ
  obtain ⟨U⟩ := TensorSection.witness_exists Φ b (exchange B) D' hΦ
  exact ⟨B,D,sectionValue U W X z,fixed U W X z,diagonal U W X z⟩

/-- There is a natural isomorphism from the composition of opposite transports
to the identity. No equivalence structure is assumed on either functor. -/
theorem identity (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (hΦ : MixedTransport F G Φ b) (hΨ : MixedTransport G F Ψ c) :
    Nonempty (Φ ⋙ Ψ ≅ 𝟭 (QObj F)) := by
  choose e he using fun X => component h k X (integral h k hΦ hΨ X)
  refine ⟨NatIso.ofComponents e ?_⟩
  intro X Y f
  change Ψ.map (Φ.map f) ≫ (e Y).hom = (e X).hom ≫ f
  apply QObj.hom_ext
  refine LinearMap.ext fun z => Y.precOf_ext fun m => ?_
  rw [comp_f,comp_f,LinearMap.comp_apply,LinearMap.comp_apply,he,
    ← precTensorMap_precOf,← precTensorMap_precOf,natural h k,he]

/-- In particular the forward transport is an equivalence. -/
theorem equivalence (h : IsLogFrameChange F G Φ u b) (k : IsLogFrameChange G F Ψ v c)
    (hΦ : MixedTransport F G Φ b) (hΨ : MixedTransport G F Ψ c) :
    Φ.IsEquivalence := by
  obtain ⟨η⟩ := identity h k hΦ hΨ
  obtain ⟨ε⟩ := identity k h hΨ hΦ
  exact (CategoryTheory.Equivalence.mk Φ Ψ η.symm ε).isEquivalence_functor

end RoundTrip
end Masullo.ADII.Scholze.TaylorCrystal
