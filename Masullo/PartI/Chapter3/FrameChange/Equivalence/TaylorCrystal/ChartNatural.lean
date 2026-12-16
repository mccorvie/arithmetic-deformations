module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IntegralHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NaturalRepresentative
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DetectIntegral

/-! Complete I.3.5.7. Integrality of the arrow induced by any horizontal morphism. -/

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

open TauCeti CategoryTheory QObj MixedTest
variable {F : ZFrame d R} (G : ZFrame e R) {M N : QObj F} (g : M ⟶ N)

theorem chart_natural (m : ℕ) (x : precTensor R m M.M)
    (p : ℕ) [Fact p.Prime] (hx : (chartChoice G M p).Integral m x) :
    (chartChoice G N p).Integral m (precTensorMap m g.f x) := by
  let B := mixedTest F G p
  let D := mixedTriple F F G p
  let A := mixedTest G G p
  let E := mixedTriple F G G p
  let H := Classical.choice (chart_exists (p := p) G)
  let f := (ordinary_one M B D H A E).choose
  let k := (ordinary_one N B D H A E).choose
  obtain ⟨v,hv⟩ := (matrix_range B M D H A E f m x).mp hx
  exact (matrix_range B N D H A E k m _).mpr
    ⟨singleMap g H A E v,representative_natural g B D H A E m x v hv⟩

theorem integral_arrow
    {a : ∀ m, precTensor R m M.M ≃ₗ[Bm(R,m)] precTensor R m M.M}
    {b : ∀ m, precTensor R m N.M ≃ₗ[Bm(R,m)] precTensor R m N.M}
    (ha : Patched M (chartChoice G M) a)
    (hb : Patched N (chartChoice G N) b) (m : ℕ) (v : M.M) (x : precTensor R m N.M)
    (hx : b m x = precTensorMap m g.f (a m (precOf m v))) :
    ∃ z : N.M, precOf m z = x := by
  refine hb.detect m x ?_
  intro p hp
  rw [hx]
  exact chart_natural G g m _ p (ha.generator m v p)

end Masullo.ADII.Scholze.TaylorCrystal
