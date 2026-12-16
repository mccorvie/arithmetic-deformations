module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRingModel

/-! Complete II.3.8.4.1. Exactness at every positive degree on the
Laurent sections of relative powers of one generating cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

attribute [local instance] Cover.baseRing Cover.coverRing Cover.action Terms.ring Terms.action

/-- Positive Čech exactness with arbitrary choices of the three
consecutive powers and their maps omitting one slot. -/
public theorem cech_exact (he : P.ideal = Ideal.span {e}) {X Y Z W V : 𝒯}
    (f : X ⟶ Y) (hf : IsArcAt p.val ((perfectResidue p B).map f).hom) (n : ℕ)
    {a : X ⟶ Z} {b : X ⟶ W} {c : X ⟶ V}
    {s : Fin (n+1) → (Y ⟶ Z)} {t : Fin (n+2) → (Y ⟶ W)} {r : Fin (n+3) → (Y ⟶ V)}
    (hs : TestPower P f a s) (ht : TestPower P f b t) (hr : TestPower P f c r)
    (g : Fin (n+2) → (Z ⟶ W)) (l : Fin (n+3) → (W ⟶ V))
    (hg : ∀ i j, s j ≫ g i = t (i.succAbove j))
    (hl : ∀ i j, t j ≫ l i = r (i.succAbove j)) :
    Function.Exact (alternating P e g) (alternating P e l) := by
  let U := markedCover P he f hf
  let : Algebra U.R (ModP Y.obj.ring p.val) := U.action
  obtain ⟨i, hi, hi'⟩ := hs.ring_model P he f hf n
  obtain ⟨k, hk, hk'⟩ := ht.ring_model P he f hf (n+1)
  obtain ⟨j, hj, hj'⟩ := hr.ring_model P he f hf (n+2)
  have ha := section_numerators P Z U.d i hi
  have hb := section_numerators P W U.d k hk
  have hc := section_numerators P V U.d j hj
  have h₁ := represents_alternating P (e := e) U.d i k (amitsur_raw U n)
    hi' hk' (amitsur_ordered U n) g hg
  have h₂ := represents_alternating P (e := e) U.d k j (amitsur_raw U (n+1))
    hk' hj' (amitsur_ordered U (n+1)) l hl
  erw [amitsur_sum U n] at h₁
  erw [amitsur_sum U (n+1)] at h₂
  exact (amitsur_liftable U (marked_powers P X) (marked_powers P Y) n).sections ha hb hc h₁ h₂

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
