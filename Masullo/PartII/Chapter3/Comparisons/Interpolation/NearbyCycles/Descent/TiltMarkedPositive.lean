module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechPowers

/-! Complete II.3.8.4.1. Positive Čech exactness for the precise
universe-lifted additive presheaf in the comparison theorem. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic TiltPair

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B
variable {e : T}

open LiftConstants
local notation "J" => testTopology p B
local notation "N" => laurentDiagram p B e ⋙ residueGroups p
local notation "A" => opOp 𝒯 ⋙ (N)
local notation "L" => Sharp.tilt p B e

/-- Every single generating cover has a system of powers. -/
public theorem marked_system (he : P.ideal = Ideal.span {e}) {X Y : 𝒯}
    (f : X ⟶ Y) (hf : IsArcAt p.val ((perfectResidue p B).map f).hom) :
    Nonempty (PowersOf f) := by
  choose Z a s i h using marked_amitsur P he f hf
  exact ⟨⟨Z, a, s, fun n ↦ (h n).1.1, fun n ↦ (h n).1.2⟩⟩

private def lower (e : T) (Z : 𝒯) :
    (opOp 𝒯 ⋙ laurentDiagram p B e ⋙ residueGroups p).obj Z ≃+ (Sharp.tilt p B e).obj Z :=
  ULift.ringEquiv.toAddEquiv

private theorem lower_diff {X Y : 𝒯} {f : X ⟶ Y} (D : PowersOf f)
    (n : ℕ) (x : (A).obj (D.obj n)) :
    lower P e _ (D.diff (A) n x) = alternating P e (D.face n) (lower P e _ x) := by
  simp only [PowersOf.diff, alternating, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.smul_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Exactness on the actual coefficient functor for each generating
cover, in the universe in which injective resolutions are taken. -/
public theorem marked_positive (he : P.ideal = Ideal.span {e}) {X Y : 𝒯}
    (f : X ⟶ Y) (hf : IsArcAt p.val ((perfectResidue p B).map f).hom)
    (D : PowersOf f) : D.Positive (A) := by
  have hs (n) : TestPower P f (D.base n) (D.slot n) := ⟨D.over n, D.universal n⟩
  intro n x
  have hx := cech_exact P he f hf n (hs n) (hs (n+1)) (hs (n+2)) (D.face n) (D.face (n+1))
    (D.slot_face n) (D.slot_face (n+1)) (lower P e _ x)
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := hx.mp (by rw [← lower_diff, hz, map_zero])
    refine ⟨(lower P e _).symm y, (lower P e _).injective ?_⟩
    rw [lower_diff, AddEquiv.apply_symm_apply, hy]
  · rintro ⟨y, hy⟩
    apply (lower P e _).injective
    rw [map_zero, lower_diff]
    exact hx.mpr ⟨lower P e _ y, by rw [← lower_diff, hy]⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
