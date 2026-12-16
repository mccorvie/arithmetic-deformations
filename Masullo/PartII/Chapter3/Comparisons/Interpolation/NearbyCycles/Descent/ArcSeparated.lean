module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcTilt
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedTopology

/-! Complete II.3.8.4.1. Separatedness of the additive mod-p Laurent presheaf
on the actual site of marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B


open LiftConstants
variable {e : T}
local notation "J" => testTopology p B
local notation "M" => laurentDiagram p B e ⋙ residueGroups p
local notation "L" => Sharp.tilt p B e

/-- The additive coefficient is injective along each generating cover. -/
public theorem restriction (he : P.ideal = Ideal.span {e}) {X Y : 𝒯} (f : X ⟶ Y)
    (ha : IsArcAt p.val ((F).map f).hom) :
    Function.Injective ((M).map f.op.op) := by
  intro x y h
  exact ULift.ext (tilt_injective he f ha (congrArg ULift.down h))

/-- The ordinary Laurent presheaf is separated for the full topology. -/
public theorem separated (he : P.ideal = Ideal.span {e}) (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    Presheaf.IsSeparated J M := by
  intro X S hS x y h
  obtain ⟨Y, f, hf, ha, _⟩ := MarkedCover.universal_cover P hp hS
  exact restriction P he f ha (h (op Y) f.op hf)

/-- Restriction to the associated sheaf is injective before deriving. -/
public theorem mono (he : P.ideal = Ideal.span {e}) (hp : Function.Bijective (DeltaRing.frobenius p.val T)) :
    Mono (toSheafify J M) := by
  have hLI := Presheaf.isLocallyInjective_toSheafify'.{u+1,u,u+2,u+1,u+1} J (M)
  rw [NatTrans.mono_iff_mono_app]
  intro X
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro x y h
  exact separated P he hp X.unop _ (Presheaf.equalizerSieve_mem.{u+1,u+1,u,u+2,u+1,u+1}
    J (toSheafify J M) x y h) x y (fun _ _ hf ↦ hf)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSeparated
