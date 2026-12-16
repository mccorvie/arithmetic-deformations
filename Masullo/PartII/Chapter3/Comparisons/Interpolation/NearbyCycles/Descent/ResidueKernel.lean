module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueScalar
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocalConstancy

/-! Complete II.3.8.4.1. Locally constant functions represent exactly the
Frobenius-fixed elements of every affine characteristic-p ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

variable {B : Type u} [CommRing B] {p : ℕ} [Fact p.Prime]

private theorem local_value (hz : (p : B) = 0) (b : B) (hb : b ^ p = b) (x : PrimeSpectrum B) :
    ∃ i : ULift.{u+1} (ZMod p), ∃ t : B, t ∉ x.asIdeal ∧ t * b = t * modScalar hz i := by
  obtain ⟨i, f, _, hf, he⟩ := Stacks.ArtinSchreier.exists_notMem_and_algebraMap_eq
    (Fact.out : p.Prime) hz b hb x.asIdeal
  rw [← map_natCast (algebraMap B (Localization.Away f))] at he
  obtain ⟨⟨t, ht⟩, ht'⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) _).mp he
  refine ⟨(i : ULift.{u+1} (ZMod p)), t, ?_, by rw [map_natCast]; exact ht'⟩
  obtain ⟨n, rfl⟩ := ht
  exact fun h ↦ hf (x.isPrime.mem_of_pow_mem n h)

private theorem represented (hz : (p : B) = 0) (b : B) (hb : b ^ p = b) :
    ∃ f : LocallyConstant (PrimeSpectrum B) (ULift.{u+1} (ZMod p)),
      Represents (RingHom.id B) (modScalar hz) f b := by
  choose r s hs he using local_value hz b hb
  have hr : IsLocallyConstant r := by
    apply (IsLocallyConstant.iff_exists_open r).mpr
    intro x
    refine ⟨_, (PrimeSpectrum.basicOpen (s x)).isOpen, hs x, fun y hy ↦ ?_⟩
    exact scalar_unique hz y (hs y) hy (he y) (he x)
  exact ⟨⟨r, hr⟩, fun x ↦ ⟨s x, hs x, he x⟩⟩

/-- Evaluation of the residue coefficients with the same normalization
as the lifted constants on the completed open. -/
@[expose] public def residue (hz : (p : B) = 0) :
    (LocallyConstant (PrimeSpectrum B) (ULift.{u+1} (ZMod p))) →+ B :=
  evaluate (id_lifting B) (modScalar hz)

/-- Recovering the value at a prime shows that evaluation is injective. -/
public theorem residue_injective (hz : (p : B) = 0) : Function.Injective (residue hz) := by
  intro f g h
  apply LocallyConstant.ext
  intro x
  obtain ⟨s, hs, hi⟩ := specification (id_lifting B) (modScalar hz) f x
  obtain ⟨t, ht, hj⟩ := specification (id_lifting B) (modScalar hz) g x
  change s * residue hz f = _ at hi
  rw [h] at hi
  exact scalar_unique hz x hs ht hi hj

/-- A locally constant residue section is fixed, on every component. -/
public theorem residue_fixed (hz : (p : B) = 0)
    (f : LocallyConstant (PrimeSpectrum B) (ULift.{u+1} (ZMod p))) :
    (residue hz f) ^ p = residue hz f := by
  nontriviality B
  have : CharP B p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hz
  refine invariant (id_lifting B) (frobenius B p) p (fun _ ↦ rfl) _ ?_ f
  intro z
  change (modScalar hz z) ^ p = modScalar hz z
  rw [← map_pow]
  exact congrArg (modScalar hz) (ULift.ext (ZMod.pow_card z.down))

/-- The full fixed-point kernel, even on disconnected or empty spectra. -/
public theorem range_residue (hz : (p : B) = 0) (b : B) : (∃ f, residue hz f = b) ↔ b ^ p = b := by
  constructor
  · rintro ⟨f, rfl⟩
    exact residue_fixed hz f
  · intro hb
    obtain ⟨f, hf⟩ := represented hz b hb
    exact ⟨f, (specification (id_lifting B) (modScalar hz) f).unique hf
      (id_lifting B).surj (id_lifting B).radical⟩

/-- Evaluation commutes with every map between the residue rings. -/
public theorem residue_map {C : Type u} [CommRing C] (hz : (p : B) = 0)
    (hw : (p : C) = 0) (g : B →+* C) (f : LocallyConstant (PrimeSpectrum B)
      (ULift.{u+1} (ZMod p))) :
    g (residue hz f) = residue hw (LocallyConstant.comap (Sharp.pull g) f) := by
  refine natural (id_lifting B) (id_lifting C) g g (fun _ ↦ rfl) _ _ ?_ f
  rintro ⟨z⟩
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  change g (modScalar hz (n : ULift.{u+1} (ZMod p))) =
    modScalar hw (n : ULift.{u+1} (ZMod p))
  rw [map_intCast, map_intCast, map_intCast]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
