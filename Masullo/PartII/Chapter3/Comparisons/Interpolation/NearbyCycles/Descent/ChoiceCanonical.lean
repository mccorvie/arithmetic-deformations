module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceSpecialize

/-! Complete II.3.8.4.1. Natural integral specialization for the
orbit localizations of relative marked prisms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open TauCeti CategoryTheory PrimeComparison CrystallinePullback
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R}
    {C B : CommAlgCat.{u} T} (Z : RelativeMark p R C) (Y : RelativeMark p R B) (e : T)

local notation:max "O" A:arg => Localization (Completed.orbit p e A)

/-- The orbit taken in the base and the orbit taken after base change agree. -/
public theorem orbit_eq :
    letI := Z.delta
    Completed.orbit p e C = BaseOpen.orbit p (algebraMap T C e) := by
  let := Z.delta
  have h : Function.Semiconj (algebraMap T C) (DeltaRing.frobenius p.val T)
      (DeltaRing.frobenius p.val C) :=
    DeltaRing.map_frobenius (algebraMap T C) (fun t ↦ (Z.delta_base t).symm)
  have he : (fun n : ℕ ↦ algebraMap T C ((DeltaRing.frobenius p.val T)^[n] e)) =
      (fun n : ℕ ↦ (DeltaRing.frobenius p.val C)^[n] (algebraMap T C e)) :=
    funext fun n ↦ h.iterate_right n e
  rw [Completed.orbit, BaseOpen.orbit, he]

/-- The relative localization presents the absolute localization as well. -/
public theorem orbit_localizes :
    letI := Z.delta
    IsLocalization (BaseOpen.orbit p (algebraMap T C e)) (O C) := by
  let := Z.delta
  rw [← orbit_eq Z e]
  infer_instance

/-- The canonical test ring and the Frobenius of its absolute presentation. -/
@[expose] public def canonical : Realization Z e (O C) := by
  let := Z.delta
  have := orbit_localizes Z e
  exact
    { loc := algebraMap C (O C)
      frob := BaseOpen.frobenius p (algebraMap T C e) (O C)
      units := IsLocalization.map_units (O C)
      comm := BaseOpen.frobenius_apply p (algebraMap T C e) (O C) }

private theorem orbit_le (g : C ⟶ B) :
    Completed.orbit p e C ≤ (Completed.orbit p e B).comap g.hom.toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨n, rfl⟩
  exact Submonoid.subset_closure ⟨n, (g.hom.commutes _).symm⟩

/-- The localization map induced by a change of test ring. -/
public def changeRing (g : C ⟶ B) : O C →+* O B :=
  IsLocalization.map (O B) g.hom.toRingHom (orbit_le (p := p) e g)

/-- Its defining equation on integral functions. -/
public theorem changeRing_loc (g : C ⟶ B) (x : C) :
    changeRing (p := p) e g ((canonical Z e).loc x) = (canonical Y e).loc (g.hom x) :=
  IsLocalization.map_eq (orbit_le (p := p) e g) x

/-- Change of marked prism respects the localized Frobenius. -/
public theorem changeRing_comm (g : C ⟶ B) (hg : Respects Z Y g) (x : O C) :
    changeRing (p := p) e g ((canonical Z e).frob x) =
      (canonical Y e).frob (changeRing (p := p) e g x) := by
  have h : (changeRing (p := p) e g).comp (canonical Z e).frob =
      (canonical Y e).frob.comp (changeRing (p := p) e g) := by
    refine IsLocalization.ringHom_ext (S := O C) (Completed.orbit p e C) (RingHom.ext fun y ↦ ?_)
    change changeRing (p := p) e g ((canonical Z e).frob ((canonical Z e).loc y)) =
      (canonical Y e).frob (changeRing (p := p) e g ((canonical Z e).loc y))
    rw [Realization.comm, changeRing_loc Z Y, changeRing_loc Z Y, Realization.comm]
    let := Z.delta
    let := Y.delta
    exact congrArg (canonical Y e).loc (DeltaRing.map_frobenius g.hom hg.1 y)
  exact RingHom.congr_fun h x

/-- The naturality square for integral fixed fibres on arbitrary marked prisms. -/
public theorem canonical_natural (L : RelativeLaurent D e) (g : C ⟶ B) (hg : Respects Z Y g) :
    specialize L (canonical Z e) ≫
      induced (constant (canonical Z e).frob) (constant (canonical Y e).frob)
        ((Functor.const SimplexCategory).map (CommRingCat.ofHom (changeRing (p := p) e g)))
        (constant_comm _ _ _ (changeRing_comm Z Y e g hg)) = specialize L (canonical Y e) :=
  specialize_natural L _ _ g hg _ (changeRing_loc Z Y e g) (changeRing_comm Z Y e g hg)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
