module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Rings

/-! The special fibre and factorization for an arbitrary presentation of a power quotient. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
universe u

section
variable {A T U : Type u} [CommRing A] [CommRing T] [CommRing U]

private theorem identify_quotient (p : A →+* T) (hp : Function.Surjective p)
    (I : Ideal A) (hk : RingHom.ker p = I) (f : A →+* U)
    (e : (A ⧸ I) ≃+* U) (he : ∀ x, e (Ideal.Quotient.mk _ x) = f x) :
    ∃ d : T ≃+* U, d.toRingHom.comp p = f := by
  refine ⟨((RingHom.quotientKerEquivOfSurjective hp).symm.trans
    (Ideal.quotEquivOfEq hk)).trans e, RingHom.ext fun x => ?_⟩
  exact (congrArg (fun z => e (Ideal.quotEquivOfEq hk z))
    (RingHom.quotientKerEquivOfSurjective_symm_apply hp x)).trans (he x)

private theorem factor_quotient (p : A →+* T) (hp : Function.Surjective p)
    (f : A →+* U) (hk : RingHom.ker p ≤ RingHom.ker f) :
    ∃ q : T →+* U, ∀ x, q (p x) = f x := by
  let g := Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (hk hx))
  let e := RingHom.quotientKerEquivOfSurjective hp
  exact ⟨g.comp e.symm.toRingHom, fun x =>
    congrArg g (RingHom.quotientKerEquivOfSurjective_symm_apply hp x)⟩
end

variable (B : CrystalSpace.{u})

/-- At the first power, the completed comparison gives the specified identification. -/
theorem first_fibre (hc : B.prism.IsICrystalline) (C : DiagonalChart B.toBase) (a : ℕ)
    {T : Type u} [CommRing T] (p : C.completedEnvelope a B.normalization →+* T)
    (hp : Function.Surjective p) (hk : RingHom.ker p = B.prism.I.map (algebraMap B.ring _)) :
    ∃ d : T ≃+* C.completedPD a, d.toRingHom.comp p = C.completedReduction a B.normalization := by
  obtain ⟨e,he⟩ := C.completedReduction_quotient B.normalization a hc
  exact identify_quotient p hp _ hk _ e he

/-- The m-th power quotient maps to all the finite chart sections at m. -/
theorem factor_sections (i : PrecisionIndex B.toBase) {T : Type u} [CommRing T]
    (p : i.1.1.completedEnvelope i.1.2.len B.normalization →+* T) (hp : Function.Surjective p)
    (hk : RingHom.ker p = (B.prism.I.map (algebraMap B.ring _)) ^ i.2.1.val) :
    ∃ q : T →+* (⟨i, ⊤⟩ : PrismaticOpen B.normalization B.toBase).sections,
      ∀ x, q (p x) = (Scheme.ΓSpecIso _).inv
        (i.1.1.project i.1.2.len B.normalization i.2.1 i.2.2 x) := by
  obtain ⟨q,hq⟩ := factor_quotient p hp (proj B i) (hk.le.trans
    (i.1.1.precisionProjection_kills B.normalization i.1.2.len i.2.1 i.2.2))
  let e := (Scheme.ΓSpecIso ((coeff B).obj i)).inv.hom
  exact ⟨e.comp q, fun x => congrArg e (hq x)⟩

end Masullo.ADIV.AdicComparison
