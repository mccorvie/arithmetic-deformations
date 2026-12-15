module

public import Masullo.PartIII.Chapter1.FormalModules.PrimeGenerators
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.Frobenius

/-! Ordinary Hilbert class fields in a fixed algebraically closed field, for ADIII §2.1. -/

namespace Masullo.ADIII

open NumberField IsDedekindDomain

section HilbertLayer

open TauCeti.ClassFieldTheory in
/-- The trivial modulus gives the ordinary Hilbert field, with arithmetic Frobenius. -/
private theorem sec2b_smallGround (F : Type) [Field F] [NumberField F] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L), Nonempty (Ground F L) := by
  refine ⟨hilbertClassField F, inferInstance, inferInstance, inferInstance,
    ⟨⟨inferInstance, isUnramifiedAt_hilbertClassField F, inferInstance,
      hilbertClassArtinEquiv F, ?_⟩⟩⟩
  intro v w hw
  have : w.asIdeal.LiesOver (primeIdeal v).val := hw
  exact isArithFrobAt_hilbertClassArtinEquiv_mk0 (primeIdeal v) w.asIdeal

open InfinitePlace in
/-- A complex place over a real place would pull back to one in the original extension. -/
private theorem sec2b_infinitePlaces {F L K E : Type*} [Field F] [Field L] [Field K] [Field E]
    [Algebra F L] [Algebra K E] (h : IsUnramifiedAtInfinitePlaces F L)
    (f : F ≃+* K) (g : L ≃+* E)
    (hc : (algebraMap K E).comp (f : F →+* K) = (g : L →+* E).comp (algebraMap F L)) :
    IsUnramifiedAtInfinitePlaces K E := by
  refine ⟨fun w ↦ ?_⟩
  have hw := h.isUnramified (w.comap (g : L →+* E))
  rw [isUnramified_iff, ← comap_comp, ← hc, comap_comp, isReal_comap_iff] at hw
  exact isUnramified_iff.mpr (hw.imp_right (IsComplex.of_comap _))

/-- Transport the ordinary Hilbert field data along a commuting square of field isomorphisms. -/
private theorem sec2b_groundCongr {F L K E : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra F L] [Algebra K E] (d : Ground F L) (f : F ≃+* K) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap F L c) = algebraMap K E (f c)) : Nonempty (Ground K E) := by
  have hc : (algebraMap K E).comp (f : F →+* K) = (g : L →+* E).comp (algebraMap F L) :=
    RingHom.ext fun c ↦ (he c).symm
  have := d.abelian
  let C := ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv f)
  refine ⟨⟨IsAbelianGalois.of_equiv_equiv f g hc,
    (RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff f g hc).mp d.unramified,
    sec2b_infinitePlaces d.infinitePlaces f g hc,
    C.symm.trans (d.artin.trans (RingEquiv.algAutCongr f g he)), ?_⟩⟩
  intro v w hw
  obtain ⟨q, rfl⟩ := (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv g)).surjective w
  -- The class of the prime below q maps to that of v.
  let p := q.under (𝓞 F)
  have hv : C.symm (ClassGroup.mk0 (primeIdeal v)) = ClassGroup.mk0 (primeIdeal p) := by
    rw [C.symm_apply_eq, ClassGroup.mulEquiv_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext
      (hw.over.trans (RingEquiv.under_comap_mapRingEquiv_symm f g he q.asIdeal)))
  have hq : IsArithFrobAt (𝓞 F) (d.artin (ClassGroup.mk0 (primeIdeal p))) q.asIdeal :=
    d.arithmetic p q ⟨rfl⟩
  rw [MulEquiv.trans_apply, hv, MulEquiv.trans_apply]
  exact RingEquiv.isArithFrobAt_algAutCongr f g he hq

/-- Paper: Complete §III.1.3.1. Realize an ordinary Hilbert class field of a number field
inside any given algebraically closed overfield. -/
public theorem exists_hilbertLayer (K Ω : Type*) [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] :
    ∃ (E : IntermediateField K Ω) (_ : NumberField E), Nonempty (Ground K E) := by
  -- Tau Ceti constructs the Hilbert field in universe zero.
  have : Small.{0} K := Module.Finite.small ℚ K
  let F := Shrink.{0} K
  let f : F ≃+* K := Shrink.ringEquiv K
  have : NumberField F := NumberField.of_ringEquiv K F f.symm
  obtain ⟨L, _, _, _, ⟨d⟩⟩ := sec2b_smallGround F
  let : Algebra K L := ((algebraMap F L).comp f.symm.toRingHom).toAlgebra
  let i := IsAlgClosed.lift (R := K) (S := L) (M := Ω)
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ i.equivFieldRange.toRingEquiv
  refine ⟨i.fieldRange, inferInstance, sec2b_groundCongr d f i.equivFieldRange.toRingEquiv ?_⟩
  intro c
  rw [← i.equivFieldRange.commutes (f c)]
  exact congrArg i.equivFieldRange (congrArg (algebraMap F L) (f.symm_apply_apply c).symm)

end HilbertLayer

end Masullo.ADIII
