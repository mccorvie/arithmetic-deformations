module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed
import TauCeti.RingTheory.Prismatic.Rigidity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ConstantKernel

/-!
# The affine comparison for a characteristic-p target residue ring

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17494–17521).

If p belongs to the target prism ideal, rigidity identifies the ideal
with (p). In this case the Laurent complexes invert p and the generic
fibre is empty. The two vanishing results hold for every exponent.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open AlgebraicGeometry CategoryTheory Limits Pretriangulated CochainComplex DerivedCategory
open TauCeti FiniteFixed
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
universe u

section Empty

private theorem empty_away {S W : Type u} [CommRing S] [CommRing W] (f : S →+* W)
    (p : ℕ) (h : (p : S) = 0) :
    IsEmpty (Spec (CommRingCat.of (Localization.Away (p : W)))) := by
  let Z := Localization.Away (p : W)
  let g := algebraMap W Z
  have hu : IsUnit (g (p : W)) := IsLocalization.Away.algebraMap_isUnit _
  have hW : (p : W) = 0 := (map_natCast f p).symm.trans ((congrArg f h).trans (map_zero _))
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
  have hZ : g (p : W) = 0 := (congrArg g hW).trans (map_zero g)
  rw [hZ, zero_mul] at hz
  apply Stacks.ArtinSchreier.isEmpty_of_zero_eq_one
  let a := (Scheme.ΓSpecIso (CommRingCat.of Z)).inv.hom
  exact (map_zero a).symm.trans ((congrArg a hz).trans (map_one a))

/-- Finite constant coefficients have zero derived sections on the empty scheme. -/
theorem sections_zero (η : Scheme.{u}) (hη : IsEmpty η) (m : ℕ) :
    IsZero (EtaleCoefficients.value η m) := by
  let F := EtaleCoefficients.coefficients η m
  apply (EtaleCoefficients.derivedSections η).map_isZero (X := F)
  rw [IsZero.iff_id_eq_zero]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun j => ?_))
  have he : IsEmpty j.unop.left := ⟨fun x => hη.elim (j.unop.hom x)⟩
  have h := Stacks.ArtinSchreier.mem_smallEtaleTopology_of_isEmpty η j.unop he ⊥
  exact (F.isTerminalOfBotCover j.unop h).hom_ext _ _

end Empty

section Units

private theorem nsmul_bijective {S : Type u} [CommRing S] {m : ℕ} (h : IsUnit (m : S)) :
    Function.Bijective fun x : S => m • x := by
  simp only [nsmul_eq_mul]
  refine ⟨fun x y e => h.mul_left_cancel e, fun x => ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  exact ⟨y * x, by dsimp only; rw [← mul_assoc, hy, one_mul]⟩

/-- An objectwise unit acts invertibly on the alternating cochain complex. -/
theorem nsmul_alternating (X : CosimplicialObject CommRingCat.{u}) (m : ℕ)
    (h : ∀ i, IsUnit (m : X.obj i)) :
    let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
    let K := (AlgebraicTopology.alternatingCofaceMapComplex _).obj (X ⋙ U)
    IsIso (m • 𝟙 (K.extend ComplexShape.embeddingUpNat)) := by
  intro U K
  have ht (n : ℕ) : IsIso ((m • 𝟙 K).f n) := by
    rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (nsmul_bijective (h ⦋n⦌))
  have := HomologicalComplex.Hom.isIso_of_components (m • 𝟙 K)
  let E := ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u}
  have he : IsIso (E.map (m • 𝟙 K)) := inferInstance
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at he
  exact he

/-- Scalar reduction vanishes after lifting if the scalar acts invertibly. -/
theorem lifted_reduction_zero (K : CochainComplex AddCommGrpCat.{u} ℤ)
    (m : ℕ) (hm : IsIso (m • 𝟙 K)) :
    IsZero (FiniteFixed.lift.{u}.obj ((reduction m).obj K)) := by
  let U := AddCommGrpCat.uliftFunctor.{u+1,u}
  let t := (U.mapHomologicalComplex (.up ℤ)).map (m • 𝟙 K)
  have hz : IsZero (Q.obj (mappingCone t)) :=
    Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished t)
      (show IsIso (Q.map t) by dsimp [t]; infer_instance)
  exact hz.of_iso (Q.mapIso (mappingCone.mapHomologicalComplexIso (m • 𝟙 K) U))

end Units

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local instance crystallineTargetPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: ADIV Theorem 5.5.1, p. 32. For a target with characteristic-p
residue ring, the actual generic fibre in the affine formula is empty. -/
theorem genericFibre_empty_of_prime_mem (T : PerfectTarget p N B') (R : Type u)
    [CommRing R] [Algebra (A ⧸ G.I) R] (hp : (p.val : B') ∈ @Prism.ideal p.val _ B' _ T.delta T.prism) :
    IsEmpty (EtaleCoefficients.genericFibre T R) := by
  let := T.delta
  let C₁ := B' ⧸ T.prism.ideal
  let C₀ := CompletedBase G p ⧸ Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
  let Y : CommAlgCat.{u} C₀ := @adamsPullback A _ G R _ _ p
  let : Algebra C₀ C₁ := T.residue.toAlgebra
  let base := TensorProduct C₀ C₁ Y
  let W := AdicCompletion (Ideal.span {(p.val : base)}) base
  have h : (p.val : C₁) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk T.prism.ideal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  exact empty_away ((algebraMap base W).comp (algebraMap C₁ base)) p.val h

/-- By rigidity (p) is the entire target ideal as soon as p lies
in it. Thus p itself becomes a unit in every Laurent ring. -/
theorem laurent_prime_unit
    (hp : (p.val : B') ∈ @Prism.ideal p.val _ B' _ T.delta T.prism) (a : SimplexCategory) :
    IsUnit (p.val : L.laurent.obj a) := by
  let := T.delta
  have he : Ideal.span {(p.val : B')} = T.prism.ideal :=
    DeltaRing.eq_of_le_of_natCast_mem_sup_map_frobenius
      (by rw [Ideal.span_singleton_le_iff_mem]; exact hp) T.prism.ideal_le_jacobson
      T.prism.natCast_mem_jacobson (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hd : (p.val : B') ∣ T.e := by
    rw [← Ideal.mem_span_singleton, he, T.generated]
    exact Ideal.mem_span_singleton_self _
  let d := algebraMap B' (L.charts.obj a) T.e
  have hu : IsUnit (L.loc a d) := by
    rw [← L.awayToLaurent_apply]
    exact (IsLocalization.Away.algebraMap_isUnit d).map _
  have h := map_dvd ((L.loc a).comp (algebraMap B' (L.charts.obj a))) hd
  rw [map_natCast] at h
  exact isUnit_of_dvd_unit h hu

/-- Vanishing comparison from emptiness on the étale side and
invertibility of p in each Laurent ring. -/
def etaleIsoOfEmptyAndUnits (hη : IsEmpty (EtaleCoefficients.genericFibre T R))
    (hu : ∀ a, IsUnit (p.val : L.laurent.obj a)) (r : ℕ) :
    EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r) ≅
      FiniteFixed.lift.{u}.obj (L.fixedPoints r) := by
  apply (sections_zero _ hη _).iso
  have he := nsmul_alternating L.laurent (p.val ^ r) (fun a => by
    rw [Nat.cast_pow]
    exact (hu a).pow r)
  have hz := lifted_reduction_zero L.laurentCochains (p.val ^ r) he
  obtain ⟨i, j, ht⟩ := L.liftedFixedPoints_isFibre r
  exact Triangle.isZero₁_of_isIso₂ _ ht (hz.isIso hz _)

/-- The full generic-fibre comparison for such targets at every exponent.
Both objects are zero, even without the Čech–Alexander condition. -/
def etaleIsoOfPrimeMem (hp : (p.val : B') ∈ @Prism.ideal p.val _ B' _ T.delta T.prism) (r : ℕ) :
    EtaleCoefficients.value (EtaleCoefficients.genericFibre T R) (p.val ^ r) ≅
      FiniteFixed.lift.{u}.obj (L.fixedPoints r) :=
  L.etaleIsoOfEmptyAndUnits (genericFibre_empty_of_prime_mem T R hp) (L.laurent_prime_unit hp) r

end Masullo.ADIV.PrimeComparison.LaurentChart
