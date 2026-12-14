module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartII.Chapter3.PrimewiseComparison.RegularChart_Imports

/-! Theorem II.3.7.1.2, pp. 202–204. Local regular equations for the source jets.

Use the two parts of the conormal basis criterion separately to keep the equations
in the original ring. Spanning supplies a common denominator by Nakayama. Linear
independence gives smoothness at the prime over a polynomial ring whose variables
map to the chosen equations. Flatness then transports regularity to the fibre.
-/

public section

namespace Masullo.ADIV.PrimeComparison

open MvPolynomial RingTheory.Sequence

universe u

section

private theorem flat_localization_of_smoothAt {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] [Algebra.FinitePresentation R P] (r : Ideal P) [r.IsPrime]
    [Algebra.IsSmoothAt R r] : (algebraMap R (Localization.AtPrime r)).Flat := by
  obtain ⟨g, hg, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R r
  let S := Localization.Away g
  let T := Localization.AtPrime r
  have h : Submonoid.powers g ≤ r.primeCompl := Submonoid.powers_le.mpr hg
  let := IsLocalization.localizationAlgebraOfSubmonoidLe S T _ _ h
  have := IsLocalization.localization_isScalarTower_of_submonoid_le S T _ _ h
  have := IsLocalization.isLocalization_of_submonoid_le S T _ _ h
  have hf : (algebraMap S T).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat T (r.primeCompl.map (algebraMap P S)))
  rw [IsScalarTower.algebraMap_eq R P T, IsScalarTower.algebraMap_eq P S T,
    RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R P S]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) hf

private theorem weaklyRegular_fibre_variables {B T : Type*} [CommRing B] [CommRing T]
    {m : ℕ} (f : MvPolynomial (Fin m) B →+* T) (hf : f.Flat) (a : Ideal B) :
    let J := (a.map C).map f
    IsWeaklyRegular (T ⧸ J) ((List.finRange m).map fun i => Ideal.Quotient.mk J (f (X i))) := by
  intro J
  let e := quotientEquivQuotientMvPolynomial (σ := Fin m) a
  let q := Ideal.quotientMap J f Ideal.le_comap_map
  let φ := q.comp e.toRingEquiv.toRingHom
  have hφ : φ.Flat :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective e.bijective) (RingHom.flat_quotientMap f hf _)
  have hX (i : Fin m) : φ (X i) = Ideal.Quotient.mk J (f (X i)) := by
    have h : e (X i) = Ideal.Quotient.mk (a.map C) (X i) := eval₂Hom_X' ..
    exact congrArg q h
  let := φ.toAlgebra
  have : Module.Flat (MvPolynomial (Fin m) (B ⧸ a)) (T ⧸ J) := hφ
  have hr : IsWeaklyRegular (T ⧸ J) (((List.finRange m).map X).map φ) :=
    (isWeaklyRegular_map_X (R := B ⧸ a) _ (List.nodup_finRange m)).of_flat
  simpa only [List.map_map, Function.comp_def, hX] using hr

end

section

variable {B P : Type*} [CommRing B] [CommRing P] [Algebra B P]

private theorem sourceFibreRegularAt_of_flat_coordinates (r : Ideal P) [r.IsPrime]
    {m : ℕ} (h : Fin m → P)
    (hf : ((algebraMap P (Localization.AtPrime r)).comp
      (aeval (R := B) h).toRingHom).Flat) (a : Ideal B) :
    sourceFibreRegularAt (a.map (algebraMap B P)) r ((List.finRange m).map h) := by
  let l := algebraMap P (Localization.AtPrime r)
  let f := (aeval (R := B) h).toRingHom
  have he : (a.map C).map (l.comp f) = (a.map (algebraMap B P)).map l := by
    rw [Ideal.map_map, RingHom.comp_assoc, Ideal.map_map,
      show f.comp C = algebraMap B P from RingHom.ext (fun b => aeval_C h b)]
  have hr := weaklyRegular_fibre_variables (l.comp f) hf a
  dsimp only at hr
  rw [he] at hr
  unfold sourceFibreRegularAt
  dsimp only
  rw [List.map_map]
  have hX (i : Fin m) : (l.comp f) (X i) = l (h i) := congrArg l (aeval_X h i)
  simp only [hX] at hr
  exact hr

private theorem map_eq_of_common_denominator {I K r : Ideal P} [r.IsPrime] (h : I ≤ K)
    {s : P} (hs : s ∉ r) (hk : ∀ x ∈ K, s * x ∈ I) :
    I.map (algebraMap P (Localization.AtPrime r)) =
      K.map (algebraMap P (Localization.AtPrime r)) := by
  let l := algebraMap P (Localization.AtPrime r)
  have hu : IsUnit (l s) := IsLocalization.map_units _ (⟨s, hs⟩ : r.primeCompl)
  refine le_antisymm (Ideal.map_mono h) (Ideal.map_le_iff_le_comap.mpr ?_)
  intro x hx
  apply ((I.map l).smul_mem_iff_of_isUnit hu).mp
  rw [smul_eq_mul, ← map_mul]
  exact Ideal.mem_map_of_mem l (hk x hx)

end

section

open Crystalline

variable {B P Y : Type u} [CommRing B] [CommRing P] [CommRing Y]
    [Algebra B P] [Algebra.Smooth B P] [Algebra B Y]

/-- Paper: Theorem II.3.7.1.2, p. 202. Choose lifts of a conormal basis for a smooth
quotient over `B ⧸ I`. One element outside `r` clears the relations of the whole
kernel modulo `I`, and the lifts remain weakly regular after reducing the local
ring by any ideal of coefficients. -/
theorem exists_sourceRegularEquations_of_smooth (I : Ideal B)
    [Algebra (B ⧸ I) Y] [IsScalarTower B (B ⧸ I) Y] [Algebra.Smooth (B ⧸ I) Y]
    (ε : P →ₐ[B] Y) (hε : Function.Surjective ε) (r : Ideal P) [r.IsPrime]
    (hr : RingHom.ker ε.toRingHom ≤ r) :
    ∃ (m : ℕ) (h : Fin m → P), (∀ i, h i ∈ RingHom.ker ε.toRingHom) ∧
      (∃ s ∉ r, ∀ x ∈ RingHom.ker ε.toRingHom,
        s * x ∈ I.map (algebraMap B P) ⊔ Ideal.span (Set.range h)) ∧
      ∀ a : Ideal B, sourceFibreRegularAt (a.map (algebraMap B P)) r
        ((List.finRange m).map h) := by
  obtain ⟨m, h, hh, hli, hspan⟩ := exists_basis_residueField_cotangent I ε hε r
  refine ⟨m, h, hh, exists_notMem_mul_mem_of_span_residueField I ε hε r hr h hh hspan, ?_⟩
  let R := MvPolynomial (Fin m) B
  let : Algebra R P := (aeval (R := B) h).toRingHom.toAlgebra
  have : IsScalarTower B R P := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun b => ((aeval (R := B) h).commutes b).symm)
  have : Algebra.FinitePresentation R P :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation B R P
  have : Algebra.IsSmoothAt R r :=
    formallySmooth_localization_of_linearIndependent I ε hε r h hh hli
  have hf := flat_localization_of_smoothAt (R := R) r
  rw [IsScalarTower.algebraMap_eq R P (Localization.AtPrime r)] at hf
  exact sourceFibreRegularAt_of_flat_coordinates r h hf

end

section

variable {B Y V : Type u} [CommRing B] [CommRing Y] [Finite V]

/-- Paper: Theorem II.3.7.1.2, p. 202. A surjective polynomial presentation of a
smooth algebra over `B ⧸ (d)` has local equations for `normalizedSourceJets_flatAt`.
The coefficient formula expresses compatibility with the quotient action. The
constant `C d` appears in the ideal equality and is omitted from the regular list. -/
theorem exists_sourceRegularChart (d : B) {I : Ideal B} (hI : I = Ideal.span {d})
    [Algebra (B ⧸ I) Y] [smooth : Algebra.Smooth (B ⧸ I) Y]
    (ε : MvPolynomial V B →+* Y) (hε : Function.Surjective ε)
    (hC : ∀ b, ε (C b) = algebraMap (B ⧸ I) Y (Ideal.Quotient.mk I b))
    (r : Ideal (MvPolynomial V B)) [r.IsPrime] (hr : RingHom.ker ε ≤ r) :
    let l := algebraMap (MvPolynomial V B) (Localization.AtPrime r)
    ∃ (m : ℕ) (h : Fin m → MvPolynomial V B), (∀ i, h i ∈ RingHom.ker ε) ∧
      (Ideal.span {C d} ⊔ Ideal.span (Set.range h)).map l = (RingHom.ker ε).map l ∧
      sourceFibreRegularAt ((r.comap C).map C) r ((List.finRange m).map h) := by
  let : Algebra B Y := ((algebraMap (B ⧸ I) Y).comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower B (B ⧸ I) Y := IsScalarTower.of_algebraMap_eq' rfl
  let π : MvPolynomial V B →ₐ[B] Y := { ε with commutes' := hC }
  obtain ⟨m, h, hh, ⟨s, hs, hmul⟩, hreg⟩ :=
    exists_sourceRegularEquations_of_smooth I π hε r hr
  refine ⟨m, h, hh, ?_, hreg (r.comap C)⟩
  have hbase : I.map (algebraMap B (MvPolynomial V B)) = Ideal.span {C d} := by
    rw [hI, Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_eq]
  rw [← hbase]
  refine map_eq_of_common_denominator (sup_le (Crystalline.map_le_ker_of_quotient I π) ?_)
    hs hmul
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hh)

end

end Masullo.ADIV.PrimeComparison
