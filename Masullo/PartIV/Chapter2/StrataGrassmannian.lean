module

public import Masullo.PartIV.Chapter2.ElementaryDivisors
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.KrullDimension
import Masullo.PartIV.Chapter2.StrataGrassmannian_Imports

/-! Complete IV.2.4.1, pp. 418–419. Lattices and comparisons on one formal branch.
The base of a finite type model is affine. Its functor of points includes nonreduced tests. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

section DiscExpansionAux

private theorem completeDVR_expansion (K O : Type u) [Field K] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra K O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (z : O) (hz : Irreducible z) :
    ∃ e : O ≃+* PowerSeries (IsLocalRing.ResidueField O), e z = PowerSeries.X ∧
      ∀ x, PowerSeries.constantCoeff (e x) = IsLocalRing.residue O x := by
  let E := IsLocalRing.ResidueField O
  have hm : Ideal.span {z} = IsLocalRing.maximalIdeal O :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer z).1 hz).symm
  obtain ⟨s, hs⟩ := TauCeti.exists_residueFieldSection K O
  obtain ⟨φ, hsur, hC, hX⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete
    s (fun a => ⟨a, hs a⟩) (fun _ : Unit => z) (by rw [Set.range_const, hm])
  have hX' : φ (PowerSeries.X : PowerSeries E) = z := hX ()
  have hinj : Function.Injective φ := by
    intro f g hfg
    apply sub_eq_zero.mp
    by_contra h
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (show (f - g : PowerSeries E) ≠ 0 from h) PowerSeries.irreducible_X
    have hzero : φ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    rw [hu, map_mul, map_pow, hX'] at hzero
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero _ hz.ne_zero) hzero
  let e := (RingEquiv.ofBijective φ ⟨hinj, hsur⟩).symm
  refine ⟨e, e.toEquiv.eq_symm_apply.1 hX'.symm, ?_⟩
  have hresX : IsLocalRing.residue O z = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 (hm ▸ Ideal.mem_span_singleton_self z)
  intro x
  let f := e x
  obtain ⟨q, hq⟩ : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hq' := congrArg (fun p => IsLocalRing.residue O (φ p)) hq
  have hc (a : E) : IsLocalRing.residue O (φ (PowerSeries.C a)) = a := by
    exact (congrArg (IsLocalRing.residue O) (RingHom.congr_fun hC a)).trans (hs a)
  have hf : φ f = x := e.symm_apply_apply x
  simp only [map_sub, map_mul, hf, hc, hX', hresX, zero_mul] at hq'
  exact (sub_eq_zero.mp hq').symm

end DiscExpansionAux

section Disc
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- Paper: Complete IV.2.4.1, p. 418. Expansion at the divisor, including the parameter. -/
theorem divisionDisc_expansion (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
    ∃ e : DivisionDisc G v w (𝓞 F) j ≃+* PowerSeries E,
      e (divisionFactorDisc G v w (𝓞 F) j) = PowerSeries.X ∧
      ∀ x, PowerSeries.constantCoeff (e x) = IsLocalRing.residue _ x := by
  let V := w.adicCompletionIntegers H
  let K := FractionRing V
  let O := DivisionDisc G v w (𝓞 F) j
  let T := LocalDiscInv F H v w (𝓞 F)
  let π : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  let : IsDiscreteValuationRing V :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers H))
  have hπ : Irreducible π := by
    have h := localUniformizer_irreducible (canonicalLocalGround g hw) _
      (canonicalLocalUniformizer_irreducible v)
    rw [canonicalLocalUniformizer_eq, (canonicalLocalGround g hw).intMap_extends] at h
    exact h
  let : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  let q : V →+* T := (algebraMap (LocalDisc F H w (𝓞 F)) T).comp
    ((LocalDisc.fromBase F H w (𝓞 F)).comp PowerSeries.C)
  have hq : IsUnit (q π) := IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w (𝓞 F))
  let k : K →+* O := (algebraMap T O).comp (IsLocalization.Away.lift π hq)
  let : Algebra K O := k.toAlgebra
  have := divisionDisc_isDomain G hw j
  have := divisionDisc_isDiscreteValuationRing G hw j
  have := divisionDisc_isAdicComplete G hw j
  exact completeDVR_expansion K O _ (divisionFactorDisc_irreducible G hw j)

/-- Paper: Complete IV.2.4.1, p. 418. The coefficient maps from the fraction field of
V_w extend the given maps on V_w. They specify both factors of the family tensor product. -/
theorem divisionDisc_family_expansion (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    letI := divisionDisc_isDomain G hw j
    letI := divisionDisc_isDiscreteValuationRing G hw j
    let E := IsLocalRing.ResidueField (DivisionDisc G v w (𝓞 F) j)
    let V := w.adicCompletionIntegers H
    let K := FractionRing V
    let B := LocalCoeffRing F H w R
    let π := LocalCoeffRing.fromInt F H w R (algebraMap (𝓞 H) V
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v)))
    let W := Localization.Away π
    ∃ (i : K →+* E) (l : K →+* W),
      (∀ a : V, i (algebraMap V K a) = IsLocalRing.residue _
        (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a)))) ∧
      (∀ a : V, l (algebraMap V K a) = algebraMap B W (LocalCoeffRing.fromInt F H w R a)) ∧
      letI := i.toAlgebra
      letI := l.toAlgebra
      Module.Finite K E ∧ Algebra.IsSeparable K E ∧
      ∃ e : DivisionDisc G v w R j ≃+* PowerSeries (E ⊗[K] W),
        e (divisionFactorDisc G v w R j) = PowerSeries.X ∧
        ∀ a : B, e (toDivisionDisc G v w R j (PowerSeries.C a)) =
          PowerSeries.C (1 ⊗ₜ[K] algebraMap B W a) := by sorry
end Disc

/-- Paper: Complete IV.2.4.1, p. 418. Affine test points over the specified base. -/
@[expose] def strataPoints {B : Type u} [CommRing B] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of B)) (R : Type u) [CommRing R] [Algebra B R] :=
  {p : Spec (CommRingCat.of R) ⟶ X //
    p ≫ π = Spec.map (CommRingCat.ofHom (algebraMap B R))}

/-- Paper: Complete IV.2.4.1, p. 418. A finite type scheme with a specified description
of its points. Naturality is imposed by the scalar extension equations in each application. -/
structure FiniteModel (B : Type u) [CommRing B]
    (P : ∀ R : Type u, [CommRing R] → [Algebra B R] → Type u) where
  X : Scheme.{u}
  π : X ⟶ Spec (CommRingCat.of B)
  ft : LocallyOfFiniteType π
  qc : QuasiCompact π
  pt (R : Type u) [CommRing R] [Algebra B R] : P R ≃ strataPoints π R

local notation "Lat" R:max r:max => Submodule (PowerSeries R) (Fin r → LaurentSeries R)
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R

section Lattices
variable {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}

/-- Paper: Complete IV.2.4.1, p. 418. Dimension of the b-th image, with signed
subtraction before truncating at zero. -/
@[expose] def smithRank (μ : Fin r → ℤ) (N b : ℕ) : ℕ :=
  ∑ i, ((N : ℤ) - μ i - b).toNat

/-- Paper: Complete IV.2.4.1, p. 418. The sum of the positive root pairings. -/
@[expose] def smithDimension (μ : Fin r → ℤ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (μ i - μ j).toNat

/-- Paper: Complete IV.2.4.1, p. 418. The first differences count the blocks
whose length exceeds b. -/
theorem smithRank_difference (μ : Fin r → ℤ) (N b : ℕ) :
    smithRank μ N b = smithRank μ N (b+1) +
      (Finset.univ.filter fun i => (b : ℤ) < N - μ i).card := by
  unfold smithRank
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

private theorem smithRank_le_of_eq {μ ν : Fin r → ℤ} (hμ : Antitone μ) (hν : Antitone ν)
    (N : ℕ) (a : ∀ i, (μ i).natAbs ≤ N) (b : ∀ i, (ν i).natAbs ≤ N)
    (e : ∀ j ≤ 2*N, smithRank μ N j = smithRank ν N j) (i : Fin r) : μ i ≤ ν i := by
  by_contra! hi
  let k := ((N : ℤ) - μ i).toNat
  have hk : (k : ℤ) = N - μ i := Int.toNat_of_nonneg (by have := a i; omega)
  have hk' : k < 2*N := by have := b i; omega
  have hd := smithRank_difference μ N k
  rw [e _ hk'.le, e _ hk', smithRank_difference ν N k] at hd
  have hs : (Finset.univ.filter fun j => (k : ℤ) < N - μ j) ⊂
      Finset.univ.filter fun j => (k : ℤ) < N - ν j := by
    constructor
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hij : i ≤ j := by
        by_contra! hji
        have := hμ hji.le
        omega
      have := hν hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro h
      have bad := (Finset.mem_filter.mp (h
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩))).2
      omega
  exact (Finset.card_lt_card hs).ne (Nat.add_left_cancel hd).symm

/-- Paper: Complete IV.2.4.1, p. 418. The ranks determine the decreasing type. -/
theorem smithRank_injective {μ ν : Fin r → ℤ} (hμ : Antitone μ) (hν : Antitone ν)
    (N : ℕ) (a : ∀ i, (μ i).natAbs ≤ N) (b : ∀ i, (ν i).natAbs ≤ N)
    (e : ∀ j ≤ 2*N, smithRank μ N j = smithRank ν N j) : μ = ν := by
  funext i
  exact le_antisymm (smithRank_le_of_eq hμ hν N a b e i)
    (smithRank_le_of_eq hν hμ N b a (fun j h => (e j h).symm) i)

/-- Paper: Complete IV.2.4.1, p. 418. The image of the standard lattice under C. -/
@[expose] def seriesLattice (C : Mat (LaurentSeries R) r) : Lat R r :=
  Submodule.span _ (Set.range fun j => fun i => C i j)

/-- Paper: Complete IV.2.4.1, p. 418. Translate a lattice by any integral power of z. -/
@[expose] def shiftLattice (a : ℤ) (L : Lat R r) : Lat R r :=
  Submodule.span _ ((fun x => (HahnSeries.single a 1 : LaurentSeries R) • x) '' (L : Set _))

/-- Paper: Complete IV.2.4.1, p. 418. Image of U modulo V as a coefficient module. -/
@[expose] def latticeImage (U V : Lat R r) :=
  let M := Submodule.span R (V : Set (Fin r → LaurentSeries R))
  (Submodule.span R (U : Set (Fin r → LaurentSeries R))).map M.mkQ

/-- Paper: Complete IV.2.4.1, p. 418. A bounded lattice, with projective finite
quotients on both sides (the direct summand condition in the finite Grassmannian). -/
@[expose] def latticeBound (N : ℕ) (L U : Lat R r) : Prop :=
  shiftLattice N L ≤ U ∧ U ≤ shiftLattice (-(N : ℤ)) L ∧
  Module.Finite R (latticeImage U (shiftLattice N L)) ∧
  Module.Projective R (latticeImage U (shiftLattice N L)) ∧
  Module.Finite R (latticeImage (shiftLattice (-(N : ℤ)) L) U) ∧
  Module.Projective R (latticeImage (shiftLattice (-(N : ℤ)) L) U)

/-- Paper: Complete IV.2.4.1, p. 418. Equation (IV.2.4.1.1) in families.
The image of each power splits in the finite window, also over nonreduced bases. -/
@[expose] def smithStratum (μ : Fin r → ℤ) (N : ℕ) (L U : Lat R r) : Prop :=
  latticeBound N L U ∧ ∀ b ≤ 2*N,
    let I := latticeImage (shiftLattice b U) (shiftLattice N L)
    let W := latticeImage (shiftLattice (-(N : ℤ)) L) (shiftLattice N L)
    (∃ J, I ⊓ J = ⊥ ∧ I ⊔ J = W) ∧
    ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) I p = smithRank μ N b

/-- Paper: Complete IV.2.4.1, p. 418. The geometric double coset, in arbitrary
fixed integral bases, with negative powers allowed. -/
@[expose] def smithCoset (μ : Fin r → ℤ) (C : Mat (LaurentSeries R) r) : Prop :=
  ∃ A B : GL (Fin r) (PowerSeries R),
    let i := algebraMap (PowerSeries R) (LaurentSeries R)
    C = A.val.map i * Matrix.diagonal (fun j => HahnSeries.single (μ j) 1) * B.val.map i

section ColumnLattices

local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

private theorem mem_seriesLattice (C : Mat (LaurentSeries R) r)
    (x : Fin r → LaurentSeries R) :
    x ∈ seriesLattice C ↔ ∃ v : Fin r → PowerSeries R, C *ᵥ (ι₀ ∘ v) = x := by
  rw [seriesLattice, ← Fintype.range_linearCombination, LinearMap.mem_range]
  have he (v : Fin r → PowerSeries R) :
      Fintype.linearCombination (PowerSeries R) (fun j i => C i j) v = C *ᵥ (ι₀ ∘ v) := by
    funext i
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Algebra.smul_def,
      Pi.mul_apply, Pi.algebraMap_apply, Matrix.mulVec, dotProduct, Function.comp_apply, mul_comm]
  simp only [he]

private theorem seriesLattice_mul_left (A C : Mat (LaurentSeries R) r) :
    seriesLattice (A * C) =
      (seriesLattice C).map (A.mulVecLin.restrictScalars (PowerSeries R)) := by
  ext x
  simp only [mem_seriesLattice, ← Matrix.mulVec_mulVec, Submodule.mem_map,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, ⟨v, rfl⟩, hv⟩
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩
    exact ⟨v, hv⟩

private theorem seriesLattice_mul_right (C : Mat (LaurentSeries R) r)
    (B : GL (Fin r) (PowerSeries R)) :
    seriesLattice (C * B.val.map ι₀) = seriesLattice C := by
  ext x
  simp only [mem_seriesLattice, ← Matrix.mulVec_mulVec]
  have he (v : Fin r → PowerSeries R) :
      B.val.map ι₀ *ᵥ (ι₀ ∘ v) = ι₀ ∘ (B.val *ᵥ v) :=
    (funext (RingHom.map_mulVec ι₀ B.val v)).symm
  simp only [he]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨B.inv *ᵥ v, ?_⟩
    rwa [Matrix.mulVec_mulVec, B.val_inv, Matrix.one_mulVec]

private theorem monomial_add (a b : ℤ) :
    (HahnSeries.single a 1 : LaurentSeries R) * HahnSeries.single b 1 =
      HahnSeries.single (a + b) 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

private def monomialDiagonal (a : Fin r → ℤ) : Mat (LaurentSeries R) r :=
  Matrix.diagonal (fun i => HahnSeries.single (a i) 1)

private theorem monomialDiagonal_mul (a b : Fin r → ℤ) :
    monomialDiagonal a * monomialDiagonal b = (monomialDiagonal (a + b) :
      Mat (LaurentSeries R) r) := by
  rw [monomialDiagonal, monomialDiagonal, Matrix.diagonal_mul_diagonal]
  simp only [monomialDiagonal, Pi.add_apply, monomial_add]

private theorem monomialDiagonal_zero :
    monomialDiagonal (0 : Fin r → ℤ) = (1 : Mat (LaurentSeries R) r) := by
  simp only [monomialDiagonal, Pi.zero_apply, HahnSeries.single_zero_one,
    Matrix.diagonal_one]

private def monomialDiagonalGL (μ : Fin r → ℤ) : GL (Fin r) (LaurentSeries R) where
  val := monomialDiagonal μ
  inv := monomialDiagonal (-μ)
  val_inv := by rw [monomialDiagonal_mul, add_neg_cancel, monomialDiagonal_zero]
  inv_val := by rw [monomialDiagonal_mul, neg_add_cancel, monomialDiagonal_zero]

private theorem smithCoset_monomialDiagonal (μ : Fin r → ℤ) :
    smithCoset μ (monomialDiagonal (R := R) μ) := by
  refine ⟨1, 1, ?_⟩
  simp only [Units.val_one, Matrix.map_one, map_zero, map_one, one_mul, mul_one, monomialDiagonal]

private theorem seriesLattice_diagonal_mem (a : Fin r → ℤ) (x : Fin r → LaurentSeries R) :
    x ∈ seriesLattice (monomialDiagonal a) ↔
      ∀ i, ∃ v : PowerSeries R, HahnSeries.single (a i) 1 * ι₀ v = x i := by
  simp only [mem_seriesLattice, monomialDiagonal]
  constructor
  · rintro ⟨v, hv⟩ i
    exact ⟨v i, (Matrix.mulVec_diagonal _ _ i).symm.trans (congrFun hv i)⟩
  · intro h
    choose v hv using h
    exact ⟨v, funext fun i => (Matrix.mulVec_diagonal _ _ i).trans (hv i)⟩

private theorem exists_powerSeries_iff (x : LaurentSeries R) :
    (∃ v : PowerSeries R, ι₀ v = x) ↔ ∀ k < 0, x.coeff k = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ k hk
    exact (PowerSeries.coeff_coe v k).trans (ite_eq_left hk)
  · intro h
    refine ⟨PowerSeries.mk (fun n => x.coeff n), HahnSeries.ext (funext fun k => ?_)⟩
    rw [LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries R → LaurentSeries R) =
      HahnSeries.ofPowerSeries ℤ R from rfl, PowerSeries.coeff_coe]
    split_ifs with hk
    · exact (h k hk).symm
    · rw [PowerSeries.coeff_mk, ← Int.eq_natAbs_of_nonneg (le_of_not_gt hk)]

private theorem shifted_powerSeries_iff_dvd (a : ℤ) (p : PowerSeries R) :
    (∃ v : PowerSeries R, ι₀ v = HahnSeries.single (-a) 1 * ι₀ p) ↔
      PowerSeries.X ^ a.toNat ∣ p := by
  rw [exists_powerSeries_iff, PowerSeries.X_pow_dvd_iff]
  simp only [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  constructor
  · intro h n hn
    have hn' : (n : ℤ) < a := by omega
    specialize h ((n : ℤ) - a) (by omega)
    rw [sub_add_cancel] at h
    exact (LaurentSeries.coeff_coe_powerSeries p n).symm.trans h
  · intro h k hk
    by_cases hka : k + a < 0
    · exact (PowerSeries.coeff_coe p _).trans (ite_eq_left hka)
    · exact (PowerSeries.coeff_coe p _).trans ((ite_eq_right hka).trans (h _ (by omega)))

private theorem seriesLattice_diagonal_coeff (a : Fin r → ℤ) (x : Fin r → LaurentSeries R) :
    x ∈ seriesLattice (monomialDiagonal a) ↔ ∀ i k, k < a i → (x i).coeff k = 0 := by
  rw [seriesLattice_diagonal_mem]
  constructor
  · rintro h i k hk
    obtain ⟨v, hv⟩ := h i
    rw [← hv, HahnSeries.coeff_single_mul, one_mul]
    exact (PowerSeries.coeff_coe v _).trans (ite_eq_left (by omega))
  · intro h i
    have he (k : ℤ) (hk : k < 0) :
        (HahnSeries.single (-a i) 1 * x i).coeff k = 0 := by
      rw [HahnSeries.coeff_single_mul, one_mul]
      exact h i _ (by omega)
    obtain ⟨v, hv⟩ := (exists_powerSeries_iff _).2 he
    refine ⟨v, ?_⟩
    rw [hv, ← mul_assoc, monomial_add, add_neg_cancel, HahnSeries.single_zero_one, one_mul]

private theorem shiftLattice_seriesLattice (d : ℤ) (C : Mat (LaurentSeries R) r) :
    shiftLattice d (seriesLattice C) =
      seriesLattice (monomialDiagonal (fun _ => d) * C) := by
  let f := (monomialDiagonal (R := R) (fun _ : Fin r => d)).mulVecLin.restrictScalars
    (PowerSeries R)
  have he : (fun x : Fin r → LaurentSeries R => (HahnSeries.single d 1 : LaurentSeries R) • x)
      = f := by
    funext x i
    exact (Matrix.mulVec_diagonal (fun _ => (HahnSeries.single d 1 : LaurentSeries R)) x i).symm
  rw [shiftLattice, he, ← Submodule.map_span, Submodule.span_eq, seriesLattice_mul_left]

private theorem monomialDiagonal_const_commute (d : ℤ) (C : Mat (LaurentSeries R) r) :
    monomialDiagonal (fun _ => d) * C = C * monomialDiagonal (fun _ => d) := by
  ext i j
  simp only [monomialDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private theorem strataLaurentScalarTower : IsScalarTower R (PowerSeries R) (LaurentSeries R) := by
  constructor
  intro a p x
  change ((a • p : PowerSeries R) : LaurentSeries R) * x =
    a • ((p : LaurentSeries R) * x)
  simp only [PowerSeries.coe_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

attribute [local instance] strataLaurentScalarTower

private def latticeImage_diagonal_equiv (a b : Fin r → ℤ) :
    latticeImage (R := R) (seriesLattice (monomialDiagonal a)) (seriesLattice (monomialDiagonal b))
      ≃ₗ[R] ((i : Fin r) → Fin ((b i - a i).toNat) → R) := by
  let U := Submodule.span R (seriesLattice (R := R) (monomialDiagonal a) : Set (Fin r → LaurentSeries R))
  let V := Submodule.span R (seriesLattice (R := R) (monomialDiagonal b) : Set (Fin r → LaurentSeries R))
  have hcoeff (c : Fin r → ℤ) (x : Fin r → LaurentSeries R) :
      x ∈ Submodule.span R (seriesLattice (R := R) (monomialDiagonal c) : Set (Fin r → LaurentSeries R)) ↔
        ∀ i k, k < c i → (x i).coeff k = 0 := by
    rw [Submodule.span_coe_eq_restrictScalars]
    exact seriesLattice_diagonal_coeff c x
  let truncation : (Fin r → LaurentSeries R) →ₗ[R] ((i : Fin r) → Fin ((b i - a i).toNat) → R) :=
    LinearMap.pi fun i => LinearMap.pi fun k =>
      (HahnSeries.coeff.linearMap (a i + (k.val : ℤ))).comp (LinearMap.proj i)
  have hV : V ≤ LinearMap.ker truncation := by
    intro x hx
    refine LinearMap.mem_ker.2 (funext fun i => funext fun k => ?_)
    exact (hcoeff b x).1 hx i _ (by have := k.isLt; omega)
  let q := V.liftQ truncation hV
  refine LinearEquiv.ofBijective (q.comp (U.map V.mkQ).subtype) ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).1
    rw [Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ hy0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    apply Subtype.ext
    refine (Submodule.Quotient.mk_eq_zero V).2 ((hcoeff b x).2 ?_)
    intro i k hk
    by_cases hka : k < a i
    · exact (hcoeff a x).1 hx i k hka
    · let j : Fin ((b i - a i).toNat) := ⟨(k - a i).toNat, by omega⟩
      have hj : a i + (j.val : ℤ) = k := by dsimp [j]; omega
      have hz : (x i).coeff (a i + (j.val : ℤ)) = 0 :=
        congrFun (congrFun (LinearMap.mem_ker.1 hy0) i) j
      exact hj ▸ hz
  · intro y
    let x (i : Fin r) : LaurentSeries R :=
      ∑ k : Fin ((b i - a i).toNat), HahnSeries.single (a i + (k.val : ℤ)) (y i k)
    have hx : x ∈ U := (hcoeff a x).2 fun i k hk => by
      dsimp only [x]
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (by omega)
    refine ⟨⟨V.mkQ x, Submodule.mem_map.2 ⟨x, hx, rfl⟩⟩, funext fun i => funext fun k => ?_⟩
    change (x i).coeff (a i + (k.val : ℤ)) = y i k
    dsimp only [x]
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k, HahnSeries.coeff_single_same]
    · intro j _ hj
      exact HahnSeries.coeff_single_of_ne fun h => hj (Fin.ext (by omega))
    · exact fun h => (h (Finset.mem_univ k)).elim

private def latticeImage_equiv_map
    (e : (Fin r → LaurentSeries R) ≃ₗ[PowerSeries R] (Fin r → LaurentSeries R))
    (U V : Lat R r) :
    latticeImage U V ≃ₗ[R] latticeImage (U.map e.toLinearMap) (V.map e.toLinearMap) := by
  let e₀ := e.restrictScalars R
  let U₀ := Submodule.span R (U : Set (Fin r → LaurentSeries R))
  let V₀ := Submodule.span R (V : Set (Fin r → LaurentSeries R))
  let W := Submodule.span R (V.map e.toLinearMap : Set (Fin r → LaurentSeries R))
  have hmap (P : Lat R r) : (Submodule.span R (P : Set (Fin r → LaurentSeries R))).map e₀.toLinearMap =
      Submodule.span R (P.map e.toLinearMap : Set (Fin r → LaurentSeries R)) := by
    rw [Submodule.map_span]
    rfl
  have hV : V₀.map e₀.toLinearMap = W := hmap V
  let q := Submodule.Quotient.equiv V₀ W e₀ hV
  refine (q.submoduleMap (U₀.map V₀.mkQ)).trans (LinearEquiv.ofEq _ _ ?_)
  have hq : q.toLinearMap.comp V₀.mkQ = W.mkQ.comp e₀.toLinearMap :=
    Submodule.mapQ_mkQ _ _ _ (h := Submodule.map_le_iff_le_comap.mp hV.le)
  change (U₀.map V₀.mkQ).map q.toLinearMap =
    (Submodule.span R ((U.map e.toLinearMap : Lat R r) : Set (Fin r → LaurentSeries R))).map W.mkQ
  rw [← Submodule.map_comp, hq, Submodule.map_comp, hmap]

end ColumnLattices

section RankAux

private def smith_coset_rank_equiv (μ : Fin r → ℤ) (N b : ℕ)
    (C : Mat (LaurentSeries R) r) (hc : smithCoset μ C) :
    latticeImage (shiftLattice b (seriesLattice C)) (shiftLattice N (seriesLattice 1))
      ≃ₗ[R] ((i : Fin r) → Fin (((N : ℤ) - μ i - b).toNat) → R) := by
  classical
  let A := hc.choose
  let B := hc.choose_spec.choose
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  have hC : C = A.val.map ι * monomialDiagonal μ * B.val.map ι := hc.choose_spec.choose_spec
  let e := ((Matrix.GeneralLinearGroup.map ι A).toLin.toLinearEquiv).restrictScalars
    (PowerSeries R)
  have he : e.toLinearMap = (A.val.map ι).mulVecLin.restrictScalars (PowerSeries R) := rfl
  let a : Fin r → ℤ := fun i => b + μ i
  let n : Fin r → ℤ := fun _ => N
  have hU : shiftLattice b (seriesLattice C) =
      (seriesLattice (monomialDiagonal a)).map e.toLinearMap := by
    rw [hC, seriesLattice_mul_right, shiftLattice_seriesLattice, ← mul_assoc,
      monomialDiagonal_const_commute, mul_assoc, monomialDiagonal_mul, seriesLattice_mul_left, he]
    rfl
  have hV : shiftLattice N (seriesLattice 1) =
      (seriesLattice (monomialDiagonal n)).map e.toLinearMap := by
    rw [shiftLattice_seriesLattice, mul_one, he, ← seriesLattice_mul_left,
      ← monomialDiagonal_const_commute, ← one_mul ((monomialDiagonal n : Mat (LaurentSeries R) r)),
      one_mul]
    exact (seriesLattice_mul_right (monomialDiagonal n) A).symm
  have hn (i : Fin r) : n i - a i = (N : ℤ) - μ i - b := by dsimp [a, n]; omega
  rw [hU, hV]
  exact (latticeImage_equiv_map e _ _).symm.trans
    ((latticeImage_diagonal_equiv a n).trans (LinearEquiv.piCongrRight fun i =>
      LinearEquiv.funCongrLeft R R (finCongr (congrArg Int.toNat (hn i))).symm))

end RankAux

variable {E : Type u} [Field E]

section StratumAux

private theorem seriesLattice_diagonal_le_iff (a b : Fin r → ℤ) :
    seriesLattice (R := E) (monomialDiagonal a) ≤ seriesLattice (monomialDiagonal b) ↔
      ∀ i, b i ≤ a i := by
  constructor
  · intro h i
    by_contra! hi
    have hx : (fun j => (monomialDiagonal a : Mat (LaurentSeries E) r) j i) ∈
        seriesLattice (monomialDiagonal a) := Submodule.subset_span (Set.mem_range_self i)
    have hz := (seriesLattice_diagonal_coeff _ _).1 (h hx) i (a i) hi
    rw [monomialDiagonal, Matrix.diagonal_apply_eq, HahnSeries.coeff_single_same] at hz
    exact one_ne_zero hz
  · intro h x hx
    exact (seriesLattice_diagonal_coeff _ _).2 fun i k hk =>
      (seriesLattice_diagonal_coeff _ _).1 hx i k (lt_of_lt_of_le hk (h i))

private theorem shiftLattice_standard (d : ℤ) :
    shiftLattice d (seriesLattice (R := R) (1 : Mat (LaurentSeries R) r)) =
      seriesLattice (monomialDiagonal (fun _ => d)) := by
  rw [shiftLattice_seriesLattice, mul_one]

private theorem seriesLattice_diagonal_standard_map (A : GL (Fin r) (PowerSeries R)) (d : ℤ) :
    let M := A.val.map (algebraMap _ (LaurentSeries R))
    (seriesLattice (monomialDiagonal (fun _ => d))).map
      (M.mulVecLin.restrictScalars (PowerSeries R)) = seriesLattice (monomialDiagonal (fun _ => d)) := by
  dsimp only
  rw [← seriesLattice_mul_left, ← monomialDiagonal_const_commute]
  exact seriesLattice_mul_right _ A

private theorem smith_coset_interval (μ : Fin r → ℤ) (N : ℕ)
    (C : Mat (LaurentSeries E) r) (hc : smithCoset μ C) :
    (shiftLattice N (seriesLattice 1) ≤ seriesLattice C ∧
      seriesLattice C ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) ↔
        ∀ i, (μ i).natAbs ≤ N := by
  obtain ⟨A, B, hC⟩ := hc
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let e := ((Matrix.GeneralLinearGroup.map ι A).toLin.toLinearEquiv).restrictScalars (PowerSeries E)
  have he : e.toLinearMap = (A.val.map ι).mulVecLin.restrictScalars (PowerSeries E) := rfl
  have hL (d : ℤ) : (seriesLattice (monomialDiagonal (fun _ => d))).map e.toLinearMap =
      (seriesLattice (R := E) (monomialDiagonal (fun _ => d))) := by
    rw [he, seriesLattice_diagonal_standard_map]
  change C = A.val.map ι * monomialDiagonal μ * B.val.map ι at hC
  rw [hC, seriesLattice_mul_right, seriesLattice_mul_left, shiftLattice_standard,
    shiftLattice_standard, ← he, ← hL (N : ℤ), ← hL (-(N : ℤ)),
    Submodule.map_le_map_iff_of_injective e.injective,
    Submodule.map_le_map_iff_of_injective e.injective, seriesLattice_diagonal_le_iff,
    seriesLattice_diagonal_le_iff]
  constructor
  · rintro ⟨hl, hh⟩ i
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
    exact abs_le.2 ⟨hh i, hl i⟩
  · intro h
    have hh (i) := abs_le.1 (show |μ i| ≤ (N : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h i)
    exact ⟨fun i => (hh i).2, fun i => (hh i).1⟩

private theorem shiftLattice_nat_le (b : ℕ) (U : Lat R r) : shiftLattice b U ≤ U := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have he : (HahnSeries.single (b : ℤ) 1 : LaurentSeries R) =
      algebraMap (PowerSeries R) (LaurentSeries R) (PowerSeries.X ^ b) := by
    rw [map_pow, LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries R → LaurentSeries R) =
      HahnSeries.ofPowerSeries ℤ R from rfl, PowerSeries.coe_X, RatFunc.single_one_eq_pow]
  exact he.symm ▸ (U.smul_mem (PowerSeries.X ^ b) hx)

private theorem smith_coset_rank_data (μ : Fin r → ℤ) (N b : ℕ) (C : Mat (LaurentSeries E) r)
    (hc : smithCoset μ C) :
    let I := latticeImage (shiftLattice b (seriesLattice C)) (shiftLattice N (seriesLattice 1))
    Module.Finite E I ∧ Module.finrank E I = smithRank μ N b := by
  dsimp only
  let e := smith_coset_rank_equiv μ N b C hc
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smithRank]

private theorem latticeImage_finite_congr {U V U' V' : Lat E r}
    (hu : U = U') (hv : V = V') (h : Module.Finite E (latticeImage U' V')) :
    Module.Finite E (latticeImage U V) := by
  subst U' V'
  exact h

private theorem rankAtStalk_field_apply (M : Type u) [AddCommGroup M] [Module E M]
    (p : PrimeSpectrum E) : Module.rankAtStalk (R := E) M p = Module.finrank E M :=
  congrFun Module.rankAtStalk_eq_finrank_of_free p

private theorem smith_stratum_of_coset (μ : Fin r → ℤ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (C : Mat (LaurentSeries E) r) (hc : smithCoset μ C) :
    smithStratum μ N (seriesLattice 1) (seriesLattice C) := by
  obtain ⟨hl, hu⟩ := (smith_coset_interval μ N C hc).2 h
  let U := seriesLattice C
  let L := shiftLattice N (seriesLattice (R := E) (1 : Mat (LaurentSeries E) r))
  let H := shiftLattice (-(N : ℤ)) (seriesLattice (R := E) (1 : Mat (LaurentSeries E) r))
  let W := latticeImage H L
  have hf : Module.Finite E W := by
    refine latticeImage_finite_congr (shiftLattice_standard _) (shiftLattice_standard _) ?_
    let e := latticeImage_diagonal_equiv (R := E) (fun _ : Fin r => -(N : ℤ)) (fun _ => N)
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hfinite : Module.Finite E (latticeImage H U) := by
    let VL := Submodule.span E (L : Set (Fin r → LaurentSeries E))
    let VU := Submodule.span E (U : Set (Fin r → LaurentSeries E))
    let VH := Submodule.span E (H : Set (Fin r → LaurentSeries E))
    have hle : VL ≤ VU := Submodule.span_mono hl
    have he : (VH.map VL.mkQ).map (Submodule.factor hle) = VH.map VU.mkQ := by
      rw [← Submodule.map_comp]
      rfl
    let : Module.Finite E (VH.map VL.mkQ) := hf
    exact (congrArg (fun P : Submodule E _ => Module.Finite E P) he).mp (Module.Finite.map _ _)
  have hfinite' : Module.Finite E (latticeImage U L) := by
    apply latticeImage_finite_congr (V' := L) ?_ rfl (smith_coset_rank_data μ N 0 C hc).1
    rw [Nat.cast_zero, shiftLattice_seriesLattice, show monomialDiagonal (fun _ : Fin r => 0) =
      (1 : Mat (LaurentSeries E) r) from monomialDiagonal_zero, one_mul]
  refine ⟨⟨hl, hu, hfinite', inferInstance, hfinite, inferInstance⟩, ?_⟩
  intro b _
  let I := latticeImage (shiftLattice b U) L
  have hi : I ≤ W :=
    Submodule.map_mono (Submodule.span_mono ((shiftLattice_nat_le b U).trans hu))
  have hmap : (I.comap W.subtype).map W.subtype = I := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hi]
  obtain ⟨J, hJ⟩ := Submodule.exists_isCompl (I.comap W.subtype)
  refine ⟨⟨J.map W.subtype, ?_, ?_⟩, ?_⟩
  · change I ⊓ J.map W.subtype = ⊥
    rw [← hmap, ← Submodule.map_inf _ Subtype.coe_injective, hJ.inf_eq_bot, Submodule.map_bot]
  · change I ⊔ J.map W.subtype = W
    rw [← hmap, ← Submodule.map_sup, hJ.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · intro p
    exact (rankAtStalk_field_apply _ p).trans (smith_coset_rank_data μ N b C hc).2

end StratumAux

section ShtukaBasisAux

private def basisChangeGL {O : Type u} {V : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    (a b : Module.Basis (Fin r) O V) : GL (Fin r) O where
  val := a.toMatrix b
  inv := b.toMatrix a
  val_inv := a.toMatrix_mul_toMatrix_flip b
  inv_val := b.toMatrix_mul_toMatrix_flip a

end ShtukaBasisAux

section IntegralSmith

open Module Submodule

private theorem seriesColumns_basis (C : GL (Fin r) (LaurentSeries E)) :
    ∃ b : Basis (Fin r) (LaurentSeries E) (Fin r → LaurentSeries E),
      (fun j i => C.val i j) = b := by
  refine ⟨(Pi.basisFun (LaurentSeries E) (Fin r)).map C.toLin.toLinearEquiv, ?_⟩
  funext j
  simp only [Basis.map_apply, Pi.basisFun_apply]
  exact (Matrix.mulVec_single_one C.val j).symm

private theorem seriesLattice_basis (C : GL (Fin r) (LaurentSeries E)) :
    ∃ b : Basis (Fin r) (PowerSeries E) (seriesLattice C.val),
      ∀ j, (b j : Fin r → LaurentSeries E) = (fun j i => C.val i j) j := by
  obtain ⟨b, hb⟩ := seriesColumns_basis C
  rw [seriesLattice, hb]
  exact ⟨b.restrictScalars (PowerSeries E), b.restrictScalars_apply _⟩

private def latticeColumns {U : Lat E r} (b : Basis (Fin r) (PowerSeries E) U) :
    Mat (LaurentSeries E) r := fun i j => (b j : Fin r → LaurentSeries E) i

private theorem latticeColumns_mul {U : Lat E r} (a b : Basis (Fin r) (PowerSeries E) U) :
    latticeColumns a * (basisChangeGL a b).val.map
      (algebraMap (PowerSeries E) (LaurentSeries E)) = latticeColumns b := by
  refine Matrix.ext fun i j => ?_
  have h := congrArg (fun x : U => (x : Fin r → LaurentSeries E) i)
    (a.sum_toMatrix_smul_self b j)
  simpa only [Matrix.mul_apply, Matrix.map_apply, latticeColumns, basisChangeGL,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply, mul_comm] using h

-- Apply Smith normal form inside the upper lattice, absorbing units into its basis.
private theorem integralSmithBases {U T : Lat E r} (h : U ≤ T)
    (a : Basis (Fin r) (PowerSeries E) U) (b : Basis (Fin r) (PowerSeries E) T) :
    ∃ (m : Fin r → ℕ) (c : Basis (Fin r) (PowerSeries E) U)
      (d : Basis (Fin r) (PowerSeries E) T), Antitone m ∧
      ∀ i, (c i : Fin r → LaurentSeries E) = (PowerSeries.X : PowerSeries E) ^ m i •
        (d i : Fin r → LaurentSeries E) := by
  let e := comapSubtypeEquivOfLe h
  have hr : finrank (PowerSeries E) (U.comap T.subtype) = finrank (PowerSeries E) T := by
    rw [e.finrank_eq, finrank_eq_card_basis a, finrank_eq_card_basis b]
  obtain ⟨d, t, c, hc⟩ := exists_smith_normal_form_of_rank_eq b hr
  have ht (i : Fin r) : t i ≠ 0 := by
    intro hi
    apply c.ne_zero i
    have h0 : (c i : T) = 0 := by rw [hc, hi, zero_smul]
    exact Subtype.coe_injective h0
  choose n u hu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (ht i) PowerSeries.irreducible_X
  let σ := Tuple.sort n
  let τ := Fin.revPerm.trans σ
  refine ⟨n ∘ τ, (c.map e).reindex τ.symm, (d.unitsSMul u).reindex τ.symm,
    fun i j hij => Tuple.monotone_sort n (Fin.rev_le_rev.mpr hij), fun i => ?_⟩
  simp only [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply, Function.comp_apply]
  have he (x : U.comap T.subtype) :
      (e x : Fin r → LaurentSeries E) = ((x : T) : Fin r → LaurentSeries E) := rfl
  rw [he, hc, hu, Basis.unitsSMul_apply, Units.smul_def, mul_smul,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    smul_comm]

private theorem smith_coset_exists (C : GL (Fin r) (LaurentSeries E)) (N : ℕ)
    (h : seriesLattice C.val ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    ∃ μ : Fin r → ℤ, Antitone μ ∧ smithCoset μ C.val := by
  rw [shiftLattice_standard] at h
  let T := monomialDiagonalGL (R := E) (fun _ : Fin r => -(N : ℤ))
  obtain ⟨a, ha⟩ := seriesLattice_basis C
  obtain ⟨b, hb⟩ := seriesLattice_basis T
  obtain ⟨m, c, d, hm, hc⟩ := integralSmithBases (T := seriesLattice T.val) h a b
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let l : Fin r → ℤ := fun _ => -(N : ℤ)
  let k : Fin r → ℤ := fun i => m i
  have hC : C.val = latticeColumns a := Matrix.ext fun i j => (congrFun (ha j) i).symm
  have hT : latticeColumns b = monomialDiagonal l := Matrix.ext fun i j => congrFun (hb j) i
  have hd : latticeColumns c = latticeColumns d * monomialDiagonal k := by
    refine Matrix.ext fun i j => ?_
    simp only [latticeColumns, hc, Pi.smul_apply, Algebra.smul_def, map_pow,
      monomialDiagonal, Matrix.mul_diagonal, k, RatFunc.single_one_eq_pow]
    rw [LaurentSeries.coe_algebraMap, ← show ((↑) : PowerSeries E → LaurentSeries E) =
      HahnSeries.ofPowerSeries ℤ E from rfl, PowerSeries.coe_X, mul_comm]
  refine ⟨l + k, fun i j hij => add_le_add le_rfl (Int.ofNat_le.mpr (hm hij)),
    basisChangeGL b d, basisChangeGL c a, ?_⟩
  change C.val = (basisChangeGL b d).val.map ι * monomialDiagonal (l + k) *
    (basisChangeGL c a).val.map ι
  refine hC.trans ?_
  rw [← latticeColumns_mul c a, hd, ← latticeColumns_mul b d, hT,
    monomialDiagonal_const_commute (-(N : ℤ)), mul_assoc _ (monomialDiagonal l), monomialDiagonal_mul]

end IntegralSmith

/-- Paper: Complete Proposition IV.2.4.1.1, p. 418. Elementary divisors and the
finite test for the double coset, in both directions. -/
theorem smith_iff (μ : Fin r → ℤ) (hμ : Antitone μ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (C : GL (Fin r) (LaurentSeries E)) :
    smithCoset μ C.val ↔ smithStratum μ N (seriesLattice 1) (seriesLattice C.val) := by
  refine ⟨smith_stratum_of_coset μ N h C.val, ?_⟩
  intro hs
  obtain ⟨ν, hν, hc⟩ := smith_coset_exists C N hs.1.2.1
  have hn := (smith_coset_interval ν N C.val hc).1 ⟨hs.1.1, hs.1.2.1⟩
  have htypes : μ = ν := smithRank_injective hμ hν N h hn fun b hb => by
    let p : PrimeSpectrum E := ⟨⊥, inferInstance⟩
    exact ((hs.2 b hb).2 p).symm.trans
      ((rankAtStalk_field_apply _ p).trans (smith_coset_rank_data ν N b _ hc).2)
  exact htypes.symm ▸ hc

section ShtukaComparison

open Module

variable {O K : Type u} {V W : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
  [AddCommGroup W] [Module O W] [Module K W] [IsScalarTower O K W]
  {U : Submodule O V} {T : Submodule O W} [U.IsFullLattice K] [T.IsFullLattice K]

private theorem extendedBasisChange (a b : Basis (Fin r) O U) :
    (a.extendOfIsFullLattice K).toMatrix (b.extendOfIsFullLattice K) =
      (basisChangeGL a b).val.map (algebraMap O K) := by
  refine Matrix.ext fun i j => ?_
  rw [Basis.toMatrix_apply, Basis.extendOfIsFullLattice_apply,
    Basis.extendOfIsFullLattice_repr_coe]
  rfl

private theorem diagonalInLatticeBases (a a' : Basis (Fin r) O U) (b b' : Basis (Fin r) O T)
    (g : V →ₗ[K] W) (z : Kˣ) (μ : Fin r → ℤ)
    (hg : ∀ i, g (a' i : V) = (z ^ μ i : Kˣ) • (b' i : W)) :
    LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) g =
      (basisChangeGL b b').val.map (algebraMap O K) *
        Matrix.diagonal (fun i => (z ^ μ i : Kˣ).val) *
        (basisChangeGL a' a).val.map (algebraMap O K) := by
  rw [← extendedBasisChange, ← extendedBasisChange,
    ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (a.extendOfIsFullLattice K) (a'.extendOfIsFullLattice K)
      (b.extendOfIsFullLattice K) (b'.extendOfIsFullLattice K) g]
  congr 2
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrix_apply, Basis.extendOfIsFullLattice_apply, hg, Units.smul_def,
    ← Basis.extendOfIsFullLattice_apply K b' j, map_smul, Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases h : i = j
  · subst i
    rw [Finsupp.single_eq_same, Matrix.diagonal_apply_eq]
  · rw [Finsupp.single_eq_of_ne h, Matrix.diagonal_apply_ne _ h]

private theorem mapDiagonalCoset [IsFractionRing O K] (e : O ≃+* PowerSeries E)
    (z : Kˣ) (t : O) (hz : z.val = algebraMap O K t) (ht : e t = PowerSeries.X)
    (μ : Fin r → ℤ) (A B : GL (Fin r) O) :
    let f : K ≃+* LaurentSeries E := IsFractionRing.ringEquivOfRingEquiv e
    smithCoset μ (((A.val.map (algebraMap O K)) *
      Matrix.diagonal (fun i => (z ^ μ i : Kˣ).val) * B.val.map (algebraMap O K)).map f) := by
  let f : K ≃+* LaurentSeries E := IsFractionRing.ringEquivOfRingEquiv e
  let i := algebraMap (PowerSeries E) (LaurentSeries E)
  let G := Matrix.GeneralLinearGroup.map (n := Fin r) e.toRingHom
  have hf (x : O) : f (algebraMap O K x) = i (e x) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e x
  have hG (P : GL (Fin r) O) :
      (P.val.map (algebraMap O K)).map f = (G P).val.map i :=
    Matrix.ext fun j k => hf _
  have hd : (Matrix.diagonal (fun j => (z ^ μ j : Kˣ).val)).map f =
      (monomialDiagonal μ : Mat (LaurentSeries E) r) := by
    rw [Matrix.diagonal_map (map_zero f)]
    apply congrArg Matrix.diagonal
    funext j
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hz, hf, ht, RatFunc.single_zpow]
    exact congrArg (fun x : LaurentSeries E => x ^ μ j) PowerSeries.coe_X
  have hmul (P Q : Mat K r) : (P * Q).map f = P.map f * Q.map f :=
    (RingHom.mapMatrix f.toRingHom).map_mul P Q
  refine ⟨G A, G B, ?_⟩
  dsimp only
  rw [hmul, hmul, hG, hG, hd]
  rfl

end ShtukaComparison

/-- Paper: Complete Proposition IV.2.4.1.1, p. 418. The comparison in the
two given bases, expanded in z, lies in the coset for the Hodge type of IV.2.3.1. -/
theorem smith_shtuka {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
    (X : Shtuka G (𝓞 F) r) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (a : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j+1)) (frobAmbientLattice X hw j))
    (b : Module.Basis (Fin r) (DivisionDisc G v w (𝓞 F) (j+1)) (ambientLattice X v w (j+1))) :
    letI := divisionDisc_isDomain G hw (j+1)
    letI := divisionDisc_isDiscreteValuationRing G hw (j+1)
    letI := puncturedDivisionDiscField G hw (j+1)
    letI := puncturedDivisionDisc_isFractionRing G hw (j+1)
    letI := frobAmbientLattice_isFullLattice X hw j
    letI := ambientLattice_isFullLattice X hw (j+1)
    let O := DivisionDisc G v w (𝓞 F) (j+1)
    let K := PuncturedDivisionDisc G v w (𝓞 F) (j+1)
    let E := IsLocalRing.ResidueField O
    let M := LinearMap.toMatrix (a.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
      (X.edge v w hw j).toLinearMap
    ∃ (e : O ≃+* PowerSeries E) (f : K ≃+* LaurentSeries E),
      e (divisionFactorDisc G v w (𝓞 F) (j+1)) = PowerSeries.X ∧
      (∀ x : O, f (algebraMap O K x) = (e x : LaurentSeries E)) ∧
      smithCoset (hodgeType X hw j) (M.map f) := by
  have := divisionDisc_isDomain G hw (j + 1)
  have := divisionDisc_isDiscreteValuationRing G hw (j + 1)
  let := puncturedDivisionDiscField G hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G hw (j + 1)
  have := frobAmbientLattice_isFullLattice X hw j
  have := ambientLattice_isFullLattice X hw (j + 1)
  let O := DivisionDisc G v w (𝓞 F) (j+1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j+1)
  let t := divisionFactorDisc G v w (𝓞 F) (j+1)
  let z : Kˣ := (IsLocalization.Away.algebraMap_isUnit (S := K) t).unit
  obtain ⟨e, he, _⟩ := divisionDisc_expansion G hw (j+1)
  let f : K ≃+* LaurentSeries (IsLocalRing.ResidueField O) :=
    IsFractionRing.ringEquivOfRingEquiv e
  refine ⟨e, f, he, IsFractionRing.ringEquivOfRingEquiv_algebraMap e, ?_⟩
  obtain ⟨_, a', b', hab⟩ := hodgeType_spec X hw j
  have h := diagonalInLatticeBases (U := frobAmbientLattice X hw j)
    (T := ambientLattice X v w (j+1)) (K := K) a a' b b' (X.edge v w hw j).toLinearMap z
    (hodgeType X hw j) hab
  exact (congrArg (fun P => smithCoset (hodgeType X hw j) (Matrix.map P f)) h).mpr
    (mapDiagonalCoset e z t (IsUnit.unit_spec _) he _ _ _)

/-- Paper: Complete (IV.2.4.1.1), p. 418. Ranks of the powers of z. -/
theorem smith_ranks (μ : Fin r → ℤ) (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (C : Mat (LaurentSeries E) r) (hc : smithCoset μ C) (b : ℕ) :
    let I := latticeImage (shiftLattice b (seriesLattice C)) (shiftLattice N (seriesLattice 1))
    Module.Finite E I ∧ Module.finrank E I = smithRank μ N b := by
  -- The coefficient interval formula holds even outside the bounded window.
  have _ := h
  exact smith_coset_rank_data μ N b C hc

section StabilizerBounds

private theorem smith_difference_lt_jet {μ : Fin r → ℤ} {N m : ℕ}
    (h : ∀ i, (μ i).natAbs ≤ N) (hm : 2*N < m) (i j : Fin r) :
    (μ i - μ j).toNat < m := by
  have hi := (abs_le.mp (show |μ i| ≤ (N : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h i)).2
  have hj := (abs_le.mp (show |μ j| ≤ (N : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h j)).1
  omega

private theorem integralConjugate_det (A : GL (Fin r) (PowerSeries E))
    (P : Mat (PowerSeries E) r) (T D : Mat (LaurentSeries E) r) (hTD : T * D = 1)
    (hmap : P.map (algebraMap _ (LaurentSeries E)) =
      T * (A.val.map (algebraMap _ (LaurentSeries E)) * D)) : P.det = A.val.det := by
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E))
  calc
    ι P.det = (P.map ι).det := ι.map_det P
    _ = (T * (A.val.map ι * D)).det := congrArg Matrix.det hmap
    _ = (T * D).det * (A.val.map ι).det := by
      simp only [Matrix.det_mul]
      ring
    _ = ι A.val.det := by
      rw [hTD, Matrix.det_one, one_mul]
      exact (ι.map_det A.val).symm

end StabilizerBounds

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Stabilizer preimage in the
positive loop group. For m > 2N these linear conditions factor through m-jets. -/
theorem smith_stabilizer (μ : Fin r → ℤ) (N m : ℕ) (h : ∀ i, (μ i).natAbs ≤ N)
    (hm : 2*N < m) (A : GL (Fin r) (PowerSeries E)) :
    let D : Mat (LaurentSeries E) r := Matrix.diagonal (fun i => HahnSeries.single (μ i) 1)
    seriesLattice (A.val.map (algebraMap _ (LaurentSeries E)) * D) = seriesLattice D ↔
      ∀ i j, (PowerSeries.X ^ (μ i - μ j).toNat : PowerSeries E) ∣ A.val i j ∧
        (μ i - μ j).toNat < m := by
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let D : Mat (LaurentSeries E) r := monomialDiagonal μ
  let T : Mat (LaurentSeries E) r := monomialDiagonal (-μ)
  let M := A.val.map ι * D
  have hTD : T * D = 1 := by rw [show T * D = _ from monomialDiagonal_mul _ _,
    neg_add_cancel, monomialDiagonal_zero]
  have hDT : D * T = 1 := by rw [show D * T = _ from monomialDiagonal_mul _ _,
    add_neg_cancel, monomialDiagonal_zero]
  have hTM (i j) : (T * M) i j =
      HahnSeries.single (-(μ i - μ j)) 1 * ι (A.val i j) := by
    simp only [T, M, D, monomialDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.map_apply, Pi.neg_apply]
    rw [mul_comm (ι (A.val i j)), ← mul_assoc, monomial_add, neg_sub, sub_eq_add_neg, add_comm]
  change seriesLattice M = seriesLattice D ↔ _
  have hreduce : seriesLattice M = seriesLattice D ↔ seriesLattice (T * M) = seriesLattice 1 := by
    constructor
    · intro e
      rw [seriesLattice_mul_left, e, ← seriesLattice_mul_left, hTD]
    · intro e
      rw [← one_mul M, ← hDT, mul_assoc, seriesLattice_mul_left D, e,
        ← seriesLattice_mul_left, mul_one]
  rw [hreduce]
  constructor
  · intro e i j
    have hcol : (fun i => (T * M) i j) ∈ seriesLattice (T * M) :=
      Submodule.subset_span (Set.mem_range_self j)
    rw [e, ← monomialDiagonal_zero] at hcol
    obtain ⟨p, hp⟩ := (seriesLattice_diagonal_mem _ _).1 hcol i
    rw [Pi.zero_apply, HahnSeries.single_zero_one, one_mul, hTM] at hp
    exact ⟨(shifted_powerSeries_iff_dvd _ _).1 ⟨p, hp⟩, smith_difference_lt_jet h hm i j⟩
  · intro hs
    choose p hp using fun i j => (shifted_powerSeries_iff_dvd _ _).2 (hs i j).1
    let P : Mat (PowerSeries E) r := p
    have hmap : P.map ι = T * M := Matrix.ext fun i j => (hp i j).trans (hTM i j).symm
    have hdet := integralConjugate_det A P T D hTD hmap
    let B : GL (Fin r) (PowerSeries E) :=
      Matrix.GeneralLinearGroup.mk'' P (by rw [hdet]; exact Matrix.isUnits_det_units A)
    rw [← hmap, ← one_mul (P.map ι)]
    exact seriesLattice_mul_right 1 B

section FrameJets

private def frameJet (m : ℕ) :=
  Matrix.GeneralLinearGroup.map (n := Fin r)
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}))

private theorem frameJet_eq_iff (m : ℕ) (A B : GL (Fin r) (PowerSeries R)) :
    frameJet m A = frameJet m B ↔
      ∀ i j, PowerSeries.X ^ m ∣ A.val i j - B.val i j := by
  rw [← Units.val_inj]
  constructor
  · intro e i j
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg (fun M => M i j) e))
  · intro e
    exact Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (e i j))

private theorem frameJet_coeff_iff (m : ℕ) (A B : GL (Fin r) (PowerSeries R)) :
    frameJet m A = frameJet m B ↔
      ∀ i j k, k < m → PowerSeries.coeff k (A.val i j) = PowerSeries.coeff k (B.val i j) := by
  simp only [frameJet_eq_iff, PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem exists_frameJet_lift (A : ℕ → GL (Fin r) (PowerSeries R))
    (hcompat : ∀ {n m : ℕ}, n ≤ m → frameJet (n+1) (A m) = frameJet (n+1) (A n)) :
    ∃ B : GL (Fin r) (PowerSeries R), ∀ m, frameJet (m+1) B = frameJet (m+1) (A m) := by
  let P : Mat (PowerSeries R) r :=
    fun i j => PowerSeries.mk fun k => PowerSeries.coeff k ((A k).val i j)
  have hP (m i j k) (hk : k < m+1) :
      PowerSeries.coeff k (P i j) = PowerSeries.coeff k ((A m).val i j) :=
    (PowerSeries.coeff_mk _ _).trans
      ((frameJet_coeff_iff _ _ _).1 (hcompat (by omega : k ≤ m)) i j k (Nat.lt_succ_self k)).symm
  let B : GL (Fin r) (PowerSeries R) := Matrix.GeneralLinearGroup.mk'' P (by
    have hconst : P.map PowerSeries.constantCoeff = (A 0).val.map PowerSeries.constantCoeff :=
      Matrix.ext fun i j => by
        simpa only [Matrix.map_apply, PowerSeries.coeff_zero_eq_constantCoeff] using
          hP 0 i j 0 Nat.zero_lt_one
    apply PowerSeries.isUnit_iff_constantCoeff.2
    rw [PowerSeries.constantCoeff.map_det P]
    change (IsUnit (P.map PowerSeries.constantCoeff).det)
    rw [hconst]
    exact (PowerSeries.constantCoeff.map_det (A 0).val) ▸
      PowerSeries.isUnit_iff_constantCoeff.1 (Matrix.isUnits_det_units (A 0)))
  exact ⟨B, fun m => (frameJet_coeff_iff _ _ _).2 (hP m)⟩

end FrameJets

section BoundedLatticeBasis

private theorem seriesLattice_isFullLattice (C : GL (Fin r) (LaurentSeries E)) :
    (seriesLattice C.val).IsFullLattice (LaurentSeries E) := by
  obtain ⟨b, hb⟩ := seriesColumns_basis C
  rw [seriesLattice, hb]
  infer_instance

private theorem boundedLattice_has_columns (N : ℕ) (U : Lat E r)
    (hl : shiftLattice N (seriesLattice 1) ≤ U)
    (hu : U ≤ shiftLattice (-(N : ℤ)) (seriesLattice 1)) :
    ∃ C : GL (Fin r) (LaurentSeries E), seriesLattice C.val = U := by
  rw [shiftLattice_standard] at hl hu
  let A := monomialDiagonalGL (R := E) (fun _ : Fin r => -(N : ℤ))
  have hA := seriesLattice_isFullLattice A
  have := Submodule.IsLattice.finite (LaurentSeries E) (seriesLattice A.val)
  have hu' : U ≤ seriesLattice A.val := hu
  have hfin : Module.Finite (PowerSeries E) U :=
    Module.Finite.of_injective (Submodule.inclusion hu') (Submodule.inclusion_injective hu')
  let B := monomialDiagonalGL (R := E) (fun _ : Fin r => (N : ℤ))
  have hB := seriesLattice_isFullLattice B
  have hl' : seriesLattice B.val ≤ U := hl
  have := Submodule.IsFullLattice.of_le_of_fg (LaurentSeries E) hl' (Module.Finite.iff_fg.1 hfin)
  have := Submodule.IsLattice.free (LaurentSeries E) U
  have hr : Module.finrank (PowerSeries E) U = r :=
    (Submodule.IsFullLattice.finrank_eq (LaurentSeries E) U).trans
      ((Module.finrank_pi _).trans (Fintype.card_fin r))
  let b := Module.finBasisOfFinrankEq (PowerSeries E) U hr
  let b' := b.extendOfIsFullLattice (LaurentSeries E)
  let C := basisChangeGL (Pi.basisFun (LaurentSeries E) (Fin r)) b'
  refine ⟨C, ?_⟩
  have he : (fun j i => C.val i j) = U.subtype ∘ b := by
    funext j i
    simpa only [C, basisChangeGL, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
      Function.comp_apply, Submodule.subtype_apply] using
        congrFun (Module.Basis.extendOfIsFullLattice_apply (LaurentSeries E) b j) i
  rw [seriesLattice, he, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

end BoundedLatticeBasis

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Transitivity, independent
of the lift of the jet. -/
theorem smith_jet_transitive (μ : Fin r → ℤ) (hμ : Antitone μ) (N m : ℕ)
    (h : ∀ i, (μ i).natAbs ≤ N) (hm : 2*N < m)
    (U : Lat E r) (hU : smithStratum μ N (seriesLattice 1) U) :
    ∃ A : GL (Fin r) (PowerSeries E), ∀ B : GL (Fin r) (PowerSeries E),
      (∀ i j, PowerSeries.X ^ m ∣ B.val i j - A.val i j) →
      seriesLattice (B.val.map (algebraMap _ (LaurentSeries E)) *
        Matrix.diagonal (fun i => HahnSeries.single (μ i) 1)) = U := by
  obtain ⟨C, hC⟩ := boundedLattice_has_columns N U hU.1.1 hU.1.2.1
  have hc : smithCoset μ C.val := (smith_iff μ hμ N h C).2 (hC.symm ▸ hU)
  obtain ⟨A, A', hA⟩ := hc
  let ι := algebraMap (PowerSeries E) (LaurentSeries E)
  let D : Mat (LaurentSeries E) r := monomialDiagonal μ
  have hU' : seriesLattice (A.val.map ι * D) = U := by
    change C.val = A.val.map ι * D * A'.val.map ι at hA
    rw [← hC, hA, seriesLattice_mul_right]
  refine ⟨A, fun B hB => ?_⟩
  let P := A⁻¹ * B
  have hj : frameJet m B = frameJet m A := (frameJet_eq_iff _ _ _).2 hB
  have hp : frameJet m P = frameJet m 1 := by
    rw [show P = A⁻¹ * B from rfl, map_mul, map_inv, hj, inv_mul_cancel, map_one]
  have hP : seriesLattice (P.val.map ι * D) = seriesLattice D := by
    apply (smith_stabilizer μ N m h hm P).2
    intro i j
    have hh := (frameJet_eq_iff _ _ _).1 hp i j
    have hb := smith_difference_lt_jet h hm i j
    refine ⟨?_, hb⟩
    have hpow := pow_dvd_pow (PowerSeries.X : PowerSeries E) hb.le
    have he : (PowerSeries.X ^ (μ i - μ j).toNat : PowerSeries E) ∣ (1 : Mat (PowerSeries E) r) i j := by
      by_cases he : i = j
      · subst j
        simp only [sub_self, Int.toNat_zero, pow_zero, one_dvd]
      · rw [Matrix.one_apply_ne he]
        exact dvd_zero _
    rw [← sub_add_cancel (P.val i j) ((1 : Mat (PowerSeries E) r) i j)]
    exact dvd_add (hpow.trans hh) he
  have hmapped : B.val.map ι = A.val.map ι * P.val.map ι := by
    have e : B = A * P := (mul_inv_cancel_left A B).symm
    exact congrArg (fun V : GL (Fin r) (PowerSeries E) => V.val.map ι) e |>.trans
      ((RingHom.mapMatrix ι).map_mul A.val P.val)
  change seriesLattice (B.val.map ι * D) = U
  rw [hmapped, mul_assoc, seriesLattice_mul_left, hP, ← seriesLattice_mul_left, hU']

/-- Paper: Complete IV.2.4.1, p. 419. Extension in the coefficients only. -/
@[expose] def extendLattice (f : R →+* S) (U : Lat R r) : Lat S r :=
  Submodule.span _ ((fun x i => (x i).map f) '' (U : Set (Fin r → LaurentSeries R)))

/-- Paper: Complete IV.2.4.1, p. 418. The finite window in coefficient coordinates. -/
@[expose] def smithWindow (N : ℕ) (U : Lat R r) :
    Submodule R (Fin (2*N) × Fin r → R) :=
  Submodule.span R ((fun x p => (x p.2).coeff ((p.1.val : ℤ) - N)) ''
    (U : Set (Fin r → LaurentSeries R)))

/-- Paper: Complete IV.2.4.1, p. 418. The finite Grassmannian of summands,
allowing all ranks (a finite disjoint union). -/
structure SummandModel (B : Type u) [CommRing B] (ι : Type) [Fintype ι] extends
    FiniteModel B (fun R _ _ => {U : Submodule R (ι → R) // ∃ V, IsCompl U V}) where
  natural {R S : Type u} [CommRing R] [Algebra B R] [CommRing S] [Algebra B S]
    (f : R →ₐ[B] S) (x : {U : Submodule R (ι → R) // ∃ V, IsCompl U V})
    (y : {U : Submodule S (ι → S) // ∃ V, IsCompl U V}) :
    (pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (pt R x).val ↔
      y.val = Submodule.span S ((fun z i => f (z i)) '' (x.val : Set (ι → R)))

/-- Paper: Complete Proposition IV.2.4.1.1, p. 418. Reduced locally closed
stratum in the finite Grassmannian, with its dimension and functor of points. -/
theorem smith_geometry (E : Type u) [Field E] (μ : Fin r → ℤ) (hμ : Antitone μ)
    (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N) :
    ∃ (G : SummandModel E (Fin (2*N) × Fin r))
      (Y : FiniteModel E (fun R _ _ => {U : Lat R r // smithStratum μ N (seriesLattice 1) U}))
      (i : Y.X ⟶ G.X), i ≫ G.π = Y.π ∧ IsImmersion i ∧ AlgebraicGeometry.IsReduced Y.X ∧
      topologicalKrullDim Y.X = smithDimension μ ∧
      (∀ (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
        (f : R →ₐ[E] S) x y,
        (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
          y.val = extendLattice f.toRingHom x.val) ∧
      ∀ (R : Type u) [CommRing R] [Algebra E R] x,
        ∃ y, (G.pt R y).val = (Y.pt R x).val ≫ i ∧ y.val = smithWindow N x.val := by sorry

section DiagonalExamples

private theorem antitone_two_opposite {d : ℤ} (hd : 0 ≤ d) :
    Antitone (![d, -d] : Fin 2 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact le_rfl
    | exact neg_le_self hd
    | exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim

end DiagonalExamples

/-- Paper: Complete IV.2.4.1, p. 419. Joint witness for the rank conditions
and the finite Grassmannian window. The types (1,−1) give positive dimension. -/
theorem smith_window_witness (E : Type u) [Field E] :
    ∃ (μ : Fin 2 → ℤ) (C : GL (Fin 2) (LaurentSeries E)),
      Antitone μ ∧ (∀ i, (μ i).natAbs ≤ 1) ∧ smithDimension μ = 2 ∧
      smithRank μ 1 0 = 2 ∧ smithRank μ 1 1 = 1 ∧ smithCoset μ C.val ∧
      let U := seriesLattice C.val
      smithStratum μ 1 (seriesLattice 1) U ∧ extendLattice (RingHom.id E) U = U ∧
      smithWindow 1 U ≠ ⊥ ∧ smithWindow 1 U ≠ ⊤ := by
  let μ : Fin 2 → ℤ := ![1, -1]
  let C : GL (Fin 2) (LaurentSeries E) := monomialDiagonalGL μ
  let U := seriesLattice C.val
  have hμ : Antitone μ := antitone_two_opposite zero_le_one
  have hb (i : Fin 2) : (μ i).natAbs ≤ 1 := by fin_cases i <;> decide
  have hc : smithCoset μ C.val := smithCoset_monomialDiagonal μ
  have hd : smithDimension μ = 2 := by
    rw [smithDimension, Fin.sum_univ_two]
    rw [show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide,
      show Finset.univ.filter ((1 : Fin 2) < ·) = ∅ by decide]
    decide
  have hid : extendLattice (RingHom.id E) U = U := by
    have he : (fun x : Fin 2 → LaurentSeries E => fun i => (x i).map (RingHom.id E)) = id :=
      funext fun x => funext fun i => HahnSeries.ext rfl
    rw [extendLattice, he, Set.image_id, Submodule.span_eq]
  refine ⟨μ, C, hμ, hb, hd, by decide, by decide, hc,
    smith_stratum_of_coset μ 1 hb C.val hc, hid, ?_, ?_⟩
  · intro hz
    change smithWindow 1 U = ⊥ at hz
    let x : Fin 2 → LaurentSeries E := fun i => C.val i 1
    have hx : x ∈ U := Submodule.subset_span (Set.mem_range_self 1)
    let y : Fin (2*1) × Fin 2 → E := fun p => (x p.2).coeff ((p.1.val : ℤ) - 1)
    have hy : y ∈ smithWindow 1 U := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [hz] at hy
    have h := congrFun ((Submodule.mem_bot E).1 hy) (0, 1)
    have he : y (0, 1) = 1 := by
      change (Matrix.diagonal (fun i => (HahnSeries.single (μ i) 1 : LaurentSeries E)) 1 1).coeff
        (-1) = 1
      rw [Matrix.diagonal_apply_eq]
      exact HahnSeries.coeff_single_same (-1) 1
    exact one_ne_zero (he.symm.trans h)
  · intro hz
    change smithWindow 1 U = ⊤ at hz
    let q : (Fin (2*1) × Fin 2 → E) →ₗ[E] E := LinearMap.proj (0, 0)
    have hker : smithWindow 1 U ≤ LinearMap.ker q := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      change (x 0).coeff ((↑((0 : Fin (2*1)).val) : ℤ) - 1) = 0
      exact (seriesLattice_diagonal_coeff μ x).1 hx 0 _ (by decide)
    have hone : (fun _ => (1 : E)) ∈ smithWindow 1 U := hz.symm ▸ Submodule.mem_top
    exact one_ne_zero (LinearMap.mem_ker.1 (hker hone))

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. All lifts of a frame of
Λ/z^mΛ, viewed as matrices with columns in Λ. -/
@[expose] def frameLifts (m : ℕ) (C : Mat (LaurentSeries R) r) :
    Set (Mat (LaurentSeries R) r) :=
  {D | ∃ A : GL (Fin r) (PowerSeries R),
    (∀ i j, PowerSeries.X ^ m ∣ A.val i j - (1 : Mat (PowerSeries R) r) i j) ∧
    D = C * A.val.map (algebraMap _ (LaurentSeries R))}

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Framed stratum at positive
jet order. A frame lifts over an affine coefficient ring by completeness. -/
@[expose] def smithFrame (μ : Fin r → ℤ) (N m : ℕ)
    (s : Set (Mat (LaurentSeries R) r)) : Prop :=
  ∃ C : GL (Fin r) (LaurentSeries R), smithStratum μ N (seriesLattice 1)
    (seriesLattice C.val) ∧ s = frameLifts m C.val

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. Finite type frame bundles
with their truncations. Each step has r² free coefficients over each affine point. -/
theorem smith_frame_tower (E : Type u) [Field E] (μ : Fin r → ℤ) (hμ : Antitone μ)
    (N : ℕ) (h : ∀ i, (μ i).natAbs ≤ N) :
    ∃ Y : ∀ m : ℕ, FiniteModel E (fun R _ _ =>
        {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+1) s}),
      ∀ m, topologicalKrullDim (Y m).X = ((smithDimension μ + (m+1)*r^2 : ℕ) : WithBot ℕ∞) ∧
      (∀ (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
        (f : R →ₐ[E] S) x y,
        ((Y m).pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ((Y m).pt R x).val ↔
          ∀ C ∈ x.val, C.map (fun a => a.map f) ∈ y.val) ∧
      ∃ p : (Y (m+1)).X ⟶ (Y m).X, p ≫ (Y m).π = (Y (m+1)).π ∧
        ∀ (R : Type u) [CommRing R] [Algebra E R] x,
          (∀ y, ((Y (m+1)).pt R y).val ≫ p = ((Y m).pt R x).val ↔ y.val ⊆ x.val) ∧
          Nonempty ({y : {s : Set (Mat (LaurentSeries R) r) // smithFrame μ N (m+2) s} //
            y.val ⊆ x.val} ≃ Mat R r) := by sorry

section FrameCongruence

local notation "ι₀" => algebraMap (PowerSeries R) (LaurentSeries R)

private theorem mem_frameLifts_self (m : ℕ) (C : Mat (LaurentSeries R) r) :
    C ∈ frameLifts m C := by
  refine ⟨1, fun i j => ?_, ?_⟩
  · rw [Units.val_one, sub_self]
    exact dvd_zero _
  · exact (mul_one C).symm.trans
      (congrArg (C * ·) ((RingHom.mapMatrix ι₀).map_one).symm)

private theorem frameLifts_rebase (m : ℕ) (C : Mat (LaurentSeries R) r)
    (A : GL (Fin r) (PowerSeries R)) :
    frameLifts m (C * A.val.map ι₀) =
      {D | ∃ B : GL (Fin r) (PowerSeries R), frameJet m B = frameJet m A ∧
        D = C * B.val.map ι₀} := by
  ext D
  change (∃ U : GL (Fin r) (PowerSeries R),
    (∀ i j, PowerSeries.X ^ m ∣ U.val i j - (1 : Mat (PowerSeries R) r) i j) ∧
    D = (C * A.val.map ι₀) * U.val.map ι₀) ↔ _
  rw [show (1 : Mat (PowerSeries R) r) = (1 : GL (Fin r) (PowerSeries R)).val from rfl]
  simp only [← frameJet_eq_iff, map_one, Set.mem_ofPred_eq]
  have hmul (B U : GL (Fin r) (PowerSeries R)) :
      (B * U).val.map ι₀ = B.val.map ι₀ * U.val.map ι₀ :=
    (RingHom.mapMatrix ι₀).map_mul B.val U.val
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨A * U, by rw [map_mul, hU, mul_one], by rw [hmul, mul_assoc]⟩
  · rintro ⟨B, hB, rfl⟩
    refine ⟨A⁻¹ * B, by rw [map_mul, map_inv, hB, inv_mul_cancel], ?_⟩
    rw [mul_assoc, ← hmul, mul_inv_cancel_left]

private theorem frame_rebase_injective (C : GL (Fin r) (LaurentSeries R)) :
    Function.Injective (fun A : GL (Fin r) (PowerSeries R) => C.val * A.val.map ι₀) := by
  intro A B e
  have he := congrArg (C.inv * ·) e
  simp only [← mul_assoc, C.inv_val, one_mul] at he
  apply Units.ext
  exact Matrix.ext fun i j => HahnSeries.ofPowerSeries_injective (congrArg (fun M => M i j) he)

end FrameCongruence

/-- Paper: Complete Proposition IV.2.4.1.1, p. 419. A compatible sequence
of frames gives exactly one comparison. -/
theorem smith_frame_limit (μ : Fin r → ℤ) (N : ℕ)
    (s : ℕ → Set (Mat (LaurentSeries R) r)) (hs : ∀ m, smithFrame μ N (m+1) (s m))
    (ht : ∀ m, s (m+1) ⊆ s m) :
    ∃! C : GL (Fin r) (LaurentSeries R), smithStratum μ N (seriesLattice 1)
      (seriesLattice C.val) ∧ ∀ m, s m = frameLifts (m+1) C.val := by
  classical
  let ι := algebraMap (PowerSeries R) (LaurentSeries R)
  choose C hC hframes using hs
  have hsub {n m : ℕ} (h : n ≤ m) : s m ⊆ s n := (antitone_nat_of_succ_le ht) h
  have hmem (m : ℕ) : (C m).val ∈ s m :=
    (hframes m).symm ▸ mem_frameLifts_self (m+1) (C m).val
  have hrep (m : ℕ) : ∃ A : GL (Fin r) (PowerSeries R),
      (C m).val = (C 0).val * A.val.map ι := by
    have h := hsub (Nat.zero_le m) (hmem m)
    rw [hframes] at h
    obtain ⟨A, _, hA⟩ := h
    exact ⟨A, hA⟩
  choose A hA using hrep
  have hs' (m : ℕ) : s m = frameLifts (m+1) ((C 0).val * (A m).val.map ι) :=
    (hframes m).trans (congrArg (frameLifts (m+1)) (hA m))
  have hrelative {m : ℕ} {B : GL (Fin r) (PowerSeries R)} :
      (C 0).val * B.val.map ι ∈ s m ↔ frameJet (m+1) B = frameJet (m+1) (A m) := by
    rw [hs', frameLifts_rebase]
    constructor
    · rintro ⟨P, hP, he⟩
      exact (frame_rebase_injective (C 0) he) ▸ hP
    · exact fun h => ⟨B, h, rfl⟩
  have hcompat {n m : ℕ} (hn : n ≤ m) :
      frameJet (n+1) (A m) = frameJet (n+1) (A n) :=
    hrelative.1 (hsub hn ((hA m) ▸ hmem m))
  obtain ⟨B, hB⟩ := exists_frameJet_lift A hcompat
  let D := C 0 * Matrix.GeneralLinearGroup.map ι B
  have hD : D.val = (C 0).val * B.val.map ι := rfl
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · rw [hD, seriesLattice_mul_right]
    exact hC 0
  · intro m
    rw [hD, hs', frameLifts_rebase, frameLifts_rebase, hB]
  · intro D' hD'
    have hdmem (m : ℕ) : D'.val ∈ s m :=
      (hD'.2 m).symm ▸ mem_frameLifts_self (m+1) D'.val
    have h := hdmem 0
    rw [hframes] at h
    obtain ⟨Q, _, hQ⟩ := h
    have hQB : Q = B := by
      apply Units.ext
      refine Matrix.ext fun i j => PowerSeries.ext fun k => ?_
      exact (frameJet_coeff_iff _ _ _).1
        ((hrelative.1 ((hQ) ▸ hdmem k)).trans (hB k).symm) i j k (Nat.lt_succ_self k)
    exact Units.ext (hQ.trans (hQB ▸ hD.symm))

/-- Paper: Complete IV.2.4.1, p. 419. Rank one, order zero. Even for analytic
coefficient functions on a test space (take R to be their ring), all coefficients
after the constant are arbitrary. There is no analytic convergence test in z. -/
theorem smith_rank_one (a : ℕ → R) :
    IsUnit (PowerSeries.mk a) ↔ IsUnit (a 0) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk]

/-- Paper: Complete IV.2.4.1, p. 419. The diagonal examples have unit determinant
and escape every bound while satisfying the ranks and admitting frames. -/
theorem smith_unbounded (E : Type u) [Field E] (N : ℕ) :
    ∃ (μ : Fin 2 → ℤ) (C : GL (Fin 2) (LaurentSeries E)),
      μ 0 = (N : ℤ) + 1 ∧ μ 1 = -μ 0 ∧ Antitone μ ∧ C.val.det = 1 ∧
      smithCoset μ C.val ∧ smithStratum μ (N+1) (seriesLattice 1) (seriesLattice C.val) ∧
      ¬ latticeBound N (seriesLattice 1) (seriesLattice C.val) ∧
      ∀ m, smithFrame μ (N+1) (m+1) (frameLifts (m+1) C.val) := by
  let d : ℤ := (N : ℤ) + 1
  let μ : Fin 2 → ℤ := ![d, -d]
  let C : GL (Fin 2) (LaurentSeries E) := monomialDiagonalGL μ
  have hμ : Antitone μ := antitone_two_opposite (by dsimp [d]; omega)
  have hb (i : Fin 2) : (μ i).natAbs ≤ N+1 := by
    fin_cases i
    · change d.natAbs ≤ N+1
      dsimp [d]
      omega
    · change (-d).natAbs ≤ N+1
      rw [Int.natAbs_neg]
      dsimp [d]
      omega
  have hc : smithCoset μ C.val := smithCoset_monomialDiagonal μ
  have hs := smith_stratum_of_coset μ (N+1) hb C.val hc
  refine ⟨μ, C, rfl, rfl, hμ, ?_, hc, hs, ?_, fun m => ⟨C, hs, rfl⟩⟩
  · change (monomialDiagonal μ : Mat (LaurentSeries E) 2).det = 1
    rw [monomialDiagonal, Matrix.det_diagonal, Fin.prod_univ_two, monomial_add]
    change HahnSeries.single (d + -d) (1 : E) = 1
    rw [add_neg_cancel, HahnSeries.single_zero_one]
  · intro hf
    have hh := (smith_coset_interval μ N C.val hc).1 ⟨hf.1, hf.2.1⟩ 0
    change d.natAbs ≤ N at hh
    dsimp [d] at hh
    omega

/-- Paper: Complete IV.2.4.1, p. 419. The formal unit with coefficients
c^(n²) over a complete normed extension witnesses the absence of a convergence
condition on a positive-radius annulus. -/
theorem smith_formal_unit (K : Type u) [NormedField K] [CompleteSpace K]
    (c : K) (hc : 1 < ‖c‖) :
    let a := fun n : ℕ => c^(n^2)
    IsUnit (PowerSeries.mk a) ∧ ∀ z : K, z ≠ 0 → ¬ Summable (fun n => a n * z^n) := by
  dsimp only
  refine ⟨(smith_rank_one _).2 (by simp only [pow_zero, zero_pow (by decide : 2 ≠ 0),
    isUnit_one]), ?_⟩
  intro z hz hs
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ ‖c‖ ^ n * ‖z‖ :=
    Filter.Tendsto.eventually_ge_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (norm_pos_iff.mpr hz)) 1
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, ‖c ^ (n ^ 2) * z ^ n‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hs.tendsto_atTop_zero).eventually_lt_const
      (show (0 : ℝ) < 1 by exact zero_lt_one) |>.mono fun n hn => by
        simpa only [sub_zero] using hn
  obtain ⟨n, hn, hn'⟩ := (hlarge.and hsmall).exists
  rw [norm_mul, norm_pow, norm_pow, pow_two n, pow_mul, ← mul_pow] at hn'
  exact (not_lt_of_ge (one_le_pow₀ hn)) hn'

section NormalizeSmithType

-- The last shift already lands in the denominator of the window.
private theorem smith_last_rank {μ : Fin r → ℤ} {N : ℕ} {U : Lat R r}
    (hc : smithStratum μ N (seriesLattice 1) U) (p : PrimeSpectrum R) :
    smithRank μ N (2*N) = 0 := by
  let L := seriesLattice (1 : Mat (LaurentSeries R) r)
  have hu : U ≤ shiftLattice (-(N : ℤ)) L := hc.1.2.1
  have hle : shiftLattice ((2*N : ℕ) : ℤ) U ≤ shiftLattice N L := by
    rw [shiftLattice_standard] at hu ⊢
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    refine (seriesLattice_diagonal_coeff _ _).mpr fun i k hk => ?_
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul]
    exact (seriesLattice_diagonal_coeff _ _).mp (hu hx) i _ (by omega)
  have hbot : latticeImage (shiftLattice ((2*N : ℕ) : ℤ) U) (shiftLattice N L) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact Submodule.span_mono (SetLike.coe_subset_coe.mpr hle) hx
  have e := (hc.2 (2*N) le_rfl).2 p
  rw [hbot, Module.rankAtStalk_eq_zero_of_subsingleton, Pi.zero_apply] at e
  exact e.symm

-- The finite rank test only sees exponents up to N, in arbitrary order.
private theorem smith_normalize (μ : Fin r → ℤ) (N : ℕ) :
    ∃ ν : Fin r → ℤ, Antitone ν ∧ (∀ i, (ν i).natAbs ≤ N) ∧
      (smithRank μ N (2*N) = 0 → ∀ b, smithRank μ N b = smithRank ν N b) := by
  let t (i : Fin r) := max (-(N : ℤ)) (min (N : ℤ) (μ i))
  let σ := Fin.revPerm.trans (Tuple.sort t)
  refine ⟨t ∘ σ, fun i j hij => Tuple.monotone_sort t (Fin.rev_le_rev.mpr hij), ?_, ?_⟩
  · intro i
    dsimp only [Function.comp_apply, t]
    omega
  · intro hz b
    have he := σ.sum_comp (fun i => ((N : ℤ) - t i - b).toNat)
    refine Eq.trans ?_ he.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((N : ℤ) - μ i - ((2*N : ℕ) : ℤ)).toNat ≤ smithRank μ N (2*N) :=
      Finset.single_le_sum (f := fun j => ((N : ℤ) - μ j - ((2*N : ℕ) : ℤ)).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [t]
    omega

private theorem smithStratum_congr_rank {μ ν : Fin r → ℤ} {N : ℕ}
    (he : ∀ _ : PrimeSpectrum R, ∀ b, smithRank μ N b = smithRank ν N b) (U : Lat R r) :
    smithStratum μ N (seriesLattice 1) U ↔ smithStratum ν N (seriesLattice 1) U := by
  constructor
  · exact fun h => ⟨h.1, fun b hb => ⟨(h.2 b hb).1,
      fun p => ((h.2 b hb).2 p).trans (he p b)⟩⟩
  · exact fun h => ⟨h.1, fun b hb => ⟨(h.2 b hb).1,
      fun p => ((h.2 b hb).2 p).trans (he p b).symm⟩⟩

end NormalizeSmithType

section RestrictFrames

variable {K : Type u} [Field K] [Algebra K R] [Algebra K S]

private theorem frameLifts_succ_subset (C : Mat (LaurentSeries R) r) (m : ℕ) :
    frameLifts (m+1) C ⊆ frameLifts m C := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, fun i j => (pow_dvd_pow _ (Nat.le_succ m)).trans (hA i j), rfl⟩

private theorem frame_restriction_limit (f : R →ₐ[K] S)
    (C : GL (Fin r) (LaurentSeries R)) (μ : Fin r → ℤ) (N : ℕ)
    (hμ : Antitone μ) (hN : ∀ i, (μ i).natAbs ≤ N)
    (hc : smithStratum μ N (seriesLattice 1) (seriesLattice C.val)) :
    ∃! D : GL (Fin r) (LaurentSeries S), smithStratum μ N (seriesLattice 1)
      (seriesLattice D.val) ∧ ∀ m : ℕ, ∀ A ∈ frameLifts (m+1) C.val,
        A.map (fun a => a.map f) ∈ frameLifts (m+1) D.val := by
  obtain ⟨Y, hY⟩ := smith_frame_tower K μ hμ N hN
  let x (m : ℕ) : {s // smithFrame μ N (m+1) (R := R) s} :=
    ⟨frameLifts (m+1) C.val, C, hc, rfl⟩
  let g := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hy (m : ℕ) : ∃ y, ((Y m).pt S y).val = g ≫ ((Y m).pt R (x m)).val := by
    have hp : (g ≫ ((Y m).pt R (x m)).val) ≫ (Y m).π =
        Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
      rw [Category.assoc, ((Y m).pt R (x m)).property, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun q : K →+* S => Spec.map (CommRingCat.ofHom q)) f.comp_algebraMap
    exact ⟨_, congrArg Subtype.val (((Y m).pt S).apply_symm_apply ⟨_, hp⟩)⟩
  choose y hy using hy
  have ht (m : ℕ) : (y (m+1)).val ⊆ (y m).val := by
    obtain ⟨p, _, hp⟩ := (hY m).2.2
    apply ((hp S (y m)).1 (y (m+1))).mp
    rw [hy, hy, Category.assoc, ((hp R (x m)).1 (x (m+1))).mpr
      (frameLifts_succ_subset C.val (m+1))]
  obtain ⟨D, ⟨hD, hd⟩, hu⟩ :=
    smith_frame_limit μ N (fun m => (y m).val) (fun m => (y m).property) ht
  refine ⟨D, ⟨hD, ?_⟩, ?_⟩
  · intro m
    rw [← hd]
    exact ((hY m).2.1 R S f (x m) (y m)).mp (hy m)
  · rintro D' ⟨hD', hm⟩
    refine hu D' ⟨hD', fun m => ?_⟩
    let y' : {s // smithFrame μ N (m+1) (R := S) s} :=
      ⟨frameLifts (m+1) D'.val, D', hD', rfl⟩
    have he := ((hY m).2.1 R S f (x m) y').mpr (hm m)
    exact congrArg Subtype.val (((Y m).pt S).injective (Subtype.ext ((hy m).trans he.symm)))

end RestrictFrames

/-- Paper: Complete IV.2.4.1, p. 419. Characterization of the framed limit
in analytic coefficient rings, natural under restriction of coefficients. -/
theorem smith_analytic_coefficients (K : Type u) [NormedField K] [CompleteSpace K]
    (R S : Type u) [NormedCommRing R] [NormedCommRing S] [NormedAlgebra K R]
    [NormedAlgebra K S] [CompleteSpace R] [CompleteSpace S] (f : R →ₐ[K] S)
    (hf : Continuous f) (C : GL (Fin r) (LaurentSeries R))
    (μ : Fin r → ℤ) (N : ℕ) (hc : smithStratum μ N (seriesLattice 1) (seriesLattice C.val)) :
    ∃! D : GL (Fin r) (LaurentSeries S), smithStratum μ N (seriesLattice 1)
      (seriesLattice D.val) ∧ ∀ m : ℕ, ∀ A ∈ frameLifts (m+1) C.val,
        A.map (fun a => a.map f) ∈ frameLifts (m+1) D.val := by
  -- Restriction is algebraic at every finite order, so continuity is unnecessary.
  have _ := hf
  obtain ⟨ν, hν, hn, he⟩ := smith_normalize μ N
  have eqR := smithStratum_congr_rank (fun p => he (smith_last_rank hc p)) (seriesLattice C.val)
  have eqS := smithStratum_congr_rank (fun p => he (smith_last_rank hc
    (PrimeSpectrum.comap f.toRingHom p)))
  simp_rw [eqS]
  exact frame_restriction_limit f C ν N hν hn (eqR.mp hc)

end Lattices

end Masullo.PartIV.Shtukas
