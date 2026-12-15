module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalTangent
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.ChartClasses.Normalization

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2938–2947, 3005–3060).
Complete, Theorem I.3.1.3.1, pp. 76–77 (1:eq:normal-algebra, lines 5638–5645,
1:eq:hab-cone and 1:eq:tangent-quotient, lines 5703–5752).

The cochains here are the actual fractional rings modulo the cyclotomic
parameter. We transport only normalized cocycles through the tangent
isomorphism, and take their classes in the full alternating complex.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open CategoryTheory AlgebraicTopology
open _root_.Masullo.ADII.Affine
open TangentNerve (labelTangent functionCycles functionBoundaries)
open scoped Simplicial TensorProduct

attribute [local instance] rootPrime
attribute [local instance high] Ring.toIntAlgebra

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj) (m : ℕ) [NeZero m]

local notation "S" => _root_.Polynomial ℤ
local notation "F" => FractionRing S
local notation "V" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "t" => (algebraMap S V (cycl m))
local notation "s" => (algebraMap S F (cycl m))
local notation "L" => (CyclotomicField m ℚ)
local notation "K" => (L ⊗[ℤ] A.obj)
local notation "D" => (chart V A W s)
local notation "J[" n "]" => (Ideal.span {algebraMap V (PolynomialNerve.ring D n) t})
local notation "R[" n "]" => (PolynomialNerve.ring D n ⧸ J[n])
local notation "red[" n "]" => (Ideal.Quotient.mk J[n])
local notation "T" => (labelTangent L A W)
local notation "Z[" n "]" => (functionCycles T (n))
local notation "B[" n "]" => (functionBoundaries T (n))

variable {n : ℕ}

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 76–77. The reduced
fractional chart with the original block substitutions, as a cosimplicial
module over the constant smooth algebra. -/
@[expose] def reducedDiagram : CosimplicialObject (ModuleCat.{0} K) where
  obj a := letI := (stageBase A W m a.len).toAlgebra
           ModuleCat.of K R[a.len]
  map {a b} f := by
    letI := (stageBase A W m a.len).toAlgebra
    letI := (stageBase A W m b.len).toAlgebra
    exact ModuleCat.ofHom (reducedAlgSubst A W m f.toOrderHom).toLinearMap
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := J[a.len]) x
    refine (reducedAlgSubst_mk A W m (SimplexCategory.Hom.toOrderHom (𝟙 a)) y).trans ?_
    exact congrArg red[a.len] (ConcreteCategory.congr_hom ((D).modules.map_id a) y)
  map_comp {a b c} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := J[a.len]) x
    refine (reducedAlgSubst_mk A W m (f ≫ g).toOrderHom y).trans ?_
    refine (congrArg red[c.len] (ConcreteCategory.congr_hom ((D).modules.map_comp f g) y)).trans ?_
    change red[c.len] ((D).subst g.toOrderHom ((D).subst f.toOrderHom y)) =
      reducedAlgSubst A W m g.toOrderHom (reducedAlgSubst A W m f.toOrderHom (red[a.len] y))
    rw [reducedAlgSubst_mk, reducedAlgSubst_mk]

local notation "C" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat K))
  (reducedDiagram A W m))
local notation "H[" n "]" => (HomologicalComplex.homology C (n) : ModuleCat K)

section Differential

private theorem alt_apply {k : Type} [CommRing k] (X : CosimplicialObject (ModuleCat.{0} k))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex (ModuleCat k)).obj X).d n (n+1)).hom x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (X.δ i).hom x := by
  rw [show ((alternatingCofaceMapComplex (ModuleCat k)).obj X).d n (n+1) =
    AlternatingCofaceMapComplex.objD X n from
      CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n]
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem map_alternating {U k Y : Type} [CommRing U] [CommRing k] [CommRing Y]
    [Algebra k Y] (e : U ≃+* Y) {d : ℕ} (x : Fin d → U) (y : Fin d → Y)
    (h : ∀ i, e (x i) = y i) :
    e (∑ i, (-1 : ℤ) ^ i.val • x i) = ∑ i, (-1 : k) ^ i.val • y i := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, h, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The actual cochain differential, without any normalization condition. -/
theorem reducedDiagram_d (z : R[n]) :
    (C).d n (n+1) z = reducedCoboundary A W m n z := by
  refine (alt_apply (reducedDiagram A W m) n z).trans ?_
  apply (stageTangentEquiv A W m (n+1)).injective
  rw [stageTangentEquiv_coboundary]
  simp only [TangentNerve.coboundary, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply]
  exact map_alternating (k := K) (stageTangentEquiv A W m (n+1))
    (fun i : Fin (n+2) => ((reducedDiagram A W m).δ i).hom z)
    (fun i => TangentNerve.reindex T i.succAbove (stageTangentEquiv A W m n z))
    (fun i => (congrArg (stageTangentEquiv A W m (n+1))
      (reducedAlgSubst_apply A W m i.succAbove z)).trans
        (stageTangentEquiv_reducedSubst A W m i.succAbove z))

/-- The Dold–Kan normalization condition tests the quotient substitutions
that duplicate adjacent vertices. -/
theorem reducedDiagram_normalized (z : R[n]) :
    Coface.Normalized (reducedDiagram A W m) n z ↔ ReducedNormalized A W m n z := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    apply forall_congr'
    intro i
    exact iff_of_eq (congrArg (· = 0) (reducedAlgSubst_apply A W m i.predAbove z))

/-- Taking the residue of the integral alternating sum is the differential
of the reduced chart. This also tracks the zeroth coface. -/
theorem reducedDiagram_d_mk (z : (D).ring n) :
    (C).d n (n+1) (red[n] z) =
      red[n+1] (((alternatingCofaceMapComplex (ModuleCat V)).obj (D).modules).d n (n+1) z) := by
  refine (alt_apply (reducedDiagram A W m) n (red[n] z)).trans ?_
  refine Eq.trans ?_ (congrArg red[n+1] (alt_apply (D).modules n z)).symm
  let u (i : Fin (n+2)) : (D).ring (n+1) := (D).subst i.succAbove z
  refine Eq.trans ?_ (map_sum red[n+1] (fun i => (-1 : ℤ) ^ i.val • u i) Finset.univ).symm
  apply Finset.sum_congr rfl
  intro i _
  exact (congrArg ((-1 : ℤ) ^ i.val • ·) (reducedAlgSubst_mk A W m i.succAbove z)).trans
    (map_zsmul red[n+1] _ _).symm

end Differential

/-- The class of an arbitrary cocycle in the alternating complex of the chart. -/
def reducedClass (z : R[n]) (hz : reducedCoboundary A W m n z = 0) : H[n] :=
  Coface.cls C n z ((reducedDiagram_d A W m z).trans hz)

/-- The class maps to the residue of the given polynomial in the cokernel. -/
theorem ι_reducedClass (z : R[n]) (hz : reducedCoboundary A W m n z = 0) :
    (C).homologyι n (reducedClass A W m z hz) = (C).pOpcycles n z :=
  Coface.ι_cls C z ((reducedDiagram_d A W m z).trans hz)

/-- Degree zero has no incoming boundaries. -/
theorem reducedClass_zero_iff (z : R[0]) (hz : reducedCoboundary A W m 0 z = 0) :
    reducedClass A W m z hz = 0 ↔ z = 0 :=
  Coface.cls_zero_iff C z ((reducedDiagram_d A W m z).trans hz)

/-- The boundary criterion uses arbitrary primitives in the quotient ring. -/
theorem reducedClass_succ_iff (z : R[n+1]) (hz : reducedCoboundary A W m (n+1) z = 0) :
    reducedClass A W m z hz = 0 ↔ ∃ x : R[n], reducedCoboundary A W m n x = z := by
  refine (Coface.cls_succ_iff C z ((reducedDiagram_d A W m z).trans hz)).trans ?_
  exact exists_congr fun x => iff_of_eq (congrArg (· = z) (reducedDiagram_d A W m x))

/-- Every class has a normalized representative in the reduced chart. -/
theorem reducedClass_surjective (n : ℕ) (y : H[n]) :
    ∃ (z : R[n]) (hz : reducedCoboundary A W m n z = 0),
      ReducedNormalized A W m n z ∧ reducedClass A W m z hz = y := by
  obtain ⟨z, hz, hn, he⟩ := Coface.exists_normalized (reducedDiagram A W m) n y
  exact ⟨z, (reducedDiagram_d A W m z).symm.trans hz,
    (reducedDiagram_normalized A W m z).mp hn, he⟩

/-- A normalized cocycle is zero in full cohomology exactly when it is
the coboundary of a normalized cochain. -/
theorem reducedClass_normalized_iff (z : R[n+1]) (hz : reducedCoboundary A W m (n+1) z = 0)
    (hn : ReducedNormalized A W m (n+1) z) :
    reducedClass A W m z hz = 0 ↔
      ∃ x : R[n], ReducedNormalized A W m n x ∧ reducedCoboundary A W m n x = z := by
  rw [reducedClass_succ_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw, he⟩ := Coface.normalized_primitive (reducedDiagram A W m) z
      ((reducedDiagram_normalized A W m z).mpr hn) x ((reducedDiagram_d A W m x).trans hx)
    exact ⟨w, (reducedDiagram_normalized A W m w).mp hw,
      (reducedDiagram_d A W m w).symm.trans he⟩
  · exact fun ⟨x, _, hx⟩ => ⟨x, hx⟩

section Linear

private def classes {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (Y : CochainComplex (ModuleCat.{0} k) ℕ) (n : ℕ) (f : M →ₗ[k] Y.X n)
    (hf : ∀ x, Y.d n (n+1) (f x) = 0) : M →ₗ[k] Y.homology n where
  toFun x := Coface.cls Y n (f x) (hf x)
  map_add' x y := by
    apply (ModuleCat.mono_iff_injective (Y.homologyι n)).mp inferInstance
    rw [Coface.ι_cls, map_add (Y.homologyι n).hom, Coface.ι_cls, Coface.ι_cls, map_add, map_add]
  map_smul' r x := by
    apply (ModuleCat.mono_iff_injective (Y.homologyι n)).mp inferInstance
    rw [RingHom.id_apply, Coface.ι_cls, map_smul (Y.homologyι n).hom, Coface.ι_cls,
      map_smul, map_smul (Y.pOpcycles n).hom]

private def fromTangent (n : ℕ) : Z[n] →ₗ[K] (C).X n :=
  letI := (stageBase A W m n).toAlgebra
  (stageTangentAlgEquiv A W m n).symm.toLinearEquiv.toLinearMap.comp Z[n].subtype

private theorem fromTangent_apply (w : Z[n]) :
    stageTangentEquiv A W m n (fromTangent A W m n w) = w.val :=
  letI := (stageBase A W m n).toAlgebra
  (stageTangentAlgEquiv_apply A W m _).symm.trans
    ((stageTangentAlgEquiv A W m n).apply_symm_apply w.val)

private theorem fromTangent_spec (w : Z[n]) :
    ReducedNormalized A W m n (fromTangent A W m n w) ∧
      reducedCoboundary A W m n (fromTangent A W m n w) = 0 := by
  apply (stageTangentEquiv_cycles A W m _).mp
  rw [fromTangent_apply]
  exact w.property

private def normalizedClass (n : ℕ) : Z[n] →ₗ[K] H[n] :=
  classes C n (fromTangent A W m n) fun w =>
    (reducedDiagram_d A W m _).trans (fromTangent_spec A W m w).2

private theorem normalizedClass_apply (w : Z[n]) :
    normalizedClass A W m n w =
      reducedClass A W m (fromTangent A W m n w) (fromTangent_spec A W m w).2 := by rfl

private theorem normalizedClass_mk (z : R[n]) (hz : reducedCoboundary A W m n z = 0)
    (hn : ReducedNormalized A W m n z) :
    normalizedClass A W m n ⟨_, (stageTangentEquiv_cycles A W m z).mpr ⟨hn, hz⟩⟩ =
      reducedClass A W m z hz := by
  let w : Z[n] := ⟨_, (stageTangentEquiv_cycles A W m z).mpr ⟨hn, hz⟩⟩
  have e : fromTangent A W m n w = z :=
    (stageTangentEquiv A W m n).injective (fromTangent_apply A W m w)
  rw [normalizedClass_apply]
  apply (ModuleCat.mono_iff_injective ((C).homologyι n)).mp inferInstance
  refine (ι_reducedClass A W m _ (fromTangent_spec A W m w).2).trans
    (Eq.trans ?_ (ι_reducedClass A W m z hz).symm)
  exact congrArg ((C).pOpcycles n) e

private theorem normalizedClass_surjective (n : ℕ) :
    Function.Surjective (normalizedClass A W m n) := by
  intro y
  obtain ⟨z, hz, hn, rfl⟩ := reducedClass_surjective A W m n y
  exact ⟨_, normalizedClass_mk A W m z hz hn⟩

private theorem normalizedClass_ker (n : ℕ) :
    LinearMap.ker (normalizedClass A W m n) = B[n] := by
  ext w
  rw [LinearMap.mem_ker, normalizedClass_apply]
  obtain ⟨hn, hz⟩ := fromTangent_spec A W m w
  cases n with
  | zero =>
    let : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
    obtain ⟨p, hp⟩ := TangentNerve.labelTangent_split L A W
    refine (reducedClass_zero_iff A W m (fromTangent A W m 0 w) hz).trans ?_
    rw [TangentNerve.functionBoundaries_zero p hp, Submodule.mem_bot]
    refine (map_eq_zero_iff (stageTangentEquiv A W m 0)
      (stageTangentEquiv A W m 0).injective).symm.trans ?_
    rw [fromTangent_apply]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  | succ n =>
    rw [reducedClass_normalized_iff A W m _ hz hn]
    have hw := (stageTangentEquiv_cycles A W m _).mpr ⟨hn, hz⟩
    refine (stageTangentEquiv_boundaries A W m _ hw).symm.trans ?_
    exact iff_of_eq (congrArg (· ∈ B[n+1]) (Subtype.ext (fromTangent_apply A W m w)))

end Linear

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Normalized polynomial
cohomology on the tangent nerve maps isomorphically onto the full alternating
coface cohomology of the fractional chart modulo the parameter. -/
def normalizedEquiv (n : ℕ) : (Z[n] ⧸ B[n]) ≃ₗ[K] H[n] :=
  (Submodule.quotEquivOfEq _ _ (normalizedClass_ker A W m n).symm).trans
    ((normalizedClass A W m n).quotKerEquivOfSurjective (normalizedClass_surjective A W m n))

/-- The equivalence keeps the original representative of a normalized cycle. -/
theorem normalizedEquiv_mk (z : R[n]) (hz : reducedCoboundary A W m n z = 0)
    (hn : ReducedNormalized A W m n z) :
    normalizedEquiv A W m n (B[n].mkQ ⟨_, (stageTangentEquiv_cycles A W m z).mpr ⟨hn, hz⟩⟩) =
      reducedClass A W m z hz :=
  normalizedClass_mk A W m z hz hn

end Masullo.ADII.Hab.PowerDescent.NormalCone
