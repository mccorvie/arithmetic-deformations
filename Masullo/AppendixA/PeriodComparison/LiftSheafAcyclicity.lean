module

public import Masullo.AppendixA.PeriodComparison.PrismNerve
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.AppendixA.PeriodComparison.LiftSheafAcyclicity_Imports

/-! Complete, Appendix A.

ADI v1, §7.6.2 "The geometric base change in this case" (third part), pp. 102–103 (TeX lines
7718–7741): normalized cochain complexes of cosimplicial modules, the completed augmented Amitsur
complex, unique mark extension between `(B/t) ⊗_ℤ R` and `R(B/t)`, Lemma 7.6.7 (`lem:i7-prism-cech`:
acyclicity for the sheaf of lifts and computation of `Δ_{R(B/t)/B}` from the prism nerve `E_B^•`),
separated into arbitrary-prism helpers and the two Definition 7.6.4 specializations, plus the joint
non-vacuity witness for §7.6 Part 1 (`Sec7h`–`Sec7h3`).

Conventions (whole file).
* The normalized cochain complex of a cosimplicial `B`-module `X` is defined directly as the
  intersection of the kernels of the codegeneracies `X.σ i` inside `alternatingCofaceMapComplex`.
* Prismatic cohomology on an affine chart is represented by `affineComplex T.rings` for any
  `RelativeCech` diagram (`ADIV/Sec5b`) on the algebraic tensor product `(B/t) ⊗_ℤ R` (whose marks
  extend uniquely to the `p`-completion `R(B/t)` into each bounded test prism's complete residue,
  `relativeMark_extend_unique`), matching `Sec6b.prismCondition` and `DeltaSite`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADI.Primewise Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem)
open Masullo.ADIV.PrimeComparison (RelativeMark RelativeCech affineComplex)
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)

/-! ### Normalized cochain complexes and Lemma 7.6.7 (acyclicity for the sheaf of lifts) -/

section PrismCech

/-- Paper: Complete Lemma A.7.6.8, p. 594. The degree-`n` normalized submodule of a cosimplicial `B`-module:
`X⁰` in degree `0`, and `⋂_{i=0}^{n-1} ker(σᵢ)` in degree `n ≥ 1`. -/
@[expose] def normalizedSubmodule {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) (n : ℕ) : Submodule B (X.obj ⦋n⦌) :=
  match n with
  | 0 => ⊤
  | m + 1 => ⨅ i : Fin (m + 1), LinearMap.ker (X.σ i).hom

/-- The alternating coface differential preserves normalized cochains. -/
theorem normalizedSubmodule_mapsTo {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) (n : ℕ) {x : X.obj ⦋n⦌}
    (hx : x ∈ normalizedSubmodule X n) :
    (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} B)).obj X).d n (n + 1)).hom x ∈
      normalizedSubmodule X (n + 1) := by
  sorry

/-- The differential on normalized cochains. -/
@[expose] def normalizedDiff {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) (n : ℕ) :
    ModuleCat.of B (normalizedSubmodule X n) ⟶ ModuleCat.of B (normalizedSubmodule X (n + 1)) :=
  ModuleCat.ofHom
    ((((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} B)).obj X).d n (n + 1)).hom.restrict
      (fun _ hx ↦ normalizedSubmodule_mapsTo X n hx))

/-- `d ∘ d = 0` on normalized cochains. -/
theorem normalizedDiff_comp {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) (n : ℕ) :
    normalizedDiff X n ≫ normalizedDiff X (n + 1) = 0 := by
  sorry

/-- Paper: Complete Lemma A.7.6.8, p. 594. The normalized cochain complex of a cosimplicial `B`-module. -/
@[expose] def normalizedCochainComplex {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) : CochainComplex (ModuleCat.{0} B) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of B (normalizedSubmodule X n))
    (normalizedDiff X) (normalizedDiff_comp X)

/-- The canonical inclusion from the normalized cochain complex to the alternating coface complex. -/
@[expose] def normalizedInclusion {B : Type} [CommRing B]
    (X : CosimplicialObject (ModuleCat.{0} B)) :
    normalizedCochainComplex X ⟶
      (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} B)).obj X :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (normalizedSubmodule X n).subtype) fun n ↦ by
    simp [normalizedCochainComplex, normalizedDiff]
    rfl

/-- Paper: Complete Lemma A.7.6.8, p. 594. The normalized cochain complex of a cosimplicial commutative
`B`-algebra as an object of `D(B)`. -/
@[expose] def normalizedAlgComplexD {B : Type} [CommRing B]
    (E : CosimplicialObject (CommAlgCat.{0} B)) : DerivedCategory (ModuleCat.{0} B) :=
  let U := forget₂ (CommAlgCat.{0} B) (AlgCat.{0} B) ⋙ forget₂ (AlgCat.{0} B) (ModuleCat.{0} B)
  DerivedCategory.Q.obj ((normalizedCochainComplex (E ⋙ U)).extend ComplexShape.embeddingUpNat)

/-- Helper linearity for inserting `1` into slot `j` of a tensor power (additivity). -/
theorem amitsurInsert_add {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    (m : ℕ) [DecidableEq (Fin (m + 1))] (j : Fin (m + 2))
    (f : Fin (m + 1) → T') (i : Fin (m + 1)) (x y : T') :
    PiTensorProduct.tprod T (j.insertNth (α := fun _ ↦ T') (1 : T') (Function.update f i (x + y))) =
      PiTensorProduct.tprod T (j.insertNth (α := fun _ ↦ T') (1 : T') (Function.update f i x)) +
        PiTensorProduct.tprod T (j.insertNth (α := fun _ ↦ T') (1 : T') (Function.update f i y)) := by
  sorry

/-- Helper linearity for inserting `1` into slot `j` of a tensor power (scalar multiplication). -/
theorem amitsurInsert_smul {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    (m : ℕ) [DecidableEq (Fin (m + 1))] (j : Fin (m + 2))
    (f : Fin (m + 1) → T') (i : Fin (m + 1)) (c : T) (x : T') :
    PiTensorProduct.tprod T (j.insertNth (α := fun _ ↦ T') (1 : T') (Function.update f i (c • x))) =
      c • PiTensorProduct.tprod T (j.insertNth (α := fun _ ↦ T') (1 : T') (Function.update f i x)) := by
  sorry

/-- Paper: Complete proof of Lemma A.7.6.8, p. 594. Coface insertion of `1` into slot `j` on tensor powers. -/
@[expose] def amitsurInsert {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    (m : ℕ) (j : Fin (m + 2)) : TensorPower T (m + 1) T' →ₗ[T] TensorPower T (m + 2) T' :=
  PiTensorProduct.lift
    { toFun := fun f ↦ PiTensorProduct.tprod T (j.insertNth (α := fun _ ↦ T') (1 : T') f)
      map_update_add' := fun f i x y ↦ amitsurInsert_add (T := T) m j f i x y
      map_update_smul' := fun f i c x ↦ amitsurInsert_smul (T := T) m j f i c x }

/-- Paper: Complete proof of Lemma A.7.6.8, p. 594. The terms of the `(p, s)`-completed augmented Amitsur
complex `0 → T → T'^∧ → (T' ⊗_T T')^∧ → ⋯`. -/
@[expose] def amitsurAugObj (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    (T' : Type) [CommRing T'] [Algebra T T'] (n : ℕ) : ModuleCat.{0} T :=
  match n with
  | 0 => ModuleCat.of T T
  | m + 1 =>
    ModuleCat.of T (AdicCompletion (Ideal.span {((p.val : ℕ) : T), s}) (TensorPower T (m + 1) T'))

/-- Paper: Complete proof of Lemma A.7.6.8, p. 594. The differentials of the completed augmented Amitsur
complex. -/
@[expose] def amitsurAugDiff (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    (T' : Type) [CommRing T'] [Algebra T T'] (n : ℕ) :
    amitsurAugObj p T s T' n ⟶ amitsurAugObj p T s T' (n + 1) :=
  match n with
  | 0 =>
    let I := Ideal.span {((p.val : ℕ) : T), s}
    ModuleCat.ofHom
      ((AdicCompletion.of I (TensorPower T 1 T')).comp
        ((PiTensorProduct.subsingletonEquiv (R := T) (s := fun _ : Fin 1 ↦ T') (0 : Fin 1)).symm.toLinearMap.comp
          (Algebra.linearMap T T')))
  | m + 1 =>
    let I := Ideal.span {((p.val : ℕ) : T), s}
    ModuleCat.ofHom
      (∑ j : Fin (m + 2),
        ((-1 : ℤ) ^ (j : ℕ)) • (AdicCompletion.map I (amitsurInsert m j)).restrictScalars T)

/-- `d ∘ d = 0` for the completed augmented Amitsur complex. -/
theorem amitsurAugDiff_comp (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    (T' : Type) [CommRing T'] [Algebra T T'] (n : ℕ) :
    amitsurAugDiff p T s T' n ≫ amitsurAugDiff p T s T' (n + 1) = 0 := by
  sorry

/-- Paper: Complete proof of Lemma A.7.6.8, p. 594. The `(p, s)`-completed augmented Amitsur complex
`T → T'^∧ → (T' ⊗_T T')^∧ → ⋯`. -/
@[expose] def amitsurAugComplex (p : Nat.Primes) (T : Type) [CommRing T] (s : T)
    (T' : Type) [CommRing T'] [Algebra T T'] : CochainComplex (ModuleCat.{0} T) ℕ :=
  CochainComplex.of (amitsurAugObj p T s T') (amitsurAugDiff p T s T')
    (amitsurAugDiff_comp p T s T')

/-- Auxiliary helper for the proof of Lemma 7.6.7, p. 103, over an arbitrary oriented base prism
`(B, (t))`: given finite-level faithful flatness at every `(pᵃ, tᵇ)`-precision (lifting flatness
from `(p, t)` through nilpotent thickenings is a separate step on p. 103), the `(p, t)`-completed
augmented Amitsur complex of a cover `T → T'` of bounded prisms over `(B, (t))` is exact in every
degree. -/
theorem prism_amitsur_exact_aux (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    [TauCeti.DeltaRing p.val T] [TauCeti.DeltaRing p.val T']
    (PT : TauCeti.Prism p.val T) (_hPT : PT.IsBounded)
    (PT' : TauCeti.Prism p.val T') (_hPT' : PT'.IsBounded)
    (gB : B →+* T) (_hgBδ : TauCeti.DeltaRing.IsDeltaMap p.val gB)
    (_hgBI : PB.ideal.map gB ≤ PT.ideal)
    (_hgδ : TauCeti.DeltaRing.IsDeltaMap p.val (algebraMap T T'))
    (_hgI : PT.ideal.map (algebraMap T T') ≤ PT'.ideal)
    (_hff : ∀ a b : ℕ,
      let IT : Ideal T := Ideal.span {((p.val : ℕ) : T) ^ a, (gB t) ^ b}
      let IT' : Ideal T' := IT.map (algebraMap T T')
      let _ : Algebra (T ⧸ IT) (T' ⧸ IT') :=
        (Ideal.quotientMap IT' (algebraMap T T') Ideal.le_comap_map).toAlgebra
      Module.FaithfullyFlat (T ⧸ IT) (T' ⧸ IT')) :
    ∀ n : ℕ, (amitsurAugComplex p T (gB t) T').ExactAt n := by
  sorry

/-- Paper: Complete proof of Lemma A.7.6.8, p. 594, first Definition 7.6.4 base `(D_p, (d))`. Given
finite-level faithful flatness at all `(pᵃ, dᵇ)`, the `(p, d)`-completed augmented Amitsur complex
of a cover `T → T'` of bounded prisms over `(D_p, (d))` is exact in every degree. -/
theorem prism_amitsur_exact_Dp (p : Nat.Primes) [Fact p.val.Prime]
    {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    [TauCeti.DeltaRing p.val T] [TauCeti.DeltaRing p.val T']
    (PT : TauCeti.Prism p.val T) (_hPT : PT.IsBounded)
    (PT' : TauCeti.Prism p.val T') (_hPT' : PT'.IsBounded)
    (gB : Dp[p] →+* T)
    (_hgBδ : letI := deltaRingDp p; TauCeti.DeltaRing.IsDeltaMap p.val gB)
    (_hgBI : letI := deltaRingDp p; (qDeRhamPrism p).ideal.map gB ≤ PT.ideal)
    (_hgδ : TauCeti.DeltaRing.IsDeltaMap p.val (algebraMap T T'))
    (_hgI : PT.ideal.map (algebraMap T T') ≤ PT'.ideal)
    (_hff : ∀ a b : ℕ,
      let IT : Ideal T := Ideal.span {((p.val : ℕ) : T) ^ a, (gB (qDeRhamGen p)) ^ b}
      let IT' : Ideal T' := IT.map (algebraMap T T')
      let _ : Algebra (T ⧸ IT) (T' ⧸ IT') :=
        (Ideal.quotientMap IT' (algebraMap T T') Ideal.le_comap_map).toAlgebra
      Module.FaithfullyFlat (T ⧸ IT) (T' ⧸ IT')) :
    ∀ n : ℕ, (amitsurAugComplex p T (gB (qDeRhamGen p)) T').ExactAt n := by
  sorry

/-- Paper: Complete proof of Lemma A.7.6.8, p. 594, second Definition 7.6.4 base `(A_inf, (ξ̃))`. Given
finite-level faithful flatness at all `(pᵃ, ξ̃ᵇ)`, the `(p, ξ̃)`-completed augmented Amitsur
complex of a cover `T → T'` of bounded prisms over `(A_inf, (ξ̃))` is exact in every degree. -/
theorem prism_amitsur_exact_Ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    [TauCeti.DeltaRing p.val T] [TauCeti.DeltaRing p.val T']
    (PT : TauCeti.Prism p.val T) (_hPT : PT.IsBounded)
    (PT' : TauCeti.Prism p.val T') (_hPT' : PT'.IsBounded)
    (gB : Ainf(p.val, C) →+* T)
    (_hgBδ : letI := deltaRingAinf p C; TauCeti.DeltaRing.IsDeltaMap p.val gB)
    (_hgBI : letI := deltaRingAinf p C; (periodPrismXiTilde p C ε hε).ideal.map gB ≤ PT.ideal)
    (_hgδ : TauCeti.DeltaRing.IsDeltaMap p.val (algebraMap T T'))
    (_hgI : PT.ideal.map (algebraMap T T') ≤ PT'.ideal)
    (_hff : ∀ a b : ℕ,
      let IT : Ideal T :=
        Ideal.span {((p.val : ℕ) : T) ^ a, (gB (periodXiTilde p C ε hε)) ^ b}
      let IT' : Ideal T' := IT.map (algebraMap T T')
      let _ : Algebra (T ⧸ IT) (T' ⧸ IT') :=
        (Ideal.quotientMap IT' (algebraMap T T') Ideal.le_comap_map).toAlgebra
      Module.FaithfullyFlat (T ⧸ IT) (T' ⧸ IT')) :
    ∀ n : ℕ, (amitsurAugComplex p T (gB (periodXiTilde p C ε hε)) T').ExactAt n := by
  sorry

/-- Paper: Complete Lemma A.7.6.8, p. 594. The canonical ring map from the algebraic tensor product
`(B/t) ⊗_ℤ R` to the `p`-adic completion `R(B/t) = baseModRing p B t R`. -/
def algToBaseMod (p : Nat.Primes) (B : Type) [CommRing B] (t : B) (R : Type) [CommRing R] :
    ((B ⧸ Ideal.span {t}) ⊗[ℤ] R) →+* baseModRing p B t R :=
  (Algebra.TensorProduct.lift
    (baseModRingBaseMap p B t R).toIntAlgHom
    (baseModRingOfR p B t R).toIntAlgHom
    (fun _ _ ↦ mul_comm _ _)).toRingHom

/-- Paper: Complete Lemma A.7.6.8, p. 594. Comparison of marks between `(B/t) ⊗_ℤ R` (used in
`RelativeCech`) and its `p`-completion `R(B/t) = baseModRing p B t R` (used in `IsPrismNerve`):
for any bounded test prism `(Q, Z)` over a transversal oriented base prism `(B, (t))` and smooth
`ℤ`-algebra `R`, `Z.mark` extends uniquely along `algToBaseMod` to a mark on `R(B/t)` into the
complete residue `Q / tQ`. -/
theorem relativeMark_extend_unique (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    (_hPB : PB.IsTransversal)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R)
    (Q : CommAlgCat.{0} B)
    (Z : RelativeMark (T := B) (H := Ideal.span {t}) p
      (CommAlgCat.of (B ⧸ Ideal.span {t}) ((B ⧸ Ideal.span {t}) ⊗[ℤ] R)) Q) :
    ∃! m : baseModRing p B t R →+* (Q ⧸ (Ideal.span {t}).map (algebraMap B Q)),
      m.comp (algToBaseMod p B t R) = Z.mark := by
  sorry

/-- Auxiliary generalization of Lemma 7.6.7, pp. 102–103, to an arbitrary transversal oriented base
prism `(B, (t))`. For a smooth `ℤ`-algebra `R` with étale coordinates `F : ZFrame r R` and prism
nerve `E`:
1. the inclusion of the normalized cochain complex into the alternating coface complex of `E` is a
   quasi-isomorphism;
2. for `A = B/(t)`, the algebraic tensor product `A ⊗_ℤ R` admits a `RelativeCech` diagram over
   `(B, (t))`, and for every such diagram `T`, `normalizedAlgComplexD E ≅ affineComplex T.rings` in
   `D(B)`. -/
theorem prism_cech_computes_aux (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    (_hPB : PB.IsTransversal)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R)
    (E : CosimplicialObject (CommAlgCat.{0} B)) (_hE : IsPrismNerve p t F E) :
    let U := forget₂ (CommAlgCat.{0} B) (AlgCat.{0} B) ⋙ forget₂ (AlgCat.{0} B) (ModuleCat.{0} B)
    QuasiIso (normalizedInclusion (E ⋙ U)) ∧
    (let A := B ⧸ Ideal.span {t}
     let C := RelativeCech (T := B) (H := Ideal.span {t}) p (CommAlgCat.of A (A ⊗[ℤ] R))
     Nonempty C ∧ ∀ T : C, Nonempty (normalizedAlgComplexD E ≅ affineComplex T.rings)) := by
  sorry

/-- Paper: Complete Lemma A.7.6.8, p. 594, `lem:i7-prism-cech`, first Definition 7.6.4 base `(D_p, (d))`.
For a smooth `ℤ`-algebra `R` with étale coordinates `F` and prism nerve `E` over `(D_p, (d))`,
normalization is a quasi-isomorphism and computes `affineComplex T.rings` for every `RelativeCech`
diagram `T` of `(D_p/(d)) ⊗_ℤ R`. -/
theorem prism_cech_computes_Dp (p : Nat.Primes) [Fact p.val.Prime]
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R)
    (E : CosimplicialObject (CommAlgCat.{0} Dp[p]))
    (_hE : letI := deltaRingDp p; IsPrismNerve p (qDeRhamGen p) F E) :
    letI := deltaRingDp p
    let U := forget₂ (CommAlgCat.{0} Dp[p]) (AlgCat.{0} Dp[p]) ⋙
      forget₂ (AlgCat.{0} Dp[p]) (ModuleCat.{0} Dp[p])
    QuasiIso (normalizedInclusion (E ⋙ U)) ∧
    (let A := Dp[p] ⧸ Ideal.span {qDeRhamGen p}
     let C := RelativeCech (T := Dp[p]) (H := Ideal.span {qDeRhamGen p}) p
       (CommAlgCat.of A (A ⊗[ℤ] R))
     Nonempty C ∧ ∀ T : C, Nonempty (normalizedAlgComplexD E ≅ affineComplex T.rings)) := by
  sorry

/-- Paper: Complete Lemma A.7.6.8, p. 594, `lem:i7-prism-cech`, second Definition 7.6.4 base
`(A_inf, (ξ̃))`. For a smooth `ℤ`-algebra `R` with étale coordinates `F` and prism nerve `E` over
`(A_inf, (ξ̃))`, normalization is a quasi-isomorphism and computes `affineComplex T.rings` for every
`RelativeCech` diagram `T` of `(A_inf/(ξ̃)) ⊗_ℤ R`. -/
theorem prism_cech_computes_Ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R)
    (E : CosimplicialObject (CommAlgCat.{0} (Ainf(p.val, C))))
    (_hE : letI := deltaRingAinf p C; IsPrismNerve p (periodXiTilde p C ε hε) F E) :
    letI := deltaRingAinf p C
    let A0 := Ainf(p.val, C)
    let U := forget₂ (CommAlgCat.{0} A0) (AlgCat.{0} A0) ⋙
      forget₂ (AlgCat.{0} A0) (ModuleCat.{0} A0)
    QuasiIso (normalizedInclusion (E ⋙ U)) ∧
    (let A := A0 ⧸ Ideal.span {periodXiTilde p C ε hε}
     let RC := RelativeCech (T := A0) (H := Ideal.span {periodXiTilde p C ε hε}) p
       (CommAlgCat.of A (A ⊗[ℤ] R))
     Nonempty RC ∧ ∀ T : RC, Nonempty (normalizedAlgComplexD E ≅ affineComplex T.rings)) := by
  sorry

/-- Paper: Complete Lemma A.7.6.8, p. 594, specialization to `(B, t) = (D_p, d)`. On a smooth `ℤ`-algebra `R`
with étale coordinates `F`, the normalized cochain complex of the prism nerve `E` over `(D_p, d)`
computes the global sections of any `DeltaSite p (constMap (CommRingCat.of R))`
(Definition 6.1.3). -/
theorem prism_cech_deltaSite (p : Nat.Primes) [Fact p.val.Prime]
    {R : Type} [CommRing R] (_hR : Algebra.Smooth ℤ R) {r : ℕ} (F : ZFrame r R)
    (E : CosimplicialObject (CommAlgCat.{0} Dp[p]))
    (_hE : let _ := deltaRingDp p; IsPrismNerve p (qDeRhamGen p) F E)
    (Δ : DeltaSite p (constMap (CommRingCat.of R))) :
    Nonempty (normalizedAlgComplexD E ≅
      DerivedCategory.Q.obj ((secFunctor Dp[p] Δ.J).obj (op (topEtale _)))) := by
  sorry

end PrismCech

/-! ### Joint non-vacuity witness for §7.6 Part 1 (`Sec7h`–`Sec7h3`) -/

section PeriodPart1Witness

/-- Paper: ADI Definitions 7.6.1, 7.6.4 and Lemmas 7.6.2–7.6.7, pp. 100–103. Joint non-vacuity witness:
for `p = 3`, `C = ℂ_3`, `R = ℤ[x]` with its standard coordinate `ZFrame.polynomial 1`, a single
`QSystem` satisfies `Selected`, `primeNat` and `prismSquares`, both base prisms `(D_3, (d_3))` and
`(A_inf, (ξ̃))` are transversal with nonzero generators, both prism nerves exist, and `E_{A_inf}^0`
is nontrivial. -/
theorem periodPart1Witness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    letI : Fact p3.val.Prime := ⟨p3.property⟩
    let F : ZFrame 1 (MvPolynomial (Fin 1) ℤ) := ZFrame.polynomial 1
    ∃ (_ : Fact ¬IsUnit ((3 : ℕ) : valuationRing ℂ_[3]))
      (_ : IsAdicComplete (Ideal.span {((3 : ℕ) : valuationRing ℂ_[3])}) (valuationRing ℂ_[3]))
      (ε : tilt(3, ℂ_[3])) (hε : IsRootSystem 3 ℂ_[3] ε),
      (∃ (D : Action) (Lp : DPCompletion p3) (sys : QSystem p3),
        Selected p3 sys ∧ primeNat p3 D Lp sys ∧ prismSquares p3 sys) ∧
      (letI := deltaRingAinf p3 ℂ_[3]
       ∃ E : CosimplicialObject (CommAlgCat.{0} (Ainf(3, ℂ_[3]))),
         IsPrismNerve p3 (periodXiTilde p3 ℂ_[3] ε hε) F E) ∧
      qDeRhamGen p3 ≠ 0 ∧
      periodXiTilde p3 ℂ_[3] ε hε ≠ 0 ∧
      (letI := deltaRingDp p3
       (qDeRhamPrism p3).IsTransversal ∧
       ∃ E : CosimplicialObject (CommAlgCat.{0} Dp[p3]),
         IsPrismNerve p3 (qDeRhamGen p3) F E) ∧
      (letI := deltaRingAinf p3 ℂ_[3]
       (periodPrismXiTilde p3 ℂ_[3] ε hε).IsTransversal ∧
       Nontrivial (prismNerveRing p3 (Ainf(3, ℂ_[3])) (periodXiTilde p3 ℂ_[3] ε hε)
         (MvPolynomial (Fin 1) ℤ) 1 0)) := by
  sorry

end PeriodPart1Witness

end Masullo.ADI.Scholze
