module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.ChartClasses.Residue
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (thm:hab-rat, lines 2938–2947, 2969–2977,
3005–3060, 3062–3084). Complete, Theorem I.3.1.3.1, pp. 76–78
(1:eq:normal-algebra, lines 5638–5645, 5677–5684, 1:eq:hab-cone and
1:eq:tangent-quotient, lines 5703–5773).

At one fixed presentation the reduced downstairs chart computes exterior
forms in every degree. An arbitrary coefficient from the smooth base is
allowed. In particular the result also covers the empty list of generators.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open CategoryTheory AlgebraicTopology
open _root_.Masullo.ADII.Affine
open TangentNerve (labelTangent functionCycles functionBoundaries)
open scoped Simplicial TensorProduct ChangeOfRings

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

local notation "C" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat K))
  (reducedDiagram A W m))
local notation "H[" n "]" => (HomologicalComplex.homology C (n) : ModuleCat K)

open KaehlerDifferential MvPolynomial
open TangentNerve (cotangentLabel label symbol omegaFinite omegaProjective span_labels)
local notation "Ω₁" => Ω[K⁄L]
local notation "Forms[" n "]" => (⋀[K]^(n) Ω₁)
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)
local notation "labels" => Fin (Finset.card (Subtype.val W))

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The comparison
from differential forms over the cyclotomic field to the cohomology of
the alternating cofaces on the reduced chart, linear over the smooth base. -/
def chartFormsEquiv (n : ℕ) : Forms[n] ≃ₗ[K] H[n] :=
  let _ := omegaFinite L A
  let _ := omegaProjective L A
  let _ : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
  (TangentNerve.formEquiv (span_labels L A W) n).symm.trans (normalizedEquiv A W m n)

/-- The ordered exterior product of the specified label differentials. -/
@[expose] def labelWedge (n : ℕ) (j : Fin n → labels) : Forms[n] :=
  exteriorPower.ιMulti K n (cotangentLabel L A W ∘ j)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Multiply the
successive divided differences by a smooth coefficient on the special fibre. -/
@[expose] def reducedWedge (n : ℕ) (c : K) (j : Fin n → labels) : R[n] :=
  let u (a : Fin n) : (D).ring n :=
    ⟨divided s (X idx(a.succ,j a) - X idx(a.castSucc,j a)),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ (j a), rfl⟩)⟩
  stageBase A W m n c * red[n] (∏ a, u a)

/-- The representative with a label at the initial vertex, before moving
that label into the coefficient algebra. -/
@[expose] def reducedSymbol (n : ℕ) (j : Fin (n+1) → labels) : R[n] :=
  let u (a : Fin n) : (D).ring n :=
    ⟨divided s (X idx(a.succ,j a.succ) - X idx(a.castSucc,j a.succ)),
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ (j a.succ), rfl⟩)⟩
  red[n] (⟨X idx((0 : Fin (n+1)),j 0), (D).hasX n _⟩ * ∏ a, u a)

/-- On the quotient nerve these products are the corresponding edge functions. -/
theorem stageTangentEquiv_wedge (c : K) (j : Fin n → labels) :
    stageTangentEquiv A W m n (reducedWedge A W m n c j) =
      symbol T c (fun a => LinearMap.proj (j a)) := by
  simp only [reducedWedge, map_mul, stageTangentEquiv_base, map_prod, symbol]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun a _ => stageTangentEquiv_coordinate A W m a (j a)

/-- The initial label in the displayed product gives exactly its value on
the smooth base. The signs are those of the later minus the earlier vertex. -/
theorem reducedSymbol_eq (j : Fin (n+1) → labels) :
    reducedSymbol A W m n j =
      reducedWedge A W m n (label L A W (j 0)) (fun a : Fin n => j a.succ) := by
  apply (stageTangentEquiv A W m n).injective
  exact (stageTangentEquiv_symbol A W m n j).1.trans (stageTangentEquiv_wedge A W m _ _).symm

/-- These representatives are normalized cocycles, even for repeated labels. -/
theorem reducedWedge_cycle (c : K) (j : Fin n → labels) :
    ReducedNormalized A W m n (reducedWedge A W m n c j) ∧
      reducedCoboundary A W m n (reducedWedge A W m n c j) = 0 := by
  let : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
  obtain ⟨p, hp⟩ := TangentNerve.labelTangent_split L A W
  rw [← stageTangentEquiv_cycles, stageTangentEquiv_wedge]
  exact TangentNerve.symbol_cycle p hp c _

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 77–78. The ordered
wedge goes to the class of the actual ordered product with this coefficient. -/
theorem chartFormsEquiv_wedge (c : K) (j : Fin n → labels) :
    chartFormsEquiv A W m n (c • labelWedge A W m n j) =
      reducedClass A W m _ (reducedWedge_cycle A W m c j).2 := by
  let := omegaFinite L A
  let := omegaProjective L A
  let : Algebra ℚ K := ((algebraMap L K).comp (algebraMap ℚ L)).toAlgebra
  obtain ⟨hw, he⟩ := TangentNerve.formEquiv_symbol (span_labels L A W) c j
  let w : Z[n] := ⟨_, hw⟩
  let e := TangentNerve.formEquiv (span_labels L A W) n
  have ha : e.symm (c • labelWedge A W m n j) = B[n].mkQ w := e.symm_apply_eq.mpr he.symm
  obtain ⟨hn, hz⟩ := reducedWedge_cycle A W m c j
  refine (congrArg (normalizedEquiv A W m n) ha).trans
    (Eq.trans ?_ (normalizedEquiv_mk A W m _ hz hn))
  exact congrArg (fun v => normalizedEquiv A W m n (B[n].mkQ v))
    (Subtype.ext (stageTangentEquiv_wedge A W m c j).symm)

/-- In degree zero the empty product identifies every smooth coefficient
with its image in the chart. -/
theorem chartFormsEquiv_zero (c : K) :
    ∃ hz : reducedCoboundary A W m 0 (stageBase A W m 0 c) = 0,
      chartFormsEquiv A W m 0 ((exteriorPower.zeroEquiv K Ω₁).symm c) =
        reducedClass A W m _ hz := by
  let j : Fin 0 → labels := Fin.elim0
  have hw : (exteriorPower.zeroEquiv K Ω₁).symm c = c • labelWedge A W m 0 j := by
    apply (exteriorPower.zeroEquiv K Ω₁).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, labelWedge, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, mul_one]
  have he : reducedWedge A W m 0 c j = stageBase A W m 0 c := by
    simp only [reducedWedge, Finset.univ_eq_empty, Finset.prod_empty, map_one, mul_one]
  rw [← he, hw]
  exact ⟨_, chartFormsEquiv_wedge A W m c j⟩

section CyclotomicField

private def overField {k U M : Type} [CommRing k] [CommRing U] [Algebra k U]
    [AddCommGroup M] [Module U M] [Module k M] [IsScalarTower k U M]
    {N : ModuleCat.{0} U} (e : M ≃ₗ[U] N) :
    M ≃ₗ[k] (ModuleCat.restrictScalars (algebraMap k U)).obj N where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_smul' r x := (congrArg e (IsScalarTower.algebraMap_smul U r x).symm).trans (e.map_smul _ _)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The field-linear
comparison with the terms of the extended de Rham complex used by `labelForm`. -/
def chartDeRhamEquiv (n : ℕ) :
    ((deRhamComplexOver L A).extend ComplexShape.embeddingUpNat).X n ≃ₗ[L]
      (ModuleCat.restrictScalars (algebraMap L K)).obj H[n] :=
  ((deRhamComplexOver L A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl).toLinearEquiv.trans
      (overField (k := L) (M := Forms[n]) (chartFormsEquiv A W m n))

/-- In every degree the displayed labelled product is a normalized cocycle. -/
theorem reducedSymbol_cycle (j : Fin (n+1) → labels) :
    ReducedNormalized A W m n (reducedSymbol A W m n j) ∧
      reducedCoboundary A W m n (reducedSymbol A W m n j) = 0 := by
  rw [reducedSymbol_eq]
  exact reducedWedge_cycle A W m _ _

private theorem class_congr {z w : R[n]} (hz : reducedCoboundary A W m n z = 0)
    (hw : reducedCoboundary A W m n w = 0) (e : z = w) :
    reducedClass A W m z hz = reducedClass A W m w hw := by
  subst w
  rfl

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 77–78. Each `labelForm`
maps to the class of the initial labelled coordinate times the consecutive
divided differences. For degree zero the product is empty. -/
theorem chartDeRhamEquiv_labelForm (j : Fin (n+1) → labels) :
    chartDeRhamEquiv A W m n (labelForm L A W n j) =
      reducedClass A W m _ (reducedSymbol_cycle A W m j).2 := by
  let e := (deRhamComplexOver L A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl
  let x : Forms[n] := label L A W (j 0) • labelWedge A W m n (fun a => j a.succ)
  have h : e.hom (e.inv x) = x := e.toLinearEquiv.apply_symm_apply x
  refine (congrArg (chartFormsEquiv A W m n) h).trans ?_
  refine (chartFormsEquiv_wedge A W m (label L A W (j 0)) (fun a : Fin n => j a.succ)).trans ?_
  exact class_congr A W m _ _ (reducedSymbol_eq A W m j).symm

local notation "P" => (Functor.obj (alternatingCofaceMapComplex (ModuleCat V))
  (PolynomialNerve.modules D))
local notation "E" => (ModuleCat.extendScalars (residue m))
local notation "Y" => (Functor.obj (Functor.mapHomologicalComplex E (ComplexShape.up ℕ)) P)

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 76–77. The field-linear
comparison in the scalar-extension description of the downstairs complex
used in power descent. -/
def chartBaseChangeEquiv (n : ℕ) :
    ((deRhamComplexOver L A).extend ComplexShape.embeddingUpNat).X n ≃ₗ[L] (Y).homology n :=
  (chartDeRhamEquiv A W m n).trans (chartResidueEquiv A W m n)

/-- A labelled product in the chart is mapped to its pure tensor after
base change. Any lift of the same residue gives this representative. -/
theorem chartBaseChangeEquiv_lift (j : Fin (n+1) → labels) (x : (D).ring n)
    (hx : red[n] x = reducedSymbol A W m n j) :
    ∃ hz : (Y).d n (n+1) ((1 : L) ⊗ₜ[V,residue m] x) = 0,
      chartBaseChangeEquiv A W m n (labelForm L A W n j) = Coface.cls Y n _ hz := by
  have hc : reducedCoboundary A W m n (red[n] x) = 0 :=
    (congrArg (reducedCoboundary A W m n) hx).trans (reducedSymbol_cycle A W m j).2
  obtain ⟨hz, he⟩ := chartResidueEquiv_mk A W m x hc
  refine ⟨hz, Eq.trans ?_ he⟩
  exact congrArg (chartResidueEquiv A W m n) ((chartDeRhamEquiv_labelForm A W m j).trans
    (class_congr A W m _ hc hx.symm))

/-- The concrete representative in the scalar extension of the downstairs
complex. The product inside the tensor is formed in the fractional chart,
with the subalgebra membership witnesses of `stageTangentEquiv_symbol`. -/
theorem chartBaseChangeEquiv_labelForm (j : Fin (n+1) → labels) :
    let u (a : Fin n) : (D).ring n :=
      ⟨divided s (X idx(a.succ,j a.succ) - X idx(a.castSucc,j a.succ)),
        Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W a.castSucc a.succ (j a.succ), rfl⟩)⟩
    let x : (D).ring n := ⟨X idx((0 : Fin (n+1)),j 0), (D).hasX n _⟩ * ∏ a, u a
    ∃ hz : (Y).d n (n+1) ((1 : L) ⊗ₜ[V,residue m] x) = 0,
      chartBaseChangeEquiv A W m n (labelForm L A W n j) = Coface.cls Y n _ hz := by
  intro u x
  exact chartBaseChangeEquiv_lift A W m j x rfl

end CyclotomicField

section Representatives

/-- The ordered wedges span with arbitrary smooth coefficients, even if
one is absent from the chosen set of labels. -/
theorem sum_labelWedge (x : Forms[n]) :
    ∃ c : (Fin n → labels) → K, ∑ j, c j • labelWedge A W m n j = x := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  have h : x ∈ Submodule.span K (exteriorPower.ιMulti K n ''
      {v : Fin n → Ω₁ | Set.range v ⊆ Set.range (cotangentLabel L A W)}) := by
    rw [exteriorPower.ιMulti_span_of_span K n _ (span_labels L A W)]
    exact Submodule.mem_top
  refine Submodule.span_mono ?_ h
  rintro _ ⟨v, hv, rfl⟩
  choose j hj using fun i => hv (Set.mem_range_self i)
  exact ⟨j, congrArg (exteriorPower.ιMulti K n) (funext hj)⟩

/-- The comparison takes an arbitrary sum of ordered wedges to the class
of the sum of the corresponding products in the original quotient. -/
theorem chartFormsEquiv_sum {ι : Type} (u : Finset ι) (c : ι → K) (j : ι → Fin n → labels) :
    ∃ hz : reducedCoboundary A W m n (∑ i ∈ u, reducedWedge A W m n (c i) (j i)) = 0,
      chartFormsEquiv A W m n (∑ i ∈ u, c i • labelWedge A W m n (j i)) =
        reducedClass A W m _ hz := by
  have hz : reducedCoboundary A W m n (∑ i ∈ u, reducedWedge A W m n (c i) (j i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (reducedWedge_cycle A W m _ _).2
  refine ⟨hz, ?_⟩
  rw [map_sum]
  apply (ModuleCat.mono_iff_injective ((C).homologyι n)).mp inferInstance
  rw [ι_reducedClass, map_sum]
  let π : R[n] →+ (C).opcycles n := ((C).pOpcycles n).hom.toAddMonoidHom
  refine Eq.trans ?_ (map_sum π _ u).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [chartFormsEquiv_wedge]
  exact ι_reducedClass A W m _ _

/-- A boundary of the reduced chart. In degree zero this means equality
to zero. In successor degree it allows *every* cochain as primitive. -/
@[expose] def ReducedBoundary : (n : ℕ) → R[n] → Prop
  | 0, z => z = 0
  | n+1, z => ∃ x : R[n], reducedCoboundary A W m n x = z

/-- A cocycle has zero class exactly when it is a boundary. -/
theorem reducedClass_eq_zero (z : R[n]) (hz : reducedCoboundary A W m n z = 0) :
    reducedClass A W m z hz = 0 ↔ ReducedBoundary A W m n z := by
  cases n with
  | zero => exact reducedClass_zero_iff A W m z hz
  | succ r => exact reducedClass_succ_iff A W m z hz

/-- Test equality of any two classes by a primitive for the difference. -/
theorem reducedClass_eq_iff (z w : R[n]) (hz : reducedCoboundary A W m n z = 0)
    (hw : reducedCoboundary A W m n w = 0) :
    reducedClass A W m z hz = reducedClass A W m w hw ↔ ReducedBoundary A W m n (z - w) := by
  have h : reducedCoboundary A W m n (z - w) = 0 := by rw [map_sub, hz, hw, sub_zero]
  have he : reducedClass A W m z hz - reducedClass A W m w hw = reducedClass A W m _ h := by
    apply (ModuleCat.mono_iff_injective ((C).homologyι n)).mp inferInstance
    rw [map_sub, ι_reducedClass, ι_reducedClass, ι_reducedClass]
    let π : R[n] →+ (C).opcycles n := ((C).pOpcycles n).hom.toAddMonoidHom
    exact (map_sub π z w).symm
  rw [← sub_eq_zero, he, reducedClass_eq_zero]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Every cocycle is
cohomologous to a sum of the displayed products. No normalization is needed
on the input and the tuple of labels can be empty. -/
theorem reducedCocycle_span (z : R[n]) (hz : reducedCoboundary A W m n z = 0) :
    ∃ c : (Fin n → labels) → K,
      ReducedBoundary A W m n (z - ∑ j, reducedWedge A W m n (c j) j) := by
  obtain ⟨x, hx⟩ := (chartFormsEquiv A W m n).surjective (reducedClass A W m z hz)
  obtain ⟨c, rfl⟩ := sum_labelWedge A W m x
  obtain ⟨hw, he⟩ := chartFormsEquiv_sum A W m Finset.univ c id
  exact ⟨c, (reducedClass_eq_iff A W m z _ hz hw).mp (hx.symm.trans he)⟩

/-- Exactly the exterior-form relations occur among sums of the products,
including the relations arising from the presentation. -/
theorem reducedWedge_sum_boundary_iff {ι : Type} (u : Finset ι) (c : ι → K)
    (j : ι → Fin n → labels) :
    ReducedBoundary A W m n (∑ i ∈ u, reducedWedge A W m n (c i) (j i)) ↔
      ∑ i ∈ u, c i • labelWedge A W m n (j i) = 0 := by
  obtain ⟨hz, he⟩ := chartFormsEquiv_sum A W m u c j
  rw [← reducedClass_eq_zero A W m _ hz, ← he,
    map_eq_zero_iff _ (chartFormsEquiv A W m n).injective]

/-- Identify the form of an arbitrary cocycle by testing for a boundary
against any proposed sum of products. -/
theorem reducedCocycle_iff {ι : Type} (u : Finset ι) (c : ι → K) (j : ι → Fin n → labels)
    (z : R[n]) (hz : reducedCoboundary A W m n z = 0) :
    (chartFormsEquiv A W m n).symm (reducedClass A W m z hz) =
      ∑ i ∈ u, c i • labelWedge A W m n (j i) ↔
    ReducedBoundary A W m n (z - ∑ i ∈ u, reducedWedge A W m n (c i) (j i)) := by
  obtain ⟨hw, he⟩ := chartFormsEquiv_sum A W m u c j
  rw [LinearEquiv.symm_apply_eq, he, reducedClass_eq_iff]

private theorem scalar_symbol (c : L) (j : Fin (n+1) → labels) :
    fibreScalar A W m n c * reducedSymbol A W m n j =
      reducedWedge A W m n (algebraMap L K c * label L A W (j 0))
        (fun a : Fin n => j a.succ) := by
  rw [reducedSymbol_eq, ← stageBase_scalar]
  simp only [reducedWedge, map_mul, mul_assoc]

/-- The criterion directly in the notation of `labelForm`, using the
original cyclotomic residue action on the quotient rings. -/
theorem reducedSymbol_sum_boundary_iff {ι : Type} (u : Finset ι) (c : ι → L)
    (j : ι → Fin (n+1) → labels) :
    ReducedBoundary A W m n (∑ i ∈ u, fibreScalar A W m n (c i) * reducedSymbol A W m n (j i)) ↔
      ∑ i ∈ u, c i • labelForm L A W n (j i) = 0 := by
  let e := (deRhamComplexOver L A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl
  let g : Forms[n] ≃ₗ[L] ((deRhamComplexOver L A).extend ComplexShape.embeddingUpNat).X n :=
    e.symm.toLinearEquiv
  let b (i : ι) := algebraMap L K (c i) * label L A W (j i 0)
  let v (i : ι) (a : Fin n) := j i a.succ
  have he : (∑ i ∈ u, c i • labelForm L A W n (j i)) =
      g (∑ i ∈ u, b i • labelWedge A W m n (v i)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b]
    rw [mul_smul, IsScalarTower.algebraMap_smul K, map_smul]
    rfl
  have hs : (∑ i ∈ u, fibreScalar A W m n (c i) * reducedSymbol A W m n (j i)) =
      ∑ i ∈ u, reducedWedge A W m n (b i) (v i) :=
    Finset.sum_congr rfl fun i _ => scalar_symbol A W m (c i) (j i)
  rw [hs, he, map_eq_zero_iff g g.injective, reducedWedge_sum_boundary_iff]

end Representatives

end Masullo.ADII.Hab.PowerDescent.NormalCone
