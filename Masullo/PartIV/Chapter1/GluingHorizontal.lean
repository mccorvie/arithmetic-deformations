module

public import Masullo.PartIV.Chapter1.GluingFamily
public import Masullo.PartIV.Chapter1.GluingProduct
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Masullo.PartIV.Chapter1.GluingHorizontal_Imports

/-! Complete IV.1.5.1 (2026-12-13), the rank-one graph and the horizontal locus (p. 389). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

universe v

/-- Paper: Complete IV.1.5.1, p. 389. Restrict a point of a finite
algebra to its base, retaining the normalization. -/
@[expose] def RankOneSpectrumOver.basePoint {B : Type u} [CommRing B]
    {S : UniformTateTest B} {ϖ : S.carrier} {E : Type u} [CommRing E]
    [Algebra S.carrier E] (z : RankOneSpectrumOver S ϖ ρ E) : RankOneSpectrum S ϖ ρ where
  seminorm :=
    { toFun := fun a ↦ z.seminorm (algebraMap S.carrier E a)
      map_zero' := by simp only [map_zero]
      add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add _ _ _
      neg' := fun a ↦ by rw [map_neg]; exact map_neg_eq_map _ _
      map_one' := by simp only [map_one]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
  continuous_seminorm := z.continuous_comap
  le_one_on_plus := z.le_one_on_plus
  normalized := z.normalized

namespace HorizontalComparison.Normalization

variable (P : C.Normalization) (U : TestOverX M)

/-- Paper: Complete IV.1.5.1, pp. 387–389. The prescribed graph in
the rank-one spectrum of J, in the precise form of IV.1.1.3(i). -/
@[expose] def graph (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :=
  RankOneSpectrum.sectionGraph (fun x ↦ P.prescribedPoint U x hρ hρ')

/-- Paper: Complete IV.1.5.1, p. 389. Realize J as an affinoid with
its finite module topology and integral closure. The last two fields
identify its normalized spectrum with the one in the section criterion. -/
structure GraphAffinoid (ρ : ℝ) where
  obj : TestOverX M
  base : U ⟶ obj
  equiv : letI := base.hom.toRingHom.toAlgebra
          (P.J U).alg.obj ≃ₐ[U.test.carrier] obj.test.carrier
  topology : letI := base.hom.toRingHom.toAlgebra
             IsModuleTopology U.test.carrier obj.test.carrier
  integral : letI := (base.hom.toRingHom.comp U.test.plus.subtype).toAlgebra
             ∀ f, f ∈ obj.test.plus ↔ IsIntegral U.test.plus f
  space : RankOneSpectrum obj.test (obj.pt.coord 1) ρ ≃ₜ
    RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj
  space_spec : ∀ x a, (space x).seminorm a = x.seminorm (equiv.toFun a)

section FibreBounds

open Algebra.FormallyUnramified

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E]
  [Module.Finite A E] [Algebra.Etale A E]

-- Contract the diagonal against a linear functional. On a split fibre this
-- gives the tuple of its values on the primitive coordinate idempotents.
private def diagonalWeight (l : E →ₗ[A] A) : E :=
  let d : E ⊗[A] E := equalizerIdempotent
    (Algebra.TensorProduct.includeLeft (S := A)) Algebra.TensorProduct.includeRight
  TensorProduct.rid A E (l.lTensor E d)

variable {K : Type u} [Field K] [Algebra A K]

private def extendFunctional (K : Type u) [Field K] [Algebra A K] (l : E →ₗ[A] A) :
    K ⊗[A] E →ₗ[K] K :=
  (TensorProduct.AlgebraTensorModule.rid A K K).toLinearMap.comp (l.baseChange K)

private theorem extendFunctional_tmul (l : E →ₗ[A] A) (x : K) (b : E) :
    extendFunctional K l (x ⊗ₜ[A] b) = algebraMap A K (l b) * x := by
  simp only [extendFunctional, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]

private def fibreIdem (f : E →ₐ[A] K) : K ⊗[A] E :=
  equalizerIdempotent ((Algebra.TensorProduct.includeLeft (S := A)).comp f)
    Algebra.TensorProduct.includeRight

private theorem weight_value (l : E →ₗ[A] A) (f : E →ₐ[A] K) :
    extendFunctional K l (fibreIdem f) = f (diagonalWeight l) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id A E)
  let i : E →ₐ[A] E ⊗[A] E := Algebra.TensorProduct.includeLeft
  let j : E →ₐ[A] E ⊗[A] E := Algebra.TensorProduct.includeRight
  have hi : g.comp i = (Algebra.TensorProduct.includeLeft (S := A)).comp f := by
    ext a
    exact Algebra.TensorProduct.map_tmul f (AlgHom.id A E) a 1
  have hj : g.comp j = Algebra.TensorProduct.includeRight := by
    refine AlgHom.ext fun a ↦ ?_
    simp only [g, j, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have hd : g (equalizerIdempotent i j) = fibreIdem f := by
    rw [map_equalizerIdempotent, hi, hj]
    rfl
  rw [← hd]
  suffices ∀ d : E ⊗[A] E, extendFunctional K l (g d) =
      f (TensorProduct.rid A E (l.lTensor E d)) from this _
  intro d
  induction d using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
  | tmul x y =>
    simp only [g, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, extendFunctional_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, map_mul, f.commutes]

private theorem fibreIdem_value (e : K ⊗[A] E →ₐ[K] K) (f : E →ₐ[A] K) :
    e (fibreIdem f) = 1 ↔ f = (AlgHom.liftEquiv A K E K).symm e := by
  let i : K →ₐ[A] K ⊗[A] E := Algebra.TensorProduct.includeLeft
  let j : E →ₐ[A] K ⊗[A] E := Algebra.TensorProduct.includeRight
  have hi : (e.restrictScalars A).comp (i.comp f) = f := by
    refine AlgHom.ext fun a ↦ ?_
    exact e.commutes (f a)
  have hj : (e.restrictScalars A).comp j = (AlgHom.liftEquiv A K E K).symm e :=
    AlgHom.ext fun a ↦ (AlgHom.liftEquiv_symm_apply e a).symm
  change e.restrictScalars A (equalizerIdempotent (i.comp f) j) = 1 ↔ _
  rw [map_equalizerIdempotent, equalizerIdempotent_eq_one_iff, hi, hj]

private theorem fibre_sum [IsAlgClosed K] (l : E →ₗ[A] A) (b : E) :
    ∃ (n : ℕ) (f : Fin n → E →ₐ[A] K),
      algebraMap A K (l b) = ∑ i, f i (b * diagonalWeight l) := by
  obtain ⟨n, ⟨d⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[A] E)
  let e (i : Fin n) := (Pi.evalAlgHom K (fun _ : Fin n ↦ K) i).comp d.toAlgHom
  let f (i : Fin n) := (AlgHom.liftEquiv A K E K).symm (e i)
  have hf : Function.Injective f := by
    intro i j h
    have h' : e i = e j := (AlgHom.liftEquiv A K E K).symm.injective h
    let t : Fin n → K := fun k ↦ if k = i then 1 else 0
    have ht : d (d.symm t) i = d (d.symm t) j := DFunLike.congr_fun h' (d.symm t)
    rw [d.apply_symm_apply] at ht
    by_contra hij
    simp only [t, ite_eq_left rfl, ite_eq_right (Ne.symm hij), one_ne_zero] at ht
  have h : (1 : K) ⊗ₜ[A] b = ∑ i, f i b • fibreIdem (f i) := by
    apply d.injective
    funext j
    change e j _ = e j _
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, (fibreIdem_value (e j) (f j)).mpr rfl, smul_eq_mul, mul_one]
      exact (AlgHom.liftEquiv_symm_apply (e j) b).symm
    · intro i _ hij
      have hne : e j (fibreIdem (f i)) ≠ 1 :=
        mt (fibreIdem_value _ _).mp (fun h ↦ hij (hf h))
      have hd : IsIdempotentElem (fibreIdem (f i)) := isIdempotentElem_equalizerIdempotent _ _
      rw [map_smul, (hd.map (e j)).eq_zero_or_one.resolve_right hne, smul_zero]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  refine ⟨n, f, ?_⟩
  have he := congrArg (extendFunctional K l) h
  rw [extendFunctional_tmul, mul_one, map_sum] at he
  exact he.trans (Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, weight_value, smul_eq_mul, map_mul])

end FibreBounds

section FiniteTest

open Huber
open scoped Pointwise

variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier}
    {E : Type u} [CommRing E] [Algebra S.carrier E] [Module.Finite S.carrier E]
    [Algebra.Etale S.carrier E] [TopologicalSpace E] [IsModuleTopology S.carrier E]
    [IsTopologicalRing E] [IsTateRing E]

private theorem fibre_bound_field {L : Type u} [NormedField L] [Algebra S.carrier L]
    [IsAlgClosed L] [IsUltrametricDist L] (hc : Continuous (algebraMap S.carrier L))
    (l : E →ₗ[S.carrier] S.carrier) (a : S.carrier)
    (ha : algebraMap S.carrier E a * diagonalWeight l ∈ powerBoundedSubring E)
    {b : E} (hb : b ∈ powerBoundedSubring E) :
    ‖algebraMap S.carrier L (a * l b)‖ ≤ 1 := by
  obtain ⟨n, f, hf⟩ := fibre_sum (K := L) l b
  rw [map_mul, hf, Finset.mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
  have hf' : Continuous (f i).toRingHom := by
    refine IsModuleTopology.continuous_of_ringHom (R := S.carrier) _ ?_
    exact hc.congr fun x ↦ ((f i).commutes x).symm
  have h : IsPowerBounded (f i (b * (algebraMap S.carrier E a * diagonalWeight l))) :=
    (mem_powerBoundedSubring.mp (mul_mem hb ha)).map_of_isTateRing hf'.continuousAt
  rw [map_mul, ← (f i).commutes a, mul_left_comm, ← map_mul, ← map_mul]
  exact isPowerBounded_iff_norm_le_one.mp h

private theorem fibre_bound (hρ : 0 < ρ) (hρ' : ρ < 1)
    (l : E →ₗ[S.carrier] S.carrier) (a : S.carrier)
    (ha : algebraMap S.carrier E a * diagonalWeight l ∈ powerBoundedSubring E)
    {b : E} (hb : b ∈ powerBoundedSubring E) (x : RankOneSpectrum S ϖ ρ) :
    x.seminorm (a * l b) ≤ 1 := by
  let K := x.CompletedResidueField
  have hn : ∃ t : K, 1 < ‖t‖ :=
    ⟨(x.residueMap ϖ)⁻¹, by
      rw [norm_inv, x.norm_residueMap, x.normalized]
      exact (one_lt_inv₀ hρ).2 hρ'⟩
  let _ : NontriviallyNormedField K := .mk hn
  have : IsUltrametricDist K := x.isUltrametricDist_completedResidueField
  let L := AlgebraicClosure K
  let _ : NormedField L := spectralNorm.normedField K L
  let _ : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let _ : Algebra S.carrier L := ((algebraMap K L).comp x.residueMap).toAlgebra
  have he (r) : algebraMap S.carrier L r = algebraMap K L (x.residueMap r) := rfl
  have hc : Continuous (algebraMap S.carrier L) :=
    (continuous_algebraMap K L).comp x.continuous_residueMap
  have : IsUltrametricDist L := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ ?_
    rw [← map_natCast (algebraMap S.carrier L), he, norm_algebraMap', x.norm_residueMap]
    exact x.le_one_on_plus _ (natCast_mem S.plus n)
  have h := fibre_bound_field hc l a ha hb
  rwa [he, norm_algebraMap', x.norm_residueMap] at h

-- A single power of ϖ makes the diagonal weight power-bounded. The fibre
-- estimate then bounds the scaled coordinate at every point of the spectrum.
private theorem coordinate_bounded (hϖ : IsPseudoUniformizer ϖ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (l : E →ₗ[S.carrier] S.carrier) :
    Huber.IsBounded (l '' (powerBoundedSubring E : Set E)) := by
  have hi := continuous_algebraMap S.carrier E
  have ht := ((hϖ.isTopologicallyNilpotent.map hi).mul_const (diagonalWeight l))
  rw [zero_mul] at ht
  obtain ⟨N, hN⟩ := (ht.eventually_mem ((isOpen_powerBoundedSubring E).mem_nhds (zero_mem _))).exists
  have ha : algebraMap S.carrier E (ϖ ^ N) * diagonalWeight l ∈ powerBoundedSubring E := by
    rw [map_pow]
    exact hN
  have hs := (normalizedSpectralNorm_spec S ϖ hϖ.isUnit hϖ.isTopologicallyNilpotent
    ρ hρ hρ').2.2.2.2.2.2.2
  obtain ⟨ε, hε, hsub⟩ := (hs S.plus).mp (S.isOpen_plus.mem_nhds S.plus.zero_mem)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hρ'
  obtain ⟨u, hu⟩ := (hϖ.isUnit.pow m).mul (hϖ.isUnit.pow N)
  have hb : Huber.IsBounded (S.plus : Set S.carrier) :=
    IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded
  refine ((isBounded_singleton (↑u⁻¹ : S.carrier)).mul hb).subset ?_
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨_, rfl, u.val * l b, hsub ?_, u.inv_mul_cancel_left _⟩
  rw [Set.mem_ofPred_eq, hu, mul_assoc]
  refine lt_of_le_of_lt (Real.iSup_le (f := fun x : RankOneSpectrum S ϖ ρ ↦
      x.seminorm (ϖ ^ m * (ϖ ^ N * l b))) ?_ (pow_nonneg hρ.le m)) hm
  intro x
  rw [map_mul, map_pow, x.normalized]
  exact mul_le_of_le_one_right (pow_nonneg hρ.le _) (fibre_bound hρ hρ' l _ ha hb x)

/-
The finite sum in algebra_uniform and the pair of definition below adapt
TauCeti/RingTheory/Huber/ModuleTopology/Uniform.lean and FiniteAlgebra.lean, respectively.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

private theorem algebra_uniform (hϖ : IsPseudoUniformizer ϖ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsUniform E := by
  have : Module.FinitePresentation S.carrier E :=
    .of_finite_of_finitePresentation S.carrier E
  have : Module.Projective S.carrier E := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, s, _, _, hfs⟩ := Module.Finite.exists_comp_eq_id_of_projective S.carrier E
  let D (i : Fin n) := (LinearMap.proj i ∘ₗ s) '' (powerBoundedSubring E : Set E)
  have hD (i) : Huber.IsBounded (D i) :=
    coordinate_bounded hϖ hρ hρ' (LinearMap.proj i ∘ₗ s)
  have hB : Huber.IsBounded (⋃ i : Fin n, algebraMap S.carrier E '' D i * {f (Pi.single i 1)}) :=
    isBounded_iUnion fun i ↦ ((hD i).image_of_isTateRing
      (continuous_algebraMap S.carrier E).continuousAt).mul (isBounded_singleton _)
  refine isUniform_iff_isBounded_powerBoundedSubring.mpr (hB.addSubgroupClosure.subset ?_)
  intro b hb
  have hsum : b = ∑ i, s b i • f (Pi.single i 1) := by
    have h' : f (s b) = b := LinearMap.congr_fun hfs b
    conv_lhs => rw [← h', ← Finset.univ_sum_single (s b)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsum]
  refine sum_mem fun i _ ↦ AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  rw [Algebra.smul_def]
  exact Set.mul_mem_mul ⟨_, ⟨b, hb, rfl⟩, rfl⟩ rfl

end FiniteTest

section FiniteAlgebraTopology

open Filter Topology Pointwise TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [Algebra A B] [TopologicalSpace B] [IsModuleTopology A B]
  [Module.Finite A B]

/-- **Pairs of definition of a finite algebra.** For every pair of definition `(A₀, I)` of `A`, a
finite `A`-algebra `B` with its natural topology has a pair of definition `(B₀, J)` whose ring of
definition contains the image of `A₀` and is integral over `A₀`. It is the multiplier ring of a
finitely generated spanning lattice containing `1`, with the extension of `I` to it. -/
private theorem exists_pairOfDefinition_isIntegral (P : PairOfDefinition A) :
    ∃ Q : PairOfDefinition B,
      (∀ a ∈ P.ringOfDefinition, algebraMap A B a ∈ Q.ringOfDefinition) ∧
        ∀ b ∈ Q.ringOfDefinition, IsIntegral P.ringOfDefinition b := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  -- the lattice `M₀`: the `A₀`-span of `1` and a finite set spanning `B` over `A`
  set T : Set B := insert 1 (s : Set B)
  have hT : T.Finite := (s.finite_toSet.insert 1)
  set M₀ : Submodule P.ringOfDefinition B := Submodule.span P.ringOfDefinition T
  have h1 : (1 : B) ∈ M₀ := Submodule.subset_span (Set.mem_insert 1 _)
  have hspan : Submodule.span A (M₀ : Set B) = ⊤ := by
    rw [Submodule.span_span_of_tower, eq_top_iff, ← hs]
    exact Submodule.span_mono (Set.subset_insert 1 _)
  have hbasis := P.hasBasis_nhds_zero_idealOfDefinition_pow_smul (Submodule.fg_span hT) hspan
  -- a power of `I` carries `M₀ * M₀` into `M₀`, so `Iʲ • M₀ ⊆ B₀`
  have hfg : (M₀ * M₀).FG := by
    rw [Submodule.span_mul_span]
    exact Submodule.fg_span (hT.mul hT)
  obtain ⟨j, hj⟩ := P.exists_pow_smul_le M₀ hfg
    (by simp only [hspan, Submodule.top_coe, Set.subset_univ])
  -- `B₀` is the underlying subring of the left order `O_l(M₀)`
  set B₀ := M₀.leftOrder.toSubring
  have hjB₀ := Submodule.smul_subset_leftOrder hj
  set J : Ideal M₀.leftOrder := P.idealOfDefinition.map (algebraMap _ M₀.leftOrder)
  refine ⟨{ ringOfDefinition := B₀
            isOpen_ringOfDefinition := B₀.toAddSubgroup.isOpen_of_mem_nhds
              (mem_of_superset (hbasis.mem_of_mem (i := j) trivial) hjB₀)
            idealOfDefinition := J
            fg_idealOfDefinition := P.fg_idealOfDefinition.map _
            isAdic_idealOfDefinition := isAdic_iff.mpr ⟨fun n ↦ ?_, fun U hU ↦ ?_⟩ },
    fun a ha ↦ M₀.leftOrder.algebraMap_mem ⟨a, ha⟩,
    fun b hb ↦ (Submodule.fg_span hT).isIntegral_of_mem_multiplierRing h1
      (by rwa [← Submodule.toSubring_leftOrder])⟩
  · -- `Jⁿ` contains the neighbourhood `I^(n + j) • M₀` of `0`
    refine (J ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hmem := continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (hbasis.mem_of_mem (i := n + j) trivial) (x := (0 : B₀))
    refine mem_of_superset hmem fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Submodule.smul_subset_coe_map_pow hjB₀ n hx
    rwa [← Subtype.ext hxy]
  · -- `Jⁿ` lies in `Iⁿ • M₀`, which lies in any given neighbourhood of `0` for large `n`
    rw [nhds_induced, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨n, -, hn⟩ := hbasis.mem_iff.mp hV
    exact ⟨n, fun x hx ↦ hVU (hn (Submodule.coe_map_pow_subset h1 _ n ⟨x, hx, rfl⟩))⟩

end FiniteAlgebraTopology

section FiniteSpectrum

open Huber

variable {B : Type u} [CommRing B] {S : UniformTateTest B} {ϖ : S.carrier}
    {E : Type u} [CommRing E] [Algebra S.carrier E]

-- The finite étale algebra is a topological retract of a finite free module.
private theorem complete_finite (S : UniformTateTest B) (E : Type u) [CommRing E]
    [Algebra S.carrier E] [Module.Finite S.carrier E] [Algebra.Etale S.carrier E]
    [UniformSpace E] [IsUniformAddGroup E] [IsModuleTopology S.carrier E] :
    T2Space E ∧ CompleteSpace E := by
  have : Module.FinitePresentation S.carrier E :=
    .of_finite_of_finitePresentation S.carrier E
  have : Module.Projective S.carrier E := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, f, g, -, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective S.carrier E
  have cg := IsModuleTopology.continuous_of_linearMap g
  have cf := IsModuleTopology.continuous_of_linearMap f
  refine ⟨.of_injective_continuous hg cg, ⟨fun {l} hl ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := CompleteSpace.complete
    (hl.map (uniformContinuous_of_continuousAt_zero g cg.continuousAt))
  have ht : Tendsto g l (𝓝 x) := hx
  exact ⟨f x, ((cf.tendsto x).comp ht).congr (fun b ↦ LinearMap.congr_fun hfg b)⟩

private theorem norm_continuous_of_base {A R D : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace R]
    [IsModuleTopology A R]
    [d : SeminormedRing D] (f : R →+* D) (h : Continuous fun a ↦ ‖f (algebraMap A R a)‖) :
    Continuous fun r ↦ ‖f r‖ := by
  have hf : Continuous f := by
    refine IsModuleTopology.continuous_of_ringHom (R := A) f ?_
    refine continuous_of_continuousAt_zero _ ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hc := h.tendsto 0
    simp only [map_zero, norm_zero] at hc
    exact hc
  exact hf.norm

variable [TopologicalSpace E] [IsModuleTopology S.carrier E]

private theorem over_continuous (y : RankOneSpectrumOver S ϖ ρ E) :
    Continuous y.seminorm := by
  let r : RingSeminorm E :=
    { y.seminorm.toAddGroupSeminorm with mul_le' := fun a b ↦ (map_mul y.seminorm a b).le }
  exact norm_continuous_of_base (A := S.carrier) (d := r.toSeminormedRing) (RingHom.id E)
    y.continuous_comap

private theorem over_bounded (hϖ : IsPseudoUniformizer ϖ)
    (hρ : 0 < ρ) (hi : Continuous (algebraMap S.carrier E))
    (y : RankOneSpectrumOver S ϖ ρ E) (x : E) (hx : IsPowerBounded x) :
    y.seminorm x ≤ 1 := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ρ) h
  have ht := (hx.pow n).isTopologicallyNilpotent_mul (hϖ.map hi).isTopologicallyNilpotent
  have hc := ((over_continuous y).tendsto 0).comp ht
  rw [map_zero] at hc
  obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [Function.comp_apply, map_pow, map_mul, map_pow, y.normalized] at hk
  exact hk.not_ge (one_le_pow₀ ((div_lt_iff₀ hρ).mp hn).le)

private theorem finite_topology (S : UniformTateTest B) (E : Type u) [CommRing E]
    [Algebra S.carrier E] [Module.Finite S.carrier E] [TopologicalSpace E]
    [IsModuleTopology S.carrier E] [IsTopologicalRing E] :
    letI := ((algebraMap S.carrier E).comp S.plus.subtype).toAlgebra
    IsTateRing E ∧ IsOpen ((integralClosure S.plus E).toSubring : Set E) := by
  let := ((algebraMap S.carrier E).comp S.plus.subtype).toAlgebra
  have hb : Huber.IsBounded (S.plus : Set S.carrier) :=
    IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded
  obtain ⟨D, hD⟩ := exists_pairOfDefinition_ringOfDefinition_eq S.plus S.isOpen_plus hb
  obtain ⟨Q, _, hQ⟩ := exists_pairOfDefinition_isIntegral (B := E) D
  have : IsHuberRing E := ⟨⟨Q⟩⟩
  refine ⟨IsTateRing.of_continuous (A := S.carrier) (φ := algebraMap S.carrier E)
    (continuous_algebraMap S.carrier E), ?_⟩
  refine AddSubgroup.isOpen_mono (H₁ := Q.ringOfDefinition.toAddSubgroup)
    (H₂ := (integralClosure S.plus E).toSubring.toAddSubgroup) ?_ Q.isOpen_ringOfDefinition
  intro b hb
  exact (hQ b hb).map_of_comp_eq (Subring.inclusion hD.le) (RingHom.id E) rfl

private theorem finite_plus (S : UniformTateTest B) (E : Type u) [CommRing E]
    [Algebra S.carrier E] [TopologicalSpace E] [IsModuleTopology S.carrier E]
    [IsTopologicalRing E] [IsTateRing E] :
    letI := ((algebraMap S.carrier E).comp S.plus.subtype).toAlgebra
    (integralClosure S.plus E).toSubring ≤ powerBoundedSubring E := by
  let := ((algebraMap S.carrier E).comp S.plus.subtype).toAlgebra
  let i : S.plus →+* powerBoundedSubring E :=
    (algebraMap S.plus E).codRestrict _ fun a ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp (S.le_powerBounded a.property)).map_of_isTateRing
        (continuous_algebraMap S.carrier E).continuousAt)
  intro b hb
  exact mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral
    (IsIntegral.map_of_comp_eq i (RingHom.id E) rfl ((mem_integralClosure_iff _ _).mp hb)))

private theorem moduleTopology_base (A E : Type u) [CommRing A] [CommRing E]
    [Algebra A E] [TopologicalSpace A] [TopologicalSpace E] [IsModuleTopology A E] :
    letI := (algebraMap A E).toAlgebra
    IsModuleTopology A E := by
  rw [toAlgebra_algebraMap]
  infer_instance

end FiniteSpectrum

/-- Paper: Complete IV.1.5.1, p. 389. The finite étale algebra of J gives an affinoid test. -/
theorem graphAffinoid_nonempty (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Nonempty (P.GraphAffinoid U ρ) := by
  let S := U.test
  let E : Type u := (P.J U).alg.obj
  let m := algebraMap S.carrier E
  let := moduleTopology S.carrier E
  have : IsModuleTopology S.carrier E := ⟨rfl⟩
  have : IsTopologicalRing E := IsModuleTopology.isTopologicalRing S.carrier E
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  obtain ⟨hT, hC⟩ := complete_finite S E
  let := (m.comp S.plus.subtype).toAlgebra
  obtain ⟨hTate, hO⟩ := finite_topology S E
  have hϖ : Huber.IsPseudoUniformizer (U.pt.coord 1) :=
    Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩
  have : Huber.IsUniform E := algebra_uniform (E := E) hϖ hρ hρ'
  have hp (a : S.carrier) (ha : a ∈ S.plus) : m a ∈ (integralClosure S.plus E).toSubring :=
    (mem_integralClosure_iff _ _).mpr (isIntegral_algebraMap (x := (⟨a, ha⟩ : S.plus)))
  let Z : UniformTateTest (𝓞 H) :=
    { carrier := E, plus := (integralClosure S.plus E).toSubring, isOpen_plus := hO
      le_powerBounded := finite_plus S E
      isIntegrallyClosed_plus := fun b hb ↦ by
        obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hb
        exact y.property
      algebraMapB := m.comp S.algebraMapB
      map_mem_plus := fun b ↦ hp _ (S.map_mem_plus b) }
  let φ : S ⟶ Z := ⟨m, continuous_algebraMap S.carrier E, hp, rfl⟩
  let T : TestOverX M := ⟨Z, U.pt.map φ⟩
  let p : U ⟶ T := ⟨φ, rfl⟩
  let e : RankOneSpectrum Z (T.pt.coord 1) ρ ≃ RankOneSpectrumOver S (U.pt.coord 1) ρ E :=
    { toFun := fun x ↦ ⟨x.seminorm, x.continuous_seminorm.comp φ.continuous_toRingHom,
        fun a ha ↦ x.le_one_on_plus _ (hp a ha), x.normalized⟩
      invFun := fun y ↦ ⟨y.seminorm, over_continuous y, fun b hb ↦
        over_bounded hϖ hρ φ.continuous_toRingHom y b
          (Huber.mem_powerBoundedSubring.mp (Z.le_powerBounded hb)), y.normalized⟩
      left_inv := fun _ ↦ RankOneSpectrum.ext rfl
      right_inv := fun _ ↦ RankOneSpectrumOver.ext rfl }
  let j := @AlgEquiv.ofCommutes S.carrier E E _ _ _ (inferInstance : Algebra S.carrier E)
    m.toAlgebra (RingEquiv.refl E) (fun _ ↦ rfl)
  let sp : RankOneSpectrum Z (T.pt.coord 1) ρ ≃ₜ RankOneSpectrumOver S (U.pt.coord 1) ρ E :=
    ⟨e, continuous_induced_rng.mpr continuous_induced_dom,
      continuous_induced_rng.mpr continuous_induced_dom⟩
  exact ⟨⟨T, p, j, moduleTopology_base S.carrier E, fun _ ↦ mem_integralClosure_iff _ _,
    sp, fun _ _ ↦ rfl⟩⟩

section

open Polynomial in
/-- A monic relation bounds the value of an integral element by the values of its coefficients. -/
private theorem integral_seminorm_bound {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]
    (p : A[X]) (hp : p.Monic) {a : E} (ha : aeval a p = 0) (q : MulRingSeminorm E) :
    q a ≤ max 1 (∑ i ∈ Finset.range p.natDegree, q (algebraMap A E (p.coeff i))) := by
  by_cases hle : q a ≤ 1
  · exact hle.trans (le_max_left _ _)
  have hpos : 1 < q a := lt_of_not_ge hle
  have hsum := ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, hp, one_smul,
    add_eq_zero_iff_eq_neg] at hsum
  simp only [Algebra.smul_def] at hsum
  have hterm (i : ℕ) (hi : i ∈ Finset.range p.natDegree) :
      q (algebraMap A E (p.coeff i) * a ^ i) ≤
        q (algebraMap A E (p.coeff i)) * q a ^ (p.natDegree - 1) := by
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hpos.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
      (apply_nonneg q _)
  have hbound := (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q)
    (Finset.range p.natDegree) (fun i ↦ algebraMap A E (p.coeff i) * a ^ i)).trans
    (Finset.sum_le_sum hterm)
  rw [hsum, map_neg_eq_map, map_pow, ← Finset.sum_mul] at hbound
  by_cases hd : p.natDegree = 0
  · rw [hd, pow_zero, Finset.range_zero, Finset.sum_empty, zero_mul] at hbound
    exact (one_pos.not_ge hbound).elim
  · have hs : p.natDegree = p.natDegree - 1 + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)).symm
    conv_lhs at hbound => rw [hs, pow_succ, mul_comm]
    exact (le_of_mul_le_mul_right hbound (pow_pos (zero_lt_one.trans hpos) _)).trans
      (le_max_right _ _)

/-- Compactness follows from the closed seminorm equations and coordinatewise integral bounds. -/
private theorem compactSpace_spectrumOver {B E : Type u} [CommRing B] [CommRing E]
    {S : UniformTateTest B} [Algebra S.carrier E] [Module.Finite S.carrier E]
    {ϖ : S.carrier} [CompactSpace (RankOneSpectrum S ϖ ρ)] :
    CompactSpace (RankOneSpectrumOver S ϖ ρ E) := by
  let e : RankOneSpectrumOver S ϖ ρ E → E → ℝ := fun x a ↦ x.seminorm a
  let b : RankOneSpectrum S ϖ ρ → S.carrier → ℝ := fun x a ↦ x.seminorm a
  let restrict : (E → ℝ) → (S.carrier → ℝ) := fun f a ↦ f (algebraMap S.carrier E a)
  have he : Topology.IsInducing e := ⟨rfl⟩
  have hb : IsCompact (Set.range b) := isCompact_range continuous_induced_dom
  have hrange : Set.range e = {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ a c, f (a * c) = f a * f c) ∧
      (∀ a c, f (a + c) ≤ f a + f c) ∧ (∀ a, f (-a) = f a) ∧ restrict f ∈ Set.range b} := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨map_zero x.seminorm, map_one x.seminorm, map_mul x.seminorm,
        map_add_le_add x.seminorm, map_neg_eq_map x.seminorm, x.basePoint, rfl⟩
    · rintro ⟨h0, h1, hm, ha, hn, x, hx⟩
      let q : MulRingSeminorm E :=
        { toFun := f, map_zero' := h0, add_le' := ha, neg' := hn, map_one' := h1, map_mul' := hm }
      have hq : (fun a ↦ q (algebraMap S.carrier E a)) = fun a ↦ x.seminorm a := hx.symm
      exact ⟨⟨q, hq.symm ▸ x.continuous_seminorm, fun a ha ↦
        (congrFun hq a).trans_le (x.le_one_on_plus a ha),
        (congrFun hq ϖ).trans x.normalized⟩, rfl⟩
  have hclosed : IsClosed (Set.range e) := by
    rw [hrange]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    have hc (a : E) : Continuous fun f : E → ℝ ↦ f a := continuous_apply a
    refine (isClosed_eq (hc 0) continuous_const).inter <|
      (isClosed_eq (hc 1) continuous_const).inter <| IsClosed.inter ?_ <|
      IsClosed.inter ?_ <| IsClosed.inter ?_ (hb.isClosed.preimage (continuous_pi fun _ ↦ hc _))
    · exact isClosed_iInter fun a ↦ isClosed_iInter fun c ↦ isClosed_eq (hc _) ((hc a).mul (hc c))
    · exact isClosed_iInter fun a ↦ isClosed_iInter fun c ↦ isClosed_le (hc _) ((hc a).add (hc c))
    · exact isClosed_iInter fun a ↦ isClosed_eq (hc _) (hc a)
  have hbdd (a : S.carrier) : ∃ C : ℝ, ∀ x : RankOneSpectrum S ϖ ρ, x.seminorm a ≤ C := by
    have h : Continuous fun x : RankOneSpectrum S ϖ ρ ↦ x.seminorm a :=
      (continuous_apply a).comp continuous_induced_dom
    obtain ⟨C, hC⟩ := (isCompact_range h).bddAbove
    exact ⟨C, fun x ↦ hC (Set.mem_range_self x)⟩
  choose C hC using hbdd
  have hcoord (a : E) : ∃ c : ℝ, ∀ x : RankOneSpectrumOver S ϖ ρ E, x.seminorm a ≤ c := by
    obtain ⟨p, hp, ha⟩ := Algebra.IsIntegral.isIntegral (R := S.carrier) a
    refine ⟨max 1 (∑ i ∈ Finset.range p.natDegree, C (p.coeff i)), fun x ↦ ?_⟩
    exact (integral_seminorm_bound p hp ha x.seminorm).trans <|
      max_le_max le_rfl (Finset.sum_le_sum fun i _ ↦ hC (p.coeff i) x.basePoint)
  choose c hc using hcoord
  have hsub : Set.range e ⊆ Set.univ.pi fun a ↦ Set.Icc 0 (c a) := by
    rintro _ ⟨x, rfl⟩ a -
    exact ⟨apply_nonneg x.seminorm a, hc a x⟩
  rw [← isCompact_univ_iff, he.isCompact_iff, Set.image_univ]
  exact (isCompact_univ_pi fun a ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

end

/-- Paper: Complete IV.1.5.1, p. 389. Compactness for the normalized spectrum of J. -/
theorem graph_spectrum_compact (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    CompactSpace (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) := by
  have : CompactSpace (RankOneSpectrum U.test (U.pt.coord 1) ρ) :=
    RankOneSpectrum.compactSpace_rankOneSpectrum
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩) hρ hρ'
  exact compactSpace_spectrumOver

/-- Paper: Complete IV.1.5.1, p. 389. Hausdorffness in the evaluation topology. -/
theorem graph_spectrum_hausdorff :
    T2Space (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) := by
  let e : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj →
      (P.J U).alg.obj → ℝ := fun x a ↦ x.seminorm a
  have hi : Topology.IsInducing e := ⟨rfl⟩
  have hinj : Function.Injective e := fun x y h ↦
    RankOneSpectrumOver.ext (DFunLike.coe_injective h)
  exact (⟨hi, hinj⟩ : Topology.IsEmbedding e).t2Space

section ChartComparison

variable {P U} {T : TestOverX M}

-- Naturality of the representing bijection on the coefficient generators.
private theorem changeCover_tmul {S T : TestOverX M} (f : S ⟶ T)
    (b : T.test.carrier) (s : (C.Y.cover.alg S).obj) :
    letI := f.hom.toRingHom.toAlgebra
    baseChangeHom M f (C.Y.cover.pullbackMap f) (C.Y.cover.pullbackMap_algebraMap f)
        (b ⊗ₜ[S.test.carrier] s) =
      algebraMap T.test.carrier (C.Y.cover.alg T).obj b * C.Y.cover.pullbackMap f s := by
  let : Algebra S.test.carrier T.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra S.test.carrier (C.Y.cover.alg T).obj :=
    ((algebraMap T.test.carrier (C.Y.cover.alg T).obj).comp f.hom.toRingHom).toAlgebra
  have : IsScalarTower S.test.carrier T.test.carrier (C.Y.cover.alg T).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private theorem points_postcomp {S T V : TestOverX M} (f : S ⟶ T) (g : T ⟶ V)
    (a : letI := f.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] T.test.carrier)
    (s : P.P.V.unop.obj) :
    letI := T.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    letI := f.hom.toRingHom.toAlgebra
    letI := (f ≫ g).hom.toRingHom.toAlgebra
    let g' : T.test.carrier →ₐ[S.test.carrier] V.test.carrier :=
      { g.hom.toRingHom with commutes' := fun _ ↦ rfl }
    C.Y.cover.pullbackMap g ((P.J S).points f a (1 ⊗ₜ[𝓞 H] s)) =
      (P.J S).points (f ≫ g) (g'.comp a) (1 ⊗ₜ[𝓞 H] s) := by
  let : Algebra (𝓞 H) S.test.carrier := S.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) T.test.carrier := T.test.algebraMapB.toAlgebra
  let : Algebra (𝓞 H) V.test.carrier := V.test.algebraMapB.toAlgebra
  let : Algebra S.test.carrier T.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra S.test.carrier V.test.carrier := (f ≫ g).hom.toRingHom.toAlgebra
  let g' : T.test.carrier →ₐ[S.test.carrier] V.test.carrier :=
    { g.hom.toRingHom with commutes' := fun _ ↦ rfl }
  dsimp only
  rw [(P.J S).points_spec f a s, (P.J S).points_spec (f ≫ g) (g'.comp a) s,
    ← (P.J S).natural g' a s]
  generalize (P.J S).classify T.test.carrier a
    (1 ⊗ₜ[S.test.carrier] (1 ⊗ₜ[𝓞 H] s)) = e
  induction e using TensorProduct.inductionOn with
  | tmul b e =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, changeCover_tmul, changeCover_tmul,
        map_mul]
      exact congrArg₂ (· * ·)
        (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap g) b)
        (RingHom.congr_fun (C.Y.cover.pullbackMap_comp f g) e).symm
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem coeffIso_ext {R S B E : Type*} [CommRing R] [CommRing S] [CommRing B]
    [CommRing E] [Algebra R S] [Algebra R B] [Algebra S E]
    {f g : S ⊗[R] B ≃ₐ[S] E} (h : ∀ b, f (1 ⊗ₜ[R] b) = g (1 ⊗ₜ[R] b)) : f = g := by
  refine AlgEquiv.ext fun x ↦ TensorProduct.inductionOn x ?_ ?_
  · intro s b
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, h]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private theorem points_maps_eq_iff {S V : TestOverX M} (f g : S ⟶ V) (h : f = g)
    (a : letI := f.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier)
    (b : letI := g.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier) :
    letI := V.test.algebraMapB.toAlgebra
    (∀ e, a e = b e) ↔
      ∀ s : P.P.V.unop.obj, (P.J S).points f a (1 ⊗ₜ[𝓞 H] s) =
        (P.J S).points g b (1 ⊗ₜ[𝓞 H] s) := by
  subst g
  let : Algebra (𝓞 H) V.test.carrier := V.test.algebraMapB.toAlgebra
  let : Algebra S.test.carrier V.test.carrier := f.hom.toRingHom.toAlgebra
  exact ⟨fun h s ↦ congrArg (fun a ↦ (P.J S).points f a (1 ⊗ₜ[𝓞 H] s)) (AlgHom.ext h),
    fun h ↦ DFunLike.congr_fun ((P.J S).points f |>.injective (coeffIso_ext h))⟩

private theorem points_agree_iff {S T T' V : TestOverX M} {f : S ⟶ T} {g : T ⟶ V}
    {f' : S ⟶ T'} {g' : T' ⟶ V} (h : f ≫ g = f' ≫ g')
    (a : letI := f.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] T.test.carrier)
    (b : letI := f'.hom.toRingHom.toAlgebra; (P.J S).alg.obj →ₐ[S.test.carrier] T'.test.carrier) :
    letI := T.test.algebraMapB.toAlgebra
    letI := T'.test.algebraMapB.toAlgebra
    (∀ e, g.hom.toRingHom (a e) = g'.hom.toRingHom (b e)) ↔
      ∀ s : P.P.V.unop.obj,
        C.Y.cover.pullbackMap g ((P.J S).points f a (1 ⊗ₜ[𝓞 H] s)) =
          C.Y.cover.pullbackMap g' ((P.J S).points f' b (1 ⊗ₜ[𝓞 H] s)) := by
  let : Algebra S.test.carrier T.test.carrier := f.hom.toRingHom.toAlgebra
  let : Algebra S.test.carrier T'.test.carrier := f'.hom.toRingHom.toAlgebra
  let a' : letI := (f ≫ g).hom.toRingHom.toAlgebra
      (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier := by
    let : Algebra S.test.carrier V.test.carrier := (f ≫ g).hom.toRingHom.toAlgebra
    exact { toRingHom := g.hom.toRingHom.comp a.toRingHom
            commutes' := fun b ↦ congrArg g.hom.toRingHom (a.commutes b) }
  let b' : letI := (f' ≫ g').hom.toRingHom.toAlgebra
      (P.J S).alg.obj →ₐ[S.test.carrier] V.test.carrier := by
    let : Algebra S.test.carrier V.test.carrier := (f' ≫ g').hom.toRingHom.toAlgebra
    exact { toRingHom := g'.hom.toRingHom.comp b.toRingHom
            commutes' := fun r ↦ congrArg g'.hom.toRingHom (b.commutes r) }
  refine (points_maps_eq_iff _ _ h a' b').trans ?_
  exact forall_congr' fun s ↦
    ⟨fun hs ↦ (points_postcomp f g a s).trans (hs.trans (points_postcomp f' g' b s).symm),
      fun hs ↦ (points_postcomp f g a s).symm.trans (hs.trans (points_postcomp f' g' b s))⟩

-- Extend the base evaluation isometrically to the completed residue field.
private theorem extendResidue {B K : Type*} [CommRing B] [NormedField K] [CompleteSpace K]
    {S : UniformTateTest B} {ϖ : S.carrier} {ρ : ℝ}
    (x : RankOneSpectrum S ϖ ρ) (f : S.carrier →+* K)
    (hf : ∀ a, ‖f a‖ = x.seminorm a) :
    ∃ g : x.CompletedResidueField →+* K,
      Isometry g ∧ ∀ a, g (x.residueMap a) = f a := by
  have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
  let R := S.carrier ⧸ x.kerIdeal
  let p : S.carrier →+* R := Ideal.Quotient.mk _
  let q : R →+* K := Ideal.Quotient.lift x.kerIdeal f
    (fun a ha ↦ norm_eq_zero.mp ((hf a).trans ((x.mem_kerIdeal_iff a).mp ha)))
  have hq (a : S.carrier) : q (p a) = f a := Ideal.Quotient.lift_mk _ _ _
  have hqi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    intro ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (x.mem_kerIdeal_iff a).mpr
    rw [← hf, ← hq, ha, norm_zero]
  let F := FractionRing R
  let qF : F →+* K := IsFractionRing.lift hqi
  have hqF (a : S.carrier) : qF (algebraMap R F (p a)) = f a :=
    (IsFractionRing.lift_algebraMap hqi _).trans (hq a)
  have hn (v : F) : ‖qF v‖ = x.residueAbs v := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [map_div₀, norm_div, map_div₀, hqF, hqF, hf, hf,
      x.residueAbs_apply, x.residueAbs_apply]
  let g₀ : WithAbs x.residueAbs →+* K := qF.comp (WithAbs.equiv _).toRingHom
  have hg₀ : Isometry g₀ := (AddMonoidHomClass.isometry_iff_norm g₀).mpr fun a ↦
    (hn a.ofAbs).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm
  let j : WithAbs x.residueAbs →+* x.CompletedResidueField :=
    x.residueFracMap.comp (WithAbs.equiv _).toRingHom
  have hj : Isometry j := (AddMonoidHomClass.isometry_iff_norm j).mpr fun a ↦
    (x.norm_residueFracMap a.ofAbs).trans (WithAbs.norm_eq_apply_ofAbs _ _).symm
  have hd : DenseRange j := by
    show Dense (Set.range (x.residueFracMap ∘ WithAbs.equiv x.residueAbs))
    rw [(WithAbs.equiv x.residueAbs).surjective.range_comp]
    exact x.denseRange_residueFracMap
  let g := IsDenseInducing.extendRingHom hj.isUniformInducing hd hg₀.uniformContinuous
  have hgc := IsDenseInducing.continuous_extendRingHom hj.isUniformInducing hd hg₀.uniformContinuous
  have hspec := IsDenseInducing.extendRingHom_eq hj.isUniformInducing hd hg₀.uniformContinuous
  refine ⟨g, (AddMonoidHomClass.isometry_iff_norm g).mpr ?_, fun a ↦ ?_⟩
  · have h : (fun a ↦ ‖g a‖) = (fun a ↦ ‖a‖) :=
      hd.equalizer (continuous_norm.comp hgc) continuous_norm (funext fun a ↦
        (congrArg norm (hspec a)).trans ((hg₀.norm_map_of_map_zero (map_zero g₀) a).trans
          (hj.norm_map_of_map_zero (map_zero j) a).symm))
    exact congrFun h
  · rw [← x.residueFracMap_mk a]
    exact (hspec (WithAbs.toAbs _ (algebraMap R F (p a)))).trans (hqF a)

private theorem extendResidueTest {S T : TestOverX M} (p : S ⟶ T)
    (x : RankOneSpectrum S.test (S.pt.coord 1) ρ)
    (q : RankOneSpectrum T.test (T.pt.coord 1) ρ) (hpos : 0 < ρ) (hlt : ρ < 1)
    (k : x.CompletedResidueField →+* q.CompletedResidueField) (hk : Isometry k)
    (hkbase : ∀ a, k (x.residueMap a) = q.residueMap (p.hom.toRingHom a)) :
    ∃ k' : S.atRankOne x hpos hlt ⟶ T.atRankOne q hpos hlt,
      k'.hom.toRingHom = k ∧ p ≫ T.toRankOne q hpos hlt = S.toRankOne x hpos hlt ≫ k' := by
  let V := T.atRankOne q hpos hlt
  let v := T.toRankOne q hpos hlt
  let K := S.atRankOne x hpos hlt
  let u := S.toRankOne x hpos hlt
  let k₀ : K.test ⟶ V.test :=
    { toRingHom := k
      continuous_toRingHom := hk.continuous
      map_mem_plus := fun a ha ↦ (hk.norm_map_of_map_zero (map_zero k) a).trans_le ha
      commutes := RingHom.ext fun b ↦
        (hkbase (S.test.algebraMapB b)).trans (congrArg q.residueMap (RingHom.congr_fun p.hom.commutes b)) }
  let k' : K ⟶ V := ⟨k₀, PuncturedTowerPoint.ext (funext fun n ↦ by
    have h₁ := congrArg (fun f ↦ f (S.pt.coord n)) (x.residueFieldTestHom_toRingHom hpos hlt)
    have h₂ := congrArg (fun f ↦ f (T.pt.coord n)) (q.residueFieldTestHom_toRingHom hpos hlt)
    exact (congrArg k h₁).trans ((hkbase _).trans
      ((congrArg q.residueMap (congrArg (fun z ↦ z.coord n) p.map_pt)).trans h₂.symm)))⟩
  have hkv : p ≫ v = u ≫ k' :=
    TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦
      (congrArg (fun f ↦ f (p.hom.toRingHom a)) (q.residueFieldTestHom_toRingHom hpos hlt)).trans
        ((hkbase a).symm.trans (congrArg k
          (congrArg (fun f ↦ f a) (x.residueFieldTestHom_toRingHom hpos hlt)).symm))))
  exact ⟨k', rfl, hkv⟩

-- Norms of differences against fractions of base elements distinguish a
-- rational lift, even after extending the complete field.
private theorem ringMaps_eq_of_norms {B E K : Type*} [CommRing B] [CommRing E] [NormedField K]
    {S : UniformTateTest B} {ϖ : S.carrier} {r : ℝ} [Algebra S.carrier E]
    (x : RankOneSpectrum S ϖ r) (f : E →+* K) (a : E →+* x.CompletedResidueField)
    (k : x.CompletedResidueField →+* K) (hk : ∀ y, ‖k y‖ = ‖y‖)
    (hf : ∀ b, f (algebraMap S.carrier E b) = k (x.residueMap b))
    (ha : ∀ b, a (algebraMap S.carrier E b) = x.residueMap b)
    (hn : ∀ e, ‖f e‖ = ‖a e‖) (e : E) : f e = k (a e) := by
  have hc : Continuous k := ((AddMonoidHomClass.isometry_iff_norm k).mpr hk).continuous
  have he : (fun b ↦ ‖f e - k b‖) = (fun b ↦ ‖a e - b‖) := by
    refine x.denseRange_residueFracMap.equalizer (continuous_const.sub hc).norm
      (continuous_const.sub continuous_id).norm (funext fun t ↦ ?_)
    have : IsDomain (S.carrier ⧸ x.kerIdeal) := x.isDomain_quotientKer
    let A := S.carrier ⧸ x.kerIdeal
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective A t
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc' : x.residueMap c ≠ 0 := by
      rw [← x.residueFracMap_mk]
      exact (map_ne_zero x.residueFracMap).mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc)
    have h := hn (e * algebraMap S.carrier E c - algebraMap S.carrier E b)
    simp only [map_sub, map_mul, hf, ha] at h
    have hb := x.residueFracMap_mk b
    have hc := x.residueFracMap_mk c
    simp only [Function.comp_apply, map_div₀]
    rw [show x.residueFracMap (algebraMap A (FractionRing A) (Ideal.Quotient.mk _ b)) =
      x.residueMap b from hb,
      show x.residueFracMap (algebraMap A (FractionRing A) (Ideal.Quotient.mk _ c)) =
        x.residueMap c from hc]
    have h₁ := mul_div_cancel_right₀ (f e) ((map_ne_zero k).mpr hc')
    have h₂ := mul_div_cancel_right₀ (a e) hc'
    calc
      _ = ‖(f e * k (x.residueMap c) - k (x.residueMap b)) / k (x.residueMap c)‖ := by
        rw [sub_div, h₁]
      _ = ‖(a e * x.residueMap c - x.residueMap b) / x.residueMap c‖ := by
        rw [norm_div, norm_div, h, hk]
      _ = _ := by rw [sub_div, h₂]
  have h := congrFun he (a e)
  rw [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
  exact h

private theorem graph_iff_ringMaps {K : Type u} [NormedField K]
    (y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (hx : y.basePoint = x)
    (f : (P.J U).alg.obj →+* K) (k : x.CompletedResidueField →+* K) (hk : ∀ b, ‖k b‖ = ‖b‖)
    (hf : ∀ b, f (algebraMap U.test.carrier (P.J U).alg.obj b) = k (x.residueMap b))
    (hy : ∀ e, ‖f e‖ = y.seminorm e) :
    y ∈ P.graph U hρ hρ' ↔ ∀ e, f e = k (P.prescribedPoint U x hρ hρ' e) := by
  let : Algebra U.test.carrier x.CompletedResidueField := x.residueMap.toAlgebra
  let a := P.prescribedPoint U x hρ hρ'
  constructor
  · rintro ⟨w, hw⟩
    have hwx : w = x := by
      let : Algebra U.test.carrier w.CompletedResidueField := w.residueMap.toAlgebra
      refine RankOneSpectrum.ext (MulRingSeminorm.ext fun b ↦ ?_)
      have hb := (P.prescribedPoint U w hρ hρ').commutes b
      calc
        _ = ‖w.residueMap b‖ := (w.norm_residueMap b).symm
        _ = ‖P.prescribedPoint U w hρ hρ' (algebraMap U.test.carrier (P.J U).alg.obj b)‖ :=
          congrArg norm hb.symm
        _ = y.basePoint.seminorm b :=
          (w.liftPoint_seminorm _ _).symm.trans (congrArg (fun q ↦ q.basePoint.seminorm b) hw)
        _ = _ := congrArg (fun q ↦ q.seminorm b) hx
    subst w
    exact ringMaps_eq_of_norms x f a.toRingHom k hk hf a.commutes fun e ↦
      (hy e).trans ((congrArg (fun q ↦ q.seminorm e) hw).symm.trans
        (x.liftPoint_seminorm a e))
  · intro h
    exact ⟨x, RankOneSpectrumOver.ext (MulRingSeminorm.ext fun e ↦
      (x.liftPoint_seminorm a e).trans ((hk (a e)).symm.trans
        ((congrArg norm (h e)).symm.trans (hy e))))⟩

/-- A section over T whose restriction to every field test is the prescription. -/
private def ChartSection (P : C.Normalization) (T : TestOverX M) : Prop :=
  letI := T.test.algebraMapB.toAlgebra
  ∃ e : T.test.carrier ⊗[𝓞 H] P.P.V.unop.obj ≃ₐ[T.test.carrier] (C.Y.cover.alg T).obj,
    ∀ {V : TestOverX M} (v : T ⟶ V) (hV : RankOneFieldTest V) (s : P.P.V.unop.obj),
      letI := V.test.algebraMapB.toAlgebra
      C.Y.cover.pullbackMap v (e (1 ⊗ₜ[𝓞 H] s)) = P.prescribed V hV (1 ⊗ₜ[𝓞 H] s)

private theorem chartValue (p : U ⟶ T) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (b : letI := p.hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] T.test.carrier)
    (hb : letI := T.test.algebraMapB.toAlgebra
      ∀ {V : TestOverX M} (v : T ⟶ V) (hV : RankOneFieldTest V) (s : P.P.V.unop.obj),
        letI := V.test.algebraMapB.toAlgebra
        C.Y.cover.pullbackMap v ((P.J U).points p b (1 ⊗ₜ[𝓞 H] s)) =
          P.prescribed V hV (1 ⊗ₜ[𝓞 H] s))
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (q : RankOneSpectrum T.test (T.pt.coord 1) ρ)
    (k : x.CompletedResidueField →+* q.CompletedResidueField) (hk : Isometry k)
    (hkbase : ∀ a, k (x.residueMap a) = q.residueMap (p.hom.toRingHom a)) :
    ∀ e, q.residueMap (b e) = k (P.prescribedPoint U x hρ hρ' e) := by
  obtain ⟨k', hk', hkv⟩ := extendResidueTest p x q hρ hρ' k hk hkbase
  let u := U.toRankOne x hρ hρ'
  let v := T.toRankOne q hρ hρ'
  let : Algebra U.test.carrier T.test.carrier := p.hom.toRingHom.toAlgebra
  let := u.hom.toRingHom.toAlgebra
  let := T.test.algebraMapB.toAlgebra
  let := (U.atRankOne x hρ hρ').test.algebraMapB.toAlgebra
  let := (T.atRankOne q hρ hρ').test.algebraMapB.toAlgebra
  let σ := ((P.J U).points u).symm (P.prescribedAt U x hρ hρ')
  have he : ∀ e, v.hom.toRingHom (b e) = k'.hom.toRingHom (σ e) := by
    refine (points_agree_iff (P := P) hkv b σ).mpr fun s ↦ ?_
    rw [hb _ (T.atRankOne_isFieldTest q hρ hρ'), (P.J U).points u |>.apply_symm_apply]
    have h := P.prescribed_natural (U.atRankOne_isFieldTest x hρ hρ')
      (T.atRankOne_isFieldTest q hρ hρ') k' 1 s
    rw [map_one] at h
    exact h.symm
  intro e
  have he' := he e
  rw [hk'] at he'
  exact (RingHom.congr_fun (q.residueFieldTestHom_toRingHom hρ hρ') _).symm.trans
    (he'.trans (congrArg k (P.prescribedPoint_spec U x hρ hρ' e).symm))

/-- Pull a seminorm back along an algebra point over a test map. -/
private def chartPull (p : U ⟶ T)
    (a : letI := p.hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] T.test.carrier)
    (q : RankOneSpectrum T.test (T.pt.coord 1) ρ) :
    RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj where
  seminorm :=
    { toFun := fun e ↦ q.seminorm (a e)
      map_zero' := by rw [map_zero, map_zero]
      add_le' := fun e f ↦ by rw [map_add]; exact map_add_le_add _ _ _
      neg' := fun e ↦ by rw [map_neg]; exact map_neg_eq_map _ _
      map_one' := by rw [map_one, map_one]
      map_mul' := fun e f ↦ by rw [map_mul, map_mul] }
  continuous_comap := by
    let := p.hom.toRingHom.toAlgebra
    have he (r) : a (algebraMap U.test.carrier (P.J U).alg.obj r) = p.hom.toRingHom r :=
      a.commutes r
    exact (q.continuous_seminorm.comp p.hom.continuous_toRingHom).congr
      (fun r ↦ congrArg q.seminorm (he r).symm)
  le_one_on_plus r hr := by
    let := p.hom.toRingHom.toAlgebra
    exact (congrArg q.seminorm (a.commutes r)).trans_le
      (q.le_one_on_plus _ (p.hom.map_mem_plus r hr))
  normalized := by
    let := p.hom.toRingHom.toAlgebra
    have hp : p.hom.toRingHom (U.pt.coord 1) = T.pt.coord 1 :=
      congrArg (fun t ↦ t.coord 1) p.map_pt
    exact (congrArg q.seminorm ((a.commutes _).trans hp)).trans q.normalized

open Algebra.FormallyUnramified in
private theorem chartEqualizer {B R E : Type*} [CommRing B] [CommRing R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] [Module.Finite R E]
    (S : UniformTateTest B) (ϖ : S.carrier) (r : ℝ) [Algebra R S.carrier]
    (a b : E →ₐ[R] S.carrier) :
    IsClopen {q : RankOneSpectrum S ϖ r | ∀ e, q.residueMap (a e) = q.residueMap (b e)} := by
  let d := equalizerIdempotent a b
  have hd : IsIdempotentElem d := isIdempotentElem_equalizerIdempotent a b
  have he : {q : RankOneSpectrum S ϖ r | ∀ e, q.residueMap (a e) = q.residueMap (b e)} =
      {q | q.seminorm d = 1} := by
    ext q
    let : Algebra R q.CompletedResidueField :=
      (q.residueMap.comp (algebraMap R S.carrier)).toAlgebra
    let ev : S.carrier →ₐ[R] q.CompletedResidueField := { q.residueMap with commutes' := fun _ ↦ rfl }
    have h : (∀ e, q.residueMap (a e) = q.residueMap (b e)) ↔ ev.comp a = ev.comp b :=
      ⟨fun h ↦ AlgHom.ext h, fun h ↦ DFunLike.congr_fun h⟩
    simp only [Set.mem_ofPred_eq, h, ← equalizerIdempotent_eq_one_iff,
      ← map_equalizerIdempotent, ← q.norm_residueMap]
    change ev d = 1 ↔ ‖ev d‖ = 1
    rcases (hd.map ev).eq_zero_or_one with h0 | h0 <;>
      simp only [h0, norm_zero, norm_one, zero_ne_one]
  have hc : Continuous (fun q : RankOneSpectrum S ϖ r ↦ q.seminorm d) :=
    (continuous_apply d).comp continuous_induced_dom
  rw [he]
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have hne : {q : RankOneSpectrum S ϖ r | q.seminorm d = 1} = {q | q.seminorm d = 0}ᶜ := by
    ext q
    exact ⟨fun h h0 ↦ one_ne_zero ((h : q.seminorm d = 1).symm.trans h0),
      fun h ↦ (hd.map q.seminorm).eq_zero_or_one.resolve_left h⟩
  rw [hne]
  exact (isClosed_eq hc continuous_const).isOpen_compl

-- On either kind of chart the graph pulls back to the finite étale diagonal.
private theorem chartClopen (p : U ⟶ T)
    (a : letI := p.hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] T.test.carrier)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hT : ChartSection P T) :
    IsClopen (chartPull (P := P) (ρ := ρ) p a ⁻¹' P.graph U hρ hρ') := by
  let := T.test.algebraMapB.toAlgebra
  let := p.hom.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := hT
  let b := ((P.J U).points p).symm e
  have hb : (P.J U).points p b = e := ((P.J U).points p).apply_symm_apply e
  refine (show chartPull (P := P) (ρ := ρ) p a ⁻¹' P.graph U hρ hρ' =
      {q | ∀ r, q.residueMap (a r) = q.residueMap (b r)} from ?_).symm ▸
    chartEqualizer T.test (T.pt.coord 1) ρ a b
  ext q
  let y := chartPull (P := P) p a q
  let x := y.basePoint
  let r := q.residueMap.comp p.hom.toRingHom
  have hr (t) : ‖r t‖ = x.seminorm t :=
    (q.norm_residueMap _).trans (congrArg q.seminorm (a.commutes t).symm)
  obtain ⟨k, hk, hkbase⟩ := extendResidue x r hr
  let f := q.residueMap.comp a.toRingHom
  have hf (t) : f (algebraMap U.test.carrier (P.J U).alg.obj t) = k (x.residueMap t) :=
    (congrArg q.residueMap (a.commutes t)).trans (hkbase t).symm
  have hval := chartValue (P := P) p hρ hρ' b (by rw [hb]; exact he) x q k hk hkbase
  refine (graph_iff_ringMaps (P := P) y hρ hρ' x rfl f k
    (hk.norm_map_of_map_zero (map_zero k)) hf (fun _ ↦ q.norm_residueMap _)).trans ?_
  exact forall_congr' fun t ↦ (congrArg (f t = ·) (hval t).symm).to_iff

private def chartCoefficientChange {B K A E D : Type u} [CommRing B] [CommRing K]
    [CommRing A] [CommRing E] [CommRing D] [Algebra B E] [Algebra K D] [Algebra B K]
    (g : K →+* A) [Algebra B A] (hg : g.comp (algebraMap B K) = algebraMap B A)
    (e : K ⊗[B] E ≃ₐ[K] D) :
    letI := g.toAlgebra
    (A ⊗[B] E) ≃ₐ[A] (A ⊗[K] D) := by
  let := g.toAlgebra
  have : IsScalarTower B K A := IsScalarTower.of_algebraMap_eq
    fun b ↦ (RingHom.congr_fun hg b).symm
  exact (Algebra.TensorProduct.cancelBaseChange B K A A E).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e)

private theorem chartCoefficientChange_tmul {B K A E D : Type u} [CommRing B] [CommRing K]
    [CommRing A] [CommRing E] [CommRing D] [Algebra B E] [Algebra K D] [Algebra B K]
    (g : K →+* A) [Algebra B A] (hg : g.comp (algebraMap B K) = algebraMap B A)
    (e : K ⊗[B] E ≃ₐ[K] D) (b : A) (s : E) :
    letI := g.toAlgebra
    chartCoefficientChange g hg e (b ⊗ₜ[B] s) = b ⊗ₜ[K] e (1 ⊗ₜ[B] s) := by
  let := g.toAlgebra
  have : IsScalarTower B K A := IsScalarTower.of_algebraMap_eq
    fun b ↦ (RingHom.congr_fun hg b).symm
  simp only [chartCoefficientChange, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom]
  rfl

variable (P)

private def horizontalAtSource :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    ((horizontalTestObj M).test.carrier ⊗[𝓞 H] P.P.V.unop.obj)
      ≃ₐ[(horizontalTestObj M).test.carrier]
        (C.Y.cover.alg (horizontalTestObj M)).obj :=
  letI : Algebra (𝓞 H) (HorizontalField H) := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let e := chartCoefficientChange (B := 𝓞 H) (algebraMap H (HorizontalField H)) rfl P.generic
  let i := AlgEquiv.ofAlgHom C.e.hom.toAlgHom C.e.inv.toAlgHom
    (congrArg (fun f ↦ f.toAlgHom) C.e.hom_inv_id)
    (congrArg (fun f ↦ f.toAlgHom) C.e.inv_hom_id)
  let j := e.trans i
  j

private theorem horizontalAtSource_one_tmul (s : P.P.V.unop.obj) :
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    P.horizontalAtSource (1 ⊗ₜ[𝓞 H] s) =
      C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
  let : Algebra (𝓞 H) (HorizontalField H) := (horizontalTestObj M).test.algebraMapB.toAlgebra
  have h := chartCoefficientChange_tmul (B := 𝓞 H) (algebraMap H (HorizontalField H))
    rfl P.generic 1 s
  rw [P.generic_spec] at h
  exact congrArg C.e.hom.toAlgHom h

private def horizontalAlong {U : TestOverX M} (φ : horizontalTestObj M ⟶ U) :
    letI := U.test.algebraMapB.toAlgebra
    (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj :=
  let := U.test.algebraMapB.toAlgebra
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let e := chartCoefficientChange φ.hom.toRingHom φ.hom.commutes P.horizontalAtSource
  e.trans (AlgEquiv.ofBijective _ (C.Y.cover.isBaseChange φ))

private theorem horizontalAlong_one_tmul {U : TestOverX M} (φ : horizontalTestObj M ⟶ U)
    (s : P.P.V.unop.obj) :
    letI := U.test.algebraMapB.toAlgebra
    P.horizontalAlong φ (1 ⊗ₜ[𝓞 H] s) =
      C.Y.cover.pullbackMap φ (C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)) := by
  let := U.test.algebraMapB.toAlgebra
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  have h := chartCoefficientChange_tmul φ.hom.toRingHom φ.hom.commutes P.horizontalAtSource 1 s
  rw [P.horizontalAtSource_one_tmul] at h
  refine (congrArg (baseChangeHom M φ (C.Y.cover.pullbackMap φ)
    (C.Y.cover.pullbackMap_algebraMap φ)) h).trans ?_
  let y : (C.Y.cover.alg (horizontalTestObj M)).obj :=
    C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)
  exact (show algebraMap U.test.carrier (C.Y.cover.alg U).obj 1 * C.Y.cover.pullbackMap φ y =
    C.Y.cover.pullbackMap φ y by rw [map_one, one_mul])

private theorem horizontalChart (φ : horizontalTestObj M ⟶ T) : ChartSection P T := by
  let := T.test.algebraMapB.toAlgebra
  refine ⟨P.horizontalAlong φ, fun {V} v hV s ↦ ?_⟩
  let := V.test.algebraMapB.toAlgebra
  rw [P.horizontalAlong_one_tmul, P.prescribed_spec.horizontal hV (φ ≫ v),
    C.Y.cover.pullbackMap_comp]
  rfl

end ChartComparison

section LocalChart

variable {P U} {ϖ : U.test.carrier}

private def chartBallIdeal (x : RankOneSpectrum U.test ϖ ρ) (ε : ℝ) (hε : 0 < ε) :
    Ideal (𝓞 H) where
  carrier := {a | x.seminorm (U.test.algebraMapB a) < ε}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using hε
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (x.isNonarchimedean _ _).trans_lt (max_lt ha hb)
  smul_mem' a b hb := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg x.seminorm _)
      (x.le_one_on_plus _ (U.test.map_mem_plus a))).trans_lt hb

private theorem chartBallIdeal_prime (x : RankOneSpectrum U.test ϖ ρ) :
    (chartBallIdeal x 1 zero_lt_one).IsPrime := by
  have he (a) : a ∈ chartBallIdeal x 1 zero_lt_one ↔ x.seminorm (U.test.algebraMapB a) < 1 :=
    Iff.rfl
  refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 := (he 1).mp (h ▸ Submodule.mem_top)
    rw [map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [he, he]
    rw [he, map_mul, map_mul] at hab
    by_contra! h
    exact hab.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)

private theorem centre_exists (x : RankOneSpectrum U.test ϖ ρ) (hh : ¬ IsHorizontal x) :
    ∃ v : ChartPlace H, v.w.asIdeal = chartBallIdeal x 1 zero_lt_one := by
  let I := chartBallIdeal x 1 zero_lt_one
  have hI : I ≠ ⊥ := by
    intro he
    apply hh
    intro b hb
    refine (x.le_one_on_plus _ (U.test.map_mem_plus b)).eq_of_not_lt fun h ↦ ?_
    exact hb (Ideal.mem_bot.mp (he ▸ (show b ∈ I from h)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨I, chartBallIdeal_prime x, hI⟩
  obtain ⟨v, hv, _⟩ := chartPlace_exists w
  exact ⟨v, congrArg HeightOneSpectrum.asIdeal hv⟩

-- A single strict bound on generators cuts out a neighbourhood on which
-- the whole centre ideal is uniformly small.
private theorem centre_neighbourhood
    (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (v : ChartPlace H) (hv : v.w.asIdeal = chartBallIdeal z.basePoint 1 zero_lt_one) :
    ∃ (δ : ℝ) (O : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)),
      0 < δ ∧ δ < 1 ∧ IsOpen O ∧ z ∈ O ∧
        ∀ y ∈ O, ∀ b ∈ v.w.asIdeal, y.basePoint.seminorm (U.test.algebraMapB b) < δ := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian v.w.asIdeal
  have hspan : Ideal.span (s : Set (𝓞 H)) = v.w.asIdeal := hs
  have hg : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ b : s, z.basePoint.seminorm (U.test.algebraMapB b) < δ := by
    refine eventually_all.mpr fun b ↦ eventually_gt_nhds ?_
    have hb : b.val ∈ chartBallIdeal z.basePoint 1 zero_lt_one := by
      rw [← hv, ← hspan]
      exact Ideal.subset_span b.property
    exact hb
  have hlt : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ < 1 := self_mem_nhdsWithin
  obtain ⟨δ, hδ', hδ, hz⟩ := (hlt.and
    (((eventually_gt_nhds zero_lt_one).and hg).filter_mono nhdsWithin_le_nhds)).exists
  let O := {y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj |
    ∀ b : s, y.basePoint.seminorm (U.test.algebraMapB b) < δ}
  refine ⟨δ, O, hδ, hδ', ?_, hz, ?_⟩
  · simp only [O, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun b ↦ isOpen_lt ?_ continuous_const
    exact (continuous_apply (algebraMap U.test.carrier (P.J U).alg.obj
      (U.test.algebraMapB b))).comp continuous_induced_dom
  · intro y hy
    have hi : v.w.asIdeal ≤ chartBallIdeal y.basePoint δ hδ := by
      rw [← hspan]
      exact Ideal.span_le.mpr fun b hb ↦ hy ⟨b, hb⟩
    exact fun _ hb ↦ hi hb

variable (P)

private def localAlong (v : ChartPlace H) (W : IntegralLocalTest M v.w) :
    letI := W.test.algebraMapB.toAlgebra
    (W.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[W.test.carrier]
      (C.Y.cover.alg W.toTestOverX).obj :=
  let := W.test.algebraMapB.toAlgebra
  (chartCoefficientChange W.toV W.commutes (P.baseChange v).exists.choose).trans (C.integralIso v W)

private theorem localAlong_one_tmul (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (s : P.P.V.unop.obj) :
    letI := W.test.algebraMapB.toAlgebra
    letI := W.toV.toAlgebra
    P.localAlong v W (1 ⊗ₜ[𝓞 H] s) =
      C.integralIso v W (1 ⊗ₜ[v.w.adicCompletionIntegers H] P.atPlace v s) := by
  let := W.test.algebraMapB.toAlgebra
  have h := chartCoefficientChange_tmul W.toV W.commutes (P.baseChange v).exists.choose 1 s
  rw [(P.baseChange v).exists.choose_spec] at h
  exact congrArg (C.integralIso v W) h

private theorem integralChart (v : ChartPlace H) (W : IntegralLocalTest M v.w) :
    ChartSection P W.toTestOverX := by
  let := W.test.algebraMapB.toAlgebra
  refine ⟨P.localAlong v W, fun {Z} φ hZ s ↦ ?_⟩
  let := Z.test.algebraMapB.toAlgebra
  let V : IntegralLocalTest M v.w :=
    { toTestOverX := Z
      toV := φ.hom.toRingHom.comp W.toV
      continuous_toV := φ.hom.continuous_toRingHom.comp W.continuous_toV
      map_plus := fun x ↦ φ.hom.map_mem_plus _ (W.map_plus x)
      commutes := by rw [RingHom.comp_assoc, W.commutes, φ.hom.commutes] }
  let ψ : IntegralLocalTest.Hom W V := ⟨φ, rfl⟩
  rw [P.localAlong_one_tmul]
  have h := (C.integralIso_spec v).natural ψ 1 (P.atPlace v s)
  rw [map_one] at h
  exact h.trans (P.prescribed_spec.local_eq v V hZ s).symm

-- Uniform smallness gives continuity for the w-adic topology on the constants.
-- Thus the entire product, including its non-coordinate points, is a V-test.
private theorem productChart {S : TestOverX M} {ι : Type u}
    {x : ι → RankOneSpectrum S.test (S.pt.coord 1) ρ} (Q : PointProduct S x)
    (v : ChartPlace H) {δ : ℝ} (hδ : δ < 1)
    (h : ∀ i, ∀ b ∈ v.w.asIdeal, (x i).seminorm (S.test.algebraMapB b) < δ) :
    ChartSection P Q.obj := by
  let i := algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)
  let : UniformSpace (𝓞 H) := UniformSpace.comap i inferInstance
  have hi : IsUniformInducing i := ⟨rfl⟩
  have : IsUniformAddGroup (𝓞 H) := IsUniformInducing.isUniformAddGroup i hi
  have hc : UniformContinuous Q.obj.test.algebraMapB := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    intro N hN
    obtain ⟨ε, hε, hsub⟩ := (Q.topology N).mp hN
    let J := ⨅ j, chartBallIdeal (x j) ε hε
    have hrad : v.w.asIdeal ≤ J.radical := by
      intro a ha
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hδ
      refine Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_iInf.mpr fun j ↦ ?_⟩
      have hpow := pow_le_pow_left₀ (apply_nonneg _ _) (h j a ha).le n
      show (x j).seminorm (S.test.algebraMapB (a ^ n)) < ε
      rw [map_pow, map_pow]
      exact hpow.trans_lt hn
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian v.w.asIdeal)
    have hm := (v.w.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := H) n).mem_nhds
      (zero_mem (IsLocalRing.maximalIdeal (v.w.adicCompletionIntegers H) ^ n))
    have ht := hi.isInducing.continuous.tendsto (0 : 𝓞 H)
    rw [map_zero] at ht
    refine Filter.mem_map.mpr (mem_of_superset (ht hm) fun a ha ↦ hsub fun j ↦ ?_)
    have ha' : a ∈ v.w.asIdeal ^ n := by
      rw [← v.w.under_maximalIdeal_pow_adicCompletionIntegers (K := H)]
      exact ha
    show ‖Q.coord j (Q.obj.test.algebraMapB a)‖ < ε
    have he : Q.eval.hom.toRingHom (S.test.algebraMapB a) = Q.obj.test.algebraMapB a :=
      RingHom.congr_fun Q.eval.hom.commutes a
    rw [← he, Q.coord_eval, (x j).norm_residueMap]
    exact Ideal.mem_iInf.mp (hn ha') j
  have hd : DenseRange i := v.w.denseRange_algebraMap_adicCompletionIntegers (K := H)
  have hE := IsDenseInducing.continuous_extendRingHom hi hd hc
  have hplus : ∀ a, IsDenseInducing.extendRingHom hi hd hc a ∈ Q.obj.test.plus := by
    intro a
    refine hd.induction_on a ?_ fun b ↦ ?_
    · exact (Q.obj.test.plus.toAddSubgroup.isClosed_of_isOpen Q.obj.test.isOpen_plus).preimage hE
    · rw [IsDenseInducing.extendRingHom_eq hi hd hc]
      exact Q.obj.test.map_mem_plus b
  exact P.integralChart v ⟨Q.obj, IsDenseInducing.extendRingHom hi hd hc, hE, hplus,
    RingHom.ext (IsDenseInducing.extendRingHom_eq hi hd hc)⟩

variable {P}

private theorem graph_constant (L : P.GraphAffinoid U ρ)
    (y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) (b : 𝓞 H) :
    (L.space.symm y).seminorm (L.obj.test.algebraMapB b) =
      y.basePoint.seminorm (U.test.algebraMapB b) := by
  let := L.base.hom.toRingHom.toAlgebra
  let e := algebraMap U.test.carrier (P.J U).alg.obj (U.test.algebraMapB b)
  have he : L.equiv e = L.obj.test.algebraMapB b :=
    (L.equiv.commutes _).trans (RingHom.congr_fun L.base.hom.commutes b)
  have hs := L.space_spec (L.space.symm y) e
  rw [L.space.apply_symm_apply] at hs
  exact (congrArg (L.space.symm y).seminorm he.symm).trans hs.symm

-- Closed images of the two sides separate every open set covered by the compact source.
private theorem open_on_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} {O D : Set Y} (hf : Continuous f)
    (hO : IsOpen O) (hcov : O ⊆ Set.range f) (h : IsClopen (f ⁻¹' D)) :
    IsOpen (O ∩ D) ∧ IsOpen (O \ D) := by
  have he (A : Set Y) : O \ A = O \ f '' (f ⁻¹' A) := by
    ext y
    refine ⟨fun ⟨hy, ha⟩ ↦ ⟨hy, fun ⟨x, hx, he⟩ ↦ ha (he ▸ (hx : f x ∈ A))⟩, ?_⟩
    rintro ⟨hy, ha⟩
    obtain ⟨x, rfl⟩ := hcov hy
    exact ⟨hy, fun h ↦ ha ⟨x, h, rfl⟩⟩
  have ho (A : Set Y) (ha : IsClosed (f ⁻¹' A)) : IsOpen (O \ A) := by
    rw [he A]
    exact hO.sdiff (ha.isCompact.image hf).isClosed
  exact ⟨by simpa only [Set.sdiff_eq, compl_compl] using ho Dᶜ h.compl.isClosed, ho D h.isClosed⟩

-- The spectrum of the bounded product maps onto a set containing O.
-- Both pieces of the chart have compact image, so each cuts out an open set in O.
private theorem product_open (L : P.GraphAffinoid U ρ)
    {O : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)}
    (hO : IsOpen O) (Q : PointProduct L.obj (fun i : O ↦ L.space.symm i.val))
    (hT : ChartSection P Q.obj) :
    IsOpen (O ∩ P.graph U Q.pos Q.lt) ∧ IsOpen (O \ P.graph U Q.pos Q.lt) := by
  let p := L.base ≫ Q.eval
  let := L.base.hom.toRingHom.toAlgebra
  let := p.hom.toRingHom.toAlgebra
  let a : (P.J U).alg.obj →ₐ[U.test.carrier] Q.obj.test.carrier :=
    { Q.eval.hom.toRingHom.comp L.equiv.toRingEquiv.toRingHom with
      commutes' := fun r ↦ congrArg Q.eval.hom.toRingHom (L.equiv.commutes r) }
  have hcoord : Q.eval.hom.toRingHom (L.obj.pt.coord 1) = Q.obj.pt.coord 1 :=
    congrArg (fun t ↦ t.coord 1) Q.eval.map_pt
  have : CompactSpace (RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ) :=
    RankOneSpectrum.compactSpace_rankOneSpectrum (Huber.isPseudoUniformizer_iff.mpr
      ⟨hcoord ▸ Q.unit.map Q.eval.hom.toRingHom, Q.obj.pt.isTopologicallyNilpotent 1⟩) Q.pos Q.lt
  have : T2Space (RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj) :=
    P.graph_spectrum_hausdorff U
  refine open_on_image ?_ hO ?_ (chartClopen (P := P) p a Q.pos Q.lt hT)
  · exact continuous_induced_rng.mpr (continuous_pi fun e ↦
      (continuous_apply (a e)).comp continuous_induced_dom)
  · intro y hy
    let i : O := ⟨y, hy⟩
    refine ⟨Q.point (pure i), RankOneSpectrumOver.ext (MulRingSeminorm.ext fun e ↦ ?_)⟩
    have hq : (Q.point (pure i)).seminorm (a e) = ‖Q.coord i (a e)‖ :=
      tendsto_nhds_unique (Q.point_spec (pure i) (a e)) (tendsto_pure_nhds _ _)
    have he : a e = Q.eval.hom.toRingHom (L.equiv e) := rfl
    rw [he, Q.coord_eval, RankOneSpectrum.norm_residueMap] at hq
    exact hq.trans ((L.space_spec (L.space.symm i.val) e).symm.trans
      (congrArg (fun w ↦ w.seminorm e) (L.space.apply_symm_apply i.val)))

end LocalChart

/-- Paper: Complete IV.1.5.1, p. 389. Select a single factor over p
by fixing the centre on B, inside the strict inequality |p|ᵃ < |h|.
The two relative open sets record local clopenness. -/
theorem graph_local (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (hz : ¬ IsHorizontal z.basePoint) :
    ∃ (v : ChartPlace H) (a : ℕ) (O : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ
        (P.J U).alg.obj)), 0 < a ∧ IsOpen O ∧ z ∈ O ∧
      (∀ y ∈ O, y.basePoint.seminorm (v.p : U.test.carrier) ^ a < ρ ∧
        ∀ b : 𝓞 H, b ∈ v.w.asIdeal ↔ y.basePoint.seminorm (U.test.algebraMapB b) < 1) ∧
      IsOpen (O ∩ P.graph U hρ hρ') ∧ IsOpen (O \ P.graph U hρ hρ') := by
  obtain ⟨v, hv⟩ := centre_exists z.basePoint hz
  obtain ⟨δ, O, _, hδ, hO, hzO, ho⟩ := centre_neighbourhood (P := P) z v hv
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hρ hδ
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he ↦ by
    rw [he, pow_zero] at ha
    exact hρ'.not_ge ha.le
  refine ⟨v, a, O, ha', hO, hzO, ?_, ?_⟩
  · intro y hy
    have hp := ho y hy _ v.above
    rw [map_natCast] at hp
    refine ⟨(pow_le_pow_left₀ (apply_nonneg _ _) hp.le a).trans_lt ha, ?_⟩
    have he := v.w.isMaximal.eq_of_le (chartBallIdeal_prime y.basePoint).ne_top
      (fun b hb ↦ (ho y hy b hb).trans hδ)
    intro b
    rw [he]
    exact Iff.rfl
  · obtain ⟨L⟩ := P.graphAffinoid_nonempty U hu hρ hρ'
    have hcoord : L.base.hom.toRingHom (U.pt.coord 1) = L.obj.pt.coord 1 :=
      congrArg (fun t ↦ t.coord 1) L.base.map_pt
    obtain ⟨Q⟩ := PointProduct.exists_product (hcoord ▸ hu.map L.base.hom.toRingHom) hρ hρ'
      (fun i : O ↦ L.space.symm i.val)
    exact product_open L hO Q (P.productChart Q v hδ fun i b hb ↦
      (graph_constant L i.val b).trans_lt (ho i.val i.property b hb))

namespace GraphAffinoid

variable {P U} (L : P.GraphAffinoid U ρ) {ι : Type v}
variable (z : ι → RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)

/-- Paper: Complete IV.1.5.1, p. 389. The continuous evaluation map
from the coordinate algebra of J to Q. -/
@[expose] def evaluate (Q : PointProduct L.obj (fun i ↦ L.space.symm (z i))) :
    (P.J U).alg.obj →+* Q.obj.test.carrier :=
  letI := L.base.hom.toRingHom.toAlgebra
  Q.eval.hom.toRingHom.comp L.equiv.toRingEquiv.toRingHom

variable (Q : PointProduct L.obj (fun i ↦ L.space.symm (z i)))

/-- Paper: Complete IV.1.5.1, p. 389. Evaluation composes the chart
identification with the canonical map into the bounded product. -/
theorem evaluate_apply (a : (P.J U).alg.obj) :
    letI := L.base.hom.toRingHom.toAlgebra
    L.evaluate z Q a = Q.eval.hom.toRingHom (L.equiv a) := rfl

/-- Paper: Complete IV.1.5.1, p. 389. The map to Q is continuous for the finite module topology. -/
theorem evaluate_continuous :
    letI := moduleTopology U.test.carrier (P.J U).alg.obj
    Continuous (L.evaluate z Q) := by
  let := moduleTopology U.test.carrier (P.J U).alg.obj
  let := L.base.hom.toRingHom.toAlgebra
  have hbase : L.equiv.toRingEquiv.toRingHom.comp (algebraMap U.test.carrier (P.J U).alg.obj) =
      L.base.hom.toRingHom := RingHom.ext L.equiv.commutes
  have he : Continuous L.equiv.toRingEquiv.toRingHom :=
    IsModuleTopology.continuous_of_ringHom (R := U.test.carrier) _
      (hbase.symm ▸ L.base.hom.continuous_toRingHom)
  exact Q.eval.hom.continuous_toRingHom.comp he

/-- Paper: Complete IV.1.5.1, p. 389. The original seminorms are recovered by evaluating in Q. -/
theorem evaluate_spec (i : ι) (a : (P.J U).alg.obj) :
    ‖Q.coord i (L.evaluate z Q a)‖ = (z i).seminorm a := by
  let := L.base.hom.toRingHom.toAlgebra
  rw [L.evaluate_apply, Q.coord_eval, RankOneSpectrum.norm_residueMap]
  exact (L.space_spec (L.space.symm (z i)) a).symm.trans
    (congrArg (fun x ↦ x.seminorm a) (L.space.apply_symm_apply (z i)))

/-- Paper: Complete IV.1.5.1, p. 389. Evaluation on J at the ultrafilter
point is exactly the limit of the original points in the spectrum of J. -/
theorem ultralimit (l : Ultrafilter ι) :
    ∃ y, Tendsto z l.toFilter (𝓝 y) ∧
      ∀ a, y.seminorm a = (Q.point l).seminorm (L.evaluate z Q a) := by
  obtain ⟨x, hx, hs⟩ := Q.induced_limit l
  refine ⟨L.space x, ?_, fun a ↦ ?_⟩
  · exact ((L.space.continuous.tendsto x).comp hx).congr (fun i ↦ L.space.apply_symm_apply (z i))
  · rw [L.space_spec, hs, L.evaluate_apply]
    rfl

/-- Paper: Complete IV.1.5.1, p. 389. The horizontal factorization
makes the inverse image of the graph the clopen equality locus of the
tautological section and the pullback of the fixed horizontal section. -/
theorem horizontal_locus (h : ∀ i, IsHorizontal (z i).basePoint) :
    Nonempty (horizontalTestObj M ⟶ Q.obj) ∧
    IsClopen {q : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ |
      ∃ y ∈ P.graph U Q.pos Q.lt, ∀ a, y.seminorm a = q.seminorm (L.evaluate z Q a)} := by
  let := L.base.hom.toRingHom.toAlgebra
  have hL (i : ι) (b : 𝓞 H) (hb : b ≠ 0) :
      (L.space.symm (z i)).seminorm (L.obj.test.algebraMapB b) = 1 := by
    exact (graph_constant L (z i) b).trans (h i b hb)
  obtain ⟨φ⟩ := Q.horizontal hL
  refine ⟨⟨φ⟩, ?_⟩
  let p := L.base ≫ Q.eval
  let := p.hom.toRingHom.toAlgebra
  let a : (P.J U).alg.obj →ₐ[U.test.carrier] Q.obj.test.carrier :=
    { L.evaluate z Q with commutes' := fun r ↦
        (L.evaluate_apply z Q _).trans (congrArg Q.eval.hom.toRingHom (L.equiv.commutes r)) }
  have hc := chartClopen (P := P) p a Q.pos Q.lt (P.horizontalChart φ)
  refine (congrArg IsClopen ?_).mp hc
  ext q
  refine ⟨fun hq ↦ ⟨chartPull (P := P) p a q, hq, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  have hq : y = chartPull (P := P) p a q := RankOneSpectrumOver.ext (MulRingSeminorm.ext he)
  rw [hq] at hy
  exact hy

end GraphAffinoid

/-- Paper: Complete IV.1.5.1, p. 389. Arbitrary horizontal families
retain both membership and nonmembership under ultralimits. -/
theorem horizontal_limit {ι : Type v} [Small.{u} ι] (hu : IsUnit (U.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : ι → RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj)
    (h : ∀ i, IsHorizontal (z i).basePoint) (l : Ultrafilter ι) :
    ∃ y, Tendsto z l.toFilter (𝓝 y) ∧ IsHorizontal y.basePoint ∧
      (y ∈ P.graph U hρ hρ' ↔ ∀ᶠ i in l.toFilter, z i ∈ P.graph U hρ hρ') := by
  obtain ⟨L⟩ := P.graphAffinoid_nonempty U hu hρ hρ'
  have hcoord : L.base.hom.toRingHom (U.pt.coord 1) = L.obj.pt.coord 1 :=
    (PuncturedTowerPoint.map_coord L.base.hom U.pt 1).symm.trans
      (congrArg (fun pt ↦ pt.coord 1) L.base.map_pt)
  obtain ⟨Q⟩ := PointProduct.exists_product (hcoord ▸ hu.map L.base.hom.toRingHom) hρ hρ'
    (fun i ↦ L.space.symm (z i))
  obtain ⟨y, hy, hs⟩ := L.ultralimit z Q l
  let D := P.graph U hρ hρ'
  let DQ := {q : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ |
    ∃ w ∈ D, ∀ a, w.seminorm a = q.seminorm (L.evaluate z Q a)}
  have hDQ : IsClopen DQ := (L.horizontal_locus z Q h).2
  have hmem (q : RankOneSpectrum Q.obj.test (Q.obj.pt.coord 1) ρ) (w)
      (hw : ∀ a, w.seminorm a = q.seminorm (L.evaluate z Q a)) : w ∈ D ↔ q ∈ DQ := by
    refine ⟨fun h ↦ ⟨w, h, hw⟩, fun ⟨w', h, hw'⟩ ↦ ?_⟩
    have he : w = w' := RankOneSpectrumOver.ext (MulRingSeminorm.ext fun a ↦
      (hw a).trans (hw' a).symm)
    exact he ▸ h
  have hi (i : ι) : z i ∈ D ↔ Q.point (pure i) ∈ DQ := by
    refine hmem _ _ fun a ↦ ?_
    have hp := Q.point_spec (pure i) (L.evaluate z Q a)
    exact (L.evaluate_spec z Q i a).symm.trans
      (tendsto_nhds_unique (tendsto_pure_nhds _ _) hp)
  refine ⟨y, hy, ?_, (hmem _ y hs).trans ?_⟩
  · intro b hb
    have hc : Continuous (fun w : RankOneSpectrumOver U.test (U.pt.coord 1) ρ (P.J U).alg.obj ↦
        w.basePoint.seminorm (U.test.algebraMapB b)) :=
      (continuous_apply (algebraMap U.test.carrier (P.J U).alg.obj (U.test.algebraMapB b))).comp
        continuous_induced_dom
    exact tendsto_nhds_unique ((hc.tendsto y).comp hy)
      (tendsto_const_nhds.congr fun i ↦ (h i b hb).symm)
  · have ht := Q.point_tendsto l
    exact ⟨fun hm ↦ (ht.eventually (hDQ.isOpen.mem_nhds hm)).mono fun i hi' ↦ (hi i).mpr hi',
      fun hm ↦ hDQ.isClosed.mem_of_tendsto ht (hm.mono fun i hi' ↦ (hi i).mp hi')⟩

/-- Paper: Complete IV.1.5.1, p. 389. Compactness of the selected horizontal set. -/
theorem selected_compact (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsCompact {z | z ∈ P.graph U hρ hρ' ∧ IsHorizontal z.basePoint} := by
  rw [isCompact_iff_compactSpace]
  refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun l _ ↦ ?_⟩
  obtain ⟨y, hy, hh, hs⟩ := P.horizontal_limit U hu hρ hρ' Subtype.val (fun i ↦ i.2.2) l
  refine ⟨⟨y, hs.mpr (Eventually.of_forall fun i ↦ i.2.1), hh⟩, Set.mem_univ _, ?_⟩
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hy

/-- Paper: Complete IV.1.5.1, p. 389. Compactness of the unselected horizontal set. -/
theorem unselected_compact (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsCompact {z | z ∉ P.graph U hρ hρ' ∧ IsHorizontal z.basePoint} := by
  rw [isCompact_iff_compactSpace]
  refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun l _ ↦ ?_⟩
  obtain ⟨y, hy, hh, hs⟩ := P.horizontal_limit U hu hρ hρ' Subtype.val (fun i ↦ i.2.2) l
  have hn : y ∉ P.graph U hρ hρ' := fun hm ↦ by
    obtain ⟨i, hi⟩ := (hs.mp hm).exists
    exact i.2.1 hi
  refine ⟨⟨y, hn, hh⟩, Set.mem_univ _, ?_⟩
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hy

end HorizontalComparison.Normalization

end Masullo.PartIV.Chapter1
