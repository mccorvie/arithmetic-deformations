module

public import Masullo.PartIV.Chapter1.IntermediateQuotientUnits
import Masullo.PartIV.Chapter1.IntermediateQuotientLevels_Imports

/-! Complete §IV.1.8 (2026-12-13), finite quotients of the dense unit subgroup, p. 399. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

/-- Paper: Complete IV.1.8.3, p. 399. Any finite-index subgroup of Γ₀,
including those that do not come from open subgroups of Γ. -/
structure Level (D : Place g) where
  group : Subgroup (gamma0 D)
  finite : group.FiniteIndex

attribute [instance] Level.finite

variable (Δ : Level D)

/-- Paper: Complete (IV.1.8.3.1), p. 399. Closure taken in Γ with its v-adic topology. -/
@[expose] def L : Subgroup D.units :=
  (Δ.group.map (inclusion D)).topologicalClosure

/-- Paper: Complete IV.1.8.3, p. 399. Closure of the subgroup in the local unit group. -/
theorem mem_L (x : D.units) : x ∈ L Δ ↔ x ∈ closure (inclusion D '' (Δ.group : Set (gamma0 D))) :=
  by
    change x ∈ ((Δ.group.map (inclusion D)).topologicalClosure : Set D.units) ↔ _
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_map]

section

/-- The density of global scalars inside the local units, with the codomain restricted to units. -/
private theorem dense_inclusion (D : Place g) : DenseRange (inclusion D) := by
  have himage : Subtype.val '' Set.range (inclusion D) =
      ((D.denseScalars ⊓ D.units : Subgroup (D.v.adicCompletion F)ˣ) : Set _) := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨⟨u.val, rfl⟩, (inclusion D u).property⟩
    · rintro ⟨⟨u, rfl⟩, hu⟩
      exact ⟨inclusion D ⟨u, hu⟩, Set.mem_range_self _, rfl⟩
  apply Topology.IsInducing.dense_iff Topology.IsEmbedding.subtypeVal.isInducing |>.2
  intro x
  rw [himage, D.density.2.2.2]
  exact x.property

end

/-- Paper: Complete IV.1.8.3, p. 399. The closure of any finite-index subgroup is open. -/
theorem L_open : IsOpen (L Δ : Set D.units) := by
  have hclosed : IsClosed (L Δ : Set D.units) :=
    (Δ.group.map (inclusion D)).isClosed_topologicalClosure
  have : T1Space (D.units ⧸ L Δ) := QuotientGroup.t1Space_iff.mpr hclosed
  have hle : Δ.group ≤ (L Δ).comap (inclusion D) := fun u hu ↦
    (mem_L Δ _).mpr (subset_closure (Set.mem_image_of_mem _ hu))
  let q : gamma0 D ⧸ Δ.group →* D.units ⧸ L Δ :=
    QuotientGroup.map Δ.group (L Δ) (inclusion D) hle
  have hdense : DenseRange (QuotientGroup.mk ∘ inclusion D : gamma0 D → D.units ⧸ L Δ) :=
    QuotientGroup.mk_surjective.denseRange.comp (dense_inclusion D) QuotientGroup.continuous_mk
  have hfinite : (Set.range (QuotientGroup.mk ∘ inclusion D : gamma0 D → D.units ⧸ L Δ)).Finite :=
    (Set.finite_range q).subset fun _ ⟨u, hu⟩ ↦ ⟨QuotientGroup.mk u, hu⟩
  have hrange : Set.range (QuotientGroup.mk ∘ inclusion D : gamma0 D → D.units ⧸ L Δ) = Set.univ :=
    hfinite.isClosed.closure_eq.symm.trans hdense.closure_eq
  have : Finite (D.units ⧸ L Δ) := Set.finite_univ_iff.mp (hrange ▸ hfinite)
  have : (L Δ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (L Δ).isOpen_of_isClosed_of_finiteIndex hclosed

/-- Paper: Complete IV.1.8.3, p. 399. The continuous quotient A is finite. -/
theorem L_finite : Finite (D.units ⧸ L Δ) := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  exact (L Δ).quotient_finite_of_isOpen (L_open Δ)

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. The closures are cofinal among open subgroups. -/
theorem L_cofinal (U : OpenSubgroup D.units) : ∃ N : Level D, L N = U.toSubgroup := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N : Level D := ⟨U.toSubgroup.comap (inclusion D), inferInstance⟩
  refine ⟨N, Subgroup.ext fun x ↦ (mem_L N x).trans ?_⟩
  have hsubset : inclusion D '' (N.group : Set (gamma0 D)) ⊆ (U : Set D.units) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  exact ⟨fun hx ↦ closure_minimal hsubset U.isClosed hx,
    fun hx ↦ (dense_inclusion D).subset_closure_image_preimage_of_isOpen U.isOpen hx⟩

/-- Paper: Complete IV.1.8.3, p. 399. J is the finite quotient with the
discrete topology, independent of the topology on the image in Γ. -/
@[expose] def J : Type := gamma0 D ⧸ Δ.group

instance instGroupJ : CommGroup (J Δ) :=
  inferInstanceAs (CommGroup (gamma0 D ⧸ Δ.group))

instance instTopologyJ : TopologicalSpace (J Δ) := ⊥

instance instDiscreteJ : DiscreteTopology (J Δ) := ⟨rfl⟩

instance instFiniteJ : Finite (J Δ) := inferInstanceAs (Finite (gamma0 D ⧸ Δ.group))

local notation "AΔ" => D.units ⧸ L Δ

/-- Paper: Complete IV.1.8.3, p. 399. Quotient Γ₀ → J with the finite
discrete topology used in the profinite completion diagram. -/
@[expose] def modDelta : gamma0 D →* J Δ := QuotientGroup.mk' Δ.group

/-- Paper: Complete IV.1.8.3, p. 399. Equality in J is equality of cosets of Δ. -/
theorem modDelta_eq (u v : gamma0 D) : modDelta Δ u = modDelta Δ v ↔ u⁻¹ * v ∈ Δ.group := by
  exact QuotientGroup.eq (s := Δ.group)

/-- Paper: Complete IV.1.8.3, p. 399. The subgroup maps into its closure. -/
theorem delta_le : Δ.group ≤ (L Δ).comap (inclusion D) := by
  intro u hu
  exact (mem_L Δ _).mpr (subset_closure (Set.mem_image_of_mem _ hu))

/-- Paper: Complete IV.1.8.3, p. 399. The natural map J → A. -/
@[expose] def changeLevel : J Δ →* AΔ :=
  QuotientGroup.map Δ.group (L Δ) (inclusion D) (delta_le Δ)

/-- Paper: Complete IV.1.8.3, p. 399. Reduction on representatives of J. -/
theorem changeLevel_apply (u : gamma0 D) :
    changeLevel Δ (modDelta Δ u) = QuotientGroup.mk (inclusion D u) := by
  exact QuotientGroup.map_mk' Δ.group (L Δ) (inclusion D) (delta_le Δ) u

/-- Paper: Complete IV.1.8.3, p. 399. The finite map J → A is onto by density. -/
theorem changeLevel_surjective : Function.Surjective (changeLevel Δ) := by
  have : DiscreteTopology AΔ := QuotientGroup.discreteTopology (L_open Δ)
  have hdense : DenseRange (QuotientGroup.mk ∘ inclusion D : gamma0 D → AΔ) :=
    QuotientGroup.mk_surjective.denseRange.comp (dense_inclusion D) QuotientGroup.continuous_mk
  intro a
  have ha : a ∈ closure (Set.range (QuotientGroup.mk ∘ inclusion D : gamma0 D → AΔ)) := hdense a
  rw [closure_discrete] at ha
  obtain ⟨u, hu⟩ := ha
  exact ⟨modDelta Δ u, (changeLevel_apply Δ u).trans hu⟩

/-- Paper: Complete (IV.1.8.3.1) (iv:unitgroup), p. 399. Γ_Δ as a
topological subgroup of Γ × J, including the finite discontinuous labels. -/
@[expose] def unitGroup : Subgroup (D.units × J Δ) :=
  matching (QuotientGroup.mk' (L Δ)) (changeLevel Δ)

/-- Paper: Complete IV.1.8.3, p. 399. The two unit coordinates agree in A. -/
theorem mem_unitGroup (x : D.units × J Δ) :
    x ∈ unitGroup Δ ↔ QuotientGroup.mk x.1 = changeLevel Δ x.2 := by
  exact MonoidHom.mem_eqLocus

/-- Paper: Complete IV.1.8.3, p. 399. Global units have matching images. -/
theorem diag_mem (u : gamma0 D) : (inclusion D u, modDelta Δ u) ∈ unitGroup Δ := by
  exact (mem_unitGroup Δ _).mpr (changeLevel_apply Δ u).symm

/-- Paper: Complete (IV.1.8.3.1), p. 399. Diagonal on the original discrete subgroup. -/
@[expose] def unitDiagonal : gamma0 D →* unitGroup Δ :=
  ((inclusion D).prod (modDelta Δ)).codRestrict _ (diag_mem Δ)

/-- Paper: Complete IV.1.8.3, p. 399. The diagonal image of Γ₀ is dense in Γ_Δ. -/
theorem unitDiagonal_dense : DenseRange (unitDiagonal Δ) := by
  refine Topology.IsEmbedding.subtypeVal.isInducing.dense_iff.2 ?_
  rintro ⟨⟨x, j⟩, hxj⟩
  obtain ⟨u, rfl⟩ : ∃ u : gamma0 D, modDelta Δ u = j := QuotientGroup.mk_surjective j
  have hx : (QuotientGroup.mk x : AΔ) = QuotientGroup.mk (inclusion D u) :=
    ((mem_unitGroup Δ _).mp hxj).trans (changeLevel_apply Δ u)
  have hy : (inclusion D u)⁻¹ * x ∈ closure (inclusion D '' (Δ.group : Set (gamma0 D))) :=
    (mem_L Δ _).mp ((QuotientGroup.eq (s := L Δ)).mp hx.symm)
  let translate : D.units → D.units × J Δ := fun z ↦ (inclusion D u * z, modDelta Δ u)
  have hcont : Continuous translate := (continuous_const.mul continuous_id).prodMk continuous_const
  have hmap : Set.MapsTo translate (inclusion D '' (Δ.group : Set (gamma0 D)))
      (Subtype.val '' Set.range (unitDiagonal Δ)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hlabel : modDelta Δ u = modDelta Δ (u * v) := by
      apply (modDelta_eq Δ _ _).mpr
      rw [inv_mul_cancel_left]
      exact hv
    exact ⟨unitDiagonal Δ (u * v), Set.mem_range_self _,
      Prod.ext (map_mul (inclusion D) u v) hlabel.symm⟩
  simpa only [translate, mul_inv_cancel_left] using hmap.closure hcont hy

/-- Paper: Complete IV.1.8.3, p. 399. The kernel over J is the embedded copy of L_Δ. -/
theorem unitGroup_kernel (x : D.units) : (x, 1) ∈ unitGroup Δ ↔ x ∈ L Δ := by
  rw [mem_unitGroup, map_one]
  exact QuotientGroup.eq_one_iff x

end Masullo.PartIV.Chapter1.IntermediateQuotient
