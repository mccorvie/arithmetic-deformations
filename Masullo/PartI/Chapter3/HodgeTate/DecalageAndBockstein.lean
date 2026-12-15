module

public import Masullo.Supplement.HabiroTests.ClosedFormObstruction
import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein_Imports
import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein.Regular

/-! Complete, Part I, Chapter 3.

ADII v1, §10.5, p. 37 (TeX lines 2879–2904). The décalage `η_c` and its derived
functor `Lη_c`, and the Bockstein complex of (10.5.1). The cyclotomic points, Theorem 10.5.1
and Example 10.5.1 are in `Sec10i`.

`η_c K` is written with the trivialization by `c^i` printed after its definition: its
degree-`i` term is `{x ∈ K^i : dx ∈ cK^{i+1}}` with differential `x ↦ dx/c`. As for the
derived limits of `Sec10b`, the derived décalage is recorded by a relation `IsLEta`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits

section Decalage

variable {R : Type} [CommRing R]

/-- Paper: Complete §I.3.1.3. The degree-`i` term of `η_c K`, under the trivialization by
`c^i`: the elements `x ∈ K^i` with `dx ∈ c K^{i+1}`. -/
@[expose] def decalageCycles (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    Submodule R (K.X i) :=
  (LinearMap.range (LinearMap.lsmul R (K.X (i + 1)) c)).comap (K.d i (i + 1)).hom

/-- Paper: Complete §I.3.1.3. Characterizing lemma for `decalageCycles`. -/
theorem mem_decalageCycles_iff (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (x : K.X i) : x ∈ decalageCycles c K i ↔ ∃ y : K.X (i + 1), c • y = (K.d i (i + 1)).hom x :=
  Iff.rfl

/-- Paper: Complete §I.3.1.3. The divided differential `x ↦ dx/c` into `K^{i+1}`, defined using
that `c` is regular on every term. -/
@[expose] def decalageDiv (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) : decalageCycles c K i →ₗ[R] K.X (i + 1) :=
  (LinearEquiv.ofInjective (LinearMap.lsmul R (K.X (i + 1)) c) (hK (i + 1))).symm.toLinearMap ∘ₗ
    (K.d i (i + 1)).hom.restrict (p := decalageCycles c K i) (fun _ hx => hx)

/-- Paper: Complete §I.3.1.3. Characterizing lemma: `c · (dx/c) = dx`. -/
theorem smul_decalageDiv (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) :
    c • decalageDiv c K hK i x = (K.d i (i + 1)).hom x := by
  have := (LinearEquiv.ofInjective (LinearMap.lsmul R (K.X (i + 1)) c) (hK (i + 1))).apply_symm_apply
    ⟨(K.d i (i + 1)).hom x, x.2⟩
  exact congrArg Subtype.val this

/-- Paper: Complete §I.3.1.3. The divided differential lands in cycles: `d(dx/c) = 0`. -/
theorem d_decalageDiv (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) :
    (K.d (i + 1) (i + 1 + 1)).hom (decalageDiv c K hK i x) = 0 := by
  apply hK (i + 1 + 1)
  change c • _ = c • (0 : K.X (i + 1 + 1))
  rw [smul_zero, ← map_smul, smul_decalageDiv, ← ModuleCat.comp_apply, K.d_comp_d]
  rfl

/-- Paper: Complete §I.3.1.3. The divided differential lands in the degree-`(i+1)` term of
`η_c K`, since its differential vanishes. -/
theorem decalageDiv_mem (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) :
    decalageDiv c K hK i x ∈ decalageCycles c K (i + 1) :=
  ⟨0, by rw [LinearMap.lsmul_apply, smul_zero, d_decalageDiv]⟩

/-- Paper: Complete §I.3.1.3. The differential of `η_c K` under the trivialization by `c^i`:
`x ↦ dx/c`. -/
@[expose] def decalageD (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    decalageCycles c K i →ₗ[R] decalageCycles c K (i + 1) :=
  (decalageDiv c K hK i).codRestrict _ (decalageDiv_mem c K hK i)

/-- Paper: Complete §I.3.1.3. The differential of `η_c K` squares to zero. -/
theorem decalageD_comp (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    decalageD c K hK (i + 1) ∘ₗ decalageD c K hK i = 0 := by
  ext x
  apply hK (i + 1 + 1)
  change c • (decalageDiv c K hK (i + 1) (decalageD c K hK i x)) = c • (0 : K.X (i + 1 + 1))
  rw [smul_zero, smul_decalageDiv]
  exact d_decalageDiv c K hK i x

/-- Paper: Complete §I.3.1.3. The décalage `η_c K` of a termwise `c`-torsion-free complex,
`(η_c K)^i = {z ∈ c^i K^i : dz ∈ c^{i+1} K^{i+1}} ⊂ K^i[1/c]`, written with the
trivialization by `c^i`: the term `z = c^i x` is recorded by `x ∈ decalageCycles c K i`,
and the differential `d z` by `dx/c`. -/
@[expose] def decalage (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (decalageCycles c K i))
    (fun i => ModuleCat.ofHom (decalageD c K hK i))
    (fun i => ModuleCat.hom_ext (decalageD_comp c K hK i))

/-- Paper: Complete §I.3.1.3. The terms of `η_c K`. -/
theorem decalage_X (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    (decalage c K hK).X i = ModuleCat.of R (decalageCycles c K i) := rfl

/-- Paper: Complete §I.3.1.3. The differential of `η_c K` is `x ↦ dx/c`. -/
theorem decalage_d (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    (decalage c K hK).d i (i + 1) = ModuleCat.ofHom (decalageD c K hK i) := by
  apply CochainComplex.of_d

/-! ### The Bockstein complex -/

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. Inside the degree-`i` term of `η_c K`, the
elements of `c K^i + d K^{i-1}`. The quotient by them is `H^i(K/c)`. -/
@[expose] def bocksteinRel (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    Submodule R (decalageCycles c K i) :=
  (LinearMap.range (LinearMap.lsmul R (K.X i) c) ⊔
    ⨆ j : ℤ, LinearMap.range (K.d j i).hom).comap (decalageCycles c K i).subtype

section Sec10hRelHelpers

/-- Coboundaries are cocycles: every `d K^j ⊂ K^i` is killed by the differential. -/
private theorem sec10h_iSup_range_le_ker (K : CochainComplex (ModuleCat.{0} R) ℤ) (i k : ℤ) :
    ⨆ j : ℤ, LinearMap.range (K.d j i).hom ≤ LinearMap.ker (K.d i k).hom := by
  refine iSup_le fun j => ?_
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker, ← ModuleCat.comp_apply, K.d_comp_d]
  rfl

end Sec10hRelHelpers

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The divided differential carries
`c K^i + d K^{i-1}` into `d K^i`: it sends `c y + d z` to `d y`. -/
theorem decalageD_bocksteinRel (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    bocksteinRel c K i ≤ (bocksteinRel c K (i + 1)).comap (decalageD c K hK i) := by
  intro x hx
  obtain ⟨a, ha, w, hw, hxw⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hx)
  obtain ⟨y, rfl⟩ := ha
  have hdw : (K.d i (i + 1)).hom w = 0 :=
    LinearMap.mem_ker.mp (sec10h_iSup_range_le_ker K i (i + 1) hw)
  refine Submodule.mem_comap.mpr (Submodule.mem_comap.mpr ?_)
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨y, ?_⟩)
  apply hK (i + 1)
  have h1 : c • decalageDiv c K hK i x = (K.d i (i + 1)).hom x := smul_decalageDiv c K hK i x
  have h2 : (K.d i (i + 1)).hom (x : K.X i) = c • (K.d i (i + 1)).hom y := by
    have h3 : (decalageCycles c K i).subtype x = (x : K.X i) := rfl
    rw [← h3, ← hxw, map_add, hdw, add_zero, LinearMap.lsmul_apply, map_smul]
  exact h2.symm.trans h1.symm

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The Bockstein differential
`β_c : H^i(K/c) → H^{i+1}(K/c)`, sending the class of a lifted cocycle `x` to the class of
`dx/c`. -/
@[expose] def bocksteinD (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    (decalageCycles c K i ⧸ bocksteinRel c K i) →ₗ[R]
      (decalageCycles c K (i + 1) ⧸ bocksteinRel c K (i + 1)) :=
  (bocksteinRel c K i).mapQ _ (decalageD c K hK i) (decalageD_bocksteinRel c K hK i)

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The Bockstein differential squares to zero. -/
theorem bocksteinD_comp (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    bocksteinD c K hK (i + 1) ∘ₗ bocksteinD c K hK i = 0 := by
  ext x
  change Submodule.Quotient.mk (decalageD c K hK (i + 1) (decalageD c K hK i x)) = 0
  rw [← LinearMap.comp_apply, decalageD_comp, LinearMap.zero_apply, Submodule.Quotient.mk_zero]

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The Bockstein complex `(H^•(K/c), β_c)` of a
termwise `c`-torsion-free complex `K`. Its degree-`i` term is
`{x ∈ K^i : dx ∈ cK^{i+1}}/(cK^i + dK^{i-1})`, which is `H^i(K/c)` (see
`bockstein_X_iso`), and its differential sends a lifted cocycle `x` to `dx/c` modulo `c`. -/
@[expose] def bockstein (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (decalageCycles c K i ⧸ bocksteinRel c K i))
    (fun i => ModuleCat.ofHom (bocksteinD c K hK i))
    (fun i => ModuleCat.hom_ext (bocksteinD_comp c K hK i))

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The differential of the Bockstein complex. -/
theorem bockstein_d (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    (bockstein c K hK).d i (i + 1) = ModuleCat.ofHom (bocksteinD c K hK i) := by
  apply CochainComplex.of_d

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The differential of the Bockstein complex sends the
class of `x` to the class of `dx/c`. -/
theorem bockstein_d_mk (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) :
    ((bockstein c K hK).d i (i + 1)).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (decalageD c K hK i x) := by
  rw [bockstein_d]
  rfl

section Sec10hHomologyHelpers

/-- The linear algebra behind `H^i(K/c)`: for a surjection of three-term complexes
`A → B` with kernel `cA`, the cohomology of `B` is `{x : dx ∈ cA}/(cA + dA)`. -/
private theorem sec10h_quot_equiv (c : R) {A0 A1 A2 B0 B1 B2 : Type}
    [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
    [AddCommGroup A2] [Module R A2] [AddCommGroup B0] [Module R B0]
    [AddCommGroup B1] [Module R B1] [AddCommGroup B2] [Module R B2]
    (d0 : A0 →ₗ[R] A1) (d1 : A1 →ₗ[R] A2) (e0 : B0 →ₗ[R] B1) (e1 : B1 →ₗ[R] B2)
    (p0 : A0 →ₗ[R] B0) (p1 : A1 →ₗ[R] B1) (p2 : A2 →ₗ[R] B2)
    (h01 : ∀ x, p1 (d0 x) = e0 (p0 x)) (h12 : ∀ x, p2 (d1 x) = e1 (p1 x))
    (s0 : Function.Surjective p0) (s1 : Function.Surjective p1)
    (k1 : ∀ x, p1 x = 0 ↔ ∃ y, c • y = x) (k2 : ∀ x, p2 x = 0 ↔ ∃ y, c • y = x)
    (he : ∀ x, e0 x ∈ LinearMap.ker e1) :
    Nonempty ((((LinearMap.range (LinearMap.lsmul R A2 c)).comap d1) ⧸
        ((LinearMap.range (LinearMap.lsmul R A1 c) ⊔ LinearMap.range d0).comap
          ((LinearMap.range (LinearMap.lsmul R A2 c)).comap d1).subtype)) ≃ₗ[R]
      (LinearMap.ker e1 ⧸ LinearMap.range (e0.codRestrict (LinearMap.ker e1) he))) := by
  have hψ : ∀ x : (LinearMap.range (LinearMap.lsmul R A2 c)).comap d1,
      (p1 ∘ₗ ((LinearMap.range (LinearMap.lsmul R A2 c)).comap d1).subtype) x ∈
        LinearMap.ker e1 := fun x => by
    obtain ⟨y, hy⟩ := x.2
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← h12]
    exact (k2 _).mpr ⟨y, hy⟩
  let ψ : (LinearMap.range (LinearMap.lsmul R A2 c)).comap d1 →ₗ[R] LinearMap.ker e1 :=
    (p1 ∘ₗ ((LinearMap.range (LinearMap.lsmul R A2 c)).comap d1).subtype).codRestrict _ hψ
  let Φ := (LinearMap.range (e0.codRestrict (LinearMap.ker e1) he)).mkQ ∘ₗ ψ
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, rfl⟩ := s1 b
    have ha : a ∈ (LinearMap.range (LinearMap.lsmul R A2 c)).comap d1 := by
      have h0 : p2 (d1 a) = 0 := by
        rw [h12]
        exact LinearMap.mem_ker.mp hb
      obtain ⟨y, hy⟩ := (k2 _).mp h0
      exact ⟨y, hy⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have hker : LinearMap.ker Φ =
      (LinearMap.range (LinearMap.lsmul R A1 c) ⊔ LinearMap.range d0).comap
        ((LinearMap.range (LinearMap.lsmul R A2 c)).comap d1).subtype := by
    ext x
    have hΦ : Φ x = Submodule.Quotient.mk (ψ x) := rfl
    rw [LinearMap.mem_ker, Submodule.mem_comap, hΦ, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_sup]
    constructor
    · rintro ⟨b0, hb0⟩
      obtain ⟨a0, rfl⟩ := s0 b0
      have hb0' : e0 (p0 a0) = p1 x.1 := congrArg Subtype.val hb0
      have h1 : p1 (x.1 - d0 a0) = 0 := by
        rw [map_sub, h01, hb0', sub_self]
      obtain ⟨y, hy⟩ := (k1 _).mp h1
      exact ⟨c • y, ⟨y, rfl⟩, d0 a0, ⟨a0, rfl⟩, by rw [hy]; exact sub_add_cancel _ _⟩
    · rintro ⟨_, ⟨y, rfl⟩, _, ⟨a0, rfl⟩, hx⟩
      refine ⟨p0 a0, Subtype.ext ?_⟩
      have h1 : p1 (c • y) = 0 := (k1 _).mpr ⟨y, rfl⟩
      have h2 : p1 x.1 = e0 (p0 a0) := by
        have hx' : c • y + d0 a0 = x.1 := hx
        rw [← hx', map_add, h1, zero_add, h01]
      exact h2.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)⟩

/-- Only the differential out of degree `i - 1` contributes to the coboundaries in `K^i`. -/
private theorem sec10h_iSup_range_eq (K : CochainComplex (ModuleCat.{0} R) ℤ) (i j0 : ℤ)
    (h : j0 + 1 = i) :
    ⨆ j : ℤ, LinearMap.range (K.d j i).hom = LinearMap.range (K.d j0 i).hom := by
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup (fun j => LinearMap.range (K.d j i).hom) j0)
  by_cases hj : j + 1 = i
  · obtain rfl : j = j0 := by omega
    exact le_rfl
  · rw [K.shape j i hj]
    rintro _ ⟨z, rfl⟩
    exact Submodule.zero_mem _

/-- The projection `K → K/c` is termwise surjective. -/
private theorem sec10h_cokernel_π_surjective (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (j : ℤ) : Function.Surjective ((cokernel.π (c • 𝟙 K)).f j).hom := by
  have h1 : Epi ((HomologicalComplex.eval _ _ j).map (cokernel.π (c • 𝟙 K))) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).mp h1

/-- The kernel of the projection `K → K/c` is `cK`, termwise. -/
private theorem sec10h_cokernel_π_ker (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (j : ℤ) (x : K.X j) :
    ((cokernel.π (c • 𝟙 K)).f j).hom x = 0 ↔ ∃ y : K.X j, c • y = x := by
  have hS : (ShortComplex.mk (c • 𝟙 K) (cokernel.π (c • 𝟙 K)) (cokernel.condition _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  have hj := (HomologicalComplex.exact_iff_degreewise_exact _).mp hS j
  rw [ShortComplex.moduleCat_exact_iff] at hj
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hj x hx
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    have h0 : (c • 𝟙 K).f j ≫ (cokernel.π (c • 𝟙 K)).f j = 0 := by
      rw [← HomologicalComplex.comp_f, cokernel.condition]
      rfl
    exact congrArg (fun f => f.hom y) h0

end Sec10hHomologyHelpers

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The degree-`i` term of the Bockstein complex is the
cohomology `H^i(K/c)` of the termwise quotient `K/c = coker(c : K → K)`. This termwise
quotient computes the derived quotient `K ⊗ᴸ_R R/(c)` when `c` is also regular in `R` (so
that `R →c R` resolves `R/(c)`). Regularity in `R` suffices and cannot be dropped in general
(see `bms_decalage_quotient`); for an individual complex it need not be necessary (e.g.
`R = ℤ × ℤ`, `c = (2, 0)`, `K = (ℤ × 0)[0]`). -/
theorem bockstein_X_iso (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) :
    Nonempty ((bockstein c K hK).X i ≅ (cokernel (c • 𝟙 K)).homology i) := by
  have hcomm : ∀ (a b : ℤ) (x : K.X a),
      ((cokernel.π (c • 𝟙 K)).f b).hom ((K.d a b).hom x) =
        ((cokernel (c • 𝟙 K)).d a b).hom (((cokernel.π (c • 𝟙 K)).f a).hom x) := fun a b x => by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (cokernel.π (c • 𝟙 K)).comm]
  have he : ∀ x, ((cokernel (c • 𝟙 K)).d (i - 1) i).hom x ∈
      LinearMap.ker ((cokernel (c • 𝟙 K)).d i (i + 1)).hom := fun x => by
    rw [LinearMap.mem_ker, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  obtain ⟨E⟩ := sec10h_quot_equiv c (K.d (i - 1) i).hom (K.d i (i + 1)).hom
    ((cokernel (c • 𝟙 K)).d (i - 1) i).hom ((cokernel (c • 𝟙 K)).d i (i + 1)).hom
    ((cokernel.π (c • 𝟙 K)).f (i - 1)).hom ((cokernel.π (c • 𝟙 K)).f i).hom
    ((cokernel.π (c • 𝟙 K)).f (i + 1)).hom (hcomm _ _) (hcomm _ _)
    (sec10h_cokernel_π_surjective c K _) (sec10h_cokernel_π_surjective c K _)
    (sec10h_cokernel_π_ker c K _) (sec10h_cokernel_π_ker c K _) he
  have hrel : bocksteinRel c K i =
      (LinearMap.range (LinearMap.lsmul R (K.X i) c) ⊔ LinearMap.range (K.d (i - 1) i).hom).comap
        (decalageCycles c K i).subtype := by
    rw [← sec10h_iSup_range_eq K i (i - 1) (by omega)]
    rfl
  let e3 : (bockstein c K hK).X i ≅
      ((cokernel (c • 𝟙 K)).sc' (i - 1) i (i + 1)).moduleCatLeftHomologyData.H :=
    LinearEquiv.toModuleIso ((Submodule.quotEquivOfEq _ _ hrel).trans E)
  exact ⟨e3 ≪≫ ((cokernel (c • 𝟙 K)).sc' (i - 1) i (i + 1)).moduleCatHomologyIso.symm ≪≫
    ((cokernel (c • 𝟙 K)).homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).symm⟩

section Sec10hProjectionHelpers

/-- A termwise surjective map of complexes of modules whose kernel is acyclic (stated on
elements) is a quasi-isomorphism. -/
private theorem sec10h_quasiIso_of_surjective {C D : CochainComplex (ModuleCat.{0} R) ℤ}
    (p : C ⟶ D) (hs : ∀ i, Function.Surjective (p.f i).hom)
    (hk : ∀ (i : ℤ) (x : C.X (i + 1)), (p.f (i + 1)).hom x = 0 →
      (C.d (i + 1) (i + 1 + 1)).hom x = 0 →
      ∃ y : C.X i, (p.f i).hom y = 0 ∧ (C.d i (i + 1)).hom y = x) :
    QuasiIso p := by
  have hepi : Epi p := HomologicalComplex.epi_of_epi_f p
    (fun i => (ModuleCat.epi_iff_surjective _).mpr (hs i))
  let S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
      mono_f := (inferInstance : Mono (kernel.ι p))
      epi_g := hepi }
  have hdeg : ∀ j (x : C.X j), (p.f j).hom x = 0 →
      ∃ n : (kernel p).X j, ((kernel.ι p).f j).hom n = x := by
    intro j x hx
    have hj := (HomologicalComplex.exact_iff_degreewise_exact S).mp hS.exact j
    rw [ShortComplex.moduleCat_exact_iff] at hj
    exact hj x hx
  have hinj : ∀ j, Function.Injective ((kernel.ι p).f j).hom := fun j => by
    have h1 : Mono ((HomologicalComplex.eval _ _ j).map (kernel.ι p)) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp h1
  have hzero : ∀ j (n : (kernel p).X j), (p.f j).hom (((kernel.ι p).f j).hom n) = 0 :=
    fun j n => by
      have h0 : (kernel.ι p).f j ≫ p.f j = 0 := by
        rw [← HomologicalComplex.comp_f, kernel.condition]
        rfl
      exact congrArg (fun f => f.hom n) h0
  have hacyc : ∀ j, (kernel p).ExactAt j := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro n hn
    have hn' : ((kernel p).d (i + 1) (i + 1 + 1)).hom n = 0 := hn
    obtain ⟨y, hy0, hy⟩ := hk i (((kernel.ι p).f (i + 1)).hom n) (hzero _ n) (by
      rw [← ModuleCat.comp_apply, (kernel.ι p).comm, ModuleCat.comp_apply, hn', map_zero])
    obtain ⟨m, rfl⟩ := hdeg i y hy0
    refine ⟨m, hinj (i + 1) ?_⟩
    have h3 : ((kernel.ι p).f (i + 1)).hom (((kernel p).d i (i + 1)).hom m) =
        (C.d i (i + 1)).hom (((kernel.ι p).f i).hom m) := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (kernel.ι p).comm]
    exact h3.trans hy
  have hz : ∀ j, IsZero ((kernel p).homology j) := fun j =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hacyc j)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have hepi' : Epi (HomologicalComplex.homologyMap p i) :=
    (hS.homology_exact₃ i (i + 1) (by simp)).epi_f ((hz (i + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The divided differential is determined by `c · (dx/c) = dx`. -/
private theorem sec10h_decalageDiv_eq (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) (y : K.X (i + 1))
    (h : (K.d i (i + 1)).hom x = c • y) : decalageDiv c K hK i x = y :=
  hK (i + 1) ((smul_decalageDiv c K hK i x).trans h)

/-- The projection `η_c K → (H^•(K/c), β_c)`, `x ↦ [x]`. -/
private def sec10h_toBockstein (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) : decalage c K hK ⟶ bockstein c K hK where
  f i := ModuleCat.ofHom (bocksteinRel c K i).mkQ
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [decalage_d]
    ext x
    exact bockstein_d_mk c K hK i x

private theorem sec10h_smul_toBockstein (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) :
    (c • 𝟙 (decalage c K hK)) ≫ sec10h_toBockstein c K hK = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : decalageCycles c K i)
  have hx : c • x ∈ bocksteinRel c K i :=
    Submodule.mem_comap.mpr (Submodule.mem_sup_left ⟨x.1, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero (bocksteinRel c K i)).mpr hx

/-- Any map `(η_c K)/c → (H^•(K/c), β_c)` inducing `x ↦ [x]` is a quasi-isomorphism: it is
termwise surjective, and its kernel `(cK^i + dK^{i-1})/c(η_c K)^i` is acyclic, a cocycle
`[cy + dz]` being the coboundary of `[cz]`. -/
private theorem sec10h_projection_quasiIso (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c)
    (π : cokernel (c • 𝟙 (decalage c K hK)) ⟶ bockstein c K hK)
    (hπ : ∀ i (x : decalageCycles c K i),
      (π.f i).hom (((cokernel.π (c • 𝟙 (decalage c K hK))).f i).hom x) =
        Submodule.Quotient.mk x) :
    QuasiIso π := by
  have hq : ∀ j (u : (cokernel (c • 𝟙 (decalage c K hK))).X j), ∃ x : decalageCycles c K j,
      ((cokernel.π (c • 𝟙 (decalage c K hK))).f j).hom x = u :=
    sec10h_cokernel_π_surjective c (decalage c K hK)
  have hqk : ∀ j (x : decalageCycles c K j),
      ((cokernel.π (c • 𝟙 (decalage c K hK))).f j).hom x = 0 ↔
        ∃ y : decalageCycles c K j, c • y = x :=
    sec10h_cokernel_π_ker c (decalage c K hK)
  have hqd : ∀ j (x : decalageCycles c K j),
      ((cokernel (c • 𝟙 (decalage c K hK))).d j (j + 1)).hom
          (((cokernel.π (c • 𝟙 (decalage c K hK))).f j).hom x) =
        ((cokernel.π (c • 𝟙 (decalage c K hK))).f (j + 1)).hom (decalageD c K hK j x) := by
    intro j x
    have hqd0 : ∀ t : (decalage c K hK).X j,
        ((cokernel (c • 𝟙 (decalage c K hK))).d j (j + 1)).hom
            (((cokernel.π (c • 𝟙 (decalage c K hK))).f j).hom t) =
          ((cokernel.π (c • 𝟙 (decalage c K hK))).f (j + 1)).hom
            (((decalage c K hK).d j (j + 1)).hom t) := fun t => by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        (cokernel.π (c • 𝟙 (decalage c K hK))).comm]
    exact (hqd0 x).trans (congrArg
      (fun f : (decalage c K hK).X j ⟶ (decalage c K hK).X (j + 1) =>
        ((cokernel.π (c • 𝟙 (decalage c K hK))).f (j + 1)).hom (f.hom x))
      (decalage_d c K hK j))
  refine sec10h_quasiIso_of_surjective π (fun i b => ?_) (fun i u hu hdu => ?_)
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact ⟨_, hπ i x⟩
  · obtain ⟨x, rfl⟩ := hq (i + 1) u
    have hx : x ∈ bocksteinRel c K (i + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp ((hπ (i + 1) x).symm.trans hu)
    obtain ⟨a, ha, w, hw, hxw⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hx)
    rw [sec10h_iSup_range_eq K (i + 1) i rfl] at hw
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hw
    have hxyz : c • y + (K.d i (i + 1)).hom z = x.1 := hxw
    have hdd : (K.d (i + 1) (i + 1 + 1)).hom ((K.d i (i + 1)).hom z) = 0 := by
      rw [← ModuleCat.comp_apply, K.d_comp_d]
      rfl
    have hdiv : decalageDiv c K hK (i + 1) x = (K.d (i + 1) (i + 1 + 1)).hom y :=
      sec10h_decalageDiv_eq c K hK (i + 1) x _ (by rw [← hxyz, map_add, map_smul, hdd, add_zero])
    obtain ⟨x', hx'⟩ := (hqk _ _).mp ((hqd (i + 1) x).symm.trans hdu)
    have hy : y ∈ decalageCycles c K (i + 1) :=
      ⟨x'.1, (congrArg Subtype.val hx').trans hdiv⟩
    have hz : c • z ∈ decalageCycles c K i := ⟨(K.d i (i + 1)).hom z, (map_smul _ c z).symm⟩
    have hdz : decalageDiv c K hK i ⟨c • z, hz⟩ = (K.d i (i + 1)).hom z :=
      sec10h_decalageDiv_eq c K hK i _ _ (map_smul _ c z)
    refine ⟨((cokernel.π (c • 𝟙 (decalage c K hK))).f i).hom
      (⟨c • z, hz⟩ : decalageCycles c K i), ?_, ?_⟩
    · rw [hπ]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.mem_comap.mpr (Submodule.mem_sup_left ⟨z, rfl⟩))
    · rw [hqd]
      have hsub : x - decalageD c K hK i ⟨c • z, hz⟩ =
          c • (⟨y, hy⟩ : decalageCycles c K (i + 1)) := Subtype.ext (by
        have h5 : x.1 - decalageDiv c K hK i ⟨c • z, hz⟩ = c • y := by
          rw [hdz, ← hxyz, add_sub_cancel_right]
        exact h5)
      have h0 := (hqk (i + 1) _).mpr ⟨_, hsub.symm⟩
      have h1 : ((cokernel.π (c • 𝟙 (decalage c K hK))).f (i + 1)).hom x -
          ((cokernel.π (c • 𝟙 (decalage c K hK))).f (i + 1)).hom
            (decalageD c K hK i ⟨c • z, hz⟩) = 0 :=
        (map_sub ((cokernel.π (c • 𝟙 (decalage c K hK))).f (i + 1)).hom _ _).symm.trans h0
      exact (sub_eq_zero.mp h1).symm

end Sec10hProjectionHelpers

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. The identification `(η_c K)/c ≃ (H^•(K/c), β_c)` on
the nose: for a scalar `c` regular in `R` and a termwise `c`-torsion-free complex `K`, there
is a quasi-isomorphism from the termwise quotient `coker(c : η_c K → η_c K)` to the Bockstein
complex which sends the residue of every `x ∈ (η_c K)^i` to the class of `x`. (An abstract
isomorphism as in `bms_decalage_quotient` may differ from this projection, e.g. by the sign
`−1` on `ℤ/3` in degree zero for `R = ℤ`, `c = 3`, `K = ℤ[0]`, which is a nonidentity
automorphism of `(ℤ/3)[0]` in `D(ℤ)`.) -/
theorem bockstein_projection {c : R} (hc : IsSMulRegular R c)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) c) :
    let d := c • 𝟙 (decalage c K hK)
    ∃ π : cokernel d ⟶ bockstein c K hK, QuasiIso π ∧
      ∀ i (x : decalageCycles c K i),
        π.f i ((cokernel.π d).f i x) = Submodule.Quotient.mk (p := bocksteinRel c K i) x := by
  intro d
  have hφ : d ≫ sec10h_toBockstein c K hK = 0 := sec10h_smul_toBockstein c K hK
  have hπ : ∀ i (x : decalageCycles c K i),
      ((cokernel.desc d _ hφ).f i).hom (((cokernel.π d).f i).hom x) =
        Submodule.Quotient.mk (p := bocksteinRel c K i) x := fun i x =>
    congrArg (fun g => (g.f i).hom x) (cokernel.π_desc d _ hφ)
  exact ⟨cokernel.desc d _ hφ, sec10h_projection_quasiIso c K hK _ hπ, hπ⟩

section Sec10hDecalageQuasiIso

private theorem sec10h_iCycles_injective (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    Function.Injective (C.iCycles i) :=
  (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance

private theorem sec10h_cyclesMk_val (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (x : C.X i)
    (hx : C.d i (i + 1) x = 0) : C.iCycles i (C.cyclesMk x (i + 1) (by simp) hx) = x :=
  C.i_cyclesMk x (i + 1) (by simp) hx

/-- The cohomology class of a cocycle. -/
private def sec10h_class (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (x : C.X i)
    (hx : C.d i (i + 1) x = 0) : C.homology i :=
  C.homologyπ i (C.cyclesMk x (i + 1) (by simp) hx)

/-- Two cocycles have the same class exactly when they differ by a coboundary. -/
private theorem sec10h_class_eq_iff (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (x y : C.X (i + 1)) (hx : C.d (i + 1) (i + 1 + 1) x = 0)
    (hy : C.d (i + 1) (i + 1 + 1) y = 0) :
    sec10h_class C (i + 1) x hx = sec10h_class C (i + 1) y hy ↔
      ∃ n : C.X i, C.d i (i + 1) n = x - y := by
  have hi := (ModuleCat.mono_iff_injective (C.homologyι (i + 1))).mp inferInstance
  have key : ∀ (z : C.X (i + 1)) (hz : C.d (i + 1) (i + 1 + 1) z = 0),
      C.homologyι (i + 1) (sec10h_class C (i + 1) z hz) = C.pOpcycles (i + 1) z := by
    intro z hz
    change C.homologyι (i + 1)
      (C.homologyπ (i + 1) (C.cyclesMk z (i + 1 + 1) (by simp) hz)) = _
    rw [← ModuleCat.comp_apply, HomologicalComplex.homology_π_ι, ModuleCat.comp_apply,
      sec10h_cyclesMk_val]
  rw [← hi.eq_iff, key, key]
  have h := (C.sc (i + 1)).moduleCat_pOpcycles_eq_iff x y
  change C.pOpcycles (i + 1) x = C.pOpcycles (i + 1) y ↔
    ∃ n : C.X ((ComplexShape.up ℤ).prev (i + 1)),
      C.d ((ComplexShape.up ℤ).prev (i + 1)) (i + 1) n = x - y at h
  rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)] at h
  exact h

private theorem sec10h_class_surjective (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (h : C.homology i) :
    ∃ (x : C.X i) (hx : C.d i (i + 1) x = 0), sec10h_class C i x hx = h := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance h
  have hx : C.d i (i + 1) (C.iCycles i z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d i (i + 1)) z
  refine ⟨C.iCycles i z, hx, ?_⟩
  dsimp only [sec10h_class]
  congr 1
  exact sec10h_iCycles_injective C i (C.i_cyclesMk _ _ _ _)

private theorem sec10h_homologyMap_class {C D : CochainComplex (ModuleCat.{0} R) ℤ} (g : C ⟶ D)
    (i : ℤ) (x : C.X i) (hx : C.d i (i + 1) x = 0) (hy : D.d i (i + 1) (g.f i x) = 0) :
    HomologicalComplex.homologyMap g i (sec10h_class C i x hx) =
      sec10h_class D i (g.f i x) hy := by
  dsimp only [sec10h_class]
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply sec10h_iCycles_injective
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
    sec10h_cyclesMk_val, sec10h_cyclesMk_val]

private theorem sec10h_decalage_d_apply (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) :
    (decalage c K hK).d i (i + 1) x = decalageD c K hK i x :=
  congrArg (fun g : (decalage c K hK).X i ⟶ (decalage c K hK).X (i + 1) => g.hom x)
    (decalage_d c K hK i)

/-- The cocycles of `η_c K` are the cocycles of `K`. -/
private theorem sec10h_decalage_cocycle_iff (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x : decalageCycles c K i) :
    (decalage c K hK).d i (i + 1) x = 0 ↔ K.d i (i + 1) x.1 = 0 := by
  constructor
  · intro h
    have h1 : decalageD c K hK i x = 0 := (sec10h_decalage_d_apply c K hK i x).symm.trans h
    have h2 : decalageDiv c K hK i x = 0 := congrArg Subtype.val h1
    exact (smul_decalageDiv c K hK i x).symm.trans (by rw [h2, smul_zero])
  · intro h
    refine (sec10h_decalage_d_apply c K hK i x).trans (Subtype.ext ?_)
    exact sec10h_decalageDiv_eq c K hK i x 0 (h.trans (smul_zero c).symm)

/-- `H^i(η_c K)` embeds in `H^i(K)` by `[x] ↦ [c x]`: this is `H^i(K)/H^i(K)[c]`. -/
private theorem sec10h_decalage_class_eq_iff (c : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) (i : ℤ) (x y : decalageCycles c K (i + 1))
    (hx : (decalage c K hK).d (i + 1) (i + 1 + 1) x = 0)
    (hy : (decalage c K hK).d (i + 1) (i + 1 + 1) y = 0)
    (hx' : K.d (i + 1) (i + 1 + 1) (c • x.1) = 0) (hy' : K.d (i + 1) (i + 1 + 1) (c • y.1) = 0) :
    sec10h_class (decalage c K hK) (i + 1) x hx = sec10h_class (decalage c K hK) (i + 1) y hy ↔
      sec10h_class K (i + 1) (c • x.1) hx' = sec10h_class K (i + 1) (c • y.1) hy' := by
  refine (sec10h_class_eq_iff (decalage c K hK) i x y hx hy).trans
    (Iff.trans ?_ (sec10h_class_eq_iff K i _ _ hx' hy').symm)
  constructor
  · rintro ⟨(w : decalageCycles c K i), hw⟩
    have hw' : decalageD c K hK i w = x - y := (sec10h_decalage_d_apply c K hK i w).symm.trans hw
    have h2 : decalageDiv c K hK i w = x.1 - y.1 := congrArg Subtype.val hw'
    exact ⟨w.1, (smul_decalageDiv c K hK i w).symm.trans (by rw [h2, smul_sub])⟩
  · rintro ⟨n, hn⟩
    have hn' : (K.d i (i + 1)).hom n = c • (x.1 - y.1) := hn.trans (smul_sub c x.1 y.1).symm
    have hmem : n ∈ decalageCycles c K i := ⟨x.1 - y.1, hn'.symm⟩
    refine ⟨(⟨n, hmem⟩ : decalageCycles c K i), ?_⟩
    refine (sec10h_decalage_d_apply c K hK i ⟨n, hmem⟩).trans (Subtype.ext ?_)
    exact sec10h_decalageDiv_eq c K hK i ⟨n, hmem⟩ _ hn'

private theorem sec10h_decalageMap_mem (c : R) {M N : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : M ⟶ N) (i : ℤ) (x : M.X i) (hx : x ∈ decalageCycles c M i) :
    (f.f i).hom x ∈ decalageCycles c N i := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨(f.f (i + 1)).hom y, ?_⟩
  have hy' : c • y = (M.d i (i + 1)).hom x := hy
  have h1 : c • (f.f (i + 1)).hom y = (N.d i (i + 1)).hom ((f.f i).hom x) := by
    rw [← map_smul, hy', ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.comm]
  exact h1

/-- Functoriality of `η_c`. -/
private def sec10h_decalageMap (c : R) {M N : CochainComplex (ModuleCat.{0} R) ℤ}
    (hM : ∀ i, IsSMulRegular (M.X i) c) (hN : ∀ i, IsSMulRegular (N.X i) c) (f : M ⟶ N) :
    decalage c M hM ⟶ decalage c N hN where
  f i := ModuleCat.ofHom ((f.f i).hom.restrict (sec10h_decalageMap_mem c f i))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [decalage_d, decalage_d]
    ext x
    apply Subtype.ext
    have h1 : decalageDiv c N hN i ⟨(f.f i).hom x.1, sec10h_decalageMap_mem c f i x.1 x.2⟩ =
        (f.f (i + 1)).hom (decalageDiv c M hM i x) := by
      apply sec10h_decalageDiv_eq
      have h2 : (N.d i (i + 1)).hom ((f.f i).hom x.1) = (f.f (i + 1)).hom ((M.d i (i + 1)).hom x.1) := by
        rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.comm]
      exact h2.trans ((congrArg (f.f (i + 1)).hom (smul_decalageDiv c M hM i x).symm).trans
        (map_smul (f.f (i + 1)).hom c _))
    exact h1

/-- `η_c` carries quasi-isomorphisms of termwise `c`-torsion-free complexes to
quasi-isomorphisms, since `H^i(η_c K) = H^i(K)/H^i(K)[c]`. -/
private theorem sec10h_decalageMap_quasiIso (c : R) {M N : CochainComplex (ModuleCat.{0} R) ℤ}
    (hM : ∀ i, IsSMulRegular (M.X i) c) (hN : ∀ i, IsSMulRegular (N.X i) c) (f : M ⟶ N)
    (hf : QuasiIso f) : QuasiIso (sec10h_decalageMap c hM hN f) := by
  have hbij : ∀ j, Function.Bijective (HomologicalComplex.homologyMap f j) := fun j =>
    (ConcreteCategory.isIso_iff_bijective _).mp
      ((quasiIsoAt_iff_isIso_homologyMap f j).mp ((quasiIso_iff f).mp hf j))
  have hcomm : ∀ (i : ℤ) (x : M.X i),
      (N.d i (i + 1)).hom ((f.f i).hom x) = (f.f (i + 1)).hom ((M.d i (i + 1)).hom x) := by
    intro i x
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.comm]
  have hsm : ∀ (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (x : K.X i),
      K.d i (i + 1) x = 0 → K.d i (i + 1) (c • x) = 0 := fun K i x hx =>
    (map_smul (K.d i (i + 1)).hom c x).trans ((congrArg (c • ·) hx).trans (smul_zero c))
  have hval : ∀ (i : ℤ) (x : decalageCycles c M i),
      (((sec10h_decalageMap c hM hN f).f i).hom x : decalageCycles c N i).1 =
        (f.f i).hom x.1 := fun _ _ => rfl
  rw [quasiIso_iff]
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro z1 z2 hz
    obtain ⟨(x1 : decalageCycles c M (i + 1)), hx1, rfl⟩ := sec10h_class_surjective _ (i + 1) z1
    obtain ⟨(x2 : decalageCycles c M (i + 1)), hx2, rfl⟩ := sec10h_class_surjective _ (i + 1) z2
    have hx1' := hsm M _ _ ((sec10h_decalage_cocycle_iff c M hM (i + 1) x1).mp hx1)
    have hx2' := hsm M _ _ ((sec10h_decalage_cocycle_iff c M hM (i + 1) x2).mp hx2)
    have hfx : ∀ x : decalageCycles c M (i + 1), (decalage c M hM).d (i + 1) (i + 1 + 1) x = 0 →
        (decalage c N hN).d (i + 1) (i + 1 + 1)
          (((sec10h_decalageMap c hM hN f).f (i + 1)).hom x) = 0 := fun x hx => by
      have h1 : ∀ t : (decalage c M hM).X (i + 1),
          ((decalage c N hN).d (i + 1) (i + 1 + 1)).hom
            (((sec10h_decalageMap c hM hN f).f (i + 1)).hom t) =
          ((sec10h_decalageMap c hM hN f).f (i + 1 + 1)).hom
            (((decalage c M hM).d (i + 1) (i + 1 + 1)).hom t) := fun t => by
        rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (sec10h_decalageMap c hM hN f).comm]
      exact (h1 x).trans ((congrArg _ hx).trans (map_zero _))
    rw [sec10h_homologyMap_class _ _ _ hx1 (hfx x1 hx1),
      sec10h_homologyMap_class _ _ _ hx2 (hfx x2 hx2)] at hz
    have hN1 : N.d (i + 1) (i + 1 + 1) (c • (f.f (i + 1)).hom x1.1) = 0 :=
      hsm N _ _ ((sec10h_decalage_cocycle_iff c N hN (i + 1) _).mp (hfx x1 hx1))
    have hN2 : N.d (i + 1) (i + 1 + 1) (c • (f.f (i + 1)).hom x2.1) = 0 :=
      hsm N _ _ ((sec10h_decalage_cocycle_iff c N hN (i + 1) _).mp (hfx x2 hx2))
    have hz' := (sec10h_decalage_class_eq_iff c N hN i _ _ (hfx x1 hx1) (hfx x2 hx2) hN1 hN2).mp hz
    refine (sec10h_decalage_class_eq_iff c M hM i x1 x2 hx1 hx2 hx1' hx2').mpr ((hbij (i + 1)).1 ?_)
    have e1 : (f.f (i + 1)).hom (c • x1.1) = c • (f.f (i + 1)).hom x1.1 := map_smul _ c _
    have e2 : (f.f (i + 1)).hom (c • x2.1) = c • (f.f (i + 1)).hom x2.1 := map_smul _ c _
    rw [sec10h_homologyMap_class f _ _ hx1' (e1 ▸ hN1),
      sec10h_homologyMap_class f _ _ hx2' (e2 ▸ hN2)]
    have hz'' : sec10h_class N (i + 1) ((f.f (i + 1)).hom (c • x1.1)) (e1 ▸ hN1) =
        sec10h_class N (i + 1) ((f.f (i + 1)).hom (c • x2.1)) (e2 ▸ hN2) := by
      refine (sec10h_class_eq_iff N i _ _ _ _).mpr ?_
      obtain ⟨n, hn⟩ := (sec10h_class_eq_iff N i _ _ hN1 hN2).mp hz'
      exact ⟨n, hn.trans (by rw [e1, e2])⟩
    exact hz''
  · intro z
    obtain ⟨(x : decalageCycles c N (i + 1)), hx, rfl⟩ := sec10h_class_surjective _ (i + 1) z
    have hx0 : N.d (i + 1) (i + 1 + 1) x.1 = 0 :=
      (sec10h_decalage_cocycle_iff c N hN (i + 1) x).mp hx
    obtain ⟨ζ, hζ⟩ := (hbij (i + 1)).2 (sec10h_class N (i + 1) x.1 hx0)
    obtain ⟨a, ha, rfl⟩ := sec10h_class_surjective M (i + 1) ζ
    have hfa : N.d (i + 1) (i + 1 + 1) ((f.f (i + 1)).hom a) = 0 :=
      (hcomm (i + 1) a).trans ((congrArg _ ha).trans (map_zero _))
    rw [sec10h_homologyMap_class f _ _ ha hfa] at hζ
    obtain ⟨n, hn⟩ := (sec10h_class_eq_iff N i _ _ hfa hx0).mp hζ
    have hamem : a ∈ decalageCycles c M (i + 1) := ⟨0, (smul_zero c).trans ha.symm⟩
    have ha' : (decalage c M hM).d (i + 1) (i + 1 + 1) (⟨a, hamem⟩ : decalageCycles c M (i + 1)) = 0 :=
      (sec10h_decalage_cocycle_iff c M hM (i + 1) ⟨a, hamem⟩).mpr ha
    have hfa' : (decalage c N hN).d (i + 1) (i + 1 + 1)
        (((sec10h_decalageMap c hM hN f).f (i + 1)).hom
          (⟨a, hamem⟩ : decalageCycles c M (i + 1))) = 0 :=
      (sec10h_decalage_cocycle_iff c N hN (i + 1) _).mpr hfa
    refine ⟨sec10h_class (decalage c M hM) (i + 1) (⟨a, hamem⟩ : decalageCycles c M (i + 1)) ha', ?_⟩
    rw [sec10h_homologyMap_class _ _ _ ha' hfa']
    refine (sec10h_decalage_class_eq_iff c N hN i _ x hfa' hx (hsm N _ _ hfa) (hsm N _ _ hx0)).mpr ?_
    refine (sec10h_class_eq_iff N i _ _ _ _).mpr ⟨c • n, ?_⟩
    have hn' : (N.d i (i + 1)).hom n = (f.f (i + 1)).hom a - x.1 := hn
    have h3 : (N.d i (i + 1)).hom (c • n) = c • (f.f (i + 1)).hom a - c • x.1 := by
      rw [map_smul, hn', smul_sub]
    exact h3

end Sec10hDecalageQuasiIso

end Decalage

/-! ### A nonzero Bockstein differential -/

section Sec10hSanityHelpers

/-- The complex with `ℤ[q]` in every degree, differential `h` out of degree zero and zero
elsewhere. -/
private def sec10h_sanityComplex : CochainComplex (ModuleCat.{0} (Polynomial ℤ)) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of (Polynomial ℤ) (Polynomial ℤ))
    (fun i => if i = 0 then ModuleCat.ofHom (LinearMap.lsmul (Polynomial ℤ) (Polynomial ℤ) h)
      else 0)
    (fun i => by
      by_cases hi : i = 0
      · subst hi
        rw [ite_eq_right (show ¬ ((0 : ℤ) + 1 = 0) by norm_num), Limits.comp_zero]
      · rw [ite_eq_right hi, Limits.zero_comp])

private theorem sec10h_sanity_d_zero (x : Polynomial ℤ) :
    (sec10h_sanityComplex.d 0 (0 + 1)).hom x = h * x := by
  have h0 : sec10h_sanityComplex.d 0 (0 + 1) =
      if (0 : ℤ) = 0 then ModuleCat.ofHom (LinearMap.lsmul (Polynomial ℤ) (Polynomial ℤ) h)
        else 0 :=
    CochainComplex.of_d (fun _ : ℤ => ModuleCat.of (Polynomial ℤ) (Polynomial ℤ))
      (fun i => if i = 0 then ModuleCat.ofHom (LinearMap.lsmul (Polynomial ℤ) (Polynomial ℤ) h)
        else 0) 0
  have h1 : sec10h_sanityComplex.d 0 (0 + 1) =
      ModuleCat.ofHom (LinearMap.lsmul (Polynomial ℤ) (Polynomial ℤ) h) :=
    h0.trans (ite_eq_left rfl)
  rw [h1]
  rfl

private theorem sec10h_h_isSMulRegular : IsSMulRegular (Polynomial ℤ) h :=
  fun _ _ hab => mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℤ)) hab

private theorem sec10h_sanity_regular (i : ℤ) : IsSMulRegular (sec10h_sanityComplex.X i) h :=
  sec10h_h_isSMulRegular

private theorem sec10h_sanity_range_le :
    ⨆ j : ℤ, LinearMap.range (sec10h_sanityComplex.d j (0 + 1)).hom ≤
      LinearMap.range (LinearMap.lsmul (Polynomial ℤ) (sec10h_sanityComplex.X (0 + 1)) h) := by
  refine iSup_le fun j => ?_
  rintro _ ⟨z, rfl⟩
  by_cases hj : j = 0
  · subst hj
    exact ⟨z, (sec10h_sanity_d_zero z).symm⟩
  · have h0 : sec10h_sanityComplex.d j (0 + 1) = 0 :=
      sec10h_sanityComplex.shape _ _ (fun hjk => hj (by
        have : j + 1 = 0 + 1 := hjk
        omega))
    rw [h0]
    exact Submodule.zero_mem _

private theorem sec10h_sanity_bocksteinD_ne :
    bocksteinD h sec10h_sanityComplex sec10h_sanity_regular 0 ≠ 0 := by
  intro hzero
  have hmem : (1 : Polynomial ℤ) ∈ decalageCycles h sec10h_sanityComplex 0 :=
    ⟨(1 : Polynomial ℤ), (sec10h_sanity_d_zero 1).symm⟩
  let x : decalageCycles h sec10h_sanityComplex 0 := ⟨(1 : Polynomial ℤ), hmem⟩
  have h1 : (Submodule.Quotient.mk (decalageD h sec10h_sanityComplex sec10h_sanity_regular 0 x) :
      decalageCycles h sec10h_sanityComplex (0 + 1) ⧸ bocksteinRel h sec10h_sanityComplex (0 + 1))
      = 0 := congrArg (fun f => f (Submodule.Quotient.mk x)) hzero
  have h2 := (Submodule.Quotient.mk_eq_zero _).mp h1
  have h3 : decalageDiv h sec10h_sanityComplex sec10h_sanity_regular 0 x ∈
      LinearMap.range (LinearMap.lsmul (Polynomial ℤ) (sec10h_sanityComplex.X (0 + 1)) h) :=
    (sup_le le_rfl sec10h_sanity_range_le) (Submodule.mem_comap.mp h2)
  obtain ⟨(v : Polynomial ℤ), hv⟩ := h3
  have h4 : decalageDiv h sec10h_sanityComplex sec10h_sanity_regular 0 x = (1 : Polynomial ℤ) := by
    apply sec10h_sanity_regular (0 + 1)
    exact (smul_decalageDiv h sec10h_sanityComplex sec10h_sanity_regular 0 x).trans
      (sec10h_sanity_d_zero 1)
  have h5 : h * v = 1 := hv.trans h4
  exact Polynomial.not_isUnit_X_sub_C (1 : ℤ) (IsUnit.of_mul_eq_one _ h5)

end Sec10hSanityHelpers

section BocksteinSanity

local notation "S" => Polynomial ℤ

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. Non-vacuity of the Bockstein differential: there is a
termwise `h`-torsion-free complex over `S` (the complex `S →h S` in degrees `0, 1`) with
`β_h ≠ 0` in degree zero, and `h` is regular in `S`. -/
theorem beta_sanity :
    ∃ (K : CochainComplex (ModuleCat.{0} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) h),
      IsSMulRegular S h ∧ bocksteinD h K hK 0 ≠ 0 :=
  ⟨sec10h_sanityComplex, sec10h_sanity_regular, sec10h_h_isSMulRegular,
    sec10h_sanity_bocksteinD_ne⟩

end BocksteinSanity

/-! ### The derived décalage `Lη_c` -/

section Sec10hIsoHelpers

/-- If every element of `K^i` lies in `(η_c K)^i` and the divided differential is the
differential, then `η_c K ≅ K`. -/
private theorem sec10h_decalageIso {R : Type} [CommRing R] (c : R)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) c)
    (h1 : ∀ i, decalageCycles c K i = ⊤)
    (h2 : ∀ i (x : decalageCycles c K i), decalageDiv c K hK i x = (K.d i (i + 1)).hom x) :
    Nonempty (decalage c K hK ≅ K) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun i => LinearEquiv.toModuleIso
      ((LinearEquiv.ofEq _ _ (h1 i)).trans Submodule.topEquiv)) ?_⟩
  rintro i j (rfl : i + 1 = j)
  rw [decalage_d]
  ext x
  exact (h2 i x).symm

/-- `c` is regular on every term of `R[0]`. -/
private theorem sec10h_single_regular {R : Type} [CommRing R] {c : R} (hc : IsSMulRegular R c)
    (i : ℤ) : IsSMulRegular
      (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).X i) c := by
  by_cases hi : i = 0
  · subst hi
    intro x y hxy
    have hxy' : c • x = c • y := hxy
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)
    have hinj : Function.Injective e.hom.hom :=
      (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    apply hinj
    apply hc
    have h3 : c • e.hom.hom x = c • e.hom.hom y := by
      rw [← map_smul, ← map_smul, hxy']
    exact h3
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) i hi)
    intro x y _
    exact Subsingleton.elim _ _

/-- The décalage of `R[0]` is `R[0]`. -/
private theorem sec10h_single_decalageIso {R : Type} [CommRing R] {c : R}
    (hc : IsSMulRegular R c) :
    Nonempty (decalage c ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)) (sec10h_single_regular hc) ≅
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)) := by
  have hd : ∀ i j : ℤ, ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).d i j = 0 := fun i j => HomologicalComplex.single_obj_d _ _ _ _ _
  refine sec10h_decalageIso c _ _ (fun i => eq_top_iff.mpr fun x _ => ⟨0, ?_⟩) (fun i x => ?_)
  · rw [hd, LinearMap.lsmul_apply, smul_zero]
    rfl
  · apply sec10h_single_regular hc (i + 1)
    have h3 := smul_decalageDiv c _ (sec10h_single_regular hc) i x
    rw [hd] at h3 ⊢
    exact h3.trans (smul_zero c).symm

end Sec10hIsoHelpers

section DerivedDecalage

open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]

/-- Paper: Complete §I.3.1.3. `L` is the derived décalage `Lη_c K`: as on p. 37 the scalar `c`
is regular in `R`, `K` is represented by a termwise `c`-torsion-free complex `M` and `L` by
`η_c M`. Derived functors are unique only up to isomorphism, so `Lη_c` is recorded by this
relation (well defined by `IsLEta.nonempty_iso`). The regularity conjunct is load-bearing:
for `R = ℤ × ℤ`, `c = (2, 0)` and the complex with `ℤ` (via the first projection) in every
degree and zero differential, `c` is injective on every term but kills `(0, 1) ∈ R`; the
termwise helpers `decalage`, `bockstein` keep the more general hypothesis. -/
@[expose] def IsLEta (c : R) (K L : DerivedCategory (ModuleCat.{0} R)) : Prop :=
  IsSMulRegular R c ∧
  ∃ (M : CochainComplex (ModuleCat.{0} R) ℤ) (hM : ∀ i, IsSMulRegular (M.X i) c),
    Nonempty (DerivedCategory.Q.obj M ≅ K) ∧
    Nonempty (DerivedCategory.Q.obj (decalage c M hM) ≅ L)

/-- Paper: Complete §I.3.1.3. Non-vacuity of `IsLEta`: for a regular scalar `c`, every object
has a derived décalage, computed on a termwise free (hence `c`-torsion-free) resolution. -/
theorem exists_isLEta {c : R} (hc : IsSMulRegular R c) (K : DerivedCategory (ModuleCat.{0} R)) :
    ∃ L, IsLEta c K L := by
  obtain ⟨P, f, -, hflat, hf, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage K)
  have hl : IsLeftRegular c := hc.isLeftRegular
  have hreg : IsRegular c := ⟨hl, fun a b (hab : a * c = b * c) =>
    hl (show c * a = c * b by rw [mul_comm c a, mul_comm c b, hab])⟩
  have hP : ∀ i, IsSMulRegular (P.X i) c := fun i =>
    have := hflat i
    Module.Flat.isSMulRegular_of_isRegular hreg
  have := hf
  exact ⟨DerivedCategory.Q.obj (decalage c P hP), hc, P, hP,
    ⟨asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso K⟩, ⟨Iso.refl _⟩⟩

/-- Paper: Complete §I.3.1.3. `Lη_c` is well defined: any two values are isomorphic. As on
p. 37 ("for a regular scalar `c`"), `c` is assumed regular in `R`. A project theorem: it
compares two existentially chosen resolutions, so besides the fact that `η_c` carries
quasi-isomorphisms of `c`-torsion-free complexes to quasi-isomorphisms (cf. [BMS, Lemma 6.4
and Corollary 6.5], Publ. Math. IHÉS 128 (2018); numbering not checked against the source)
the proof needs a comparison of the two resolutions. -/
theorem IsLEta.nonempty_iso {c : R} (hc : IsSMulRegular R c)
    {K L L' : DerivedCategory (ModuleCat.{0} R)}
    (hL : IsLEta c K L) (hL' : IsLEta c K L') : Nonempty (L ≅ L') := by
  obtain ⟨-, M, hM, ⟨eM⟩, ⟨eL⟩⟩ := hL
  obtain ⟨-, M', hM', ⟨eM'⟩, ⟨eL'⟩⟩ := hL'
  obtain ⟨X, s, hs, g, hfac⟩ := DerivedCategory.right_fac (eM ≪≫ eM'.symm).hom
  have hg : IsIso (DerivedCategory.Q.map g) := by
    have h1 : DerivedCategory.Q.map g = DerivedCategory.Q.map s ≫ (eM ≪≫ eM'.symm).hom := by
      rw [hfac, IsIso.hom_inv_id_assoc]
    rw [h1]
    infer_instance
  obtain ⟨P, r, -, hflat, hr, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution X
  have hl : IsLeftRegular c := hc.isLeftRegular
  have hreg : IsRegular c := ⟨hl, fun a b (hab : a * c = b * c) =>
    hl (show c * a = c * b by rw [mul_comm c a, mul_comm c b, hab])⟩
  have hP : ∀ i, IsSMulRegular (P.X i) c := fun i =>
    have := hflat i
    Module.Flat.isSMulRegular_of_isRegular hreg
  have hs' : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  have hg' : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mp hg
  have q1 : QuasiIso (r ≫ s) := inferInstance
  have q2 : QuasiIso (r ≫ g) := inferInstance
  have i1 := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (sec10h_decalageMap_quasiIso c hP hM (r ≫ s) q1)
  have i2 := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (sec10h_decalageMap_quasiIso c hP hM' (r ≫ g) q2)
  exact ⟨eL.symm ≪≫ (asIso (DerivedCategory.Q.map (sec10h_decalageMap c hP hM (r ≫ s)))).symm ≪≫
    asIso (DerivedCategory.Q.map (sec10h_decalageMap c hP hM' (r ≫ g))) ≪≫ eL'⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. At `m = 1` the décalage is the identity since
`[1]_q = 1`: `Lη_1 K ≅ K`. -/
theorem IsLEta.one {K L : DerivedCategory (ModuleCat.{0} R)} (hL : IsLEta 1 K L) :
    Nonempty (L ≅ K) := by
  obtain ⟨-, M, hM, ⟨e1⟩, ⟨e2⟩⟩ := hL
  obtain ⟨e⟩ := sec10h_decalageIso 1 M hM
    (fun i => eq_top_iff.mpr fun x _ => ⟨(M.d i (i + 1)).hom x, one_smul R _⟩)
    (fun i x => (one_smul R _).symm.trans (smul_decalageDiv 1 M hM i x))
  exact ⟨e2.symm ≪≫ DerivedCategory.Q.mapIso e ≪≫ e1⟩

/-- Paper: Complete §I.3.1.3. Nontriviality of `Lη_c`: on the free module in degree zero the
décalage is the identity, `Lη_c (R[0]) ≅ R[0]`. -/
theorem isLEta_single {c : R} (hc : IsSMulRegular R c) :
    IsLEta c ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R))
      ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)) := by
  obtain ⟨e⟩ := sec10h_single_decalageIso hc
  have e0 := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} R) 0).app (ModuleCat.of R R)
  exact ⟨hc, _, sec10h_single_regular hc, ⟨e0.symm⟩, ⟨DerivedCategory.Q.mapIso e ≪≫ e0.symm⟩⟩

/-- Paper: Complete Equation (I.3.1.3.2), p. 75. With the trivialization by `c^i`,
`(Lη_c K)/ᴸc ≃ (H^•(K/ᴸc), β_c)` for a regular scalar `c` (p. 37) and a termwise
`c`-torsion-free complex `K`, as an abstract isomorphism in `D(R)`; the specified
projection is `bockstein_projection`. Regularity of `c` in `R` cannot be dropped in general:
for `R = ℤ[x,y]/(xy)`, `c = x`, `K = (R/(y))[0]`, the left side has `H^{-2} ≅ ℤ` while the
Bockstein complex is `ℤ[0]`. A project theorem; cf. [BMS, Proposition 6.12], Publ. Math.
IHÉS 128 (2018) (numbering not checked against the source). -/
theorem bms_decalage_quotient {c : R} (hc : IsSMulRegular R c) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) c) :
    Nonempty (((canonicalDerivedTensorProductFunctor R).obj
        (DerivedCategory.Q.obj (decalage c K hK))).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj
          (ModuleCat.of R (R ⧸ Ideal.span {c}))) ≅
      DerivedCategory.Q.obj (bockstein c K hK)) := by
  have hη : ∀ i, IsSMulRegular ((decalage c K hK).X i) c :=
    fun i => IsSMulRegular.submodule (decalageCycles c K i) c (hK i)
  obtain ⟨e⟩ := derivedTensor_regular_quotient hc (decalage c K hK) hη
  obtain ⟨π, hπ, -⟩ := bockstein_projection hc K hK
  exact ⟨e ≪≫ asIso (DerivedCategory.Q.map π)⟩

end DerivedDecalage

end Masullo.ADII.Hab
