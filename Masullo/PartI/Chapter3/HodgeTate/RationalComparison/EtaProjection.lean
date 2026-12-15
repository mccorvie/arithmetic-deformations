module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.Linear
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import StacksFrontier.Homology.KFlat.Flat

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2906–2920, 3082–3094).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5596–5617, 5771–5784).

We compare the décalages for `c = t * b` and `t` directly. After specialization
the inclusion of their terms is invertible since multiplication by `b` goes
in the other direction. The divided differentials force the factor `b^i`.
We then use the projection of (10.5.1) for the primitive divisor `t`.
-/

public section
noncomputable section

namespace Masullo.ADII.Hab

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct ChangeOfRings

section PrincipalReduction

open scoped Pointwise

variable {R : Type} [CommRing R] (t : R)
local notation "q" => Ideal.Quotient.mk (Ideal.span (Set.singleton t))
local notation "F" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars q) (ComplexShape.up ℤ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

private theorem eta_unit_exact (M : ModuleCat.{0} R) :
    Function.Exact (fun x : M => t • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  let I := Ideal.span {t}
  let e : ((ModuleCat.extendScalars q ⋙ ModuleCat.restrictScalars q).obj M) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) :=
    TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((η).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def etaReduction (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    K ⟶ (U).obj ((F).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

/-- Identify the categorical cokernel with reduction of the complex,
retaining the quotient map on representatives. -/
private theorem eta_reduction_iso (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ e : cokernel (t • 𝟙 K) ≅ (U).obj ((F).obj K),
      cokernel.π (t • 𝟙 K) ≫ e.hom = etaReduction t K := by
  have w : (t • 𝟙 K) ≫ etaReduction t K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((eta_unit_exact t (K.X i)).1 _).mpr ⟨x, rfl⟩
  have h : (ShortComplex.mk _ _ w).ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    obtain ⟨hex, hs⟩ := eta_unit_exact t (K.X i)
    exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs
  let a := cokernelIsCokernel (t • 𝟙 K)
  exact ⟨a.coconePointUniqueUpToIso h.gIsCokernel,
    a.comp_coconePointUniqueUpToIso_hom h.gIsCokernel WalkingParallelPair.one⟩

private theorem eta_reduction_isIso (W : CochainComplex (ModuleCat.{0} R) ℤ)
    (hW : ∀ i (x : W.X i), t • x = 0) : IsIso (etaReduction t W) := by
  have : ∀ i, IsIso ((etaReduction t W).f i) := by
    intro i
    change IsIso ((η).app (W.X i))
    rw [ConcreteCategory.isIso_iff_bijective]
    obtain ⟨hex, hs⟩ := eta_unit_exact t (W.X i)
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, hs⟩
    obtain ⟨y, hy⟩ := (hex x).mp hx
    exact hy.symm.trans (hW i y)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- A quasi-isomorphism from the cokernel to a complex killed by `t` becomes
the base change of its composite with the cokernel projection. -/
private theorem eta_quotient_quasiIso {K W : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : ∀ i, IsSMulRegular (K.X i) t) (hW : ∀ i (x : W.X i), t • x = 0)
    (p : cokernel (t • 𝟙 K) ⟶ W) (hp : QuasiIso p) :
    QuasiIso ((F).map (cokernel.π (t • 𝟙 K) ≫ p)) := by
  obtain ⟨e, he⟩ := eta_reduction_iso t K hK
  have := eta_reduction_isIso t W hW
  let v := cokernel.π (t • 𝟙 K) ≫ p
  have hv : e.hom ≫ (U).map ((F).map v) = p ≫ etaReduction t W := by
    apply (cancel_epi (cokernel.π (t • 𝟙 K))).mp
    rw [← Category.assoc, he, ← Category.assoc]
    ext i : 1
    exact ((η).naturality (v.f i)).symm
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars q)).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk e (asIso (etaReduction t W)) hv)).mp hp

end PrincipalReduction

section Projection

variable {R T : Type} [CommRing R] [CommRing T]

private theorem eta_flat_quasiIso {B : Type} [CommRing B] (f : R →+* B) (g : B →+* T)
    (hg : g.Flat) {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (v : X ⟶ Y)
    (hv : QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map v)) :
    QuasiIso (((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).map v) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  have : (ModuleCat.extendScalars g).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality v).symm)).mp
      (quasiIso_map_of_preservesHomology _ (ModuleCat.extendScalars g))

private def etaClass (t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) : decalage t K hK ⟶ bockstein t K hK where
  f i := ModuleCat.ofHom (bocksteinRel t K i).mkQ
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [decalage_d]
    ext x
    exact bockstein_d_mk t K hK i x

private theorem eta_regular (t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    IsSMulRegular ((decalage t K hK).X i) t := by
  intro x y h
  exact Subtype.ext (hK i (congrArg Subtype.val h))

private theorem bockstein_annihilated (t : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) (x : (bockstein t K hK).X i) :
    t • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (bocksteinRel t K i) x
  exact (Submodule.Quotient.mk_eq_zero (bocksteinRel t K i)).mpr
    (show t • y ∈ bocksteinRel t K i from
      Submodule.mem_comap.mpr (Submodule.mem_sup_left ⟨y.val, rfl⟩))

/-- With the class map fixed before specialization, the flat extension is
needed only over the primitive quotient. -/
private theorem etaClass_quasiIso {t : R} (ht : IsSMulRegular R t)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* T)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* T, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
      (etaClass t K hK)) := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨p, hp, hπ⟩ := bockstein_projection ht K hK
  have he : etaClass t K hK = cokernel.π (t • 𝟙 (decalage t K hK)) ≫ p := by
    ext i : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (hπ i x).symm
  rw [he]
  exact eta_flat_quasiIso _ g hg _ (eta_quotient_quasiIso t (eta_regular t K hK)
    (bockstein_annihilated t K hK) p hp)

end Projection

section ChangeDivisor

variable {R k : Type} [CommRing R] [Field k] {c t b : R}

private theorem eta_map_smul (f : R →+* k) {M N : ModuleCat.{0} R} (b : R) (v : M ⟶ N) :
    (ModuleCat.extendScalars f).map (b • v) = f b • (ModuleCat.extendScalars f).map v := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact ((ModuleCat.extendRestrictScalarsAdj f).unit.app N).hom.map_smul b (v x)

/-- After specialization, two maps whose composites are multiplication by
`b` give an isomorphism even after scaling the forward map by `a`. -/
private theorem eta_scaled_isIso (f : R →+* k) (hb : f b ≠ 0) (a : k) (ha : a ≠ 0)
    {M N : ModuleCat.{0} R} (v : M ⟶ N) (w : N ⟶ M)
    (hvw : v ≫ w = b • 𝟙 M) (hwv : w ≫ v = b • 𝟙 N) :
    IsIso (a • (ModuleCat.extendScalars f).map v) := by
  refine ⟨⟨(a * f b)⁻¹ • (ModuleCat.extendScalars f).map w, ?_, ?_⟩⟩
  · rw [Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp, hvw, eta_map_smul,
      CategoryTheory.Functor.map_id, smul_smul, smul_smul, mul_comm a, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero ha hb), one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp, hwv, eta_map_smul,
      CategoryTheory.Functor.map_id, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero ha hb), one_smul]

private def etaInclusion (h : c = t * b) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    (decalage c K hc).X i ⟶ (decalage t K ht).X i :=
  ModuleCat.ofHom (Submodule.inclusion (show decalageCycles c K i ≤ decalageCycles t K i by
    intro x hx
    obtain ⟨y, hy⟩ := (mem_decalageCycles_iff c K i x).mp hx
    exact (mem_decalageCycles_iff t K i x).mpr ⟨b • y, by rw [← mul_smul, ← h, hy]⟩))

private def etaMultiply (h : c = t * b) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    (decalage t K ht).X i ⟶ (decalage c K hc).X i :=
  ModuleCat.ofHom ((b • (decalageCycles t K i).subtype).codRestrict (decalageCycles c K i)
    (fun x => by
      obtain ⟨y, hy⟩ := (mem_decalageCycles_iff t K i x.val).mp x.property
      refine (mem_decalageCycles_iff c K i (b • x.val)).mpr ⟨y, ?_⟩
      rw [map_smul, ← hy, h, mul_comm, mul_smul]))

/-- The inclusions commute with the divided differentials up to the factor
`b`, since `dx/t = b • (dx/c)`. -/
private theorem etaInclusion_d (h : c = t * b) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    etaInclusion h K hc ht i ≫ (decalage t K ht).d i (i + 1) =
      b • ((decalage c K hc).d i (i + 1) ≫ etaInclusion h K hc ht (i + 1)) := by
  rw [decalage_d, decalage_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : decalageCycles c K i)
  apply Subtype.ext
  apply ht (i + 1)
  refine (smul_decalageDiv t K ht i (etaInclusion h K hc ht i x)).trans ?_
  change (K.d i (i + 1)).hom x.val = t • b • decalageDiv c K hc i x
  rw [← mul_smul, ← h, smul_decalageDiv]

private def etaChange (h : c = t * b) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* k) (hb : f b ≠ 0) :
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    G.obj (decalage c K hc) ⟶ G.obj (decalage t K ht) where
  f i := (f b ^ i) • (ModuleCat.extendScalars f).map (etaInclusion h K hc ht i)
  comm' := by
    rintro i j (rfl : i + 1 = j)
    let E := ModuleCat.extendScalars f
    change (f b ^ i • E.map (etaInclusion h K hc ht i)) ≫
      E.map ((decalage t K ht).d i (i + 1)) =
      E.map ((decalage c K hc).d i (i + 1)) ≫
        (f b ^ (i + 1) • E.map (etaInclusion h K hc ht (i + 1)))
    rw [Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp, ← Functor.map_comp,
      etaInclusion_d, eta_map_smul, smul_smul, zpow_add₀ hb, zpow_one]

private theorem etaChange_isIso (h : c = t * b) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* k) (hb : f b ≠ 0) : IsIso (etaChange h K hc ht f hb) := by
  have : ∀ i, IsIso ((etaChange h K hc ht f hb).f i) := fun i =>
    eta_scaled_isIso f hb (f b ^ i) (zpow_ne_zero _ hb)
      (etaInclusion h K hc ht i) (etaMultiply h K hc ht i)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. For `c = t * b` with
`f b ≠ 0`, change the décalage parameter to `t` over the field and then take
the Bockstein class. This construction works for all integer degrees. -/
def normalizedEtaProjection (h : c = t * b) (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* k) (hb : f b ≠ 0) :
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    G.obj (decalage c K hc) ⟶ G.obj (bockstein t K ht) :=
  etaChange h K hc ht f hb ≫
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (etaClass t K ht)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. On pure tensors the
coefficient is multiplied by `(f b)^i` and the representative is unchanged. -/
theorem normalizedEtaProjection_tmul (h : c = t * b)
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* k) (hb : f b ≠ 0) (i : ℤ) (a : k) (x : decalageCycles c K i) :
    ∃ y : decalageCycles t K i, y.val = x.val ∧
      (normalizedEtaProjection h K hc ht f hb).f i (a ⊗ₜ[R,f] x) =
        (f b ^ i * a) ⊗ₜ[R,f] (Submodule.Quotient.mk (p := bocksteinRel t K i) y) := by
  let y : decalageCycles t K i := etaInclusion h K hc ht i x
  refine ⟨y, rfl, ?_⟩
  let E := ModuleCat.extendScalars f
  change ((f b ^ i • E.map (etaInclusion h K hc ht i)) ≫ E.map ((etaClass t K ht).f i))
    (a ⊗ₜ[R,f] x) = _
  rw [Linear.smul_comp, ← Functor.map_comp]
  exact ModuleCat.ExtendScalars.smul_tmul f (M := (bockstein t K ht).X i) (f b ^ i) a
    (Submodule.Quotient.mk (p := bocksteinRel t K i) y)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. When `t` is regular
and specialization is flat over `R/(t)`, the normalized projection for any
complementary factor invertible in the field is a quasi-isomorphism. -/
theorem normalizedEtaProjection_quasiIso (h : c = t * b) (hreg : IsSMulRegular R t)
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) c) (ht : ∀ i, IsSMulRegular (K.X i) t)
    (f : R →+* k) (hb : f b ≠ 0)
    (hf : ∃ g : (R ⧸ Ideal.span {t}) →+* k, g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f) :
    QuasiIso (normalizedEtaProjection h K hc ht f hb) := by
  have := etaChange_isIso h K hc ht f hb
  have := etaClass_quasiIso hreg K ht f hf
  exact quasiIso_comp _ _

end ChangeDivisor

section CyclotomicProjection

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Separate off the primitive
factor. The remaining factor is `1` for the primitive choice, and has nonzero
value at the cyclotomic point for either choice. -/
theorem eta_projection_factor {m : ℕ} [NeZero m] (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) :
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧ (c = cycl m → b = 1) := by
  by_cases h : c = cycl m
  · exact ⟨1, by rw [mul_one, h], by rw [map_one]; exact one_ne_zero, fun _ => rfl⟩
  have hq : c = qInt m := Or.resolve_left hc h
  have hmem : m ∈ m.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨hm.ne', Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne m⟩⟩
  refine ⟨∏ j ∈ (m.divisors.erase 1).erase m, cycl j, ?_, ?_, fun he => (h he).elim⟩
  · rw [hq, qInt_eq_prod_cycl (NeZero.pos m), Finset.mul_prod_erase _ _ hmem]
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj hz => ?_
    obtain ⟨hne, hdiv⟩ := Finset.mem_erase.mp hj
    have hjpos := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hdiv).2
    rw [evalZeta, cycl, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map,
      Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def,
      Polynomial.isRoot_cyclotomic_iff_charZero hjpos] at hz
    exact hne (hz.unique (zeta_isPrimitiveRoot m))

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Specialize the
normalized projection to the cyclotomic field for any termwise regular
complex over Habiro's ring and any factorization with nonvanishing cofactor. -/
theorem cyclotomic_eta_projection {m : ℕ} [NeZero m] (hm : 1 < m) {c b : S}
    (h : c = cycl m * b) (hb : evalZeta m b ≠ 0)
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hc : ∀ i, IsSMulRegular (K.X i) (algebraMap S Habiro c))
    (ht : ∀ i, IsSMulRegular (K.X i) (algebraMap S Habiro (cycl m))) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro c
    let t₀ := algebraMap S Habiro (cycl m)
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ π : G.obj (decalage t K hc) ⟶ G.obj (bockstein t₀ K ht), QuasiIso π ∧
      ∀ (n : ℕ) (x : decalageCycles t K n),
        ∃ y : decalageCycles t₀ K n, y.val = x.val ∧
          π.f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
            (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t₀ K n) y) := by
  intro k t t₀ G
  have he : t = t₀ * algebraMap S Habiro b :=
    (congrArg (algebraMap S Habiro) h).trans (map_mul _ _ _)
  have hev : zetaHom m (algebraMap S Habiro b) = evalZeta m b :=
    habiroPoint_algebraMap (evalZeta m) m (evalZeta_a m) b
  have hu : zetaHom m (algebraMap S Habiro b) ≠ 0 := hev ▸ hb
  have hreg : IsSMulRegular Habiro t₀ :=
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)).left
  refine ⟨normalizedEtaProjection he K hc ht (zetaHom m) hu,
    normalizedEtaProjection_quasiIso he hreg K hc ht (zetaHom m) hu
      (zetaHom_flat_factor hm), fun n x => ?_⟩
  obtain ⟨y, hy, hπ⟩ := normalizedEtaProjection_tmul he K hc ht (zetaHom m) hu n 1 x
  rw [hev, zpow_natCast, mul_one] at hπ
  exact ⟨y, hy, hπ⟩

/-- Paper: ADII Theorem 10.5.1, pp. 37–38 (Complete, Theorem I.3.1.3.1,
pp. 76–78). The normalized left projection for both enlargements and both
divisors at `m > 1`. The same polynomial `b` works for every smooth algebra. -/
theorem rational_eta_projection (ν : Enlargement) {m : ℕ} [NeZero m] (hm : 1 < m)
    {c : S} (hc : IsCyclOrQInt m c) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro c
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
      ∀ A : SmoothZ,
        let t₀ := algebraMap S Habiro (cycl m)
        let Z := bockstein t₀ E[ν,A] (nerve_regular ν A hm (Or.inl rfl))
        ∃ π : G.obj (decalage t E[ν,A] (nerve_regular ν A hm hc)) ⟶ G.obj Z,
          QuasiIso π ∧ ∀ (n : ℕ) (x : decalageCycles t E[ν,A] n),
            ∃ y : decalageCycles t₀ E[ν,A] n, y.val = x.val ∧
              π.f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
                (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
                  (Submodule.Quotient.mk (p := bocksteinRel t₀ E[ν,A] n) y) := by
  obtain ⟨b, h, hb, -⟩ := eta_projection_factor hm hc
  exact ⟨b, h, hb, fun A => cyclotomic_eta_projection hm h hb E[ν,A]
    (nerve_regular ν A hm hc) (nerve_regular ν A hm (Or.inl rfl))⟩

end CyclotomicProjection

end Masullo.ADII.Hab
