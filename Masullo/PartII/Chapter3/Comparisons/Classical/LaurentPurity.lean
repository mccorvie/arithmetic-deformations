module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Regular.RegularSequence
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.RingTheory.Flat.Prod

/-!
# Ordinary coefficients for the acyclic cone on the reduced fibre

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete II.3.8.4.1, pp. 210–211 (`2:thm:p-etale`, lines 17453–17523).

We induct upwards on the degree, simultaneously for all coefficients. For each
prime P a quotient of the localization at P by a regular sequence contains S/P
as an S-submodule. The quotient preserves acyclicity, and vanishing one degree
earlier for the cokernel lets us pass to S/P. Prime filtration and finite
support of tensors finish the induction step.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex HomologicalComplex

universe u
variable {S : Type u} [CommRing S]

section Socle

open IsLocalRing

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

private theorem associated_of_no_regular (M : ModuleCat.{u} A) [Module.Finite A M]
    (h : ∀ r ∈ maximalIdeal A, ¬ IsSMulRegular M r) :
    IsAssociatedPrime (maximalIdeal A) M := by
  obtain ⟨P, hp, hle⟩ := ((maximalIdeal A).subset_union_prime_finite
    (associatedPrimes.finite A M) (f := id) 0 0 fun _ h _ _ => h.isPrime).mp (by
      simp_rw [id_eq, biUnion_associatedPrimes_eq_compl_regular]
      exact h)
  exact (maximalIdeal.isMaximal A).eq_of_le hp.isPrime.ne_top hle ▸ hp

/-- Successive regular quotients strictly enlarge the annihilator, and
Nakayama keeps each quotient nonzero. At depth zero we can stop immediately. -/
private theorem exists_socle (T : ModuleCat.{u} A → Prop) (hA : T (ModuleCat.of A A))
    (hq : ∀ (M : ModuleCat.{u} A) (r : A), IsSMulRegular M r → T M →
      T (ModuleCat.of A (QuotSMulTop r M))) :
    ∃ M : ModuleCat.{u} A, T M ∧ IsAssociatedPrime (maximalIdeal A) M := by
  suffices H : ∀ (I : Ideal A) (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M],
      I ≤ Module.annihilator A M → T M →
      ∃ N : ModuleCat.{u} A, T N ∧ IsAssociatedPrime (maximalIdeal A) N from
    H ⊥ (ModuleCat.of A A) bot_le hA
  intro I
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    intro M _ _ hI hM
    by_cases h : ∃ r ∈ maximalIdeal A, IsSMulRegular M r
    · obtain ⟨r, hr, reg⟩ := h
      have : Nontrivial (QuotSMulTop r M) :=
        nontrivial_quotSMulTop_of_mem_maximalIdeal M hr
      have hle : I ≤ Module.annihilator A (QuotSMulTop r M) :=
        hI.trans (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _))
      have hn : r ∉ I := by
        intro hmem
        obtain ⟨x, hx⟩ := exists_ne (0 : M)
        exact hx (reg.right_eq_zero_of_smul (Module.mem_annihilator.mp (hI hmem) x))
      exact ih _ (lt_of_le_not_ge hle fun h' => hn (h' (QuotSMulTop.mem_annihilator M r)))
        (ModuleCat.of A (QuotSMulTop r M)) le_rfl (hq M r reg hM)
    · exact ⟨M, hM, associated_of_no_regular M fun r hr reg => h ⟨r, hr, reg⟩⟩

private theorem associated_restrict [IsNoetherianRing S] (q : S →+* A)
    (M : ModuleCat.{u} A) (h : IsAssociatedPrime (maximalIdeal A) M) :
    IsAssociatedPrime ((maximalIdeal A).comap q) ((ModuleCat.restrictScalars q).obj M) := by
  obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp h
  let y : (ModuleCat.restrictScalars q).obj M := x
  refine isAssociatedPrime_iff.mpr ⟨hp.comap q, y, ?_⟩
  ext r
  rw [Ideal.mem_comap, hx, Submodule.mem_colon_singleton, Submodule.mem_colon_singleton]
  rfl

end Socle

section Coefficients

variable (K : CochainComplex (ModuleCat.{u} S) ℤ)

/-- Tensor in each degree, functorial in the left factor. -/
private def tensorCoefficients : ModuleCat.{u} S ⥤ CochainComplex (ModuleCat.{u} S) ℤ where
  obj M := ((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K
  map f := (NatTrans.mapHomologicalComplex ((curriedTensor _).map f) (.up ℤ)).app K
  map_id M := by
    rw [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]
    rfl
  map_comp f g := by
    rw [Functor.map_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

private instance tensorCoefficients_zero : (tensorCoefficients K).PreservesZeroMorphisms where
  map_zero M N := by
    ext i : 1
    exact (tensorRight (K.X i)).map_zero M N

private theorem tensor_shortExact (hK : ∀ i, Module.Flat S (K.X i))
    {T : ShortComplex (ModuleCat.{u} S)} (ht : T.ShortExact) :
    (T.map (tensorCoefficients K)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  have := hK i
  exact ht.map_of_exact (tensorRight (K.X i))

open scoped Pointwise in
private theorem acyclic_regular_quotient (hK : ∀ i, Module.Flat S (K.X i))
    {A : Type u} [CommRing A] (q : S →+* A) (M : ModuleCat.{u} A) (r : A)
    (hr : IsSMulRegular M r)
    (hM : ((tensorCoefficients K).obj ((ModuleCat.restrictScalars q).obj M)).Acyclic) :
    ((tensorCoefficients K).obj ((ModuleCat.restrictScalars q).obj
      (ModuleCat.of A (QuotSMulTop r M)))).Acyclic := by
  let N := r • (⊤ : Submodule A M)
  have hex : Function.Exact (LinearMap.lsmul A M r) N.mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range, LinearMap.lsmul_apply]
  let T := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hex hr N.mkQ_surjective
  apply (tensor_shortExact K hK (ht.map_of_exact (ModuleCat.restrictScalars q))).acyclic_X₃
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (hM i).isZero_homology.isIso (hM i).isZero_homology _

/-- Work over S throughout. The socle over the localization provides an
injection of S/P into a coefficient module that preserves acyclicity. -/
private theorem exists_acyclic_embedding [IsNoetherianRing S]
    (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic) (P : Ideal S) [P.IsPrime] :
    ∃ (N : ModuleCat.{u} S) (f : S ⧸ P →ₗ[S] N),
      Function.Injective f ∧ ((tensorCoefficients K).obj N).Acyclic := by
  let A := Localization.AtPrime P
  let q := algebraMap S A
  let U := ModuleCat.restrictScalars q
  let T (M : ModuleCat.{u} A) := ((tensorCoefficients K).obj (U.obj M)).Acyclic
  have hA : T (ModuleCat.of A A) := by
    let e : (U.obj (ModuleCat.of A A)) ≃ₗ[S] A :=
      { toEquiv := Equiv.refl _
        map_add' := fun _ _ => rfl
        map_smul' := fun r a => algebraMap_smul A r (show A from a) }
    have : Module.Flat S A := IsLocalization.flat A P.primeCompl
    have : Module.Flat S (U.obj (ModuleCat.of A A)) := Module.Flat.of_linearEquiv e
    exact fun i => (ha i).map (tensorLeft (U.obj (ModuleCat.of A A)))
  obtain ⟨M, hM, hass⟩ := exists_socle T hA (acyclic_regular_quotient K hK q)
  have hp : IsAssociatedPrime P (U.obj M) := by
    rw (occs := .pos [1]) [← IsLocalization.AtPrime.under_maximalIdeal A P]
    exact associated_restrict q M hass
  obtain ⟨f, hf⟩ := ((isAssociatedPrime_iff_exists_injective_linearMap _ _).mp hp).2
  exact ⟨U.obj M, f, hf, hM⟩

/-- The cokernel of the embedding of S/P need not be finite over S.
Vanishing for that cokernel in the preceding degree suffices here. -/
private theorem exactAt_prime [IsNoetherianRing S] (hK : ∀ i, Module.Flat S (K.X i))
    (ha : K.Acyclic) (i : ℤ)
    (prev : ∀ M : ModuleCat.{u} S, ((tensorCoefficients K).obj M).ExactAt (i - 1))
    (P : Ideal S) [P.IsPrime] :
    ((tensorCoefficients K).obj (ModuleCat.of S (S ⧸ P))).ExactAt i := by
  obtain ⟨N, f, hf, hN⟩ := exists_acyclic_embedding K hK ha P
  have hex := LinearMap.exact_map_mkQ_range f
  let T := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hex hf
    (LinearMap.range f).mkQ_surjective
  refine (tensor_shortExact K hK ht).exactAt_X₁ i ((hN i).isZero_homology.mono _) ?_
  intro j hj
  change j + 1 = i at hj
  rw [show j = i - 1 by omega]
  exact (prev T.X₃).isZero_homology.epi _

private theorem exactAt_finite [IsNoetherianRing S] (hK : ∀ i, Module.Flat S (K.X i))
    (ha : K.Acyclic) (i : ℤ)
    (prev : ∀ M : ModuleCat.{u} S, ((tensorCoefficients K).obj M).ExactAt (i - 1))
    (N : Type u) [AddCommGroup N] [Module S N] [hf : Module.Finite S N] :
    ((tensorCoefficients K).obj (ModuleCat.of S N)).ExactAt i := by
  induction hf using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S with
  | subsingleton N =>
    exact ExactAt.of_isZero ((tensorRight (K.X i)).map_isZero
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of S N)))
  | quotient N P e =>
    exact (exactAt_prime K hK ha i prev P.asIdeal).of_iso
      ((tensorCoefficients K).mapIso e.symm.toModuleIso)
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    let T := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
    have ht : T.ShortExact := ModuleCat.shortComplex_shortExact _ hfg hf hg
    exact (tensor_shortExact K hK ht).exactAt_X₂ i h₁ h₃

private theorem boundary_of_lift {C D : ShortComplex (ModuleCat.{u} S)}
    (g : C ⟶ D) (hinj : Function.Injective g.τ₃) (hc : C.Exact)
    (y : D.X₂) (hy : D.g y = 0) (z : C.X₂) (hz : g.τ₂ z = y) :
    ∃ x, D.f x = y := by
  have h : C.g z = 0 := by
    apply hinj
    rw [← ModuleCat.comp_apply, ← g.comm₂₃, ModuleCat.comp_apply, hz, hy]
    exact (map_zero g.τ₃.hom).symm
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hc z h
  refine ⟨g.τ₁ x, ?_⟩
  rw [← ModuleCat.comp_apply, g.comm₁₂, ModuleCat.comp_apply, hx, hz]

/-- Descend a cycle to a finite submodule. Flatness of the next term
reflects the cycle equation along the inclusion. -/
private theorem exactAt_of_finite (hK : ∀ i, Module.Flat S (K.X i)) (i : ℤ)
    (M : ModuleCat.{u} S) (h : ∀ N : Submodule S M, Module.Finite S N →
      ((tensorCoefficients K).obj (ModuleCat.of S N)).ExactAt i) :
    ((tensorCoefficients K).obj M).ExactAt i := by
  rw [exactAt_iff, ShortComplex.moduleCat_exact_iff]
  intro y hy
  obtain ⟨N, hn, hN⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    (R := S) ({y} : Set (TensorProduct S M (K.X i))) (Set.finite_singleton _)
  let f := (tensorCoefficients K).map (ModuleCat.ofHom N.subtype)
  let g := (shortComplexFunctor _ _ i).map f
  obtain ⟨z, hz⟩ := hN (Set.mem_singleton y)
  have : Module.Flat S (K.sc i).X₃ := hK _
  have inj : Function.Injective g.τ₃ :=
    Module.Flat.rTensor_preserves_injective_linearMap N.subtype N.subtype_injective
  exact boundary_of_lift g inj (h N hn) y hy z hz

/-- Over a commutative Noetherian ring, a strictly bounded below acyclic
cochain complex of flat modules stays acyclic after ordinary tensor with
any coefficient module. The terms need not be finitely generated. -/
public theorem acyclic_tensor_of_isStrictlyGE [IsNoetherianRing S]
    (hK : ∀ i, Module.Flat S (K.X i)) (ha : K.Acyclic)
    (n : ℤ) (hn : K.IsStrictlyGE n) (M : ModuleCat.{u} S) :
    (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  suffices H : ∀ (d : ℕ) (i : ℤ), i < n + d →
      ∀ N : ModuleCat.{u} S, ((tensorCoefficients K).obj N).ExactAt i from
    fun i => H (i + 1 - n).toNat i (by omega) M
  intro d
  induction d with
  | zero =>
    intro i hi N
    exact ExactAt.of_isZero ((tensorLeft N).map_isZero
      (K.isZero_of_isStrictlyGE n i (by omega)))
  | succ d ih =>
    intro i hi N
    exact exactAt_of_finite K hK i N fun V _ =>
      exactAt_finite K hK ha i (ih (i - 1) (by omega)) V

end Coefficients

section Maps

variable [IsNoetherianRing S]

/-- Ordinary tensor preserves a quasi-isomorphism between strictly bounded
below complexes of flat modules. Only the acyclic cone is tested. -/
public theorem quasiIso_tensor_of_isStrictlyGE {X Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (f : X ⟶ Y) (hf : QuasiIso f)
    (hX : ∀ i, Module.Flat S (X.X i)) (hY : ∀ i, Module.Flat S (Y.X i))
    (a b : ℤ) (ha : X.IsStrictlyGE a) (hb : Y.IsStrictlyGE b) (M : ModuleCat.{u} S) :
    QuasiIso (((tensorLeft M).mapHomologicalComplex (.up ℤ)).map f) := by
  have hflat (i : ℤ) : Module.Flat S ((mappingCone f).X i) := by
    let e := homotopyCofiber.XIsoBiprod f i (i + 1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
    have := hX (i + 1)
    have := hY i
    have : Module.Flat S (X.X (i + 1) × Y.X i) := Module.Flat.prod
    exact Module.Flat.of_linearEquiv (M := X.X (i + 1) × Y.X i) e.toLinearEquiv
  have hcone := (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).mp hf
  have hbound := isStrictlyGE_mappingCone f a b (min (a - 1) b) (by omega) (by omega)
  have ht := acyclic_tensor_of_isStrictlyGE _ hflat hcone _ hbound M
  apply (KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).mpr
  exact fun i => (ht i).of_iso (mappingCone.mapHomologicalComplexIso f (tensorLeft M))

local notation "emb" => ComplexShape.embeddingUpNat

private theorem flat_extend_nat (X : CochainComplex (ModuleCat.{u} S) ℕ)
    (hX : ∀ i, Module.Flat S (X.X i)) (i : ℤ) : Module.Flat S ((X.extend emb).X i) := by
  by_cases hi : ∃ n, (emb).f n = i
  · obtain ⟨n, hn⟩ := hi
    have := hX n
    exact Module.Flat.of_linearEquiv (X.extendXIso emb hn).toLinearEquiv
  · have : Subsingleton ((X.extend emb).X i) := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X emb i (fun n e => hi ⟨n, e⟩))
    infer_instance

/-- The coefficient comparison for cochains in nonnegative degrees,
before extending the crystalline forms map to integer degrees. -/
public theorem quasiIso_tensor_nat {X Y : CochainComplex (ModuleCat.{u} S) ℕ}
    (f : X ⟶ Y) (hf : QuasiIso f)
    (hX : ∀ i, Module.Flat S (X.X i)) (hY : ∀ i, Module.Flat S (Y.X i))
    (M : ModuleCat.{u} S) :
    QuasiIso (((tensorLeft M).mapHomologicalComplex (.up ℕ)).map f) := by
  have h := quasiIso_tensor_of_isStrictlyGE (extendMap f emb)
    ((quasiIso_extendMap_iff f emb).mpr hf) (flat_extend_nat X hX) (flat_extend_nat Y hY)
    0 0 inferInstance inferInstance M
  apply (quasiIso_extendMap_iff _ emb).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso (tensorLeft M) X emb).symm
      (mapHomologicalComplexExtendIso (tensorLeft M) Y emb).symm
      (mapHomologicalComplexExtendIso_inv_naturality (tensorLeft M) X f emb).symm)).mp h

end Maps

end Masullo.ADIV.PrimeComparison.LaurentChart
