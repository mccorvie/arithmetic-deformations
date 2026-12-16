module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.PartIII.Chapter4.DeformedDeRham_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.4.2 ("An integral version of the deformed de Rham
complex"), PDF pp. 322–323; TeX lines 29034–29088.

Covers:
* `(III.4.2.4.5)` (`3lt:good`): the integral derived `h`-complete complex
  `GΩ_X = LΛ_h RΓ(𝒮_G(X), 𝒪)` on smooth `B`-schemes `X`.
* The concrete framed-affine complex `N(lim_{r,m} E(P^•, K^•)/(h^m, G_r))` (using the full
  normalized complex, including degrees greater than the relative dimension) and its functorial
  generator-substitution maps.
* **Theorem III.4.2.4.2** (`3lt:formal`, Independence, functoriality, and the special fibre,
  pp. 322–323):
  - derived `h`-completeness of `GΩ_X`,
  - concrete presentation independence and composition compatibility,
  - contravariant functoriality on smooth `B`-schemes,
  - special-fibre identifications `GΩ_X /ᴸ h ≃ RΓ(Cris_A(X/B), 𝒪) ≃ RΓ(X_ét, R lim_r N(𝒪_{D^•_r}))`
    for the identity embedding `X = Y`,
  - recovery of the formal `q`-de Rham complex `Masullo.ADII.Site.derivedSections` of Part I over
    `F = H = ℚ` with the multiplicative choice of generators.

All standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
etc.) are passed explicitly rather than via proposition-typed `variable` binders. Continued in
`Masullo.PartIII.Chapter4.DeformedDeRhamFiltration` (§III.4.2.4.3). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Simplicial
open Masullo.ADII.Higher
open Masullo.ADII.Scholze

/-! ### §III.4.2.4.2: `GΩ_X`, concrete complex, and Theorem III.4.2.4.2 -/

section DeformedDeRham

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))
local notation "memH" => presentationMap_ker_mem_h (H := H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. Cochain-level integral deformed de Rham
complex `GΩ_X = LΛ_h RΓ(𝒮_G(X), 𝒪)` obtained by applying derived `h`-adic completion to the
derived global sections complex of the structure sheaf on `𝒮_G(X)`. -/
def deformedDeRhamComplex (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ :=
  derivedElemCompletion (ULift.up (PowerSeries.X : S))
    (deformationSiteSheafComplex M X (deformationStructureSheaf M X))

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. The integral deformed de Rham object
`GΩ_X ∈ D(ULift S)`. -/
def deformedDeRham (X : (smoothBSchemes H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  DerivedCategory.Q.obj (deformedDeRhamComplex M X)

section ConcreteDeformedHelpers

private def concreteDegKer {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (a : SimplexCategory) : Ideal P[Fin (a.len + 1) × U] :=
  RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × U ↦ p.2.val)

private def concreteDegRing {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (a : SimplexCategory) : Type :=
  (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit

private instance instCommRingConcreteDegRing {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) : CommRing (concreteDegRing M U a) :=
  inferInstanceAs (CommRing (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit)

private instance instAlgebraSConcreteDegRing {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) : Algebra S (concreteDegRing M U a) :=
  letI : Algebra S (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit :=
    ((diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).of.comp
      (algebraMap S (adamsEnvelope M (concreteDegKer (H := H) U a)))).toAlgebra
  inferInstanceAs (Algebra S (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit)

section EnvelopeSubstitution

private theorem rename_primeDenoms_le {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) :
    primeDenoms M v ι ≤ (primeDenoms M v κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.rename φ (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈
    primeDenoms M v κ
  rw [MvPolynomial.rename_C]
  exact Submonoid.subset_closure ⟨j, rfl⟩

private theorem rename_allDenoms_le {ι κ : Type} (φ : ι → κ) :
    allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply iSup_le
  intro v p hp
  exact le_iSup (fun u ↦ primeDenoms M u κ) v (rename_primeDenoms_le M φ v hp)

private theorem rename_polyFrobenius {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    MvPolynomial.rename φ (polyFrobenius M v ι p) =
      polyFrobenius M v κ (MvPolynomial.rename φ p) := by
  have he : (MvPolynomial.rename φ).toRingHom.comp (polyFrobenius M v ι) =
      (polyFrobenius M v κ).comp (MvPolynomial.rename φ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_X', map_pow, MvPolynomial.rename_X]
  exact DFunLike.congr_fun he p

private def primeRename {ι κ : Type} (φ : ι → κ) (v : HeightOneSpectrum (𝓞 F)) :
    Localization (primeDenoms M v ι) →+* Localization (primeDenoms M v κ) :=
  IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_primeDenoms_le M φ v)

private theorem primeRename_divided {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    primeRename M φ v (dividedFrobenius M v ι z) =
      dividedFrobenius M v κ (primeRename M φ v z) := by
  have hf : (primeRename M φ v).comp (locFrobenius M v ι) =
      (locFrobenius M v κ).comp (primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, primeRename, locFrobenius, IsLocalization.map_eq,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_polyFrobenius]
  have hπ : primeRename M φ v (algebraMap (𝓞 H) _ (c.pi v)) =
      algebraMap (𝓞 H) _ (c.pi v) := by
    change primeRename M φ v (algebraMap P[ι] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))) =
      algebraMap P[κ] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))
    simp only [primeRename, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C]
  apply (existsUnique_dividedFrobenius M v κ (primeRename M φ v z)).unique _
    (existsUnique_dividedFrobenius M v κ _).exists.choose_spec
  have hz := congrArg (primeRename M φ v) (existsUnique_dividedFrobenius M v ι z).exists.choose_spec
  rw [map_mul, hπ, map_sub, map_pow, ← RingHom.comp_apply, hf, RingHom.comp_apply] at hz
  exact hz

private theorem primeRename_fraction {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    primeRename M φ v (primeFraction M v p) = primeFraction M v (MvPolynomial.rename φ p) := by
  rw [primeRename, primeFraction, primeFraction, Localization.mk_eq_mk'_apply,
    Localization.mk_eq_mk'_apply, IsLocalization.map_mk']
  congr 1
  · exact rename_polyFrobenius M φ v p
  · exact Subtype.ext (MvPolynomial.rename_C φ _)

private theorem primeRename_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (v : HeightOneSpectrum (𝓞 F))
    {z : Localization (primeDenoms M v ι)} (hz : z ∈ primeEnvelope M v K) :
    primeRename M φ v z ∈ primeEnvelope M v L := by
  rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
  rintro E ⟨hfrac, hdiv⟩
  let T : Subalgebra P[ι] (Localization (primeDenoms M v ι)) :=
    { E.toSubsemiring.comap (primeRename M φ v) with
      algebraMap_mem' := fun p ↦ by
        change primeRename M φ v (algebraMap P[ι] _ p) ∈ E
        rw [primeRename, IsLocalization.map_eq]
        exact E.algebraMap_mem _ }
  apply hz T
  constructor
  · intro p hp
    change primeRename M φ v (primeFraction M v p) ∈ E
    rw [primeRename_fraction]
    exact hfrac _ (Ideal.map_le_iff_le_comap.mp hKL hp)
  · intro y hy
    change primeRename M φ v (dividedFrobenius M v ι y) ∈ E
    rw [primeRename_divided]
    exact hdiv _ hy

private theorem rename_includePrimeLoc {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (includePrimeLoc M v ι z) =
      includePrimeLoc M v κ (primeRename M φ v z) := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_allDenoms_le M φ)
  have he : f.comp (includePrimeLoc M v ι).toRingHom =
      (includePrimeLoc M v κ).toRingHom.comp (primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, f, primeRename, IsLocalization.map_eq]
  exact DFunLike.congr_fun he z

private theorem rename_adamsEnvelope_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) x.val ∈ adamsEnvelope M L := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_allDenoms_le M φ)
  let T : Subalgebra P[ι] (Localization (allDenoms M ι)) :=
    { (adamsEnvelope M L).toSubsemiring.comap f with
      algebraMap_mem' := fun p ↦ by
        change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
          (rename_allDenoms_le M φ) (algebraMap P[ι] (Localization (allDenoms M ι)) p) ∈
            adamsEnvelope M L
        rw [IsLocalization.map_eq]
        exact (adamsEnvelope M L).algebraMap_mem _ }
  have hle : adamsEnvelope M K ≤ T := by
    rw [adamsEnvelope]
    apply Algebra.adjoin_le
    intro y hy
    obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ) (includePrimeLoc M v ι z) ∈ adamsEnvelope M L
    rw [rename_includePrimeLoc]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨v, _, primeRename_mem M φ hKL v hz, rfl⟩)
  exact hle x.property

private theorem adamsEnvelopeMap_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (s : S) :
    (⟨IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (algebraMap S (adamsEnvelope M K) s).val,
      rename_adamsEnvelope_mem M φ hKL _⟩ : adamsEnvelope M L) =
      algebraMap S (adamsEnvelope M L) s := by
  apply Subtype.ext
  change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
      (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C s)) =
    algebraMap P[κ] (Localization (allDenoms M κ)) (MvPolynomial.C s)
  rw [IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C]

private def adamsEnvelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    adamsEnvelope M K →ₐ[S] adamsEnvelope M L where
  toFun x := ⟨_, rename_adamsEnvelope_mem M φ hKL x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' s := adamsEnvelopeMap_commutes M φ hKL s

private theorem adamsEnvelopeMap_algebraMap {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (p : P[ι]) :
    adamsEnvelopeMap M φ hKL (algebraMap P[ι] (adamsEnvelope M K) p) =
      algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p) := by
  apply Subtype.ext
  exact IsLocalization.map_eq _ p

-- The order map is specified on polynomials. In the rational quotient all
-- denominators are units, so this already determines it on the envelope.

private theorem divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
    (f : P[ι] →+* A) (hh : IsNilpotent (f (MvPolynomial.C PowerSeries.X)))
    (hc : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (f (MvPolynomial.C (PowerSeries.C b))))
    (s : allDenoms M ι) : IsUnit (f s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (f (MvPolynomial.C d))
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨r, ?_⟩
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t

private theorem orderIdeal_le_ker {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (u : adamsEnvelope M K →+* A)
    (f : TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H →+* A)
    (hf : ∀ p : P[ι], u (algebraMap _ _ p) = f (evalOrderMap M K hh r (algebraMap _ _ p))) :
    orderIdeal M K hh r ≤ RingHom.ker u := by
  intro x hx
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) s.val = algebraMap _ _ p := Subtype.ext hs
  have hu : IsUnit (u (algebraMap _ _ s.val)) := by
    rw [hf, evalOrderMap_algebraMap]
    exact (allDenoms_units_mod_pow M K hh r s).map f
  rw [RingHom.mem_ker, ← hu.mul_left_inj, ← map_mul, he, hf, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

private theorem adamsEnvelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  refine orderIdeal_le_ker M K hh r
    ((evalOrderMap M L hh' r).comp (adamsEnvelopeMap M φ hKL).toRingHom) f.toRingHom ?_
  intro p
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    adamsEnvelopeMap_algebraMap, evalOrderMap_algebraMap, evalOrderMap_algebraMap]
  rfl

private theorem adamsEnvelopeMap_hFactorial_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    (hFactorialSystem M K hh).level r ≤
      ((hFactorialSystem M L hh').level r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  rw [hFactorialSystem_level, hFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    hFactorialFiltration, hFactorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (adamsEnvelopeMap_order_le M φ hh hh' hKL r))

private theorem presentationMap_rename_ker_le {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') (u : ι → R) (v : κ → R')
    (φ : ι → κ) (hφ : ∀ i, f (u i) = v (φ i)) :
    (RingHom.ker (presentationMap H u)).map (MvPolynomial.rename φ).toRingHom ≤
      RingHom.ker (presentationMap H v) := by
  have hcomp : (presentationMap H v).comp (MvPolynomial.rename φ).toRingHom =
      f.toRingHom.comp (presentationMap H u) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.C s)) =
        f (presentationMap H u (MvPolynomial.C s))
      rw [MvPolynomial.rename_C]
      simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.commutes]
    · intro i
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.X i)) =
        f (presentationMap H u (MvPolynomial.X i))
      rw [MvPolynomial.rename_X]
      simp only [presentationMap, MvPolynomial.eval₂Hom_X']
      exact (hφ i).symm
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ((presentationMap H v).comp (MvPolynomial.rename φ).toRingHom) a = 0
  rw [hcomp]
  change f (presentationMap H u a) = 0
  rw [show presentationMap H u a = 0 from ha, map_zero]

private theorem mixed_le {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (ρ : A →ₐ[S] B) (s : S) {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap ρ.toRingHom) :
    Ideal.span {algebraMap S A s} ⊔ I ≤ (Ideal.span {algebraMap S B s} ⊔ J).comap ρ.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact sup_le_sup le_rfl (Ideal.map_le_iff_le_comap.mpr h)

private theorem diagonal_level_eq {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) :
    (diagonalMixedSystem M K hh).level n =
      Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ n)} ⊔
      (hFactorialSystem M K hh).level n := by
  rw [diagonalMixedSystem_level, hFactorialSystem_level]
  rfl

end EnvelopeSubstitution

private theorem exists_concreteDeformedMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {U' : Finset R'}
    (hU : ∀ u ∈ U, f u ∈ U') {a b : SimplexCategory} (θ : a ⟶ b) :
    let φ : Fin (a.len + 1) × U → Fin (b.len + 1) × U' :=
      fun p ↦ (θ.toOrderHom p.1, ⟨f p.2.val, hU p.2.val p.2.property⟩)
    let K := concreteDegKer (H := H) U a
    let L := concreteDegKer (H := H) U' b
    let A := diagonalMixedSystem M K (memH _)
    let B := diagonalMixedSystem M L (memH _)
    ∃! ψ : concreteDegRing M U a →ₐ[S] concreteDegRing M U' b,
      ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
        (hρ : ∀ n, A.level n ≤ (B.level n).comap ρ.toRingHom)
        (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
        (∀ x : adamsEnvelope M K,
          (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
        (∀ p : P[Fin (a.len + 1) × U],
          ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
        ψ.toRingHom = A.map B ρ.toRingHom id monotone_id hρ := by
  intro φ K L A B
  have hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L :=
    presentationMap_rename_ker_le f (fun p : Fin (a.len + 1) × U ↦ p.2.val)
      (fun p : Fin (b.len + 1) × U' ↦ p.2.val) φ (fun _ ↦ rfl)
  let ρ := adamsEnvelopeMap M φ hKL
  have hd := rename_allDenoms_le M φ
  have hv (x : adamsEnvelope M K) : (ρ x).val =
      IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val := rfl
  have hρ (n) : A.level n ≤ (B.level n).comap ρ.toRingHom := by
    dsimp only [A, B, K, L, concreteDegKer]
    rw [diagonal_level_eq, diagonal_level_eq]
    exact mixed_le ρ (PowerSeries.X ^ n) (adamsEnvelopeMap_hFactorial_le M φ (memH _) (memH _) hKL n)
  let ψ : concreteDegRing M U a →ₐ[S] concreteDegRing M U' b :=
    { __ := A.map B ρ.toRingHom id monotone_id hρ
      commutes' := fun s ↦ (Masullo.System.map_of A B ρ.toRingHom id monotone_id hρ
        (algebraMap S (adamsEnvelope M K) s)).trans (congrArg B.of (ρ.commutes s)) }
  refine ⟨ψ, ⟨ρ, hρ, hd, hv, ?_, rfl⟩, ?_⟩
  · intro p
    apply Subtype.ext
    exact (hv (algebraMap _ _ p)).trans (IsLocalization.map_eq hd p)
  · rintro ψ' ⟨ρ', hρ', hd', hv', _, hψ'⟩
    have he : ρ' = ρ := by
      apply AlgHom.ext
      intro x
      exact Subtype.ext ((hv' x).trans (hv x).symm)
    subst ρ'
    exact AlgHom.toRingHom_injective hψ'

private def concreteDeformedRingMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {U' : Finset R'}
    (hU : ∀ u ∈ U, f u ∈ U') {a b : SimplexCategory} (θ : a ⟶ b) :
    concreteDegRing M U a →ₐ[S] concreteDegRing M U' b :=
  (exists_concreteDeformedMap M f hU θ).exists.choose

section ConcreteIdentity

private theorem systemMap_id_same_level {A : Type} [CommRing A] (D : Masullo.System A)
    (f : A →+* A) (hf : ∀ x, f x = x) (h : ∀ n, D.level n ≤ (D.level n).comap f)
    (x : D.limit) : D.map D f id monotone_id h x = x := by
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (D.level n) f (h n) (x.val n) = x.val n
  rw [← hp, Ideal.quotientMap_mk, hf]

private theorem localizedRename_id {ι : Type} (φ : ι → ι) (hφ : φ = id)
    (hd : allDenoms M ι ≤ (allDenoms M ι).comap (MvPolynomial.rename φ).toRingHom) :
    IsLocalization.map (Localization (allDenoms M ι)) (MvPolynomial.rename φ).toRingHom hd =
      RingHom.id (Localization (allDenoms M ι)) := by
  apply IsLocalization.map_unique
  intro p
  simp only [RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hφ,
    MvPolynomial.rename_id_apply]

end ConcreteIdentity

private theorem concreteDeformedRingMap_id {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) :
    concreteDeformedRingMap M (AlgHom.id (𝓞 H) R) (fun _ hu ↦ hu) (𝟙 a) =
      AlgHom.id S (concreteDegRing M U a) := by
  obtain ⟨ρ, hρ, hd, hv, _, hm⟩ :=
    (exists_concreteDeformedMap M (AlgHom.id (𝓞 H) R) (U := U) (U' := U)
      (fun _ hu ↦ hu) (𝟙 a)).exists.choose_spec
  have hρid (x : adamsEnvelope M (concreteDegKer (H := H) U a)) : ρ x = x := by
    apply Subtype.ext
    exact (hv x).trans (RingHom.congr_fun (localizedRename_id M _ rfl hd) x.val)
  apply AlgHom.toRingHom_injective
  exact hm.trans (RingHom.ext (systemMap_id_same_level _ ρ.toRingHom hρid hρ))

section ConcreteComposition

private theorem systemMap_comp_same_level {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (D : Masullo.System A) (E : Masullo.System B) (G : Masullo.System C)
    (f : A →+* B) (g : B →+* C) (k : A →+* C) (hk : ∀ x, k x = g (f x))
    (hf : ∀ n, D.level n ≤ (E.level n).comap f)
    (hg : ∀ n, E.level n ≤ (G.level n).comap g)
    (h : ∀ n, D.level n ≤ (G.level n).comap k) (x : D.limit) :
    D.map G k id monotone_id h x =
      E.map G g id monotone_id hg (D.map E f id monotone_id hf x) := by
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (G.level n) k (h n) (x.val n) =
    Ideal.quotientMap (G.level n) g (hg n) (Ideal.quotientMap (E.level n) f (hf n) (x.val n))
  rw [← hp, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hk]

private theorem localizedRename_comp_apply {ι κ μ : Type} (φ : ι → κ) (ψ : κ → μ) (χ : ι → μ)
    (hχ : χ = ψ ∘ φ)
    (hφ : allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom)
    (hψ : allDenoms M κ ≤ (allDenoms M μ).comap (MvPolynomial.rename ψ).toRingHom)
    (h : allDenoms M ι ≤ (allDenoms M μ).comap (MvPolynomial.rename χ).toRingHom)
    (x : Localization (allDenoms M ι)) :
    IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename χ).toRingHom h x =
      IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename ψ).toRingHom hψ
        (IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom hφ x) := by
  apply RingHom.congr_fun
    (g := (IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename ψ).toRingHom hψ).comp
      (IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom hφ))
  apply IsLocalization.ringHom_ext (allDenoms M ι)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, hχ, MvPolynomial.rename_rename]

end ConcreteComposition

private theorem concreteDeformedRingMap_comp {R₁ R₂ R₃ : Type} [CommRing R₁] [Algebra (𝓞 H) R₁]
    [CommRing R₂] [Algebra (𝓞 H) R₂] [CommRing R₃] [Algebra (𝓞 H) R₃]
    (f : R₁ →ₐ[𝓞 H] R₂) (g : R₂ →ₐ[𝓞 H] R₃) {U₁ : Finset R₁} {U₂ : Finset R₂} {U₃ : Finset R₃}
    (hU₁ : ∀ u ∈ U₁, f u ∈ U₂) (hU₂ : ∀ u ∈ U₂, g u ∈ U₃)
    {a b c : SimplexCategory} (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    concreteDeformedRingMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂) =
      (concreteDeformedRingMap M g hU₂ θ₂).comp (concreteDeformedRingMap M f hU₁ θ₁) := by
  let φ : Fin (a.len + 1) × U₁ → Fin (b.len + 1) × U₂ :=
    fun p ↦ (θ₁.toOrderHom p.1, ⟨f p.2.val, hU₁ _ p.2.property⟩)
  let ψ : Fin (b.len + 1) × U₂ → Fin (c.len + 1) × U₃ :=
    fun p ↦ (θ₂.toOrderHom p.1, ⟨g p.2.val, hU₂ _ p.2.property⟩)
  let χ : Fin (a.len + 1) × U₁ → Fin (c.len + 1) × U₃ :=
    fun p ↦ ((θ₁ ≫ θ₂).toOrderHom p.1, ⟨g (f p.2.val), hU₂ _ (hU₁ _ p.2.property)⟩)
  obtain ⟨ρ₁, hρ₁, hφ, hv₁, _, hm₁⟩ := (exists_concreteDeformedMap M f hU₁ θ₁).exists.choose_spec
  obtain ⟨ρ₂, hρ₂, hψ, hv₂, _, hm₂⟩ := (exists_concreteDeformedMap M g hU₂ θ₂).exists.choose_spec
  obtain ⟨ρ, hρ, hχ, hv, _, hm⟩ :=
    (exists_concreteDeformedMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂)).exists.choose_spec
  have hcomp (x : adamsEnvelope M (concreteDegKer (H := H) U₁ a)) : ρ x = ρ₂ (ρ₁ x) := by
    apply Subtype.ext
    rw [hv, hv₂, hv₁]
    exact localizedRename_comp_apply M φ ψ χ rfl hφ hψ hχ x.val
  apply AlgHom.toRingHom_injective
  change (concreteDeformedRingMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂)).toRingHom =
    (concreteDeformedRingMap M g hU₂ θ₂).toRingHom.comp (concreteDeformedRingMap M f hU₁ θ₁).toRingHom
  rw [show (concreteDeformedRingMap M f hU₁ θ₁).toRingHom = _ from hm₁,
    show (concreteDeformedRingMap M g hU₂ θ₂).toRingHom = _ from hm₂,
    show (concreteDeformedRingMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂)).toRingHom =
      _ from hm]
  exact RingHom.ext (systemMap_comp_same_level _ _ _ _ _ _ hcomp hρ₁ hρ₂ hρ)

end ConcreteDeformedHelpers

/-- Paper: Complete III.4.2.4.2, p. 322. The concrete cosimplicial ring of
mixed-completed chart sections, with multiplication and unit inherited from the chart rings. -/
def concreteDeformedRings {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    SimplexCategory ⥤ CommAlgCat.{0} S where
  obj a := CommAlgCat.of S (concreteDegRing M U a)
  map θ := CommAlgCat.ofHom (concreteDeformedRingMap M (AlgHom.id (𝓞 H) R) (fun _ hu ↦ hu) θ)
  map_id a := by
    ext x
    exact AlgHom.congr_fun (concreteDeformedRingMap_id M U a) x
  map_comp θ₁ θ₂ := by
    ext x
    exact AlgHom.congr_fun
      (concreteDeformedRingMap_comp M (AlgHom.id (𝓞 H) R) (AlgHom.id (𝓞 H) R)
        (fun _ hu ↦ hu) (fun _ hu ↦ hu) θ₁ θ₂) x

/-- Paper: Complete III.4.2.4.2, p. 322. The underlying cosimplicial module of the
mixed-completed chart rings. -/
def concreteDeformedCosimplicial {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CosimplicialObject (ModuleCat.{0} S) :=
  (RelativeAlgebra.modules S).obj (concreteDeformedRings M U)

/-- Paper: Complete III.4.2.4.2, p. 322. The full normalized cochain complex of the
mixed-completed chart rings. -/
def concreteDeformedComplex {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CochainComplex (ModuleCat.{0} S) ℕ :=
  (RelativeAlgebra.cochains S).obj (concreteDeformedRings M U)

private theorem concreteDeformedRingsMap_naturality {R R' : Type}
    [CommRing R] [Algebra (𝓞 H) R] [CommRing R'] [Algebra (𝓞 H) R']
    (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'} (h : ∀ x ∈ U, f x ∈ V)
    {a b : SimplexCategory} (θ : a ⟶ b) :
    (concreteDeformedRings M U).map θ ≫ CommAlgCat.ofHom (concreteDeformedRingMap M f h (𝟙 b)) =
      CommAlgCat.ofHom (concreteDeformedRingMap M f h (𝟙 a)) ≫
        (concreteDeformedRings M V).map θ := by
  have hb := concreteDeformedRingMap_comp M (AlgHom.id (𝓞 H) R) f
    (fun _ hx ↦ hx) h θ (𝟙 b)
  have ha := concreteDeformedRingMap_comp M f (AlgHom.id (𝓞 H) R')
    h (fun _ hx ↦ hx) (𝟙 a) θ
  rw [Category.comp_id] at hb
  rw [Category.id_comp] at ha
  ext x
  exact AlgHom.congr_fun (hb.symm.trans ha) x

/-- Paper: Complete III.4.2.4.2, p. 322. Substitution of generators at every vertex
defines a natural transformation of the cosimplicial rings. -/
def concreteDeformedRingsMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (h : ∀ x ∈ U, f x ∈ V) : concreteDeformedRings M U ⟶ concreteDeformedRings M V where
  app a := CommAlgCat.ofHom (concreteDeformedRingMap M f h (𝟙 a))
  naturality _ _ θ := concreteDeformedRingsMap_naturality M f h θ

/-- Paper: Complete III.4.2.4.2, p. 322. The map on normalized cochains induced
by generator substitution on the cosimplicial rings. -/
def concreteDeformedComplexMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (h : ∀ x ∈ U, f x ∈ V) : concreteDeformedComplex M U ⟶ concreteDeformedComplex M V :=
  (RelativeAlgebra.cochains S).map (concreteDeformedRingsMap M f h)

/-- Paper: Complete III.4.2.4.2, pp. 322–323. A finite generating presentation of a
smooth affine scheme. -/
structure DeformedPresentation where
  ring : (smoothBAlgebras H).FullSubcategory
  generators : Finset ring.obj
  generates : Algebra.adjoin (𝓞 H) (generators : Set ring.obj) = ⊤

/-- A map of the algebras preserving their indicated generators. -/
@[ext] structure DeformedPresentationHom (A B : DeformedPresentation (H := H)) where
  hom : A.ring ⟶ B.ring
  mapsGenerators : ∀ x ∈ A.generators, hom.hom.hom x ∈ B.generators

instance instCategoryDeformedPresentation : Category (DeformedPresentation (H := H)) where
  Hom := DeformedPresentationHom
  id A := ⟨𝟙 A.ring, fun _ h ↦ h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x hx ↦ g.mapsGenerators _ (f.mapsGenerators x hx)⟩
  id_comp f := DeformedPresentationHom.ext (Category.id_comp f.hom)
  comp_id f := DeformedPresentationHom.ext (Category.comp_id f.hom)
  assoc f g h := DeformedPresentationHom.ext (Category.assoc f.hom g.hom h.hom)

/-- Forgetting the chosen generators. -/
def deformedPresentationRing : DeformedPresentation (H := H) ⥤ (smoothBAlgebras H).FullSubcategory where
  obj A := A.ring
  map f := f.hom

/-- The spectrum on smooth algebras, retaining smoothness of the structural morphism. -/
def smoothSpecB : (smoothBAlgebras H).FullSubcategory ⥤ (smoothBSchemes H).FullSubcategoryᵒᵖ :=
  (ObjectProperty.lift (smoothBSchemes H) (specBFunctor H)
    (fun R ↦ specBFunctor_smooth H R.unop)).rightOp

private theorem concreteDeformedRingsMap_id (A : DeformedPresentation (H := H)) :
    concreteDeformedRingsMap M (AlgHom.id (𝓞 H) A.ring.obj) (U := A.generators)
      (V := A.generators) (fun _ hx ↦ hx) = 𝟙 (concreteDeformedRings M A.generators) := by
  apply NatTrans.ext
  funext a
  exact congrArg CommAlgCat.ofHom (concreteDeformedRingMap_id M A.generators a)

private theorem concreteDeformedRingsMap_comp_presentations
    {A B C : DeformedPresentation (H := H)} (f : A ⟶ B) (g : B ⟶ C) :
    concreteDeformedRingsMap M (f ≫ g).hom.hom.hom (f ≫ g).mapsGenerators =
      concreteDeformedRingsMap M f.hom.hom.hom f.mapsGenerators ≫
        concreteDeformedRingsMap M g.hom.hom.hom g.mapsGenerators := by
  apply NatTrans.ext
  funext a
  have h := concreteDeformedRingMap_comp M f.hom.hom.hom g.hom.hom.hom
    f.mapsGenerators g.mapsGenerators (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  exact congrArg CommAlgCat.ofHom h

/-- Paper: Complete III.4.2.4.2, p. 323. The diagram of rings on all affine
presentations, with the actual maps of the Adams fractions. -/
def deformedPresentationRings :
    DeformedPresentation (H := H) ⥤ (SimplexCategory ⥤ CommAlgCat.{0} S) where
  obj A := concreteDeformedRings M A.generators
  map f := concreteDeformedRingsMap M f.hom.hom.hom f.mapsGenerators
  map_id A := concreteDeformedRingsMap_id M A
  map_comp f g := concreteDeformedRingsMap_comp_presentations M f g

/-- Paper: Complete III.4.2.4.2, pp. 322–323. The commutative ℐ-chain algebra on each
presentation, with operations induced by the cosimplicial chart rings. -/
@[expose] def deformedPresentationAlgebra :
    DeformedPresentation (H := H) ⥤ ChainAlgebra (CommRingCat.of S) :=
  deformedPresentationRings M ⋙ RelativeAlgebra.functor S

/-- Paper: Complete Theorem III.4.2.4.2 (derived `h`-completeness), p. 322. For any smooth
`B`-scheme `X`, the complex `GΩ_X` is derived `h`-complete. -/
theorem deformedDeRham_complete (X : (smoothBSchemes H).FullSubcategory) :
    IsDerivedElemComplete (ULift.up (PowerSeries.X : S)) (deformedDeRhamComplex M X) := by sorry

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. The canonical map from the
presentation algebra to the full normalized affine cochain complex is a quasi-isomorphism. -/
theorem deformedDeRham_concrete_comparison (A : DeformedPresentation (H := H)) :
    QuasiIso ((RelativeAlgebra.κ S).app ((deformedPresentationRings M).obj A)) :=
  RelativeAlgebra.quasiIso_κ_app S ((deformedPresentationRings M).obj A)

/-- Paper: Complete III.4.2.4.2, p. 323. The étale topology on smooth `B`-schemes.
It is induced by the big étale topology on schemes. -/
def smoothBEtaleTopology (H : Type) [Field H] [NumberField H] :
    GrothendieckTopology (smoothBSchemes H).FullSubcategory :=
  ((smoothBSchemes H).ι ⋙ Over.forget (specB H)).inducedTopology Scheme.etaleTopology

private theorem smoothBEtaleChart_smooth (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) : (smoothBSchemes H) (Over.mk (U.hom ≫ X.obj.hom)) := by
  have : Smooth X.obj.hom := X.property
  have : Etale U.hom := U.prop
  exact (inferInstance : Smooth (U.hom ≫ X.obj.hom))

/-- The functor taking an étale scheme over `X` to its structural map over `B`. -/
def smoothBEtaleChart (X : (smoothBSchemes H).FullSubcategory) :
    X.obj.left.Etale ⥤ (smoothBSchemes H).FullSubcategory :=
  ObjectProperty.lift _ (MorphismProperty.Over.forget _ _ _ ⋙ Over.map X.obj.hom)
    (smoothBEtaleChart_smooth X)

section SmoothBEtaleContinuity

private theorem smallTopology_eq_comap (P : MorphismProperty Scheme.{0})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (Y : Scheme.{0}) :
    Y.smallGrothendieckTopology (Q := P) P =
      ((Scheme.precoverage P).comap
        (MorphismProperty.Over.forget P ⊤ Y ⋙ Over.forget Y)).toGrothendieck :=
  (MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
    (P := P) («S» := Y) (Scheme.precoverage P) (by intro X R h; exact h.2)).symm

-- Only pullbacks along covering arrows are required on the intermediate category.
private theorem chart_continuous_of_pullbacks (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasPullbacks C] (T : C ⥤ D) (V : D ⥤ Scheme.{0})
    [PreservesLimitsOfShape WalkingCospan T]
    (hp : ∀ {X Y Z : D} (f : X ⟶ Z) (g : Y ⟶ Z), P (V.map f) →
      HasPullback f g ∧ PreservesLimit (cospan f g) V) :
    T.IsContinuous ((Scheme.precoverage P).comap (T ⋙ V)).toGrothendieck
      (V.inducedTopology (Scheme.grothendieckTopology P)) := by
  let J := (Scheme.precoverage P).comap V
  have prop {X Y : D} {R : Presieve Y} (hR : R ∈ J Y) {f : X ⟶ Y} (hf : R f) :
      P (V.map f) := by
    have h : R.map V ∈ Scheme.precoverage P (V.obj Y) := hR
    exact h.2 (R.map_map hf)
  have : J.HasPullbacks := by
    refine ⟨fun g hR ↦ ⟨fun hf ↦ (hp _ g (prop hR hf)).1⟩⟩
  have : J.PullbacksPreservedBy V := by
    refine ⟨?_⟩
    intro X R hR
    refine ⟨?_⟩
    intro Y Z f g hf _
    exact (hp f g (prop hR hf)).2
  have : J.IsStableUnderBaseChange := by
    refine ⟨?_⟩
    intro ι X Y f hf Z g W p q h
    have hP (i : ι) : P (V.map (f i)) := prop hf ⟨i⟩
    simp only [J, Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hf ⊢
    refine Precoverage.mem_coverings_of_isPullback _ hf (V.map g) _ (fun i ↦ V.map (q i)) ?_
    intro i
    have := (hp (f i) g (hP i)).2
    exact (V.map_isPullback (h i).flip).flip
  have hle : J.toGrothendieck ≤ V.inducedTopology (Scheme.grothendieckTopology P) :=
    Functor.le_inducedTopology_iff.mpr
      (V.isContinuous_toGrothendieck_of_pullbacksPreservedBy J (Scheme.precoverage P) le_rfl)
  rw [Precoverage.comap_comp]
  have := T.isContinuous_toGrothendieck_of_pullbacksPreservedBy (J.comap T) J le_rfl
  refine ⟨fun G ↦ T.op_comp_isSheaf_of_isSheaf_type (J.comap T).toGrothendieck
    (K := J.toGrothendieck) ?_⟩
  exact Presieve.isSheaf_of_le _ hle ((isSheaf_iff_isSheaf_of_type _ _).mp G.property)

local notation "forgetB" => ObjectProperty.ι (smoothBSchemes H) ⋙ Over.forget (specB H)

private theorem smoothBEtale_pullback {U V W : (smoothBSchemes H).FullSubcategory}
    (f : U ⟶ W) (g : V ⟶ W) (hf : Etale ((forgetB).map f)) :
    HasPullback f g ∧ PreservesLimit (cospan f g) forgetB := by
  let f' := (forgetB).map f
  let g' := (forgetB).map g
  let p := pullback.fst f' g'
  let q := pullback.snd f' g'
  have hp : p ≫ U.obj.hom = q ≫ V.obj.hom := by
    rw [← Over.w f.hom, ← Over.w g.hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ W.obj.hom) (pullback.condition (f := f') (g := g'))
  have : Etale f' := hf
  have hq : Smooth q := by
    have : Etale (pullback.snd f' g') := inferInstance
    exact (inferInstance : Smooth (pullback.snd f' g'))
  let Q : (smoothBSchemes H).FullSubcategory :=
    ⟨Over.mk (q ≫ V.obj.hom), MorphismProperty.comp_mem (@Smooth) _ _ hq V.property⟩
  let l : Q ⟶ U := ObjectProperty.homMk (Over.homMk p hp)
  let r : Q ⟶ V := ObjectProperty.homMk (Over.homMk q rfl)
  have hsq : l ≫ f = r ≫ g := by
    apply (forgetB).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact pullback.condition (f := f') (g := g')
  have himage : IsPullback ((forgetB).map l) ((forgetB).map r) ((forgetB).map f) ((forgetB).map g) :=
    IsPullback.of_hasPullback f' g'
  let hlim := isLimitOfIsLimitPullbackConeMap forgetB hsq himage.isLimit
  exact ⟨⟨⟨_, hlim⟩⟩, preservesLimit_of_preserves_limit_cone hlim
    ((isLimitMapConePullbackConeEquiv forgetB hsq).symm himage.isLimit)⟩

end SmoothBEtaleContinuity

private theorem smoothBEtaleChart_continuous (X : (smoothBSchemes H).FullSubcategory) :
    (smoothBEtaleChart X).IsContinuous X.obj.left.smallEtaleTopology (smoothBEtaleTopology H) := by
  let T := smoothBEtaleChart X
  let V := (smoothBSchemes H).ι ⋙ Over.forget (specB H)
  have : PreservesLimitsOfShape WalkingCospan (T ⋙ V) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (Scheme.Etale.forget X.obj.left ⋙ Over.forget X.obj.left))
  have : PreservesLimitsOfShape WalkingCospan T :=
    preservesLimitsOfShape_of_reflects_of_preserves T V
  have hsmall : X.obj.left.smallEtaleTopology =
      ((Scheme.precoverage @Etale).comap (T ⋙ V)).toGrothendieck :=
    smallTopology_eq_comap @Etale X.obj.left
  rw [hsmall]
  exact chart_continuous_of_pullbacks @Etale T V smoothBEtale_pullback

/-- Restrict a global étale sheaf to the small étale site of `X`. -/
def restrictSmoothBEtale (Λ : Type) [CommRing Λ] (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} Λ)) ⥤
      Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) :=
  letI := smoothBEtaleChart_continuous X
  (smoothBEtaleChart X).sheafPushforwardContinuous _ _ _

private theorem restrictSmoothBEtale_zero (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategory) :
    (restrictSmoothBEtale Λ X).PreservesZeroMorphisms where
  map_zero _ _ := InducedCategory.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))

local instance instRestrictSmoothBEtaleZero (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategory) :
    (restrictSmoothBEtale Λ X).PreservesZeroMorphisms := restrictSmoothBEtale_zero Λ X

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. A global complex of étale sheaves of
`Λ`-modules that is K-injective globally and on each small étale site. Its sections
carry the pullback maps along morphisms of smooth `B`-schemes. -/
structure SmoothBEtaleResolution (H Λ : Type) [Field H] [NumberField H] [CommRing Λ] where
  complex : CochainComplex (Sheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} Λ))) ℤ
  injective : complex.IsKInjective
  injective_restrict (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex.IsKInjective
      (((restrictSmoothBEtale Λ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj complex)

private def evalSmoothBEtale (Λ : Type) [CommRing Λ] (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :=
  sheafToPresheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} Λ)) ⋙
    (evaluation _ _).obj X

private instance instEvalSmoothBEtaleZero (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    (evalSmoothBEtale Λ X).PreservesZeroMorphisms :=
  inferInstanceAs ((sheafToPresheaf (smoothBEtaleTopology H) _ ⋙
    (evaluation _ _).obj X).PreservesZeroMorphisms)

private def evalSmoothBEtaleMap (Λ : Type) [CommRing Λ]
    {X Y : (smoothBSchemes H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    evalSmoothBEtale Λ X ⟶ evalSmoothBEtale Λ Y :=
  Functor.whiskerLeft (sheafToPresheaf (smoothBEtaleTopology H) _) ((evaluation _ _).map f)

private def smoothBEtaleSectionsMap {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ)
    {X Y : (smoothBSchemes H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    ((evalSmoothBEtale Λ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.complex ⟶
      ((evalSmoothBEtale Λ Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.complex :=
  ((evalSmoothBEtaleMap Λ f).mapHomologicalComplex (ComplexShape.up ℤ)).app I.complex

private theorem smoothBEtaleSectionsMap_id {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ)
    (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    smoothBEtaleSectionsMap I (𝟙 X) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ((sheafToPresheaf (smoothBEtaleTopology H) _).obj (I.complex.X n)).map_id X

private theorem smoothBEtaleSectionsMap_comp {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ)
    {X Y Z : (smoothBSchemes H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smoothBEtaleSectionsMap I (f ≫ g) =
      smoothBEtaleSectionsMap I f ≫ smoothBEtaleSectionsMap I g := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ((sheafToPresheaf (smoothBEtaleTopology H) _).obj (I.complex.X n)).map_comp f g

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. The cochain-level sections of a global
étale resolution on smooth `B`-schemes, with the maps induced by étale restriction. -/
def smoothBEtaleSectionsComplex {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ) :
    (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} Λ)) ℤ where
  obj X := ((evalSmoothBEtale Λ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.complex
  map := smoothBEtaleSectionsMap I
  map_id := smoothBEtaleSectionsMap_id I
  map_comp := smoothBEtaleSectionsMap_comp I

/-- Evaluation of a global resolution on smooth schemes in the derived category. Evaluation
agrees with terminal sections of the small-site restrictions. -/
def smoothBEtaleSections {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ) :
    (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} Λ)) :=
  smoothBEtaleSectionsComplex I ⋙ DerivedCategory.Q

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. A global deformed de Rham algebra
with a natural quasi-isomorphism to the sections of a global étale resolution. The weak
equivalences on affine presentations compare the actual products and units. -/
structure DeformedDeRhamAlgebraModel where
  G : (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ ChainAlgebra (CommRingCat.of S)
  resolution : SmoothBEtaleResolution H S
  toResolution :
    (G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
      (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)) ⟶
    smoothBEtaleSectionsComplex resolution
  toResolution_qi (X : (smoothBSchemes H).FullSubcategory) :
    QuasiIso (toResolution.app (op X))
  underlying (X : (smoothBSchemes H).FullSubcategory) :
    ((G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
      (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj (op X))
        ≅ deformedDeRham M X
  common : DeformedPresentation (H := H) ⥤ ChainAlgebra (CommRingCat.of S)
  toConcrete : common ⟶ deformedPresentationAlgebra M
  toGlobal : common ⟶ deformedPresentationRing ⋙ smoothSpecB (H := H) ⋙ G
  concrete_qi (A) : RelativeAlgebra.weakEquivalences S (toConcrete.app A)
  global_qi (A) : RelativeAlgebra.weakEquivalences S (toGlobal.app A)

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. The global algebra and its natural
comparison on presentations. This comparison intertwines the maps for every affine
algebra homomorphism preserving the chosen generators. -/
theorem deformedDeRham_functorial :
    ∃ G : DeformedDeRhamAlgebraModel M,
      let L := (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
      let W := ChainAlgebra.evaluation (CommRingCat.of S) ⋙ L
      let A := (deformedPresentationRing ⋙ smoothSpecB (H := H) ⋙ G.G) ⋙ W
      let C := deformedPresentationRings M ⋙ RelativeAlgebra.cochains S ⋙
        ComplexShape.embeddingUpNat.extendFunctor _ ⋙ L
      ∃ e : ∀ P, C.obj P ≅ A.obj P,
        (∀ P, W.map (G.toConcrete.app P) ≫
            L.map ((RelativeAlgebra.κ S).app ((deformedPresentationRings M).obj P)) ≫ (e P).hom =
          W.map (G.toGlobal.app P)) ∧
        ∀ {P Q} (f : P ⟶ Q), C.map f ≫ (e Q).hom = (e P).hom ≫ A.map f := by sorry

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. Specialization along the constant
coefficient map compares the section functors for the crystalline calculation
and for the normalized tower. Both section functors use pullback on a single
étale resolution and compute the indicated small-site objects on each scheme. -/
theorem deformedDeRham_specialFibre (G : DeformedDeRhamAlgebraModel M) :
    let specializedG := G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q ⋙
      derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H)) ⋙
      (moduleCatLift (𝓞 H)).mapDerivedCategory
    ∃ (Icris Itower : SmoothBEtaleResolution H (𝓞 H)),
      let crisSections := smoothBEtaleSections Icris
      let towerSections := smoothBEtaleSections Itower
      Nonempty (specializedG ≅ crisSections) ∧ Nonempty (crisSections ≅ towerSections) ∧
      ∀ X : (smoothBSchemes H).FullSubcategory,
        let C := ramifiedCrisStructureCrystal M X.obj
        let tower := embeddingNormalizedTower M (Y := X) (𝟙 X.obj)
          (isClosedImmersion_id X.obj.left) C
        let res := (restrictSmoothBEtale (𝓞 H) X).mapHomologicalComplex (ComplexShape.up ℤ)
        Nonempty (DerivedCategory.Q.obj (res.obj Icris.complex) ≅ ramifiedCrisPushforward M C.sheaf) ∧
        Nonempty (crisSections.obj (op X) ≅ ramifiedCrisCohomology M X.obj) ∧
        ∃ hp : HasProduct (fun r : ℕ ↦ tower.obj (op r)),
          letI := hp
          Pretriangulated.IsDerivedLimit tower (DerivedCategory.Q.obj (res.obj Itower.complex)) := by sorry

section RationalQDeRhamComparison

section TaylorUniqueness

private theorem integerPowerSeriesHom_ext {A : Type} [CommRing A]
    {f g : PowerSeries ℤ →+* PowerSeries A}
    (hf : f PowerSeries.X = -PowerSeries.X) (hg : g PowerSeries.X = -PowerSeries.X) :
    f = g := by
  have hpoly : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [show PowerSeries.C a = (a : PowerSeries ℤ) from map_intCast PowerSeries.C a,
        map_intCast, map_intCast]
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        hf, hg]
  apply RingHom.ext
  intro s
  apply PowerSeries.ext
  intro n
  let p := PowerSeries.trunc (n + 1) s
  have hd : PowerSeries.X ^ (n + 1) ∣ s - (p : PowerSeries ℤ) := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ ?_
    simp only [map_sub, Polynomial.coeff_coe, p, PowerSeries.coeff_trunc, ite_eq_left hm, sub_self]
  have hcoeff (k : PowerSeries ℤ →+* PowerSeries A) (hk : k PowerSeries.X = -PowerSeries.X) :
      PowerSeries.coeff n (k s) = PowerSeries.coeff n (k (p : PowerSeries ℤ)) := by
    have h := map_dvd k hd
    rw [map_pow, map_sub, hk] at h
    have hsign : (PowerSeries.X : PowerSeries A) ∣ -PowerSeries.X := dvd_neg.mpr dvd_rfl
    have hdiff := PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hsign (n + 1)).trans h)
      n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hdiff
  rw [hcoeff f hf, hcoeff g hg]
  exact congrArg (PowerSeries.coeff n) (RingHom.congr_fun hpoly p)

end TaylorUniqueness

/-- Existence and uniqueness of the continuous ring isomorphism
`AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+* PowerSeries (𝓞 ℚ)` identifying
`q = Polynomial.X` with `1 - h` (and hence `Masullo.ADII.h = q - 1` with `-h`). -/
theorem existsUnique_qDeRhamBaseIso :
    ∃! e : AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+* PowerSeries (𝓞 ℚ),
      e (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X := by
  obtain ⟨t, ht⟩ : ∃ t : AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+*
      PowerSeries ℤ, t (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = PowerSeries.X :=
    Masullo.ADI.completion_base
  let s := PowerSeries.rescale (-1 : ℤ)
  have hs : s.comp s = RingHom.id (PowerSeries ℤ) := by
    rw [show s = PowerSeries.rescale (-1 : ℤ) from rfl, ← PowerSeries.rescale_mul,
      neg_mul_neg, one_mul, PowerSeries.rescale_one]
  let σ := RingEquiv.ofRingHom s s hs hs
  let b := Rat.ringOfIntegersEquiv.symm
  let β : PowerSeries ℤ ≃+* PowerSeries (𝓞 ℚ) :=
    RingEquiv.ofRingHom (PowerSeries.map b.toRingHom) (PowerSeries.map b.symm.toRingHom)
      (by
        rw [← PowerSeries.map_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
        exact RingHom.ext fun p ↦ congrFun PowerSeries.map_id p)
      (by
        rw [← PowerSeries.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom]
        exact RingHom.ext fun p ↦ congrFun PowerSeries.map_id p)
  let e := (t.trans σ).trans β
  have eh : e (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X := by
    change PowerSeries.map b.toRingHom (s (t (algebraMap (Polynomial ℤ) _ Masullo.ADII.h))) = _
    rw [ht, show s PowerSeries.X = -PowerSeries.X from PowerSeries.rescale_neg_one_X,
      map_neg, PowerSeries.map_X]
  have eq : e (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X := by
    change e (algebraMap (Polynomial ℤ) _ (Polynomial.X - 1)) = _ at eh
    rw [map_sub, map_one, map_sub, map_one] at eh
    linear_combination eh
  refine ⟨e, eq, fun e' he' ↦ ?_⟩
  have hx : t.symm PowerSeries.X = algebraMap (Polynomial ℤ) _ Masullo.ADII.h :=
    t.symm_apply_eq.mpr ht.symm
  have hx' : e' (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X := by
    change e' (algebraMap (Polynomial ℤ) _ (Polynomial.X - 1)) = _
    rw [map_sub, map_one, map_sub, map_one, he']
    ring
  have h : e'.toRingHom.comp t.symm.toRingHom = e.toRingHom.comp t.symm.toRingHom :=
    integerPowerSeriesHom_ext (show e' (t.symm PowerSeries.X) = _ from hx ▸ hx')
      (show e (t.symm PowerSeries.X) = _ from hx ▸ eh)
  apply RingEquiv.ext
  intro x
  have hx'' := RingHom.congr_fun h (t x)
  change e' (t.symm (t x)) = e (t.symm (t x)) at hx''
  exact (congrArg e' (t.symm_apply_apply x)).symm.trans (hx''.trans (congrArg e (t.symm_apply_apply x)))

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. Canonical ring isomorphism between the
completed `q`-de Rham base ring `ℤ⟦q - 1⟧` of Part I and the formal disc `PowerSeries (𝓞 ℚ)`
in the canonical multiplicative parameter `q = 1 - h`. -/
def qDeRhamBaseIso :
    AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+* PowerSeries (𝓞 ℚ) :=
  existsUnique_qDeRhamBaseIso.exists.choose

/-- `qDeRhamBaseIso` sends `q = Polynomial.X` to `1 - h`. -/
theorem qDeRhamBaseIso_X :
    qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X :=
  existsUnique_qDeRhamBaseIso.exists.choose_spec

/-- `qDeRhamBaseIso` sends `Masullo.ADII.h = q - 1` to `-h`. -/
theorem qDeRhamBaseIso_h :
    qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X := by
  change qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ (Polynomial.X - 1)) = -PowerSeries.X
  rw [map_sub, map_one, map_sub, map_one, qDeRhamBaseIso_X]
  ring

/-- Canonical isomorphism `Spec ℤ ⟶ Spec (𝓞 ℚ)` induced by `Rat.ringOfIntegersEquiv`. -/
@[expose] def specZToSpecOQ : Scheme.Spec.obj (op (CommRingCat.of ℤ)) ⟶ specB ℚ :=
  Scheme.Spec.map (CommRingCat.ofHom Rat.ringOfIntegersEquiv.toRingHom).op

private theorem smoothSchemeToRatB_smooth (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) :
    AlgebraicGeometry.Smooth
      (specZIsTerminal.from Y.obj ≫ specZToSpecOQ) := by
  have hY : AlgebraicGeometry.Smooth (specZIsTerminal.from Y.obj) :=
    Y.property
  have hIso : AlgebraicGeometry.Smooth specZToSpecOQ := by
    change AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom Rat.ringOfIntegersEquiv.toRingHom))
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
    exact RingHom.Smooth.of_bijective Rat.ringOfIntegersEquiv.bijective
  exact MorphismProperty.comp_mem @AlgebraicGeometry.Smooth _ _ hY hIso

/-- View a smooth `ℤ`-scheme `Y` from Part I as a smooth `Spec (𝓞 ℚ)`-scheme via
`Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ`. -/
def smoothSchemeToRatB (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) :
    (smoothBSchemes ℚ).FullSubcategory :=
  ⟨Over.mk (specZIsTerminal.from Y.obj ≫ specZToSpecOQ),
    smoothSchemeToRatB_smooth Y⟩

/-- Paper: Complete Theorem III.4.2.4.2 (comparison with Part I over `F = ℚ`), pp. 322–323.
For `F = H = ℚ` with the multiplicative choice of generators `c.pi u = u.asIdeal.absNorm`
(giving `groupSeries c = X + Y - X Y`, i.e., `q = 1 - h`), the integral deformed de Rham complex
`GΩ_Y` recovers the formal `q`-de Rham complex `Masullo.ADII.Site.derivedSections Y` of Part I
via `qDeRhamBaseIso`.

Deviation: The proof of Theorem III.4.2.4.2 on p. 323 writes `q = 1 + h` (E-056). In the canonical
parameter of Complete Example III.1.2.2.5 (`groupSeries c = X + Y - X Y`, matching
`DivisionSeries.lean`), `q = 1 - h` (so `Masullo.ADII.h = q - 1 ↦ -h`), and the two choices
differ by the sign involution `h ↦ -h` of `ℤ⟦h⟧`. -/
theorem deformedDeRham_eq_qDeRham_rat {gQ : Ground ℚ ℚ} {cQ : CoherentGenerators gQ}
    (MQ : IntegralModel cQ)
    (hpi : ∀ u : HeightOneSpectrum (𝓞 ℚ), cQ.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) :
    let Sh := AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ)
    let resQ := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom qDeRhamBaseIso.symm.toRingHom)
    Nonempty (deformedDeRham MQ (smoothSchemeToRatB Y) ≅
      resQ.mapDerivedCategory.obj
        ((moduleCatLift Sh).mapDerivedCategory.obj (Masullo.ADII.Site.derivedSections Y))) := by
  sorry

end RationalQDeRhamComparison

end DeformedDeRham

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

section NonzeroDerivedSections

private theorem derived_isZero_of_faithful {A B : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] (F : A ⥤ B) [F.Faithful] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : DerivedCategory A)
    (hX : IsZero (F.mapDerivedCategory.obj X)) : IsZero X := by
  let K := DerivedCategory.Q.objPreimage X
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let e := DerivedCategory.Q.objObjPreimageIso X
  have hL : IsZero (DerivedCategory.Q.obj L) :=
    hX.of_iso ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e)
  have hK (n : ℤ) : K.ExactAt n := by
    have h := (DerivedCategory.homologyFunctor B n).map_isZero hL
    have h' : L.ExactAt n := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (h.of_iso ((DerivedCategory.homologyFunctorFactors B n).app L).symm)
    exact (ShortComplex.exact_map_iff_of_faithful (K.sc n) F).mp h'
  let Z : CochainComplex A ℤ := HomologicalComplex.zero
  have hZ : IsZero Z := HomologicalComplex.isZero_zero
  have hZexact : Z.Acyclic := Z.acyclic_of_isZero hZ
  have : QuasiIso (0 : K ⟶ Z) :=
    ⟨fun n ↦ (quasiIsoAt_iff_exactAt' _ n (hZexact n)).mpr (hK n)⟩
  exact ((DerivedCategory.Q (C := A)).map_isZero hZ).of_iso
    (e.symm ≪≫ asIso (DerivedCategory.Q.map (0 : K ⟶ Z)))

end NonzeroDerivedSections

section AffineLineWitness

private def deformedWitnessLine : Masullo.ADII.Descent.smoothSchemes.FullSubcategory :=
  ⟨Spec (CommRingCat.of (Polynomial ℤ)), by
    change Smooth (specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))))
    rw [show specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) from specZIsTerminal.hom_ext _ _,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩⟩

private def rationalBaseTerminal : IsTerminal (specB ℚ) :=
  specZIsTerminal.ofIso (Scheme.Spec.mapIso Rat.ringOfIntegersEquiv.toCommRingCatIso.op)

private theorem deformedWitnessLine_retract (P : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (e : P.obj ≅ Spec (CommRingCat.of ℤ)) :
    Nonempty (Retract (smoothSchemeToRatB P) (smoothSchemeToRatB deformedWitnessLine)) := by
  let z := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))
  let a : (smoothSchemeToRatB P).obj.left ⟶ (smoothSchemeToRatB deformedWitnessLine).obj.left :=
    e.hom ≫ z
  let b : (smoothSchemeToRatB deformedWitnessLine).obj.left ⟶ (smoothSchemeToRatB P).obj.left :=
    specZIsTerminal.from _ ≫ e.inv
  have hab : a ≫ b = 𝟙 _ := by
    change (e.hom ≫ z) ≫ specZIsTerminal.from _ ≫ e.inv = _
    rw [Category.assoc, ← Category.assoc z, specZIsTerminal.hom_ext
      (z ≫ specZIsTerminal.from _) (𝟙 _), Category.id_comp, Iso.hom_inv_id]
    rfl
  refine ⟨⟨ObjectProperty.homMk (Over.homMk a (rationalBaseTerminal.hom_ext _ _)),
    ObjectProperty.homMk (Over.homMk b (rationalBaseTerminal.hom_ext _ _)), ?_⟩⟩
  exact ObjectProperty.hom_ext (smoothBSchemes ℚ) (Over.OverMorphism.ext hab)

private theorem deformedWitnessLine_nonzero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (hπ : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (G : DeformedDeRhamAlgebraModel M) : ¬ IsZero
      (deformedDeRham M (smoothSchemeToRatB deformedWitnessLine)) := by
  obtain ⟨_, _, _, P, _, e, _, _, hP, _⟩ := Masullo.ADII.Site.point_sections_witness
  let Sh := AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ)
  let resQ := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom qDeRhamBaseIso.symm.toRingHom)
  have : (moduleCatLift Sh).Faithful :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} Sh ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := Sh)).toRingHom).Faithful)
  have hn : ¬ IsZero (deformedDeRham M (smoothSchemeToRatB P)) := by
    intro h
    have h' := h.of_iso (deformedDeRham_eq_qDeRham_rat M hπ P).some.symm
    exact hP (derived_isZero_of_faithful (moduleCatLift Sh) _
      (derived_isZero_of_faithful resQ _ h'))
  let W := G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of (PowerSeries (𝓞 ℚ))) ⋙
    (moduleCatLift (PowerSeries (𝓞 ℚ))).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  obtain ⟨r⟩ := deformedWitnessLine_retract P e
  intro h
  exact hn (((h.of_iso (G.underlying _)).of_retract (r.op.map W)).of_iso (G.underlying _).symm)

end AffineLineWitness

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.4.2: over `F = H = ℚ` at
any rational prime `p`, we jointly construct the canonical multiplicative model `M` (with its
explicit cyclotomic division factor `d_{v,1}(h) = ∑_{k<p} (1 - h)^k`), the smooth affine line
`Y = Spec ℤ[x]` transported to `(smoothBSchemes ℚ).FullSubcategory` together with its integral
deformed de Rham object `GΩ_Y`, the base isomorphism `qDeRhamBaseIso` carrying `q ↦ 1 - h` and
`Masullo.ADII.h ↦ -h`, and a finite generating set `{X}` of `𝓞 ℚ[X]`. The same witness
asserts that the global algebra model and a global étale resolution are inhabited. -/
theorem deformedDeRham_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (M : IntegralModel c)
      (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
      (R : (smoothBAlgebras ℚ).FullSubcategory) (U : Finset R.obj),
      (∀ u : HeightOneSpectrum (𝓞 ℚ), c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤ ∧
      qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X ∧
      qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X ∧
      AlgebraicGeometry.Smooth (smoothSchemeToRatB Y).obj.hom ∧
      Nonempty ((smoothSchemeToRatB Y).obj ≅ (specBFunctor ℚ).obj (op R)) ∧
      (1 : R.obj) ≠ 0 ∧
      𝟙 (deformedDeRham M (smoothSchemeToRatB Y)) ≠ 0 ∧
      Nonempty (DeformedDeRhamAlgebraModel M) ∧
      Nonempty (SmoothBEtaleResolution ℚ (𝓞 ℚ)) := by
  classical
  obtain ⟨g, c, v, _, M, _, _, hπ, _, _, _, _, hd, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  obtain ⟨G, _⟩ := deformedDeRham_functorial M
  obtain ⟨I, _, _⟩ := deformedDeRham_specialFibre M G
  let R : (smoothBAlgebras ℚ).FullSubcategory :=
    ⟨CommAlgCat.of (𝓞 ℚ) (Polynomial (𝓞 ℚ)), (⟨inferInstance, inferInstance⟩ :
      Algebra.Smooth (𝓞 ℚ) (Polynomial (𝓞 ℚ)))⟩
  let x : R.obj := Polynomial.X
  let U : Finset R.obj := {x}
  have hU : Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤ := by
    rw [show (U : Set R.obj) = {x} from Finset.coe_singleton x]
    exact Polynomial.adjoin_X
  let e := Scheme.Spec.mapIso (Polynomial.mapEquiv Rat.ringOfIntegersEquiv).toCommRingCatIso.op
  have hR : (smoothSchemeToRatB deformedWitnessLine).obj ≅ (specBFunctor ℚ).obj (op R) := by
    rw [specBFunctor_obj]
    exact Over.isoMk e (rationalBaseTerminal.hom_ext _ _)
  refine ⟨g, c, v, M, deformedWitnessLine, R, U, hπ, hd, hU, qDeRhamBaseIso_X, qDeRhamBaseIso_h,
    (smoothSchemeToRatB deformedWitnessLine).property, ⟨hR⟩, ?_, ?_, ⟨G⟩, ⟨I⟩⟩
  · exact (one_ne_zero : (1 : Polynomial (𝓞 ℚ)) ≠ 0)
  · exact deformedWitnessLine_nonzero M hπ G ∘ (IsZero.iff_id_eq_zero _).mpr

end NonVacuityWitness


section DeformedDeRhamPublicAPI

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. Characterizing equality for
`deformedDeRhamComplex`. -/
theorem deformedDeRhamComplex_def (X : (smoothBSchemes H).FullSubcategory) :
    deformedDeRhamComplex M X =
      derivedElemCompletion (ULift.up (PowerSeries.X : S))
        (deformationSiteSheafComplex M X (deformationStructureSheaf M X)) := by
  rfl

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. Characterizing equality for
`deformedDeRham`. -/
theorem deformedDeRham_def (X : (smoothBSchemes H).FullSubcategory) :
    deformedDeRham M X = DerivedCategory.Q.obj (deformedDeRhamComplex M X) := by
  rfl

end DeformedDeRhamPublicAPI

end Masullo.ADIII
