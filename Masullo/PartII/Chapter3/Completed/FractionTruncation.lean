module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionEstimate.Weight
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Independent factorial and I-adic precisions on the prime-power algebra

Complete, Lemma II.3.3.2.1, p. 179, (II.3.3.2.2), lines 14708–14770.
Here A is already I-adically complete, so we compare F to its own completion E.
The two maps are induced by completion. The proof retains the rational jet at
order r even when the prescribed base precision s is smaller.
-/

public section
noncomputable section
namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory

universe u

section

/-- Any quotient by an ideal containing a power of the ideal of completion
is unchanged by completion. Injectivity follows by evaluating at that power. -/
private theorem quotient_bijective_of_pow_le {R : Type*} [CommRing R] {I K : Ideal R}
    (fg : I.FG) (s : ℕ) (hK : I ^ s ≤ K) :
    let c := algebraMap R (AdicCompletion I R)
    Function.Bijective (Ideal.quotientMap (K.map c) c (Ideal.le_comap_map)) := by
  let c := algebraMap R (AdicCompletion I R)
  refine ⟨Ideal.quotientMap_injective' ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, he⟩ := AdicCompletion.exists_mem_mk_eq_evalₐ
      (show c x ∈ K.map c from hx) s
    have hxy : y - x ∈ K := hK (Ideal.Quotient.eq.mp (he.trans (AdicCompletion.evalₐ_of I s x)))
    exact (sub_sub_cancel y x) ▸ K.sub_mem hy hxy
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg s x
    exact ⟨Ideal.Quotient.mk K y, (Ideal.Quotient.eq.mpr (Ideal.map_mono hK hy)).symm⟩

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section AtChart

variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)

local notation "P" => MvPolynomial (Fin (a + 1) × C.V) A
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "IF" => N.fractionIdeal (C.polynomialLambda a N) (C.kernel a)
local notation "E" => C.envelope a N
local notation "toE" => C.fractionCompletion a N

section

private theorem base_pow (s : ℕ) :
    (IF) ^ s = (G.I ^ s).map (algebraMap A F) := by
  rw [Normalization.fractionIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq A P F,
    Ideal.map_pow]

private theorem base_pow_completion (s : ℕ) :
    ((IF) ^ s).map toE = (G.I ^ s).map (algebraMap A E) := by
  rw [base_pow, Ideal.map_map, C.fractionCompletion_base]

private theorem fg_base : Ideal.FG IF :=
  (G.locallyPrincipal.fg.map (algebraMap A P)).map (algebraMap P F)

private def completionEquivOfPow {K : Ideal F} {L : Ideal E} (s : ℕ)
    (hK : (IF) ^ s ≤ K) (he : K.map toE = L) : (F ⧸ K) ≃ₐ[A] (E ⧸ L) := by
  let q := Ideal.quotientMap L toE (Ideal.map_le_iff_le_comap.mp he.le)
  have hq : Function.Bijective q := by
    subst L
    exact quotient_bijective_of_pow_le (fg_base C a N) s hK
  refine AlgEquiv.ofCommutes (RingEquiv.ofBijective q hq) fun x => ?_
  exact congrArg (Ideal.Quotient.mk L) (RingHom.congr_fun (C.fractionCompletion_base a N) x)

end

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Completion induces the first A-algebra
isomorphism of (II.3.3.2.2) at every base precision. -/
def fractionModPowEquiv (s : ℕ) :
    (F ⧸ (G.I ^ s).map (algebraMap A F)) ≃ₐ[A] (E ⧸ (G.I ^ s).map (algebraMap A E)) :=
  completionEquivOfPow C a N s (base_pow C a N s).le
    (by rw [Ideal.map_map, C.fractionCompletion_base])

/-- On representatives, the map modulo Iˢ is induced by F → E. -/
theorem fractionModPowEquiv_mk (s : ℕ) (y : F) :
    C.fractionModPowEquiv a N s (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk _ ((toE) y) := by
  exact Ideal.quotientMap_mk (H := Ideal.map_le_iff_le_comap.mp (show
    ((G.I ^ s).map (algebraMap A F)).map toE ≤ (G.I ^ s).map (algebraMap A E) by
      rw [Ideal.map_map, C.fractionCompletion_base]))

/-- At order r the extended ideal IʳF lies in Mᵣ, since IP lies in K. -/
theorem fractionOrderIdeal_contains_pow (r : ℕ+) :
    (G.I ^ r.val).map (algebraMap A F) ≤ C.fractionOrderIdeal a N r := by
  have hk : G.I.map (algebraMap A P) ≤ C.kernel a := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, kernel, RingHom.mem_ker, evaluation, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      map_zero]
  rw [← base_pow C a N, fractionOrderIdeal, Normalization.fractionIdeal, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker, C.fractionJet_comp]
  intro x hx
  rw [RingHom.mem_ker, polynomialJet, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono hk r.val hx), map_zero]

/-- Evaluation at the rth rational jet kills Iʳ on E. -/
theorem rationalJet_kills_pow (r : ℕ+) :
    (G.I ^ r.val).map (algebraMap A E) ≤ RingHom.ker (C.rationalJet a N r) := by
  rw [← base_pow_completion C a N, Ideal.map_le_iff_le_comap, RingHom.comap_ker,
    ← C.fractionJet_eq, base_pow]
  exact C.fractionOrderIdeal_contains_pow a N r

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Approximation at max(r,s) simultaneously
realizes the rational jet of order r and the class modulo Iˢ of an element of E. -/
theorem exists_fraction_jet_mod (r : ℕ+) (s : ℕ) (x : E) :
    ∃ y : F, C.fractionJet a N r y = C.rationalJet a N r x ∧
      x - (toE) y ∈ (G.I ^ s).map (algebraMap A E) := by
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (fg_base C a N) (max r.val s) x
  have h : x - (toE) y ∈ ((IF) ^ max r.val s).map toE := hy
  rw [base_pow_completion] at h
  have ht := C.rationalJet_kills_pow a N r (Ideal.map_mono
    (Ideal.pow_le_pow_right (le_max_left r.val s)) h)
  refine ⟨y, ?_, Ideal.map_mono (Ideal.pow_le_pow_right (le_max_right r.val s)) h⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ht
  rw [C.fractionJet_eq, RingHom.comp_apply, ht]

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Mᵣ has the same image modulo Iˢ before
and after completion, with no ordering assumption on s and r. -/
theorem fractionOrderIdeal_map_mod (s : ℕ) (r : ℕ+) :
    let q := Ideal.Quotient.mk ((G.I ^ s).map (algebraMap A E))
    (C.fractionOrderIdeal a N r).map (q.comp toE) = (C.orderIdeal a N r).map q := by
  intro q
  apply le_antisymm
  · rw [C.fractionOrderIdeal_eq_comap, ← Ideal.map_map]
    exact Ideal.map_mono Ideal.map_comap_le
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨y, hj, hy⟩ := C.exists_fraction_jet_mod a N r s x
    have he : q x = (q.comp toE) y := Ideal.Quotient.eq.mpr hy
    rw [Ideal.mem_comap, he]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr (hj.trans (RingHom.mem_ker.mp hx)))

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Multiplying the two images by the same
scalar ideal gives equality of the images of Gᵣ modulo Iˢ. -/
theorem fractionWeightedIdeal_map_mod (s : ℕ) (r : ℕ+) :
    let q := Ideal.Quotient.mk ((G.I ^ s).map (algebraMap A E))
    (C.fractionWeightedIdeal a N r).map (q.comp toE) = (C.weightedIdeal a N r).map q := by
  intro q
  rw [fractionWeightedIdeal, weightedIdeal, Ideal.map_mul, Ideal.map_mul,
    C.fractionOrderIdeal_map_mod a N s r, ← Ideal.map_map, Ideal.map_map (algebraMap A F),
    C.fractionCompletion_base]

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The ideal IˢF + Gᵣ defining the
uncompleted finite coefficient ring of (II.3.3.2.2). -/
@[expose] def fractionPrecisionIdeal (s r : ℕ+) : Ideal F :=
  (G.I ^ s.val).map (algebraMap A F) ⊔ C.fractionWeightedIdeal a N r

/-- Extending the two-parameter ideal to E gives ADIV v1's precision ideal. -/
theorem fractionPrecisionIdeal_map_completion (s r : ℕ+) :
    (C.fractionPrecisionIdeal a N s r).map toE = C.precisionIdeal a N s r := by
  have h := C.fractionWeightedIdeal_map_mod a N s.val r
  let q := Ideal.Quotient.mk ((G.I ^ s.val).map (algebraMap A E))
  have he := congrArg (Ideal.comap q) h
  rw [fractionPrecisionIdeal, precisionIdeal, Ideal.map_sup, Ideal.map_map,
    C.fractionCompletion_base, ← Ideal.comap_map_quotientMk, ← Ideal.comap_map_quotientMk,
    Ideal.map_map]
  exact he

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The second A-algebra isomorphism of
(II.3.3.2.2) lands in the actual finite coefficient ring of ADIV v1. -/
def fractionPrecisionEquiv (s r : ℕ+) :
    (F ⧸ C.fractionPrecisionIdeal a N s r) ≃ₐ[A] C.coefficient a N s r :=
  completionEquivOfPow C a N s.val ((base_pow C a N s.val).le.trans le_sup_left)
    (C.fractionPrecisionIdeal_map_completion a N s r)

/-- The comparison of the two finite coefficient rings sends a representative
to the class of its completion. -/
theorem fractionPrecisionEquiv_mk (s r : ℕ+) (y : F) :
    C.fractionPrecisionEquiv a N s r (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk (C.precisionIdeal a N s r) ((toE) y) := by
  exact Ideal.quotientMap_mk (H := Ideal.map_le_iff_le_comap.mp
    (C.fractionPrecisionIdeal_map_completion a N s r).le)

/-- Reduction from the actual fractions is onto with kernel IF. -/
theorem fractionReduction_quotient [Smooth f] :
    Function.Surjective (C.fractionReduction a N) ∧
      RingHom.ker (C.fractionReduction a N) = G.I.map (algebraMap A F) := by
  let : Algebra (A ⧸ G.I) (C.pdEnvelope a).object :=
    (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := C.fraction_discrete_fibre a N
  rw [← he]
  exact ⟨e.surjective.comp Ideal.Quotient.mk_surjective,
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩

/-- The preimage of ρ(Gᵣ) is exactly the precision ideal at (1,r). -/
theorem fractionPrecisionIdeal_one [Smooth f] (r : ℕ+) :
    C.fractionPrecisionIdeal a N 1 r =
      ((C.fractionWeightedIdeal a N r).map (C.fractionReduction a N)).comap
        (C.fractionReduction a N) := by
  obtain ⟨hs, hk⟩ := C.fractionReduction_quotient a N
  rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, hk, sup_comm,
    fractionPrecisionIdeal, PNat.val_ofNat, pow_one]

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The finite quotient in its proof,
F/(IF + Gᵣ) ≃ D/ρ(Gᵣ), before any passage to a limit. -/
def fractionPrecisionFibreEquiv [Smooth f] (r : ℕ+) :
    (F ⧸ C.fractionPrecisionIdeal a N 1 r) ≃+*
      ((C.pdEnvelope a).object ⧸ (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N)) :=
  RingEquiv.ofBijective (Ideal.quotientMap _ _ (C.fractionPrecisionIdeal_one a N r).le)
    ⟨Ideal.quotientMap_injective' (C.fractionPrecisionIdeal_one a N r).ge,
      Ideal.quotientMap_surjective (C.fractionReduction_quotient a N).1⟩

/-- The comparison with D/ρ(Gᵣ) is induced by the same reduction ρ on F. -/
theorem fractionPrecisionFibreEquiv_mk [Smooth f] (r : ℕ+) (y : F) :
    C.fractionPrecisionFibreEquiv a N r (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk _ (C.fractionReduction a N y) := by
  exact Ideal.quotientMap_mk (H := (C.fractionPrecisionIdeal_one a N r).le)

end AtChart
section Substitution

variable (N : Normalization G) {C D : DiagonalChart f} {a b : SimplexCategory}
  {s r s' r' : ℕ+}

local notation "F₁" => N.fractions (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "F₂" => N.fractions (D.polynomialLambda b.len N) (D.kernel b.len)

/-- The uncompleted finite ideals are preserved by every chart arrow with
decreasing precisions. -/
theorem fractionPrecision_map (g : C.Refines D) (θ : a ⟶ b) (hs : s' ≤ s) (hr : r' ≤ r) :
    C.fractionPrecisionIdeal a.len N s r ≤ (D.fractionPrecisionIdeal b.len N s' r').comap
      (fractionMap N g θ).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, fractionPrecisionIdeal, fractionPrecisionIdeal,
    Ideal.map_sup, Ideal.map_map, AlgHom.toRingHom_eq_coe, (fractionMap N g θ).comp_algebraMap]
  exact sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right hs)) (fractionWeightedIdeal_map N g θ hr)

/-- Substitution on the finite A-algebras from F, allowing both indices to decrease. -/
@[expose] def fractionCoefficientMap (g : C.Refines D) (θ : a ⟶ b) (hs : s' ≤ s) (hr : r' ≤ r) :
    (F₁ ⧸ C.fractionPrecisionIdeal a.len N s r) →ₐ[A]
      (F₂ ⧸ D.fractionPrecisionIdeal b.len N s' r') :=
  Ideal.quotientMapₐ _ (fractionMap N g θ) (fractionPrecision_map N g θ hs hr)

/-- Completion at finite precision is natural for the actual coefficient maps
of ADIV v1, including simultaneous changes of both precisions. -/
theorem fractionPrecisionEquiv_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b)
    (hs : s' ≤ s) (hr : r' ≤ r) (x : F₁ ⧸ C.fractionPrecisionIdeal a.len N s r) :
    coefficientMap N g θ hs hr (C.fractionPrecisionEquiv a.len N s r x) =
      D.fractionPrecisionEquiv b.len N s' r' (fractionCoefficientMap N g θ hs hr x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : fractionCoefficientMap N g θ hs hr (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk _ (fractionMap N g θ y) := rfl
  rw [he, C.fractionPrecisionEquiv_mk, D.fractionPrecisionEquiv_mk]
  exact congrArg (Ideal.Quotient.mk (D.precisionIdeal b.len N s' r'))
    (RingHom.congr_fun (fractionCompletion_natural N g θ) y)

/-- Naturality of the identification with D/ρ(Gᵣ), including all
transitions in the factorial order. -/
theorem fractionPrecisionFibreEquiv_natural [Smooth f] (g : C.Refines D) (θ : a ⟶ b)
    (hr : r' ≤ r) (x : F₁ ⧸ C.fractionPrecisionIdeal a.len N 1 r) :
    Ideal.quotientMap _ (pdMap_exists g θ).exists.choose
        (Ideal.map_le_iff_le_comap.mp (fractionWeightedIdeal_reduction_map N g θ hr))
        (C.fractionPrecisionFibreEquiv a.len N r x) =
      D.fractionPrecisionFibreEquiv b.len N r'
        (fractionCoefficientMap N g θ (le_refl 1) hr x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have he : fractionCoefficientMap N g θ (le_refl 1) hr (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk _ (fractionMap N g θ y) := rfl
  rw [he, C.fractionPrecisionFibreEquiv_mk, D.fractionPrecisionFibreEquiv_mk,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (RingHom.congr_fun (fractionReduction_natural N g θ) y)

end Substitution
end Masullo.ADIV.DiagonalChart

namespace Masullo.ADIV.PrecisionIndex

open AlgebraicGeometry CategoryTheory DiagonalChart

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

/-- The two-parameter diagram of finite A-algebras on the actual fractions. -/
@[expose] def fractionCoefficients : PrecisionIndex f ⥤ CommAlgCat.{u} A where
  obj i := CommAlgCat.of A (_ ⧸ i.1.1.fractionPrecisionIdeal i.1.2.len N i.2.1 i.2.2)
  map g := CommAlgCat.ofHom (fractionCoefficientMap N (leOfHom g.1.1) g.1.2
    (leOfHom g.2).1 (leOfHom g.2).2)
  map_id i := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := i.1.1.fractionPrecisionIdeal i.1.2.len N i.2.1 i.2.2) x
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (fractionMap_id N i.1.1 i.1.2) y)
  map_comp {i j k} g h := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := i.1.1.fractionPrecisionIdeal i.1.2.len N i.2.1 i.2.2) x
    exact congrArg (Ideal.Quotient.mk (k.1.1.fractionPrecisionIdeal k.1.2.len N k.2.1 k.2.2))
      (DFunLike.congr_fun (fractionMap_comp N (leOfHom g.1.1) (leOfHom h.1.1) g.1.2 h.1.2) y)

section

private theorem alg_id_of_spec {R : CommAlgCat.{u} A} (k : R ⟶ R)
    (hk : Spec.map (CommRingCat.ofHom k.hom.toRingHom) = 𝟙 _) : k = 𝟙 _ := by
  apply (forget₂ (CommAlgCat A) CommRingCat).map_injective
  apply Spec.map_injective
  rw [(forget₂ (CommAlgCat A) CommRingCat).map_id, Spec.map_id]
  exact hk

private theorem alg_comp_of_spec {R S T : CommAlgCat.{u} A}
    (k : R ⟶ T) (p : R ⟶ S) (q : S ⟶ T)
    (hk : Spec.map (CommRingCat.ofHom k.hom.toRingHom) =
      Spec.map (CommRingCat.ofHom q.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom p.hom.toRingHom)) : k = p ≫ q := by
  apply (forget₂ (CommAlgCat A) CommRingCat).map_injective
  apply Spec.map_injective
  rw [(forget₂ (CommAlgCat A) CommRingCat).map_comp, Spec.map_comp]
  exact hk

end

/-- The finite coefficient diagram of ADIV v1, Definitions 3.1.1 and 3.1.3.
Its maps on spectra are the original scheme maps of the site. -/
@[expose] def envelopeCoefficients [Smooth f] : PrecisionIndex f ⥤ CommAlgCat.{u} A where
  obj i := i.1.1.coefficient i.1.2.len N i.2.1 i.2.2
  map g := CommAlgCat.ofHom (Ideal.quotientMapₐ _ (envelopeMap N (leOfHom g.1.1) g.1.2)
    (precision_map N (leOfHom g.1.1) g.1.2 (leOfHom g.2).1 (leOfHom g.2).2))
  map_id i := by
    apply alg_id_of_spec
    exact schemeMap_id N i
  map_comp g h := by
    apply alg_comp_of_spec
    exact schemeMap_comp N g h

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The isomorphisms comparing the weighted
quotients form a natural isomorphism on the full category of precision indices. -/
@[expose] def fractionCoefficientsIso [Smooth f] :
    fractionCoefficients f N ≅ envelopeCoefficients f N :=
  NatIso.ofComponents (fun i =>
    CommAlgCat.isoMk (i.1.1.fractionPrecisionEquiv i.1.2.len N i.2.1 i.2.2)) fun g =>
      CommAlgCat.hom_ext (AlgHom.ext fun x =>
        (fractionPrecisionEquiv_natural N (leOfHom g.1.1) g.1.2
          (leOfHom g.2).1 (leOfHom g.2).2 x).symm)

end Masullo.ADIV.PrecisionIndex
