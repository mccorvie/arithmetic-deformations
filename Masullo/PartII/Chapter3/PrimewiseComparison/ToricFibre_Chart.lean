module

public import Masullo.PartII.Chapter1.Adams.Fractions
public import Masullo.Bridges.Stacks.Envelope
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartII.Chapter1.Adams.DiagonalFibre
import TauCeti.RingTheory.AdicCompletion.AlgHom
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.QuotientMap

/-! §II.3.7.1. Transport Lemma II.1.3.3.1 to a smooth affine presentation.
The localization arguments are adapted from the proof of flatness in Sec5.
Here we retain the isomorphism and its value on every polynomial. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory TauCeti Crystalline
universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)

section

private theorem algHom_preserves_primeDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) (p : Nat.Primes) :
    N.primeDenoms P₁ p ≤ (N.primeDenoms P₂ p).comap φ.toRingHom := by
  rw [Normalization.primeDenoms]
  refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P₂ p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]
    exact (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
      (Submonoid.subset_closure ⟨j, rfl⟩)

private theorem algHom_preserves_allDenoms {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂]
    [Algebra A P₁] [Algebra A P₂] (φ : P₁ →ₐ[A] P₂) :
    N.allDenoms P₁ ≤ (N.allDenoms P₂).comap φ.toRingHom := by
  rintro _ ⟨d, hd, rfl⟩
  rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  change φ (algebraMap A P₁ d) ∈ N.allDenoms P₂
  rw [AlgHom.commutes]
  exact ⟨d, hd, rfl⟩

private theorem prime_local_cast_isUnit_local {P₀ : Type u} [CommRing P₀] [Algebra A P₀]
    (p : Nat.Primes) : IsUnit (p.val : Localization (N.primeDenoms P₀ p)) := by
  rw [← map_natCast (algebraMap P₀ (Localization (N.primeDenoms P₀ p)))]
  exact IsLocalization.map_units (M := N.primeDenoms P₀ p) _
    ⟨_, (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P₀ p) (Submonoid.mem_powers _)⟩

private theorem fraction_mul_denom_local {P₀ : Type u} [CommRing P₀] [Algebra A P₀]
    (L : LambdaAlgebra G P₀) (p : Nat.Primes) (x : P₀) :
    N.fraction L p x * algebraMap P₀ _ (algebraMap A P₀ (N.d p)) =
      algebraMap P₀ (Localization (N.primeDenoms P₀ p)) (L.lambda.adams p.val x) := by
  rw [Normalization.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _


variable {P₁ P₂ : Type u} [CommRing P₁] [CommRing P₂] [Algebra A P₁] [Algebra A P₂]
    {L₁ : LambdaAlgebra G P₁} {L₂ : LambdaAlgebra G P₂} {K₁ : Ideal P₁} {K₂ : Ideal P₂}
    (σ : P₁ →ₐ[A] P₂)

private theorem primeFractions_map (hK : K₁ ≤ K₂.comap σ.toRingHom)
    (hφ : ∀ p : Nat.Primes, σ.toRingHom.comp (L₁.special.adamsRingHom p.property.ne_zero) =
      (L₂.special.adamsRingHom p.property.ne_zero).comp σ.toRingHom) (p : Nat.Primes) :
    ∀ z ∈ N.primeFractions L₁ K₁ p, IsLocalization.map (Localization (N.primeDenoms P₂ p))
      σ.toRingHom (algHom_preserves_primeDenoms N σ p) z ∈ N.primeFractions L₂ K₂ p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  set hpres := algHom_preserves_primeDenoms N σ p
  set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
    IsLocalization.map _ σ.toRingHom hpres
  have hcoeff₁ (x : P₁) :
      @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P₁ p)) _ _
          (N.localizedDelta L₁ p) (algebraMap P₁ _ x) =
        algebraMap P₁ _ (L₁.lambda.adams p.val x) := by
    simp only [TauCeti.DeltaRing.frobenius_apply]
    exact ((N.existsUnique_localizedDelta L₁ p).exists.choose_spec x).symm
  have hcoeff₂ (x : P₂) :
      @TauCeti.DeltaRing.frobenius p.val (Localization (N.primeDenoms P₂ p)) _ _
          (N.localizedDelta L₂ p) (algebraMap P₂ _ x) =
        algebraMap P₂ _ (L₂.lambda.adams p.val x) := by
    simp only [TauCeti.DeltaRing.frobenius_apply]
    exact ((N.existsUnique_localizedDelta L₂ p).exists.choose_spec x).symm
  have hdelta : ∀ z, σp ((N.localizedDelta L₁ p).delta z) =
      (N.localizedDelta L₂ p).delta (σp z) := by
    let _ := N.localizedDelta L₁ p
    let _ := N.localizedDelta L₂ p
    have hf := (TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius
      (prime_local_cast_isUnit_local (P₀ := P₂) N p).isRegular σp).mpr (by
        apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply]
        rw [hcoeff₁ x, IsLocalization.map_eq hpres, IsLocalization.map_eq hpres, hcoeff₂]
        have had := DFunLike.congr_fun (hφ p) x
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] at had
        exact congrArg (algebraMap P₂ _) had)
    exact hf.map_delta
  have hfrac (x : P₁) : σp (N.fraction L₁ p x) = N.fraction L₂ p (σ x) := by
    have hu : IsUnit (algebraMap P₂ (Localization (N.primeDenoms P₂ p)) (algebraMap A P₂ (N.d p))) :=
      IsLocalization.map_units (M := N.primeDenoms P₂ p) _
        ⟨_, (le_sup_right : Submonoid.closure _ ≤ N.primeDenoms P₂ p)
          (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    apply hu.isRegular.right
    dsimp only
    have h1 := congrArg σp (fraction_mul_denom_local N L₁ p x)
    rw [map_mul, IsLocalization.map_eq hpres, IsLocalization.map_eq hpres] at h1
    have had := DFunLike.congr_fun (hφ p) x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom] at had
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h1
    rw [h1, had, fraction_mul_denom_local N L₂ p (σ x)]
  have hle_adjoin : Algebra.adjoin P₂ (σp '' (N.primeFractions L₁ K₁ p : Set _)) ≤
      N.primeFractions L₂ K₂ p := by
    rw [Normalization.primeFractions]
    refine le_sInf ?_
    rintro T ⟨hTfrac, hTdelta⟩
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    let B : Subalgebra P₁ (Localization (N.primeDenoms P₁ p)) :=
      { (T.toSubring.comap σp) with
        algebraMap_mem' := fun x => by
          change σp (algebraMap P₁ _ x) ∈ T
          rw [IsLocalization.map_eq hpres]
          exact T.algebraMap_mem _ }
    have hB : N.primeFractions L₁ K₁ p ≤ B := by
      rw [Normalization.primeFractions]
      refine sInf_le ⟨?_, ?_⟩
      · intro x hx
        change σp (N.fraction L₁ p x) ∈ T
        rw [hfrac x]
        exact hTfrac (σ x) (hK hx)
      · intro y hy
        change σp ((N.localizedDelta L₁ p).delta y) ∈ T
        rw [hdelta y]
        exact hTdelta (σp y) hy
    exact hB hz
  intro z hz
  exact hle_adjoin (Algebra.subset_adjoin ⟨z, hz, rfl⟩)

private theorem fractionMap_exists (hK : K₁ ≤ K₂.comap σ.toRingHom)
    (hφ : ∀ p : Nat.Primes, σ.toRingHom.comp (L₁.special.adamsRingHom p.property.ne_zero) =
      (L₂.special.adamsRingHom p.property.ne_zero).comp σ.toRingHom) :
    ∃ f : N.fractions L₁ K₁ →ₐ[A] N.fractions L₂ K₂,
      ∀ x, (f x).val = IsLocalization.map (Localization (N.allDenoms P₂)) σ.toRingHom
        (algHom_preserves_allDenoms N σ) x.val := by
  let F₁ := N.fractions L₁ K₁
  let F₂ := N.fractions L₂ K₂
  set hall := algHom_preserves_allDenoms N σ
  set σall : Localization (N.allDenoms P₁) →+* Localization (N.allDenoms P₂) :=
    IsLocalization.map _ σ.toRingHom hall
  have hmemF : ∀ z ∈ F₁, σall z ∈ F₂ := by
    let B : Subalgebra P₁ (Localization (N.allDenoms P₁)) :=
      { (F₂.toSubring.comap σall) with
        algebraMap_mem' := fun x => by
          change σall (algebraMap P₁ _ x) ∈ F₂
          rw [IsLocalization.map_eq hall]
          exact F₂.algebraMap_mem _ }
    have hle : F₁ ≤ B := by
      rw [show F₁ = Algebra.adjoin P₁ _ from rfl]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨_, ⟨p, rfl⟩, z, hz, rfl⟩
      change σall (N.includeLocalization p z) ∈ F₂
      set hpres := algHom_preserves_primeDenoms N σ p
      set σp : Localization (N.primeDenoms P₁ p) →+* Localization (N.primeDenoms P₂ p) :=
        IsLocalization.map _ σ.toRingHom hpres
      have hcomm : σall.comp (N.includeLocalization («P» := P₁) p) =
          (N.includeLocalization («P» := P₂) p).comp σp := by
        apply IsLocalization.ringHom_ext (N.primeDenoms P₁ p)
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, Normalization.includeLocalization]
        rw [IsLocalization.map_eq (N.primeDenoms_le p), IsLocalization.map_eq hall,
          IsLocalization.map_eq hpres, IsLocalization.map_eq (N.primeDenoms_le p)]
        rfl
      rw [show σall (N.includeLocalization p z) = N.includeLocalization p (σp z) from
        DFunLike.congr_fun hcomm z]
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
        ⟨p, σp z, primeFractions_map N σ hK hφ p z hz, rfl⟩)
    exact fun z hz => hle hz
  let σF : F₁ →+* F₂ :=
    { toFun := fun z => ⟨σall z.val, hmemF z.val z.property⟩
      map_one' := Subtype.ext (map_one σall)
      map_mul' := fun x y => Subtype.ext (map_mul σall x.val y.val)
      map_zero' := Subtype.ext (map_zero σall)
      map_add' := fun x y => Subtype.ext (map_add σall x.val y.val) }
  have hσF_poly : σF.comp (algebraMap P₁ F₁) = (algebraMap P₂ F₂).comp σ.toRingHom := by
    refine RingHom.ext fun x => Subtype.ext ?_
    exact IsLocalization.map_eq hall x
  refine ⟨{ σF with commutes' := fun x => ?_ }, fun _ => rfl⟩
  exact (RingHom.congr_fun hσF_poly (algebraMap A P₁ x)).trans
    (congrArg (algebraMap P₂ F₂) (σ.commutes x))

private theorem fractionMap_polynomial
    {f : N.fractions L₁ K₁ →ₐ[A] N.fractions L₂ K₂}
    (hf : ∀ x, (f x).val = IsLocalization.map (Localization (N.allDenoms P₂)) σ.toRingHom
      (algHom_preserves_allDenoms N σ) x.val) (x : P₁) :
    f (algebraMap P₁ _ x) = algebraMap P₂ _ (σ x) :=
  Subtype.ext ((hf _).trans (IsLocalization.map_eq _ x))

private theorem fractionIdeal_map {f : N.fractions L₁ K₁ →ₐ[A] N.fractions L₂ K₂} :
    (N.fractionIdeal L₁ K₁).map f.toRingHom = N.fractionIdeal L₂ K₂ := by
  simp only [Normalization.fractionIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact congrArg G.I.map f.comp_algebraMap


/-- A polynomial change of presentation respecting the kernel and the prime
Adams operations induces an isomorphism of the Adams envelopes. -/
public theorem toric_adams_equiv (e : P₁ ≃ₐ[A] P₂)
    (hK : ∀ x, x ∈ K₁ ↔ e x ∈ K₂)
    (hφ : ∀ (p : Nat.Primes) (x : P₁),
      e (L₁.lambda.adams p.val x) = L₂.lambda.adams p.val (e x)) :
    ∃ t : N.envelope L₁ K₁ ≃+* N.envelope L₂ K₂,
      ∀ x, t (algebraMap P₁ _ x) = algebraMap P₂ _ (e x) := by
  obtain ⟨f, hf⟩ := fractionMap_exists N e.toAlgHom (fun x hx => (hK x).mp hx)
    (fun p => RingHom.ext fun x => by
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgEquiv.toAlgHom_apply, PreLambdaStructure.IsSpecial.coe_adamsRingHom] using hφ p x)
  obtain ⟨g, hg⟩ := fractionMap_exists N (K₁ := K₂) (K₂ := K₁) e.symm.toAlgHom
    (fun x hx => (hK (e.symm x)).mpr ((e.apply_symm_apply x).symm ▸ hx))
    (fun p => RingHom.ext fun x => e.injective (by
      simpa only [RingHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, PreLambdaStructure.IsSpecial.coe_adamsRingHom,
        e.apply_symm_apply] using (hφ p (e.symm x)).symm))
  have leftInv {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
      {L : LambdaAlgebra G B} {L' : LambdaAlgebra G C} {I : Ideal B} {J : Ideal C}
      (s : B ≃ₐ[A] C) (i : N.fractions L I →ₐ[A] N.fractions L' J)
      (j : N.fractions L' J →ₐ[A] N.fractions L I)
      (hi : ∀ x, (i x).val = IsLocalization.map _ s.toAlgHom.toRingHom
        (algHom_preserves_allDenoms N s.toAlgHom) x.val)
      (hj : ∀ x, (j x).val = IsLocalization.map _ s.symm.toAlgHom.toRingHom
        (algHom_preserves_allDenoms N s.symm.toAlgHom) x.val) : Function.LeftInverse j i := by
    let l : Localization (N.allDenoms B) →+* Localization (N.allDenoms C) := IsLocalization.map (Localization (N.allDenoms C)) s.toAlgHom.toRingHom
      (algHom_preserves_allDenoms N s.toAlgHom)
    let l' : Localization (N.allDenoms C) →+* Localization (N.allDenoms B) := IsLocalization.map (Localization (N.allDenoms B)) s.symm.toAlgHom.toRingHom
      (algHom_preserves_allDenoms N s.symm.toAlgHom)
    have hid : l'.comp l = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (N.allDenoms B)
      exact RingHom.ext fun x => (congrArg l' (IsLocalization.map_eq _ x)).trans
        ((IsLocalization.map_eq _ (s x)).trans (congrArg (algebraMap B _) (s.symm_apply_apply x)))
    intro x
    exact Subtype.ext ((hj _).trans ((congrArg l' (hi x)).trans (RingHom.congr_fun hid x.val)))
  let t := AlgEquiv.ofBijective f ⟨(leftInv e f g hf hg).injective,
    (leftInv e.symm g f hg hf).surjective⟩
  have hJ := fractionIdeal_map N (f := f)
  refine ⟨(AdicCompletion.congrₐ t hJ).toRingEquiv, fun x => ?_⟩
  exact (AdicCompletion.congrₐ_of t hJ (algebraMap P₁ _ x)).trans
    (congrArg (algebraMap _ _) (fractionMap_polynomial N e.toAlgHom hf x))

end

section

private theorem rename_adams {ι κ : Type u} (s : ι → κ)
    (L : LambdaAlgebra G (MvPolynomial ι A)) (M : LambdaAlgebra G (MvPolynomial κ A))
    (p : Nat.Primes)
    (hL : ∀ i, L.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (hM : ∀ i, M.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val) :
    (MvPolynomial.rename s).toRingHom.comp (L.special.adamsRingHom p.property.ne_zero) =
      (M.special.adamsRingHom p.property.ne_zero).comp (MvPolynomial.rename s).toRingHom := by
  have base {B : Type u} [CommRing B] [Algebra A B] (T : LambdaAlgebra G B) (x : A) :
      T.lambda.adams p.val (algebraMap A B x) = algebraMap A B (G.lambda.adams p.val x) := by
    let m : PreLambdaHom G.lambda T.lambda :=
      { toRingHom := algebraMap A B
        map_lambda' := fun n y => (T.map_lambda n y).symm }
    exact (m.map_adams p.val x).symm
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PreLambdaStructure.IsSpecial.coe_adamsRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, base]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PreLambdaStructure.IsSpecial.coe_adamsRingHom, hL, hM, map_pow, MvPolynomial.rename_X]


end

section
open AlgebraicGeometry
open scoped AlgebraicGeometry
local notation "A₀" => A ⧸ G.I

variable {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
    (C : DiagonalChart (G := G) f) (a : ℕ)
local notation "ι" => Fin (a+1) × C.V
local notation "E" => C.envelope a N
local notation "Q" => C.pdEnvelope a

include N in
private theorem toric_chart_regular [Smooth f] (p : Nat.Primes) :
    IsLeftRegular (p.val : (Q).object) := by
  let J := G.I.map (algebraMap A E)
  let g := Ideal.quotientMap J (algebraMap A E) Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat A₀ (E ⧸ J) := RingHom.flat_quotientMap (algebraMap A E)
    (RingHom.flat_algebraMap_iff.mpr (C.envelope_flat a N)) G.I
  have : IsAddTorsionFree A₀ := N.torsionFree
  have hp : IsLeftRegular (p.val : A₀) := by
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have hr : IsLeftRegular (p.val : E ⧸ J) := by
    simpa only [map_natCast] using (hp.isSMulRegular.of_flat (S := E ⧸ J)).isLeftRegular
  obtain ⟨e, -⟩ := C.discrete_fibre a N
  intro x y h
  apply e.symm.injective
  apply hr
  simpa only [map_mul, map_natCast] using congrArg e.symm h

private theorem toric_chart_transport [Smooth f] {κ U : Type u} [CommRing U]
    (b : MvPolynomial κ A →+* U) (v : κ ≃ ι) (e : U ≃+* E)
    (he : ∀ x, e (b x) = C.polynomialMap a N (MvPolynomial.rename v x)) :
    let J := G.I.map (b.comp MvPolynomial.C)
    ∃ t : (U ⧸ J) ≃+* (Q).object,
      (∀ x : A, t (Ideal.Quotient.mk J (b (MvPolynomial.C x))) =
        (Q).structureMap (Ideal.Quotient.mk G.I x)) ∧
      ∀ i, t (Ideal.Quotient.mk J (b (MvPolynomial.X i))) =
        (Q).algebraMap.toRingHom (MvPolynomial.X (v i)) := by
  intro J
  let L := G.I.map (algebraMap A E)
  have hc : e.toRingHom.comp (b.comp MvPolynomial.C) = algebraMap A E := by
    apply RingHom.ext
    intro x
    exact (he (MvPolynomial.C x)).trans (congrArg (C.polynomialMap a N)
      (MvPolynomial.rename_C _ _))
  have hJ : L = J.map e.toRingHom := by rw [Ideal.map_map, hc]
  let r := Ideal.quotientEquiv J L e hJ
  obtain ⟨s, hs⟩ := C.discrete_fibre a N
  let t := r.trans s
  have ht (x) : t (Ideal.Quotient.mk J (b x)) =
      (Q).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I)
        (MvPolynomial.rename v x)) := by
    rw [RingEquiv.trans_apply, show r (Ideal.Quotient.mk J (b x)) =
      Ideal.Quotient.mk L (e (b x)) from Ideal.quotientEquiv_mk _ _ _ _ _, he]
    exact (RingHom.congr_fun hs _).trans
      (RingHom.congr_fun (C.reduction_exists a N).exists.choose_spec _)
  refine ⟨t, fun x => ?_, fun i => ?_⟩
  · rw [ht, MvPolynomial.rename_C, MvPolynomial.map_C]
    exact RingHom.congr_fun (Q).algebraMap_comp _
  · rw [ht, MvPolynomial.rename_X, MvPolynomial.map_X]
    rfl

end


section

open AlgebraicGeometry
open scoped AlgebraicGeometry
variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (p : Nat.Primes)
    (W : Finset R) (a : ℕ)
local notation "A₀" => A ⧸ G.I
local notation "V₀" => Fin (a+1) × W
local notation "P" => MvPolynomial V₀ A
local notation "aug" => MvPolynomial.eval₂Hom
  (RingHom.comp (algebraMap A₀ R) (Ideal.Quotient.mk G.I)) (fun i : V₀ => Subtype.val (Prod.snd i))
local notation:max "Env" L:arg => N.envelope L (RingHom.ker aug)

/-- Paper: Lemma II.1.3.3.1, p. 145. Toric case used in Theorem II.3.7.1.2.
On an affine chart with the given toric Adams operations, the uncompleted
fibre over A/I is an ordinary p-regular PD envelope. The equivalence v
records the change of variables coming from sections on Spec R. -/
public theorem toric_chart_reduction (hs : Algebra.Smooth A₀ R)
    (hw : Algebra.adjoin A₀ (W : Set R) = ⊤)
    (L : LambdaAlgebra G P)
    (hL : ∀ (p : Nat.Primes) (i : V₀), L.lambda.adams p.val (MvPolynomial.X i) =
      MvPolynomial.X i ^ p.val) :
    let b := algebraMap P (Env L)
    let J := G.I.map (b.comp MvPolynomial.C)
    ∃ (ι : Type u) (v : V₀ ≃ ι) (r : MvPolynomial ι A₀ →+* R)
      (K : Ideal (MvPolynomial ι A₀)) (hK : (botDPRing A₀).ideal.map MvPolynomial.C ≤ K)
      (D : DividedPowerEnvelope (botDPRing A₀) MvPolynomial.C K hK)
      (t : (Env L ⧸ J) ≃+* D.object),
      K = RingHom.ker r ∧ Function.Surjective r ∧
      (∀ x, r (MvPolynomial.C x) = algebraMap A₀ R x) ∧
      (∀ i, r (MvPolynomial.X (v i)) = i.2.val) ∧
      IsLeftRegular (p.val : D.object) ∧
      (∀ x : A, t (Ideal.Quotient.mk J (b (MvPolynomial.C x))) =
        D.structureMap (Ideal.Quotient.mk G.I x)) ∧
      ∀ i, t (Ideal.Quotient.mk J (b (MvPolynomial.X i))) =
        D.algebraMap.toRingHom (MvPolynomial.X (v i)) := by
  intro b J
  classical
  let f := Spec.map (CommRingCat.ofHom (algebraMap A₀ R))
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have scalars : openScalars f ⊤ = e.toRingHom.comp (algebraMap A₀ R) := by
    dsimp only [openScalars, f]
    have ht : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ ⊤)).op = 𝟙 _ := rfl
    rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  let V := W.map e.toEquiv.toEmbedding
  let s := Finset.equivMap e.toEquiv.toEmbedding W
  let C : DiagonalChart f :=
    { U := ⊤
      affine := isAffineOpen_top _
      V := V
      generates := by
        intro y
        have onto : Function.Surjective (MvPolynomial.aeval (R := A₀) (Subtype.val : W → R)) :=
          (AlgHom.range_eq_top _).mp ((Algebra.adjoin_eq_range A₀ (W : Set R)).symm.trans hw)
        obtain ⟨z, hz⟩ := onto (e.symm y)
        refine ⟨MvPolynomial.rename s z, ?_⟩
        rw [MvPolynomial.eval₂Hom_rename, scalars]
        have h := MvPolynomial.map_aeval (Subtype.val : W → R) e.toRingHom z
        exact h.symm.trans ((congrArg e hz).trans (e.apply_symm_apply y)) }
  have : Smooth f := (HasRingHomProperty.Spec_iff («P» := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr hs)
  let t : Fin (a+1) × W ≃ Fin (a+1) × C.V := (Equiv.refl _).prodCongr s
  let φ := MvPolynomial.renameEquiv A t
  have hK (x) : x ∈ RingHom.ker (aug) ↔ φ x ∈ C.kernel a := by
    have hv : C.evaluation a (φ x) = e ((aug) x) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename t x) = e.toRingHom _
      rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.map_eval₂Hom]
      change MvPolynomial.eval₂Hom ((openScalars f ⊤).comp (Ideal.Quotient.mk G.I)) _ x = _
      rw [scalars]
      rfl
    change (aug) x = 0 ↔ C.evaluation a (φ x) = 0
    rw [hv, map_eq_zero_iff _ e.injective]
  have hφ (l : Nat.Primes) (x : P) :
      φ (L.lambda.adams l.val x) = (C.polynomialLambda a N).lambda.adams l.val (φ x) := by
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      PreLambdaStructure.IsSpecial.coe_adamsRingHom, φ, MvPolynomial.renameEquiv_apply] using
      RingHom.congr_fun (rename_adams t L (C.polynomialLambda a N) l
        (hL l) ((C.lambda_exists a N).exists.choose_spec ⟨_, l.property.pos⟩)) x
  obtain ⟨w, hw'⟩ := toric_adams_equiv N φ hK hφ
  obtain ⟨u, hu, hu'⟩ := toric_chart_transport N C a b t w hw'
  let r' := MvPolynomial.eval₂Hom (openScalars f C.U) (fun i : Fin (a+1) × C.V => i.2.val)
  let r := e.symm.toRingHom.comp r'
  refine ⟨_, t, r, RingHom.ker r', (Ideal.map_bot (f := _)).le.trans bot_le,
    C.pdEnvelope a, u, ?_, ?_, ?_, ?_, toric_chart_regular N C a p, hu, hu'⟩
  · ext x
    exact (map_eq_zero_iff e.symm.toRingHom e.symm.injective).symm
  · refine e.symm.surjective.comp ?_
    intro y
    obtain ⟨z, hz⟩ := C.generates y
    refine ⟨MvPolynomial.rename (fun v : C.V => (0, v)) z, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hz
  · intro x
    change e.symm (r' (MvPolynomial.C x)) = _
    apply e.symm_apply_eq.mpr
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans (RingHom.congr_fun scalars x)
  · intro i
    apply e.symm_apply_eq.mpr
    exact MvPolynomial.eval₂Hom_X' _ _ _

end

end Masullo.ADIV.PrimeComparison
