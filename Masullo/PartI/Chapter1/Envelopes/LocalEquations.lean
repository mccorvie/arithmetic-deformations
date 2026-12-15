module

public import Masullo.PartI.Chapter1.Envelopes.SpecialFibre
public import Masullo.PartI.Chapter1.Envelopes.FractionAlgebras
import Masullo.PartI.Chapter1.Envelopes.LocalEquations_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, Section 2. The finite polynomial case and strict maps of presentations.
The preceding parts give the setup, the primewise adjunctions, their tensor product
and completion, the integral special fibre, and the comparison with actual fractions. -/

public section
noncomputable section
namespace Masullo.ADII

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

section LocalEquations

open RingTheory.Sequence

private theorem regular_flat_variables {K A : Type*} [CommRing K] [CommRing A]
    {n : ℕ} (f : MvPolynomial (Fin n) K →+* A) (hf : f.Flat) :
    IsWeaklyRegular A (List.ofFn fun i => f (MvPolynomial.X i)) := by
  let := f.toAlgebra
  let : Module.Flat (MvPolynomial (Fin n) K) A := hf
  have hX := MvPolynomial.isWeaklyRegular_ofFn_aeval_X_of_monic n
    (fun _ => Polynomial.X (R := K)) (fun _ => Polynomial.monic_X)
  simpa only [Polynomial.aeval_X, List.map_ofFn, Function.comp_def, RingHom.algebraMap_toAlgebra]
    using hX.of_flat («S» := A)

private theorem relative_flat_variables {A : Type*} [CommRing A] [Algebra S A]
    {n : ℕ} (f : MvPolynomial (Fin n) S →ₐ[S] A) (hf : f.toRingHom.Flat) :
    RelativelyRegular A (List.ofFn fun i => f (MvPolynomial.X i)) := by
  refine ⟨regular_flat_variables f.toRingHom hf, fun t => ?_⟩
  let K := t.asIdeal.ResidueField
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) S K).symm
  let F := Algebra.TensorProduct.lTensor («S» := K) K f
  have hF : (F.toRingHom.comp e.toRingHom).Flat :=
    (RingHom.Flat.of_bijective e.bijective).comp (RingHom.Flat.lTensor K hf)
  have he (i : Fin n) : e (MvPolynomial.X i) = 1 ⊗ₜ[S] MvPolynomial.X i :=
    MvPolynomial.algebraTensorAlgEquiv_symm_X S K i
  have hX (i : Fin n) : (F.toRingHom.comp e.toRingHom) (MvPolynomial.X i) =
      (1 : K) ⊗ₜ[S] f (MvPolynomial.X i) := by
    change F (e _) = _
    rw [he]
    rfl
  simpa only [hX, List.map_ofFn, Function.comp_def, Algebra.TensorProduct.includeRight_apply]
    using regular_flat_variables (F.toRingHom.comp e.toRingHom) hF

private theorem small_chart {B : Type} [CommRing B] [Algebra S B] [Algebra.Smooth S B]
    (I : Ideal B) [Algebra.Smooth S (B ⧸ I)] (t : Ideal B) [t.IsPrime] (ht : I ≤ t) :
    ∃ g ∉ t, ∃ n : ℕ, ∃ x : Fin n → Localization.Away g,
      (MvPolynomial.aeval x : MvPolynomial (Fin n) S →ₐ[S] _).toRingHom.Flat ∧
      I.map (algebraMap B _) = Ideal.span (Set.range x) := by
  let z := RingEquiv.quotientBot S
  let := ((algebraMap S (B ⧸ I)).comp z.toRingHom).toAlgebra
  let : IsScalarTower S (S ⧸ (⊥ : Ideal S)) (B ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.Smooth (S ⧸ (⊥ : Ideal S)) (B ⧸ I) :=
    (RingHom.Smooth.of_bijective z.bijective).comp (RingHom.smooth_algebraMap.mpr inferInstance)
  let π := Ideal.Quotient.mkₐ S I
  have hker : RingHom.ker π.toRingHom = I := Ideal.mk_ker
  obtain ⟨g, hg, n, x, hx, hI⟩ := Crystalline.exists_localizationAway_flat_mvPolynomial_of_smooth
    (⊥ : Ideal S) π (Ideal.Quotient.mk_surjective) t (hker.le.trans ht)
  exact ⟨g, hg, n, x, hx, by simpa only [hker, Ideal.map_bot, bot_sup_eq] using hI⟩

end LocalEquations

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. A finite polynomial presentation has local
relatively regular equations on principal opens around each point of the closed
subscheme. Away from that subscheme the extended kernel is the unit ideal. -/
theorem polynomial_local_equations (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (t : PrimeSpectrum P) (ht : U.J ≤ t.asIdeal) :
    ∃ g ∉ t.asIdeal, ∃ xs : List (Localization.Away g),
      Ideal.ofList xs = U.J.map (algebraMap P (Localization.Away g)) ∧
        RelativelyRegular (Localization.Away g) xs := by
  obtain ⟨n, ⟨e⟩⟩ := poly
  let B := MvPolynomial (Fin n) S
  let π := U.ε.comp e.toAlgHom
  let I := RingHom.ker π.toRingHom
  have hπ : Function.Surjective π := U.onto.comp e.surjective
  let := U.smooth
  let : Algebra.Smooth S (B ⧸ I) :=
    Algebra.Smooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective hπ).symm
  have hI : I = U.J.comap e.toRingHom := rfl
  obtain ⟨g, hg, c, x, hx, hgen⟩ := small_chart I (t.asIdeal.comap e.toRingHom)
    (hI ▸ Ideal.comap_mono ht)
  let A := Localization.Away (e g)
  have hpow : (Submonoid.powers g).map e = Submonoid.powers (e g) := Submonoid.map_powers _ _
  let E := IsLocalization.algEquivOfAlgEquiv (Localization.Away g) A e hpow
  let F := E.toAlgHom.comp (MvPolynomial.aeval x)
  have hflat : F.toRingHom.Flat := hx.comp (RingHom.Flat.of_bijective E.bijective)
  refine ⟨e g, hg, List.ofFn (fun i => F (MvPolynomial.X i)), ?_, relative_flat_variables F hflat⟩
  have hcoef : E.toRingHom.comp (algebraMap B _) = (algebraMap P A).comp e.toRingHom :=
    RingHom.ext (IsLocalization.algEquivOfAlgEquiv_eq hpow)
  have hm := congrArg (Ideal.map E.toRingHom) hgen
  rw [Ideal.map_map, hcoef, ← Ideal.map_map, hI, Ideal.map_comap_of_surjective e.toRingHom e.surjective,
    Ideal.map_span, ← Set.range_comp] at hm
  rw [hm, Ideal.ofList]
  congr 1
  ext a
  simp [F, Function.comp_def]

section SpecialEnvelope

open Crystalline
open scoped nonZeroDivisors

private theorem dp_bot_morphism {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal B} (d : DividedPowers I) (f : A →+* B) :
    (botDPRing A).dividedPowers.IsDPMorphism d f := by
  refine ⟨(Ideal.map_bot (f := f)).le.trans bot_le, ?_⟩
  intro n x hx
  have hx' : x = 0 := Ideal.mem_bot.mp hx
  subst x
  change d.dpow n (f 0) = f ((dividedPowersBot A).dpow n 0)
  rw [map_zero]
  cases n with
  | zero => rw [d.dpow_zero I.zero_mem, (dividedPowersBot A).dpow_zero (Submodule.zero_mem _), map_one]
  | succ n => rw [d.dpow_eval_zero (Nat.succ_ne_zero n), (dividedPowersBot A).dpow_eval_zero (Nat.succ_ne_zero n), map_zero]

private theorem envelope_lift {A B : Type u} [CommRing A] [CommRing B] {i : A →+* B}
    {J : Ideal B} {hJ : (botDPRing A).ideal.map i ≤ J}
    (D : DividedPowerEnvelope (botDPRing A) i J hJ) (T : DividedPowerRing.{u})
    (f : B →+* T) (hf : J.map f ≤ T.ideal) :
    ∃ g : DividedPowers.DPMorphism D.object.dividedPowers T.dividedPowers,
      g.toRingHom.comp D.algebraMap.toRingHom = f := by
  let a := DividedPowers.DPMorphism.mk' (dp_bot_morphism T.dividedPowers (f.comp i))
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom i hJ) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom f hf, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (D.homEquiv T a).symm t
  refine ⟨g.val, ?_⟩
  have he := congrArg Subtype.val ((D.homEquiv T a).apply_symm_apply t)
  rw [D.homEquiv_apply] at he
  exact congrArg IdealPair.Hom.toRingHom he

private theorem envelope_ext_coeff {A : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {i : A →+* B} {J : Ideal B} {hJ : A.ideal.map i ≤ J} (D : DividedPowerEnvelope A i J hJ)
    (T : DividedPowerRing.{u}) (f g : DividedPowers.DPMorphism D.object.dividedPowers T.dividedPowers)
    (he : f.toRingHom.comp D.algebraMap.toRingHom = g.toRingHom.comp D.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext D T f g _ he
  apply DividedPowers.DPMorphism.ext
  funext a
  change f.toRingHom (D.structureMap.toRingHom a) = g.toRingHom (D.structureMap.toRingHom a)
  rw [← D.algebraMap_comp]
  exact DFunLike.congr_fun he (i a)

private theorem rat_target_dp {A Q : Type*} [CommRing A] [CommRing Q] [Algebra ℚ Q]
    {I : Ideal A} (δ : DividedPowers I) (d : DividedPowers (⊤ : Ideal Q)) (f : A →+* Q) :
    δ.IsDPMorphism d f := by
  refine ⟨le_top, ?_⟩
  intro n x hx
  apply (IsUnit.natCast_factorial_of_algebra ℚ n : IsUnit (n.factorial : Q)).mul_right_inj.mp
  rw [d.factorial_mul_dpow_eq_pow (Submodule.mem_top : f x ∈ (⊤ : Ideal Q)),
    ← map_natCast f, ← map_mul, δ.factorial_mul_dpow_eq_pow hx, map_pow]

private theorem flat_envelope_embedding {K B : Type u} [CommRing K] [CommRing B] {I : Ideal B}
    {i : K →+* B} {hI : (botDPRing K).ideal.map i ≤ I}
    (D : DividedPowerEnvelope (botDPRing K) i I hI) [Module.Flat ℤ D.object] :
    ∃ f : D.object →+* ℚ ⊗[ℤ] B, Function.Injective f ∧
      f.comp D.algebraMap.toRingHom = Algebra.TensorProduct.includeRight.toRingHom := by
  classical
  let Q := ℚ ⊗[ℤ] B
  let δ := DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal Q)
  let T := DividedPowerRing.of Q ⊤ δ
  let j : B →+* Q := Algebra.TensorProduct.includeRight.toRingHom
  obtain ⟨f, hf⟩ := envelope_lift D T j le_top
  refine ⟨f.toRingHom, ?_, hf⟩
  let Q' := ℚ ⊗[ℤ] D.object.carrier
  let k : D.object →+* Q' := Algebra.TensorProduct.includeRight.toRingHom
  let F := rationalMap D.algebraMap.toRingHom
  let d := DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal Q')
  let g : D.object →+* Q' := F.toRingHom.comp f.toRingHom
  have hcomm : g.comp D.algebraMap.toRingHom = k.comp D.algebraMap.toRingHom := by
    rw [show g.comp D.algebraMap.toRingHom = F.toRingHom.comp (f.toRingHom.comp D.algebraMap.toRingHom) from rfl, hf]
    ext b
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  have he := envelope_ext_coeff D (DividedPowerRing.of Q' ⊤ d)
    (.mk' (rat_target_dp _ d g)) (.mk' (rat_target_dp _ d k)) hcomm
  have hinj : Function.Injective k := Module.Flat.tensorProduct_mk_injective ℤ D.object ℚ
  intro x y h
  apply hinj
  have hgk : g = k := congrArg DividedPowers.DPMorphism.toRingHom he
  rw [← hgk]
  exact congrArg F h

private theorem special_base_smooth {A : Type*} [CommRing A] [Algebra S A]
    [Algebra.Smooth S A] : (algebraMap ℤ (A ⧸ level (algebraMap S A h) 1)).Smooth := by
  let I : Ideal S := Ideal.span {h}
  let e : S ⧸ I ≃+* ℤ :=
    (Ideal.quotEquivOfEq (show I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} by
      simp only [I, h, map_one])).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have hI : I.map (algebraMap S A) = level (algebraMap S A h) 1 := by
    simp only [level, pow_one, I, Ideal.map_span, Set.image_singleton]
  let E := Ideal.quotEquivOfEq hI
  have hs : Algebra.Smooth (S ⧸ I) (A ⧸ I.map (algebraMap S A)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have hs' := ((RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
    (RingHom.smooth_algebraMap.mpr hs)).comp (RingHom.Smooth.of_bijective (f := E.toRingHom) E.bijective)
  convert hs' using 1
  exact Subsingleton.elim _ _

private theorem flat_away_pd_element {B : DividedPowerRing.{u}} {b : B} (hb : b ∈ B.ideal) :
    (algebraMap ℤ (Localization.Away b)).Flat := by
  let L := Localization.Away b
  have hu : IsUnit (algebraMap B L b) := IsLocalization.Away.algebraMap_isUnit b
  have hn (n : ℕ) : IsUnit (n.factorial : L) := by
    have he := congrArg (algebraMap B L) (B.dividedPowers.factorial_mul_dpow_eq_pow (n := n) hb)
    rw [map_mul, map_natCast, map_pow] at he
    exact isUnit_of_mul_isUnit_left (he ▸ hu.pow n)
  have hz (z : nonZeroDivisors ℤ) : IsUnit (algebraMap ℤ L z) := by
    have h0 := nonZeroDivisors.coe_ne_zero z
    have hd := Nat.dvd_factorial (Int.natAbs_pos.mpr h0) (le_refl z.val.natAbs)
    have hunit : IsUnit (z.val.natAbs : L) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) (hn _)
    apply isUnit_of_dvd_unit (map_dvd (algebraMap ℤ L) (Int.associated_natAbs _).dvd)
    simpa only [map_natCast] using hunit
  let f : ℚ →+* L := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := algebraMap ℤ L) hz
  let := f.toAlgebra
  have hf : f.Flat := (inferInstance : Module.Flat ℚ L)
  have he : f.comp (algebraMap ℤ ℚ) = algebraMap ℤ L := Subsingleton.elim _ _
  exact he ▸ (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℤ ℚ)).comp hf

private theorem flat_envelope_local_coordinates {K : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    [Algebra K B] (e : K ≃+* ℤ) {J : Ideal B}
    {hJ : K.ideal.map (algebraMap K B) ≤ J}
    (D : DividedPowerEnvelope K (algebraMap K B) J hJ) (hc : HasLocalFlatCoordinates (A := K) J) :
    Module.Flat ℤ D.object := by
  have hcomp : D.structureMap.toRingHom.comp e.symm.toRingHom = algebraMap ℤ _ := Subsingleton.elim _ _
  apply RingHom.flat_algebraMap_iff.mp
  rw [← hcomp]
  apply (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
    RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso D.structureMap.toRingHom
    (D.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top]) ?_
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, x, hx, hgen⟩ | hmem
  · let D' := dividedPowerEnvelope K (algebraMap K (Localization.Away b))
      (J.map (algebraMap B _)) (map_algebraMap_localization_le hJ b)
    let : Algebra D.object D'.object := (envelopeMapOfAlgebra le_rfl D D').toRingHom.toAlgebra
    refine ⟨D'.object, inferInstance, inferInstance, isLocalization_away_envelopeMapOfAlgebra b rfl D D', ?_⟩
    obtain ⟨hx', hr⟩ := exists_ulift_coordinates x hx
    have hflat := flat_structureMap_of_coordinates (x ∘ ULift.down) hx' (by rwa [hr]) D'
    have he : (algebraMap D.object D'.object).comp D.structureMap.toRingHom = D'.structureMap.toRingHom :=
      RingHom.ext (envelopeAlgebraMapHom_structureMap D D' _ le_rfl)
    rwa [he]
  · have hmem' := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hmem)
    refine ⟨Localization.Away (D.algebraMap.toRingHom b), inferInstance, inferInstance, inferInstance, ?_⟩
    let L := Localization.Away (D.algebraMap.toRingHom b)
    let f := (algebraMap D.object L).comp D.structureMap.toRingHom
    have he : f.comp e.symm.toRingHom = algebraMap ℤ L := Subsingleton.elim _ _
    have he' : f = (algebraMap ℤ L).comp e.toRingHom := by
      rw [← he]
      ext a
      exact congrArg f (e.symm_apply_apply a).symm
    change f.Flat
    rw [he']
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp (flat_away_pd_element hmem')

private theorem change_trivial_base {K B : Type u} [CommRing K] [CommRing B]
    {i : K →+* B} {J : Ideal B} {hJ : (botDPRing K).ideal.map i ≤ J}
    {hJ' : (botDPRing B).ideal.map (RingHom.id B) ≤ J}
    (D : DividedPowerEnvelope (botDPRing K) i J hJ)
    (E : DividedPowerEnvelope (botDPRing B) (RingHom.id B) J hJ') :
    ∃ g : E.object →+* D.object, Function.Injective g ∧
      g.comp E.algebraMap.toRingHom = D.algebraMap.toRingHom := by
  obtain ⟨g, hg⟩ := envelope_lift E D.object D.algebraMap.toRingHom D.algebraMap.ideal_comp
  obtain ⟨f, hf⟩ := envelope_lift D E.object E.algebraMap.toRingHom E.algebraMap.ideal_comp
  have he := envelope_ext_coeff E E.object (f.comp g) (DividedPowers.DPMorphism.id _) (by
    change f.toRingHom.comp (g.toRingHom.comp E.algebraMap.toRingHom) = E.algebraMap.toRingHom
    rw [hg, hf])
  exact ⟨g.toRingHom, (show Function.LeftInverse f g from DFunLike.congr_fun
    (congrArg DividedPowers.DPMorphism.toRingHom he)).injective, hg⟩

private theorem smooth_pd_embedding {B : Type u} [CommRing B] {I : Ideal B}
    (hsB : (algebraMap ℤ B).Smooth) (hsC : (algebraMap ℤ (B ⧸ I)).Smooth)
    {hi : (botDPRing B).ideal.map (RingHom.id B) ≤ I}
    (E : DividedPowerEnvelope (botDPRing B) (RingHom.id B) I hi) :
    ∃ f : E.object →+* ℚ ⊗[ℤ] B, Function.Injective f ∧
      f.comp E.algebraMap.toRingHom = Algebra.TensorProduct.includeRight.toRingHom := by
  let K := ULift.{u} ℤ
  let e : K ≃+* ℤ := ULift.ringEquiv
  let A := botDPRing K
  let : Algebra A B := ((algebraMap ℤ B).comp e.toRingHom).toAlgebra
  have : Algebra.Smooth A B := (RingHom.Smooth.of_bijective (f := e.toRingHom) e.bijective).comp hsB
  let π := Ideal.Quotient.mkₐ A I
  have hiK : A.ideal.map (algebraMap A B) ≤ I := (Ideal.map_bot (f := algebraMap A B)).le.trans bot_le
  let z : A ⧸ A.ideal ≃+* ℤ := (RingEquiv.quotientBot K).trans e
  let : Algebra (A ⧸ A.ideal) (B ⧸ I) := ((algebraMap ℤ _).comp z.toRingHom).toAlgebra
  have : IsScalarTower A (A ⧸ A.ideal) (B ⧸ I) := IsScalarTower.of_algebraMap_eq fun a => by
    change Ideal.Quotient.mk I (algebraMap ℤ B (e a)) = algebraMap ℤ (B ⧸ I) (e a)
    simp
  have : Algebra.Smooth (A ⧸ A.ideal) (B ⧸ I) :=
    (RingHom.Smooth.of_bijective (f := z.toRingHom) z.bijective).comp hsC
  have hker : RingHom.ker π.toRingHom = I := Ideal.mk_ker
  let D := dividedPowerEnvelope A (algebraMap A B) I hiK
  have hc : HasLocalFlatCoordinates (A := A) I := hker ▸
    hasLocalFlatCoordinates_ker_of_smooth π Ideal.Quotient.mk_surjective
  have := flat_envelope_local_coordinates e D hc
  obtain ⟨f, hf, hf'⟩ := flat_envelope_embedding D
  obtain ⟨g, hg, hg'⟩ := change_trivial_base D E
  exact ⟨f.comp g, hf.comp hg, by rw [RingHom.comp_assoc, hg', hf']⟩

end SpecialEnvelope

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. For a finite polynomial presentation,
C embeds in the rationalization of P₀ by a map extending the coefficient map. -/
theorem local_integral_fiber_embedding (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∃ f : U.C →+* ℚ ⊗[ℤ] P₀, Function.Injective f ∧
      f.comp (algebraMap P U.C) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) := by
  obtain ⟨n, ⟨e⟩⟩ := poly
  let := U.smooth
  have : Algebra.Smooth S P := Algebra.Smooth.of_equiv e
  let B := trunc (CommAlgCat.of P P) 1
  let I := U.J.map (algebraMap P B)
  have hB : (algebraMap ℤ B).Smooth := special_base_smooth (A := P)
  let eR := (Ideal.quotEquivOfEq U.map_J_eq_ker_reducedEpsilon).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.quotientMap_surjective U.onto))
  have hC : (algebraMap ℤ (B ⧸ I)).Smooth := by
    convert (special_base_smooth (A := R)).comp
      (RingHom.Smooth.of_bijective (f := eR.symm.toRingHom) eR.symm.bijective) using 1
    exact Subsingleton.elim _ _
  obtain ⟨f, hinj, hf⟩ := smooth_pd_embedding hB hC U.specialEnvelope
  exact ⟨f, hinj, congrArg (fun g => g.comp (algebraMap P B)) hf⟩

section CompletionQuotients

private theorem completion_eval_ker {A : Type*} [CommRing A] (I : Ideal A)
    (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I ^ n).map (algebraMap A (AdicCompletion I A)) := by
  have hpow : (I ^ n • ⊤ : Ideal A) = I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  ext x
  rw [← Submodule.restrictScalars_mem A ((I ^ n).map _) x, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval hI]
  simp only [RingHom.mem_ker, LinearMap.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x hpow.le]
  change Ideal.quotientEquivAlgOfEq A hpow (AdicCompletion.eval I A n x) = 0 ↔ _
  exact map_eq_zero_iff _ (AlgEquiv.injective _)

private theorem completion_trunc_bijective (T : CommAlgCat.{u} P) (n : ℕ) :
    Function.Bijective (truncMap (toCompletion T) n) := by
  let t := algebraMap P T (algebraMap S P h)
  let I : Ideal T := Ideal.span {t}
  let π : completed T →+* trunc T n := (AdicCompletion.evalₐ I n).toRingHom
  have hker : RingHom.ker π =
      level (algebraMap P (completed T) (algebraMap S P h)) n := by
    change RingHom.ker (AdicCompletion.evalₐ I n).toRingHom = _
    rw [completion_eval_ker I (Submodule.fg_span_singleton t) n, Ideal.map_pow, Ideal.map_span,
      Set.image_singleton, level, AdicCompletion.algebraMap_apply]
    rfl
  let e := RingHom.quotientKerEquivOfSurjective (f := π)
    (AdicCompletion.surjective_evalₐ I n)
  let e' : trunc (completed T) n ≃+* trunc T n :=
    (Ideal.quotientEquivAlgOfEq (completed T) hker.symm).toRingEquiv.trans e
  have he (x : T) : e' (truncMap (toCompletion T) n (reduction T n x)) = reduction T n x := by
    change π (toCompletion T x) = reduction T n x
    exact AdicCompletion.evalₐ_of I n x
  have hinv : Function.LeftInverse e' (truncMap (toCompletion T) n) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact he a
  exact ⟨hinv.injective, fun x => ⟨e' x, e'.injective (hinv (e' x))⟩⟩

private theorem completion_eval_factor {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ c =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    have hpow : (I ^ m • ⊤ : Ideal A) ≤ I ^ m := by rw [smul_eq_mul, Ideal.mul_top]
    exact congrArg (Ideal.Quotient.factor hpow) (c.mk_eq_mk hmn)

end CompletionQuotients

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Completion preserves every finite
h-adic quotient in the locally regular polynomial case. -/
theorem local_completion_trunc (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (a : ℕ) :
    Function.Bijective (truncMap (toCompletion (U.toAmbient.Bf U.J)) (a+1)) := by
  -- The finite-quotient comparison only uses that the ideal is principal.
  exact (fun _ => completion_trunc_bijective (U.toAmbient.Bf U.J) (a+1)) poly

section FractionCoproduct

open CategoryTheory CategoryTheory.Limits

variable {L : Ambient P} {J : Ideal P}

private theorem fraction_coproduct_ext {A : Type*} [CommRing A]
    {f g : L.Bf J →+* A}
    (h : ∀ p (x : L.Ef J p), f (L.includeFraction J p x) = g (L.includeFraction J p x)) :
    f = g := by
  have hg (a : P) : g (algebraMap P (L.Bf J) a) = f (algebraMap P (L.Bf J) a) := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    simpa only [AlgHom.commutes] using (h p (algebraMap P (L.Ef J p) a)).symm
  let v (a : Σ p : Nat.Primes, L.Ef J p) : L.Bf J := L.includeFraction J a.1 a.2
  let C := Algebra.adjoin P (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict C
    (fun x => Algebra.subset_adjoin ⟨⟨p, x⟩, rfl⟩)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  have hk : CommAlgCat.ofHom (C.val.comp k.hom) = 𝟙 (L.Bf J) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have he := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc
      (fun p => CommAlgCat.ofHom (i p)) p)) x
    exact congrArg Subtype.val he
  apply RingHom.ext
  intro x
  have hx : (k.hom x : L.Bf J) = x := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hk) x
  rw [← hx]
  refine Algebra.adjoin_induction (p := fun y _ => f y = g y) ?_ (fun a => (hg a).symm)
    (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun a b _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) (k.hom x).property
  rintro _ ⟨⟨p, y⟩, rfl⟩
  exact h p y

private theorem fraction_coproduct_desc {A : Type*} [CommRing A] [Algebra P A]
    (F : ∀ p : Nat.Primes, L.Ef J p →ₐ[P] A) :
    ∃ g : L.Bf J →ₐ[P] A, ∀ p x, g (L.includeFraction J p x) = F p x := by
  let v (a : Σ p : Nat.Primes, L.Ef J p) : A := F a.1 a.2
  let C := Algebra.adjoin P (Set.range v)
  let e : Shrink.{u} C ≃ₐ[P] C := Shrink.algEquiv P C
  let i (p : Nat.Primes) := e.symm.toAlgHom.comp ((F p).codRestrict C
    (fun x => Algebra.subset_adjoin ⟨⟨p, x⟩, rfl⟩))
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  refine ⟨C.val.comp (e.toAlgHom.comp k.hom), fun p x => ?_⟩
  have he : k.hom (L.includeFraction J p x) = i p x :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc
      (fun p => CommAlgCat.ofHom (i p)) p)) x
  change C.val (e (k.hom (L.includeFraction J p x))) = F p x
  rw [he]
  change C.val (e (e.symm ((F p).codRestrict C _ x))) = F p x
  rw [AlgEquiv.apply_symm_apply]
  rfl

end FractionCoproduct

section RationalTruncation

private theorem adams_denominator_sub_prime (L : Ambient P) (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) - (p.val : P) ∈
      Ideal.span {algebraMap S P h} := by
  let I : Ideal P := Ideal.span {algebraMap S P h}
  let π := Ideal.Quotient.mk I
  let q := algebraMap S P Polynomial.X
  let φ := L.special.adamsRingHom p.property.ne_zero
  let φj : ℕ → P →+* P := Nat.rec (RingHom.id P) (fun _ f => f.comp φ)
  have hq : π q = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one π, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [I, q, h, map_sub, map_one] using
        Ideal.mem_span_singleton_self (algebraMap S P h))
  have hφ (x : P) : φ x = L.lambda.adams p.val x :=
    congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x
  have hφq : φ q = q ^ p.val := (hφ q).trans (L.adams_q _ p.property.ne_zero)
  have horbit (i : ℕ) : π (φj i q) = 1 := by
    induction i with
    | zero => exact hq
    | succ i ih =>
      change π (φj i (φ q)) = 1
      rw [hφq, map_pow, map_pow, ih, one_pow]
  have hit (i : ℕ) (x : P) : φj i x = (L.lambda.adams p.val)^[i] x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change φj i (φ x) = _
      rw [ih, hφ, Function.iterate_succ_apply]
  rw [← hit, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  let g := (π.comp (φj j)).comp (algebraMap S P)
  have hX : g Polynomial.X = 1 := horbit j
  change g (qInt p.val) = π (p.val : P)
  simp only [qInt_eq_sum, map_sum, map_pow, hX, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_one, map_natCast]

private theorem rational_denoms_are_units {A : Type*} [CommRing A] [Algebra ℚ A]
    (L : Ambient P) (p : Nat.Primes) (f : P →+* A) (hf : IsNilpotent (f (algebraMap S P h))) :
    ∀ x : L.denoms p, IsUnit (f x) := by
  have hZ (z : ℤ) (hz : z ≠ 0) : IsUnit (f (z : P)) := by
    have hzQ : IsUnit (z : ℚ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hz)
    simpa only [map_intCast] using hzQ.map (algebraMap ℚ A)
  have hN (x : P) (hx : x ∈ L.denoms p) : IsUnit (f x) := by
    have hle : L.denoms p ≤ (IsUnit.submonoid A).comap f.toMonoidHom := by
      rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
      constructor
      · rintro _ ⟨z, hz, rfl⟩
        exact hZ z (nonZeroDivisors.ne_zero hz)
      · rintro _ ⟨j, rfl⟩
        let d := (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (adams_denominator_sub_prime L p j)
        have hd : f d = f (p.val : P) + f (algebraMap S P h) * f b := by
          rw [← map_mul, ← hb, ← map_add]
          congr 1
          rw [add_comm (p.val : P), sub_add_cancel]
        change IsUnit (f d)
        rw [hd]
        have hu : IsUnit (f (p.val : P)) := by
          simpa only [Int.cast_natCast] using hZ (p.val : ℤ) (Int.natCast_ne_zero.mpr p.property.ne_zero)
        exact ((Commute.all _ _).isNilpotent_mul_right hf).isUnit_add_left_of_commute hu (Commute.all _ _)
    exact hle hx
  exact fun x => hN x x.property

private theorem fraction_hom_ext_of_units {A : Type*} [CommRing A]
    {L : Ambient P} {J : Ideal P} {p : Nat.Primes} {f g : L.Ef J p →+* A}
    (M : Submonoid P)
    (hclear : ∀ x : L.Ef J p, ∃ (a : P) (b : M),
      x * algebraMap P (L.Ef J p) b = algebraMap P (L.Ef J p) a)
    (h : ∀ a : P, f (algebraMap P _ a) = g (algebraMap P _ a))
    (hu : ∀ b : M, IsUnit (f (algebraMap P _ b))) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨a, b, hx⟩ := hclear x
  apply (hu b).mul_left_inj.mp
  rw [← map_mul, hx, h a, h b, ← map_mul, hx]

private theorem exists_fraction_trunc_lift {A : Type*} [CommRing A] [Algebra ℚ A]
    (L : Ambient P) (J : Ideal P) (n : ℕ) (c : P →+* A) (hc : c (algebraMap S P h) ^ n = 0) :
    ∃ g : trunc (L.Bf J) n →+* A,
      ∀ x : P, g (reduction (L.Bf J) n (algebraMap P (L.Bf J) x)) = c x := by
  let : Algebra P A := c.toAlgebra
  let G (p : Nat.Primes) : L.Ef J p →ₐ[P] A := {
    (IsLocalization.lift (M := L.denoms p) (g := c)
      (rational_denoms_are_units L p c ⟨n, hc⟩)).comp (L.Ef J p).val.toRingHom with
    commutes' x := IsLocalization.lift_eq (M := L.denoms p) _ x }
  obtain ⟨g, _⟩ := fraction_coproduct_desc G
  refine ⟨Ideal.Quotient.lift _ g.toRingHom ?_, g.commutes⟩
  intro x hx
  rw [level, Ideal.span_singleton_pow] at hx
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
  change g (_ * _) = 0
  rw [map_mul, map_pow, g.commutes]
  change c (algebraMap S P h) ^ n * g b = 0
  rw [hc, zero_mul]

private theorem rationalMap_tmul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (r : ℚ) (x : A) : rationalMap f (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] f x :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem rational_trunc_fraction (L : Ambient P) (J : Ideal P) (n : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := L.Bf J) (Algebra.ofId _ _) n).toRingHom) := by
  let B := L.Bf J
  let P₀ := trunc (CommAlgCat.of P P) n
  let B₀ := trunc B n
  let A := ℚ ⊗[ℤ] P₀
  let D := ℚ ⊗[ℤ] B₀
  let c : P →+* A := Algebra.TensorProduct.includeRight.toRingHom.comp (reduction (CommAlgCat.of P P) n)
  let i₀ := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) n
  let i : A →ₐ[ℚ] D := rationalMap i₀.toRingHom
  have hi (x : P) : i (c x) = (1 : ℚ) ⊗ₜ[ℤ] reduction B n (algebraMap P B x) :=
    rationalMap_tmul _ _ _
  have hc : c (algebraMap S P h) ^ n = 0 := by
    rw [← map_pow]
    change (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (level (algebraMap S P h) n) ((algebraMap S P h) ^ n) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr, TensorProduct.tmul_zero]
    rw [level, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨g₀, hg₀⟩ := exists_fraction_trunc_lift L J n c hc
  let g := g₀.comp (reduction B n)
  let k : D →ₐ[ℚ] A := g₀.toIntAlgHom.liftEquiv ℤ ℚ B₀ A
  have hk (x : B) : k ((1 : ℚ) ⊗ₜ[ℤ] reduction B n x) = g x := by
    exact (AlgHom.liftEquiv_tmul g₀.toIntAlgHom (1 : ℚ) (reduction B n x)).trans (one_smul ℚ (g x))
  have hleft : k.comp i = AlgHom.id ℚ A := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change k (i (c a)) = c a
    rw [hi, hk]
    exact hg₀ a
  let d : B →+* D := Algebra.TensorProduct.includeRight.toRingHom.comp (reduction B n)
  have hrightB : i.toRingHom.comp g = d := by
    apply fraction_coproduct_ext
    intro p x
    let F := (i.toRingHom.comp g).comp (L.includeFraction J p).toRingHom
    let H := d.comp (L.includeFraction J p).toRingHom
    have he : F = H := fraction_hom_ext_of_units (L.denoms p)
      (fun y => by
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (L.denoms p) y.val
        exact ⟨a, b, Subtype.ext hab⟩)
      (fun a => by
        change i (g (L.includeFraction J p (algebraMap P _ a))) =
          d (L.includeFraction J p (algebraMap P _ a))
        rw [AlgHom.commutes]
        exact (congrArg i (hg₀ a)).trans (hi a))
      (fun b => by
        change IsUnit (i (g₀ (reduction B n (L.includeFraction J p (algebraMap P _ b)))))
        rw [AlgHom.commutes, hg₀]
        exact (rational_denoms_are_units L p c ⟨n, hc⟩ b).map i)
    exact RingHom.congr_fun he x
  have hright : i.comp k = AlgHom.id ℚ D := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change i (k ((1 : ℚ) ⊗ₜ[ℤ] reduction B n b)) = d b
    rw [hk]
    exact RingHom.congr_fun hrightB b
  have hl : Function.LeftInverse k i := DFunLike.congr_fun hleft
  have hr : Function.RightInverse k i := DFunLike.congr_fun hright
  exact ⟨hl.injective, hr.surjective⟩

end RationalTruncation

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Rational finite-precision comparison for
a polynomial presentation with locally relatively regular kernel. -/
theorem local_rational_trunc (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (a : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := completed (U.toAmbient.Bf U.J)) (Algebra.ofId _ _) (a+1)).toRingHom) := by
  let B := U.toAmbient.Bf U.J
  let n := a + 1
  let f := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) n
  let g := truncMap (toCompletion B) n
  let k := truncMap (T := CommAlgCat.of P P) (T' := completed B) (Algebra.ofId _ _) n
  let e := AlgEquiv.ofBijective g (local_completion_trunc U poly a)
  have hgf : g.toRingHom.comp f.toRingHom = k.toRingHom := by
    ext x : 1
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (toCompletion B).commutes p |> congrArg (reduction (completed B) n)
  have hrat : (rationalMap g.toRingHom).comp (rationalMap f.toRingHom) = rationalMap k.toRingHom := by
    apply Algebra.TensorProduct.ext'
    intro r x
    simp only [AlgHom.comp_apply, rationalMap_tmul]
    exact congrArg (fun y => r ⊗ₜ[ℤ] y) (RingHom.congr_fun hgf x)
  let eQ := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℤ] ℚ) e.toRingEquiv.toIntAlgEquiv
  change Function.Bijective (rationalMap k.toRingHom)
  rw [← hrat]
  exact eQ.bijective.comp (rational_trunc_fraction U.toAmbient U.J n)

section FractionRegularity

-- The generators and their delta iterates require only the prime of the factor
-- and the Frobenius orbit of its q-integer as denominators.
private def deltaDenoms (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  Submonoid.powers (p.val : P) ⊔ Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

private theorem nat_prime_mem_denoms (L : Ambient P) (p : Nat.Primes) :
    (p.val : P) ∈ L.denoms p := by
  apply (le_sup_left : _ ≤ L.denoms p)
  exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
    Int.cast_natCast _⟩

private theorem delta_denoms_le (L : Ambient P) (p : Nat.Primes) :
    deltaDenoms L p ≤ L.denoms p :=
  sup_le (Submonoid.powers_le.mpr (nat_prime_mem_denoms L p)) le_sup_right

private theorem delta_denoms_stable (L : Ambient P) (p : Nat.Primes) :
    deltaDenoms L p ≤ (deltaDenoms L p).comap (L.special.adamsRingHom p.property.ne_zero) := by
  rw [deltaDenoms, sup_le_iff, Submonoid.powers_le, Submonoid.closure_le]
  constructor
  · change (L.special.adamsRingHom p.property.ne_zero) (p.val : P) ∈ deltaDenoms L p
    rw [map_natCast]
    exact (le_sup_left : Submonoid.powers _ ≤ deltaDenoms L p) (Submonoid.mem_powers _)
  · rintro _ ⟨j, rfl⟩
    apply (le_sup_right : Submonoid.closure _ ≤ deltaDenoms L p)
    apply Submonoid.subset_closure
    refine ⟨j+1, ?_⟩
    exact (Function.iterate_succ_apply' (L.lambda.adams p.val) j _).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).symm

private theorem localization_frobenius_coeff (L : Ambient P) (p : Nat.Primes) (x : P) :
    L.localizationFrobenius p (algebraMap P (Localization (L.denoms p)) x) =
      algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val x) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  rw [Ambient.localizationFrobenius]
  refine (IsLocalization.map_eq (M := L.denoms p) (T := L.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L.denoms p))
    (g := DeltaRing.frobenius p.val P) (fun {s} hs => L.denoms_stable p s hs) x).trans ?_
  simp only [DeltaRing.frobenius_ofFrobeniusLift,
    L.special.coe_adamsRingHom]

private def deltaDenomsMap (L : Ambient P) (p : Nat.Primes) :
    Localization (deltaDenoms L p) →ₐ[P] Localization (L.denoms p) :=
  let hM : deltaDenoms L p ≤ (L.denoms p).comap (RingHom.id P) := delta_denoms_le L p
  { IsLocalization.map _ (RingHom.id P) hM with
    commutes' a := IsLocalization.map_eq (M := deltaDenoms L p) (T := L.denoms p) hM a }

private theorem delta_denoms_frobenius (L : Ambient P) (p : Nat.Primes) :
    let A := Localization (deltaDenoms L p)
    let φ := L.special.adamsRingHom p.property.ne_zero
    (deltaDenomsMap L p).toRingHom.comp (IsLocalization.map A φ (delta_denoms_stable L p)) =
      (L.localizationFrobenius p).comp (deltaDenomsMap L p).toRingHom := by
  dsimp only
  let M := deltaDenoms L p
  let A := Localization M
  let i := deltaDenomsMap L p
  let φ := L.special.adamsRingHom p.property.ne_zero
  let φA : A →+* A := IsLocalization.map A φ (delta_denoms_stable L p)
  apply IsLocalization.ringHom_ext M
  apply RingHom.ext
  intro a
  change i (φA (algebraMap P A a)) = L.localizationFrobenius p (i (algebraMap P A a))
  have ha : φA (algebraMap P A a) = algebraMap P A (φ a) :=
    IsLocalization.map_eq (M := M) (T := M) (delta_denoms_stable L p) a
  rw [ha, i.commutes, i.commutes, localization_frobenius_coeff]
  exact congrArg (algebraMap P (Localization (L.denoms p)))
    (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a)

private theorem fraction_le_delta_denoms (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    L.Ef J p ≤ (deltaDenomsMap L p).range := by
  let M := deltaDenoms L p
  let A := Localization M
  let F := Localization (L.denoms p)
  let hM : M ≤ (L.denoms p).comap (RingHom.id P) := delta_denoms_le L p
  let i := deltaDenomsMap L p
  let φ := L.special.adamsRingHom p.property.ne_zero
  let φA : A →+* A := IsLocalization.map A φ (delta_denoms_stable L p)
  let : Fact p.val.Prime := ⟨p.property⟩
  let δF := L.localizationDelta p
  have hfrob : i.toRingHom.comp φA = (L.localizationFrobenius p).comp i.toRingHom :=
    delta_denoms_frobenius L p
  have hu : IsUnit (p.val : A) := by
    simpa only [map_natCast] using IsLocalization.map_units A
      (⟨(p.val : P), (le_sup_left : Submonoid.powers _ ≤ M) (Submonoid.mem_powers _)⟩ : M)
  have huF : IsUnit (p.val : F) := by
    simpa only [map_natCast] using hu.map i
  have hδ (a : A) : δF.delta (i a) ∈ i.range := by
    let b : A := ↑hu.unit⁻¹ * (φA a - a ^ p.val)
    refine ⟨b, huF.mul_right_injective ?_⟩
    have hb : (p.val : A) * b = φA a - a ^ p.val := by
      rw [show (p.val : A) = ↑hu.unit from hu.unit_spec.symm, ← mul_assoc,
        Units.mul_inv, one_mul]
    have hc := congrArg i hb
    simp only [map_mul, map_natCast, map_sub, map_pow] at hc
    change (p.val : F) * i b = (p.val : F) * δF.delta (i a)
    have hf : L.localizationFrobenius p = @DeltaRing.frobenius _ _ _ _ δF := by
      change L.localizationFrobenius p = @DeltaRing.frobenius _ _ _ _ (L.localizationDelta p)
      simp only [Ambient.localizationDelta, DeltaRing.frobenius_ofFrobeniusLift]
    rw [hc, ← @DeltaRing.frobenius_sub_pow _ _ _ _ δF, ← hf]
    exact congrArg (fun z : F => z - i a ^ p.val) (RingHom.congr_fun hfrob a)
  have hs (a : P) : L.fraction p a ∈ i.range := by
    let b : M := ⟨algebraMap S P (qInt p.val),
      (le_sup_right : Submonoid.closure _ ≤ M) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    refine ⟨IsLocalization.mk' A (L.lambda.adams p.val a) b, ?_⟩
    exact (IsLocalization.map_mk' (M := M) (T := L.denoms p) hM _ b).trans
      (Localization.mk_eq_mk'_apply _ _).symm
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, _, n, rfl⟩
  change (δF.delta)^[n] (L.fraction p a) ∈ i.range
  induction n with
  | zero => exact hs a
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨y, hy⟩ := ih
    rw [← hy]
    exact hδ y

private theorem fraction_clears_delta_denoms (L : Ambient P) (J : Ideal P)
    (p : Nat.Primes) (x : L.Ef J p) :
    ∃ (a : P) (b : deltaDenoms L p),
      x * algebraMap P (L.Ef J p) b = algebraMap P (L.Ef J p) a := by
  let i := deltaDenomsMap L p
  have hx : x.val ∈ i.range := fraction_le_delta_denoms L J p x.property
  obtain ⟨y, hy⟩ := hx
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (deltaDenoms L p) y
  refine ⟨a, b, Subtype.ext ?_⟩
  have hc := congrArg i hab
  change x.val * algebraMap P (Localization (L.denoms p)) b = algebraMap P (Localization (L.denoms p)) a
  have hy' : i y = x.val := hy
  simpa only [map_mul, i.commutes, hy'] using hc

private theorem fraction_from_delta_denoms {A : Type*} [CommRing A] [Algebra P A]
    (L : Ambient P) (J : Ideal P) (p : Nat.Primes)
    (hinj : Function.Injective (algebraMap P (Localization (L.denoms p))))
    (hu : ∀ b : deltaDenoms L p, IsUnit (algebraMap P A b)) :
    Nonempty (L.Ef J p →ₐ[P] A) := by
  let i := deltaDenomsMap L p
  have hi : Function.Injective i := (IsLocalization.injective_iff_map_algebraMap_eq (deltaDenoms L p)
    i.toRingHom).mpr (fun x y => by
      change _ ↔ i (algebraMap P _ x) = i (algebraMap P _ y)
      rw [i.commutes, i.commutes, hinj.eq_iff]
      exact ⟨fun e => hinj (by rw [← i.commutes, ← i.commutes, e]), congrArg (algebraMap P _)⟩)
  let F : Localization (deltaDenoms L p) →ₐ[P] A :=
    { IsLocalization.lift (M := deltaDenoms L p) hu with
      commutes' a := IsLocalization.lift_eq (M := deltaDenoms L p) hu a }
  exact ⟨F.comp ((AlgEquiv.ofInjective i hi).symm.toAlgHom.comp
    (Subalgebra.inclusion (fraction_le_delta_denoms L J p)))⟩

private theorem poles_avoid_prime (L : Ambient P) (p : Nat.Primes) (m : Ideal P) [m.IsPrime]
    (hh : algebraMap S P h ∈ m) (hp : (p.val : P) ∉ m) : deltaDenoms L p ≤ m.primeCompl := by
  rw [deltaDenoms, sup_le_iff, Submonoid.powers_le, Submonoid.closure_le]
  refine ⟨hp, ?_⟩
  rintro _ ⟨j, rfl⟩
  intro hm
  apply hp
  have hle : Ideal.span {algebraMap S P h} ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh)
  have hm' := hle (adams_denominator_sub_prime L p j)
  have he := m.sub_mem hm hm'
  rwa [sub_sub_cancel] at he

private theorem choose_exceptional_prime (m : Ideal P) [m.IsPrime] :
    ∃ p : Nat.Primes, ∀ l : Nat.Primes, l ≠ p → (l.val : P) ∉ m := by
  by_cases ex : ∃ p : Nat.Primes, (p.val : P) ∈ m
  · obtain ⟨p, hp⟩ := ex
    refine ⟨p, fun l hl hm => ?_⟩
    have hcop : Nat.Coprime p.val l.val :=
      (Nat.coprime_primes p.property l.property).mpr (fun e => hl (Subtype.ext e.symm))
    have h1 : (p.val : P ⧸ m) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk m)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have h2 : (l.val : P ⧸ m) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk m)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    exact (ne_zero_or_ne_zero_of_nat_coprime (A := P ⧸ m) hcop).elim (fun e => e h1) (fun e => e h2)
  · exact ⟨⟨2, Nat.prime_two⟩, fun l _ hl => ex ⟨l, hl⟩⟩

private theorem regular_in_localization {A : Type*} [CommRing A] (M : Submonoid A) {t : A}
    (ht : IsRegular t) : IsRegular (algebraMap A (Localization M) t) := by
  let : Module.Flat A (Localization M) := IsLocalization.flat _ M
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := Localization M) ht
  exact isLeftRegular_iff_isRegular.mp (by simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using hr)

private theorem fraction_local_retract (L : Ambient P) (J : Ideal P) (N : Submonoid P)
    (p : Nat.Primes) (hN : ∀ l : Nat.Primes, l ≠ p → deltaDenoms L l ≤ N)
    (hinj : ∀ l, Function.Injective (algebraMap P (Localization (L.denoms l)))) :
    let B := L.Bf J
    let E := L.Ef J p
    let B' := Localization (N.map (algebraMap P B).toMonoidHom)
    let E' := Localization (N.map (algebraMap P E).toMonoidHom)
    ∃ g : B' →ₐ[P] E', Function.Injective g := by
  dsimp only
  let B := L.Bf J
  let E := L.Ef J p
  let NB := N.map (algebraMap P B).toMonoidHom
  let NE := N.map (algebraMap P E).toMonoidHom
  let B' := Localization NB
  let E' := Localization NE
  let i := L.includeFraction J p
  have hi : NE ≤ NB.comap i.toRingHom := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by exact (i.commutes a).symm⟩
  let k : E' →+* B' := IsLocalization.map B' i.toRingHom hi
  have hk (a : E) : k (algebraMap E E' a) = algebraMap B B' (i a) :=
    IsLocalization.map_eq (M := NE) (T := NB) hi a
  have hunit {A : Type u} [CommRing A] [Algebra P A] (b : N) :
      IsUnit (algebraMap P (Localization (N.map (algebraMap P A).toMonoidHom)) b) :=
    IsLocalization.map_units _ (⟨algebraMap P A b, ⟨b, b.property, rfl⟩⟩ :
      N.map (algebraMap P A).toMonoidHom)
  have hex (l : Nat.Primes) : ∃ F : L.Ef J l →ₐ[P] E', ∀ x,
      k (F x) = algebraMap B B' (L.includeFraction J l x) := by
    by_cases he : l = p
    · subst l
      exact ⟨IsScalarTower.toAlgHom P E E', hk⟩
    · obtain ⟨F⟩ := fraction_from_delta_denoms L J l (hinj l) (fun b =>
        hunit (A := E) (⟨b, hN l he b.property⟩ : N))
      let j := L.includeFraction J l
      have hc (a : P) : k (F (algebraMap P (L.Ef J l) a)) =
          algebraMap B B' (j (algebraMap P (L.Ef J l) a)) := by
        rw [F.commutes, j.commutes, IsScalarTower.algebraMap_apply P E E', hk, i.commutes]
      have hf : k.comp F.toRingHom = (algebraMap B B').comp j.toRingHom :=
        fraction_hom_ext_of_units (deltaDenoms L l) (fraction_clears_delta_denoms L J l)
          hc (fun b => by
            change IsUnit (k (F (algebraMap P (L.Ef J l) b)))
            rw [hc, j.commutes, ← IsScalarTower.algebraMap_apply P B B']
            exact hunit (A := B) (⟨b, hN l he b.property⟩ : N))
      exact ⟨F, RingHom.congr_fun hf⟩
  choose F hF using hex
  obtain ⟨G, hG⟩ := fraction_coproduct_desc F
  have hGB (b : NB) : IsUnit (G b) := by
    obtain ⟨a, ha, he⟩ := b.property
    change algebraMap P B a = b.val at he
    rw [← he, G.commutes]
    exact hunit (A := E) (⟨a, ha⟩ : N)
  let g : B' →ₐ[P] E' :=
    { IsLocalization.lift (M := NB) hGB with
      commutes' a := (IsLocalization.lift_eq (M := NB) hGB (algebraMap P B a)).trans (G.commutes a) }
  have hkg : k.comp g.toRingHom = RingHom.id B' := by
    apply IsLocalization.ringHom_ext NB
    apply fraction_coproduct_ext
    intro l x
    change k (g (algebraMap B B' (L.includeFraction J l x))) =
      algebraMap B B' (L.includeFraction J l x)
    have hg (a : B) : g (algebraMap B B' a) = G a := IsLocalization.lift_eq (M := NB) hGB a
    rw [hg, hG, hF]
  have hleft : Function.LeftInverse k g := RingHom.congr_fun hkg
  exact ⟨g, hleft.injective⟩


private theorem polynomial_denoms_regular (L : Ambient P)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    ∀ l, Function.Injective (algebraMap P (Localization (L.denoms l))) := by
  obtain ⟨n, ⟨e⟩⟩ := poly
  let : IsDomain P := e.symm.toRingEquiv.toMulEquiv.isDomain _
  let e₀ := (MvPolynomial.aeval (fun _ : Fin n => (0 : S))).comp e.symm.toAlgHom
  let f : P →+* ℤ := (Polynomial.evalRingHom (1 : ℤ)).comp e₀.toRingHom
  have hfh : f (algebraMap S P h) = 0 := by
    change Polynomial.evalRingHom (1 : ℤ) (e₀ (algebraMap S P h)) = 0
    rw [e₀.commutes, Algebra.algebraMap_self_apply]
    simp only [h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, sub_self]
  intro l
  apply IsLocalization.injective (M := L.denoms l)
  have hle : L.denoms l ≤ nonZeroDivisors P := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      apply mem_nonZeroDivisors_of_ne_zero
      intro he
      change (z : P) = 0 at he
      have hzero := congrArg f he
      rw [map_intCast, map_zero, Int.cast_id] at hzero
      exact nonZeroDivisors.ne_zero hz hzero
    · rintro _ ⟨j, rfl⟩
      apply mem_nonZeroDivisors_of_ne_zero
      intro he
      have hspan : Ideal.span {algebraMap S P h} ≤ RingHom.ker f :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfh)
      have hm := hspan (adams_denominator_sub_prime L l j)
      change f (_ - (l.val : P)) = 0 at hm
      change (L.lambda.adams l.val)^[j] (algebraMap S P (qInt l.val)) = 0 at he
      rw [he, zero_sub, map_neg, map_natCast, neg_eq_zero] at hm
      exact (Nat.cast_ne_zero.mpr l.property.ne_zero) hm
  exact hle

private theorem h_regular_at_coeff_prime (L : Ambient P) (J : Ideal P)
    (m : Ideal P) [m.IsPrime]
    (hinj : ∀ l, Function.Injective (algebraMap P (Localization (L.denoms l)))) :
    let B := L.Bf J
    let B' := Localization (m.primeCompl.map (algebraMap P B).toMonoidHom)
    IsLeftRegular (algebraMap P B' (algebraMap S P h)) := by
  dsimp only
  let t := algebraMap S P h
  let B := L.Bf J
  let B' := Localization (m.primeCompl.map (algebraMap P B).toMonoidHom)
  by_cases ht : t ∈ m
  · -- Every other factor contributes only coefficients after this localization.
    obtain ⟨p, hp⟩ := choose_exceptional_prime m
    obtain ⟨g, hg⟩ := fraction_local_retract L J m.primeCompl p
      (fun l hl => poles_avoid_prime L l m ht (hp l hl)) hinj
    let : Module.Flat S P := L.flat
    have hh : IsRegular h := IsRegular.of_ne_zero (by
      simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
    have ht' : IsRegular t := isLeftRegular_iff_isRegular.mp (by
      simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using
        Module.Flat.isSMulRegular_of_isRegular (M := P) hh)
    let E := L.Ef J p
    let NE := m.primeCompl.map (algebraMap P E).toMonoidHom
    have hrE : IsRegular (algebraMap P E t) := isLeftRegular_iff_isRegular.mp (by
      intro x y hxy
      exact Subtype.ext ((regular_in_localization (L.denoms p) ht').left (congrArg Subtype.val hxy)))
    have hr := regular_in_localization NE hrE
    intro x y hxy
    apply hg
    apply hr.left
    change algebraMap E (Localization NE) (algebraMap P E t) * g x =
      algebraMap E (Localization NE) (algebraMap P E t) * g y
    rw [← IsScalarTower.algebraMap_apply P E (Localization NE), ← g.commutes t]
    rw [← map_mul, ← map_mul]
    exact congrArg g hxy
  · have hu : IsUnit (algebraMap P B' t) := IsLocalization.map_units B'
      (⟨algebraMap P B t, ⟨t, ht, rfl⟩⟩ :
        m.primeCompl.map (algebraMap P B).toMonoidHom)
    exact hu.isRegular.left

end FractionRegularity

section PrimeFractionFiber

-- At p, every other prime factor is generated by coefficients once h is zero.

private theorem prime_denoms_units {A T : Type*} [CommRing A] [CommRing T]
    (p : Nat.Primes) (f : A →+* T) (hu : ∀ z : ℤ, (z : ZMod p.val) ≠ 0 → IsUnit (z : T)) :
    ∀ s : primeDenoms p A, IsUnit (f s) := by
  rintro ⟨_, z, hz, rfl⟩
  change IsUnit (f (z : A))
  rw [map_intCast]
  exact hu z hz

private theorem prime_fiber_other_unit {A : Type*} [CommRing A] (p l : Nat.Primes) (hne : l ≠ p) :
    IsUnit (l.val : Localization (primeDenoms p A)) := by
  have hl : (l.val : A) ∈ primeDenoms p A := by
    refine ⟨(l.val : ℤ), ?_, Int.cast_natCast _⟩
    change ((l.val : ℤ) : ZMod p.val) ≠ 0
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff l.val p.val).mp (by simpa only [Int.cast_natCast] using hz)
    exact hne (Subtype.ext ((l.property.dvd_iff_eq p.property.ne_one).mp hd))
  simpa only [map_natCast] using IsLocalization.map_units (Localization (primeDenoms p A))
    (⟨_, hl⟩ : primeDenoms p A)

private theorem delta_denoms_units_mod_h {A : Type*} [CommRing A] [Algebra P A]
    (L : Ambient P) (p : Nat.Primes) (hh : algebraMap P A (algebraMap S P h) = 0)
    (hp : IsUnit (p.val : A)) : ∀ b : deltaDenoms L p, IsUnit (algebraMap P A b) := by
  have he : deltaDenoms L p ≤ (IsUnit.submonoid A).comap (algebraMap P A) := by
    rw [deltaDenoms, sup_le_iff, Submonoid.powers_le, Submonoid.closure_le]
    refine ⟨by simpa only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, map_natCast] using hp, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (adams_denominator_sub_prime L p j)
    have hz := congrArg (algebraMap P A) ha
    rw [map_sub, map_mul, hh, zero_mul, sub_eq_zero, map_natCast] at hz
    change IsUnit (algebraMap P A _)
    rwa [hz]
  exact fun b => he b.property

private theorem coeff_h_trunc (T : CommAlgCat.{u} P) :
    algebraMap P (trunc T 1) (algebraMap S P h) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [level, pow_one]
    exact Ideal.mem_span_singleton_self _)

private theorem fraction_fiber_desc {A : Type u} [CommRing A] [Algebra P A] (L : Ambient P)
    (J : Ideal P) (p : Nat.Primes) (hh : algebraMap P A (algebraMap S P h) = 0)
    (hunit : ∀ l : Nat.Primes, l ≠ p → IsUnit (l.val : A))
    (hinj : ∀ l, Function.Injective (algebraMap P (Localization (L.denoms l))))
    (f : L.Ef J p →ₐ[P] A) :
    ∃ g : trunc (L.Bf J) 1 →+* A, ∀ x : L.Ef J p,
      g (reduction _ 1 (L.includeFraction J p x)) = f x := by
  classical
  let F (l : Nat.Primes) : L.Ef J l →ₐ[P] A := if hl : l = p then hl ▸ f else
    (fraction_from_delta_denoms L J l (hinj l)
      (delta_denoms_units_mod_h L l hh (hunit l hl))).some
  obtain ⟨g, hg⟩ := fraction_coproduct_desc F
  refine ⟨Ideal.Quotient.lift _ g.toRingHom ?_, fun x => (hg p x).trans ?_⟩
  · rw [level, pow_one]
    change Ideal.span {_} ≤ RingHom.ker g.toRingHom
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr ((g.commutes _).trans hh)
  · simp [F]

private theorem prime_fraction_inclusion_bijective (L : Ambient P) (J : Ideal P)
    (p : Nat.Primes) (hinj : ∀ l, Function.Injective (algebraMap P (Localization (L.denoms l)))) :
    let i := truncMap (T := CommAlgCat.of P (L.Ef J p)) (T' := L.Bf J) (L.includeFraction J p) 1
    Function.Bijective (atPrimeMap p i.toRingHom) := by
  let E := CommAlgCat.of P (L.Ef J p)
  let B := L.Bf J
  let T := trunc E 1
  let V := trunc B 1
  let T' := Localization (primeDenoms p T)
  let V' := Localization (primeDenoms p V)
  let i := truncMap (T := CommAlgCat.of P (L.Ef J p)) (T' := L.Bf J) (L.includeFraction J p) 1
  let k := atPrimeMap p i.toRingHom
  have hk (x : T) : k (algebraMap T T' x) = algebraMap V V' (i x) := IsLocalization.map_eq _ x
  let f : L.Ef J p →ₐ[P] T' := { (algebraMap T T').comp (reduction E 1) with commutes' _ := rfl }
  have hT : algebraMap P T' (algebraMap S P h) = 0 := by
    rw [IsScalarTower.algebraMap_apply P T T', coeff_h_trunc, map_zero]
  obtain ⟨g, hg⟩ := fraction_fiber_desc L J p hT (fun l hl => prime_fiber_other_unit p l hl) hinj f
  have hu := prime_denoms_units p g (fun z hz => by
    have hm : (z : T) ∈ primeDenoms p T := ⟨z, hz, rfl⟩
    simpa only [map_intCast] using IsLocalization.map_units T' (⟨_, hm⟩ : primeDenoms p T))
  let G : V' →+* T' := IsLocalization.lift (M := primeDenoms p V) hu
  have hG (x : V) : G (algebraMap V V' x) = g x := IsLocalization.lift_eq _ _
  have hleft : G.comp k = RingHom.id T' := by
    apply IsLocalization.ringHom_ext (primeDenoms p T)
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (algebraMap P E (algebraMap S P h)) 1) x
    change G (k (algebraMap T T' (reduction E 1 a))) = _
    rw [hk, hG]
    exact hg a
  have hright : k.comp G = RingHom.id V' := by
    apply IsLocalization.ringHom_ext (primeDenoms p V)
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (algebraMap P B (algebraMap S P h)) 1) x
    change k (G (algebraMap V V' (reduction B 1 a))) = algebraMap V V' (reduction B 1 a)
    rw [hG]
    let F := (k.comp g).comp (reduction B 1)
    let H := (algebraMap V V').comp (reduction B 1)
    suffices F = H from RingHom.congr_fun this a
    apply fraction_coproduct_ext
    intro l x
    have hep (z : L.Ef J p) : F (L.includeFraction J p z) = H (L.includeFraction J p z) :=
      (congrArg k (hg z)).trans (hk (reduction E 1 z))
    by_cases hl : l = p
    · subst l
      exact hep x
    have hcoef (z : P) : F (algebraMap P B z) = H (algebraMap P B z) := by
      simpa only [AlgHom.commutes] using hep (algebraMap P (L.Ef J p) z)
    have hun := delta_denoms_units_mod_h (A := V') L l (by
      rw [IsScalarTower.algebraMap_apply P V V', coeff_h_trunc, map_zero])
      (prime_fiber_other_unit (A := V) p l hl)
    apply RingHom.congr_fun (f := F.comp (L.includeFraction J l).toRingHom)
      (g := H.comp (L.includeFraction J l).toRingHom) _ x
    apply fraction_hom_ext_of_units (deltaDenoms L l) (fraction_clears_delta_denoms L J l)
    · intro z
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] using hcoef z
    · intro z
      change IsUnit (F (L.includeFraction J l (algebraMap P _ z)))
      rw [AlgHom.commutes, hcoef]
      exact hun z
  exact ⟨(show Function.LeftInverse G k from RingHom.congr_fun hleft).injective,
    (show Function.RightInverse G k from RingHom.congr_fun hright).surjective⟩

end PrimeFractionFiber

section DivisionTowers

open DeltaRing
section
variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [DeltaRing p A]

private theorem delta_mul_frobenius (x y : A) :
    delta p (x * y) = x ^ p * delta p y + delta p x * frobenius p A y := by
  rw [delta_mul, frobenius_apply]
  ring

private theorem delta_pow_of_division {x b v : A}
    (hf : frobenius p A x = p * b) (hx : x ^ p = p * v) (hd : delta p x = b - v) (n : ℕ) :
    delta p (x ^ (n+1)) = (p : A) ^ n * (b ^ (n+1) - v ^ (n+1)) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, one_mul] using hd
  | succ n ih =>
    rw [pow_succ x (n+1), delta_mul_frobenius, ih, ← pow_mul, Nat.mul_comm (n+1),
      pow_mul, hx, mul_pow, hd, hf, pow_succ (p : A) n, pow_succ b (n+1), pow_succ v (n+1)]
    ring

private theorem frobenius_next_division {x b : A} (hx : frobenius p A x = p * b) :
    let v := b - delta p x
    x ^ p = p * v ∧ frobenius p A v = p * ((p : A) ^ (p - 2) * b ^ p) := by
  let v := b - delta p x
  have hv : x ^ p = (p : A) * v := by
    rw [frobenius_apply] at hx
    dsimp only [v]
    linear_combination hx
  refine ⟨hv, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hp2 : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
  have hd := delta_pow_of_division hx hv (show delta p x = b - v by dsimp [v]; ring) (p-1)
  rw [hp1, hv, delta_mul_frobenius, delta_natCast_self, frobenius_apply] at hd
  change frobenius p A v = _
  rw [frobenius_apply]
  have he : (p : A) ^ p = (p : A) ^ (p-1) * p := by rw [← pow_succ, hp1]
  rw [he] at hd
  have he' : (p : A) ^ (p-1) = p * (p : A) ^ (p-2) := by rw [← pow_succ', hp2]
  rw [he'] at hd
  linear_combination hd

-- Track both v and the integral element representing φ(v)/p. The recursion never
-- divides in the quotient, so it applies before p-regularity has been established.
private def divisions (x b : A) : ℕ → A × A
  | 0 => (x, b)
  | n+1 => let t := divisions x b n
           (t.2 - delta p t.1, (p : A) ^ (p-2) * t.2 ^ p)

private theorem divisions_spec (x b : A) (h : frobenius p A x = p * b) (n : ℕ) :
    frobenius p A (divisions (p := p) x b n).1 = p * (divisions (p := p) x b n).2 ∧
    (divisions (p := p) x b n).1 ^ p = p * (divisions (p := p) x b (n+1)).1 := by
  have hf : ∀ j, frobenius p A (divisions (p := p) x b j).1 = p * (divisions (p := p) x b j).2 := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact (frobenius_next_division ih).2
  exact ⟨hf n, (frobenius_next_division (hf n)).1⟩

end

section
attribute [local instance] instPrimeFactSec2d

private theorem fraction_h_delta_stable (L : Ambient P) (p : Nat.Primes) :
    letI := L.deltaRing p
    delta p.val (algebraMap S P h) ∈ Ideal.span {algebraMap S P h} := by
  let := L.deltaRing p
  let q := algebraMap S P Polynomial.X
  let t := algebraMap S P h
  have hqt : q = t + 1 := by dsimp [q, t, h]; rw [map_sub, map_one, sub_add_cancel]
  have hf : frobenius p.val P q = q ^ p.val :=
    (L.frobenius_deltaRing p q).trans (L.adams_q _ p.property.ne_zero)
  have hd : delta p.val q = 0 := (L.prime_regular p).left (by
    change (p.val : P) * delta p.val q = (p.val : P) * 0
    rw [mul_zero, ← frobenius_sub_pow, hf, sub_self])
  rw [hqt, delta_add, delta_one, add_zero] at hd
  change delta p.val t ∈ Ideal.span {t}
  rw [eq_neg_of_add_eq_zero_left hd]
  exact (Ideal.span {t}).neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self t))

private theorem divided_fraction_generators (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    let E := CommAlgCat.of P (L.Ef J p)
    let T := trunc E 1
    let c := algebraMap P T
    ∃ w : J → ℕ → T, (∀ x, w x 0 = c x) ∧
      (∀ x n, w x n ^ p.val = p.val * w x (n+1)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom c (fun j : J × ℕ => w j.1 (j.2+1))) := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let E := CommAlgCat.of P (L.Ef J p)
  let T := trunc E 1
  let i := algebraMap P (L.Ef J p)
  let r := reduction E 1
  let c := r.comp i
  have hi : IsDeltaMap p.val i := (L.localizationCoeff_isDeltaMap p).codRestrict
    (L.Ef J p).toSubring (L.delta_mem_Ef J p) (fun x => (L.Ef J p).algebraMap_mem x)
  have hstable : ∀ y ∈ level (i (algebraMap S P h)) 1, delta p.val y ∈ level (i (algebraMap S P h)) 1 := by
    rw [level, pow_one, forall_delta_mem_span_iff]
    rintro y ⟨⟩
    rw [← hi.map_delta]
    exact Ideal.mem_span_singleton.mpr (map_dvd i (Ideal.mem_span_singleton.mp (fraction_h_delta_stable L p)))
  let : DeltaRing p.val T := quotient _ hstable
  have hr : IsDeltaMap p.val r := isDeltaMap_quotient_mk hstable
  have hc := hr.comp hi
  let b (x : J) := r (L.fractionGenerator J p x x.property 0)
  have hbase (x : J) : frobenius p.val T (c x) = p.val * b x := by
    have hq : (c.comp (algebraMap S P)) Polynomial.X = 1 := sub_eq_zero.mp (by
      have hh : (c.comp (algebraMap S P)) h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
        rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
      simpa only [h, map_sub, map_one] using hh)
    have he : (c.comp (algebraMap S P)) (qInt p.val) = (p.val : T) := by
      simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    have hm : i (algebraMap S P (qInt p.val)) * L.fractionGenerator J p x x.property 0 =
        i (L.lambda.adams p.val x) := by
      apply Subtype.ext
      let d : L.denoms p := ⟨algebraMap S P (qInt p.val), (le_sup_right :
        Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
      exact (congrArg (algebraMap P _ d.val * ·) (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
        (IsLocalization.mk'_spec' _ _ d)
    calc
      _ = c (frobenius p.val P x) := (RingHom.congr_fun hc.comp_frobenius x).symm
      _ = c (L.lambda.adams p.val x) := congrArg c (L.frobenius_deltaRing p x)
      _ = _ := by rw [← he]; exact (congrArg r hm.symm).trans (map_mul r _ _)
  let w (x : J) (n : ℕ) := (divisions (p := p.val) (c x) (b x) n).1
  let G := MvPolynomial.eval₂Hom c (fun j : J × ℕ => w j.1 (j.2+1))
  refine ⟨w, fun _ => rfl, fun x n => (divisions_spec _ _ (hbase x) n).2, ?_⟩
  have hw (x : J) (n : ℕ) : w x (n+1) ∈ G.range :=
    ⟨MvPolynomial.X (x,n), MvPolynomial.eval₂Hom_X' ..⟩
  have coeff (z : P) : c z ∈ G.range := ⟨MvPolynomial.C z, MvPolynomial.eval₂Hom_C ..⟩
  have hb (x : J) : b x ∈ G.range := by
    have he : b x = w x 1 + c (delta p.val x.val) := by
      change b x = b x - delta p.val (c x.val) + c (delta p.val x.val)
      rw [hc.map_delta, sub_add_cancel]
    rw [he]
    exact G.range.add_mem (hw x 0) (coeff _)
  have hβ (x : J) (n : ℕ) : (divisions (p := p.val) (c x) (b x) n).2 ∈ G.range := by
    induction n with
    | zero => exact hb x
    | succ n ih => exact G.range.mul_mem (G.range.pow_mem (natCast_mem G.range _) _) (G.range.pow_mem ih _)
  have hδ (z : T) (hz : z ∈ G.range) : delta p.val z ∈ G.range := by
    obtain ⟨v, rfl⟩ := hz
    induction v using MvPolynomial.induction_on with
    | C z =>
      rw [show G (MvPolynomial.C z) = c z from MvPolynomial.eval₂Hom_C .., ← hc.map_delta]
      exact coeff _
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, delta_add]
      exact G.range.add_mem (G.range.add_mem h₁ h₂) ⟨_, map_addCorrection G v₁ v₂⟩
    | mul_X v k ih =>
      obtain ⟨x,n⟩ := k
      have hd : delta p.val (w x (n+1)) ∈ G.range := by
        have he : w x (n+1+1) = (divisions (p := p.val) (c x) (b x) (n+1)).2 - delta p.val (w x (n+1)) := rfl
        rw [show delta p.val (w x (n+1)) = (divisions (p := p.val) (c x) (b x) (n+1)).2 -
          w x (n+1+1) by rw [he]; abel]
        exact G.range.sub_mem (hβ x (n+1)) (hw x (n+1))
      rw [map_mul, show G (MvPolynomial.X (x,n)) = w x (n+1) from MvPolynomial.eval₂Hom_X' .., delta_mul]
      exact G.range.add_mem (G.range.add_mem (G.range.mul_mem (G.range.pow_mem ⟨_, rfl⟩ _) hd)
        (G.range.mul_mem (G.range.pow_mem (hw x n) _) ih)) (G.range.mul_mem (G.range.mul_mem (natCast_mem G.range _) ih) hd)
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (i (algebraMap S P h)) 1) z
  obtain ⟨a, ha⟩ := a
  change r ⟨a, ha⟩ ∈ G.range
  induction ha using Algebra.adjoin_induction with
  | mem v hv =>
    obtain ⟨x, hx, j, rfl⟩ := hv
    change r (L.fractionGenerator J p x hx j) ∈ G.range
    induction j with
    | zero => exact hb ⟨x,hx⟩
    | succ j ih =>
      have he : L.fractionGenerator J p x hx (j+1) = delta p.val (L.fractionGenerator J p x hx j) :=
        Subtype.ext ((Function.iterate_succ_apply' (L.localizationDelta p).delta j (L.fraction p x)).trans
          (coe_delta_subring (L.Ef J p).toSubring (L.delta_mem_Ef J p) (L.fractionGenerator J p x hx j)).symm)
      rw [he, hr.map_delta]
      exact hδ _ ih
  | algebraMap x => exact coeff x
  | add x y hx hy h₁ h₂ =>
    change r ((⟨x,hx⟩ : L.Ef J p) + ⟨y,hy⟩) ∈ G.range
    rw [map_add]
    exact G.range.add_mem h₁ h₂
  | mul x y hx hy h₁ h₂ =>
    change r ((⟨x,hx⟩ : L.Ef J p) * ⟨y,hy⟩) ∈ G.range
    rw [map_mul]
    exact G.range.mul_mem h₁ h₂

end
end DivisionTowers

section ArithmeticDescent

-- Test kernels and membership in additive subgroups at the maximal ideals of ℤ.

variable {A B Q : Type*} [CommRing A] [CommRing B] [CommRing Q] [Algebra ℚ Q]

private def primeEvaluation (p : Nat.Primes) (f : A →+* Q) :
    Localization (primeDenoms p A) →+* Q :=
  IsLocalization.lift (M := primeDenoms p A) (g := f) (by
    rintro ⟨_, z, hz, rfl⟩
    have hn : z ≠ 0 := fun h => hz (by change (z : ZMod p.val) = 0; rw [h, Int.cast_zero])
    change IsUnit (f (z : A))
    rw [map_intCast]
    simpa only [map_intCast] using
      (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn) : IsUnit (z : ℚ)).map (algebraMap ℚ Q))

private theorem primeEvaluation_coeff (p : Nat.Primes) (f : A →+* Q) (a : A) :
    primeEvaluation p f (algebraMap A _ a) = f a := IsLocalization.lift_eq _ _

private theorem primeEvaluation_comp (p : Nat.Primes) (f : A →+* B) (g : B →+* Q) :
    (primeEvaluation p g).comp (atPrimeMap p f) = primeEvaluation p (g.comp f) := by
  apply IsLocalization.ringHom_ext (primeDenoms p A)
  apply RingHom.ext
  intro a
  change primeEvaluation p g (atPrimeMap p f (algebraMap A _ a)) = _
  rw [show atPrimeMap p f (algebraMap A _ a) = algebraMap B _ (f a) from IsLocalization.map_eq _ a]
  exact (primeEvaluation_coeff _ _ _).trans (primeEvaluation_coeff p (g.comp f) a).symm

private theorem mem_of_clear_at_primes {M : Type*} [AddCommGroup M] (N : AddSubgroup M) (x : M)
    (hx : ∀ p : Nat.Primes, ∃ z : ℤ, (z : ZMod p.val) ≠ 0 ∧ z • x ∈ N) : x ∈ N := by
  let I : Ideal ℤ := N.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ M x)
  let a := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {a} = I := Ideal.span_singleton_generator I
  by_contra hnot
  have hnu : ¬ IsUnit a := fun ha => hnot (by
    have h1 : (1 : ℤ) ∈ I := I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) ha ▸ Submodule.mem_top
    change (1 : ℤ) • x ∈ N at h1
    rwa [one_smul] at h1)
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (fun h => hnu (Int.isUnit_iff_natAbs_eq.mpr h))
  obtain ⟨z, hz, hzx⟩ := hx ⟨p, hp⟩
  have hzI : z ∈ I := hzx
  have haz := Ideal.mem_span_singleton.mp (hI.symm ▸ hzI)
  exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr ((Int.natCast_dvd.mpr hpa).trans haz))

private theorem injective_of_prime_evaluation (f : A →+* Q)
    (hf : ∀ p : Nat.Primes, Function.Injective (primeEvaluation p f)) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply mem_of_clear_at_primes (⊥ : AddSubgroup A) x
  intro p
  have h0 : algebraMap A (Localization (primeDenoms p A)) x = 0 :=
    hf p ((primeEvaluation_coeff _ _ _).trans (hx.trans (map_zero _).symm))
  obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff (primeDenoms p A) _ x).mp h0
  obtain ⟨z, hz, he⟩ := b.property
  have he' : (z : A) = b.val := he
  exact ⟨z, hz, by simpa only [AddSubgroup.mem_bot, zsmul_eq_mul, he'] using hb⟩

private theorem range_le_of_prime_evaluation (f : A →+* Q) (g : B →+* Q)
    (h : ∀ p : Nat.Primes, (primeEvaluation p f).range ≤ (primeEvaluation p g).range) :
    f.range ≤ g.range := by
  rintro _ ⟨a, rfl⟩
  apply mem_of_clear_at_primes g.range.toAddSubgroup (f a)
  intro p
  obtain ⟨y, hy⟩ := h p (show f a ∈ (primeEvaluation p f).range from
    ⟨_, primeEvaluation_coeff p f a⟩)
  obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj (primeDenoms p B) y
  obtain ⟨z, hz, hdz⟩ := d.property
  have he := congrArg (primeEvaluation p g) hbd
  rw [map_mul, primeEvaluation_coeff, primeEvaluation_coeff, hy] at he
  have hd : (z : B) = d.val := hdz
  rw [← hd, map_intCast] at he
  refine ⟨z, hz, b, ?_⟩
  simpa only [zsmul_eq_mul, mul_comm] using he.symm

end ArithmeticDescent

section PrimeImages
open PrimePowerEnvelope Crystalline

private theorem cancel_in_range {A Q : Type*} [CommRing A] [CommRing Q] (f : A →+* Q)
    {a : A} (ha : IsUnit a) (x : Q) (hx : f a * x ∈ f.range) : x ∈ f.range := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨b, hb⟩ := hx
  refine ⟨(↑u⁻¹ : A) * b, ?_⟩
  rw [map_mul, hb, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

private theorem prime_eval_unit {A : Type*} [CommRing A] (p : Nat.Primes)
    (z : ℤ) (hz : (z : ZMod p.val) ≠ 0) : IsUnit (z : Localization (primeDenoms p A)) := by
  have hm : (z : A) ∈ primeDenoms p A := ⟨z, hz, rfl⟩
  simpa only [map_intCast] using IsLocalization.map_units (Localization (primeDenoms p A))
    (⟨_, hm⟩ : primeDenoms p A)

private theorem prime_range_le {A B Q : Type*} [CommRing A] [CommRing B] [CommRing Q] [Algebra ℚ Q]
    (p : Nat.Primes) (f : A →+* Q) (g : B →+* Q)
    (h : ∀ a, f a ∈ (primeEvaluation p g).range) :
    (primeEvaluation p f).range ≤ (primeEvaluation p g).range := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨⟨a,d⟩, hd⟩ := IsLocalization.surj (primeDenoms p A) y
  obtain ⟨z, hz, hz'⟩ := d.property
  have hden : (z : A) = d.val := hz'
  apply cancel_in_range (primeEvaluation p g) (prime_eval_unit (A := B) p z hz)
  have he := congrArg (primeEvaluation p f) hd
  rw [map_mul, primeEvaluation_coeff, primeEvaluation_coeff, ← hden, map_intCast] at he
  rw [map_intCast, mul_comm, he]
  exact h a

-- The fraction algebra and the divided power envelope have the same image at p.
-- Only this image calculation may cancel p directly in rational coefficients.
private theorem prime_fraction_image (U : Presentation P R) (p : Nat.Primes) (hfg : U.J.FG) :
    let T := trunc (CommAlgCat.of P (U.toAmbient.Ef U.J p)) 1
    let P₀ := trunc (CommAlgCat.of P P) 1
    let Q := ℚ ⊗[ℤ] P₀
    ∀ (f : T →+* Q) (g : U.C →+* Q), f.comp (algebraMap P T) = g.comp (algebraMap P U.C) →
      (primeEvaluation p f).range = (primeEvaluation p g).range := by
  intro T P₀ Q f g hfg'
  let D := U.specialEnvelope
  let c := D.algebraMap.toRingHom
  let δ := D.object.dividedPowers
  obtain ⟨w, h₀, hpow, hsurj⟩ := divided_fraction_generators U.toAmbient U.J p
  let x (s : U.J) := algebraMap P P₀ s
  have hx (s : U.J) : c (x s) ∈ D.object.ideal :=
    D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ s.property))
  let v (s : U.J) : ℕ → U.C := pdTower δ p.val (c (x s))
  have hp : IsUnit (p.val : Q) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero) :
      IsUnit (p.val : ℚ)).map (algebraMap ℚ Q)
  have hw (s : U.J) (n : ℕ) : f (w s n) = g (v s n) := by
    induction n with
    | zero => rw [h₀]; exact RingHom.congr_fun hfg' s
    | succ n ih =>
      apply hp.mul_left_cancel
      have ht := congrArg f (hpow s n)
      have hv := congrArg g (show v s n ^ p.val = p.val * v s (n+1) from pdTower_pow δ p.property.pos (hx s) n)
      simp only [map_pow, map_mul, map_natCast] at ht
      calc
        _ = f (w s n) ^ p.val := ht.symm
        _ = g (v s n) ^ p.val := congrArg (· ^ p.val) ih
        _ = g (v s n ^ p.val) := (map_pow g (v s n) p.val).symm
        _ = g ((p.val : U.C) * v s (n+1)) := hv
        _ = g (p.val : U.C) * g (v s (n+1)) := map_mul g _ _
        _ = _ := congrArg (· * g (v s (n+1))) (map_natCast g p.val)
  have hcoeff (a : P) : g (algebraMap P U.C a) ∈ (primeEvaluation p f).range :=
    ⟨_, (primeEvaluation_coeff p f _).trans (RingHom.congr_fun hfg' a)⟩
  apply le_antisymm
  · apply prime_range_le
    intro z
    obtain ⟨y, rfl⟩ := hsurj z
    induction y using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C]
      exact ⟨_, (primeEvaluation_coeff p g _).trans (RingHom.congr_fun hfg' a).symm⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Subring.add_mem _ ha hb
    | mul_X a i ha =>
      rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
      exact Subring.mul_mem _ ha ⟨_, (primeEvaluation_coeff p g _).trans (hw _ _).symm⟩
  · apply prime_range_le
    obtain ⟨m, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
    let s (j : Fin m) : U.J := ⟨y j, hy ▸ Ideal.subset_span (Set.mem_range_self j)⟩
    let K := (primeEvaluation p f).range
    have hc (a : P₀) : g (c a) ∈ K := by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (algebraMap S P h) 1) a
      exact hcoeff z
    have hgen : U.J.map (algebraMap P P₀) = (botDPRing P₀).ideal ⊔ Ideal.span (Set.range (x ∘ s)) := by
      change U.J.map (algebraMap P P₀) = ⊥ ⊔ Ideal.span (Set.range ((algebraMap P P₀) ∘ y))
      rw [← hy, Ideal.map_span, ← Set.range_comp, bot_sup_eq]
    apply envelope_generated (botDPRing P₀) D (x ∘ s) hgen (K.comap g) hc
    intro j n
    apply dpow_mem_of_tower δ p g K _ (hx (s j)) _ n 0
    · intro k hk z hz
      have hunit := prime_eval_unit (A := T) p k (by
        rw [Int.cast_natCast]
        exact fun h => hk ((ZMod.natCast_eq_zero_iff k p.val).mp h))
      apply cancel_in_range (primeEvaluation p f) hunit z
      change primeEvaluation p f ((k : ℤ) : Localization (primeDenoms p T)) * z ∈ K
      rw [map_intCast, Int.cast_natCast]
      exact hz
    · intro t
      exact ⟨_, (primeEvaluation_coeff p f _).trans (hw _ _)⟩

end PrimeImages

section FractionChart

open DeltaRing PrimePowerPresentation
attribute [local instance] instPrimeFactSec2d

private theorem weaklyRegular_mod_h_prime {B : Type*} [CommRing B] [Algebra S B]
    (p : Nat.Primes) (xs : List B) (hreg : RelativelyRegular B xs) :
    let B₀ := B ⧸ Ideal.span {algebraMap S B h}
    let qh := Ideal.Quotient.mk (Ideal.span {algebraMap S B h})
    let qp := Ideal.Quotient.mk (Ideal.span {(p.val : B₀)})
    RingTheory.Sequence.IsWeaklyRegular (B₀ ⧸ Ideal.span {(p.val : B₀)})
      (xs.map (qp.comp qh)) := by
  intro B₀ qh qp
  let B_p := B₀ ⧸ Ideal.span {(p.val : B₀)}
  let I_p : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have hpZ : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hIp_prime : I_p.IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hIp_max : I_p.IsMaximal :=
    hIp_prime.isMaximal_of_ne_bot (Ideal.span_singleton_eq_bot.not.mpr hpZ.ne_zero)
  let ev : S →+* ℤ := Polynomial.evalRingHom 1
  have hev_surj : Function.Surjective ev := fun z => ⟨Polynomial.C z, Polynomial.eval_C⟩
  let p' : Ideal S := I_p.comap ev
  have hp'_ker : RingHom.ker ((Ideal.Quotient.mk I_p).comp ev) = p' := by
    ext f
    simp only [p', RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_comap]
  have hp'_surj : Function.Surjective ((Ideal.Quotient.mk I_p).comp ev) :=
    Ideal.Quotient.mk_surjective.comp hev_surj
  have hp'_max : p'.IsMaximal := by
    let : Field (ℤ ⧸ I_p) := Ideal.Quotient.field I_p
    let eQ : S ⧸ p' ≃+* ℤ ⧸ I_p :=
      (Ideal.quotEquivOfEq hp'_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hp'_surj)
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient p' |>.mpr
      (eQ.toMulEquiv.isField (Field.toIsField (ℤ ⧸ I_p)))
  have hp'_prime : p'.IsPrime := hp'_max.isPrime
  have hp'_eq : p' = Ideal.span ({h, (p.val : S)} : Set S) := by
    apply le_antisymm
    · intro f hf
      have hev_mem : ev f ∈ I_p := hf
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hev_mem
      have hker : f - (p.val : S) * Polynomial.C c ∈ RingHom.ker ev := by
        simp only [RingHom.mem_ker, map_sub, map_mul, map_natCast, ev, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, hc, sub_self]
      have hr : f - (p.val : S) * Polynomial.C c ∈ Ideal.span {h} := by
        simpa only [ev, Polynomial.ker_evalRingHom, map_one, h] using hker
      have h1 : f - (p.val : S) * Polynomial.C c ∈ Ideal.span ({h, (p.val : S)} : Set S) :=
        Ideal.span_mono (by simp) hr
      have h2 : (p.val : S) * Polynomial.C c ∈ Ideal.span ({h, (p.val : S)} : Set S) :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      simpa only [sub_add_cancel] using Ideal.add_mem _ h1 h2
    · apply Ideal.span_le.mpr
      rintro x (rfl | rfl)
      · change ev h ∈ I_p
        simp only [ev, h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, sub_self,
          Submodule.zero_mem]
      · change ev (p.val : S) ∈ I_p
        rw [map_natCast]
        exact Ideal.mem_span_singleton_self _
  have hmap : p'.map (algebraMap S B) = Ideal.span ({algebraMap S B h, (p.val : B)} : Set B) := by
    rw [hp'_eq, Ideal.map_span]
    simp only [Set.image_pair, map_natCast]
  let J := p'.map (algebraMap S B)
  have hJh : algebraMap S B h ∈ J := by
    change algebraMap S B h ∈ p'.map (algebraMap S B)
    rw [hmap]
    exact Ideal.subset_span (by simp)
  have hJp : (p.val : B) ∈ J := by
    change (p.val : B) ∈ p'.map (algebraMap S B)
    rw [hmap]
    exact Ideal.subset_span (by simp)
  let toJ₀ : B₀ →+* B ⧸ J := Ideal.Quotient.lift _ (Ideal.Quotient.mk J) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right b hJh))
  let toJ : B_p →+* B ⧸ J := Ideal.Quotient.lift _ toJ₀ (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, ← map_natCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem.mpr hJp, zero_mul])
  let fromJ : B ⧸ J →+* B_p := Ideal.Quotient.lift _ (qp.comp qh) (by
    intro x hx
    change x ∈ p'.map (algebraMap S B) at hx
    rw [hmap] at hx
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hx
    rintro y (rfl | rfl)
    · change qp (qh (algebraMap S B h)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    · change qp (qh (p.val : B)) = 0
      rw [map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let e₁ : B_p ≃+* B ⧸ J := RingEquiv.ofRingHom toJ fromJ (by
    apply Ideal.Quotient.ringHom_ext
    rfl) (by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    rfl)
  let eκ : (S ⧸ p') ≃ₐ[S] p'.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom S (S ⧸ p') p'.ResidueField)
      p'.bijective_algebraMap_quotient_residueField
  let e : B_p ≃+* p'.Fiber B :=
    e₁.trans ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B p').toRingEquiv.trans
      (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : B ≃ₐ[S] B)).toRingEquiv)
  have he (y : B) : e (qp (qh y)) = (1 : p'.ResidueField) ⊗ₜ[S] y := by
    change (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : B ≃ₐ[S] B))
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B p' (Ideal.Quotient.mk J y)) = _
    change (Algebra.TensorProduct.congr eκ (AlgEquiv.refl : B ≃ₐ[S] B)) (1 ⊗ₜ[S] y) = _
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_one, AlgEquiv.coe_refl, id_eq]
  apply (Koszul.isWeaklyRegular_ringEquiv e _).mpr
  rw [List.map_map]
  have hm : (⇑e ∘ ⇑(qp.comp qh)) =
      ⇑(Algebra.TensorProduct.includeRight (R := S) (A := p'.ResidueField) (B := B)) :=
    funext fun y => he y
  rw [hm]
  exact hreg.2 ⟨p', hp'_prime⟩

private def orbitDenoms (L : Ambient P) (p : Nat.Primes) (g : P) : Submonoid P :=
  Submonoid.closure (Set.range fun j : ℕ => (L.lambda.adams p.val)^[j] g)

private theorem mem_orbitDenoms_self (L : Ambient P) (p : Nat.Primes) (g : P) :
    g ∈ orbitDenoms L p g :=
  Submonoid.subset_closure ⟨0, rfl⟩

private theorem orbitDenoms_stable (L : Ambient P) (p : Nat.Primes) (g : P) :
    orbitDenoms L p g ≤ (orbitDenoms L p g).comap (L.special.adamsRingHom p.property.ne_zero) := by
  rw [orbitDenoms, Submonoid.closure_le]
  rintro _ ⟨j, rfl⟩
  apply Submonoid.subset_closure
  refine ⟨j + 1, ?_⟩
  exact (Function.iterate_succ_apply' (L.lambda.adams p.val) j g).trans
    (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).symm

private theorem orbitDenoms_avoid_prime (L : Ambient P) (p : Nat.Primes) {A : Type*} [CommRing A]
    (f : P →+* A) (m : Ideal A) [m.IsPrime] (hp : (p.val : A) ∈ m) (g : P) (hg : f g ∉ m) :
    orbitDenoms L p g ≤ m.primeCompl.comap f := by
  let := L.deltaRing p
  rw [orbitDenoms, Submonoid.closure_le]
  rintro _ ⟨j, rfl⟩
  change f ((L.lambda.adams p.val)^[j] g) ∉ m
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let a := (L.lambda.adams p.val)^[j] g
    have hf : L.lambda.adams p.val a = a ^ p.val + (p.val : P) * delta p.val a := by
      rw [← L.frobenius_deltaRing p a, frobenius_apply]
    intro hm
    apply ih
    apply (inferInstance : m.IsPrime).mem_of_pow_mem p.val
    have he := congrArg f hf
    rw [map_add, map_pow, map_mul, map_natCast] at he
    rw [he] at hm
    have hsub := m.sub_mem hm (m.mul_mem_right (f (delta p.val a)) hp)
    rw [add_sub_cancel_right] at hsub
    exact hsub

private theorem orbit_frobenius_mod_prime (L : Ambient P) (p : Nat.Primes) {A : Type*} [CommRing A]
    (f : P →+* A) (hp : (p.val : A) = 0) (g : P) (j : ℕ) :
    f ((L.lambda.adams p.val)^[j] g) = (f g) ^ (p.val ^ j) := by
  let := L.deltaRing p
  induction j with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
    let a := (L.lambda.adams p.val)^[j] g
    have hf : L.lambda.adams p.val a = a ^ p.val + (p.val : P) * delta p.val a := by
      rw [← L.frobenius_deltaRing p a, frobenius_apply]
    rw [hf, map_add, map_pow, map_mul, map_natCast, hp, zero_mul, add_zero]

private def orbitJoint (L : Ambient P) (p : Nat.Primes) (g : P) : Submonoid P :=
  L.denoms p ⊔ orbitDenoms L p g

private theorem orbitJoint_stable (L : Ambient P) (p : Nat.Primes) (g : P) :
    orbitJoint L p g ≤ (orbitJoint L p g).comap (L.special.adamsRingHom p.property.ne_zero) := by
  rw [orbitJoint, sup_le_iff]
  refine ⟨?_, fun _ hx => (le_sup_right : orbitDenoms L p g ≤ orbitJoint L p g)
    (orbitDenoms_stable L p g hx)⟩
  intro x hx
  have hs := L.denoms_stable p x hx
  have he : L.special.adamsRingHom p.property.ne_zero x =
      @DeltaRing.frobenius _ _ _ _ (L.deltaRing p) x :=
    (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x).trans
      (L.frobenius_deltaRing p x).symm
  change L.special.adamsRingHom p.property.ne_zero x ∈ orbitJoint L p g
  rw [he]
  exact (le_sup_left : L.denoms p ≤ orbitJoint L p g) hs

private def orbitFrob (L : Ambient P) (p : Nat.Primes) (g : P) :
    Localization (orbitJoint L p g) →+* Localization (orbitJoint L p g) :=
  IsLocalization.map (Localization (orbitJoint L p g)) (L.special.adamsRingHom p.property.ne_zero)
    (orbitJoint_stable L p g)

private theorem orbitFrob_coeff (L : Ambient P) (p : Nat.Primes) (g : P) (a : P) :
    orbitFrob L p g (algebraMap P (Localization (orbitJoint L p g)) a) =
      algebraMap P (Localization (orbitJoint L p g)) (L.lambda.adams p.val a) :=
  (IsLocalization.map_eq (M := orbitJoint L p g) (T := orbitJoint L p g)
    (orbitJoint_stable L p g) a).trans
    (congrArg (algebraMap P _) (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a))

private theorem orbitJoint_prime_isUnit (L : Ambient P) (p : Nat.Primes) (g : P) :
    IsUnit (p.val : Localization (orbitJoint L p g)) := by
  have hp : (p.val : P) ∈ orbitJoint L p g :=
    (le_sup_left : L.denoms p ≤ orbitJoint L p g) (nat_prime_mem_denoms L p)
  simpa only [map_natCast] using
    IsLocalization.map_units (Localization (orbitJoint L p g)) (⟨(p.val : P), hp⟩ : orbitJoint L p g)

@[instance_reducible] private def orbitDelta (L : Ambient P) (p : Nat.Primes) (g : P) :
    DeltaRing p.val (Localization (orbitJoint L p g)) :=
  let hu := orbitJoint_prime_isUnit L p g
  DeltaRing.ofFrobeniusLift hu.isRegular (orbitFrob L p g) ⟨fun _ => hu.dvd⟩

private theorem orbitDelta_frobenius_eq (L : Ambient P) (p : Nat.Primes) (g : P) :
    letI := orbitDelta L p g
    frobenius p.val (Localization (orbitJoint L p g)) = orbitFrob L p g := by
  let := orbitDelta L p g
  simp only [orbitDelta, frobenius_ofFrobeniusLift]

private theorem orbitDelta_coeff_isDeltaMap (L : Ambient P) (p : Nat.Primes) (g : P) :
    letI := L.deltaRing p
    letI := orbitDelta L p g
    IsDeltaMap p.val (algebraMap P (Localization (orbitJoint L p g))) := by
  let := L.deltaRing p
  let := orbitDelta L p g
  let i := algebraMap P (Localization (orbitJoint L p g))
  refine ⟨fun a => (orbitJoint_prime_isUnit L p g).mul_left_cancel ?_⟩
  rw [← frobenius_sub_pow, orbitDelta_frobenius_eq, orbitFrob_coeff, ← L.frobenius_deltaRing p a,
    ← map_pow, ← map_sub, frobenius_sub_pow, map_mul, map_natCast]

private def orbitFromF (L : Ambient P) (p : Nat.Primes) (g : P) :
    Localization (L.denoms p) →+* Localization (orbitJoint L p g) :=
  IsLocalization.map (Localization (orbitJoint L p g)) (RingHom.id P)
    (show L.denoms p ≤ (orbitJoint L p g).comap (RingHom.id P) from le_sup_left)

private theorem orbitFromF_coeff (L : Ambient P) (p : Nat.Primes) (g : P) (a : P) :
    orbitFromF L p g (algebraMap P (Localization (L.denoms p)) a) =
      algebraMap P (Localization (orbitJoint L p g)) a :=
  IsLocalization.map_eq (M := L.denoms p) (T := orbitJoint L p g)
    (show L.denoms p ≤ (orbitJoint L p g).comap (RingHom.id P) from le_sup_left) a

private theorem orbitFromF_isDeltaMap (L : Ambient P) (p : Nat.Primes) (g : P) :
    letI := L.localizationDelta p
    letI := orbitDelta L p g
    IsDeltaMap p.val (orbitFromF L p g) := by
  let := L.localizationDelta p
  let := orbitDelta L p g
  have hfrob : (orbitFrob L p g).comp (orbitFromF L p g) =
      (orbitFromF L p g).comp (L.localizationFrobenius p) := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro a
    change orbitFrob L p g (orbitFromF L p g (algebraMap P _ a)) =
      orbitFromF L p g (L.localizationFrobenius p (algebraMap P _ a))
    rw [orbitFromF_coeff, orbitFrob_coeff, localization_frobenius_coeff, orbitFromF_coeff]
  refine ⟨fun z => (orbitJoint_prime_isUnit L p g).mul_left_cancel ?_⟩
  have hfF : L.localizationFrobenius p = frobenius p.val (Localization (L.denoms p)) := by
    change L.localizationFrobenius p = @frobenius _ _ _ _ (L.localizationDelta p)
    simp only [Ambient.localizationDelta, frobenius_ofFrobeniusLift]
  have hfz : orbitFrob L p g (orbitFromF L p g z) =
      orbitFromF L p g (frobenius p.val (Localization (L.denoms p)) z) := by
    rw [← hfF]
    exact RingHom.congr_fun hfrob z
  rw [← frobenius_sub_pow, orbitDelta_frobenius_eq, hfz,
    ← map_pow, ← map_sub, frobenius_sub_pow, map_mul, map_natCast]

private def orbitFromM (L : Ambient P) (p : Nat.Primes) (g : P) :
    Localization (orbitDenoms L p g) →+* Localization (orbitJoint L p g) :=
  IsLocalization.map (Localization (orbitJoint L p g)) (RingHom.id P)
    (show orbitDenoms L p g ≤ (orbitJoint L p g).comap (RingHom.id P) from le_sup_right)

private theorem orbitFromM_coeff (L : Ambient P) (p : Nat.Primes) (g : P) (a : P) :
    orbitFromM L p g (algebraMap P (Localization (orbitDenoms L p g)) a) =
      algebraMap P (Localization (orbitJoint L p g)) a :=
  IsLocalization.map_eq (M := orbitDenoms L p g) (T := orbitJoint L p g)
    (show orbitDenoms L p g ≤ (orbitJoint L p g).comap (RingHom.id P) from le_sup_right) a

private def orbitBaseSubring (L : Ambient P) (p : Nat.Primes) (g : P) :
    Subring (Localization (orbitJoint L p g)) :=
  (orbitFromM L p g).range

private theorem orbitBaseSubring_delta_stable (L : Ambient P) (p : Nat.Primes) (g : P) :
    letI := orbitDelta L p g
    ∀ z ∈ orbitBaseSubring L p g, delta p.val z ∈ orbitBaseSubring L p g := by
  let := L.deltaRing p
  let := orbitDelta L p g
  let M := orbitDenoms L p g
  let N := orbitJoint L p g
  let i := algebraMap P (Localization N)
  let φ := L.special.adamsRingHom p.property.ne_zero
  rintro _ ⟨y, rfl⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M y
  have hz : orbitFromM L p g y * i s = i a := by
    have hc := congrArg (orbitFromM L p g) hs
    rw [map_mul] at hc
    change orbitFromM L p g y * orbitFromM L p g (algebraMap P (Localization (orbitDenoms L p g)) s) =
      orbitFromM L p g (algebraMap P (Localization (orbitDenoms L p g)) a) at hc
    rw [orbitFromM_coeff, orbitFromM_coeff] at hc
    exact hc
  let d : M := ⟨φ s * s.val ^ p.val, M.mul_mem (orbitDenoms_stable L p g s.property)
    (M.pow_mem s.property p.val)⟩
  let num : P := delta p.val a * s.val ^ p.val - a ^ p.val * delta p.val s.val
  refine ⟨IsLocalization.mk' (Localization M) num d, ?_⟩
  have hmk : orbitFromM L p g (IsLocalization.mk' (Localization M) num d) * i d = i num := by
    have hm := congrArg (orbitFromM L p g) (IsLocalization.mk'_spec (Localization M) num d)
    rw [map_mul] at hm
    change orbitFromM L p g (IsLocalization.mk' (Localization M) num d) *
      orbitFromM L p g (algebraMap P (Localization (orbitDenoms L p g)) d) =
      orbitFromM L p g (algebraMap P (Localization (orbitDenoms L p g)) num) at hm
    rw [orbitFromM_coeff, orbitFromM_coeff] at hm
    exact hm
  have hu_d : IsUnit (i d) :=
    IsLocalization.map_units (Localization N) (⟨d.val, (le_sup_right : M ≤ N) d.property⟩ : N)
  apply hu_d.mul_right_cancel
  apply (orbitJoint_prime_isUnit L p g).mul_left_cancel
  have hφ_val (x : P) : φ x = L.lambda.adams p.val x :=
    congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x
  have hφ_eq (x : P) : φ x = x ^ p.val + (p.val : P) * delta p.val x :=
    (hφ_val x).trans ((L.frobenius_deltaRing p x).symm.trans (frobenius_apply x))
  have hfz : frobenius p.val (Localization N) (orbitFromM L p g y) * i (φ s) = i (φ a) := by
    have h1 := congrArg (orbitFrob L p g) hz
    rw [map_mul, orbitFrob_coeff, orbitFrob_coeff, ← orbitDelta_frobenius_eq] at h1
    simpa only [hφ_val] using h1
  have hpow : (orbitFromM L p g y) ^ p.val * i (s.val ^ p.val) = i (a ^ p.val) := by
    rw [map_pow, ← mul_pow, hz, map_pow]
  have hmul : (p.val : Localization N) * (delta p.val (orbitFromM L p g y) * i d) =
      (p.val : Localization N) * i num := by
    calc
      (p.val : Localization N) * (delta p.val (orbitFromM L p g y) * i d)
        = ((p.val : Localization N) * delta p.val (orbitFromM L p g y)) * i d := by ring
      _ = (frobenius p.val (Localization N) (orbitFromM L p g y) -
            (orbitFromM L p g y) ^ p.val) * (i (φ s) * i (s.val ^ p.val)) := by
            rw [← frobenius_sub_pow, show i d = i (φ s) * i (s.val ^ p.val) from map_mul i _ _]
      _ = (frobenius p.val (Localization N) (orbitFromM L p g y) * i (φ s)) * i (s.val ^ p.val) -
            ((orbitFromM L p g y) ^ p.val * i (s.val ^ p.val)) * i (φ s) := by ring
      _ = i (φ a) * i (s.val ^ p.val) - i (a ^ p.val) * i (φ s) := by rw [hfz, hpow]
      _ = i (φ a * s.val ^ p.val - a ^ p.val * φ s) := by rw [← map_mul, ← map_mul, ← map_sub]
      _ = i ((p.val : P) * num) := by
            congr 1
            rw [hφ_eq a, hφ_eq s.val]
            dsimp only [num]
            ring
      _ = (p.val : Localization N) * i num := by rw [map_mul, map_natCast]
  rw [hmk]
  exact hmul.symm

private theorem localization_map_injective_of_le_nzd {M₁ M₂ : Submonoid P}
    (hle : M₁ ≤ M₂.comap (RingHom.id P)) (hM₂ : M₂ ≤ nonZeroDivisors P) :
    Function.Injective (IsLocalization.map (Localization M₂) (RingHom.id P) hle :
      Localization M₁ →+* Localization M₂) := by
  have h1 := IsLocalization.injective (Localization M₁) (hle.trans hM₂)
  have h2 := IsLocalization.injective (Localization M₂) hM₂
  refine (IsLocalization.injective_iff_map_algebraMap_eq M₁ _).mpr fun x y => ?_
  have hc (z : P) : IsLocalization.map (Localization M₂) (RingHom.id P) hle
      (algebraMap P (Localization M₁) z) = algebraMap P (Localization M₂) z :=
    IsLocalization.map_eq (M := M₁) (T := M₂) hle z
  rw [hc, hc, h1.eq_iff, h2.eq_iff]

private theorem orbitBase_quotient_properties (L : Ambient P) (p : Nat.Primes) (g : P)
    (hN : orbitJoint L p g ≤ nonZeroDivisors P) :
    let Psub := orbitBaseSubring L p g
    let hPsub : Psub := ⟨algebraMap P _ (algebraMap S P h),
      ⟨algebraMap P _ (algebraMap S P h), orbitFromM_coeff L p g _⟩⟩
    let A := Psub ⧸ Ideal.span {hPsub}
    let P₀ := trunc (CommAlgCat.of P P) 1
    let M₀ := (orbitDenoms L p g).map (algebraMap P P₀).toMonoidHom
    let B := Localization.Away g
    let B₀ := B ⧸ Ideal.span {algebraMap S B h}
    let qhB := Ideal.Quotient.mk (Ideal.span {algebraMap S B h})
    let qpB := Ideal.Quotient.mk (Ideal.span {(p.val : B₀)})
    let qhA := Ideal.Quotient.mk (Ideal.span {hPsub})
    let qpA := Ideal.Quotient.mk (Ideal.span {(p.val : A)})
    let toPsub : B →+* Psub :=
      (orbitFromM L p g).rangeRestrict.comp
        (IsLocalization.map (Localization (orbitDenoms L p g)) (RingHom.id P)
          (show Submonoid.powers g ≤ (orbitDenoms L p g).comap (RingHom.id P) from
            Submonoid.powers_le.mpr (mem_orbitDenoms_self L p g)))
    Nonempty (A ≃+* Localization M₀) ∧
      ∃ e : (B₀ ⧸ Ideal.span {(p.val : B₀)}) ≃+* (A ⧸ Ideal.span {(p.val : A)}),
        ∀ y : B, e (qpB (qhB y)) = qpA (qhA (toPsub y)) := by
  intro Psub hPsub A P₀ M₀ B B₀ qhB qpB qhA qpA toPsub
  let M := orbitDenoms L p g
  let N := orbitJoint L p g
  have hMinj : Function.Injective (orbitFromM L p g) :=
    localization_map_injective_of_le_nzd
      (show M ≤ N.comap (RingHom.id P) from le_sup_right) hN
  let eM : Localization M ≃+* Psub := RingEquiv.ofBijective (orbitFromM L p g).rangeRestrict
    ⟨fun a b hab => hMinj (congrArg Subtype.val hab), (orbitFromM L p g).rangeRestrict_surjective⟩
  have heM_coeff (a : P) : eM (algebraMap P (Localization M) a) =
      ⟨algebraMap P (Localization N) a, ⟨algebraMap P (Localization M) a, orbitFromM_coeff L p g a⟩⟩ :=
    Subtype.ext (orbitFromM_coeff L p g a)
  -- First equivalence: A ≃+* Localization M₀.
  let f₁ : Localization M →+* Localization M₀ :=
    IsLocalization.map (M := M) (T := M₀) (Localization M₀) (algebraMap P P₀)
      (show M ≤ M₀.comap (algebraMap P P₀) from fun _ hs => ⟨_, hs, rfl⟩)
  have hf₁_h : f₁ (algebraMap P (Localization M) (algebraMap S P h)) = 0 := by
    rw [IsLocalization.map_eq (M := M) (T := M₀) _ (algebraMap S P h), coeff_h_trunc, map_zero]
  let toL : A →+* Localization M₀ := Ideal.Quotient.lift _ (f₁.comp eM.symm.toRingHom) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    have hh : eM.symm hPsub = algebraMap P (Localization M) (algebraMap S P h) :=
      eM.injective ((eM.apply_symm_apply hPsub).trans (heM_coeff (algebraMap S P h)).symm)
    change f₁ (eM.symm hPsub) * _ = 0
    rw [hh, hf₁_h, zero_mul])
  let gP : P →+* A := qhA.comp (eM.toRingHom.comp (algebraMap P (Localization M)))
  have hgP_h : gP (algebraMap S P h) = 0 := by
    change qhA (eM (algebraMap P (Localization M) (algebraMap S P h))) = 0
    rw [heM_coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self hPsub)
  let gP₀ : P₀ →+* A := Ideal.Quotient.lift _ gP (by
    intro x hx
    rw [level, pow_one] at hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, Algebra.algebraMap_self_apply, hgP_h, zero_mul])
  have hgP₀_units : ∀ s : M₀, IsUnit (gP₀ s) := by
    rintro ⟨_, a, ha, rfl⟩
    change IsUnit (gP a)
    exact (IsLocalization.map_units (Localization M) (⟨a, ha⟩ : M)).map (qhA.comp eM.toRingHom)
  let fromL : Localization M₀ →+* A := IsLocalization.lift (M := M₀) hgP₀_units
  have eA : A ≃+* Localization M₀ := RingEquiv.ofRingHom toL fromL (by
    apply IsLocalization.ringHom_ext M₀
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    change toL (fromL (algebraMap P₀ (Localization M₀) (algebraMap P P₀ a))) =
      algebraMap P₀ (Localization M₀) (algebraMap P P₀ a)
    rw [IsLocalization.lift_eq]
    change f₁ (eM.symm (eM (algebraMap P (Localization M) a))) = _
    rw [eM.symm_apply_apply]
    exact IsLocalization.map_eq (M := M) (T := M₀) _ a) (by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := eM.surjective x
    change fromL (toL (qhA (eM y))) = qhA (eM y)
    have hcomp : (fromL.comp f₁) = qhA.comp eM.toRingHom := by
      apply IsLocalization.ringHom_ext M
      apply RingHom.ext
      intro a
      change fromL (f₁ (algebraMap P (Localization M) a)) = qhA (eM (algebraMap P (Localization M) a))
      rw [IsLocalization.map_eq (M := M) (T := M₀) _ a, IsLocalization.lift_eq]
      rfl
    change fromL (f₁ (eM.symm (eM y))) = qhA (eM y)
    rw [eM.symm_apply_apply]
    exact RingHom.congr_fun hcomp y)
  -- Second equivalence: B_p ≃+* A_p.
  let B_p := B₀ ⧸ Ideal.span {(p.val : B₀)}
  let A_p := A ⧸ Ideal.span {(p.val : A)}
  have htoPsub_coeff (a : P) : toPsub (algebraMap P B a) = eM (algebraMap P (Localization M) a) := by
    apply Subtype.ext
    change orbitFromM L p g (IsLocalization.map (Localization M) (RingHom.id P) _
      (algebraMap P B a)) = _
    rw [IsLocalization.map_eq (M := Submonoid.powers g) (T := M) _ a]
    rfl
  have htoPsub_h : toPsub (algebraMap S B h) = hPsub := by
    rw [IsScalarTower.algebraMap_apply S P B, htoPsub_coeff, heM_coeff]
  let φ₀ : B₀ →+* A := Ideal.Quotient.lift _ (qhA.comp toPsub) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    change qhA (toPsub (algebraMap S B h)) * _ = 0
    rw [htoPsub_h, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self hPsub), zero_mul])
  let φp : B_p →+* A_p := Ideal.Quotient.lift _ (qpA.comp φ₀) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, ← map_natCast qpA,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul])
  let α : P →+* B_p := (qpB.comp qhB).comp (algebraMap P B)
  have hα_p : (p.val : B_p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hα_units : ∀ s : M, IsUnit (α s) := by
    have hle : M ≤ (IsUnit.submonoid B_p).comap α.toMonoidHom := by
      rw [show M = orbitDenoms L p g from rfl, orbitDenoms, Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      change IsUnit (α ((L.lambda.adams p.val)^[j] g))
      rw [orbit_frobenius_mod_prime L p α hα_p g j]
      exact ((IsLocalization.Away.algebraMap_isUnit g).map (qpB.comp qhB)).pow _
    exact fun s => hle s.property
  let αM : Localization M →+* B_p := IsLocalization.lift (M := M) hα_units
  let ψA : A →+* B_p := Ideal.Quotient.lift _ (αM.comp eM.symm.toRingHom) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    have hh : eM.symm hPsub = algebraMap P (Localization M) (algebraMap S P h) :=
      eM.injective ((eM.apply_symm_apply hPsub).trans (heM_coeff (algebraMap S P h)).symm)
    change αM (eM.symm hPsub) * _ = 0
    rw [hh, IsLocalization.lift_eq]
    change qpB (qhB (algebraMap P B (algebraMap S P h))) * _ = 0
    rw [← IsScalarTower.algebraMap_apply S P B,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, zero_mul])
  let ψp : A_p →+* B_p := Ideal.Quotient.lift _ ψA (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, hα_p, zero_mul])
  refine ⟨⟨eA⟩, RingEquiv.ofRingHom φp ψp (by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := eM.surjective x
    change φp (ψp (qpA (qhA (eM y)))) = qpA (qhA (eM y))
    change φp (αM (eM.symm (eM y))) = qpA (qhA (eM y))
    rw [eM.symm_apply_apply]
    have hcomp : φp.comp αM = (qpA.comp qhA).comp eM.toRingHom := by
      apply IsLocalization.ringHom_ext M
      apply RingHom.ext
      intro a
      change φp (αM (algebraMap P (Localization M) a)) = qpA (qhA (eM (algebraMap P (Localization M) a)))
      rw [IsLocalization.lift_eq]
      change qpA (qhA (toPsub (algebraMap P B a))) = _
      rw [htoPsub_coeff]
    exact RingHom.congr_fun hcomp y) (by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    apply RingHom.ext
    intro a
    change ψp (φp (qpB (qhB (algebraMap P B a)))) = α a
    change αM (eM.symm (toPsub (algebraMap P B a))) = α a
    rw [htoPsub_coeff, eM.symm_apply_apply, IsLocalization.lift_eq]), fun _ => rfl⟩

private theorem orbitFraction_division_presentation (U : Presentation P R) (p : Nat.Primes)
    (g : P) (xs : List (Localization.Away g))
    (he : Ideal.ofList xs = U.J.map (algebraMap P (Localization.Away g))) :
    let L := U.toAmbient
    let M := orbitDenoms L p g
    let N := orbitJoint L p g
    let Fg := Localization N
    let Psub := orbitBaseSubring L p g
    let := orbitDelta L p g
    let := Psub.subtype.toAlgebra
    let Esub : Subring Fg := (Algebra.adjoin Psub (orbitFromF L p g '' (L.Ef U.J p : Set _))).toSubring
    let hPsub : Psub := ⟨algebraMap P Fg (algebraMap S P h),
      ⟨algebraMap P (Localization M) (algebraMap S P h), orbitFromM_coeff L p g _⟩⟩
    let hE : Esub := ⟨hPsub.val, Subalgebra.algebraMap_mem _ hPsub⟩
    let A := Psub ⧸ Ideal.span {hPsub}
    let Tsub := Esub ⧸ Ideal.span {hE}
    let toPsub : Localization.Away g →+* Psub :=
      (orbitFromM L p g).rangeRestrict.comp
        (IsLocalization.map (Localization M) (RingHom.id P)
          (show Submonoid.powers g ≤ M.comap (RingHom.id P) from
            Submonoid.powers_le.mpr (mem_orbitDenoms_self L p g)))
    let cA : A →+* Tsub := Ideal.quotientMap _ (Subring.inclusion (show Psub ≤ Esub from fun z hz =>
      Subalgebra.algebraMap_mem _ (⟨z, hz⟩ : Psub))) (by
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨⟨b.val, Subalgebra.algebraMap_mem _ b⟩, rfl⟩)
    let xA : Set.Iio xs.length → A := fun s =>
      Ideal.Quotient.mk (Ideal.span {hPsub}) (toPsub (xs.get ⟨s.1, s.2⟩))
    (∀ b ∈ Esub, ∃ (a : L.Ef U.J p) (s : M), b * algebraMap P Fg s = orbitFromF L p g a.val) ∧
      ∃ w : Set.Iio xs.length → ℕ → Tsub,
        (∀ s, cA (xA s) ^ p.val = (p.val : Tsub) * w s 0) ∧
        (∀ s n, w s n ^ p.val = (p.val : Tsub) * w s (n + 1)) ∧
        Function.Surjective (MvPolynomial.eval₂Hom cA (fun k : Set.Iio xs.length × ℕ => w k.1 k.2)) := by
  intro L M N Fg Psub
  let := orbitDelta L p g
  let := L.localizationDelta p
  let := Psub.subtype.toAlgebra
  let Ealg : Subalgebra Psub Fg := Algebra.adjoin Psub (orbitFromF L p g '' (L.Ef U.J p : Set _))
  let Esub : Subring Fg := Ealg.toSubring
  let hPsub : Psub := ⟨algebraMap P Fg (algebraMap S P h),
    ⟨algebraMap P (Localization M) (algebraMap S P h), orbitFromM_coeff L p g _⟩⟩
  let hE : Esub := ⟨hPsub.val, Subalgebra.algebraMap_mem _ hPsub⟩
  let A := Psub ⧸ Ideal.span {hPsub}
  let Tsub := Esub ⧸ Ideal.span {hE}
  let toPsub : Localization.Away g →+* Psub :=
    (orbitFromM L p g).rangeRestrict.comp
      (IsLocalization.map (Localization M) (RingHom.id P)
        (show Submonoid.powers g ≤ M.comap (RingHom.id P) from
          Submonoid.powers_le.mpr (mem_orbitDenoms_self L p g)))
  let cA : A →+* Tsub := Ideal.quotientMap _ (Subring.inclusion (show Psub ≤ Esub from fun z hz =>
    Subalgebra.algebraMap_mem _ (⟨z, hz⟩ : Psub))) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.mem_span_singleton.mpr ⟨⟨b.val, Subalgebra.algebraMap_mem _ b⟩, rfl⟩)
  let xA : Set.Iio xs.length → A := fun s =>
    Ideal.Quotient.mk (Ideal.span {hPsub}) (toPsub (xs.get ⟨s.1, s.2⟩))
  let i := algebraMap P Fg
  have hiF (a : P) : orbitFromF L p g (algebraMap P (Localization (L.denoms p)) a) = i a :=
    orbitFromF_coeff L p g a
  have hiM (a : P) : orbitFromM L p g (algebraMap P (Localization M) a) = i a :=
    orbitFromM_coeff L p g a
  -- Step 1: Every element of Esub clears an M-denominator into orbitFromF '' Ef.
  have hclear : ∀ b ∈ Esub, ∃ (a : L.Ef U.J p) (s : M),
      b * i s = orbitFromF L p g a.val := by
    intro b hb
    refine Algebra.adjoin_induction
      (p := fun z _ => ∃ (a : L.Ef U.J p) (s : M), z * i s = orbitFromF L p g a.val)
      ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, 1, by simp only [OneMemClass.coe_one, map_one, mul_one]⟩
    · rintro ⟨_, y, rfl⟩
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M y
      refine ⟨algebraMap P (L.Ef U.J p) a, s, ?_⟩
      have hc := congrArg (orbitFromM L p g) hs
      rw [map_mul, hiM, hiM] at hc
      exact hc.trans (hiF a).symm
    · rintro x y _ _ ⟨a₁, s₁, h₁⟩ ⟨a₂, s₂, h₂⟩
      refine ⟨a₁ * algebraMap P _ s₂.val + a₂ * algebraMap P _ s₁.val, s₁ * s₂, ?_⟩
      change (x + y) * i (s₁.val * s₂.val) =
        orbitFromF L p g (a₁.val * algebraMap P _ s₂.val + a₂.val * algebraMap P _ s₁.val)
      rw [map_mul, map_add, map_mul, map_mul, hiF, hiF, ← h₁, ← h₂]
      ring
    · rintro x y _ _ ⟨a₁, s₁, h₁⟩ ⟨a₂, s₂, h₂⟩
      refine ⟨a₁ * a₂, s₁ * s₂, ?_⟩
      change (x * y) * i (s₁.val * s₂.val) = orbitFromF L p g (a₁.val * a₂.val)
      rw [map_mul, map_mul, ← h₁, ← h₂]
      ring
  refine ⟨hclear, ?_⟩
  -- Step 2: Esub is δ-stable.
  have hδ_Esub : ∀ z ∈ Esub, delta p.val z ∈ Esub := by
    intro z hz
    refine Algebra.adjoin_induction (p := fun y _ => delta p.val y ∈ Ealg) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩
      rw [← (orbitFromF_isDeltaMap L p g).map_delta]
      exact Algebra.subset_adjoin ⟨_, L.delta_mem_Ef U.J p a ha, rfl⟩
    · intro r
      exact Subalgebra.algebraMap_mem Ealg ⟨delta p.val r.val,
        orbitBaseSubring_delta_stable L p g r.val r.property⟩
    · intro y₁ y₂ hy₁ hy₂ h₁ h₂
      have hcor : addCorrection p.val y₁ y₂ ∈ Ealg := by
        have he : Ealg.val (addCorrection p.val ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩) =
            addCorrection p.val y₁ y₂ := map_addCorrection (p := p.val) Ealg.val _ _
        rw [← he]
        exact Subtype.property _
      rw [delta_add]
      exact Ealg.add_mem (Ealg.add_mem h₁ h₂) hcor
    · intro y₁ y₂ hy₁ hy₂ h₁ h₂
      rw [delta_mul]
      exact Ealg.add_mem (Ealg.add_mem (Ealg.mul_mem (Ealg.pow_mem hy₁ _) h₂)
        (Ealg.mul_mem (Ealg.pow_mem hy₂ _) h₁))
        (Ealg.mul_mem (Ealg.mul_mem (Ealg.natCast_mem _) h₁) h₂)
  -- Step 3: Chart fractions frac k = φ(toPsub xs[k]) / [p]_q belong to Esub and generate Esub.
  have hqInt_mem : algebraMap S P (qInt p.val) ∈ N :=
    (le_sup_left : L.denoms p ≤ N)
      ((le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩))
  let uq : Fgˣ := (IsLocalization.map_units Fg (⟨algebraMap S P (qInt p.val), hqInt_mem⟩ : N)).unit
  have huq_val : (uq : Fg) = i (algebraMap S P (qInt p.val)) :=
    (IsLocalization.map_units Fg (⟨algebraMap S P (qInt p.val), hqInt_mem⟩ : N)).unit_spec
  let ιAway : Localization.Away g →+* Fg := Psub.subtype.comp toPsub
  have hιAway_coeff (a : P) : ιAway (algebraMap P (Localization.Away g) a) = i a := by
    change orbitFromM L p g (IsLocalization.map (Localization M) (RingHom.id P) _
      (algebraMap P (Localization.Away g) a)) = i a
    rw [IsLocalization.map_eq (M := Submonoid.powers g) (T := M) _ a, hiM]
    rfl
  let frac (s : Set.Iio xs.length) : Fg :=
    frobenius p.val Fg (ιAway (xs.get ⟨s.1, s.2⟩)) * (↑uq⁻¹ : Fg)
  have hfrac_mul (s : Set.Iio xs.length) :
      i (algebraMap S P (qInt p.val)) * frac s = frobenius p.val Fg (ιAway (xs.get ⟨s.1, s.2⟩)) := by
    dsimp only [frac]
    rw [← huq_val, mul_comm (↑uq : Fg), mul_assoc, Units.inv_mul, mul_one]
  have hfrac_orbit (y : P) :
      orbitFromF L p g (L.fraction p y) = frobenius p.val Fg (i y) * (↑uq⁻¹ : Fg) := by
    apply uq.isUnit.mul_left_cancel
    rw [← mul_assoc, mul_comm (↑uq : Fg) (frobenius p.val Fg (i y)), mul_assoc, Units.mul_inv,
      mul_one, huq_val, orbitDelta_frobenius_eq, orbitFrob_coeff]
    have hm : algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) *
        L.fraction p y = algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val y) := by
      let d : L.denoms p := ⟨algebraMap S P (qInt p.val),
        (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨0, rfl⟩)⟩
      exact (congrArg (algebraMap P _ d.val * ·) (Localization.mk_eq_mk'_apply _ d)).trans
        (IsLocalization.mk'_spec' _ _ d)
    have hmc := congrArg (orbitFromF L p g) hm
    simpa only [map_mul, hiF] using hmc
  have hfrac_mem (s : Set.Iio xs.length) : frac s ∈ Esub := by
    have hmem : xs.get ⟨s.1, s.2⟩ ∈ U.J.map (algebraMap P (Localization.Away g)) := by
      rw [← he, Ideal.ofList]
      exact Ideal.subset_span (List.get_mem xs ⟨s.1, s.2⟩)
    obtain ⟨⟨⟨y, hy⟩, t⟩, ht⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) (Localization.Away g)).mp hmem
    have ht_fg : ιAway (xs.get ⟨s.1, s.2⟩) * i t.val = i y := by
      have hc := congrArg ιAway ht
      simpa only [map_mul, hιAway_coeff] using hc
    have htM : t.val ∈ M := Submonoid.powers_le.mpr (mem_orbitDenoms_self L p g) t.property
    let φ := L.special.adamsRingHom p.property.ne_zero
    have hφtM : φ t.val ∈ M := orbitDenoms_stable L p g htM
    have hinv_mem : orbitFromM L p g (IsLocalization.mk' (Localization M) 1 ⟨φ t.val, hφtM⟩) ∈ Psub :=
      ⟨_, rfl⟩
    have hinv_spec : orbitFromM L p g (IsLocalization.mk' (Localization M) 1 ⟨φ t.val, hφtM⟩) *
        i (φ t.val) = 1 := by
      have hm := congrArg (orbitFromM L p g)
        (IsLocalization.mk'_spec (Localization M) 1 ⟨φ t.val, hφtM⟩)
      simpa only [map_mul, hiM, map_one] using hm
    have hEq : frac s =
        orbitFromM L p g (IsLocalization.mk' (Localization M) 1 ⟨φ t.val, hφtM⟩) *
          orbitFromF L p g (L.fraction p y) := by
      have h1 : frobenius p.val Fg (ιAway (xs.get ⟨s.1, s.2⟩)) * i (φ t.val) =
          frobenius p.val Fg (i y) := by
        have h' := congrArg (frobenius p.val Fg) ht_fg
        rw [map_mul, orbitDelta_frobenius_eq, orbitFrob_coeff] at h'
        have hφ : φ t.val = L.lambda.adams p.val t.val :=
          congrFun (L.special.coe_adamsRingHom p.property.ne_zero) t.val
        rw [orbitDelta_frobenius_eq, hφ]
        exact h'
      calc
        frac s = 1 * frac s := (one_mul _).symm
        _ = (orbitFromM L p g (IsLocalization.mk' (Localization M) 1 ⟨φ t.val, hφtM⟩) * i (φ t.val)) *
              frac s := by rw [hinv_spec]
        _ = orbitFromM L p g (IsLocalization.mk' (Localization M) 1 ⟨φ t.val, hφtM⟩) *
              ((frobenius p.val Fg (ιAway (xs.get ⟨s.1, s.2⟩)) * i (φ t.val)) * (↑uq⁻¹ : Fg)) := by
              dsimp only [frac]; ring
        _ = orbitFromM L p g (IsLocalization.mk' (Localization M) 1 ⟨φ t.val, hφtM⟩) *
              orbitFromF L p g (L.fraction p y) := by rw [h1, hfrac_orbit]
    rw [hEq]
    exact Ealg.mul_mem (Subalgebra.algebraMap_mem Ealg ⟨_, hinv_mem⟩)
      (Algebra.subset_adjoin ⟨L.fraction p y, Algebra.subset_adjoin ⟨y, hy, 0, rfl⟩, rfl⟩)
  -- Define the subalgebra generated over Psub by all δ-iterates of frac s.
  let Egen : Subalgebra Psub Fg :=
    Algebra.adjoin Psub {z | ∃ (s : Set.Iio xs.length) (j : ℕ), (delta p.val)^[j] (frac s) = z}
  have hδ_Egen : ∀ z ∈ Egen, delta p.val z ∈ Egen := by
    intro z hz
    refine Algebra.adjoin_induction (p := fun y _ => delta p.val y ∈ Egen) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨s, j, rfl⟩
      exact Algebra.subset_adjoin ⟨s, j + 1, Function.iterate_succ_apply' _ _ _⟩
    · intro r
      exact Subalgebra.algebraMap_mem Egen ⟨delta p.val r.val,
        orbitBaseSubring_delta_stable L p g r.val r.property⟩
    · intro y₁ y₂ hy₁ hy₂ h₁ h₂
      have hcor : addCorrection p.val y₁ y₂ ∈ Egen := by
        have he : Egen.val (addCorrection p.val ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩) =
            addCorrection p.val y₁ y₂ := map_addCorrection (p := p.val) Egen.val _ _
        rw [← he]
        exact Subtype.property _
      rw [delta_add]
      exact Egen.add_mem (Egen.add_mem h₁ h₂) hcor
    · intro y₁ y₂ hy₁ hy₂ h₁ h₂
      rw [delta_mul]
      exact Egen.add_mem (Egen.add_mem (Egen.mul_mem (Egen.pow_mem hy₁ _) h₂)
        (Egen.mul_mem (Egen.pow_mem hy₂ _) h₁))
        (Egen.mul_mem (Egen.mul_mem (Egen.natCast_mem _) h₁) h₂)
  have hEsub_le_Egen : Ealg ≤ Egen := by
    apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    refine Algebra.adjoin_induction (p := fun y _ => orbitFromF L p g y ∈ Egen) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨y, hy, j, rfl⟩
      have hbase : orbitFromF L p g (L.fraction p y) ∈ Egen := by
        have hy_mem : algebraMap P (Localization.Away g) y ∈ Ideal.ofList xs := by
          rw [he]
          exact Ideal.mem_map_of_mem _ hy
        rw [Ideal.ofList] at hy_mem
        have hrange : {x | x ∈ xs} = Set.range (fun s : Set.Iio xs.length => xs.get ⟨s.1, s.2⟩) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
          constructor
          · intro hz
            obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp hz
            exact ⟨k, hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact List.get_mem xs ⟨k, hk⟩
        rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hy_mem
        obtain ⟨c, hc⟩ := hy_mem
        have hsum : i y = ∑ s : Set.Iio xs.length, ιAway (c s) * ιAway (xs.get ⟨s.1, s.2⟩) := by
          have h' := congrArg ιAway hc
          rw [hιAway_coeff, map_sum] at h'
          simpa only [smul_eq_mul, map_mul] using h'.symm
        rw [hfrac_orbit, hsum, map_sum, Finset.sum_mul]
        apply Egen.sum_mem
        intro s _
        rw [map_mul, mul_assoc]
        have hφc : frobenius p.val Fg (ιAway (c s)) ∈ Psub := by
          rw [frobenius_apply]
          exact Psub.add_mem (Psub.pow_mem (toPsub (c s)).property _)
            (Psub.mul_mem (natCast_mem Psub _)
              (orbitBaseSubring_delta_stable L p g _ (toPsub (c s)).property))
        exact Egen.mul_mem (Subalgebra.algebraMap_mem Egen ⟨_, hφc⟩)
          (Algebra.subset_adjoin ⟨s, 0, rfl⟩)
      have hiter : ∀ k, orbitFromF L p g (L.fractionIterate p y k) ∈ Egen := by
        intro k
        induction k with
        | zero => exact hbase
        | succ k ih =>
          rw [show L.fractionIterate p y (k + 1) =
            (L.localizationDelta p).delta (L.fractionIterate p y k) from
              Function.iterate_succ_apply' _ _ _]
          rw [(orbitFromF_isDeltaMap L p g).map_delta]
          exact hδ_Egen _ ih
      exact hiter j
    · intro a
      rw [hiF]
      exact Subalgebra.algebraMap_mem Egen ⟨i a, ⟨algebraMap P (Localization M) a, hiM a⟩⟩
    · intro y₁ y₂ _ _ h₁ h₂
      rw [map_add]
      exact Egen.add_mem h₁ h₂
    · intro y₁ y₂ _ _ h₁ h₂
      rw [map_mul]
      exact Egen.mul_mem h₁ h₂
  -- Step 4: Put DeltaRing structure on Esub and Tsub, and build the surjective division tower.
  let : DeltaRing p.val Esub := DeltaRing.subring Esub hδ_Esub
  have hstable : ∀ y ∈ Ideal.span {hE}, delta p.val y ∈ Ideal.span {hE} := by
    let := L.deltaRing p
    rw [forall_delta_mem_span_iff]
    rintro y ⟨⟩
    have hst := Ideal.mem_span_singleton.mp (fraction_h_delta_stable L p)
    obtain ⟨a, ha⟩ := hst
    have h1 : delta p.val (i (algebraMap S P h)) = i (delta p.val (algebraMap S P h)) :=
      ((orbitDelta_coeff_isDeltaMap L p g).map_delta (algebraMap S P h)).symm
    have hEq : delta p.val hE = hE *
        ⟨i a, Subalgebra.algebraMap_mem Ealg ⟨i a, ⟨algebraMap P (Localization M) a, hiM a⟩⟩⟩ := by
      apply Subtype.ext
      rw [coe_delta_subring]
      change delta p.val (i (algebraMap S P h)) = i (algebraMap S P h) * i a
      rw [h1, ha, map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_, hEq⟩
  let : DeltaRing p.val Tsub := DeltaRing.quotient (Ideal.span {hE}) hstable
  let r : Esub →+* Tsub := Ideal.Quotient.mk (Ideal.span {hE})
  have hr_delta : IsDeltaMap p.val r := isDeltaMap_quotient_mk hstable
  let incP : P →+* Esub := i.codRestrict Esub (fun a =>
    Subalgebra.algebraMap_mem Ealg ⟨i a, ⟨algebraMap P (Localization M) a, hiM a⟩⟩)
  let cP : P →+* Tsub := r.comp incP
  have hqInt_Tsub : cP (algebraMap S P (qInt p.val)) = (p.val : Tsub) := by
    have hq : (cP.comp (algebraMap S P)) Polynomial.X = 1 := sub_eq_zero.mp (by
      have hh : (cP.comp (algebraMap S P)) h = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self hE)
      simpa only [h, map_sub, map_one] using hh)
    change (cP.comp (algebraMap S P)) (qInt p.val) = (p.val : Tsub)
    simp only [qInt_eq_sum, map_sum, map_pow, hq, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_one]
  let b (s : Set.Iio xs.length) : Tsub := r ⟨frac s, hfrac_mem s⟩
  have hbase (s : Set.Iio xs.length) :
      frobenius p.val Tsub (cA (xA s)) = (p.val : Tsub) * b s := by
    let xsE : Esub := ⟨ιAway (xs.get ⟨s.1, s.2⟩), Subalgebra.algebraMap_mem Ealg (toPsub (xs.get ⟨s.1, s.2⟩))⟩
    have hm : incP (algebraMap S P (qInt p.val)) * ⟨frac s, hfrac_mem s⟩ =
        frobenius p.val Esub xsE := by
      apply Subtype.ext
      have hf : (frobenius p.val Esub xsE : Fg) = frobenius p.val Fg xsE.val :=
        RingHom.congr_fun (isDeltaMap_subtype_subring Esub hδ_Esub).comp_frobenius xsE
      change i (algebraMap S P (qInt p.val)) * frac s = (frobenius p.val Esub xsE : Fg)
      rw [hf]
      exact hfrac_mul s
    have hmr := congrArg r hm
    have hfr : r (frobenius p.val Esub xsE) = frobenius p.val Tsub (r xsE) :=
      RingHom.congr_fun hr_delta.comp_frobenius xsE
    rw [map_mul, show r (incP (algebraMap S P (qInt p.val))) = (p.val : Tsub) from hqInt_Tsub,
      hfr] at hmr
    exact hmr.symm
  let w (s : Set.Iio xs.length) (n : ℕ) : Tsub :=
    (divisions (p := p.val) (cA (xA s)) (b s) (n + 1)).1
  let G := MvPolynomial.eval₂Hom cA (fun k : Set.Iio xs.length × ℕ => w k.1 k.2)
  refine ⟨w, fun s => (divisions_spec _ _ (hbase s) 0).2,
    fun s n => (divisions_spec _ _ (hbase s) (n + 1)).2, ?_⟩
  have hw (s : Set.Iio xs.length) (n : ℕ) : w s n ∈ G.range :=
    ⟨MvPolynomial.X (s, n), MvPolynomial.eval₂Hom_X' ..⟩
  have hcoeffA (a : A) : cA a ∈ G.range := ⟨MvPolynomial.C a, MvPolynomial.eval₂Hom_C ..⟩
  have hPsub_mem (y : Psub) : r ⟨y.val, Subalgebra.algebraMap_mem Ealg y⟩ ∈ G.range :=
    hcoeffA (Ideal.Quotient.mk (Ideal.span {hPsub}) y)
  have hb (s : Set.Iio xs.length) : b s ∈ G.range := by
    let xsP : Psub := toPsub (xs.get ⟨s.1, s.2⟩)
    let xsE : Esub := ⟨xsP.val, Subalgebra.algebraMap_mem Ealg xsP⟩
    have he' : b s = w s 0 + r (delta p.val xsE) := by
      change b s = (b s - delta p.val (r xsE)) + r (delta p.val xsE)
      rw [hr_delta.map_delta, sub_add_cancel]
    rw [he']
    have hdx_eq : delta p.val xsE =
        ⟨delta p.val xsP.val, Subalgebra.algebraMap_mem Ealg
          ⟨delta p.val xsP.val, orbitBaseSubring_delta_stable L p g xsP.val xsP.property⟩⟩ :=
      Subtype.ext (coe_delta_subring Esub hδ_Esub xsE)
    have hdx : r (delta p.val xsE) ∈ G.range := by
      rw [hdx_eq]
      exact hPsub_mem ⟨delta p.val xsP.val, orbitBaseSubring_delta_stable L p g xsP.val xsP.property⟩
    exact G.range.add_mem (hw s 0) hdx
  have hβ (s : Set.Iio xs.length) (n : ℕ) :
      (divisions (p := p.val) (cA (xA s)) (b s) n).2 ∈ G.range := by
    induction n with
    | zero => exact hb s
    | succ n ih =>
      exact G.range.mul_mem (G.range.pow_mem (natCast_mem G.range _) _) (G.range.pow_mem ih _)
  have hδ_G (z : Tsub) (hz : z ∈ G.range) : delta p.val z ∈ G.range := by
    obtain ⟨v, rfl⟩ := hz
    induction v using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {hPsub}) a
      rw [MvPolynomial.eval₂Hom_C]
      change delta p.val (r ⟨y.val, Subalgebra.algebraMap_mem Ealg y⟩) ∈ G.range
      rw [← hr_delta.map_delta]
      have hdy_eq : delta p.val (⟨y.val, Subalgebra.algebraMap_mem Ealg y⟩ : Esub) =
          ⟨delta p.val y.val, Subalgebra.algebraMap_mem Ealg
            ⟨delta p.val y.val, orbitBaseSubring_delta_stable L p g y.val y.property⟩⟩ :=
        Subtype.ext (coe_delta_subring Esub hδ_Esub _)
      rw [hdy_eq]
      exact hPsub_mem ⟨delta p.val y.val, orbitBaseSubring_delta_stable L p g y.val y.property⟩
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, delta_add]
      exact G.range.add_mem (G.range.add_mem h₁ h₂) ⟨_, map_addCorrection G v₁ v₂⟩
    | mul_X v k ih =>
      obtain ⟨s, n⟩ := k
      have hd : delta p.val (w s n) ∈ G.range := by
        have he' : w s (n + 1) =
            (divisions (p := p.val) (cA (xA s)) (b s) (n + 1)).2 - delta p.val (w s n) := rfl
        rw [show delta p.val (w s n) =
            (divisions (p := p.val) (cA (xA s)) (b s) (n + 1)).2 - w s (n + 1) by rw [he']; abel]
        exact G.range.sub_mem (hβ s (n + 1)) (hw s (n + 1))
      rw [map_mul, show G (MvPolynomial.X (s, n)) = w s n from MvPolynomial.eval₂Hom_X' .., delta_mul]
      exact G.range.add_mem (G.range.add_mem (G.range.mul_mem (G.range.pow_mem ⟨_, rfl⟩ _) hd)
        (G.range.mul_mem (G.range.pow_mem (hw s n) _) ih))
        (G.range.mul_mem (G.range.mul_mem (natCast_mem G.range _) ih) hd)
  intro z
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {hE}) z
  have hy_gen : y ∈ Egen := hEsub_le_Egen hy
  have hmem : ∀ w' (hw' : w' ∈ Egen),
      ∃ hE' : w' ∈ Esub, r ⟨w', hE'⟩ ∈ G.range := by
    intro w' hw'
    refine Algebra.adjoin_induction (p := fun y' _ => ∃ hE' : y' ∈ Esub, r ⟨y', hE'⟩ ∈ G.range)
      ?_ ?_ ?_ ?_ hw'
    · rintro _ ⟨s, j, rfl⟩
      induction j with
      | zero => exact ⟨hfrac_mem s, hb s⟩
      | succ j ih =>
        obtain ⟨hE', hr'⟩ := ih
        have hE'' : (delta p.val)^[j + 1] (frac s) ∈ Esub := by
          rw [Function.iterate_succ_apply']
          exact hδ_Esub _ hE'
        refine ⟨hE'', ?_⟩
        have heq : (⟨(delta p.val)^[j + 1] (frac s), hE''⟩ : Esub) =
            delta p.val ⟨(delta p.val)^[j] (frac s), hE'⟩ :=
          Subtype.ext ((Function.iterate_succ_apply' _ _ _).trans
            (coe_delta_subring Esub hδ_Esub ⟨(delta p.val)^[j] (frac s), hE'⟩).symm)
        rw [heq, hr_delta.map_delta]
        exact hδ_G _ hr'
    · intro u
      exact ⟨Subalgebra.algebraMap_mem Ealg u, hPsub_mem u⟩
    · rintro y₁ y₂ _ _ ⟨h₁, r₁⟩ ⟨h₂, r₂⟩
      refine ⟨Esub.add_mem h₁ h₂, ?_⟩
      change r (⟨y₁, h₁⟩ + ⟨y₂, h₂⟩) ∈ G.range
      rw [map_add]
      exact G.range.add_mem r₁ r₂
    · rintro y₁ y₂ _ _ ⟨h₁, r₁⟩ ⟨h₂, r₂⟩
      refine ⟨Esub.mul_mem h₁ h₂, ?_⟩
      change r (⟨y₁, h₁⟩ * ⟨y₂, h₂⟩) ∈ G.range
      rw [map_mul]
      exact G.range.mul_mem r₁ r₂
  obtain ⟨_, hr'⟩ := hmem y hy_gen
  exact hr'

end FractionChart

section FractionSaturation

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. On a chart with relatively regular kernel
equations, multiplication by the residue characteristic is injective in the
local ring of the corresponding actual-fraction factor modulo h. -/
private theorem fraction_chart_prime_regular (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (p : Nat.Primes) :
    let T := trunc (CommAlgCat.of P (U.toAmbient.Ef U.J p)) 1
    ∀ (m : Ideal T) [m.IsMaximal], (p.val : T) ∈ m →
      ∀ (g : P), algebraMap P T g ∉ m → ∀ xs : List (Localization.Away g),
      Ideal.ofList xs = U.J.map (algebraMap P (Localization.Away g)) →
      RelativelyRegular (Localization.Away g) xs → IsRegular (p.val : Localization.AtPrime m) := by
  intro T m hm hp g hg xs he hr
  let L := U.toAmbient
  let M := orbitDenoms L p g
  let N := orbitJoint L p g
  let Fg := Localization N
  let Psub := orbitBaseSubring L p g
  let := Psub.subtype.toAlgebra
  let Esub : Subring Fg := (Algebra.adjoin Psub (orbitFromF L p g '' (L.Ef U.J p : Set _))).toSubring
  let hPsub : Psub := ⟨algebraMap P Fg (algebraMap S P h),
    ⟨algebraMap P (Localization M) (algebraMap S P h), orbitFromM_coeff L p g _⟩⟩
  let hE : Esub := ⟨hPsub.val, Subalgebra.algebraMap_mem _ hPsub⟩
  let A := Psub ⧸ Ideal.span {hPsub}
  let Tsub := Esub ⧸ Ideal.span {hE}
  let toPsub : Localization.Away g →+* Psub :=
    (orbitFromM L p g).rangeRestrict.comp
      (IsLocalization.map (Localization M) (RingHom.id P)
        (show Submonoid.powers g ≤ M.comap (RingHom.id P) from
          Submonoid.powers_le.mpr (mem_orbitDenoms_self L p g)))
  let cA : A →+* Tsub := Ideal.quotientMap _ (Subring.inclusion (show Psub ≤ Esub from fun z hz =>
    Subalgebra.algebraMap_mem _ (⟨z, hz⟩ : Psub))) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.mem_span_singleton.mpr ⟨⟨b.val, Subalgebra.algebraMap_mem _ b⟩, rfl⟩)
  let xA : Set.Iio xs.length → A := fun s =>
    Ideal.Quotient.mk (Ideal.span {hPsub}) (toPsub (xs.get ⟨s.1, s.2⟩))
  -- 1. Orbit denominators avoid m and N ≤ nonZeroDivisors P.
  have hM_avoid : M ≤ m.primeCompl.comap (algebraMap P T) :=
    orbitDenoms_avoid_prime L p (algebraMap P T) m hp g hg
  obtain ⟨n₀, ⟨ePoly⟩⟩ := poly
  let : IsDomain P := ePoly.symm.toRingEquiv.toMulEquiv.isDomain _
  have hN_nzd : N ≤ nonZeroDivisors P := by
    rw [show N = L.denoms p ⊔ M from rfl, sup_le_iff]
    constructor
    · intro x hx
      apply mem_nonZeroDivisors_of_ne_zero
      intro hx0
      have hinj := polynomial_denoms_regular L ⟨n₀, ⟨ePoly⟩⟩ p
      have h0 : algebraMap P (Localization (L.denoms p)) 0 = algebraMap P _ 1 := by
        have hu : IsUnit (algebraMap P (Localization (L.denoms p)) x) :=
          IsLocalization.map_units (Localization (L.denoms p)) (⟨x, hx⟩ : L.denoms p)
        rw [hx0, map_zero] at hu
        obtain ⟨u, hu⟩ := hu
        rw [map_zero, map_one, ← zero_mul (↑u⁻¹ : Localization (L.denoms p)), ← hu, Units.mul_inv]
      exact zero_ne_one (hinj h0)
    · intro x hx
      apply mem_nonZeroDivisors_of_ne_zero
      intro hx0
      have hnot := hM_avoid hx
      change algebraMap P T x ∉ m at hnot
      rw [hx0, map_zero] at hnot
      exact hnot m.zero_mem
  -- 2. Flatness of A over ℤ, regularity of p in A, and Koszul regularity of xA mod p.
  obtain ⟨⟨eA⟩, eBp, heBp⟩ := orbitBase_quotient_properties L p g hN_nzd
  let P₀ := trunc (CommAlgCat.of P P) 1
  have : Algebra.Smooth S P := Algebra.Smooth.of_equiv ePoly
  have : Algebra.Smooth ℤ P₀ := RingHom.smooth_algebraMap.mp (special_base_smooth (A := P))
  let M₀ := M.map (algebraMap P P₀).toMonoidHom
  have : Module.Flat P₀ (Localization M₀) := IsLocalization.flat _ M₀
  have : Module.Flat ℤ (Localization M₀) := Module.Flat.trans ℤ P₀ (Localization M₀)
  have hA_flat : Module.Flat ℤ A := Module.Flat.of_linearEquiv eA.toIntAlgEquiv.toLinearEquiv
  have hpA : IsRegular (p.val : A) := by
    apply isLeftRegular_iff_isRegular.mp
    have hreg := Module.Flat.isSMulRegular_of_isRegular (M := A)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℤ) ≠ 0))
    simpa only [IsLeftRegular, IsSMulRegular, zsmul_eq_mul, Int.cast_natCast] using hreg
  have hkoszul : ∀ k (hk : ∀ i : Fin k, i.val ∈ Set.Iio xs.length),
      Koszul.IsKoszulRegular (fun i : Fin k =>
        Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (xA ⟨i.val, hk i⟩)) := by
    intro k hk
    have hreg_Bp := weaklyRegular_mod_h_prime p xs hr
    have hreg_Ap := (Koszul.isWeaklyRegular_ringEquiv eBp _).mp hreg_Bp
    rw [List.map_map] at hreg_Ap
    let fAp : Localization.Away g →+* (A ⧸ Ideal.span {(p.val : A)}) :=
      (Ideal.Quotient.mk (Ideal.span {(p.val : A)})).comp
        ((Ideal.Quotient.mk (Ideal.span {hPsub})).comp toPsub)
    have hmap_eq : xs.map (⇑eBp ∘ ⇑((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _))) =
        xs.map fAp := by
      apply List.map_congr_left
      intro y _
      exact heBp y
    rw [hmap_eq] at hreg_Ap
    have htake : RingTheory.Sequence.IsWeaklyRegular (A ⧸ Ideal.span {(p.val : A)})
        ((xs.map fAp).take k) :=
      ((RingTheory.Sequence.isWeaklyRegular_append_iff _ ((xs.map fAp).take k)
        ((xs.map fAp).drop k)).mp (by rw [List.take_append_drop]; exact hreg_Ap)).1
    have hkn : k ≤ xs.length := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k' => exact hk ⟨k', Nat.lt_succ_self k'⟩
    have hofFn : (xs.map fAp).take k =
        List.ofFn (fun i : Fin k => Ideal.Quotient.mk (Ideal.span {(p.val : A)}) (xA ⟨i.val, hk i⟩)) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_map, List.length_ofFn, min_eq_left hkn]
      · intro i hi₁ hi₂
        simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn]
        rfl
    rw [hofFn] at htake
    apply (Koszul.isKoszulRegularOn_self_iff _).mp
    exact (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular
      (M := A ⧸ Ideal.span {(p.val : A)})).1 htake
  -- 3. Rational evaluation map k : Tsub →+* ℚ ⊗[ℤ] A with k.comp cA injective.
  let Q := ℚ ⊗[ℤ] A
  let incl : A →+* Q := Algebra.TensorProduct.includeRight.toRingHom
  have hincl_inj : Function.Injective incl := Module.Flat.tensorProduct_mk_injective ℤ A ℚ
  let jP : P →+* Q := incl.comp ((Ideal.Quotient.mk (Ideal.span {hPsub})).comp
    ((orbitFromM L p g).rangeRestrict.comp (algebraMap P (Localization M))))
  have hjP_h : jP (algebraMap S P h) = 0 := by
    have heq : (orbitFromM L p g).rangeRestrict (algebraMap P (Localization M) (algebraMap S P h)) =
        hPsub := Subtype.ext (orbitFromM_coeff L p g (algebraMap S P h))
    change incl (Ideal.Quotient.mk (Ideal.span {hPsub})
      ((orbitFromM L p g).rangeRestrict (algebraMap P (Localization M) (algebraMap S P h)))) = 0
    rw [heq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self hPsub), map_zero]
  have hjP_units : ∀ s : N, IsUnit (jP s) := by
    have hle : N ≤ (IsUnit.submonoid Q).comap jP.toMonoidHom := by
      rw [show N = L.denoms p ⊔ M from rfl, sup_le_iff]
      refine ⟨fun x hx => rational_denoms_are_units L p jP ⟨1, by rw [pow_one]; exact hjP_h⟩ ⟨x, hx⟩, ?_⟩
      intro x hx
      exact (IsLocalization.map_units (Localization M) (⟨x, hx⟩ : M)).map
        (incl.comp ((Ideal.Quotient.mk (Ideal.span {hPsub})).comp (orbitFromM L p g).rangeRestrict))
    exact fun s => hle s.property
  let kFg : Fg →+* Q := IsLocalization.lift (M := N) hjP_units
  let kTsub : Tsub →+* Q := Ideal.Quotient.lift _ (kFg.comp Esub.subtype) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    change kFg (algebraMap P Fg (algebraMap S P h)) * _ = 0
    rw [IsLocalization.lift_eq, hjP_h, zero_mul])
  have hk_comp : kTsub.comp cA = incl := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    rintro ⟨_, y, rfl⟩
    change kFg (orbitFromM L p g y) =
      incl (Ideal.Quotient.mk (Ideal.span {hPsub}) ((orbitFromM L p g).rangeRestrict y))
    have hcompM : kFg.comp (orbitFromM L p g) =
        incl.comp ((Ideal.Quotient.mk (Ideal.span {hPsub})).comp (orbitFromM L p g).rangeRestrict) := by
      apply IsLocalization.ringHom_ext M
      apply RingHom.ext
      intro a
      change kFg (orbitFromM L p g (algebraMap P (Localization M) a)) = jP a
      rw [orbitFromM_coeff, IsLocalization.lift_eq]
    exact RingHom.congr_fun hcompM y
  -- 4. Apply cancel_divisionIdeal and division_quotient_embedding to get IsRegular (p.val : Tsub).
  obtain ⟨hclear, w, h₀, hw, hsurj⟩ := orbitFraction_division_presentation U p g xs he
  have hsat := PrimePowerPresentation.cancel_divisionIdeal (IsLowerSet.Iio xs.length)
    p.val p.property.pos hpA xA hkoszul
  obtain ⟨eTsub, -, -⟩ := PrimePowerPresentation.division_quotient_embedding
    p.val xA cA w h₀ hw hsurj kTsub (hk_comp ▸ hincl_inj) hsat
  have hp_V : IsRegular (p.val : MvPolynomial (Set.Iio xs.length × ℕ) A ⧸
      PrimePowerPresentation.divisionIdeal p.val xA) := by
    apply isLeftRegular_iff_isRegular.mp
    intro a b hab
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    apply hsat
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_natCast, mul_sub, sub_eq_zero]
    exact hab
  have hp_Tsub : IsRegular (p.val : Tsub) := by
    apply isLeftRegular_iff_isRegular.mp
    intro a b hab
    apply eTsub.symm.injective
    apply hp_V.left
    have h' := congrArg eTsub.symm hab
    simpa only [map_mul, map_natCast] using h'
  -- 5. Descend p-regularity from Tsub to Localization.AtPrime m.
  have hF_inj : Function.Injective (orbitFromF L p g) :=
    localization_map_injective_of_le_nzd
      (show L.denoms p ≤ N.comap (RingHom.id P) from le_sup_left) hN_nzd
  let jE : L.Ef U.J p →+* Esub :=
    ((orbitFromF L p g).comp (L.Ef U.J p).val.toRingHom).codRestrict Esub
      (fun a => Algebra.subset_adjoin ⟨a.val, a.property, rfl⟩)
  let ψ : T →+* Tsub := Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {hE})).comp jE) (by
    intro x hx
    rw [level, pow_one] at hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    have hh : jE (algebraMap P (L.Ef U.J p) (algebraMap S P h)) = hE :=
      Subtype.ext (orbitFromF_coeff L p g (algebraMap S P h))
    change Ideal.Quotient.mk (Ideal.span {hE}) (jE (algebraMap P (L.Ef U.J p) (algebraMap S P h))) * _ = 0
    rw [hh, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self hE), zero_mul])
  have hψ_ker : ∀ x : T, ψ x = 0 → ∃ s : M, algebraMap P T s * x = 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmem : jE a ∈ Ideal.span {hE} := Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨a', s, ha'⟩ := hclear b.val b.property
    refine ⟨s, ?_⟩
    have hEqE : algebraMap P (L.Ef U.J p) s * a =
        algebraMap P (L.Ef U.J p) (algebraMap S P h) * a' := by
      apply Subtype.ext
      apply hF_inj
      have hb_val : orbitFromF L p g a.val = algebraMap P Fg (algebraMap S P h) * b.val :=
        congrArg Subtype.val hb
      have hiF (z : P) : orbitFromF L p g (algebraMap P (Localization (L.denoms p)) z) =
          algebraMap P Fg z := orbitFromF_coeff L p g z
      change orbitFromF L p g (algebraMap P _ s.val * a.val) =
        orbitFromF L p g (algebraMap P _ (algebraMap S P h) * a'.val)
      rw [map_mul, map_mul, hiF, hiF, hb_val, ← ha']
      ring
    change reduction (CommAlgCat.of P (L.Ef U.J p)) 1 (algebraMap P (L.Ef U.J p) s) *
      reduction (CommAlgCat.of P (L.Ef U.J p)) 1 a = 0
    rw [← map_mul, hEqE, map_mul]
    change algebraMap P T (algebraMap S P h) * _ = 0
    rw [coeff_h_trunc, zero_mul]
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  apply sub_eq_zero.mp
  let z := x - y
  have hz : (p.val : Localization.AtPrime m) * z = 0 := by
    change (p.val : Localization.AtPrime m) * x = (p.val : Localization.AtPrime m) * y at hxy
    change (p.val : Localization.AtPrime m) * (x - y) = 0
    rw [mul_sub, hxy, sub_self]
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl z
  have hpa : algebraMap T (Localization.AtPrime m) ((p.val : T) * a) = 0 := by
    rw [map_mul, map_natCast, ← hs, ← mul_assoc, hz, zero_mul]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) _).mp hpa
  have hψt : ψ (t.val * a) = 0 := by
    apply hp_Tsub.left
    change (p.val : Tsub) * ψ (t.val * a) = (p.val : Tsub) * 0
    rw [mul_zero]
    have h' := congrArg ψ ht
    rw [map_mul, map_mul, map_natCast, map_zero] at h'
    rw [map_mul, ← mul_assoc, mul_comm (p.val : Tsub), mul_assoc]
    exact h'
  obtain ⟨u, hu⟩ := hψ_ker (t.val * a) hψt
  have hut : algebraMap P T u * t.val ∈ m.primeCompl :=
    m.primeCompl.mul_mem (hM_avoid u.property) t.property
  have ha0 : algebraMap T (Localization.AtPrime m) a = 0 :=
    (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) a).mpr
      ⟨⟨algebraMap P T u * t.val, hut⟩, by simpa only [mul_assoc] using hu⟩
  have hsz : algebraMap T (Localization.AtPrime m) s * (x - y) = 0 := by
    rw [mul_comm]
    exact hs.trans ha0
  exact ((IsLocalization.map_units (Localization.AtPrime m) s).mul_right_eq_zero).mp hsz

private theorem fraction_prime_regular (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (p : Nat.Primes) :
    let T := trunc (CommAlgCat.of P (U.toAmbient.Ef U.J p)) 1
    IsRegular (p.val : T) := by
  intro T
  apply isLeftRegular_iff_isRegular.mp
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro m hm
  let k := algebraMap T (Localization.AtPrime m)
  have hr : IsRegular (p.val : Localization.AtPrime m) := by
    by_cases hp : (p.val : T) ∈ m
    · let t : PrimeSpectrum P := ⟨m.comap (algebraMap P T), inferInstance⟩
      obtain ⟨w, h₀, hw, -⟩ := divided_fraction_generators U.toAmbient U.J p
      have ht : U.J ≤ t.asIdeal := by
        intro x hx
        change algebraMap P T x ∈ m
        apply hm.isPrime.mem_of_pow_mem p.val
        rw [← h₀ ⟨x,hx⟩, hw]
        exact m.mul_mem_right _ hp
      obtain ⟨g, hg, xs, he, hr⟩ := polynomial_local_equations U poly t ht
      exact fraction_chart_prime_regular U poly p m hp g hg xs he hr
    · have hu := IsLocalization.map_units (Localization.AtPrime m)
        (⟨(p.val : T), hp⟩ : m.primeCompl)
      simpa only [map_natCast] using hu.isRegular
  change k (a-b) = 0
  rw [map_sub, sub_eq_zero]
  apply hr.left
  have he := congrArg k hab
  simpa only [map_mul, map_natCast] using he

-- Every denominator actually needed by a delta iterate specializes to a power of p.
private theorem prime_fraction_clear (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    let E := CommAlgCat.of P (L.Ef J p)
    let T := trunc E 1
    ∀ x : T, ∃ (n : ℕ) (a : P), (p.val : T)^n * x = algebraMap P T a := by
  intro E T x
  let c := algebraMap P T
  have he : deltaDenoms L p ≤ (Submonoid.powers (p.val : T)).comap c := by
    rw [deltaDenoms, sup_le_iff, Submonoid.powers_le, Submonoid.closure_le]
    refine ⟨by simpa only [Submonoid.mem_comap, map_natCast] using Submonoid.mem_powers (p.val : T), ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (adams_denominator_sub_prime L p j)
    have hz := congrArg c ha
    rw [map_sub, map_mul, show c (algebraMap S P h) = 0 from coeff_h_trunc E, zero_mul,
      sub_eq_zero, map_natCast] at hz
    change c _ ∈ Submonoid.powers (p.val : T)
    rw [hz]
    exact Submonoid.mem_powers _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (algebraMap P E (algebraMap S P h)) 1) x
  obtain ⟨a, d, hd⟩ := fraction_clears_delta_denoms L J p x
  obtain ⟨n, hn⟩ := he d.property
  refine ⟨n, a, ?_⟩
  change (p.val : T)^n * reduction E 1 x = c a
  rw [show (p.val : T)^n = c d from hn, mul_comm]
  exact ((map_mul (reduction E 1) x (algebraMap P E d)).symm.trans (congrArg (reduction E 1) hd))

private theorem prime_fraction_injective (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (p : Nat.Primes) :
    let E := CommAlgCat.of P (U.toAmbient.Ef U.J p)
    let T := trunc E 1
    let P₀ := trunc (CommAlgCat.of P P) 1
    ∀ (f : T →+* ℚ ⊗[ℤ] P₀), f.comp (algebraMap P T) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀) →
      Function.Injective (primeEvaluation p f) := by
  intro E T P₀ f hf
  obtain ⟨n, ⟨e⟩⟩ := poly
  have : Algebra.Smooth S P := Algebra.Smooth.of_equiv e
  have : Algebra.Smooth ℤ P₀ := RingHom.smooth_algebraMap.mp (special_base_smooth (A := P))
  let j : P₀ →+* ℚ ⊗[ℤ] P₀ := Algebra.TensorProduct.includeRight.toRingHom
  have hj : Function.Injective j := Module.Flat.tensorProduct_mk_injective ℤ P₀ ℚ
  have hr := fraction_prime_regular U ⟨n, ⟨e⟩⟩ p
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨m, a, he⟩ := prime_fraction_clear U.toAmbient U.J p x
    have ha : algebraMap P P₀ a = 0 := by
      apply hj
      rw [map_zero]
      change (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀)) a = 0
      rw [← hf]
      change f (algebraMap P T a) = 0
      rw [← he, map_mul, hx, mul_zero]
    let k := truncMap (T := CommAlgCat.of P P) (T' := E) (Algebra.ofId P E) 1
    apply (hr.pow m).left
    change (p.val : T)^m * x = (p.val : T)^m * 0
    rw [he, mul_zero, ← k.commutes a, ha, map_zero]
  apply (IsLocalization.injective_iff_map_algebraMap_eq (primeDenoms p T) _).mpr
  intro x y
  refine ⟨congrArg _, fun hh => congrArg (algebraMap T _) (hi ?_)⟩
  simpa only [primeEvaluation_coeff] using hh

end FractionSaturation

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The locally regular polynomial case of
B/hB ≃ C, using actual fractions without any global generating list. -/
theorem local_integral_fiber (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    Nonempty (trunc (U.toAmbient.Bf U.J) 1 ≃ₐ[P] U.C) := by
  let L := U.toAmbient
  let B := L.Bf U.J
  let T := trunc B 1
  let P₀ := trunc (CommAlgCat.of P P) 1
  let Q := ℚ ⊗[ℤ] P₀
  let j : P →+* Q := Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap P P₀)
  let : Algebra P Q := j.toAlgebra
  obtain ⟨b, hb⟩ := exists_fraction_trunc_lift L U.J 1 j (by
    change Algebra.TensorProduct.includeRight (algebraMap P P₀ (algebraMap S P h)) ^ 1 = 0
    rw [coeff_h_trunc, map_zero, zero_pow one_ne_zero])
  obtain ⟨c, hc, hc'⟩ := local_integral_fiber_embedding U poly
  let F : T →ₐ[P] Q := { b with commutes' := hb }
  let G : U.C →ₐ[P] Q := { c with commutes' := RingHom.congr_fun hc' }
  have hfg : U.J.FG := by
    obtain ⟨n, ⟨e⟩⟩ := poly
    have := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
    exact IsNoetherian.noetherian _
  have hp (p : Nat.Primes) : Function.Injective (primeEvaluation p b) ∧
      (primeEvaluation p b).range = (primeEvaluation p c).range := by
    let E := CommAlgCat.of P (L.Ef U.J p)
    let i := truncMap (T := E) (T' := B) (L.includeFraction U.J p) 1
    let k := atPrimeMap p i.toRingHom
    let f := b.comp i.toRingHom
    have hk : Function.Bijective k := prime_fraction_inclusion_bijective L U.J p (polynomial_denoms_regular L poly)
    have hcoeff : f.comp (algebraMap P (trunc E 1)) = j := RingHom.ext fun a =>
      (congrArg b (i.commutes a)).trans (hb a)
    have hinj : Function.Injective (primeEvaluation p f) := prime_fraction_injective U poly p f hcoeff
    have him := prime_fraction_image U p hfg f c (hcoeff.trans hc'.symm)
    have he : (primeEvaluation p b).comp k = primeEvaluation p f := primeEvaluation_comp p _ _
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := hk.2 x
      obtain ⟨y, rfl⟩ := hk.2 y
      exact congrArg k (hinj (by rw [← he]; exact hxy))
    · rw [← him, ← he]
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := hk.2 x
        exact ⟨y, rfl⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨k y, rfl⟩
  have hbij := injective_of_prime_evaluation b fun p => (hp p).1
  have he : F.range = G.range := by
    apply SetLike.ext
    intro z
    change z ∈ b.range ↔ z ∈ c.range
    exact ⟨fun hz => range_le_of_prime_evaluation b c (fun p => (hp p).2.le) hz,
      fun hz => range_le_of_prime_evaluation c b (fun p => (hp p).2.ge) hz⟩
  exact ⟨((AlgEquiv.ofInjective F hbij).trans (Subalgebra.equivOfEq _ _ he)).trans
    (AlgEquiv.ofInjective G hc).symm⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Injectivity of multiplication by h on
the fractional tensor product in the locally regular polynomial case. -/
theorem local_h_regular_B (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    Function.Injective (algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P h) * ·) := by
  let L := U.toAmbient
  let J := U.J
  let B := L.Bf J
  let t := algebraMap S P h
  suffices H : ∀ x : B, algebraMap P B t * x = 0 → x = 0 by
    intro x y hxy
    change algebraMap P B t * x = algebraMap P B t * y at hxy
    exact sub_eq_zero.mp (H (x - y) (by rw [mul_sub, hxy, sub_self]))
  intro x hx
  by_contra hne
  -- A maximal ideal containing the annihilator detects a nonzero element.
  let I : Ideal P := (LinearMap.toSpanSingleton P B x).ker
  have hI : I ≠ ⊤ := (Ideal.ne_top_iff_one I).mpr (by
    intro h1
    exact hne ((LinearMap.toSpanSingleton_apply_one P B x).symm.trans h1))
  obtain ⟨m, hm, hle⟩ := I.exists_le_maximal hI
  let : m.IsPrime := hm.isPrime
  let N := m.primeCompl.map (algebraMap P B).toMonoidHom
  let B' := Localization N
  have hzero : algebraMap B B' x = 0 := by
    apply h_regular_at_coeff_prime L J m (polynomial_denoms_regular L poly)
    change algebraMap B B' (algebraMap P B t) * algebraMap B B' x =
      algebraMap B B' (algebraMap P B t) * 0
    rw [← map_mul, hx, map_zero, mul_zero]
  obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff N B' x).mp hzero
  obtain ⟨a, ha, he⟩ := b.property
  change algebraMap P B a = b.val at he
  rw [← he] at hb
  apply ha
  apply hle
  simpa only [I, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Algebra.smul_def] using hb

section CompletionRegularity

private theorem completion_mul_injective {A : Type*} [CommRing A] {t : A}
    (ht : Function.Injective (t * ·)) :
    Function.Injective (algebraMap A (AdicCompletion (Ideal.span {t}) A) t * ·) := by
  let I : Ideal A := Ideal.span {t}
  let t' := algebraMap A (AdicCompletion I A) t
  suffices H : ∀ x : AdicCompletion I A, t' * x = 0 → x = 0 by
    intro x y hxy
    change t' * x = t' * y at hxy
    exact sub_eq_zero.mp (H (x - y) (by rw [mul_sub, hxy, sub_self]))
  intro x hx
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n+1) x)
  have hat := congrArg (AdicCompletion.evalₐ I (n+1)) hx
  change AdicCompletion.evalₐ I (n+1) (algebraMap A _ t * x) = _ at hat
  rw [map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, ← ha, ← map_mul,
    map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow] at hat
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hat
  have ha' : a = t ^ n * b := ht (by
    change t * a = t * (t ^ n * b)
    rw [← Algebra.algebraMap_self_apply (R := A) t, hb, pow_succ', mul_assoc,
      Algebra.algebraMap_self_apply])
  have hz : Ideal.Quotient.mk (I ^ n) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr ⟨b, ha'⟩)
  rw [← completion_eval_factor I n.le_succ x, ← ha, map_zero]
  exact hz

end CompletionRegularity

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Injectivity of multiplication by h on
the completion in the locally regular polynomial case. -/
theorem local_h_regular_D (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    Function.Injective (algebraMap P (completed (U.toAmbient.Bf U.J)) (algebraMap S P h) * ·) :=
  by
    exact completion_mul_injective (local_h_regular_B U poly)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Reduction from the completed fractional
algebra to C in the locally regular polynomial case. -/
def Presentation.localRho (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    completed (U.toAmbient.Bf U.J) →+* U.C :=
  let e := AlgEquiv.ofBijective _ (local_completion_trunc U poly 0)
  (e.symm.trans (Classical.choice (local_integral_fiber U poly))).toRingHom.comp
    (reduction (completed (U.toAmbient.Bf U.J)) 1)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The projection to C factors through the
special-fibre isomorphism of the completed fractional algebra. -/
theorem Presentation.localRho_factors (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    ∃ e : trunc (completed (U.toAmbient.Bf U.J)) 1 ≃ₐ[P] U.C,
      U.localRho poly = e.toRingHom.comp (reduction (completed (U.toAmbient.Bf U.J)) 1) := by
  let e := AlgEquiv.ofBijective _ (local_completion_trunc U poly 0)
  exact ⟨e.symm.trans (Classical.choice (local_integral_fiber U poly)), rfl⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The local-case augmentation is the
composite through the integral fibre and the ordinary PD augmentation. -/
@[expose] def Presentation.localAugmentation (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    completed (U.toAmbient.Bf U.J) →+* R ⧸ level (algebraMap S R h) 1 :=
  U.specialAug.comp (U.localRho poly)

variable {P' : Type*} [CommRing P'] [Algebra S P']
variable {P'' : Type*} [CommRing P''] [Algebra S P'']

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. A Λ-map over the toric base carrying the
enlarged source ideal into the enlarged target ideal. -/
structure PresentationMap (L : Ambient P) (J : Ideal P) (L' : Ambient P') (J' : Ideal P')
    extends PreLambdaHom L.lambda L'.lambda where
  over : ∀ s : S, toRingHom (algebraMap S P s) = algebraMap S P' s
  carries : Set.MapsTo toRingHom (J ⊔ Ideal.span {algebraMap S P h} : Ideal P)
    (J' ⊔ Ideal.span {algebraMap S P' h} : Ideal P')

variable {L : Ambient P} {J : Ideal P} {L' : Ambient P'} {J' : Ideal P'}
variable {L'' : Ambient P''} {J'' : Ideal P''}

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Identity Λ-map of a presentation. -/
@[expose] def PresentationMap.id (L : Ambient P) (J : Ideal P) : PresentationMap L J L J where
  toPreLambdaHom := PreLambdaHom.id _
  over _ := by simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]
  carries := by simpa only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id] using Set.mapsTo_id _

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Composition uses the ordinary composition of Λ-maps. -/
@[expose] def PresentationMap.comp (g : PresentationMap L' J' L'' J'') (f : PresentationMap L J L' J') :
    PresentationMap L J L'' J'' where
  toPreLambdaHom := g.toPreLambdaHom.comp f.toPreLambdaHom
  over s := by
    simpa only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply] using
      (congrArg g.toRingHom (f.over s)).trans (g.over s)
  carries := by
    simpa only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_comp] using g.carries.comp f.carries

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. A Λ-map preserves each prime's denominators. -/
theorem PresentationMap.maps_denoms (f : PresentationMap L J L' J') (p : Nat.Primes) :
    L.denoms p ≤ (L'.denoms p).comap f.toRingHom.toMonoidHom := by
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    apply (le_sup_left : _ ≤ L'.denoms p)
    exact ⟨z, hz, (map_intCast f.toRingHom z).symm⟩
  · rintro _ ⟨j, rfl⟩
    have hcomm : Function.Semiconj f.toRingHom (L.lambda.adams p.val)
        (L'.lambda.adams p.val) := f.toPreLambdaHom.map_adams p.val
    apply (le_sup_right : Submonoid.closure _ ≤ L'.denoms p)
    exact Submonoid.subset_closure ⟨j, by
      rw [← f.over (qInt p.val)]
      exact (hcomm.iterate_right j _).symm⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Applying the ambient map to actual fractions. -/
@[expose] def PresentationMap.localized (f : PresentationMap L J L' J') (p : Nat.Primes) :
    Localization (L.denoms p) →+* Localization (L'.denoms p) :=
  IsLocalization.map _ f.toRingHom (f.maps_denoms p)

section FractionMaps

private theorem localized_coeff (f : PresentationMap L J L' J') (p : Nat.Primes) (x : P) :
    f.localized p (algebraMap P (Localization (L.denoms p)) x) =
      algebraMap P' (Localization (L'.denoms p)) (f.toRingHom x) :=
  IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) x

private theorem localized_delta (f : PresentationMap L J L' J') (p : Nat.Primes) :
    Function.Semiconj (f.localized p) (L.localizationDelta p).delta
      (L'.localizationDelta p).delta := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.localizationDelta p
  let := L'.localizationDelta p
  have hu : IsUnit (p.val : Localization (L'.denoms p)) := by
    simpa only [map_natCast] using IsLocalization.map_units (Localization (L'.denoms p))
      (⟨(p.val : P'), nat_prime_mem_denoms L' p⟩ : L'.denoms p)
  refine (DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular (f.localized p)).mpr ?_ |>.map_delta
  change (f.localized p).comp (@DeltaRing.frobenius _ _ _ _ (L.localizationDelta p)) =
    (@DeltaRing.frobenius _ _ _ _ (L'.localizationDelta p)).comp (f.localized p)
  simp only [Ambient.localizationDelta, DeltaRing.frobenius_ofFrobeniusLift]
  apply IsLocalization.ringHom_ext (L.denoms p)
  ext x
  simp only [RingHom.comp_apply, localized_coeff, localization_frobenius_coeff]
  exact congrArg (algebraMap P' (Localization (L'.denoms p)))
    (f.toPreLambdaHom.map_adams p.val x)

private theorem localized_fraction (f : PresentationMap L J L' J') (p : Nat.Primes) (x : P) :
    f.localized p (L.fraction p x) = L'.fraction p (f.toRingHom x) := by
  rw [Ambient.fraction, Ambient.fraction, Localization.mk_eq_mk', Localization.mk_eq_mk',
    PresentationMap.localized]
  refine (IsLocalization.map_mk' (M := L.denoms p) (T := L'.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L'.denoms p))
    (f.maps_denoms p) _ _).trans ?_
  congr 1
  · exact f.toPreLambdaHom.map_adams p.val x
  · exact Subtype.ext (f.over (qInt p.val))

end FractionMaps

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Images of fractions lie in the target factor
even when the equations are only preserved modulo h. -/
theorem PresentationMap.maps_fraction (f : PresentationMap L J L' J') (p : Nat.Primes)
    (x : L.Ef J p) : f.localized p x ∈ L'.Ef J' p := by
  refine Algebra.adjoin_induction (x := x.val) ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨y, hy, j, rfl⟩
    rw [Ambient.fractionIterate, (localized_delta f p).iterate_right j (L.fraction p y),
      localized_fraction, ← Ambient.fractionIterate, ← fractional_add_h]
    exact Algebra.subset_adjoin ⟨f.toRingHom y, f.carries (Ideal.mem_sup_left hy), j, rfl⟩
  · intro a
    rw [localized_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro a b _ _ ha hb
    rw [map_add]
    exact (L'.Ef J' p).add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact (L'.Ef J' p).mul_mem ha hb

section CompletedMaps

open CategoryTheory CategoryTheory.Limits

private theorem exists_completion_extension {A B : Type*} [CommRing A] [CommRing B]
    (t : A) (s : B) (f : A →+* B) (hfs : f t = s) :
    let I : Ideal A := Ideal.span {t}
    let K : Ideal B := Ideal.span {s}
    ∃ g : AdicCompletion I A →+* AdicCompletion K B,
      ∀ a, g (AdicCompletion.of I A a) = AdicCompletion.of K B (f a) := by
  dsimp only
  let I : Ideal A := Ideal.span {t}
  let K : Ideal B := Ideal.span {s}
  have hle (n : ℕ) : I ^ n ≤ (K ^ n).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton, hfs]
  let F (n : ℕ) := (Ideal.quotientMap (K ^ n) f (hle n)).comp (AdicCompletion.evalₐ I n).toRingHom
  have hF {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow K hmn).comp (F n) = F m := by
    ext x
    change Ideal.Quotient.factorPow K hmn (Ideal.quotientMap (K ^ n) f (hle n)
      (AdicCompletion.evalₐ I n x)) = Ideal.quotientMap (K ^ m) f (hle m)
        (AdicCompletion.evalₐ I m x)
    rw [← completion_eval_factor I hmn x]
    generalize AdicCompletion.evalₐ I n x = y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  refine ⟨AdicCompletion.liftRingHom K F hF, fun a => AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_of]
  change Ideal.quotientMap (K ^ n) f (hle n) (AdicCompletion.evalₐ I n (AdicCompletion.of I A a)) = _
  rw [AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

private theorem completion_hom_ext {A B : Type*} [CommRing A] [CommRing B]
    {t : A} {s : B} {f g : AdicCompletion (Ideal.span {t}) A →+*
      AdicCompletion (Ideal.span {s}) B}
    (h : ∀ a, f (AdicCompletion.of _ A a) = g (AdicCompletion.of _ A a))
    (ht : f (AdicCompletion.of _ A t) = AdicCompletion.of _ B s) : f = g := by
  let I : Ideal A := Ideal.span {t}
  let K : Ideal B := Ideal.span {s}
  have hker (n : ℕ) : RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      Ideal.span {AdicCompletion.of I A t ^ n} := by
    rw [completion_eval_ker I (Submodule.fg_span_singleton t) n, Ideal.map_pow,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    rfl
  ext x : 1
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hmem : x - AdicCompletion.of I A a ∈ Ideal.span {AdicCompletion.of I A t ^ n} := by
    rw [← hker n, RingHom.mem_ker]
    change AdicCompletion.evalₐ I n (x - AdicCompletion.of I A a) = 0
    rw [map_sub, AdicCompletion.evalₐ_of, ha, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  have hz : AdicCompletion.evalₐ K n (AdicCompletion.of K B s ^ n) = 0 := by
    change AdicCompletion.evalₐ K n (algebraMap B (AdicCompletion K B) s ^ n) = 0
    rw [← map_pow, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hreduce (k : AdicCompletion I A →+* AdicCompletion K B)
      (hk : k (AdicCompletion.of I A t) = AdicCompletion.of K B s) :
      AdicCompletion.evalₐ K n (k x) = AdicCompletion.evalₐ K n (k (AdicCompletion.of I A a)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, hy, map_mul, map_pow, hk, map_mul, hz, zero_mul]
  rw [hreduce f ht, hreduce g ((h t).symm.trans ht), h a]

private theorem exists_fraction_coproduct_map (f : PresentationMap L J L' J') :
    ∃ g : L.Bf J →+* L'.Bf J',
      (∀ a, g (algebraMap P (L.Bf J) a) = algebraMap P' (L'.Bf J') (f.toRingHom a)) ∧
      ∀ p (x : L.Ef J p), g (L.includeFraction J p x) =
        L'.includeFraction J' p ⟨f.localized p x, f.maps_fraction p x⟩ := by
  let : Algebra P (L'.Bf J') := ((algebraMap P' (L'.Bf J')).comp f.toRingHom).toAlgebra
  let F (p : Nat.Primes) : L.Ef J p →ₐ[P] L'.Bf J' := {
    (L'.includeFraction J' p).toRingHom.comp
      (((f.localized p).comp (L.Ef J p).val.toRingHom).codRestrict (L'.Ef J' p).toSubring
        (f.maps_fraction p)) with
    commutes' a := by
      change L'.includeFraction J' p ⟨f.localized p (algebraMap P _ a), _⟩ =
        algebraMap P' (L'.Bf J') (f.toRingHom a)
      rw [← (L'.includeFraction J' p).commutes (f.toRingHom a)]
      exact congrArg (L'.includeFraction J' p) (Subtype.ext (localized_coeff f p a)) }
  obtain ⟨g, hg⟩ := fraction_coproduct_desc F
  exact ⟨g.toRingHom, g.commutes, hg⟩

end CompletedMaps

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The completed map is specified on the
dense tensor product by the maps of the actual primewise fractions. -/
theorem PresentationMap.exists_completedMap (f : PresentationMap L J L' J') :
    ∃! g : completed (L.Bf J) →+* completed (L'.Bf J'),
      ∀ (p : Nat.Primes) (x : L.Ef J p),
        g (toCompletion _ (L.includeFraction J p x)) =
          toCompletion _ (L'.includeFraction J' p ⟨f.localized p x, f.maps_fraction p x⟩) := by
  obtain ⟨F, hcoeff, hfactor⟩ := exists_fraction_coproduct_map f
  let t := algebraMap P (L.Bf J) (algebraMap S P h)
  let s := algebraMap P' (L'.Bf J') (algebraMap S P' h)
  have hts : F t = s := (hcoeff _).trans (congrArg (algebraMap P' (L'.Bf J')) (f.over h))
  obtain ⟨G, hG⟩ := exists_completion_extension t s F hts
  have hG' (x : L.Bf J) : G (toCompletion _ x) = toCompletion (L'.Bf J') (F x) := hG x
  have hfac (p) (x : L.Ef J p) : G (toCompletion _ (L.includeFraction J p x)) =
      toCompletion _ (L'.includeFraction J' p ⟨f.localized p x, f.maps_fraction p x⟩) := by
    rw [hG', hfactor]
  refine ⟨G, hfac, fun g hg => ?_⟩
  have he : g.comp (toCompletion (L.Bf J)).toRingHom = G.comp (toCompletion (L.Bf J)).toRingHom :=
    fraction_coproduct_ext (fun p x => (hg p x).trans (hfac p x).symm)
  exact completion_hom_ext (t := t) (s := s) (RingHom.congr_fun he)
    ((RingHom.congr_fun he t).trans ((hG' t).trans (congrArg (toCompletion (L'.Bf J')) hts)))

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The induced map of completed fractional algebras. -/
def PresentationMap.completedMap (f : PresentationMap L J L' J') :
    completed (L.Bf J) →+* completed (L'.Bf J') := f.exists_completedMap.exists.choose

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Evaluation of the induced map on a prime factor. -/
theorem PresentationMap.completedMap_apply (f : PresentationMap L J L' J') (p : Nat.Primes)
    (x : L.Ef J p) :
    f.completedMap (toCompletion _ (L.includeFraction J p x)) =
      toCompletion _ (L'.includeFraction J' p ⟨f.localized p x, f.maps_fraction p x⟩) :=
  f.exists_completedMap.exists.choose_spec p x

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Identity maps act as identities on the completed rings. -/
theorem completedMap_id (L : Ambient P) (J : Ideal P) :
    (PresentationMap.id L J).completedMap = RingHom.id _ := by
  let f := PresentationMap.id L J
  refine f.exists_completedMap.unique f.completedMap_apply (fun p x => ?_)
  have hf (a : P) : f.toRingHom a = a := by
    change (PreLambdaHom.id L.lambda).toRingHom a = a
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]
  have hloc : f.localized p = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, localized_coeff, hf]
  exact congrArg (fun y => toCompletion _ (L.includeFraction J p y))
    (Subtype.ext (RingHom.congr_fun hloc x.val).symm)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The composition law is equality of ring maps. -/
theorem completedMap_comp (g : PresentationMap L' J' L'' J'') (f : PresentationMap L J L' J') :
    (g.comp f).completedMap = g.completedMap.comp f.completedMap := by
  refine (g.comp f).exists_completedMap.unique (g.comp f).completedMap_apply (fun p x => ?_)
  have hcomp (a : P) : (g.comp f).toRingHom a = g.toRingHom (f.toRingHom a) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom a = _
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]
  have hloc : (g.comp f).localized p = (g.localized p).comp (f.localized p) := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, localized_coeff, hcomp]
  rw [RingHom.comp_apply, f.completedMap_apply, g.completedMap_apply]
  exact congrArg (fun y => toCompletion _ (L''.includeFraction J'' p y))
    (Subtype.ext (RingHom.congr_fun hloc x.val).symm)

section RegularMaps
variable {R' R'' : Type*} [CommRing R'] [Algebra S R'] [CommRing R''] [Algebra S R'']

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The induced map on the original completions
of the freely presented envelopes. It does not require a map between equation lists. -/
@[expose] def Setup.map (U : Setup P R) (V : Setup P' R')
    (f : PresentationMap U.toAmbient U.toPresentation.J V.toAmbient V.toPresentation.J) :
    U.D →+* V.D :=
  V.fractionEquiv.symm.toRingHom.comp (f.completedMap.comp U.fractionEquiv.toRingHom)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Identity law on the original D. -/
theorem Setup.map_id (U : Setup P R) :
    U.map U (PresentationMap.id _ _) = RingHom.id U.D := by
  apply RingHom.ext
  intro x
  simp only [Setup.map, completedMap_id, RingHom.comp_apply, RingHom.id_apply]
  exact U.fractionEquiv.symm_apply_apply x

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Composition law on the original completions. -/
theorem Setup.map_comp (U : Setup P R) (V : Setup P' R') (W : Setup P'' R'')
    (f : PresentationMap U.toAmbient U.toPresentation.J V.toAmbient V.toPresentation.J)
    (g : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) :
    U.map W (g.comp f) = (V.map W g).comp (U.map V f) := by
  apply RingHom.ext
  intro x
  simp only [Setup.map, completedMap_comp, RingHom.comp_apply]
  exact congrArg (fun y => W.fractionEquiv.symm (g.completedMap y))
    (V.fractionEquiv.apply_symm_apply (f.completedMap (U.fractionEquiv x))).symm

end RegularMaps

section Witnesses

open CategoryTheory CategoryTheory.Limits

private theorem empty_factor_coeff (U : Setup S S) (hU : U.indices = ∅) (p : Nat.Primes) :
    Function.Bijective (algebraMap S (U.E p)) := by
  have : IsEmpty U.indices := ⟨fun i => by simpa only [hU, Set.mem_empty_iff_false] using i.property⟩
  let := U.freeDelta p
  have hrel : U.relations p = ⊥ := by
    rw [Setup.relations]
    dsimp only
    rw [Set.range_eq_empty, Ideal.span_empty]
  have hδ : U.deltaRelations p = ⊥ := by
    rw [Setup.deltaRelations, hrel, DeltaRing.deltaStabilization_bot]
  let e : U.E p ≃ₐ[S] S := (Ideal.quotientEquivAlgOfEq S hδ).trans
    ((AlgEquiv.quotientBot S _).trans (MvPolynomial.isEmptyAlgEquiv S (U.indices × ℕ)))
  exact e.symm.bijective

private theorem empty_tensor_coeff (U : Setup S S) (hU : U.indices = ∅) :
    Function.Bijective (algebraMap S U.B) := by
  let A (p : Nat.Primes) := CommAlgCat.of S (U.E p)
  let e (p : Nat.Primes) := AlgEquiv.ofBijective (Algebra.ofId S (U.E p)) (empty_factor_coeff U hU p)
  let r := Sigma.desc (f := A) (fun p => CommAlgCat.ofHom (e p).symm.toAlgHom)
  let i : CommAlgCat.of S S ⟶ ∐ A := CommAlgCat.ofHom (Algebra.ofId S (∐ A : CommAlgCat S))
  have he : r ≫ i = 𝟙 (∐ A) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    change Sigma.ι A p ≫ r ≫ i = Sigma.ι A p ≫ 𝟙 (∐ A)
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change algebraMap S (∐ A : CommAlgCat S) ((e p).symm x) = (Sigma.ι A p).hom x
    rw [← (Sigma.ι A p).hom.commutes]
    exact congrArg (Sigma.ι A p).hom ((e p).apply_symm_apply x)
  have hl : Function.LeftInverse r.hom (algebraMap S U.B) := by
    intro x
    exact (r.hom.commutes x).trans (Algebra.algebraMap_self_apply x)
  have hr : Function.RightInverse r.hom (algebraMap S U.B) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he)
  exact ⟨hl.injective, hr.surjective⟩

private theorem eval_at_one_h : Polynomial.evalRingHom (1 : ℤ) h = 0 := by
  simp only [h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_one, sub_self]

private theorem special_base_one_ne_zero : (1 : S ⧸ level h 1) ≠ 0 := by
  intro he
  have hm : (1 : S) ∈ Ideal.span {h} := by
    simpa only [level, pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
  have hz := congrArg (Polynomial.evalRingHom (1 : ℤ)) hb
  simp only [map_one, map_mul, eval_at_one_h, zero_mul, one_ne_zero] at hz

private theorem h_sq_not_mem : h ∉ Ideal.span {h ^ 2} := by
  intro hh
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hh
  have hn : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hunit : (1 : S) = h * b := mul_left_cancel₀ hn (by rw [mul_one, ← mul_assoc, ← pow_two, ← hb])
  have hz := congrArg (Polynomial.evalRingHom (1 : ℤ)) hunit
  simp only [map_one, map_mul, eval_at_one_h, zero_mul, one_ne_zero] at hz

end Witnesses

/-- Paper: Complete Definitions I.1.2.1.1–I.1.2.1.2, pp. 30, 31. With the empty list on S, each
prime factor and the tensor product recover S. The parameter survives in D,
and the integral special fibre is a nonzero ring. -/
theorem empty_envelope_witness :
    ∃ U : Setup S S, U.indices = ∅ ∧ U.ε = AlgHom.id S S ∧
      (∀ p, Function.Bijective (algebraMap S (U.E p))) ∧
      Function.Bijective (algebraMap S U.B) ∧ algebraMap S U.D h ≠ 0 ∧
      (1 : U.toPresentation.C) ≠ 0 := by
  obtain ⟨U, hU, hε⟩ := empty_setup
  have hB := empty_tensor_coeff U hU
  let e := AlgEquiv.ofBijective (Algebra.ofId S U.B) hB
  refine ⟨U, hU, hε, empty_factor_coeff U hU, hB, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_completion_extension (algebraMap S U.B h) h e.symm.toRingHom
      (e.symm_apply_apply h)
    intro hz
    have he := congrArg g hz
    change g (AdicCompletion.of _ U.B (algebraMap S U.B h)) = g 0 at he
    rw [hg, map_zero] at he
    have hf : e.symm.toRingHom (algebraMap S U.B h) = h := e.symm_apply_apply h
    rw [hf] at he
    have he' := congrArg (AdicCompletion.evalₐ (Ideal.span {h}) 2) he
    rw [AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow] at he'
    exact h_sq_not_mem he'
  · intro hz
    exact special_base_one_ne_zero (by
      simpa only [map_one, map_zero] using congrArg U.toPresentation.specialAug hz)

/-- Paper: Complete Example I.1.2.4.2, p. 34. The same nonconstant polynomial presentation
satisfies the finite-polynomial hypothesis of §2.2.1 and admits identity and
composable Λ-maps with the stipulated ideal condition. -/
theorem polynomial_map_witness :
    ∃ U : Setup (Polynomial S) S, U.ε Polynomial.X = -1 ∧
      Nonempty (MvPolynomial (Fin 1) S ≃ₐ[S] Polynomial S) ∧
      Nonempty (PresentationMap U.toAmbient U.toPresentation.J U.toAmbient U.toPresentation.J) := by
  obtain ⟨U, _, hε, _, _⟩ := toric_minus_setup
  exact ⟨U, hε, ⟨MvPolynomial.uniqueAlgEquiv S (Fin 1)⟩, ⟨PresentationMap.id _ _⟩⟩

section ToricWitness

private theorem rational_toric_equation_ne_zero :
    let P₀ := trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1
    (1 : ℚ) ⊗ₜ[ℤ] algebraMap (Polynomial S) P₀ (Polynomial.X + 1) ≠ 0 := by
  let P₀ := trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1
  let e : Polynomial S →+* ℚ := (Int.castRingHom ℚ).comp
    ((Polynomial.evalRingHom (1 : ℤ)).comp (Polynomial.evalRingHom (0 : S)))
  have heh : e (Polynomial.C h) = 0 := by
    have hC : Polynomial.evalRingHom (0 : S) (Polynomial.C h) = h := Polynomial.eval_C
    simp only [e, RingHom.comp_apply, hC, eval_at_one_h, map_zero]
  have hex : e (Polynomial.X + 1) = 1 := by
    simp only [map_add, map_one, e, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_zero, zero_add]
  let e₀ : P₀ →+* ℚ := Ideal.Quotient.lift _ e (by
    intro a ha
    change a ∈ level (Polynomial.C h) 1 at ha
    rw [level, pow_one] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, heh, zero_mul])
  let E := e₀.toIntAlgHom.liftEquiv ℤ ℚ P₀ ℚ
  change (1 : ℚ) ⊗ₜ[ℤ] algebraMap (Polynomial S) P₀ (Polynomial.X + 1) ≠ 0
  intro hz
  have ht : E ((1 : ℚ) ⊗ₜ[ℤ] algebraMap (Polynomial S) P₀ (Polynomial.X + 1)) = 1 :=
    (AlgHom.liftEquiv_tmul e₀.toIntAlgHom (1 : ℚ) (algebraMap (Polynomial S) P₀ (Polynomial.X + 1))).trans
      ((one_smul ℚ _).trans hex)
  exact one_ne_zero (ht.symm.trans ((congrArg E hz).trans (map_zero E)))

end ToricWitness

/-- Paper: Complete Example I.1.2.4.2 and Proposition I.1.2.4.3, pp. 34, 35. In the toric example,
T + 1 survives in C under local reduction, and the reduced presentation kills
its class in P₀ while sending one to a nonzero element of R₀. -/
theorem minus_local_reduction_witness :
    ∃ (U : Setup (Polynomial S) S)
      (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] Polynomial S)),
      let V := U.toPresentation
      let x : Polynomial S := Polynomial.X + 1
      let P₀ := trunc (CommAlgCat.of (Polynomial S) (Polynomial S)) 1
      U.ε Polynomial.X = -1 ∧
        (∀ n : ℕ, n ≠ 0 → U.lambda.adams n Polynomial.X = Polynomial.X ^ n) ∧
        V.reducedEpsilon (algebraMap (Polynomial S) P₀ x) = 0 ∧ V.reducedEpsilon 1 ≠ 0 ∧
        V.localRho poly (algebraMap (Polynomial S) (completed (V.toAmbient.Bf V.J)) x) ≠ 0 := by
  obtain ⟨U, _, hε, _, hadams⟩ := toric_minus_setup
  let poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] Polynomial S) :=
    ⟨1, ⟨MvPolynomial.uniqueAlgEquiv S (Fin 1)⟩⟩
  refine ⟨U, poly, hε, hadams, ?_, ?_, ?_⟩
  · change Ideal.Quotient.mk (level h 1) (U.ε (Polynomial.X + 1)) = 0
    rw [map_add, hε, map_one, neg_add_cancel, map_zero]
  · simpa only [map_one] using special_base_one_ne_zero
  · obtain ⟨e, he⟩ := U.toPresentation.localRho_factors poly
    rw [he, RingHom.comp_apply]
    change e (algebraMap (Polynomial S) _ (Polynomial.X + 1)) ≠ 0
    rw [AlgEquiv.commutes]
    obtain ⟨f, _, hf⟩ := integral_fiber_embedding U
    intro hz
    have hcomp := RingHom.congr_fun hf (Polynomial.X + 1)
    change f (algebraMap (Polynomial S) U.toPresentation.C (Polynomial.X + 1)) = _ at hcomp
    rw [hz, map_zero] at hcomp
    exact rational_toric_equation_ne_zero hcomp.symm

end Masullo.ADII
