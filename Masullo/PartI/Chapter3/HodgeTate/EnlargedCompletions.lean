module

public import Masullo.PartI.Chapter3.HodgeTate.AdamsEnlargements
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletions_Imports
import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletions.EnlargedTaylor
import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletions.EnlargedTaylor.Completion

/-! Complete, Part I, Chapter 3.

ADII v1, §10.4, pp. 35–36 (TeX lines 2770–2822). The factorial completions `B̂^ord`
and `B̂^Ad` of the two enlargements, their nerves, and Lemma 10.4.1. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: Complete §I.3.1.2. The maps `S/(a_r) → B^ν/G^ν_r`. -/
@[expose] def toGνLimit (U : ToricPresentation e R) (ν : Enlargement) :
    Habiro →+* (U.GνSystem ν).limit := by
  exact habiroSystem.map (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Gν ν r)))

/-- Paper: Complete §I.3.1.2. The factorial completion `B̂^ν = lim_n B^ν/G^ν_n` as an
`ℋ`-algebra, the object (10.1.1) for `B^ν`. -/
@[expose] def enlargedEnvelope (U : ToricPresentation e R) (ν : Enlargement) :
    CommAlgCat.{0} Habiro :=
  letI := (U.toGνLimit ν).toAlgebra
  CommAlgCat.of Habiro (U.GνSystem ν).limit

/-- Paper: Complete §I.3.1.2. `B̂^ν` is an `S`-algebra through `B^ν`. -/
instance instAlgebraGνLimit (U : ToricPresentation e R) (ν : Enlargement) :
    Algebra S (U.GνSystem ν).limit :=
  ((U.GνSystem ν).of.comp (algebraMap S (U.enlarged ν))).toAlgebra

section SweepHelpers

/-- Level-wise description of a transported compatible sequence. -/
private theorem sweep_map_val {A B : Type} [CommRing A] [CommRing B] (F : Masullo.System A)
    (G : Masullo.System B) (f : A →+* B) (h : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (x : F.limit) (n : ℕ) :
    (F.map G f id monotone_id h x).val n = Ideal.quotientMap (G.level n) f (h n) (x.val n) :=
  rfl

/-- Transporting along a map which fixes every element is the identity. -/
private theorem sweep_map_id {A : Type} [CommRing A] (F : Masullo.System A) (f : A →+* A)
    (h : ∀ n, F.level (id n) ≤ (F.level n).comap f) (hf : ∀ a, f a = a) (x : F.limit) :
    F.map F f id monotone_id h x = x := by
  apply Subtype.ext
  funext n
  rw [sweep_map_val]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← ha]
  exact (Ideal.quotientMap_mk (H := h n)).trans (congrArg _ (hf a))

/-- Transporting twice is transporting along the composite. -/
private theorem sweep_map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (F : Masullo.System A) (G : Masullo.System B) (H : Masullo.System C) (f : A →+* B)
    (g : B →+* C) (k : A →+* C) (hf : ∀ n, F.level (id n) ≤ (G.level n).comap f)
    (hg : ∀ n, G.level (id n) ≤ (H.level n).comap g)
    (hk : ∀ n, F.level (id n) ≤ (H.level n).comap k) (hgf : ∀ a, g (f a) = k a) (x : F.limit) :
    G.map H g id monotone_id hg (F.map G f id monotone_id hf x) =
      F.map H k id monotone_id hk x := by
  apply Subtype.ext
  funext n
  rw [sweep_map_val, sweep_map_val, sweep_map_val]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← ha]
  exact (congrArg (Ideal.quotientMap (H.level n) g (hg n))
    (Ideal.quotientMap_mk (H := hf n))).trans ((Ideal.quotientMap_mk (H := hg n)).trans
      ((congrArg _ (hgf a)).trans (Ideal.quotientMap_mk (H := hk n)).symm))

private theorem sweep_commonMap_algebraMap {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    commonMap g (algebraMap P[e] (Localization (commonDenominators e)) x) =
      algebraMap P[k] (Localization (commonDenominators k)) (g.toRingHom x) :=
  IsLocalization.map_eq _ x

private theorem sweep_commonMap_id {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (z : Localization (commonDenominators e)) :
    commonMap (PresentationMap.id U.toAmbient U.J) z = z := by
  have key : commonMap (PresentationMap.id U.toAmbient U.J) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (commonDenominators e) (RingHom.ext fun x => ?_)
    rw [RingHom.comp_apply, sweep_commonMap_algebraMap, RingHom.comp_apply, RingHom.id_apply]
    simp only [PresentationMap.id, TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.coe_id, id_eq]
  rw [key, RingHom.id_apply]

private theorem sweep_commonMap_comp {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] [CommRing R''] [Algebra S R''] {U : ToricPresentation e R}
    {V : ToricPresentation k R'} {W : ToricPresentation l R''}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (z : Localization (commonDenominators e)) :
    commonMap g (commonMap f z) = commonMap (g.comp f) z := by
  have key : (commonMap g).comp (commonMap f) = commonMap (g.comp f) := by
    refine IsLocalization.ringHom_ext (commonDenominators e) (RingHom.ext fun x => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, sweep_commonMap_algebraMap,
      sweep_commonMap_algebraMap, sweep_commonMap_algebraMap]
    simp only [PresentationMap.comp, TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  rw [← key, RingHom.comp_apply]

private theorem sweep_enlargedMap_val {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) (z : U.enlarged ν) :
    ((enlargedMap g hg ν z : V.enlarged ν) : Localization (commonDenominators k)) =
      commonMap g (z : Localization (commonDenominators e)) :=
  rfl

/-- The action of a labelled substitution on `B^ν` fixes the scalars. -/
private theorem sweep_enlargedMap_algebraMap {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) (s : S) :
    enlargedMap g hg ν (algebraMap S (U.enlarged ν) s) = algebraMap S (V.enlarged ν) s := by
  apply Subtype.ext
  rw [sweep_enlargedMap_val, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e)),
    IsScalarTower.algebraMap_apply S P[k] (Localization (commonDenominators k)),
    sweep_commonMap_algebraMap, g.over]

private theorem sweep_algebraMap_enlargedEnvelope {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (x : Habiro) :
    algebraMap Habiro (U.enlargedEnvelope ν) x = U.toGνLimit ν x :=
  rfl

/-- The rational Taylor expansions are compatible with a map of presentations, so the
kernel of the order-`n` expansion is carried into the kernel of the order-`n` expansion. -/
private theorem sweep_taylor_commonMap {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ)
    (z : Localization (commonDenominators e)) (hz : U.taylorExpansion n z = 0) :
    V.taylorExpansion n (commonMap g z) = 0 := by
  have ha : U.toPresentation.a.map g.toRingHom ≤ V.toPresentation.a :=
    Ideal.map_le_iff_le_comap.mpr g.carries
  have hle : U.toPresentation.a ^ n ≤ (V.toPresentation.a ^ n).comap g.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono ha n)
  let f₁ : U.toPresentation.T n →+* V.toPresentation.T n :=
    (rationalMap (Ideal.quotientMap _ g.toRingHom hle)).toRingHom
  have key : (V.taylorExpansion n).comp (commonMap g) = f₁.comp (U.taylorExpansion n) := by
    refine IsLocalization.ringHom_ext (commonDenominators e) (RingHom.ext fun x => ?_)
    have h1 : V.taylorExpansion n (commonMap g (algebraMap P[e] _ x)) =
        V.toPresentation.toT n (g.toRingHom x) :=
      (congrArg _ (sweep_commonMap_algebraMap g x)).trans (IsLocalization.lift_eq _ _)
    have h2 : f₁ (U.taylorExpansion n (algebraMap P[e] _ x)) =
        V.toPresentation.toT n (g.toRingHom x) :=
      (congrArg f₁ (IsLocalization.lift_eq _ x)).trans (Algebra.TensorProduct.map_tmul _ _ _ _)
    exact h1.trans h2.symm
  have h3 := RingHom.congr_fun key z
  rw [RingHom.comp_apply, RingHom.comp_apply, hz, map_zero] at h3
  exact h3

private theorem sweep_Gν_def {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (n : ℕ) :
    U.Gν ν n = Ideal.span {algebraMap S (U.enlarged ν) (d n)} * U.Fν ν n :=
  rfl

private theorem sweep_mem_Fν_iff {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (n : ℕ) (z : U.enlarged ν) :
    z ∈ U.Fν ν n ↔ U.taylorExpansion n (z : Localization (commonDenominators e)) = 0 :=
  Iff.rfl

end SweepHelpers

/-- Paper: Complete §I.3.1.2. Labelled substitutions preserve the filtrations `G^ν`. -/
theorem enlargedMap_Gν {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) (n : ℕ) :
    U.Gν ν n ≤ (V.Gν ν n).comap (enlargedMap g hg ν) := by
  rw [sweep_Gν_def, sweep_Gν_def]
  refine Ideal.mul_le.mpr fun r hr s hs => ?_
  rw [Ideal.mem_comap, map_mul]
  refine Ideal.mul_mem_mul ?_ ?_
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [map_mul, sweep_enlargedMap_algebraMap]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [sweep_mem_Fν_iff] at hs ⊢
    rw [sweep_enlargedMap_val]
    exact sweep_taylor_commonMap g n _ hs

/-- Paper: Complete §I.3.1.2. The induced ring map of factorial completions. -/
@[expose] def enlargedEnvelopeRingHom {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) : U.enlargedEnvelope ν →+* V.enlargedEnvelope ν :=
  (U.GνSystem ν).map (V.GνSystem ν) (enlargedMap g hg ν) id monotone_id (enlargedMap_Gν g hg ν)

/-- Paper: Complete §I.3.1.2. The induced map is `ℋ`-linear. -/
theorem enlargedEnvelopeRingHom_commutes {U : ToricPresentation e R}
    {V : ToricPresentation k R'} (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J) (ν : Enlargement) (x : Habiro) :
    enlargedEnvelopeRingHom g hg ν (algebraMap Habiro (U.enlargedEnvelope ν) x) =
      algebraMap Habiro (V.enlargedEnvelope ν) x := by
  rw [sweep_algebraMap_enlargedEnvelope, sweep_algebraMap_enlargedEnvelope]
  exact sweep_map_comp habiroSystem (U.GνSystem ν) (V.GνSystem ν) _ _ _ _ _ _
    (sweep_enlargedMap_algebraMap g hg ν) x

/-- Paper: Complete §I.3.1.2. Cofaces, codegeneracies and change-of-label maps act on
`B̂^ν` by `ℋ`-algebra maps. -/
@[expose] def enlargedEnvelopeMap {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (ν : Enlargement) : U.enlargedEnvelope ν ⟶ V.enlargedEnvelope ν :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.enlargedEnvelope ν : Type))
    (Y := (V.enlargedEnvelope ν : Type))
    (show U.enlargedEnvelope ν →ₐ[Habiro] V.enlargedEnvelope ν from
      { enlargedEnvelopeRingHom g hg ν with
        commutes' := enlargedEnvelopeRingHom_commutes g hg ν })

/-- Paper: Complete §I.3.1.2. The identity acts as the identity. -/
theorem enlargedEnvelopeMap_id (U : ToricPresentation e R) (ν : Enlargement) :
    enlargedEnvelopeMap (PresentationMap.id U.toAmbient U.J) (id_mem_J U) ν =
      𝟙 (U.enlargedEnvelope ν) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  exact sweep_map_id (U.GνSystem ν) _ _
    (fun a => Subtype.ext ((sweep_enlargedMap_val _ _ ν a).trans (sweep_commonMap_id U _))) x

/-- Paper: Complete §I.3.1.2. Composition of labelled substitutions. -/
theorem enlargedEnvelopeMap_comp {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {W : ToricPresentation l R''} (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (hf : ∀ x ∈ U.J, f.toRingHom x ∈ V.J) (hg : ∀ x ∈ V.J, g.toRingHom x ∈ W.J)
    (hgf : ∀ x ∈ U.J, (g.comp f).toRingHom x ∈ W.J) (ν : Enlargement) :
    enlargedEnvelopeMap (g.comp f) hgf ν = enlargedEnvelopeMap f hf ν ≫ enlargedEnvelopeMap g hg ν := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  exact (sweep_map_comp (U.GνSystem ν) (V.GνSystem ν) (W.GνSystem ν) _ _ _ _ _ _
    (fun a => Subtype.ext ((sweep_enlargedMap_val g hg ν _).trans
      ((congrArg (commonMap g) (sweep_enlargedMap_val f hf ν a)).trans
        ((sweep_commonMap_comp f g _).trans (sweep_enlargedMap_val (g.comp f) hgf ν a).symm))))
    x).symm

end Masullo.ADII.ToricPresentation

namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor Pretriangulated
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete §I.3.1.2. The enlarged envelopes `B̂^ν` as envelope data; their nerve
gives `E^•_ν`, `E_ν` and `C_ν`. -/
@[expose] def enlargedData (ν : Enlargement) : EnvelopeData where
  obj U := U.enlargedEnvelope ν
  map g hg := ToricPresentation.enlargedEnvelopeMap g hg ν
  map_id U := ToricPresentation.enlargedEnvelopeMap_id U ν
  map_comp f g hf hg hgf := ToricPresentation.enlargedEnvelopeMap_comp f g hf hg hgf ν

/-! ### Lemma 10.4.1 -/

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. The scalars `c = t_m` or `c = [m]_q`. -/
@[expose] def IsCyclOrQInt (m : ℕ) (c : S) : Prop := c = cycl m ∨ c = qInt m

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. Non-vacuity: `t_m` is such a scalar. -/
theorem isCyclOrQInt_cycl (m : ℕ) : IsCyclOrQInt m (cycl m) := Or.inl rfl

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R]

section SweepScalarHelpers

/-- Bijectivity of `A/(x) → B/(f x)` in terms of divisibility. -/
private theorem sweep_bijective_iff {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A)
    (hle : Ideal.span {x} ≤ (Ideal.span {f x}).comap f) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {f x}) f hle) ↔
      (∀ a, f x ∣ f a → x ∣ a) ∧ (∀ b, ∃ a, f x ∣ b - f a) := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun a ha => ?_, fun b => ?_⟩
    · have h0 : Ideal.quotientMap (Ideal.span {f x}) f hle (Ideal.Quotient.mk _ a) = 0 := by
        rw [Ideal.quotientMap_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)
      have h1 := hi (h0.trans (map_zero _).symm)
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    · obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ b)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.quotientMap_mk] at hy
      exact ⟨a, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy.symm)⟩
  · rintro ⟨hi, hs⟩
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.quotientMap_mk] at hy
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        (hi a (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy))))
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := hs b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk]
      exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm

/-- The two scalar facts pass to a product `x y` when `f x` is regular. -/
private theorem sweep_scalar_mul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {x y : A}
    (hx : (∀ a, f x ∣ f a → x ∣ a) ∧ (∀ b, ∃ a, f x ∣ b - f a))
    (hy : (∀ a, f y ∣ f a → y ∣ a) ∧ (∀ b, ∃ a, f y ∣ b - f a)) (hreg : IsLeftRegular (f x)) :
    (∀ a, f (x * y) ∣ f a → x * y ∣ a) ∧ (∀ b, ∃ a, f (x * y) ∣ b - f a) := by
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · rw [map_mul] at ha
    obtain ⟨a1, rfl⟩ := hx.1 a (dvd_of_mul_right_dvd ha)
    rw [map_mul] at ha
    obtain ⟨z, hz⟩ := ha
    have h1 : f a1 = f y * z := hreg (hz.trans (mul_assoc _ _ _))
    exact mul_dvd_mul_left x (hy.1 a1 ⟨z, h1⟩)
  · obtain ⟨a, z, hz⟩ := hx.2 b
    obtain ⟨a', w, hw⟩ := hy.2 z
    refine ⟨a + x * a', w, ?_⟩
    rw [map_add, map_mul, map_mul]
    linear_combination hz + f x * hw

/-- The two scalar facts for a product of `s`-th powers of cyclotomic polynomials. -/
private theorem sweep_scalar_prod {s : ℕ} (hs : 1 ≤ s) (T : Finset ℕ) (hT : ∀ j ∈ T, 1 < j) :
    (∀ a : S, algebraMap S Habiro (∏ j ∈ T, cycl j ^ s) ∣ algebraMap S Habiro a →
        (∏ j ∈ T, cycl j ^ s) ∣ a) ∧
      (∀ b : Habiro, ∃ a : S,
        algebraMap S Habiro (∏ j ∈ T, cycl j ^ s) ∣ b - algebraMap S Habiro a) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨fun a _ => one_dvd a, fun b => ⟨0, by rw [map_one]; exact one_dvd _⟩⟩
  | insert j T hj ih =>
    rw [Finset.prod_insert hj]
    have hj1 : 1 < j := hT j (Finset.mem_insert_self j T)
    have ht : IsTaylorOrCyclotomic (cycl j) := Or.inr ⟨j, hj1, rfl⟩
    refine sweep_scalar_mul _ ((sweep_bijective_iff _ _ _).mp (quotient_bijective ht hs))
      (ih fun i hi => hT i (Finset.mem_insert_of_mem hi)) ?_
    rw [map_pow]
    exact IsLeftRegular.pow s (isRegular_of_isTaylorOrCyclotomic ht).left

/-- A newly inverted denominator satisfies `t_j(1) = 1`, so it is coprime to `h`. -/
private theorem sweep_isCoprime_cycl {j : ℕ} (hj : TwoPrimes j) : IsCoprime (cycl j) h := by
  have hroot : (cycl j - 1 : S).IsRoot 1 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, cycl_eval_one hj, Polynomial.eval_one,
      sub_self]
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨1, -u, ?_⟩
  rw [Polynomial.C_1] at hu
  rw [h]
  linear_combination hu

/-- Every element of `B^ν` is carried into `B` by a scalar coprime to `h`. -/
private theorem sweep_exists_denominator {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (x : Localization (commonDenominators e))
    (hx : x ∈ U.enlarged ν) :
    ∃ D : S, IsCoprime D h ∧
      algebraMap S (Localization (commonDenominators e)) D * x ∈ U.toCommon.range := by
  have hS : ∀ c : S,
      algebraMap S (Localization (commonDenominators e)) c ∈ U.toCommon.range := by
    intro c
    rw [IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e))]
    exact Subalgebra.algebraMap_mem _ _
  have hgen : ∀ (f : P[e]) {j : ℕ} (hj : TwoPrimes j), ∃ D : S, IsCoprime D h ∧
      algebraMap S (Localization (commonDenominators e)) D * frac f hj.one_lt ∈
        U.toCommon.range := by
    intro f j hj
    refine ⟨cycl j, sweep_isCoprime_cycl hj, ?_⟩
    have hmul : algebraMap S (Localization (commonDenominators e)) (cycl j) * frac f hj.one_lt =
        algebraMap P[e] _ f := by
      rw [IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e)), frac,
        Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec' _ f ⟨_, cycl_mem_commonDenominators e hj.one_lt⟩
    rw [hmul]
    exact Subalgebra.algebraMap_mem _ _
  refine Algebra.adjoin_induction (p := fun x _ => ∃ D : S, IsCoprime D h ∧
      algebraMap S (Localization (commonDenominators e)) D * x ∈ U.toCommon.range)
    ?_ ?_ ?_ ?_ hx
  · rintro y (⟨b, rfl⟩ | hy)
    · exact ⟨1, isCoprime_one_left, by rw [map_one, one_mul]; exact ⟨b, rfl⟩⟩
    · cases ν with
      | ord =>
        obtain ⟨f, -, j, hj, rfl⟩ := hy
        exact hgen f hj
      | ad =>
        obtain ⟨f, -, j, hj, rfl⟩ := hy
        exact hgen _ hj
  · intro r
    exact ⟨1, isCoprime_one_left, by rw [map_one, one_mul]; exact hS r⟩
  · rintro y z - - ⟨D₁, h₁, m₁⟩ ⟨D₂, h₂, m₂⟩
    refine ⟨D₁ * D₂, h₁.mul_left h₂, ?_⟩
    have hsplit : algebraMap S (Localization (commonDenominators e)) (D₁ * D₂) * (y + z) =
        algebraMap S (Localization (commonDenominators e)) D₂ *
            (algebraMap S (Localization (commonDenominators e)) D₁ * y) +
          algebraMap S (Localization (commonDenominators e)) D₁ *
            (algebraMap S (Localization (commonDenominators e)) D₂ * z) := by
      rw [map_mul]
      ring
    rw [hsplit]
    exact add_mem (mul_mem (hS D₂) m₁) (mul_mem (hS D₁) m₂)
  · rintro y z - - ⟨D₁, h₁, m₁⟩ ⟨D₂, h₂, m₂⟩
    refine ⟨D₁ * D₂, h₁.mul_left h₂, ?_⟩
    have hsplit : algebraMap S (Localization (commonDenominators e)) (D₁ * D₂) * (y * z) =
        algebraMap S (Localization (commonDenominators e)) D₁ * y *
          (algebraMap S (Localization (commonDenominators e)) D₂ * z) := by
      rw [map_mul]
      ring
    rw [hsplit]
    exact mul_mem m₁ m₂

end SweepScalarHelpers

section SweepColonHelpers

private theorem sweep_d_dvd {n k : ℕ} (hnk : n ≤ k) : d n ∣ d k := by
  simp only [d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)

/-- The order-zero coefficient ring is the zero ring. -/
private theorem sweep_taylor_zero {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (z : Localization (commonDenominators e)) :
    U.taylorExpansion 0 z = 0 := by
  have hm : (Ideal.Quotient.mk (U.toPresentation.a ^ 0)) 1 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  have h2 : U.toPresentation.toT 0 1 = 0 :=
    (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
      (B := P[e] ⧸ U.toPresentation.a ^ 0)) hm).trans (map_zero _)
  have h1 : (1 : U.toPresentation.T 0) = 0 := (map_one (U.toPresentation.toT 0)).symm.trans h2
  rw [← mul_one (U.taylorExpansion 0 z), h1, mul_zero]

/-- The kernels of the rational Taylor expansions decrease. -/
private theorem sweep_taylor_le {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) {m n : ℕ} (hmn : m ≤ n)
    (z : Localization (commonDenominators e)) (hz : U.taylorExpansion n z = 0) : U.taylorExpansion m z = 0 := by
  let f₁ : U.toPresentation.T n →+* U.toPresentation.T m :=
    (rationalMap (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn))).toRingHom
  have key : U.taylorExpansion m = f₁.comp (U.taylorExpansion n) := by
    refine IsLocalization.ringHom_ext (commonDenominators e) (RingHom.ext fun x => ?_)
    have h1 : U.taylorExpansion m (algebraMap P[e] _ x) = U.toPresentation.toT m x :=
      IsLocalization.lift_eq _ x
    have h2 : f₁ (U.taylorExpansion n (algebraMap P[e] _ x)) = U.toPresentation.toT m x :=
      (congrArg f₁ (IsLocalization.lift_eq _ x)).trans (Algebra.TensorProduct.map_tmul _ _ _ _)
    exact h1.trans h2.symm
  rw [key, RingHom.comp_apply, hz, map_zero]

/-- On `B` the order-`r` value of §3 is the rational Taylor expansion: both are
determined by their values on `P`, the common denominators being units. -/
private theorem sweep_tau_eq_pnat {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (r : ℕ+) (b : U.toAmbient.Bf U.J) :
    U.fractional.tau r b = U.taylorExpansion r (U.toCommon b) := by
  obtain ⟨⟨a, D⟩, hD⟩ := IsLocalization.surj (commonDenominators e) (U.toCommon b)
  have hb : b * algebraMap P[e] (U.toAmbient.Bf U.J) (D : P[e]) = algebraMap P[e] (U.toAmbient.Bf U.J) a := by
    apply U.toCommon_injective
    rw [map_mul, AlgHom.commutes, AlgHom.commutes]
    exact hD
  have h1 : U.fractional.tau r b * U.toPresentation.toT r D = U.toPresentation.toT r a := by
    rw [← U.fractional.tau_coeff r D, ← map_mul, hb, U.fractional.tau_coeff]
  have hte : ∀ x : P[e], U.taylorExpansion r (algebraMap P[e] _ x) = U.toPresentation.toT r x :=
    fun x => IsLocalization.lift_eq _ x
  have h2 : U.taylorExpansion r (U.toCommon b) * U.toPresentation.toT r D =
      U.toPresentation.toT r a := by
    rw [← hte D, ← map_mul, hD, hte]
  exact (U.isUnit_toT r D).mul_right_cancel (h1.trans h2.symm)

private theorem sweep_tau_eq {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℕ) (hn : 0 < n) (b : U.toAmbient.Bf U.J) :
    U.fractional.tau ⟨n, hn⟩ b = U.taylorExpansion n (U.toCommon b) :=
  sweep_tau_eq_pnat U ⟨n, hn⟩ b

private theorem sweep_mem_F_iff {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℕ) (hn : 0 < n) (z : U.toAmbient.Bf U.J) :
    z ∈ U.fractional.F n ↔ U.fractional.tau ⟨n, hn⟩ z = 0 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k => exact RingHom.mem_ker

private theorem sweep_mem_G_iff {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℕ) (hn : 0 < n) (z : U.toAmbient.Bf U.J) :
    z ∈ U.fractional.G n ↔ ∃ y ∈ U.fractional.F n, U.scalar (d n) * y = z := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k => exact Submodule.mem_smul_pointwise_iff_exists _ _ _

private theorem sweep_toEnlarged_scalar {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (c : S) :
    U.toEnlarged ν (U.scalar c) = algebraMap S (U.enlarged ν) c := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e))]
  exact U.toCommon.commutes _

/-- Every element of `B^ν` is carried into `B` by a scalar which is a unit modulo `hˢ`. -/
private theorem sweep_decomp {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (s : ℕ) (x : U.enlarged ν) :
    ∃ (D v w : S) (b : U.toAmbient.Bf U.J),
      D * v + h ^ s * w = 1 ∧ algebraMap S (U.enlarged ν) D * x = U.toEnlarged ν b := by
  obtain ⟨D, hD, b, hb⟩ := sweep_exists_denominator U ν x.1 x.2
  obtain ⟨v, w, hvw⟩ := hD.pow_right (n := s)
  exact ⟨D, v, w, b, by linear_combination hvw, Subtype.ext hb.symm⟩

end SweepColonHelpers

section SweepRegularHelpers

private theorem sweep_common_le_nonZeroDivisors (e : ℕ) :
    commonDenominators e ≤ nonZeroDivisors P[e] := by
  have hinj : Function.Injective (algebraMap S P[e]) := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.C_injective (Fin e) S
  refine Submonoid.closure_le.mpr ?_
  rintro x (⟨j, -, rfl⟩ | ⟨n, hn, rfl⟩)
  · refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    exact Polynomial.cyclotomic_ne_zero j ℤ (hinj (h0.trans (map_zero _).symm))
  · exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hn)

/-- A nonzero scalar is cancellable in `B^ν`, a subring of a domain. -/
private theorem sweep_cancel {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) {c : S} (hc : c ≠ 0)
    {x y : U.enlarged ν} (hxy : algebraMap S (U.enlarged ν) c * x = algebraMap S (U.enlarged ν) c * y) : x = y := by
  have hinj : Function.Injective (algebraMap S P[e]) := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.C_injective (Fin e) S
  have hdom : IsDomain (Localization (commonDenominators e)) :=
    IsLocalization.isDomain_localization (sweep_common_le_nonZeroDivisors e)
  have hne : algebraMap S (Localization (commonDenominators e)) c ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e))]
    intro h0
    exact hc (hinj ((IsLocalization.injective (Localization (commonDenominators e))
      (sweep_common_le_nonZeroDivisors e) (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
  exact Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val hxy))

private theorem sweep_c_ne_zero {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) :
    c ≠ 0 := by
  rcases hc with rfl | rfl
  · exact Polynomial.cyclotomic_ne_zero m ℤ
  · rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.cyclotomic_ne_zero j ℤ

private theorem sweep_dvd_qInt {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) {i : ℕ}
    (hi : 0 < i) (hmi : m ∣ i) : c ∣ qInt i := by
  rw [qInt_eq_prod_cycl hi]
  rcases hc with rfl | rfl
  · exact Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hmi, by omega⟩⟩)
  · rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.erase_subset_erase _ (Nat.divisors_subset_of_dvd (by omega) hmi))

/-- Among `[r+1]_q, …, [r+m]_q` one is divisible by `c`. -/
private theorem sweep_d_mul_dvd {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) (r : ℕ) :
    d r * c ∣ d (r + m) := by
  rw [d_eq_prod, d_eq_prod, Finset.prod_range_add]
  refine mul_dvd_mul_left _ ?_
  have hmod : r % m < m := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod r m
  have hlt : m - 1 - r % m < m := by omega
  have heq : r + (m - 1 - r % m) + 1 = m * (r / m) + m := by omega
  refine (sweep_dvd_qInt hm hc (i := r + (m - 1 - r % m) + 1) (by omega) ?_).trans
    (Finset.dvd_prod_of_mem (fun x => qInt (r + x + 1)) (Finset.mem_range.mpr hlt))
  rw [heq]
  exact Dvd.intro (r / m + 1) (by ring)

private theorem sweep_pow_dvd_d {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) (s : ℕ) :
    c ^ s ∣ d (s * m) := by
  induction s with
  | zero =>
    rw [pow_zero]
    exact one_dvd _
  | succ s ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih c).trans (sweep_d_mul_dvd hm hc (s * m))

/-- The colon condition of Lemma 4.1.1 for `c = t_m` or `c = [m]_q`:
`(G^ν_(r+m) : c) ⊂ G^ν_r`. -/
private theorem sweep_colonShrinks {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) {m : ℕ} (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) : (U.GνSystem ν).ColonShrinks (algebraMap S (U.enlarged ν) c) := by
  intro r
  refine ⟨r + m, Nat.le_add_right r m, fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := sweep_d_mul_dvd hm hc r
  have hx' : algebraMap S (U.enlarged ν) c * x ∈
      Ideal.span {algebraMap S (U.enlarged ν) (d (r + m))} * U.Fν ν (r + m) := hx
  obtain ⟨y, hy, hxy⟩ := Ideal.mem_span_singleton_mul.mp hx'
  have hxe : x = algebraMap S (U.enlarged ν) (d r) * (algebraMap S (U.enlarged ν) q * y) := by
    apply sweep_cancel U ν (sweep_c_ne_zero hm hc)
    rw [← hxy, hq, map_mul, map_mul]
    ring
  have hyF : algebraMap S (U.enlarged ν) q * y ∈ U.Fν ν r :=
    Ideal.mul_mem_left _ _ ((ToricPresentation.sweep_mem_Fν_iff U ν r y).mpr
      (sweep_taylor_le U (Nat.le_add_right r m) _
        ((ToricPresentation.sweep_mem_Fν_iff U ν (r + m) y).mp hy)))
  have hgoal : x ∈ Ideal.span {algebraMap S (U.enlarged ν) (d r)} * U.Fν ν r := by
    rw [hxe]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hyF
  exact hgoal

private theorem sweep_colonShrinks_pow {A : Type} [CommRing A] (F : Masullo.System A) (a : A)
    (ha : F.ColonShrinks a) (s : ℕ) : F.ColonShrinks (a ^ s) := by
  induction s with
  | zero =>
    intro r
    exact ⟨r, le_rfl, fun x hx => by rwa [pow_zero, one_mul] at hx⟩
  | succ s ih =>
    intro r
    obtain ⟨r', hr', h1⟩ := ih r
    obtain ⟨r'', hr'', h2⟩ := ha r'
    refine ⟨r'', hr'.trans hr'', fun x hx => h1 x (h2 _ ?_)⟩
    rwa [pow_succ, mul_comm (a ^ s) a, mul_assoc] at hx

/-- If `a` satisfies the colon condition and some level lies in `(a)`, then
`A/(a) → Â/(a)` is bijective. -/
private theorem sweep_quotient_bijective {A : Type} [CommRing A] (F : Masullo.System A) (a : A)
    (hc : F.ColonShrinks a) (N : ℕ) (hN : F.level N ≤ Ideal.span {a})
    (hle : Ideal.span {a} ≤ (Ideal.span {F.of a}).comap F.of) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {F.of a}) F.of hle) := by
  have hΦ : ∀ x : A, F.quotientAddIdealEquiv a hc
      (Ideal.quotientMap (Ideal.span {F.of a}) F.of hle (Ideal.Quotient.mk _ x)) =
        (F.addIdeal (Ideal.span {a})).of x := by
    intro x
    rw [Ideal.quotientMap_mk]
    exact (F.quotientAddIdealEquiv_mk a hc _).trans (F.addIdealMap_of _ x)
  have hof : ∀ (x : A) (n : ℕ), ((F.addIdeal (Ideal.span {a})).of x).val n =
      Ideal.Quotient.mk _ x := fun _ _ => rfl
  have hNle : (F.addIdeal (Ideal.span {a})).level N ≤ Ideal.span {a} := sup_le hN le_rfl
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h0 : (F.addIdeal (Ideal.span {a})).of x = 0 := by rw [← hΦ, hy, map_zero]
    have h1 : Ideal.Quotient.mk ((F.addIdeal (Ideal.span {a})).level N) x = 0 :=
      (hof x N).symm.trans (congrFun (congrArg Subtype.val h0) N)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hNle (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  · intro z
    obtain ⟨ξ, rfl⟩ := (F.quotientAddIdealEquiv a hc).symm.surjective z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ξ.val N)
    refine ⟨Ideal.Quotient.mk _ x, (F.quotientAddIdealEquiv a hc).injective ?_⟩
    rw [hΦ, RingEquiv.apply_symm_apply]
    apply Subtype.ext
    funext n
    rw [hof]
    rcases le_total n N with hnN | hNn
    · rw [← (F.addIdeal (Ideal.span {a})).compat ξ hnN, ← hx, Ideal.Quotient.factor_mk]
    · obtain ⟨xn, hxn⟩ := Ideal.Quotient.mk_surjective (ξ.val n)
      have hcomp := (F.addIdeal (Ideal.span {a})).compat ξ hNn
      rw [← hxn, ← hx, Ideal.Quotient.factor_mk] at hcomp
      have hmem : xn - x ∈ (F.addIdeal (Ideal.span {a})).level n :=
        (le_sup_right : Ideal.span {a} ≤ F.level n ⊔ Ideal.span {a})
          (hNle (Ideal.Quotient.eq.mp hcomp))
      rw [← hxn]
      exact (Ideal.Quotient.eq.mpr hmem).symm

end SweepRegularHelpers

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. For `m > 1` and `c = t_m` or `c = [m]_q`,
multiplication by `c` is injective on `B̂^ν`. -/
theorem enlargedEnvelope_regular (U : ToricPresentation e R) (ν : Enlargement) {m : ℕ}
    (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) :
    IsSMulRegular (U.GνSystem ν).limit ((U.GνSystem ν).of (algebraMap S (U.enlarged ν) c)) := by
  exact (U.GνSystem ν).regular_of_colonShrinks _ (sweep_colonShrinks U ν hm hc)

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. `B̂^ν/cˢ = B^ν/cˢ` for `s ≥ 1`: the natural map is
bijective. -/
theorem enlargedEnvelope_quotient_bijective (U : ToricPresentation e R) (ν : Enlargement)
    {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) {s : ℕ} (hs : 1 ≤ s) :
    Function.Bijective (Ideal.quotientMap
      (Ideal.span {(U.GνSystem ν).of (algebraMap S (U.enlarged ν) (c ^ s))}) (U.GνSystem ν).of
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))) :
        Ideal.span {algebraMap S (U.enlarged ν) (c ^ s)} ≤
          (Ideal.span {(U.GνSystem ν).of (algebraMap S (U.enlarged ν) (c ^ s))}).comap
            (U.GνSystem ν).of)) := by
  have hcs : (U.GνSystem ν).ColonShrinks (algebraMap S (U.enlarged ν) (c ^ s)) := by
    rw [map_pow]
    exact sweep_colonShrinks_pow _ _ (sweep_colonShrinks U ν hm hc) s
  have hN : U.Gν ν (s * m) ≤ Ideal.span {algebraMap S (U.enlarged ν) (c ^ s)} := by
    rw [ToricPresentation.sweep_Gν_def]
    exact Ideal.mul_le_left.trans
      (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (sweep_pow_dvd_d hm hc s)))
  exact sweep_quotient_bijective (U.GνSystem ν) _ hcs (s * m) hN _

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. "The same argument on scalars gives
`ℋ/(cˢ) = S/(cˢ)`": for `m > 1`, `c = t_m` or `c = [m]_q`, and `s ≥ 1`, the natural map
`S/(cˢ) → ℋ/(cˢ)` is bijective. For `c = t_m` this is also `quotient_bijective`. -/
theorem quotient_bijective_of_isCyclOrQInt {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c)
    {s : ℕ} (hs : 1 ≤ s) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {algebraMap S Habiro (c ^ s)})
      (algebraMap S Habiro) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))) :
        Ideal.span {c ^ s} ≤ (Ideal.span {algebraMap S Habiro (c ^ s)}).comap
          (algebraMap S Habiro))) := by
  refine (sweep_bijective_iff (algebraMap S Habiro) (c ^ s) _).mpr ?_
  rcases hc with rfl | rfl
  · exact (sweep_bijective_iff _ _ _).mp (quotient_bijective (Or.inr ⟨m, hm, rfl⟩) hs)
  · rw [qInt_eq_prod_cycl (by omega), ← Finset.prod_pow]
    refine sweep_scalar_prod hs _ (fun j hj => ?_)
    have hj' := Finset.mem_erase.mp hj
    have hpos := Nat.pos_of_mem_divisors hj'.2
    omega

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section SweepTriangleHelpers

/-- The sequence `0 → A/(Y) → A/(XY) → A/(X) → 0`, the first map being multiplication
by `X`. -/
private def sweepSeq {A : Type} [CommRing A] (X Y : A) : ShortComplex (ModuleCat.{0} A) :=
  ShortComplex.mk
    (X₁ := ModuleCat.of A (A ⧸ Ideal.span {Y})) (X₂ := ModuleCat.of A (A ⧸ Ideal.span {X * Y}))
    (X₃ := ModuleCat.of A (A ⧸ Ideal.span {X}))
    (ModuleCat.ofHom (Submodule.mapQ (Ideal.span {Y}) (Ideal.span {X * Y})
      (LinearMap.lsmul A A X) (fun z hz => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        exact Submodule.mem_comap.mpr (Ideal.mem_span_singleton'.mpr ⟨c, by
          rw [LinearMap.lsmul_apply, smul_eq_mul]
          ring⟩))))
    (ModuleCat.ofHom (Submodule.mapQ (Ideal.span {X * Y}) (Ideal.span {X}) LinearMap.id
      (fun _ hz => Ideal.span_singleton_le_span_singleton.mpr (Dvd.intro Y rfl) hz)))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Ideal.mem_span_singleton'.mpr ⟨a, mul_comm a X⟩))

private theorem sweepSeq_shortExact {A : Type} [CommRing A] (X Y : A) (hX : IsLeftRegular X) :
    (sweepSeq X Y).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun y => ?_) ?_ ?_
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hb)
      exact ⟨Submodule.Quotient.mk c, congrArg Submodule.Quotient.mk ((mul_comm X c).trans hc)⟩
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact ConcreteCategory.congr_hom (sweepSeq X Y).zero z
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
    have ha : a = c * Y := (hX ((mul_left_comm c X Y).symm.trans hc).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨c, ha.symm⟩)
  · intro y
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk b, rfl⟩

/-- The cyclic module `ℋ/(x)` in degree zero. -/
private def sweepM (x : Habiro) : DerivedCategory (ModuleCat.{0} Habiro) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {x}))

/-- Tensoring with a fixed object is triangulated in the cyclic module: vanishing passes
from `ℋ/(X)` and `ℋ/(Y)` to `ℋ/(XY)` when `X` is regular. -/
private theorem sweep_isZero_mul (W : DerivedCategory (ModuleCat.{0} Habiro)) (X Y : Habiro)
    (hX : IsLeftRegular X)
    (h1 : IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj (sweepM X)))
    (h2 : IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj (sweepM Y))) :
    IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj (sweepM (X * Y))) := by
  let T := canonicalDerivedTensorProduct Habiro
  let F := T.tensor.obj W
  let := T.commShift_right W
  have := T.exact_right W
  have hd := F.map_distinguished _ (sweepSeq_shortExact X Y hX).singleTriangle_distinguished
  exact (Triangle.isZero₂_iff _ hd).mpr ⟨h2.eq_of_src _ _, h1.eq_of_tgt _ _⟩

/-- For a cone `W` of `η`, the map `η ⊗ᴸ M` is an isomorphism exactly when `W ⊗ᴸ M`
vanishes. -/
private theorem sweep_isIso_iff {K C W : DerivedCategory (ModuleCat.{0} Habiro)} (η : K ⟶ C)
    (a : C ⟶ W) (b : W ⟶ K⟦(1 : ℤ)⟧) (hT : Triangle.mk η a b ∈ distTriang _)
    (M : DerivedCategory (ModuleCat.{0} Habiro)) :
    IsIso (((canonicalDerivedTensorProductFunctor Habiro).map η).app M) ↔
      IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj M) := by
  let T := canonicalDerivedTensorProduct Habiro
  let L := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  exact (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).symm

private theorem sweep_isZero_prod (W : DerivedCategory (ModuleCat.{0} Habiro)) {s : ℕ}
    (hW : ∀ j, 1 < j → IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj
      (sweepM (algebraMap S Habiro (cycl j ^ s)))))
    (T : Finset ℕ) (hne : T.Nonempty) (hT : ∀ j ∈ T, 1 < j) :
    IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj
      (sweepM (algebraMap S Habiro (∏ j ∈ T, cycl j ^ s)))) := by
  revert hT
  induction hne using Finset.Nonempty.cons_induction with
  | singleton j =>
    intro hT
    rw [Finset.prod_singleton]
    exact hW j (hT j (Finset.mem_singleton_self j))
  | cons j T hj hne ih =>
    intro hT
    have hj1 : 1 < j := hT j (Finset.mem_cons_self j T)
    rw [Finset.prod_cons, map_mul]
    refine sweep_isZero_mul W _ _ ?_ (hW j hj1) (ih fun i hi => hT i (Finset.mem_cons_of_mem hi))
    rw [map_pow]
    exact IsLeftRegular.pow s (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨j, hj1, rfl⟩)).left

end SweepTriangleHelpers

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. `C_ν/ᴸcˢ = E_ν/ᴸcˢ` for `s ≥ 1`: there is a morphism
`η : E_ν ⟶ C_ν` inducing an isomorphism on derived quotients modulo `cˢ` simultaneously
for all `m > 1`, `c = t_m` or `c = [m]_q`, and `s ≥ 1`. Naturality of `η` across
`s = 1, 2` identifies the Bockstein triangles and décalages used in Theorems 10.5.1
and 10.6.3. -/
theorem enlarged_cyclotomic_quotient (ν : Enlargement) (A : SmoothZ)
    {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C) :
    ∃ η : derivedTotal (enlargedData ν) A ⟶ C,
      ∀ {m : ℕ}, 1 < m → ∀ {c : S}, IsCyclOrQInt m c → ∀ {s : ℕ}, 1 ≤ s →
        let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
          (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (c ^ s)}))
        IsIso (((canonicalDerivedTensorProductFunctor Habiro).map η).app M) := by
  obtain ⟨η, hη⟩ := cyclotomicCompletion_quotient hC
  refine ⟨η, fun {m} hm {c} hc {s} hs => ?_⟩
  rcases hc with rfl | rfl
  · exact hη (Or.inr ⟨m, hm, rfl⟩) hs
  · obtain ⟨W, a, b, hT⟩ := distinguished_cocone_triangle η
    have hW : ∀ j, 1 < j → IsZero (((canonicalDerivedTensorProductFunctor Habiro).obj W).obj
        (sweepM (algebraMap S Habiro (cycl j ^ s)))) := fun j hj =>
      (sweep_isIso_iff η a b hT _).mp (hη (Or.inr ⟨j, hj, rfl⟩) hs)
    have key := sweep_isZero_prod W hW (m.divisors.erase 1)
      ⟨m, Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self m (by omega)⟩⟩ (fun j hj => by
        have hj' := Finset.mem_erase.mp hj
        have hpos := Nat.pos_of_mem_divisors hj'.2
        omega)
    rw [Finset.prod_pow, ← qInt_eq_prod_cycl (by omega)] at key
    exact (sweep_isIso_iff η a b hT _).mpr key

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. Localization at the new denominators leaves
every quotient by `hˢ` unchanged, since `t_j(1) = 1`: the inclusion `B → B^ν` induces
a bijection `B/hˢ → B^ν/hˢ` (the image of the ideal `hˢB` generates `hˢB^ν`). -/
theorem enlarged_quotient_h_bijective (U : ToricPresentation e R) (ν : Enlargement) (s : ℕ) :
    Function.Bijective (Ideal.quotientMap
      ((Ideal.span {U.scalar (h ^ s)}).map (U.toEnlarged ν)) (U.toEnlarged ν) Ideal.le_comap_map) := by
  have hιval : ∀ b, ((U.toEnlarged ν b : U.enlarged ν) : Localization (commonDenominators e)) =
      U.toCommon b := fun _ => rfl
  have hια : ∀ c : S, U.toEnlarged ν (U.scalar c) = algebraMap S (U.enlarged ν) c := by
    intro c
    apply Subtype.ext
    rw [hιval, Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e))]
    exact U.toCommon.commutes _
  have hιinj : Function.Injective (U.toEnlarged ν) := fun a b hab =>
    U.toCommon_injective ((hιval a).symm.trans ((congrArg Subtype.val hab).trans (hιval b)))
  have hdecomp : ∀ x : U.enlarged ν, ∃ (D v w : S) (b : U.toAmbient.Bf U.J),
      D * v + h ^ s * w = 1 ∧ algebraMap S (U.enlarged ν) D * x = U.toEnlarged ν b := by
    intro x
    obtain ⟨D, hD, b, hb⟩ := sweep_exists_denominator U ν x.1 x.2
    obtain ⟨v, w, hvw⟩ := hD.pow_right (n := s)
    exact ⟨D, v, w, b, by linear_combination hvw, Subtype.ext ((hιval b).trans hb).symm⟩
  have hspan : (Ideal.span {U.scalar (h ^ s)}).map (U.toEnlarged ν) =
      Ideal.span {algebraMap S (U.enlarged ν) (h ^ s)} := by
    rw [Ideal.map_span, Set.image_singleton, hια]
  let σ : S →+* U.toAmbient.Bf U.J :=
    (algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])
  have hσ : ∀ c, U.scalar c = σ c := fun _ => rfl
  constructor
  · refine Ideal.quotientMap_injective' fun b0 hb0 => ?_
    rw [Ideal.mem_comap, hspan] at hb0
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hb0
    obtain ⟨D, v, w, b, hvw, hb⟩ := hdecomp x
    have h1 : σ D * b0 = b * σ (h ^ s) := by
      apply hιinj
      rw [map_mul, map_mul, ← hσ, ← hσ, hια, hια, ← hx, ← hb, mul_assoc]
    have h2 : σ D * σ v + σ (h ^ s) * σ w = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hvw, map_one]
    rw [hσ]
    exact Ideal.mem_span_singleton'.mpr ⟨σ v * b + σ w * b0, by
      linear_combination (-(σ v)) * h1 + b0 * h2⟩
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨D, v, w, b, hvw, hb⟩ := hdecomp x
    refine ⟨Ideal.Quotient.mk _ (U.scalar v * b), ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq.mpr ?_).symm
    rw [hspan]
    have h2 : algebraMap S (U.enlarged ν) D * algebraMap S (U.enlarged ν) v +
        algebraMap S (U.enlarged ν) (h ^ s) * algebraMap S (U.enlarged ν) w = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hvw, map_one]
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S (U.enlarged ν) w * x, ?_⟩
    rw [map_mul, hια]
    linear_combination (-(algebraMap S (U.enlarged ν) v)) * hb + x * h2

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. The colon estimate of Lemma 4.1.1 for the
enlarged algebra: `(G^ν_{n+s} : hˢ) ⊂ G^ν_n`. -/
theorem Gν_colon (U : ToricPresentation e R) (ν : Enlargement) (n s : ℕ) :
    (U.Gν ν (n + s)).colon {algebraMap S (U.enlarged ν) h ^ s} ≤ U.Gν ν n := by
  intro x hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul, ToricPresentation.sweep_Gν_def] at hx
  obtain ⟨y, hy, hxy⟩ := Ideal.mem_span_singleton_mul.mp hx
  rw [ToricPresentation.sweep_Gν_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x = algebraMap S (U.enlarged ν) (d 0) * x := by rw [d_zero, map_one, one_mul]
    rw [hx0]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      ((ToricPresentation.sweep_mem_Fν_iff U ν 0 x).mpr (sweep_taylor_zero U _))
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero, mul_one] at hxy
    rw [← hxy]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy
  obtain ⟨D₁, v₁, w₁, bx, h₁, hbx⟩ := sweep_decomp U ν s x
  obtain ⟨D₂, v₂, w₂, by', h₂, hby⟩ := sweep_decomp U ν s y
  have hι : Function.Injective (U.toEnlarged ν) := fun a b hab =>
    U.toCommon_injective (congrArg Subtype.val hab)
  have hyT : U.taylorExpansion (n + s) (y : Localization (commonDenominators e)) = 0 :=
    (ToricPresentation.sweep_mem_Fν_iff U ν (n + s) y).mp hy
  -- the equation `hˢ (D x) = d_(n+s) (D y)` in `B`
  have hB : U.scalar D₂ * bx * U.scalar (h ^ s) =
      U.scalar (d (n + s)) * (U.scalar D₁ * by') := by
    apply hι
    rw [map_mul, map_mul, map_mul, map_mul, sweep_toEnlarged_scalar, sweep_toEnlarged_scalar,
      sweep_toEnlarged_scalar, sweep_toEnlarged_scalar, ← hbx, ← hby, map_pow]
    linear_combination (-(algebraMap S (U.enlarged ν) D₁ * algebraMap S (U.enlarged ν) D₂)) * hxy
  have hFy : U.scalar D₁ * by' ∈ U.fractional.F (n + s) := by
    refine (sweep_mem_F_iff U (n + s) (by omega) _).mpr ?_
    rw [sweep_tau_eq]
    have hval : U.toCommon (U.scalar D₁ * by') =
        algebraMap S (Localization (commonDenominators e)) (D₁ * D₂) * (y : Localization (commonDenominators e)) :=
      congrArg Subtype.val (show U.toEnlarged ν (U.scalar D₁ * by') =
        algebraMap S (U.enlarged ν) (D₁ * D₂) * y by
          rw [map_mul, sweep_toEnlarged_scalar, ← hby, map_mul, mul_assoc])
    exact (congrArg (U.taylorExpansion (n + s)) hval).trans
      ((map_mul _ _ _).trans ((congrArg (_ * ·) hyT).trans (mul_zero _)))
  have hpar : U.scalar (h ^ s) = parameter (U.toAmbient.Bf U.J) ^ s := by
    simp only [ToricPresentation.scalar, parameter, map_pow]
  have hcol : (U.fractional.G (n + s)).colon {parameter (U.toAmbient.Bf U.J) ^ s} ≤ U.fractional.G n :=
    U.fractional.G_colon_pow ⟨n, hn⟩ ⟨s, hs⟩
  have hG : U.scalar D₂ * bx ∈ U.fractional.G n := by
    refine hcol (Submodule.mem_colon_singleton.mpr ?_)
    refine (sweep_mem_G_iff U (n + s) (by omega) _).mpr ⟨_, hFy, ?_⟩
    exact hB.symm.trans (congrArg (U.scalar D₂ * bx * ·) hpar)
  obtain ⟨z, hz, hzx⟩ := (sweep_mem_G_iff U n hn _).mp hG
  have hzF : U.toEnlarged ν z ∈ U.Fν ν n :=
    (ToricPresentation.sweep_mem_Fν_iff U ν n _).mpr
      ((sweep_tau_eq U n hn z).symm.trans ((sweep_mem_F_iff U n hn z).mp hz))
  have hyF : y ∈ U.Fν ν n :=
    (ToricPresentation.sweep_mem_Fν_iff U ν n y).mpr
      (sweep_taylor_le U (Nat.le_add_right n s) _ hyT)
  obtain ⟨c, hc⟩ := sweep_d_dvd (Nat.le_add_right n s)
  have h3 : algebraMap S (U.enlarged ν) (d n) * (algebraMap S (U.enlarged ν) c * y) = x * algebraMap S (U.enlarged ν) h ^ s := by
    rw [← mul_assoc, ← map_mul, ← hc]
    exact hxy
  have hzx' : algebraMap S (U.enlarged ν) (d n) * U.toEnlarged ν z = algebraMap S (U.enlarged ν) D₂ * (algebraMap S (U.enlarged ν) D₁ * x) := by
    rw [← sweep_toEnlarged_scalar U ν (d n), ← map_mul, hzx, map_mul, sweep_toEnlarged_scalar,
      hbx]
  have H1 : algebraMap S (U.enlarged ν) D₁ * algebraMap S (U.enlarged ν) v₁ + algebraMap S (U.enlarged ν) h ^ s * algebraMap S (U.enlarged ν) w₁ = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_add, h₁, map_one]
  have H2 : algebraMap S (U.enlarged ν) D₂ * algebraMap S (U.enlarged ν) v₂ + algebraMap S (U.enlarged ν) h ^ s * algebraMap S (U.enlarged ν) w₂ = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_add, h₂, map_one]
  have hx' : x = algebraMap S (U.enlarged ν) (d n) * (algebraMap S (U.enlarged ν) v₁ * algebraMap S (U.enlarged ν) v₂ * U.toEnlarged ν z +
      (algebraMap S (U.enlarged ν) w₁ * (algebraMap S (U.enlarged ν) D₂ * algebraMap S (U.enlarged ν) v₂ + algebraMap S (U.enlarged ν) h ^ s * algebraMap S (U.enlarged ν) w₂) +
        algebraMap S (U.enlarged ν) w₂ * algebraMap S (U.enlarged ν) D₁ * algebraMap S (U.enlarged ν) v₁) * (algebraMap S (U.enlarged ν) c * y)) := by
    linear_combination (-(algebraMap S (U.enlarged ν) v₁ * algebraMap S (U.enlarged ν) v₂)) * hzx' -
      (algebraMap S (U.enlarged ν) w₁ * (algebraMap S (U.enlarged ν) D₂ * algebraMap S (U.enlarged ν) v₂ + algebraMap S (U.enlarged ν) h ^ s * algebraMap S (U.enlarged ν) w₂) +
        algebraMap S (U.enlarged ν) w₂ * algebraMap S (U.enlarged ν) D₁ * algebraMap S (U.enlarged ν) v₁) * h3 -
      x * (algebraMap S (U.enlarged ν) D₂ * algebraMap S (U.enlarged ν) v₂ + algebraMap S (U.enlarged ν) h ^ s * algebraMap S (U.enlarged ν) w₂) * H1 - x * H2
  rw [hx']
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hzF)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hyF)))

namespace EnlargedTaylor

open ToricPresentation

variable (U : ToricPresentation e R) (ν : Enlargement)

private theorem fractions_mod (s : ℕ) :
    (∀ x, algebraMap S (U.enlarged ν) (h ^ s) ∣ U.toEnlarged ν x → U.scalar (h ^ s) ∣ x) ∧
    (∀ y, ∃ x, algebraMap S (U.enlarged ν) (h ^ s) ∣ y - U.toEnlarged ν x) := by
  have hb : ∀ hle : Ideal.span {U.scalar (h ^ s)} ≤
      ((Ideal.span {U.scalar (h ^ s)}).map (U.toEnlarged ν)).comap (U.toEnlarged ν),
      Function.Bijective (Ideal.quotientMap _ (U.toEnlarged ν) hle) :=
    fun _ => enlarged_quotient_h_bijective U ν s
  rw [Ideal.map_span, Set.image_singleton] at hb
  rw [← sweep_toEnlarged_scalar]
  refine (sweep_bijective_iff _ _ _).mp (hb ?_)
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  exact Ideal.mem_span_singleton_self _

private theorem order_iff (n : ℕ) (hn : 0 < n) (x : U.toAmbient.Bf U.J) :
    U.toEnlarged ν x ∈ U.Fν ν n ↔ x ∈ U.fractional.F n := by
  rw [sweep_mem_F_iff U n hn, sweep_tau_eq]
  rfl

-- The original envelope uses H. At index 3n it maps into the enlarged G-level n.
private theorem level (n : ℕ) :
    U.fractional.H (3*n) ≤ (U.Gν ν n).comap (U.toEnlarged ν) := by
  refine (U.fractional.H_three_le_G n).trans ?_
  intro x hx
  rw [Ideal.mem_comap]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := U.a_mem_Gν ν 0
    rw [a, Finset.range_zero, Finset.prod_empty, map_one] at h1
    exact (U.Gν ν 0).mem_of_dvd (one_dvd _) h1
  obtain ⟨v, hv, rfl⟩ := (sweep_mem_G_iff U n hn x).mp hx
  rw [map_mul, sweep_toEnlarged_scalar]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((order_iff U ν n hn v).mpr hv)

-- Lift the order-n factor modulo hⁿ, so that it retains its rational Taylor order.
private theorem lift_level (n : ℕ) (hn : 0 < n) (y : U.enlarged ν) (hy : y ∈ U.Gν ν n) :
    ∃ x ∈ U.fractional.G n, algebraMap S (U.enlarged ν) h ∣ y - U.toEnlarged ν x := by
  obtain ⟨v, hv, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨u, hu⟩ := (fractions_mod U ν n).2 v
  have hp : algebraMap S (U.enlarged ν) (h ^ n) ∈ U.Fν ν n := by
    rw [← sweep_toEnlarged_scalar, order_iff U ν n hn, ToricPresentation.scalar, map_pow, map_pow]
    exact h_pow_mem_F U.fractional n
  have hf : u ∈ U.fractional.F n := (order_iff U ν n hn u).mp (by
    simpa only [sub_sub_cancel] using sub_mem hv ((U.Fν ν n).mem_of_dvd hu hp))
  refine ⟨U.scalar (d n) * u, (sweep_mem_G_iff U n hn _).mpr ⟨u, hf, rfl⟩, ?_⟩
  rw [map_mul, sweep_toEnlarged_scalar, ← mul_sub]
  exact dvd_mul_of_dvd_right ((map_dvd _ (dvd_pow_self h hn.ne')).trans hu) _

private theorem reflect_level (n : ℕ) :
    (U.Gν ν n ⊔ Ideal.span {algebraMap S (U.enlarged ν) h}).comap (U.toEnlarged ν) ≤
      U.fractional.H n ⊔ Ideal.span {U.scalar h} := by
  refine le_trans ?_ (sup_le_sup_right (U.fractional.G_le_H n) _)
  intro x hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Ideal.mem_sup_left (show x ∈ U.fractional.G 0 from Submodule.mem_top)
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (Ideal.mem_comap.mp hx)
  obtain ⟨u, hu, hd⟩ := lift_level U ν n hn y hy
  have hi := (fractions_mod U ν 1).1
  rw [pow_one] at hi
  have hx' : U.scalar h ∣ x - u := hi _ (by
    rw [map_sub, ← he, add_sub_right_comm]
    exact dvd_add hd (Ideal.mem_span_singleton.mp hz))
  exact Submodule.mem_sup.mpr ⟨u, hu, x-u, Ideal.mem_span_singleton.mpr hx', add_sub_cancel _ _⟩

private def inclusion : U.habiroEnvelope →+* U.enlargedEnvelope ν :=
  U.fractional.HSystem.map (U.GνSystem ν) (U.toEnlarged ν) (3 * ·)
    (fun _ _ hle => Nat.mul_le_mul_left 3 hle) (level U ν)

private theorem inclusion_scalars (x : Habiro) :
    inclusion U ν (algebraMap Habiro U.habiroEnvelope x) =
      algebraMap Habiro (U.enlargedEnvelope ν) x := by
  apply Subtype.ext
  funext n
  let z : habiroSystem.limit := x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (z.val (3*n))
  have hx := habiroSystem.compat z (show n ≤ 3*n by omega)
  rw [← hs, Ideal.Quotient.factor_mk] at hx
  let σ := (algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])
  have hσ (r : ℕ) : habiroSystem.level r ≤ (U.fractional.H r).comap σ :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H U.fractional r))
  have hν (r : ℕ) : habiroSystem.level r ≤
      (U.Gν ν r).comap (algebraMap S (U.enlarged ν)) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Gν ν r))
  change Ideal.quotientMap _ _ (level U ν n) (Ideal.quotientMap _ _ (hσ (3*n)) (z.val (3*n))) =
    Ideal.quotientMap _ _ (hν n) (z.val n)
  rw [← hs, ← hx, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (sweep_toEnlarged_scalar U ν s)

private def arrow : U.habiroEnvelope ⟶ U.enlargedEnvelope ν :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.habiroEnvelope : Type))
    (Y := (U.enlargedEnvelope ν : Type))
    (show U.habiroEnvelope →ₐ[Habiro] U.enlargedEnvelope ν from
      { inclusion U ν with commutes' := inclusion_scalars U ν })

section Naturality

variable {k : ℕ} {R' : Type} [CommRing R'] [Algebra S R'] {U} {V : ToricPresentation k R'}
  (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)

private theorem coeff (p : P[e]) :
    fractionalMap g (algebraMap P[e] (U.toAmbient.Bf U.J) p) =
      algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom p) := by
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J l).commutes p, fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J l).commutes (g.toRingHom p)]
  exact congrArg (V.toAmbient.includeFraction V.J l)
    (Subtype.ext (IsLocalization.map_eq (M := U.denoms l) (T := V.denoms l)
      (g.maps_denoms l) p))

-- Clear a common denominator, whose image stays a unit under the substitution.
private theorem fractions_natural (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (x : U.toAmbient.Bf U.J) :
    enlargedMap g hg ν (U.toEnlarged ν x) = V.toEnlarged ν (fractionalMap g x) := by
  apply Subtype.ext
  change ToricPresentation.commonMap g (U.toCommon x) = V.toCommon (fractionalMap g x)
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (commonDenominators e) (U.toCommon x)
  have hx : x * algebraMap P[e] (U.toAmbient.Bf U.J) d.val =
      algebraMap P[e] (U.toAmbient.Bf U.J) p := by
    apply U.toCommon_injective
    rw [map_mul, AlgHom.commutes, AlgHom.commutes]
    exact hd
  apply ((IsLocalization.map_units (Localization (commonDenominators e)) d).map
    (ToricPresentation.commonMap g)).mul_right_cancel
  rw [← map_mul, hd, sweep_commonMap_algebraMap, sweep_commonMap_algebraMap,
    ← V.toCommon.commutes (g.toRingHom d.val), ← map_mul, ← coeff g d.val,
    ← map_mul, hx, coeff, AlgHom.commutes]

private theorem arrow_natural (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J) :
    habiroEnvelopeMap g ≫ arrow V ν = arrow U ν ≫ enlargedEnvelopeMap g hg ν := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun n => ?_))
  let z : U.fractional.HSystem.limit := x
  change Ideal.quotientMap _ _ (level V ν n)
      (Ideal.quotientMap _ _ (fractionalMap_H g (3*n)) (z.val (3*n))) =
    Ideal.quotientMap _ _ (enlargedMap_Gν g hg ν n)
      (Ideal.quotientMap _ _ (level U ν n) (z.val (3*n)))
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (z.val (3*n))
  rw [← hp]
  exact congrArg (Ideal.Quotient.mk (V.Gν ν n)) (fractions_natural ν g hg p).symm

end Naturality

local notation "H" => algebraMap S Habiro h
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)

private theorem smul_source (x : U.habiroEnvelope) :
    H • x = U.fractional.HSystem.of (U.scalar h) * (show U.fractional.HSystem.limit from x) := by
  rw [Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap]
  rfl

private theorem smul_target (x : U.enlargedEnvelope ν) :
    H • x = (U.GνSystem ν).of (algebraMap S (U.enlarged ν) h) *
      (show (U.GνSystem ν).limit from x) := by
  rw [Algebra.smul_def]
  exact congrArg (· * (show (U.GνSystem ν).limit from x))
    (habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id
      (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Gν ν r))) h)

private theorem arrow_reduction : Reduction H ((U₀).map (arrow U ν)) := by
  have hc : U.fractional.HSystem.ColonShrinks (U.scalar h) := by
    have hG := U.fractional.G_colonShrinks 1
    rw [PNat.val_ofNat, pow_one] at hG
    intro n
    obtain ⟨m, hm, hcol⟩ := hG n
    exact ⟨3*m, by omega, fun x hx =>
      U.fractional.G_le_H n (hcol x (U.fractional.H_three_le_G m hx))⟩
  have hd : (U.GνSystem ν).ColonShrinks (algebraMap S (U.enlarged ν) h) := by
    refine fun n => ⟨n+1, Nat.le_succ n, fun x hx => Gν_colon U ν n 1 ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_one, mul_comm]
    exact hx
  have hs := (fractions_mod U ν 1).2
  rw [pow_one] at hs
  obtain ⟨lift, ker⟩ := map_modulo U.fractional.HSystem (U.GνSystem ν) (U.toEnlarged ν)
    (u := (3 * ·)) (fun _ _ hle => Nat.mul_le_mul_left 3 hle) (level U ν) (fun _ => by omega)
    (sweep_toEnlarged_scalar U ν h) hc hd (reflect_level U ν) hs
  refine ⟨fun x y he => U.fractional.HSystem.regular_of_colonShrinks _ hc
      ((smul_source U x).symm.trans (he.trans (smul_source U y))),
    fun x y he => (U.GνSystem ν).regular_of_colonShrinks _ hd
      ((smul_target U ν x).symm.trans (he.trans (smul_target U ν y))), ?_, ?_⟩
  · intro y
    obtain ⟨x, z, hz⟩ := lift y
    exact ⟨x, z, hz.trans (smul_target U ν z).symm⟩
  · intro x y he
    obtain ⟨z, hz⟩ := ker x ⟨y, he.trans (smul_target U ν y)⟩
    exact ⟨z, hz.trans (smul_source U z).symm⟩

end EnlargedTaylor

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. The two new constructions have the Taylor comparison
of Proposition 10.1.1.
Deviation: as in `taylor_comparison`, the equivalence is stated for each `A` and each
choice of the two derived limits, not as a natural equivalence. -/
theorem enlarged_taylor_comparison (ν : Enlargement) (A : SmoothZ)
    {C T : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C) (hT : IsTaylorCompletion C T) :
    Nonempty (T ≅ taylorRestrictedCochains A) := by
  exact EnlargedTaylor.comparison (enlargedData ν) (fun U => EnlargedTaylor.arrow U ν)
    (fun g hg => EnlargedTaylor.arrow_natural ν g hg)
    (fun U => EnlargedTaylor.arrow_reduction U ν) A hC hT

end Masullo.ADII.Hab
