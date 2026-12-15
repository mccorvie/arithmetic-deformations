module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve.Presentation

/-! Complete (I.3.5.4.2), p. 106, and ADII v1, proof of Theorem 9.3.1, p. 26.
Maps of the actual factorial completions, including the coefficient formula and
the simultaneous functoriality in the simplex and the generating sets.
The substitutions also preserve base derivatives on polynomial rings,
localizations and the prime factors of the coproduct. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}

variable {a b c : SimplexCategory}

section

/-- Paper: Complete (I.3.5.4.2), p. 106.
On polynomial coefficients the map of the primewise coproducts applies the
underlying polynomial homomorphism. -/
theorem fractional_coeff {n m : ℕ} {T T' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']
    {U : ToricPresentation n T} {U' : ToricPresentation m T'}
    (g : PresentationMap U.toAmbient U.J U'.toAmbient U'.J) (x : P[n]) :
    ToricPresentation.fractionalMap g (algebraMap P[n] (U.toAmbient.Bf U.J) x) =
      algebraMap P[m] (U'.toAmbient.Bf U'.J) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x,
    ToricPresentation.fractionalMap_includeFraction,
    ← (U'.toAmbient.includeFraction U'.J p).commutes (g.toRingHom x)]
  exact congrArg (U'.toAmbient.includeFraction U'.J p) (Subtype.ext
    (IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := U'.toAmbient.denoms p)
      (g.maps_denoms p) x))

end

/-- Paper: Complete (I.3.5.4.2), p. 106. Map of the actual h-factorial
completions of the primewise coproducts along a simultaneous substitution. -/
@[expose] def envelopeMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    (toric F V a).habiroEnvelope ⟶ (toric F W b).habiroEnvelope :=
  ToricPresentation.habiroEnvelopeMap (substitution F f V W hw θ).toPresentationMap

/-- Paper: Complete (I.3.5.4.2), p. 106. Before specialization, the
substitution acts on the residues of arbitrary elements of the coproduct. -/
theorem envelopeMap_residue (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (x : (toric F V a).toAmbient.Bf (toric F V a).J) :
    envelopeMap F f V W hw θ ((toric F V a).toHabiroEnvelope x) =
      (toric F W b).toHabiroEnvelope
        (ToricPresentation.fractionalMap (substitution F f V W hw θ).toPresentationMap x) :=
  ToricPresentation.habiroEnvelopeMap_apply (substitution F f V W hw θ).toPresentationMap x

/-- Paper: Complete (I.3.5.4.2), p. 106. The identity acts identically. -/
theorem envelopeMap_id (V : generators F E) (a : SimplexCategory) :
    envelopeMap F (𝟙 E) V V (fun _ hv => hv) (𝟙 a) = 𝟙 _ := by
  simp only [envelopeMap, substitution_id, LabelledMap.toPresentationMap_id]
  exact ToricPresentation.habiroEnvelopeMap_id (toric F V a)

/-- Paper: Complete (I.3.5.4.2), p. 106. Composition on the completed
envelopes, for arbitrary simultaneous substitutions. -/
theorem envelopeMap_comp (f : E ⟶ E') (g : E' ⟶ E'')
    (V : generators F E) (W : generators F E') (Z : generators F E'')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val)
    (hz : ∀ w ∈ W.val, g.hom.hom w ∈ Z.val) (θ : a ⟶ b) (φ : b ⟶ c) :
    envelopeMap F f V W hw θ ≫ envelopeMap F g W Z hz φ =
      envelopeMap F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv)) (θ ≫ φ) := by
  simp only [envelopeMap, substitution_comp F f g V W Z hw hz θ φ,
    LabelledMap.toPresentationMap_comp]
  exact (ToricPresentation.habiroEnvelopeMap_comp (U := toric F V a)
    (V := toric F W b) (W := toric F Z c) (substitution F f V W hw θ).toPresentationMap
    (substitution F g W Z hz φ).toPresentationMap).symm

/-- Paper: Complete (I.3.5.4.2), p. 106. The polynomial coefficient in
the envelope is given by the compatible residues in `B/H_r B`. -/
@[expose] def coefficient (V : generators F E) (a : SimplexCategory) :
    P[d + (a.len + 1) * V.val.card] →+* (toric F V a).habiroEnvelope :=
  (toric F V a).toHabiroEnvelope.comp (algebraMap _ _)

/-- Paper: Complete (I.3.5.4.2), p. 106. On the ground ring the polynomial
coefficient agrees with the Habiro scalar action. -/
theorem coefficient_C (V : generators F E) (a : SimplexCategory) (s : S) :
    coefficient F V a (MvPolynomial.C s) =
      algebraMap Habiro (toric F V a).habiroEnvelope (algebraMap S Habiro s) :=
  (toric F V a).toHabiroEnvelope_algebraMap s

/-- Paper: Complete (I.3.5.4.2), p. 106. The map on a polynomial
coefficient applies the indicated relabelling before taking residues. -/
theorem envelopeMap_coefficient (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (p : P[d + (a.len + 1) * V.val.card]) :
    envelopeMap F f V W hw θ (coefficient F V a p) =
      coefficient F W b ((substitution F f V W hw θ).toRingHom p) := by
  let u := substitution F f V W hw θ
  refine (envelopeMap_residue F f V W hw θ (algebraMap _ _ p)).trans ?_
  apply congrArg (toric F W b).toHabiroEnvelope
  refine (fractional_coeff (U := toric F V a) (U' := toric F W b)
    u.toPresentationMap p).trans ?_
  exact congrArg (algebraMap _ _) (RingHom.congr_fun u.toPresentationMap_toRingHom p)

/-- Paper: Complete (I.3.5.4.2), p. 106. The completed envelope maps
fix the common polynomial algebra. -/
theorem envelopeMap_base (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (p : P[d]) :
    envelopeMap F f V W hw θ (coefficient F V a (basePolynomial F V a p)) =
      coefficient F W b (basePolynomial F W b p) := by
  rw [envelopeMap_coefficient, substitution_base]

/-- Paper: Complete (I.3.5.4.2), p. 106. The map on a moving variable
in the completed envelope, with no condition on the value of `f(v)`. -/
theorem envelopeMap_Y (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (j : Fin (a.len + 1)) (v : V.val) :
    envelopeMap F f V W hw θ (coefficient F V a (Y F V a j v)) =
      coefficient F W b (Y F W b (θ.toOrderHom j) ⟨f.hom.hom v.val, hw _ v.property⟩) := by
  rw [envelopeMap_coefficient, substitution_Y]

/-- Paper: Complete (I.3.5.4.2), p. 106. The finite cosimplicial Habiro
algebra, with simplex maps acting only on the copy number. -/
@[expose] def stage (V : generators F E) : SimplexCategory ⥤ CommAlgCat.{0} Habiro where
  obj a := (toric F V a).habiroEnvelope
  map θ := envelopeMap F (𝟙 E) V V (fun _ hv => hv) θ
  map_id a := envelopeMap_id F V a
  map_comp θ φ := by
    simpa only [Category.comp_id] using
      (envelopeMap_comp F (𝟙 E) (𝟙 E) V V V (fun _ hv => hv) (fun _ hv => hv) θ φ).symm

/-- Paper: Complete (I.3.5.4.2), p. 106. Substitution induces a map of
cosimplicial algebras for every admissible target set. -/
@[expose] def stageMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) : stage F V ⟶ stage F W where
  app a := envelopeMap F f V W hw (𝟙 a)
  naturality a b θ := by
    have h₁ := envelopeMap_comp F (𝟙 E) f V V W (fun _ hv => hv) hw θ (𝟙 b)
    have h₂ := envelopeMap_comp F f (𝟙 E') V W W hw (fun _ hv => hv) (𝟙 a) θ
    simp only [Category.id_comp, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm

/-- Paper: Complete (I.3.5.4.2), p. 106. The identity gives the identity
on a fixed generating set. -/
theorem stageMap_id (V : generators F E) :
    stageMap F (𝟙 E) V V (fun _ hv => hv) = 𝟙 _ :=
  NatTrans.ext (funext (envelopeMap_id F V))

/-- Paper: Complete (I.3.5.4.2), p. 106. Substitutions and transitions
through any intermediate stage compose exactly. -/
theorem stageMap_comp (f : E ⟶ E') (g : E' ⟶ E'')
    (V : generators F E) (W : generators F E') (Z : generators F E'')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val)
    (hz : ∀ w ∈ W.val, g.hom.hom w ∈ Z.val) :
    stageMap F f V W hw ≫ stageMap F g W Z hz =
      stageMap F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv)) := by
  apply NatTrans.ext
  funext a
  have h := envelopeMap_comp F f g V W Z hw hz (𝟙 a) (𝟙 a)
  rw [Category.comp_id] at h
  exact h

/-- Paper: Complete (I.3.5.4.2), p. 106. A substitution on a coefficient
of the form `Y_{j,v}` keeps its copy number, even for base-valued images. -/
theorem stageMap_Y (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) :
    (stageMap F f V W hw).app a (coefficient F V a (Y F V a j v)) =
      coefficient F W a (Y F W a j ⟨f.hom.hom v.val, hw _ v.property⟩) :=
  envelopeMap_Y F f V W hw (𝟙 a) j v

/-- Paper: Complete (I.3.5.4.2), p. 106. The filtered diagram with
transition maps given by relabelling along inclusions. -/
@[expose] def stages (E : (smoothAlgebras R).FullSubcategory) :
    generators F E ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro) where
  obj V := stage F V
  map {V W} i := stageMap F (𝟙 E) V W (fun _ hv => leOfHom i hv)
  map_id V := stageMap_id F V
  map_comp {V W Z} i j := by
    simpa only [Category.comp_id] using (stageMap_comp F (𝟙 E) (𝟙 E) V W Z
      (fun _ hv => leOfHom i hv) (fun _ hw => leOfHom j hw)).symm

/-- Paper: Complete (I.3.5.4.2), p. 106. A transition preserves every
moving coordinate, viewed in the larger generating set. -/
theorem transition_Y {V W : generators F E} (u : V ⟶ W) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) :
    ((stages F E).map u).app a (coefficient F V a (Y F V a j v)) =
      coefficient F W a (Y F W a j ⟨v.val, leOfHom u v.property⟩) :=
  stageMap_Y F (𝟙 E) V W (fun _ hv => leOfHom u hv) a j v

/-- Paper: Complete (I.3.5.4.2), p. 106. The coface skipping slot `i`. -/
@[expose] def coface (V : generators F E) {n : ℕ} (i : Fin (n + 2)) :
    (stage F V).obj ⦋n⦌ ⟶ (stage F V).obj ⦋n + 1⦌ :=
  (stage F V).map (δ i)

/-- Paper: Complete (I.3.5.4.2), p. 106. The codegeneracy identifying
slots `i` and `i+1`. -/
@[expose] def codegeneracy (V : generators F E) {n : ℕ} (i : Fin (n + 1)) :
    (stage F V).obj ⦋n + 1⦌ ⟶ (stage F V).obj ⦋n⦌ :=
  (stage F V).map (σ i)

/-- Paper: Complete (I.3.5.4.2), p. 106. A coface sends `Y_{j,v}` to
the corresponding coordinate in the list omitting slot `i`. -/
theorem coface_Y (V : generators F E) {n : ℕ} (i : Fin (n + 2))
    (j : Fin (n + 1)) (v : V.val) :
    coface F V i (coefficient F V ⦋n⦌ (Y F V ⦋n⦌ j v)) =
      coefficient F V ⦋n + 1⦌ (Y F V ⦋n + 1⦌ (i.succAbove j) v) :=
  envelopeMap_Y F (𝟙 E) V V (fun _ hv => hv) (δ i) j v

/-- Paper: Complete (I.3.5.4.2), p. 106. The codegeneracy sends the two
adjacent copies to the same coordinate. -/
theorem codegeneracy_Y (V : generators F E) {n : ℕ} (i : Fin (n + 1))
    (j : Fin (n + 2)) (v : V.val) :
    codegeneracy F V i (coefficient F V ⦋n + 1⦌ (Y F V ⦋n + 1⦌ j v)) =
      coefficient F V ⦋n⦌ (Y F V ⦋n⦌ (i.predAbove j) v) :=
  envelopeMap_Y F (𝟙 E) V V (fun _ hv => hv) (σ i) j v

/-! ### Base operators on polynomial presentations -/

/-- Paper: Complete (I.3.5.4.1–2), p. 106. Even if `v` comes from the
base, its moving coordinate in the presentation is no base polynomial. -/
theorem Y_ne_base (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) (p : P[d]) :
    Y F V a j v ≠ basePolynomial F V a p := by
  intro he
  have hv : indices F V a (.inr (j, v)) ∈ (basePolynomial F V a p).vars := by
    rw [← he, Y, MvPolynomial.vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨i, _, hi⟩ := MvPolynomial.mem_vars_rename
    (fun i => indices F V a (.inl i)) p hv
  cases (indices F V a).injective hi

section

private theorem shift_rename {n m : ℕ} (u : Fin n → Fin m) (i : Fin n) (l : Fin m)
    (hu : ∀ k, u k = l ↔ k = i) (p : P[n]) :
    MvPolynomial.rename u (jacksonShift i p) = jacksonShift l (MvPolynomial.rename u p) := by
  suffices h : (MvPolynomial.rename u).comp (jacksonShift i) =
      (jacksonShift l).comp (MvPolynomial.rename u) from DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, jacksonShift, MvPolynomial.rename_X, MvPolynomial.aeval_X,
    apply_ite (MvPolynomial.rename u), map_mul, MvPolynomial.rename_C, hu]

private theorem jackson_rename {n m : ℕ} (u : Fin n → Fin m) (i : Fin n) (l : Fin m)
    (hu : ∀ k, u k = l ↔ k = i) (p : P[n]) :
    MvPolynomial.rename u (jacksonPolynomial i p) =
      jacksonPolynomial l (MvPolynomial.rename u p) := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero l))
  have hdiff := congrArg (MvPolynomial.rename u) (jacksonPolynomial_difference i p)
  rw [map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, (hu i).mpr rfl,
    map_sub, shift_rename u i l hu] at hdiff
  rw [hdiff, jacksonPolynomial_difference]

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Scaling a
common coordinate commutes with every simultaneous polynomial substitution. -/
theorem substitution_shift (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d)
    (x : P[d + (a.len + 1) * V.val.card]) :
    (substitution F f V W hw θ).toRingHom (jacksonShift (indices F V a (.inl i)) x) =
      jacksonShift (indices F W b (.inl i)) ((substitution F f V W hw θ).toRingHom x) :=
  shift_rename (reindex F f V W hw θ) _ _ (reindex_eq_base_iff F f V W hw θ i) x

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The Jackson
derivative in a common coordinate commutes with the polynomial substitutions. -/
theorem substitution_jackson (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d)
    (x : P[d + (a.len + 1) * V.val.card]) :
    (substitution F f V W hw θ).toRingHom (jacksonPolynomial (indices F V a (.inl i)) x) =
      jacksonPolynomial (indices F W b (.inl i)) ((substitution F f V W hw θ).toRingHom x) :=
  jackson_rename (reindex F f V W hw θ) _ _ (reindex_eq_base_iff F f V W hw θ i) x

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Scaling the
base block restricts to the usual scaling of `A₀[q]`. -/
theorem basePolynomial_shift (V : generators F E) (a : SimplexCategory) (i : Fin d) (p : P[d]) :
    basePolynomial F V a (jacksonShift i p) =
      jacksonShift (indices F V a (.inl i)) (basePolynomial F V a p) :=
  shift_rename (fun k => indices F V a (.inl k)) i _
    (fun k => by rw [Equiv.apply_eq_iff_eq, Sum.inl.injEq]) p

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Differentiation
in the base block restricts to the Jackson derivative of `A₀[q]`. -/
theorem basePolynomial_jackson (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (p : P[d]) :
    basePolynomial F V a (jacksonPolynomial i p) =
      jacksonPolynomial (indices F V a (.inl i)) (basePolynomial F V a p) :=
  jackson_rename (fun k => indices F V a (.inl k)) i _
    (fun k => by rw [Equiv.apply_eq_iff_eq, Sum.inl.injEq]) p

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. A moving
coordinate is constant for every base derivative, regardless of its label. -/
theorem jackson_Y (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (j : Fin (a.len + 1)) (v : V.val) :
    jacksonPolynomial (indices F V a (.inl i)) (Y F V a j v) = 0 := by
  have hne : indices F V a (.inr (j, v)) ≠ indices F V a (.inl i) :=
    fun h => by cases (indices F V a).injective h
  have hd := jacksonPolynomial_difference (indices F V a (.inl i)) (Y F V a j v)
  rw [Y, jacksonShift, MvPolynomial.aeval_X, ite_eq_right hne, sub_self, mul_eq_zero] at hd
  exact hd.resolve_left (mul_ne_zero
    (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by
      simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ)))) (MvPolynomial.X_ne_zero _))

/-! ### The prime factors of the coefficient ring -/

section

private theorem localized_mk {n m : ℕ} {L : Ambient P[n]} {J : Ideal P[n]}
    {L' : Ambient P[m]} {J' : Ideal P[m]} (g : PresentationMap L J L' J')
    (p : Nat.Primes) (x : P[n]) (s : L.denoms p) :
    g.localized p (Localization.mk x s) =
      Localization.mk (g.toRingHom x) ⟨g.toRingHom s, g.maps_denoms p s.property⟩ := by
  have h := IsLocalization.map_mk' (M := L.denoms p) (T := L'.denoms p)
    («S» := Localization (L.denoms p)) (Q := Localization (L'.denoms p))
    (g := g.toRingHom) (g.maps_denoms p) x s
  exact (congrArg (g.localized p) (Localization.mk_eq_mk'_apply x s)).trans
    (h.trans (Localization.mk_eq_mk'_apply _ _).symm)

private theorem localized_derivative {n m : ℕ} {L : Ambient P[n]} {J : Ideal P[n]}
    {L' : Ambient P[m]} {J' : Ideal P[m]} (g : PresentationMap L J L' J')
    (i : Fin n) (k : Fin m)
    (hg : ∀ x, g.toRingHom (jacksonPolynomial i x) = jacksonPolynomial k (g.toRingHom x))
    (p : Nat.Primes) (x : Localization (L.denoms p)) :
    g.localized p (L.jacksonLocalization p i x) = L'.jacksonLocalization p k (g.localized p x) := by
  have h (y : P[n]) (s : L.denoms p) :
      L.jacksonLocalization p i (Localization.mk y s) = Localization.mk (jacksonPolynomial i y) s :=
    (L.exists_jacksonLocalization p i).exists.choose_spec y s
  induction x using Localization.induction_on with
  | H y =>
    rw [h, localized_mk, localized_mk, hg]
    exact ((L'.exists_jacksonLocalization p k).exists.choose_spec _ _).symm

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The substitution
rule commutes with base differentiation on the primewise localizations. -/
theorem substitution_localized_jackson (f : E ⟶ E') (V : generators F E)
    (W : generators F E') (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val)
    (θ : a ⟶ b) (i : Fin d) (p : Nat.Primes)
    (x : Localization ((toric F V a).toAmbient.denoms p)) :
    let g := (substitution F f V W hw θ).toPresentationMap
    g.localized p ((toric F V a).toAmbient.jacksonLocalization p (indices F V a (.inl i)) x) =
      (toric F W b).toAmbient.jacksonLocalization p (indices F W b (.inl i)) (g.localized p x) := by
  let u := substitution F f V W hw θ
  refine localized_derivative (L := (toric F V a).toAmbient) (L' := (toric F W b).toAmbient)
    u.toPresentationMap (indices F V a (.inl i)) (indices F W b (.inl i)) ?_ p x
  intro y
  rw [LabelledMap.toPresentationMap_toRingHom]
  exact substitution_jackson F f V W hw θ i y

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106, using
ADII v1, Lemma 5.1.1, p. 9. Restrict the base derivative to the actual
subalgebra generated by the prime fractions and their δ-iterates. -/
@[expose] def primePartial (V : generators F E) (a : SimplexCategory)
    (i : Fin d) (p : Nat.Primes) :
    (toric F V a).toAmbient.Ef (toric F V a).J p →+
      (toric F V a).toAmbient.Ef (toric F V a).J p :=
  let U := toric F V a
  let k := indices F V a (.inl i)
  { toFun := fun x => ⟨U.toAmbient.jacksonLocalization p k x,
      U.toAmbient.jackson_mem_Ef U.toric U.J p k x.property⟩
    map_zero' := Subtype.ext (map_zero (U.toAmbient.jacksonLocalization p k))
    map_add' := fun x y => Subtype.ext (map_add (U.toAmbient.jacksonLocalization p k) x.val y.val) }

/-- Paper: Complete (I.3.5.4.2), p. 106. The substitution on a single
primewise factor, before forming the coproduct and completing. -/
@[expose] def primeMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (p : Nat.Primes) :
    (toric F V a).toAmbient.Ef (toric F V a).J p →+*
      (toric F W b).toAmbient.Ef (toric F W b).J p :=
  let g : PresentationMap (toric F V a).toAmbient (toric F V a).J
      (toric F W b).toAmbient (toric F W b).J := (substitution F f V W hw θ).toPresentationMap
  { toFun := fun x => ⟨g.localized p x.val, g.maps_fraction p x⟩
    map_zero' := Subtype.ext (map_zero (g.localized p))
    map_one' := Subtype.ext (map_one (g.localized p))
    map_add' := fun x y => Subtype.ext (map_add (g.localized p) x.val y.val)
    map_mul' := fun x y => Subtype.ext (map_mul (g.localized p) x.val y.val) }

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. On each prime
factor, all the nerve substitutions commute with the base derivative. -/
theorem primeMap_partial (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d) (p : Nat.Primes)
    (x : (toric F V a).toAmbient.Ef (toric F V a).J p) :
    primeMap F f V W hw θ p (primePartial F V a i p x) =
      primePartial F W b i p (primeMap F f V W hw θ p x) :=
  Subtype.ext (substitution_localized_jackson F f V W hw θ i p x.val)

/-- Paper: Complete (I.3.5.4.2), p. 106. A prime factor maps to the
coefficient algebra through the actual primewise coproduct. -/
@[expose] def primeCoefficient (V : generators F E) (a : SimplexCategory) (p : Nat.Primes) :
    (toric F V a).toAmbient.Ef (toric F V a).J p →+* (toric F V a).habiroEnvelope :=
  let U := toric F V a
  U.toHabiroEnvelope.comp (U.toAmbient.includeFraction U.J p).toRingHom

/-- Paper: Complete (I.3.5.4.2), p. 106. Substitution on prime coefficients
is the map of prime factors followed by the target coefficient map. -/
theorem envelopeMap_prime (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (p : Nat.Primes)
    (x : (toric F V a).toAmbient.Ef (toric F V a).J p) :
    envelopeMap F f V W hw θ (primeCoefficient F V a p x) =
      primeCoefficient F W b p (primeMap F f V W hw θ p x) := by
  refine (envelopeMap_residue F f V W hw θ
    ((toric F V a).toAmbient.includeFraction (toric F V a).J p x)).trans ?_
  exact congrArg (toric F W b).toHabiroEnvelope
    (ToricPresentation.fractionalMap_includeFraction
      (substitution F f V W hw θ).toPresentationMap p x)

end Masullo.ADII.Scholze.RelativeNerve
