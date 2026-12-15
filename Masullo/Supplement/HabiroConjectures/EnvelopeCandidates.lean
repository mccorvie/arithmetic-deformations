module

public import Masullo.Supplement.HabiroConjectures.PresentationCategories
import Masullo.Supplement.HabiroConjectures.EnvelopeCandidates_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.8, p. 43 (TeX lines 3542–3586). Candidates for the conjectures of §10.8 on
the category of `Sec10o`: an `EnvelopeCandidate` is the data of the algebras `B_ℋ(P,J)` with
their structure maps from `P`, their maps, the bases `K_n(P,J)` of Conjecture 10.8.2 with the
continuity of the scalar map and of the arrows, and the identifications
`B_ℋ(P,J)/hˢ ≃ B(P,J)/hˢ` of Conjecture 10.8.1(1). From a candidate we build the cosimplicial
construction of one presentation (`EnvelopeCandidate.cech`), the substitutions, the stages
over generating sets and the construction (10.1.2) on the completed envelopes
(`EnvelopeCandidate.derivedTotal`). `primewiseCandidate` shows the data can be constructed.
This domain is wider than the diagram fixed in §10.8; the candidates on the printed diagram
are the `StageCandidate`s of `Sec10q`, and the predicates of the conjectures are in `Sec10`
(on stage candidates) and `Sec10r` (the wider test). -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory

section PresentationMapHelpers

private theorem pm_ext' {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {D : ToricPresentation n T} {E : ToricPresentation m T'}
    {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem pm_comp_apply' {n m l : ℕ} {T T' T'' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [CommRing T''] [Algebra S T'']
    {D : ToricPresentation n T} {E : ToricPresentation m T'} {G : ToricPresentation l T''}
    (g : PresentationMap D.toAmbient D.J E.toAmbient E.J)
    (g' : PresentationMap E.toAmbient E.J G.toAmbient G.J) (x : MvPolynomial (Fin n) S) :
    (g'.comp g).toRingHom x = g'.toRingHom (g.toRingHom x) := by
  change (g'.toPreLambdaHom.comp g.toPreLambdaHom).toRingHom x = _
  simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]

-- Testing at the zero section isolates compatibility with the ambient lambda structures.
private def pm_zeroPresentation' {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) : ToricPresentation n S where
  toAmbient := D.toAmbient
  indSmooth := D.indSmooth
  smooth := inferInstance
  ε := MvPolynomial.aeval fun _ => 0
  onto := Function.RightInverse.surjective (fun s => AlgHom.commutes _ s)
  toric := D.toric

private theorem pm_exists_renameOver' {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] (D : ToricPresentation n T) (E : ToricPresentation m T')
    (φ : T →ₐ[S] T') (v : Fin n → Fin m)
    (hv : ∀ i, φ (D.ε (MvPolynomial.X i)) = E.ε (MvPolynomial.X (v i))) :
    ∃ g : PresentationMap D.toAmbient D.J E.toAmbient E.J,
      g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom ∧
        ∀ x ∈ D.J, g.toRingHom x ∈ E.J := by
  let G := MvPolynomial.rename v (R := S)
  have he : E.ε.comp G = φ.comp D.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, G, MvPolynomial.rename_X] using (hv i).symm
  have hJ : ∀ x ∈ D.J, G.toRingHom x ∈ E.J := fun x hx =>
    RingHom.mem_ker.mpr ((DFunLike.congr_fun he x).trans
      ((congrArg φ (RingHom.mem_ker.mp hx)).trans (map_zero φ)))
  obtain ⟨g, hg⟩ := (pm_zeroPresentation' D).exists_rename (pm_zeroPresentation' E) v
    (fun i => by
      change (MvPolynomial.aeval (fun _ : Fin m => (0 : S))) (MvPolynomial.X (v i)) =
        (MvPolynomial.aeval (fun _ : Fin n => (0 : S))) (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X])
  refine ⟨{ toPreLambdaHom := g.toPreLambdaHom, over := g.over, carries := ?_ }, hg,
    fun x hx => (RingHom.congr_fun hg x).symm ▸ hJ x hx⟩
  show D.J ⊔ Ideal.span {algebraMap S (MvPolynomial (Fin n) S) h} ≤
    (E.J ⊔ Ideal.span {algebraMap S (MvPolynomial (Fin m) S) h}).comap g.toRingHom
  apply sup_le
  · intro x hx
    apply Ideal.mem_sup_left
    exact (RingHom.congr_fun hg x).symm ▸ hJ x hx
  · apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.mem_sup_right ((g.over h).symm ▸ Ideal.mem_span_singleton_self _)

end PresentationMapHelpers

section Sec10pSystemHelpers

/-! Private helpers: `System.map` with an arbitrary reindexing is computed on a common
representative, so it does not depend on the reindexing and is functorial in the ring map. -/

private theorem sec10p_sys_rep {A : Type*} [CommRing A] (F : Masullo.System A) (x : F.limit)
    (M : ℕ) : ∃ a : A, ∀ i, i ≤ M → x.val i = Ideal.Quotient.mk (F.level i) a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val M)
  refine ⟨a, fun i hi => ?_⟩
  rw [← F.compat x hi, ← ha, Ideal.Quotient.factor_mk]

private theorem sec10p_sys_map_mk {A B : Type*} [CommRing A] [CommRing B]
    (F : Masullo.System A) (G : Masullo.System B) (f : A →+* B) (u : ℕ → ℕ) (hu : Monotone u)
    (h : ∀ n, F.level (u n) ≤ (G.level n).comap f) (x : F.limit) (n : ℕ) (a : A)
    (ha : x.val (u n) = Ideal.Quotient.mk (F.level (u n)) a) :
    (F.map G f u hu h x).val n = Ideal.Quotient.mk (G.level n) (f a) := by
  show Ideal.quotientMap (G.level n) f (h n) (x.val (u n)) = _
  rw [ha, Ideal.quotientMap_mk]

private theorem sec10p_sys_map_id {A : Type*} [CommRing A] (F : Masullo.System A) (f : A →+* A)
    (hf : ∀ a, f a = a) (u : ℕ → ℕ) (hu : Monotone u)
    (h : ∀ n, F.level (u n) ≤ (F.level n).comap f) (x : F.limit) :
    F.map F f u hu h x = x := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := sec10p_sys_rep F x (max n (u n))
  rw [sec10p_sys_map_mk F F f u hu h x n a (ha _ (le_max_right _ _)), hf,
    ha _ (le_max_left _ _)]

private theorem sec10p_sys_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (F : Masullo.System A) (G : Masullo.System B) (H : Masullo.System C) (f : A →+* B)
    (g : B →+* C) (c : A →+* C) (hc : ∀ a, c a = g (f a))
    (u₁ u₂ u₃ : ℕ → ℕ) (hu₁ : Monotone u₁) (hu₂ : Monotone u₂) (hu₃ : Monotone u₃)
    (h₁ : ∀ n, F.level (u₁ n) ≤ (G.level n).comap f)
    (h₂ : ∀ n, G.level (u₂ n) ≤ (H.level n).comap g)
    (h₃ : ∀ n, F.level (u₃ n) ≤ (H.level n).comap c) (x : F.limit) :
    F.map H c u₃ hu₃ h₃ x = G.map H g u₂ hu₂ h₂ (F.map G f u₁ hu₁ h₁ x) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := sec10p_sys_rep F x (max (u₃ n) (u₁ (u₂ n)))
  rw [sec10p_sys_map_mk F H c u₃ hu₃ h₃ x n a (ha _ (le_max_left _ _)),
    sec10p_sys_map_mk G H g u₂ hu₂ h₂ _ n (f a)
      (sec10p_sys_map_mk F G f u₁ hu₁ h₁ x (u₂ n) a (ha _ (le_max_right _ _))), hc]

end Sec10pSystemHelpers

section Sec10pFractionalHelpers

open TauCeti

/-! Private helpers: ring maps out of the fractional algebra are determined on the prime
factors, and the localized maps of presentations are functorial. -/

private theorem sec10p_fraction_ext {Q : Type} [CommRing Q] [Algebra S Q] {L : Ambient Q}
    {J : Ideal Q} {A : Type*} [CommRing A] {f g : L.Bf J →+* A}
    (hfg : ∀ p (x : L.Ef J p), f (L.includeFraction J p x) = g (L.includeFraction J p x)) :
    f = g := by
  have hg (a : Q) : g (algebraMap Q (L.Bf J) a) = f (algebraMap Q (L.Bf J) a) := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    simpa only [AlgHom.commutes] using (hfg p (algebraMap Q (L.Ef J p) a)).symm
  let v (a : Σ p : Nat.Primes, L.Ef J p) : L.Bf J := L.includeFraction J a.1 a.2
  let C := Algebra.adjoin Q (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict C
    (fun x => Algebra.subset_adjoin ⟨⟨p, x⟩, rfl⟩)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of Q (L.Ef J p))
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
  exact hfg p y

private theorem sec10p_localized_coeff {Q Q' : Type} [CommRing Q] [Algebra S Q] [CommRing Q']
    [Algebra S Q'] {L : Ambient Q} {J : Ideal Q} {L' : Ambient Q'} {J' : Ideal Q'}
    (f : PresentationMap L J L' J') (p : Nat.Primes) (x : Q) :
    f.localized p (algebraMap Q (Localization (L.denoms p)) x) =
      algebraMap Q' (Localization (L'.denoms p)) (f.toRingHom x) :=
  IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) x

private theorem sec10p_localized_id {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q)
    (J : Ideal Q) (p : Nat.Primes) : (PresentationMap.id L J).localized p = RingHom.id _ := by
  have hf (a : Q) : (PresentationMap.id L J).toRingHom a = a := by
    change (PreLambdaHom.id L.lambda).toRingHom a = a
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]
  apply IsLocalization.ringHom_ext (L.denoms p)
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, RingHom.id_apply, sec10p_localized_coeff, hf]

private theorem sec10p_localized_comp {Q Q' Q'' : Type} [CommRing Q] [Algebra S Q] [CommRing Q']
    [Algebra S Q'] [CommRing Q''] [Algebra S Q''] {L : Ambient Q} {J : Ideal Q}
    {L' : Ambient Q'} {J' : Ideal Q'} {L'' : Ambient Q''} {J'' : Ideal Q''}
    (g : PresentationMap L' J' L'' J'') (f : PresentationMap L J L' J') (p : Nat.Primes) :
    (g.comp f).localized p = (g.localized p).comp (f.localized p) := by
  have hcomp (a : Q) : (g.comp f).toRingHom a = g.toRingHom (f.toRingHom a) := by
    change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom a = _
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]
  apply IsLocalization.ringHom_ext (L.denoms p)
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, sec10p_localized_coeff, hcomp]

end Sec10pFractionalHelpers

namespace LabelledMap

/-- Paper: Complete §I.3.1.2; Definition 7.1.1, p. 13. A labelled substitution is a map of
presentations (compatible with the `λ`-structures) carrying `J` into `J'`. -/
theorem exists_presentationMap {U V : ConstPresentation} (g : LabelledMap U V) :
    ∃ G : PresentationMap U.U.toAmbient U.U.J V.U.toAmbient V.U.J,
      G.toRingHom = g.toRingHom ∧ ∀ x ∈ U.U.J, G.toRingHom x ∈ V.U.J :=
  pm_exists_renameOver' U.U V.U (Algebra.TensorProduct.map (AlgHom.id S S) g.φ.hom.hom.toIntAlgHom)
    g.v g.eval_eq

/-- Paper: Complete §I.3.1.2. The map of presentations underlying a labelled substitution. -/
@[expose] def toPresentationMap {U V : ConstPresentation} (g : LabelledMap U V) :
    PresentationMap U.U.toAmbient U.U.J V.U.toAmbient V.U.J :=
  g.exists_presentationMap.choose

/-- Paper: Complete §I.3.1.2. The underlying map of polynomial algebras is the substitution. -/
theorem toPresentationMap_toRingHom {U V : ConstPresentation} (g : LabelledMap U V) :
    g.toPresentationMap.toRingHom = g.toRingHom :=
  g.exists_presentationMap.choose_spec.1

/-- Paper: Complete §I.3.1.2. The identity substitution gives the identity map of presentations. -/
theorem toPresentationMap_id (U : ConstPresentation) :
    (LabelledMap.id U).toPresentationMap = PresentationMap.id U.U.toAmbient U.U.J := by
  apply pm_ext'
  rw [toPresentationMap_toRingHom]
  apply RingHom.ext
  intro x
  change MvPolynomial.rename _root_.id x = TauCeti.PreLambdaHom.id _ x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, MvPolynomial.rename_id_apply]

/-- Paper: Complete §I.3.1.2. Composites of substitutions give composites of maps of
presentations. -/
theorem toPresentationMap_comp {U V W : ConstPresentation} (f : LabelledMap U V)
    (g : LabelledMap V W) :
    (g.comp f).toPresentationMap = g.toPresentationMap.comp f.toPresentationMap := by
  apply pm_ext'
  apply RingHom.ext
  intro x
  rw [pm_comp_apply', toPresentationMap_toRingHom, toPresentationMap_toRingHom,
    toPresentationMap_toRingHom]
  change MvPolynomial.rename (g.v ∘ f.v) x = MvPolynomial.rename g.v (MvPolynomial.rename f.v x)
  rw [MvPolynomial.rename_rename]

end LabelledMap

/-! ### Candidates for the conjectures -/

/-- Paper: ADII Conjectures 10.8.1–10.8.2, p. 43. The data of a candidate on the category of
constant presentations, simplex maps and labelled substitutions (§10.8, opening): a functor
`(P,J) ↦ B_ℋ(P,J)` to algebras with compatible structure maps from `P` (hence
`S`-algebras), countable bases of open ideals `K_n(P,J)`, a continuous scalar map (`a_N ∈ K_n`
for some `N`) and continuous arrows (the preimage of each target `K_n` contains some source
`K_N`), and identifications `B_ℋ(P,J)/hˢ ≃ B(P,J)/hˢ` with the actual fractional algebra.
Deviation: the bases are taken decreasing (`Masullo.System`); the paper's bases are
decreasing after a cofinal reindexing, which does not change the topology.
Deviation: the printed "functorial countable bases" (Conjecture 10.8.2, TeX lines 3577–3586)
is read here as continuity of the arrows only (`map_continuous`, with an arrow-dependent
reindexing `N`). The indexed reading, every arrow sends `K_n` into `K_n'`, is the separate
predicate `EnvelopeCandidate.FunctorialBasis`; the two readings give different tests on the
same topology (`shift_continuous_not_level`). Which is intended awaits clarification.
Deviation: the domain is the ambient category of arbitrary finite lists of constant
variables (`ConstPresentation`) with all `LabelledMap`s, using the extension of the
construction to every polynomial presentation in Lemma 7.1.2, pp. 13–14 (TeX lines
801–806). This is larger than the diagram of Definition 7.1.1, p. 13 (TeX lines 785–799),
which §10.8, p. 43 (TeX lines 3536–3541) names: there the objects are finite generating
subsets `(A,V,[a])` and the arrows are `StageArrow`s, realized by `StageArrow.asMap` (the
same substitution in every block followed by a monotone simplex map). A candidate is
therefore required to act on, and be natural for, more arrows than the printed diagram
supplies. The paper's predicates are therefore stated on `StageCandidate` (`Sec10q`), whose
domain is the printed diagram; every `EnvelopeCandidate` restricts to one
(`EnvelopeCandidate.toStage`), and the predicates on `EnvelopeCandidate` (`Sec10r`) are kept
as a wider test. -/
structure EnvelopeCandidate where
  /-- The algebra `B_ℋ(P,J)` with its structure map from `P`. -/
  obj : ∀ U : ConstPresentation, CommAlgCat.{0} P[U.e]
  /-- The map attached to a simplex map or labelled substitution. -/
  map : ∀ {U V : ConstPresentation}, LabelledMap U V → (obj U →+* obj V)
  map_algebraMap : ∀ {U V : ConstPresentation} (g : LabelledMap U V) (x : P[U.e]),
    map g (algebraMap P[U.e] (obj U) x) = algebraMap P[V.e] (obj V) (g.toRingHom x)
  map_id : ∀ (U : ConstPresentation) (x : obj U), map (LabelledMap.id U) x = x
  map_comp : ∀ {U V W : ConstPresentation} (f : LabelledMap U V) (g : LabelledMap V W)
    (x : obj U), map (g.comp f) x = map g (map f x)
  /-- The basis of open ideals `K_n(P,J)`. -/
  basis : ∀ U : ConstPresentation, Masullo.System (obj U)
  /-- Every arrow is continuous. -/
  map_continuous : ∀ {U V : ConstPresentation} (g : LabelledMap U V) (n : ℕ),
    ∃ N, (basis U).level N ≤ ((basis V).level n).comap (map g)
  /-- The scalar map is continuous. -/
  scalar_continuous : ∀ (U : ConstPresentation) (n : ℕ),
    ∃ N, algebraMap P[U.e] (obj U) (algebraMap S P[U.e] (a N)) ∈ (basis U).level n
  /-- The identifications `B_ℋ(P,J)/hˢ ≃ B(P,J)/hˢ`. -/
  taylorIso : ∀ (U : ConstPresentation) (s : ℕ),
    (obj U ⧸ Ideal.span {algebraMap P[U.e] (obj U) (algebraMap S P[U.e] (h ^ s))}) ≃+*
      (U.U.toAmbient.Bf U.U.J ⧸ Ideal.span {U.U.scalar (h ^ s)})

/-- Paper: ADII Conjecture 10.8.2, p. 43 (TeX lines 3577–3586). The indexed reading of the
printed "functorial countable bases": every simplex map or labelled substitution `g` sends
`K_n(P,J)` into `K_n(P',J')` for each `n` (a common decreasing indexing). Kept separate from
`EnvelopeCandidate`, whose arrows are only required to be continuous (see its `Deviation:`). -/
@[expose] def EnvelopeCandidate.FunctorialBasis (B : EnvelopeCandidate) : Prop :=
  ∀ {U V : ConstPresentation} (g : LabelledMap U V) (n : ℕ),
    (B.basis U).level n ≤ ((B.basis V).level n).comap (B.map g)

/-- Paper: ADII Conjecture 10.8.2, p. 43 (TeX lines 3577–3586). Continuity and the indexed
condition differ on the same topology: the bases `(a_n)` and `(a_{2n})` of `S` are mutually
cofinal, so the identity is continuous in both directions, yet `(a₁) ⊄ (a₂)` (evaluate at
`q = −1`: `a₁(−1) = 2`, `a₂(−1) = 0`), so the identity does not carry level `1` into level
`1`. -/
theorem shift_continuous_not_level :
    (∀ n, ∃ N, habiroSystem.level N ≤ habiroSystem.level (2*n)) ∧
    (∀ n, ∃ N, habiroSystem.level (2*N) ≤ habiroSystem.level n) ∧
    ¬ habiroSystem.level 1 ≤ habiroSystem.level 2 := by
  refine ⟨fun n => ⟨2*n, le_rfl⟩, fun n => ⟨n, habiroSystem.anti (by omega)⟩, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := Ideal.span_singleton_le_span_singleton.mp h
  have ha : evalNegOne ℤ (a 1) ≠ 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, a_succ, map_mul, map_sub, map_one, map_pow, pow_one]
    have h0 : a 0 = 1 := by simp [a]
    rw [h0, map_one, evalNegOne, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    norm_num
  apply ha
  rw [hb, map_mul, evalNegOne_a, zero_mul]

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The monotone majorant `n ↦ max_{k ≤ n} f k` of a
reindexing. -/
@[expose] def monotoneIdx (f : ℕ → ℕ) : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup f

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The majorant is monotone. -/
theorem monotoneIdx_monotone (f : ℕ → ℕ) : Monotone (monotoneIdx f) :=
  fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1))

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The majorant dominates the reindexing. -/
theorem le_monotoneIdx (f : ℕ → ℕ) (n : ℕ) : f n ≤ monotoneIdx f n :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))

namespace EnvelopeCandidate

variable (B : EnvelopeCandidate)

/-- Paper: ADII Conjecture 10.8.1, p. 43. The image of a scalar in `B_ℋ(P,J)`. -/
@[expose] def scalar (U : ConstPresentation) (s : S) : B.obj U :=
  algebraMap P[U.e] (B.obj U) (algebraMap S P[U.e] s)

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The continuous scalar map induces
`ℋ = lim_n S/(a_n) → lim_n B_ℋ/K_n`. -/
@[expose] def toCompleted (U : ConstPresentation) : Habiro →+* (B.basis U).limit :=
  let idx := fun n => (B.scalar_continuous U n).choose
  habiroSystem.map (B.basis U)
    ((algebraMap P[U.e] (B.obj U)).comp (algebraMap S P[U.e]))
    (monotoneIdx idx) (monotoneIdx_monotone idx) (fun n =>
      (habiroSystem.anti (le_monotoneIdx idx n)).trans
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (B.scalar_continuous U n).choose_spec)))

/-- Paper: ADII Conjecture 10.8.2(2), p. 43. The completion `B̂_ℋ = lim_n B_ℋ/K_n` as an
`ℋ`-algebra. -/
@[expose] def completed (U : ConstPresentation) : CommAlgCat.{0} Habiro :=
  letI := (B.toCompleted U).toAlgebra
  CommAlgCat.of Habiro (B.basis U).limit

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. Continuous arrows induce ring maps of completions. -/
@[expose] def completedRingHom {U V : ConstPresentation} (g : LabelledMap U V) :
    (B.basis U).limit →+* (B.basis V).limit :=
  let idx := fun n => (B.map_continuous g n).choose
  (B.basis U).map (B.basis V) (B.map g) (monotoneIdx idx) (monotoneIdx_monotone idx) (fun n =>
    ((B.basis U).anti (le_monotoneIdx idx n)).trans (B.map_continuous g n).choose_spec)

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The induced maps are `ℋ`-linear. -/
theorem completedRingHom_commutes {U V : ConstPresentation} (g : LabelledMap U V)
    (x : Habiro) :
    B.completedRingHom g (algebraMap Habiro (B.completed U) x) =
      algebraMap Habiro (B.completed V) x := by
  have key (W : ConstPresentation) : algebraMap Habiro (B.completed W) = B.toCompleted W := rfl
  rw [key, key]
  have hc (s : S) : ((algebraMap P[V.e] (B.obj V)).comp (algebraMap S P[V.e])) s =
      B.map g (((algebraMap P[U.e] (B.obj U)).comp (algebraMap S P[U.e])) s) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, B.map_algebraMap]
    exact congrArg _ (MvPolynomial.rename_C g.v s).symm
  symm
  exact sec10p_sys_map_comp habiroSystem (B.basis U) (B.basis V) _ (B.map g) _ hc
    _ _ _ (monotoneIdx_monotone _) (monotoneIdx_monotone _) (monotoneIdx_monotone _) _ _ _ x

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The induced maps of completed `ℋ`-algebras. -/
@[expose] def completedMap {U V : ConstPresentation} (g : LabelledMap U V) :
    B.completed U ⟶ B.completed V :=
  CommAlgCat.ofHom (R := Habiro) (X := (B.completed U : Type)) (Y := (B.completed V : Type))
    (show B.completed U →ₐ[Habiro] B.completed V from
      { B.completedRingHom g with commutes' := B.completedRingHom_commutes g })

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. Identities act identically on completions. -/
theorem completedMap_id (U : ConstPresentation) :
    B.completedMap (LabelledMap.id U) = 𝟙 (B.completed U) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  show B.completedRingHom (LabelledMap.id U) z = z
  exact sec10p_sys_map_id (B.basis U) _ (B.map_id U) _ (monotoneIdx_monotone _) _ z

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. Composites act by composites on completions. -/
theorem completedMap_comp {U V W : ConstPresentation} (f : LabelledMap U V)
    (g : LabelledMap V W) :
    B.completedMap (g.comp f) = B.completedMap f ≫ B.completedMap g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  show B.completedRingHom (g.comp f) z = B.completedRingHom g (B.completedRingHom f z)
  exact sec10p_sys_map_comp (B.basis U) (B.basis V) (B.basis W) _ _ _ (B.map_comp f g)
    _ _ _ (monotoneIdx_monotone _) (monotoneIdx_monotone _) (monotoneIdx_monotone _) _ _ _ z

/-! ### The construction (10.1.2) from the completed envelopes -/

/-- Paper: Complete Equation (I.1.6.1.2), p. 42; Conjecture 10.8.1(3), p. 43. The cosimplicial
`ℋ`-algebra `a ↦ B̂_ℋ(P(a), J(a))` of one constant presentation, with the simplex maps as
cofaces and codegeneracies. -/
@[expose] def cech (U : ConstPresentation) : SimplexCategory ⥤ CommAlgCat.{0} Habiro where
  obj a := B.completed (U.blocks a.len)
  map f := B.completedMap (LabelledMap.block U f.toOrderHom)
  map_id a := (congrArg B.completedMap (LabelledMap.block_id U a)).trans (B.completedMap_id _)
  map_comp f g :=
    (congrArg B.completedMap (LabelledMap.block_comp U f g)).trans (B.completedMap_comp _ _)

/-- Paper: Complete §I.3.2.1; Conjecture 10.8.1(3), p. 43. The transformation of cosimplicial
algebras induced by a labelled substitution, relabelling every block. -/
@[expose] def substitution {U V : ConstPresentation} (g : LabelledMap U V) :
    B.cech U ⟶ B.cech V where
  app a := B.completedMap (g.onBlocks a.len)
  naturality _ _ f :=
    (B.completedMap_comp _ _).symm.trans
      ((congrArg B.completedMap (g.onBlocks_block f.toOrderHom)).trans (B.completedMap_comp _ _))

/-- Paper: Complete §I.3.2.1. The identity substitution acts identically. -/
theorem substitution_id (U : ConstPresentation) :
    B.substitution (LabelledMap.id U) = 𝟙 (B.cech U) := by
  apply NatTrans.ext
  funext a
  exact (congrArg B.completedMap (LabelledMap.onBlocks_id U a.len)).trans (B.completedMap_id _)

/-- Paper: Complete §I.3.2.1. Substitutions compose. -/
theorem substitution_comp {U V W : ConstPresentation} (f : LabelledMap U V)
    (g : LabelledMap V W) : B.substitution (g.comp f) = B.substitution f ≫ B.substitution g := by
  apply NatTrans.ext
  funext a
  exact (congrArg B.completedMap (LabelledMap.onBlocks_comp f g a.len)).trans
    (B.completedMap_comp _ _)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The diagram of cosimplicial algebras over the finite
generating sets `V` of `A`, ordered by inclusion. -/
@[expose] def stages (A : SmoothZ) :
    generatingSets A.obj ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro) where
  obj V := B.cech (ConstPresentation.stage A V)
  map {V W} i := B.substitution (LabelledMap.ofAlgHom (𝟙 A) V W (fun _ hx => leOfHom i hx))
  map_id V := (congrArg B.substitution (LabelledMap.ofAlgHom_id V _)).trans (B.substitution_id _)
  map_comp {V W Z} _ _ :=
    (congrArg B.substitution (LabelledMap.ofAlgHom_id_comp V W Z _ _ _)).trans
      (B.substitution_comp _ _)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-algebra
`E^a(A) = colim_V B̂_ℋ(P_V(a), J_V(a))`. -/
@[expose] def common (A : SmoothZ) : SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  colimit (B.stages A)

end EnvelopeCandidate

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The underlying `ℋ`-module functor. -/
@[expose] def toModuleFunctor : CommAlgCat.{0} Habiro ⥤ ModuleCat.{0} Habiro :=
  forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

namespace EnvelopeCandidate

variable (B : EnvelopeCandidate)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. `E(A) = Tot E^•(A)` for the completed envelopes.
Deviation: the unnormalized alternating complex, chain homotopy equivalent to the
normalized one. -/
@[expose] def totalComplex (A : SmoothZ) : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).obj
    (B.common A ⋙ toModuleFunctor)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42; Conjecture 10.8.3, p. 44. `E(A)` for the completed
envelopes as an object of `D(ℋ)`. -/
@[expose] def derivedTotal (A : SmoothZ) : DerivedCategory (ModuleCat.{0} Habiro) :=
  DerivedCategory.Q.obj ((B.totalComplex A).extend ComplexShape.embeddingUpNat)

end EnvelopeCandidate

/-- Paper: Complete §I.3.2.1. The map of fractional algebras induced by a map of presentations
applies the ambient map to polynomials. -/
theorem fractionalMap_algebraMap {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    ToricPresentation.fractionalMap g (algebraMap P[e] (U.toAmbient.Bf U.J) x) =
      algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x,
    ToricPresentation.fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  exact congrArg (V.toAmbient.includeFraction V.J p)
    (Subtype.ext (sec10p_localized_coeff g p x))

/-- Paper: Complete §I.3.2.1. The identity map of presentations acts identically on `B`. -/
theorem fractionalMap_id_apply {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (x : U.toAmbient.Bf U.J) :
    ToricPresentation.fractionalMap (PresentationMap.id U.toAmbient U.J) x = x := by
  refine RingHom.congr_fun (g := RingHom.id _) (sec10p_fraction_ext fun p y => ?_) x
  rw [ToricPresentation.fractionalMap_includeFraction, RingHom.id_apply]
  exact congrArg (U.toAmbient.includeFraction U.J p)
    (Subtype.ext (RingHom.congr_fun (sec10p_localized_id _ _ p) y.val))

/-- Paper: Complete §I.3.2.1. Composites of maps of presentations act by composites on `B`. -/
theorem fractionalMap_comp_apply {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] [CommRing R''] [Algebra S R''] {U : ToricPresentation e R}
    {V : ToricPresentation k R'} {W : ToricPresentation l R''}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : U.toAmbient.Bf U.J) :
    ToricPresentation.fractionalMap (g.comp f) x =
      ToricPresentation.fractionalMap g (ToricPresentation.fractionalMap f x) := by
  refine RingHom.congr_fun
    (g := (ToricPresentation.fractionalMap g).comp (ToricPresentation.fractionalMap f))
    (sec10p_fraction_ext fun p y => ?_) x
  rw [RingHom.comp_apply, ToricPresentation.fractionalMap_includeFraction,
    ToricPresentation.fractionalMap_includeFraction,
    ToricPresentation.fractionalMap_includeFraction]
  exact congrArg (W.toAmbient.includeFraction W.J p)
    (Subtype.ext (RingHom.congr_fun (sec10p_localized_comp g f p) y.val))

/-- Paper: ADII Conjectures 10.8.1–10.8.2, p. 43. Non-vacuity of `EnvelopeCandidate`: the actual
primewise fractional algebras `B(P,J)`, the factorial ideals `H_n` and the identity
identifications. (This candidate is not claimed to satisfy the conjectures.) -/
@[expose] def primewiseCandidate : EnvelopeCandidate where
  obj U := CommAlgCat.of _ (U.U.toAmbient.Bf U.U.J)
  map g := ToricPresentation.fractionalMap g.toPresentationMap
  map_algebraMap g x := (fractionalMap_algebraMap g.toPresentationMap x).trans
    (congrArg _ (RingHom.congr_fun g.toPresentationMap_toRingHom x))
  map_id U x := (congrArg (fun G => ToricPresentation.fractionalMap G x)
    (LabelledMap.toPresentationMap_id U)).trans (fractionalMap_id_apply U.U x)
  map_comp f g x := (congrArg (fun G => ToricPresentation.fractionalMap G x)
    (LabelledMap.toPresentationMap_comp f g)).trans
      (fractionalMap_comp_apply f.toPresentationMap g.toPresentationMap x)
  basis U := U.U.fractional.HSystem
  map_continuous g n := ⟨n, ToricPresentation.fractionalMap_H g.toPresentationMap n⟩
  scalar_continuous U n := ⟨n, a_mem_H U.U.fractional n⟩
  taylorIso _ _ := RingEquiv.refl _

/-- Paper: ADII Conjecture 10.8.2, p. 43. Non-vacuity of `EnvelopeCandidate.FunctorialBasis`: the
primewise candidate with the factorial ideals `H_n` satisfies the indexed condition. -/
theorem primewise_functorial : primewiseCandidate.FunctorialBasis :=
  fun g n => ToricPresentation.fractionalMap_H g.toPresentationMap n

/-! ### The normalized construction of one presentation -/

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The cosimplicial construction of one presentation,
`a ↦ X(a)`, as a cochain complex in `D(ℋ)`.
Deviation: the unnormalized alternating complex, chain homotopy equivalent to the
normalized one. -/
@[expose] def presentationTotal (X : SimplexCategory ⥤ CommAlgCat.{0} Habiro) :
    DerivedCategory (ModuleCat.{0} Habiro) :=
  DerivedCategory.Q.obj (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).obj
    (X ⋙ toModuleFunctor)).extend ComplexShape.embeddingUpNat)

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The morphism of constructions induced by a
morphism of cosimplicial algebras, e.g. a labelled substitution. -/
@[expose] def totalMap {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro} (η : X ⟶ Y) :
    presentationTotal X ⟶ presentationTotal Y :=
  DerivedCategory.Q.map (HomologicalComplex.extendMap
    ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).map
      (Functor.whiskerRight η toModuleFunctor)) ComplexShape.embeddingUpNat)

end Masullo.ADII.Hab
