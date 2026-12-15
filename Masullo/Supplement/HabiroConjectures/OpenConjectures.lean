module

public import Masullo.Supplement.HabiroConjectures.CandidatePredicates
import Masullo.Supplement.HabiroConjectures.OpenConjectures_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.8, pp. 43–44 (TeX lines 3532–3643). Conjectures on envelopes, factorial
ideals and specialization.

The three conjectures are formulated jointly. As fixed at the opening of §10.8 (p. 43: "Our
presentations and arrows are the constant polynomial presentations, simplex maps and
labelled substitutions of Definition 7.1.1. This fixes a category on which the functoriality
assertions can be tested."), the objects are the stages `(A,V,[a])` of Definition 7.1.1
(`StageIndex`, `Sec10q`) with presentations `P_V(a)`, and the arrows the `StageArrow`s
(`Sec10o`), acting on polynomials by `StageArrow.asMap`. The candidates on this diagram are
the `StageCandidate`s (`Sec10q`).

The parts of the conjectures are predicates on a stage candidate (`StageCandidate.Env1`,
`Env3`, `Fil1`, `Fil2`, `Fil3`, `AffineRootTests`): every object clause is indexed by a stage
`i`, every naturality clause by a stage arrow `f`, and the redundant additions of
Conjecture 10.8.1(3) by inclusions of generating sets `V ⊂ W` with one new label.
`existsStageCandidatePassingAffineTests` asserts that a stage candidate satisfying all of
them exists. This is a partial proposition, not the printed Conjecture 10.8.3 (see its
`Deviation:`). Nothing here asserts any conjecture.

The same predicates on the wider candidates `EnvelopeCandidate` of `Sec10p` (all constant
presentations and labelled substitutions) are kept as a wider test (`Sec10r` and
`EnvelopeCandidate.AffineRootTests` below). Every wider candidate restricts to a stage
candidate (`EnvelopeCandidate.toStage`).

Standalone `Conjecture.factorialTopology` and `Conjecture.cyclotomicEnvelopes` are not
stated (see the `TODO(paper-gap)` note at the end and errata E-032).

Not formalized, for lack of a precise statement (see `TODO(paper-gap)` notes, errata E-032):
Conjecture 10.8.1(2) on compatible faithfully flat refinements of the translation groupoid
and the clause of Conjecture 10.8.2(3) at rational `t_m`-precision that depends on it.

Not yet formalized, although stated explicitly on p. 44 (unfinished formalization, not a
manuscript ambiguity): the functor of Conjecture 10.8.3 on all smooth algebra maps, its
compatibilities with pullback, root conjugation and étale restriction, the normalizations at
`m = 1`, on the framed line and after inverting the integers, étale hyperdescent and the
global statement for smooth schemes. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory

local notation "Arr(" i "," j ")" =>
  StageArrow (A := StageIndex.A i) (B := StageIndex.A j)
    (StageIndex.V i) (StageIndex.V j) (StageIndex.a i) (StageIndex.a j)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### The factored tests -/

/-- Paper: ADII Conjecture 10.8.1(3), p. 43; Conjecture 10.8.3, p. 44. Invariance of a comparison
`g` of constructions: `g` is an isomorphism in `D(ℋ)`, also after derived base change to
every Artinian local scalar algebra `Λ` supported at an intersection of cyclotomic divisors.
(The second clause follows from the first, since a functor preserves isomorphisms; it is
kept to mirror the printed wording "also after derived base change".) -/
@[expose] def InvarianceAt {X Y : DerivedCategory (ModuleCat.{0} Habiro)} (g : X ⟶ Y) : Prop :=
  IsIso g ∧ ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsArtinianRing Λ]
    (ψ : Habiro →+* Λ), SupportedAtIntersection ψ →
    IsIso ((CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
      ψ).functor.map g)

/-- Paper: ADII Conjecture 10.8.3, p. 44 (TeX lines 3619–3636). The root tests of a wider candidate
on one affine `A` at one order `m ≥ 1`: for every cyclotomic completion `C` of the
construction (10.1.2) `E(A)` and every Taylor completion `T` of `C`, `T ≅ 𝒦(A)`; and for every
décalage `L = Lη_{[m]_q} C`, `L ⊗ᴸ_ℋ O_m ≃ Ω^•_{(A ⊗ O_m)/O_m}` in `D(O_m)`. -/
@[expose] def RootAt (B : EnvelopeCandidate) (A : SmoothZ) (m : ℕ) [NeZero m] : Prop :=
  (∀ C T, IsCyclotomicCompletion (B.derivedTotal A) C → IsTaylorCompletion C T →
    Nonempty (T ≅ taylorRestrictedCochains A)) ∧
  ∀ C L, IsCyclotomicCompletion (B.derivedTotal A) C →
    IsLEta (algebraMap S Habiro (qInt m)) C L →
    Nonempty (derivedBaseChange (zetaOHom m) L ≅ deRhamOver (Om m) A)

/-! ### Conjectures 10.8.1 and 10.8.2 on the printed diagram -/

namespace StageCandidate

variable (B : StageCandidate)

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. The empty presentation of the point has value `S`:
at every stage `(ℤ, ∅, [a])`, whose presentation has `(a+1)·0 = 0` variables and zero kernel
(Definition 7.1.1, p. 13, and (10.1.2), p. 32), the scalar map `S → B_ℋ` is bijective.
Deviation: the empty presentation is that of `S ⊗ ℤ` (canonically `S`), the presentations
`P_∅(a)` of the stage diagram in every simplex degree. -/
@[expose] def EmptyIsS : Prop :=
  ∀ V : generatingSets pointZ.obj, V.val = ∅ →
    ∀ a : SimplexCategory, Function.Bijective (B.scalar ⟨pointZ, V, a⟩)

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. At every stage, multiplication by `h` and by each
`t_m` is injective. -/
@[expose] def ScalarsRegular : Prop :=
  ∀ i : StageIndex,
    IsSMulRegular (B.obj i) (B.scalar i h) ∧
      ∀ m : ℕ, 1 ≤ m → IsSMulRegular (B.obj i) (B.scalar i (cycl m))

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. For every `s ≥ 1` the identifications
`B_ℋ/hˢ ≃ B/hˢ` at each stage `i` are over `P_V(a)/hˢ`, compatible with reduction from `s'`
to `s`, and natural in the stage arrows `f`, which act on the fractional algebras through
the substitution `f.asMap`. -/
@[expose] def TaylorIsoCompatible : Prop :=
  (∀ (i : StageIndex) (s : ℕ), 1 ≤ s → ∀ x : P[i.pres.e],
    B.taylorIso i s (Ideal.Quotient.mk _ (algebraMap P[i.pres.e] (B.obj i) x)) =
      Ideal.Quotient.mk _ (algebraMap P[i.pres.e] (i.pres.U.toAmbient.Bf i.pres.U.J) x)) ∧
  (∀ (i : StageIndex) (s s' : ℕ), 1 ≤ s → s ≤ s' →
    ∀ (x : B.obj i) (y : i.pres.U.toAmbient.Bf i.pres.U.J),
      B.taylorIso i s' (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y →
        B.taylorIso i s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y) ∧
  (∀ {i j : StageIndex} (f : Arr(i,j)) (s : ℕ), 1 ≤ s →
    ∀ (x : B.obj i) (y : i.pres.U.toAmbient.Bf i.pres.U.J),
      B.taylorIso i s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y →
        B.taylorIso j s (Ideal.Quotient.mk _ (B.map f x)) =
          Ideal.Quotient.mk (Ideal.span {j.pres.U.scalar (h ^ s)})
            (ToricPresentation.fractionalMap f.asMap.toPresentationMap y))

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. The first part of Conjecture 10.8.1 on the printed
diagram. -/
@[expose] def Env1 : Prop := B.EmptyIsS ∧ B.ScalarsRegular ∧ B.TaylorIsoCompatible

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The normalized cosimplicial construction of the
completed envelopes is invariant under adjoining a redundant variable, also after derived
base change to an Artinian local scalar algebra supported at an intersection of cyclotomic
divisors. On the printed diagram a redundant variable is a new label: an inclusion `V ⊂ W`
of generating sets of `A` with `W = V ∪ {x}`, `x ∉ V` (every new label is redundant, since
`V` already generates `A`); the comparison is the map of constructions of the inclusion. -/
@[expose] def RedundantInvariance : Prop :=
  ∀ (A : SmoothZ) (V W : generatingSets A.obj) (ι : V ⟶ W),
    (∃ x : A.obj, x ∉ V.val ∧ ((W.val : Finset A.obj) : Set A.obj) = insert x (V.val : Set A.obj)) →
      InvarianceAt (totalMap ((B.stages A).map ι))

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. For the point `A = ℤ` the empty generating set
computes the scalar complex `ℋ[0]`, and the map from the empty presentation to the
presentation of any generating set `W` (the inclusion `∅ ⊂ W`) induces an equivalence. -/
@[expose] def PointUnit : Prop :=
  ∀ V : generatingSets pointZ.obj, V.val = ∅ →
    Nonempty (presentationTotal (B.cech pointZ V) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj (ModuleCat.of Habiro Habiro)) ∧
      ∀ (W : generatingSets pointZ.obj) (ι : V ⟶ W), IsIso (totalMap ((B.stages pointZ).map ι))

/-- Paper: ADII Conjecture 10.8.1(3), p. 43. The third part of Conjecture 10.8.1 on the printed
diagram. -/
@[expose] def Env3 : Prop := B.RedundantInvariance ∧ B.PointUnit

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The topology on `B_ℋ(S,0) = S` (the stage
`(ℤ, ∅, [0])`) has basis `(a_n)`, and at every stage the reductions of the basis on the
divided power special fibre are exactly `n! Ī^{[n]}` (through `B_ℋ/h ≃ B/h` and
`ρ : B → C`). The continuity of the scalar map and of the stage arrows is built into
`StageCandidate` (`scalar_continuous`, `map_continuous`). -/
@[expose] def Fil1 : Prop :=
  (∀ V : generatingSets pointZ.obj, V.val = ∅ →
    (∀ n, ∃ N, (B.basis (StageIndex.point V)).level N ≤
        Ideal.span {B.scalar (StageIndex.point V) (a n)}) ∧
      ∀ n, ∃ N, Ideal.span {B.scalar (StageIndex.point V) (a N)} ≤
        (B.basis (StageIndex.point V)).level n) ∧
  ∀ (i : StageIndex) (n : ℕ) (y : i.pres.U.toPresentation.C),
    y ∈ (pdSystem (R := i.pres.U.toPresentation.C)
        i.pres.U.toPresentation.specialEnvelope.object.dividedPowers).level n ↔
      ∃ x ∈ (B.basis i).level n, ∃ b : i.pres.U.toAmbient.Bf i.pres.U.J,
        B.taylorIso i 1 (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b ∧
          i.pres.U.fractional.rho b = y

/-- Paper: ADII Conjecture 10.8.2(2), p. 43. At every stage and each Taylor precision `hˢ` the
ideals induced by the `K_n` and by the `G_n` of Definition 3.3.1 are cofinal in the common
quotient `B_ℋ/hˢ ≃ B/hˢ`, and the reduction of `B̂_ℋ = lim_n B_ℋ/K_n` modulo `hˢ` is the
double completion `𝒟(P,J)/hˢ` of §4, compatibly with the maps from `P_V(a)`. -/
@[expose] def Fil2 : Prop :=
  ∀ (i : StageIndex) (s : ℕ), 1 ≤ s →
    ((∀ n, ∃ N, ∀ x ∈ (B.basis i).level N, ∃ b ∈ i.pres.U.fractional.G n,
        B.taylorIso i s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b) ∧
      ∀ n, ∃ N, ∀ b ∈ i.pres.U.fractional.G N, ∃ x ∈ (B.basis i).level n,
        B.taylorIso i s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b) ∧
    ∃ φ : ((B.basis i).limit ⧸ Ideal.span {(B.basis i).of (B.scalar i (h ^ s))}) ≃+*
        (i.pres.U.coeff ⧸ Ideal.span {i.pres.U.polynomial (algebraMap S P[i.pres.e] (h ^ s))}),
      ∀ x : P[i.pres.e],
        φ (Ideal.Quotient.mk _ ((B.basis i).of (algebraMap P[i.pres.e] (B.obj i) x))) =
          Ideal.Quotient.mk _ (i.pres.U.polynomial x)

/-- Paper: ADII Conjecture 10.8.2(3), p. 43. The decreasing ideals `K_n + cˢ B_ℋ` at a stage. -/
@[expose] def reducedBasis (i : StageIndex) (x : B.obj i) : Masullo.System (B.obj i) where
  level n := (B.basis i).level n ⊔ Ideal.span {x}
  anti _ _ hij := sup_le_sup_right ((B.basis i).anti hij) _

/-- Paper: ADII Conjecture 10.8.2(3), p. 43. The natural map
`B̂_ℋ → lim_n B_ℋ/(K_n + cˢ B_ℋ)` at a stage. -/
@[expose] def reductionMap (i : StageIndex) (x : B.obj i) :
    (B.basis i).limit →+* (B.reducedBasis i x).limit :=
  (B.basis i).map (B.reducedBasis i x) (RingHom.id _) id monotone_id
    (fun _ _ hy => Ideal.mem_comap.mpr (Ideal.mem_sup_left hy))

/-- Paper: ADII Conjecture 10.8.2(3), pp. 43–44 (TeX lines 3593–3608). At every stage, for
`c = h, t_m, [m]_q` (`m ≥ 1`, with `t₁ = h`) and `s ≥ 1`, the completed algebra has regular
scalar `c` whenever `c` is a nonunit, and `B̂_ℋ/ᴸcˢ ≃ Rlim_n B_ℋ/(K_n + cˢ B_ℋ)`.
Deviation: as in `EnvelopeCandidate.Fil3`, the equivalence is stated by the ordinary
criterion (surjectivity of `B̂_ℋ → lim_n B_ℋ/(K_n + cˢ)` with kernel `cˢ B̂_ℋ`), which gives
the printed derived statement under the regularity clause by `derived_reduction`. -/
@[expose] def Fil3 : Prop :=
  ∀ (i : StageIndex) (c : S),
    (c = h ∨ ∃ m, 1 ≤ m ∧ (c = cycl m ∨ c = qInt m)) → ∀ s : ℕ, 1 ≤ s →
      (¬ IsUnit ((B.basis i).of (B.scalar i c)) →
        IsSMulRegular (B.basis i).limit ((B.basis i).of (B.scalar i c))) ∧
      Function.Surjective (B.reductionMap i (B.scalar i c ^ s)) ∧
      RingHom.ker (B.reductionMap i (B.scalar i c ^ s)) =
        Ideal.span {(B.basis i).of (B.scalar i c) ^ s}

/-! ### Conjecture 10.8.3 on the printed diagram -/

/-- Paper: ADII Conjecture 10.8.3, p. 44 (TeX lines 3619–3636). The root tests of a stage
candidate on one affine `A` at one order `m ≥ 1`: for every cyclotomic completion `C` of the
construction (10.1.2) `E(A)` and every Taylor completion `T` of `C`, `T ≅ 𝒦(A)`; and for every
décalage `L = Lη_{[m]_q} C`, `L ⊗ᴸ_ℋ O_m ≃ Ω^•_{(A ⊗ O_m)/O_m}` in `D(O_m)`. -/
@[expose] def RootAt (A : SmoothZ) (m : ℕ) [NeZero m] : Prop :=
  (∀ C T, IsCyclotomicCompletion (B.derivedTotal A) C → IsTaylorCompletion C T →
    Nonempty (T ≅ taylorRestrictedCochains A)) ∧
  ∀ C L, IsCyclotomicCompletion (B.derivedTotal A) C →
    IsLEta (algebraMap S Habiro (qInt m)) C L →
    Nonempty (derivedBaseChange (zetaOHom m) L ≅ deRhamOver (Om m) A)

/-- Paper: ADII Conjecture 10.8.3, p. 44 (TeX lines 3619–3643). The affine tests of the integral
root comparison on the printed diagram: the construction (10.1.2) from the completed
envelopes is presentation-independent on each affine (every inclusion of generating sets
induces an invariance, `InvarianceAt`), and the root tests `RootAt` hold for every smooth `A`
and every `m ≥ 1`.
Deviation: this is only part of Conjecture 10.8.3; the open obligations are those listed in
`EnvelopeCandidate.AffineRootTests`. -/
@[expose] def AffineRootTests : Prop :=
  (∀ (A : SmoothZ) (V W : generatingSets A.obj) (ι : V ⟶ W),
    InvarianceAt (totalMap ((B.stages A).map ι))) ∧
  ∀ (A : SmoothZ) (m : ℕ) [NeZero m], B.RootAt A m

/-- Paper: ADII Conjecture 10.8.3, p. 44 (TeX lines 3619–3636, (10.8.1)). Joint non-vacuity for
`RootAt` on the stage diagram: for every smooth `A` and `m ≥ 1` there are, for the same
cyclotomic completion `C` of `E(A)`, a Taylor completion `T` of `C` and a décalage
`L = Lη_{[m]_q} C`, so neither implication of `RootAt` holds vacuously. -/
theorem root_inputs (A : SmoothZ) (m : ℕ) [NeZero m] :
    ∃ C T L : DerivedCategory (ModuleCat.{0} Habiro),
      IsCyclotomicCompletion (B.derivedTotal A) C ∧ IsTaylorCompletion C T ∧
        IsLEta (algebraMap S Habiro (qInt m)) C L := by
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (B.derivedTotal A)
  obtain ⟨T, hT⟩ := exists_isTaylorCompletion C
  obtain ⟨L, hL⟩ := exists_isLEta (qInt_isSMulRegular (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))) C
  exact ⟨C, T, L, hC, hT, hL⟩

end StageCandidate

/-! ### Conjecture 10.8.3 on the wider candidates -/

namespace EnvelopeCandidate

variable (B : EnvelopeCandidate)

/-- Paper: ADII Conjecture 10.8.3, p. 44 (TeX lines 3619–3643). The affine tests of the integral
root comparison: the construction (10.1.2) from the completed envelopes is
presentation-independent on each affine (adding generators induces equivalences), its
Taylor completion is `𝒦(A)`, and for every `m ≥ 1`
`(Lη_{[m]_q} C^crys_ℋ(A)) ⊗ᴸ_ℋ O_m ≃ Ω^•_{(A ⊗ O_m)/O_m}` in `D(O_m)`.
Deviation: this is only part of Conjecture 10.8.3. The paper asserts natural equivalences;
`C^crys_ℋ(A)` and `Lη` are recorded by `IsCyclotomicCompletion` and `IsLEta`, so the
equivalences are stated for each `A` and each choice (`RootAt`); presentation independence is
`InvarianceAt` of every inclusion of generating sets. Open obligations not represented here:
a functor on all smooth algebra maps; étale hyperdescent and the global statement for smooth
schemes; compatibility with pullback, root conjugation and étale restriction; and the three
prescribed normalizations (at `m = 1`, on the framed line, and after inverting the integers
through the rational refinements). In particular the comparison here is not pinned down:
composing it with an automorphism (e.g. negation on the line, which acts nontrivially on the
`ℤ/3` in degree one at `m = 2`) preserves this predicate. -/
@[expose] def AffineRootTests : Prop :=
  (∀ (A : SmoothZ) (V W : generatingSets A.obj) (i : V ⟶ W),
    InvarianceAt (totalMap ((B.stages A).map i))) ∧
  ∀ (A : SmoothZ) (m : ℕ) [NeZero m], RootAt B A m

/-- Paper: ADII Conjecture 10.8.3, p. 44. Joint non-vacuity of the hypotheses in the root
clause of `AffineRootTests`: for every candidate, smooth `A` and `m ≥ 1` there are a
cyclotomic completion `C` of `E(A)`, its Taylor completion `T` and its décalage `L`. -/
theorem root_inputs (A : SmoothZ) (m : ℕ) [NeZero m] :
    ∃ C T L : DerivedCategory (ModuleCat.{0} Habiro),
      IsCyclotomicCompletion (B.derivedTotal A) C ∧ IsTaylorCompletion C T ∧
        IsLEta (algebraMap S Habiro (qInt m)) C L := by
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (B.derivedTotal A)
  obtain ⟨T, hT⟩ := exists_isTaylorCompletion C
  obtain ⟨L, hL⟩ := exists_isLEta (qInt_isSMulRegular (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))) C
  exact ⟨C, T, L, hC, hT, hL⟩


end EnvelopeCandidate

/-- Paper: ADII Conjectures 10.8.1(1),(3), 10.8.2 and 10.8.3, pp. 43–44 (TeX lines 3544–3636).
Joint test on the point for the primewise candidate, carried through to the affine
comparison: `Env1`, `FunctorialBasis` and `Fil1`–`Fil3` hold; adding the generator `0` to the
empty generating set of `ℤ` (the specified source of the unit) induces an isomorphism of
stage constructions; and for a cyclotomic completion `C` of the global colimit, its Taylor
completion `T` and its décalage `L` at `[1]_q = 1`, `T ≅ 𝒦(ℤ)` and
`L ⊗ᴸ_ℋ O₁ ≃ Ω^•_{O₁/O₁}`, with this output nonzero. The output must be nonzero: a
candidate with all levels `⊤` has zero completed nerve, yet still admits the inputs of
`root_inputs`, whereas the point target at order one is `ℤ[0]`. The universal conjecture
stays open. -/
theorem primewise_point_tests :
    let B := primewiseCandidate
    B.Env1 ∧ B.FunctorialBasis ∧ B.Fil1 ∧ B.Fil2 ∧ B.Fil3 ∧
    ∃ (V W : generatingSets pointZ.obj) (i : V ⟶ W)
      (C T L : DerivedCategory (ModuleCat.{0} Habiro)),
      V.val = ∅ ∧ W.val = {(0 : pointZ.obj)} ∧
      IsIso (totalMap ((B.stages pointZ).map i)) ∧
      IsCyclotomicCompletion (B.derivedTotal pointZ) C ∧ IsTaylorCompletion C T ∧
      Nonempty (T ≅ taylorRestrictedCochains pointZ) ∧
      IsLEta (algebraMap S Habiro (qInt 1)) C L ∧
      Nonempty (derivedBaseChange (zetaOHom 1) L ≅ deRhamOver (Om 1) pointZ) ∧
      ¬ IsZero (derivedBaseChange (zetaOHom 1) L) := by
  sorry


/-- Paper: ADII Conjectures 10.8.1(1),(3), 10.8.2 and 10.8.3, pp. 43–44 (TeX lines 3544–3643). Joint
witness of the factored tests on one input, for the primewise candidate: `Env1`,
`FunctorialBasis` and `Fil1`–`Fil3` hold; for the inclusion `∅ ⊂ {0}` of generating sets of
`ℤ` (one new label), the empty generating set computes `ℋ[0]`, the inclusion satisfies
`InvarianceAt` (the clause of `RedundantInvariance`, `PointUnit` and the first clause of
`AffineRootTests`), the root tests `RootAt` hold for the point at order one, and the target
`Ω^•_{O₁/O₁}` is nonzero. This witnesses the parameterized predicates on one stage
inclusion; it does not assert a solution to any conjecture. -/
theorem joint_point :
    let B := primewiseCandidate
    B.Env1 ∧ B.FunctorialBasis ∧ B.Fil1 ∧ B.Fil2 ∧ B.Fil3 ∧
    ∃ (V W : generatingSets pointZ.obj) (i : V ⟶ W),
      V.val = ∅ ∧ W.val = {(0 : pointZ.obj)} ∧
      Nonempty (presentationTotal ((B.stages pointZ).obj V) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj (ModuleCat.of Habiro Habiro)) ∧
      InvarianceAt (totalMap ((B.stages pointZ).map i)) ∧ RootAt B pointZ 1 ∧
      ¬ IsZero (deRhamOver (Om 1) pointZ) := by
  sorry

/-- Paper: ADII Conjectures 10.8.1(1),(3), 10.8.2 and 10.8.3, pp. 43–44 (TeX lines 3544–3643). The
joint witness `joint_point` on the printed diagram: the same tests for the primewise stage
candidate `primewiseStage` (the primewise candidate restricted to the stage diagram) and the
inclusion `∅ ⊂ {0}` of generating sets of `ℤ`. It does not assert a solution to any
conjecture. -/
theorem joint_point_stage :
    let B := primewiseStage
    B.Env1 ∧ B.FunctorialBasis ∧ B.Fil1 ∧ B.Fil2 ∧ B.Fil3 ∧
    ∃ (V W : generatingSets pointZ.obj) (ι : V ⟶ W),
      V.val = ∅ ∧ W.val = {(0 : pointZ.obj)} ∧
      Nonempty (presentationTotal ((B.stages pointZ).obj V) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj (ModuleCat.of Habiro Habiro)) ∧
      InvarianceAt (totalMap ((B.stages pointZ).map ι)) ∧ B.RootAt pointZ 1 ∧
      ¬ IsZero (deRhamOver (Om 1) pointZ) := by
  sorry

section Sec10ScalarHelpers

/-! Private helpers: the integral point `ℋ → O_m` lies over the rational point `ℋ → k_m`. -/

private theorem sec10_val_zetaOHom (m : ℕ) [NeZero m] :
    (Om m).val.toRingHom.comp (zetaOHom m) = zetaHom m := by
  rw [zetaOHom, habiroPoint, zetaHom, ← RingHom.comp_assoc]
  congr 1
  apply Ideal.Quotient.ringHom_ext
  ext x
  · simp [evalZetaO, evalZeta]
  · simp [evalZetaO, evalZeta, zetaO]

private theorem sec10_zetaOHom_comp (m : ℕ) [NeZero m] :
    (zetaOHom m).comp (algebraMap S Habiro) = evalZetaO m :=
  RingHom.ext fun s => habiroPoint_algebraMap (evalZetaO m) m (evalZetaO_a m) s

private theorem sec10_zetaO_two : zetaO 2 = -1 :=
  Subtype.ext (zeta_isPrimitiveRoot 2).eq_neg_one_of_two_right

end Sec10ScalarHelpers

/-- Paper: Complete §I.3.1.3; Conjecture 10.8.3, p. 44. Sanity of the scalar maps in the root
tests: `q ↦ ζ₂ = −1` and `q ↦ ζ₆` on `O_m`, the integral point `O₆` lies over the rational
point `k₆`, and `k₆` through `q ↦ ζ₆` is the module `zetaSixModule` of §10.3. -/
theorem root_map_sanity :
    (zetaOHom 2) (algebraMap S Habiro Polynomial.X) = -1 ∧
    (zetaOHom 6) (algebraMap S Habiro Polynomial.X) = zetaO 6 ∧
    (Om 6).val.toRingHom.comp (zetaOHom 6) = zetaHom 6 ∧
    kmModule 6 = zetaSixModule := by
  refine ⟨?_, ?_, sec10_val_zetaOHom 6, rfl⟩
  · rw [zetaOHom, habiroPoint_algebraMap, evalZetaO, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, sec10_zetaO_two]
  · rw [zetaOHom, habiroPoint_algebraMap, evalZetaO, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]

/-- Paper: Complete §I.3.1.3 (ADII TeX lines 2882–2883). Sanity of the bundled module `OmModule`: at
order two `q` acts on `O₂ = ℤ` by `−1`, so the scalar action is the one through `q ↦ ζ₂`
(testing the ring map alone would miss a changed action in the bundle). -/
theorem om_sanity :
    ∃ x : OmModule 2, x ≠ 0 ∧ (algebraMap S Habiro Polynomial.X) • x = -x := by
  refine ⟨(1 : Om 2), ?_, ?_⟩
  · exact (one_ne_zero : (1 : Om 2) ≠ 0)
  · change zetaOHom 2 (algebraMap S Habiro Polynomial.X) * (1 : Om 2) = -1
    rw [root_map_sanity.1, mul_one]

/-- Paper: ADII §10.6.1, p. 41 (TeX lines 3374, 3412). Sanity of the bundled algebra
`saturatedEnvelope`: for a presentation with the label `2`, the scalar map from `ℋ` into the
completed saturation is injective. -/
theorem saturated_sanity : ∃ U : ToricPresentation 1 S, IsTwoPresentation U ∧
    Function.Injective (algebraMap Habiro U.saturatedEnvelope) := by
  obtain ⟨U,hU⟩ := exists_twoPresentation
  exact ⟨U,hU,ToricPresentation.two_scalar_injective hU⟩

/-- Paper: Complete §I.3.1.3; Conjecture 10.8.3, p. 44. For every `m ≥ 1` the integral point
`ℋ → O_m` lies over the rational point `ℋ → k_m`, and restricts on `S` to `q ↦ ζ_m`. -/
theorem scalar_maps_compatible (m : ℕ) [NeZero m] :
    (Om m).val.toRingHom.comp (zetaOHom m) = zetaHom m ∧
    (zetaOHom m).comp (algebraMap S Habiro) = evalZetaO m :=
  ⟨sec10_val_zetaOHom m, sec10_zetaOHom_comp m⟩


/-! ### The conjectures -/

-- TODO(paper-gap): errata E-032. ADII pp. 43–44, Conjectures 10.8.1–10.8.2 (TeX lines
-- 3542–3608). Standalone `Conjecture.factorialTopology` (∃ B, Env1 ∧ Fil1 ∧ Fil2 ∧ Fil3) and
-- `Conjecture.cyclotomicEnvelopes` (additionally Env3) are deliberately not stated. Their
-- load-bearing cyclotomic content is Conjecture 10.8.1(2) (compatible faithfully flat
-- refinements over ℚ[q]_(t_m)/(t_m^s) comparing with Spec(D^•) of Theorem 10.5.1) and the
-- dependent rational t_m-precision clause of Conjecture 10.8.2(3), which are not precise
-- enough to formalize (diagram shape of the refinements, coherence of "compatible", and the
-- exact induced maps on H^0 and β_{t_m} are unspecified). They await clarification of
-- Conjecture 10.8.1(2).


/-- Paper: ADII Conjectures 10.8.1–10.8.3, pp. 43–44 (TeX lines 3544–3643). A partial
proposition on the printed diagram: some stage candidate satisfies `Env1`, `Fil1`, `Fil2`,
`Fil3`, `Env3` and the affine root tests `AffineRootTests`.
Deviation: this is not the printed Conjecture 10.8.3, and the name `Conjecture.rootComparison`
is reserved until the missing clauses are represented. Open obligations: the rational
refinements of Conjecture 10.8.1(2) at both precisions `s = 1, 2` and the transition between
them, the rational clause of Conjecture 10.8.2(3) (see the `TODO(paper-gap)` above, E-032),
and the parts of Conjecture 10.8.3 listed in `EnvelopeCandidate.AffineRootTests` (functor on
all smooth algebra maps, étale hyperdescent, pullback, conjugation, étale restriction and
the three normalizations). Because the normalizations are missing, the root comparison is
not pinned down: composing it with an automorphism (e.g. negation) preserves the predicate.
The proposition also omits `StageCandidate.FunctorialBasis`, which belongs here on the
indexed reading of "functorial countable bases" (errata E-041). No theorem here decides this
proposition; `joint_point_stage` witnesses the factored tests on one stage inclusion of the
point for `primewiseStage`. -/
@[expose] def existsStageCandidatePassingAffineTests : Prop :=
  ∃ B : StageCandidate, B.Env1 ∧ B.Fil1 ∧ B.Fil2 ∧ B.Fil3 ∧ B.Env3 ∧ B.AffineRootTests

/-- Paper: ADII Conjectures 10.8.1–10.8.3, pp. 43–44 (TeX lines 3544–3643). The wider test: some
candidate on the wider category of all constant presentations and labelled substitutions
(`EnvelopeCandidate`) satisfies `Env1`, `Fil1`, `Fil2`, `Fil3`, `Env3` and the affine
root tests `AffineRootTests`.
Deviation: this is not the printed Conjecture 10.8.3, and the name `Conjecture.rootComparison`
is reserved until the missing clauses are represented. Open obligations: the rational
refinements of Conjecture 10.8.1(2) at both precisions `s = 1, 2` and the transition between
them, the rational clause of Conjecture 10.8.2(3) (see the `TODO(paper-gap)` above, E-032),
and the parts of Conjecture 10.8.3 listed in `EnvelopeCandidate.AffineRootTests` (functor on
all smooth algebra maps, étale hyperdescent, pullback, conjugation, étale restriction and
the three normalizations). Because the normalizations are missing, the root comparison is
not pinned down: composing it with an automorphism (e.g. negation) preserves the predicate.
The proposition also omits `EnvelopeCandidate.FunctorialBasis`, which belongs here on the
indexed reading of "functorial countable bases" (errata E-041). No theorem here decides this
proposition for `primewiseCandidate`; `primewise_tests_sanity` and
`primewise_redundant_sanity` check individual clauses only, `primewise_point_tests` carries
the clauses through the affine comparison on the point only, and `joint_point` witnesses the
factored tests on one stage inclusion of the point. The paper's predicates are on the printed
diagram: `existsStageCandidatePassingAffineTests`. -/
@[expose] def existsCandidatePassingAffineTests : Prop :=
  ∃ B : EnvelopeCandidate, B.Env1 ∧ B.Fil1 ∧ B.Fil2 ∧ B.Fil3 ∧ B.Env3 ∧ B.AffineRootTests

end Masullo.ADII.Hab
