module

public import Masullo.Supplement.HabiroConjectures.EnvelopeCandidates
import Masullo.Supplement.HabiroConjectures.StageCandidates_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.8 (opening), p. 43 (TeX lines 3536–3541); Definition 7.1.1, p. 13 (TeX lines
785–799). Candidates on the diagram named by §10.8: the objects are the stages `(A,V,[a])` of
Definition 7.1.1 (`StageIndex`), with presentation `P_V(a)`, and the arrows are the
`StageArrow`s, acting on polynomials through `StageArrow.asMap`. A `StageCandidate` is the data
of the conjectures on this diagram. Every `EnvelopeCandidate` of `Sec10p` restricts to one
(`EnvelopeCandidate.toStage`); the wider candidates are kept as a wider test. From a stage
candidate we build the cosimplicial construction of one generating set
(`StageCandidate.cech`), the stages over generating sets and the construction (10.1.2) on the
completed envelopes (`StageCandidate.derivedTotal`). The predicates of the conjectures on
stage candidates are in `Sec10`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### The printed diagram -/

/-- Paper: Complete Definition I.1.6.4.1, p. 45; §10.8 (opening), p. 43. An object `(A,V,[a])` of the
stage diagram: a smooth `ℤ`-algebra `A`, a finite generating subset `V` and a simplex `[a]`. -/
structure StageIndex where
  /-- The smooth `ℤ`-algebra. -/
  A : SmoothZ
  /-- The finite generating subset. -/
  V : generatingSets A.obj
  /-- The simplex. -/
  a : SimplexCategory

/-- Paper: Complete Definition I.1.6.4.1, p. 45; Equation (I.1.6.1.2), p. 32. The constant presentation
`P_V(a)` of the stage `(A,V,[a])`, on `a + 1` blocks of the labels of `V`. -/
@[expose] def StageIndex.pres (i : StageIndex) : ConstPresentation :=
  (ConstPresentation.stage i.A i.V).blocks i.a.len

/-- Paper: ADII Conjecture 10.8.1(1), p. 43; Definition 7.1.1, p. 13. The stage `(ℤ, V, [0])` of
the point. For `V = ∅` its presentation `P_∅(0)` has no variables: it is the empty
presentation `(S, 0)` of the point. -/
@[expose] def StageIndex.point (V : generatingSets pointZ.obj) : StageIndex :=
  ⟨pointZ, V, SimplexCategory.mk 0⟩

/-- Paper: ADII Conjecture 10.8.1(1), p. 43. Non-vacuity of `StageIndex.point` at the empty
generating set: `∅` generates `ℤ`, and the presentation of `(ℤ, ∅, [0])` has no variables. -/
theorem stageIndex_point_empty :
    ∃ V : generatingSets pointZ.obj, V.val = ∅ ∧ (StageIndex.point V).pres.e = 0 :=
  ⟨⟨∅, eq_top_iff.mpr fun x _ => by
    have hx := (Algebra.adjoin ℤ ((∅ : Finset pointZ.obj) : Set pointZ.obj)).algebraMap_mem
      (show ℤ from x)
    exact hx⟩, rfl, rfl⟩

local notation "Arr(" i "," j ")" =>
  StageArrow (A := StageIndex.A i) (B := StageIndex.A j)
    (StageIndex.V i) (StageIndex.V j) (StageIndex.a i) (StageIndex.a j)

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Two stage arrows with the same algebra map and simplex
map are equal. -/
theorem StageArrow.ext' {A B : SmoothZ} {V : generatingSets A.obj} {W : generatingSets B.obj}
    {a b : SimplexCategory} {g g' : StageArrow (A := A) (B := B) V W a b}
    (hf : g.f = g'.f) (hθ : g.θ = g'.θ) : g = g' := by
  cases g
  cases g'
  cases hf
  cases hθ
  rfl

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The identity arrow of a stage. -/
@[expose] def sid (i : StageIndex) : Arr(i,i) := ⟨𝟙 i.A, fun _ h => h, 𝟙 i.a⟩

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Composition of stage arrows. -/
@[expose] def scomp {i j k : StageIndex} (f : Arr(i,j)) (g : Arr(j,k)) : Arr(i,k) :=
  ⟨f.f ≫ g.f, fun _ hx => g.hw _ (f.hw _ hx), f.θ ≫ g.θ⟩

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The identity stage arrow acts on `P_V(a)` as the
identity substitution. -/
theorem StageArrow.asMap_sid (i : StageIndex) : (sid i).asMap = LabelledMap.id i.pres := by
  change (LabelledMap.block (ConstPresentation.stage i.A i.V)
      (SimplexCategory.Hom.toOrderHom (𝟙 i.a))).comp
    ((LabelledMap.ofAlgHom (𝟙 i.A) i.V i.V (fun _ h => h)).onBlocks i.a.len) = _
  rw [LabelledMap.ofAlgHom_id, LabelledMap.onBlocks_id, LabelledMap.block_id]
  exact LabelledMap.ext (Category.comp_id _) rfl

section Sec10qHelpers

private theorem sec10q_labelMap_comp {A B C : SmoothZ} (f : A ⟶ B) (g : B ⟶ C)
    (V : generatingSets A.obj) (W : generatingSets B.obj) (Z : generatingSets C.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (hz : ∀ x ∈ W.val, g.hom.hom x ∈ Z.val)
    (hvz : ∀ x ∈ V.val, (f ≫ g).hom.hom x ∈ Z.val) (i : Fin V.val.card) :
    labelMap (f ≫ g) V Z hvz i = labelMap g W Z hz (labelMap f V W hw i) := by
  simp only [labelMap, Equiv.symm_apply_apply]
  rfl

-- A composite of transported limits is any transport of a pointwise equal ring map; in
-- particular the transport does not depend on the cofinal reindexing.
private theorem sec10q_map_map_eq {R T Q : Type*} [CommRing R] [CommRing T] [CommRing Q]
    (F : Masullo.System R) (G : Masullo.System T) (H : Masullo.System Q)
    (f : R →+* T) (g : T →+* Q) (e : R →+* Q) (u v w : ℕ → ℕ)
    (hu : Monotone u) (hv : Monotone v) (hw : Monotone w)
    (h : ∀ n, F.level (u n) ≤ (G.level n).comap f)
    (k : ∀ n, G.level (v n) ≤ (H.level n).comap g)
    (l : ∀ n, F.level (w n) ≤ (H.level n).comap e)
    (hfg : ∀ a, g (f a) = e a) (x : F.limit) :
    G.map H g v hv k (F.map G f u hu h x) = F.map H e w hw l x := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap (H.level n) g (k n)
      (Ideal.quotientMap (G.level (v n)) f (h (v n)) (x.val (u (v n)))) =
    Ideal.quotientMap (H.level n) e (l n) (x.val (w n))
  rw [← F.compat x (le_max_left (u (v n)) (w n)), ← F.compat x (le_max_right (u (v n)) (w n))]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (max (u (v n)) (w n)))
  rw [← ha, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, hfg]

-- The transport of a pointwise identity map is the identity, for every reindexing.
private theorem sec10q_map_eq_self {R : Type*} [CommRing R] (F : Masullo.System R)
    (f : R →+* R) (u : ℕ → ℕ) (hu : Monotone u)
    (h : ∀ n, F.level (u n) ≤ (F.level n).comap f) (hf : ∀ a, f a = a) (x : F.limit) :
    F.map F f u hu h x = x := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap (F.level n) f (h n) (x.val (u n)) = x.val n
  rw [← F.compat x (le_max_left (u n) n), ← F.compat x (le_max_right (u n) n)]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (max (u n) n))
  rw [← ha, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk, hf]

end Sec10qHelpers

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Composites of stage arrows act on polynomial
presentations by composites of substitutions. -/
theorem StageArrow.asMap_scomp {i j k : StageIndex} (f : Arr(i,j)) (g : Arr(j,k)) :
    (scomp f g).asMap = g.asMap.comp f.asMap := by
  refine LabelledMap.ext ?_ ?_
  · change (f.f ≫ g.f) ≫ 𝟙 k.A = (f.f ≫ 𝟙 j.A) ≫ (g.f ≫ 𝟙 k.A)
    rw [Category.comp_id, Category.comp_id, Category.comp_id]
  · funext t
    change ToricPresentation.blockIndex (SimplexCategory.Hom.toOrderHom (f.θ ≫ g.θ))
        (blockLabels (labelMap (f.f ≫ g.f) i.V k.V (scomp f g).hw) i.a.len t) =
      ToricPresentation.blockIndex g.θ.toOrderHom (blockLabels (labelMap g.f j.V k.V g.hw) j.a.len
        (ToricPresentation.blockIndex f.θ.toOrderHom
          (blockLabels (labelMap f.f i.V j.V f.hw) i.a.len t)))
    simp only [ToricPresentation.blockIndex, blockLabels, Equiv.symm_apply_apply,
      SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    exact congrArg finProdFinEquiv (Prod.ext rfl
      (sec10q_labelMap_comp f.f g.f i.V j.V k.V f.hw g.hw (scomp f g).hw _))

/-! ### Candidates on the printed diagram -/

/-- Paper: ADII Conjectures 10.8.1–10.8.2, p. 43; Definition 7.1.1, p. 13. The data of a candidate
on the diagram of Definition 7.1.1 named in §10.8 (p. 43, TeX lines 3536–3541): objects the
stages `(A,V,[a])` and arrows the `StageArrow`s, which act on polynomials by `f.asMap`. As in
`EnvelopeCandidate`: algebras `B_ℋ(P_V(a), J_V(a))` with compatible structure maps from
`P_V(a)`, functorial ring maps, decreasing bases of open ideals `K_n`, a continuous scalar
map and continuous arrows, and identifications `B_ℋ/hˢ ≃ B/hˢ` with the actual fractional
algebra.
Deviation: as in `EnvelopeCandidate`, the bases are taken decreasing (`Masullo.System`) and the
arrows are only required to be continuous; the indexed reading is
`StageCandidate.FunctorialBasis`. -/
structure StageCandidate where
  /-- The algebra `B_ℋ(P_V(a), J_V(a))` with its structure map from `P_V(a)`. -/
  obj : ∀ i : StageIndex, CommAlgCat.{0} P[i.pres.e]
  /-- The map attached to a stage arrow. -/
  map : ∀ {i j : StageIndex}, Arr(i,j) → (obj i →+* obj j)
  map_poly : ∀ {i j : StageIndex} (f : Arr(i,j)) (x : P[i.pres.e]),
    map f (algebraMap P[i.pres.e] (obj i) x) =
      algebraMap P[j.pres.e] (obj j) (f.asMap.toRingHom x)
  map_id : ∀ (i : StageIndex) (x : obj i), map (sid i) x = x
  map_comp : ∀ {i j k : StageIndex} (f : Arr(i,j)) (g : Arr(j,k)) (x : obj i),
    map (scomp f g) x = map g (map f x)
  /-- The basis of open ideals `K_n`. -/
  basis : ∀ i : StageIndex, Masullo.System (obj i)
  /-- Every arrow is continuous. -/
  map_continuous : ∀ {i j : StageIndex} (f : Arr(i,j)) (n : ℕ),
    ∃ N, (basis i).level N ≤ ((basis j).level n).comap (map f)
  /-- The scalar map is continuous. -/
  scalar_continuous : ∀ (i : StageIndex) (n : ℕ),
    ∃ N, algebraMap P[i.pres.e] (obj i) (algebraMap S P[i.pres.e] (a N)) ∈ (basis i).level n
  /-- The identifications `B_ℋ/hˢ ≃ B/hˢ`. -/
  taylorIso : ∀ (i : StageIndex) (s : ℕ),
    (obj i ⧸ Ideal.span {algebraMap P[i.pres.e] (obj i) (algebraMap S P[i.pres.e] (h ^ s))}) ≃+*
      (i.pres.U.toAmbient.Bf i.pres.U.J ⧸ Ideal.span {i.pres.U.scalar (h ^ s)})

/-- Paper: ADII Conjectures 10.8.1–10.8.2, p. 43. The restriction of a candidate on the wider
category of constant presentations to the printed diagram: a stage arrow acts through the
substitution `f.asMap` it realizes. -/
@[expose] def EnvelopeCandidate.toStage (B : EnvelopeCandidate) : StageCandidate where
  obj i := B.obj i.pres
  map f := B.map f.asMap
  map_poly f x := B.map_algebraMap f.asMap x
  map_id i x := (congrArg (fun g => B.map g x) (StageArrow.asMap_sid i)).trans (B.map_id _ x)
  map_comp f g x :=
    (congrArg (fun k => B.map k x) (StageArrow.asMap_scomp f g)).trans (B.map_comp _ _ x)
  basis i := B.basis i.pres
  map_continuous f n := B.map_continuous f.asMap n
  scalar_continuous i n := B.scalar_continuous i.pres n
  taylorIso i s := B.taylorIso i.pres s

/-- Paper: ADII Conjectures 10.8.1–10.8.2, p. 43. Non-vacuity of `StageCandidate`: the primewise
candidate restricted to the printed diagram, i.e. the actual primewise fractional algebras
`B(P_V(a), J_V(a))`, the factorial ideals `H_n` and the identity identifications. (This
candidate is not claimed to satisfy the conjectures.) -/
@[expose] def primewiseStage : StageCandidate := primewiseCandidate.toStage

/-- Paper: ADII Conjecture 10.8.2, p. 43 (TeX lines 3577–3586). The indexed reading of the printed
"functorial countable bases" on the printed diagram: every stage arrow `f` sends `K_n` into
`K_n` for each `n`. -/
@[expose] def StageCandidate.FunctorialBasis (B : StageCandidate) : Prop :=
  ∀ {i j : StageIndex} (f : Arr(i,j)) (n : ℕ),
    (B.basis i).level n ≤ ((B.basis j).level n).comap (B.map f)

/-- Paper: ADII Conjecture 10.8.2, p. 43. Non-vacuity of `StageCandidate.FunctorialBasis`: the
primewise stage candidate with the factorial ideals `H_n` satisfies the indexed condition. -/
theorem primewiseStage_functorial : primewiseStage.FunctorialBasis :=
  fun f n => primewise_functorial f.asMap n

/-! ### The construction (10.1.2) from a stage candidate -/

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The simplex map `θ : [a] → [b]` as the stage arrow
`(𝟙_A, θ) : (A,V,[a]) → (A,V,[b])`. -/
@[expose] def StageArrow.ofSimplex (A : SmoothZ) (V : generatingSets A.obj) {a b : SimplexCategory}
    (θ : a ⟶ b) : Arr((⟨A, V, a⟩ : StageIndex),(⟨A, V, b⟩ : StageIndex)) :=
  ⟨𝟙 A, fun _ hx => hx, θ⟩

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The inclusion `V ⊂ W` of generating sets as the stage
arrow `(𝟙_A, 𝟙_[a]) : (A,V,[a]) → (A,W,[a])`. -/
@[expose] def StageArrow.ofIncl (A : SmoothZ) {V W : generatingSets A.obj} (ι : V ⟶ W)
    (a : SimplexCategory) : Arr((⟨A, V, a⟩ : StageIndex),(⟨A, W, a⟩ : StageIndex)) :=
  ⟨𝟙 A, fun _ hx => leOfHom ι hx, 𝟙 a⟩

namespace StageArrow

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The identity simplex gives the identity stage arrow. -/
theorem ofSimplex_id (A : SmoothZ) (V : generatingSets A.obj) (a : SimplexCategory) :
    ofSimplex A V (𝟙 a) = sid ⟨A, V, a⟩ := rfl

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. Simplex maps compose as stage arrows. -/
theorem ofSimplex_comp (A : SmoothZ) (V : generatingSets A.obj) {a b c : SimplexCategory}
    (θ : a ⟶ b) (θ' : b ⟶ c) :
    ofSimplex A V (θ ≫ θ') = scomp (ofSimplex A V θ) (ofSimplex A V θ') :=
  StageArrow.ext' (Category.comp_id (𝟙 A)).symm rfl

/-- Paper: Complete Definition I.1.6.4.1, p. 45. The identity inclusion gives the identity stage arrow. -/
theorem ofIncl_id (A : SmoothZ) (V : generatingSets A.obj) (a : SimplexCategory) :
    ofIncl A (𝟙 V) a = sid ⟨A, V, a⟩ := rfl

/-- Paper: Complete Definition I.1.6.4.1, p. 45. Inclusions of generating sets compose as stage arrows. -/
theorem ofIncl_comp (A : SmoothZ) {V W Z : generatingSets A.obj} (ι : V ⟶ W) (κ : W ⟶ Z)
    (a : SimplexCategory) :
    ofIncl A (ι ≫ κ) a = scomp (ofIncl A ι a) (ofIncl A κ a) :=
  StageArrow.ext' (Category.comp_id (𝟙 A)).symm (Category.comp_id (𝟙 a)).symm

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. Inclusions of generating sets commute with the simplex
maps. -/
theorem ofSimplex_ofIncl (A : SmoothZ) {V W : generatingSets A.obj} (ι : V ⟶ W)
    {a b : SimplexCategory} (θ : a ⟶ b) :
    scomp (ofSimplex A V θ) (ofIncl A ι b) = scomp (ofIncl A ι a) (ofSimplex A W θ) :=
  StageArrow.ext' rfl ((Category.comp_id θ).trans (Category.id_comp θ).symm)

end StageArrow

namespace StageCandidate

variable (B : StageCandidate)

/-- Paper: ADII Conjecture 10.8.1, p. 43. The image of a scalar in `B_ℋ(P_V(a), J_V(a))`. -/
@[expose] def scalar (i : StageIndex) (s : S) : B.obj i :=
  algebraMap P[i.pres.e] (B.obj i) (algebraMap S P[i.pres.e] s)

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The continuous scalar map induces
`ℋ = lim_n S/(a_n) → lim_n B_ℋ/K_n`. -/
@[expose] def toCompleted (i : StageIndex) : Habiro →+* (B.basis i).limit :=
  let idx := fun n => (B.scalar_continuous i n).choose
  habiroSystem.map (B.basis i)
    ((algebraMap P[i.pres.e] (B.obj i)).comp (algebraMap S P[i.pres.e]))
    (monotoneIdx idx) (monotoneIdx_monotone idx) (fun n =>
      (habiroSystem.anti (le_monotoneIdx idx n)).trans
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (B.scalar_continuous i n).choose_spec)))

/-- Paper: ADII Conjecture 10.8.2(2), p. 43. The completion `B̂_ℋ = lim_n B_ℋ/K_n` as an
`ℋ`-algebra. -/
@[expose] def completed (i : StageIndex) : CommAlgCat.{0} Habiro :=
  letI := (B.toCompleted i).toAlgebra
  CommAlgCat.of Habiro (B.basis i).limit

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. Continuous stage arrows induce ring maps of
completions. -/
@[expose] def completedRingHom {i j : StageIndex} (f : Arr(i,j)) :
    (B.basis i).limit →+* (B.basis j).limit :=
  let idx := fun n => (B.map_continuous f n).choose
  (B.basis i).map (B.basis j) (B.map f) (monotoneIdx idx) (monotoneIdx_monotone idx) (fun n =>
    ((B.basis i).anti (le_monotoneIdx idx n)).trans (B.map_continuous f n).choose_spec)

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The induced maps are `ℋ`-linear. -/
theorem completedRingHom_commutes {i j : StageIndex} (f : Arr(i,j)) (x : Habiro) :
    B.completedRingHom f (algebraMap Habiro (B.completed i) x) =
      algebraMap Habiro (B.completed j) x := by
  refine sec10q_map_map_eq habiroSystem (B.basis i) (B.basis j) _ (B.map f) _ _ _ _
    (monotoneIdx_monotone _) (monotoneIdx_monotone _) (monotoneIdx_monotone _) _ _ _
    (fun s => ?_) x
  rw [RingHom.comp_apply, RingHom.comp_apply, B.map_poly f]
  refine congrArg _ ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  exact MvPolynomial.rename_C _ s

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. The induced maps of completed `ℋ`-algebras. -/
@[expose] def completedMap {i j : StageIndex} (f : Arr(i,j)) :
    B.completed i ⟶ B.completed j :=
  CommAlgCat.ofHom (R := Habiro) (X := (B.completed i : Type)) (Y := (B.completed j : Type))
    (show B.completed i →ₐ[Habiro] B.completed j from
      { B.completedRingHom f with commutes' := B.completedRingHom_commutes f })

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. Identities act identically on completions. -/
theorem completedMap_id (i : StageIndex) : B.completedMap (sid i) = 𝟙 (B.completed i) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact sec10q_map_eq_self (B.basis i) (B.map (sid i)) _ (monotoneIdx_monotone _) _
    (B.map_id i) x

/-- Paper: ADII Conjecture 10.8.2(1), p. 43. Composites act by composites on completions. -/
theorem completedMap_comp {i j k : StageIndex} (f : Arr(i,j)) (g : Arr(j,k)) :
    B.completedMap (scomp f g) = B.completedMap f ≫ B.completedMap g := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact (sec10q_map_map_eq (B.basis i) (B.basis j) (B.basis k) (B.map f) (B.map g)
    (B.map (scomp f g)) _ _ _ (monotoneIdx_monotone _) (monotoneIdx_monotone _)
    (monotoneIdx_monotone _) _ _ _ (fun a => (B.map_comp f g a).symm) x).symm

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-algebra
`a ↦ B̂_ℋ(P_V(a), J_V(a))` of one generating set `V` of `A`, with the simplex maps
(the stage arrows `StageArrow.ofSimplex`) as cofaces and codegeneracies. -/
@[expose] def cech (A : SmoothZ) (V : generatingSets A.obj) :
    SimplexCategory ⥤ CommAlgCat.{0} Habiro where
  obj a := B.completed ⟨A, V, a⟩
  map θ := B.completedMap (StageArrow.ofSimplex A V θ)
  map_id a := B.completedMap_id ⟨A, V, a⟩
  map_comp θ θ' :=
    (congrArg B.completedMap (StageArrow.ofSimplex_comp A V θ θ')).trans
      (B.completedMap_comp _ _)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The diagram of cosimplicial algebras over the finite
generating sets `V` of `A`, ordered by inclusion; an inclusion acts by the stage arrows
`StageArrow.ofIncl`. -/
@[expose] def stages (A : SmoothZ) :
    generatingSets A.obj ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro) where
  obj V := B.cech A V
  map ι :=
    { app := fun a => B.completedMap (StageArrow.ofIncl A ι a)
      naturality := fun _ _ θ =>
        (B.completedMap_comp _ _).symm.trans
          ((congrArg B.completedMap (StageArrow.ofSimplex_ofIncl A ι θ)).trans
            (B.completedMap_comp _ _)) }
  map_id V := by
    apply NatTrans.ext
    funext a
    exact B.completedMap_id ⟨A, V, a⟩
  map_comp ι κ := by
    apply NatTrans.ext
    funext a
    exact (congrArg B.completedMap (StageArrow.ofIncl_comp A ι κ a)).trans
      (B.completedMap_comp _ _)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-algebra
`E^a(A) = colim_V B̂_ℋ(P_V(a), J_V(a))`. -/
@[expose] def common (A : SmoothZ) : SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  colimit (B.stages A)

end StageCandidate

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

namespace StageCandidate

variable (B : StageCandidate)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. `E(A) = Tot E^•(A)` for the completed envelopes of a
stage candidate.
Deviation: the unnormalized alternating complex, chain homotopy equivalent to the
normalized one. -/
@[expose] def totalComplex (A : SmoothZ) : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).obj
    (B.common A ⋙ toModuleFunctor)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42; Conjecture 10.8.3, p. 44. `E(A)` for the completed
envelopes of a stage candidate as an object of `D(ℋ)`. -/
@[expose] def derivedTotal (A : SmoothZ) : DerivedCategory (ModuleCat.{0} Habiro) :=
  DerivedCategory.Q.obj ((B.totalComplex A).extend ComplexShape.embeddingUpNat)

end StageCandidate

end Masullo.ADII.Hab
