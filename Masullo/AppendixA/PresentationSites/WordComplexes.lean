module

public import Masullo.AppendixA.PresentationSites.ObstructionAndDescent
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Masullo.AppendixA.PresentationSites.WordComplexes_Imports

/-! Complete, Appendix A.

ADI v1, §§5.4–5.5, pp. 59–64: the category of sequences of labels, its alternating complexes,
and the ambient algebra of a sequence.

The category `Word I` of nonempty sequences of labels (Definition 5.5.1, `def:i46-word-ambient`),
`Δ_inj` as the one-letter sequences (Definition 5.4.1), the alternating complex of a covariant
diagram on sequences, which represents derived sections on the indiscrete sites of Definitions
5.4.2 and 5.5.3 (proofs of Propositions 5.4.4 and 5.5.7), and the ambient `A_w` with its list `v_w`
for a family of presentations with chosen equations (Definition 5.5.1, and Definition 5.4.1 for a
single presentation).

Universes: Definition 5.5.1 allows a family containing every presentation with chosen equations in
the fixed universe, so the labels live in an arbitrary universe `u` (for instance `I = MarkedObj R :
Type 1`); the coefficient modules stay small and the alternating complexes live in
`ModuleCat.{u}`.

The ambient `A_n = P^{⊗(n+1)}[U_{ij}]` of Definition 5.4.1 is the one-letter case of the ambient
`A_w = (A_{i₀} ⊗ ⋯ ⊗ A_{iₙ})[U_{bc}]` of a sequence: on the word `(∗, …, ∗)` of length `n + 1` the two
constructions coincide literally (the same selector `s` is placed in every pair of positions, as
"repeated occurrences of the same ordered pair of labels use the same chosen lift").

Deviation (whole file): the `Λ`-structure, augmentation and regularity of the tensor ambients
(Proposition 3.3.18 / Lemma 5.5.2) are not constructed here; the presentation of `A_w` is chosen by
its characterizing properties (`exists_wordPres`), and the factor inclusions likewise
(`exists_wordMap`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

universe u

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Sequences of labels and `Δ_inj` -/

section Words

/-- Paper: Complete Definition A.5.5.1, p. 539, and Definition 5.4.1, pp. 59–60. A nonempty finite sequence of
labels `w = (i₀, …, iₙ)`; positions are distinguished even at repeated letters. -/
structure Word (I : Type u) where
  /-- The sequence has `len + 1` positions. -/
  len : ℕ
  /-- The label at each position. -/
  letter : Fin (len + 1) → I

/-- Paper: Complete Definition A.5.5.1, p. 539. An arrow `w → w'`: an increasing injection of positions
identifying `w` with the corresponding subsequence of `w'`. -/
@[ext]
structure Word.Hom {I : Type u} (w w' : Word I) where
  /-- The increasing injection of positions. -/
  emb : Fin (w.len + 1) ↪o Fin (w'.len + 1)
  /-- It identifies `w` with a subsequence of `w'`. -/
  compat : ∀ b, w'.letter (emb b) = w.letter b

/-- Paper: Complete Definition A.5.5.1, p. 539. The category of sequences, with the subsequence inclusions. -/
instance instCategoryWordSec5e (I : Type u) : Category (Word I) where
  Hom := Word.Hom
  id _ := ⟨RelEmbedding.refl _, fun _ ↦ rfl⟩
  comp f g := ⟨f.emb.trans g.emb, fun b ↦ (g.compat _).trans (f.compat b)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Paper: Complete Definition A.5.4.1, p. 534. The category `Δ_inj` of the nonempty ordinals `[n]` and
strictly increasing maps, realized as the sequences in a single letter. -/
@[expose] def DeltaInj : Type := Word Unit

/-- Paper: Complete Definition A.5.4.1, p. 534. The category structure on `Δ_inj`. -/
instance instCategoryDeltaInjSec5e : Category DeltaInj := inferInstanceAs (Category (Word Unit))

/-- Paper: Complete Definition A.5.4.1, p. 534. The ordinal `[n] = {0, …, n}` of `Δ_inj`. -/
@[expose] def DeltaInj.mk (n : ℕ) : DeltaInj := (⟨n, fun _ ↦ ()⟩ : Word Unit)

/-- Paper: Complete Definition A.5.4.1, p. 534. Arrows `[n] → [n']` of `Δ_inj` are exactly the strictly
increasing maps `{0, …, n} → {0, …, n'}`. -/
theorem deltaInj_hom (n n' : ℕ) :
    Nonempty ((DeltaInj.mk n ⟶ DeltaInj.mk n') ≃ (Fin (n + 1) ↪o Fin (n' + 1))) :=
  ⟨{ toFun := fun f ↦ Word.Hom.emb f
     invFun := fun e ↦ (⟨e, fun _ ↦ rfl⟩ : Word.Hom (⟨n, fun _ ↦ ()⟩ : Word Unit) ⟨n', fun _ ↦ ()⟩)
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl }⟩

/-- Paper: Complete Proposition A.5.4.4, proof, and Proposition A.5.5.8, proof, pp. 535, 541. The coface
`u_j : w ∖ j → w` omitting position `j` of a sequence of length `n + 2`. -/
@[expose] def faceHom {I : Type u} {n : ℕ} (w : Fin (n + 2) → I) (j : Fin (n + 2)) :
    (⟨n, w ∘ j.succAbove⟩ : Word I) ⟶ ⟨n + 1, w⟩ :=
  ⟨Fin.succAboveOrderEmb j, fun _ ↦ rfl⟩

end Words

/-! ### The alternating complex of a covariant diagram on sequences -/

section Sec5eAltHelpers

private theorem sec5e_alt_succAbove (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hji : (j : ℕ) ≤ i) :
    (Fin.succAboveOrderEmb i).trans (Fin.succAboveOrderEmb j) =
      (Fin.succAboveOrderEmb (j.castLT (lt_of_le_of_lt hji i.is_lt))).trans
        (Fin.succAboveOrderEmb i.succ) := by
  ext k
  simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply,
    Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_castLT] at * <;> omega

private theorem sec5e_alt_sq {M : Type*} [AddCommGroup M] {n : ℕ}
    (G : (Fin (n + 1) ↪o Fin (n + 3)) → M) :
    ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (i : ℕ))) •
      G ((Fin.succAboveOrderEmb i).trans (Fin.succAboveOrderEmb j)) = 0 := by
  rw [← Finset.sum_product']
  let Pr := Fin (n + 3) × Fin (n + 2)
  let Sd : Finset Pr := {p : Pr | (p.1 : ℕ) ≤ (p.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl Sd, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ p : Pr, p ∈ Sd → Pr := fun p hp =>
    (p.2.succ, Fin.castLT p.1 (lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.2.is_lt))
  apply Finset.sum_bij φ
  · intro p hp
    simp_rw [Sd, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hp ⊢
    omega
  · rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' h
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    simp only [φ] at h1 h2
    rw [Prod.mk_inj]
    refine ⟨?_, Fin.succ_injective _ h1⟩
    have h3 := congr_arg Fin.val h2
    simp only [Fin.val_castLT] at h3
    exact Fin.ext h3
  · rintro ⟨j', i'⟩ hp'
    simp_rw [Sd, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hp'
    have hj' : j' ≠ 0 := by
      rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hp'
    refine ⟨(Fin.castSucc i', j'.pred hj'), ?_, ?_⟩
    · simp only [Sd, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp only [φ, Fin.succ_pred, Fin.castLT_castSucc]
  · rintro ⟨j, i⟩ hp
    have hji : (j : ℕ) ≤ i := by simpa [Sd] using hp
    simp only [φ]
    rw [sec5e_alt_succAbove n i j hji, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

end Sec5eAltHelpers

section Alternating

variable {k : Type} [CommRing k] {I : Type u} (F : Word I ⥤ ModuleCat.{0} k)

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541 (and Proposition 5.4.4, proof, p. 60). The degree `n`
term `C^n = ∏_{w ∈ I^{n+1}} M_w` of the alternating complex (in the universe `u` of the labels; the
coefficient ring `k` is `S` or `Ŝ`). -/
@[expose] def altTerm (n : ℕ) : ModuleCat.{u} k :=
  ModuleCat.of k (∀ w : Fin (n + 1) → I, F.obj ⟨n, w⟩)

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The alternating coface differential
`(dc)_w = Σ_{j=0}^{n+1} (−1)ʲ uⱼ(c_{w∖j})`. -/
@[expose] def altD (n : ℕ) : altTerm F n ⟶ altTerm F (n + 1) :=
  ModuleCat.ofHom (LinearMap.pi fun w ↦ ∑ j : Fin (n + 2),
    ((-1 : ℤ) ^ (j : ℕ)) • ((F.map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove)))

section Sec5eAltApply

private theorem sec5e_altD_apply (m : ℕ) (x : altTerm F m) (v : Fin (m + 2) → I) :
    (altD F m).hom x v =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (faceHom v j)).hom (x (v ∘ j.succAbove)) := by
  refine (LinearMap.sum_apply Finset.univ (fun j : Fin (m + 2) ↦ ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.map (faceHom v j)).hom ∘ₗ LinearMap.proj (R := k)
      (φ := fun w : Fin (m + 1) → I ↦ F.obj ⟨m, w⟩) (v ∘ j.succAbove))) x).trans ?_
  rfl

end Sec5eAltApply

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The alternating coface differential squares to zero. -/
theorem altD_comp (n : ℕ) : altD F n ≫ altD F (n + 1) = 0 := by
  ext c
  funext w
  have key := sec5e_alt_sq (n := n) (M := F.obj ⟨n + 2, w⟩) fun e ↦
    (F.map (X := (⟨n, w ∘ e⟩ : Word I)) (Y := ⟨n + 2, w⟩) ⟨e, fun _ ↦ rfl⟩).hom (c (w ∘ e))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, sec5e_altD_apply]
  simp only [sec5e_altD_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp]
    rfl
  · rfl

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541, and Proposition 5.4.4, proof, p. 60. The alternating
complex `C^•` of a covariant diagram of `S`-modules on sequences (on `Δ_inj` it has term `M([n])`
in degree `n` and differential `Σᵢ (−1)ⁱ M(δⁱ)`). -/
@[expose] def altComplex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (altTerm F) (altD F) (altD_comp F)

variable {F} {G : Word I ⥤ ModuleCat.{0} k}

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. A map of diagrams acts componentwise on the
alternating complexes, commuting with the coface differentials. -/
theorem altMap_comm (α : F ⟶ G) (i j : ℕ) (_hij : (ComplexShape.up ℕ).Rel i j) :
    ModuleCat.ofHom (LinearMap.pi fun w ↦ (α.app ⟨i, w⟩).hom ∘ₗ LinearMap.proj w) ≫
        (altComplex G).d i j =
      (altComplex F).d i j ≫
        ModuleCat.ofHom (LinearMap.pi fun w ↦ (α.app ⟨j, w⟩).hom ∘ₗ LinearMap.proj w) := by
  obtain rfl : i + 1 = j := _hij
  have hG : (altComplex G).d i (i + 1) = altD G i := CochainComplex.of_d _ _ _
  have hF : (altComplex F).d i (i + 1) = altD F i := CochainComplex.of_d _ _ _
  rw [hG, hF]
  ext c
  funext w
  change (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((G.map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove)))
      (fun w' ↦ (α.app ⟨i, w'⟩).hom (c w')) =
    (α.app ⟨i + 1, w⟩).hom ((∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((F.map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove))) c)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact (congrArg (fun f ↦ f.hom (c (w ∘ j.succAbove))) (α.naturality (faceHom w j))).symm

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The componentwise map of alternating complexes. -/
@[expose] def altMap (α : F ⟶ G) : altComplex F ⟶ altComplex G where
  f n := ModuleCat.ofHom (LinearMap.pi fun w ↦ (α.app ⟨n, w⟩).hom ∘ₗ LinearMap.proj w)
  comm' := altMap_comm α

/-- Paper: Complete Proposition A.5.5.8, proof, p. 541. The quasi-isomorphisms of `ℤ`-indexed complexes of
`k`-modules in the universe `u` of the labels (for `u = 0` this is `AffineDiagram.qis`). -/
@[expose] def qisU (k : Type) [CommRing k] : MorphismProperty (CochainComplex (ModuleCat.{u} k) ℤ) :=
  fun _ _ f ↦ QuasiIso f

open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimit) in
/-- Paper: Complete Proposition A.5.4.4, proof, p. 535, and Proposition 5.5.7, proof, p. 64 ("this complex
computes derived sections ... including when labels repeat or `I` is infinite"). For a covariant
diagram `M` of `k`-modules on sequences (a sheaf on the indiscrete site `𝒲ᵒᵖ`), the alternating
complex computes the derived sections: it is a homotopy limit of `M`, placed in degree zero, in the
`ℤ`-indexed complexes of `k`-modules (in the universe of the labels, `M` being lifted to it) with the
quasi-isomorphisms (resolving the constant diagram by the free diagrams on sequences, whose
evaluation is the augmented chain complex of a simplex). -/
theorem altComplex_computes (F : Word I ⥤ ModuleCat.{0} k) :
    IsHomotopyLimit (qisU.{u} k)
      (F ⋙ ModuleCat.uliftFunctor.{u, 0} k ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0)
      ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} k)).obj (altComplex F)) := by
  sorry

end Alternating

/-! ### Definition 5.4.1 / Definition 5.5.1: the ambient algebra of a sequence -/

section Sec5eWordMapHelpers

private theorem sec5e_wm_lift_single {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] {B : Type*}
    [CommRing B] [Algebra k B] (f : ∀ i, A i →ₐ[k] B) :
    ∃ g : (⨂[k] i, A i) →ₐ[k] B, ∀ i x, g (PiTensorProduct.singleAlgHom i x) = f i x := by
  refine ⟨PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k ι B).compLinearMap fun i ↦ (f i).toLinearMap) ?_ ?_, ?_⟩
  · simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.one_apply, map_one, Finset.prod_const_one]
  · intro x y
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  · intro i x
    rw [PiTensorProduct.singleAlgHom_apply]
    refine (PiTensorProduct.lift.tprod (R := k) _).trans ?_
    simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      AlgHom.toLinearMap_apply, MonoidHom.mulSingle_apply]
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private theorem sec5e_wm_existsUnique {k : Type*} [CommRing k] {ι σ : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] {B : Type*}
    [CommRing B] [Algebra k B] (f : ∀ i, A i →ₐ[k] B) (y : σ → B) :
    ∃! ρ : MvPolynomial σ (⨂[k] i, A i) →ₐ[k] B,
      (∀ i x, ρ (((IsScalarTower.toAlgHom k (⨂[k] i, A i) (MvPolynomial σ (⨂[k] i, A i))).comp
        (PiTensorProduct.singleAlgHom (R := k) (A := A) i)) x) = f i x) ∧
      ∀ p, ρ (MvPolynomial.X p) = y p := by
  obtain ⟨g, hg⟩ := sec5e_wm_lift_single f
  refine ⟨MvPolynomial.aevalTower g y, ⟨?_, ?_⟩, ?_⟩
  · intro i x
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPolynomial.aevalTower_algebraMap, hg]
  · intro p
    rw [MvPolynomial.aevalTower_X]
  · rintro ρ ⟨h1, h2⟩
    refine MvPolynomial.algHom_ext' (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_) ?_
    · have := h1 i x
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this ⊢
      rw [this, MvPolynomial.aevalTower_algebraMap, hg]
    · intro p
      rw [h2, MvPolynomial.aevalTower_X]

end Sec5eWordMapHelpers

section Ambient

variable {R : Type} [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.4.1, p. 534, and Definition 5.5.1, p. 62 (as in Definition 3.6.10,
`PresentationFlag.IsSelector`). An element `s ∈ A ⊗_S A'` lies above the diagonal idempotent of
`R ⊗_C R` (`C = S[t₁, …, t_d] → R` the auxiliary chart, lifted to `a` in `A` and `a'` in `A'`):
modulo the ideal `J` generated by both augmentation kernels and the parameter differences
`a'_k − a_k` (so that `(A ⊗ A')/J = R ⊗_C R`), `s` is idempotent, has value `1` under
multiplication `R ⊗ R → R`, and kills the graph differences. -/
@[expose] def IsPairSelector {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (U : SitePresentation A R) (U' : SitePresentation A' R) {e : ℕ} (a : Fin e → A) (a' : Fin e → A')
    (s : A ⊗[S] A') : Prop :=
  let l := (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
  let r := (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
  let J := (RingHom.ker U.ε.toRingHom).map l ⊔ (RingHom.ker U'.ε.toRingHom).map r ⊔
    Ideal.span (Set.range fun k ↦ r (a' k) - l (a k))
  Algebra.TensorProduct.productMap U.ε U'.ε s = 1 ∧ s * s - s ∈ J ∧
    ∀ x y, U.ε x = U'.ε y → s * (l x - r y) ∈ J

variable (R) in
/-- Paper: Complete Definition A.5.5.1, p. 539 (and Definition 5.4.1, pp. 59–60, for a single presentation). A
family `(fᵢ : Aᵢ ↠ R, vᵢ)_{i ∈ I}` of presentations with chosen regular equations of `R` (in the sense
of Definition 5.2.1; the index type lives in an arbitrary universe, so that the family may contain
every presentation with chosen equations, `I = MarkedObj R`), an
auxiliary étale coordinate map `C = S[t₁, …, t_d] → R`, lifts `a_{i,k} ∈ Aᵢ` of the parameters, and
for every ordered pair `(i, j)`, including `i = j`, an element `s_{ij} ∈ Aᵢ ⊗_S Aⱼ` above the
diagonal idempotent of `R ⊗_C R`. -/
structure FlagData (I : Type u) where
  /-- The presentations with chosen equations. -/
  fam : I → MarkedObj R
  /-- The number of auxiliary parameters. -/
  dim : ℕ
  /-- The auxiliary étale coordinate map `C → R`. -/
  aux : Chart S R dim
  /-- The lifts `a_{i,k}` of the parameters. -/
  lift : ∀ i, Fin dim → (fam i).A
  /-- They lift the parameters. -/
  lift_spec : ∀ i k, (fam i).U.ε (lift i k) = aux.map (MvPolynomial.X k)
  /-- The pair selectors `s_{ij}`. -/
  sel : ∀ i j, (fam i).A ⊗[S] (fam j).A
  /-- Each lies above the diagonal idempotent. -/
  sel_spec : ∀ i j, IsPairSelector (fam i).U (fam j).U (lift i) (lift j) (sel i j)

variable {I : Type u} (D : FlagData R I)

/-- Paper: Complete Definition A.5.5.1, p. 539. The ordered pairs of positions `b < c` of a sequence of length
`n + 1`, indexing the variables `U_{bc}`. -/
@[expose] def Pairs (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

namespace FlagData

/-- Paper: Complete Definition A.5.5.1, p. 539, `eq:i46-word-ambient` (and `eq:i46-tensor-ambient`). The
ambient algebra `A_w = (A_{i₀} ⊗_S ⋯ ⊗_S A_{iₙ})[U_{bc} : 0 ≤ b < c ≤ n]`, with distinct tensor
factors even at repeated letters. -/
@[expose] def wordRing (w : Word I) : Type :=
  MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)

/-- Paper: Complete Definition A.5.5.1, p. 539. `A_w` is a commutative ring. -/
instance instCommRingWordRingSec5e (w : Word I) : CommRing (wordRing D w) :=
  inferInstanceAs (CommRing (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)))

/-- Paper: Complete Definition A.5.5.1, p. 539. `A_w` is an `S`-algebra. -/
instance instAlgebraWordRingSec5e (w : Word I) : Algebra S (wordRing D w) :=
  inferInstanceAs (Algebra S (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A)))

/-- Paper: Complete Definition A.5.5.1, p. 539. The inclusion `A_{i_b} → A_w` of the factor at position `b`;
`x ↦ x^{(b)}`. -/
@[expose] def factorIncl (w : Word I) (b : Fin (w.len + 1)) : (D.fam (w.letter b)).A →ₐ[S] wordRing D w :=
  (IsScalarTower.toAlgHom S (⨂[S] b, (D.fam (w.letter b)).A)
    (MvPolynomial (Pairs w.len) (⨂[S] b, (D.fam (w.letter b)).A))).comp
    (PiTensorProduct.singleAlgHom (R := S) (A := fun b ↦ (D.fam (w.letter b)).A) b)

/-- Paper: Complete Definition A.5.5.1, p. 539. The variable `U_{bc}` of `A_w`. -/
@[expose] def pairVar (w : Word I) (p : Pairs w.len) : wordRing D w :=
  MvPolynomial.X p

/-- Paper: Complete Definition A.5.5.1, p. 539. The chosen selector `s_{i_b i_c}^{(b,c)}` placed in the ordered
factors at positions `b, c`. -/
@[expose] def selIn (w : Word I) (b c : Fin (w.len + 1)) : wordRing D w :=
  Algebra.TensorProduct.productMap (D.factorIncl w b) (D.factorIncl w c)
    (D.sel (w.letter b) (w.letter c))

/-- Paper: Complete Definition A.5.5.1, p. 539. The list `v_w`: the factor lists in the order of positions,
then the differences `a_{i_{b+1},k}^{(b+1)} − a_{i_b,k}^{(b)}` for consecutive positions, and finally
`U_{bc} s_{i_b i_c}^{(b,c)} − 1` for `b < c` in lexicographic order. -/
@[expose] def wordList (w : Word I) : List (wordRing D w) :=
  ((List.finRange (w.len + 1)).flatMap fun b ↦
      List.ofFn fun e ↦ D.factorIncl w b ((D.fam (w.letter b)).U.equation e)) ++
    ((List.finRange w.len).flatMap fun b ↦ List.ofFn fun k ↦
      D.factorIncl w b.succ (D.lift _ k) - D.factorIncl w b.castSucc (D.lift _ k)) ++
    ((List.finRange (w.len + 1)).flatMap fun b ↦ (List.finRange (w.len + 1)).filterMap fun c ↦
      if hbc : b < c then some (D.pairVar w ⟨(b, c), hbc⟩ * D.selIn w b c - 1) else none)

/-- Paper: Complete Definition A.5.4.1, p. 534, Definition 5.5.1, p. 62, and Lemma 5.5.2, p. 63, first
assertion (with Proposition 3.3.18, `prop:largerfaces`). The tensor ambient is an `S`-flat
`Λ`-`S`-algebra (Adams operations factorwise, `Ψʳ(U) = Uʳ`), the augmentation
multiplies the images of the factors and sends every `U_{bc}` to `1`, and the list `v_w` regularly
generates its kernel. -/
theorem exists_wordPres (w : Word I) :
    ∃ U : SitePresentation (wordRing D w) R, List.ofFn U.equation = D.wordList w ∧
      (∀ b x, U.ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x) ∧
      (∀ p, U.ε (D.pairVar w p) = 1) ∧
      (∀ b n x, U.lambda.lambda n (D.factorIncl w b x) =
        D.factorIncl w b ((D.fam (w.letter b)).U.lambda.lambda n x)) ∧
      ∀ p, U.lambda.IsLine (D.pairVar w p) := by
  sorry

/-- Paper: Complete Definition A.5.5.1, p. 539. The presentation with chosen equations `(A_w ↠ R, v_w)`. -/
def wordPres (w : Word I) : SitePresentation (wordRing D w) R := (D.exists_wordPres w).choose

/-- Paper: Complete Definition A.5.5.1, p. 539. The characterizing properties of `(A_w ↠ R, v_w)`. -/
theorem wordPres_spec (w : Word I) :
    List.ofFn (D.wordPres w).equation = D.wordList w ∧
      (∀ b x, (D.wordPres w).ε (D.factorIncl w b x) = (D.fam (w.letter b)).U.ε x) ∧
      (∀ p, (D.wordPres w).ε (D.pairVar w p) = 1) ∧
      (∀ b n x, (D.wordPres w).lambda.lambda n (D.factorIncl w b x) =
        D.factorIncl w b ((D.fam (w.letter b)).U.lambda.lambda n x)) ∧
      ∀ p, (D.wordPres w).lambda.IsLine (D.pairVar w p) :=
  (D.exists_wordPres w).choose_spec

/-- Paper: Complete Definition A.5.5.1, p. 539. The sequence ambient as an object of `𝒯_R`. -/
@[expose] def wordObj (w : Word I) : MarkedObj R :=
  ⟨CommAlgCat.of S (wordRing D w), D.wordPres w⟩

/-- Paper: Complete Definition A.5.5.1, p. 539. A subsequence inclusion on pair variables:
`U_{bc} ↦ U_{e(b) e(c)}`. -/
@[expose] def pairMap {w w' : Word I} (e : w ⟶ w') (p : Pairs w.len) : Pairs w'.len :=
  ⟨(e.emb p.1.1, e.emb p.1.2), e.emb.strictMono p.2⟩

/-- Paper: Complete Definition A.5.5.1, p. 539, and the paragraph after Definition 5.4.1, p. 60. An increasing
injection `e : w → w'` induces the factor inclusion `A_w → A_{w'}`, sending the factor at position
`b` identically to the factor at `e(b)` and `U_{bc}` to `U_{e(b)e(c)}`. -/
theorem exists_wordMap {w w' : Word I} (e : w ⟶ w') :
    ∃! ρ : wordRing D w →ₐ[S] wordRing D w',
      (∀ b x, ρ (D.factorIncl w b x) = D.factorIncl w' (e.emb b)
        ((eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat b).symm)).hom x)) ∧
      ∀ p, ρ (D.pairVar w p) = D.pairVar w' (pairMap e p) :=
  sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ (D.factorIncl w' (e.emb b)).comp
      (eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat b).symm)).hom)
    (fun p ↦ D.pairVar w' (pairMap e p))

/-- Paper: Complete Definition A.5.5.1, p. 539. The factor inclusion `A_w → A_{w'}`. -/
def wordMap {w w' : Word I} (e : w ⟶ w') : wordRing D w →ₐ[S] wordRing D w' :=
  (D.exists_wordMap e).exists.choose

/-- Paper: Complete Definition A.5.5.1, p. 539. The characterizing properties of the factor inclusion
`A_w → A_{w'}`. -/
theorem wordMap_spec {w w' : Word I} (e : w ⟶ w') :
    (∀ b x, D.wordMap e (D.factorIncl w b x) = D.factorIncl w' (e.emb b)
      ((eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat b).symm)).hom x)) ∧
    ∀ p, D.wordMap e (D.pairVar w p) = D.pairVar w' (pairMap e p) :=
  (D.exists_wordMap e).exists.choose_spec

section Sec5eWordMapAlgebra

private theorem sec5e_wordRing_ext {w : Word I} {B : Type*} [CommRing B] [Algebra S B]
    {f g : wordRing D w →ₐ[S] B}
    (hf : ∀ b x, f (D.factorIncl w b x) = g (D.factorIncl w b x))
    (hp : ∀ p, f (D.pairVar w p) = g (D.pairVar w p)) : f = g :=
  (sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ f.comp (D.factorIncl w b)) (fun p ↦ f (D.pairVar w p))).unique
      ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩ ⟨fun b x ↦ (hf b x).symm, fun p ↦ (hp p).symm⟩

private theorem sec5e_transport_aug {i j : I} (hij : i = j) (x : (D.fam i).A) :
    (D.fam j).U.ε ((eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom x) =
      (D.fam i).U.ε x := by
  subst j
  rfl

private theorem sec5e_transport_lambda {i j : I} (hij : i = j) (x : (D.fam i).A) (n : ℕ) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom ((D.fam i).U.lambda.lambda n x) =
      (D.fam j).U.lambda.lambda n ((eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom x) := by
  subst j
  rfl

private theorem sec5e_wordMap_aug {w w' : Word I} (e : w ⟶ w') :
    (D.wordPres w').ε.comp (D.wordMap e) = (D.wordPres w).ε := by
  apply sec5e_wordRing_ext D
  · intro b x
    rw [AlgHom.comp_apply, (D.wordMap_spec e).1, (D.wordPres_spec w').2.1, (D.wordPres_spec w).2.1]
    exact sec5e_transport_aug D (e.compat b).symm x
  · intro p
    rw [AlgHom.comp_apply, (D.wordMap_spec e).2, (D.wordPres_spec w').2.2.1, (D.wordPres_spec w).2.2.1]

private theorem sec5e_map_line {A B : Type*} [CommRing A] [CommRing B]
    {L : TauCeti.PreLambdaStructure A} {M : TauCeti.PreLambdaStructure B}
    (f : A →+* B) {x : A} (hx : L.IsLine x) (hy : M.IsLine (f x)) (n : ℕ) :
    f (L.lambda n x) = M.lambda n (f x) := by
  rcases n with _ | _ | n
  · rw [L.lambda_zero, M.lambda_zero, map_one]
  · rw [L.lambda_one, M.lambda_one]
  · rw [hx.lambda_eq_zero (by omega), hy.lambda_eq_zero (by omega), map_zero]

/-- The elements on which the map preserves all λ-operations form a subalgebra.
The universal property of the word ring makes its inclusion surjective. -/
private theorem sec5e_lambda_of_generators {w : Word I} {B : Type*} [CommRing B] [Algebra S B]
    (L : TauCeti.PreLambdaStructure (wordRing D w)) (M : TauCeti.PreLambdaStructure B)
    (hL : L.IsSpecial) (hM : M.IsSpecial) (f : wordRing D w →ₐ[S] B)
    (hf : ∀ b x n, f (L.lambda n (D.factorIncl w b x)) = M.lambda n (f (D.factorIncl w b x)))
    (hp : ∀ p n, f (L.lambda n (D.pairVar w p)) = M.lambda n (f (D.pairVar w p))) :
    ∀ n x, f (L.lambda n x) = M.lambda n (f x) := by
  let C : Subalgebra S (wordRing D w) :=
    { carrier := {x | ∀ n, f (L.lambda n x) = M.lambda n (f x)}
      algebraMap_mem' := fun s ↦ by
        simpa only [Set.mem_ofPred_eq, AlgHom.commutes] using hf 0 (algebraMap S _ s)
      zero_mem' := by
        intro n
        cases n with
        | zero => rw [L.lambda_zero, M.lambda_zero, map_one]
        | succ n => rw [map_zero f, L.lambda_apply_zero_of_ne_zero (Nat.succ_ne_zero _),
            M.lambda_apply_zero_of_ne_zero (Nat.succ_ne_zero _), map_zero]
      one_mem' := sec5e_map_line f.toRingHom hL.isLine_one (by simpa only [map_one] using hM.isLine_one)
      add_mem' := by
        intro x y hx hy n
        rw [L.lambda_add, map_sum, map_add, M.lambda_add]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hx, hy]
      mul_mem' := by
        intro x y hx hy n
        rw [hL.lambda_mul, map_mul, hM.lambda_mul]
        change (f.toRingHom.toIntAlgHom) (MvPolynomial.aeval _ _) = _
        rw [MvPolynomial.comp_aeval_apply]
        congr 2
        funext i
        cases i with
        | inl i => exact hx (i + 1)
        | inr i => exact hy (i + 1) }
  let g₀ := sec5e_wm_existsUnique (A := fun b ↦ (D.fam (w.letter b)).A)
    (fun b ↦ (D.factorIncl w b).codRestrict C (hf b)) (fun p ↦ ⟨D.pairVar w p, hp p⟩)
  let g : wordRing D w →ₐ[S] C := g₀.exists.choose
  have hg := g₀.exists.choose_spec
  have hid : C.val.comp g = AlgHom.id S (wordRing D w) := by
    apply sec5e_wordRing_ext D
    · intro b x
      exact congrArg Subtype.val (hg.1 b x)
    · intro p
      exact congrArg Subtype.val (hg.2 p)
  intro n x
  have hx : (g x : wordRing D w) = x := DFunLike.congr_fun hid x
  exact hx ▸ (g x).property n

private theorem sec5e_wordMap_lambda {w w' : Word I} (e : w ⟶ w') :
    ∀ n x, D.wordMap e ((D.wordPres w).lambda.lambda n x) =
      (D.wordPres w').lambda.lambda n (D.wordMap e x) := by
  apply sec5e_lambda_of_generators D _ _ (D.wordPres w).special (D.wordPres w').special
  · intro b x n
    rw [(D.wordPres_spec w).2.2.2.1, (D.wordMap_spec e).1, (D.wordMap_spec e).1,
      (D.wordPres_spec w').2.2.2.1]
    exact congrArg (D.factorIncl w' (e.emb b)) (sec5e_transport_lambda D (e.compat b).symm x n)
  · intro p n
    exact sec5e_map_line (D.wordMap e).toRingHom ((D.wordPres_spec w).2.2.2.2 p)
      (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, (D.wordMap_spec e).2]
        using (D.wordPres_spec w').2.2.2.2 (pairMap e p)) n

end Sec5eWordMapAlgebra

section Sec5eEquationLabels

/-- An equation occurrence, indexed by its factor, consecutive edge, or pair of positions. -/
private inductive sec5e_EquationLabel (w : Word I) : Type
  | factor (b : Fin (w.len + 1)) (i : Fin (D.fam (w.letter b)).U.arity)
  | edge (b : Fin w.len) (k : Fin D.dim)
  | pair (p : Pairs w.len)

private def sec5e_labelValue (w : Word I) : sec5e_EquationLabel D w → wordRing D w
  | .factor b i => D.factorIncl w b ((D.fam (w.letter b)).U.equation i)
  | .edge b k => D.factorIncl w b.succ (D.lift _ k) - D.factorIncl w b.castSucc (D.lift _ k)
  | .pair p => D.pairVar w p * D.selIn w p.1.1 p.1.2 - 1

private def sec5e_pairAt {n : ℕ} (b c : Fin (n + 1)) : Option (Pairs n) :=
  if h : b < c then some ⟨(b, c), h⟩ else none

private theorem sec5e_pairAt_mem {n : ℕ} {b c : Fin (n + 1)} {p : Pairs n}
    (h : p ∈ sec5e_pairAt b c) : p.1 = (b, c) := by
  unfold sec5e_pairAt at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h).symm
  · contradiction

private def sec5e_labels (w : Word I) : List (sec5e_EquationLabel D w) :=
  ((List.finRange (w.len + 1)).sigma
    (fun b ↦ List.finRange (D.fam (w.letter b)).U.arity)).map (fun p ↦ .factor p.1 p.2) ++
  (List.finRange w.len ×ˢ List.finRange D.dim).map (fun p ↦ .edge p.1 p.2) ++
  ((List.finRange (w.len + 1)).flatMap fun b ↦
    (List.finRange (w.len + 1)).filterMap (sec5e_pairAt b)).map .pair

private theorem sec5e_labels_nodup (w : Word I) : (sec5e_labels D w).Nodup := by
  have hp : ((List.finRange (w.len + 1)).flatMap fun b ↦
      (List.finRange (w.len + 1)).filterMap (sec5e_pairAt b)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun b _ ↦ (List.nodup_finRange _).filterMap ?_, (List.nodup_finRange _).imp ?_⟩
    · intro c c' p h h'
      exact (congrArg Prod.snd (sec5e_pairAt_mem h)).symm.trans
        (congrArg Prod.snd (sec5e_pairAt_mem h'))
    · intro b b' h p hp hp'
      obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hp
      obtain ⟨c', _, hc'⟩ := List.mem_filterMap.mp hp'
      exact h ((congrArg Prod.fst (sec5e_pairAt_mem hc)).symm.trans
        (congrArg Prod.fst (sec5e_pairAt_mem hc')))
  rw [sec5e_labels, List.nodup_append', List.nodup_append']
  refine ⟨⟨((List.nodup_finRange _).sigma fun _ ↦ List.nodup_finRange _).map ?_,
    ((List.nodup_finRange _).product (List.nodup_finRange _)).map ?_, ?_⟩,
    hp.map (fun _ _ h ↦ sec5e_EquationLabel.pair.inj h), ?_⟩
  · rintro ⟨b, i⟩ ⟨b', i'⟩ h
    exact Sigma.ext (sec5e_EquationLabel.factor.inj h).1 (sec5e_EquationLabel.factor.inj h).2
  · intro p q h
    exact Prod.ext (sec5e_EquationLabel.edge.inj h).1 (sec5e_EquationLabel.edge.inj h).2
  · simp [List.disjoint_left]
  · simp only [List.disjoint_left, List.mem_append, List.mem_map]
    rintro z (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) ⟨_, _, h⟩ <;> cases h

private theorem sec5e_mem_labels (w : Word I) (a : sec5e_EquationLabel D w) :
    a ∈ sec5e_labels D w := by
  cases a with
  | factor b i =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨⟨b, i⟩, List.mem_sigma.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩))
  | edge b k =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(b, k), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩))
  | pair p =>
    have hp : p ∈ (List.finRange (w.len + 1)).flatMap (fun b ↦
        (List.finRange (w.len + 1)).filterMap (sec5e_pairAt b)) :=
      List.mem_flatMap.mpr ⟨p.1.1, List.mem_finRange _, List.mem_filterMap.mpr
        ⟨p.1.2, List.mem_finRange _, dite_eq_left p.2⟩⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem sec5e_labelValues (w : Word I) :
    (sec5e_labels D w).map (sec5e_labelValue D w) = D.wordList w := by
  simp only [sec5e_labels, wordList, List.map_append, List.sigma, SProd.sprod,
    List.product, List.map_flatMap, List.finRange, List.map_ofFn,
    List.map_filterMap]
  apply congrArg₂ List.append rfl
  congr 1
  funext b
  congr 1
  funext c
  by_cases h : b < c
  · rw [sec5e_pairAt, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [sec5e_pairAt, dite_eq_right h, dite_eq_right h]
    rfl

/-- The labels distinguish the occurrences of equations by their positions in the list. -/
private theorem sec5e_equationIndex (w : Word I) :
    ∃ f : Fin (D.wordPres w).arity ≃ sec5e_EquationLabel D w,
      ∀ i, (D.wordPres w).equation i = sec5e_labelValue D w (f i) := by
  have heq := (D.wordPres_spec w).1.trans (sec5e_labelValues D w).symm
  have hlen : (D.wordPres w).arity = (sec5e_labels D w).length := by
    simpa only [List.length_ofFn, List.length_map] using congrArg List.length heq
  let f : Fin (D.wordPres w).arity → sec5e_EquationLabel D w :=
    fun i ↦ (sec5e_labels D w)[i.val]'(hlen ▸ i.isLt)
  have hinj : Function.Injective f := fun _ _ h ↦
    Fin.ext ((sec5e_labels_nodup D w).getElem_inj_iff.mp h)
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨i, hi, ha⟩ := List.mem_iff_getElem.mp (sec5e_mem_labels D w a)
    exact ⟨⟨i, hlen.symm ▸ hi⟩, ha⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i ↦ ?_⟩
  have h := congrArg (fun l : List (wordRing D w) ↦ l[i.val]?) heq
  have ha : (sec5e_labels D w)[i.val]? = some (f i) := getElem?_pos _ _ (hlen ▸ i.isLt)
  rw [List.getElem?_ofFn, dite_eq_left i.isLt, List.getElem?_map, ha, Option.map_some] at h
  exact Option.some.inj h

end Sec5eEquationLabels

section Sec5eEquationImages

private theorem sec5e_transport_equation {i j : I} (hij : i = j)
    (q : Fin (D.fam i).U.arity) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom ((D.fam i).U.equation q) =
      (D.fam j).U.equation (Fin.cast (congrArg (fun i ↦ (D.fam i).U.arity) hij) q) := by
  subst j
  rfl

private theorem sec5e_transport_lift {i j : I} (hij : i = j) (k : Fin D.dim) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) hij)).hom (D.lift i k) = D.lift j k := by
  subst j
  rfl

private theorem sec5e_transport_selector {i j i' j' : I} (hi : i = i') (hj : j = j')
    {B : Type*} [CommRing B] [Algebra S B]
    (f : (D.fam i').A →ₐ[S] B) (g : (D.fam j').A →ₐ[S] B) :
    Algebra.TensorProduct.productMap
        (f.comp (eqToHom (congrArg (fun i ↦ (D.fam i).A) hi)).hom)
        (g.comp (eqToHom (congrArg (fun i ↦ (D.fam i).A) hj)).hom) (D.sel i j) =
      Algebra.TensorProduct.productMap f g (D.sel i' j') := by
  subst i'
  subst j'
  rfl

private theorem sec5e_wordMap_selector {w w' : Word I} (e : w ⟶ w')
    (b c : Fin (w.len + 1)) :
    D.wordMap e (D.selIn w b c) = D.selIn w' (e.emb b) (e.emb c) := by
  rw [selIn, ← AlgHom.comp_apply, Algebra.TensorProduct.comp_productMap, selIn]
  have hf (p : Fin (w.len + 1)) :
      (D.wordMap e).comp (D.factorIncl w p) = (D.factorIncl w' (e.emb p)).comp
        (eqToHom (congrArg (fun i ↦ (D.fam i).A) (e.compat p).symm)).hom :=
    AlgHom.ext ((D.wordMap_spec e).1 p)
  rw [hf, hf]
  exact sec5e_transport_selector D (e.compat b).symm (e.compat c).symm _ _

private def sec5e_interval {w w' : Word I} (e : w ⟶ w') (b : Fin w.len) : Finset ℕ :=
  Finset.Ico (e.emb b.castSucc).val (e.emb b.succ).val

private def sec5e_edgeLabel {w w' : Word I} (e : w ⟶ w') (b : Fin w.len) (k : Fin D.dim) :
    {m // m ∈ sec5e_interval e b} ↪ sec5e_EquationLabel D w' where
  toFun m := .edge ⟨m.val, by
    have hm := (Finset.mem_Ico.mp m.property).2
    have he := (e.emb b.succ).isLt
    omega⟩ k
  inj' := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg Fin.val (sec5e_EquationLabel.edge.inj hxy).1

private theorem sec5e_edgeImage {w w' : Word I} (e : w ⟶ w') (b : Fin w.len) (k : Fin D.dim) :
    D.wordMap e (sec5e_labelValue D w (.edge b k)) =
      ∑ a ∈ (sec5e_interval e b).attach.map (sec5e_edgeLabel D e b k), sec5e_labelValue D w' a := by
  rw [Finset.sum_map]
  simp only [sec5e_labelValue, map_sub, (D.wordMap_spec e).1]
  rw [sec5e_transport_lift D (e.compat b.succ).symm k,
    sec5e_transport_lift D (e.compat b.castSucc).symm k]
  let value : Fin (w'.len + 1) → wordRing D w' := fun p ↦ D.factorIncl w' p (D.lift _ k)
  let v : ℕ → wordRing D w' := fun m ↦ value (Fin.ofNat _ m)
  have hlt : (e.emb b.castSucc).val < (e.emb b.succ).val :=
    e.emb.strictMono (by exact b.castSucc_lt_succ)
  have hcoe (p : Fin (w'.len + 1)) : Fin.ofNat (w'.len + 1) p.val = p :=
    Fin.ext (Nat.mod_eq_of_lt p.isLt)
  calc
    _ = v (e.emb b.succ).val - v (e.emb b.castSucc).val :=
      (congrArg₂ (· - ·) (congrArg value (hcoe (e.emb b.succ)))
        (congrArg value (hcoe (e.emb b.castSucc)))).symm
    _ = ∑ m ∈ sec5e_interval e b, (v (m + 1) - v m) :=
      (Finset.sum_Ico_sub v hlt.le).symm
    _ = _ := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro m _
      have hm := (Finset.mem_Ico.mp m.property).2
      have he := (e.emb b.succ).isLt
      have h₁ : Fin.ofNat (w'.len + 1) (m.val + 1) =
          (Fin.mk m.val (by omega) : Fin w'.len).succ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h₂ : Fin.ofNat (w'.len + 1) m.val =
          (Fin.mk m.val (by omega) : Fin w'.len).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      exact congrArg₂ (· - ·) (congrArg value h₁) (congrArg value h₂)

private def sec5e_labelSupport {w w' : Word I} (e : w ⟶ w') :
    sec5e_EquationLabel D w → Finset (sec5e_EquationLabel D w')
  | .factor b i => singleton
    (.factor (e.emb b) (Fin.cast (congrArg (fun i ↦ (D.fam i).U.arity) (e.compat b).symm) i))
  | .edge b k => (sec5e_interval e b).attach.map (sec5e_edgeLabel D e b k)
  | .pair p => singleton (.pair (pairMap e p))

private theorem sec5e_labelImage {w w' : Word I} (e : w ⟶ w') (a : sec5e_EquationLabel D w) :
    D.wordMap e (sec5e_labelValue D w a) =
      ∑ a' ∈ sec5e_labelSupport D e a, sec5e_labelValue D w' a' := by
  cases a with
  | factor b i =>
    simp only [sec5e_labelSupport, Finset.sum_singleton, sec5e_labelValue, (D.wordMap_spec e).1]
    rw [sec5e_transport_equation D (e.compat b).symm i]
  | edge b k => exact sec5e_edgeImage D e b k
  | pair p =>
    simp only [sec5e_labelSupport, Finset.sum_singleton, sec5e_labelValue, map_sub, map_mul,
      map_one, (D.wordMap_spec e).2, sec5e_wordMap_selector]
    rfl

private theorem sec5e_interval_eq {w w' : Word I} (e : w ⟶ w')
    {b c : Fin w.len} {m : ℕ} (hb : m ∈ sec5e_interval e b) (hc : m ∈ sec5e_interval e c) :
    b = c := by
  have hb := Finset.mem_Ico.mp hb
  have hc := Finset.mem_Ico.mp hc
  rcases lt_trichotomy b c with h | h | h
  · have he := e.emb.monotone (show b.succ ≤ c.castSucc from h)
    exact (not_le_of_gt hb.2 (Nat.le_trans he hc.1)).elim
  · exact h
  · have he := e.emb.monotone (show c.succ ≤ b.castSucc from h)
    exact (not_le_of_gt hc.2 (Nat.le_trans he hb.1)).elim

private theorem sec5e_support_disjoint {w w' : Word I} (e : w ⟶ w') :
    Pairwise fun a b ↦ Disjoint (sec5e_labelSupport D e a) (sec5e_labelSupport D e b) := by
  classical
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro z ha hb
  apply hab
  cases a <;> cases b <;>
    simp only [sec5e_labelSupport, Finset.mem_singleton, Finset.mem_map, Finset.mem_attach,
      true_and] at ha hb
  case factor.factor a i b j =>
    obtain ⟨h, hh⟩ := sec5e_EquationLabel.factor.inj (ha.symm.trans hb)
    have hab : a = b := e.emb.injective h
    subst b
    have hcast := eq_of_heq hh
    have hij : i = j := Fin.cast_injective
      (congrArg (fun i ↦ (D.fam i).U.arity) (e.compat a).symm) hcast
    rw [hij]
  case edge.edge a k b l =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    obtain ⟨h, hkl⟩ := sec5e_EquationLabel.edge.inj (hm.trans hn.symm)
    have hmn : m.val = n.val := congrArg Fin.val h
    have hab := sec5e_interval_eq e m.property (hmn.symm ▸ n.property)
    rw [hab, hkl]
  case pair.pair p q =>
    have h := congrArg Subtype.val (sec5e_EquationLabel.pair.inj (ha.symm.trans hb))
    have hpq : p = q := Subtype.ext (Prod.ext
      (e.emb.injective (congrArg Prod.fst h)) (e.emb.injective (congrArg Prod.snd h)))
    rw [hpq]
  case factor.edge =>
    obtain ⟨n, hn⟩ := hb
    cases hn.trans ha
  case edge.factor =>
    obtain ⟨m, hm⟩ := ha
    cases hm.trans hb
  case pair.edge =>
    obtain ⟨n, hn⟩ := hb
    cases hn.trans ha
  case edge.pair =>
    obtain ⟨m, hm⟩ := ha
    cases hm.trans hb
  case factor.pair => cases ha.symm.trans hb
  case pair.factor => cases ha.symm.trans hb

end Sec5eEquationImages

/-- Paper: Complete Lemma A.5.5.2, p. 539, second assertion, and the paragraph after Definition 5.4.1,
p. 59. Every subsequence inclusion preserves the filtrations of `eq:i46-marked-symbols`: each
skipped difference becomes a sum of consecutive differences along disjoint intervals, and factor
and pair equations go to their named copies (addition identity, Lemma 5.2.3). -/
theorem wordMap_admissible {w w' : Word I} (e : w ⟶ w') :
    IsAdmissible (D.wordPres w) (D.wordPres w') (D.wordMap e) := by
  classical
  obtain ⟨f, hf⟩ := sec5e_equationIndex D w
  obtain ⟨g, hg⟩ := sec5e_equationIndex D w'
  refine isAdmissible_of_disjoint (sec5e_wordMap_lambda D e) (sec5e_wordMap_aug D e)
    (fun i ↦ (sec5e_labelSupport D e (f i)).map g.symm.toEmbedding) ?_ ?_
  · intro i j hij
    exact (Finset.disjoint_map _).mpr (sec5e_support_disjoint D e (fun h ↦ hij (f.injective h)))
  · intro i
    rw [hf, sec5e_labelImage, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Equiv.toEmbedding_apply, hg, Equiv.apply_symm_apply]

/-- Paper: Complete Lemma A.5.5.2, p. 539, third assertion. The identity subsequence induces the identity. -/
theorem wordMap_id (w : Word I) : D.wordMap (𝟙 w) = AlgHom.id S _ := by
  refine (D.exists_wordMap (𝟙 w)).unique (D.wordMap_spec (𝟙 w)) ⟨fun b x ↦ ?_, fun p ↦ ?_⟩
  · rfl
  · rfl

section Sec5eWordMapComp

private theorem sec5e_eqToHom_trans {i j l : I} (h1 : i = j) (h2 : j = l) (x : (D.fam i).A) :
    (eqToHom (congrArg (fun i ↦ (D.fam i).A) h2)).hom
        ((eqToHom (congrArg (fun i ↦ (D.fam i).A) h1)).hom x) =
      (eqToHom (congrArg (fun i ↦ (D.fam i).A) (h1.trans h2))).hom x := by
  subst h1
  subst h2
  rfl

end Sec5eWordMapComp

/-- Paper: Complete Lemma A.5.5.2, p. 539, third assertion ("the resulting coefficient maps compose"). -/
theorem wordMap_comp {w w' w'' : Word I} (e : w ⟶ w') (e' : w' ⟶ w'') :
    D.wordMap (e ≫ e') = (D.wordMap e').comp (D.wordMap e) := by
  refine (D.exists_wordMap (e ≫ e')).unique (D.wordMap_spec (e ≫ e')) ⟨fun b x ↦ ?_, fun p ↦ ?_⟩
  · rw [AlgHom.comp_apply, (D.wordMap_spec e).1, (D.wordMap_spec e').1]
    exact congrArg (D.factorIncl w'' (e'.emb (e.emb b)))
      (sec5e_eqToHom_trans D (e.compat b).symm (e'.compat (e.emb b)).symm x)
  · rw [AlgHom.comp_apply, (D.wordMap_spec e).2, (D.wordMap_spec e').2]
    rfl

/-- Paper: Complete Definition A.5.5.1 and Lemma A.5.5.2, p. 539 (and Definition 5.4.1, pp. 59–60, for
`I = Unit`). The diagram of sequence ambients and subsequence inclusions in `𝒯_R`. -/
@[expose] def wordDiagram : Word I ⥤ MarkedObj R where
  obj := D.wordObj
  map e := ⟨D.wordMap e, D.wordMap_admissible e⟩
  map_id w := Subtype.ext (D.wordMap_id w)
  map_comp e e' := Subtype.ext (D.wordMap_comp e e')

end FlagData

end Ambient

end Masullo.ADI.Globalization
