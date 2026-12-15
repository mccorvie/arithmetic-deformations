module

public import Masullo.AppendixA.AffineDiagram.Strings
import Masullo.AppendixA.AffineDiagram.StringGraphs_Imports

/-! Complete, Appendix A.

ADI v1, §4.2, pp. 45–46: Definition 4.2.3, display (4.2.5) and Lemma 4.2.4.

The polynomial graph `(P_σ, I_σ)` of a string with its strictly composable face maps, the
string versions of Lemmas 4.1.3 and 4.1.9 (deferred from §4.1), and strings with empty special
fiber. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Definition 4.2.3: the graph of a string -/

section Graph

variable (Ch : Choices)

/-- Paper: Complete Definition A.4.2.3, p. 513. An algebra map out of an algebra with empty special fiber has
target with empty special fiber; equivalently nonempty special fiber propagates backwards. -/
theorem specialNonempty_of_hom {R R' : AffObj} (f : R ⟶ R') (hR' : SpecialNonempty R') :
    SpecialNonempty R := by
  have hle : hIdeal R.ring ≤ (hIdeal R'.ring).comap (toAlg f).toRingHom := by
    rw [hIdeal, Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change (toAlg f) (algebraMap S R.ring h) ∈ hIdeal R'.ring
    rw [AlgHom.commutes]
    exact Ideal.subset_span rfl
  have : Nontrivial (R'.ring ⧸ hIdeal R'.ring) := hR'
  exact (Ideal.quotientMap _ (toAlg f).toRingHom hle).domain_nontrivial

/-- Paper: Complete Definition A.4.2.3, p. 513. If the last object of a string has nonempty special fiber,
then so do all its earlier objects. -/
theorem specialNonempty_pos (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1)) :
    SpecialNonempty (σ.arr.obj i) :=
  specialNonempty_of_hom (σ.arr.map (homOfLE (Fin.le_last i))) hσ

/-- Paper: Complete Definition A.4.2.3, p. 513. A face of a string with nonempty last special fiber again has
nonempty last special fiber. -/
theorem specialNonempty_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    SpecialNonempty (last.obj τ) :=
  specialNonempty_of_hom (last.map ι) hσ

/-- Paper: Complete Definition A.4.2.3, p. 513. The chosen presentation `P(R_i)` at position `i`. -/
@[expose] def posPres (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1)) :
    FramedPresentation (Ch.chart (σ.arr.obj i)) :=
  Ch.pres _ (nontrivial_of_specialNonempty (specialNonempty_pos σ hσ i))

/-- Paper: Complete Definition A.4.2.3, p. 513. The number of variables of `P(R_i)`. -/
@[expose] def posVars (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1)) : ℕ :=
  (posPres Ch σ hσ i).vars

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.4). `P_σ = ⊗_i P(R_i)` over `S` is the
polynomial ring on the concatenation of the blocks of variables, in the order of positions. -/
@[expose] def vars (σ : Str) (hσ : SpecialNonempty (last.obj σ)) : ℕ := ∑ i, posVars Ch σ hσ i

/-- Paper: Complete Definition A.4.2.3, p. 513. The variable `j` of the block at position `i` of `P_σ`. -/
@[expose] def block (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1))
    (j : Fin (posVars Ch σ hσ i)) : Fin (vars Ch σ hσ) :=
  finSigmaFinEquiv ⟨i, j⟩

/-- Paper: Complete Definition A.4.2.3, p. 513. The block inclusion is order preserving. -/
theorem exists_blockEmb (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1)) :
    ∃ κ : Fin (posVars Ch σ hσ i) ↪o Fin (vars Ch σ hσ), ∀ j, κ j = block Ch σ hσ i j := by
  refine ⟨OrderEmbedding.ofStrictMono (block Ch σ hσ i) ?_, fun j ↦ rfl⟩
  intro j j' hjj
  rw [Fin.lt_def] at hjj ⊢
  simp only [block, finSigmaFinEquiv_apply]
  omega

/-- Paper: Complete Definition A.4.2.3, p. 513. The inclusion of the polynomial factor `P(R_i) → P_σ` on
variables, as an order embedding. -/
def blockEmb (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1)) :
    Fin (posVars Ch σ hσ i) ↪o Fin (vars Ch σ hσ) :=
  (exists_blockEmb Ch σ hσ i).choose

/-- Paper: Complete Definition A.4.2.3, p. 513. `blockEmb` is the block inclusion. -/
theorem blockEmb_apply (σ : Str) (hσ : SpecialNonempty (last.obj σ)) (i : Fin (σ.len + 1))
    (j : Fin (posVars Ch σ hσ i)) : blockEmb Ch σ hσ i j = block Ch σ hσ i j :=
  (exists_blockEmb Ch σ hσ i).choose_spec j

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.4). The augmentation `ε_σ : P_σ → R_b`,
`a₀ ⊗ ⋯ ⊗ a_b ↦ ∏_i f_{ib}(ε_{R_i}(a_i))`, over `S`: a variable of the block at position `i`
goes to `f_{ib}(ε_{R_i}(x))`. -/
@[expose] def aug (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    P[vars Ch σ hσ] →ₐ[S] (last.obj σ).ring :=
  MvPolynomial.aeval fun k ↦
    toAlg (σ.arr.map (homOfLE (Fin.le_last (finSigmaFinEquiv.symm k).1)))
      ((posPres Ch σ hσ (finSigmaFinEquiv.symm k).1).data.ε
        (MvPolynomial.X (finSigmaFinEquiv.symm k).2))

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.4). The graph ideal `I_σ = ker ε_σ` over `S`. -/
@[expose] def ideal (σ : Str) (hσ : SpecialNonempty (last.obj σ)) : Ideal P[vars Ch σ hσ] :=
  RingHom.ker (aug Ch σ hσ).toRingHom

section

private theorem sec4g_aug_X_block (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (i : Fin (σ.len + 1)) (j : Fin (posVars Ch σ hσ i)) :
    aug Ch σ hσ (MvPolynomial.X (block Ch σ hσ i j)) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i)))
        ((posPres Ch σ hσ i).data.ε (MvPolynomial.X j)) := by
  refine (MvPolynomial.aeval_X _ _).trans ?_
  exact congrArg (fun s : (Σ i, Fin (posVars Ch σ hσ i)) ↦
    toAlg (σ.arr.map (homOfLE (Fin.le_last s.1)))
      ((posPres Ch σ hσ s.1).data.ε (MvPolynomial.X s.2)))
    (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i, j⟩)

private theorem sec4g_aug_rename_block (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (i : Fin (σ.len + 1)) (a : P[posVars Ch σ hσ i]) :
    aug Ch σ hσ (MvPolynomial.rename (block Ch σ hσ i) a) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i))) ((posPres Ch σ hσ i).data.ε a) := by
  have key : (aug Ch σ hσ).comp (MvPolynomial.rename (block Ch σ hσ i)) =
      (toAlg (σ.arr.map (homOfLE (Fin.le_last i)))).comp (posPres Ch σ hσ i).data.ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    change aug Ch σ hσ (MvPolynomial.rename (block Ch σ hσ i) (MvPolynomial.X j)) =
      toAlg (σ.arr.map (homOfLE (Fin.le_last i)))
        ((posPres Ch σ hσ i).data.ε (MvPolynomial.X j))
    rw [MvPolynomial.rename_X]
    exact sec4g_aug_X_block Ch σ hσ i j
  exact AlgHom.congr_fun key a

end

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.4). On pure tensors
`ε_σ(a₀ ⊗ ⋯ ⊗ a_b) = ∏_i f_{ib}(ε_{R_i}(a_i))`. -/
theorem aug_prod (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (a : ∀ i, P[posVars Ch σ hσ i]) :
    aug Ch σ hσ (∏ i, MvPolynomial.rename (block Ch σ hσ i) (a i)) =
      ∏ i, toAlg (σ.arr.map (homOfLE (Fin.le_last i)))
        ((posPres Ch σ hσ i).data.ε (a i)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ sec4g_aug_rename_block Ch σ hσ i (a i)

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.4). `ε_σ : P_σ ↠ R_b` is surjective (already on
the last factor). -/
theorem aug_surjective (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    Function.Surjective (aug Ch σ hσ) := by
  intro r
  obtain ⟨a, ha⟩ := (posPres Ch σ hσ (Fin.last σ.len)).data.onto r
  refine ⟨MvPolynomial.rename (block Ch σ hσ (Fin.last σ.len)) a,
    (sec4g_aug_rename_block Ch σ hσ _ a).trans ?_⟩
  have hid : σ.arr.map (homOfLE (Fin.le_last (Fin.last σ.len))) = 𝟙 _ := σ.arr.map_id _
  rw [hid]
  exact ha

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Definition A.4.2.3, p. 513, with §4.1 (p. 40). The augmentation of the graph after
extension of scalars to `S_(p)`, as `S_(p)[x] → S_(p) ⊗_S R_b`.
Deviation: as in `Primewise.graphAug`, `R_b` stands for `S_(p) ⊗_S R_b`. -/
@[expose] def augAt (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    Pₚ[vars Ch σ hσ] →ₐ[Sp p] Sp p ⊗[S] (last.obj σ).ring :=
  MvPolynomial.aeval fun k ↦ (1 : Sp p) ⊗ₜ[S] aug Ch σ hσ (MvPolynomial.X k)

/-- Paper: Complete Definition A.4.2.3, p. 513, with §4.1 (p. 40). The graph ideal `I_σ` after extension of
scalars to `S_(p)`; `E_{p,m}(σ)` of (4.2.12) is formed from it. -/
@[expose] def idealAt (σ : Str) (hσ : SpecialNonempty (last.obj σ)) : Ideal Pₚ[vars Ch σ hσ] :=
  RingHom.ker (augAt Ch p σ hσ).toRingHom

section

private theorem sec4g_sigma_val {m : ℕ} {n : Fin m → ℕ} (i : Fin m) (j : Fin (n i)) (c : ℕ)
    (hc : (i : ℕ) = c) :
    (finSigmaFinEquiv ⟨i, j⟩ : ℕ) =
      ∑ k : Fin c, n (Fin.castLE (hc ▸ i.isLt.le) k) + j := by
  subst hc
  exact finSigmaFinEquiv_apply _

end

/-- Paper: Complete Definition A.4.2.3, p. 513. For `b = 1` the graph of a string recovers the graph of a
homomorphism in (4.1.2): after reordering the variables of `P_σ` as source block followed by
target block, `I_σ` is the graph ideal of Definition 4.1.2. -/
theorem idealAt_ofHom {R₁ R₂ : AffObj} (f : R₁ ⟶ R₂)
    (hf : SpecialNonempty (last.obj (ofHom f))) :
    ∃ e : Fin (vars Ch (ofHom f) hf) ≃ Fin ((posVars Ch (ofHom f) hf 0) + (posVars Ch (ofHom f) hf 1)),
      (∀ j, e (block Ch (ofHom f) hf 0 j) = Fin.castAdd _ j) ∧
      (∀ j, e (block Ch (ofHom f) hf 1 j) = Fin.natAdd _ j) ∧
      idealAt Ch p (ofHom f) hf =
        (graphIdeal p (posPres Ch (ofHom f) hf 0) (posPres Ch (ofHom f) hf 1) f).comap
          (MvPolynomial.rename e : Pₚ[_] →ₐ[Sp p] Pₚ[_]) := by
  have hsum : vars Ch (ofHom f) hf =
      posVars Ch (ofHom f) hf 0 + posVars Ch (ofHom f) hf 1 := Fin.sum_univ_two _
  have h0 : ∀ j, finCongr hsum (block Ch (ofHom f) hf 0 j) = Fin.castAdd _ j := by
    intro j
    refine Fin.ext ((sec4g_sigma_val (n := fun k ↦ posVars Ch (ofHom f) hf k) 0 j 0 rfl).trans ?_)
    rw [Fin.sum_univ_zero, zero_add]
    rfl
  have h1 : ∀ j, finCongr hsum (block Ch (ofHom f) hf 1 j) = Fin.natAdd _ j := by
    intro j
    refine Fin.ext ((sec4g_sigma_val (n := fun k ↦ posVars Ch (ofHom f) hf k) 1 j 1 rfl).trans ?_)
    rw [Fin.sum_univ_one]
    rfl
  refine ⟨finCongr hsum, h0, h1, ?_⟩
  have key : augAt Ch p (ofHom f) hf =
      (graphAug p (posPres Ch (ofHom f) hf 0) (posPres Ch (ofHom f) hf 1) f).comp
        (MvPolynomial.rename (finCongr hsum)) := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    obtain ⟨⟨i, j⟩, rfl⟩ :=
      (finSigmaFinEquiv (n := fun k ↦ posVars Ch (ofHom f) hf k)).surjective x
    change augAt Ch p (ofHom f) hf (MvPolynomial.X (block Ch (ofHom f) hf i j)) =
      graphAug p (posPres Ch (ofHom f) hf 0) (posPres Ch (ofHom f) hf 1) f
        (MvPolynomial.rename (finCongr hsum) (MvPolynomial.X (block Ch (ofHom f) hf i j)))
    rw [MvPolynomial.rename_X]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    rw [sec4g_aug_X_block]
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have hlt : (i : ℕ) < 2 := i.isLt
      omega
    rcases hi with hi | hi
    · obtain rfl : i = 0 := Fin.ext hi
      rw [h0]
      have hg : graphAug p (posPres Ch (ofHom f) hf 0) (posPres Ch (ofHom f) hf 1) f
          (MvPolynomial.X (Fin.castAdd _ j)) =
          (1 : Sp p) ⊗ₜ[S] toAlg f ((posPres Ch (ofHom f) hf 0).data.ε (MvPolynomial.X j)) :=
        (MvPolynomial.aeval_X _ _).trans (Fin.append_left _ _ _)
      exact hg.symm
    · obtain rfl : i = 1 := Fin.ext hi
      rw [h1]
      have hg : graphAug p (posPres Ch (ofHom f) hf 0) (posPres Ch (ofHom f) hf 1) f
          (MvPolynomial.X (Fin.natAdd _ j)) =
          (1 : Sp p) ⊗ₜ[S] (posPres Ch (ofHom f) hf 1).data.ε (MvPolynomial.X j) :=
        (MvPolynomial.aeval_X _ _).trans (Fin.append_right _ _ _)
      exact hg.symm
  ext x
  change augAt Ch p (ofHom f) hf x = 0 ↔
    graphAug p (posPres Ch (ofHom f) hf 0) (posPres Ch (ofHom f) hf 1) f
      (MvPolynomial.rename (finCongr hsum) x) = 0
  rw [key]
  rfl

/-- Paper: Complete Lemma A.4.1.3, p. 506, for the graph of a string (Definition 4.2.3, p. 45). The graph
ideal of any string is generated by a list which is regular in `P_σ ⊗ S_(p)` and whose Koszul
complexes remain exact in positive degrees modulo `h` and modulo `(p, h)`.
Forward proof: the printed Lemma 4.1.3 claims this for any finite string; it is stated here
because strings are only defined in Definition 4.2.2. -/
theorem idealAt_regular (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃ (r : ℕ) (v : Fin r → Pₚ[vars Ch σ hσ]),
      Ideal.span (Set.range v) = idealAt Ch p σ hσ ∧
      RingTheory.Sequence.IsRegular Pₚ[vars Ch σ hσ] (List.ofFn v) ∧
      Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk
        (Ideal.span {algebraMap S Pₚ[vars Ch σ hσ] h}) (v k)) ∧
      Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[vars Ch σ hσ]) (v k)) := by
  sorry

end Graph

/-! ### Display (4.2.5): the face maps of graphs -/

section SigmaOrder

private theorem sec4g_sigma_prefix_le {m : ℕ} {n : Fin m → ℕ} (i i' : Fin m) (hi : i < i') :
    ∑ k : Fin (i : ℕ), n (Fin.castLE i.isLt.le k) + n i ≤
      ∑ k : Fin (i' : ℕ), n (Fin.castLE i'.isLt.le k) := by
  let f : ℕ → ℕ := fun k ↦ if hk : k < m then n ⟨k, hk⟩ else 0
  have hf : ∀ i : Fin m, ∑ k : Fin (i : ℕ), n (Fin.castLE i.isLt.le k) =
      ∑ k ∈ Finset.range i, f k := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) < m := lt_trans k.isLt i.isLt
    simp only [f, hk, ↓reduceDIte]
    rfl
  have hfi : n i = f i := by simp only [f, i.isLt, ↓reduceDIte]
  rw [hf, hf, hfi, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hi))

private theorem sec4g_sigma_lt {m : ℕ} {n : Fin m → ℕ} (a b : (i : Fin m) × Fin (n i))
    (hab : a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2)) :
    finSigmaFinEquiv a < finSigmaFinEquiv b := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  rcases hab with h | ⟨h, h'⟩
  · have h1 := sec4g_sigma_prefix_le (n := n) i i' h
    have h2 := j.isLt
    simp only
    omega
  · simp only at h h' ⊢
    subst h
    omega

private theorem sec4g_sigma_lt_iff {m : ℕ} {n : Fin m → ℕ} (a b : (i : Fin m) × Fin (n i)) :
    finSigmaFinEquiv a < finSigmaFinEquiv b ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 : ℕ) < b.2) := by
  refine ⟨fun h ↦ ?_, sec4g_sigma_lt a b⟩
  by_contra hcon
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact hcon (Or.inl h1)
  · rcases lt_trichotomy (a.2 : ℕ) b.2 with h2 | h2 | h2
    · exact hcon (Or.inr ⟨h1, h2⟩)
    · have hab : a = b := by
        obtain ⟨i, j⟩ := a
        obtain ⟨i', j'⟩ := b
        simp only at h1 h2
        subst h1
        exact congrArg _ (Fin.ext h2)
      rw [hab] at h
      exact lt_irrefl _ h
    · exact lt_asymm h (sec4g_sigma_lt b a (Or.inr ⟨h1.symm, h2⟩))
  · exact lt_asymm h (sec4g_sigma_lt b a (Or.inl h1))

end SigmaOrder

section Faces

variable (Ch : Choices)

/-- Paper: Complete Definition A.4.2.3, p. 513. A face retains the chosen presentations: the block at
position `k` of `τ` has as many variables as the block at `ι(k)` of `σ`. -/
theorem posVars_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ))
    (k : Fin (τ.len + 1)) :
    posVars Ch τ (specialNonempty_face ι hσ) k = posVars Ch σ hσ ((ι : Face τ σ).pos k) := by
  have key : ∀ (R R' : AffObj) (e : R = R') (hR : Nontrivial R.ring) (hR' : Nontrivial R'.ring),
      (Ch.pres R hR).vars = (Ch.pres R' hR').vars := by
    rintro R _ rfl _ _
    rfl
  exact key _ _ (face_obj ι k) _ _

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.5). The map of graphs `ι_* : P_τ → P_σ` for a
face retaining `i₀ < ⋯ < i_a` is the inclusion of the indicated polynomial factors: on
variables, the block at position `k` of `τ` goes identically to the block at `i_k` of `σ`.
It is order preserving since the blocks are ordered by position. -/
theorem exists_faceVars {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! κ : Fin (vars Ch τ (specialNonempty_face ι hσ)) ↪o Fin (vars Ch σ hσ),
      ∀ k j, κ (block Ch τ _ k j) =
        block Ch σ hσ ((ι : Face τ σ).pos k) (Fin.cast (posVars_face Ch ι hσ k) j) := by
  have hτ := specialNonempty_face ι hσ
  let g : ((k : Fin (τ.len + 1)) × Fin (posVars Ch τ hτ k)) →
      ((i : Fin (σ.len + 1)) × Fin (posVars Ch σ hσ i)) :=
    fun s ↦ ⟨(ι : Face τ σ).pos s.1, Fin.cast (posVars_face Ch ι hσ s.1) s.2⟩
  let φ : Fin (vars Ch τ hτ) → Fin (vars Ch σ hσ) :=
    fun x ↦ finSigmaFinEquiv (g (finSigmaFinEquiv.symm x))
  have hmono : StrictMono φ := by
    intro x y hxy
    apply sec4g_sigma_lt
    have hxy' : finSigmaFinEquiv (finSigmaFinEquiv.symm x) <
        finSigmaFinEquiv (finSigmaFinEquiv.symm y) :=
      (Equiv.apply_symm_apply _ x).le.trans_lt
        (hxy.trans_le (Equiv.apply_symm_apply _ y).ge)
    rcases (sec4g_sigma_lt_iff _ _).mp hxy' with h | ⟨h, h'⟩
    · exact Or.inl ((ι : Face τ σ).pos.strictMono h)
    · exact Or.inr ⟨congrArg (fun i ↦ (ι : Face τ σ).pos i) h, h'⟩
  have hspec : ∀ k j, φ (block Ch τ hτ k j) =
      block Ch σ hσ ((ι : Face τ σ).pos k) (Fin.cast (posVars_face Ch ι hσ k) j) := by
    intro k j
    exact congrArg (fun s ↦ finSigmaFinEquiv (g s)) (Equiv.symm_apply_apply finSigmaFinEquiv ⟨k, j⟩)
  refine ⟨OrderEmbedding.ofStrictMono φ hmono, hspec, fun κ' hκ' ↦ ?_⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨⟨k, j⟩, rfl⟩ := (finSigmaFinEquiv (n := fun k ↦ posVars Ch τ hτ k)).surjective x
  exact (hκ' k j).trans (hspec k j).symm

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.5). The face map `ι_*` on variables. -/
def faceVars {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    Fin (vars Ch τ (specialNonempty_face ι hσ)) ↪o Fin (vars Ch σ hσ) :=
  (exists_faceVars Ch ι hσ).exists.choose

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.5). `faceVars` is the inclusion of the indicated
polynomial factors. -/
theorem faceVars_block {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ))
    (k : Fin (τ.len + 1)) (j : Fin (posVars Ch τ (specialNonempty_face ι hσ) k)) :
    faceVars Ch ι hσ (block Ch τ _ k j) =
      block Ch σ hσ ((ι : Face τ σ).pos k) (Fin.cast (posVars_face Ch ι hσ k) j) :=
  (exists_faceVars Ch ι hσ).exists.choose_spec k j

section

private theorem sec4g_face_eps {σ : Str} (hσ : SpecialNonempty (last.obj σ)) (n : ℕ)
    (pos : Fin (n + 1) ↪o Fin (σ.len + 1)) (arr : ComposableArrows AffObj n)
    (eq : arr = pos.monotone.functor ⋙ σ.arr) (hτ : SpecialNonempty (last.obj ⟨n, arr⟩))
    (k : Fin (n + 1)) (hv : posVars Ch ⟨n, arr⟩ hτ k = posVars Ch σ hσ (pos k))
    (j : Fin (posVars Ch ⟨n, arr⟩ hτ k)) :
    toAlg (σ.arr.map (homOfLE (Fin.le_last (pos k))))
        ((posPres Ch σ hσ (pos k)).data.ε (MvPolynomial.X (Fin.cast hv j))) =
      toAlg (last.map (X := (⟨n, arr⟩ : Str)) (Y := σ) (Face.mk pos eq))
        (toAlg (arr.map (homOfLE (Fin.le_last k)))
          ((posPres Ch ⟨n, arr⟩ hτ k).data.ε (MvPolynomial.X j))) := by
  subst eq
  have hcomp : σ.arr.map (homOfLE (Fin.le_last (pos k))) =
      σ.arr.map (pos.monotone.functor.map (homOfLE (Fin.le_last k))) ≫
        σ.arr.map (homOfLE (Fin.le_last (pos (Fin.last n)))) := by
    rw [← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hcomp]
  rfl

end

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.5). `ε_σ ∘ ι_* = f_{i_a b} ∘ ε_τ`. -/
theorem aug_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    (aug Ch σ hσ).comp (MvPolynomial.rename (faceVars Ch ι hσ)) =
      (toAlg (last.map ι)).comp
        (aug Ch τ (specialNonempty_face ι hσ)) := by
  have hτ := specialNonempty_face ι hσ
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  obtain ⟨⟨k, j⟩, rfl⟩ := (finSigmaFinEquiv (n := fun k ↦ posVars Ch τ hτ k)).surjective x
  change aug Ch σ hσ (MvPolynomial.rename (faceVars Ch ι hσ) (MvPolynomial.X (block Ch τ hτ k j))) =
    toAlg (last.map ι) (aug Ch τ hτ (MvPolynomial.X (block Ch τ hτ k j)))
  rw [MvPolynomial.rename_X, faceVars_block, sec4g_aug_X_block, sec4g_aug_X_block]
  exact sec4g_face_eps Ch hσ τ.len (ι : Face τ σ).pos τ.arr (ι : Face τ σ).eq hτ k
    (posVars_face Ch ι hσ k) j

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.5). `ι_*(I_τ) ⊆ I_σ` over `S`. -/
theorem ideal_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    ideal Ch τ (specialNonempty_face ι hσ) ≤
      (ideal Ch σ hσ).comap (MvPolynomial.rename (faceVars Ch ι hσ) : P[_] →ₐ[S] P[_]) := by
  intro x hx
  have hx' : aug Ch τ (specialNonempty_face ι hσ) x = 0 := hx
  have key := AlgHom.congr_fun (aug_face Ch ι hσ) x
  change aug Ch σ hσ (MvPolynomial.rename (faceVars Ch ι hσ) x) = 0
  refine key.trans ?_
  change toAlg (last.map ι) (aug Ch τ (specialNonempty_face ι hσ) x) = 0
  rw [hx', map_zero]

variable (p : Nat.Primes)

/-- Paper: Complete Definition A.4.2.3, p. 513, display (A.4.2.5). `ι_*(I_τ) ⊆ I_σ` after extension of scalars
to `S_(p)`, the form used for the primewise envelopes of Definition 4.1.4. -/
theorem idealAt_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    idealAt Ch p τ (specialNonempty_face ι hσ) ≤
      (idealAt Ch p σ hσ).comap
        (MvPolynomial.rename (faceVars Ch ι hσ) :
          MvPolynomial (Fin _) (Sp p) →ₐ[Sp p] MvPolynomial (Fin _) (Sp p)) := by
  have hτ := specialNonempty_face ι hσ
  have key : (augAt Ch p σ hσ).comp (MvPolynomial.rename (faceVars Ch ι hσ)) =
      (Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) (toAlg (last.map ι))).comp
        (augAt Ch p τ hτ) := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    change augAt Ch p σ hσ (MvPolynomial.rename (faceVars Ch ι hσ) (MvPolynomial.X x)) =
      Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) (toAlg (last.map ι))
        (augAt Ch p τ hτ (MvPolynomial.X x))
    rw [MvPolynomial.rename_X]
    refine (MvPolynomial.aeval_X _ _).trans ?_
    have h2 : augAt Ch p τ hτ (MvPolynomial.X x) =
        (1 : Sp p) ⊗ₜ[S] aug Ch τ hτ (MvPolynomial.X x) := MvPolynomial.aeval_X _ _
    have h3 : aug Ch σ hσ (MvPolynomial.X (faceVars Ch ι hσ x)) =
        toAlg (last.map ι) (aug Ch τ hτ (MvPolynomial.X x)) :=
      (congrArg (aug Ch σ hσ) (MvPolynomial.rename_X _ _).symm).trans
        (AlgHom.congr_fun (aug_face Ch ι hσ) (MvPolynomial.X x))
    rw [h2, Algebra.TensorProduct.map_tmul]
    exact congrArg (fun r ↦ (1 : Sp p) ⊗ₜ[S] r) h3
  intro x hx
  have hx' : augAt Ch p τ hτ x = 0 := hx
  change augAt Ch p σ hσ (MvPolynomial.rename (faceVars Ch ι hσ) x) = 0
  refine (AlgHom.congr_fun key x).trans ?_
  change Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p)) (toAlg (last.map ι))
    (augAt Ch p τ hτ x) = 0
  rw [hx', map_zero]

/-- Paper: Complete Definition A.4.2.3, p. 513. The factor inclusions compose strictly. -/
theorem faceVars_comp {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceVars Ch (ι ≫ κ) hσ =
      (faceVars Ch ι (specialNonempty_face κ hσ)).trans (faceVars Ch κ hσ) := by
  refine (exists_faceVars Ch (ι ≫ κ) hσ).unique
    (fun k j ↦ faceVars_block Ch (ι ≫ κ) hσ k j) (fun k j ↦ ?_)
  change faceVars Ch κ hσ (faceVars Ch ι (specialNonempty_face κ hσ) (block Ch ρ _ k j)) = _
  rw [faceVars_block, faceVars_block]
  rfl

/-- Paper: Complete Definition A.4.2.3, p. 513. The identity face includes `P_σ` identically. -/
theorem faceVars_id (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    faceVars Ch (𝟙 σ) hσ = RelEmbedding.refl (· ≤ ·) :=
  (exists_faceVars Ch (𝟙 σ) hσ).unique
    (fun k j ↦ faceVars_block Ch (𝟙 σ) hσ k j) (fun _ _ ↦ rfl)

section FaceHPrecHelpers

private theorem sec4g_envelopeHPrecMap_val (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) (a : ℕ) (y : envelopeAlg p I)
    (hy : x.val a = Ideal.Quotient.mk _ y) :
    (envelopeHPrecMap p I ι I' hI m x).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι I' hI y) := by
  change Ideal.quotientMap _ _ _ (x.val a) = _
  rw [hy]
  rfl

private theorem sec4g_envelopeHPrecMap_comp (p : Nat.Primes) {e e' e'' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (κ : Fin e' ↪ Fin e'') (I'' : Ideal (MvPolynomial (Fin e'') (Sp p)))
    (hI' : I' ≤ I''.comap (MvPolynomial.rename κ :
      MvPolynomial (Fin e') (Sp p) →ₐ[Sp p] MvPolynomial (Fin e'') (Sp p)))
    (hII : I ≤ I''.comap (MvPolynomial.rename (ι.trans κ) :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e'') (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I (ι.trans κ) I'' hII m x =
      envelopeHPrecMap p I' κ I'' hI' m (envelopeHPrecMap p I ι I' hI m x) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec4g_envelopeHPrecMap_val p I _ I'' hII m x a y hy.symm,
    sec4g_envelopeHPrecMap_val p I' κ I'' hI' m _ a _
      (sec4g_envelopeHPrecMap_val p I ι I' hI m x a y hy.symm),
    envelopeAlgMap_comp p I ι I' hI κ I'' hI' hII]
  rfl

private theorem sec4g_envelopeAlgMap_refl (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e) (hι : ∀ i, ι i = i)
    (hI : I ≤ I.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e) (Sp p)))
    (y : envelopeAlg p I) : envelopeAlgMap p I ι I hI y = y := by
  have hloc : locRename p ι = RingHom.id _ := by
    apply IsLocalization.ringHom_ext ((toricAmbient p e).denoms p)
    refine RingHom.ext fun x ↦ ?_
    have hren : MvPolynomial.rename ι x = x := by
      have hfun : (ι : Fin e → Fin e) = id := funext hι
      rw [hfun, MvPolynomial.rename_id_apply]
    have hmap : locRename p ι (algebraMap (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p)) x) =
        algebraMap (MvPolynomial (Fin e) (Sp p)) (Localization ((toricAmbient p e).denoms p))
          (MvPolynomial.rename ι x) :=
      IsLocalization.map_eq (denoms_le_comap_rename p ι) x
    exact hmap.trans (congrArg _ hren)
  exact Subtype.ext (RingHom.congr_fun hloc y.val)

private theorem sec4g_envelopeHPrecMap_refl (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪ Fin e) (hι : ∀ i, ι i = i)
    (hI : I ≤ I.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e) (Sp p)))
    (m : ℕ) (x : envelopeHPrec p I m) : envelopeHPrecMap p I ι I hI m x = x := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  rw [sec4g_envelopeHPrecMap_val p I ι I hI m x a y hy.symm,
    sec4g_envelopeAlgMap_refl p I ι hι hI y, hy]

private theorem sec4g_hPrec_hom_ext (p : Nat.Primes) {e e' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (m : ℕ) (F G : hPrecComplex p I m ⟶ hPrecComplex p I' m)
    (hFG : ∀ r x K, F.f r x K = G.f r x K) : F = G := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ?_
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun K ↦ hFG r x K)

private theorem sec4g_faceHPrec_comp (p : Nat.Primes) {e e' e'' : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (ι : Fin e ↪o Fin e')
    (I' : Ideal (MvPolynomial (Fin e') (Sp p)))
    (hI : I ≤ I'.comap (MvPolynomial.rename ι :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e') (Sp p)))
    (κ : Fin e' ↪o Fin e'') (I'' : Ideal (MvPolynomial (Fin e'') (Sp p)))
    (hI' : I' ≤ I''.comap (MvPolynomial.rename κ :
      MvPolynomial (Fin e') (Sp p) →ₐ[Sp p] MvPolynomial (Fin e'') (Sp p)))
    (μ : Fin e ↪o Fin e'') (hμ : μ = ι.trans κ)
    (hII : I ≤ I''.comap (MvPolynomial.rename μ :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e'') (Sp p)))
    (m : ℕ) :
    faceHPrec p I μ I'' m hII = faceHPrec p I ι I' m hI ≫ faceHPrec p I' κ I'' m hI' := by
  subst hμ
  refine sec4g_hPrec_hom_ext p I I'' m _ _ fun r x K ↦ ?_
  change _ = (faceHPrec p I' κ I'' m hI').f r ((faceHPrec p I ι I' m hI).f r x) K
  have hinj : ∀ (J' : Fin r ↪o Fin e') (J : Fin r ↪o Fin e),
      J'.trans κ = J.trans (ι.trans κ) → J' = J.trans ι := by
    intro J' J hJ
    refine DFunLike.ext _ _ fun a ↦ κ.injective ?_
    exact DFunLike.congr_fun hJ a
  by_cases hK : ∃ J' : Fin r ↪o Fin e', K = J'.trans κ
  · obtain ⟨J', rfl⟩ := hK
    rw [(faceHPrec_spec p I' κ I'' m hI').1]
    by_cases hJ : ∃ J : Fin r ↪o Fin e, J' = J.trans ι
    · obtain ⟨J, rfl⟩ := hJ
      rw [(faceHPrec_spec p I ι I' m hI).1]
      refine ((faceHPrec_spec p I (ι.trans κ) I'' m hII).1 r x J).trans ?_
      exact sec4g_envelopeHPrecMap_comp p I ι.toEmbedding I' hI κ.toEmbedding I'' hI' hII m (x J)
    · rw [(faceHPrec_spec p I ι I' m hI).2 r x J' (fun J hJ' ↦ hJ ⟨J, hJ'⟩), map_zero]
      exact (faceHPrec_spec p I (ι.trans κ) I'' m hII).2 r x _
        (fun J hJ' ↦ hJ ⟨J, hinj J' J hJ'⟩)
  · rw [(faceHPrec_spec p I' κ I'' m hI').2 r _ K (fun J' hJ' ↦ hK ⟨J', hJ'⟩)]
    exact (faceHPrec_spec p I (ι.trans κ) I'' m hII).2 r x K
      (fun J hJ' ↦ hK ⟨J.trans ι, hJ'⟩)

private theorem sec4g_faceHPrec_id (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (μ : Fin e ↪o Fin e)
    (hμ : μ = RelEmbedding.refl (· ≤ ·))
    (hII : I ≤ I.comap (MvPolynomial.rename μ :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e) (Sp p)))
    (m : ℕ) : faceHPrec p I μ I m hII = 𝟙 _ := by
  subst hμ
  refine sec4g_hPrec_hom_ext p I I m _ _ fun r x K ↦ ?_
  refine ((faceHPrec_spec p I (RelEmbedding.refl (· ≤ ·)) I m hII).1 r x K).trans ?_
  exact sec4g_envelopeHPrecMap_refl p I _ (fun _ ↦ rfl) hII m (x K)

end FaceHPrecHelpers

/-- Paper: Complete Definition A.4.2.3 and Lemma A.4.1.9, pp. 509, 513 and 45. The strict map
`E_{p,m}(τ) = J_{p,m}(P_τ, I_τ) → J_{p,m}(P_σ, I_σ) = E_{p,m}(σ)` induced by a face, including
for a face whose last object is earlier than the last object of `σ`. -/
@[expose] def faceHPrecStr (m : ℕ) {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    hPrecComplex p (idealAt Ch p τ (specialNonempty_face ι hσ)) m ⟶
      hPrecComplex p (idealAt Ch p σ hσ) m :=
  faceHPrec p _ (faceVars Ch ι hσ) _ m (idealAt_face Ch p ι hσ)

/-- Paper: Complete Definition A.4.2.3, p. 513. The induced maps of primewise complexes compose strictly. -/
theorem faceHPrecStr_comp (m : ℕ) {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p m (ι ≫ κ) hσ =
      faceHPrecStr Ch p m ι (specialNonempty_face κ hσ) ≫ faceHPrecStr Ch p m κ hσ :=
  sec4g_faceHPrec_comp p _ (faceVars Ch ι (specialNonempty_face κ hσ)) _
    (idealAt_face Ch p ι (specialNonempty_face κ hσ)) (faceVars Ch κ hσ) _
    (idealAt_face Ch p κ hσ) (faceVars Ch (ι ≫ κ) hσ) (faceVars_comp Ch ι κ hσ)
    (idealAt_face Ch p (ι ≫ κ) hσ) m

/-- Paper: Complete Definition A.4.2.3, p. 513. The identity face induces the identity. -/
theorem faceHPrecStr_id (m : ℕ) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p m (𝟙 σ) hσ = 𝟙 _ :=
  sec4g_faceHPrec_id p _ (faceVars Ch (𝟙 σ) hσ) (faceVars_id Ch σ hσ)
    (idealAt_face Ch p (𝟙 σ) hσ) m

section

private theorem sec4g_vars_pos {n : ℕ} (ε : P[n] →ₐ[S] P[1]) (hε : Function.Surjective ε) :
    0 < n := by
  by_contra h0
  obtain rfl : n = 0 := by omega
  obtain ⟨a, ha⟩ := hε (MvPolynomial.X 0)
  rw [MvPolynomial.eq_C_of_isEmpty a] at ha
  have hC : ε (MvPolynomial.C (a.coeff 0)) = MvPolynomial.C (a.coeff 0) := ε.commutes _
  rw [hC] at ha
  have hdeg := congrArg MvPolynomial.totalDegree ha
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at hdeg
  exact zero_ne_one hdeg

private theorem sec4g_line_special : Nontrivial (P[1] ⧸ hIdeal P[1]) := by
  rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one]
  intro h1
  let φ : P[1] →+* ℤ :=
    MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (RingHom.id ℤ) 1) (fun _ ↦ 0)
  have hφ : hIdeal P[1] ≤ RingHom.ker φ := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp [φ, Masullo.ADII.h, MvPolynomial.algebraMap_eq]
  have h0 := hφ h1
  rw [RingHom.mem_ker, map_one] at h0
  exact one_ne_zero h0

private theorem sec4g_nontrivial_Sp (p : Nat.Primes) : Nontrivial (Sp p) := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  exact not_isUnit_p_Sp p (isUnit_of_subsingleton _)

end

/-- Paper: Complete Definition A.4.2.3, p. 513. Non-vacuity: for the edge `(1 : S[x] → S[x])` of the
polynomial line, which has nonzero special fiber, the graph ideal is proper and nonzero and the
graph has variables in both blocks. -/
theorem graph_witness : ∃ (R : AffObj) (hR : SpecialNonempty (last.obj (ofHom (𝟙 R)))),
    idealAt Ch p (ofHom (𝟙 R)) hR ≠ ⊥ ∧ idealAt Ch p (ofHom (𝟙 R)) hR ≠ ⊤ ∧
      0 < posVars Ch (ofHom (𝟙 R)) hR 0 := by
  have hSp := sec4g_nontrivial_Sp p
  let R : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨Graph.identityChart 1⟩⟩⟩
  have hR : SpecialNonempty (last.obj (ofHom (𝟙 R))) := sec4g_line_special
  have hpos : 0 < posVars Ch (ofHom (𝟙 R)) hR 0 :=
    sec4g_vars_pos (posPres Ch (ofHom (𝟙 R)) hR 0).data.ε (posPres Ch (ofHom (𝟙 R)) hR 0).data.onto
  refine ⟨R, hR, ?_, ?_, hpos⟩
  · let j0 : Fin (posVars Ch (ofHom (𝟙 R)) hR 0) := ⟨0, hpos⟩
    let j1 : Fin (posVars Ch (ofHom (𝟙 R)) hR 1) := ⟨0, hpos⟩
    have e0 : augAt Ch p (ofHom (𝟙 R)) hR (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 0 j0)) =
        (1 : Sp p) ⊗ₜ[S] aug Ch (ofHom (𝟙 R)) hR
          (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 0 j0)) := MvPolynomial.aeval_X _ _
    have e1 : augAt Ch p (ofHom (𝟙 R)) hR (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 1 j1)) =
        (1 : Sp p) ⊗ₜ[S] aug Ch (ofHom (𝟙 R)) hR
          (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 1 j1)) := MvPolynomial.aeval_X _ _
    have haug : aug Ch (ofHom (𝟙 R)) hR (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 0 j0)) =
        aug Ch (ofHom (𝟙 R)) hR (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 1 j1)) := by
      rw [sec4g_aug_X_block, sec4g_aug_X_block]
      rfl
    have hmem : (MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 0 j0) -
        MvPolynomial.X (block Ch (ofHom (𝟙 R)) hR 1 j1) :
          MvPolynomial (Fin (vars Ch (ofHom (𝟙 R)) hR)) (Sp p)) ∈
        idealAt Ch p (ofHom (𝟙 R)) hR := by
      change augAt Ch p (ofHom (𝟙 R)) hR (_ - _) = 0
      rw [map_sub, e0, e1, haug, sub_self]
    intro hbot
    rw [hbot, Ideal.mem_bot, sub_eq_zero] at hmem
    have hblock := finSigmaFinEquiv.injective (MvPolynomial.X_injective hmem)
    have h01 := congrArg (fun s ↦ (s.1 : ℕ)) hblock
    exact Nat.zero_ne_one h01
  · intro htop
    let ψ : Sp p ⊗[S] P[1] →ₐ[Sp p] Sp p :=
      (Algebra.TensorProduct.rid S (Sp p) (Sp p)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p))
          (MvPolynomial.aeval (fun _ ↦ (0 : S))))
    have h1 : (1 : MvPolynomial (Fin (vars Ch (ofHom (𝟙 R)) hR)) (Sp p)) ∈
        idealAt Ch p (ofHom (𝟙 R)) hR := htop ▸ Submodule.mem_top
    have h1' : augAt Ch p (ofHom (𝟙 R)) hR 1 = 0 := h1
    rw [map_one] at h1'
    have h2 : ψ 1 = ψ 0 := congrArg ψ h1'
    rw [map_one, map_zero] at h2
    exact one_ne_zero h2

end Faces

/-! ### Lemma 4.1.9 for strings -/

section

private theorem sec4g_augAt_toSp (Ch : Choices) (p : Nat.Primes) (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) (a : P[vars Ch σ hσ]) :
    augAt Ch p σ hσ (toSp p _ a) = (1 : Sp p) ⊗ₜ[S] aug Ch σ hσ a := by
  have key : ((augAt Ch p σ hσ).restrictScalars S).comp (toSp p (vars Ch σ hσ)) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p)
        (B := (last.obj σ).ring)).comp (aug Ch σ hσ) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    change augAt Ch p σ hσ (MvPolynomial.map (algebraMap S (Sp p)) (MvPolynomial.X j)) =
      (1 : Sp p) ⊗ₜ[S] aug Ch σ hσ (MvPolynomial.X j)
    rw [MvPolynomial.map_X]
    exact MvPolynomial.aeval_X _ _
  exact congrArg (fun F ↦ F a) key

end

section LastVertex

variable (Ch : Choices) (p : Nat.Primes)

/-- Paper: Complete Lemma A.4.1.10, p. 509, for a string (Definition 4.2.3, p. 45). The kernel of the
presentation at the last position lands in the graph ideal along its block. -/
theorem lastBlock_mem (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (b : P[posVars Ch σ hσ (Fin.last σ.len)])
    (hb : b ∈ RingHom.ker (posPres Ch σ hσ (Fin.last σ.len)).data.ε.toRingHom) :
    MvPolynomial.rename (blockEmb Ch σ hσ (Fin.last σ.len)) (toSp p _ b) ∈ idealAt Ch p σ hσ := by
  have hb' : (posPres Ch σ hσ (Fin.last σ.len)).data.ε b = 0 := hb
  have hfun : (blockEmb Ch σ hσ (Fin.last σ.len) : Fin _ → Fin _) =
      block Ch σ hσ (Fin.last σ.len) := funext (blockEmb_apply Ch σ hσ _)
  have hren : MvPolynomial.rename (blockEmb Ch σ hσ (Fin.last σ.len)) (toSp p _ b) =
      toSp p _ (MvPolynomial.rename (block Ch σ hσ (Fin.last σ.len)) b) := by
    rw [hfun]
    exact (MvPolynomial.map_rename _ _ _).symm
  change augAt Ch p σ hσ
    (MvPolynomial.rename (blockEmb Ch σ hσ (Fin.last σ.len)) (toSp p _ b)) = 0
  rw [hren, sec4g_augAt_toSp, sec4g_aug_rename_block, hb', map_zero]
  exact TensorProduct.tmul_zero _ _

/-- Paper: Complete Lemma A.4.1.10, p. 509, for a string ending at `R = t(σ)`. The section
`j_{R,p,m} : L → J_{p,m}(P_σ, I_σ)` determined by the chosen étale coordinates at the last
object, through the block of the last position, is a quasi-isomorphism after
`(p, h)`-completion, for every `m`.
Forward proof: the printed Lemma 4.1.9 covers the graph of any string; it is stated here
because strings are only defined in Definition 4.2.2. -/
theorem quasiIso_jHPrec_string (m : ℕ) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    IsIso ((overApMod p m).map
      (jHPrec p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
        (idealAt Ch p σ hσ) m (lastBlock_mem Ch p σ hσ))) := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509, display (A.4.1.14), for a string ending at `R = t(σ)`. The completed
section `j_{R,p} : L → J_p(P_σ, I_σ)` determined by the chosen étale coordinates at the last
object, through the block of the last position, induces a quasi-isomorphism `L_p → J_p(P_σ, I_σ)`
after `(p, h)`-completion.
Forward proof: as for `quasiIso_jHPrec_string`. -/
theorem quasiIso_jComplete_string (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    IsIso ((overAp p).map
      (jComplete p (posPres Ch σ hσ (Fin.last σ.len)) (blockEmb Ch σ hσ (Fin.last σ.len))
        (idealAt Ch p σ hσ) (lastBlock_mem Ch p σ hσ))) := by
  sorry

/-- Paper: Complete Lemma A.4.1.10, p. 509, for strings. Every face inclusion inducing the identity on the
last algebra acts by a quasi-isomorphism on the primewise complexes `J_{p,m}`.
Forward proof: as for `quasiIso_jHPrec_string`. -/
theorem quasiIso_faceHPrecStr_of_last (m : ℕ) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) (e : last.obj τ = last.obj σ)
    (he : last.map ι = eqToHom e) :
    IsIso ((overApMod p m).map (faceHPrecStr Ch p m ι hσ)) := by
  sorry

end LastVertex

/-! ### Lemma 4.2.4: strings with empty special fiber -/

section EmptyFibre

variable (p : Nat.Primes)

/-- Paper: Complete Lemma A.4.2.4, p. 513. An algebra map out of an algebra with empty special fiber has
target with empty special fiber, since it preserves `1 = hz`. Hence every face map out of a
string with empty last special fiber lands in such a string, and the zero assigned to these
strings is compatible with all face inclusions. -/
theorem not_specialNonempty_last {τ σ : Str} (ι : τ ⟶ σ)
    (hτ : ¬ SpecialNonempty (last.obj τ)) : ¬ SpecialNonempty (last.obj σ) :=
  fun hσ ↦ hτ (specialNonempty_face ι hσ)

section EmptyFibreHelpers

private theorem sec4g_h_dvd_qInt_sub (p : Nat.Primes) : h ∣ qInt p.val - (p.val : S) := by
  rw [ADII.qInt_eq_sum]
  have hp : (p.val : S) = ∑ _i ∈ Finset.range p.val, (1 : S) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hp, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have hi := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at hi

private theorem sec4g_mul_fraction (p : Nat.Primes) {e : ℕ} (x : MvPolynomial (Fin e) (Sp p)) :
    algebraMap _ (Localization ((toricAmbient p e).denoms p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val)) *
        (toricAmbient p e).fraction p x =
      algebraMap _ (Localization ((toricAmbient p e).denoms p))
        ((toricAmbient p e).lambda.adams p.val x) := by
  let d : (toricAmbient p e).denoms p := ⟨algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap _ (Localization ((toricAmbient p e).denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply _ d)).trans (IsLocalization.mk'_spec' _ _ d)

/-- If `1 − h z` lies in `I`, then `d = [p]_q` is a unit of the envelope `E^alg(P, I)`. -/
private theorem sec4g_qInt_mul_eq_one (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (z : MvPolynomial (Fin e) (Sp p))
    (hz : 1 - algebraMap S (MvPolynomial (Fin e) (Sp p)) h * z ∈ I) :
    ∃ u : envelopeAlg p I, algebraMap S (envelopeAlg p I) (qInt p.val) * u = 1 := by
  have hprime : Fact p.val.Prime := ⟨p.property⟩
  let := (toricAmbient p e).deltaRing p
  let fr : envelopeAlg p I :=
    ⟨(toricAmbient p e).fraction p (1 - algebraMap S (MvPolynomial (Fin e) (Sp p)) h * z),
      Algebra.subset_adjoin ⟨_, hz, 0, rfl⟩⟩
  let w : envelopeAlg p I := algebraMap (MvPolynomial (Fin e) (Sp p)) _
    (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * TauCeti.DeltaRing.frobenius p.val _ z)
  have hφh : TauCeti.DeltaRing.frobenius p.val (MvPolynomial (Fin e) (Sp p))
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) h) =
      algebraMap S (MvPolynomial (Fin e) (Sp p)) h *
        algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val) := by
    have hX := toricFrobenius_q p e
    have hq : h * qInt p.val = (Polynomial.X : S) ^ p.val - 1 := by
      rw [h_mul_qInt, Masullo.ADII.h, add_sub_cancel]
    have hh : (h : S) = Polynomial.X - 1 := rfl
    rw [← map_mul, hq, hh]
    simp only [map_sub, map_one, map_pow]
    rw [hX]
  have hfr := sec4g_mul_fraction p (1 - algebraMap S (MvPolynomial (Fin e) (Sp p)) h * z)
  rw [← ADII.Ambient.frobenius_deltaRing] at hfr
  simp only [map_sub, map_one, map_mul, hφh] at hfr
  refine ⟨fr + w, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one,
    Subalgebra.coe_algebraMap, fr, w, map_mul,
    IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p))
      (Localization ((toricAmbient p e).denoms p))]
  linear_combination hfr

private theorem sec4g_rectIdeal_eq_top (p : Nat.Primes) (A : Type*) [CommRing A] [Algebra S A]
    (u : A) (hu : algebraMap S A (qInt p.val) * u = 1) (a m : ℕ) : rectIdeal p A a m = ⊤ := by
  obtain ⟨c, hc⟩ := sec4g_h_dvd_qInt_sub p
  have hd : algebraMap S A (qInt p.val) =
      (p.val : A) + algebraMap S A h * algebraMap S A c := by
    have hc' := congrArg (algebraMap S A) hc
    rw [map_sub, map_natCast, map_mul] at hc'
    linear_combination hc'
  have hcop : IsCoprime (p.val : A) (algebraMap S A h) :=
    ⟨u, u * algebraMap S A c, by rw [hd] at hu; linear_combination hu⟩
  obtain ⟨s, t, hst⟩ := hcop.pow (m := a) (n := m)
  rw [rectIdeal, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
  exact ⟨s, t, hst⟩

private theorem sec4g_aeval_toSp (p : Nat.Primes) {R : Type} [CommRing R] [Algebra S R] {e : ℕ}
    (ε : P[e] →ₐ[S] R) (a : P[e]) :
    (MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j) :
        MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R) (toSp p e a) =
      (1 : Sp p) ⊗ₜ[S] ε a := by
  have key : ((MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j) :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R).restrictScalars S).comp (toSp p e) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R)).comp ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply]
  exact congrArg (fun F ↦ F a) key

end EmptyFibreHelpers

/-- Paper: Complete Lemma A.4.2.4, p. 513. For an algebra `R` with `R/hR = 0` and any polynomial
presentation `ε : S[x] ↠ R` (for instance the graph of a string ending at `R`, upon choosing
presentations), the primewise complex `J_{p,m}` of the base-changed kernel vanishes at every
finite precision: `d = [p]_q` becomes invertible in the envelope and lies in `(p, h)`. -/
theorem isZero_hPrecComplex_of_special_eq_zero {R : Type} [CommRing R] [Algebra S R]
    (hR : Subsingleton (R ⧸ hIdeal R)) {e : ℕ} (ε : P[e] →ₐ[S] R) (hε : Function.Surjective ε)
    (m : ℕ) :
    Limits.IsZero (hPrecComplex p
      (RingHom.ker (MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j) :
        MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R).toRingHom) m) := by
  have h1 : (1 : R) ∈ hIdeal R := by
    rw [Ideal.Quotient.subsingleton_iff.mp hR]
    exact Submodule.mem_top
  rw [hIdeal, Ideal.mem_span_singleton'] at h1
  obtain ⟨r, hr⟩ := h1
  obtain ⟨z, rfl⟩ := hε r
  have hz : 1 - algebraMap S (MvPolynomial (Fin e) (Sp p)) h * toSp p e z ∈
      RingHom.ker (MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j) :
        MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R).toRingHom := by
    have hx : (1 : MvPolynomial (Fin e) (Sp p)) -
        algebraMap S (MvPolynomial (Fin e) (Sp p)) h * toSp p e z =
        toSp p e (1 - algebraMap S P[e] h * z) := by
      rw [map_sub, map_one, map_mul, AlgHom.commutes]
    rw [RingHom.mem_ker, hx]
    refine (sec4g_aeval_toSp p ε _).trans ?_
    rw [map_sub, map_one, map_mul, AlgHom.commutes, mul_comm, hr, sub_self,
      TensorProduct.tmul_zero]
  obtain ⟨u, hu⟩ := sec4g_qInt_mul_eq_one p _ (toSp p e z) hz
  have hsub : Subsingleton (envelopeHPrec p
      (RingHom.ker (MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j) :
        MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R).toRingHom) m) := by
    refine ⟨fun x y ↦ Subtype.ext (funext fun a ↦ ?_)⟩
    have hq := Ideal.Quotient.subsingleton_iff.mpr (sec4g_rectIdeal_eq_top p _ u hu a m)
    exact Subsingleton.elim _ _
  rw [Limits.IsZero.iff_id_eq_zero]
  refine sec4g_hPrec_hom_ext p _ _ m _ _ fun r x K ↦ ?_
  exact @Subsingleton.elim _ hsub _ _

/-- Paper: Complete Lemma A.4.2.4, p. 513. Non-vacuity: `S[x]/(1 − h x)` is a nonzero `S`-algebra with
empty special fiber, so the lemma applies beyond the zero ring. -/
theorem emptyFibre_witness :
    Nontrivial (P[1] ⧸ Ideal.span {1 - MvPolynomial.C h * MvPolynomial.X 0}) ∧
      Subsingleton ((P[1] ⧸ Ideal.span {1 - MvPolynomial.C h * MvPolynomial.X 0}) ⧸
        hIdeal (P[1] ⧸ Ideal.span {1 - MvPolynomial.C h * MvPolynomial.X 0})) := by
  have hmem : (1 : P[1]) ∉ Ideal.span {(1 : P[1]) - MvPolynomial.C h * MvPolynomial.X 0} := by
    intro h1
    let φ : P[1] →+* ℤ :=
      MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (RingHom.id ℤ) 2) (fun _ ↦ 1)
    have hφ : Ideal.span {(1 : P[1]) - MvPolynomial.C h * MvPolynomial.X 0} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      simp [φ, Masullo.ADII.h]
    have h0 := hφ h1
    rw [RingHom.mem_ker, map_one] at h0
    exact one_ne_zero h0
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr ((Ideal.ne_top_iff_one _).mpr hmem), ?_⟩
  rw [Ideal.Quotient.subsingleton_iff, Ideal.eq_top_iff_one]
  have hC : algebraMap S (P[1] ⧸ Ideal.span {(1 : P[1]) - MvPolynomial.C h * MvPolynomial.X 0}) h =
      Ideal.Quotient.mk _ (MvPolynomial.C h) := rfl
  have h1 : (1 : P[1] ⧸ Ideal.span {(1 : P[1]) - MvPolynomial.C h * MvPolynomial.X 0}) =
      algebraMap S _ h * Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
    rw [hC, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [h1]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

end EmptyFibre

end Masullo.ADI.AffineDiagram
