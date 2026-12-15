module

public import Masullo.PartI.Chapter3.Relative.FramedComplex
public import Masullo.Supplement.HabiroConjectures.EnvelopeCandidates
import Mathlib.RingTheory.Adjoin.Basic

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26, and Complete (I.3.5.4.1), pp. 105–106.
The constant toric presentation in each degree has just one block of base
coordinates. The disjoint sum of labels is enumerated only to use the project's
finite-ordinal toric presentations. The target `E[q]` is `S ⊗[ℤ] E`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}

/-- Paper: Complete §I.3.5.4, p. 105. The image of the common coordinate in `E`. -/
@[expose] def baseValue (E : (smoothAlgebras R).FullSubcategory) (i : Fin d) : E.obj :=
  algebraMap R E.obj (F.x (MvPolynomial.X i))

/-- Paper: Complete (I.3.5.4.1), p. 106. Finite generating subsets over the
framed polynomial base, tested by adjoining the base coordinates as well. -/
@[expose] def generators (E : (smoothAlgebras R).FullSubcategory) : Set (Finset E.obj) :=
  {V | Algebra.adjoin ℤ (Set.range (baseValue F E) ∪ (V : Set E.obj)) = ⊤}

/-- Paper: Complete (I.3.5.4.1), p. 106. The indexing condition is precisely
generation over `A₀` for the algebra structure determined by the frame. -/
theorem mem_generators_iff (E : (smoothAlgebras R).FullSubcategory) (V : Finset E.obj) :
    letI := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
    V ∈ generators F E ↔ Algebra.adjoin (MvPolynomial (Fin d) ℤ) (V : Set E.obj) = ⊤ := by
  let := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
  rw [← (Subalgebra.restrictScalars_injective ℤ).eq_iff, Subalgebra.restrictScalars_top,
    Algebra.adjoin_eq_adjoin_union ℤ _ _ MvPolynomial.adjoin_range_X, ← Set.range_comp]
  rfl

/-- Paper: Complete §I.3.5.4, p. 105. Smooth over the framed base implies
smooth over ℤ by composition with the étale frame and polynomial structure map. -/
theorem smooth_int (F : ZFrame d R) (E : (smoothAlgebras R).FullSubcategory) : Algebra.Smooth ℤ E.obj := by
  let := F.x.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  have := Algebra.Smooth.comp ℤ (MvPolynomial (Fin d) ℤ) R
  have : Algebra.Smooth R E.obj := E.property
  exact Algebra.Smooth.comp ℤ R E.obj

section

private theorem enlarge {V W : Finset E.obj} (hV : V ∈ generators F E) (h : V ⊆ W) :
    W ∈ generators F E := by
  change Algebra.adjoin ℤ (Set.range (baseValue F E) ∪ (V : Set E.obj)) = ⊤ at hV
  exact top_unique (hV.symm.trans_le (Algebra.adjoin_mono (Set.union_subset_union_right _ h)))

end

/-- Paper: Complete (I.3.5.4.2), p. 106. Smoothness supplies a finite set,
and union gives a common enlargement. -/
theorem generators_filtered (E : (smoothAlgebras R).FullSubcategory) : IsFiltered (generators F E) := by
  classical
  have := smooth_int F E
  obtain ⟨W, hW⟩ := (inferInstance : Algebra.FiniteType ℤ E.obj).out
  refine { nonempty := ⟨⟨W, top_unique (hW.symm.trans_le
      (Algebra.adjoin_mono Set.subset_union_right))⟩⟩
           cocone_objs := ?_, cocone_maps := ?_ }
  · intro V W
    let Z : generators F E :=
      ⟨V.val ∪ W.val, enlarge F V.property Finset.subset_union_left⟩
    exact ⟨Z, homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right, trivial⟩
  · intro V W f g
    exact ⟨W, 𝟙 W, Subsingleton.elim _ _⟩

/-- Paper: Complete (I.3.5.4.2), p. 106. A target set can always be enlarged
to accommodate the images, including repetitions and base elements. -/
theorem exists_target (f : E ⟶ E') (V : generators F E) :
    ∃ W : generators F E', ∀ v ∈ V.val, f.hom.hom v ∈ W.val := by
  classical
  let := generators_filtered F E'
  obtain ⟨W⟩ := IsFiltered.nonempty (C := generators F E')
  refine ⟨⟨W.val ∪ V.val.image f.hom.hom, enlarge F W.property Finset.subset_union_left⟩, ?_⟩
  exact fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem f.hom.hom hv)

/-- Paper: Complete (I.3.5.4.1), p. 106. Enumerate the single base and the
`a+1` copies of the fibre variables, with the base first. -/
@[expose] def indices (V : generators F E) (a : SimplexCategory) :
    (Fin d ⊕ (Fin (a.len + 1) × ↥V.val)) ≃ Fin (d + (a.len + 1) * V.val.card) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) V.val.equivFin).trans
    finProdFinEquiv)).trans finSumFinEquiv

/-- Paper: Complete (I.3.5.4.1), p. 106. The structure map from `A₀[q]`. -/
@[expose] def basePolynomial (V : generators F E) (a : SimplexCategory) :
    P[d] →ₐ[S] P[d + (a.len + 1) * V.val.card] :=
  MvPolynomial.rename (fun i => indices F V a (.inl i))

/-- Paper: Complete (I.3.5.4.1), p. 106. The moving coordinate `Y_{j,v}`. -/
@[expose] def Y (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) : P[d + (a.len + 1) * V.val.card] :=
  MvPolynomial.X (indices F V a (.inr (j, v)))

/-- Paper: Complete (I.3.5.4.1), p. 106. Evaluate base variables via the
frame and every copy of a fibre variable at the same label. -/
@[expose] def evaluation (V : generators F E) (a : SimplexCategory) :
    P[d + (a.len + 1) * V.val.card] →ₐ[S] S ⊗[ℤ] E.obj :=
  MvPolynomial.aeval fun k => (1 : S) ⊗ₜ[ℤ]
    Sum.elim (baseValue F E) (fun p => p.2.val) ((indices F V a).symm k)

/-- Paper: Complete (I.3.5.4.1), p. 106. Each base variable evaluates
through the prescribed map to `R`. -/
theorem evaluation_base (V : generators F E) (a : SimplexCategory) (i : Fin d) :
    evaluation F V a (basePolynomial F V a (MvPolynomial.X i)) =
      (1 : S) ⊗ₜ[ℤ] baseValue F E i := by
  simp only [evaluation, basePolynomial, MvPolynomial.rename_X, MvPolynomial.aeval_X,
    Equiv.symm_apply_apply, Sum.elim_inl]

/-- Paper: Complete (I.3.5.4.1), p. 106. On the whole base algebra,
evaluation is the given lifted frame followed by the structure map to `E[q]`. -/
theorem evaluation_basePolynomial (V : generators F E) (a : SimplexCategory) :
    (evaluation F V a).comp (basePolynomial F V a) =
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (algebraMap R E.obj).toIntAlgHom).comp F.liftMap := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, evaluation_base, AlgHom.comp_apply, ZFrame.liftMap,
    MvPolynomial.aeval_X, Algebra.TensorProduct.map_tmul]
  rfl

/-- Paper: Complete (I.3.5.4.1), p. 106. The image of `Y_{j,v}` is `1 ⊗ v`. -/
theorem evaluation_Y (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) :
    evaluation F V a (Y F V a j v) = (1 : S) ⊗ₜ[ℤ] v.val := by
  simp only [evaluation, Y, MvPolynomial.aeval_X, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Paper: Complete (I.3.5.4.1), p. 106. One copy of the fibre generators
together with the common block already surjects onto `E[q]`. -/
theorem evaluation_surjective (V : generators F E) (a : SimplexCategory) :
    Function.Surjective (evaluation F V a) := by
  let ε := evaluation F V a
  have hr (x : E.obj) : (1 : S) ⊗ₜ[ℤ] x ∈ ε.range := by
    let D := (ε.range.restrictScalars ℤ).comap
      (Algebra.TensorProduct.includeRight : E.obj →ₐ[ℤ] S ⊗[ℤ] E.obj)
    have hle : Algebra.adjoin ℤ (Set.range (baseValue F E) ∪ (V.val : Set E.obj)) ≤ D := by
      apply Algebra.adjoin_le
      rintro y (⟨i, rfl⟩ | hy)
      · exact ⟨_, evaluation_base F V a i⟩
      · exact ⟨_, evaluation_Y F V a 0 ⟨y, hy⟩⟩
    exact hle (eq_top_iff.mp V.property (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℤ E.obj)))
  intro z
  show z ∈ ε.range
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    have hx : p ⊗ₜ[ℤ] x = algebraMap S (S ⊗[ℤ] E.obj) p * (1 ⊗ₜ[ℤ] x) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, Algebra.algebraMap_self_apply]
    exact hx.symm ▸ ε.range.mul_mem (ε.range.algebraMap_mem p) (hr x)
  | add z w hz hw => exact ε.range.add_mem hz hw

section

private theorem exists_toric (V : generators F E) (a : SimplexCategory) :
    ∃ U : ToricPresentation (d + (a.len + 1) * V.val.card) (S ⊗[ℤ] E.obj),
      U.ε = evaluation F V a := by
  have := smooth_int F E
  exact ToricPresentation.exists_of_eval inferInstance _ (evaluation_surjective F V a)

end

/-- Paper: Complete (I.3.5.4.1), p. 106. The toric presentation `P_V(a) ↠ E[q]`
with Adams operations on both sorts of variables. -/
def toric (V : generators F E) (a : SimplexCategory) :
    ToricPresentation (d + (a.len + 1) * V.val.card) (S ⊗[ℤ] E.obj) :=
  (exists_toric F V a).choose

/-- Paper: Complete (I.3.5.4.1), p. 106. The presentation has the specified evaluation. -/
theorem toric_eval (V : generators F E) (a : SimplexCategory) :
    (toric F V a).ε = evaluation F V a :=
  (exists_toric F V a).choose_spec

/-- Paper: Complete (I.3.5.4.1), p. 106. The ideal used by the envelope is
the kernel before specialization at `q = 1`. -/
theorem toric_J (V : generators F E) (a : SimplexCategory) :
    (toric F V a).J = RingHom.ker (evaluation F V a).toRingHom := by
  rw [← toric_eval]
  rfl

/-- Paper: Complete (I.3.5.4.1), p. 106. The presentation as a constant
presentation in the category of labelled substitutions. -/
@[expose] def presentation (V : generators F E) (a : SimplexCategory) : ConstPresentation where
  A := ⟨CommRingCat.of E.obj, smooth_int F E⟩
  e := d + (a.len + 1) * V.val.card
  U := toric F V a
  const k := by
    rw [toric_eval]
    exact ⟨_, MvPolynomial.aeval_X _ _⟩

variable {a b c : SimplexCategory}

/-- Paper: Complete (I.3.5.4.2), p. 106. Simultaneous change of simplex
and labels. The whole right summand stays in the right summand. -/
@[expose] def reindex (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    Fin (d + (a.len + 1) * V.val.card) → Fin (d + (b.len + 1) * W.val.card) :=
  fun k => indices F W b (Sum.map id (Prod.map θ.toOrderHom
    (fun v => ⟨f.hom.hom v.val, hw _ v.property⟩)) ((indices F V a).symm k))

/-- Paper: Complete (I.3.5.4.2), p. 106. A common coordinate is fixed. -/
theorem reindex_base (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d) :
    reindex F f V W hw θ (indices F V a (.inl i)) = indices F W b (.inl i) := by
  rw [reindex, Equiv.symm_apply_apply]
  rfl

/-- Paper: Complete (I.3.5.4.2), p. 106. Even when `f(v)` is a base element
the new variable is indexed by the pair `(θ(j), f(v))`. -/
theorem reindex_Y (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (j : Fin (a.len + 1)) (v : V.val) :
    reindex F f V W hw θ (indices F V a (.inr (j, v))) =
      indices F W b (.inr (θ.toOrderHom j, ⟨f.hom.hom v.val, hw _ v.property⟩)) := by
  rw [reindex, Equiv.symm_apply_apply]
  rfl

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. A base
variable has a unique preimage under substitution, even for noninjective maps. -/
theorem reindex_eq_base_iff (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d)
    (k : Fin (d + (a.len + 1) * V.val.card)) :
    reindex F f V W hw θ k = indices F W b (.inl i) ↔ k = indices F V a (.inl i) := by
  obtain ⟨j | ⟨j, v⟩, rfl⟩ := (indices F V a).surjective k
  · rw [reindex_base, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inl.injEq]
  · rw [reindex_Y, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
    exact iff_of_false (by intro h; cases h) (by intro h; cases h)

/-- Paper: Complete (I.3.5.4.2), p. 106. The substitution as a labelled
map. Its evaluation square commutes over the entire constant lift. -/
@[expose] def substitution (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    LabelledMap (presentation F V a) (presentation F W b) where
  φ := ObjectProperty.homMk (CommRingCat.ofHom f.hom.hom.toRingHom)
  v := reindex F f V W hw θ
  eval_eq k := by
    change Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toRingHom.toIntAlgHom
      ((toric F V a).ε (MvPolynomial.X k)) =
        (toric F W b).ε (MvPolynomial.X (reindex F f V W hw θ k))
    rw [toric_eval, toric_eval]
    obtain ⟨i | ⟨j, v⟩, rfl⟩ := (indices F V a).surjective k
    · rw [reindex_base]
      simp only [evaluation, MvPolynomial.aeval_X, Equiv.symm_apply_apply, Sum.elim_inl,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact congrArg (fun z : E'.obj => (1 : S) ⊗ₜ[ℤ] z) (f.hom.hom.commutes _)
    · rw [reindex_Y]
      simp only [evaluation, MvPolynomial.aeval_X, Equiv.symm_apply_apply, Sum.elim_inr,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl

/-- Paper: Complete (I.3.5.4.1–2), p. 106. Evaluation intertwines
the relabelling on polynomials with the map `E[q] → E'[q]`. -/
theorem evaluation_substitution (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    (evaluation F W b).comp (MvPolynomial.rename (reindex F f V W hw θ)) =
      (Algebra.TensorProduct.map (AlgHom.id S S)
        f.hom.hom.toRingHom.toIntAlgHom).comp (evaluation F V a) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgHom.comp_apply, ← toric_eval, ← toric_eval]
  exact ((substitution F f V W hw θ).eval_eq k).symm

/-- Paper: Complete (I.3.5.4.2), p. 106. The entire `A₀[q]` block is fixed. -/
theorem substitution_base (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (p : P[d]) :
    (substitution F f V W hw θ).toRingHom (basePolynomial F V a p) =
      basePolynomial F W b p := by
  change MvPolynomial.rename (reindex F f V W hw θ) (basePolynomial F V a p) = _
  rw [basePolynomial, basePolynomial, MvPolynomial.rename_rename]
  exact congrArg (fun u => MvPolynomial.rename u p) (funext (reindex_base F f V W hw θ))

/-- Paper: Complete (I.3.5.4.2), p. 106. On polynomials, `Y_{j,v} ↦ Y_{θ(j),f(v)}`. -/
theorem substitution_Y (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (j : Fin (a.len + 1)) (v : V.val) :
    (substitution F f V W hw θ).toRingHom (Y F V a j v) =
      Y F W b (θ.toOrderHom j) ⟨f.hom.hom v.val, hw _ v.property⟩ := by
  change MvPolynomial.rename (reindex F f V W hw θ) (Y F V a j v) = _
  rw [Y, MvPolynomial.rename_X, reindex_Y]
  rfl

/-- Paper: Complete (I.3.5.4.1–2), p. 106. The induced Λ-map carries
the actual equation ideal to the equation ideal. -/
theorem substitution_J (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    ∀ x ∈ (toric F V a).J,
      (substitution F f V W hw θ).toPresentationMap.toRingHom x ∈ (toric F W b).J :=
  (substitution F f V W hw θ).exists_presentationMap.choose_spec.2

/-- Paper: Complete (I.3.5.4.2), p. 106. The identity fixes all labels. -/
theorem substitution_id (V : generators F E) (a : SimplexCategory) :
    substitution F (𝟙 E) V V (fun _ hv => hv) (𝟙 a) =
      LabelledMap.id (presentation F V a) := by
  refine LabelledMap.ext rfl ?_
  funext k
  obtain ⟨i | ⟨j, v⟩, rfl⟩ := (indices F V a).surjective k
  · exact reindex_base F (𝟙 E) V V (fun _ hv => hv) (𝟙 a) i
  · exact reindex_Y F (𝟙 E) V V (fun _ hv => hv) (𝟙 a) j v

/-- Paper: Complete (I.3.5.4.2), p. 106. Simultaneous substitutions compose
strictly on the labelled presentations. -/
theorem substitution_comp (f : E ⟶ E') (g : E' ⟶ E'')
    (V : generators F E) (W : generators F E') (Z : generators F E'')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val)
    (hz : ∀ w ∈ W.val, g.hom.hom w ∈ Z.val) (θ : a ⟶ b) (φ : b ⟶ c) :
    substitution F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv)) (θ ≫ φ) =
      (substitution F g W Z hz φ).comp (substitution F f V W hw θ) := by
  refine LabelledMap.ext rfl ?_
  change reindex F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv)) (θ ≫ φ) =
    reindex F g W Z hz φ ∘ reindex F f V W hw θ
  funext k
  simp only [Function.comp_apply, reindex, Equiv.symm_apply_apply]
  cases (indices F V a).symm k <;> rfl

end Masullo.ADII.Scholze.RelativeNerve
