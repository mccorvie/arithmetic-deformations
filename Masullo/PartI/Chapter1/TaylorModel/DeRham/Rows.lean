module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Classical
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-! Proposition I.1.7.2.1, p. 50. The horizontal contraction with a
distinguished last copy. Coefficients may be any module over the last copy,
in particular the exterior powers of the module of differentials. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Crystalline DividedPowers SimplexCategory ToricPresentation
open scoped TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory

section

variable (A : SmoothZ)

/-- Paper: Proposition I.1.7.2.1, p. 50. The distinguished last copy in V. -/
@[expose] def star (k : ℕ) : A.obj →+* complete (envelope A k).object :=
  (pdSystem (envelope A k).object.dividedPowers).of.comp (vertex A (Fin.last k))

/-- In degree zero the distinguished inclusion identifies A with V⁰. -/
theorem star_zero_bijective : Function.Bijective (star A 0) := by
  let D := (envelope A 0).object
  obtain ⟨p, hp⟩ := exists_collapse A 0
  have hd : (botDPRing A.obj).dividedPowers.IsDPMorphism D.dividedPowers
      (vertex A (Fin.last 0)) := by
    apply IsDPMorphism.on_span _ _ Ideal.span_empty.symm <;> intro <;> simp
  let i : botDPRing A.obj ⟶ D := DPMorphism.mk' hd
  have hip : p ≫ i = 𝟙 D := by
    apply vertex_ext (A := A) (n := 0)
    intro j x
    change vertex A (Fin.last 0) (p (vertex A j x)) = vertex A j x
    rw [hp, show j = Fin.last 0 by omega]
  have hpi : i ≫ p = 𝟙 _ := DPMorphism.ext (funext (hp (Fin.last 0)))
  have hi : Function.Bijective (completeMap i) := by
    have hl : Function.LeftInverse (completeMap p) (completeMap i) := fun x =>
      ConcreteCategory.congr_hom ((completeMap_comp i p).symm.trans
        ((congrArg completeMap hpi).trans (completeMap_id _))) x
    have hr : Function.RightInverse (completeMap p) (completeMap i) := fun x =>
      ConcreteCategory.congr_hom ((completeMap_comp p i).symm.trans
        ((congrArg completeMap hip).trans (completeMap_id _))) x
    exact ⟨hl.injective, hr.surjective⟩
  have he : ⇑(star A 0) = (completeMap i) ∘ (pdSystem (botDPRing A.obj).dividedPowers).of :=
    funext fun x => (pdMap_of i.isDPMorphism x).symm
  rw [he]
  exact hi.comp pd_zero

/-- The completed diagonal envelope as a module via the distinguished copy. -/
@[expose] def slot (k : ℕ) : ModuleCat.{0} A.obj :=
  letI := (star A k).toAlgebra
  ModuleCat.of A.obj (complete (envelope A k).object)

variable {k l m : ℕ}

/-- Any map of vertices fixing the distinguished copy is linear over A. -/
@[expose] def slotMap (f : Fin (k+1) → Fin (l+1)) (hf : f (Fin.last k) = Fin.last l) :
    slot A k →ₗ[A.obj] slot A l where
  toFun := map (𝟙 A) f
  map_add' := map_add _
  map_smul' := by
    intro a x
    have h : map (𝟙 A) f (star A k a) = star A l a :=
      (pdMap_of (reindex (𝟙 A) f).isDPMorphism _).trans
        (congrArg (pdSystem (envelope A l).object.dividedPowers).of
          ((reindex_vertex _ _ _ _).trans (congrArg (fun j => vertex A j a) hf)))
    let z : complete (envelope A k).object := x
    change map (𝟙 A) f (star A k a * z) = star A l a * map (𝟙 A) f x
    rw [map_mul, h]

variable (M : ModuleCat.{0} A.obj)

/-- Paper: Proposition I.1.7.2.1, p. 50. A row with k old blocks and one distinguished
block. Take k = a+1 for the term Wᵃᵇ, and k = 0 for the augmentation. -/
@[expose] def rowTerm (k : ℕ) : ModuleCat.{0} A.obj :=
  ModuleCat.of A.obj (slot A k ⊗[A.obj] M)

/-- Relabel vertices and keep the differential form on the distinguished copy. -/
@[expose] def rowMap (f : Fin (k+1) → Fin (l+1)) (hf : f (Fin.last k) = Fin.last l) :
    rowTerm A M k →ₗ[A.obj] rowTerm A M l :=
  (slotMap A f hf).rTensor M

/-- The identity relabelling fixes a row element. -/
theorem rowMap_id (k : ℕ) : rowMap A M (id : Fin (k+1) → _) rfl = LinearMap.id := by
  have e : slotMap A (id : Fin (k+1) → _) rfl = LinearMap.id :=
    LinearMap.ext fun x => ConcreteCategory.congr_hom (map_id A k) x
  rw [rowMap, e, LinearMap.rTensor_id]
  rfl

/-- Functoriality of row maps, including maps which fold onto the last vertex. -/
theorem rowMap_comp (f : Fin (k+1) → Fin (l+1)) (g : Fin (l+1) → Fin (m+1))
    (hf : f (Fin.last k) = Fin.last l) (hg : g (Fin.last l) = Fin.last m) :
    (rowMap A M g hg).comp (rowMap A M f hf) =
      rowMap A M (g ∘ f) ((congrArg g hf).trans hg) := by
  have e : (slotMap A g hg).comp (slotMap A f hf) =
      slotMap A (g ∘ f) ((congrArg g hf).trans hg) := by
    have eq := map_comp (𝟙 A) (𝟙 A) f g
    rw [Category.id_comp] at eq
    exact LinearMap.ext fun x => ConcreteCategory.congr_hom eq x
  exact (LinearMap.rTensor_comp M (slotMap A g hg) (slotMap A f hf)).symm.trans
    (congrArg (LinearMap.rTensor M) e)

/-- The augmented term V⁰ ⊗ M is canonically M. -/
def rowUnit : M ≃ₗ[A.obj] rowTerm A M 0 :=
  let i : A.obj →ₗ[A.obj] slot A 0 := {
    toFun := star A 0
    map_add' := map_add _
    map_smul' := fun a x => map_mul (star A 0) a x }
  (TensorProduct.lid A.obj M).symm.trans
    ((LinearEquiv.ofBijective i (star_zero_bijective A)).rTensor M)

private theorem rowMap_congr {f g : Fin (k+1) → Fin (l+1)}
    {hf : f (Fin.last k) = Fin.last l} {hg : g (Fin.last k) = Fin.last l} (e : f = g) :
    rowMap A M f hf = rowMap A M g hg := by subst g; rfl

private def foldIndex (k : ℕ) : Fin (k+2) → Fin (k+1) := Fin.cases (Fin.last k) id

private theorem fold_last (k : ℕ) : foldIndex k (Fin.last (k+1)) = Fin.last k := by
  change foldIndex k (Fin.last k).succ = _
  rw [foldIndex, Fin.cases_succ]
  rfl

/-- Paper: Proposition I.1.7.2.1, p. 50. Alternating cofaces in the old copies,
starting with the map from the augmented term. -/
@[expose] def rowStep (k : ℕ) : rowTerm A M k →ₗ[A.obj] rowTerm A M (k+1) :=
  ∑ i : Fin (k+1), ((-1 : ℤ) ^ i.val) • rowMap A M i.castSucc.succAbove
    (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i))

/-- Paper: Proposition I.1.7.2.1, p. 50. Multiply the first and last factors. -/
def rowFold (k : ℕ) : rowTerm A M (k+1) →ₗ[A.obj] rowTerm A M k :=
  rowMap A M (foldIndex k) (fold_last k)

private theorem fold_zero (k : ℕ) (x : rowTerm A M k) :
    rowFold A M k (rowMap A M (0 : Fin (k+1)).castSucc.succAbove
      (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)) x) = x := by
  have h : foldIndex k ∘ (0 : Fin (k+1)).castSucc.succAbove = id := by
    funext j
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.zero_succAbove, foldIndex,
      Fin.cases_succ, id_eq]
  rw [rowFold, ← LinearMap.comp_apply, rowMap_comp, rowMap_congr A M (hg := rfl) h, rowMap_id]
  rfl

/-- Folding retracts the augmentation. -/
theorem rowFold_augmentation (x : rowTerm A M 0) : rowFold A M 0 (rowStep A M 0 x) = x := by
  rw [rowStep, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact fold_zero A M 0 x

/-- Paper: Proposition I.1.7.2.1, p. 50. The contraction identity on every row. -/
theorem rowFold_identity (k : ℕ) (x : rowTerm A M (k+1)) :
    rowFold A M (k+1) (rowStep A M (k+1) x) + rowStep A M k (rowFold A M k x) = x := by
  have hsucc (i : Fin (k+1)) :
      foldIndex (k+1) ∘ i.succ.castSucc.succAbove = i.castSucc.succAbove ∘ foldIndex k := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Function.comp_apply, Fin.castSucc_succ, Fin.succ_succAbove_zero,
        foldIndex, Fin.cases_zero, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
    · simp only [Function.comp_apply, Fin.castSucc_succ, Fin.succ_succAbove_succ,
        foldIndex, Fin.cases_succ, id_eq]
  have hs (i : Fin (k+1)) :
      rowFold A M (k+1) (rowMap A M i.succ.castSucc.succAbove
        (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)) x) =
      rowMap A M i.castSucc.succAbove (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _))
        (rowFold A M k x) := by
    rw [rowFold, rowFold, ← LinearMap.comp_apply, ← LinearMap.comp_apply, rowMap_comp, rowMap_comp]
    exact LinearMap.congr_fun (rowMap_congr A M (hsucc i)) x
  simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, fold_zero, hs, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

/-- Codegeneracy on the old blocks, fixing the distinguished copy. -/
@[expose] def rowDegeneracy {n : ℕ} (i : Fin (n+1)) :
    rowTerm A M (n+2) →ₗ[A.obj] rowTerm A M (n+1) :=
  rowMap A M (keepStar (σ i).toOrderHom) (by rw [keepStar, Fin.lastCases_last])

/-- Paper: Proposition I.1.7.2.1, p. 50. Normalization of W in the old copies. -/
@[expose] def normalizedRow : (n : ℕ) → Submodule A.obj (rowTerm A M (n+1))
  | 0 => ⊤
  | n+1 => ⨅ i : Fin (n+1), LinearMap.ker (rowDegeneracy A M i)

private theorem fold_degeneracy {n : ℕ} (i : Fin (n+1)) :
    keepStar (σ i).toOrderHom ∘ foldIndex (n+2) =
      foldIndex (n+1) ∘ keepStar (σ i.succ).toOrderHom := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · simp only [Function.comp_apply, fold_last, keepStar, Fin.lastCases_last]
  · refine Fin.cases ?_ (fun k => ?_) t
    · change keepStar (σ i).toOrderHom (Fin.last _) = _
      rw [keepStar, Fin.lastCases_last, Function.comp_apply, keepStar, Fin.lastCases_castSucc]
      rfl
    · change keepStar (σ i).toOrderHom k.castSucc =
          Fin.cases (Fin.last (n+1)) id (keepStar (σ i.succ).toOrderHom k.succ.castSucc)
      simp only [keepStar, Fin.lastCases_castSucc]
      change ((i.predAbove k).castSucc) = Fin.cases _ id ((i.succ.predAbove k.succ).castSucc)
      rw [Fin.succ_predAbove_succ, Fin.castSucc_succ, Fin.cases_succ]
      rfl

/-- The contraction takes normalized elements to normalized elements. -/
theorem rowFold_mem (n : ℕ) (x : normalizedRow A M (n+1)) :
    rowFold A M (n+1) x.val ∈ normalizedRow A M n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have h := x.property
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker] at h ⊢
    intro i
    have he : (rowDegeneracy A M i).comp (rowFold A M (n+2)) =
        (rowFold A M (n+1)).comp (rowDegeneracy A M i.succ) := by
      rw [rowDegeneracy, rowDegeneracy, rowFold, rowFold, rowMap_comp, rowMap_comp]
      exact rowMap_congr A M (fold_degeneracy i)
    rw [← LinearMap.comp_apply, he, LinearMap.comp_apply, h i.succ, map_zero]

private theorem row_closed (k : ℕ) (x : rowTerm A M (k+1)) (hx : rowStep A M (k+1) x = 0) :
    rowStep A M k (rowFold A M k x) = x := by
  have h := rowFold_identity A M k x
  rwa [hx, map_zero, zero_add] at h

/-- In positive horizontal degree every normalized cycle is a normalized boundary. -/
theorem normalizedRow_exact (n : ℕ) (x : normalizedRow A M (n+1))
    (hx : rowStep A M (n+2) x.val = 0) :
    ∃ y : normalizedRow A M n, rowStep A M (n+1) y.val = x.val :=
  ⟨⟨_, rowFold_mem A M n x⟩, row_closed A M (n+1) x.val hx⟩

/-- The augmentation identifies M with the horizontal cycles in degree zero. -/
theorem rowUnit_exact (x : rowTerm A M 1) (hx : rowStep A M 1 x = 0) :
    ∃! y : M, rowStep A M 0 (rowUnit A M y) = x := by
  refine ⟨(rowUnit A M).symm (rowFold A M 0 x), ?_, ?_⟩
  · simp only [LinearEquiv.apply_symm_apply]
    exact row_closed A M 0 x hx
  · intro y hy
    apply (rowUnit A M).injective
    rw [LinearEquiv.apply_symm_apply, ← hy, rowFold_augmentation]

end

section

variable {E : ModuleCat.{0} ℤ} {K : CochainComplex (ModuleCat.{0} ℤ) ℕ}

/-- Paper: Proposition I.1.7.2.1, p. 50. Coordinate description of an augmented
horizontal row. Only the modules, differential and augmentation are specified.
There is no hypothesis on cycles or homology. -/
@[expose] def IsNormalizedRow (A : SmoothZ) (M : ModuleCat.{0} A.obj)
    (f : (CochainComplex.single₀ _).obj E ⟶ K) : Prop :=
  ∃ (e : E ≃+ M) (c : ∀ n, K.X n ≃+ normalizedRow A M n),
    (∀ n x, (c (n+1) (K.d n (n+1) x)).val = rowStep A M (n+1) (c n x).val) ∧
    (∀ x : E, (c 0 (f.f 0 x)).val = rowStep A M 0 (rowUnit A M (e x)))

/-- Paper: Proposition I.1.7.2.1, p. 50. The augmentation into any row of the
indicated form is a quasi-isomorphism by the explicit first-to-last fold. -/
theorem IsNormalizedRow.quasiIso {A : SmoothZ} {M : ModuleCat.{0} A.obj}
    {f : (CochainComplex.single₀ _).obj E ⟶ K} (h : IsNormalizedRow A M f) : QuasiIso f := by
  obtain ⟨e, c, hd, hi⟩ := h
  have hc (n : ℕ) (x : K.X n) (hx : K.d n (n+1) x = 0) :
      rowStep A M (n+1) (c n x).val = 0 := by rw [← hd, hx, map_zero, Submodule.coe_zero]
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine ⟨(ShortComplex.moduleCat_exact_iff _).2 ?_, (ModuleCat.mono_iff_injective _).2 ?_⟩
      · intro x hx
        obtain ⟨y, hy, _⟩ := rowUnit_exact A M _ (hc 0 x hx)
        refine ⟨e.symm y, (c 0).injective (Subtype.ext ?_)⟩
        exact (hi _).trans (by rw [AddEquiv.apply_symm_apply, hy])
      · intro x y hxy
        have he := (hi x).symm.trans ((congrArg (fun z => (c 0 z).val) hxy).trans (hi y))
        apply e.injective
        apply (rowUnit A M).injective
        rw [← rowFold_augmentation A M (rowUnit A M (e x)), he, rowFold_augmentation]
    · rfl
    · rfl
    · exact K.shape _ _ (by decide)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    refine (K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).2
      ((ShortComplex.moduleCat_exact_iff _).2 ?_)
    intro x hx
    obtain ⟨y, hy⟩ := normalizedRow_exact A M n (c (n+1) x) (hc (n+1) x hx)
    refine ⟨(c n).symm y, (c (n+1)).injective (Subtype.ext ?_)⟩
    exact (hd n _).trans (by rw [AddEquiv.apply_symm_apply, hy])

end

section

open scoped Simplicial
open AlgebraicTopology

variable (A : SmoothZ) (M : ModuleCat.{0} A.obj)

/-- The cosimplicial module of the horizontal row, acting on the old copies. -/
@[expose] def rowDiagram : SimplexCategory ⥤ ModuleCat.{0} A.obj where
  obj a := rowTerm A M (a.len+1)
  map f := ModuleCat.ofHom (rowMap A M (keepStar f.toOrderHom)
    (by rw [keepStar, Fin.lastCases_last]))
  map_id a := by
    apply ModuleCat.hom_ext
    exact (rowMap_congr A M (hg := rfl) (keepStar_id a.len)).trans (rowMap_id A M _)
  map_comp f g := by
    apply ModuleCat.hom_ext
    symm
    refine (rowMap_comp A M _ _ _ _).trans ?_
    exact rowMap_congr A M (keepStar_comp f.toOrderHom g.toOrderHom).symm

private theorem rowDiagram_delta {n : ℕ} (i : Fin (n+2)) :
    ((rowDiagram A M).map (δ i)).hom = rowMap A M i.castSucc.succAbove
      (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)) := by
  apply rowMap_congr
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [keepStar, Fin.lastCases_last, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
  · rw [keepStar, Fin.lastCases_castSucc, Fin.castSucc_succAbove_castSucc]
    rfl

private theorem row_cofaces (n : ℕ) :
    (AlternatingCofaceMapComplex.objD (rowDiagram A M) n).hom = rowStep A M (n+1) := by
  rw [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, rowStep]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrArg (fun m => ((-1 : ℤ)^i.val) • m) (rowDiagram_delta A M i)

private theorem row_diagonal_zero {n : ℕ} (x : normalizedRow A M n) (j : Fin (n+1))
    (i : Fin (n+2)) (h : i ≠ j.castSucc) (h' : i ≠ j.succ) :
    (rowDiagram A M).map (δ i ≫ σ j) x.val = 0 := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h.symm
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h'.symm
  have hab : a ≠ b := fun e => (Fin.castSucc_lt_succ (i := j)).ne
    (ha.symm.trans ((congrArg i.succAbove e).trans hb))
  have hn : ¬ Function.Injective (δ i ≫ σ j).toOrderHom := by
    intro hi
    apply hab
    apply hi
    change j.predAbove (i.succAbove a) = j.predAbove (i.succAbove b)
    rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  cases n with
  | zero => exact (hab (by omega)).elim
  | succ n =>
    obtain ⟨k, θ, he⟩ := SimplexCategory.eq_σ_comp_of_not_injective _ hn
    have hmem := x.property
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
    have hx : (rowDiagram A M).map (σ k) x.val = 0 := hmem k
    rw [he, Functor.map_comp]
    exact (congrArg ((rowDiagram A M).map θ) hx).trans (map_zero _)

/-- The horizontal differential preserves normalization. -/
theorem rowStep_mem (n : ℕ) (x : normalizedRow A M n) :
    rowStep A M (n+1) x.val ∈ normalizedRow A M (n+1) := by
  simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker]
  intro j
  let D := rowDiagram A M
  let t := fun i : Fin (n+2) => ((-1 : ℤ)^i.val) • D.map (δ i ≫ σ j) x.val
  have he : D.map (σ j) (rowStep A M (n+1) x.val) = ∑ i, t i := by
    change rowDegeneracy A M j (rowStep A M (n+1) x.val) = _
    simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [t]
    rw [Functor.map_comp, ← rowDiagram_delta]
    rfl
  have ht : ∑ i, t i = ∑ i ∈ ({j.castSucc, j.succ} : Finset (Fin (n+2))), t i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact (congrArg (((-1 : ℤ)^i.val) • ·) (row_diagonal_zero A M x j i hi.1 hi.2)).trans
      (smul_zero _)
  refine he.trans (ht.trans ?_)
  rw [Finset.sum_pair (Fin.castSucc_lt_succ (i := j)).ne]
  dsimp only [t]
  rw [δ_comp_σ_self, δ_comp_σ_succ, Fin.val_castSucc, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, add_neg_cancel]
  rfl

/-- Consecutive horizontal differentials compose to zero. -/
theorem rowStep_sq (n : ℕ) (x : rowTerm A M n) :
    rowStep A M (n+1) (rowStep A M n x) = 0 := by
  cases n with
  | zero =>
    rw [rowStep, rowStep, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul,
      LinearMap.add_apply, LinearMap.neg_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, rowMap_comp, rowMap_comp]
    apply add_neg_eq_zero.mpr
    apply LinearMap.congr_fun
    apply rowMap_congr
    funext j
    fin_cases j
    rfl
  | succ n =>
    have hs := AlternatingCofaceMapComplex.d_squared (rowDiagram A M) n
    rw [← row_cofaces, ← row_cofaces]
    exact ConcreteCategory.congr_hom hs x

/-- The normalized horizontal differential, restricted to the underlying abelian groups. -/
@[expose] def rowDifferential (n : ℕ) :
    normalizedRow A M n →ₗ[ℤ] normalizedRow A M (n+1) :=
  (((rowStep A M (n+1)).comp (normalizedRow A M n).subtype).codRestrict _
    (rowStep_mem A M n)).toAddMonoidHom.toIntLinearMap

/-- Paper: Proposition I.1.7.2.1, p. 50. The normalized horizontal complex of W
with coefficients in M. -/
@[expose] def rowComplex : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (normalizedRow A M n))
    (fun n => ModuleCat.ofHom (rowDifferential A M n))
    (fun n => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => Subtype.ext (rowStep_sq A M (n+1) x.val))

/-- The differential of the concrete row is the alternating sum on old copies. -/
theorem rowComplex_d (n : ℕ) (x : normalizedRow A M n) :
    ((rowComplex A M).d n (n+1) x).val = rowStep A M (n+1) x.val := by
  have hd := CochainComplex.of_d (fun n => ModuleCat.of ℤ (normalizedRow A M n))
    (fun n => ModuleCat.ofHom (rowDifferential A M n)) n
  rw [show (rowComplex A M).d n (n+1) = _ from hd]
  rfl

/-- Inclusion of the augmented term as constants in the old copies. -/
@[expose] def rowConstants : M →ₗ[ℤ] normalizedRow A M 0 :=
  (((rowStep A M 0).comp (rowUnit A M).toLinearMap).codRestrict _
    (fun _ => Submodule.mem_top)).toAddMonoidHom.toIntLinearMap

/-- The horizontal augmentation sends a form to its tensor with one. -/
theorem rowConstants_apply (x : M) :
    let one : slot A 1 := (1 : complete (envelope A 1).object)
    (rowConstants A M x).val = one ⊗ₜ[A.obj] x := by
  change rowStep A M 0 (rowUnit A M x) = _
  rw [rowStep, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  let f := (0 : Fin (0+1)).castSucc.succAbove
  let a : slot A 0 := star A 0 1
  let b : slot A 1 := map (𝟙 A) f a
  have hb : b = (1 : complete (envelope A 1).object) :=
    (congrArg (map (𝟙 A) f) (map_one (star A 0))).trans (map_one _)
  exact congrArg (fun y : slot A 1 => y ⊗ₜ[A.obj] x) hb

/-- Paper: Proposition I.1.7.2.1, p. 50. The horizontal augmentation in one
differential degree. -/
def rowAugmentation :
    (CochainComplex.single₀ _).obj (ModuleCat.of ℤ M) ⟶ rowComplex A M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (X := ModuleCat.of ℤ M) (Y := (rowComplex A M).X 0) (rowConstants A M), by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact (rowComplex_d A M 0 (rowConstants A M x)).trans (rowStep_sq A M 0 (rowUnit A M x))⟩

/-- Degree-zero formula for the augmentation. -/
theorem rowAugmentation_zero (x : M) :
    ((rowAugmentation A M).f 0 x).val = rowStep A M 0 (rowUnit A M x) := by
  erw [rowAugmentation, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

/-- Paper: Proposition I.1.7.2.1, p. 50. The augmentation of the normalized
horizontal complex with arbitrary coefficients is a quasi-isomorphism. -/
theorem rowAugmentation_quasiIso : QuasiIso (rowAugmentation A M) := by
  apply IsNormalizedRow.quasiIso (A := A) (M := M)
  exact ⟨AddEquiv.refl M, fun n => AddEquiv.refl (normalizedRow A M n),
    rowComplex_d A M, rowAugmentation_zero A M⟩

end

end Masullo.ADII.Affine.ClassicalCech
