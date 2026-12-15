module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common_Imports
import Masullo.PartI.Chapter1.TaylorModel.Presentations.Classical
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-! §I.1.6.4. The common cosimplicial algebra and its functorial normalized cochains.

These computations use the Taylor model over Ŝ. The affine comparison
works with ordinary derived categories. The Habiro comparison and the
higher compatibilities of the completed structure sheaf require separate
arguments. -/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits SimplexCategory
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory

/-- Paper: Definition I.1.6.4.1, p. 45. The common cosimplicial algebra is the
colimit of the completed stages. Colimits in this functor category are pointwise. -/
@[expose] def common (A : SmoothZ) : (SimplexCategory ⥤ CommAlgCat.{0} Sh) := colimit (stages A)

section

private theorem stageMap_enlarge {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) {W Z : generatingSets B.obj} (j : W ⟶ Z)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap f V W hw ≫ colimit.ι (stages B) W =
      stageMap f V Z (fun x hx => leOfHom j (hw x hx)) ≫ colimit.ι (stages B) Z := by
  have hwj : (stageMap (𝟙 B) W Z (fun _ hy => leOfHom j hy) :
      (stages B).obj W ⟶ (stages B).obj Z) ≫ colimit.ι (stages B) Z =
        colimit.ι (stages B) W := colimit.w (stages B) j
  have hc : stageMap f V W hw ≫ stageMap (𝟙 B) W Z (fun _ hy => leOfHom j hy) =
      stageMap f V Z (fun x hx => leOfHom j (hw x hx)) := by
    simpa only [Category.comp_id] using
      stageMap_comp f (𝟙 B) V W Z hw (fun _ hy => leOfHom j hy)
  erw [← hwj, ← Category.assoc, hc]

private theorem stageMap_independent {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W W' : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (hw' : ∀ x ∈ V.val, f.hom.hom x ∈ W'.val) :
    stageMap f V W hw ≫ colimit.ι (stages B) W =
      stageMap f V W' hw' ≫ colimit.ι (stages B) W' := by
  let := generatingSets_filtered B
  rw [stageMap_enlarge f V (IsFiltered.leftToMax W W') hw,
    stageMap_enlarge f V (IsFiltered.rightToMax W W') hw']

end

/-- Paper: Lemma I.1.6.4.2, p. 45. The induced map is characterized by every
permitted choice of target generating set, simultaneously in all simplex degrees. -/
theorem exists_commonMap {A B : SmoothZ} (f : A ⟶ B) :
    ∃! η : common A ⟶ common B, ∀ (V : generatingSets A.obj) (W : generatingSets B.obj)
      (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val),
      colimit.ι (stages A) V ≫ η = stageMap f V W hw ≫ colimit.ι (stages B) W := by
  classical
  let W := fun V => (exists_targetStage f V).choose
  let hw := fun V => (exists_targetStage f V).choose_spec
  let c : Cocone (stages A) :=
    { pt := common B
      ι :=
        { app := fun V => stageMap f V (W V) (hw V) ≫ colimit.ι (stages B) (W V)
          naturality := by
            intro V V' i
            erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc]
            have hcomp : stageMap (𝟙 A) V V' (fun _ hx => leOfHom i hx) ≫
                stageMap f V' (W V') (hw V') =
                stageMap f V (W V') (fun x hx => hw V' x (leOfHom i hx)) := by
              simpa only [Category.id_comp] using
                stageMap_comp (𝟙 A) f V V' (W V') (fun _ hx => leOfHom i hx) (hw V')
            erw [show (stages A).map i = stageMap (𝟙 A) V V'
              (fun _ hx => leOfHom i hx) from rfl, hcomp]
            exact stageMap_independent f V _ _ _ _ } }
  refine ⟨colimit.desc (stages A) c, ?_, ?_⟩
  · intro V Z hz
    rw [colimit.ι_desc]
    exact stageMap_independent f V _ Z (hw V) hz
  · intro η hη
    apply colimit.hom_ext
    intro V
    rw [colimit.ι_desc, hη V (W V) (hw V)]
    rfl

/-- Paper: Definition I.1.6.4.1, p. 45. The common-algebra pullback specified on
each colimit structure map by relabelling variables. -/
def commonMap {A B : SmoothZ} (f : A ⟶ B) : common A ⟶ common B :=
  (exists_commonMap f).exists.choose

/-- Paper: Definition I.1.6.4.1, p. 45. On each stage the common pullback is
the indicated substitution followed by the colimit inclusion. -/
theorem ι_commonMap {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    colimit.ι (stages A) V ≫ commonMap f = stageMap f V W hw ≫ colimit.ι (stages B) W := by
  exact (exists_commonMap f).exists.choose_spec V W hw

/-- Paper: Lemma I.1.6.4.2, p. 45. The identity map fixes all common coefficients. -/
theorem commonMap_id (A : SmoothZ) : commonMap (𝟙 A) = 𝟙 _ := by
  apply colimit.hom_ext
  intro V
  erw [ι_commonMap (𝟙 A) V V (fun _ hx => hx), stageMap_id, Category.id_comp]

/-- Paper: Lemma I.1.6.4.2, p. 45. Pullbacks compose as actual maps of
cosimplicial algebras. -/
theorem commonMap_comp {A B C : SmoothZ} (f : A ⟶ B) (g : B ⟶ C) :
    commonMap (f ≫ g) = commonMap f ≫ commonMap g := by
  apply colimit.hom_ext
  intro V
  obtain ⟨W, hw⟩ := exists_targetStage f V
  obtain ⟨Z, hz⟩ := exists_targetStage g W
  erw [ι_commonMap (f ≫ g) V Z (fun x hx => hz _ (hw x hx)), ← Category.assoc,
    ι_commonMap f V W hw, Category.assoc, ι_commonMap g W Z hz, ← Category.assoc,
    stageMap_comp f g V W Z hw hz]
  rfl

/-- Paper: Lemma I.1.6.4.2, p. 45. The common cosimplicial algebra as a strict functor. -/
@[expose] def commonFunctor : SmoothZ ⥤ ((SimplexCategory ⥤ CommAlgCat.{0} Sh)) where
  obj := common
  map := commonMap
  map_id := commonMap_id
  map_comp := commonMap_comp

section Normalization
variable (D : (SimplexCategory ⥤ CommAlgCat.{0} Sh))

/-- Paper: Definition I.1.6.4.1, p. 45. Normalization over the completed base is
the joint kernel of all codegeneracies. In degree zero there are none. -/
@[expose] def normalizedTerm : (n : ℕ) → Submodule Sh (D.obj ⦋n⦌)
  | 0 => ⊤
  | n+1 => ⨅ i : Fin (n+1), LinearMap.ker (D.map (σ i)).hom.toLinearMap

section

private def overPolynomial : SimplexCategory ⥤ CommAlgCat.{0} S where
  obj a := @CommAlgCat.of S _ (D.obj a) _
    (((algebraMap Sh (D.obj a)).comp (algebraMap S Sh)).toAlgebra)
  map {a b} f :=
    letI := ((algebraMap Sh (D.obj a)).comp (algebraMap S Sh)).toAlgebra
    letI := ((algebraMap Sh (D.obj b)).comp (algebraMap S Sh)).toAlgebra
    CommAlgCat.ofHom { (D.map f).hom.toRingHom with
      commutes' := fun s => (D.map f).hom.commutes (algebraMap S Sh s) }
  map_id a := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have hx := congrArg (fun k : D.obj a ⟶ D.obj a => k x) (D.map_id a)
    exact hx
  map_comp {a _ c} f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have hx := congrArg (fun k : D.obj a ⟶ D.obj c => k x) (D.map_comp f g)
    exact hx

private theorem cofaceSum_overPolynomial (n : ℕ) (x : D.obj ⦋n⦌) :
    cofaceSum (overPolynomial D) n x = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) x := by
  have he (y : (overPolynomial D).obj ⦋n⦌) :
      cofaceSum (overPolynomial D) n y =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (overPolynomial D).map (δ i) y := by
    simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  exact he x

private theorem mem_overPolynomial (n : ℕ) (x : D.obj ⦋n⦌) :
    x ∈ normalizedTerm D n ↔ x ∈ normalizedCoeff (overPolynomial D) n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact (show x ∈ normalizedTerm D (n+1) ↔ ∀ i : Fin (n+1), D.map (σ i) x = 0 by
      simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker,
        AlgHom.toLinearMap_apply]).trans ((mem_normalizedCoeff (overPolynomial D) n x).symm)

end

/-- Paper: Definition I.1.6.4.1, p. 45. The alternating sum of the cofaces takes
normalized elements to normalized elements. -/
theorem alternating_mem (n : ℕ) (x : D.obj ⦋n⦌) (hx : x ∈ normalizedTerm D n) :
    (∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) x) ∈ normalizedTerm D (n+1) := by
  apply (mem_overPolynomial D (n + 1) _).mpr
  have hmem := cofaceSum_mem (overPolynomial D) n ⟨x, (mem_overPolynomial D n x).mp hx⟩
  exact (cofaceSum_overPolynomial D n x) ▸ hmem

/-- Paper: Definition I.1.6.4.1, p. 45. The differential on the normalized terms,
with first coface positive. -/
@[expose] def differential (n : ℕ) : normalizedTerm D n →ₗ[Sh] normalizedTerm D (n+1) :=
  let d := ∑ i : Fin (n+2), (-1 : ℤ)^i.val • (D.map (δ i)).hom.toLinearMap
  (d.comp (normalizedTerm D n).subtype).codRestrict _ (fun x => by
    simpa only [d, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply] using alternating_mem D n x x.property)

section

private theorem differential_val (n : ℕ) (x : normalizedTerm D n) :
    (differential D n x).val = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • D.map (δ i) x.val := by
  simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

end

/-- Paper: Definition I.1.6.4.1, p. 45. Two consecutive normalized differentials compose to zero. -/
theorem differential_sq (n : ℕ) : (differential D (n+1)).comp (differential D n) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let y : normalizedCoeff (overPolynomial D) n := ⟨x.val, (mem_overPolynomial D n x.val).mp x.property⟩
  have he := congrArg (fun f : normalizedCoeff (overPolynomial D) n →ₗ[S] _ => (f y).val)
    (normalizedStep_sq (overPolynomial D) n)
  have hstep (j : ℕ) (z : normalizedCoeff (overPolynomial D) j) :
      (normalizedStep (overPolynomial D) j z).val = cofaceSum (overPolynomial D) j z.val := rfl
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero, hstep] at he
  have hval (z : normalizedTerm D n) :
      (differential D n z).val = cofaceSum (overPolynomial D) n z.val :=
    (differential_val D n z).trans (cofaceSum_overPolynomial D n z).symm
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero]
  rw [differential_val D (n+1), ← cofaceSum_overPolynomial D (n+1), hval]
  exact he

/-- Paper: Definition I.1.6.4.1, p. 45. The normalized cochain complex of a
cosimplicial algebra over the completed base. -/
@[expose] def normalize : CochainComplex (ModuleCat.{0} Sh) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of Sh (normalizedTerm D n))
    (fun n => ModuleCat.ofHom (differential D n))
    (fun n => congrArg ModuleCat.ofHom (differential_sq D n))

variable {D} {E : (SimplexCategory ⥤ CommAlgCat.{0} Sh)}

section

private theorem nat_app_map (f : D ⟶ E) {a b : SimplexCategory} (α : a ⟶ b) (x : D.obj a) :
    f.app b (D.map α x) = E.map α (f.app a x) := by
  have h := congrArg (fun k : D.obj a ⟶ E.obj b => k x) (f.naturality α)
  exact h

private theorem map_mem_normalizedTerm (f : D ⟶ E) (n : ℕ)
    (x : normalizedTerm D n) : f.app ⦋n⦌ x.val ∈ normalizedTerm E n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    have hx := x.property
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      at hx ⊢
    intro i
    rw [← nat_app_map f (σ i), hx i, map_zero]

private theorem normalize_d (n : ℕ) :
    (normalize D).d n (n + 1) =
      ModuleCat.ofHom (X := (normalize D).X n) (Y := (normalize D).X (n+1))
        (differential D n) :=
  CochainComplex.of_d (fun j => ModuleCat.of Sh (normalizedTerm D j))
    (fun j => ModuleCat.ofHom (differential D j)) n

private theorem normalize_hom_ext {g k : normalize D ⟶ normalize E}
    (h : ∀ n (x : normalizedTerm D n), (g.f n x).val = (k.f n x).val) : g = k := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (h n x)

end

/-- Paper: Lemma I.1.6.4.2, p. 45. A map of cosimplicial algebras acts on
normalized coefficients by its component in each degree. -/
theorem exists_normalizeMap (f : D ⟶ E) :
    ∃! g : normalize D ⟶ normalize E, ∀ n (x : normalizedTerm D n),
      (g.f n x).val = f.app ⦋n⦌ x.val := by
  let component (n : ℕ) : normalizedTerm D n →ₗ[Sh] normalizedTerm E n :=
    ((f.app ⦋n⦌).hom.toLinearMap.comp (normalizedTerm D n).subtype).codRestrict
      (normalizedTerm E n) (map_mem_normalizedTerm f n)
  have hval (j : ℕ) (y : normalizedTerm D j) : (component j y).val = f.app ⦋j⦌ y.val := rfl
  have hcomm (n : ℕ) (x : normalizedTerm D n) :
      (differential E n (component n x)).val = (component (n+1) (differential D n x)).val := by
    rw [differential_val, hval (n+1), differential_val, map_sum]
    simp only [map_zsmul, hval, nat_app_map]
  let g : normalize D ⟶ normalize E :=
    CochainComplex.ofHom (fun n => ModuleCat.ofHom (component n)) (fun n => by
      rw [normalize_d, normalize_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (hcomm n x).symm)
  refine ⟨g, fun _ _ => rfl, ?_⟩
  intro k hk
  exact normalize_hom_ext fun n x => hk n x

/-- Paper: Lemma I.1.6.4.2, p. 45. The induced map of normalized cochains. -/
def normalizeMap (f : D ⟶ E) : normalize D ⟶ normalize E := (exists_normalizeMap f).exists.choose

section

private theorem normalizeMap_val (f : D ⟶ E) (n : ℕ) (x : normalizedTerm D n) :
    ((normalizeMap f).f n x).val = f.app ⦋n⦌ x.val :=
  (exists_normalizeMap f).exists.choose_spec n x

end

/-- Paper: Lemma I.1.6.4.2, p. 45. On coefficients, the chosen normalized
map is the restriction of the given map of cosimplicial algebras. -/
theorem normalizeMap_apply_val (f : D ⟶ E) (n : ℕ) (x : normalizedTerm D n) :
    ((normalizeMap f).f n x).val = f.app ⦋n⦌ x.val :=
  normalizeMap_val f n x

/-- Paper: Lemma I.1.6.4.2, p. 45. Normalization preserves the identity. -/
theorem normalizeMap_id (D : (SimplexCategory ⥤ CommAlgCat.{0} Sh)) : normalizeMap (𝟙 D) = 𝟙 _ := by
  apply normalize_hom_ext
  intro n x
  exact normalizeMap_val (𝟙 D) n x

/-- Paper: Lemma I.1.6.4.2, p. 45. Normalization preserves composition. -/
theorem normalizeMap_comp {F : (SimplexCategory ⥤ CommAlgCat.{0} Sh)} (f : D ⟶ E) (g : E ⟶ F) :
    normalizeMap (f ≫ g) = normalizeMap f ≫ normalizeMap g := by
  apply normalize_hom_ext
  intro n x
  have h := normalizeMap_val g n ((normalizeMap f).f n x)
  rw [normalizeMap_val f n x] at h
  exact (normalizeMap_val (f ≫ g) n x).trans h.symm

/-- Paper: Lemma I.1.6.4.2, p. 45. Normalization as a functor on maps of algebras. -/
@[expose] def normalization : ((SimplexCategory ⥤ CommAlgCat.{0} Sh)) ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ where
  obj := normalize
  map := normalizeMap
  map_id := normalizeMap_id
  map_comp := normalizeMap_comp

end Normalization

/-- Paper: Definition I.1.6.4.1, p. 45. The affine cochain functor is the
normalization of the common cosimplicial algebra over the completed base. -/
@[expose] def cochains := commonFunctor ⋙ normalization

section

/-! Paper, Lemma I.1.6.4.2, p. 45 (second paragraph): normalization commutes with
filtered colimits and homology of modules commutes with filtered colimits, so a
filtered diagram whose transition maps are normalized quasi-isomorphisms has
normalized quasi-isomorphic structure maps into its colimit. -/

variable {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Sh))

private noncomputable def filtered_types (n : ℕ) :
    IsColimit ((forget (CommAlgCat.{0} Sh)).mapCocone
      (((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌).mapCocone (colimit.cocone F))) :=
  isColimitOfPreserves (forget (CommAlgCat.{0} Sh))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋n⦌)
      (colimit.isColimit F))

private theorem filtered_surj (n : ℕ) (x : (colimit F).obj ⦋n⦌) :
    ∃ k y, (colimit.ι F k).app ⦋n⦌ y = x :=
  Types.jointly_surjective _ (filtered_types F n) x

private theorem filtered_eq (n : ℕ) {i j : J} (xi : (F.obj i).obj ⦋n⦌) (xj : (F.obj j).obj ⦋n⦌)
    (he : (colimit.ι F i).app ⦋n⦌ xi = (colimit.ι F j).app ⦋n⦌ xj) :
    ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), (F.map f).app ⦋n⦌ xi = (F.map g).app ⦋n⦌ xj :=
  (Types.FilteredColimit.isColimit_eq_iff _ (filtered_types F n)).mp he

private theorem filtered_zero (n : ℕ) {k : J} (y : (F.obj k).obj ⦋n⦌)
    (hy : (colimit.ι F k).app ⦋n⦌ y = 0) :
    ∃ (k' : J) (v : k ⟶ k'), (F.map v).app ⦋n⦌ y = 0 := by
  have h0 : (colimit.ι F k).app ⦋n⦌ y = (colimit.ι F k).app ⦋n⦌ (0 : (F.obj k).obj ⦋n⦌) :=
    hy.trans (map_zero ((colimit.ι F k).app ⦋n⦌).hom).symm
  obtain ⟨k', v, hv⟩ := (Types.FilteredColimit.isColimit_eq_iff' (filtered_types F n) y
    (0 : (F.obj k).obj ⦋n⦌)).mp h0
  exact ⟨k', v, hv.trans (map_zero ((F.map v).app ⦋n⦌).hom)⟩

private theorem filtered_ι_map {k k' : J} (v : k ⟶ k') (n : ℕ) (y : (F.obj k).obj ⦋n⦌) :
    (colimit.ι F k').app ⦋n⦌ ((F.map v).app ⦋n⦌ y) = (colimit.ι F k).app ⦋n⦌ y := by
  have h := congrArg (fun φ : F.obj k ⟶ colimit F => φ.app ⦋n⦌ y) (colimit.w F v)
  exact h

private theorem filtered_kill (m : ℕ) {k : J} (y : (F.obj k).obj ⦋m+1⦌)
    (hy : ∀ i : Fin (m+1), (colimit F).map (σ i) ((colimit.ι F k).app ⦋m+1⦌ y) = 0) :
    ∃ (k' : J) (v : k ⟶ k'), ∀ i : Fin (m+1), (F.obj k').map (σ i) ((F.map v).app ⦋m+1⦌ y) = 0 := by
  have key : ∀ l, ∃ (k' : J) (v : k ⟶ k'), ∀ i : Fin (m+1), i.val < l →
      (F.obj k').map (σ i) ((F.map v).app ⦋m+1⦌ y) = 0 := by
    intro l
    induction l with
    | zero => exact ⟨k, 𝟙 k, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ l ih =>
      obtain ⟨k', v, hv⟩ := ih
      by_cases hl : l < m+1
      · let z := (F.obj k').map (σ ⟨l, hl⟩) ((F.map v).app ⦋m+1⦌ y)
        have hz : (colimit.ι F k').app ⦋m⦌ z = 0 := by
          rw [nat_app_map, filtered_ι_map]
          exact hy _
        obtain ⟨k'', w, hw⟩ := filtered_zero F m z hz
        refine ⟨k'', v ≫ w, fun i hi => ?_⟩
        have hc : (F.map (v ≫ w)).app ⦋m+1⦌ y = (F.map w).app ⦋m+1⦌ ((F.map v).app ⦋m+1⦌ y) := by
          rw [F.map_comp]; rfl
        rw [hc, ← nat_app_map]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [hv i hi, map_zero]
        · have : i = ⟨l, hl⟩ := Fin.ext hi
          subst this
          exact hw
      · exact ⟨k', v, fun i hi => hv i (lt_of_lt_of_le i.isLt (Nat.not_lt.mp hl))⟩
  obtain ⟨k', v, hv⟩ := key (m+1)
  exact ⟨k', v, fun i => hv i i.isLt⟩

private theorem filtered_mem_succ (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) (m : ℕ) (x : D.obj ⦋m+1⦌) :
    x ∈ normalizedTerm D (m+1) ↔ ∀ i : Fin (m+1), D.map (σ i) x = 0 := by
  simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

private noncomputable def filtered_norm_isColimit :
    IsColimit (normalization.mapCocone (colimit.cocone F)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  apply isColimitOfReflects (forget (ModuleCat.{0} Sh))
  apply Types.FilteredColimit.isColimitOf
  · intro x
    let x' : normalizedTerm (colimit F) n := x
    obtain ⟨k, y, hy⟩ := filtered_surj F n x'.val
    cases n with
    | zero =>
      refine ⟨k, (⟨y, Submodule.mem_top⟩ : normalizedTerm (F.obj k) 0), ?_⟩
      exact Subtype.ext ((normalizeMap_val (colimit.ι F k) 0 ⟨y, Submodule.mem_top⟩).trans hy).symm
    | succ m =>
      have hx := (filtered_mem_succ (colimit F) m x'.val).mp x'.property
      rw [← hy] at hx
      obtain ⟨k', v, hv⟩ := filtered_kill F m y hx
      let y' : normalizedTerm (F.obj k') (m+1) :=
        ⟨(F.map v).app ⦋m+1⦌ y, (filtered_mem_succ (F.obj k') m _).mpr hv⟩
      refine ⟨k', y', ?_⟩
      exact Subtype.ext (((normalizeMap_val (colimit.ι F k') (m+1) y').trans (filtered_ι_map F v (m+1) y)).trans hy).symm
  · intro i j xi xj hx
    let xi' : normalizedTerm (F.obj i) n := xi
    let xj' : normalizedTerm (F.obj j) n := xj
    have hv : ((normalizeMap (colimit.ι F i)).f n xi').val = ((normalizeMap (colimit.ι F j)).f n xj').val :=
      congrArg Subtype.val hx
    rw [normalizeMap_val, normalizeMap_val] at hv
    obtain ⟨k, f, g, hfg⟩ := filtered_eq F n xi'.val xj'.val hv
    refine ⟨k, f, g, ?_⟩
    exact Subtype.ext ((normalizeMap_val (F.map f) n xi').trans (hfg.trans (normalizeMap_val (F.map g) n xj').symm))

private theorem filtered_quasiIso (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), QuasiIso (normalizeMap (F.map u)))
    (j : J) : QuasiIso (normalizeMap (colimit.ι F j)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have hc := isColimitOfPreserves H (filtered_norm_isColimit F)
  have hev : ((F ⋙ normalization) ⋙ H).IsEventuallyConstantFrom j := fun k u =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hF u) n)
  exact hev.isIso_ι_of_isColimit hc

/- The remaining input of `quasiIso_stage` is exactly that each inclusion of generating
sets induces a quasi-isomorphism of normalized cochains (here proved by the
classical crystalline comparison). -/
private theorem quasiIso_stage_of_transitions (A : SmoothZ)
    (hA : ∀ ⦃V W : generatingSets A.obj⦄ (u : V ⟶ W), QuasiIso (normalizeMap ((stages A).map u)))
    (V : generatingSets A.obj) : QuasiIso (normalizeMap (colimit.ι (stages A) V)) := by
  let := generatingSets_filtered A
  exact filtered_quasiIso (stages A) hA V

end

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section

local notation "Ih" => Ideal.span {algebraMap S Sh h}

private theorem shift_iso_of_iso {C : Type*} [Category C] [Preadditive C] [Linear Sh C]
    [HasProductsOfShape ℕ C] {X Y : C} (e : X ≅ Y) (r : Sh) :
    IsIso (oneSubSmulShift X r) ↔ IsIso (oneSubSmulShift Y r) := by
  let p := Limits.Pi.map (fun _ : ℕ => e.hom)
  have : IsIso p := by dsimp only [p]; infer_instance
  rw [← isIso_comp_right_iff _ p]
  change IsIso (oneSubSmulShift X r ≫ Limits.Pi.map _) ↔ _
  rw [oneSubSmulShift_naturality, isIso_comp_left_iff]

private theorem shift_map_iso_iff {C F : Type*} [Category C] [Preadditive C] [Linear Sh C]
    [Category F] [Preadditive F] [Linear Sh F] [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ F]
    (G : C ⥤ F) [G.Additive] [G.Linear Sh] (X : C) (r : Sh)
    [PreservesLimit (Discrete.functor (fun _ : ℕ => X)) G] :
    IsIso (G.map (oneSubSmulShift X r)) ↔ IsIso (oneSubSmulShift (G.obj X) r) := by
  let p := piComparison G (fun _ : ℕ => X)
  have hcomm : G.map (oneSubSmulShift X r) ≫ p = p ≫ oneSubSmulShift (G.obj X) r := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, piComparison_comp_π, ← G.map_comp, oneSubSmulShift_π,
      Functor.map_sub, Functor.map_smul, Category.assoc, oneSubSmulShift_π,
      Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [← isIso_comp_right_iff _ p, hcomm, isIso_comp_left_iff]

private theorem shift_iso_iff_recurrence (M : (ModuleCat.{0} Sh)) (r : Sh) :
    IsIso (oneSubSmulShift M r) ↔
      Function.Bijective (fun a : ℕ → M => fun n => a n - r • a (n+1)) := by
  let E := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d : ModuleCat.of Sh (ℕ → M) ⟶ ModuleCat.of Sh (ℕ → M) :=
    ModuleCat.ofHom (LinearMap.pi fun n => LinearMap.proj n - r • LinearMap.proj (n+1))
  have he : E.inv ≫ oneSubSmulShift M r = d ≫ E.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι, ModuleCat.piIsoPi_inv_kernel_ι]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  rw [← isIso_comp_left_iff E.inv, he, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
  rfl

private theorem completeModule_recurrence (M : (ModuleCat.{0} Sh)) (r : Sh)
    (hr : IsDerivedCompleteAt ((DerivedCategory.singleFunctor (ModuleCat.{0} Sh) 0).obj M) r) :
    Function.Bijective (fun a : ℕ → M => fun n => a n - r • a (n+1)) := by
  let G := DerivedCategory.singleFunctor (ModuleCat.{0} Sh) 0
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (I := ℕ) (A := (ModuleCat.{0} Sh))
  have : PreservesLimitsOfShape (Discrete ℕ) G :=
    preservesLimitsOfShape_of_natIso (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).symm
  have : IsIso (G.map (oneSubSmulShift M r)) :=
    (shift_map_iso_iff G M r).mpr (isDerivedCompleteAt_iff_isIso.mp hr)
  have : G.ReflectsIsomorphisms := inferInstanceAs
    (DerivedCategory.singleFunctor (ModuleCat.{0} Sh) 0).ReflectsIsomorphisms
  exact (shift_iso_iff_recurrence M r).mp (isIso_of_reflects_iso _ G)

private theorem normalize_recurrence (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) (r : Sh)
    (hD : ∀ n : ℕ, Function.Bijective
      (fun a : ℕ → D.obj ⦋n⦌ => fun k => a k - r • a (k+1))) (n : ℕ) :
    Function.Bijective (fun a : ℕ → normalizedTerm D n => fun k => a k - r • a (k+1)) := by
  constructor
  · intro a b hab
    have h := (hD n).injective (show
      (fun k => (a k).val - r • (a (k+1)).val) = fun k => (b k).val - r • (b (k+1)).val from
        funext fun k => congrArg Subtype.val (congrFun hab k))
    exact funext fun k => Subtype.ext (congrFun h k)
  · intro b
    obtain ⟨x, hx⟩ := (hD n).surjective (fun k => (b k).val)
    have hmem : ∀ k, x k ∈ normalizedTerm D n := by
      cases n with
      | zero => exact fun _ => Submodule.mem_top
      | succ n =>
        have hb (k : ℕ) := (b k).property
        simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker,
          AlgHom.toLinearMap_apply] at hb ⊢
        intro k i
        have hzero : (fun j => D.map (σ i) (x j)) = fun _ => 0 := by
          apply (hD n).injective
          funext j
          have hrec := congrArg (fun z : D.obj ⦋n+1⦌ => D.map (σ i) z) (congrFun hx j)
          simpa only [map_sub, AlgHom.map_smul_of_tower, hb j i, smul_zero, sub_zero] using hrec
        exact congrFun hzero k
    exact ⟨fun k => ⟨x k, hmem k⟩, funext fun k => Subtype.ext (congrFun hx k)⟩

private theorem extend_complete_of_recurrence (C : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hC : ∀ (r : Sh), r ∈ Ih → ∀ n : ℕ,
      Function.Bijective (fun a : ℕ → C.X n => fun k => a k - r • a (k+1))) :
    IsDerivedComplete Ih (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) := by
  intro r hr
  let K := C.extend ComplexShape.embeddingUpNat
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (I := ℕ) (A := (ModuleCat.{0} Sh))
  apply isDerivedCompleteAt_map DerivedCategory.Q K r
  rw [isDerivedCompleteAt_iff_isIso]
  have hK (j : ℤ) : IsIso ((oneSubSmulShift K r).f j) := by
    let E := HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ) j
    have : E.Linear Sh := ⟨fun {_ _} _ _ => rfl⟩
    have hshift : IsIso (oneSubSmulShift (K.X j) r) := by
      by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
      · obtain ⟨n, hn⟩ := hj
        exact (shift_iso_of_iso (C.extendXIso ComplexShape.embeddingUpNat hn) r).mpr
          ((shift_iso_iff_recurrence (C.X n) r).mpr (hC r hr n))
      · have : Subsingleton (K.X j) := ModuleCat.isZero_iff_subsingleton.mp
          (C.isZero_extend_X ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))
        exact (shift_iso_iff_recurrence (K.X j) r).mpr
          ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a, Subsingleton.elim _ _⟩⟩
    exact (shift_map_iso_iff E K r).mpr hshift
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem finiteCech_complete {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    IsDerivedComplete Ih
      (DerivedCategory.Q.obj ((normalize (finiteCech U)).extend ComplexShape.embeddingUpNat)) := by
  apply extend_complete_of_recurrence
  intro r hr n
  apply normalize_recurrence (finiteCech U) r _ n
  intro m
  let p := U.blocks m
  let poly : ∃ k : ℕ, Nonempty (MvPolynomial (Fin k) S ≃ₐ[S] MvPolynomial (Fin ((m+1)*e)) S) :=
    ⟨_, ⟨AlgEquiv.refl⟩⟩
  have hc := (CompletionPair.localPolynomial p.toPresentation poly).derivedComplete
  exact completeModule_recurrence (ModuleCat.of Sh (coefficient p)) r (hc r hr)

end

section Projector

open AlgebraicTopology DoldKan Opposite

/- Use the dual Dold–Kan projector directly on the intersection of the
codegeneracy kernels. Its naturality makes each normalized arrow a retract. -/
variable {C : Type*} [Category* C] [Preadditive C]

private def projector (X : CosimplicialObject C) (n : ℕ) : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌ :=
  ((PInfty (X := X.op)).f n).unop

private theorem projector_d (X : CosimplicialObject C) (n : ℕ) :
    projector X n ≫ AlternatingCofaceMapComplex.objD X n =
      AlternatingCofaceMapComplex.objD X n ≫ projector X (n+1) := by
  have hp := (PInfty (X := X.op)).comm (n+1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at hp
  rw [AlternatingCofaceMapComplex.d_eq_unop_d]
  exact congrArg Quiver.Hom.unop hp.symm

private theorem projector_natural {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    projector X n ≫ f.app ⦋n⦌ = f.app ⦋n⦌ ≫ projector Y n :=
  congrArg Quiver.Hom.unop (PInfty_f_naturality n (NatTrans.op f))

private theorem projector_kills (X : CosimplicialObject C) {n : ℕ} (i : Fin (n+1)) :
    projector X (n+1) ≫ X.σ i = 0 :=
  (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)

private theorem projector_fixed (X : CosimplicialObject C) {Z : C} {n : ℕ} (a : Z ⟶ X.obj ⦋n⦌)
    (hvan : DegeneraciesVanish (X := X.op) (n := n) a.op) :
    a ≫ projector X n = a := by
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := n) a.op).mp hvan
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) n)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

end Projector

section Alternating

open AlgebraicTopology Comparison

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Sh)

variable (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)

private theorem alt_d (n : ℕ) :
    ((Alt).obj (D ⋙ underlying)).d n (n+1) =
      AlternatingCofaceMapComplex.objD (D ⋙ underlying) n :=
  CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (D ⋙ underlying)) n

private theorem differential_alt (n : ℕ) (x : normalizedTerm D n) :
    (differential D n x).val = AlternatingCofaceMapComplex.objD (D ⋙ underlying) n x.val := by
  rw [differential_val]
  have hsum (X : CosimplicialObject (ModuleCat.{0} Sh)) (z : X.obj ⦋n⦌) :
      AlternatingCofaceMapComplex.objD X n z =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • X.δ i z := by
    change (AlternatingCofaceMapComplex.objD X n).hom z = _
    simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
  exact (hsum (D ⋙ underlying) x.val).symm

private def inclAlt : normalize D ⟶ (Alt).obj (D ⋙ underlying) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (normalizedTerm D n).subtype) (fun n => by
    rw [normalize_d, alt_d]
    exact ModuleCat.hom_ext (LinearMap.ext (differential_alt D n)))

private theorem project_mem (n : ℕ) (x : D.obj ⦋n⦌) :
    projector (D ⋙ underlying) n x ∈ normalizedTerm D n := by
  cases n with
  | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule Sh (D.obj ⦋0⦌)))
  | succ n =>
    apply (filtered_mem_succ D n _).mpr
    intro i
    exact ConcreteCategory.congr_hom (projector_kills (D ⋙ underlying) i) x

private def projectAlt : (Alt).obj (D ⋙ underlying) ⟶ normalize D :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    ((projector (D ⋙ underlying) n).hom.codRestrict (normalizedTerm D n) (project_mem D n)))
    (fun n => by
      rw [normalize_d, alt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom (projector_d (D ⋙ underlying) n).symm x).trans
        (differential_alt D n ⟨_, project_mem D n x⟩).symm)

private theorem incl_project : inclAlt D ≫ projectAlt D = 𝟙 _ := by
  apply normalize_hom_ext
  intro n x
  let X : CosimplicialObject (ModuleCat.{0} Sh) := D ⋙ underlying
  let a : (normalize D).X n ⟶ X.obj ⦋n⦌ := ModuleCat.ofHom (normalizedTerm D n).subtype
  have hvan : DoldKan.DegeneraciesVanish (X := X.op) (n := n) a.op := by
    cases n with
    | zero => exact (DoldKan.degeneraciesVanish_zero_iff_true _).2 trivial
    | succ n =>
      apply (DoldKan.degeneraciesVanish_succ_iff _).2
      intro i
      have hz : a ≫ X.σ i = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        exact (filtered_mem_succ D n y.val).mp y.property i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  exact ConcreteCategory.congr_hom (projector_fixed X a hvan) x

private theorem quasiIso_normalize_of_alternating {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (f : D ⟶ E) (hf : QuasiIso ((Alt).map (Functor.whiskerRight f underlying))) :
    QuasiIso (normalizeMap f) := by
  let g := (Alt).map (Functor.whiskerRight f underlying)
  have hi : inclAlt D ≫ g = normalizeMap f ≫ inclAlt E := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact ModuleCat.hom_ext (LinearMap.ext (fun x => (normalizeMap_val f n x).symm))
  have hp : projectAlt D ≫ normalizeMap f = g ≫ projectAlt E := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (normalizeMap_val f n ((projectAlt D).f n x)).trans
      (ConcreteCategory.congr_hom (projector_natural (Functor.whiskerRight f underlying) n) x)
  apply quasiIso_of_retractArrow (f' := g)
  exact ⟨Arrow.homMk (inclAlt D) (inclAlt E) hi, Arrow.homMk (projectAlt D) (projectAlt E) hp,
    Arrow.hom_ext _ _ (incl_project D) (incl_project E)⟩

end Alternating

section Substitution

open Comparison
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

private theorem coefficient_recurrence (U : ToricPresentation e R) (r : Sh)
    (hr : r ∈ Ideal.span {algebraMap S Sh h}) :
    Function.Bijective (fun a : ℕ → underlying.obj (coefficient U) =>
      fun j => a j - r • a (j+1)) := by
  have hc := (CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩).derivedComplete
  exact completeModule_recurrence (underlying.obj (coefficient U)) r (hc r hr)

/-- Paper: Lemma I.1.6.4.2, p. 45. Any compatible relabelling covering
an isomorphism of special fibres gives a quasi-isomorphism of normalized
cochains. The variable map need not be injective or surjective. -/
theorem quasiIso_substitution (U : ToricPresentation e R) (V : ToricPresentation k R')
    (f : red(R) →+* red(R')) (hf : Function.Bijective f) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    QuasiIso (normalizeMap (substitution U V f v hv)) := by
  apply quasiIso_normalize_of_alternating
  exact quasiIso_of_reduction _ (fun n => coefficient_recurrence (U.blocks n))
    (fun n => coefficient_recurrence (V.blocks n)) (fun n => coefficient_regular (U.blocks n))
    (fun n => coefficient_regular (V.blocks n))
    (quasiIso_reduced_substitution U V f hf v hv)

end Substitution

/-- Paper: Lemma I.1.6.4.2, p. 45. The actual normalized structure map from
every finite generating set to the common complex is a quasi-isomorphism. -/
theorem quasiIso_stage (A : SmoothZ) (V : generatingSets A.obj) :
    QuasiIso (normalizeMap (colimit.ι (stages A) V)) := by
  apply quasiIso_stage_of_transitions A _ V
  intro B C u
  let hw : ∀ x ∈ B.val, (𝟙 A : A ⟶ A).hom.hom x ∈ C.val := fun _ hx => leOfHom u hx
  exact quasiIso_substitution (stage A B) (stage A C) _
    ((fiberEquiv A).symm.bijective.comp (fiberEquiv A).bijective)
    (labelMap (𝟙 A) B C hw) (labelMap_eval (𝟙 A) B C hw)

/-- Paper: Lemma I.1.6.4.2, p. 45. The normalized common complex is derived
h-complete by comparison with a finite presentation. -/
theorem cochains_complete (A : SmoothZ) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj ((cochains.obj A).extend ComplexShape.embeddingUpNat)) := by
  let := generatingSets_filtered A
  let V : generatingSets A.obj := Classical.choice (IsFiltered.nonempty (C := generatingSets A.obj))
  let g := normalizeMap (colimit.ι (stages A) V)
  have hg : QuasiIso g := quasiIso_stage A V
  let g' := HomologicalComplex.extendMap g ComplexShape.embeddingUpNat
  have : QuasiIso g' := (HomologicalComplex.quasiIso_extendMap_iff g _).mpr hg
  let e := asIso (DerivedCategory.Q.map g')
  intro r hr
  apply isDerivedCompleteAt_iff_isIso.mpr
  exact (shift_iso_of_iso e r).mp
    (isDerivedCompleteAt_iff_isIso.mp (finiteCech_complete (stage A V) r hr))

section

private theorem coeff_eq_toT_two {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) {x y : MvPolynomial (Fin e) S}
    (he : U.polynomial x = U.polynomial y) : U.toT 2 x = U.toT 2 y := by
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let B := completed (U.toAmbient.Bf U.J)
  have hq : Ideal.Quotient.mk (Y.HSystem.level 6) (algebraMap (MvPolynomial (Fin e) S) B x) =
      Ideal.Quotient.mk (Y.HSystem.level 6) (algebraMap (MvPolynomial (Fin e) S) B y) :=
    congrArg (fun z : U.coeff => z.val 6) he
  have hG : algebraMap (MvPolynomial (Fin e) S) B x - algebraMap (MvPolynomial (Fin e) S) B y ∈
      Y.G 2 := Y.H_three_le_G 2 (Ideal.Quotient.eq.mp hq)
  have hF : algebraMap (MvPolynomial (Fin e) S) B x - algebraMap (MvPolynomial (Fin e) S) B y ∈
      Y.F 2 := Submodule.smul_le_self_of_tower _ (Y.F 2) hG
  have ht := RingHom.mem_ker.mp (show _ ∈ RingHom.ker (Y.tau 2) from hF)
  rwa [map_sub, sub_eq_zero, Y.tau_coeff, Y.tau_coeff] at ht

private theorem toT_X_ne_at_point {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (r : R →+* ℚ) (hr : r (algebraMap S R h) = 0)
    {i j : Fin e} (hij : i ≠ j) : U.toT 2 (MvPolynomial.X i) ≠ U.toT 2 (MvPolynomial.X j) := by
  classical
  let B := TrivSqZeroExt ℚ ℚ
  let ev := r.comp (algebraMap S R)
  let : Algebra S B := ((algebraMap ℚ B).comp ev).toAlgebra
  let F : MvPolynomial (Fin e) S →ₐ[S] B :=
    MvPolynomial.aeval fun l => TrivSqZeroExt.inl (r (U.ε (MvPolynomial.X l))) +
      TrivSqZeroExt.inr (if l = i then 1 else 0)
  have hX (l : Fin e) : F (MvPolynomial.X l) =
      TrivSqZeroExt.inl (r (U.ε (MvPolynomial.X l))) +
        TrivSqZeroExt.inr (if l = i then 1 else 0) := MvPolynomial.aeval_X _ _
  let fst := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
  have he : fst.comp F.toRingHom = r.comp U.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      show fst (F (MvPolynomial.C s)) = r (U.ε (MvPolynomial.C s))
      rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C]
      exact (TrivSqZeroExt.fstHom ℚ ℚ ℚ).commutes (ev s)
    · intro l
      show fst (F (MvPolynomial.X l)) = r (U.ε (MvPolynomial.X l))
      rw [hX, map_add]
      exact add_zero _
  have heval (x : MvPolynomial (Fin e) S) : fst (F x) = r (U.ε x) := RingHom.congr_fun he x
  have ha : U.a ≤ (TrivSqZeroExt.kerIdeal ℚ ℚ).comap F.toRingHom := by
    rw [Presentation.a]
    refine sup_le (fun x hx => ?_) (Ideal.span_le.mpr ?_)
    · show fst (F x) = 0
      rw [heval, show U.ε x = 0 from RingHom.mem_ker.mp hx, map_zero]
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      show fst (F (algebraMap S _ h)) = 0
      rw [heval, AlgHom.commutes, hr]
  have hsq : U.a ^ 2 ≤ RingHom.ker F.toRingHom := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr ha) 2).trans
      (TrivSqZeroExt.kerIdeal_sq ℚ ℚ).le
  let q := Ideal.Quotient.lift (U.a ^ 2) F.toRingHom (fun _ hx => RingHom.mem_ker.mp (hsq hx))
  let qZ : (MvPolynomial (Fin e) S ⧸ U.a ^ 2) →ₐ[ℤ] B :=
    { q with commutes' :=
        RingHom.congr_fun (RingHom.ext_int (q.comp (algebraMap ℤ _)) (algebraMap ℤ B)) }
  let G : U.toPresentation.T 2 →ₐ[ℚ] B := AlgHom.liftEquiv ℤ ℚ _ B qZ
  have hG (x : MvPolynomial (Fin e) S) : G (U.toT 2 x) = F x :=
    (AlgHom.liftEquiv_tmul qZ 1 (Ideal.Quotient.mk _ x)).trans (one_smul _ _)
  intro hz
  have hxy := (hG _).symm.trans ((congrArg G hz).trans (hG _))
  have hcoord (k : Fin e) : (F (MvPolynomial.X k)).snd = if k = i then 1 else 0 := by
    rw [hX]
    exact zero_add _
  have hs : (F (MvPolynomial.X i)).snd = (F (MvPolynomial.X j)).snd :=
    congrArg (TrivSqZeroExt.snd : B → ℚ) hxy
  rw [hcoord, hcoord, ite_eq_left rfl, ite_eq_right hij.symm] at hs
  exact one_ne_zero hs

private theorem common_block_X_ne {A : SmoothZ} (V : generatingSets A.obj) (i : Fin V.val.card)
    (r : S ⊗[ℤ] A.obj →+* ℚ) (hr : r (algebraMap S _ h) = 0)
    {a b : Fin 2} (hab : a ≠ b) :
    let v (k : Fin 2) := (stage A V).blocks 1 |>.polynomial (MvPolynomial.X (finProdFinEquiv (k, i)))
    (colimit.ι (stages A) V).app ⦋1⦌ (v a) ≠ (colimit.ι (stages A) V).app ⦋1⦌ (v b) := by
  intro v he
  let := generatingSets_filtered A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj ⦋1⦌
  let F := ev ⋙ forget (CommAlgCat.{0} Sh)
  have hc : IsColimit (F.mapCocone (colimit.cocone (stages A))) := by
    have hEv := isColimitOfPreserves ev (colimit.isColimit (stages A))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Sh)) hEv
  obtain ⟨W, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc
    (i := V) (v a) (v b)).mp he
  let hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ W.val := fun _ hx => leOfHom u hx
  let l := labelMap (𝟙 A) V W hw i
  have hmap (k : Fin 2) : ((stages A).map u).app ⦋1⦌ (v k) =
      ((stage A W).blocks 1).polynomial (MvPolynomial.X (finProdFinEquiv (k, l))) :=
    substitution_X _ _ _ _ (labelMap_eval (𝟙 A) V W hw) 1 k i
  have heq : ((stages A).map u).app ⦋1⦌ (v a) = ((stages A).map u).app ⦋1⦌ (v b) := hu
  rw [hmap, hmap] at heq
  exact toT_X_ne_at_point ((stage A W).blocks 1) r hr
    (fun h => hab (congrArg Prod.fst (finProdFinEquiv.injective h)))
    (coeff_eq_toT_two ((stage A W).blocks 1) heq)

private theorem differential_zero_val (D : SimplexCategory ⥤ CommAlgCat.{0} Sh)
    (z : normalizedTerm D 0) :
    (differential D 0 z).val = D.map (δ (0 : Fin 2)) z.val - D.map (δ (1 : Fin 2)) z.val := by
  rw [differential_val, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]

end

/-- Paper: Definition I.1.6.4.1, p. 45. In degree zero on the integral line the
variable and its differential survive in the common algebra. Its identity
pullback fixes the variable cochain. -/
theorem common_line_witness :
    ∃ (A : SmoothZ) (a : A.obj ≃+* Polynomial ℤ) (V : generatingSets A.obj) (i : Fin V.val.card),
      a (V.val.equivFin.symm i).val = Polynomial.X ∧
      let p := (stage A V).blocks 0
      let t := ((colimit.ι (stages A) V).app ⦋0⦌)
        (p.polynomial (MvPolynomial.X (finProdFinEquiv (0, i))))
      let z : normalizedTerm (common A) 0 := ⟨t, Submodule.mem_top⟩
      z ≠ 0 ∧ differential (common A) 0 z ≠ 0 ∧ (cochains.map (𝟙 A)).f 0 z = z := by
  classical
  let A : SmoothZ := ⟨CommRingCat.of S, show Algebra.Smooth ℤ S from
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ (PUnit : Type))⟩
  let V : generatingSets A.obj := ⟨{Polynomial.X}, by
    have hg : Algebra.adjoin ℤ (({Polynomial.X} : Finset S) : Set S) = ⊤ := by
      rw [Finset.coe_singleton]
      exact Polynomial.adjoin_X
    exact hg⟩
  let x : {y // y ∈ V.val} := ⟨Polynomial.X, Finset.mem_singleton_self _⟩
  let i := V.val.equivFin x
  refine ⟨A, RingEquiv.refl S, V, i, congrArg Subtype.val (V.val.equivFin.symm_apply_apply x), ?_⟩
  dsimp only
  let z : normalizedTerm (common A) 0 :=
    ⟨(colimit.ι (stages A) V).app ⦋0⦌
      (((stage A V).blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, i)))),
      Submodule.mem_top⟩
  have he (j : Fin 2) : (common A).map (δ j) z.val =
      (colimit.ι (stages A) V).app ⦋1⦌
        (((stage A V).blocks 1).polynomial
          (MvPolynomial.X (finProdFinEquiv ((δ j).toOrderHom 0, i)))) := by
    let ι := colimit.ι (stages A) V
    let v := ((stage A V).blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, i)))
    have hh := (nat_app_map ι (δ j) v).symm
    exact hh.trans (congrArg (ι.app ⦋1⦌) ((stage A V).blockMap_X (δ j).toOrderHom 0 i))
  let I : Ideal (S ⊗[ℤ] A.obj) := Ideal.span {algebraMap S _ h}
  let r : S ⊗[ℤ] A.obj →+* ℚ :=
    (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 0).comp
      ((fiberEquiv A).toRingHom.comp (Ideal.Quotient.mk I))
  have hr : r (algebraMap S _ h) = 0 := by
    have hzero : Ideal.Quotient.mk I (algebraMap S _ h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    let ev := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 0
    have he := congrArg (fun y : (S ⊗[ℤ] A.obj) ⧸ I => ev (fiberEquiv A y)) hzero
    exact he.trans ((congrArg ev (map_zero (fiberEquiv A))).trans (map_zero ev))
  have hd : differential (common A) 0 z ≠ 0 := by
    intro hz
    have hv : (differential (common A) 0 z).val = 0 := congrArg Subtype.val hz
    rw [differential_zero_val] at hv
    have hd' := sub_eq_zero.mp hv
    rw [he, he] at hd'
    exact common_block_X_ne V i r hr (by decide) hd'
  refine ⟨?_, hd, ?_⟩
  · intro hz
    have hz' : z = 0 := hz
    exact hd ((congrArg (differential (common A) 0) hz').trans (map_zero _))
  · have hid := congrArg (fun f : cochains.obj A ⟶ cochains.obj A => f.f 0 z) (cochains.map_id A)
    exact hid

end Masullo.ADII.Affine
