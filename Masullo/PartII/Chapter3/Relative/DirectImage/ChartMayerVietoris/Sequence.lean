module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Matching
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.CommSq
import Mathlib.CategoryTheory.Abelian.CommSq

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Mayer–Vietoris for the matching
complexes used in the affine descent step. The arrows here have the
direction of ring maps. Intersections are specified pushouts in `C`. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u

variable {A : Type u} [CommRing A] {C : Type (u+1)} [Category.{u} C]
    {x : C} {ι : Type u} {y : ι → C} (a : (i : ι) → x ⟶ y i)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}

/-- A map of complexes of diagrams evaluated on one test. -/
@[expose] public def testMap (φ : K ⟶ L) (t : C) :
    K.asFunctor.obj t ⟶ L.asFunctor.obj t :=
  (complexOfFunctorsToFunctorToComplex.map φ).app t

/-- Apply a map of complexes of diagrams to the matching sections. -/
@[expose] public def matchingComplexMap (φ : K ⟶ L) :
    matchingComplex a K ⟶ matchingComplex a L where
  f n := matchingMap a (φ.f n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (φ.comm n m) (y i)) (s.val i))

/-- Restriction from the base test is natural in the complex of diagrams. -/
public theorem matchingAugmentation_naturality (φ : K ⟶ L) :
    matchingAugmentation a K ≫ matchingComplexMap a φ =
      testMap φ x ≫ matchingAugmentation a L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
    ConcreteCategory.congr_hom ((φ.f n).naturality (a i)) s)

/-- The projection to one member of a family. -/
@[expose] public def matchingComponent (i : ι) (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingComplex a K ⟶ K.asFunctor.obj (y i) where
  f n := ModuleCat.ofHom ((LinearMap.proj i).comp (matching a (K.X n)).subtype)
  comm' _ _ _ := rfl

/-- Restrict to a subfamily, allowing repetitions and changes of indexing. -/
@[expose] public def matchingReindex {κ : Type u} (e : κ → ι)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingComplex a K ⟶ matchingComplex (fun j => a (e j)) K where
  f _ := ModuleCat.ofHom
    { toFun s := ⟨fun j => s.val (e j), fun i j => s.property (e i) (e j)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  comm' _ _ _ := rfl

/-- Change of indices commutes with comparison. -/
public theorem matchingReindex_naturality {κ : Type u} (e : κ → ι) (φ : K ⟶ L) :
    matchingReindex a e K ≫ matchingComplexMap (fun j => a (e j)) φ =
      matchingComplexMap a φ ≫ matchingReindex a e L := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

variable {z : C} (b : x ⟶ z) {w : ι → C} (p : (i : ι) → y i ⟶ w i) (q : (i : ι) → z ⟶ w i)

/-- Adjoin a piece at `none`, retaining the original indices at `some`. -/
@[expose] public def addPiece : ∀ i : Option ι, x ⟶ i.elim z y
  | none => b
  | some i => a i

/-- Restrict the old matching family to its intersections with the new piece. -/
@[expose] public def matchingOverlap (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingComplex a K ⟶ matchingComplex q K where
  f n := ModuleCat.ofHom
    { toFun s := ⟨fun i => (K.X n).map (p i) (s.val i), by
        intro i j t f g h
        change ((K.X n).map (p i) ≫ (K.X n).map f) _ =
          ((K.X n).map (p j) ≫ (K.X n).map g) _
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact s.property _ _ _ _ _ (by
          rw [← Category.assoc, ← Category.assoc, (sq i).w, (sq j).w,
            Category.assoc, Category.assoc, h])⟩
      map_add' s t := Subtype.ext (funext fun i => map_add ((K.X n).map (p i)).hom _ _)
      map_smul' r s := Subtype.ext (funext fun i => map_smul ((K.X n).map (p i)).hom _ _) }
  comm' n m _ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
      ConcreteCategory.congr_hom ((K.d n m).naturality (p i)) (s.val i))

/-- The two restrictions to the intersections agree on sections from the base. -/
public theorem matchingOverlap_augmentation (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingAugmentation a K ≫ matchingOverlap a b p q sq K =
      K.asFunctor.map b ≫ matchingAugmentation q K := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
    ConcreteCategory.congr_hom (by
      show (K.X n).map (a i) ≫ (K.X n).map (p i) = (K.X n).map b ≫ (K.X n).map (q i)
      rw [← Functor.map_comp, ← Functor.map_comp, (sq i).w]) s)

/-- Comparison of the diagrams commutes with passage to overlaps. -/
public theorem matchingOverlap_naturality (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (φ : K ⟶ L) :
    matchingOverlap a b p q sq K ≫ matchingComplexMap q φ =
      matchingComplexMap a φ ≫ matchingOverlap a b p q sq L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
    ConcreteCategory.congr_hom ((φ.f n).naturality (p i)) (s.val i))

section Glue

private theorem mixed {M : C ⥤ ModuleCat.{u} A} (i : ι)
    (sq : IsPushout (a i) b (p i) (q i)) (s : M.obj (y i)) (t : M.obj z)
    (h : M.map (p i) s = M.map (q i) t)
    {v : C} (f : y i ⟶ v) (g : z ⟶ v) (e : a i ≫ f = b ≫ g) :
    M.map f s = M.map g t := by
  obtain ⟨d, rfl, rfl⟩ := sq.exists_desc f g e
  rw [M.map_comp, M.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, h]

private def glueSection [Epi b] (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (M : C ⥤ ModuleCat.{u} A) (s : matching a M) (t : M.obj z)
    (h : ∀ i, M.map (p i) (s.val i) = M.map (q i) t) :
    matching (addPiece a b) M :=
  ⟨fun i => Option.rec (motive := fun j => M.obj (j.elim z y)) t s.val i, by
    intro i j v f g e
    cases i with
    | none =>
      cases j with
      | none =>
        have : f = g := (cancel_epi b).mp e
        subst g
        rfl
      | some j => exact (mixed a b p q j (sq j) (s.val j) t (h j) g f e.symm).symm
    | some i =>
      cases j with
      | none => exact mixed a b p q i (sq i) (s.val i) t (h i) f g e
      | some j => exact s.property i j v f g e⟩

private def glueMap [Epi b] (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    {D : CochainComplex (ModuleCat.{u} A) ℕ}
    (s : D ⟶ matchingComplex a K) (t : D ⟶ K.asFunctor.obj z)
    (h : s ≫ matchingOverlap a b p q sq K = t ≫ matchingAugmentation q K) :
    D ⟶ matchingComplex (addPiece a b) K where
  f n := ModuleCat.ofHom
    { toFun r := glueSection a b p q sq (K.X n) (s.f n r) (t.f n r)
        (fun i => congrFun (congrArg Subtype.val (ConcreteCategory.congr_hom
          (HomologicalComplex.congr_hom h n) r)) i)
      map_add' r r' := by
        apply Subtype.ext
        funext i
        cases i with
        | none => exact map_add (t.f n).hom _ _
        | some i => exact congrFun (congrArg Subtype.val (map_add (s.f n).hom r r')) i
      map_smul' c r := by
        apply Subtype.ext
        funext i
        cases i with
        | none => exact map_smul (t.f n).hom _ _
        | some i => exact congrFun (congrArg Subtype.val (map_smul (s.f n).hom c r)) i }
  comm' n m _ := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun r => Subtype.ext (funext fun i => ?_)
    cases i with
    | none => exact ConcreteCategory.congr_hom (t.comm n m) r
    | some i => exact congrFun (congrArg Subtype.val
        (ConcreteCategory.congr_hom (s.comm n m) r)) i

end Glue

/-- Forget the extra piece of a matching family. -/
@[expose] public def matchingOld (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingComplex (addPiece a b) K ⟶ matchingComplex a K :=
  matchingReindex (addPiece a b) some K

/-- Keep only the extra piece of a matching family. -/
@[expose] public def matchingNew (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingComplex (addPiece a b) K ⟶ K.asFunctor.obj z :=
  matchingComponent (addPiece a b) none K

/-- Matching on the enlarged family is the actual pullback of complexes.
Only the new piece needs to be epi, to ensure self-compatibility there. -/
public theorem matchingPullback [Epi b] (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    IsPullback (matchingOld a b K) (matchingNew a b K)
      (matchingOverlap a b p q sq K) (matchingAugmentation q K) := by
  have h : matchingOld a b K ≫ matchingOverlap a b p q sq K =
      matchingNew a b K ≫ matchingAugmentation q K := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => Subtype.ext (funext fun i =>
      s.property (some i) none _ (p i) (q i) (sq i).w)
  refine IsPullback.of_isLimit' ⟨h⟩ (PullbackCone.IsLimit.mk h
    (fun s => glueMap a b p q sq s.fst s.snd s.condition) ?_ ?_ ?_)
  · intro s
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  · intro s
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  · intro s m h₁ h₂
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun r => Subtype.ext (funext fun i => ?_)
    cases i with
    | none => exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h₂ n) r
    | some i => exact congrFun (congrArg Subtype.val
        (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h₁ n) r)) i

/-- The Mayer–Vietoris sequence for adjoining a test. Its middle term is
`matchingComplex a K ⊞ K.asFunctor.obj z`. The second map takes the old
restriction minus the new restriction on the intersections. -/
@[expose] public def matchingMayerVietoris [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{u} A) ℕ) :=
  (matchingPullback a b p q sq K).shortComplex'

section Exact

/-- The difference map in a pullback square with an epimorphic bottom
arrow is epi, giving a short exact sequence. -/
public theorem shortExact_of_pullback_epi {D : Type*} [Category* D] [Abelian D]
    {X Y Z T : D} {s : X ⟶ Y} {t : X ⟶ Z} {f : Y ⟶ T} {g : Z ⟶ T}
    (h : IsPullback s t f g) [Epi g] : h.shortComplex'.ShortExact := by
  refine ShortComplex.ShortExact.mk' h.exact_shortComplex' h.mono_shortComplex'_f ?_
  have e : (-biprod.inr) ≫ biprod.desc f (-g) = g := by
    rw [Preadditive.neg_comp, biprod.inr_desc, neg_neg]
  have he := epi_of_epi_fac e
  exact he

end Exact

/-- On a complex of injective diagrams the matching Mayer–Vietoris
sequence is short exact. The last map is onto by extension from the
family of intersections to the new test. -/
public theorem matchingMayerVietoris_shortExact [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n)) :
    (matchingMayerVietoris a b p q sq K).ShortExact := by
  have : Epi (matchingAugmentation q K) :=
    epi_of_epi_f _ (fun n => matchingRestriction_epi q (K.X n))
  exact shortExact_of_pullback_epi (matchingPullback a b p q sq K)

/-- The first map on sections restricted from the base is the pair of
ordinary restrictions to the old family and the extra piece. -/
public theorem matchingMayerVietoris_augmentation [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i))
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    matchingAugmentation (addPiece a b) K ≫ (matchingMayerVietoris a b p q sq K).f =
      biprod.lift (matchingAugmentation a K) (K.asFunctor.map b) := by
  dsimp only [matchingMayerVietoris, CommSq.shortComplex'_f]
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, biprod.lift_fst]
    rfl
  · rw [Category.assoc, biprod.lift_snd, biprod.lift_snd]
    rfl

/-- A morphism of complexes of diagrams induces the indicated morphism
of Mayer–Vietoris sequences on all three terms. -/
@[expose] public def matchingMayerVietorisMap [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i)) (φ : K ⟶ L) :
    matchingMayerVietoris a b p q sq K ⟶ matchingMayerVietoris a b p q sq L where
  τ₁ := matchingComplexMap (addPiece a b) φ
  τ₂ := biprod.map (matchingComplexMap a φ) (testMap φ z)
  τ₃ := matchingComplexMap q φ
  comm₁₂ := by
    dsimp only [matchingMayerVietoris, CommSq.shortComplex'_f]
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc]
      exact (matchingReindex_naturality (addPiece a b) some φ).symm
    · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc]
      rfl
  comm₂₃ := by
    dsimp only [matchingMayerVietoris, CommSq.shortComplex'_g]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
      exact (matchingOverlap_naturality a b p q sq φ).symm
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, matchingAugmentation_naturality]

/-- The full sequence varies functorially with the complex, before
imposing termwise injectivity. -/
@[expose] public def matchingMayerVietorisFunctor [Epi b]
    (sq : ∀ i, IsPushout (a i) b (p i) (q i)) :
    CochainComplex (C ⥤ ModuleCat.{u} A) ℕ ⥤
      ShortComplex (CochainComplex (ModuleCat.{u} A) ℕ) where
  obj := matchingMayerVietoris a b p q sq
  map := matchingMayerVietorisMap a b p q sq
  map_id K := by
    apply ShortComplex.hom_ext
    · rfl
    · change biprod.map (𝟙 _) (𝟙 _) = 𝟙 _
      apply biprod.hom_ext <;> simp only [biprod.map_fst, biprod.map_snd,
        Category.comp_id, Category.id_comp]
    · rfl
  map_comp φ ψ := by
    apply ShortComplex.hom_ext
    · rfl
    · change biprod.map (matchingComplexMap a φ ≫ matchingComplexMap a ψ)
        (testMap φ z ≫ testMap ψ z) =
        biprod.map (matchingComplexMap a φ) (testMap φ z) ≫
        biprod.map (matchingComplexMap a ψ) (testMap ψ z)
      apply biprod.hom_ext <;> simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
        biprod.map_fst_assoc, biprod.map_snd_assoc]
    · rfl

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
