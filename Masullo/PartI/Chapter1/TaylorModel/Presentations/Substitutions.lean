module

public import Masullo.PartI.Chapter3.QDeRham.TranslationExamples
import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions_Imports

/-! §I.1.6.4. Finite presentations and substitutions over the completed base.

These computations use the Taylor model over Ŝ. The affine comparison
works with ordinary derived categories. The Habiro comparison and the
higher compatibilities of the completed structure sheaf require separate
arguments. -/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory SimplexCategory
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

section Presentations
variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R')

/-- Paper: Definition I.1.6.4.1, p. 45. The completed coefficient algebra with the
scalar map of §I.1.4.2, before taking any colimit over generating sets. -/
@[expose] def coefficient : CommAlgCat.{0} Sh :=
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  letI := Y.completedBaseMap.toAlgebra
  CommAlgCat.of Sh Y.HLimit

/-- Paper: Definition I.1.6.4.1, p. 45. Every simplex operator preserves the completed scalars. -/
theorem blockMap_scalars {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (s : Sh) :
    U.blockMap f (algebraMap Sh (coefficient (U.blocks a)) s) =
      algebraMap Sh (coefficient (U.blocks b)) s := by
  let B := U.blocks a
  let C := U.blocks b
  let g := (B.exists_rename C (ToricPresentation.blockIndex f) (U.blockIndex_eval f)).choose
  exact RingHom.congr_fun (B.toPresentation.localCompletedMap_overBase C.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ g) s

/-- Paper: Definition I.1.6.4.1, p. 45. The §I.1.7.1 cosimplicial coefficient algebra with
its canonical action of the completed base in every degree. -/
@[expose] def finiteCech : SimplexCategory ⥤ CommAlgCat.{0} Sh where
  obj a := coefficient (U.blocks a.len)
  map {a b} f := CommAlgCat.ofHom (R := Sh) (X := (coefficient (U.blocks a.len) : Type))
    (Y := (coefficient (U.blocks b.len) : Type))
    (show coefficient (U.blocks a.len) →ₐ[Sh] coefficient (U.blocks b.len) from
      { (U.blockMap f.toOrderHom).toRingHom with commutes' := blockMap_scalars U _ })
  map_id a := by ext x; exact DFunLike.congr_fun (U.blockMap_id a.len) x
  map_comp f g := by ext x; exact DFunLike.congr_fun (U.blockMap_comp f.toOrderHom g.toOrderHom) x

section

open TauCeti

local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

-- Testing at the zero section isolates compatibility with the ambient lambda structures.
private def zeroPresentation {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) : ToricPresentation n S where
  toAmbient := D.toAmbient
  indSmooth := D.indSmooth
  smooth := inferInstance
  ε := MvPolynomial.aeval fun _ => 0
  onto := Function.RightInverse.surjective (fun s => AlgHom.commutes _ s)
  toric := D.toric

private theorem specializedKernel {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {algebraMap S T h})).comp D.ε.toRingHom) =
      D.J ⊔ Ideal.span {algebraMap S P[n] h} := by
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  have hm : (Ideal.span {algebraMap S P[n] h}).map D.ε.toRingHom =
      Ideal.span {algebraMap S T h} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : T => Ideal.span ({x} : Set T)) (D.ε.commutes h)
  rw [← hm, Ideal.comap_map_of_surjective D.ε.toRingHom D.onto, sup_comm]
  rfl

private theorem presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {D : ToricPresentation n T} {E : ToricPresentation m T'}
    {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem presentationMap_comp_apply {n m l : ℕ} {T T' T'' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [CommRing T''] [Algebra S T'']
    {D : ToricPresentation n T} {E : ToricPresentation m T'} {F : ToricPresentation l T''}
    (g : PresentationMap D.toAmbient D.J E.toAmbient E.J)
    (g' : PresentationMap E.toAmbient E.J F.toAmbient F.J) (x : P[n]) :
    (g'.comp g).toRingHom x = g'.toRingHom (g.toRingHom x) := by
  change (g'.toPreLambdaHom.comp g.toPreLambdaHom).toRingHom x = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]

private theorem exists_specializedRename (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J,
      g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom := by
  let F := MvPolynomial.rename v (R := S)
  let π := (Ideal.Quotient.mk (Ideal.span {algebraMap S R h})).comp U.ε.toRingHom
  let π' := (Ideal.Quotient.mk (Ideal.span {algebraMap S R' h})).comp V.ε.toRingHom
  have he : f.comp π = π'.comp F.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · have hq (T : Type) [CommRing T] [Algebra S T] :
            Ideal.Quotient.mk (Ideal.span {algebraMap S T h}) (algebraMap S T Polynomial.X) = 1 := by
          apply sub_eq_zero.mp
          rw [← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_one (algebraMap S T), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          π, π', ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hq, map_one]
    · intro i
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        F, π, π', MvPolynomial.rename_X]
        using hv i
  obtain ⟨g, hg⟩ := (zeroPresentation U).exists_rename (zeroPresentation V) v
    (fun i => by
      change (MvPolynomial.aeval (fun _ : Fin k => (0 : S))) (MvPolynomial.X (v i)) =
        (MvPolynomial.aeval (fun _ : Fin e => (0 : S))) (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X])
  refine ⟨{ toPreLambdaHom := g.toPreLambdaHom, over := g.over, carries := ?_ }, hg⟩
  intro x hx
  change g.toRingHom x ∈ V.J ⊔ Ideal.span {algebraMap S P[k] h}
  rw [← specializedKernel U] at hx
  rw [← specializedKernel V, RingHom.mem_ker, RingHom.congr_fun hg]
  exact (RingHom.congr_fun he x).symm.trans
    ((congrArg f (RingHom.mem_ker.mp hx)).trans (map_zero f))

private def coefficientMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    coefficient U ⟶ coefficient V :=
  CommAlgCat.ofHom (R := Sh) (X := (coefficient U : Type)) (Y := (coefficient V : Type))
    (show coefficient U →ₐ[Sh] coefficient V from
      { U.localCompletedMap V.toPresentation poly poly g with
        commutes' := RingHom.congr_fun
          (U.toPresentation.localCompletedMap_overBase V.toPresentation poly poly g) })

private theorem localMap_residue (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : U.coeff) (r : ℕ) (y : completed (U.toAmbient.Bf U.J))
    (hy : x.val r = Ideal.Quotient.mk _ y) :
    ((coefficientMap U V g) x : V.coeff).val r = Ideal.Quotient.mk _ (g.completedMap y) := by
  have hm : ((coefficientMap U V g) x : V.coeff).val r =
      Ideal.quotientMap _ g.completedMap (U.local_map_H V.toPresentation poly poly g r)
        (x.val r) := rfl
  rw [hm, hy]
  rfl

private theorem coefficientMap_comp {l : ℕ} {R'' : Type} [CommRing R''] [Algebra S R'']
    (W : ToricPresentation l R'') (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g' : PresentationMap V.toAmbient V.J W.toAmbient W.J) :
    coefficientMap U V g ≫ coefficientMap V W g' = coefficientMap U W (g'.comp g) := by
  ext x
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((x : U.coeff).val r)
  exact (localMap_residue V W g' (coefficientMap U V g x) r _
    (localMap_residue U V g x r y hy.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (completedMap_comp g' g) y).symm).trans
      (localMap_residue U W (g'.comp g) x r y hy.symm).symm)

private def simplexPresentationMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    PresentationMap (U.blocks a).toAmbient (U.blocks a).J (U.blocks b).toAmbient (U.blocks b).J :=
  ((U.blocks a).exists_rename (U.blocks b) (ToricPresentation.blockIndex f)
    (U.blockIndex_eval f)).choose

private theorem simplexPresentationMap_ringHom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    (simplexPresentationMap U f).toRingHom =
      (MvPolynomial.rename (ToricPresentation.blockIndex f) (R := S)).toRingHom :=
  ((U.blocks a).exists_rename (U.blocks b) (ToricPresentation.blockIndex f)
    (U.blockIndex_eval f)).choose_spec

private def blockLabels (v : Fin e → Fin k) (a : ℕ) (t : Fin ((a + 1) * e)) :
    Fin ((a + 1) * k) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)

private theorem blockLabels_comp {l : ℕ} (v : Fin e → Fin k) (w : Fin k → Fin l) (a : ℕ) :
    blockLabels (w ∘ v) a = blockLabels w a ∘ blockLabels v a := by
  funext t
  simp only [Function.comp_apply, blockLabels, Equiv.symm_apply_apply]

private theorem exists_blockRename (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : ℕ) :
    ∃ g : PresentationMap (U.blocks a).toAmbient (U.blocks a).J
      (V.blocks a).toAmbient (V.blocks a).J,
      g.toRingHom = (MvPolynomial.rename (blockLabels v a) (R := S)).toRingHom := by
  apply exists_specializedRename (U.blocks a) (V.blocks a) f
  intro t
  simpa only [ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X,
    blockLabels, Equiv.symm_apply_apply] using hv (finProdFinEquiv.symm t).2

end

/-- Paper: Lemma I.1.6.4.2, p. 45. A map of labels compatible after specialization
acts on the actual completed coefficients by the §I.1.4.2 maps of presentations.
The same relabelling is made in every block, including when two labels coincide. -/
theorem exists_substitution (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    ∃! η : finiteCech U ⟶ finiteCech V, ∀ a : SimplexCategory,
      let B := U.blocks a.len
      let C := V.blocks a.len
      let labels := fun t : Fin ((a.len+1)*e) =>
        let ji := finProdFinEquiv.symm t
        finProdFinEquiv (ji.1, v ji.2)
      ∃ g : PresentationMap B.toAmbient B.J C.toAmbient C.J,
        g.toRingHom = (MvPolynomial.rename labels (R := S)).toRingHom ∧
        (η.app a).hom.toRingHom =
          B.localCompletedMap C.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ g := by
  let g (a : ℕ) := (exists_blockRename U V f v hv a).choose
  have hg (a : ℕ) : (g a).toRingHom = (MvPolynomial.rename (blockLabels v a) (R := S)).toRingHom :=
    (exists_blockRename U V f v hv a).choose_spec
  let η : finiteCech U ⟶ finiteCech V :=
    { app := fun a => coefficientMap (U.blocks a.len) (V.blocks a.len) (g a.len)
      naturality := by
        intro a b j
        let u := simplexPresentationMap U j.toOrderHom
        let w := simplexPresentationMap V j.toOrderHom
        change coefficientMap _ _ u ≫ coefficientMap _ _ (g b.len) =
          coefficientMap _ _ (g a.len) ≫ coefficientMap _ _ w
        rw [coefficientMap_comp, coefficientMap_comp]
        congr 1
        apply presentationMap_ext
        apply RingHom.ext
        intro x
        simp only [presentationMap_comp_apply, hg, u, w, simplexPresentationMap_ringHom]
        have hlabels : blockLabels v b.len ∘ ToricPresentation.blockIndex j.toOrderHom =
            ToricPresentation.blockIndex j.toOrderHom ∘ blockLabels v a.len := by
          funext t
          simp only [Function.comp_apply, blockLabels, ToricPresentation.blockIndex,
            Equiv.symm_apply_apply]
        have hrename :
            (MvPolynomial.rename (blockLabels v b.len) (R := S)).comp
              (MvPolynomial.rename (ToricPresentation.blockIndex j.toOrderHom)) =
            (MvPolynomial.rename (ToricPresentation.blockIndex j.toOrderHom)).comp
              (MvPolynomial.rename (blockLabels v a.len)) := by
          rw [MvPolynomial.rename_comp_rename, MvPolynomial.rename_comp_rename, hlabels]
        exact DFunLike.congr_fun hrename x }
  refine ⟨η, fun a => ⟨g a.len, hg a.len, rfl⟩, fun ξ hξ => ?_⟩
  apply NatTrans.ext
  funext a
  obtain ⟨g', hg', he⟩ := hξ a
  have heq : g' = g a.len := presentationMap_ext (hg'.trans (hg a.len).symm)
  subst g'
  apply CommAlgCat.hom_ext
  exact AlgHom.toRingHom_injective he

/-- Paper: Lemma I.1.6.4.2, p. 45. The specified natural transformation of completed
algebras induced by a map on special-fibre values. -/
def substitution (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) : finiteCech U ⟶ finiteCech V :=
  (exists_substitution U V f v hv).exists.choose

/-- Paper: Lemma I.1.6.4.2, p. 45. In every simplicial degree the specified substitution
is the §I.1.4.2 map of completed coefficients induced by the blockwise relabelling. -/
theorem substitution_spec (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : SimplexCategory) :
    let B := U.blocks a.len
    let C := V.blocks a.len
    let labels := fun t : Fin ((a.len+1)*e) =>
      let ji := finProdFinEquiv.symm t
      finProdFinEquiv (ji.1, v ji.2)
    ∃ g : PresentationMap B.toAmbient B.J C.toAmbient C.J,
      g.toRingHom = (MvPolynomial.rename labels (R := S)).toRingHom ∧
      ((substitution U V f v hv).app a).hom.toRingHom =
        B.localCompletedMap C.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ g :=
  (exists_substitution U V f v hv).exists.choose_spec a

section

local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

private theorem substitution_app (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (a : SimplexCategory) :
    ∃ g : PresentationMap (U.blocks a.len).toAmbient (U.blocks a.len).J
      (V.blocks a.len).toAmbient (V.blocks a.len).J,
      g.toRingHom = (MvPolynomial.rename (blockLabels v a.len) (R := S)).toRingHom ∧
      (substitution U V f v hv).app a = coefficientMap (U.blocks a.len) (V.blocks a.len) g := by
  obtain ⟨g, hg, he⟩ := (exists_substitution U V f v hv).exists.choose_spec a
  exact ⟨g, hg, CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)⟩

private theorem coefficientMap_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) :
    coefficientMap U V g (U.polynomial x) = V.polynomial (g.toRingHom x) := by
  let X := OrderRing.localD U.toPresentation poly
  let Y := OrderRing.localD V.toPresentation poly
  have hm : g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom x) := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    have hx : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x =
        toCompletion _ (U.toAmbient.includeFraction U.J p
          (algebraMap P[e] (U.toAmbient.Ef U.J p) x)) := by
      rw [AlgHom.commutes, AlgHom.commutes]
    have hg : (⟨g.localized p (algebraMap P[e] (U.toAmbient.Ef U.J p) x),
        g.maps_fraction p (algebraMap P[e] (U.toAmbient.Ef U.J p) x)⟩ : V.toAmbient.Ef V.J p) =
        algebraMap P[k] (V.toAmbient.Ef V.J p) (g.toRingHom x) := by
      apply Subtype.ext
      exact IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
        (g.maps_denoms p) x
    rw [hx, g.completedMap_apply p, hg, AlgHom.commutes, AlgHom.commutes]
  exact (X.HSystem.map_of Y.HSystem g.completedMap id monotone_id
    (U.local_map_H V.toPresentation poly poly g) _).trans (congrArg Y.HSystem.of hm)

end

/-- Paper: Lemma I.1.6.4.2, p. 45. Substitution sends every block generator to its
labelled image in the same block. -/
theorem substitution_X (f : red(R) →+* red(R')) (v : Fin e → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i))))
    (a : ℕ) (j : Fin (a+1)) (i : Fin e) :
    ((substitution U V f v hv).app ⦋a⦌)
      ((U.blocks a).polynomial (MvPolynomial.X (finProdFinEquiv (j,i)))) =
      (V.blocks a).polynomial (MvPolynomial.X (finProdFinEquiv (j,v i))) := by
  obtain ⟨g, hg, he⟩ := substitution_app U V f v hv ⦋a⦌
  let x : MvPolynomial (Fin ((a + 1) * e)) S := MvPolynomial.X (finProdFinEquiv (j, i))
  have h₁ := congrArg (fun m : coefficient (U.blocks a) ⟶ coefficient (V.blocks a) =>
    m ((U.blocks a).polynomial x)) he
  refine h₁.trans ((coefficientMap_polynomial (U.blocks a) (V.blocks a) g x).trans ?_)
  rw [hg]
  simp only [x, len_mk, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
    blockLabels, Equiv.symm_apply_apply]
  rfl

end Presentations

/-- Paper: Definition I.1.6.4.1, p. 45. Smooth integral algebras, with every ring
map as a morphism of the full subcategory. -/
@[expose] def smoothRings : ObjectProperty CommRingCat.{0} := fun A => Algebra.Smooth ℤ A

/-- Paper: Definition I.1.6.4.1, p. 45. The indexing poset consists of all finite
subsets whose integral subalgebra is the entire ring. -/
@[expose] def generatingSets (A : CommRingCat.{0}) : Set (Finset A) :=
  {V | Algebra.adjoin ℤ (V : Set A) = ⊤}

variable (A : smoothRings.FullSubcategory)

/-- Paper: Definition I.1.6.4.1, p. 45. Every smooth algebra has a finite generating
set, and any two such sets have a common enlargement. -/
theorem generatingSets_filtered : IsFiltered (generatingSets A.obj) := by
  classical
  let _ : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨v, hv⟩ := (inferInstance : Algebra.FiniteType ℤ A.obj).out
  refine { nonempty := ⟨⟨v, hv⟩⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro V W
    have hle : V.val ⊆ V.val ∪ W.val := Finset.subset_union_left
    let Z : generatingSets A.obj := ⟨V.val ∪ W.val,
      top_unique (V.property.symm.trans_le (Algebra.adjoin_mono hle))⟩
    exact ⟨Z, homOfLE hle, homOfLE Finset.subset_union_right, trivial⟩
  · intro V W f g
    exact ⟨W, 𝟙 W, Subsingleton.elim _ _⟩

/-- Paper: Definition I.1.6.4.1, p. 45. The constant lift has the finite toric
presentation evaluating each variable at one tensor its indexing element. -/
theorem exists_stage (V : generatingSets A.obj) :
    ∃ U : ToricPresentation V.val.card (S ⊗[ℤ] A.obj), ∀ i,
      U.ε (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] ((V.val.equivFin.symm i).val : A.obj) := by
  classical
  let _ : Algebra.Smooth ℤ A.obj := A.property
  let ε := MvPolynomial.aeval (R := S)
    (fun i : Fin V.val.card => (1 : S) ⊗ₜ[ℤ] (V.val.equivFin.symm i).val)
  have hr (x : A.obj) : (1 : S) ⊗ₜ[ℤ] x ∈ ε.range := by
    let D := (ε.range.restrictScalars ℤ).comap
      (Algebra.TensorProduct.includeRight : A.obj →ₐ[ℤ] S ⊗[ℤ] A.obj)
    have hle : Algebra.adjoin ℤ (V.val : Set A.obj) ≤ D := by
      apply Algebra.adjoin_le
      intro y hy
      let i := V.val.equivFin ⟨y, hy⟩
      refine ⟨MvPolynomial.X i, ?_⟩
      show ε (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] y
      simp only [ε, MvPolynomial.aeval_X, i, Equiv.symm_apply_apply]
    exact hle (eq_top_iff.mp V.property (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℤ A.obj)))
  have hε : Function.Surjective ε := by
    intro z
    show z ∈ ε.range
    induction z using TensorProduct.inductionOn with
    | tmul p x =>
      have hx : p ⊗ₜ[ℤ] x = algebraMap S (S ⊗[ℤ] A.obj) p * (1 ⊗ₜ[ℤ] x) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, Algebra.algebraMap_self_apply]
      exact hx.symm ▸ ε.range.mul_mem (ε.range.algebraMap_mem p) (hr x)
    | add z w hz hw => exact ε.range.add_mem hz hw
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval (inferInstance : Algebra.Smooth S _) ε hε
  exact ⟨U, fun i => (DFunLike.congr_fun hU (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)⟩

/-- Paper: Definition I.1.6.4.1, p. 45. The toric presentation indexed by a
generating set. Its enumeration only identifies the variables with a finite ordinal. -/
def stage (V : generatingSets A.obj) : ToricPresentation V.val.card (S ⊗[ℤ] A.obj) :=
  (exists_stage A V).choose

/-- Paper: Definition I.1.6.4.1, p. 45. The chosen stage presentation evaluates each
variable at one tensor its indexing element (the constant lift of the label). -/
theorem stage_eval (V : generatingSets A.obj) (i : Fin V.val.card) :
    (stage A V).ε (MvPolynomial.X i) = (1 : S) ⊗ₜ[ℤ] ((V.val.equivFin.symm i).val : A.obj) :=
  (exists_stage A V).choose_spec i

/-- Paper: Definition I.1.6.4.1, p. 45. Evaluation in the special fibre of the
constant lift sends a pure tensor to the product after setting q equal to one. -/
theorem exists_fiberEquiv :
    ∃! φ : red(S ⊗[ℤ] A.obj) ≃+* A.obj, ∀ (p : S) (x : A.obj),
      φ (Ideal.Quotient.mk _ (p ⊗ₜ[ℤ] x)) = Polynomial.eval 1 p • x := by
  let I : Ideal S := Ideal.span {h}
  have hI : Ideal.span {algebraMap S (S ⊗[ℤ] A.obj) h} =
      I.map (algebraMap S (S ⊗[ℤ] A.obj)) := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  have hX : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    simp only [I, h, Polynomial.C_1]
  let e : (S ⧸ I) ≃ₐ[ℤ] ℤ :=
    (Ideal.quotientEquivAlgOfEq ℤ hX).trans (Polynomial.quotientSpanXSubCAlgEquiv 1)
  let E := (Ideal.quotEquivOfEq hI).trans
    ((Algebra.TensorProduct.quotientTensorEquiv (R := ℤ) ℤ A.obj S I).symm.toRingEquiv.trans
      ((Algebra.TensorProduct.congr e (AlgEquiv.refl : A.obj ≃ₐ[ℤ] A.obj)).toRingEquiv.trans
        (Algebra.TensorProduct.lid ℤ A.obj).toRingEquiv))
  have hE (p : S) (x : A.obj) :
      E (Ideal.Quotient.mk _ (p ⊗ₜ[ℤ] x)) = Polynomial.eval 1 p • x := by
    simp only [E, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, AlgEquiv.coe_toRingEquiv,
      Algebra.TensorProduct.quotientTensorEquiv_symm_apply_tmul,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
      AlgEquiv.coe_refl, id_eq, Algebra.TensorProduct.lid_tmul,
      e, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Polynomial.quotientSpanXSubCAlgEquiv_mk]
  refine ⟨E, hE, fun F hF => ?_⟩
  apply RingEquiv.ext
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul p x => exact (hF p x).trans (hE p x).symm
  | add z w hz hw => simp only [map_add, ← hz, ← hw]

/-- Paper: Definition I.1.6.4.1, p. 45. The special fibre of the constant lift
identified with the labelled algebra via evaluation. -/
def fiberEquiv : red(S ⊗[ℤ] A.obj) ≃+* A.obj := (exists_fiberEquiv A).exists.choose

/-- Paper: Definition I.1.6.4.1, p. 45. The label of a variable in the chosen
finite presentation recovers the indexing element in the special fibre. -/
theorem stage_label (V : generatingSets A.obj) (i : Fin V.val.card) :
    fiberEquiv A (Ideal.Quotient.mk _ ((stage A V).ε (MvPolynomial.X i))) =
      (V.val.equivFin.symm i).val := by
  rw [show (stage A V).ε (MvPolynomial.X i) =
    (1 : S) ⊗ₜ[ℤ] (V.val.equivFin.symm i).val from (exists_stage A V).choose_spec i]
  have he : fiberEquiv A (Ideal.Quotient.mk _
      ((1 : S) ⊗ₜ[ℤ] (V.val.equivFin.symm i).val)) =
      Polynomial.eval 1 (1 : S) • (V.val.equivFin.symm i).val :=
    (exists_fiberEquiv A).exists.choose_spec _ _
  simpa only [Polynomial.eval_one, one_zsmul] using he

variable {A} {B : smoothRings.FullSubcategory}

/-- Paper: Definition I.1.6.4.1, p. 45. One can enlarge a target generating set
to accommodate every image label, also when several labels have the same image. -/
theorem exists_targetStage (f : A ⟶ B) (V : generatingSets A.obj) :
    ∃ W : generatingSets B.obj, ∀ x ∈ V.val, f.hom.hom x ∈ W.val := by
  classical
  let _ := generatingSets_filtered B
  obtain ⟨W⟩ := IsFiltered.nonempty (C := generatingSets B.obj)
  let Z : Finset B.obj := W.val ∪ V.val.image f.hom.hom
  have hle : (W.val : Set B.obj) ⊆ (Z : Set B.obj) := Finset.subset_union_left
  refine ⟨⟨Z, top_unique (W.property.symm.trans_le (Algebra.adjoin_mono hle))⟩, ?_⟩
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem f.hom.hom hx)

/-- Paper: Definition I.1.6.4.1, p. 45. Relabel each coordinate by its image under
the given algebra map, as an index in an enlarged target generating set. -/
@[expose] def labelMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) : Fin W.val.card :=
  let x := V.val.equivFin.symm i
  W.val.equivFin ⟨f.hom.hom x.val, hw x.val x.property⟩

section

private theorem labelMap_value (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) :
    (W.val.equivFin.symm (labelMap f V W hw i)).val = f.hom.hom (V.val.equivFin.symm i).val :=
  let x := V.val.equivFin.symm i
  congrArg Subtype.val (W.val.equivFin.symm_apply_apply ⟨f.hom.hom x.val, hw x.val x.property⟩)

end

/-- Paper: Definition I.1.6.4.1, p. 45. The map of special fibres and the map of
variable labels give the same evaluation. -/
theorem labelMap_eval (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) :
    let φ := (fiberEquiv B).symm.toRingHom.comp (f.hom.hom.comp (fiberEquiv A).toRingHom)
    φ (Ideal.Quotient.mk _ ((stage A V).ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ ((stage B W).ε (MvPolynomial.X (labelMap f V W hw i))) := by
  change (fiberEquiv B).symm
    (f.hom.hom (fiberEquiv A (Ideal.Quotient.mk _ ((stage A V).ε (MvPolynomial.X i))))) =
    Ideal.Quotient.mk _ ((stage B W).ε (MvPolynomial.X (labelMap f V W hw i)))
  apply (fiberEquiv B).injective
  rw [(fiberEquiv B).apply_symm_apply, stage_label, stage_label]
  exact (labelMap_value f V W hw i).symm

/-- Paper: Definition I.1.6.4.1, p. 45. Substitution corresponding to an algebra
map and a target generating set containing the images of the source labels. -/
@[expose] def stageMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) : finiteCech (stage A V) ⟶ finiteCech (stage B W) :=
  substitution _ _ _ (labelMap f V W hw) (labelMap_eval f V W hw)

section

private theorem stageMap_app (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (a : SimplexCategory) :
    let D := (stage A V).blocks a.len
    let E := (stage B W).blocks a.len
    ∃ g : PresentationMap D.toAmbient D.J E.toAmbient E.J,
      g.toRingHom = (MvPolynomial.rename (blockLabels (labelMap f V W hw) a.len) (R := S)).toRingHom ∧
      (stageMap f V W hw).app a = coefficientMap D E g :=
  substitution_app _ _ _ _ _ a

private theorem coefficientMap_id {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) :
    coefficientMap D D (PresentationMap.id D.toAmbient D.J) = 𝟙 (coefficient D) := by
  ext x
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((x : D.coeff).val r)
  exact (localMap_residue D D (PresentationMap.id D.toAmbient D.J) x r y hy.symm).trans
    ((congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (completedMap_id _ _) y)).trans hy)

end

/-- Paper: Lemma I.1.6.4.2, p. 45. Identity substitution acts identically on the
entire completed cosimplicial algebra. -/
theorem stageMap_id (V : generatingSets A.obj) :
    stageMap (𝟙 A) V V (fun _ hx => hx) = 𝟙 _ := by
  have hl : labelMap (𝟙 A) V V (fun _ hx => hx) = id := by
    funext i
    change V.val.equivFin (V.val.equivFin.symm i) = i
    exact Equiv.apply_symm_apply _ _
  apply NatTrans.ext
  funext a
  obtain ⟨g, hg, he⟩ := stageMap_app (𝟙 A) V V (fun _ hx => hx) a
  refine he.trans ?_
  have hgid : g = PresentationMap.id _ _ := by
    apply presentationMap_ext
    rw [hg, hl]
    have hlabels : blockLabels (id : Fin V.val.card → _) a.len = id := by
      funext t
      simp only [blockLabels, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hlabels, MvPolynomial.rename_id]
    apply RingHom.ext
    intro x
    change x = TauCeti.PreLambdaHom.id _ x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  exact (congrArg (coefficientMap _ _) hgid).trans (coefficientMap_id _)

/-- Paper: Lemma I.1.6.4.2, p. 45. Composed substitutions agree on the entire
completed algebra in every degree. -/
theorem stageMap_comp {C : smoothRings.FullSubcategory} (f : A ⟶ B) (g : B ⟶ C)
    (V : generatingSets A.obj) (W : generatingSets B.obj) (Z : generatingSets C.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (hz : ∀ y ∈ W.val, g.hom.hom y ∈ Z.val) :
    stageMap f V W hw ≫ stageMap g W Z hz =
      stageMap (f ≫ g) V Z (fun x hx => hz _ (hw x hx)) := by
  have hl : labelMap (f ≫ g) V Z (fun x hx => hz _ (hw x hx)) =
      labelMap g W Z hz ∘ labelMap f V W hw := by
    funext i
    apply Z.val.equivFin.symm.injective
    apply Subtype.ext
    rw [Function.comp_apply, labelMap_value, labelMap_value, labelMap_value]
    rfl
  apply NatTrans.ext
  funext a
  rw [NatTrans.comp_app]
  obtain ⟨u, hu, eu⟩ := stageMap_app f V W hw a
  obtain ⟨v, hv, ev⟩ := stageMap_app g W Z hz a
  obtain ⟨w, hw', ew⟩ := stageMap_app (f ≫ g) V Z (fun x hx => hz _ (hw x hx)) a
  refine (congrArg₂ (· ≫ ·) eu ev).trans ((coefficientMap_comp _ _ _ _ _).trans ?_)
  refine (congrArg (coefficientMap _ _) ?_).trans ew.symm
  apply presentationMap_ext
  apply RingHom.ext
  intro x
  rw [presentationMap_comp_apply, hv, hu, hw', hl]
  rw [blockLabels_comp, ← MvPolynomial.rename_comp_rename]
  rfl

/-- Paper: Definition I.1.6.4.1, p. 45. The diagram over inclusions of finite generating sets. -/
@[expose] def stages (A : smoothRings.FullSubcategory) :
    generatingSets A.obj ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Sh) where
  obj V := finiteCech (stage A V)
  map {V W} i := stageMap (𝟙 A) V W (fun _ hx => leOfHom i hx)
  map_id V := stageMap_id V
  map_comp {V W Z} i j := by
    simpa only [Category.comp_id] using (stageMap_comp (𝟙 A) (𝟙 A) V W Z
      (fun _ hx => leOfHom i hx) (fun _ hy => leOfHom j hy)).symm

section

open scoped Pointwise

local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

-- The first factorial quotient carries the augmentation to the ordinary special fibre.
private def coefficientAug {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) : coefficient D →+* red(T) :=
  let Y := OrderRing.localD D.toPresentation poly
  let aug := D.toPresentation.localAugmentation poly
  have hker : Y.H 1 ≤ RingHom.ker aug := by
    intro x hx
    have hp : Y.rho x ∈ (pdSystem D.specialEnvelope.object.dividedPowers).level 1 := hx.2
    change Y.rho x ∈ ((Nat.factorial 1 : D.specialEnvelope.object) •
      D.specialEnvelope.object.dividedPowers.pdFiltration 1 : Ideal D.specialEnvelope.object) at hp
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at hp
    exact D.specialAug_spec.2 hp
  let proj := (Pi.evalRingHom _ 1).comp Y.HSystem.limit.subtype
  (Ideal.quotEquivOfEq (pow_one (Ideal.span {algebraMap S T h}))).toRingHom.comp
    ((Ideal.Quotient.lift (Y.H 1) aug (fun _ hx => RingHom.mem_ker.mp (hker hx))).comp proj)

private theorem coefficientAug_polynomial {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) (x : P[n]) :
    coefficientAug D (D.polynomial x) = Ideal.Quotient.mk _ (D.ε x) := by
  let B := completed (D.toAmbient.Bf D.J)
  have ha : D.localAugmentation poly (algebraMap P[n] B x) =
      Ideal.Quotient.mk _ (D.ε x) := by
    obtain ⟨E, hE⟩ := D.toPresentation.localRho_factors poly
    change D.specialAug (D.localRho poly (algebraMap P[n] B x)) = _
    rw [hE, RingHom.comp_apply]
    have he : E.toRingEquiv.toRingHom (reduction B 1 (algebraMap P[n] B x)) =
        algebraMap P[n] D.C x := E.commutes x
    exact (congrArg D.specialAug he).trans (RingHom.congr_fun D.specialAug_spec.1 x)
  exact (congrArg (Ideal.quotEquivOfEq (pow_one (Ideal.span {algebraMap S T h}))) ha).trans rfl

private theorem completedScalar_of {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) (p : S) :
    algebraMap Sh (coefficient D) (algebraMap S Sh p) =
      D.polynomial (algebraMap S P[n] p) := by
  let B := D.toAmbient.Bf D.J
  let Y := OrderRing.localD D.toPresentation poly
  let f := ((algebraMap P[n] B).comp (algebraMap S P[n])).toIntAlgHom
  have hf : Ideal.span {h} ≤ (Ideal.span {parameter B}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  have he := AdicCompletion.mapₐ_of f hf p
  exact (congrArg Y.HSystem.of he).trans
    (congrArg Y.HSystem.of ((toCompletion B).commutes (algebraMap S P[n] p)))

private theorem coefficientAug_scalar_rep {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) (s : Sh) :
    ∃ p : S, coefficientAug D (algebraMap Sh (coefficient D) s) =
      Ideal.Quotient.mk _ (algebraMap S T p) := by
  let I : Ideal S := Ideal.span {h}
  let F := (coefficientAug D).comp (algebraMap Sh (coefficient D))
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I s)
  have hk : I.map (algebraMap S Sh) ≤ RingHom.ker F := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    change coefficientAug D (algebraMap Sh (coefficient D) (algebraMap S Sh h)) = 0
    rw [completedScalar_of, coefficientAug_polynomial, AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : s - algebraMap S Sh p ∈ I.map (algebraMap S Sh) := by
    have hm := AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h)
    have hzero : s - algebraMap S Sh p ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
      apply RingHom.mem_ker.mpr
      change AdicCompletion.evalOneₐ I (s - algebraMap S Sh p) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hp.symm
    exact hm ▸ hzero
  have he : F s = F (algebraMap S Sh p) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (hk hs)
  have he' : F (algebraMap S Sh p) = Ideal.Quotient.mk _ (algebraMap S T p) := by
    change coefficientAug D (algebraMap Sh (coefficient D) (algebraMap S Sh p)) = _
    rw [completedScalar_of, coefficientAug_polynomial, AlgHom.commutes]
  exact ⟨p, he.trans he'⟩

private theorem stage_coordinate_nonconstant (L : smoothRings.FullSubcategory)
    (a : L.obj ≃+* Polynomial ℤ) (V : generatingSets L.obj) (i : Fin V.val.card)
    (hi : a (V.val.equivFin.symm i).val = Polynomial.X) :
    let D := (stage L V).blocks 0
    ∀ s : Sh, algebraMap Sh (coefficient D) s ≠
      D.polynomial (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))) := by
  intro D s hs
  obtain ⟨p, hp⟩ := coefficientAug_scalar_rep D s
  have he : fiberEquiv L (coefficientAug D (algebraMap Sh (coefficient D) s)) =
      Polynomial.eval 1 p • (1 : L.obj) := by
    rw [hp]
    exact (exists_fiberEquiv L).exists.choose_spec p 1
  have ht : fiberEquiv L (coefficientAug D
      (D.polynomial (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))))) =
      (V.val.equivFin.symm i).val := by
    rw [coefficientAug_polynomial]
    have hx : D.ε (MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))) =
        (stage L V).ε (MvPolynomial.X i) := by
      simp only [D, ToricPresentation.blocks_eval, ToricPresentation.blockEval,
        MvPolynomial.aeval_X, Equiv.symm_apply_apply]
    rw [hx, stage_label]
  have hEq := congrArg (fun x : coefficient D => fiberEquiv L (coefficientAug D x)) hs
  have hz := congrArg a (he.symm.trans (hEq.trans ht))
  rw [map_zsmul, map_one, hi, zsmul_one] at hz
  have h0 := congrArg (Polynomial.eval 0) hz
  have h1 := congrArg (Polynomial.eval 1) hz
  simp only [Polynomial.eval_intCast, Polynomial.eval_X] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

private theorem exists_line_stages :
    ∃ (L O : smoothRings.FullSubcategory) (a : L.obj ≃+* Polynomial ℤ)
      (b : O.obj ≃+* ℤ) (f : L ⟶ O) (V : generatingSets L.obj) (W : generatingSets O.obj)
      (_hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card),
      (∀ x, b (f.hom.hom x) = Polynomial.eval 0 (a x)) ∧
      a (V.val.equivFin.symm i).val = Polynomial.X := by
  classical
  let L : smoothRings.FullSubcategory := ⟨CommRingCat.of (Polynomial ℤ), by
    show Algebra.Smooth ℤ (Polynomial ℤ)
    exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ Unit)⟩
  let O : smoothRings.FullSubcategory := ⟨CommRingCat.of ℤ, by
    show Algebra.Smooth ℤ ℤ
    infer_instance⟩
  let f : L ⟶ O := ObjectProperty.homMk (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  let V : generatingSets L.obj := ⟨{Polynomial.X}, by
    show Algebra.adjoin ℤ (({Polynomial.X} : Finset (Polynomial ℤ)) : Set (Polynomial ℤ)) = ⊤
    simpa only [Finset.coe_singleton] using (Polynomial.adjoin_X (R := ℤ))⟩
  obtain ⟨W, hw⟩ := exists_targetStage f V
  let i : Fin V.val.card := V.val.equivFin ⟨Polynomial.X, Finset.mem_singleton_self _⟩
  have hi : (V.val.equivFin.symm i).val = Polynomial.X := by
    simp only [i, Equiv.symm_apply_apply]
  exact ⟨L, O, RingEquiv.refl _, RingEquiv.refl _, f, V, W, hw, i, fun _ => rfl, hi⟩

end

/-- Paper: Definition I.1.6.4.1, p. 45. On the integral line the generator t
has a nonconstant image on the completed stage, and evaluation t ↦ 0 gives a
substitution to a stage on the point containing its image. -/
theorem stage_line_witness :
    ∃ (A B : smoothRings.FullSubcategory) (a : A.obj ≃+* Polynomial ℤ)
      (b : B.obj ≃+* ℤ) (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
      (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card),
      (∀ x, b (f.hom.hom x) = Polynomial.eval 0 (a x)) ∧
      a (V.val.equivFin.symm i).val = Polynomial.X ∧
      let p := (stage A V).blocks 0
      let t := p.polynomial (MvPolynomial.X (finProdFinEquiv (0, i)))
      (∀ s : Sh, algebraMap Sh (coefficient p) s ≠ t) ∧
      ((stageMap f V W hw).app ⦋0⦌) t = ((stage B W).blocks 0).polynomial
        (MvPolynomial.X (finProdFinEquiv (0, labelMap f V W hw i))) := by
  obtain ⟨L, O, a, b, f, V, W, hw, i, hf, hi⟩ := exists_line_stages
  refine ⟨L, O, a, b, f, V, W, hw, i, hf, hi, stage_coordinate_nonconstant L a V i hi, ?_⟩
  exact substitution_X _ _ _ _ _ 0 0 i

end Masullo.ADII.Affine
