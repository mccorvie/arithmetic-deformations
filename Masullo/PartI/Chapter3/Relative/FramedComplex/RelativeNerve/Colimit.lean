module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve.Stages
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! The first line of Complete (I.3.5.4.2), p. 106. Form the colimit in
cosimplicial Habiro algebras. The induced maps are characterized by a formula
valid for *every* admissible target set. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}

open CategoryTheory.Limits

/-- Paper: Complete (I.3.5.4.2), p. 106. The relative nerve `F^•(E/A₀)`
before totalization and the two derived completions. -/
@[expose] def nerve (E : (smoothAlgebras R).FullSubcategory) :
    SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  colimit (stages F E)

/-- Paper: Complete (I.3.5.4.2), p. 106. The structure map of one stage. -/
@[expose] def inclusion (V : generators F E) : stage F V ⟶ nerve F E :=
  colimit.ι (stages F E) V

/-- Paper: Complete (I.3.5.4.2), p. 106. In degree `a` the nerve is
the filtered colimit of the individual completed envelopes. -/
def degreeIso (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    (nerve F E).obj a ≅ colimit (stages F E ⋙ (CategoryTheory.evaluation _ _).obj a) :=
  colimitObjIsoColimitCompEvaluation (stages F E) a

/-- Paper: Complete (I.3.5.4.2), p. 106. The degreewise identification
takes the stage maps to the cocone of envelopes. -/
theorem inclusion_degreeIso (V : generators F E) (a : SimplexCategory) :
    (inclusion F V).app a ≫ (degreeIso F E a).hom =
      colimit.ι (stages F E ⋙ (CategoryTheory.evaluation _ _).obj a) V :=
  colimitObjIsoColimitCompEvaluation_ι_app_hom (stages F E) V a

/-- Paper: Complete (I.3.5.4.2), p. 106. Transition along inclusion of
generators leaves the map into the nerve unchanged. -/
theorem transition_inclusion {V W : generators F E} (u : V ⟶ W) :
    stageMap F (𝟙 E) V W (fun _ hv => leOfHom u hv) ≫ inclusion F W = inclusion F V :=
  colimit.w (stages F E) u

section

private theorem enlarge_target (f : E ⟶ E') (V : generators F E)
    {W Z : generators F E'} (u : W ⟶ Z) (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) :
    stageMap F f V W hw ≫ inclusion F W =
      stageMap F f V Z (fun v hv => leOfHom u (hw v hv)) ≫ inclusion F Z := by
  have h := stageMap_comp F f (𝟙 E') V W Z hw (fun _ hy => leOfHom u hy)
  simp only [Category.comp_id] at h
  rw [← transition_inclusion F u, ← Category.assoc, h]

end

/-- Paper: Complete (I.3.5.4.2), p. 106. The substitution followed by
the colimit inclusion is independent of the target generating set. -/
theorem target_independent (f : E ⟶ E') (V : generators F E)
    (W Z : generators F E') (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val)
    (hz : ∀ v ∈ V.val, f.hom.hom v ∈ Z.val) :
    stageMap F f V W hw ≫ inclusion F W = stageMap F f V Z hz ≫ inclusion F Z := by
  let := generators_filtered F E'
  rw [enlarge_target F f V (IsFiltered.leftToMax W Z) hw,
    enlarge_target F f V (IsFiltered.rightToMax W Z) hz]

section

private theorem exists_map (f : E ⟶ E') :
    ∃ η : nerve F E ⟶ nerve F E', ∀ (V : generators F E) (W : generators F E')
      (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val),
      inclusion F V ≫ η = stageMap F f V W hw ≫ inclusion F W := by
  let W := fun V => (exists_target F f V).choose
  let hw := fun V => (exists_target F f V).choose_spec
  let c : Cocone (stages F E) :=
    { pt := nerve F E'
      ι :=
        { app := fun V => stageMap F f V (W V) (hw V) ≫ inclusion F (W V)
          naturality := by
            intro V V' i
            have h := stageMap_comp F (𝟙 E) f V V' (W V') (fun _ hv => leOfHom i hv) (hw V')
            simp only [Category.id_comp] at h
            erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc]
            exact (congrArg (· ≫ inclusion F (W V')) h).trans
              (target_independent F f V (W V') (W V)
                (fun v hv => hw V' v (leOfHom i hv)) (hw V)) } }
  refine ⟨colimit.desc (stages F E) c, ?_⟩
  intro V Z hz
  exact (colimit.ι_desc c V).trans (target_independent F f V (W V) Z (hw V) hz)

end

/-- Paper: Complete (I.3.5.4.2), p. 106. The induced morphism of
cosimplicial Habiro algebras. -/
def nerveMap (f : E ⟶ E') : nerve F E ⟶ nerve F E' := (exists_map F f).choose

/-- Paper: Complete (I.3.5.4.2), p. 106. Calculate the induced map using
any target stage containing the image labels. -/
theorem inclusion_nerveMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) :
    inclusion F V ≫ nerveMap F f = stageMap F f V W hw ≫ inclusion F W :=
  (exists_map F f).choose_spec V W hw

/-- Two maps out of the nerve agree if they agree after every stage inclusion. -/
theorem nerve_ext {D : SimplexCategory ⥤ CommAlgCat.{0} Habiro} {f g : nerve F E ⟶ D}
    (h : ∀ V : generators F E, inclusion F V ≫ f = inclusion F V ≫ g) : f = g :=
  colimit.hom_ext (F := stages F E) h

/-- Paper: Complete (I.3.5.4.2), p. 106. The identity acts trivially on the colimit. -/
theorem nerveMap_id (E : (smoothAlgebras R).FullSubcategory) :
    nerveMap F (𝟙 E) = 𝟙 _ := by
  apply nerve_ext
  intro V
  rw [inclusion_nerveMap F (𝟙 E) V V (fun _ hv => hv), stageMap_id,
    Category.id_comp, Category.comp_id]

/-- Paper: Complete (I.3.5.4.2), p. 106. Composition is computed by
two consecutive choices of enlarged target. -/
theorem nerveMap_comp (f : E ⟶ E') (g : E' ⟶ E'') :
    nerveMap F (f ≫ g) = nerveMap F f ≫ nerveMap F g := by
  apply nerve_ext
  intro V
  obtain ⟨W, hw⟩ := exists_target F f V
  obtain ⟨Z, hz⟩ := exists_target F g W
  rw [← Category.assoc, inclusion_nerveMap F f V W hw, Category.assoc,
    inclusion_nerveMap F g W Z hz, ← Category.assoc, stageMap_comp]
  exact inclusion_nerveMap F (f ≫ g) V Z (fun v hv => hz (f.hom.hom v) (hw v hv))

/-- Paper: Complete (I.3.5.4.2), p. 106, and ADII v1, proof of Theorem 9.3.1,
p. 26. The functorial relative nerve on smooth `R`-algebras with fixed frame `F`. -/
@[expose] def nerveFunctor :
    (smoothAlgebras R).FullSubcategory ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro) where
  obj := nerve F
  map := nerveMap F
  map_id := nerveMap_id F
  map_comp := nerveMap_comp F

variable {a b : SimplexCategory}

/-- Paper: Complete (I.3.5.4.2), p. 106. The map of the colimit evaluated
on an arbitrary element of a finite envelope. -/
theorem nerveMap_inclusion_apply (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (a : SimplexCategory)
    (x : (toric F V a).habiroEnvelope) :
    (nerveMap F f).app a ((inclusion F V).app a x) =
      (inclusion F W).app a ((stageMap F f V W hw).app a x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (inclusion_nerveMap F f V W hw) a) x

/-- Paper: Complete (I.3.5.4.2), p. 106. The simplex operator on any
representative is the finite operator followed by the inclusion. -/
theorem simplex_inclusion_apply (V : generators F E) (θ : a ⟶ b)
    (x : (toric F V a).habiroEnvelope) :
    (nerve F E).map θ ((inclusion F V).app a x) =
      (inclusion F V).app b ((stage F V).map θ x) :=
  ConcreteCategory.congr_hom ((inclusion F V).naturality θ).symm x

/-- Paper: Complete (I.3.5.4.2), p. 106. Enlarge a stage without changing
the element represented in the colimit. -/
theorem transition_inclusion_apply {V W : generators F E} (u : V ⟶ W)
    (a : SimplexCategory) (x : (toric F V a).habiroEnvelope) :
    (inclusion F W).app a (((stages F E).map u).app a x) = (inclusion F V).app a x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (transition_inclusion F u) a) x

/-- Paper: Complete (I.3.5.4.2), p. 106. The base object, obtained by
specializing to the smooth identity algebra. -/
@[expose] def baseObject (R : Type) [CommRing R] : (smoothAlgebras R).FullSubcategory :=
  ⟨CommAlgCat.of R R, smoothAlgebras_self R⟩

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The structural
arrow supplying the action of the base nerve. -/
@[expose] def fromBase (E : (smoothAlgebras R).FullSubcategory) : baseObject R ⟶ E :=
  ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.ofId R E.obj))

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The structural
map is natural in the smooth algebra. -/
theorem fromBase_comp (f : E ⟶ E') : fromBase E ≫ f = fromBase E' := by
  apply (smoothAlgebras R).ι.map_injective
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun r => f.hom.hom.commutes r

/-- Paper: Complete (I.3.5.4.2) and proof of Proposition I.3.5.4.1, p. 106.
The cosimplicial algebra for `R` acts naturally through `R → E`. -/
@[expose] def baseAction :
    (Functor.const _).obj (nerve F (baseObject R)) ⟶ nerveFunctor F where
  app E := nerveMap F (fromBase E)
  naturality E E' f := by
    change 𝟙 _ ≫ nerveMap F (fromBase E') = nerveMap F (fromBase E) ≫ nerveMap F f
    rw [Category.id_comp, ← nerveMap_comp, fromBase_comp]

section

private def elementsColimit (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    IsColimit ((forget (CommAlgCat.{0} Habiro)).mapCocone
      (((CategoryTheory.evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a).mapCocone
        (colimit.cocone (stages F E)))) := by
  let := generators_filtered F E
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ((CategoryTheory.evaluation SimplexCategory
      (CommAlgCat.{0} Habiro)).obj a) (colimit.isColimit (stages F E)))

end

/-- Paper: Complete (I.3.5.4.2), p. 106. Every element comes from an
actual finite envelope, including elements outside the image of polynomials. -/
theorem exists_representative (a : SimplexCategory) (x : (nerve F E).obj a) :
    ∃ (V : generators F E) (y : (toric F V a).habiroEnvelope),
      (inclusion F V).app a y = x :=
  Types.jointly_surjective _ (elementsColimit F E a) x

/-- Paper: Complete (I.3.5.4.2), p. 106. Representatives agree precisely
when they agree in a common enlargement. -/
theorem inclusion_eq_iff (V W : generators F E) (a : SimplexCategory)
    (x : (toric F V a).habiroEnvelope) (y : (toric F W a).habiroEnvelope) :
    (inclusion F V).app a x = (inclusion F W).app a y ↔
      ∃ (Z : generators F E) (u : V ⟶ Z) (v : W ⟶ Z),
        ((stages F E).map u).app a x = ((stages F E).map v).app a y := by
  let := generators_filtered F E
  exact Types.FilteredColimit.isColimit_eq_iff _ (elementsColimit F E a)
    (i := V) (j := W) (xi := x) (xj := y)

/-- Paper: Complete (I.3.5.4.2), p. 106. Any element can be used as a
label, regardless of whether it is already in the image of the frame. -/
theorem exists_label (v : E.obj) : ∃ V : generators F E, v ∈ V.val := by
  classical
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  refine ⟨⟨insert v V.val, ?_⟩, Finset.mem_insert_self _ _⟩
  have hv : Algebra.adjoin ℤ (Set.range (baseValue F E) ∪ (V.val : Set E.obj)) = ⊤ := V.property
  exact top_unique (hv.symm.trans_le (Algebra.adjoin_mono
    (Set.union_subset_union_right _ (Finset.subset_insert v V.val))))

/-- Paper: Complete (I.3.5.4.2), p. 106. The coordinate `Y_{j,v}` in
the colimit for an arbitrary element `v` of the smooth algebra. -/
def nerveY (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : E.obj) : (nerve F E).obj a :=
  let V := (exists_label F (E := E) v).choose
  (inclusion F V).app a
    (coefficient F V a (Y F V a j ⟨v, (exists_label F (E := E) v).choose_spec⟩))

/-- Paper: Complete (I.3.5.4.2), p. 106. Compute a coordinate using any
finite generating set containing the label. -/
theorem inclusion_Y (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) :
    (inclusion F V).app a (coefficient F V a (Y F V a j v)) = nerveY F E a j v.val := by
  let := generators_filtered F E
  let W := (exists_label F (E := E) v.val).choose
  let w : W.val := ⟨v.val, (exists_label F (E := E) v.val).choose_spec⟩
  apply (inclusion_eq_iff F V W a _ (coefficient F W a (Y F W a j w))).mpr
  refine ⟨_, IsFiltered.leftToMax V W, IsFiltered.rightToMax V W, ?_⟩
  rw [transition_Y, transition_Y]

/-- Paper: Complete (I.3.5.4.2), p. 106. On the colimit all algebra maps
use the same substitution, including maps taking values in `A₀`. -/
theorem nerveMap_Y (f : E ⟶ E') (a : SimplexCategory) (j : Fin (a.len + 1)) (v : E.obj) :
    (nerveMap F f).app a (nerveY F E a j v) = nerveY F E' a j (f.hom.hom v) := by
  obtain ⟨V, hv⟩ := exists_label F (E := E) v
  obtain ⟨W, hw⟩ := exists_target F f V
  rw [← inclusion_Y F V a j ⟨v, hv⟩, nerveMap_inclusion_apply F f V W hw, stageMap_Y,
    inclusion_Y]

/-- Paper: Complete (I.3.5.4.2), p. 106. All simplex maps, in particular
cofaces and codegeneracies, act on the copy number in the colimit. -/
theorem simplex_Y (E : (smoothAlgebras R).FullSubcategory) (θ : a ⟶ b)
    (j : Fin (a.len + 1)) (v : E.obj) :
    (nerve F E).map θ (nerveY F E a j v) = nerveY F E b (θ.toOrderHom j) v := by
  obtain ⟨V, hv⟩ := exists_label F (E := E) v
  rw [← inclusion_Y F V a j ⟨v, hv⟩, simplex_inclusion_apply]
  exact (congrArg ((inclusion F V).app b)
    (envelopeMap_Y F (𝟙 E) V V (fun _ hx => hx) θ j ⟨v, hv⟩)).trans
      (inclusion_Y F V b (θ.toOrderHom j) ⟨v, hv⟩)

/-- Paper: Complete (I.3.5.4.2), p. 106. The coface on all moving
coordinates in the filtered colimit skips slot `i`. -/
theorem nerve_coface_Y (E : (smoothAlgebras R).FullSubcategory) {n : ℕ} (i : Fin (n + 2))
    (j : Fin (n + 1)) (v : E.obj) :
    (nerve F E).map (δ i) (nerveY F E ⦋n⦌ j v) =
      nerveY F E ⦋n + 1⦌ (i.succAbove j) v :=
  simplex_Y F E (δ i) j v

/-- Paper: Complete (I.3.5.4.2), p. 106. The codegeneracy on all moving
coordinates in the filtered colimit identifies slots `i` and `i+1`. -/
theorem nerve_codegeneracy_Y (E : (smoothAlgebras R).FullSubcategory) {n : ℕ} (i : Fin (n + 1))
    (j : Fin (n + 2)) (v : E.obj) :
    (nerve F E).map (σ i) (nerveY F E ⦋n + 1⦌ j v) =
      nerveY F E ⦋n⦌ (i.predAbove j) v :=
  simplex_Y F E (σ i) j v

end Masullo.ADII.Scholze.RelativeNerve
