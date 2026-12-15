module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Base
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Labels

/-!
# The special fibre of the relative Habiro nerve

ADII v1, Theorem 9.3.1, p. 26. Complete, proof of Proposition I.3.5.4.1,
p. 106, lines 8290–8303 and Theorem I.3.5.5.1, p. 107.

The two comparisons below are isomorphisms of cosimplicial rings. The
ordinary side takes the factorial completion of the envelope of
A₀[Y_{j,v}] → E over the zero PD ideal of A₀. We take the filtered
colimit only after this completion. The comparison with de Rham
cohomology after totalization is a separate step.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Limits Hab
open _root_.Masullo.ADII.Affine.ClassicalCech (complete completeMap)
local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory}
variable {a b : SimplexCategory}

/-- Degreewise reduction by the image of q − 1. -/
@[expose] def modH : CommAlgCat.{0} Habiro ⥤ CommRingCat.{0} where
  obj A := CommRingCat.of (A ⧸ fibreIdeal A)
  map {A B} f := CommRingCat.ofHom (Ideal.quotientMap (fibreIdeal B) f.hom.toRingHom (by
    rw [fibreIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change f.hom (algebraMap Habiro A H) ∈ _
    rw [AlgHom.commutes]
    exact Ideal.mem_span_singleton_self _))
  map_id A := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. For fixed V the
ordinary cosimplicial ring with one common block of base coordinates. -/
@[expose] def pdStage (V : generators F E) : SimplexCategory ⥤ CommRingCat.{0} where
  obj a := CommRingCat.of (complete (ordinary F V a).object)
  map θ := pdSubstitution F (𝟙 E) V V (fun _ hv => hv) θ
  map_id a := pdSubstitution_id F V a
  map_comp θ φ := by
    simpa only [Category.comp_id] using
      (pdSubstitution_comp F (𝟙 E) (𝟙 E) V V V (fun _ hv => hv) (fun _ hv => hv) θ φ).symm

/-- Paper: Complete (I.3.5.4.2), p. 106. The map of ordinary cosimplicial
rings given by relabelling in each vertex. -/
@[expose] def pdStageMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) : pdStage F V ⟶ pdStage F W where
  app a := pdSubstitution F f V W hw (𝟙 a)
  naturality a b θ := by
    have h₁ := pdSubstitution_comp F (𝟙 E) f V V W (fun _ hv => hv) hw θ (𝟙 b)
    have h₂ := pdSubstitution_comp F f (𝟙 E') V W W hw (fun _ hv => hv) (𝟙 a) θ
    simp only [Category.id_comp, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. Reduction of
the fixed relative presentation as a cosimplicial ring. -/
@[expose] def stagePDIso (V : generators F E) : stage F V ⋙ modH ≅ pdStage F V :=
  NatIso.ofComponents (fun a => (stagePD F V a).toCommRingCatIso) (by
    intro a b θ
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (stageSpecialize_natural F (𝟙 E) V V (fun _ hv => hv) θ x).symm)

/-- The fixed-stage comparison is natural for all maps of generating sets
over smooth R-algebras, including maps with repeated images. -/
theorem stagePDIso_natural (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) :
    Functor.whiskerRight (stageMap F f V W hw) modH ≫ (stagePDIso F W).hom =
      (stagePDIso F V).hom ≫ pdStageMap F f V W hw := by
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (stageSpecialize_natural F f V W hw (𝟙 a) x).symm

/-- Paper: Complete (I.3.5.4.2), p. 106. The simplex operators on the
diagram of ordinary factorial completions. -/
@[expose] def pdDiagram (E : (smoothAlgebras R).FullSubcategory) :
    SimplexCategory ⥤ generators F E ⥤ CommRingCat.{0} where
  obj a := pdStages F E a
  map θ :=
    { app := fun V => (pdStage F V).map θ
      naturality := fun V W u =>
        ((pdStageMap F (𝟙 E) V W (fun _ hv => leOfHom u hv)).naturality θ).symm }
  map_id a := NatTrans.ext (funext fun V => (pdStage F V).map_id a)
  map_comp θ φ := NatTrans.ext (funext fun V => (pdStage F V).map_comp θ φ)

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The ordinary
relative nerve formed by taking the colimit of the PD diagrams. -/
@[expose] def pdNerve (E : (smoothAlgebras R).FullSubcategory) :
    SimplexCategory ⥤ CommRingCat.{0} :=
  pdDiagram F E ⋙ colim

/-- A simplex operator in the colimit is given on representatives by the
factorially completed PD map. -/
theorem pdNerve_inclusion (V : generators F E) (θ : a ⟶ b)
    (x : complete (ordinary F V a).object) :
    (pdNerve F E).map θ (pdInclusion F V a x) =
      pdInclusion F V b ((pdStage F V).map θ x) :=
  ConcreteCategory.congr_hom (ι_colimMap ((pdDiagram F E).map θ) V) x

/-- Every simplex operator commutes with specialization on the colimit. -/
theorem nerveSpecialize_simplex (E : (smoothAlgebras R).FullSubcategory) (θ : a ⟶ b)
    (x : (nerve F E).obj a) :
    (pdNerve F E).map θ (nerveSpecialize F E a x) =
      nerveSpecialize F E b ((nerve F E).map θ x) := by
  obtain ⟨V, x, rfl⟩ := exists_representative F a x
  erw [simplex_inclusion_apply, nerveSpecialize_inclusion, nerveSpecialize_inclusion]
  exact (pdNerve_inclusion F V θ _).trans (congrArg (pdInclusion F V b).hom
    (stageSpecialize_natural F (𝟙 E) V V (fun _ hv => hv) θ x))

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. The reduction of the
actual filtered relative nerve as a cosimplicial commutative ring. -/
@[expose] def nervePDIso (E : (smoothAlgebras R).FullSubcategory) :
    nerve F E ⋙ modH ≅ pdNerve F E :=
  NatIso.ofComponents (fun a => (nervePD F E a).toCommRingCatIso) (by
    intro a b θ
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change nervePD F E b (Ideal.Quotient.mk _ ((nerve F E).map θ x)) =
      (pdNerve F E).map θ (nervePD F E a (Ideal.Quotient.mk _ x))
    rw [nervePD_mk, nervePD_mk, nerveSpecialize_simplex])

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. Transport the algebra
maps to the ordinary nerve. Their formula on every finite stage is proved
in `pdNerveFunctor_inclusion`. -/
@[expose] def pdNerveFunctor :
    (smoothAlgebras R).FullSubcategory ⥤ SimplexCategory ⥤ CommRingCat.{0} :=
  (nerveFunctor F ⋙ (Functor.whiskeringRight _ _ _).obj modH).copyObj
    (pdNerve F) (nervePDIso F)

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The special
fibre isomorphism of cosimplicial rings is natural on smooth R-algebras. -/
@[expose] def relativePDComparison :
    nerveFunctor F ⋙ (Functor.whiskeringRight _ _ _).obj modH ≅ pdNerveFunctor F :=
  (nerveFunctor F ⋙ (Functor.whiskeringRight _ _ _).obj modH).isoCopyObj
    (pdNerve F) (nervePDIso F)

/-- The comparison at each algebra and simplex is the degreewise
isomorphism induced by specialization. -/
theorem relativePDComparison_apply (E : (smoothAlgebras R).FullSubcategory)
    (a : SimplexCategory) (x : (nerve F E).obj a) :
    ((relativePDComparison F).hom.app E).app a (Ideal.Quotient.mk (fibreIdeal _) x) =
      nerveSpecialize F E a x :=
  nervePD_mk F E a x

/-- Every smooth-algebra map commutes with specialization on representatives. -/
theorem nerveSpecialize_map (f : E ⟶ E') (a : SimplexCategory) (x : (nerve F E).obj a) :
    ((pdNerveFunctor F).map f).app a (nerveSpecialize F E a x) =
      nerveSpecialize F E' a ((nerveMap F f).app a x) := by
  rw [← relativePDComparison_apply, ← relativePDComparison_apply]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((relativePDComparison F).hom.naturality f).symm a)
    (Ideal.Quotient.mk (fibreIdeal ((nerve F E).obj a)) x)

/-- Paper: Complete (I.3.5.4.2), p. 106. The induced morphism of ordinary
nerves is the ordinary PD substitution for *every* admissible target stage.
In particular the description is independent of the target enlargement. -/
theorem pdNerveFunctor_inclusion (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (a : SimplexCategory)
    (x : complete (ordinary F V a).object) :
    ((pdNerveFunctor F).map f).app a (pdInclusion F V a x) =
      pdInclusion F W a ((pdStageMap F f V W hw).app a x) := by
  obtain ⟨x, rfl⟩ := stageSpecialize_surjective F V a x
  erw [← nerveSpecialize_inclusion, nerveSpecialize_map, nerveMap_inclusion_apply F f V W hw,
    nerveSpecialize_inclusion]
  exact congrArg (pdInclusion F W a).hom (stageSpecialize_natural F f V W hw (𝟙 a) x).symm

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The simultaneous
map of ordinary nerves on a representative, including noninjective maps
of labels and of vertices. -/
theorem pdNerve_substitution (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (x : complete (ordinary F V a).object) :
    ((pdNerveFunctor F).map f).app b ((pdNerve F E).map θ (pdInclusion F V a x)) =
      pdInclusion F W b (pdSubstitution F f V W hw θ x) := by
  erw [pdNerve_inclusion, pdNerveFunctor_inclusion F f V W hw]
  have he := pdSubstitution_comp F (𝟙 E) f V V W (fun _ hv => hv) hw θ (𝟙 b)
  simp only [Category.id_comp, Category.comp_id] at he
  exact congrArg (pdInclusion F W b).hom (ConcreteCategory.congr_hom he x)

/-- The common polynomial block specializes in any stage to the same
ordinary coefficient with q evaluated at one. -/
theorem nerveSpecialize_base (V : generators F E) (a : SimplexCategory)
    (p : MvPolynomial (Fin d) S) :
    nerveSpecialize F E a (nerveBase F E a ((baseSystem d).of p)) =
      pdInclusion F V a (pdCoefficient F V a
        (MvPolynomial.C (MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ)) p))) := by
  rw [nerveBase_of F V, nerveSpecialize_inclusion, stageSpecialize_base]

/-- The specialization of an arbitrary completed base scalar is its first
residue, in the common polynomial block of any generating set. -/
theorem nerveSpecialize_nerveBase (V : generators F E) (a : SimplexCategory)
    (t : (baseSystem d).limit) :
    nerveSpecialize F E a (nerveBase F E a t) =
      pdInclusion F V a (pdCoefficient F V a (MvPolynomial.C (baseAtOne d t))) := by
  rw [nerveBase_apply F V, nerveSpecialize_inclusion, stageSpecialize_stageBase]

section Base

local notation "A₀" => MvPolynomial (Fin d) ℤ

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. The single common
coefficient ring of the ordinary relative nerve. -/
@[expose] def pdBaseScalars (E : (smoothAlgebras R).FullSubcategory) :
    (Functor.const SimplexCategory).obj (CommRingCat.of A₀) ⟶ pdNerve F E where
  app a := CommRingCat.ofHom ((nerveSpecialize F E a).comp ((nerveBase F E a).comp (baseLift d)))
  naturality a b θ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change nerveSpecialize F E b (nerveBase F E b (baseLift d t)) =
      (pdNerve F E).map θ (nerveSpecialize F E a (nerveBase F E a (baseLift d t)))
    rw [nerveSpecialize_simplex, simplex_nerveBase]

/-- Each stage computes the common base action by its coefficient map. -/
theorem pdBaseScalars_apply (V : generators F E) (a : SimplexCategory) (p : A₀) :
    (pdBaseScalars F E).app a p =
      pdInclusion F V a (pdCoefficient F V a (MvPolynomial.C p)) := by
  change nerveSpecialize F E a (nerveBase F E a (baseLift d p)) = _
  rw [nerveSpecialize_nerveBase F V, baseAtOne_lift]

/-- The special-fibre isomorphism lies over the reduction of the common
base. This square uses the actual completed base action on the nerve. -/
theorem nervePDIso_base (E : (smoothAlgebras R).FullSubcategory) :
    Functor.whiskerRight (baseScalars F E) modH ≫ (nervePDIso F E).hom =
      (Functor.constComp (J := SimplexCategory) (completedBase d) modH).hom ≫
      (Functor.const SimplexCategory).map (baseReduction d).toCommRingCatIso.hom ≫
        pdBaseScalars F E := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  change nervePD F E a (Ideal.Quotient.mk _ (nerveBase F E a t)) =
    (pdBaseScalars F E).app a (baseReduction d (Ideal.Quotient.mk _ t))
  exact (nervePD_mk F E a _).trans ((nerveSpecialize_nerveBase F V a t).trans
    ((pdBaseScalars_apply F V a _).symm.trans
      (congrArg ((pdBaseScalars F E).app a) (baseReduction_mk d t).symm)))

/-- The substitutions on the ordinary nerve are A₀-linear. -/
theorem pdBaseScalars_natural (f : E ⟶ E') :
    pdBaseScalars F E ≫ (pdNerveFunctor F).map f = pdBaseScalars F E' := by
  apply NatTrans.ext
  funext a
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change ((pdNerveFunctor F).map f).app a
      (nerveSpecialize F E a (nerveBase F E a (baseLift d t))) =
    nerveSpecialize F E' a (nerveBase F E' a (baseLift d t))
  rw [nerveSpecialize_map, nerveMap_nerveBase]

end Base

/-- A moving variable specializes in any stage containing the given label. -/
theorem nerveSpecialize_Y (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) :
    nerveSpecialize F E a (nerveY F E a j v.val) =
      pdInclusion F V a (pdCoefficient F V a (MvPolynomial.X (j,v))) := by
  rw [← inclusion_Y F V a j v, nerveSpecialize_inclusion, stageSpecialize_Y]

/-- Even for base-valued image labels, substitution acts by moving
variables in the ordinary colimit. No choice of generating sets occurs. -/
theorem pdNerve_substitution_Y (f : E ⟶ E') (θ : a ⟶ b) (j : Fin (a.len + 1)) (v : E.obj) :
    ((pdNerveFunctor F).map f).app b
      ((pdNerve F E).map θ (nerveSpecialize F E a (nerveY F E a j v))) =
    nerveSpecialize F E' b (nerveY F E' b (θ.toOrderHom j) (f.hom.hom v)) := by
  erw [nerveSpecialize_simplex, simplex_Y, nerveSpecialize_map, nerveMap_Y]

/-- In the special fibre of the colimit, even a label coming from the
base is distinct from every common base scalar when E is nonzero. -/
theorem nerveSpecialize_Y_ne_base (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj]
    (a : SimplexCategory) (j : Fin (a.len + 1)) (v : E.obj) (t : (baseSystem d).limit) :
    nerveSpecialize F E a (nerveY F E a j v) ≠
      nerveSpecialize F E a (nerveBase F E a t) := by
  obtain ⟨V, hv⟩ := exists_label F (E := E) v
  rw [nerveSpecialize_Y F V a j ⟨v,hv⟩, nerveSpecialize_nerveBase F V]
  intro he
  have hm := congrArg MvPolynomial.vars (pdInclusion_coefficient_injective F V a he)
  rw [MvPolynomial.vars_X, MvPolynomial.vars_C] at hm
  exact (Finset.singleton_nonempty _).ne_empty hm

/-- A collision of moving variables in the reduced colimit occurs precisely
when both their vertices and their labels agree, provided E is nonzero. -/
theorem nerveSpecialize_Y_eq_iff (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj]
    (a : SimplexCategory) (j k : Fin (a.len + 1)) (v w : E.obj) :
    nerveSpecialize F E a (nerveY F E a j v) = nerveSpecialize F E a (nerveY F E a k w) ↔
      j = k ∧ v = w := by
  let := generators_filtered F E
  obtain ⟨V,hv⟩ := exists_label F (E := E) v
  obtain ⟨W,hw⟩ := exists_label F (E := E) w
  let Z := IsFiltered.max V W
  let x : Z.val := ⟨v, leOfHom (IsFiltered.leftToMax V W) hv⟩
  let y : Z.val := ⟨w, leOfHom (IsFiltered.rightToMax V W) hw⟩
  constructor
  · intro he
    have hxy := (nerveSpecialize_Y F Z a j x).symm.trans (he.trans (nerveSpecialize_Y F Z a k y))
    have hp := MvPolynomial.X_injective (pdInclusion_coefficient_injective F Z a hxy)
    exact ⟨(Prod.mk.inj hp).1, congrArg Subtype.val (Prod.mk.inj hp).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Masullo.ADII.Scholze.RelativeNerve
