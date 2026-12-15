module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion
public import StacksFrontier.Homology.Perfect.Defs
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Sections
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Roofs
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Localization.Predicate
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Perfect reduction through limits over opens

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
Work over an arbitrary projection of small categories. We start with a
single morphism of module diagrams, take its adjoint on resolutions, and
then derive the adjunction on sections. Perfectness allows us to test the
resulting map by tensoring with a bounded projective complex.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard reduction_additive openLimits_additive
universe u

section
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {E : CochainComplex C ℤ ⥤ CochainComplex D ℤ} {U : CochainComplex D ℤ ⥤ CochainComplex C ℤ}
    (d : E ⊣ U) {F : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (θ : F ⟶ E ⋙ U)

private def scalarAction : U ⋙ F ⟶ U where
  app Y := θ.app (U.obj Y) ≫ U.map (d.counit.app Y)
  naturality {X Y} g := by
    dsimp only [Functor.comp_map]
    rw [θ.naturality_assoc]
    change _ ≫ U.map (E.map (U.map g)) ≫ _ = _
    rw [Category.assoc, ← U.map_comp, ← U.map_comp]
    exact congrArg (fun l => θ.app _ ≫ U.map l) (d.counit.naturality g)

private theorem scalarAction_mate {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (m : E.obj X ⟶ Y) :
    F.map (d.homEquiv _ _ m) ≫ (scalarAction d θ).app Y = θ.app X ≫ U.map m := by
  change _ ≫ θ.app _ ≫ _ = _
  rw [θ.naturality_assoc]
  change _ ≫ U.map (E.map _) ≫ _ = _
  rw [← U.map_comp, ← d.homEquiv_counit]
  exact congrArg (fun g => θ.app X ≫ U.map g) ((d.homEquiv _ _).symm_apply_apply m)

/-- Transport a commutative square in the derived category through a
functor on complexes that preserves quasi-isomorphisms. -/
private theorem map_square (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (ht : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (T.map g))
    {Z X Y I : CochainComplex C ℤ} (p : Z ⟶ X) (a : X ⟶ I) (m : Z ⟶ Y) (b : Y ⟶ I)
    (h : Q.map p ≫ Q.map a = Q.map m ≫ Q.map b) :
    Q.map (T.map p) ≫ Q.map (T.map a) = Q.map (T.map m) ≫ Q.map (T.map b) := by
  have ht' : (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy (T ⋙ Q) :=
    fun _ _ g hg => (isIso_Q_map_iff_quasiIso _ _).mpr (ht g hg)
  rw [← Q.map_comp, ← Q.map_comp] at h
  rw [← Q.map_comp, ← Q.map_comp, ← T.map_comp, ← T.map_comp]
  exact ((areEqualizedByLocalization_iff Q _ _ _).mpr h).map_eq_of_isInvertedBy _ ht'

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "q" => Ideal.Quotient.mk (GlobalPrism.I G)
local notation "res" => ModuleCat.restrictScalars q
local notation "Uc" => Functor.mapHomologicalComplex res (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj q) (ComplexShape.up ℤ)

section
open CochainComplex.DerivedExtensionScalars

/-- On modules the adjoint of the derived lift is the ordinary adjoint
placed in degree zero. -/
private theorem transpose_single {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ G.I)}
    (k : (ModuleCat.extendScalars q).obj M ⟶ T) :
    let j := (ModuleCat.extendRestrictScalarsAdj q).homEquiv M T k
    transpose G ((CochainComplex.singleFunctor _ 0).obj M)
        ((CochainComplex.singleFunctor _ 0).obj T) (liftReduction k) =
      Q.map ((CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app T) := by
  intro j
  let U := ModuleCat.restrictScalars.{u} q
  let E := ModuleCat.extendScalars.{u,u,u} q
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} q
  let : E.Additive := adj.left_adjoint_additive
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let X := (CochainComplex.singleFunctor _ 0).obj M
  let h := (HomologicalComplex.singleMapHomologicalComplex E (.up ℤ) 0).hom.app M ≫
    (CochainComplex.singleFunctor _ 0).map k
  have he : (adj.mapHomologicalComplex (.up ℤ)).unit.app X ≫ (U.mapHomologicalComplex _).map h =
      (CochainComplex.singleFunctor _ 0).map j ≫
        (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).inv.app T := by
    apply HomologicalComplex.from_single_hom_ext
    change adj.unit.app (X.X 0) ≫ U.map (h.f 0) = _
    simp only [h, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.single_map_f_self,
      Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    dsimp only [j, U, X, E, adj]
    simp only [Adjunction.homEquiv_unit, Iso.inv_hom_id_assoc]
    erw [← Category.assoc, ← (ModuleCat.extendRestrictScalarsAdj q).unit.naturality]
  have hl : liftReduction k = D.comparison.app X ≫ DerivedCategory.Q.map h := by
    rw [show h = _ from rfl, DerivedCategory.Q.map_comp]
    rfl
  rw [hl]
  exact (transpose_comparison G (P := X) h).trans (congrArg Q.map he)

/-- A K-flat roof computes the adjoint after extension of scalars.
Compare it with the roof obtained using the perfect tensor model. -/
private theorem reduction_test
    {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {X I : CochainComplex (ModuleCat.{u} A) ℤ} {Y : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ}
    (a : X ⟶ I) (b : (Uc).obj Y ⟶ I) [QuasiIso b] [QuasiIso (F.map b)]
    (g : (derivedReduction G).obj (Q.obj X) ⟶ Q.obj Y)
    (hg : transpose G X Y g ≫ Q.map b = Q.map a) :
    IsIso g ↔ IsIso (Q.map (F.map a) ≫ inv (Q.map (F.map b)) ≫ Q.map ((scalarAction (adjC) θ).app Y)) := by
  obtain ⟨Z, p, m, hZ, hp, he⟩ := flatRoof G g
  have hs := map_square F hf p a m b (by rw [← hg, ← Category.assoc, he])
  have := hf p hp
  have := hθ Z hZ
  let k := ((adjC).homEquiv Z Y).symm m
  have hk : F.map m ≫ (scalarAction (adjC) θ).app Y = θ.app Z ≫ (Uc).map k := by
    have h : (adjC).homEquiv Z Y k = m := ((adjC).homEquiv Z Y).apply_symm_apply m
    exact (congrArg (fun f => F.map f ≫ (scalarAction (adjC) θ).app Y) h.symm).trans
      (scalarAction_mate (adjC) θ k)
  rw [iso_iff_quasiIso G g p m hZ he,
    ← isIso_comp_left_iff (Q.map (F.map p)), ← Category.assoc, hs, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Q.map_comp, hk, Q.map_comp, isIso_comp_left_iff,
    isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_map_iff_of_preservesHomology]

private theorem single_action {F : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (θ : F ⟶ Ec ⋙ Uc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    (hθ : ∀ Z, CochainComplex.KFlat.{u,u} Z → QuasiIso (θ.app Z))
    {M : ModuleCat.{u} A} {T : ModuleCat.{u} (A ⧸ G.I)}
    (k : (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj M ⟶ T)
    (hi : IsIso (liftReduction k)) :
    let j := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv M T k
    let m := (CochainComplex.singleFunctor _ 0).map j ≫
      (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app T
    QuasiIso (F.map m ≫ (scalarAction (adjC) θ).app ((CochainComplex.singleFunctor _ 0).obj T)) := by
  intro j m
  let Y := (CochainComplex.singleFunctor _ 0).obj T
  let b := 𝟙 ((Uc).obj Y)
  have hb := hf b inferInstance
  have h := (reduction_test θ hf hθ m b (liftReduction k) (by
    erw [transpose_single]
    unfold b
    erw [Q.map_id, Category.comp_id])).mp hi
  rw [← isIso_Q_map_iff_quasiIso, Q.map_comp]
  have he : inv (Q.map (F.map b)) = 𝟙 _ := by
    apply IsIso.inv_eq_of_hom_inv_id
    unfold b
    erw [F.map_id, Q.map_id, Category.comp_id]
  erw [he, Category.id_comp] at h
  exact h

end

section
variable {R S : Type u} [CommRing R] [CommRing S]
variable (F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
  (B : ModuleCat.{u} S ⥤ ModuleCat.{u} R) [B.Additive]
local notation "Bc" => Functor.mapHomologicalComplex B (ComplexShape.up ℤ)

private theorem pointwise_action (t : Bc ⋙ F ⟶ Bc)
    (hf : ∀ {X Y} (g : X ⟶ Y), QuasiIso g → QuasiIso (F.map g))
    {X₀ X I : CochainComplex (ModuleCat.{u} R) ℤ} {Y₀ Y : CochainComplex (ModuleCat.{u} S) ℤ}
    (u : X₀ ⟶ X) (v : Y₀ ⟶ Y) (m : X₀ ⟶ (Bc).obj Y₀) (a : X ⟶ I) (b : (Bc).obj Y ⟶ I)
    [QuasiIso u] [QuasiIso ((Bc).map v)] (hb : QuasiIso b)
    (ha : u ≫ a = m ≫ (Bc).map v ≫ b) (hm : QuasiIso (F.map m ≫ t.app Y₀))
    (φ : F.obj I ⟶ I) (hφ : Homotopy (F.map b ≫ φ) (t.app Y ≫ b)) :
    QuasiIso (F.map a ≫ φ) := by
  have := hf u inferInstance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff (Q.map (F.map u))]
  have ht : F.map ((Bc).map v) ≫ t.app Y = t.app Y₀ ≫ (Bc).map v := t.naturality v
  rw [← Q.map_comp, ← Category.assoc, ← F.map_comp, ha, F.map_comp, F.map_comp,
    Category.assoc, Category.assoc, Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ hφ,
    ← Q.map_comp, ← Q.map_comp, ← Category.assoc _ (t.app Y), ht, Category.assoc,
    ← Category.assoc]
  infer_instance

end

section

/-- A lift to a bounded below injective complex can be made strict on the
augmentation of an injective resolution. -/
private theorem extendResolution {C : Type*} [Category* C] [Abelian C]
    {P : C} (J : InjectiveResolution P) {I : CochainComplex C ℤ}
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (w : (CochainComplex.singleFunctor _ 0).obj P ⟶ I) :
    ∃ a : J.cochainComplex ⟶ I, J.ι' ≫ a = w := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  have hmono (n : ℤ) : Mono (J.ι'.f n) := by
    by_cases hn : n = 0
    · subst n
      rw [J.ι'_f_zero]
      infer_instance
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P n hn).mono _
  exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso J.ι' w).2

private def evalResolution {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    (CochainComplex.singleFunctor _ 0).obj (D.obj i) ⟶ J.cochainComplex.asFunctor.obj i :=
  let H := (evaluation _ (ModuleCat.{u} R)).obj i
  (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app D ≫
    (H.mapHomologicalComplex _).map J.ι'

private theorem evalResolution_quasi {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
    {D : C ⥤ ModuleCat.{u} R} (J : InjectiveResolution D) (i : C) :
    QuasiIso (evalResolution J i) := by
  let H := (evaluation _ (ModuleCat.{u} R)).obj i
  exact quasiIso_comp
    ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app D)
    ((H.mapHomologicalComplex _).map J.ι')

end

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {P : C ⥤ ModuleCat.{u} A} {B : C ⥤ ModuleCat.{u} (A ⧸ G.I)}
local notation "resD" => Functor.obj (Functor.whiskeringRight C _ _) res
local notation "asD" => HomologicalComplex.complexOfFunctorsToFunctorToComplex

section

private def transposedMap (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B) :
    P ⟶ B ⋙ res where
  app i := (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv (P.obj i) (B.obj i) (k.app i)
  naturality {i j} g := by
    dsimp only [Functor.comp_map]
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    exact congrArg ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk G.I)).homEquiv
      (P.obj i) (B.obj j)) (k.naturality g)

/-- Resolve the restricted diagram and lift the transposed comparison
strictly at the two augmentations. -/
private theorem chartResolution (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (J : InjectiveResolution P) (K : InjectiveResolution B) :
    ∃ (I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ) (_ : I.IsStrictlyGE 0)
      (_ : ∀ n, Injective (I.X n)) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
      (_ : QuasiIso b) (a : J.cochainComplex ⟶ I),
      J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap k) ≫
        (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
        ((resD).mapHomologicalComplex _).map K.ι' ≫ b := by
  let L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ := ((resD).mapHomologicalComplex _).obj K.cochainComplex
  have : EnoughInjectives (C ⥤ ModuleCat.{u} A) := diagram_injectives _ _
  have : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => (resD).map_isZero (K.cochainComplex.isZero_of_isStrictlyGE 0 i hi)
  obtain ⟨I, b, hb, hi, hge⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective L 0
  exact ⟨I, hge, hi, b, hb, extendResolution J _⟩

/-- The strict equality at the augmentations remains the equality of
adjoints after evaluation at any object of the diagram. -/
private theorem evalResolution_lift (J : InjectiveResolution P) (K : InjectiveResolution B)
    (v : P ⟶ B ⋙ res)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map v ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b) (i : C) :
    evalResolution J i ≫ ((asD).map a).app i =
      ((CochainComplex.singleFunctor _ 0).map (v.app i) ≫
        (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app (B.obj i)) ≫
        (Uc).map (evalResolution K i) ≫ ((asD).map b).app i := by
  let H := (evaluation _ (ModuleCat.{u} A)).obj i
  let H' := (evaluation _ (ModuleCat.{u} (A ⧸ G.I))).obj i
  let e := (HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).inv.app P
  let e' := (HomologicalComplex.singleMapHomologicalComplex H' (.up ℤ) 0).inv.app B
  let m := (CochainComplex.singleFunctor _ 0).map (v.app i) ≫
    (HomologicalComplex.singleMapHomologicalComplex res (.up ℤ) 0).inv.app (B.obj i)
  let t := (CochainComplex.singleFunctor _ 0).map v ≫
    (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B
  have ht : e ≫ (H.mapHomologicalComplex _).map t = m ≫ (Uc).map e' := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [e, e', m, t, CochainComplex.singleFunctor, HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self, HomologicalComplex.single_map_f_self,
      Functor.mapHomologicalComplex_map_f, Category.assoc, Functor.map_comp]
    rfl
  change (e ≫ (H.mapHomologicalComplex _).map J.ι') ≫ (H.mapHomologicalComplex _).map a =
    m ≫ (Uc).map (e' ≫ (H'.mapHomologicalComplex _).map K.ι') ≫ _
  rw [Category.assoc, ← Functor.map_comp, ha, ← Category.assoc _ _ (_ ≫ b),
    Functor.map_comp, ← Category.assoc, ht, Category.assoc, Functor.map_comp, Category.assoc]
  rfl

end

section
/-- Assemble the transposed comparison on opens. Both arrows come from
maps of diagrams, so naturality follows from naturality of the transpose. -/
private theorem transpose_iso {X I : D ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    {Y : D ⥤ CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ} (a : X ⟶ I) (b : Y ⋙ Uc ⟶ I)
    (hb : ∀ W, QuasiIso (b.app W))
    (h : ∀ W (g : (derivedReduction G).obj (Q.obj (X.obj W)) ⟶ Q.obj (Y.obj W)),
      transpose G (X.obj W) (Y.obj W) g ≫ Q.map (b.app W) = Q.map (a.app W) → IsIso g) :
    Nonempty (X ⋙ Q ⋙ derivedReduction G ≅ Y ⋙ Q) := by
  let z := Functor.whiskerRight b Q
  have : IsIso z := (NatTrans.isIso_iff_isIso_app z).mpr fun W =>
    (isIso_Q_map_iff_quasiIso _ _).mpr (hb W)
  let v : X ⋙ Q ⟶ Y ⋙ Uc ⋙ Q := Functor.whiskerRight a Q ≫ inv z
  let g W := (transpose G (X.obj W) (Y.obj W)).symm (v.app W)
  have hg (W : D) : transpose G (X.obj W) (Y.obj W) (g W) = v.app W :=
    Equiv.apply_symm_apply _ _
  have hi (W : D) : IsIso (g W) := by
    apply h
    rw [hg]
    have w : v ≫ z = Functor.whiskerRight a Q := by
      unfold v
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact NatTrans.congr_app w W
  refine ⟨NatIso.ofComponents (fun W => asIso (g W)) ?_⟩
  intro W W' f
  apply (transpose G (X.obj W) (Y.obj W')).injective
  dsimp only [Functor.comp_map, asIso_hom]
  rw [transpose_left, transpose_right, hg, hg]
  exact v.naturality f

variable (π : C ⥤ D)

private def sections {R : Type u} [CommRing R] :
    CochainComplex (C ⥤ ModuleCat.{u} R) ℤ ⥤ D ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  π.ran.mapHomologicalComplex (.up ℤ) ⋙ asD

private def restrictSections (L : CochainComplex (C ⥤ ModuleCat.{u} (A ⧸ G.I)) ℤ) :
    (sections π).obj L ⋙ Uc ≅ (sections π).obj (((resD).mapHomologicalComplex _).obj L) :=
  (asD).mapIso ((NatIso.mapHomologicalComplex
    (Functor.ranCompIsoOfPreserves (res) π) (.up ℤ)).app L)

private theorem restriction_quasiIso (K : InjectiveResolution B)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I) [QuasiIso b] (W : D) :
    QuasiIso (((restrictSections π K.cochainComplex).hom ≫ (sections π).map b).app W) := by
  let := (ModuleCat.extendRestrictScalarsAdj.{u} q).isRightAdjoint
  have : QuasiIso (((sections π).map b).app W) :=
    restriction_sections_quasiIso π W (res) K.cochainComplex b
  exact quasiIso_comp ((restrictSections π K.cochainComplex).hom.app W) (((sections π).map b).app W)

/-- The projection formula at W, tested on the transposed map. -/
private theorem projection_at (k : P ⋙ ModuleCat.extendScalars (Ideal.Quotient.mk G.I) ⟶ B)
    (hi : ∀ i, IsIso (liftReduction (k.app i)))
    (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I))
    (J : InjectiveResolution P) (K : InjectiveResolution B)
    {I : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (a : J.cochainComplex ⟶ I) (b : ((resD).mapHomologicalComplex _).obj K.cochainComplex ⟶ I)
    [QuasiIso b]
    (ha : J.ι' ≫ a = (CochainComplex.singleFunctor _ 0).map (transposedMap k) ≫
      (HomologicalComplex.singleMapHomologicalComplex resD (.up ℤ) 0).inv.app B ≫
      ((resD).mapHomologicalComplex _).map K.ι' ≫ b)
    (W : D) (g : (derivedReduction G).obj (Q.obj (((sections π).obj J.cochainComplex).obj W)) ⟶
      Q.obj (((sections π).obj K.cochainComplex).obj W))
    (hg : transpose G _ _ g ≫
      Q.map (((restrictSections π K.cochainComplex).hom ≫ (sections π).map b).app W) =
      Q.map (((sections π).map a).app W)) : IsIso g := by
  obtain ⟨F, θ, hf, hθ, hl, hj⟩ := perfect_tensor_model q hp
  let := (ModuleCat.extendRestrictScalarsAdj.{u} q).isRightAdjoint
  let T := π.ran ⋙ (evaluation _ (ModuleCat.{u} A)).obj W
  let b' := (sectionRestriction π W (res) K.cochainComplex).hom ≫ (T.mapHomologicalComplex _).map b
  let Y := ((π.ran ⋙ (evaluation _ (ModuleCat.{u} (A ⧸ G.I))).obj W).mapHomologicalComplex
    (.up ℤ)).obj K.cochainComplex
  have hb' : QuasiIso b' := restriction_quasiIso π K b W
  have := hf b' hb'
  apply (reduction_test θ hf hθ (Y := Y) ((T.mapHomologicalComplex _).map a) b' g hg).mpr
  have := CochainComplex.isKInjective_of_injective I 0
  have := hj J.cochainComplex
  have := hl (StructuredArrow W π)
  refine section_action_iso F (res) π W (scalarAction (adjC) θ) hf K.cochainComplex a b ?_
  intro i φ hφ
  have hu := evalResolution_quasi J i
  have hv := evalResolution_quasi K i
  have hb : QuasiIso (((asD).map b).app i) :=
    (HomologicalComplex.quasiIso_iff_evaluation b).mp inferInstance i
  refine pointwise_action (Y := K.cochainComplex.asFunctor.obj i) _ (res) (scalarAction (adjC) θ) hf
    (evalResolution J i) (evalResolution K i)
    _ (((asD).map a).app i) (((asD).map b).app i) hb ?_
    (single_action θ hf hθ (k.app i) (hi i)) φ hφ
  exact evalResolution_lift J K (transposedMap k) a b ha i

private def sectionsIso {R : Type u} [CommRing R] {M : C ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution M) : (sections π).obj J.cochainComplex ≅ limitCochains π J :=
  (asD).mapIso ((NatIso.mapHomologicalComplex (ranIsoOpenLimits π R) (.up ℤ)).app J.cochainComplex)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For a perfect quotient, an ordinary
map of diagrams whose derived lifts are isomorphisms induces an isomorphism
after derived reduction of the remaining limits. This is natural on the
base of the projection and works for any two global injective resolutions. -/
theorem derivedReduction_limits (hp : StacksDraft.Perfect.IsPerfectModule (R := A) (A ⧸ G.I))
    (k : P ⋙ ModuleCat.extendScalars q ⟶ B) (hi : ∀ i, IsIso (liftReduction (G := G) (k.app i)))
    (J : InjectiveResolution P) (K : InjectiveResolution B) :
    Nonempty (limitCochains π J ⋙ Q ⋙ derivedReduction G ≅ limitCochains π K ⋙ Q) := by
  obtain ⟨I, hge, hinj, b, hb, a, ha⟩ := chartResolution k J K
  obtain ⟨e⟩ := transpose_iso (G := G) (X := (sections π).obj J.cochainComplex)
    (Y := (sections π).obj K.cochainComplex) ((sections π).map a)
    ((restrictSections π K.cochainComplex).hom ≫ (sections π).map b)
    (restriction_quasiIso π K b) (projection_at π k hi hp J K a b ha)
  exact ⟨Functor.isoWhiskerRight (sectionsIso π J).symm (Q ⋙ derivedReduction G) ≪≫ e ≪≫
    Functor.isoWhiskerRight (sectionsIso π K) Q⟩

end
end Masullo.ADIV.CoefficientReduction
