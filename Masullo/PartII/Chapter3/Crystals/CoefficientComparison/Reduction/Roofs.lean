module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion
public import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction
public import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! A chain-level test for comparison after derived reduction.
The two homotopies are taken over the original base ring. No functorial
replacement or strict commutation of choices on different opens is required. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {C : Type*} [Category* C] [Abelian C]
  {X Y X' Y' P P' : CochainComplex C ℤ}

/-- Two maps agree in the derived category precisely when they become
homotopic after precomposition with a quasi-isomorphism. -/
theorem homotopy_refinement (a b : X ⟶ Y) :
    Q.map a = Q.map b ↔ ∃ (Z : CochainComplex C ℤ) (s : Z ⟶ X),
      QuasiIso s ∧ Nonempty (Homotopy (s ≫ a) (s ≫ b)) := by
  constructor
  · intro h
    let e := quotientCompQhIso C
    let H := HomotopyCategory.quotient C (ComplexShape.up ℤ)
    have eq : Qh.map (H.map a) = Qh.map (H.map b) := by
      have ha := e.hom.naturality a
      have hb := e.hom.naturality b
      dsimp only [Functor.comp_map] at ha hb
      rw [← cancel_mono (e.hom.app Y), ha, hb, h]
    obtain ⟨Z, s, hs, he⟩ := (MorphismProperty.map_eq_iff_precomp Qh
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _).mp eq
    obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
    obtain ⟨s, rfl⟩ := H.map_surjective s
    refine ⟨Z, s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).mp hs,
      ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
    rw [Functor.map_comp, Functor.map_comp]
    exact he
  · rintro ⟨Z, s, hs, ⟨h⟩⟩
    apply (cancel_epi (Q.map s)).mp
    rw [← Q.map_comp, ← Q.map_comp]
    exact Q_map_eq_of_homotopy C h

/-- A common refinement for the two sides of a restriction square of roofs.
The map to the first roof is a quasi-isomorphism. -/
@[expose] def RestrictionSquare (p : P ⟶ X) (m : P ⟶ Y)
    (p' : P' ⟶ X') (m' : P' ⟶ Y') (g : X ⟶ X') (h : Y ⟶ Y') : Prop :=
  ∃ (Z : CochainComplex C ℤ) (l : Z ⟶ P) (r : Z ⟶ P'), QuasiIso l ∧
    Nonempty (Homotopy (l ≫ p ≫ g) (r ≫ p')) ∧ Nonempty (Homotopy (l ≫ m ≫ h) (r ≫ m'))

/-- Simultaneously refine both sides of two equalities. -/
theorem refine_pair {Z : CochainComplex C ℤ} (a b : Z ⟶ X) (c d : Z ⟶ Y)
    (h₁ : Q.map a = Q.map b) (h₂ : Q.map c = Q.map d) :
    ∃ (W : CochainComplex C ℤ) (s : W ⟶ Z), QuasiIso s ∧
      Nonempty (Homotopy (s ≫ a) (s ≫ b)) ∧ Nonempty (Homotopy (s ≫ c) (s ≫ d)) := by
  obtain ⟨V, v, hv, ⟨H⟩⟩ := (homotopy_refinement a b).mp h₁
  obtain ⟨W, w, hw, ⟨K⟩⟩ := (homotopy_refinement (v ≫ c) (v ≫ d)).mp
    (by rw [Q.map_comp, Q.map_comp, h₂])
  refine ⟨W, w ≫ v, inferInstance, ?_⟩
  simp only [Category.assoc]
  exact ⟨⟨H.compLeft w⟩, ⟨K⟩⟩

/-- A restriction square is exactly naturality of the two represented
morphisms. The proof clears a common denominator in the homotopy category. -/
theorem restrictionSquare_iff (p : P ⟶ X) (m : P ⟶ Y) (p' : P' ⟶ X') (m' : P' ⟶ Y')
    (g : X ⟶ X') (h : Y ⟶ Y') [QuasiIso p] [QuasiIso p']
    (a : Q.obj X ⟶ Q.obj Y) (b : Q.obj X' ⟶ Q.obj Y')
    (ha : Q.map p ≫ a = Q.map m) (hb : Q.map p' ≫ b = Q.map m') :
    RestrictionSquare p m p' m' g h ↔ Q.map g ≫ b = a ≫ Q.map h := by
  constructor
  · rintro ⟨Z, l, r, hl, ⟨h₁⟩, ⟨h₂⟩⟩
    have w := Q_map_eq_of_homotopy C h₁
    have v := Q_map_eq_of_homotopy C h₂
    simp only [Q.map_comp] at w v
    rw [← cancel_epi (Q.map p), ← cancel_epi (Q.map l), ← Category.assoc (Q.map p) a, ha,
      ← Category.assoc (Q.map p) (Q.map g), ← Category.assoc, w, Category.assoc, hb, v]
  · intro hnat
    obtain ⟨Z, l, hl, r, he⟩ := right_fac (Q.map p ≫ Q.map g ≫ inv (Q.map p'))
    have ql := (isIso_Q_map_iff_quasiIso _ _).mp hl
    have h₁ : Q.map (l ≫ p ≫ g) = Q.map (r ≫ p') := by
      have w := congrArg (fun k => Q.map l ≫ k ≫ Q.map p') he
      simpa only [Q.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        IsIso.hom_inv_id_assoc] using w
    have h₂ : Q.map (l ≫ m ≫ h) = Q.map (r ≫ m') := by
      simp only [Q.map_comp] at h₁ ⊢
      rw [← ha, Category.assoc, ← hnat, ← Category.assoc (Q.map p),
        ← Category.assoc, h₁, Category.assoc, hb]
    obtain ⟨W, s, hs, hs₁, hs₂⟩ := refine_pair _ _ _ _ h₁ h₂
    refine ⟨W, s ≫ l, s ≫ r, inferInstance, ?_⟩
    simp only [Category.assoc]
    exact ⟨hs₁, hs₂⟩

end

section
open CochainComplex.DerivedExtensionScalars
variable {A : Type u} [CommRing A] (G : GlobalPrism A)
local notation "q" => Ideal.Quotient.mk (GlobalPrism.I G)
local notation "U" => ModuleCat.restrictScalars q
local notation "Uc" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "Ec" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "adjC" => Adjunction.mapHomologicalComplex
  (ModuleCat.extendRestrictScalarsAdj q) (ComplexShape.up ℤ)
/-- Additivity of ordinary extension of scalars along the residue map. -/
theorem reduction_additive : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u} q).left_adjoint_additive

attribute [local instance] reduction_additive

/-- The derived adjunction used in the reduction of ADIV §3. -/
def reductionAdjunction : derivedReduction G ⊣ (ModuleCat.restrictScalars.{u} q).mapDerivedCategory :=
  let D := totalDerivedExtensionScalars.{u,u,0} q
  @derivedExtensionScalarsAdjunction.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived

/-- Move the coefficient comparison to a map over the original ring. -/
def transpose (X : CochainComplex (ModuleCat.{u} A) ℤ) (Y : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ) :
    ((derivedReduction G).obj (Q.obj X) ⟶ Q.obj Y) ≃ (Q.obj X ⟶ Q.obj ((Uc).obj Y)) :=
  ((reductionAdjunction G).homEquiv _ _).trans
    ((U).mapDerivedCategoryFactors.app Y).homToEquiv

variable {X X' P : CochainComplex (ModuleCat.{u} A) ℤ} {Y Y' : CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ}

/-- Naturality in the source of the transpose. -/
theorem transpose_left (g : X ⟶ X') (a : (derivedReduction G).obj (Q.obj X') ⟶ Q.obj Y) :
    transpose G X Y ((derivedReduction G).map (Q.map g) ≫ a) =
      Q.map g ≫ transpose G X' Y a := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]

/-- Naturality in the target of the transpose. -/
theorem transpose_right (h : Y ⟶ Y') (a : (derivedReduction G).obj (Q.obj X) ⟶ Q.obj Y) :
    transpose G X Y' (a ≫ Q.map h) = transpose G X Y a ≫ Q.map ((Uc).map h) := by
  dsimp only [transpose, Equiv.trans_apply, Iso.homToEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_naturality_right, Category.assoc]
  rw [Category.assoc]
  exact congrArg ((reductionAdjunction G).homEquiv _ _ a ≫ ·)
    ((U).mapDerivedCategoryFactors.hom.naturality h)

/-- A chain map out of ordinary scalar extension gives the expected
adjoint when precomposed with the derived comparison. -/
theorem transpose_comparison (m : (Ec).obj P ⟶ Y) :
    let δ : (derivedReduction G).obj (Q.obj P) ⟶ Q.obj ((Ec).obj P) :=
      (totalDerivedExtensionScalars.{u,u,0} q).comparison.app P
    transpose G P Y (δ ≫ Q.map m) = Q.map ((adjC).homEquiv _ _ m) := by
  intro δ
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have hu : (reductionAdjunction G).unit.app (Q.obj P) ≫ (U).mapDerivedCategory.map δ =
      Q.map ((adjC).unit.app P) ≫ (U).mapDerivedCategoryFactors.inv.app ((Ec).obj P) :=
    @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived P
  change (reductionAdjunction G).homEquiv _ _ (δ ≫ Q.map m) ≫
    (U).mapDerivedCategoryFactors.hom.app Y = _
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, hu, Category.assoc,
    Category.assoc, Adjunction.homEquiv_unit, Q.map_comp]
  erw [(U).mapDerivedCategoryFactors.hom.naturality m, Iso.inv_hom_id_app_assoc]
  rfl

/-- A K-flat roof detects invertibility after derived reduction by an
ordinary quasi-isomorphism test on the adjoint chain map. -/
theorem iso_iff_quasiIso (a : (derivedReduction G).obj (Q.obj X) ⟶ Q.obj Y)
    (p : P ⟶ X) (m : P ⟶ (Uc).obj Y) (hP : CochainComplex.KFlat.{u,u} P)
    [QuasiIso p] (ha : Q.map p ≫ transpose G X Y a = Q.map m) :
    IsIso a ↔ QuasiIso (((adjC).homEquiv P Y).symm m) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let δ : (derivedReduction G).obj (Q.obj P) ⟶ Q.obj ((Ec).obj P) := D.comparison.app P
  have : IsIso δ := D.comparison_isIso_of_kFlat P hP
  have eq : (derivedReduction G).map (Q.map p) ≫ a =
      δ ≫ Q.map (((adjC).homEquiv P Y).symm m) := by
    apply (transpose G P Y).injective
    rw [transpose_left, ha, transpose_comparison, Equiv.apply_symm_apply]
  rw [← isIso_comp_left_iff ((derivedReduction G).map (Q.map p)) a, eq,
    isIso_comp_left_iff, isIso_Q_map_iff_quasiIso]

/-- Every arrow after derived reduction admits an adjoint roof on the
original base with K-flat source. -/
theorem flatRoof (a : (derivedReduction G).obj (Q.obj X) ⟶ Q.obj Y) :
    ∃ (Z : CochainComplex (ModuleCat.{u} A) ℤ) (p : Z ⟶ X) (m : Z ⟶ (Uc).obj Y),
      CochainComplex.KFlat.{u,u} Z ∧ QuasiIso p ∧ Q.map p ≫ transpose G X Y a = Q.map m := by
  obtain ⟨V, s, hs, b, h⟩ := right_fac (transpose G X Y a)
  obtain ⟨Z, t, hZ, _, ht, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} V
  have := (isIso_Q_map_iff_quasiIso _ _).mp hs
  refine ⟨Z, t ≫ s, t ≫ b, hZ, inferInstance, ?_⟩
  rw [Q.map_comp, Q.map_comp, h, Category.assoc, IsIso.hom_inv_id_assoc]

variable {J : Type*} [Category* J] (K : J ⥤ CochainComplex (ModuleCat.{u} A) ℤ)
  (D : J ⥤ CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. A chain-level criterion. For each open,
resolve the site sections by a K-flat complex P, with a map to the de Rham
sections whose adjoint after ordinary scalar extension is a quasi-isomorphism.
For every restriction the two triangles commute up to homotopy on one refinement. -/
@[expose] def ChainComparison : Prop :=
  ∃ (P : J → CochainComplex (ModuleCat.{u} A) ℤ)
    (p : ∀ i, P i ⟶ K.obj i) (m : ∀ i, P i ⟶ (Uc).obj (D.obj i)),
    (∀ i, CochainComplex.KFlat.{u,u} (P i)) ∧ (∀ i, QuasiIso (p i)) ∧
      (∀ i, QuasiIso (((adjC).homEquiv _ _).symm (m i))) ∧
      ∀ i j (g : i ⟶ j), RestrictionSquare (p i) (m i) (p j) (m j) (K.map g) ((Uc).map (D.map g))

/-- The criterion is necessary as well as sufficient, with no boundedness
or dimension assumptions. The maps of roofs need not compose strictly. -/
theorem chainComparison_iff :
    ChainComparison G K D ↔ Nonempty (K ⋙ Q ⋙ derivedReduction G ≅ D ⋙ Q) := by
  constructor
  · rintro ⟨P, p, m, hP, hp, hm, hres⟩
    let a (i : J) := (transpose G (K.obj i) (D.obj i)).symm (inv (Q.map (p i)) ≫ Q.map (m i))
    have ha (i : J) : Q.map (p i) ≫ transpose G (K.obj i) (D.obj i) (a i) = Q.map (m i) := by
      dsimp only [a]
      rw [Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]
    have hi (i : J) : IsIso (a i) := (iso_iff_quasiIso G _ _ _ (hP i) (ha i)).mpr (hm i)
    refine ⟨NatIso.ofComponents (fun i => asIso (a i)) ?_⟩
    intro i j g
    apply (transpose G (K.obj i) (D.obj j)).injective
    dsimp only [Functor.comp_map, asIso_hom]
    rw [transpose_left, transpose_right]
    exact (restrictionSquare_iff _ _ _ _ _ _ _ _ (ha i) (ha j)).mp (hres i j g)
  · rintro ⟨e⟩
    choose P p m hP hp ha using fun i => flatRoof G (X := K.obj i) (Y := D.obj i) (e.hom.app i)
    refine ⟨P, p, m, hP, hp, fun i =>
      (iso_iff_quasiIso G _ _ _ (hP i) (ha i)).mp (e.app i).isIso_hom, ?_⟩
    intro i j g
    apply (restrictionSquare_iff _ _ _ _ _ _ _ _ (ha i) (ha j)).mpr
    rw [← transpose_left, ← transpose_right]
    exact congrArg (transpose G (K.obj i) (D.obj j)) (e.hom.naturality g)

/-- A strict diagram of K-flat models and natural chain maps suffices.
Here the common refinement is the model on the larger open itself. -/
theorem chainComparison_of_natural
    (P : J ⥤ CochainComplex (ModuleCat.{u} A) ℤ)
    (p : P ⟶ K) (m : P ⟶ D ⋙ Uc)
    (hP : ∀ i, CochainComplex.KFlat.{u,u} (P.obj i)) (hp : ∀ i, QuasiIso (p.app i))
    (hm : ∀ i, QuasiIso (((adjC).homEquiv _ _).symm (m.app i))) :
    ChainComparison G K D := by
  refine ⟨P.obj, p.app, m.app, hP, hp, hm, ?_⟩
  intro i j g
  refine ⟨P.obj i, 𝟙 _, P.map g, inferInstance, ⟨Homotopy.ofEq ?_⟩, ⟨Homotopy.ofEq ?_⟩⟩
  · rw [Category.id_comp, p.naturality]
  · rw [Category.id_comp]
    exact (m.naturality g).symm

end
end Masullo.ADIV.CoefficientReduction
