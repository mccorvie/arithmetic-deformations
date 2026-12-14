module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.OldRow
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Vertical
import Masullo.PartI.Chapter1.TaylorModel.DeRham.OldColumn_Imports

/-!
# Proposition I.1.7.2.1, p. 50. The old copies in the mixed bicomplex

In the proof of Proposition I.1.7.2.1, the map from NV to the
total complex inserts the old coefficients in form degree zero. We assume the
connection kills those coefficients before normalization. The dual Dold–Kan
projector in the old copies commutes with both differentials and with insertion.
`SlotConnections.oldIncludeBicomplexRetract` splits the augmentation as a map
of bicomplexes. Evaluating in horizontal degree p gives the column reduction
`SlotConnections.oldInclude_quasiIso` on the full completed envelopes.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory SimplexCategory ToricPresentation
open scoped Simplicial TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.up ℕ

namespace VerticalDifferential

section

variable {J V : Type*} [Category* J] [Category* V] [Abelian V]
  {L R : J ⥤ CochainComplex V ℕ} {W : ℕ → J ⥤ CochainComplex V ℕ}
  {a : ∀ q, R ⋙ HomologicalComplex.eval V upN q ⋙ CochainComplex.single₀ V ⟶ W q}
  (D : VerticalDifferential R W a)

local notation "row" => Functor.mapHomologicalComplex (CochainComplex.single₀ V) upN

/-- In the flipped bicomplex the column differential is the given map of rows. -/
theorem column_d (X : J) (p q : ℕ) :
    ((D.bicomplex.obj X).X p).d q (q+1) = ((D.d q).app X).f p :=
  HomologicalComplex.congr_hom
    (show (D.atObject X).d q (q+1) = (D.d q).app X from
      CochainComplex.of_d (fun q => (W q).obj X) (fun q => (D.d q).app X) q) p

private def liftColumn (i : L ⟶ W 0) (hi : ∀ X, i.app X ≫ (D.d 0).app X = 0)
    (X : J) (p : ℕ) :
    (CochainComplex.single₀ V).obj ((L.obj X).X p) ⟶ (D.bicomplex.obj X).X p :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(i.app X).f p, by
    rw [D.column_d]
    exact (HomologicalComplex.congr_hom (hi X) p).trans (HomologicalComplex.zero_f _ _ p)⟩

private theorem liftColumn_zero (i : L ⟶ W 0) (hi : ∀ X, i.app X ≫ (D.d 0).app X = 0)
    (X : J) (p : ℕ) : (D.liftColumn i hi X p).f 0 = (i.app X).f p :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- A natural map into the zeroth row killed by the next differential
induces a natural map of bicomplexes from a single row. -/
def liftRow (i : L ⟶ W 0) (hi : ∀ X, i.app X ≫ (D.d 0).app X = 0) :
    L ⋙ row ⟶ D.bicomplex where
  app X := CochainComplex.ofHom (D.liftColumn i hi X) (fun p => by
    apply HomologicalComplex.from_single_hom_ext
    change ((CochainComplex.single₀ V).map ((L.obj X).d p (p+1))).f 0 ≫
        (D.liftColumn i hi X (p+1)).f 0 =
      (D.liftColumn i hi X p).f 0 ≫ ((W 0).obj X).d p (p+1)
    rw [CochainComplex.single₀_map_f_zero, liftColumn_zero, liftColumn_zero]
    exact ((i.app X).comm p (p+1)).symm)
  naturality X Y f := by
    apply HomologicalComplex.hom_ext
    intro p
    apply HomologicalComplex.from_single_hom_ext
    change ((CochainComplex.single₀ V).map ((L.map f).f p)).f 0 ≫
        (D.liftColumn i hi Y p).f 0 =
      (D.liftColumn i hi X p).f 0 ≫ ((W 0).map f).f p
    rw [CochainComplex.single₀_map_f_zero, liftColumn_zero, liftColumn_zero]
    exact HomologicalComplex.congr_hom (i.naturality f) p

/-- The induced map agrees with the given map on the zeroth row. -/
theorem liftRow_zero (i : L ⟶ W 0) (hi : ∀ X, i.app X ≫ (D.d 0).app X = 0)
    (X : J) (p : ℕ) : (((D.liftRow i hi).app X).f p).f 0 = (i.app X).f p :=
  D.liftColumn_zero i hi X p

end

end VerticalDifferential

namespace SlotConnections

open Vertical

local notation "rowZero" =>
  Functor.mapHomologicalComplex (CochainComplex.single₀ (ModuleCat ℤ)) upN

variable (c : SlotConnections)

/-- Paper: Proposition I.1.7.2.1, p. 50. The partial connection in the distinguished
copy vanishes on the whole image of the completed old envelope in each degree. -/
@[expose] def KillsOld : Prop :=
  ∀ (A : SmoothZ) (p : ℕ) (x : (nerve A).obj ⦋p⦌),
    (c.conn A (p+1)).toLinearMap (oldSlot A p x) = 0

/-- The old coefficient tensored with the empty wedge is a vertical cycle. -/
theorem termD_old (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    c.termD A 0 (p+1) (oldSlot A p x ⊗ₜ[A.obj] zeroFormEquiv A 1) = 0 := by
  rw [zeroFormEquiv_apply A 1 Fin.elim0, one_smul]
  refine ((c.conn A (p+1)).d_tmul_ιMulti_D 0 (oldSlot A p x) Fin.elim0).trans ?_
  rw [hc A p x, map_zero]
  rfl

/-- The normalized inclusion of the old cochains lands in vertical cycles. -/
theorem oldRow_closed (hc : c.KillsOld) (A : SmoothZ) :
    oldRowFormsNat.app A ≫ (c.vertical.d 0).app A = 0 := by
  ext p x : 3
  apply Subtype.ext
  refine (c.vertical_apply A 0 p ((oldRowForms A).f p x)).trans ?_
  exact (congrArg (c.termD A 0 (p+1)) (oldRowForms_apply A p x)).trans (c.termD_old hc A p x.val)

/-- Paper: Proposition I.1.7.2.1, p. 50. Insertion of NV into the zeroth row of W,
as a map of bicomplexes natural in the smooth algebra. -/
def oldInclude (hc : c.KillsOld) : integral ⋙ rowZero ⟶ c.vertical.bicomplex :=
  c.vertical.liftRow oldRowFormsNat (c.oldRow_closed hc)

/-- The vertical degree-zero component is the normalized old-row map. -/
theorem oldInclude_zero (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) :
    (((c.oldInclude hc).app A).f p).f 0 = (oldRowForms A).f p :=
  c.vertical.liftRow_zero oldRowFormsNat (c.oldRow_closed hc) A p

/-- Paper: Proposition I.1.7.2.1, p. 50. A normalized coefficient is inserted
on the first p+1 vertices and tensored with the unit zero-form. -/
theorem oldInclude_apply (hc : c.KillsOld) (A : SmoothZ) (p : ℕ)
    (x : normalizedTerm (nerve A) p) :
    ((((c.oldInclude hc).app A).f p).f 0 x).val =
      oldSlot A p x.val ⊗ₜ[A.obj] zeroFormEquiv A 1 := by
  rw [c.oldInclude_zero]
  exact oldRowForms_apply A p x

/-- The source is concentrated in form degree zero. -/
theorem oldInclude_succ (hc : c.KillsOld) (A : SmoothZ) (p q : ℕ) :
    (((c.oldInclude hc).app A).f p).f (q+1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X upN 0 ((integral.obj A).X p) (q+1)
    (Nat.succ_ne_zero q)).eq_of_src _ _

/-- Paper: Proposition I.1.7.2.1, p. 50. The full vertical column with p+1 old
copies, before taking the joint kernel of the horizontal codegeneracies. -/
@[expose] def fullColumn (A : SmoothZ) (p : ℕ) : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℤ (rowTerm A (forms A q) (p+1)))
    (fun q => ModuleCat.ofHom (c.termD A q (p+1)))
    (fun q => ModuleCat.hom_ext (LinearMap.ext (c.termD_sq A q (p+1))))

/-- The differential of the full column is the extended connection. -/
theorem fullColumn_d (A : SmoothZ) (p q : ℕ) :
    (c.fullColumn A p).d q (q+1) = ModuleCat.ofHom (c.termD A q (p+1)) :=
  CochainComplex.of_d (fun q => ModuleCat.of ℤ (rowTerm A (forms A q) (p+1)))
    (fun q => ModuleCat.ofHom (c.termD A q (p+1))) q

/-- Paper: Proposition I.1.7.2.1, p. 50. The column augmentation for the relative
divided power Poincaré calculation, on all completed old coefficients. -/
def fullInclude (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) :
    (CochainComplex.single₀ (ModuleCat ℤ)).obj (ModuleCat.of ℤ ((nerve A).obj ⦋p⦌)) ⟶
      c.fullColumn A p :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (oldRowTerm A (zeroFormEquiv A 1) p).toIntLinearMap, by
      rw [c.fullColumn_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (congrArg (c.termD A 0 (p+1)) (oldRowTerm_apply A (zeroFormEquiv A 1) p x)).trans
        (c.termD_old hc A p x)⟩

/-- Formula on the full envelope in form degree zero. -/
theorem fullInclude_apply (hc : c.KillsOld) (A : SmoothZ) (p : ℕ)
    (x : (nerve A).obj ⦋p⦌) :
    (c.fullInclude hc A p).f 0 x = oldSlot A p x ⊗ₜ[A.obj] zeroFormEquiv A 1 := by
  have he : (c.fullInclude hc A p).f 0 =
      ModuleCat.ofHom (oldRowTerm A (zeroFormEquiv A 1) p).toIntLinearMap :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  rw [he]
  exact oldRowTerm_apply A (zeroFormEquiv A 1) p x

/-- The differential in the normalized column is the restriction of the full one. -/
theorem column_d_apply (A : SmoothZ) (p q : ℕ) (x : normalizedRow A (forms A q) p) :
    ((((c.vertical.bicomplex.obj A).X p).d q (q+1)) x).val =
      c.termD A q (p+1) x.val := by
  rw [c.vertical.column_d]
  exact c.vertical_apply A q p x

/-- Include the normalized column as a subcomplex of the full column. -/
def columnInclusion (A : SmoothZ) (p : ℕ) :
    (c.vertical.bicomplex.obj A).X p ⟶ c.fullColumn A p :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom
    (normalizedRow A (forms A q) p).subtype.toAddMonoidHom.toIntLinearMap) (fun q => by
      rw [c.fullColumn_d]
      exact ModuleCat.hom_ext (LinearMap.ext (c.column_d_apply A p q)))

/-- The inclusion forgets just the codegeneracy conditions. -/
theorem columnInclusion_apply (A : SmoothZ) (p q : ℕ) (x : normalizedRow A (forms A q) p) :
    (c.columnInclusion A p).f q x = x.val := by rfl

section Projector

open AlgebraicTopology DoldKan Opposite Limits

-- Work additively. The coefficient rings on V and W differ, and the connection
-- differential is only integral-linear.
private def projector (X : CosimplicialObject AddCommGrpCat.{0}) (p : ℕ) :
    X.obj ⦋p⦌ ⟶ X.obj ⦋p⦌ :=
  ((PInfty (X := X.op)).f p).unop

private theorem projector_natural {X Y : CosimplicialObject AddCommGrpCat.{0}} (f : X ⟶ Y)
    (p : ℕ) : projector X p ≫ f.app ⦋p⦌ = f.app ⦋p⦌ ≫ projector Y p :=
  congrArg Quiver.Hom.unop (PInfty_f_naturality p (NatTrans.op f))

private def inKernels (X : CosimplicialObject AddCommGrpCat.{0}) :
    (p : ℕ) → X.obj ⦋p⦌ → Prop
  | 0, _ => True
  | n+1, x => ∀ i : Fin (n+1), X.σ i x = 0

private theorem projector_mem (X : CosimplicialObject AddCommGrpCat.{0})
    (p : ℕ) (x : X.obj ⦋p⦌) : inKernels X p (projector X p x) := by
  cases p with
  | zero => trivial
  | succ n =>
    intro i
    have he : projector X (n+1) ≫ X.σ i = 0 :=
      (congrArg Quiver.Hom.unop (σ_comp_PInfty X.op i)).trans (unop_zero _ _)
    exact ConcreteCategory.congr_hom he x

private theorem projector_fixed (X : CosimplicialObject AddCommGrpCat.{0}) (p : ℕ)
    {Z : AddCommGrpCat.{0}} (a : Z ⟶ X.obj ⦋p⦌) (ha : ∀ z, inKernels X p (a z)) :
    a ≫ projector X p = a := by
  have hv : DegeneraciesVanish (X := X.op) (n := p) a.op := by
    cases p with
    | zero => exact (degeneraciesVanish_zero_iff_true _).mpr trivial
    | succ n =>
      apply (degeneraciesVanish_succ_iff _).mpr
      intro i
      have hz : a ≫ X.σ i = 0 := by
        ext z
        exact ha z i
      exact (congrArg Quiver.Hom.op hz).trans (op_zero _ _)
  have hq := (degeneraciesVanish_iff_QInfty_f_comp (X := X.op) (n := p) a.op).mp hv
  have he := congrArg (· ≫ a.op) (PInfty_f_add_QInfty_f (X := X.op) p)
  rw [Preadditive.add_comp, hq, add_zero, Category.id_comp] at he
  exact congrArg Quiver.Hom.unop he

end Projector

section Diagrams

variable (A : SmoothZ)

private def oldDiagram : CosimplicialObject AddCommGrpCat.{0} :=
  nerve A ⋙ Comparison.underlying ⋙ forget₂ _ AddCommGrpCat

private def formDiagram (q : ℕ) : CosimplicialObject AddCommGrpCat.{0} :=
  rowDiagram A (forms A q) ⋙ forget₂ _ AddCommGrpCat

private theorem old_mem (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    x ∈ normalizedTerm (nerve A) p ↔ inKernels (oldDiagram A) p x := by
  cases p with
  | zero => exact iff_of_true Submodule.mem_top trivial
  | succ n =>
    simp only [normalizedTerm, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    rfl

private theorem form_mem (q p : ℕ) (x : rowTerm A (forms A q) (p+1)) :
    x ∈ normalizedRow A (forms A q) p ↔ inKernels (formDiagram A q) p x := by
  cases p with
  | zero => exact iff_of_true Submodule.mem_top trivial
  | succ n =>
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl

-- The two natural transformations to which we apply the projector.
private def formDifferential (q : ℕ) : formDiagram A q ⟶ formDiagram A (q+1) where
  app a := AddCommGrpCat.ofHom (c.termD A q (a.len+1)).toAddMonoidHom
  naturality _ _ f := by
    ext x
    exact (c.rowMap_d A q f.toOrderHom x).symm

private def oldInsertion : oldDiagram A ⟶ formDiagram A 0 where
  app a := AddCommGrpCat.ofHom (oldRowTerm A (zeroFormEquiv A 1) a.len)
  naturality a b f := by
    ext x
    change oldRowTerm A (zeroFormEquiv A 1) b.len ((nerve A).map f x) =
      (formDiagram A 0).map f (oldRowTerm A (zeroFormEquiv A 1) a.len x)
    erw [oldRowTerm_apply, oldRowTerm_apply]
    exact congrArg (fun z : slot A (b.len+1) => z ⊗ₜ[A.obj] zeroFormEquiv A 1)
      (oldSlot_map A (𝟙 A) f.toOrderHom (keepStar f.toOrderHom)
        (fun j => by rw [keepStar, Fin.lastCases_castSucc]) x).symm

end Diagrams

section Splitting

variable (A : SmoothZ) (p : ℕ)

-- The integral action on the source of oldInclude is obtained by restriction
-- from the completed base, so use uniqueness of the integral module structure.
private def asIntegral {X Y : ModuleCat.{0} ℤ} (f : X →+ Y) : X ⟶ Y :=
  ModuleCat.ofHom (X := X) (Y := Y) { f with
    map_smul' := fun a x =>
      (congrArg f (int_smul_eq_zsmul X.isModule a x)).trans
        ((map_zsmul f a x).trans (int_smul_eq_zsmul Y.isModule a (f x)).symm) }

private def inclOld : (integral.obj A).X p ⟶ ModuleCat.of ℤ ((nerve A).obj ⦋p⦌) :=
  asIntegral (normalizedTerm (nerve A) p).subtype.toAddMonoidHom

private def projOld : ModuleCat.of ℤ ((nerve A).obj ⦋p⦌) ⟶ (integral.obj A).X p :=
  asIntegral ((projector (oldDiagram A) p).hom.codRestrict
    (normalizedTerm (nerve A) p).toAddSubmonoid
    (fun x => (old_mem A p _).mpr (projector_mem _ p x)))

private theorem incl_proj_old : inclOld A p ≫ projOld A p = 𝟙 _ := by
  let a : AddCommGrpCat.of (normalizedTerm (nerve A) p) ⟶ (oldDiagram A).obj ⦋p⦌ :=
    AddCommGrpCat.ofHom (normalizedTerm (nerve A) p).subtype.toAddMonoidHom
  have he := projector_fixed (oldDiagram A) p a (fun x => (old_mem A p _).mp x.property)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := ConcreteCategory.congr_hom he x
  exact Subtype.ext hx

private def projForm (q : ℕ) :
    rowTerm A (forms A q) (p+1) →+ normalizedRow A (forms A q) p :=
  (projector (formDiagram A q) p).hom.codRestrict (normalizedRow A (forms A q) p).toAddSubmonoid
    (fun x => (form_mem A q p _).mpr (projector_mem _ p x))

private theorem projForm_fixed (q : ℕ) (x : normalizedRow A (forms A q) p) :
    projForm A p q x.val = x := by
  let a : AddCommGrpCat.of (normalizedRow A (forms A q) p) ⟶ (formDiagram A q).obj ⦋p⦌ :=
    AddCommGrpCat.ofHom (normalizedRow A (forms A q) p).subtype.toAddMonoidHom
  have he := projector_fixed (formDiagram A q) p a (fun y => (form_mem A q p _).mp y.property)
  have hx := ConcreteCategory.congr_hom he x
  exact Subtype.ext hx

private theorem projForm_d (q : ℕ) (x : rowTerm A (forms A q) (p+1)) :
    (projForm A p (q+1) (c.termD A q (p+1) x)).val =
      c.termD A q (p+1) (projForm A p q x).val := by
  have hx := ConcreteCategory.congr_hom (projector_natural (c.formDifferential A q) p) x
  exact hx.symm

/-- Dual Dold–Kan projection in the old copies, as a morphism of vertical
complexes. Naturality for the differential uses only the old-copy relabellings. -/
def columnProjection : c.fullColumn A p ⟶ (c.vertical.bicomplex.obj A).X p :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (projForm A p q).toIntLinearMap) (fun q => by
    rw [c.fullColumn_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext ((c.projForm_d A p q x).trans
      (c.column_d_apply A p q (projForm A p q x)).symm))

/-- The normalized column is a direct summand of the full column. -/
theorem columnInclusion_projection :
    c.columnInclusion A p ≫ c.columnProjection A p = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro q
  exact ModuleCat.hom_ext (LinearMap.ext (projForm_fixed A p q))

end Splitting

section Horizontal

open AlgebraicTopology DoldKan AlternatingCofaceMapComplex

-- The projector is also a cochain map in the old copies.
private theorem projector_d (X : CosimplicialObject AddCommGrpCat.{0}) (p : ℕ) :
    projector X p ≫ objD X p = objD X p ≫ projector X (p+1) := by
  have h := (PInfty (X := X.op)).comm (p+1) p
  rw [AlternatingFaceMapComplex.obj_d_eq] at h
  rw [d_eq_unop_d]
  exact congrArg Quiver.Hom.unop h.symm

private theorem objD_forget {R : Type} [Ring R] (X : CosimplicialObject (ModuleCat.{0} R))
    (p : ℕ) (x : X.obj ⦋p⦌) :
    objD (X ⋙ forget₂ _ AddCommGrpCat) p x =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • X.δ i x := by
  have he : objD (X ⋙ forget₂ _ AddCommGrpCat) p =
      (forget₂ _ AddCommGrpCat).map (objD X p) := by
    simp only [objD, CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_zsmul]
    rfl
  rw [he]
  change (objD X p).hom x = _
  simp only [objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply]

private theorem formDiagram_d (A : SmoothZ) (q p : ℕ) (x : rowTerm A (forms A q) (p+1)) :
    objD (formDiagram A q) p x = rowStep A (forms A q) (p+1) x := by
  refine (objD_forget (rowDiagram A (forms A q)) p x).trans ?_
  simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (((-1 : ℤ)^i.val) • ·) ?_
  have he : keepStar (δ i).toOrderHom = i.castSucc.succAbove := by
    funext j
    refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [keepStar, Fin.lastCases_last, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
    · rw [keepStar, Fin.lastCases_castSucc, Fin.castSucc_succAbove_castSucc]
      rfl
  change rowMap A (forms A q) (keepStar (δ i).toOrderHom)
    (by rw [keepStar, Fin.lastCases_last]) x = _
  simp only [he]

private theorem projForm_step (A : SmoothZ) (q p : ℕ) (x : rowTerm A (forms A q) (p+1)) :
    (projForm A (p+1) q (rowStep A (forms A q) (p+1) x)).val =
      rowStep A (forms A q) (p+1) (projForm A p q x).val := by
  have hx := ConcreteCategory.congr_hom (projector_d (formDiagram A q) p) x
  refine (congrArg (fun z => (projForm A (p+1) q z).val) (formDiagram_d A q p x).symm).trans ?_
  exact hx.symm.trans (formDiagram_d A q p (projForm A p q x).val)

variable (A : SmoothZ)

/-- The alternating horizontal differential between full columns. -/
def fullStep (p : ℕ) : c.fullColumn A p ⟶ c.fullColumn A (p+1) :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom
    (rowStep A (forms A q) (p+1)).toAddMonoidHom.toIntLinearMap) (fun q => by
      rw [c.fullColumn_d, c.fullColumn_d]
      exact ModuleCat.hom_ext (LinearMap.ext (c.rowStep_d A q p)))

/-- Paper: Proposition I.1.7.2.1, p. 50. W with the alternating coface
differential in the old copies, before normalization. -/
@[expose] def fullBicomplex : HomologicalComplex₂ (ModuleCat.{0} ℤ) upN upN :=
  CochainComplex.of (c.fullColumn A) (c.fullStep A) (fun p => by
    apply HomologicalComplex.hom_ext
    intro q
    exact ModuleCat.hom_ext (LinearMap.ext (rowStep_sq A (forms A q) (p+1))))

/-- Horizontal differential on the full bicomplex in bidegree (p,q). -/
theorem fullBicomplex_d_apply (p q : ℕ) (x : rowTerm A (forms A q) (p+1)) :
    ((c.fullBicomplex A).d p (p+1)).f q x = rowStep A (forms A q) (p+1) x := by
  rw [show (c.fullBicomplex A).d p (p+1) = c.fullStep A p from
    CochainComplex.of_d (c.fullColumn A) (c.fullStep A) p]
  rfl

/-- The normalized bicomplex is a direct summand of the alternating bicomplex.
The same column projections commute with both differentials. -/
def bicomplexRetract : Retract (c.vertical.bicomplex.obj A) (c.fullBicomplex A) where
  i := CochainComplex.ofHom (c.columnInclusion A) (fun p => by
    ext q x : 3
    exact (rowComplex_d A (forms A q) p x).trans (c.fullBicomplex_d_apply A p q x.val).symm)
  r := CochainComplex.ofHom (c.columnProjection A) (fun p => by
    ext q x : 3
    apply Subtype.ext
    refine (congrArg (fun z => (projForm A (p+1) q z).val) (c.fullBicomplex_d_apply A p q x)).trans ?_
    exact (projForm_step A q p x).trans (rowComplex_d A (forms A q) p (projForm A p q x)).symm)
  retract := HomologicalComplex.hom_ext _ _ (c.columnInclusion_projection A)

/-- In each column the section is the inclusion of the joint kernel. -/
theorem bicomplexRetract_i_f (p : ℕ) :
    (c.bicomplexRetract A).i.f p = c.columnInclusion A p := by rfl

/-- In each column the retraction is the vertical cochain projection. -/
theorem bicomplexRetract_r_f (p : ℕ) :
    (c.bicomplexRetract A).r.f p = c.columnProjection A p := by rfl

/-- Alternating sum of the cofaces of the completed integral envelope. -/
def fullOldStep (p : ℕ) :
    ModuleCat.of ℤ ((nerve A).obj ⦋p⦌) ⟶ ModuleCat.of ℤ ((nerve A).obj ⦋p+1⦌) :=
  ModuleCat.ofHom (objD (oldDiagram A) p).hom.toIntLinearMap

/-- The integral alternating cochains of V before normalization. -/
@[expose] def fullIntegral : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of ℤ ((nerve A).obj ⦋p⦌)) (fullOldStep A) (fun p => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := ConcreteCategory.congr_hom (d_squared (oldDiagram A) p) x
    exact hx)

private theorem fullIntegral_d (p : ℕ) :
    (fullIntegral A).d p (p+1) = fullOldStep A p :=
  CochainComplex.of_d (fun p => ModuleCat.of ℤ ((nerve A).obj ⦋p⦌)) (fullOldStep A) p

/-- The horizontal differential of V acts on all coefficients by alternating cofaces. -/
theorem fullIntegral_d_apply (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    (fullIntegral A).d p (p+1) x =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • (nerve A).map (δ i) x := by
  rw [fullIntegral_d]
  exact objD_forget (nerve A ⋙ Comparison.underlying) p x

private theorem inclOld_d (p : ℕ) (x : normalizedTerm (nerve A) p) :
    ((integral.obj A).d p (p+1) x).val = (fullIntegral A).d p (p+1) x.val :=
  (integral_d_val A p x).trans (fullIntegral_d_apply A p x.val).symm

private theorem projOld_d (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    (projOld A (p+1) ((fullIntegral A).d p (p+1) x)).val =
      (fullIntegral A).d p (p+1) (projOld A p x).val := by
  rw [fullIntegral_d]
  have hx := ConcreteCategory.congr_hom (projector_d (oldDiagram A) p) x
  exact hx.symm

/-- The source NV splits off the alternating cochains of V by the same projector. -/
def integralRetract : Retract (integral.obj A) (fullIntegral A) where
  i := CochainComplex.ofHom (inclOld A) (fun p =>
    ModuleCat.hom_ext (LinearMap.ext (inclOld_d A p)))
  r := CochainComplex.ofHom (projOld A) (fun p => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext ((projOld_d A p x).trans (inclOld_d A p (projOld A p x)).symm))
  retract := HomologicalComplex.hom_ext _ _ (incl_proj_old A)

end Horizontal

section Augmentation

local notation "single" => CochainComplex.single₀ (ModuleCat ℤ)

private theorem fullInclude_step (hc : c.KillsOld) (A : SmoothZ) (p : ℕ)
    (x : (nerve A).obj ⦋p⦌) :
    (c.fullInclude hc A (p+1)).f 0 ((fullIntegral A).d p (p+1) x) =
      ((c.fullBicomplex A).d p (p+1)).f 0 ((c.fullInclude hc A p).f 0 x) := by
  rw [fullIntegral_d_apply, c.fullInclude_apply, c.fullInclude_apply]
  erw [c.fullBicomplex_d_apply, ← oldRowTerm_apply, ← oldRowTerm_apply]
  change _ = rowStep A (zeroForms A) (p+1) (oldRowTerm A (zeroFormEquiv A 1) p x)
  simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
    oldRowTerm_coface]

/-- The augmentation before normalization is itself a map of bicomplexes. -/
def fullOldInclude (hc : c.KillsOld) (A : SmoothZ) :
    (rowZero).obj (fullIntegral A) ⟶ c.fullBicomplex A :=
  CochainComplex.ofHom (c.fullInclude hc A) (fun p => by
    apply HomologicalComplex.from_single_hom_ext
    change ((CochainComplex.single₀ _).map ((fullIntegral A).d p (p+1))).f 0 ≫
        (c.fullInclude hc A (p+1)).f 0 =
      (c.fullInclude hc A p).f 0 ≫ ((c.fullBicomplex A).d p (p+1)).f 0
    rw [CochainComplex.single₀_map_f_zero]
    exact ModuleCat.hom_ext (LinearMap.ext (c.fullInclude_step hc A p)))

/-- Evaluation recovers the unnormalized column augmentation. -/
theorem fullOldInclude_f (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) :
    (c.fullOldInclude hc A).f p = c.fullInclude hc A p := by rfl

private theorem oldInclude_incl (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) :
    (single).map (inclOld A p) ≫ c.fullInclude hc A p =
      ((c.oldInclude hc).app A).f p ≫ c.columnInclusion A p := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (c.fullInclude_apply hc A p x.val).trans (c.oldInclude_apply hc A p x).symm

-- Naturality of the very same projector for inserting the old copies.
private theorem projForm_old (A : SmoothZ) (p : ℕ) (x : (nerve A).obj ⦋p⦌) :
    oldSlot A p (projOld A p x).val ⊗ₜ[A.obj] zeroFormEquiv A 1 =
      (projForm A p 0 (oldSlot A p x ⊗ₜ[A.obj] zeroFormEquiv A 1)).val := by
  have hx := ConcreteCategory.congr_hom (projector_natural (oldInsertion A) p) x
  have he : oldRowTerm A (zeroFormEquiv A 1) p (projOld A p x).val =
      (projForm A p 0 (oldRowTerm A (zeroFormEquiv A 1) p x)).val := hx
  erw [oldRowTerm_apply, oldRowTerm_apply] at he
  exact he

private theorem oldInclude_proj (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) :
    (single).map (projOld A p) ≫ ((c.oldInclude hc).app A).f p =
      c.fullInclude hc A p ≫ c.columnProjection A p := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine (c.oldInclude_apply hc A p (projOld A p x)).trans ?_
  exact (projForm_old A p x).trans
    (congrArg (fun z => (projForm A p 0 z).val) (c.fullInclude_apply hc A p x).symm)

/-- Both splittings commute with the augmentation, giving a retract of maps
of bicomplexes before evaluating at any horizontal degree. -/
def oldIncludeBicomplexRetract (hc : c.KillsOld) (A : SmoothZ) :
    RetractArrow ((c.oldInclude hc).app A) (c.fullOldInclude hc A) :=
  let s := (integralRetract A).map rowZero
  let t := c.bicomplexRetract A
  ⟨Arrow.homMk s.i t.i (HomologicalComplex.hom_ext _ _ (c.oldInclude_incl hc A)),
    Arrow.homMk s.r t.r (HomologicalComplex.hom_ext _ _ (c.oldInclude_proj hc A)),
    Arrow.hom_ext _ _ s.retract t.retract⟩

/-- Paper: Proposition I.1.7.2.1, p. 50. In each horizontal degree the normalized
column augmentation is a retract of the full augmentation in the arrow category
of vertical complexes. This includes the splitting on the source NV. -/
def oldIncludeRetract (hc : c.KillsOld) (A : SmoothZ) (p : ℕ) :
    RetractArrow (((c.oldInclude hc).app A).f p) (c.fullInclude hc A p) :=
  RetractArrow.map (c.oldIncludeBicomplexRetract hc A) (HomologicalComplex.eval _ upN p)

/-- Paper: Proposition I.1.7.2.1, p. 50. The relative divided power Poincaré
comparison for the full column suffices for the normalized column in degree p. -/
theorem oldInclude_quasiIso (hc : c.KillsOld) (A : SmoothZ) (p : ℕ)
    (h : QuasiIso (c.fullInclude hc A p)) : QuasiIso (((c.oldInclude hc).app A).f p) :=
  quasiIso_of_retractArrow (c.oldIncludeRetract hc A p)

attribute [local instance] AffineCris.cochainSigns

/-- Paper: Proposition I.1.7.2.1, p. 50. The full column comparisons give the
natural quasi-isomorphism from NV into the total mixed complex. -/
theorem fromRow_oldInclude_quasiIso (hc : c.KillsOld)
    (h : ∀ (A : SmoothZ) (p : ℕ), QuasiIso (c.fullInclude hc A p)) (A : SmoothZ) :
    QuasiIso ((fromRow (c.oldInclude hc)).app A) :=
  fromRow_quasiIso _ (fun B p => c.oldInclude_quasiIso hc B p (h B p)) A

end Augmentation

end SlotConnections

end Masullo.ADII.Affine.ClassicalCech
