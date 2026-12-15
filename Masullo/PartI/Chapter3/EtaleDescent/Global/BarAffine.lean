module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.AffineBar
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmallCharts
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Core
import Masullo.PartI.Chapter3.EtaleDescent.Global.BarAffine_Imports

/-!
# The global bar functor and its affine restriction

Paper: Theorem I.3.2.1.4, p. 84.
On each affine, appending the identity chart contracts the bar direction
in every coefficient degree. Swapping the two simplex directions lets us
apply the rowwise diagonal comparison. We pass to normalized cochains
before using the supplied algebra totalization.
-/

noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
open Masullo.ADII.Affine Higher Higher.IAlgebra AlgebraicGeometry

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Sm" => smoothRings.FullSubcategory
local notation "SmSch" => smoothSchemes.FullSubcategory

namespace AffineBar

section Contraction

open Preadditive

variable {A : Type*} [Category* A] [Abelian A] (Y : CosimplicialObject A)

local notation "Alt" => alternatingCofaceMapComplex A

private lemma alt_d (n : ℕ) :
    ((Alt).obj Y).d n (n + 1) = AlternatingCofaceMapComplex.objD Y n :=
  CochainComplex.of_d (fun j ↦ Y.obj ⦋j⦌) (AlternatingCofaceMapComplex.objD Y) n

private lemma alt_d_zero :
    ((Alt).obj Y).d 0 1 = Y.δ (0 : Fin 2) - Y.δ (Fin.last 1) := by
  rw [alt_d Y 0, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  rfl

variable (s : (n : ℕ) → Y.obj ⦋n + 1⦌ ⟶ Y.obj ⦋n⦌)

-- The nonfinal cofaces commute with s. The last one gives the identity.
private lemma alt_d_comp_extra (n : ℕ)
    (hl : Y.δ (Fin.last (n + 2)) ≫ s (n + 1) = 𝟙 _)
    (hc : ∀ i : Fin (n + 2), Y.δ i.castSucc ≫ s (n + 1) = s n ≫ Y.δ i) :
    AlternatingCofaceMapComplex.objD Y (n + 1) ≫ s (n + 1) =
      s n ≫ AlternatingCofaceMapComplex.objD Y n + (-1 : ℤ) ^ (n + 2) • 𝟙 _ := by
  rw [AlternatingCofaceMapComplex.objD,
    Fin.sum_univ_castSucc, add_comp, zsmul_comp, hl, AlternatingCofaceMapComplex.objD]
  simp only [Fin.val_last, Fin.val_castSucc, sum_comp, zsmul_comp, hc, comp_sum, comp_zsmul]

private lemma cancel_signs {V : Type*} [AddCommGroup V] (x y : V) (n : ℕ) :
    (-1 : ℤ) ^ (n + 1) • (x + (-1 : ℤ) ^ (n + 1) • y) + (-1 : ℤ) ^ n • x = y := by
  rw [smul_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, pow_succ,
    mul_neg_one, neg_smul, add_comm _ y, add_assoc, neg_add_cancel, add_zero]

-- The signed extra codegeneracy is a homotopy to the degree-zero projector.
private def contractionHomotopy (p : (Alt).obj Y ⟶ (Alt).obj Y)
    (h₀ : Y.δ (0 : Fin 2) ≫ s 0 = p.f 0)
    (hp : ∀ n, p.f (n + 1) = 0)
    (hl : ∀ n, Y.δ (Fin.last (n + 1)) ≫ s n = 𝟙 _)
    (hc : ∀ n (i : Fin (n + 2)), Y.δ i.castSucc ≫ s (n + 1) = s n ≫ Y.δ i) :
    Homotopy (𝟙 _) p where
  hom i j := if e : j + 1 = i then e ▸ ((-1 : ℤ) ^ (j + 1) • s j) else 0
  zero _ _ h := dite_eq_right h
  comm i := by
    rw [HomologicalComplex.id_f, Homotopy.dNext_cochainComplex, dite_eq_left rfl]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, add_zero, alt_d_zero]
      erw [pow_one, neg_smul, one_smul, comp_neg, sub_comp, h₀, hl, neg_sub, sub_add_cancel]
      rfl
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex, dite_eq_left rfl, hp, add_zero]
      erw [alt_d Y (n + 1), alt_d Y n, comp_zsmul, zsmul_comp,
        alt_d_comp_extra Y s n (hl _) (hc n), cancel_signs]
      rfl

variable {Y} {B : A}

private def projectZero (r : Y.obj ⦋0⦌ ⟶ B) :
    (Alt).obj Y ⟶ (Alt).obj ((Functor.const SimplexCategory).obj B) where
  f
    | 0 => r
    | _ + 1 => 0
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    cases n with
    | zero =>
      rw [alt_d_zero]
      change r ≫ (𝟙 B - 𝟙 B) = ((Alt).obj Y).d 0 1 ≫ 0
      rw [sub_self, comp_zero, comp_zero]
      rfl
    | succ n => exact zero_comp.trans comp_zero.symm

private theorem quasiIso_of_extra
    (a : (Functor.const SimplexCategory).obj B ⟶ Y)
    (r : Y.obj ⦋0⦌ ⟶ B)
    (hr : a.app ⦋0⦌ ≫ r = 𝟙 B)
    (h₀ : Y.δ (0 : Fin 2) ≫ s 0 = r ≫ a.app ⦋0⦌)
    (hl : ∀ n, Y.δ (Fin.last (n + 1)) ≫ s n = 𝟙 _)
    (hc : ∀ n (i : Fin (n + 2)), Y.δ i.castSucc ≫ s (n + 1) = s n ≫ Y.δ i) :
    QuasiIso ((Alt).map a) := by
  let e : HomotopyEquiv ((Alt).obj _) ((Alt).obj Y) :=
    { hom := (Alt).map a
      inv := projectZero r
      homotopyHomInvId := by
        apply Homotopy.symm
        apply contractionHomotopy _ (fun _ => 𝟙 B)
        · exact (Category.id_comp _).trans hr.symm
        · intro n
          exact comp_zero
        · intro n
          exact Category.id_comp _
        · intro n i
          rfl
      homotopyInvHomId :=
        (contractionHomotopy Y s _ h₀ (fun _ => zero_comp) hl hc).symm }
  exact e.quasiIso_hom

end Contraction

section Rows

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  {E : Type 1} [Category.{0} E] [HasProducts.{0} E]
  {A : Type*} [Category* A] [Abelian A]
  (U : C ⥤ D) [U.Full] [U.Faithful] (F : Cᵒᵖ ⥤ E) (X : C) (L : E ⥤ A)

/-- The bar augmentation is a quasi-isomorphism on alternating cochains after
any functor to an abelian category. The functor need not preserve products. -/
public theorem quasiIso_augmentation :
    QuasiIso ((alternatingCofaceMapComplex A).map
      (Functor.whiskerRight ((augmentation U F).app (op X)) L)) := by
  let e := Functor.constComp SimplexCategory (F.obj (op X)) L
  rw [← quasiIso_iff_comp_left ((alternatingCofaceMapComplex A).map e.inv), ← Functor.map_comp]
  refine quasiIso_of_extra (Y := (bar U F).obj (op (U.obj X)) ⋙ L)
    (B := L.obj (F.obj (op X))) (fun n => L.map (extra U F X n))
    (e.inv ≫ Functor.whiskerRight ((augmentation U F).app (op X)) L)
    (L.map (retraction U F X)) ?_ ?_ ?_ ?_
  · erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
    exact (L.map_comp _ _).symm.trans
      ((congrArg L.map (augmentation_retraction U F X)).trans (L.map_id _))
  · erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
    exact (L.map_comp _ _).symm.trans
      ((congrArg L.map (first_comp_extra U F X)).trans (L.map_comp _ _))
  · intro n
    exact (L.map_comp _ _).symm.trans
      ((congrArg L.map (last_comp_extra U F X n)).trans (L.map_id _))
  · intro n i
    exact (L.map_comp _ _).symm.trans
      ((congrArg L.map (δ_comp_extra U F X i)).trans (L.map_comp _ _))

end Rows

section Transpose

variable {E A : Type*} [Category* E] [Category* A] [Abelian A]
  (L : E ⥤ A)

local notation "Δ" => SimplexCategory
local notation "W" => Functor.obj (Functor.whiskeringRight Δ E A) L

-- On the diagonal, changing the order of the operators amounts to naturality.
private def diagFlipIso (Y : Δ ⥤ Δ ⥤ E) :
    Functor.diag Δ ⋙ Functor.uncurry.obj (Y.flip ⋙ W) ≅
      (Functor.diag Δ ⋙ Functor.uncurry.obj Y) ⋙ L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j θ
    change (L.map ((Y.obj i).map θ) ≫ L.map ((Y.map θ).app j)) ≫ 𝟙 _ =
      𝟙 _ ≫ L.map ((Y.map θ).app i ≫ (Y.obj j).map θ)
    rw [Category.comp_id, Category.id_comp, ← L.map_comp, (Y.map θ).naturality])

private def diagConstIso (P : Δ ⥤ E) :
    Functor.diag Δ ⋙ Functor.uncurry.obj (((Functor.const Δ).obj P).flip ⋙ W) ≅ P ⋙ L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j θ
    change (L.map (P.map θ) ≫ L.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ L.map (P.map θ)
    rw [L.map_id, Category.comp_id, Category.comp_id, Category.id_comp])

private theorem diagonal_of_columns {P : Δ ⥤ E} {Y : Δ ⥤ Δ ⥤ E}
    (a : (Functor.const Δ).obj P ⟶ Y)
    (f : P ⟶ Functor.diag Δ ⋙ Functor.uncurry.obj Y)
    (hf : ∀ i, f.app i = (a.app i).app i)
    (ha : ∀ i, QuasiIso ((alternatingCofaceMapComplex A).map
      (Functor.whiskerRight a ((evaluation Δ E).obj i ⋙ L)))) :
    QuasiIso ((alternatingCofaceMapComplex A).map (Functor.whiskerRight f L)) := by
  let b := Functor.whiskerRight ((flipFunctor _ _ _).map a) W
  let d := Functor.whiskerLeft (Functor.diag Δ) (Functor.uncurry.map b)
  have hd : QuasiIso ((alternatingCofaceMapComplex A).map d) :=
    quasiIso_diagonal_of_rows b ha
  have he : (diagConstIso L P).hom ≫ Functor.whiskerRight f L =
      d ≫ (diagFlipIso L Y).hom := by
    refine NatTrans.ext (funext fun i => ?_)
    change 𝟙 _ ≫ L.map (f.app i) = L.map ((a.app i).app i) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, hf]
  rw [← quasiIso_iff_comp_left ((alternatingCofaceMapComplex A).map (diagConstIso L P).hom),
    ← Functor.map_comp, he, Functor.map_comp]
  exact quasiIso_comp _ _

end Transpose

section Diagonal

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  {E : Type 1} [Category.{0} E] [HasProducts.{0} E]
  {A : Type*} [Category* A] [Abelian A]
  (U : C ⥤ D) [U.Full] [U.Faithful] (G : Cᵒᵖ ⥤ SimplexCategory ⥤ E)

/-- For cosimplicial coefficients the diagonal augmentation on every realized
chart is a quasi-isomorphism on alternating cochains after applying `L`. -/
public theorem quasiIso_diagonalAugmentation (X : Cᵒᵖ) (L : E ⥤ A) :
    QuasiIso ((alternatingCofaceMapComplex A).map
      (Functor.whiskerRight ((diagonalAugmentation U G).app X) L)) :=
  diagonal_of_columns L ((augmentation U G).app X) ((diagonalAugmentation U G).app X)
    (fun _ => rfl) (fun i => quasiIso_augmentation U G X.unop ((evaluation _ _).obj i ⋙ L))

end Diagonal

section Normalization

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  (U : C ⥤ D) [U.Full] [U.Faithful]
  (G : Cᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh)

/-- Paper: Theorem I.3.2.1.4, p. 84. The affine diagonal comparison is a
quasi-isomorphism for the joint-kernel normalization used in §I.1.6.4, for any
fully faithful realization and any cosimplicial algebra coefficients. -/
public theorem quasiIso_normalizeMap_diagonalAugmentation (X : Cᵒᵖ) :
    QuasiIso (normalizeMap ((diagonalAugmentation U G).app X)) := by
  let f := (diagonalAugmentation U G).app X
  let L := forget₂ (CommAlgCat.{0} Sh) (AlgCat.{0} Sh) ⋙
    forget₂ (AlgCat.{0} Sh) (ModuleCat.{0} Sh)
  have h := quasiIso_diagonalAugmentation U G X L
  have h₁ := quasiIso_normalizationInclusion (G.obj X)
  have h₂ := quasiIso_normalizationInclusion ((U.op ⋙ diagonal U G).obj X)
  change QuasiIso (normalization.map f)
  rw [← quasiIso_iff_comp_right _ (normalizationInclusion.app ((U.op ⋙ diagonal U G).obj X)),
    normalizationInclusion.naturality]
  exact quasiIso_comp (hφ := h₁) (hφ' := h) _ _

end Normalization

end AffineBar

namespace BarAffine

/-- Paper: Theorem I.3.2.1.4, p. 84. Pull the common affine algebra diagram
back to the small category of charts. -/
@[expose] public def coefficients : SmallCharts.Cᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh :=
  SmallCharts.equiv.leftOp.functor ⋙ commonFunctor

/-- Paper: Theorem I.3.2.1.4, p. 84. The diagonal of the bar construction over
all smooth affine charts, restricted to smooth schemes. -/
@[expose] public def diagram : SmSchᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh :=
  smoothSchemes.ι.op ⋙ AffineBar.diagonal SmallCharts.U coefficients

/-- Paper: Theorem I.3.2.1.4, p. 84. A candidate global algebra functor with
strict pullbacks along all morphisms of smooth schemes. -/
@[expose] public def value {M : DiscreteModel} (T : Totalization M) : SmSchᵒᵖ ⥤ IAlgebra :=
  diagram ⋙ T.total

/-- The smooth spectrum functor using the chosen small representatives. -/
@[expose] public def spec : Smᵒᵖ ⥤ SmSch :=
  smoothSchemes.lift (SmallCharts.equiv.inverse ⋙ SmallCharts.U)
    (fun X => SmallCharts.smooth_U (SmallCharts.equiv.inverse.obj X))

/-- The chosen representatives identify naturally with the usual spectra. -/
public def specIso : spec ⋙ smoothSchemes.ι ≅ smoothRings.ι.op ⋙ Scheme.Spec :=
  SmallCharts.factorIso

/-- Paper: Theorem I.3.2.1.4, p. 84. The comparison from the affine algebra
to the diagonal is natural for every map of smooth ℤ-algebras. -/
@[expose] public def affineAugmentation : commonFunctor ⟶ spec.rightOp ⋙ diagram :=
  (Functor.isoWhiskerRight SmallCharts.equiv.leftOp.counitIso.symm commonFunctor).hom ≫
    Functor.whiskerLeft SmallCharts.equiv.leftOp.inverse
      (AffineBar.diagonalAugmentation SmallCharts.U coefficients)

/-- The component first transports coefficients to the representative via
the counit and then uses the augmentation at that chart. -/
public theorem affineAugmentation_app (A : Sm) :
    affineAugmentation.app A =
      commonFunctor.map (SmallCharts.equiv.leftOp.counitIso.inv.app A) ≫
        (AffineBar.diagonalAugmentation SmallCharts.U coefficients).app
          (SmallCharts.equiv.leftOp.inverse.obj A) := rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. The affine comparison is already a
quasi-isomorphism on normalized cochains, before algebra totalization. -/
public theorem quasiIso_affineAugmentation (A : Sm) :
    QuasiIso (normalizeMap (affineAugmentation.app A)) := by
  erw [affineAugmentation_app, normalizeMap_comp]
  exact quasiIso_comp (hφ := quasiIso_of_isIso
    (normalization.map (commonFunctor.map (SmallCharts.equiv.leftOp.counitIso.inv.app A))))
    (hφ' := AffineBar.quasiIso_normalizeMap_diagonalAugmentation
      SmallCharts.U coefficients (SmallCharts.equiv.leftOp.inverse.obj A)) _ _

/-- Paper: Theorem I.3.2.1.4, p. 84. Natural comparison of the affine algebra
functor with the restriction of the global bar value. -/
@[expose] public def affineComparison {M : DiscreteModel} (T : Totalization M) :
    algebraFunctor T ⟶ spec.rightOp ⋙ value T :=
  Functor.whiskerRight affineAugmentation T.total

/-- Paper: Theorem I.3.2.1.4, p. 84. The natural comparison is a weak
equivalence on the whole diagram of smooth ℤ-algebras. -/
public theorem affineComparison_weak {M : DiscreteModel} (T : Totalization M) :
    diagramEquivalences weakEquivalences _ (affineComparison T) :=
  fun A => (total_weak_iff T (affineAugmentation.app A)).mpr (quasiIso_affineAugmentation A)

/-- Paper: Theorem I.3.2.1.4, p. 84. The bar value satisfies the affine
agreement field of `GlobalModel`. The common target is the restriction
of the bar value itself. -/
public theorem affineAgreement {M : DiscreteModel} (T : Totalization M) :
    ∃ (spec : smoothRings.FullSubcategoryᵒᵖ ⥤ SmSch)
      (_ : spec ⋙ smoothSchemes.ι ≅ smoothRings.ι.op ⋙ Scheme.Spec)
      (W : smoothRings.FullSubcategory ⥤ IAlgebra) (l : spec.rightOp ⋙ value T ⟶ W)
      (r : algebraFunctor T ⟶ W),
      diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r := by
  refine ⟨spec, specIso, spec.rightOp ⋙ value T, 𝟙 _, affineComparison T, ?_,
    affineComparison_weak T⟩
  intro A
  exact quasiIso_of_isIso (underlying.map (𝟙 _))

end BarAffine

end Masullo.ADII.Descent
