module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.Labels
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineOpenLimit.Bar
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineOpenLimit.Cover
import Masullo.PartI.Chapter3.EtaleDescent.Global.BarCovers_Imports
import Mathlib.CategoryTheory.Category.ULift

/-!
# Global sections from all affine opens

ADII v1, Theorem 7.3.1, p. 16 (lines 926–955), and Theorem 8.2.1,
p. 18 (lines 1162–1187). Compare the cosimplicial replacement over
the affine basis with the hypercover by affine refinements of faces.
The common diagram uses chains of affine opens inside each component.

* Over an affine component append the identity to contract its bar.
* Over a fixed chain append the chain's last open to the face labels.

Both comparisons are algebra maps before totalization. The normalized
cochain calculation tests weak equivalences of precisely these maps.
-/

noncomputable section
namespace Masullo.ADII.Site
namespace OpenLimit
open CategoryTheory Limits Opposite AlgebraicTopology AlgebraicGeometry
open Masullo.ADII.Affine Higher Higher.IAlgebra Descent
open scoped Simplicial

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "CosAlg" => (SimplexCategory ⥤ CommAlgCat Sh : Type 1)

-- The contraction and diagonal tests of Sec7i_BarAffine and
-- Sec7i_BarCovers, applied here to the other simplex direction.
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

local notation "Δ" => SimplexCategory

section Products

-- The product theorem for quasi-isomorphisms uses ℤ-indexed complexes.
-- Extension by zero preserves products and reflects quasi-isomorphisms.
private theorem extend_products (I : Type) :
    PreservesLimitsOfShape (Discrete I)
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro j
  by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    exact preservesLimitsOfShape_of_natIso
      (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso (ModuleCat Sh) hn).symm
  · apply Functor.preservesLimitsOfShape_of_isZero
    rw [Functor.isZero_iff]
    exact fun K => K.isZero_extend_X _ j (fun n hn => hj ⟨n, hn⟩)

private theorem quasiIso_product {I : Type} {X Y : I → CosAlg} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, QuasiIso (normalizeMap (f i))) :
    QuasiIso (normalizeMap (Limits.Pi.map f)) := by
  have := normalization_preservesProducts I (fun Z i => normalizeMap_apply_val (Pi.π Z i))
  have := extend_products I
  let F := normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)
  have hs := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} Sh) (I := I)
  apply (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
  refine hs.condition _ _ _ _ (isLimitOfHasProductOfPreservesLimit F X)
    (isLimitOfHasProductOfPreservesLimit F Y) (Discrete.natTrans (fun j => F.map (f j.as)))
    (fun j => (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (hf j.as))
    (F.map (Limits.Pi.map f)) ?_
  intro j
  change F.map (Limits.Pi.map f) ≫ F.map (Pi.π Y j.as) = F.map (Pi.π X j.as) ≫ F.map (f j.as)
  rw [← F.map_comp, Pi.map_π, F.map_comp]

end Products

section Diagonal

local notation "L" => (forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh) :
  CommAlgCat Sh ⥤ ModuleCat Sh)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Sh)

-- Compare the joint kernels with alternating cochains on both sides of a map.
private theorem quasiIso_normalize_iff {X Y : CosAlg} (f : X ⟶ Y) :
    QuasiIso (normalizeMap f) ↔ QuasiIso ((Alt).map (Functor.whiskerRight f L)) := by
  have := quasiIso_normalizationInclusion X
  have := quasiIso_normalizationInclusion Y
  change QuasiIso (normalization.map f) ↔ _
  rw [← quasiIso_iff_comp_right _ (normalizationInclusion.app Y),
    normalizationInclusion.naturality, quasiIso_iff_comp_left]
  rfl

private theorem quasiIso_diagonal {X Y : Δ ⥤ CosAlg} (f : X ⟶ Y)
    (hf : ∀ a, QuasiIso (normalizeMap (f.app a))) :
    QuasiIso (normalizeMap (Functor.whiskerLeft (Functor.diag Δ) (Functor.uncurry.map f))) := by
  apply (quasiIso_normalize_iff _).mpr
  let W := (Functor.whiskeringRight Δ (CommAlgCat.{0} Sh) (ModuleCat.{0} Sh)).obj L
  exact quasiIso_diagonal_of_rows (Functor.whiskerRight f W)
    (fun a => (quasiIso_normalize_iff _).mp (hf a))

end Diagonal

section Joint
local notation "L" => (forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh) :
  CommAlgCat Sh ⥤ ModuleCat Sh)

private theorem of_extra {P : CosAlg} {D : Δ ⥤ CosAlg}
    (a : (Functor.const Δ).obj P ⟶ D)
    (f : P ⟶ Functor.diag Δ ⋙ Functor.uncurry.obj D)
    (hf : ∀ i, f.app i = (a.app i).app i)
    (r : ∀ i, (D.obj ⦋0⦌).obj i ⟶ P.obj i)
    (s : ∀ i (n : ℕ), (D.obj ⦋n + 1⦌).obj i ⟶ (D.obj ⦋n⦌).obj i)
    (hr : ∀ i, (a.app ⦋0⦌).app i ≫ r i = 𝟙 _)
    (h₀ : ∀ i, (D.map (SimplexCategory.δ (0 : Fin 2))).app i ≫ s i 0 =
      r i ≫ (a.app ⦋0⦌).app i)
    (hl : ∀ i n, (D.map (SimplexCategory.δ (Fin.last (n + 1)))).app i ≫ s i n = 𝟙 _)
    (hc : ∀ i n (j : Fin (n + 2)), (D.map (SimplexCategory.δ j.castSucc)).app i ≫ s i (n+1) =
      s i n ≫ (D.map (SimplexCategory.δ j)).app i) :
    QuasiIso (normalizeMap f) := by
  apply (quasiIso_normalize_iff _).mpr
  apply diagonal_of_columns (L) a f hf
  intro i
  let E := (evaluation Δ (CommAlgCat.{0} Sh)).obj i ⋙ L
  let e := Functor.constComp Δ P E
  rw [← quasiIso_iff_comp_left ((alternatingCofaceMapComplex _).map e.inv), ← Functor.map_comp]
  refine quasiIso_of_extra (Y := D ⋙ E) (B := E.obj P) (fun n => (L).map (s i n))
    (e.inv ≫ Functor.whiskerRight a E) ((L).map (r i)) ?_ ?_ ?_ ?_
  · erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
    exact ((L).map_comp _ _).symm.trans ((congrArg (L).map (hr i)).trans ((L).map_id _))
  · erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp]
    exact ((L).map_comp _ _).symm.trans ((congrArg (L).map (h₀ i)).trans ((L).map_comp _ _))
  · intro n
    exact ((L).map_comp _ _).symm.trans ((congrArg (L).map (hl i n)).trans ((L).map_id _))
  · intro n j
    exact ((L).map_comp _ _).symm.trans ((congrArg (L).map (hc i n j)).trans ((L).map_comp _ _))

end Joint

attribute [local instance] uliftCategory

section Opens
variable (Y : SmSch)

private def basis : Y.obj.affineOpens ⥤ ULift.{1} Y.obj.Opens where
  obj V := ULift.up V.val
  map {U V} f := homOfLE (show U.val ≤ V.val from leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance instFullOpenBasis : (basis Y).Full where
  map_surjective {U V} f :=
    ⟨homOfLE (show U ≤ V from leOfHom (show U.val ⟶ V.val from f)), Subsingleton.elim _ _⟩

private instance instFaithfulOpenBasis : (basis Y).Faithful where
  map_injective _ := Subsingleton.elim _ _

private def whole : ULift.{1} Y.obj.Opens := ULift.up ⊤

private def inclusion (V : Y.obj.affineOpens) : (basis Y).obj V ⟶ whole Y :=
  homOfLE (show V.val ≤ ⊤ from le_top)

private def terminal : IsTerminal (whole Y) :=
  IsTerminal.ofUniqueHom (fun U => homOfLE (show U.down ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)

end Opens

section Mixed
variable (Y : SmSch) (F : (Y.obj.affineOpens)ᵒᵖ ⥤ CosAlg)

private def overFaces : Δ ⥤ CosAlg :=
  (faces Y).rightOp ⋙ (FormalCoproduct.evalOp _ _).obj F

private def overChains : CosAlg :=
  (AffineBar.diagonal (basis Y) F).obj (op (whole Y))

-- A factor in bidegree (a,i) consists of an a-label W, a chain of
-- i+1 opens inside W.top, and the degree i algebra of its first open.
private def mixed : Δ ⥤ CosAlg :=
  overFaces Y ((basis Y).op ⋙ AffineBar.diagonal (basis Y) F)

private def diag (D : Δ ⥤ CosAlg) : CosAlg :=
  Functor.diag Δ ⋙ Functor.uncurry.obj D

private def fromFaces : diag (overFaces Y F) ⟶ diag (mixed Y F) :=
  Functor.whiskerLeft (Functor.diag Δ) (Functor.uncurry.map
    (Functor.whiskerLeft (faces Y).rightOp ((FormalCoproduct.evalOp _ _).map
      (AffineBar.diagonalAugmentation (basis Y) F))))

private theorem fromFaces_quasiIso : QuasiIso (normalizeMap (fromFaces Y F)) := by
  apply quasiIso_diagonal
  intro a
  exact quasiIso_product (fun W : CoverLabels Y a =>
    (AffineBar.diagonalAugmentation (basis Y) F).app (op W.top))
    (fun W => AffineBar.quasiIso_normalizeMap_diagonalAugmentation (basis Y) F (op W.top))

private def part {a : Δ} (W : CoverLabels Y a) : CosAlg :=
  (AffineBar.diagonal (basis Y) F).obj (op ((basis Y).obj W.top))

private def proj {a : Δ} (W : CoverLabels Y a) : (mixed Y F).obj a ⟶ part Y F W :=
  Pi.π (part Y F) W

private def sub {a b : Δ} (θ : a ⟶ b) (W : CoverLabels Y b) :
    (basis Y).obj W.top ⟶ (basis Y).obj (W.pull θ).top :=
  homOfLE (CoverLabels.pull_top_le θ W)

private theorem mixed_proj {a b : Δ} (θ : a ⟶ b) (W : CoverLabels Y b) :
    (mixed Y F).map θ ≫ proj Y F W =
      proj Y F (W.pull θ) ≫ (AffineBar.diagonal (basis Y) F).map (sub Y θ W).op :=
  Pi.lift_comp_π (f := part Y F) (fun V : CoverLabels Y b =>
    proj Y F (V.pull θ) ≫ (AffineBar.diagonal (basis Y) F).map (sub Y θ V).op) W

private def fromChainsApp (a : Δ) : overChains Y F ⟶ (mixed Y F).obj a :=
  Pi.lift (fun W : CoverLabels Y a =>
    (AffineBar.diagonal (basis Y) F).map (inclusion Y W.top).op)

private theorem fromChains_proj {a : Δ} (W : CoverLabels Y a) :
    fromChainsApp Y F a ≫ proj Y F W =
      (AffineBar.diagonal (basis Y) F).map (inclusion Y W.top).op :=
  Pi.lift_comp_π (f := part Y F) (fun V : CoverLabels Y a =>
    (AffineBar.diagonal (basis Y) F).map (inclusion Y V.top).op) W

private theorem fromChains_naturality {a b : Δ} (θ : a ⟶ b) :
    fromChainsApp Y F a ≫ (mixed Y F).map θ = fromChainsApp Y F b := by
  apply Pi.hom_ext (f := part Y F (a := b))
  intro W
  change _ ≫ proj Y F W = _ ≫ proj Y F W
  erw [Category.assoc, mixed_proj, ← Category.assoc, fromChains_proj, fromChains_proj,
    ← Functor.map_comp]
  congr 1

private def fromChains : (Functor.const Δ).obj (overChains Y F) ⟶ mixed Y F where
  app := fromChainsApp Y F
  naturality _ _ θ := (Category.id_comp _).trans (fromChains_naturality Y F θ).symm

private def chainsDiag : overChains Y F ⟶ diag (mixed Y F) where
  app a := (fromChainsApp Y F a).app a
  naturality a b θ := by
    change (overChains Y F).map θ ≫ (fromChainsApp Y F b).app b =
      (fromChainsApp Y F a).app a ≫ ((mixed Y F).map θ).app a ≫
        ((mixed Y F).obj b).map θ
    erw [(fromChainsApp Y F b).naturality, ← Category.assoc, ← NatTrans.comp_app,
      fromChains_naturality]

end Mixed

section Append
open SimplexCategory
variable {Y : SmSch} {n : ℕ} {b : Δ}

private def vertex (V : Y.obj.affineOpens) : CoverLabels Y ⦋0⦌ :=
  ⟨fun _ _ => V, fun _ _ _ _ => le_rfl⟩

private def hits (u : b ⟶ ⦋n + 1⦌) : Prop :=
  ∃ i, u.toOrderHom i = Fin.last (n + 1)

private lemma hits_of_pre {a : Δ} (u : b ⟶ ⦋n + 1⦌) (v : a ⟶ b) :
    hits (v ≫ u) → hits u := fun ⟨i, hi⟩ => ⟨v.toOrderHom i, hi⟩

-- Every face that uses the new vertex receives V. On the old faces the
-- last codegeneracy is a left inverse to the inclusion of the old vertices.
open Classical in
private def snoc (W : CoverLabels Y ⦋n⦌) (V : Y.obj.affineOpens) (h : V.val ≤ W.top.val) :
    CoverLabels Y ⦋n + 1⦌ :=
  ⟨fun b u => if hits u then V else W.1 b (u ≫ σ (Fin.last n)), by
    intro b c u v
    dsimp only
    by_cases hu : hits u
    · rw [ite_eq_left hu]
      split
      · exact le_rfl
      · exact h.trans (by simpa only [CoverLabels.top, Category.comp_id] using W.2 _ c (𝟙 _) ((v ≫ u) ≫ σ (Fin.last n)))
    · rw [ite_eq_right hu, ite_eq_right (mt (hits_of_pre u v) hu), Category.assoc]
      exact W.2 _ _ _ _⟩

private lemma snoc_hits (W : CoverLabels Y ⦋n⦌) (V : Y.obj.affineOpens)
    (h : V.val ≤ W.top.val) (u : b ⟶ ⦋n + 1⦌) (hu : hits u) :
    (snoc W V h).1 b u = V := by
  simp only [snoc, ite_eq_left hu]

private lemma snoc_top (W : CoverLabels Y ⦋n⦌) (V : Y.obj.affineOpens)
    (h : V.val ≤ W.top.val) : (snoc W V h).top = V :=
  snoc_hits W V h _ ⟨Fin.last (n+1), rfl⟩

private lemma snoc_old (W : CoverLabels Y ⦋n⦌) (V : Y.obj.affineOpens)
    (h : V.val ≤ W.top.val) (u : b ⟶ ⦋n⦌) :
    (snoc W V h).1 b (u ≫ δ (Fin.last (n+1))) = W.1 b u := by
  have hmiss : ¬hits (u ≫ δ (Fin.last (n+1))) := by
    rintro ⟨i, hi⟩
    exact Fin.succAbove_ne _ _ hi
  simp only [snoc, ite_eq_right hmiss, Category.assoc,
    δ_comp_σ_succ' (show Fin.last (n+1) = (Fin.last n).succ from rfl), Category.comp_id]

private lemma snoc_last (W : CoverLabels Y ⦋n⦌) (V : Y.obj.affineOpens)
    (h : V.val ≤ W.top.val) : (snoc W V h).pull (δ (Fin.last (n+1))) = W :=
  Subtype.ext (funext fun _ => funext (snoc_old W V h))

private lemma snoc_zero (W : CoverLabels Y ⦋0⦌) (V : Y.obj.affineOpens)
    (h : V.val ≤ W.top.val) : (snoc W V h).pull (δ (0 : Fin 2)) = vertex V := by
  apply Subtype.ext
  funext b u
  apply snoc_hits W V h
  refine ⟨0, ?_⟩
  change (0 : Fin 2).succAbove (u.toOrderHom 0) = _
  rw [Subsingleton.elim (α := Fin 1) (u.toOrderHom 0) 0]
  rfl

private lemma snoc_face (W : CoverLabels Y ⦋n + 1⦌) (V : Y.obj.affineOpens)
    (h : V.val ≤ W.top.val) (j : Fin (n+2)) :
    (snoc W V h).pull (δ j.castSucc) =
      snoc (W.pull (δ j)) V (h.trans (W.pull_top_le (δ j))) := by
  apply Subtype.ext
  funext b u
  change (snoc W V h).1 b (u ≫ δ j.castSucc) = (snoc _ V _).1 b u
  by_cases hu : hits u
  · rw [snoc_hits _ _ _ u hu]
    apply snoc_hits
    obtain ⟨i, hi⟩ := hu
    refine ⟨i, ?_⟩
    change j.castSucc.succAbove (u.toOrderHom i) = _
    rw [hi]
    exact Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
  · obtain ⟨w, rfl⟩ := eq_comp_δ_of_not_surjective' u (Fin.last (n+1)) (not_exists.mp hu)
    erw [Category.assoc, ← δ_comp_δ (Fin.le_last j), ← Category.assoc, snoc_old, snoc_old]
    rfl

end Append

section Factors

local notation "Alg" => (CommAlgCat Sh : Type 1)
open AffineBar

private def liftApp {I : Type} (D : I → CosAlg) (i : Δ) {A : Alg}
    (p : ∀ j, A ⟶ (D j).obj i) : A ⟶ (∏ᶜ D).obj i :=
  Pi.lift p ≫ (piObjIso D i).inv

private theorem liftApp_π {I : Type} (D : I → CosAlg) (i : Δ) {A : Alg}
    (p : ∀ j, A ⟶ (D j).obj i) (j : I) :
    liftApp D i p ≫ (Pi.π D j).app i = p j := by
  rw [liftApp, Category.assoc, piObjIso_inv_comp_π, Pi.lift_comp_π]

variable (Y : SmSch) (F : (Y.obj.affineOpens)ᵒᵖ ⥤ CosAlg)
variable {i a b : Δ}

private def idx (c : Fin (i.len+1) ⥤ Y.obj.affineOpens)
    (Z : ULift.{1} Y.obj.Opens) (h : (c.obj (Fin.last i.len)).val ≤ Z.down) :
    AffineBar.Index (basis Y) Z i :=
  ⟨c, homOfLE h⟩

private def baseπ (c : Fin (i.len+1) ⥤ Y.obj.affineOpens) :
    (overChains Y F).obj i ⟶ (F.obj (op (c.obj 0))).obj i :=
  diagonalπ F (idx Y (i := i) c (whole Y) le_top)

private def jointπ (c : Fin (i.len+1) ⥤ Y.obj.affineOpens) (W : CoverLabels Y a)
    (h : (c.obj (Fin.last i.len)).val ≤ W.top.val) :
    ((mixed Y F).obj a).obj i ⟶ (F.obj (op (c.obj 0))).obj i :=
  (proj Y F W).app i ≫ diagonalπ F (idx Y (i := i) c ((basis Y).obj W.top) h)

private lemma jointπ_congr (c : Fin (i.len+1) ⥤ Y.obj.affineOpens) {W W' : CoverLabels Y a}
    {h : (c.obj (Fin.last i.len)).val ≤ W.top.val}
    {h' : (c.obj (Fin.last i.len)).val ≤ W'.top.val} (e : W = W') :
    jointπ Y F (i := i) c W h = jointπ Y F (i := i) c W' h' := by
  subst W'
  rfl

private theorem fromChains_jointπ (c : Fin (i.len+1) ⥤ Y.obj.affineOpens) (W : CoverLabels Y a)
    (h : (c.obj (Fin.last i.len)).val ≤ W.top.val) :
    (fromChainsApp Y F a).app i ≫ jointπ Y F (i := i) c W h = baseπ Y F (i := i) c := by
  erw [jointπ, ← Category.assoc, ← NatTrans.comp_app, fromChains_proj, diagonal_pullback_π]
  rfl

private theorem mixed_jointπ (θ : a ⟶ b) (c : Fin (i.len+1) ⥤ Y.obj.affineOpens)
    (W : CoverLabels Y b) (h : (c.obj (Fin.last i.len)).val ≤ W.top.val) :
    ((mixed Y F).map θ).app i ≫ jointπ Y F (i := i) c W h =
      jointπ Y F (i := i) c (W.pull θ) (h.trans (W.pull_top_le θ)) := by
  erw [jointπ, ← Category.assoc, ← NatTrans.comp_app, mixed_proj, NatTrans.comp_app]
  erw [Category.assoc, diagonal_pullback_π]
  rfl

private theorem joint_ext {A : Alg} {f g : A ⟶ ((mixed Y F).obj a).obj i}
    (h : ∀ (c : Fin (i.len+1) ⥤ Y.obj.affineOpens) (W : CoverLabels Y a)
      (hc : (c.obj (Fin.last i.len)).val ≤ W.top.val),
      f ≫ jointπ Y F (i := i) c W hc = g ≫ jointπ Y F (i := i) c W hc) : f = g := by
  apply (cancel_mono (piObjIso (part Y F (a := a)) i).hom).mp
  apply Pi.hom_ext
  intro W
  erw [Category.assoc, piObjIso_hom_comp_π, Category.assoc, piObjIso_hom_comp_π]
  apply diagonal_hom_ext (G := F) (U := basis Y) (Y := (basis Y).obj W.top) (a := i)
  intro s
  erw [Category.assoc, Category.assoc]
  exact h s.chain W (leOfHom (show (s.chain.obj (Fin.last i.len)).val ⟶ W.top.val from s.t))

private def barLift (i : Δ) (Z : ULift.{1} Y.obj.Opens) {A : Alg}
    (p : ∀ (c : Fin (i.len+1) ⥤ Y.obj.affineOpens), (c.obj (Fin.last i.len)).val ≤ Z.down →
      (A ⟶ (F.obj (op (c.obj 0))).obj i)) :
    A ⟶ ((AffineBar.diagonal (basis Y) F).obj (op Z)).obj i :=
  liftApp (AffineBar.coeff F : AffineBar.Index (basis Y) Z i → CosAlg) i fun s =>
    p s.chain (leOfHom (show (s.chain.obj (Fin.last i.len)).val ⟶ Z.down from s.t))

private theorem barLift_π (i : Δ) (Z : ULift.{1} Y.obj.Opens) {A : Alg}
    (p : ∀ (c : Fin (i.len+1) ⥤ Y.obj.affineOpens), (c.obj (Fin.last i.len)).val ≤ Z.down →
      (A ⟶ (F.obj (op (c.obj 0))).obj i)) (c : Fin (i.len+1) ⥤ Y.obj.affineOpens)
    (h : (c.obj (Fin.last i.len)).val ≤ Z.down) :
    barLift Y F i Z p ≫ diagonalπ F (idx Y (i := i) c Z h) = p c h := by
  unfold barLift diagonalπ AffineBar.π
  erw [liftApp_π]
  rfl

private def retract (i : Δ) : ((mixed Y F).obj ⦋0⦌).obj i ⟶ (overChains Y F).obj i :=
  barLift Y F i (whole Y) fun c _ =>
    jointπ Y F (i := i) c (vertex (c.obj (Fin.last i.len))) le_rfl

private theorem retract_π (c : Fin (i.len+1) ⥤ Y.obj.affineOpens) :
    retract Y F i ≫ baseπ Y F (i := i) c =
      jointπ Y F (i := i) c (vertex (c.obj (Fin.last i.len))) le_rfl := by
  unfold retract baseπ
  erw [barLift_π]

-- Hold the chain degree fixed. The chosen vertex varies with the chain,
-- so these maps contract columns before the diagonal comparison.
private def extra (i : Δ) (n : ℕ) :
    ((mixed Y F).obj ⦋n+1⦌).obj i ⟶ ((mixed Y F).obj ⦋n⦌).obj i :=
  liftApp (part Y F (a := ⦋n⦌)) i fun W =>
    barLift Y F i ((basis Y).obj W.top) fun c h =>
      jointπ Y F (i := i) c (snoc W (c.obj (Fin.last i.len)) h) (by erw [snoc_top])

private theorem extra_π {n : ℕ} (c : Fin (i.len+1) ⥤ Y.obj.affineOpens)
    (W : CoverLabels Y ⦋n⦌) (h : (c.obj (Fin.last i.len)).val ≤ W.top.val) :
    extra Y F i n ≫ jointπ Y F (i := i) c W h =
      jointπ Y F (i := i) c (snoc W (c.obj (Fin.last i.len)) h) (by rw [snoc_top]) := by
  unfold extra jointπ proj
  erw [← Category.assoc, liftApp_π, barLift_π]

private theorem retract_from (i : Δ) :
    (fromChainsApp Y F ⦋0⦌).app i ≫ retract Y F i = 𝟙 ((overChains Y F).obj i) := by
  apply diagonal_hom_ext (G := F) (U := basis Y) (Y := whole Y) (a := i)
  intro s
  change _ ≫ baseπ Y F (i := i) s.chain = _ ≫ baseπ Y F (i := i) s.chain
  erw [Category.assoc, retract_π, fromChains_jointπ, Category.id_comp]

private theorem extra_zero (i : Δ) :
    ((mixed Y F).map (SimplexCategory.δ (0 : Fin 2))).app i ≫ extra Y F i 0 =
      retract Y F i ≫ (fromChainsApp Y F ⦋0⦌).app i := by
  apply joint_ext Y F
  intro c W h
  erw [Category.assoc, extra_π, mixed_jointπ, Category.assoc, fromChains_jointπ, retract_π]
  exact jointπ_congr Y F (i := i) c (snoc_zero W _ h)

private theorem extra_last (i : Δ) (n : ℕ) :
    ((mixed Y F).map (SimplexCategory.δ (Fin.last (n+1)))).app i ≫ extra Y F i n = 𝟙 _ := by
  apply joint_ext Y F
  intro c W h
  erw [Category.assoc, extra_π, mixed_jointπ, Category.id_comp]
  exact jointπ_congr Y F (i := i) c (snoc_last W _ h)

-- Combine two projection calculations before specializing the simplex maps.
private lemma comp_proj {A B C D : Alg} (f : A ⟶ B) (g : B ⟶ C) (p : C ⟶ D)
    {q : B ⟶ D} {r : A ⟶ D} (hg : g ≫ p = q) (hf : f ≫ q = r) :
    (f ≫ g) ≫ p = r :=
  (Category.assoc f g p).trans ((congrArg (f ≫ ·) hg).trans hf)

private theorem extra_face (i : Δ) (n : ℕ) (j : Fin (n+2)) :
    ((mixed Y F).map (SimplexCategory.δ j.castSucc)).app i ≫ extra Y F i (n+1) =
      extra Y F i n ≫ ((mixed Y F).map (SimplexCategory.δ j)).app i := by
  apply joint_ext Y F
  intro c W h
  let V := c.obj (Fin.last i.len)
  let θ := SimplexCategory.δ j
  let φ := SimplexCategory.δ j.castSucc
  have hs : V.val ≤ (snoc W V h).top.val := by rw [snoc_top]
  have l := comp_proj (((mixed Y F).map φ).app i) (extra Y F i (n+1)) _
    (extra_π Y F (i := i) c W h) (mixed_jointπ Y F (i := i) φ c (snoc W V h) hs)
  have r := comp_proj (extra Y F i n) (((mixed Y F).map θ).app i) _
    (mixed_jointπ Y F (i := i) θ c W h)
    (extra_π Y F (i := i) c (W.pull θ) (h.trans (W.pull_top_le θ)))
  exact l.trans ((jointπ_congr Y F (i := i) c (snoc_face W V h j)).trans r.symm)

private theorem chainsDiag_quasiIso : QuasiIso (normalizeMap (chainsDiag Y F)) :=
  of_extra (fromChains Y F) (chainsDiag Y F) (fun _ => rfl)
    (retract Y F) (extra Y F) (retract_from Y F) (extra_zero Y F)
    (extra_last Y F) (extra_face Y F)

end Factors

section Descent

variable {M : DiscreteModel} {T : Totalization M}

private def invertWeak {A B : IAlgebra} (f : A ⟶ B) (hf : weakEquivalences f) :
    weakEquivalences.Q.obj A ≅ weakEquivalences.Q.obj B :=
  let := weakEquivalences.Q_inverts f hf
  asIso (weakEquivalences.Q.map f)

private theorem onFaces (Y : SmSch) (G : GlobalModel T) :
    Nonempty (weakEquivalences.Q.obj (G.value.obj (op Y)) ≅
      weakEquivalences.Q.obj (T.total.obj (diag
        (overFaces Y (LabelledOpen.affineRings Y ⋙ commonFunctor))))) := by
  obtain ⟨V, hV⟩ := faces_hypercover Y
  have eq : Descent.diagonal V.U =
      diag (overFaces Y (LabelledOpen.affineRings Y ⋙ commonFunctor)) :=
    congrArg diag hV
  rw [← eq]
  let X : Covered := ⟨Y, V⟩
  obtain ⟨_, l, r, hl, hr⟩ := G.on_covers
  exact ⟨invertWeak (l.app (op X)) (hl (op X)) ≪≫
    (invertWeak (r.app (op X)) (hr (op X))).symm⟩

private theorem onChains (Y : SmSch) (G : GlobalModel T) :
    Nonempty (weakEquivalences.Q.obj (G.value.obj (op Y)) ≅
      weakEquivalences.Q.obj (T.total.obj (overChains Y
        (LabelledOpen.affineRings Y ⋙ commonFunctor)))) := by
  let F := LabelledOpen.affineRings Y ⋙ commonFunctor
  obtain ⟨e⟩ := onFaces Y G
  exact ⟨e ≪≫ invertWeak (T.total.map (fromFaces Y F))
      ((total_weak_iff T _).mpr (fromFaces_quasiIso Y F)) ≪≫
    (invertWeak (T.total.map (chainsDiag Y F))
      ((total_weak_iff T _).mpr (chainsDiag_quasiIso Y F))).symm⟩

private theorem transport {C J : Type*} [Category* C] [Category* J]
    {W : MorphismProperty C} {A B : C} {X : J ⥤ C}
    (h : IsHomotopyLimit W X B) (e : W.Q.obj A ≅ W.Q.obj B) :
    IsHomotopyLimit W X A := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(derivedConst W J).map e.hom ≫ c, fun Z => ?_⟩
  have key (g : W.Q.obj Z ⟶ W.Q.obj A) :
      (derivedConst W J).map g ≫ (derivedConst W J).map e.hom ≫ c =
        (derivedConst W J).map (g ≫ e.hom) ≫ c := by
    rw [Functor.map_comp, Category.assoc]
  rw [funext key]
  exact (hc Z).comp e.homToEquiv.bijective

end Descent
end OpenLimit

open CategoryTheory Opposite Masullo.ADII.Affine Descent Higher Higher.IAlgebra
attribute [local instance] uliftCategory

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The global algebra of a smooth scheme
is the homotopy limit of the algebra values on all its affine opens.
The coherent cone is obtained by transporting the chain cone along the
multiplicative hypercover comparison of Theorem 7.3.1, p. 16. -/
public theorem LabelledOpen.affine_open_limit (Y : smoothSchemes.FullSubcategory)
    {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T) :
    IsHomotopyLimit weakEquivalences (LabelledOpen.affineRings Y ⋙ algebraFunctor T)
      (G.value.obj (op Y)) := by
  obtain ⟨e⟩ := OpenLimit.onChains Y G
  exact OpenLimit.transport (OpenLimit.limit_of_chains (OpenLimit.basis Y)
    (OpenLimit.whole Y) T (LabelledOpen.affineRings Y ⋙ commonFunctor)
    (OpenLimit.terminal Y)) e

end Masullo.ADII.Site
