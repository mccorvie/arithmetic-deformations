module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonHomotopy
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Bar

/-! The extra codegeneracy on a bar construction over a representable base.
We adapt the alternating contraction of Sec7i_BarAffine, retaining a homotopy
inverse induced by an actual map of cosimplicial objects. This lets the
singleton total use the homotopy even with unbounded coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision

open CategoryTheory Limits Opposite AlgebraicTopology Bar
open Descent.AffineBar (Index)
open Weighted
open scoped Simplicial

section Contraction

open Preadditive

variable {A : Type*} [Category* A] [Preadditive A] (Y : CosimplicialObject A)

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

private theorem extraHomotopy
    (a : (Functor.const SimplexCategory).obj B ⟶ Y)
    (r : Y.obj ⦋0⦌ ⟶ B)
    (hr : a.app ⦋0⦌ ≫ r = 𝟙 B)
    (h₀ : Y.δ (0 : Fin 2) ≫ s 0 = r ≫ a.app ⦋0⦌)
    (hl : ∀ n, Y.δ (Fin.last (n + 1)) ≫ s n = 𝟙 _)
    (hc : ∀ n (i : Fin (n + 2)), Y.δ i.castSucc ≫ s (n + 1) = s n ≫ Y.δ i) :
    ∃ b : Y ⟶ (Functor.const SimplexCategory).obj B, a ≫ b = 𝟙 _ ∧
      Nonempty (Homotopy ((Alt).map b ≫ (Alt).map a) (𝟙 _)) := by
  let b : Y ⟶ (Functor.const SimplexCategory).obj B :=
    { app j := Y.map (SimplexCategory.isTerminalZero.from j) ≫ r
      naturality i j f := by
        erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc, ← Y.map_comp,
          SimplexCategory.isTerminalZero.hom_ext (f ≫ _) _] }
  have hab : a ≫ b = 𝟙 _ := by
    ext i : 2
    change a.app i ≫ Y.map (SimplexCategory.isTerminalZero.from i) ≫ r = 𝟙 _
    erw [← Category.assoc, ← a.naturality, Functor.const_obj_map, Category.id_comp, hr]
    rfl
  let p := projectZero r ≫ (Alt).map a
  let h : Homotopy (𝟙 _) p :=
    contractionHomotopy Y s _ h₀ (fun _ => zero_comp) hl hc
  let q := (Alt).map b ≫ (Alt).map a
  have he : q ≫ p = p := by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
      change ((Y.map (SimplexCategory.isTerminalZero.from ⦋0⦌) ≫ r) ≫ a.app ⦋0⦌) ≫
        r ≫ a.app ⦋0⦌ = r ≫ a.app ⦋0⦌
      erw [Subsingleton.elim (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 _),
        Y.map_id, Category.id_comp, Category.assoc, ← Category.assoc (a.app ⦋0⦌), hr,
        Category.id_comp]
    | succ n =>
      change q.f (n+1) ≫ (0 : Y.obj ⦋n+1⦌ ⟶ B) ≫ a.app ⦋n+1⦌ = 0 ≫ a.app ⦋n+1⦌
      erw [zero_comp, comp_zero]
  exact ⟨b, hab, ⟨(h.symm.compLeftId q).symm.trans ((Homotopy.ofEq he).trans h.symm)⟩⟩

end Contraction

/-- Appending the identity chart contracts the bar resolution after taking
the simplex total of the underlying complexes. -/
theorem quasiIso_prefix {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
    {E : Type 1} [Category.{1} E] [HasProducts.{0} E] {R : Type} [CommRing R]
    (U : C ⥤ D) [U.Full] [U.Faithful] (F : Cᵒᵖ ⥤ E) (X : C)
    (L : E ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    QuasiIso ((total (simplexChains R)).map
      (Functor.whiskerRight ((augmentation U F).app (op X)) L)) := by
  let e := Functor.constComp SimplexCategory (F.obj (op X)) L
  rw [← quasiIso_iff_comp_left ((total (simplexChains R)).map e.inv), ← Functor.map_comp]
  let a := e.inv ≫ Functor.whiskerRight ((augmentation U F).app (op X)) L
  let A := alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} R) ℤ)
  suffices ∃ b : (_ ⟶ _), a ≫ b = 𝟙 _ ∧
      Nonempty (Homotopy (A.map b ≫ A.map a) (𝟙 _)) by
    obtain ⟨b, hb, ⟨h⟩⟩ := this
    apply quasiIso_total_map_of_alternatingHomotopy a b _ h
    exact Homotopy.ofEq (by rw [← Functor.map_comp, hb, CategoryTheory.Functor.map_id])
  refine extraHomotopy (Y := (bar U F).obj (op (U.obj X)) ⋙ L)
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

end Masullo.ADII.Higher.IAlgebra.Precision
