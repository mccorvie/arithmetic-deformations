module

public import Masullo.GeneralBases.Sec6b
public import Masullo.GeneralBases.Sec5
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Sites.Whiskering
import Masullo.GeneralBases.Sec6c_Imports

/-! # Affine Čech comparisons and scalar actions on the global towers -/

public section
noncomputable section
namespace Masullo.GlobalCris

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
universe u
variable {H : Situation.{u}}
local notation "upN" => ComplexShape.up ℕ

section Diagonals

open scoped Simplicial
local notation "Idx" => SimplexCategory × ℕᵒᵖ

/-- Paper: GB Remark 6.3.5, p. 42. The precision-r+1 envelope of the
diagonal in the (ν+1)-fold product on an affine ambient chart. -/
@[expose] def EmbeddedChart.diagonal {E : Embedding H} (c : EmbeddedChart E) (i : Idx) : Object H :=
  ⟨c.toChart, AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop⟩

/-- Paper: GB Remark 6.3.5, p. 42. Projection to the chosen ambient factor,
induced by that factor of the tensor presentation of §5. -/
@[expose] def EmbeddedChart.slot {E : Embedding H} (c : EmbeddedChart E) (i : Idx)
    (j : Fin (i.1.len+1)) : Spec (CommRingCat.of (c.diagonal i).D.B) ⟶ E.Y :=
  Spec.map (CommRingCat.ofHom (AffineCris.factor c.base c.P.π c.P.surjective _ _ j)) ≫ c.ambient

/-- Paper: GB Remark 6.3.5, p. 42. The finite-level coefficient sheaves
on the diagonal envelopes, viewed on X. The action of the base and the maps
in both indices are fixed on every chart by evaluation of the crystal. -/
structure DiagonalTower.Data (H : Situation.{u}) where
  diagram : Idx ⥤ TopCat.Sheaf (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) H.X.carrier

/-- Paper: GB Remark 6.3.5, p. 42. Evaluation on every chart identifies the
diagonal coefficient, including its scalar action and maps in both indices. -/
@[expose] def DiagonalTower.Laws (E : Embedding H) (F : Crystal H) (data : DiagonalTower.Data H) : Prop :=
  ∃ value : ∀ (c : EmbeddedChart E) (i : Idx),
      (data.diagram.obj i).obj.obj (op c.U.1) ≃+ ((coefficients H).obj F).obj (op (c.diagonal i)),
    (∀ c i (a : Γ(H.S.scheme, ⊤)) m, value c i (a • m) = (show (rings H).obj (op (c.diagonal i)) from
      algebraMap (c.diagonal i).chart.A (c.diagonal i).D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • value c i m) ∧
    ∀ (a b : EmbeddedChart E) (i j : Idx) (g : i ⟶ j) (f : a.diagonal j ⟶ b.diagonal i),
      (∀ t, Spec.map (CommRingCat.ofHom f.ring) ≫ b.slot i t = a.slot j (g.1.toOrderHom t)) →
      ∀ m, value a j ((data.diagram.obj j).obj.map (homOfLE f.openLE).op ((data.diagram.map g).hom.app _ m)) =
        ((coefficients H).obj F).map f.op (value b i m)

/-- Paper: GB Remark 6.3.5, p. 42. The finite diagonal coefficient sheaves with their scalar and substitution maps. -/
structure DiagonalTower (E : Embedding H) (F : Crystal H) extends DiagonalTower.Data H where
  laws : DiagonalTower.Laws E F toData

end Diagonals

section AffineProof

open scoped Simplicial
attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "Idx" => SimplexCategory × ℕᵒᵖ
variable {A : DividedPowerRing.{u}} {S : CrisBase A}

/-- Paper: GB Lemma 6.3.2(ii), p. 39. Adjoining a fixed final vertex to an
order map is monotone. -/
theorem appendLast_monotone {i j : SimplexCategory} (f : i ⟶ j) :
    Monotone (Fin.lastCases (Fin.last (j.len+1)) (fun k ↦ (f.toOrderHom k).castSucc)) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    simpa only [Fin.lastCases_last] using
      Fin.le_last (Fin.lastCases (Fin.last (j.len+1)) (fun k ↦ (f.toOrderHom k).castSucc) a)
  | cast b =>
    induction a using Fin.lastCases with
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last b) hab).elim
    | cast a =>
      simpa only [Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff] using
        f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp hab)

/-- Paper: GB Lemma 6.3.2(ii), p. 39. The slice nerve adds one final factor.
Its cofaces omit the final coface of the original nerve. -/
@[expose] def appendLast : SimplexCategory ⥤ SimplexCategory where
  obj i := .mk (i.len + 1)
  map {i j} f := SimplexCategory.Hom.mk
    ⟨Fin.lastCases (Fin.last (j.len+1)) (fun k ↦ (f.toOrderHom k).castSucc), appendLast_monotone f⟩
  map_id i := by
    ext k : 3
    induction k using Fin.lastCases <;> simp
  map_comp f g := by
    ext k : 3
    induction k using Fin.lastCases <;> simp

namespace CechComparison

/-! The first-quadrant totalization and the injective Čech columns use the
arguments of §5 with a complex of sheaves as coefficients. -/

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open Masullo.AffineCris AlgebraicTopology CategoryTheory.Preadditive HomologicalComplex₂ Crystalline
open scoped TensorProduct
attribute [local instance] AffineCris.cochainSigns

section
variable {V : Type*} [Category* V] [Abelian V]
private theorem total_ι_d [HasCountableCoproducts V] (B : HomologicalComplex₂ V upN upN)
    (p q n : ℕ) (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) :
    B.ιTotal upN p q n h ≫ (B.total upN).d n (n+1) =
      (B.d p (p+1)).f q ≫ B.ιTotal upN (p+1) q (n+1) h₁ +
        ComplexShape.ε₂ upN upN upN (p, q) •
          ((B.X p).d q (q+1) ≫ B.ιTotal upN p (q+1) (n+1) h₂) := by
  rw [HomologicalComplex₂.total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel p (p+1) from rfl) q (n+1) h₁,
    B.d₂_eq upN p (show (upN).Rel q (q+1) from rfl) (n+1) h₂]
  exact congrArg (fun x ↦ x + _) (one_smul ℤˣ _)

end
section

open HomologicalComplex StacksDraft.TotalComplexQuasiIso

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "innerExt" => Functor.mapHomologicalComplex (ComplexShape.embeddingUpNat.extendFunctor V) upN

variable (V) in
private def extendBicomplex :
    HomologicalComplex₂ V upN upN ⥤ HomologicalComplex₂ V upZ upZ :=
  innerExt ⋙ ComplexShape.embeddingUpNat.extendFunctor (CochainComplex V ℤ)

variable (B : HomologicalComplex₂ V upN upN)

private def columnIso (p : ℕ) :
    ((extendBicomplex V).obj B).X (p : ℤ) ≅ (B.X p).extend emb :=
  ((innerExt).obj B).extendXIso emb (i := p) rfl

private def entryIso (p q : ℕ) :
    (((extendBicomplex V).obj B).X (p : ℤ)).X (q : ℤ) ≅ (B.X p).X q :=
  (eval V upZ (q : ℤ)).mapIso (columnIso B p) ≪≫ (B.X p).extendXIso emb (i := q) rfl

private theorem zero_outer_neg (p : ℤ) (hp : p < 0) : IsZero (((extendBicomplex V).obj B).X p) :=
  ((innerExt).obj B).isZero_extend_X emb p (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

private theorem zero_inner_neg (p q : ℤ) (hq : q < 0) : IsZero ((((extendBicomplex V).obj B).X p).X q) := by
  cases p with
  | negSucc k => exact (eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))
  | ofNat k =>
    apply IsZero.of_iso _ ((eval V upZ q).mapIso (columnIso B k))
    exact (B.X k).isZero_extend_X emb q (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)

private theorem cast_row_d (p p' q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ)).f (q : ℤ) =
      (B.d p p').f q ≫ (entryIso B p' q).inv := by
  have hd : ((extendBicomplex V).obj B).d (p : ℤ) (p' : ℤ) =
      (columnIso B p).hom ≫ extendMap (B.d p p') emb ≫ (columnIso B p').inv :=
    extend_d_eq ((innerExt).obj B) emb (i := p) (j := p') rfl rfl
  rw [hd, comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc]
  simp only [Functor.mapIso_inv, eval_map, ← comp_f_assoc, Iso.inv_hom_id, id_f,
    Category.id_comp, Iso.inv_hom_id_assoc]

private theorem cast_col_d (p q q' : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).obj B).X (p : ℤ)).d (q : ℤ) (q' : ℤ) =
      (B.X p).d q q' ≫ (entryIso B p q').inv := by
  change ((_ ≫ (columnIso B p).inv.f (q : ℤ)) ≫ _) = _
  rw [Category.assoc, (columnIso B p).inv.comm,
    extend_d_eq (B.X p) emb (i := q) (j := q') (i' := (q : ℤ)) (j' := (q' : ℤ)) rfl rfl]
  simp only [entryIso, Iso.trans_inv, Functor.mapIso_inv, eval_map, Category.assoc, Iso.inv_hom_id_assoc]

private def totalCast (n : ℕ) : (B.total upN).X n ⟶ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) :=
  B.totalDesc fun p q (h : p + q = n) ↦ (entryIso B p q).inv ≫
    ((extendBicomplex V).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h)

@[reassoc] private theorem ι_totalCast (p q n : ℕ) (h : p + q = n) :
    B.ιTotal upN p q n h ≫ totalCast B n = (entryIso B p q).inv ≫
      ((extendBicomplex V).obj B).ιTotal upZ p q n (by change (p : ℤ) + q = n; exact_mod_cast h) :=
  B.ι_totalDesc _ _ _ h

private def castSummand (n : ℕ) (p q : ℤ) (h : p + q = (n : ℤ)) :
    (((extendBicomplex V).obj B).X p).X q ⟶ (B.total upN).X n :=
  match p, q, h with
  | .ofNat i, .ofNat j, hij => (entryIso B i j).hom ≫ B.ιTotal upN i j n (by
      change (i : ℤ) + j = n at hij
      exact_mod_cast hij)
  | .negSucc _, _, _ | .ofNat _, .negSucc _, _ => 0

private def totalCastIso (n : ℕ) : (B.total upN).X n ≅ (((extendBicomplex V).obj B).total upZ).X (n : ℤ) where
  hom := totalCast B n
  inv := ((extendBicomplex V).obj B).totalDesc (castSummand B n)
  hom_inv_id := by
    apply total.hom_ext
    intro p q h
    simp only [ι_totalCast_assoc, ι_totalDesc, castSummand, Iso.inv_hom_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply total.hom_ext
    intro p q h
    cases p with
    | negSucc i => exact ((eval V upZ q).map_isZero (zero_outer_neg B _ (by omega))).eq_of_src _ _
    | ofNat i =>
      cases q with
      | negSucc j => exact (zero_inner_neg B _ _ (by omega)).eq_of_src _ _
      | ofNat j =>
        simp only [ι_totalDesc_assoc, castSummand, Category.assoc, ι_totalCast,
          Iso.hom_inv_id_assoc, Category.comp_id]
        rfl

private theorem cast_total_comm (n : ℕ) : totalCast B n ≫
    (((extendBicomplex V).obj B).total upZ).d (n : ℤ) (↑(n+1 : ℕ)) =
      (B.total upN).d n (n+1) ≫ totalCast B (n+1) := by
  let Z := (extendBicomplex V).obj B
  apply total.hom_ext
  intro p q (h : p + q = n)
  have hz₁ : (p + 1 : ℕ) + q = n + 1 := by omega
  have hz₂ : p + (q + 1) = n + 1 := by omega
  have he : ComplexShape.ε₂ upZ upZ upZ ((p : ℤ), (q : ℤ)) = ComplexShape.ε₂ upN upN upN (p,q) := by
    apply Units.ext
    exact Int.coe_negOnePow_natCast p
  rw [ι_totalCast_assoc, ← Category.assoc (B.ιTotal ..), total_ι_d B p q n h hz₁ hz₂]
  rw [total_d, comp_add, Z.ι_D₁, Z.ι_D₂,
    Z.d₁_eq upZ (show (upZ).Rel (p : ℤ) (↑(p+1 : ℕ)) from rfl) (q : ℤ) _
      (show (↑(p+1 : ℕ) : ℤ) + q = ↑(n+1 : ℕ) by exact_mod_cast hz₁),
    Z.d₂_eq upZ (p : ℤ) (show (upZ).Rel (q : ℤ) (↑(q+1 : ℕ)) from rfl) _
      (show (p : ℤ) + ↑(q+1 : ℕ) = ↑(n+1 : ℕ) by exact_mod_cast hz₂), he]
  simp only [show ComplexShape.ε₁ upZ upZ upZ ((p : ℤ),(q : ℤ)) = 1 from rfl,
    one_smul, comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.assoc, ι_totalCast]
  rw [← Category.assoc, cast_row_d, Category.assoc, ← Category.assoc (entryIso B p q).inv,
    cast_col_d, Category.assoc]

private def extendedTotalIsoX : ∀ i : ℤ, ((B.total upN).extend emb).X i ≅
    (((extendBicomplex V).obj B).total upZ).X i
  | .ofNat n => (B.total upN).extendXIso emb (i := n) rfl ≪≫ totalCastIso B n
  | .negSucc k => IsZero.iso
      ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega))
      (isZero_total_X _ 0 (zero_inner_neg B) (zero_outer_neg B) _ (by omega))

private def extendedTotalIso : (B.total upN).extend emb ≅ ((extendBicomplex V).obj B).total upZ :=
  HomologicalComplex.Hom.isoOfComponents (extendedTotalIsoX B) (by
    rintro (n | k) j rfl
    · change (_ ≫ totalCast B n) ≫ _ = _ ≫ _ ≫ totalCast B (n+1)
      erw [Category.assoc, cast_total_comm B n, extend_d_eq (B.total upN) emb (i := n) (j := n+1)
        (i' := (n : ℤ)) (j' := (↑(n+1 : ℕ))) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · exact ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _)

variable {B} {D : HomologicalComplex₂ V upN upN} (f : B ⟶ D)

private theorem column_naturality (p : ℕ) :
    ((extendBicomplex V).map f).f (p : ℤ) =
      (columnIso B p).hom ≫ extendMap (f.f p) emb ≫ (columnIso D p).inv :=
  extendMap_f ((innerExt).map f) emb (i := p) rfl

@[reassoc] private theorem entry_naturality (p q : ℕ) :
    (entryIso B p q).inv ≫ (((extendBicomplex V).map f).f (p : ℤ)).f (q : ℤ) =
      (f.f p).f q ≫ (entryIso D p q).inv := by
  rw [column_naturality, comp_f, comp_f, extendMap_f _ emb (i := q) (i' := (q : ℤ)) rfl]
  simp only [entryIso, Iso.trans_inv, Category.assoc, Functor.mapIso_inv, eval_map,
    ← comp_f_assoc, Iso.inv_hom_id, id_f, Category.id_comp, Iso.inv_hom_id_assoc]

private theorem totalCast_naturality (n : ℕ) :
    (total.map f upN).f n ≫ totalCast D n =
      totalCast B n ≫ (total.map ((extendBicomplex V).map f) upZ).f (n : ℤ) := by
  apply total.hom_ext
  intro p q h
  simp only [ιTotal_map_assoc, ι_totalCast, ι_totalCast_assoc, ιTotal_map,
    entry_naturality_assoc]

private theorem extendedTotal_naturality :
    extendMap (total.map f upN) emb ≫ (extendedTotalIso D).hom =
      (extendedTotalIso B).hom ≫ total.map ((extendBicomplex V).map f) upZ := by
  apply HomologicalComplex.hom_ext
  rintro (n | k)
  · change (extendMap _ emb).f (n : ℤ) ≫ _ ≫ totalCast D n =
      (_ ≫ totalCast B n) ≫ _
    rw [extendMap_f _ emb (i := n) (i' := (n : ℤ)) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, totalCast_naturality]
    rfl
  · exact ((B.total upN).isZero_extend_X emb _ (fun i ↦ by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _

/-- Extend by zero along both axes and use the bounded comparison on integer-indexed complexes. -/
private theorem total_quasiIso_of_columns (hf : ∀ p, QuasiIso (f.f p)) : QuasiIso (total.map f upN) := by
  have h (p : ℤ) : QuasiIso (((extendBicomplex V).map f).f p) := by
    cases p with
    | ofNat n =>
      change QuasiIso (((extendBicomplex V).map f).f (n : ℤ))
      rw [column_naturality f n]
      have := (quasiIso_extendMap_iff (f.f n) emb).2 (hf n)
      exact quasiIso_comp _ _
    | negSucc k =>
      have := isIso_of_isZero_of_isZero (((extendBicomplex V).map f).f (.negSucc k))
        (zero_outer_neg B (.negSucc k) (by omega)) (zero_outer_neg D (.negSucc k) (by omega))
      infer_instance
  have ht := quasiIso_total_map ((extendBicomplex V).map f) 0
    (zero_inner_neg B) (zero_outer_neg B) (zero_inner_neg D) (zero_outer_neg D) h
  apply (quasiIso_extendMap_iff _ emb).1
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (extendedTotalIso B)
    (extendedTotalIso D) (extendedTotal_naturality f).symm)).2 ht

end

section

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]

private local instance cochainSymmetry : TotalComplexShapeSymmetry upN upN upN where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p*q)
  σ_ε₁ := by
    rintro p _ rfl q
    change _ * 1 = (-1 : ℤˣ)^q * (-1)^((p+1)*q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_left_comm, Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change _ = 1 * (-1 : ℤˣ)^(p*(q+1))
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add]
    rfl

private theorem total_quasiIso_of_rows {B D : HomologicalComplex₂ V upN upN} (f : B ⟶ D)
    (h : ∀ q, QuasiIso (((flipFunctor V upN upN).map f).f q)) : QuasiIso (total.map f upN) := by
  let g : B.flip ⟶ D.flip := (flipFunctor V upN upN).map f
  have := total_quasiIso_of_columns g h
  apply quasiIso_of_arrow_mk_iso (total.map g upN) _ (Arrow.isoMk (B.totalFlipIso upN) (D.totalFlipIso upN) ?_)
  change (B.totalFlipIso upN).hom ≫ total.map f upN = total.map g upN ≫ (D.totalFlipIso upN).hom
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro q p h
  simp only [HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
    ιTotal_map, ιTotal_map_assoc, ιTotal_totalFlipIso_f_hom, Linear.comp_units_smul]
  rfl

/-- Only the distinguished summand contributes to this coproduct. -/
private theorem iso_summand_of_zero {J : Type*} {X : J → V} {c : Cofan X} (hc : IsColimit c)
    (i : J) (hz : ∀ j, j ≠ i → IsZero (X j)) : IsIso (c.inj i) := by
  classical
  let r (j : J) : X j ⟶ X i := if e : j = i then eqToHom (congrArg X e) else 0
  refine ⟨Cofan.IsColimit.desc hc r, ?_, ?_⟩
  · simp only [Cofan.IsColimit.fac, r, dite_true, eqToHom_refl]
  · apply Cofan.IsColimit.hom_ext hc
    intro j
    by_cases e : j = i
    · subst j
      rw [← Category.assoc, Cofan.IsColimit.fac, Category.comp_id]
      simp only [r, dite_true, eqToHom_refl, Category.id_comp]
    · exact (hz j e).eq_of_src _ _

variable (G : CochainComplex V ℕ)
local notation "row₀" => Functor.mapHomologicalComplex (CochainComplex.single₀ V) upN

/-- The unique summand in each degree identifies the total of a single row with that row. -/
private def rowInclusion : G ⟶ total ((row₀).obj G) upN :=
  CochainComplex.ofHom (fun p ↦ ιTotal ((row₀).obj G) upN p 0 p (Nat.add_zero p)) (fun p ↦ by
    symm
    rw [total_ι_d _ p 0 p (Nat.add_zero p) (Nat.add_zero _) (by omega)]
    have hd : (((row₀).obj G).X p).d 0 1 = 0 := HomologicalComplex.single_obj_d upN 0 (G.X p) 0 1
    rw [hd, zero_comp, smul_zero, add_zero]
    exact congrArg (· ≫ _) (CochainComplex.single₀_map_f_zero (G.d p (p+1))))

private theorem rowInclusion_iso : IsIso (rowInclusion G) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let B : HomologicalComplex₂ V upN upN := (row₀).obj G
  change IsIso (B.ιTotal upN n 0 n _)
  apply iso_summand_of_zero (B.toGradedObject.isColimitCofanMapObj _ n)
  rintro ⟨⟨p,q⟩,h⟩ hne
  apply HomologicalComplex.isZero_single_obj_X
  rintro rfl
  exact hne (Subtype.ext (Prod.ext (show p = n from h) rfl))

/-- Compare two row augmentations through a map inducing a
quasi-isomorphism at each fixed inner degree. -/
theorem quasiIso_of_augmented_rows {L : CochainComplex V ℕ}
    {B D : HomologicalComplex₂ V upN upN} (v : G ⟶ L)
    (f : (row₀).obj G ⟶ B) (g : (row₀).obj L ⟶ D) (b : B ⟶ D)
    (hf : ∀ p, QuasiIso (f.f p)) (hg : ∀ p, QuasiIso (g.f p))
    (hb : ∀ q, QuasiIso (((flipFunctor V upN upN).map b).f q))
    (he : ∀ p, (f.f p).f 0 ≫ (b.f p).f 0 = v.f p ≫ (g.f p).f 0) : QuasiIso v := by
  have h : f ≫ b = (row₀).map v ≫ g := by
    apply HomologicalComplex.hom_ext
    intro p
    apply HomologicalComplex.from_single_hom_ext
    change (f.f p).f 0 ≫ (b.f p).f 0 = ((CochainComplex.single₀ V).map _).f 0 ≫ _
    rw [CochainComplex.single₀_map_f_zero]
    exact he p
  have := total_quasiIso_of_columns f hf
  have := total_quasiIso_of_columns g hg
  have := total_quasiIso_of_rows b hb
  have : QuasiIso (total.map ((row₀).map v) upN ≫ total.map g upN) := by
    rw [← total.map_comp, ← h, total.map_comp]
    exact quasiIso_comp _ _
  have := quasiIso_of_comp_right (total.map ((row₀).map v) upN) (total.map g upN)
  have := rowInclusion_iso G
  have := rowInclusion_iso L
  have w : rowInclusion G ≫ total.map ((row₀).map v) upN = v ≫ rowInclusion L := by
    apply HomologicalComplex.hom_ext
    intro p
    change ιTotal ((row₀).obj G) upN p 0 p rfl ≫ (total.map ((row₀).map v) upN).f p =
      v.f p ≫ ιTotal ((row₀).obj L) upN p 0 p rfl
    rw [ιTotal_map]
    exact congrArg (· ≫ _) (CochainComplex.single₀_map_f_zero (v.f p))
  apply (quasiIso_iff_comp_right v (rowInclusion L)).1
  rw [← w]
  exact quasiIso_comp _ _


end
section

open scoped PiTensorProduct Pointwise

variable {kind : AffineSiteKind}

private theorem hom_eq_of_ring_eq {X Y : AffineCris S kind} {f g : X ⟶ Y}
    (h : f.ring = g.ring) : f = g := by
  apply AffineCris.Hom.ext h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Y.thickening.surjective x
  exact (AlgHom.congr_fun f.comm y).symm.trans
    ((congrArg (fun k : Y.thickening.B →ₐ[A] X.thickening.B ↦ X.thickening.augmentation (k y))
      h).trans (AlgHom.congr_fun g.comm y))

variable (S) {P : Type u} [CommRing P] [Algebra A P]
local notation:max "Power" k:arg => ⨂[A] (_ : Fin ((k : ℕ) + 1)), P

private theorem tensor_hom_existsUnique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Type u} [CommRing Q] [Algebra A Q] (f : ι → P →ₐ[A] Q) :
    ∃! a : (⨂[A] _ : ι, P) →ₐ[A] Q, ∀ i, a.comp (PiTensorProduct.singleAlgHom i) = f i := by
  let m := (MultilinearMap.mkPiAlgebra A ι Q).compLinearMap (fun i ↦ (f i).toLinearMap)
  have hm (x : ι → P) : m x = ∏ i, f i (x i) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have ha (i : ι) : a.comp (PiTensorProduct.singleAlgHom i) = f i := by
    apply AlgHom.ext
    intro x
    change PiTensorProduct.lift m (PiTensorProduct.tprod A (MonoidHom.mulSingle _ i x)) = f i x
    rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  exact ⟨a, ha, fun a' ha' ↦ PiTensorProduct.algHom_ext fun i ↦ (ha' i).trans (ha i).symm⟩

private theorem tensorAugmentation_single (π : P →ₐ[A] S.R) (k : ℕ) (i : Fin (k + 1)) :
    (tensorAugmentation S π k).comp (PiTensorProduct.singleAlgHom i) = π :=
  (exists_tensorAugmentation S π k).exists.choose_spec i

variable [Algebra.FiniteType A S.R] [Algebra.Smooth A P]

private theorem truncated_hom_ext {U : Type u} [CommRing U] [Algebra A U]
    (J : Ideal U) (m n : ℕ+) {B : DividedPowerRing.{u}} (fA : A →+* B)
    (hB : DividedPowerRing.IsCompatible A B fA) :
    let Q := truncatedCompatibleEnvelope A (algebraMap A U) J m n
    ∀ (g h : Q.object →+* B),
      Q.object.dividedPowers.IsDPMorphism B.dividedPowers g →
      Q.object.dividedPowers.IsDPMorphism B.dividedPowers h →
      (g.comp Q.map).comp (algebraMap A U) = fA →
      g.comp Q.map = h.comp Q.map → g = h := by
  let D := compatibleEnvelope A (algebraMap A U) J
  let Q := truncatedCompatibleEnvelope A (algebraMap A U) J m n
  let q : D.object →+* Q.object := Ideal.Quotient.mk (truncationIdeal D.object m n)
  intro _ g h hg hh hA hgh
  let T : CompatibleTarget A (algebraMap A U) J :=
    { object := B
      map := g.comp Q.map
      carries := by
        rw [← Ideal.map_map]
        exact (Ideal.map_mono Q.carries).trans hg.ideal_comp
      compat := hA.symm ▸ hB }
  have hq := truncatedCompatibleEnvelope_isDPMorphism A (algebraMap A U) J m n
  obtain ⟨r, _, hr⟩ := compatibleEnvelope_isCompatibleEnvelope A (algebraMap A U) J T
  have hg' : g.comp q = r := hr _ ⟨RingHom.comp_assoc _ _ _, hg.comp _ hq⟩
  have hh' : h.comp q = r := hr _
    ⟨(RingHom.comp_assoc _ _ _).trans hgh.symm, hh.comp _ hq⟩
  exact RingHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (hg'.trans hh'.symm) y

private theorem compatible_bot {T : CrisBase A} :
    DividedPowerRing.IsCompatible A (.of T.R ⊥ (dividedPowersBot _)) (algebraMap A T.R) := by
  obtain ⟨δ, hd⟩ := T.extends_pd
  have h : (dividedPowersBot T.R).IsDPMorphism δ (RingHom.id _) := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [Ideal.map_bot]; exact bot_le, fun n hn x hx ↦ ?_⟩
    rw [Ideal.mem_bot.mp hx]
    exact (δ.dpow_eval_zero hn).trans ((dividedPowersBot T.R).dpow_eval_zero hn).symm
  change ∃ ε : DividedPowers (⊥ + A.ideal.map (algebraMap A T.R)),
    A.dividedPowers.IsDPMorphism ε (algebraMap A T.R) ∧
      (dividedPowersBot T.R).IsDPMorphism ε (RingHom.id _)
  rw [Ideal.add_eq_sup, bot_sup_eq]
  exact ⟨δ, hd, h⟩

private theorem pd_to_bot {B : DividedPowerRing.{u}} {R : Type u} [CommRing R]
    (f : B →+* R) (hf : B.ideal ≤ RingHom.ker f) :
    B.dividedPowers.IsDPMorphism (dividedPowersBot R) f := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨(Ideal.map_eq_bot_iff_le_ker f).mpr hf |>.le, fun n hn x hx ↦ ?_⟩
  rw [RingHom.mem_ker.mp (hf hx), (dividedPowersBot R).dpow_eval_zero hn]
  exact (RingHom.mem_ker.mp (hf (B.dividedPowers.dpow_mem hn hx))).symm

private def prec (n : ℕ) : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
private def factPrec (n : ℕ) : ℕ+ := ⟨(n + 1).factorial, Nat.factorial_pos _⟩

private def tensorToLevel (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ) :
    Power k →ₐ[A] (level S π hπ k n).B :=
  { __ := (truncatedCompatibleEnvelope A (algebraMap A (Power k))
      (RingHom.ker (tensorAugmentation S π k).toRingHom) (factPrec n) (prec n)).map
    commutes' := fun _ ↦ rfl }

private theorem tensorToLevel_over (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ) :
    (level S π hπ k n).augmentation.comp (tensorToLevel S π hπ k n) =
      tensorAugmentation S π k := by
  have := tensorPower_smooth (A := A) (P := P) k
  exact AlgHom.toRingHom_injective
    (Cris.presentation_augmentation S (tensorAugmentation S π k)
      (tensorAugmentation_surjective S π hπ k) (factPrec n) (prec n)).choose_spec.1

private theorem level_factor_over (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (k n : ℕ) (a : Fin (k + 1)) :
    (level S π hπ k n).augmentation.toRingHom.comp (factor S π hπ k n a) = π.toRingHom := by
  change (((level S π hπ k n).augmentation.comp (tensorToLevel S π hπ k n)).comp
    (PiTensorProduct.singleAlgHom a)).toRingHom = π.toRingHom
  rw [tensorToLevel_over, tensorAugmentation_single]

private theorem level_hom_ext (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ)
    {B : DividedPowerRing.{u}} [Algebra A B]
    (hB : DividedPowerRing.IsCompatible A B (algebraMap A B))
    (g h : (level S π hπ k n).B →ₐ[A] B)
    (hg : (level S π hπ k n).B.dividedPowers.IsDPMorphism B.dividedPowers g.toRingHom)
    (hh : (level S π hπ k n).B.dividedPowers.IsDPMorphism B.dividedPowers h.toRingHom)
    (he : ∀ a, g.toRingHom.comp (factor S π hπ k n a) =
      h.toRingHom.comp (factor S π hπ k n a)) : g = h := by
  apply AlgHom.toRingHom_injective
  apply truncated_hom_ext (RingHom.ker (tensorAugmentation S π k).toRingHom)
    (factPrec n) (prec n) (algebraMap A B) hB _ _ hg hh g.comp_algebraMap
  exact congrArg AlgHom.toRingHom (PiTensorProduct.algHom_ext
    (f := g.comp (tensorToLevel S π hπ k n)) (g := h.comp (tensorToLevel S π hπ k n))
    fun a ↦ AlgHom.toRingHom_injective (he a))

private theorem extend_level (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k n : ℕ)
    {T : CrisBase A} (X : Cris T) (j : S.R →ₐ[A] T.R)
    (hb : (((n + 1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (n + 1) = ⊥)
    (f : Fin (k + 1) → P →ₐ[A] X.B) (hf : ∀ a, X.augmentation.comp (f a) = j.comp π) :
    ∃ g : (level S π hπ k n).B →ₐ[A] X.B,
      (level S π hπ k n).B.dividedPowers.IsDPMorphism X.B.dividedPowers g.toRingHom ∧
      X.augmentation.comp g = j.comp (level S π hπ k n).augmentation ∧
      ∀ a, g.toRingHom.comp (factor S π hπ k n a) = (f a).toRingHom := by
  obtain ⟨v, hv, _⟩ := tensor_hom_existsUnique f
  have hv' : X.augmentation.comp v = j.comp (tensorAugmentation S π k) := by
    apply PiTensorProduct.algHom_ext
    intro a
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hv a, tensorAugmentation_single, hf a]
  let J := RingHom.ker (tensorAugmentation S π k).toRingHom
  let Q := truncatedCompatibleEnvelope A (algebraMap A (Power k)) J (factPrec n) (prec n)
  let Y := level S π hπ k n
  let target : CompatibleTarget A (algebraMap A (Power k)) J :=
    { object := X.B
      map := v.toRingHom
      carries := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
        rw [← X.ker_eq]
        exact RingHom.mem_ker.mpr ((AlgHom.congr_fun hv' x).trans
          (congrArg j (RingHom.mem_ker.mp hx) |>.trans j.map_zero))
      compat := v.comp_algebraMap ▸ X.compatible }
  obtain ⟨g, ⟨hg, hpd⟩, _⟩ := truncatedCompatibleEnvelope_existsUnique A _ J
    (factPrec n) (prec n) target hb
  let w : Y.B →ₐ[A] X.B :=
    { __ := g
      commutes' := fun a ↦ (DFunLike.congr_fun hg (algebraMap A (Power k) a)).trans
        (v.commutes a) }
  have hw (a : Fin (k + 1)) : w.toRingHom.comp (factor S π hπ k n a) = (f a).toRingHom := by
    change g.comp (Q.map.comp (PiTensorProduct.singleAlgHom a).toRingHom) = (f a).toRingHom
    rw [← RingHom.comp_assoc, hg]
    exact congrArg AlgHom.toRingHom (hv a)
  refine ⟨w, hpd, ?_, hw⟩
  let R := DividedPowerRing.of T.R ⊥ (dividedPowersBot _)
  let a : Y.B →ₐ[A] R := X.augmentation.comp w
  let b : Y.B →ₐ[A] R := j.comp Y.augmentation
  apply level_hom_ext S π hπ k n (B := R) compatible_bot a b
  · exact (pd_to_bot X.augmentation.toRingHom X.ker_eq.ge).comp _ hpd
  · exact (pd_to_bot (B := Y.B) _ (fun x hx ↦ by
      exact (congrArg j (RingHom.mem_ker.mp (Y.ker_eq.ge hx))).trans j.map_zero))
  · intro i
    change X.augmentation.toRingHom.comp (w.toRingHom.comp (factor S π hπ k n i)) =
      j.toRingHom.comp (Y.augmentation.toRingHom.comp (factor S π hπ k n i))
    rw [hw, level_factor_over]
    exact congrArg AlgHom.toRingHom (hf i)

private theorem cris_iso_hom_inv {X Y : Cris S} (e : X ≅ Y) :
    e.inv.hom.toRingHom.comp e.hom.hom.toRingHom = RingHom.id X.B :=
  congrArg (fun f : X ⟶ X ↦ f.hom.toRingHom) e.hom_inv_id

private theorem extend_nerve_at (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (X : AffineCris S)
    (hb : (((i.2.unop + 1).factorial : ℕ) : X.thickening.B) •
      X.thickening.B.dividedPowers.pdFiltration (i.2.unop + 1) = ⊥)
    (f : Fin (i.1.len + 1) → P →ₐ[A] X.thickening.B)
    (hf : ∀ a, X.thickening.augmentation.comp (f a) = X.inclusion.comp π) :
    ∃ g : (nerve S π hπ).obj i ⟶ op X,
      ∀ a, g.unop.ring.toRingHom.comp (nerveFactor S π hπ i a) = (f a).toRingHom := by
  obtain ⟨g, hg, hcomm, hfactor⟩ :=
    extend_level S π hπ i.1.len i.2.unop X.thickening X.inclusion hb f hf
  let e := (exists_nerve S π hπ).choose_spec.choose i
  let h : X ⟶ ((nerve S π hπ).obj i).unop :=
    { ring := g.comp e.hom.hom
      closed := X.inclusion
      pd := hg.comp _ e.hom.pd
      comm := (AlgHom.comp_assoc _ _ _).symm.trans
        ((congrArg (fun a ↦ a.comp e.hom.hom) hcomm).trans
          ((AlgHom.comp_assoc _ _ _).trans (congrArg (X.inclusion.comp) e.hom.over)))
      over := AlgHom.comp_id _ }
  refine ⟨h.op, fun a ↦ ?_⟩
  change (g.toRingHom.comp e.hom.hom.toRingHom).comp
    (e.inv.hom.toRingHom.comp (factor S π hπ _ _ a)) = (f a).toRingHom
  let b := factor S π hπ i.1.len i.2.unop a
  have hc : e.hom.hom.toRingHom.comp (e.inv.hom.toRingHom.comp b) = b :=
    (RingHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun c ↦ c.comp b) (cris_iso_hom_inv S e.symm)).trans (RingHom.id_comp b))
  exact (RingHom.comp_assoc _ _ _).trans
    ((congrArg g.toRingHom.comp hc).trans (hfactor a))

private theorem nerve_hom_ext (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    {i : Idx} {X : (AffineCris S)ᵒᵖ} (f g : (nerve S π hπ).obj i ⟶ X)
    (h : ∀ a, f.unop.ring.toRingHom.comp (nerveFactor S π hπ i a) =
      g.unop.ring.toRingHom.comp (nerveFactor S π hπ i a)) : f = g := by
  apply Quiver.Hom.unop_inj
  apply hom_eq_of_ring_eq
  let e := (exists_nerve S π hπ).choose_spec.choose i
  have he : f.unop.ring.comp e.inv.hom = g.unop.ring.comp e.inv.hom := by
    apply level_hom_ext S π hπ _ _ X.unop.thickening.compatible
    · exact f.unop.pd.comp _ e.inv.pd
    · exact g.unop.pd.comp _ e.inv.pd
    · intro a
      exact (RingHom.comp_assoc _ _ _).trans ((h a).trans (RingHom.comp_assoc _ _ _).symm)
  apply AlgHom.toRingHom_injective
  have hc := congrArg (fun p ↦ (AlgHom.toRingHom p).comp e.hom.hom.toRingHom) he
  change (f.unop.ring.toRingHom.comp e.inv.hom.toRingHom).comp e.hom.hom.toRingHom =
    (g.unop.ring.toRingHom.comp e.inv.hom.toRingHom).comp e.hom.hom.toRingHom at hc
  have cancel (r : ((exists_nerve S π hπ).choose.obj i).B →+* X.unop.thickening.B) :
      (r.comp e.inv.hom.toRingHom).comp e.hom.hom.toRingHom = r :=
    (RingHom.comp_assoc _ _ _).trans
      ((congrArg r.comp (cris_iso_hom_inv S e)).trans (RingHom.comp_id r))
  exact (cancel f.unop.ring.toRingHom).symm.trans (hc.trans (cancel g.unop.ring.toRingHom))

private def nerveFactorAlg (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (a : Fin (i.1.len + 1)) : P →ₐ[A] ((nerve S π hπ).obj i).unop.thickening.B :=
  let e := (exists_nerve S π hπ).choose_spec.choose i
  e.inv.hom.comp ((tensorToLevel S π hπ i.1.len i.2.unop).comp
    (PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (i.1.len + 1) ↦ P) a))

private theorem nerveFactorAlg_over (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (i : Idx) (a : Fin (i.1.len + 1)) :
    ((nerve S π hπ).obj i).unop.thickening.augmentation.comp (nerveFactorAlg S π hπ i a) = π := by
  let N := (exists_nerve S π hπ).choose
  let e := (exists_nerve S π hπ).choose_spec.choose i
  let b : P →ₐ[A] Power i.1.len :=
    PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (i.1.len + 1) ↦ P) a
  let p := tensorToLevel S π hπ i.1.len i.2.unop
  change (N.obj i).augmentation.comp (e.inv.hom.comp (p.comp b)) = π
  exact (AlgHom.comp_assoc _ _ _).symm.trans
    ((congrArg (fun g : (level S π hπ i.1.len i.2.unop).B →ₐ[A] S.R ↦ g.comp (p.comp b))
        e.inv.over).trans
      ((AlgHom.comp_assoc _ _ _).symm.trans
        ((congrArg (fun g : Power i.1.len →ₐ[A] S.R ↦ g.comp b)
          (tensorToLevel_over S π hπ i.1.len i.2.unop)).trans
          (tensorAugmentation_single S π i.1.len a))))

variable (π : P →ₐ[A] S.R)

private def LiftSet (X : AffineCris S) :=
  {f : P →ₐ[A] X.thickening.B // X.thickening.augmentation.comp f = X.inclusion.comp π}

private def liftTuple (hπ : Function.Surjective π) {i : Idx} {X : AffineCris S} (f : (nerve S π hπ).obj i ⟶ op X) :
    Fin (i.1.len + 1) → LiftSet S π X := fun a ↦
  ⟨f.unop.ring.comp (nerveFactorAlg S π hπ i a), by
    rw [← AlgHom.comp_assoc, f.unop.comm, AlgHom.comp_assoc, nerveFactorAlg_over]
    change f.unop.closed.comp π = X.inclusion.comp π
    exact congrArg (fun g ↦ g.comp π) ((AlgHom.comp_id f.unop.closed).symm.trans f.unop.over)⟩

private theorem liftTuple_injective (hπ : Function.Surjective π) {i : Idx} (X : AffineCris S) :
    Function.Injective (liftTuple S π hπ (i := i) (X := X)) := by
  intro f g h
  exact nerve_hom_ext S π hπ f g (fun a ↦ congrArg (fun t : LiftSet S π X ↦ t.val.toRingHom) (congrFun h a))

private theorem liftTuple_map (hπ : Function.Surjective π) {i j : Idx} {X : AffineCris S}
    (a : i ⟶ j) (f : (nerve S π hπ).obj j ⟶ op X) (k : Fin (i.1.len+1)) :
    liftTuple S π hπ ((nerve S π hπ).map a ≫ f) k = liftTuple S π hπ f (a.1.toOrderHom k) := by
  apply Subtype.ext
  apply AlgHom.toRingHom_injective
  exact (RingHom.comp_assoc _ _ _).trans (congrArg f.unop.ring.toRingHom.comp (nerveFactor_map S π hπ a k))

private theorem liftSet_nonempty (hπ : Function.Surjective π) (X : AffineCris S) : Nonempty (LiftSet S π X) := by
  obtain ⟨n,f,_⟩ := exists_nerve_lift S π hπ X
  exact ⟨liftTuple S π hπ f 0⟩

private theorem liftTuple_eventually_surjective (hπ : Function.Surjective π) (X : AffineCris S) :
    ∃ k : ℕ, ∀ (q : SimplexCategory) (n : ℕ), k ≤ n →
      Function.Surjective (liftTuple S π hπ (i := (q, op n)) (X := X)) := by
  obtain ⟨m,l,hb⟩ := X.thickening.bounded
  refine ⟨max (m : ℕ) l, fun q n hn t ↦ ?_⟩
  let B := X.thickening.B
  have hm : (m : ℕ) ≤ n+1 := (le_max_left _ _).trans (hn.trans (Nat.le_succ _))
  have hl : (l : ℕ) ≤ n+1 := (le_max_right _ _).trans (hn.trans (Nat.le_succ _))
  obtain ⟨d, hd⟩ := Nat.dvd_factorial m.pos hm
  have hB : (((n+1).factorial : ℕ) : B) • B.dividedPowers.pdFiltration (n+1) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [hd, Nat.cast_mul, mul_comm, mul_smul]
    exact (smul_mono_right (d : B) (smul_mono_right ((m : ℕ) : B)
      (B.dividedPowers.pdFiltration_antitone hl))).trans (by rw [hb, Submodule.smul_bot'])
  obtain ⟨f,hf⟩ := extend_nerve_at S π hπ (q, op n) X hB (fun a ↦ (t a).val) (fun a ↦ (t a).property)
  exact ⟨f, funext fun a ↦ Subtype.ext (AlgHom.toRingHom_injective (hf a))⟩

end

section

variable {C : Type (u + 1)} [Category.{u} C]
variable (N : Idx ⥤ C)

/-- At every precision the arrows into a test object determine their tuple of lifts.
One precision bound for the test object realizes every tuple in every simplex degree. -/
private structure PresentationTuples where
  Lift : C → Type u
  point (X : C) : Lift X
  tuple {i : Idx} {X : C} : (N.obj i ⟶ X) → (Fin (i.1.len + 1) → Lift X)
  injective {i : Idx} {X : C} : Function.Injective (tuple (i := i) (X := X))
  map {i j : Idx} (a : i ⟶ j) {X : C} (f : N.obj j ⟶ X) (k : Fin (i.1.len + 1)) :
    tuple (N.map a ≫ f) k = tuple f (a.1.toOrderHom k)
  bound (X : C) : ℕ
  surjective (X : C) (q : SimplexCategory) :
    Function.Surjective (tuple (X := X) (i := (q, op (bound X))))

private def cofree (M : C → ModuleCat.{u + 1} A) : C ⥤ ModuleCat.{u + 1} A where
  obj Y := ModuleCat.of A (∀ (X : C), (Y ⟶ X) → M X)
  map f := ModuleCat.ofHom {
    toFun := fun s X g ↦ s X (f ≫ g)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun s ↦ funext fun X ↦ funext fun g ↦ congrArg (s X) (Category.id_comp g))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun s ↦ funext fun X ↦ funext fun h ↦ congrArg (s X) (Category.assoc f g h))

/-- Embed a diagram in the product of the cofree diagrams on its values.
Evaluation at the identity proves monicity, and injectivity supplies the retraction. -/
private def cofreeRetract (Q : C ⥤ ModuleCat.{u + 1} A) [Injective Q] : Retract Q (cofree Q.obj) := by
  let e : Q ⟶ cofree Q.obj := {
    app X := ModuleCat.ofHom {
      toFun := fun v Y g ↦ Q.map g v
      map_add' := fun v w ↦ funext fun Y ↦ funext fun g ↦ (Q.map g).hom.map_add v w
      map_smul' := fun a v ↦ funext fun Y ↦ funext fun g ↦ (Q.map g).hom.map_smul a v }
    naturality := fun {X Y} f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ funext fun Z ↦ funext fun g ↦
      congrArg (fun k : Q.obj X ⟶ Q.obj Z ↦ k v) (Q.map_comp f g).symm) }
  have (X : C) : Mono (e.app X) := (ModuleCat.mono_iff_injective _).2 (by
    intro x y h
    have hh := congrFun (congrFun h X) (𝟙 X)
    change Q.map (𝟙 X) x = Q.map (𝟙 X) y at hh
    simpa only [Q.map_id, ModuleCat.id_apply] using hh)
  have : Mono e := NatTrans.mono_of_mono_app e
  exact ⟨e, Injective.factorThru (𝟙 Q) e, Injective.comp_factorThru _ _⟩

variable {N} (M : C → ModuleCat.{u + 1} A)

private def tupleSections (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) : SimplexCategory ⥤ ModuleCat.{u + 1} A where
  obj q := ModuleCat.of A (∀ X : C, (Fin (q.len + 1) → H.Lift X) → (M X : Type (u + 1)))
  map f := ModuleCat.ofHom {
    toFun := fun s X t ↦ s X (fun i ↦ t (f.toOrderHom i))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def precisionTerms (J : C ⥤ ModuleCat.{u + 1} A) (q : SimplexCategory) : ℕᵒᵖ ⥤ ModuleCat.{u + 1} A :=
  (Functor.curry.obj (N ⋙ J)).obj q

private def familyAt (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (q : SimplexCategory) (n : ℕᵒᵖ) :
    (tupleSections H M).obj q ⟶ (precisionTerms (N := N) (cofree M) q).obj n :=
  ModuleCat.ofHom {
    toFun := fun s X f ↦ s X (H.tuple f)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private def familyToLimit (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (q : SimplexCategory) :
    (tupleSections H M).obj q ⟶ limit (precisionTerms (N := N) (cofree M) q) :=
  limit.lift _ ⟨_, {
    app := familyAt H M q
    naturality := by
      intro m n f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      funext X g
      exact congrArg (s X) (funext <| H.map (Prod.mkHom (𝟙 q) f) g).symm }⟩

@[reassoc] private theorem familyToLimit_π (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (q : SimplexCategory) (n : ℕᵒᵖ) :
    familyToLimit H M q ≫ limit.π _ n = familyAt H M q n := by
  unfold familyToLimit
  exact limit.lift_π _ _

private def familyRepresentative (H : PresentationTuples N) (q : SimplexCategory) (X : C) (t : Fin (q.len + 1) → H.Lift X) :
    N.obj (q, op (H.bound X)) ⟶ X := (H.surjective X q t).choose

private def limitToFamily (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (q : SimplexCategory) :
    limit (precisionTerms (N := N) (cofree M) q) ⟶ (tupleSections H M).obj q :=
  let D := precisionTerms (N := N) (cofree M) q
  ModuleCat.ofHom {
    toFun := fun v X t ↦ (limit.π D (op (H.bound X)) v) X (familyRepresentative H q X t)
    map_add' := fun v w ↦ funext fun X ↦ funext fun t ↦
      congrArg (fun s : D.obj (op (H.bound X)) ↦ s X (familyRepresentative H q X t))
        ((limit.π D _).hom.map_add v w)
    map_smul' := fun a v ↦ funext fun X ↦ funext fun t ↦
      congrArg (fun s : D.obj (op (H.bound X)) ↦ s X (familyRepresentative H q X t))
        ((limit.π D _).hom.map_smul a v) }

private theorem precision_value (q : SimplexCategory) {n m : ℕ} (hn : n ≤ m)
    (v : (limit (precisionTerms (N := N) (cofree M) q) : ModuleCat.{u + 1} A)) (X : C) (g : N.obj (q,op n) ⟶ X) :
    (limit.π (precisionTerms (N := N) (cofree M) q) (op m) v) X (N.map (Prod.mkHom (𝟙 q) (homOfLE hn).op) ≫ g) =
    (limit.π (precisionTerms (N := N) (cofree M) q) (op n) v) X g := by
  let D := precisionTerms (N := N) (cofree M) q
  exact congrArg (fun f : limit D ⟶ D.obj (op n) ↦ (f v) X g) (limit.w D (homOfLE hn).op)

private theorem family_value (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (q : SimplexCategory) (v : (limit (precisionTerms (N := N) (cofree M) q) : ModuleCat.{u + 1} A))
    (X : C) (n : ℕ) (f : N.obj (q,op n) ⟶ X) :
    limitToFamily H M q v X (H.tuple f) = (limit.π (precisionTerms (N := N) (cofree M) q) (op n) v) X f := by
  let t := H.tuple f
  let k := H.bound X
  let m := max k n
  let r := familyRepresentative H q X t
  let a : (q, op m) ⟶ (q, op k) := Prod.mkHom (𝟙 q) (homOfLE (le_max_left k n)).op
  let b : (q, op m) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (le_max_right k n)).op
  have eq : N.map a ≫ r = N.map b ≫ f := H.injective (funext fun i ↦
    (H.map a r i).trans ((congrFun (H.surjective X q t).choose_spec i).trans (H.map b f i).symm))
  exact (precision_value M q (le_max_left k n) v X r).symm.trans
    ((congrArg ((limit.π (precisionTerms (N := N) (cofree M) q) (op m) v) X) eq).trans
      (precision_value M q (le_max_right k n) v X f))

/-- A compatible family of functions on finite-level arrows is a function on lift tuples.
Two representatives of a tuple agree after restriction to their common higher precision. -/
private def familyIso (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (q : SimplexCategory) :
    (tupleSections H M).obj q ≅ limit (precisionTerms (N := N) (cofree M) q) where
  hom := familyToLimit H M q
  inv := limitToFamily H M q
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext X t
    let k := op (H.bound X)
    let r := familyRepresentative H q X t
    have h := congrArg (fun f : _ ⟶ (precisionTerms (N := N) (cofree M) q).obj k ↦ (f s) X r) (familyToLimit_π H M q k)
    exact h.trans (congrArg (s X) (H.surjective X q t).choose_spec)
  inv_hom_id := by
    apply limit.hom_ext
    intro n
    rw [Category.assoc, familyToLimit_π, Category.id_comp]
    exact ModuleCat.hom_ext (LinearMap.ext fun v ↦ funext fun X ↦ funext fun f ↦ family_value H M q v X n.unop f)

private def constantFamilies : ModuleCat.{u + 1} A := ModuleCat.of A (∀ X, M X)

private def tupleBase (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) : constantFamilies M ⟶ (tupleSections H M).obj ⦋0⦌ :=
  ModuleCat.ofHom { toFun := fun s X _ ↦ s X, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem tuple_d (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) (n : ℕ) (s : (tupleSections H M).obj ⦋n⦌) (X : C) (t : Fin (n+2) → H.Lift X) :
    ((alternatingCofaceMapComplex (ModuleCat.{u + 1} A)).obj (tupleSections H M)).d n (n+1) s X t =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • s X (t ∘ i.succAbove) := by
  let E := tupleSections H M
  rw [show ((alternatingCofaceMapComplex _).obj E).d n (n+1) = _ from
    CochainComplex.of_d (fun k ↦ E.obj ⦋k⦌) (AlternatingCofaceMapComplex.objD E) n]
  change (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ E i).hom s X t = _
  let ev : (E.obj ⦋n⦌ ⟶ E.obj ⦋n+1⦌) →+ M X := by
    exact { toFun := fun f ↦ f s X t, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul ev _ _).trans rfl

private theorem tuple_base_killed (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) :
    tupleBase H M ≫ ((alternatingCofaceMapComplex (ModuleCat.{u + 1} A)).obj (tupleSections H M)).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext X t
  exact (tuple_d H M 0 (tupleBase H M s) X t).trans (by
    change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • s X) = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, add_neg_cancel])

private def tupleAugmentation (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) :
    (CochainComplex.single₀ _).obj (constantFamilies M) ⟶
      (alternatingCofaceMapComplex (ModuleCat.{u + 1} A)).obj (tupleSections H M) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨_, tuple_base_killed H M⟩

/-- Inserting the chosen lift contracts the augmented alternating cochain complex. -/
private theorem tuple_quasiIso (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) : QuasiIso (tupleAugmentation H M) := by
  let E := (alternatingCofaceMapComplex (ModuleCat.{u + 1} A)).obj (tupleSections H M)
  let φ := tupleAugmentation H M
  have hφ : φ.f 0 = tupleBase H M := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      (HomologicalComplex.single_obj_d upN 0 _ 0 0)
      (HomologicalComplex.single_obj_d upN 0 _ 0 1) (E.shape _ _ (by decide))]
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro s hs
      change (∀ X, (Fin 1 → H.Lift X) → M X) at s
      refine ⟨fun X ↦ s X (fun _ ↦ H.point X), ?_⟩
      change φ.f 0 _ = _
      rw [hφ]
      funext X t
      let z : Fin 2 → H.Lift X := Fin.cons (H.point X) t
      have he := (tuple_d H M 0 s X z).symm.trans (congrFun (congrFun hs X) z)
      change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • s X (z ∘ i.succAbove)) = (0 : M X) at he
      rw [Fin.sum_univ_two] at he
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
        ← sub_eq_add_neg, sub_eq_zero] at he
      have hz : z ∘ (1 : Fin 2).succAbove = fun _ ↦ H.point X := by
        funext i
        fin_cases i
        rfl
      rw [hz] at he
      exact he.symm
    · change Mono (φ.f 0)
      rw [hφ]
      apply (ModuleCat.mono_iff_injective (tupleBase H M)).2
      exact fun s t h ↦ funext fun X ↦ congrFun (congrFun h X) (fun _ ↦ H.point X)
  | succ n =>
    apply (quasiIsoAt_iff_exactAt φ (n+1) (CochainComplex.exactAt_succ_single_obj _ _)).2
    apply (HomologicalComplex.exactAt_iff' E n (n+1) (n+2) (by simp)
      (by simp only [CochainComplex.next]; rfl)).2
    rw [ShortComplex.moduleCat_exact_iff]
    intro s hs
    let v : (tupleSections H M).obj ⦋n⦌ := fun X t ↦ s X (Fin.cons (H.point X) t)
    refine ⟨v, ?_⟩
    funext X t
    let b := H.point X
    have he := (tuple_d H M (n+1) s X (Fin.cons b t)).symm.trans (congrFun (congrFun hs X) _)
    have hd (i : Fin (n+2)) : (Fin.cons b t) ∘ i.succ.succAbove = Fin.cons b (t ∘ i.succAbove) := by
      funext j
      cases j using Fin.cases with
      | zero => simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
      | succ j => simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
    change (∑ i : Fin (n+3), (-1 : ℤ) ^ (i : ℕ) • s X ((Fin.cons b t) ∘ i.succAbove)) = (0 : M X) at he
    rw [Fin.sum_univ_succ] at he
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.succAbove_zero, Fin.cons_comp_succ,
      Fin.val_succ, pow_succ, mul_neg_one, neg_smul, hd, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at he
    exact (tuple_d H M n v X t).trans he.symm

private def globalToPrecision (N : Idx ⥤ C) (Q : C ⥤ (ModuleCat.{u + 1} A)) (q : SimplexCategory) :
    limit Q ⟶ limit ((Functor.curry.obj (N ⋙ Q)).obj q) :=
  limit.lift _ ⟨_, {
    app n := limit.π Q (N.obj (q,n))
    naturality := fun {_ _} f ↦ (Category.id_comp _).trans (limit.w Q (N.map (Prod.mkHom (𝟙 q) f))).symm }⟩

@[reassoc] private theorem globalToPrecision_π (N : Idx ⥤ C) (Q : C ⥤ (ModuleCat.{u + 1} A))
    (q : SimplexCategory) (n : ℕᵒᵖ) :
    globalToPrecision N Q q ≫ limit.π ((Functor.curry.obj (N ⋙ Q)).obj q) n = limit.π Q (N.obj (q,n)) := by
  unfold globalToPrecision
  exact limit.lift_π _ _

private theorem globalToPrecision_δ (N : Idx ⥤ C) (Q : C ⥤ (ModuleCat.{u + 1} A)) :
    globalToPrecision N Q ⦋0⦌ ≫ ((cechAlexander (ModuleCat.{u + 1} A)).obj (N ⋙ Q)).d 0 1 = 0 := by
  let T := Functor.curry.obj (N ⋙ Q)
  have h (i : Fin 2) : globalToPrecision N Q ⦋0⦌ ≫ lim.map (T.map (SimplexCategory.δ i)) =
      globalToPrecision N Q ⦋1⦌ := by
    apply limit.hom_ext
    intro n
    rw [Category.assoc, limit.map_π, globalToPrecision_π, globalToPrecision_π_assoc]
    exact limit.w Q _
  let E := ((Functor.whiskeringRight _ _ _).obj (lim : (ℕᵒᵖ ⥤ (ModuleCat.{u + 1} A)) ⥤ (ModuleCat.{u + 1} A))).obj T
  rw [show ((cechAlexander (ModuleCat.{u + 1} A)).obj (N ⋙ Q)).d 0 1 = _ from
    CochainComplex.of_d (fun n ↦ E.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD E) 0]
  change _ ≫ ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ E i = _
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    comp_add, comp_neg]
  exact (congrArg₂ (fun x y ↦ x + -y) (h 0) (h 1)).trans (add_neg_cancel _)

private def columnAugmentation (N : Idx ⥤ C) (Q : C ⥤ (ModuleCat.{u + 1} A)) :
    (CochainComplex.single₀ (ModuleCat.{u + 1} A)).obj (limit Q) ⟶ (cechAlexander (ModuleCat.{u + 1} A)).obj (N ⋙ Q) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨_, globalToPrecision_δ N Q⟩

private theorem column_zero (N : Idx ⥤ C) (Q : C ⥤ ModuleCat.{u + 1} A) :
    (columnAugmentation N Q).f 0 = globalToPrecision N Q ⦋0⦌ :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def cofreeGlobal (M : C → ModuleCat.{u + 1} A) : constantFamilies M ≅ limit (cofree M) := by
  let J := cofree M
  let c : Cone J := {
    pt := constantFamilies M
    π := { app Y := ModuleCat.ofHom {
             toFun := fun s X _ ↦ s X
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl }
           naturality := fun {_ _} _ ↦ rfl } }
  let e : limit J ⟶ constantFamilies M := ModuleCat.ofHom {
    toFun := fun v X ↦ limit.π J X v X (𝟙 X)
    map_add' := fun v w ↦ funext fun X ↦ congrArg (fun s : J.obj X ↦ s X (𝟙 X)) ((limit.π J X).hom.map_add v w)
    map_smul' := fun a v ↦ funext fun X ↦ congrArg (fun s : J.obj X ↦ s X (𝟙 X)) ((limit.π J X).hom.map_smul a v) }
  refine ⟨limit.lift J c, e, ModuleCat.hom_ext (LinearMap.ext fun s ↦ funext fun X ↦ ?_), ?_⟩
  · exact congrArg (fun f : c.pt ⟶ J.obj X ↦ f s X (𝟙 X)) (limit.lift_π c X)
  · apply limit.hom_ext
    intro Y
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext X g
    have h := congrArg (fun k : limit J ⟶ J.obj X ↦ k v X (𝟙 X)) (limit.w J g)
    change (limit.π J X v) X (𝟙 X) = (limit.π J Y v) X g
    exact h.symm.trans (congrArg (limit.π J Y v X) (Category.comp_id g))

private def precisionCosimplicial (N : Idx ⥤ C) (J : C ⥤ ModuleCat.{u + 1} A) :
    SimplexCategory ⥤ ModuleCat.{u + 1} A :=
  ((Functor.whiskeringRight _ _ _).obj (lim : (ℕᵒᵖ ⥤ ModuleCat.{u + 1} A) ⥤ _)).obj
    (Functor.curry.obj (N ⋙ J))

private def cofreeCechIso (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) : tupleSections H M ≅ precisionCosimplicial N (cofree M) :=
  NatIso.ofComponents (familyIso H M) fun {p q} g ↦ by
    apply limit.hom_ext
    intro n
    change _ ≫ (familyToLimit H M q ≫ _) = familyToLimit H M p ≫ lim.map _ ≫ _
    erw [limit.map_π]
    refine (congrArg (_ ≫ ·) (familyToLimit_π H M q n)).trans (Eq.trans ?_ (familyToLimit_π_assoc H M p n _).symm)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext X f
    exact congrArg (s X) (funext (H.map (Prod.mkHom g (𝟙 n)) f)).symm

private theorem cofree_column_quasiIso (H : PresentationTuples N) (M : C → ModuleCat.{u + 1} A) : QuasiIso (columnAugmentation N (cofree M)) := by
  let J := cofree M
  let e := cofreeGlobal M
  let c := (alternatingCofaceMapComplex (ModuleCat.{u + 1} A)).mapIso (cofreeCechIso H M)
  have h : (CochainComplex.single₀ _).map e.hom ≫ columnAugmentation N J = tupleAugmentation H M ≫ c.hom := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero, column_zero]
    change e.hom ≫ globalToPrecision N J ⦋0⦌ = (tupleAugmentation H M).f 0 ≫ familyToLimit H M ⦋0⦌
    apply limit.hom_ext
    intro n
    erw [Category.assoc, Category.assoc, globalToPrecision_π, familyToLimit_π]
    have he : e.hom ≫ limit.π J (N.obj (⦋0⦌,n)) = _ := limit.lift_π _ _
    rw [he]
    change _ = ((CochainComplex.fromSingle₀Equiv _ _).symm ⟨_, tuple_base_killed H M⟩).f 0 ≫ _
    erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    rfl
  have hφ := tuple_quasiIso H M
  have hc : QuasiIso ((CochainComplex.single₀ _).map e.hom ≫ columnAugmentation N J) :=
    h ▸ (quasiIso_comp (tupleAugmentation H M) c.hom)
  exact (quasiIso_iff_comp_left ((CochainComplex.single₀ _).map e.hom) _).1 hc

private def columnNatural (N : Idx ⥤ C) :
    (lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _) ⋙ CochainComplex.single₀ _ ⟶
      (Functor.whiskeringLeft _ _ _).obj N ⋙ cechAlexander _ where
  app Q := columnAugmentation N Q
  naturality {Q J} f := by
    apply HomologicalComplex.from_single_hom_ext
    change ((CochainComplex.single₀ _).map (lim.map f)).f 0 ≫ (columnAugmentation N J).f 0 =
      (columnAugmentation N Q).f 0 ≫ _
    rw [CochainComplex.single₀_map_f_zero, column_zero, column_zero]
    apply limit.hom_ext
    intro n
    change _ ≫ globalToPrecision N J ⦋0⦌ ≫ _ = globalToPrecision N Q ⦋0⦌ ≫ lim.map _ ≫ _
    rw [globalToPrecision_π, limit.map_π, limit.map_π, globalToPrecision_π_assoc]
    rfl
private theorem column_of_injective (H : PresentationTuples N) (Q : C ⥤ ModuleCat.{u + 1} A) [Injective Q] :
    QuasiIso (columnAugmentation N Q) := by
  have : QuasiIso ((columnNatural N).app (cofree Q.obj)) := cofree_column_quasiIso H Q.obj
  exact quasiIso_of_retractArrow (NatTrans.retractArrowApp (columnNatural N) (cofreeRetract Q))

end
section

open scoped PiTensorProduct

private theorem tensor_ringHom_ext {R P B : Type*} [CommRing R] [CommRing P] [CommRing B]
    [Algebra R P] (k : ℕ) {f g : (⨂[R] (_ : Fin (k+1)), P) →+* B}
    (h : ∀ i : Fin (k+1), f.comp (PiTensorProduct.singleAlgHom i).toRingHom =
      g.comp (PiTensorProduct.singleAlgHom i).toRingHom) : f = g := by
  let : Algebra R B := (f.comp (algebraMap R _)).toAlgebra
  let f' : (⨂[R] (_ : Fin (k+1)), P) →ₐ[R] B := { toRingHom := f, commutes' := fun _ ↦ rfl }
  let g' : (⨂[R] (_ : Fin (k+1)), P) →ₐ[R] B :=
    { toRingHom := g
      commutes' := fun r ↦ by
        have hh := RingHom.congr_fun (h 0) (algebraMap R P r)
        exact (congrArg g ((PiTensorProduct.singleAlgHom (0 : Fin (k+1))).commutes r).symm).trans
          (hh.symm.trans (congrArg f ((PiTensorProduct.singleAlgHom (0 : Fin (k+1))).commutes r))) }
  have he : f' = g' := PiTensorProduct.algHom_ext fun i ↦
    AlgHom.toRingHom_injective (h i)
  exact congrArg AlgHom.toRingHom he

private theorem envelope_step {B : Type u} [CommRing B]
    (a : A →+* B) (J : Ideal B) (n : ℕ)
    (g : (truncatedCompatibleEnvelope A a J ⟨(n+2).factorial, Nat.factorial_pos _⟩
        ⟨n+2, by omega⟩).object →+*
      (truncatedCompatibleEnvelope A a J ⟨(n+1).factorial, Nat.factorial_pos _⟩
        ⟨n+1, Nat.zero_lt_succ _⟩).object)
    (hg : g.comp (truncatedCompatibleEnvelope A a J ⟨(n+2).factorial, Nat.factorial_pos _⟩
        ⟨n+2, by omega⟩).map =
      (truncatedCompatibleEnvelope A a J ⟨(n+1).factorial, Nat.factorial_pos _⟩
        ⟨n+1, Nat.zero_lt_succ _⟩).map)
    (hdp : DividedPowers.IsDPMorphism
      (truncatedCompatibleEnvelope A a J ⟨(n+2).factorial, Nat.factorial_pos _⟩
        ⟨n+2, by omega⟩).object.dividedPowers
      (truncatedCompatibleEnvelope A a J ⟨(n+1).factorial, Nat.factorial_pos _⟩
        ⟨n+1, Nat.zero_lt_succ _⟩).object.dividedPowers g) :
    g = (pdSystem (compatibleEnvelope A a J).object.dividedPowers).step (n+1) := by
  let D := compatibleEnvelope A a J
  let Q (m : ℕ) := truncatedCompatibleEnvelope A a J ⟨(m+1).factorial, Nat.factorial_pos _⟩
    ⟨m+1, Nat.zero_lt_succ _⟩
  let F := pdSystem D.object.dividedPowers
  have hq (m : ℕ) := truncatedCompatibleEnvelope_isDPMorphism A a J
    ⟨(m+1).factorial, Nat.factorial_pos _⟩ ⟨m+1, Nat.zero_lt_succ _⟩
  obtain ⟨d, hd, hu⟩ := compatibleEnvelope_isCompatibleEnvelope A a J (Q n)
  have hd₀ := hu (Ideal.Quotient.mk (F.level (n+1))) ⟨rfl, hq n⟩
  have hd₁ := hu (g.comp (Ideal.Quotient.mk (F.level (n+2))))
    ⟨(RingHom.comp_assoc _ _ _).trans hg, hdp.comp _ (hq (n+1))⟩
  apply Ideal.Quotient.ringHom_ext
  exact hd₁.trans hd₀.symm

private theorem nerve_precision_step [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (q : SimplexCategory) (n : ℕ) :
    let E := compatibleEnvelope A (algebraMap A (⨂[A] (_ : Fin (q.len+1)), P))
      (RingHom.ker (tensorAugmentation S π q.len).toRingHom)
    let i := (q, op (n+1))
    let j := (q, op n)
    let f : i ⟶ j := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
    (nerveIsoLevel S π hπ j).hom.hom.toRingHom.comp
        ((((nerve S π hπ).map f).unop.ring.toRingHom).comp
          (nerveIsoLevel S π hπ i).inv.hom.toRingHom) =
      (pdSystem E.object.dividedPowers).step (n+1) := by
  dsimp only
  let f : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
  let e₁ := nerveIsoLevel S π hπ (q, op (n+1))
  let e₀ := nerveIsoLevel S π hπ (q, op n)
  let g := ((nerve S π hπ).map f).unop
  apply envelope_step
  · apply tensor_ringHom_ext
    intro i
    exact (exists_nerve S π hπ).choose_spec.choose_spec f i
  · exact e₀.hom.pd.comp _ (g.pd.comp _ e₁.inv.pd)

private theorem nerve_step_surjective [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (q : SimplexCategory) (n : ℕ) :
    let N := nerve S π hπ
    let f : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
    Function.Surjective (N.map f).unop.ring := by
  intro N f
  let e₁ := nerveIsoLevel S π hπ (q, op (n+1))
  let e₀ := nerveIsoLevel S π hπ (q, op n)
  have h := nerve_precision_step π hπ q n
  have hs : Function.Surjective (e₀.hom.hom.toRingHom.comp
      ((((N.map f).unop.ring.toRingHom).comp e₁.inv.hom.toRingHom))) := by
    rw [h]
    exact Ideal.Quotient.factor_surjective _
  intro y
  obtain ⟨x, hx⟩ := hs (e₀.hom.hom y)
  refine ⟨e₁.inv.hom x, ?_⟩
  have hinv : e₀.inv.hom.comp e₀.hom.hom = AlgHom.id _ _ :=
    congrArg Cris.Hom.hom e₀.hom_inv_id
  exact ((AlgHom.congr_fun hinv _).symm.trans (congrArg e₀.inv.hom hx)).trans
    (AlgHom.congr_fun hinv y)
end
section

section
variable {V : Type*} [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V]
    [HasLimitsOfShape (Discrete ℕ) V]

private def towerTerms : (ℕᵒᵖ ⥤ V) ⥤ Discrete ℕ ⥤ V where
  obj F := Discrete.functor fun n ↦ F.obj (op n)
  map α := Discrete.natTrans fun n ↦ α.app (op n.as)

private instance towerTermsAdditive : (towerTerms (V := V)).Additive where
  map_add := rfl

private def towerProduct : (ℕᵒᵖ ⥤ V) ⥤ V := towerTerms ⋙ lim

private instance limTowerAdditive {J : Type*} [Category* J] [HasLimitsOfShape J V] : (lim (J := J) (C := V)).Additive := by
  constructor
  intro F G a b
  exact limit.hom_ext fun n ↦ by simp [Preadditive.add_comp, Preadditive.comp_add]

private instance towerProductAdditive : (towerProduct (V := V)).Additive :=
  inferInstanceAs (Functor.Additive (towerTerms ⋙ lim))

private def towerInclusion : (lim (J := ℕᵒᵖ) (C := V)) ⟶ towerProduct where
  app F := Pi.lift fun n : ℕ ↦ limit.π F (op n)
  naturality F G α := by
    apply Pi.hom_ext
    intro n
    change (lim.map α ≫ Pi.lift (fun i : ℕ ↦ limit.π G (op i))) ≫ Pi.π _ n =
      (Pi.lift (fun i : ℕ ↦ limit.π F (op i)) ≫ Limits.Pi.map (fun i : ℕ ↦ α.app (op i))) ≫ Pi.π _ n
    simp only [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π, lim_map, limMap_π]

private def towerDifferenceNat : (towerProduct (V := V)) ⟶ towerProduct where
  app F := F.towerDifference
  naturality _ _ f := (Functor.towerDifference_naturality f).symm

private def towerSequence (K : CochainComplex (ℕᵒᵖ ⥤ V) ℕ) : ShortComplex (CochainComplex V ℕ) :=
  ShortComplex.mk ((towerInclusion.mapHomologicalComplex upN).app K)
    ((towerDifferenceNat.mapHomologicalComplex upN).app K) (by
      ext i
      exact (K.X i).lift_π_app_towerDifference (limit.cone _))

private theorem towerSequence_exact (K : CochainComplex (ℕᵒᵖ ⥤ V) ℕ)
    (h : ∀ n, Epi (K.X n).towerDifference) : (towerSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := K.X n
  have hk := Functor.isLimitKernelForkOfIsLimit (limit.isLimit F)
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (h n)

private def towerSequenceMap {K L : CochainComplex (ℕᵒᵖ ⥤ V) ℕ} (f : K ⟶ L) :
    towerSequence K ⟶ towerSequence L where
  τ₁ := (lim.mapHomologicalComplex upN).map f
  τ₂ := (towerProduct.mapHomologicalComplex upN).map f
  τ₃ := (towerProduct.mapHomologicalComplex upN).map f
  comm₁₂ := ((towerInclusion.mapHomologicalComplex upN).naturality f)
  comm₂₃ := ((towerDifferenceNat.mapHomologicalComplex upN).naturality f)

private theorem limit_quasiIso [HasExactLimitsOfShape (Discrete ℕ) V]
    {K L : CochainComplex (ℕᵒᵖ ⥤ V) ℕ} (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ n, Epi (K.X n).towerDifference) (hL : ∀ n, Epi (L.X n).towerDifference) :
    QuasiIso ((lim.mapHomologicalComplex upN).map f) := by
  let G := towerTerms (V := V)
  have hg : QuasiIso ((G.mapHomologicalComplex upN).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).2
    intro n
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f ((evaluation _ _).obj (op n.as))
  have hp : QuasiIso ((towerProduct.mapHomologicalComplex upN).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology ((G.mapHomologicalComplex upN).map f) lim
  let O := HomologicalComplex.opFunctor V upN
  let φ := (O.mapShortComplex).map (ShortComplex.opMap (towerSequenceMap f))
  apply (HomologicalComplex.quasiIso_opFunctor_map_iff _).1
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    ((towerSequence_exact L hL).op.map_of_exact O) ((towerSequence_exact K hK).op.map_of_exact O)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff _).2 hp)

end
section
universe v
variable {C : Type*} [Category.{v} C] {V : Type*} [Category* V] [Abelian V]
    [HasCoproducts.{v} V] [MonoCoprod V]

private theorem injective_map_epi (J : C ⥤ V) [Injective J] {X Y : C} (f : X ⟶ Y) [Epi f] :
    IsSplitEpi (J.map f) := by
  let M := J.obj Y
  let L := fun Z : C ↦ (evaluationLeftAdjoint V Z).obj M
  let i : L Y ⟶ L X := {
    app Z := Sigma.map' (fun g : Y ⟶ Z ↦ f ≫ g) (fun _ ↦ 𝟙 M)
    naturality := by
      intro Z W k
      apply Sigma.hom_ext
      intro g
      simp [L, evaluationLeftAdjoint, Category.assoc] }
  have (Z : C) : Mono (i.app Z) := MonoCoprod.mono_map'_of_injective
    (fun _ ↦ M) (fun g : Y ⟶ Z ↦ f ≫ g) (fun _ _ h ↦ (cancel_epi f).1 h)
  have : Mono i := NatTrans.mono_of_mono_app _
  let a : L Y ⟶ J := {
    app Z := Sigma.desc fun g ↦ J.map g
    naturality := by
      intro Z W k
      apply Sigma.hom_ext
      intro g
      simp [L, evaluationLeftAdjoint] }
  let b := Injective.factorThru a i
  refine ⟨⟨Sigma.ι (fun _ : X ⟶ X ↦ M) (𝟙 X) ≫ b.app X, ?_⟩⟩
  refine (Category.assoc _ _ _).trans ((Sigma.ι (fun _ : X ⟶ X ↦ M) (𝟙 X) ≫= (b.naturality f).symm).trans ?_)
  have e := congr_app (Injective.comp_factorThru a i) Y
  have h := Sigma.ι (fun _ : Y ⟶ Y ↦ M) (𝟙 Y) ≫= e
  let bY : (∐ fun _ : X ⟶ Y ↦ M) ⟶ M := b.app Y
  change Sigma.ι _ (𝟙 Y) ≫ Sigma.map' (fun g : Y ⟶ Y ↦ f ≫ g) (fun _ ↦ 𝟙 M) ≫ bY =
    Sigma.ι _ (𝟙 Y) ≫ Sigma.desc (fun g : Y ⟶ Y ↦ J.map g) at h
  simp only [Sigma.ι_comp_map'_assoc, Category.comp_id, Category.id_comp, Sigma.ι_comp_desc] at h
  change Sigma.ι _ (𝟙 X) ≫ Sigma.desc (fun g : X ⟶ X ↦ Sigma.ι _ (g ≫ f)) ≫ bY = _
  rw [Sigma.ι_comp_desc_assoc, Category.id_comp]
  exact h.trans (J.map_id _)

end


private theorem difference_epi_of_surjective (T : ℕᵒᵖ ⥤ ModuleCat.{u+1} A)
    (h : Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))) :
    Epi T.towerDifference := by
  let M := fun n : ℕ ↦ T.obj (op n)
  let e := ModuleCat.piIsoPi M
  apply (ModuleCat.epi_iff_surjective _).2
  intro z
  obtain ⟨x, hx⟩ := h (e.hom z)
  refine ⟨e.inv x, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  funext n
  have proj (y : (∏ᶜ M : ModuleCat.{u+1} A)) (k : ℕ) : e.hom y k = Pi.π M k y :=
    congrArg (fun f : ∏ᶜ M ⟶ M k ↦ f y) (ModuleCat.piIsoPi_hom_ker_subtype M k)
  have coords (k : ℕ) : Pi.π M k (e.inv x) = x k :=
    congrArg (fun f : ModuleCat.of A (∀ n, M n) ⟶ M k ↦ f x) (ModuleCat.piIsoPi_inv_kernel_ι M k)
  rw [proj, ← congrFun hx n]
  have hd := congrArg (fun f : ∏ᶜ M ⟶ M n ↦ f (e.inv x)) (T.towerDifference_π n)
  exact hd.trans (congrArg₂ (· - ·) (coords n) (congrArg _ (coords (n+1))))

section
variable {kind : AffineSiteKind}

private def towerAt (q : SimplexCategory) : (Idx ⥤ (ModuleCat.{u+1} A)) ⥤ ℕᵒᵖ ⥤ (ModuleCat.{u+1} A) :=
  (Functor.whiskeringLeft _ _ _).obj (Prod.sectR q ℕᵒᵖ)

private instance towerAtAdditive (q : SimplexCategory) : (towerAt (A := A) q).Additive :=
  inferInstanceAs (((Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj _).Additive)

private def HasEpiDifference (D : Idx ⥤ (ModuleCat.{u+1} A)) : Prop :=
  ∀ q : SimplexCategory, Epi (((towerAt q).obj D).towerDifference)

private theorem difference_of_split {D : Idx ⥤ (ModuleCat.{u+1} A)}
    (h : ∀ (q : SimplexCategory) (n : ℕ), IsSplitEpi (D.map (Prod.mkHom (𝟙 q)
      (homOfLE (Nat.le_succ n)).op))) : HasEpiDifference D := by
  intro q
  let T := (towerAt q).obj D
  have (n : ℕ) : IsSplitEpi (T.map (homOfLE (Nat.le_succ n)).op) := h q n
  have := T.isSplitEpi_towerDifference (fun n ↦ section_ (T.map (homOfLE (Nat.le_succ n)).op))
    (fun n ↦ IsSplitEpi.id _)
  exact inferInstanceAs (Epi T.towerDifference)

private theorem difference_of_sheaf_injective [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (J : Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) [Injective J] : HasEpiDifference ((evaluate (nerve S π hπ)).obj J) := by
  let N := nerve S π hπ
  let Q := sheafToPresheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)
  have : Q.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  have : Injective J.obj := Q.injective_obj_of_injective inferInstance
  apply difference_of_split
  intro q n
  let f : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
  have hs := nerve_step_surjective π hπ q n
  have : Mono (N.map f).unop := by
    constructor
    intro W a b he
    apply hom_eq_of_ring_eq
    apply AlgHom.ext
    intro x
    obtain ⟨z, rfl⟩ := hs x
    exact congrArg (fun k : W ⟶ _ ↦ k.ring z) he
  have : Epi (N.map f) := inferInstanceAs (Epi (N.map f).unop.op)
  exact injective_map_epi J.obj (N.map f)

private local instance moduleLimits : HasLimits (ModuleCat.{u+1} A) := ModuleCat.hasLimits

private theorem module_exact_countable_products :
    HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u+1} A) := by
  let D := ModuleCat.{u+1} A
  let F : D ⥤ AddCommGrpCat.{u+1} := forget₂ _ _
  have : PreservesColimits F := ModuleCat.forget₂PreservesColimitsOfSize.{u+1, u, u+1, u+1} A
  have : ReflectsFiniteColimits F := { reflects := fun J _ _ ↦
    ModuleCat.reflectsColimitsOfShape.{u+1, u, 0, 0} A J }
  have : PreservesLimits F := ModuleCat.forget₂AddCommGroup_preservesLimits
  exact HasExactLimitsOfShape.domain_of_functor (Discrete ℕ) F

private theorem total_comparison {K L : CochainComplex (Idx ⥤ (ModuleCat.{u+1} A)) ℕ} (f : K ⟶ L)
    [QuasiIso f] (hK : ∀ i, HasEpiDifference (K.X i)) (hL : ∀ i, HasEpiDifference (L.X i)) :
    QuasiIso ((totalAlexander (ModuleCat.{u+1} A)).map f) := by
  let φ := ((cechAlexander (ModuleCat.{u+1} A)).mapHomologicalComplex upN).map f
  apply total_quasiIso_of_rows φ
  intro q
  let W := towerAt (A := A) ⦋q⦌
  let g := (W.mapHomologicalComplex upN).map f
  have : QuasiIso g := HomologicalComplex.quasiIso_map_of_preservesHomology f
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj (Prod.sectR ⦋q⦌ ℕᵒᵖ))
  have := module_exact_countable_products (A := A)
  exact limit_quasiIso (V := ModuleCat.{u+1} A) g (fun i ↦ hK i ⦋q⦌) (fun i ↦ hL i ⦋q⦌)

end
end
/-- The forgetful functor preserves the resolution comparison on a bounded-below
complex of quasi-coherent coefficients by the acyclicity of its terms. -/
private theorem underlying_quasiIso [Algebra.FiniteType A S.R]
    {G I : CochainComplex (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) ℕ}
    (ι : G ⟶ I) [QuasiIso ι]
    (hqc : ∀ k, ∃ M : AffineCris.Coeff S, AffineCris.qcohaffine M ∧ Nonempty (G.X k ≅ M.sheaf))
    (hI : ∀ k, Injective (I.X k)) :
    QuasiIso (((sheafToPresheaf _ _).mapHomologicalComplex upN).map ι) := by
  let Q := sheafToPresheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)
  have : AB5 (ModuleCat.{u+1} A) := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} (ModuleCat.{u+1} A) := {}
  have : IsGrothendieckAbelian.{u+1} (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) := {}
  apply Functor.RightAcyclicCriterion.map_quasiIso_nat Q Q.rightAcyclic
  · exact fun X ↦ ⟨Injective.under X, Q.rightAcyclic_of_injective _, Injective.ι X, inferInstance⟩
  · intro L hL
    exact (Q.rightAcyclic_and_shortExact_map_of_shortExact L hL).2.1
  · intro k
    obtain ⟨M, hM, ⟨e⟩⟩ := hqc k
    apply (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat Q _).2
    intro n hn
    let J := injectiveResolution M.sheaf
    let f := (Q.mapHomologicalComplex upN).map J.ι
    have : QuasiIso f := AffineCris.RpiO M hM J
    apply IsZero.of_iso _ ((Q.rightDerived n).mapIso e)
    apply (J.isoRightDerivedObj Q n).isZero_iff.2
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    apply (exactAt_iff_of_quasiIsoAt f n).1
    exact HomologicalComplex.ExactAt.of_isZero
      (Q.map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 M.sheaf n (Nat.ne_of_gt hn)))
  · exact fun k ↦ Q.rightAcyclic_of_injective _
section

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V] [HasLimitsOfShape ℕᵒᵖ V]

/-- Quasi-isomorphic augmented columns give the section-edge comparison
after first-quadrant totalization. -/
private theorem augmented_columns {G : CochainComplex V ℕ} {K : CochainComplex (Idx ⥤ V) ℕ}
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K)
    (a : ∀ p, (CochainComplex.single₀ V).obj (G.X p) ⟶ (cechAlexander V).obj (K.X p))
    (ha : ∀ p, (a p).f 0 = limit.lift ((Functor.curry.obj (K.X p)).obj ⦋0⦌)
      ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (r.f p)⟩)
    (hq : ∀ p, QuasiIso (a p)) : QuasiIso (sectionEdge G K r) := by
  let B : HomologicalComplex₂ V upN upN := ((cechAlexander V).mapHomologicalComplex upN).obj K
  let R : HomologicalComplex₂ V upN upN := ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G
  let f : R ⟶ B :=
    { f := a
      comm' := fun p q _ ↦ by
        apply HomologicalComplex.from_single_hom_ext
        change (a p).f 0 ≫ lim.map _ = ((CochainComplex.single₀ V).map _).f 0 ≫ (a q).f 0
        rw [CochainComplex.single₀_map_f_zero, ha, ha]
        apply limit.hom_ext
        intro n
        erw [Category.assoc, limit.map_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
        exact NatTrans.congr_app (r.comm p q) (⦋0⦌, n) }
  have hf : QuasiIso (total.map f upN) := total_quasiIso_of_columns f hq
  have hi : IsIso (rowInclusion G) := rowInclusion_iso G
  have he : sectionEdge G K r = rowInclusion G ≫ total.map f upN := by
    apply HomologicalComplex.hom_ext
    intro p
    rw [show (sectionEdge G K r).f p = _ from (exists_sectionEdge G K r).choose_spec p]
    change _ = R.ιTotal upN p 0 p _ ≫ (total.map f upN).f p
    rw [ιTotal_map]
    exact congrArg (· ≫ _) (ha p).symm
  rw [he]
  exact quasiIso_comp (rowInclusion G) (total.map f upN)

end

private theorem precision_reindex (D : SimplexCategory ⥤ SimplexCategory)
    (L : Idx ⥤ ModuleCat.{u+1} A) (q : SimplexCategory) :
    (towerAt q).obj (D.prod (𝟭 ℕᵒᵖ) ⋙ L) = (towerAt (D.obj q)).obj L := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  change L.map _ = 𝟙 _ ≫ L.map _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact congrArg L.map (Prod.hom_ext (D.map_id q) rfl)

/-- Evaluate the resolution, take the precision limits and totalize the
resulting first-quadrant comparison. -/
private theorem total_evaluation [Algebra.FiniteType A S.R] (T : CrystalPresentation S)
    {G I : CochainComplex (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) ℕ}
    (hqc : ∀ k, ∃ M : Coeff S, qcohaffine M ∧ Nonempty (G.X k ≅ M.sheaf))
    (ι : G ⟶ I) [QuasiIso ι] (hI : ∀ k, Injective (I.X k))
    (hlim : ∀ k, VanishingLimOne ((evaluate (nerve S T.π T.surjective)).obj (G.X k)))
    (D : SimplexCategory ⥤ SimplexCategory) :
    let N := D.prod (𝟭 ℕᵒᵖ) ⋙ nerve S T.π T.surjective
    QuasiIso ((totalAlexander _).map (((evaluate N).mapHomologicalComplex upN).map ι)) := by
  intro N
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj N
  have := underlying_quasiIso ι hqc hI
  have : QuasiIso (((evaluate N).mapHomologicalComplex upN).map ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (((sheafToPresheaf _ _).mapHomologicalComplex upN).map ι) W
  apply total_comparison
  · intro k q
    let L := (evaluate (nerve S T.π T.surjective)).obj (G.X k)
    change Epi (((towerAt q).obj (D.prod (𝟭 ℕᵒᵖ) ⋙ L)).towerDifference)
    rw [precision_reindex]
    exact difference_epi_of_surjective _ (hlim k (D.obj q))
  · intro k q
    let L := (evaluate (nerve S T.π T.surjective)).obj (I.X k)
    change Epi (((towerAt q).obj (D.prod (𝟭 ℕᵒᵖ) ⋙ L)).towerDifference)
    rw [precision_reindex]
    exact difference_of_sheaf_injective T.π T.surjective (I.X k) (D.obj q)

private theorem unrestricted_edge [Algebra.FiniteType A S.R] (T : CrystalPresentation S)
    (I : CochainComplex (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) ℕ)
    (hI : ∀ k, Injective (I.X k)) :
    let N := nerve S T.π T.surjective
    let E := (evaluate N).mapHomologicalComplex upN
    let C := ((sheafToPresheaf _ _ ⋙ lim).mapHomologicalComplex upN).obj I
    ∃ r : ((Functor.const Idx).mapHomologicalComplex upN).obj C ⟶ E.obj I,
      (∀ k i, (r.f k).app i = limit.π (I.X k).obj (N.obj i)) ∧
      QuasiIso (sectionEdge C _ r) := by
  intro N E C
  let Q := sheafToPresheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)
  let coneMap (k : ℕ) : (Functor.const Idx).obj (C.X k) ⟶ (E.obj I).X k :=
    { app := fun i ↦ limit.π (I.X k).obj (N.obj i)
      naturality := fun {i j} f ↦ (Category.id_comp _).trans (limit.w _ (N.map f)).symm }
  let r : ((Functor.const Idx).mapHomologicalComplex upN).obj C ⟶ E.obj I :=
    CochainComplex.ofHom coneMap fun k ↦
    NatTrans.ext (funext fun i ↦ limit.map_π (Q.map (I.d k (k+1))) (N.obj i))
  refine ⟨r, fun _ _ ↦ rfl, augmented_columns r (fun k ↦ columnAugmentation N (I.X k).obj) ?_ ?_⟩
  · intro p
    rw [column_zero]
    rfl
  · let H : PresentationTuples N := {
      Lift := fun X ↦ LiftSet S T.π X.unop
      point X := (liftSet_nonempty S T.π T.surjective X.unop).some
      tuple := liftTuple S T.π T.surjective
      injective := fun h ↦ liftTuple_injective S T.π T.surjective _ h
      map {_ _} a {_} f k := liftTuple_map S T.π T.surjective a f k
      bound X := (liftTuple_eventually_surjective S T.π T.surjective X.unop).choose
      surjective X q := (liftTuple_eventually_surjective S T.π T.surjective X.unop).choose_spec q _ le_rfl }
    have : Q.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
    intro k
    have : Injective (I.X k).obj := Q.injective_obj_of_injective (hI k)
    exact column_of_injective H _

private theorem appendLast_δ {n : ℕ} (i : Fin (n+2)) :
    appendLast.map (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
  ext k : 3
  induction k using Fin.lastCases with
  | last =>
    change Fin.lastCases _ _ (Fin.last _) = i.castSucc.succAbove (Fin.last (n+1))
    rw [Fin.lastCases_last]
    rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]
    rfl
  | cast k =>
    change Fin.lastCases _ _ k.castSucc = i.castSucc.succAbove k.castSucc
    erw [Fin.lastCases_castSucc]
    exact (Fin.castSucc_succAbove_castSucc (i := i) (j := k)).symm

private def finalVertex : (Functor.const SimplexCategory).obj ⦋0⦌ ⟶ appendLast where
  app q := SimplexCategory.const ⦋0⦌ (appendLast.obj q) (Fin.last _)
  naturality {a b} f := by
    ext i : 3
    change Fin.last (b.len+1) = Fin.lastCases (Fin.last (b.len+1)) (fun k ↦ (f.toOrderHom k).castSucc) (Fin.last (a.len+1))
    simp only [Fin.lastCases_last]

section
variable {R : Type*} [Ring R] (X : CosimplicialObject (ModuleCat.{u} R))
private def shiftedComplex : CochainComplex (ModuleCat.{u} R) ℕ := (alternatingCofaceMapComplex (ModuleCat.{u} R)).obj (appendLast ⋙ X)
local notation "δ" => SimplexCategory.δ
local notation "σ" => SimplexCategory.σ

private theorem shifted_d (n : ℕ) :
    (shiftedComplex X).d n (n+1) = ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • X.map (δ i.castSucc) := by
  rw [show (shiftedComplex X).d n (n+1) = _ from CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD _) n]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun g ↦ (-1 : ℤ) ^ (i : ℕ) • X.map g) (appendLast_δ i)

private def shiftAug : (CochainComplex.single₀ _).obj (X.obj ⦋0⦌) ⟶ shiftedComplex X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨X.map (δ (0 : Fin 2)), by
    rw [shifted_d, Fin.sum_univ_two]
    change X.map (δ (0 : Fin 2)) ≫ ((_ : X.obj ⦋1⦌ ⟶ X.obj ⦋2⦌) + _) = 0
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
    have h : δ (0 : Fin 2) ≫ δ (0 : Fin 2).castSucc =
        δ (0 : Fin 2) ≫ δ (1 : Fin 2).castSucc := rfl
    erw [comp_add, comp_neg, ← X.map_comp, ← X.map_comp, h, add_neg_cancel]⟩

/-- The last codegeneracy cancels the last coface. The other summands commute past it. -/
private theorem last_codegeneracy (n : ℕ) :
    (shiftedComplex X).d (n+1) (n+2) ≫ X.map (σ (Fin.last (n+2))) =
      X.map (σ (Fin.last (n+1))) ≫ (shiftedComplex X).d n (n+1) +
      (-1 : ℤ)^(n+2) • 𝟙 _ := by
  erw [shifted_d, shifted_d, Fin.sum_univ_castSucc, add_comp, zsmul_comp, ← X.map_comp,
    SimplexCategory.δ_comp_σ_self, X.map_id, Fin.val_last, sum_comp, comp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  erw [zsmul_comp, comp_zsmul, ← X.map_comp, ← X.map_comp, Fin.val_castSucc]
  exact congrArg (fun t ↦ (-1 : ℤ) ^ (i : ℕ) • X.map t)
    (SimplexCategory.δ_comp_σ_of_le (j := Fin.last (n+1)) (i := i.castSucc)
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)))

private theorem shiftAug_quasiIso : QuasiIso (shiftAug X) := by
  let φ := shiftAug X
  have hφ : φ.f 0 = X.map (δ (0 : Fin 2)) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  constructor
  intro k
  cases k with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _
      (HomologicalComplex.single_obj_d upN 0 _ 0 0)
      (HomologicalComplex.single_obj_d upN 0 _ 0 1) ((shiftedComplex X).shape _ _ (by decide))]
    have hr : X.map (δ (0 : Fin 2)) ≫ X.map (σ 0) = 𝟙 _ := by
      erw [← X.map_comp, ← X.map_id]
      rfl
    constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      change X.obj ⦋1⦌ at x
      change (shiftedComplex X).d 0 1 x = 0 at hx
      refine ⟨X.map (σ 0) x, ?_⟩
      change φ.f 0 _ = _
      rw [hφ]
      have hzero : (shiftedComplex X).d 0 1 ≫ X.map (σ (Fin.last 1)) =
          X.map (σ 0) ≫ X.map (δ (0 : Fin 2)) - 𝟙 _ := by
        rw [shifted_d, Fin.sum_univ_two]
        change ((_ : X.obj ⦋1⦌ ⟶ X.obj ⦋2⦌) + _) ≫ X.map (σ (Fin.last 1)) = _
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
        have h₁ : δ (0 : Fin 2).castSucc ≫ σ (Fin.last 1) = σ 0 ≫ δ (0 : Fin 2) := by ext j : 3; fin_cases j <;> rfl
        have h₂ : δ (1 : Fin 2).castSucc ≫ σ (Fin.last 1) = 𝟙 _ := SimplexCategory.δ_comp_σ_self
        erw [add_comp, neg_comp, ← X.map_comp, ← X.map_comp, h₁, h₂, X.map_id, sub_eq_add_neg, X.map_comp]
        rfl
      have eqn := ConcreteCategory.congr_hom hzero x
      change X.map (σ (Fin.last 1)) ((shiftedComplex X).d 0 1 x) =
        X.map (δ (0 : Fin 2)) (X.map (σ 0) x) - x at eqn
      exact sub_eq_zero.mp (eqn.symm.trans ((congrArg (X.map (σ (Fin.last 1))) hx).trans (map_zero _)))
    · change Mono (φ.f 0)
      rw [hφ]
      exact (ModuleCat.mono_iff_injective _).2
        (Function.LeftInverse.injective (fun x ↦ ConcreteCategory.congr_hom hr x))
  | succ n =>
    apply (quasiIsoAt_iff_exactAt φ (n+1) (CochainComplex.exactAt_succ_single_obj _ _)).2
    apply (HomologicalComplex.exactAt_iff' (shiftedComplex X) n (n+1) (n+2) (by simp) (by simp [CochainComplex.next])).2
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change X.obj ⦋n+2⦌ at x
    change (shiftedComplex X).d (n+1) (n+2) x = 0 at hx
    let s : ℤ := (-1)^(n+2)
    let y := X.map (σ (Fin.last (n+1))) x
    have he := ConcreteCategory.congr_hom (last_codegeneracy X n) x
    change X.map (σ (Fin.last (n+2))) ((shiftedComplex X).d (n+1) (n+2) x) = (show X.obj ⦋n+2⦌ from (shiftedComplex X).d n (n+1) y) + s • x at he
    have h₀ : (show X.obj ⦋n+2⦌ from (shiftedComplex X).d n (n+1) y) = -(s • x) :=
      eq_neg_of_add_eq_zero_left (he.symm.trans ((congrArg (X.map (σ (Fin.last (n+2)))) hx).trans (map_zero _)))
    refine ⟨-(s • y), ?_⟩
    change (shiftedComplex X).d n (n+1) (-(s • y)) = x
    erw [map_neg, map_zsmul]
    change -(s • (show X.obj ⦋n+2⦌ from (shiftedComplex X).d n (n+1) y)) = x
    rw [h₀, smul_neg, neg_neg, smul_smul]
    rw [show s * s = 1 by dsimp only [s]; rw [← mul_pow, neg_one_mul, neg_neg, one_pow], one_smul]

/-- The augmentation of a constant cosimplicial module is a quasi-isomorphism. -/
theorem constant_row (M : ModuleCat.{u} R) :
    ∃ f : (CochainComplex.single₀ _).obj M ⟶
      (alternatingCofaceMapComplex _).obj ((Functor.const SimplexCategory).obj M),
      QuasiIso f ∧ f.f 0 = 𝟙 M :=
  ⟨shiftAug ((Functor.const SimplexCategory).obj M),
    shiftAug_quasiIso _, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩

end

section
open Masullo.AffineCris

private def includeFinal : CategoryTheory.Prod.snd SimplexCategory ℕᵒᵖ ⋙ Prod.sectR ⦋0⦌ ℕᵒᵖ ⟶
    appendLast.prod (𝟭 ℕᵒᵖ) where
  app i := Prod.mkHom (finalVertex.app i.1) (𝟙 i.2)
  naturality {_ _} g := Prod.hom_ext (finalVertex.naturality g.1)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {R : Type*} [Ring R]

private def sliceCone (L : Idx ⥤ ModuleCat.{u} R) :
    Cone (appendLast.prod (𝟭 ℕᵒᵖ) ⋙ L) where
  pt := limit (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ L)
  π := Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) (limit.cone (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ L)).π ≫
    Functor.whiskerRight includeFinal L

private def slicePrecisionIso (L : Idx ⥤ ModuleCat.{u} R) :
    (Functor.curry.obj (appendLast.prod (𝟭 ℕᵒᵖ) ⋙ L)) ⋙ lim ≅
      appendLast ⋙ (Functor.curry.obj L) ⋙ lim :=
  (Functor.whiskeringRight _ _ _).obj lim |>.mapIso
    (Functor.curryObjProdComp appendLast (𝟭 ℕᵒᵖ) L)

private def sliceColumn (L : Idx ⥤ ModuleCat.{u} R) :
    (CochainComplex.single₀ _).obj (sliceCone L).pt ⟶
      (cechAlexander _).obj (appendLast.prod (𝟭 ℕᵒᵖ) ⋙ L) :=
  shiftAug (Functor.curry.obj L ⋙ lim) ≫
    (alternatingCofaceMapComplex _).map (slicePrecisionIso L).inv

private theorem sliceColumn_qi (L : Idx ⥤ ModuleCat.{u} R) : QuasiIso (sliceColumn L) := by
  have := shiftAug_quasiIso (Functor.curry.obj L ⋙ lim)
  let e := (alternatingCofaceMapComplex (ModuleCat.{u} R)).mapIso (slicePrecisionIso L)
  have he : QuasiIso e.inv := quasiIso_of_isIso e.inv
  exact quasiIso_comp (shiftAug (Functor.curry.obj L ⋙ lim)) e.inv (hφ' := he)

private theorem sliceColumn_zero (L : Idx ⥤ ModuleCat.{u} R) :
    (sliceColumn L).f 0 = limit.lift _ ⟨(sliceCone L).pt,
      Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (sliceCone L).π⟩ := by
  apply limit.hom_ext
  intro n
  let X := Functor.curry.obj L ⋙ lim
  have h : (shiftAug X).f 0 = X.map (SimplexCategory.δ (0 : Fin 2)) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  erw [limit.lift_π]
  let e := Functor.curryObjProdComp appendLast (𝟭 ℕᵒᵖ) L
  change ((shiftAug X).f 0 ≫ lim.map (e.inv.app ⦋0⦌)) ≫ _ = _
  erw [h, Category.assoc, limit.map_π]
  change (lim.map ((Functor.curry.obj L).map (SimplexCategory.δ (0 : Fin 2))) ≫
    limit.π _ n ≫ 𝟙 _) = limit.π _ n ≫ L.map _
  rw [Category.comp_id, limit.map_π]
  congr 2
  apply congrArg L.map
  refine Prod.hom_ext ?_ ?_
  · ext i : 3
    fin_cases i
    rfl
  · rfl

end

private theorem sliced_edge [Algebra.FiniteType A S.R] (T : CrystalPresentation S)
    (I : CochainComplex (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) ℕ) :
    let N := nerve S T.π T.surjective
    let V := evaluate (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ N)
    let E := (evaluate (appendLast.prod (𝟭 ℕᵒᵖ) ⋙ N)).mapHomologicalComplex upN
    let C := ((V ⋙ lim).mapHomologicalComplex upN).obj I
    ∃ r : ((Functor.const Idx).mapHomologicalComplex upN).obj C ⟶ E.obj I,
      (∀ k (i : Idx), (r.f k).app i = limit.π (V.obj (I.X k)) i.2 ≫
        (I.X k).obj.map (N.map (Prod.mkHom
          (SimplexCategory.const ⦋0⦌ (appendLast.obj i.1) (Fin.last _)) (𝟙 i.2)))) ∧
      QuasiIso (sectionEdge C _ r) := by
  intro N V E C
  let L (k : ℕ) := N ⋙ (I.X k).obj
  let r : ((Functor.const Idx).mapHomologicalComplex upN).obj C ⟶ E.obj I :=
    CochainComplex.ofHom (fun k ↦ (sliceCone (L k)).π) fun k ↦ by
      apply NatTrans.ext
      funext i
      change lim.map (V.map (I.d k (k+1))) ≫ limit.π _ i.2 ≫ (I.X (k+1)).obj.map _ =
        (limit.π _ i.2 ≫ (I.X k).obj.map _) ≫ _
      erw [limit.map_π_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((I.d k (k+1)).hom.naturality _).symm
  exact ⟨r, fun _ _ ↦ rfl, augmented_columns r (fun p ↦ sliceColumn (L p))
    (fun p ↦ sliceColumn_zero (L p)) (fun p ↦ sliceColumn_qi (L p))⟩

end CechComparison

/-- Paper: GB Lemma 6.3.2(i), p. 39. For a bounded-below complex (shifted
to start at zero), its Čech total complex and derived sections map into the
same totalized resolution. The edge is fixed by its restrictions to the
finite envelopes. Each coefficient tower in each Čech degree has zero lim¹. -/
theorem cechind [Algebra.FiniteType A S.R] (T : CrystalPresentation S)
    (G I : CochainComplex (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) ℕ)
    (hqc : ∀ k, ∃ M : AffineCris.Coeff S, AffineCris.qcohaffine M ∧ Nonempty (G.X k ≅ M.sheaf))
    (ι : G ⟶ I) (hι : QuasiIso ι) (hI : ∀ k, Injective (I.X k))
    (hlim : ∀ k, AffineCris.VanishingLimOne
      ((AffineCris.evaluate (AffineCris.nerve S T.π T.surjective)).obj (G.X k))) :
    let N := AffineCris.nerve S T.π T.surjective
    let E := (AffineCris.evaluate N).mapHomologicalComplex upN
    let C := ((sheafToPresheaf _ _ ⋙ lim).mapHomologicalComplex upN).obj I
    QuasiIso ((AffineCris.totalAlexander _).map (E.map ι)) ∧
      ∃ r : ((Functor.const Idx).mapHomologicalComplex upN).obj C ⟶ E.obj I,
        (∀ k i, (r.f k).app i = limit.π (I.X k).obj (N.obj i)) ∧
        QuasiIso (AffineCris.sectionEdge C _ r) := by
  exact ⟨CechComparison.total_evaluation T hqc ι hI hlim (𝟭 _), CechComparison.unrestricted_edge T I hI⟩

/-- Paper: GB Lemma 6.3.2(ii), p. 39. In the slice over the filtered union
of representable finite envelopes, sections on the injective resolution are
the limit of its degree-zero-nerve evaluations. Projection to the final
factor supplies the augmentation of the shifted nerve at each precision. -/
theorem cechind_slice [Algebra.FiniteType A S.R] (T : CrystalPresentation S)
    (G I : CochainComplex (Sheaf (AffineCris.zariski S) (ModuleCat.{u+1} A)) ℕ)
    (hqc : ∀ k, ∃ M : AffineCris.Coeff S, AffineCris.qcohaffine M ∧ Nonempty (G.X k ≅ M.sheaf))
    (ι : G ⟶ I) (hι : QuasiIso ι) (hI : ∀ k, Injective (I.X k))
    (hlim : ∀ k, AffineCris.VanishingLimOne
      ((AffineCris.evaluate (AffineCris.nerve S T.π T.surjective)).obj (G.X k))) :
    let N := AffineCris.nerve S T.π T.surjective
    let V := AffineCris.evaluate (Prod.sectR ⦋0⦌ ℕᵒᵖ ⋙ N)
    let E := (AffineCris.evaluate (appendLast.prod (𝟭 ℕᵒᵖ) ⋙ N)).mapHomologicalComplex upN
    let C := ((V ⋙ lim).mapHomologicalComplex upN).obj I
    QuasiIso ((AffineCris.totalAlexander _).map (E.map ι)) ∧
      ∃ r : ((Functor.const Idx).mapHomologicalComplex upN).obj C ⟶ E.obj I,
        (∀ k (i : Idx), (r.f k).app i = limit.π (V.obj (I.X k)) i.2 ≫
          (I.X k).obj.map (N.map (Prod.mkHom
            (SimplexCategory.const ⦋0⦌ (appendLast.obj i.1) (Fin.last _)) (𝟙 i.2)))) ∧
        QuasiIso (AffineCris.sectionEdge C _ r) := by
  exact ⟨CechComparison.total_evaluation T hqc ι hI hlim appendLast, CechComparison.sliced_edge T I⟩

end AffineProof

/-- Paper: GB Remark 6.3.6, p. 43. The p-adic tower of a complex has the
ordinary quotients by p^(r+1). Its maps are induced by the same quotient
maps out of the original complex. -/
structure AdicFormTower {C : Type*} [Category* C] [Abelian C] (p : ℕ) (K : CochainComplex C ℕ) where
  levels : ℕᵒᵖ ⥤ CochainComplex C ℕ
  reduce : (Functor.const _).obj K ⟶ levels
  quotient (r : ℕ) : ∃ e : cokernel (p^(r+1) • 𝟙 K) ≅ levels.obj (op r),
    cokernel.π _ ≫ e.hom = reduce.app (op r)

/-- The cokernels of scalar powers form the adic tower of the given complex. -/
theorem adicFormTower_exists {C : Type*} [Category* C] [Abelian C] (p : ℕ) (K : CochainComplex C ℕ) :
    Nonempty (AdicFormTower p K) := by
  let power (r : ℕᵒᵖ) : K ⟶ K := p^(r.unop+1) • 𝟙 K
  let proj (r : ℕᵒᵖ) := cokernel.π (power r)
  have kill {r s : ℕᵒᵖ} (f : r ⟶ s) : power r ≫ proj s = 0 := by
    obtain ⟨d, hd⟩ := pow_dvd_pow p (Nat.succ_le_succ (leOfHom f.unop))
    have h : power r = d • power s := by
      dsimp only [power]
      rw [hd, mul_comm (p ^ (s.unop + 1)) d, mul_smul]
    rw [h, Preadditive.nsmul_comp, cokernel.condition, nsmul_zero]
  let reduce {r s : ℕᵒᵖ} (f : r ⟶ s) := cokernel.desc (power r) (proj s) (kill f)
  have fac {r s : ℕᵒᵖ} (f : r ⟶ s) : proj r ≫ reduce f = proj s :=
    cokernel.π_desc _ _ _
  let levels : ℕᵒᵖ ⥤ CochainComplex C ℕ :=
    { obj := fun r ↦ cokernel (power r)
      map := reduce
      map_id := fun r ↦ (cancel_epi (proj r)).mp (by rw [fac (𝟙 r), Category.comp_id])
      map_comp := fun {r s t} f g ↦ (cancel_epi (proj r)).mp (by
        rw [fac (f ≫ g), ← Category.assoc, fac f, fac g]) }
  refine ⟨⟨levels, ⟨proj, fun {_ _} f ↦ ?_⟩, fun r ↦ ⟨Iso.refl _, Category.comp_id _⟩⟩⟩
  exact (Category.id_comp _).trans (fac f).symm

section Scalars

open TopologicalSpace
local notation "JX" => Opens.grothendieckTopology H.X.carrier
attribute [local instance] ModuleCat.hasLimitsOfShape

/-- Applying an additive functor to sheaf values preserves zero morphisms. -/
theorem sheafCompose_preservesZero {C V W : Type*} [Category* C] [Category* V] [Category* W]
    [Preadditive V] [Preadditive W] (J : GrothendieckTopology C) (F : V ⥤ W) [F.Additive]
    [J.HasSheafCompose F] : (sheafCompose J F).PreservesZeroMorphisms := by
  constructor
  intro P Q
  ext U
  exact F.map_zero (P.obj.obj U) (Q.obj.obj U)

attribute [local instance] sheafCompose_preservesZero

/-- Paper: GB Remark 6.2.2, p. 32. For an affine base, the coefficient sheaf
and its tensor tower carry the action of the base ring. The identifications
with the abelian sheaves and the scalar formulas fix both module structures. -/
structure LinearRealization.Data (H : Situation.{u}) where
  sheaf : Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))
  levels : ℕᵒᵖ ⥤ CochainComplex (Sheaf (Opens.grothendieckTopology H.X.carrier) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ

/-- Paper: GB Remark 6.2.2, p. 32. The underlying abelian complex functors
convert the two scalar descriptions to the same universe. -/
@[expose] def forgetLinearComplex (H : Situation.{u}) :=
  (sheafCompose (Opens.grothendieckTopology H.X.carrier) (forget₂ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) AddCommGrpCat)).mapHomologicalComplex upN

/-- Universe lift of the coefficient complex as abelian sheaves on X. -/
@[expose] def liftAbelianComplex (H : Situation.{u}) :=
  (sheafCompose (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.uliftFunctor.{u+1,u}).mapHomologicalComplex upN

/-- Paper: GB Remark 6.2.2, p. 32. The underlying coefficient identifications
respect restriction, base scalars on crystal sections, and scalars on finite-level forms. -/
structure LinearRealization.Laws {E : Embedding H} (D : TensorTower E) (F : Crystal H)
    (data : LinearRealization.Data H) : Prop where
  coefficient : ∃ value : ∀ T, data.sheaf.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T),
    (∀ T T' (f : T ⟶ T') m, value T (data.sheaf.obj.map f.op m) = ((coefficients H).obj F).map f.op (value T' m)) ∧
    ∀ T (a : Γ(H.S.scheme, ⊤)) m, value T (a • m) = (show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • value T m
  tensor : ∃ identify : data.levels ⋙ forgetLinearComplex H ≅ D.diagram.obj F ⋙ liftAbelianComplex H,
    ∀ (c : EmbeddedChart E) (r k : ℕ) (a : Γ(H.S.scheme, ⊤))
      (m : ((coefficients H).obj F).obj (op (c.level r))) (z : Fin k → (c.P.fiber r).B),
    let readForm := fun m' ↦ (((identify.inv.app (op r)).f k).hom.app (op c.U.1))
      (ULift.up ((D.chartIso F c r).inv.f k (localForm F c r k m' z)))
    let b : (rings H).obj (op (c.level r)) := algebraMap c.A (c.P.fiber r).B
      (H.S.scheme.presheaf.map (homOfLE le_top).op a)
    readForm (b • m) = a • (show ((data.levels.obj (op r)).X k).obj.obj (op c.U.1) from readForm m)

/-- Paper: GB Remark 6.2.2, p. 32. An A-linear realization of both the crystalline coefficients and the de Rham tower. -/
structure LinearRealization {E : Embedding H} (D : TensorTower E) (F : Crystal H) extends LinearRealization.Data H where
  laws : LinearRealization.Laws D F toData

/-- Paper: GB Corollary 6.2.4, p. 32. Over an affine base the ordinary
twisted de Rham complex is linear over the base ring. Its action on chart
forms is the scalar action on their coefficients. -/
@[expose] def IsLinearDeRham {M : H.X.Modules} {conn : ZariskiConnection M} (K : TwistedDeRham conn)
    (C : CochainComplex (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ) : Prop :=
  ∃ e : (forgetLinearComplex H).obj C ≅ (liftAbelianComplex H).obj K.complex,
    ∀ (c : Chart H) (k : ℕ) (a : Γ(H.S.scheme, ⊤)) (m : c.sections M) (t : Fin k → c.base.R),
    let readForm := fun m' ↦ (e.inv.f k).hom.app (op c.U.1)
      (ULift.up ((K.sections c k).symm (c.monomial M m' t)))
    let b := algebraMap c.A c.base.R (H.S.scheme.presheaf.map (homOfLE le_top).op a)
    readForm (b • m) = a • (show (C.X k).obj.obj (op c.U.1) from readForm m)

section

universe v

variable {R : Type*} [Ring R] {X : TopCat.{u}} {ι : Type*} {B : ι → Opens X}

/-- Extend multiplication by a scalar from a basis of opens to all sections. -/
private def extendScalar (hB : Opens.IsBasis (Set.range B))
    (P : TopCat.Sheaf AddCommGrpCat.{v} X)
    (acts : ∀ i, Module R (P.obj.obj (op (B i))))
    (comm : ∀ {i j} (h : B i ≤ B j) (a : R) (m : P.obj.obj (op (B j))),
      P.obj.map (homOfLE h).op ((acts j).smul a m) =
        (acts i).smul a (P.obj.map (homOfLE h).op m)) (a : R) : P.obj ⟶ P.obj :=
  TopCat.Sheaf.restrictHomEquivHom P.obj P hB {
    app i := AddCommGrpCat.ofHom (@Module.toAddMonoidEnd R (P.obj.obj (op (B i.unop))) _ _
      (acts i.unop) a)
    naturality i j f := by
      ext m
      exact (comm (leOfHom ((inducedFunctor B).map f.unop)) a m).symm }

private theorem extendScalar_app (hB : Opens.IsBasis (Set.range B))
    (P : TopCat.Sheaf AddCommGrpCat.{v} X)
    (acts : ∀ i, Module R (P.obj.obj (op (B i))))
    (comm : ∀ {i j} (h : B i ≤ B j) (a : R) (m : P.obj.obj (op (B j))),
      P.obj.map (homOfLE h).op ((acts j).smul a m) =
        (acts i).smul a (P.obj.map (homOfLE h).op m))
    (a : R) (i : ι) (m : P.obj.obj (op (B i))) :
    (extendScalar hB P acts comm a).app (op (B i)) m = (acts i).smul a m := by
  unfold extendScalar
  rw [TopCat.Sheaf.extend_hom_app]
  rfl

private def extendAction (hB : Opens.IsBasis (Set.range B))
    (P : TopCat.Sheaf AddCommGrpCat.{v} X)
    (acts : ∀ i, Module R (P.obj.obj (op (B i))))
    (comm : ∀ {i j} (h : B i ≤ B j) (a : R) (m : P.obj.obj (op (B j))),
      P.obj.map (homOfLE h).op ((acts j).smul a m) =
        (acts i).smul a (P.obj.map (homOfLE h).op m)) : R →+* CategoryTheory.End P.obj where
  toFun a := .of (extendScalar hB P acts comm a)
  map_zero' := by
    apply CategoryTheory.End.homEquiv.injective
    apply TopCat.Sheaf.hom_ext P.obj P hB
    intro i
    ext m
    change (extendScalar hB P acts comm 0).app _ m = 0
    rw [extendScalar_app]
    let := acts i
    exact zero_smul R m
  map_one' := by
    apply CategoryTheory.End.homEquiv.injective
    apply TopCat.Sheaf.hom_ext P.obj P hB
    intro i
    ext m
    change (extendScalar hB P acts comm 1).app _ m = m
    rw [extendScalar_app]
    let := acts i
    exact one_smul R m
  map_add' a b := by
    apply CategoryTheory.End.homEquiv.injective
    apply TopCat.Sheaf.hom_ext P.obj P hB
    intro i
    ext m
    change (extendScalar hB P acts comm (a+b)).app _ m =
      (extendScalar hB P acts comm a).app _ m + (extendScalar hB P acts comm b).app _ m
    rw [extendScalar_app, extendScalar_app, extendScalar_app]
    let := acts i
    exact add_smul a b m
  map_mul' a b := by
    apply CategoryTheory.End.homEquiv.injective
    apply TopCat.Sheaf.hom_ext P.obj P hB
    intro i
    ext m
    change (extendScalar hB P acts comm (a*b)).app _ m =
      (extendScalar hB P acts comm a).app _ ((extendScalar hB P acts comm b).app _ m)
    rw [extendScalar_app, extendScalar_app, extendScalar_app]
    let := acts i
    exact mul_smul a b m

end

section

universe v

variable {R : Type*} [Ring R] {Q : Type*} [Category* Q] {J : GrothendieckTopology Q}

@[instance_reducible] private def sectionModule (P : Qᵒᵖ ⥤ AddCommGrpCat.{v})
    (a : R →+* CategoryTheory.End P) (U : Qᵒᵖ) : Module R (P.obj U) :=
  letI : SMul R (P.obj U) := ⟨fun r m ↦ (a r).asHom.app U m⟩
  Module.ofMinimalAxioms
    (fun r x y ↦ map_add ((a r).asHom.app U).hom x y)
    (fun r s m ↦ congrArg (fun e : CategoryTheory.End P ↦ e.asHom.app U m) (a.map_add r s))
    (fun r s m ↦ congrArg (fun e : CategoryTheory.End P ↦ e.asHom.app U m) (a.map_mul r s))
    (fun m ↦ congrArg (fun e : CategoryTheory.End P ↦ e.asHom.app U m) a.map_one)

private def moduleSections (P : Qᵒᵖ ⥤ AddCommGrpCat.{v})
    (a : R →+* CategoryTheory.End P) (U : Qᵒᵖ) : ModuleCat.{v} R :=
  letI := sectionModule P a U
  ModuleCat.of R (P.obj U)

private def linearMapOfComm {P P' : Qᵒᵖ ⥤ AddCommGrpCat.{v}}
    (a : R →+* CategoryTheory.End P) (a' : R →+* CategoryTheory.End P')
    (f : P ⟶ P') (h : ∀ r, (a r).asHom ≫ f = f ≫ (a' r).asHom)
    (U : Qᵒᵖ) : moduleSections P a U ⟶ moduleSections P' a' U :=
  ModuleCat.ofHom (X := moduleSections P a U) (Y := moduleSections P' a' U) {
    toFun := f.app U
    map_add' := map_add (f.app U).hom
    map_smul' := fun r m ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (h r) U) m }

private def linearPresheaf (P : Qᵒᵖ ⥤ AddCommGrpCat.{v})
    (a : R →+* CategoryTheory.End P) : Qᵒᵖ ⥤ ModuleCat.{v} R where
  obj := moduleSections P a
  map {U V} f := ModuleCat.ofHom (X := moduleSections P a U) (Y := moduleSections P a V) {
    toFun := P.map f
    map_add' := map_add (P.map f).hom
    map_smul' := fun r m ↦ ConcreteCategory.congr_hom ((a r).asHom.naturality f).symm m }
  map_id U := by
    ext m
    exact ConcreteCategory.congr_hom (P.map_id U) m
  map_comp f g := by
    ext m
    exact ConcreteCategory.congr_hom (P.map_comp f g) m

private theorem linearPresheaf_forget (P : Qᵒᵖ ⥤ AddCommGrpCat.{v})
    (a : R →+* CategoryTheory.End P) :
    linearPresheaf P a ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} = P := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun U ↦ Iso.refl _) (fun f ↦ ?_))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [Iso.refl_hom]
  rfl

private def linearSheaf
    (P : Sheaf J AddCommGrpCat.{v}) (a : R →+* CategoryTheory.End P.obj) :
    Sheaf J (ModuleCat.{v} R) where
  obj := linearPresheaf P.obj a
  property := by
    apply Presheaf.isSheaf_of_isSheaf_comp J (linearPresheaf P.obj a)
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
    rw [linearPresheaf_forget]
    exact P.property

end

section

private theorem tensor_generator_ext {B V W N I : Type*} [CommRing B]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] [AddCommGroup N]
    (e : I → W) (he : Submodule.span B (Set.range e) = ⊤)
    {f g : V ⊗[B] W →+ N} (h : ∀ m i, f (m ⊗ₜ[B] e i) = g (m ⊗ₜ[B] e i)) :
    f = g := by
  refine AddMonoidHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul m w =>
    have hw : w ∈ Submodule.span B (Set.range e) := he ▸ Submodule.mem_top
    revert m
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact fun m ↦ h m i
    | zero => intro m; rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add w w' _ _ hw hw' =>
      intro m
      rw [TensorProduct.tmul_add, map_add, map_add, hw m, hw' m]
    | smul a w _ hw =>
      intro m
      rw [← TensorProduct.smul_tmul a m w]
      exact hw (a • m)

private theorem ordinaryForms_ext (c : Chart H) (M : H.X.Modules) (k : ℕ) {N : Type*}
    [AddCommGroup N] {f g : c.forms M k →+ N}
    (h : ∀ m t, f (c.monomial M m t) = g (c.monomial M m t)) : f = g :=
  tensor_generator_ext _ (Crystalline.span_range_ιMulti_eq_top
    (KaehlerDifferential.D c.A c.base.R) (KaehlerDifferential.span_range_derivation c.A c.base.R) k) h

private def fullBaseChart [IsAffine H.S.scheme] (U : H.X.affineOpens) : Chart H :=
  ⟨⟨⊤, isAffineOpen_top H.S.scheme⟩, U, by rw [Opens.map_top]; exact le_top⟩

private def chartScalar (c : Chart H) :
    Γ(H.S.scheme, ⊤) →+* c.base.R :=
  (algebraMap c.A c.base.R).comp (H.S.scheme.presheaf.map (homOfLE le_top).op).hom

private theorem chartScalar_eq (c : Chart H) (a : Γ(H.S.scheme, ⊤)) :
    chartScalar c a = H.f.appLE ⊤ c.U.1 (by rw [Opens.map_top]; exact le_top) a := by
  exact ConcreteCategory.congr_hom (H.f.map_appLE c.over (homOfLE le_top).op) a

private theorem chartScalar_restrict {c d : Chart H} (h : c.U.1 ≤ d.U.1)
    (a : Γ(H.S.scheme, ⊤)) :
    H.X.presheaf.map (homOfLE h).op (chartScalar d a) = chartScalar c a := by
  rw [chartScalar_eq, chartScalar_eq]
  exact ConcreteCategory.congr_hom (H.f.appLE_map _ (homOfLE h).op) a

private theorem ordinaryForms_smul (c : Chart H) (M : H.X.Modules) (k : ℕ)
    (a : c.base.R) (m : c.sections M) (t : Fin k → c.base.R) :
    a • c.monomial M m t = c.monomial M (a • m) t :=
  (TensorProduct.smul_tmul' _ _ _).symm

private def ordinaryScale {M : H.X.Modules} {conn : ZariskiConnection M} (K : TwistedDeRham conn)
    (c : Chart H) (k : ℕ) (a : Γ(H.S.scheme, ⊤)) :
    (K.complex.X k).obj.obj (op c.U.1) →+ (K.complex.X k).obj.obj (op c.U.1) :=
  (K.sections c k).symm.toAddMonoidHom.comp
    ((DistribSMul.toAddMonoidHom (c.forms M k) (chartScalar c a)).comp
      (K.sections c k).toAddMonoidHom)

private theorem ordinaryScale_monomial {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) (c : Chart H) (k : ℕ) (a : Γ(H.S.scheme, ⊤))
    (m : c.sections M) (t : Fin k → c.base.R) :
    ordinaryScale K c k a ((K.sections c k).symm (c.monomial M m t)) =
      (K.sections c k).symm (c.monomial M (chartScalar c a • m) t) := by
  simp only [ordinaryScale, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, DistribSMul.toAddMonoidHom_apply, ordinaryForms_smul]

private theorem ordinaryScale_restrict {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) {c d : Chart H} (h : c.U.1 ≤ d.U.1) (hv : c.V.1 ≤ d.V.1)
    (k : ℕ) (a : Γ(H.S.scheme, ⊤)) :
    (ordinaryScale K c k a).comp ((K.complex.X k).obj.map (homOfLE h).op).hom =
      ((K.complex.X k).obj.map (homOfLE h).op).hom.comp (ordinaryScale K d k a) := by
  let v := ((K.complex.X k).obj.map (homOfLE h).op).hom
  let e := (K.sections d k).symm.toAddMonoidHom
  have he : e.comp (K.sections d k).toAddMonoidHom = AddMonoidHom.id _ := by
    ext x
    exact (K.sections d k).symm_apply_apply x
  have w : ((ordinaryScale K c k a).comp v).comp e =
      (v.comp (ordinaryScale K d k a)).comp e := by
    apply ordinaryForms_ext d M k
    intro m t
    have form (m' : d.sections M) :=
      (K.sections c k).eq_symm_apply.mpr (K.laws.restrict h hv k m' t)
    simp only [AddMonoidHom.comp_apply, e, AddEquiv.coe_toAddMonoidHom]
    change ordinaryScale K c k a (v ((K.sections d k).symm (d.monomial M m t))) =
      v (ordinaryScale K d k a ((K.sections d k).symm (d.monomial M m t)))
    rw [ordinaryScale_monomial, form, form]
    refine (ordinaryScale_monomial K c k a _ _).trans ?_
    exact congrArg (fun x ↦ (K.sections c k).symm (c.monomial M x _))
      ((M.val.map_smul (homOfLE h).op (chartScalar d a) m).trans
        (congrArg (fun r : c.base.R ↦ r • (show c.sections M from M.val.map (homOfLE h).op m))
          (chartScalar_restrict h a))).symm
  have := congrArg (fun f ↦ f.comp (K.sections d k).toAddMonoidHom) w
  simpa only [AddMonoidHom.comp_assoc, he, AddMonoidHom.comp_id] using this

end

section

private theorem ordinaryScale_differential {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) (c : Chart H) (k : ℕ) (a : Γ(H.S.scheme, ⊤)) :
    (ordinaryScale K c (k+1) a).comp ((K.complex.d k (k+1)).hom.app (op c.U.1)).hom =
      ((K.complex.d k (k+1)).hom.app (op c.U.1)).hom.comp (ordinaryScale K c k a) := by
  let v := ((K.complex.d k (k+1)).hom.app (op c.U.1)).hom
  let e := (K.sections c k).symm.toAddMonoidHom
  have he : e.comp (K.sections c k).toAddMonoidHom = AddMonoidHom.id _ := by
    ext x
    exact (K.sections c k).symm_apply_apply x
  have w : ((ordinaryScale K c (k+1) a).comp v).comp e =
      (v.comp (ordinaryScale K c k a)).comp e := by
    apply ordinaryForms_ext c M k
    intro m t
    obtain ⟨w, hw, hd⟩ := K.laws.differential c k t
    let b := chartScalar c a
    have hb : KaehlerDifferential.D c.A c.base.R b = 0 :=
      Derivation.map_algebraMap _ _
    have conn_smul : conn.nabla c (b • m) = b • conn.nabla c m := by
      rw [TauCeti.ModuleConnection.leibniz, hb, TensorProduct.tmul_zero, add_zero]
    have hw_smul : (DistribSMul.toAddMonoidHom (c.forms M (k+1)) b).comp w =
        w.comp (DistribSMul.toAddMonoidHom (c.sections M ⊗[c.base.R]
          KaehlerDifferential c.A c.base.R) b) := by
      apply tensor_generator_ext _ (KaehlerDifferential.span_range_derivation c.A c.base.R)
      intro m' z
      simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
      rw [hw, ordinaryForms_smul]
      exact (hw (b • m') z).symm.trans (congrArg w (TensorProduct.smul_tmul' b m' _).symm)
    have w_smul := DFunLike.congr_fun hw_smul (conn.nabla c m)
    have form (m' : c.sections M) :=
      (K.sections c (k+1)).eq_symm_apply.mpr (hd m')
    change ordinaryScale K c (k+1) a (v ((K.sections c k).symm (c.monomial M m t))) =
      v (ordinaryScale K c k a ((K.sections c k).symm (c.monomial M m t)))
    rw [ordinaryScale_monomial, form, form]
    refine congrArg (K.sections c (k+1)).symm ?_
    rw [conn_smul]
    simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply, DistribSMul.toAddMonoidHom_apply] using w_smul
  have := congrArg (fun f ↦ f.comp (K.sections c k).toAddMonoidHom) w
  simpa only [AddMonoidHom.comp_assoc, he, AddMonoidHom.comp_id] using this

@[instance_reducible] private def ordinaryChartModule {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) (c : Chart H) (k : ℕ) :
    Module Γ(H.S.scheme, ⊤) ((K.complex.X k).obj.obj (op c.U.1)) :=
  letI := Module.compHom (c.forms M k) (chartScalar c)
  (K.sections c k).module Γ(H.S.scheme, ⊤)

private theorem affineBasis (X : Scheme.{u}) :
    Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ U.1)) := by
  rw [Subtype.range_coe]
  exact X.isBasis_affineOpens

private def ordinaryScalarAction [IsAffine H.S.scheme] {M : H.X.Modules}
    {conn : ZariskiConnection M} (K : TwistedDeRham conn) (k : ℕ) :
    Γ(H.S.scheme, ⊤) →+* CategoryTheory.End (K.complex.X k).obj :=
  extendAction (affineBasis H.X) (K.complex.X k)
    (fun U ↦ ordinaryChartModule K (fullBaseChart U) k)
    (fun {U V} h a m ↦
      (DFunLike.congr_fun (ordinaryScale_restrict K (c := fullBaseChart U) (d := fullBaseChart V)
        h le_rfl k a) m).symm)

private theorem ordinaryScalarAction_apply [IsAffine H.S.scheme] {M : H.X.Modules}
    {conn : ZariskiConnection M} (K : TwistedDeRham conn) (k : ℕ) (a : Γ(H.S.scheme, ⊤))
    (c : Chart H) (m : (K.complex.X k).obj.obj (op c.U.1)) :
    (ordinaryScalarAction K k a).asHom.app (op c.U.1) m = ordinaryScale K c k a m := by
  have he : (ordinaryScalarAction K k a).asHom.app (op c.U.1) m =
      ordinaryScale K (fullBaseChart c.U) k a m :=
    extendScalar_app (affineBasis H.X) (K.complex.X k)
      (fun U ↦ ordinaryChartModule K (fullBaseChart U) k)
      (fun {U V} h a' x ↦
        (DFunLike.congr_fun (ordinaryScale_restrict K (c := fullBaseChart U) (d := fullBaseChart V)
          h le_rfl k a') x).symm) a c.U m
  refine he.trans ?_
  have h := DFunLike.congr_fun (ordinaryScale_restrict K (c := c) (d := fullBaseChart c.U)
    le_rfl le_top k a) m
  have hr : ((K.complex.X k).obj.map (homOfLE (show c.U.1 ≤ (fullBaseChart c.U).U.1
      from le_rfl)).op).hom = AddMonoidHom.id _ :=
    congrArg AddCommGrpCat.Hom.hom ((congrArg (K.complex.X k).obj.map
      (Subsingleton.elim _ (𝟙 (op c.U.1)))).trans ((K.complex.X k).obj.map_id _))
  rw [hr] at h
  exact h.symm

private theorem ordinaryScalarAction_d [IsAffine H.S.scheme] {M : H.X.Modules}
    {conn : ZariskiConnection M} (K : TwistedDeRham conn) (i j : ℕ) (a : Γ(H.S.scheme, ⊤)) :
    (ordinaryScalarAction K i a).asHom ≫ (K.complex.d i j).hom =
      (K.complex.d i j).hom ≫ (ordinaryScalarAction K j a).asHom := by
  by_cases h : (upN).Rel i j
  · obtain rfl : j = i+1 := h.symm
    apply TopCat.Sheaf.hom_ext _ _ (affineBasis H.X)
    intro U
    ext x
    rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
    refine (congrArg (((K.complex.d i (i+1)).hom.app (op U.1)).hom)
      (ordinaryScalarAction_apply K i a (fullBaseChart U) x)).trans ?_
    exact ((DFunLike.congr_fun (ordinaryScale_differential K (fullBaseChart U) i a) x).symm).trans
      (ordinaryScalarAction_apply K (i+1) a (fullBaseChart U) _).symm
  · rw [K.complex.shape _ _ h]
    change _ ≫ 0 = 0 ≫ _
    rw [comp_zero, zero_comp]

end

section

universe v

variable {R : Type*} [Ring R] {Q : Type*} [Category* Q] {J : GrothendieckTopology Q}

private def linearSheafMap {P P' : Sheaf J AddCommGrpCat.{v}}
    (a : R →+* CategoryTheory.End P.obj) (a' : R →+* CategoryTheory.End P'.obj)
    (f : P ⟶ P') (h : ∀ r, (a r).asHom ≫ f.hom = f.hom ≫ (a' r).asHom) :
    linearSheaf P a ⟶ linearSheaf P' a' where
  hom :=
    { app := linearMapOfComm a a' f.hom h
      naturality := fun U V s ↦ by
        ext m
        exact ConcreteCategory.congr_hom (f.hom.naturality s) m }

/-- Regard a complex of abelian sheaves with commuting scalar actions as a complex of module sheaves. -/
private def linearComplex (K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ)
    (a : ∀ k, R →+* CategoryTheory.End (K.X k).obj)
    (h : ∀ i j r, (a i r).asHom ≫ (K.d i j).hom = (K.d i j).hom ≫ (a j r).asHom) :
    CochainComplex (Sheaf J (ModuleCat.{v} R)) ℕ where
  X k := linearSheaf (K.X k) (a k)
  d i j := linearSheafMap (a i) (a j) (K.d i j) (h i j)
  shape i j hij := by
    ext U m
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : K.X i ⟶ K.X j ↦ f.hom) (K.shape i j hij)) U) m
  d_comp_d' i j k _ _ := by
    ext U m
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : K.X i ⟶ K.X k ↦ f.hom) (K.d_comp_d i j k)) U) m

private theorem linearSheaf_forget (P : Sheaf J AddCommGrpCat.{v})
    (a : R →+* CategoryTheory.End P.obj)
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})] :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj (linearSheaf P a) = P := by
  apply ObjectProperty.FullSubcategory.ext
  exact linearPresheaf_forget P.obj a

end

section

private def baseSection (T : Object H) : Γ(H.S.scheme, ⊤) →+* T.D.B :=
  (algebraMap T.chart.A T.D.B).comp (H.S.scheme.presheaf.map (homOfLE le_top).op).hom

private theorem baseSection_map {T U : Object H} (f : T ⟶ U) (a : Γ(H.S.scheme, ⊤)) :
    f.ring (baseSection U a) = baseSection T a := by
  refine (f.base_comm _).trans (congrArg (algebraMap T.chart.A T.D.B) ?_)
  exact (ConcreteCategory.congr_hom (H.S.scheme.presheaf.map_comp
    (homOfLE (show U.chart.V.1 ≤ ⊤ from le_top)).op (homOfLE f.baseLE).op) a).symm

private def actionOfModules {Q : Type*} [Category* Q] {R : Type*} [Ring R]
    (P : Q ⥤ AddCommGrpCat.{u}) (act : ∀ T, Module R (P.obj T))
    (h : ∀ {T U} (f : T ⟶ U) a m, P.map f ((act T).smul a m) =
      (act U).smul a (P.map f m)) : R →+* CategoryTheory.End P where
  toFun a := .of {
    app T := AddCommGrpCat.ofHom (@Module.toAddMonoidEnd R (P.obj T) _ _ (act T) a)
    naturality _ _ f := by ext m; exact (h f a m).symm }
  map_zero' := by
    apply CategoryTheory.End.homEquiv.injective
    ext T m
    let := act T
    exact zero_smul R m
  map_one' := by
    apply CategoryTheory.End.homEquiv.injective
    ext T m
    let := act T
    exact one_smul R m
  map_mul' a b := by
    apply CategoryTheory.End.homEquiv.injective
    ext T m
    let := act T
    exact mul_smul a b m
  map_add' a b := by
    apply CategoryTheory.End.homEquiv.injective
    ext T m
    let := act T
    exact add_smul a b m

private def coefficientAction (F : Crystal H) :
    Γ(H.S.scheme, ⊤) →+* CategoryTheory.End ((coefficients H).obj F).presheaf :=
  actionOfModules _ (fun T ↦ @Module.compHom _ _ (((coefficients H).obj F).obj T) _ _
    (((coefficients H).obj F).obj T).isModule _ (baseSection T.unop)) (fun {T U} f a m ↦
    (((coefficients H).obj F).map_smul f (baseSection T.unop a) m).trans
      (congrArg (fun r : (rings H).obj U ↦ r • (show ((coefficients H).obj F).obj U from
        ((coefficients H).obj F).map f m)) (baseSection_map f.unop a)))

private def liftAction {Q : Type*} [Category* Q] {R : Type*} [Ring R]
    {P : Qᵒᵖ ⥤ AddCommGrpCat.{u}} (a : R →+* CategoryTheory.End P) :
    R →+* CategoryTheory.End (P ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}) :=
  let W := (Functor.whiskeringRight Qᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}
  { (W.mapEnd P).comp a.toMonoidHom with
    map_zero' := by
      apply CategoryTheory.End.homEquiv.injective
      exact (congrArg (fun z ↦ W.map z.asHom) a.map_zero).trans (W.map_zero _ _)
    map_add' := fun r s ↦ by
      apply CategoryTheory.End.homEquiv.injective
      exact (congrArg (fun z ↦ W.map z.asHom) (a.map_add r s)).trans W.map_add }

private def coefficientSheaf (F : Crystal H) :
    Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) :=
  linearSheaf ⟨_, Presheaf.isSheaf_comp_of_isSheaf (zariski H) _
    AddCommGrpCat.uliftFunctor.{u+1,u} (coefficients_isCrystal F).1.1⟩
    (liftAction (coefficientAction F))

private theorem embeddedOpen {E : Embedding H} (c : EmbeddedChart E) :
    c.U.1 = E.j ⁻¹ᵁ c.ambient.opensRange := by
  have hi := IsAffineOpen.isOpenImmersion_fromSpec c.U.2
  have h := @IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    _ _ _ _ E.j _ c.U.2.fromSpec c.ambient c.ambientOpen hi c.square ⊤
  rwa [Opens.map_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange, c.U.2.opensRange_fromSpec] at h

private theorem chartOver {E : Embedding H} (V : H.S.scheme.affineOpens) (W : E.Y.affineOpens)
    (hWV : W.1 ≤ E.g ⁻¹ᵁ V.1) :
    ∃ c : EmbeddedChart E, c.V = V ∧ c.ambient.opensRange = W.1 := by
  have hV := V.2
  have hW := W.2
  let U := E.j ⁻¹ᵁ W.1
  have hU : IsAffineOpen U := hW.preimage E.j
  have e : U ≤ (E.j ≫ E.g) ⁻¹ᵁ V.1 := E.j.preimage_mono hWV
  have hover : U ≤ H.f ⁻¹ᵁ V.1 := E.over ▸ e
  let c : Chart H := ⟨V, ⟨U, hU⟩, hover⟩
  let φ := E.g.appLE V.1 W.1 hWV
  let : Algebra c.A Γ(E.Y, W.1) := φ.hom.toAlgebra
  have hs : Algebra.Smooth c.A Γ(E.Y, W.1) := E.g.smooth_appLE hV hW hWV
  have hc : φ ≫ E.j.app W.1 = H.f.appLE V.1 U hover := by
    calc
      _ = (E.j ≫ E.g).appLE V.1 U e :=
        (congrArg (φ ≫ ·) (E.j.app_eq_appLE (U := W.1))).trans
          (Scheme.Hom.appLE_comp_appLE E.j E.g V.1 W.1 U hWV le_rfl)
      _ = _ := by
        generalize he : E.j ≫ E.g = f at e ⊢
        have hf := he.symm.trans E.over
        cases hf
        rfl
  let π : Γ(E.Y, W.1) →ₐ[c.A] c.base.R := {
    __ := (E.j.app W.1).hom
    commutes' := ConcreteCategory.congr_hom hc }
  let P : CrystalPresentation c.base := {
    P := Γ(E.Y, W.1)
    algebra := φ.hom.toAlgebra
    smooth := hs
    π := π
    surjective := E.j.app_surjective W.1 hW }
  have hf : Algebra.FiniteType c.A c.base.R := Algebra.FiniteType.of_surjective π (E.j.app_surjective W.1 hW)
  have := hW.isOpenImmersion_fromSpec
  have := hU.isOpenImmersion_fromSpec
  have hsq : IsPullback (Spec.map (E.j.app W.1)) hU.fromSpec hW.fromSpec E.j :=
    IsOpenImmersion.isPullback _ _ _ _
      (by
        rw [E.j.app_eq_appLE]
        exact (IsAffineOpen.SpecMap_appLE_fromSpec E.j hW hU le_rfl).symm)
      (by rw [hW.opensRange_fromSpec, hU.opensRange_fromSpec])
  let a : EmbeddedChart E := {
    toChart := c
    P := P
    ambient := hW.fromSpec
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec E.g hV hW hWV).symm
    square := hsq
    finiteType := hf }
  exact ⟨a, rfl, hW.opensRange_fromSpec⟩

private local instance chartPreorder (E : Embedding H) : Preorder (EmbeddedChart E) :=
  Preorder.lift fun c ↦ (c.V.1, c.ambient.opensRange)

/-- The chart category records inclusions of both the base and the ambient open. -/
private def chartOpens (E : Embedding H) : EmbeddedChart E ⥤ H.X.Opens where
  obj c := c.U.1
  map {a b} f := homOfLE (by
    rw [embeddedOpen a, embeddedOpen b]
    exact E.j.preimage_mono (leOfHom f).2)

/-- Simultaneously refine an ambient and a base neighbourhood of a point. -/
private theorem chartAround {E : Embedding H} (x : H.X) (V : H.S.scheme.Opens) (W : E.Y.Opens)
    (hxV : H.f x ∈ V) (hxW : E.j x ∈ W) :
    ∃ c : EmbeddedChart E, x ∈ c.U.1 ∧ c.V.1 ≤ V ∧ c.ambient.opensRange ≤ W := by
  obtain ⟨V', hV', hxV', hle⟩ := exists_isAffineOpen_mem_and_subset hxV
  have h : E.g (E.j x) ∈ V' := congrArg (fun f : H.X ⟶ H.S.scheme ↦ f x) E.over ▸ hxV'
  obtain ⟨W', hW', hxW', hsub⟩ := exists_isAffineOpen_mem_and_subset (U := W ⊓ E.g ⁻¹ᵁ V')
    (x := E.j x) ⟨hxW, h⟩
  obtain ⟨c, hcV, hcW⟩ := chartOver (E := E) ⟨V', hV'⟩ ⟨W', hW'⟩ (hsub.trans inf_le_right)
  exact ⟨c, by rw [embeddedOpen, hcW]; exact hxW', hcV ▸ hle, hcW ▸ hsub.trans inf_le_left⟩

private local instance chartCoverDense (E : Embedding H) : (chartOpens E).IsCoverDense JX where
  is_cover U x hx := by
    obtain ⟨O, hO, he⟩ := E.j.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    obtain ⟨c, hc, _, hle⟩ := chartAround (E := E) x ⊤ ⟨O, hO⟩ trivial (show x ∈ E.j ⁻¹' O from he.symm ▸ hx)
    have h : c.U.1 ≤ U := by
      rw [embeddedOpen]
      intro y hy
      change y ∈ (U : Set H.X)
      exact he ▸ (show y ∈ E.j ⁻¹' O from hle hy)
    exact ⟨_, homOfLE h, ⟨⟨c, 𝟙 _, homOfLE h, Category.id_comp _⟩⟩, hc⟩

private local instance chartLocallyFull (E : Embedding H) : (chartOpens E).IsLocallyFull JX where
  functorPushforward_imageSieve_mem {a b} f x hx := by
    have hxa : x ∈ a.U.1 := hx
    have hxb : x ∈ b.U.1 := leOfHom f hx
    obtain ⟨c, hc, hV, hW⟩ := chartAround (E := E) x (a.V.1 ⊓ b.V.1)
      (a.ambient.opensRange ⊓ b.ambient.opensRange) ⟨a.over hxa, b.over hxb⟩
      ⟨(show x ∈ E.j ⁻¹ᵁ a.ambient.opensRange by rwa [← embeddedOpen]),
        (show x ∈ E.j ⁻¹ᵁ b.ambient.opensRange by rwa [← embeddedOpen])⟩
    let ga : c ⟶ a := homOfLE ⟨hV.trans inf_le_left, hW.trans inf_le_left⟩
    let gb : c ⟶ b := homOfLE ⟨hV.trans inf_le_right, hW.trans inf_le_right⟩
    exact ⟨_, (chartOpens E).map ga, ⟨c, ga, 𝟙 _, ⟨gb, rfl⟩, (Category.id_comp _).symm⟩, hc⟩

private theorem chartHom_ext {E : Embedding H} {P P' : TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier}
    {f g : P.obj ⟶ P'.obj} (h : ∀ c : EmbeddedChart E, f.app (op c.U.1) = g.app (op c.U.1)) :
    f = g := by
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := chartOpens E) (ℱ' := P')).symm.injective
  exact NatTrans.ext (funext fun c ↦ h c.unop)

/-- Extend chartwise scalar multiplication across the cover-dense chart functor.
The ring laws can all be checked after restriction to the charts. -/
private def descendAction {E : Embedding H} {R : Type*} [Ring R]
    (P : TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier)
    (a : R →+* CategoryTheory.End ((chartOpens E).op ⋙ P.obj)) :
    R →+* CategoryTheory.End P.obj :=
  let e := Functor.IsCoverDense.restrictHomEquivHom (G := chartOpens E) (ℱ := P.obj) (ℱ' := P)
  let act (r : R) := e (a r).asHom
  have app (r : R) (c : EmbeddedChart E) :
      (act r).app (op c.U.1) = (a r).asHom.app (op c) := NatTrans.congr_app (e.left_inv _) _
  { toFun := fun r ↦ .of (act r)
    map_zero' := by
      apply CategoryTheory.End.homEquiv.injective
      apply chartHom_ext (E := E) (P := P)
      intro c
      exact (app 0 c).trans (congrArg (fun k ↦ k.asHom.app (op c)) a.map_zero)
    map_one' := by
      apply CategoryTheory.End.homEquiv.injective
      apply chartHom_ext (E := E) (P := P)
      intro c
      exact (app 1 c).trans (congrArg (fun k ↦ k.asHom.app (op c)) a.map_one)
    map_add' r s := by
      apply CategoryTheory.End.homEquiv.injective
      apply chartHom_ext (E := E) (P := P)
      intro c
      change (act (r+s)).app _ = (act r).app _ + (act s).app _
      rw [app, app, app]
      exact congrArg (fun k ↦ k.asHom.app (op c)) (a.map_add r s)
    map_mul' r s := by
      apply CategoryTheory.End.homEquiv.injective
      apply chartHom_ext (E := E) (P := P)
      intro c
      change (act (r*s)).app _ = (act s).app _ ≫ (act r).app _
      rw [app, app, app]
      exact congrArg (fun k ↦ k.asHom.app (op c)) (a.map_mul r s) }

private theorem descendAction_app {E : Embedding H} {R : Type*} [Ring R]
    (P : TopCat.Sheaf AddCommGrpCat.{u} H.X.carrier)
    (a : R →+* CategoryTheory.End ((chartOpens E).op ⋙ P.obj)) (r : R) (c : EmbeddedChart E) :
    (descendAction P a r).asHom.app (op c.U.1) = (a r).asHom.app (op c) :=
  NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (G := chartOpens E)
    (ℱ' := P) (a r).asHom) (op c)

/-- The universal PD derivation spans the module of differentials. Passing to
the alternating quotient shows that wedges of exact forms span in every degree. -/
private theorem spanPDForms {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (k : ℕ) :
    Submodule.span X.B (Set.range fun z : Fin k → X.B ↦ X.wedge (fun i ↦ X.d (z i))) = ⊤ := by
  let W := Submodule.span X.B (Set.range X.d)
  have hz : W.mkQ = (0 : X.Omega →ₗ[X.B] X.Omega ⧸ W) := (X.d_universal
    (0 : DividedPowerDerivation A X.B (algebraMap A X.B) (X.Omega ⧸ W))).unique
      (fun b ↦ (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨b, rfl⟩))
      (fun _ ↦ rfl)
  have hW : W = ⊤ := top_unique fun z _ ↦ (Submodule.Quotient.mk_eq_zero W).mp
    (DFunLike.congr_fun hz z)
  let q := (X.alternatingRelations k).mkQ
  have hs := PiTensorProduct.submodule_span_eq_top (ι := Fin k) (g := fun {_} b ↦ X.d b)
    (fun _ ↦ hW)
  have hm := congrArg (Submodule.map q) hs
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr (X.alternatingRelations k).mkQ_surjective] at hm
  exact hm

variable {E : Embedding H} (D : TensorTower E) (F : Crystal H)

private def chartSectionsEquiv (c : EmbeddedChart E) (r k : ℕ) :=
  ((HomologicalComplex.eval _ upN k).mapIso (D.chartIso F c r)).addCommGroupIsoToAddEquiv

@[instance_reducible] private def chartModule (c : EmbeddedChart E) (r k : ℕ) :
    Module Γ(H.S.scheme, ⊤) (((D.diagram.obj F).obj (op r)).X k |>.obj.obj (op c.U.1)) :=
  let M := ((fixedCrystal F c.toChart).deRhamComplex (c.P.fiber r)).X k
  @AddEquiv.module _ _ _ _ _ _ (@Module.compHom _ _ M _ _ M.isModule _
    (H.S.scheme.presheaf.map (homOfLE le_top : c.V.1 ⟶ ⊤).op).hom)
    (chartSectionsEquiv D F c r k)

private def chartRead (c : EmbeddedChart E) (r k : ℕ)
    (m : ((coefficients H).obj F).obj (op (c.level r))) (z : Fin k → (c.P.fiber r).B) :=
  (D.chartIso F c r).inv.f k (localForm F c r k m z)

private theorem chartModule_read (c : EmbeddedChart E) (r k : ℕ) (a : Γ(H.S.scheme, ⊤)) m z :
    (chartModule D F c r k).smul a (chartRead D F c r k m z) =
      chartRead D F c r k ((show (rings H).obj (op (c.level r)) from baseSection (c.level r) a) • m) z := by
  let e := chartSectionsEquiv D F c r k
  let M := ((fixedCrystal F c.toChart).deRhamComplex (c.P.fiber r)).X k
  let x : c.A := H.S.scheme.presheaf.map (homOfLE le_top).op a
  change e.symm (x • (show M from e (e.symm (localForm F c r k m z)))) = e.symm _
  rw [e.apply_symm_apply]
  exact congrArg e.symm (TensorProduct.smul_tmul' (R := (c.P.fiber r).B)
    (show (c.P.fiber r).B from baseSection (c.level r) a)
    (show (fixedCrystal F c.toChart).value (c.P.fiber r) from m)
    ((c.P.fiber r).wedge fun i ↦ (c.P.fiber r).d (z i))).symm

private theorem chartRead_ext (c : EmbeddedChart E) (r k : ℕ) {N : Type*} [AddCommGroup N]
    {f g : (((D.diagram.obj F).obj (op r)).X k).obj.obj (op c.U.1) →+ N}
    (h : ∀ m z, f (chartRead D F c r k m z) = g (chartRead D F c r k m z)) : f = g := by
  let e := chartSectionsEquiv D F c r k
  let X := c.P.fiber r
  let toForm : ((fixedCrystal F c.toChart).value X ⊗[X.B] X.forms k) ≃+
      (localComplex F c r).X k := AddEquiv.refl _
  let v := toForm.trans e.symm
  have he : f.comp v.toAddMonoidHom = g.comp v.toAddMonoidHom :=
    tensor_generator_ext _ (spanPDForms X k) h
  ext x
  obtain ⟨t, rfl⟩ := v.surjective x
  exact DFunLike.congr_fun he t

/-- First change precision, then restrict the resulting sheaf section. -/
private def chartTransition {a b : EmbeddedChart E} {r s : ℕ} (h : r ≤ s) (u : a.U.1 ≤ b.U.1)
    (k : ℕ) :=
  ((((D.diagram.obj F).map (homOfLE h).op).f k).hom.app (op b.U.1) ≫
    (((D.diagram.obj F).obj (op r)).X k).obj.map (homOfLE u).op).hom

/-- Restrictions and reductions respect base scalars on tensor generators. -/
private theorem chartTransition_smul {a b : EmbeddedChart E} {r s : ℕ} (h : r ≤ s)
    (f : a.level r ⟶ b.level s) (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r)
    (k : ℕ) (x : Γ(H.S.scheme, ⊤)) m :
    chartTransition D F h f.openLE k ((chartModule D F b s k).smul x m) =
      (chartModule D F a r k).smul x (chartTransition D F h f.openLE k m) := by
  let t := chartTransition D F h f.openLE k
  let smul' (c : EmbeddedChart E) (n : ℕ) := @Module.toAddMonoidEnd _ _ _ _ (chartModule D F c n k) x
  suffices ht : t.comp (smul' b s) = (smul' a r).comp t from DFunLike.congr_fun ht m
  apply chartRead_ext
  intro n z
  have law (n' : ((coefficients H).obj F).obj (op (b.level s))) :
      t (chartRead D F b s k n' z) = chartRead D F a r k (((coefficients H).obj F).map f.op n') (f.ring ∘ z) :=
    (chartSectionsEquiv D F a r k).eq_symm_apply.mpr (D.laws.restrict_form F a b h f hf k n' z)
  change t ((chartModule D F b s k).smul x _) = (chartModule D F a r k).smul x (t _)
  refine (congrArg t (chartModule_read D F b s k x n z)).trans ((law _).trans ?_)
  refine Eq.trans ?_ ((chartModule_read D F a r k x _ _).symm.trans
    (congrArg ((chartModule D F a r k).smul x) (law n).symm))
  apply congrArg (fun n' ↦ chartRead D F a r k n' (f.ring ∘ z))
  refine (((coefficients H).obj F).map_smul f.op (baseSection (b.level s) x) n).trans ?_
  exact congrArg (fun t : (rings H).obj (op (a.level r)) ↦ t •
    (show ((coefficients H).obj F).obj (op (a.level r)) from ((coefficients H).obj F).map f.op n))
    (baseSection_map f x)

private def tensorAction (r k : ℕ) : Γ(H.S.scheme, ⊤) →+*
    CategoryTheory.End (((D.diagram.obj F).obj (op r)).X k).obj :=
  descendAction (E := E) _ (actionOfModules _ (fun c ↦ chartModule D F c.unop r k) (by
    intro b a g x m
    obtain ⟨f, hf, _⟩ := existsUnique_levelRestriction a.unop b.unop
      (leOfHom g.unop).1 (leOfHom g.unop).2 r r le_rfl
    have he := chartTransition_smul D F le_rfl f hf k x m
    have hid : (D.diagram.obj F).map (homOfLE (show r ≤ r from le_rfl)).op = 𝟙 _ :=
      (D.diagram.obj F).map_id _
    have hres : chartTransition D F (a := a.unop) (b := b.unop) le_rfl f.openLE k =
        ((((D.diagram.obj F).obj (op r)).X k).obj.map (homOfLE f.openLE).op).hom := by
      unfold chartTransition
      rw [hid]
      exact congrArg AddCommGrpCat.Hom.hom (Category.id_comp _)
    rw [hres] at he
    exact he))

private theorem tensorAction_app (r k : ℕ) (x : Γ(H.S.scheme, ⊤)) (c : EmbeddedChart E) m :
    (tensorAction D F r k x).asHom.app (op c.U.1) m = (chartModule D F c r k).smul x m :=
  ConcreteCategory.congr_hom (descendAction_app _ _ x c) m

private theorem tensorAction_transition {r s : ℕᵒᵖ} (g : s ⟶ r) (k : ℕ) (x : Γ(H.S.scheme, ⊤)) :
    (tensorAction D F s.unop k x).asHom ≫ (((D.diagram.obj F).map g).f k).hom =
    (((D.diagram.obj F).map g).f k).hom ≫ (tensorAction D F r.unop k x).asHom := by
  apply chartHom_ext (E := E)
  intro c
  ext m
  obtain ⟨f, hf, _⟩ := existsUnique_levelRestriction c c le_rfl le_rfl r.unop s.unop (leOfHom g.unop)
  let t := (((D.diagram.obj F).map g).f k).hom.app (op c.U.1)
  have hid : (((D.diagram.obj F).obj r).X k).obj.map (homOfLE f.openLE).op = 𝟙 _ :=
    (((D.diagram.obj F).obj r).X k).obj.map_id _
  have heq : chartTransition D F (a := c) (b := c) (leOfHom g.unop) f.openLE k = t.hom := by
    exact congrArg AddCommGrpCat.Hom.hom ((congrArg (t ≫ ·) hid).trans (Category.comp_id t))
  have he := chartTransition_smul D F (leOfHom g.unop) f hf k x m
  rw [heq] at he
  exact (congrArg t (tensorAction_app D F s.unop k x c m)).trans
    (he.trans (tensorAction_app D F r.unop k x c _).symm)

private theorem tensorAction_d (r i j : ℕ) (x : Γ(H.S.scheme, ⊤)) :
    let K := (D.diagram.obj F).obj (op r)
    (tensorAction D F r i x).asHom ≫ (K.d i j).hom =
      (K.d i j).hom ≫ (tensorAction D F r j x).asHom := by
  intro K
  apply chartHom_ext (E := E)
  intro c
  ext m
  let L := (fixedCrystal F c.toChart).deRhamComplex (c.P.fiber r)
  let e := D.chartIso F c r
  let d := (K.d i j).hom.app (op c.U.1)
  have nat (z) : (e.hom.f j) (d z) = L.d i j (e.hom.f i z) :=
    (ConcreteCategory.congr_hom (e.hom.comm i j) z).symm
  let a : c.A := H.S.scheme.presheaf.map (homOfLE le_top).op x
  have scale (n : ℕ) (z) : e.hom.f n ((chartModule D F c r n).smul x z) =
      a • (show L.X n from e.hom.f n z) :=
    (chartSectionsEquiv D F c r n).apply_symm_apply _
  refine (congrArg d (tensorAction_app D F r i x c m)).trans (Eq.trans ?_
    (tensorAction_app D F r j x c (d m)).symm)
  apply (chartSectionsEquiv D F c r j).injective
  change e.hom.f j (d _) = e.hom.f j ((chartModule D F c r j).smul x (d m))
  exact (nat _).trans <| (congrArg (L.d i j) (scale i m)).trans <|
    ((L.d i j).hom.map_smul a _).trans <| (congrArg (fun z : L.X j ↦ a • z) (nat m).symm).trans
      (scale j (d m)).symm

end

section

universe v
variable {Q : Type*} [Category* Q] {J : GrothendieckTopology Q} {R : Type*} [Ring R]
    {B : Type*} [Category* B] (K : B ⥤ CochainComplex (Sheaf J AddCommGrpCat.{v}) ℕ)
    (a : ∀ r k, R →+* CategoryTheory.End ((K.obj r).X k).obj)

/-- Linearize a diagram of complexes whose sectionwise actions commute with both differentials and diagram maps. -/
private def linearTower
    (hd : ∀ r i j x, (a r i x).asHom ≫ ((K.obj r).d i j).hom =
      ((K.obj r).d i j).hom ≫ (a r j x).asHom)
    (ht : ∀ {r s} (g : r ⟶ s) k x, (a r k x).asHom ≫ ((K.map g).f k).hom =
      ((K.map g).f k).hom ≫ (a s k x).asHom) :
    B ⥤ CochainComplex (Sheaf J (ModuleCat.{v} R)) ℕ where
  obj r := linearComplex (K.obj r) (a r) (hd r)
  map {r s} g := {
    f k := linearSheafMap (a r k) (a s k) ((K.map g).f k) (ht g k)
    comm' i j _ := by
      ext U m
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun f : (K.obj r).X i ⟶ (K.obj s).X j ↦ f.hom) ((K.map g).comm i j)) U) m }
  map_id r := by
    ext k U m
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : K.obj r ⟶ K.obj r ↦ (f.f k).hom) (K.map_id r)) U) m
  map_comp {r s t} f g := by
    ext k U m
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun h : K.obj r ⟶ K.obj t ↦ (h.f k).hom) (K.map_comp f g)) U) m

private def linearTowerIso
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
    (hd : ∀ r i j x, (a r i x).asHom ≫ ((K.obj r).d i j).hom =
      ((K.obj r).d i j).hom ≫ (a r j x).asHom)
    (ht : ∀ {r s} (g : r ⟶ s) k x, (a r k x).asHom ≫ ((K.map g).f k).hom =
      ((K.map g).f k).hom ≫ (a s k x).asHom) :
    linearTower K a hd ht ⋙
      (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).mapHomologicalComplex upN ≅ K :=
  NatIso.ofComponents (fun r ↦ HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ eqToIso (linearSheaf_forget ((K.obj r).X k) (a r k))) (by
      intro i j hij
      ext U m
      rfl)) (by
        intro r s g
        ext k U m
        rfl)

end

/-- Paper: GB Remark 6.2.2, p. 32. The A-linear lifts with the specified
actions exist for the same crystal and embedding. -/
theorem linearRealization_exists [IsAffine H.S.scheme] {E : Embedding H}
    (D : TensorTower E) (F : Crystal H) : Nonempty (LinearRealization D F) := by
  let K := D.diagram.obj F ⋙ liftAbelianComplex H
  let W := (Functor.whiskeringRight (Opens H.X.carrier)ᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u+1,u}
  let a (r : ℕᵒᵖ) (k : ℕ) : Γ(H.S.scheme, ⊤) →+* CategoryTheory.End ((K.obj r).X k).obj :=
    liftAction (tensorAction D F r.unop k)
  have hd (r : ℕᵒᵖ) (i j : ℕ) (x : Γ(H.S.scheme, ⊤)) :
      (a r i x).asHom ≫ ((K.obj r).d i j).hom = ((K.obj r).d i j).hom ≫ (a r j x).asHom :=
    (W.map_comp _ _).symm.trans
      ((congrArg W.map (tensorAction_d D F r.unop i j x)).trans (W.map_comp _ _))
  have ht {r s : ℕᵒᵖ} (g : r ⟶ s) (k : ℕ) (x : Γ(H.S.scheme, ⊤)) :
      (a r k x).asHom ≫ ((K.map g).f k).hom = ((K.map g).f k).hom ≫ (a s k x).asHom :=
    (W.map_comp _ _).symm.trans
      ((congrArg W.map (tensorAction_transition D F g k x)).trans (W.map_comp _ _))
  refine ⟨⟨⟨coefficientSheaf F, linearTower K a hd ht⟩, ⟨?_, ?_⟩⟩⟩
  · refine ⟨fun T ↦ AddEquiv.ulift, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  · refine ⟨linearTowerIso K a hd ht, fun c r k a m z ↦ ?_⟩
    change ULift.up (chartRead D F c r k _ z) =
      ULift.up ((tensorAction D F r k a).asHom.app (op c.U.1) (chartRead D F c r k m z))
    exact congrArg ULift.up ((chartModule_read D F c r k a m z).symm.trans
      (tensorAction_app D F r k a c _).symm)

/-- Paper: GB Corollary 6.2.4, p. 32. The base ring acts on the twisted
de Rham complex over an affine base. -/
theorem linearDeRham_exists [IsAffine H.S.scheme] {M : H.X.Modules} {conn : ZariskiConnection M}
    (K : TwistedDeRham conn) : ∃ C, IsLinearDeRham K C := by
  let L := (liftAbelianComplex H).obj K.complex
  let F := (Functor.whiskeringRight (Opens H.X.carrier)ᵒᵖ _ _).obj
    AddCommGrpCat.uliftFunctor.{u+1,u}
  let a (k : ℕ) : Γ(H.S.scheme, ⊤) →+* CategoryTheory.End (L.X k).obj :=
    let b := ordinaryScalarAction K k
    { (F.mapEnd (K.complex.X k).obj).comp b.toMonoidHom with
      map_zero' := by
        apply CategoryTheory.End.homEquiv.injective
        exact (congrArg (fun z ↦ F.map z.asHom) b.map_zero).trans (F.map_zero _ _)
      map_add' := fun r s ↦ by
        apply CategoryTheory.End.homEquiv.injective
        exact (congrArg (fun z ↦ F.map z.asHom) (b.map_add r s)).trans (F.map_add) }
  have h (i j : ℕ) (r : Γ(H.S.scheme, ⊤)) :
      (a i r).asHom ≫ (L.d i j).hom = (L.d i j).hom ≫ (a j r).asHom := by
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (ordinaryScalarAction_d K i j r)).trans (F.map_comp _ _))
  let C := linearComplex L a h
  refine ⟨C, ?_⟩
  let e : (forgetLinearComplex H).obj C ≅ L :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ eqToIso (linearSheaf_forget (L.X k) (a k))) (fun i j hij ↦ by
        ext U m
        rfl)
  refine ⟨e, fun c k r m t ↦ ?_⟩
  simp only [e, HomologicalComplex.Hom.isoOfComponents_inv_f]
  exact congrArg ULift.up
    ((ordinaryScale_monomial K c k r m t).symm.trans
      (ordinaryScalarAction_apply K k r c _).symm)

end Scalars

namespace DiagonalConstruction

open scoped Simplicial PiTensorProduct
attribute [local instance] chartPreorder chartCoverDense chartLocallyFull

/-- The iterated fiber power of the ambient embedding, with jointly monic projections. -/
private structure PowerEmbedding (E : Embedding H) (n : ℕ) where
  emb : Embedding H
  [sep : IsSeparated emb.g]
  proj : Fin (n+1) → (emb.Y ⟶ E.Y)
  closed_proj (i) : emb.j ≫ proj i = E.j
  proj_base (i) : proj i ≫ E.g = emb.g
  joint {Z : Scheme.{u}} (f g : Z ⟶ emb.Y) : (∀ i, f ≫ proj i = g ≫ proj i) → f = g

attribute [local instance] PowerEmbedding.sep

private def powerOne (E : Embedding H) [IsSeparated E.g] : PowerEmbedding E 0 where
  emb := E
  proj _ := 𝟙 E.Y
  closed_proj _ := Category.comp_id _
  proj_base _ := Category.id_comp _
  joint f g h := by simpa only [Category.comp_id] using h 0

private def powerSucc {E : Embedding H} [IsSeparated E.g] {n : ℕ} (D : PowerEmbedding E n) :
    PowerEmbedding E (n+1) := by
  let p := pullback.fst E.g D.emb.g
  let q := pullback.snd E.g D.emb.g
  let j := pullback.lift E.j D.emb.j (E.over.trans D.emb.over.symm)
  have hj : j ≫ p = E.j := pullback.lift_fst ..
  have hj' : j ≫ q = D.emb.j := pullback.lift_snd ..
  have : IsClosedImmersion (j ≫ p) := hj ▸ E.closed
  let emb : Embedding H := {
    Y := pullback E.g D.emb.g, j := j, g := p ≫ E.g
    over := by rw [← Category.assoc, hj, E.over]
    closed := IsClosedImmersion.of_comp j p }
  let proj : Fin (n+2) → (emb.Y ⟶ E.Y) := Fin.cases p (fun i ↦ q ≫ D.proj i)
  refine { emb := emb, proj := proj, sep := inferInstanceAs (IsSeparated (p ≫ E.g)),
           closed_proj := ?_, proj_base := ?_, joint := ?_ }
  · intro i
    induction i using Fin.cases with
    | zero => exact hj
    | succ i => exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hj').trans (D.closed_proj i))
  · intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (q ≫ D.proj i) ≫ E.g = p ≫ E.g
      rw [Category.assoc, D.proj_base]
      exact (pullback.condition (f := E.g) (g := D.emb.g)).symm
  · intro Z f g e
    apply pullback.hom_ext
    · exact e 0
    · apply D.joint
      intro i
      simpa only [Category.assoc] using (show f ≫ q ≫ D.proj i = g ≫ q ≫ D.proj i from e i.succ)

section
variable {A : DividedPowerRing.{u}} {P : Type u} [CommRing P] [Algebra A P]
local notation:max "PowR" k:arg => ⨂[A] (_ : Fin ((k : ℕ) + 1)), P

private def incl (n : ℕ) (i : Fin (n+1)) : P →ₐ[A] PowR n :=
  PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (n+1) ↦ P) i

private def foldPower {Q : Type u} [CommRing Q] [Algebra A Q] {n : ℕ}
    (f : Fin (n+1) → P →ₐ[A] Q) : PowR n →ₐ[A] Q :=
  (CechComparison.tensor_hom_existsUnique f).choose

private theorem fold_incl {Q : Type u} [CommRing Q] [Algebra A Q] {n : ℕ}
    (f : Fin (n+1) → P →ₐ[A] Q) (i : Fin (n+1)) : (foldPower f).comp (incl n i) = f i :=
  (CechComparison.tensor_hom_existsUnique f).choose_spec.1 i

private def oneAlg :
    P ≃ₐ[A] PowR 0 :=
  AlgEquiv.ofAlgHom (incl 0 0) (foldPower fun _ ↦ AlgHom.id A P)
    (PiTensorProduct.algHom_ext fun i ↦ by
      change ((incl 0 0).comp (foldPower _)).comp (incl 0 i) = (AlgHom.id A _).comp (incl 0 i)
      rw [AlgHom.comp_assoc, fold_incl, AlgHom.comp_id, AlgHom.id_comp]
      exact congrArg (incl 0) (Fin.ext (by omega)))
    (fold_incl _ _)

private def tailAlg (n : ℕ) : PowR n →ₐ[A] PowR (n+1) := foldPower (fun i ↦ incl (n+1) i.succ)

private def splitAlg (n : ℕ) : PowR (n+1) →ₐ[A] (P ⊗[A] PowR n) :=
  foldPower (Fin.cases Algebra.TensorProduct.includeLeft
    (fun i ↦ Algebra.TensorProduct.includeRight.comp (incl n i)))

private def succAlg (n : ℕ) :
    (P ⊗[A] PowR n) ≃ₐ[A] PowR (n+1) := by
  let join := Algebra.TensorProduct.productMap (incl (n+1) 0) (tailAlg (A := A) (P := P) n)
  have jl : join.comp Algebra.TensorProduct.includeLeft = incl (n+1) 0 := Algebra.TensorProduct.productMap_left ..
  have jr : join.comp Algebra.TensorProduct.includeRight = tailAlg n := Algebra.TensorProduct.productMap_right ..
  let cut := splitAlg (A := A) (P := P) n
  have cl : cut.comp (incl (n+1) 0) = Algebra.TensorProduct.includeLeft := fold_incl _ 0
  have cr (i : Fin (n+1)) : cut.comp (incl (n+1) i.succ) = Algebra.TensorProduct.includeRight.comp (incl n i) :=
    fold_incl _ i.succ
  refine AlgEquiv.ofAlgHom join cut (PiTensorProduct.algHom_ext ?_) (Algebra.TensorProduct.ext ?_ ?_)
  · intro i
    change (join.comp cut).comp (incl (n+1) i) = (AlgHom.id A _).comp (incl (n+1) i)
    rw [AlgHom.comp_assoc, AlgHom.id_comp]
    induction i using Fin.cases with
    | zero => rw [cl, jl]
    | succ i => rw [cr, ← AlgHom.comp_assoc, jr]; exact fold_incl _ _
  · rw [AlgHom.comp_assoc, jl, cl, AlgHom.id_comp]
  · change (cut.comp join).comp Algebra.TensorProduct.includeRight = (AlgHom.id A _).comp Algebra.TensorProduct.includeRight
    rw [AlgHom.comp_assoc, jr, AlgHom.id_comp]
    apply PiTensorProduct.algHom_ext
    intro i
    change (cut.comp (foldPower _)).comp (incl n i) = _
    rw [AlgHom.comp_assoc, fold_incl]
    exact cr i
end



private def specAlg {A : DividedPowerRing.{u}} {P Q : Type u}
    [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q] (f : P →ₐ[A] Q) :
    Spec (CommRingCat.of Q) ⟶ Spec (CommRingCat.of P) := Spec.map (CommRingCat.ofHom f.toRingHom)

private theorem specAlg_comp {A : DividedPowerRing.{u}} {P Q T : Type u}
    [CommRing P] [CommRing Q] [CommRing T] [Algebra A P] [Algebra A Q] [Algebra A T]
    (f : Q →ₐ[A] T) (g : P →ₐ[A] Q) : specAlg f ≫ specAlg g = specAlg (f.comp g) :=
  (Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom)).symm

private instance specAlgEquivIso {A : DividedPowerRing.{u}} {P Q : Type u}
    [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q] (e : P ≃ₐ[A] Q) :
    IsIso (specAlg e.toAlgHom) :=
  inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))

/-- The product of a single ambient affine open in all factors of a fiber power. -/
private structure Box {E : Embedding H} {n : ℕ} (D : PowerEmbedding E n) (c : EmbeddedChart E) where
  map : Spec (CommRingCat.of ((⨂[c.A] (_ : Fin (n+1)), c.P.P))) ⟶ D.emb.Y
  [isOpen : IsOpenImmersion map]
  slot (i : Fin (n+1)) : map ≫ D.proj i = specAlg (incl (A := c.A) (P := c.P.P) n i) ≫ c.ambient

attribute [local instance] Box.isOpen

private def boxOne {E : Embedding H} [IsSeparated E.g] (c : EmbeddedChart E) :
    Box (powerOne E) c := by
  let e := oneAlg (A := c.A) (P := c.P.P)
  have : IsIso (specAlg e.toAlgHom) := specAlgEquivIso e
  exact { map := specAlg e.toAlgHom ≫ c.ambient
          isOpen := inferInstanceAs (IsOpenImmersion (specAlg e.toAlgHom ≫ c.ambient))
          slot := fun i ↦ by
            have h : i = 0 := Fin.ext (by omega)
            rw [h]
            exact Category.comp_id _ }

private theorem boxOver {E : Embedding H} {n : ℕ} {D : PowerEmbedding E n}
    {c : EmbeddedChart E} (B : Box D c) :
    B.map ≫ D.emb.g = Spec.map (CommRingCat.ofHom (algebraMap c.A ((⨂[c.A] (_ : Fin (n+1)), c.P.P)))) ≫ c.V.2.fromSpec := by
  erw [← D.proj_base 0, ← Category.assoc, B.slot, Category.assoc, c.overBase, ← Category.assoc]
  congr 1
  rw [specAlg, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (incl (A := c.A) (P := c.P.P) n 0).comp_algebraMap

section
variable {A : DividedPowerRing.{u}} {P : Type u} [CommRing P] [Algebra A P]
local notation:max "PowR" k:arg => ⨂[A] (_ : Fin ((k : ℕ) + 1)), P
private def splitSpec (n : ℕ) := specAlg (succAlg (A := A) (P := P) n).toAlgHom ≫ (pullbackSpecIso A P (PowR n)).inv

private theorem splitSpec_left (n : ℕ) : splitSpec (A := A) (P := P) n ≫ pullback.fst _ _ = specAlg (incl (n+1) 0) := by
  rw [splitSpec, Category.assoc, pullbackSpecIso_inv_fst]
  let e := succAlg (A := A) (P := P) n
  change specAlg e.toAlgHom ≫ specAlg (Algebra.TensorProduct.includeLeft : P →ₐ[A] (P ⊗[A] PowR n)) = _
  rw [specAlg_comp]
  exact congrArg specAlg (Algebra.TensorProduct.productMap_left (incl (n+1) 0) (tailAlg n))

private theorem splitSpec_right (n : ℕ) (i : Fin (n+1)) :
    splitSpec (A := A) (P := P) n ≫ pullback.snd _ _ ≫ specAlg (incl n i) = specAlg (incl (n+1) i.succ) := by
  rw [← Category.assoc, splitSpec, Category.assoc (specAlg _), pullbackSpecIso_inv_snd]
  let e := succAlg (A := A) (P := P) n
  change (specAlg e.toAlgHom ≫ specAlg Algebra.TensorProduct.includeRight) ≫ specAlg (incl n i) = _
  rw [specAlg_comp, specAlg_comp]
  exact congrArg specAlg ((congrArg (fun f ↦ AlgHom.comp f (incl n i)) (Algebra.TensorProduct.productMap_right
      (incl (n+1) 0) (tailAlg n))).trans (fold_incl _ _))
end

private def boxSucc {E : Embedding H} [IsSeparated E.g] {n : ℕ} {D : PowerEmbedding E n}
    {c : EmbeddedChart E} (B : Box D c) : Box (powerSucc D) c := by
  let Q := (⨂[c.A] (_ : Fin (n+1)), c.P.P)
  let p := Spec.map (CommRingCat.ofHom (algebraMap c.A c.P.P))
  let q := Spec.map (CommRingCat.ofHom (algebraMap c.A Q))
  let b := pullback.map p q E.g D.emb.g c.ambient B.map c.V.2.fromSpec c.overBase.symm (boxOver B).symm
  let e := succAlg (A := c.A) (P := c.P.P) n
  have : IsIso (specAlg e.toAlgHom) := specAlgEquivIso e
  have : IsOpenImmersion c.V.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec c.V.2
  let bv : Spec (CommRingCat.of c.A) ⟶ H.S.scheme := c.V.2.fromSpec
  have : IsOpenImmersion bv := IsAffineOpen.isOpenImmersion_fromSpec c.V.2
  have : IsOpenImmersion b := Scheme.pullback_map_isOpenImmersion p q E.g D.emb.g c.ambient B.map bv _ _
  let z := splitSpec (A := c.A) (P := c.P.P) n
  have : IsOpenImmersion z := inferInstanceAs (IsOpenImmersion (specAlg e.toAlgHom ≫ (pullbackSpecIso c.A c.P.P Q).inv))
  let m := z ≫ b
  refine { map := m, isOpen := inferInstanceAs (IsOpenImmersion (z ≫ b)), slot := ?_ }
  intro i
  induction i using Fin.cases with
  | zero =>
    change (z ≫ b) ≫ pullback.fst _ _ = _
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
    exact congrArg (· ≫ c.ambient) (splitSpec_left n)
  | succ i =>
    change (z ≫ b) ≫ pullback.snd _ _ ≫ D.proj i = _
    rw [Category.assoc, ← Category.assoc b, pullback.lift_snd, Category.assoc (pullback.snd p q), B.slot, ← Category.assoc (pullback.snd p q),
      ← Category.assoc z]
    exact congrArg (· ≫ c.ambient) (splitSpec_right n i)

private def boxPresentation {E : Embedding H} (c : EmbeddedChart E) (n : ℕ) : CrystalPresentation c.base where
  P := ⨂[c.A] (_ : Fin (n+1)), c.P.P
  smooth := AffineCris.tensorPower_smooth n
  π := AffineCris.tensorAugmentation c.base c.P.π n
  surjective := AffineCris.tensorAugmentation_surjective c.base c.P.π c.P.surjective n

/-- Pull back the diagonal to the product of the affine opens. Its presentation
is the tensor presentation defining the affine nerve. -/
private def boxChart {E : Embedding H} {n : ℕ} {D : PowerEmbedding E n}
    {c : EmbeddedChart E} (B : Box D c) : EmbeddedChart D.emb := by
  let P := boxPresentation c n
  have aug (i : Fin (n+1)) : P.π.comp (incl n i) = c.P.π :=
    (AffineCris.exists_tensorAugmentation c.base c.P.π n).exists.choose_spec i
  let π := specAlg (AffineCris.tensorAugmentation c.base c.P.π n)
  let u := c.U.2.fromSpec
  have : IsOpenImmersion u := IsAffineOpen.isOpenImmersion_fromSpec c.U.2
  have w : π ≫ B.map = u ≫ D.emb.j := by
    apply D.joint
    intro i
    erw [Category.assoc, B.slot, Category.assoc, D.closed_proj, ← Category.assoc]
    exact (congrArg (· ≫ c.ambient) ((specAlg_comp _ _).trans (congrArg specAlg (aug i)))).trans c.square.w
  have hf (s : PullbackCone B.map D.emb.j) :
      (s.fst ≫ specAlg (incl (A := c.A) (P := c.P.P) n 0)) ≫ c.ambient = s.snd ≫ E.j := by
    rw [Category.assoc, ← B.slot, ← Category.assoc, s.condition, Category.assoc, D.closed_proj]
  let l (s : PullbackCone B.map D.emb.j) := c.square.lift _ _ (hf s)
  have h₂ (s) : l s ≫ u = s.snd := c.square.lift_snd _ _ (hf s)
  have sq : IsPullback π u B.map D.emb.j :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk w l (fun s ↦ (cancel_mono B.map).mp (by
      erw [Category.assoc, w, ← Category.assoc, h₂, s.condition])) h₂
      (fun s m _ hm ↦ (cancel_mono u).mp (hm.trans (h₂ s).symm)))
  exact { toChart := c.toChart, P := P, ambient := B.map, ambientOpen := B.isOpen, overBase := boxOver B, square := sq }

private theorem boxProjection {E : Embedding H} {n : ℕ} {D : PowerEmbedding E n}
    {c : EmbeddedChart E} (B : Box D c) (r : ℕ) (i : Fin (n+1)) :
    (boxChart B).toAmbient r ≫ D.proj i = c.slot (⦋n⦌, op r) i := by
  change (Spec.map (CommRingCat.ofHom ((boxPresentation c n).parameterMap r)) ≫ B.map) ≫ D.proj i = _
  erw [Category.assoc, B.slot, ← Category.assoc, specAlg, ← Spec.map_comp]
  rfl

private def powerWithCharts (E : Embedding H) [IsSeparated E.g] :
    ∀ n, Σ D : PowerEmbedding E n, ∀ c : EmbeddedChart E, Box D c
  | 0 => ⟨powerOne E, boxOne⟩
  | n+1 => let D := powerWithCharts E n; ⟨powerSucc D.1, fun c ↦ boxSucc (D.2 c)⟩

open scoped Pointwise
private def ambientSpec (H : Situation.{u}) : Object H ⥤ Scheme.{u} where
  obj T := Spec (CommRingCat.of T.D.B)
  map f := Spec.map (CommRingCat.ofHom f.ring)
  map_id _ := Spec.map_id _
  map_comp f g := Spec.map_comp (CommRingCat.ofHom g.ring) (CommRingCat.ofHom f.ring)

private def closedToAmbient (T : Object H) :
    Spec Γ(H.X, T.chart.U.1) ⟶ (ambientSpec H).obj T :=
  Spec.map (CommRingCat.ofHom T.D.augmentation.toRingHom)

private theorem closedToAmbient_homeomorph (T : Object H) :
    IsHomeomorph (closedToAmbient T) := by
  apply PrimeSpectrum.isHomeomorph_comap T.D.augmentation.toRingHom
  · intro x
    obtain ⟨y, hy⟩ := T.D.surjective x
    exact ⟨1, Nat.zero_lt_one, y, hy.trans (pow_one x).symm⟩
  rw [T.D.ker_eq]
  obtain ⟨n, hn⟩ := T.factorial_bound
  intro x hx
  refine mem_nilradical.mpr ⟨n, ?_⟩
  rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx, ← Ideal.mem_bot, ← hn]
  exact Submodule.smul_mem_pointwise_smul _ _ _
    (T.D.B.dividedPowers.dpow_mem_pdFiltration_of_le le_rfl hx)

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange in
private theorem base_ideal_restrict (S : DividedPowerScheme.{u}) (V W : S.scheme.affineOpens)
    (h : W.1 ≤ V.1) :
    (sectionIdeal S.scheme.sheaf S.ideal (op V.1)).map
      (S.scheme.presheaf.map (homOfLE h).op).hom =
      sectionIdeal S.scheme.sheaf S.ideal (op W.1) := by
  let : Algebra Γ(S.scheme, V.1) Γ(S.scheme, W.1) := algebraOfLE S.scheme h
  let φ := (S.scheme.presheaf.map (homOfLE h).op).hom
  let M : S.scheme.Modules := S.ideal.toSheafOfModules
  let : M.IsQuasicoherent := S.isQuasicoherent
  let := moduleOfLE M h
  let := isScalarTowerOfLE M h
  have hM := isBaseChange_restrictₗ M W.2 V.2 h
  let I := (sectionIdeal S.scheme.sheaf S.ideal (op V.1)).map φ
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro x hx
    exact S.ideal.toSubmodule.map_mem (homOfLE h).op hx
  · intro x hx
    refine hM.inductionOn (motive := fun y : Γ(M, W.1) ↦ y.val ∈ I)
      (⟨x, hx⟩ : Γ(M, W.1)) ?_ ?_ ?_
    · intro y
      exact Ideal.mem_map_of_mem φ y.2
    · intro r y hy
      exact I.mul_mem_left r hy
    · intro y z hy hz
      exact I.add_mem hy hz

private theorem spec_map_ring_injective {R S : Type u} [CommRing R] [CommRing S]
    {f g : R →+* S} (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) :
    f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem compatible_restrict_base {A A' B : DividedPowerRing.{u}}
    {v : A →+* A'} {j : A' →+* B} (hI : A.ideal.map v = A'.ideal)
    (hv : A.dividedPowers.IsDPMorphism A'.dividedPowers v)
    (h : DividedPowerRing.IsCompatible A' B j) :
    DividedPowerRing.IsCompatible A B (j.comp v) := by
  obtain ⟨δ, hδ, hB⟩ := h
  change ∃ γ : DividedPowers (B.ideal + A.ideal.map (j.comp v)),
    A.dividedPowers.IsDPMorphism γ (j.comp v) ∧
      B.dividedPowers.IsDPMorphism γ (RingHom.id B)
  rw [← Ideal.map_map, hI]
  exact ⟨δ, hδ.comp _ hv, hB⟩

private theorem fiber_aug_parameter {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (t : ℕ) (p : P.P) :
    (P.fiber t).augmentation (P.parameterMap t p) = P.π p :=
  RingHom.congr_fun (Cris.presentation_augmentation S P.π P.surjective
    ⟨(t+1).factorial, Nat.factorial_pos _⟩ ⟨t+1, Nat.zero_lt_succ _⟩).choose_spec.1 p

private theorem fiber_factorial_bound {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (r s : ℕ) (h : r ≤ s) :
    ((s+1).factorial : (P.fiber r).B) • (P.fiber r).B.dividedPowers.pdFiltration (s+1) = ⊥ := by
  have hzero : (pdSystem (P.fiber r).B.dividedPowers).level (r+1) = ⊥ :=
    truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A (algebraMap A P.P)
      (RingHom.ker P.π.toRingHom) ⟨(r+1).factorial, Nat.factorial_pos _⟩
      ⟨r+1, Nat.zero_lt_succ _⟩
  exact le_bot_iff.mp (((pdSystem (P.fiber r).B.dividedPowers).anti
    (Nat.succ_le_succ h)).trans_eq hzero)

private theorem fiber_map_aug {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (s : ℕ)
    {C : Type u} [CommRing C] (g k : (P.fiber s).B →+* C)
    (hg : (P.fiber s).B.ideal ≤ RingHom.ker g)
    (hk : (P.fiber s).B.ideal ≤ RingHom.ker k)
    (h : g.comp (P.parameterMap s) = k.comp (P.parameterMap s)) : g = k := by
  apply RingHom.ext
  intro x
  obtain ⟨p, hp⟩ := P.surjective ((P.fiber s).augmentation x)
  have hx : x - P.parameterMap s p ∈ (P.fiber s).B.ideal := by
    rw [← (P.fiber s).ker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, fiber_aug_parameter, hp, sub_self]
  have h₁ := RingHom.mem_ker.mp (hg hx)
  have h₂ := RingHom.mem_ker.mp (hk hx)
  rw [map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((RingHom.congr_fun h p).trans h₂.symm)

private theorem geom_lift_params {E : Embedding H} (b : EmbeddedChart E) (T : Object H)
    (hv : T.chart.V.1 ≤ b.V.1) (hu : T.chart.U.1 ≤ b.U.1)
    (t : Spec (CommRingCat.of T.D.B) ⟶ E.Y)
    (hb : t ≫ E.g = Spec.map (CommRingCat.ofHom (algebraMap T.chart.A T.D.B)) ≫ T.chart.V.2.fromSpec)
    (hc : closedToAmbient T ≫ t = T.chart.U.2.fromSpec ≫ E.j) :
    ∃ p : b.P.P →+* T.D.B, Spec.map (CommRingCat.ofHom p) ≫ b.ambient = t ∧
      p.comp (algebraMap b.toChart.A b.P.P) = (algebraMap T.chart.A T.D.B).comp
        (H.S.scheme.presheaf.map (homOfLE hv).op).hom ∧
      T.D.augmentation.toRingHom.comp p = (H.X.presheaf.map (homOfLE hu).op).hom.comp b.P.π.toRingHom := by
  have hr : Set.range t ⊆ Set.range b.ambient := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (closedToAmbient_homeomorph T).bijective.surjective x
    have hy : T.chart.U.2.fromSpec y ∈ T.chart.U.1 := by
      exact T.chart.U.2.range_fromSpec.le (Set.mem_range_self y)
    have h := hu hy
    rw [embeddedOpen] at h
    exact (congrArg (fun m : Spec Γ(H.X, T.chart.U.1) ⟶ E.Y ↦ m y) hc).symm ▸ h
  let d := IsOpenImmersion.lift b.ambient t hr
  let p := (Spec.preimage d).hom
  have hd : Spec.map (CommRingCat.ofHom p) ≫ b.ambient = t := by
    change Spec.map (Spec.preimage d) ≫ b.ambient = t
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨p, hd, ?_, ?_⟩
  · apply spec_map_ring_injective
    let bv : Spec (CommRingCat.of b.toChart.A) ⟶ H.S.scheme := b.V.2.fromSpec
    let v : CommRingCat.of b.toChart.A ⟶ CommRingCat.of T.chart.A := CommRingCat.ofHom (H.S.scheme.presheaf.map (homOfLE hv).op).hom
    let ib := CommRingCat.ofHom (algebraMap b.toChart.A b.P.P)
    let ia := CommRingCat.ofHom (algebraMap T.chart.A T.D.B)
    have hb' : Spec.map ib ≫ bv = b.ambient ≫ E.g := b.overBase.symm
    have hv' : Spec.map v ≫ bv = T.chart.V.2.fromSpec := b.V.2.map_fromSpec T.chart.V.2 (homOfLE hv).op
    change Spec.map (ib ≫ CommRingCat.ofHom p) = Spec.map (v ≫ ia)
    rw [Spec.map_comp, Spec.map_comp]
    have : IsOpenImmersion bv := IsAffineOpen.isOpenImmersion_fromSpec b.V.2
    apply (cancel_mono bv).mp
    erw [Category.assoc, hb', ← Category.assoc, hd, Category.assoc, hv', hb]
  · apply spec_map_ring_injective
    let w : CommRingCat.of b.base.R ⟶ CommRingCat.of T.chart.base.R := CommRingCat.ofHom (H.X.presheaf.map (homOfLE hu).op).hom
    let πa := CommRingCat.ofHom T.D.augmentation.toRingHom
    let πb := CommRingCat.ofHom b.P.π.toRingHom
    have hw : Spec.map w ≫ b.U.2.fromSpec = T.chart.U.2.fromSpec :=
      b.U.2.map_fromSpec T.chart.U.2 (homOfLE hu).op
    change Spec.map (CommRingCat.ofHom p ≫ πa) = Spec.map (πb ≫ w)
    rw [Spec.map_comp, Spec.map_comp]
    apply (cancel_mono b.ambient).mp
    erw [Category.assoc, hd, Category.assoc, b.square.w, ← Category.assoc, hw]
    exact hc

/-- A bounded thickening with an ambient map factors uniquely through the
corresponding truncated envelope on a chart containing its closed open. -/
private theorem lift_envelope {E : Embedding H} (b : EmbeddedChart E) (s : ℕ) (X : Object H)
    (hv : X.chart.V.1 ≤ b.V.1) (hu : X.chart.U.1 ≤ b.U.1)
    (t : Spec (CommRingCat.of X.D.B) ⟶ E.Y)
    (hb : t ≫ E.g = Spec.map (CommRingCat.ofHom (algebraMap X.chart.A X.D.B)) ≫ X.chart.V.2.fromSpec)
    (hc : closedToAmbient X ≫ t = X.chart.U.2.fromSpec ≫ E.j)
    (hbound : ((s+1).factorial : X.D.B) • X.D.B.dividedPowers.pdFiltration (s+1) = ⊥) :
    ∃! f : X ⟶ b.level s, Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = t := by
  obtain ⟨p, hp, hpV, hpU⟩ := geom_lift_params b X hv hu t hb hc
  let v := (H.S.scheme.presheaf.map (homOfLE hv).op).hom
  let w := (H.X.presheaf.map (homOfLE hu).op).hom
  let A := b.toChart.A
  let B := X.D.B
  let i := algebraMap A b.P.P
  let T : CompatibleTarget A i (RingHom.ker b.P.π.toRingHom) := {
    object := B
    map := p
    carries := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change p x ∈ B.ideal
      rw [← X.D.ker_eq]
      exact (RingHom.congr_fun hpU x).trans ((congrArg w (show b.P.π x = 0 from hx)).trans (map_zero w))
    compat := hpV.symm ▸ compatible_restrict_base (base_ideal_restrict H.S b.V X.chart.V hv)
      (H.S.dividedPowers.naturality (homOfLE hv).op) X.D.compatible }
  obtain ⟨l, ⟨hl, hpd⟩, huniq⟩ := truncatedCompatibleEnvelope_existsUnique A i
    (RingHom.ker b.P.π.toRingHom) ⟨(s+1).factorial, Nat.factorial_pos _⟩
    ⟨s+1, Nat.zero_lt_succ _⟩ T hbound
  have hl' : l.comp (b.P.parameterMap s) = p := hl
  have ha : X.D.augmentation.toRingHom.comp l = w.comp (b.P.fiber s).augmentation.toRingHom := by
    apply fiber_map_aug b.P s
    · intro y hy
      change l y ∈ RingHom.ker X.D.augmentation.toRingHom
      rw [X.D.ker_eq]
      exact hpd.ideal_comp (Ideal.mem_map_of_mem l hy)
    · intro y hy
      apply RingHom.mem_ker.mpr
      exact (congrArg w (RingHom.mem_ker.mp ((b.P.fiber s).ker_eq.symm ▸ hy))).trans (map_zero _)
    · apply RingHom.ext
      intro y
      change X.D.augmentation (l (b.P.parameterMap s y)) = w ((b.P.fiber s).augmentation (b.P.parameterMap s y))
      rw [show l (b.P.parameterMap s y) = p y from RingHom.congr_fun hl' y, fiber_aug_parameter]
      exact RingHom.congr_fun hpU y
  have iff_over (k : (b.P.fiber s).B →+* B) :
      Spec.map (CommRingCat.ofHom k) ≫ b.toAmbient s = t ↔ k.comp (b.P.parameterMap s) = p := by
    change Spec.map (CommRingCat.ofHom k) ≫ (Spec.map (CommRingCat.ofHom _) ≫ b.ambient) = t ↔ _
    rw [← hp, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact ⟨spec_map_ring_injective, fun e ↦ by rw [e]⟩
  let f : X ⟶ b.level s :=
    ⟨hv, hu, l, hpd, fun x ↦ (RingHom.congr_fun hl' (i x)).trans (RingHom.congr_fun hpV x), RingHom.congr_fun ha⟩
  refine ⟨f, (iff_over l).2 hl', ?_⟩
  intro k hk
  exact Hom.ext (huniq k.ring ⟨(iff_over k.ring).1 hk, k.pd⟩)

local notation "Idx" => SimplexCategory × ℕᵒᵖ

private theorem levelOver {E : Embedding H} (a : EmbeddedChart E) (r : ℕ) :
    a.toAmbient r ≫ E.g = Spec.map (CommRingCat.ofHom (algebraMap a.A (a.P.fiber r).B)) ≫ a.V.2.fromSpec := by
  let p := CommRingCat.ofHom (a.P.parameterMap r)
  let i := CommRingCat.ofHom (algebraMap a.A a.P.P)
  let v : Spec (CommRingCat.of a.A) ⟶ H.S.scheme := a.V.2.fromSpec
  change (Spec.map p ≫ a.ambient) ≫ E.g = _ ≫ v
  exact (Category.assoc _ _ _).trans ((congrArg (Spec.map p ≫ ·) a.overBase).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (Spec.map_comp i p).symm)))

private theorem levelClosed {E : Embedding H} (a : EmbeddedChart E) (r : ℕ) :
    closedToAmbient (a.level r) ≫ a.toAmbient r = a.U.2.fromSpec ≫ E.j := by
  let p := CommRingCat.ofHom (a.P.parameterMap r)
  let q := CommRingCat.ofHom (a.P.fiber r).augmentation.toRingHom
  have he : p ≫ q = CommRingCat.ofHom a.P.π.toRingHom := CommRingCat.hom_ext (RingHom.ext (fiber_aug_parameter a.P r))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.ambient)
    ((Spec.map_comp p q).symm.trans (congrArg Spec.map he))).trans a.square.w)

private theorem levelBetween {E : Embedding H} (a b : EmbeddedChart E) (r : ℕ)
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) :
    ∃ f : a.level r ⟶ b.level r, Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r :=
  (lift_envelope b r (a.level r) hv hu (a.toAmbient r) (levelOver a r) (levelClosed a r)
    (fiber_factorial_bound a.P r r le_rfl)).exists

private theorem levelExt {E : Embedding H} {b : EmbeddedChart E} {s : ℕ} {X : Object H}
    (f g : X ⟶ b.level s)
    (h : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s =
      Spec.map (CommRingCat.ofHom g.ring) ≫ b.toAmbient s) : f = g := by
  let v := (H.S.scheme.presheaf.map (homOfLE f.baseLE).op).hom
  let a := (algebraMap X.chart.A X.D.B).comp v
  have hc : DividedPowerRing.IsCompatible b.toChart.A X.D.B a := compatible_restrict_base
    (base_ideal_restrict H.S b.V X.chart.V f.baseLE) (H.S.dividedPowers.naturality (homOfLE f.baseLE).op) X.D.compatible
  let p := CommRingCat.ofHom (b.P.parameterMap s)
  change Spec.map (CommRingCat.ofHom f.ring) ≫ Spec.map p ≫ b.ambient =
    Spec.map (CommRingCat.ofHom g.ring) ≫ Spec.map p ≫ b.ambient at h
  erw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at h
  have hp : f.ring.comp (b.P.parameterMap s) = g.ring.comp (b.P.parameterMap s) := Spec.map_injective h |> congrArg CommRingCat.Hom.hom
  have hb : (f.ring.comp (b.P.parameterMap s)).comp (algebraMap b.A b.P.P) = a := RingHom.ext f.base_comm
  exact Hom.ext (CechComparison.truncated_hom_ext (A := b.A) (U := b.P.P) (RingHom.ker b.P.π.toRingHom)
    ⟨(s+1).factorial, Nat.factorial_pos _⟩ ⟨s+1, Nat.zero_lt_succ _⟩ a hc f.ring g.ring f.pd g.pd hb hp)

private theorem sameChart {E : Embedding H} (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) :
    ∃ f : c.diagonal j ⟶ c.diagonal i, ∀ t, Spec.map (CommRingCat.ofHom f.ring) ≫ c.slot i t =
      c.slot j (g.1.toOrderHom t) := by
  obtain ⟨N, e, he⟩ := AffineCris.exists_nerve c.base c.P.π c.P.surjective
  let m := (e i).inv ≫ N.map g ≫ (e j).hom
  let f : c.diagonal j ⟶ c.diagonal i := c.toChart.fixed.map m.op
  refine ⟨f, fun t ↦ ?_⟩
  let p := CommRingCat.ofHom (AffineCris.factor c.base c.P.π c.P.surjective i.1.len i.2.unop t)
  change Spec.map (CommRingCat.ofHom m.hom.toRingHom) ≫ Spec.map p ≫ c.ambient = _
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ c.ambient) (he g t)

private def OverSlots {E : Embedding H} {a b : EmbeddedChart E} {i j : Idx}
    (g : i ⟶ j) (f : a.diagonal j ⟶ b.diagonal i) :=
  ∀ t, Spec.map (CommRingCat.ofHom f.ring) ≫ b.slot i t = a.slot j (g.1.toOrderHom t)

private theorem overSlots_id {E : Embedding H} (a : EmbeddedChart E) (i : Idx) :
    OverSlots (𝟙 i) (𝟙 (a.diagonal i)) := fun t ↦
  (congrArg (· ≫ a.slot i t) (Spec.map_id _)).trans (Category.id_comp _)

private theorem overSlots_comp {E : Embedding H} {a b c : EmbeddedChart E} {i j k : Idx}
    {g : i ⟶ j} {h : j ⟶ k} {f : b.diagonal j ⟶ c.diagonal i} {d : a.diagonal k ⟶ b.diagonal j}
    (hf : OverSlots g f) (hd : OverSlots h d) : OverSlots (g ≫ h) (d ≫ f) := by
  intro t
  exact (congrArg (· ≫ c.slot i t) (Spec.map_comp (CommRingCat.ofHom f.ring) (CommRingCat.ofHom d.ring))).trans
    ((Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) (hf t)).trans (hd _)))

/-- Restriction of charts and substitution of tensor factors determine the
crystalline arrow uniquely, even when only the closed opens are nested. -/
private theorem diagArrow {E : Embedding H} [IsSeparated E.g] (a b : EmbeddedChart E)
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) {i j : Idx} (g : i ⟶ j) :
    ∃! f : a.diagonal j ⟶ b.diagonal i, OverSlots g f := by
  let D := (powerWithCharts E i.1.len).1
  let B := (powerWithCharts E i.1.len).2
  obtain ⟨e, he⟩ := sameChart a g
  obtain ⟨q, hq⟩ := levelBetween (boxChart (B a)) (boxChart (B b)) i.2.unop hv hu
  have hq' : OverSlots (𝟙 i) (show a.diagonal i ⟶ b.diagonal i from q) := by
    intro t
    exact (congrArg (Spec.map (CommRingCat.ofHom q.ring) ≫ ·) (boxProjection (B b) i.2.unop t).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.proj t) hq).trans (boxProjection (B a) i.2.unop t)))
  let q' : a.diagonal i ⟶ b.diagonal i := q
  have hcomp : OverSlots g (e ≫ q') := Category.id_comp g ▸ overSlots_comp hq' he
  refine ⟨e ≫ q', hcomp, fun f hf ↦ ?_⟩
  apply levelExt (b := boxChart (B b)) (s := i.2.unop) (X := a.diagonal j)
  apply D.joint
  intro t
  exact (Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) (boxProjection (B b) i.2.unop t)).trans
    ((hf t).trans ((hcomp t).symm.trans ((congrArg (Spec.map _ ≫ ·) (boxProjection (B b) i.2.unop t).symm).trans
      (Category.assoc _ _ _).symm))))

section
variable {A : DividedPowerRing.{u}} {S : CrisBase A} (X : Cris S) [Algebra.FiniteType A S.R]
private theorem zeroRelations : X.alternatingRelations 0 = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨ω, ⟨i, _⟩, rfl⟩
  exact Fin.elim0 i
private def formZero : X.forms 0 ≃ₗ[X.B] X.B :=
  ((X.alternatingRelations 0).quotEquivOfEqBot (zeroRelations X)).trans
    (PiTensorProduct.isEmptyEquiv (R := X.B) (s := fun _ : Fin 0 ↦ X.Omega) (Fin 0))
private theorem formZero_wedge (ω : Fin 0 → X.Omega) : formZero X (X.wedge ω) = 1 := by
  exact (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) ω)
end

private theorem coeffZero {E : Embedding H} (F : Crystal H) (c : EmbeddedChart E) (r : ℕ) :
    ∃ e : (localComplex F c r).X 0 ≃+ ((coefficients H).obj F).obj (op (c.level r)),
      ∀ m z, e (localForm F c r 0 m z) = m := by
  let X := c.P.fiber r
  let M := (fixedCrystal F c.toChart).value X
  let e := (TensorProduct.congr (LinearEquiv.refl X.B M) (formZero X)).trans (TensorProduct.rid X.B M)
  refine ⟨e.toAddEquiv, fun m z ↦ ?_⟩
  change (TensorProduct.rid X.B M) (m ⊗ₜ[X.B] formZero X (X.wedge _)) = m
  rw [formZero_wedge]
  exact (TensorProduct.rid_tmul (show M from m) (1 : X.B)).trans (one_smul X.B _)

/-- Degree zero in the linear tensor tower evaluates to the coefficient module
on the truncated envelope, compatibly with base scalars and restriction. -/
private theorem fixedSheaf {E : Embedding H} [IsAffine H.S.scheme] (F : Crystal H) (r : ℕ) :
    ∃ (P : TopCat.Sheaf (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) H.X.carrier)
      (v : ∀ c : EmbeddedChart E, P.obj.obj (op c.U.1) ≃+ ((coefficients H).obj F).obj (op (c.level r))),
      (∀ c (a : Γ(H.S.scheme, ⊤)) m, v c (a • m) =
        (show (rings H).obj (op (c.level r)) from algebraMap c.A (c.P.fiber r).B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • v c m) ∧
      ∀ (a b : EmbeddedChart E) (f : a.level r ⟶ b.level r),
        Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r →
        ∀ m, v a (P.obj.map (homOfLE f.openLE).op m) = ((coefficients H).obj F).map f.op (v b m) := by
  obtain ⟨D⟩ := tensorTower_exists E
  obtain ⟨L⟩ := linearRealization_exists D F
  obtain ⟨e, hs⟩ := L.laws.tensor
  let P := (L.levels.obj (op r)).X 0
  let K := ((D.diagram.obj F).obj (op r)).X 0
  let e₀ := (HomologicalComplex.eval _ (ComplexShape.up ℕ) 0).mapIso (e.app (op r))
  let eval (c : EmbeddedChart E) := sheafToPresheaf (Opens.grothendieckTopology H.X.carrier) AddCommGrpCat.{u+1} ⋙
    (CategoryTheory.evaluation _ _).obj (op c.U.1)
  let readLift (c : EmbeddedChart E) : P.obj.obj (op c.U.1) ≃+ ULift.{u+1} (K.obj.obj (op c.U.1)) :=
    ((eval c).mapIso e₀).addCommGroupIsoToAddEquiv
  let loc (c : EmbeddedChart E) :=
    ((HomologicalComplex.eval _ (ComplexShape.up ℕ) 0).mapIso (D.chartIso F c r)).addCommGroupIsoToAddEquiv
  let cz (c : EmbeddedChart E) := (coeffZero F c r).choose
  let v (c : EmbeddedChart E) := (readLift c).trans (AddEquiv.ulift.trans ((loc c).trans (cz c)))
  have gen (c : EmbeddedChart E) (m) (z : Fin 0 → _) :
      (v c).symm m = (((e.inv.app (op r)).f 0).hom.app (op c.U.1))
        (ULift.up ((D.chartIso F c r).inv.f 0 (localForm F c r 0 m z))) := by
    have h : (cz c).symm m = localForm F c r 0 m z := ((cz c).symm_apply_eq).mpr
      ((coeffZero F c r).choose_spec m z).symm
    exact congrArg (fun y ↦ (readLift c).symm (ULift.up ((loc c).symm y))) h
  refine ⟨P, v, ?_, ?_⟩
  · intro c a x
    obtain ⟨m, rfl⟩ := (v c).symm.surjective x
    rw [(v c).apply_symm_apply]
    apply (v c).symm.injective
    rw [(v c).symm_apply_apply, gen c m Fin.elim0, gen c _ Fin.elim0]
    exact (hs c r 0 a m Fin.elim0).symm
  · intro a b f hf x
    have rest := D.laws.restrict_form F a b le_rfl f hf 0 (v b x) Fin.elim0
    have idmap : (D.diagram.obj F).map (homOfLE (le_refl r)).op = 𝟙 _ := (D.diagram.obj F).map_id _
    dsimp only at rest
    rw [idmap] at rest
    let hread := ConcreteCategory.congr_hom (e₀.hom.hom.naturality (homOfLE f.openLE).op) x
    change (readLift a) (P.obj.map _ x) = ULift.up (K.obj.map _ ((readLift b x).down)) at hread
    change cz a (loc a ((readLift a (P.obj.map _ x)).down)) = _
    rw [hread]
    have inp : (D.chartIso F b r).inv.f 0 (localForm F b r 0 (v b x) Fin.elim0) = ((readLift b) x).down := by
      change (loc b).symm (localForm F b r 0 (v b x) Fin.elim0) = _
      rw [← (cz b).symm_apply_eq.mpr ((coeffZero F b r).choose_spec _ _).symm]
      exact (congrArg (loc b).symm ((cz b).symm_apply_apply _)).trans ((loc b).symm_apply_apply _)
    change (loc a) (K.obj.map _ ((D.chartIso F b r).inv.f 0 _)) = _ at rest
    rw [inp] at rest
    exact (congrArg (cz a) rest).trans ((coeffZero F a r).choose_spec _ _)

private structure SlotValue (E : Embedding H) (F : Crystal H) (i : Idx) where
  P : TopCat.Sheaf (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) H.X.carrier
  v (c : EmbeddedChart E) : P.obj.obj (op c.U.1) ≃+ ((coefficients H).obj F).obj (op (c.diagonal i))
  smul (c : EmbeddedChart E) (a : Γ(H.S.scheme, ⊤)) m : v c (a • m) =
    (show (rings H).obj (op (c.diagonal i)) from baseSection (c.diagonal i) a) • v c m
  restrict {a b : EmbeddedChart E} (f : a.diagonal i ⟶ b.diagonal i) (hf : OverSlots (𝟙 i) f) (m) :
    v a (P.obj.map (homOfLE f.openLE).op m) = ((coefficients H).obj F).map f.op (v b m)

private def slotValue {E : Embedding H} [IsSeparated E.g] [IsAffine H.S.scheme]
    (F : Crystal H) (i : Idx) : SlotValue E F i := by
  let D := (powerWithCharts E i.1.len).1
  let B := (powerWithCharts E i.1.len).2
  let A (c : EmbeddedChart E) := boxChart (B c)
  let r := i.2.unop
  let datum := fixedSheaf (E := D.emb) F r
  let P := datum.choose
  let v := datum.choose_spec.choose
  obtain ⟨hs, hr⟩ := datum.choose_spec.choose_spec
  refine ⟨P, fun c ↦ v (A c), fun c ↦ hs (A c), ?_⟩
  intro a b f hf m
  apply hr (A a) (A b) (show (A a).level r ⟶ (A b).level r from f) _ m
  apply D.joint
  intro t
  exact (Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) (boxProjection (B b) r t)).trans
    ((hf t).trans (boxProjection (B a) r t).symm))

section
variable {E : Embedding H} [IsSeparated E.g] {F : Crystal H}
private def slotStep (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) : c.diagonal j ⟶ c.diagonal i :=
  (diagArrow c c le_rfl le_rfl g).choose
private theorem slotStep_over (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) : OverSlots g (slotStep c g) :=
  (diagArrow c c le_rfl le_rfl g).choose_spec.1

private def slotApp (D : (i : Idx) → SlotValue E F i) (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) :
    (D i).P.obj.obj (op c.U.1) ⟶ (D j).P.obj.obj (op c.U.1) :=
  let f := slotStep c g
  let Q := (coefficients H).obj F
  let h := Q.presheaf.map f.op
  ModuleCat.ofHom {
    toAddHom := ((D j).v c).symm.toAddMonoidHom.comp (h.hom.comp ((D i).v c).toAddMonoidHom)
    map_smul' a m := by
      apply ((D j).v c).injective
      change (D j).v c (((D j).v c).symm (Q.map f.op ((D i).v c (a • m)))) =
        (D j).v c (a • ((D j).v c).symm (Q.map f.op ((D i).v c m)))
      erw [AddEquiv.apply_symm_apply, (D i).smul, (D j).smul, AddEquiv.apply_symm_apply, Q.map_smul]
      exact congrArg (fun r : (rings H).obj (op (c.diagonal j)) ↦ r • (show Q.obj (op (c.diagonal j)) from Q.map f.op ((D i).v c m))) (baseSection_map f a) }

private theorem slotApp_read (D : (i : Idx) → SlotValue E F i) (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) m :
    (D j).v c (slotApp D c g m) = ((coefficients H).obj F).map (slotStep c g).op ((D i).v c m) :=
  ((D j).v c).apply_symm_apply _

private theorem coeffComp {T U V : Object H} (f : T ⟶ U) (g : U ⟶ V) (m) :
    ((coefficients H).obj F).map f.op (((coefficients H).obj F).map g.op m) =
      ((coefficients H).obj F).map (f ≫ g).op m :=
  (ConcreteCategory.congr_hom (((coefficients H).obj F).presheaf.map_comp g.op f.op) m).symm

private theorem slotLaw (D : (i : Idx) → SlotValue E F i) {a b : EmbeddedChart E} {i j : Idx} (g : i ⟶ j)
    (f : a.diagonal j ⟶ b.diagonal i) (hf : OverSlots g f) (m) :
    (D j).v a ((D j).P.obj.map (homOfLE f.openLE).op (slotApp D b g m)) =
      ((coefficients H).obj F).map f.op ((D i).v b m) := by
  obtain ⟨q, hq, _⟩ := diagArrow a b f.baseLE f.openLE (𝟙 j)
  have he : q ≫ slotStep b g = f := (diagArrow a b f.baseLE f.openLE g).unique
    (by simpa only [Category.comp_id] using overSlots_comp (slotStep_over b g) hq) hf
  let Q := (coefficients H).obj F
  have h₁ := (D j).restrict (a := a) (b := b) q hq (slotApp D b g m)
  have h₂ := congrArg (fun y ↦ Q.presheaf.map q.op y) (slotApp_read D b g m)
  have h₃ := coeffComp (F := F) q (slotStep b g) ((D i).v b m)
  have h₄ := congrArg (fun d : a.diagonal j ⟶ b.diagonal i ↦ Q.presheaf.map d.op ((D i).v b m)) he
  exact h₁.trans (h₂.trans (h₃.trans h₄))

private theorem slotNatural (D : (i : Idx) → SlotValue E F i) {a b : EmbeddedChart E} (hV : a.V.1 ≤ b.V.1) (hU : a.U.1 ≤ b.U.1)
    {i j : Idx} (g : i ⟶ j) (m) :
    slotApp D a g ((D i).P.obj.map (homOfLE hU).op m) = (D j).P.obj.map (homOfLE hU).op (slotApp D b g m) := by
  obtain ⟨q, hq, _⟩ := diagArrow a b hV hU (𝟙 i)
  have he : OverSlots g (slotStep a g ≫ q) := Category.id_comp g ▸ overSlots_comp (a := a) (b := a) (c := b) hq (slotStep_over a g)
  apply ((D j).v a).injective
  let d := slotStep a g
  have h₁ := slotApp_read D a g ((D i).P.obj.map (homOfLE hU).op m)
  have h₂ := congrArg (fun y ↦ ((coefficients H).obj F).presheaf.map d.op y) ((D i).restrict q hq m)
  have h₃ := coeffComp (F := F) d q ((D i).v b m)
  have h₄ := slotLaw D (a := a) (b := b) g (d ≫ q) he m
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

/-- Descend the crystalline substitution maps from embedded charts to X. -/
private def slotSheafMap (D : (i : Idx) → SlotValue E F i) {i j : Idx} (g : i ⟶ j) : (D i).P ⟶ (D j).P :=
  let a : (chartOpens E).op ⋙ (D i).P.obj ⟶ (chartOpens E).op ⋙ (D j).P.obj := {
    app c := slotApp D c.unop g
    naturality {_ _} f := ModuleCat.hom_ext (LinearMap.ext (fun m ↦
      slotNatural D (leOfHom f.unop).1 (leOfHom ((chartOpens E).map f.unop)) g m)) }
  ⟨Functor.IsCoverDense.restrictHomEquivHom (G := chartOpens E) (ℱ' := (D j).P) a⟩

private theorem slotSheafMap_app (D : (i : Idx) → SlotValue E F i) {i j : Idx} (g : i ⟶ j) (c : EmbeddedChart E) :
    (slotSheafMap D g).hom.app (op c.U.1) = slotApp D c g :=
  NatTrans.congr_app ((Functor.IsCoverDense.restrictHomEquivHom
    (G := chartOpens E) (ℱ := (D i).P.obj) (ℱ' := (D j).P)).left_inv _) (op c)

private theorem slotMap_ext {P Q : TopCat.Sheaf (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) H.X.carrier}
    {a b : P ⟶ Q} (h : ∀ c : EmbeddedChart E, a.hom.app (op c.U.1) = b.hom.app (op c.U.1)) : a = b := by
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := chartOpens E) (ℱ' := Q)).symm.injective
  exact NatTrans.ext (funext fun c ↦ h c.unop)

/-- Assemble the fixed-index sheaves by the unique crystalline maps over all slots. -/
private def assembleTower (D : (i : Idx) → SlotValue E F i) : DiagonalTower E F := by
  let Q := (coefficients H).obj F
  let P : Idx ⥤ TopCat.Sheaf (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) H.X.carrier := {
    obj i := (D i).P
    map g := slotSheafMap D g
    map_id i := by
      apply slotMap_ext (E := E)
      intro c
      rw [slotSheafMap_app]
      ext x
      apply ((D i).v c).injective
      have h : slotStep c (𝟙 i) = 𝟙 _ := (diagArrow c c le_rfl le_rfl (𝟙 i)).unique (slotStep_over c (𝟙 i)) (overSlots_id c i)
      exact (slotApp_read D c _ x).trans ((congrArg (fun f ↦ Q.presheaf.map f ((D i).v c x)) (congrArg Quiver.Hom.op h)).trans
        (ConcreteCategory.congr_hom (Q.presheaf.map_id _) _))
    map_comp {i j k} g h := by
      apply slotMap_ext (E := E)
      intro c
      change (slotSheafMap D (g ≫ h)).hom.app _ = (slotSheafMap D g).hom.app _ ≫ (slotSheafMap D h).hom.app _
      rw [slotSheafMap_app, slotSheafMap_app, slotSheafMap_app]
      ext x
      apply ((D k).v c).injective
      have he := (diagArrow c c le_rfl le_rfl (g ≫ h)).unique (slotStep_over c (g ≫ h))
        (overSlots_comp (slotStep_over c g) (slotStep_over c h))
      change (D k).v c (slotApp D c (g ≫ h) x) = (D k).v c (slotApp D c h (slotApp D c g x))
      rw [slotApp_read, slotApp_read, slotApp_read, coeffComp, he] }
  refine ⟨⟨P⟩, fun c i ↦ (D i).v c, fun c i ↦ (D i).smul c, ?_⟩
  intro a b i j g f hf m
  change (D j).v a ((D j).P.obj.map _ ((slotSheafMap D g).hom.app _ m)) = _
  erw [slotSheafMap_app D g b]
  exact slotLaw D g f hf m

end

end DiagonalConstruction

/-- Paper: GB Remark 6.3.5, p. 42. The diagonal towers in the separated
affine-base case exist with the stated scalar and restriction maps. -/
theorem diagonalTower_exists [IsAffine H.S.scheme] (E : Embedding H) [IsSeparated E.g]
    (F : Crystal H) : Nonempty (DiagonalTower E F) :=
  ⟨DiagonalConstruction.assembleTower (fun i ↦ DiagonalConstruction.slotValue F i)⟩

-- Diagonal chart comparisons
section
open scoped Simplicial Pointwise
local notation "Idx" => SimplexCategory × ℕᵒᵖ
variable {E : Embedding H}
open DiagonalConstruction
attribute [local instance] ModuleCat.hasLimitsOfShape

/-- The crystalline map implementing a substitution of factors together
with an inclusion of closed opens is characterized by its projections. -/
theorem diagonal_substitution [IsSeparated E.g] (a b : EmbeddedChart E)
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) {i j : Idx} (g : i ⟶ j) :
    ∃! f : a.diagonal j ⟶ b.diagonal i,
      ∀ t, Spec.map (CommRingCat.ofHom f.ring) ≫ b.slot i t = a.slot j (g.1.toOrderHom t) :=
  diagArrow a b hv hu g

/-- The diagonal objects on a fixed embedded chart form a cosimplicial
tower in the opposite of the global crystalline site. -/
@[expose] def chartNerve [IsSeparated E.g] (c : EmbeddedChart E) : Idx ⥤ (Object H)ᵒᵖ where
  obj i := op (c.diagonal i)
  map g := (diagonal_substitution c c le_rfl le_rfl g).choose.op
  map_id i := by
    apply congrArg Quiver.Hom.op
    apply (diagonal_substitution c c le_rfl le_rfl (𝟙 i)).unique
      (diagonal_substitution c c le_rfl le_rfl (𝟙 i)).choose_spec.1
    intro t
    exact (congrArg (· ≫ c.slot i t) (Spec.map_id _)).trans (Category.id_comp _)
  map_comp {i j k} g h := by
    apply congrArg Quiver.Hom.op
    apply (diagonal_substitution c c le_rfl le_rfl (g ≫ h)).unique
      (diagonal_substitution c c le_rfl le_rfl (g ≫ h)).choose_spec.1
    intro t
    let f := diagonal_substitution c c le_rfl le_rfl g
    let d := diagonal_substitution c c le_rfl le_rfl h
    exact (congrArg (· ≫ c.slot i t) (Spec.map_comp
      (CommRingCat.ofHom f.choose.ring) (CommRingCat.ofHom d.choose.ring))).trans
        ((Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) (f.choose_spec.1 t)).trans
          (d.choose_spec.1 _)))

open CechComparison

/-- The canonical morphism between two fixed-chart tensor envelopes. -/
@[expose] def fixedLevelSub (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) :
    (AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop) ⟶ (AffineCris.level c.base c.P.π c.P.surjective j.1.len j.2.unop) :=
  let N := AffineCris.exists_nerve c.base c.P.π c.P.surjective
  (N.choose_spec.choose i).inv ≫ N.choose.map g ≫ (N.choose_spec.choose j).hom

/-- The canonical morphism between two fixed-chart tensor envelopes. -/
private def levelSub (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) :
    (AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop) ⟶ (AffineCris.level c.base c.P.π c.P.surjective j.1.len j.2.unop) :=
  fixedLevelSub c g

/-- On a fixed chart the Čech nerve is obtained by applying the chart
functor directly to the affine nerve. Separatedness is unnecessary. -/
@[expose] def fixedNerve (c : EmbeddedChart E) : Idx ⥤ (Object H)ᵒᵖ where
  obj i := op (c.diagonal i)
  map g := (c.toChart.fixed.map (fixedLevelSub c g).op).op
  map_id i := by
    have h : fixedLevelSub c (𝟙 i) = 𝟙 _ := by
      dsimp only [fixedLevelSub]
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
    rw [h, op_id, CategoryTheory.Functor.map_id, op_id]
    rfl
  map_comp {i j k} g h := by
    have he : fixedLevelSub c (g ≫ h) = fixedLevelSub c g ≫ fixedLevelSub c h := by
      dsimp only [fixedLevelSub]
      erw [Functor.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [he, op_comp, Functor.map_comp, op_comp]
    rfl

/-- The fixed-chart nerve has surjective ring maps in the precision direction. -/
theorem fixedNerve_surjective (c : EmbeddedChart E) (q : SimplexCategory) (n : ℕ) :
    let g : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
    Function.Surjective (((fixedNerve c).map g).unop.ring) := by
  intro g
  have h := nerve_precision_step c.P.π c.P.surjective q n
  change Function.Surjective ((levelSub c g).hom.toRingHom)
  change (levelSub c g).hom.toRingHom = _ at h
  rw [h]
  exact Ideal.Quotient.factor_surjective _

private theorem fixedSub [IsSeparated E.g] (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) :
    (diagonal_substitution c c le_rfl le_rfl g).choose = c.toChart.fixed.map (levelSub c g).op := by
  apply (diagonal_substitution c c le_rfl le_rfl g).unique (diagonal_substitution c c le_rfl le_rfl g).choose_spec.1
  intro t
  let p := CommRingCat.ofHom (AffineCris.factor c.base c.P.π c.P.surjective i.1.len i.2.unop t)
  change Spec.map (CommRingCat.ofHom (levelSub c g).hom.toRingHom) ≫ Spec.map p ≫ c.ambient = _
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ c.ambient)
    ((AffineCris.exists_nerve c.base c.P.π c.P.surjective).choose_spec.choose_spec g t)

/-- Successive precision maps are quotient maps of the compatible envelope. -/
theorem diagonal_surjective [IsSeparated E.g] (c : EmbeddedChart E) (q : SimplexCategory) (n : ℕ) :
    let g : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
    Function.Surjective (diagonal_substitution c c le_rfl le_rfl g).choose.ring := by
  intro g
  rw [fixedSub]
  have h := nerve_precision_step c.P.π c.P.surjective q n
  change Function.Surjective ((levelSub c g).hom.toRingHom)
  change (levelSub c g).hom.toRingHom = _ at h
  rw [h]
  exact Ideal.Quotient.factor_surjective _

end

section
open scoped Simplicial
open CechComparison
local notation "Idx" => SimplexCategory × ℕᵒᵖ
attribute [local instance] ModuleCat.hasLimitsOfShape
variable {E : Embedding H} [IsSeparated E.g]
variable {C : Type (u+1)} [Category.{u} C]

private theorem whole_bijective {A : DividedPowerRing.{u}} {S : CrisBase A} (X Z : Cris S) :
    Function.Bijective (AffineCris.whole.map (X := X) (Y := Z)) := by
  constructor
  · exact fun _ _ e ↦ Cris.Hom.ext (congrArg (fun f ↦ f.unop.ring) e)
  · intro f
    have h : f.unop.closed = AlgHom.id _ _ := (AlgHom.comp_id _).symm.trans f.unop.over
    let g : X ⟶ Z := ⟨f.unop.ring, f.unop.pd, f.unop.comm.trans (by rw [h]; rfl)⟩
    exact ⟨g, Quiver.Hom.unop_inj (CechComparison.hom_eq_of_ring_eq rfl)⟩

omit [IsSeparated E.g] in
private theorem fixed_arrows (c : EmbeddedChart E) (T : Object H)
    (hv : T.chart.V.1 ≤ c.V.1) (hu : T.chart.U.1 ≤ c.U.1) :
    let N := AffineCris.nerve c.base c.P.π c.P.surjective
    ∃ (Z : AffineCris c.base) (e : ∀ i, (T ⟶ c.diagonal i) ≃ (N.obj i ⟶ op Z)),
      ∀ {i j : Idx} (g : i ⟶ j) (f : T ⟶ c.diagonal j),
        e i (f ≫ ((fixedNerve c).map g).unop) = N.map g ≫ e j f := by
  intro N
  obtain ⟨Z, p, hp⟩ := c.toChart.represent T hv hu
  let L := (AffineCris.exists_nerve c.base c.P.π c.P.surjective).choose
  let d := AffineCris.nerveIsoLevel c.base c.P.π c.P.surjective
  let a (i : Idx) : ((AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop) ⟶ Z) ≃ (T ⟶ c.diagonal i) :=
    Equiv.ofBijective (fun g ↦ p ≫ c.toChart.fixed.map g.op)
      ((Function.bijective_iff_existsUnique _).mpr (hp _))
  let b (i : Idx) : ((AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop) ⟶ Z) ≃ (N.obj i ⟶ AffineCris.whole.obj Z) :=
    ((d i).homCongr (Iso.refl Z)).symm.trans
      (Equiv.ofBijective _ (whole_bijective (L.obj i) Z))
  refine ⟨(AffineCris.whole.obj Z).unop, fun i ↦ (a i).symm.trans (b i), ?_⟩
  intro i j g f
  obtain ⟨v, rfl⟩ := (a j).surjective f
  have he : a j v ≫ ((fixedNerve c).map g).unop =
      a i (levelSub c g ≫ v) := by
    change (p ≫ c.toChart.fixed.map v.op) ≫ c.toChart.fixed.map (levelSub c g).op = p ≫ c.toChart.fixed.map _
    erw [Category.assoc, op_comp, Functor.map_comp]
  erw [he]
  change b i ((a i).symm (a i _)) = N.map g ≫ b j ((a j).symm (a j v))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have b_eq (i : Idx) (v : (AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop) ⟶ Z) : b i v = AffineCris.whole.map ((d i).hom ≫ v) :=
    congrArg AffineCris.whole.map (congrArg ((d i).hom ≫ ·) (Category.comp_id v))
  rw [b_eq, b_eq]
  change _ = AffineCris.whole.map (L.map g) ≫ _
  erw [← AffineCris.whole.map_comp]
  apply congrArg AffineCris.whole.map
  change (d i).hom ≫ ((d i).inv ≫ L.map g ≫ (d j).hom) ≫ v = _
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

private theorem represent_arrows (c : EmbeddedChart E) (T : Object H)
    (hv : T.chart.V.1 ≤ c.V.1) (hu : T.chart.U.1 ≤ c.U.1) :
    let N := AffineCris.nerve c.base c.P.π c.P.surjective
    ∃ (Z : AffineCris c.base) (e : ∀ i, (T ⟶ c.diagonal i) ≃ (N.obj i ⟶ op Z)),
      ∀ {i j : Idx} (g : i ⟶ j) (f : T ⟶ c.diagonal j),
        e i (f ≫ (diagonal_substitution c c le_rfl le_rfl g).choose) = N.map g ≫ e j f := by
  obtain ⟨Z, e, h⟩ := fixed_arrows c T hv hu
  refine ⟨Z, e, fun g f ↦ ?_⟩
  rw [fixedSub]
  exact h g f

omit [IsSeparated E.g] in
private theorem cech_of_chart_arrows (c : EmbeddedChart E) (N : Idx ⥤ C)
    (Z : C → AffineCris c.base)
    (t : ∀ i X, (N.obj i ⟶ X) ≃ ((AffineCris.nerve c.base c.P.π c.P.surjective).obj i ⟶ op (Z X)))
    (ht : ∀ {i j} (g : i ⟶ j) {X} (f : N.obj j ⟶ X),
      t i X (N.map g ≫ f) = (AffineCris.nerve c.base c.P.π c.P.surjective).map g ≫ t j X f)
    {A : DividedPowerRing.{u}} (Q : C ⥤ ModuleCat.{u+1} A) [Injective Q] :
    ∃ s : (CochainComplex.single₀ _).obj (limit Q) ⟶ (AffineCris.cechAlexander _).obj (N ⋙ Q),
      QuasiIso s ∧ ∀ n, s.f 0 ≫ limit.π ((Functor.curry.obj (N ⋙ Q)).obj ⦋0⦌) n =
        limit.π Q (N.obj (⦋0⦌, n)) := by
  let HN : PresentationTuples N := {
    Lift := fun X ↦ LiftSet c.base c.P.π (Z X)
    point X := (liftSet_nonempty c.base c.P.π c.P.surjective (Z X)).some
    tuple {i X} f := liftTuple c.base c.P.π c.P.surjective (t i X f)
    injective {i X} := (liftTuple_injective c.base c.P.π c.P.surjective (Z X)).comp (t i X).injective
    map {i j} g {X} f k := by
      rw [ht g f]
      exact liftTuple_map c.base c.P.π c.P.surjective g _ k
    bound X := (liftTuple_eventually_surjective c.base c.P.π c.P.surjective (Z X)).choose
    surjective X q := ((liftTuple_eventually_surjective c.base c.P.π c.P.surjective (Z X)).choose_spec
      q _ le_rfl).comp (t _ X).surjective }
  exact ⟨columnAugmentation N Q, column_of_injective HN Q,
    fun n ↦ by rw [column_zero]; exact globalToPrecision_π N Q _ n⟩

omit [IsSeparated E.g] in
/-- Paper: GB Lemma 6.3.2(i), p. 39. On the category of thickenings over
a chart, the augmentation of an injective presheaf is a quasi-isomorphism.
The indexing category may record the inclusion into the chart separately. -/
theorem fixed_cech_injective (c : EmbeddedChart E)
    (N : Idx ⥤ C) (T : C → Object H)
    (hv : ∀ X, (T X).chart.V.1 ≤ c.V.1) (hu : ∀ X, (T X).chart.U.1 ≤ c.U.1)
    (r : ∀ i X, (N.obj i ⟶ X) ≃ (T X ⟶ c.diagonal i))
    (hr : ∀ {i j} (g : i ⟶ j) {X} (f : N.obj j ⟶ X),
      r i X (N.map g ≫ f) = r j X f ≫ ((fixedNerve c).map g).unop)
    {A : DividedPowerRing.{u}} (Q : C ⥤ ModuleCat.{u+1} A) [Injective Q] :
    ∃ s : (CochainComplex.single₀ _).obj (limit Q) ⟶ (AffineCris.cechAlexander _).obj (N ⋙ Q),
      QuasiIso s ∧ ∀ n, s.f 0 ≫ limit.π ((Functor.curry.obj (N ⋙ Q)).obj ⦋0⦌) n =
        limit.π Q (N.obj (⦋0⦌, n)) := by
  choose Z e he using fun X ↦ fixed_arrows c (T X) (hv X) (hu X)
  let L := AffineCris.nerve c.base c.P.π c.P.surjective
  let t (i : Idx) (X : C) : (N.obj i ⟶ X) ≃ (L.obj i ⟶ op (Z X)) := (r i X).trans (e X i)
  exact cech_of_chart_arrows c N Z t (fun {_ _} g {X} f ↦
    (congrArg (e X _) (hr g f)).trans (he X g _)) Q

/-- Paper: GB Lemma 6.3.2(i), p. 39. On the category of thickenings over
a chart, the augmentation of an injective presheaf is a quasi-isomorphism.
The indexing category may record the inclusion into the chart separately. -/
theorem diagonal_cech_injective (c : EmbeddedChart E)
    (N : Idx ⥤ C) (T : C → Object H)
    (hv : ∀ X, (T X).chart.V.1 ≤ c.V.1) (hu : ∀ X, (T X).chart.U.1 ≤ c.U.1)
    (r : ∀ i X, (N.obj i ⟶ X) ≃ (T X ⟶ c.diagonal i))
    (hr : ∀ {i j} (g : i ⟶ j) {X} (f : N.obj j ⟶ X),
      r i X (N.map g ≫ f) = r j X f ≫ (diagonal_substitution c c le_rfl le_rfl g).choose)
    {A : DividedPowerRing.{u}} (Q : C ⥤ ModuleCat.{u+1} A) [Injective Q] :
    ∃ s : (CochainComplex.single₀ _).obj (limit Q) ⟶ (AffineCris.cechAlexander _).obj (N ⋙ Q),
      QuasiIso s ∧ ∀ n, s.f 0 ≫ limit.π ((Functor.curry.obj (N ⋙ Q)).obj ⦋0⦌) n =
        limit.π Q (N.obj (⦋0⦌, n)) := by
  choose Z e he using fun X ↦ represent_arrows c (T X) (hv X) (hu X)
  let L := AffineCris.nerve c.base c.P.π c.P.surjective
  let t (i : Idx) (X : C) : (N.obj i ⟶ X) ≃ (L.obj i ⟶ op (Z X)) := (r i X).trans (e X i)
  exact cech_of_chart_arrows c N Z t (fun {_ _} g {X} f ↦
    (congrArg (e X _) (hr g f)).trans (he X g _)) Q

end

section
open CechComparison
attribute [local instance] ModuleCat.hasLimitsOfShape
variable {A : DividedPowerRing.{u}} {C : Type (u+1)} [Category.{u} C]
variable {J : GrothendieckTopology C} [HasSheafify J (ModuleCat.{u+1} A)]
private local instance precisionLimits : HasLimits (ModuleCat.{u+1} A) := ModuleCat.hasLimits


private theorem difference_surjective (D : ℕᵒᵖ ⥤ (ModuleCat.{u+1} A))
    (hs : ∀ n : ℕ, Function.Surjective (D.map (homOfLE (Nat.le_succ n)).op)) :
    Epi D.towerDifference := by
  apply difference_epi_of_surjective
  intro y
  let x : ∀ n : ℕ, D.obj (op n) :=
    Nat.rec 0 (fun n v ↦ (hs n (v - y n)).choose)
  refine ⟨x, funext (fun n ↦ ?_)⟩
  exact congrArg (x n - ·) ((hs n (x n - y n)).choose_spec) |>.trans (sub_sub_cancel _ _)

/-- Paper: GB Lemma 6.3.2(i), p. 39. For a tower of monomorphisms of
site objects, a sectionwise resolution remains a resolution after taking
the precision limit if coefficient sections restrict surjectively. -/
theorem precision_resolution (N : ℕᵒᵖ ⥤ Cᵒᵖ)
    (hn : ∀ n : ℕ, Epi (N.map (homOfLE (Nat.le_succ n)).op))
    (S : Sheaf J (ModuleCat.{u+1} A)) (I : InjectiveResolution S)
    (hs : ∀ n : ℕ, Function.Surjective (S.obj.map (N.map (homOfLE (Nat.le_succ n)).op)))
    (h : ∀ X : Cᵒᵖ, QuasiIso (((sheafToPresheaf J (ModuleCat.{u+1} A) ⋙ (evaluation _ _).obj X).mapHomologicalComplex upN).map I.ι)) :
    let P := sheafToPresheaf J (ModuleCat.{u+1} A) ⋙ (Functor.whiskeringLeft _ _ _).obj N ⋙ lim
    QuasiIso ((P.mapHomologicalComplex upN).map I.ι) := by
  let E := sheafToPresheaf J (ModuleCat.{u+1} A) ⋙ (Functor.whiskeringLeft _ _ _).obj N
  let f := (E.mapHomologicalComplex upN).map I.ι
  have : QuasiIso f := (HomologicalComplex.quasiIso_iff_evaluation _).2 fun n ↦ h (N.obj n)
  have := module_exact_countable_products (A := A)
  apply limit_quasiIso f
  · intro i
    cases i with
    | zero => exact difference_surjective (N ⋙ S.obj) hs
    | succ i =>
      apply difference_surjective
      intro n
      have hz := ((evaluation _ _).obj (op n)).map_isZero (E.map_isZero
        (HomologicalComplex.isZero_single_obj_X upN 0 S (i+1) (Nat.succ_ne_zero i)))
      exact fun y ↦ ⟨0, (map_zero _).trans (ModuleCat.isZero_iff_subsingleton.mp hz |>.elim 0 y)⟩
  · intro i
    let Q := sheafToPresheaf J (ModuleCat.{u+1} A)
    have : Q.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
    have : Injective (I.cocomplex.X i).obj := Q.injective_obj_of_injective (I.injective i)
    apply difference_surjective (N ⋙ (I.cocomplex.X i).obj)
    intro n
    have := hn n
    have := injective_map_epi (I.cocomplex.X i).obj (N.map (homOfLE (Nat.le_succ n)).op)
    exact (ModuleCat.epi_iff_surjective ((I.cocomplex.X i).obj.map (N.map (homOfLE (Nat.le_succ n)).op))).mp inferInstance

end


section
open DiagonalConstruction
open scoped Pointwise
local notation "Idx" => SimplexCategory × ℕᵒᵖ


/-- Around each point of the source, one can first shrink the target into
a given neighbourhood of the closed point, then pull that restriction back
to a principal neighbourhood in the source. -/
theorem Object.restrict_around {W T : Object H} (f : W ⟶ T) (p : PrimeSpectrum W.D.B) :
    ∃ x : H.X, x ∈ W.chart.U.1 ∧ ∀ U : H.X.Opens, x ∈ U →
      ∃ (V : Object H) (g : V ⟶ T), IsRestriction g ∧ V.chart.U.1 ≤ U ∧
        PrimeSpectrum.comap f.ring p ∈ Set.range (PrimeSpectrum.comap g.ring) ∧
        ∃ (Z : Object H) (l : Z ⟶ W) (k : Z ⟶ V), IsRestriction l ∧
          p ∈ Set.range (PrimeSpectrum.comap l.ring) ∧ k ≫ g = l ≫ f := by
  obtain ⟨q, rfl⟩ := (closedToAmbient_homeomorph W).surjective p
  let x := W.chart.U.2.fromSpec q
  have hx : x ∈ W.chart.U.1 := W.chart.U.2.range_fromSpec.le (Set.mem_range_self q)
  refine ⟨x, hx, fun U hu ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := T.chart.U.2.exists_basicOpen_le (⟨x, hu⟩ : U) (f.openLE hx)
  obtain ⟨b, rfl⟩ := T.D.surjective a
  have basic {X : Object H} (h : X ⟶ T) (y : Spec Γ(H.X, X.chart.U.1)) :
      PrimeSpectrum.comap h.ring (closedToAmbient X y) ∈ PrimeSpectrum.basicOpen b ↔
        X.chart.U.2.fromSpec y ∈ H.X.basicOpen (T.D.augmentation b) := by
    let m := H.X.presheaf.map (homOfLE h.openLE).op
    have v : Spec.map m ≫ T.chart.U.2.fromSpec = X.chart.U.2.fromSpec :=
      T.chart.U.2.map_fromSpec X.chart.U.2 _
    rw [← v]
    refine Iff.trans ?_ (SetLike.ext_iff.mp
      (T.chart.U.2.fromSpec_preimage_basicOpen (T.D.augmentation b)) (Spec.map m y)).symm
    change X.D.augmentation (h.ring b) ∉ PrimeSpectrum.asIdeal y ↔ m (T.D.augmentation b) ∉ PrimeSpectrum.asIdeal y
    rw [h.aug_comm]
    rfl
  obtain ⟨V, g, hg, hr, _, hk⟩ := T.principal b
  have hp := (basic f q).mpr hxa
  refine ⟨V, g, hg, ?_, hr.symm ▸ hp, ?_⟩
  · intro y hy
    obtain ⟨z, rfl⟩ := V.chart.U.2.range_fromSpec.ge hy
    exact ha ((basic g z).mp (hr.le (Set.mem_range_self _)))
  · obtain ⟨Z, l, hl, hlr, ha', _⟩ := W.principal (f.ring b)
    let := l.ring.toAlgebra
    have : IsLocalization.Away (f.ring b) Z.D.B := ha'
    obtain ⟨k, he⟩ := hk Z (l ≫ f) (IsLocalization.Away.algebraMap_isUnit (S := Z.D.B) _)
    exact ⟨Z, l, k, hl, hlr.symm ▸ (show closedToAmbient W q ∈
      PrimeSpectrum.basicOpen (f.ring b) from hp), he⟩

private theorem over_level {E : Embedding H} {b : EmbeddedChart E} {r : ℕ}
    {X : Object H} (f : X ⟶ b.level r) :
    let t := (ambientSpec H).map f ≫ b.toAmbient r
    t ≫ E.g = Spec.map (CommRingCat.ofHom (algebraMap X.chart.A X.D.B)) ≫ X.chart.V.2.fromSpec ∧
    closedToAmbient X ≫ t = X.chart.U.2.fromSpec ≫ E.j := by
  let v := H.S.scheme.presheaf.map (homOfLE f.baseLE).op
  let i := CommRingCat.ofHom (algebraMap X.chart.A X.D.B)
  let j := CommRingCat.ofHom (algebraMap b.A (b.P.fiber r).B)
  let w := H.X.presheaf.map (homOfLE f.openLE).op
  let p := CommRingCat.ofHom (b.P.fiber r).augmentation.toRingHom
  let q := CommRingCat.ofHom X.D.augmentation.toRingHom
  have e : j ≫ CommRingCat.ofHom f.ring = v ≫ i :=
    CommRingCat.hom_ext (RingHom.ext f.base_comm)
  have d : CommRingCat.ofHom f.ring ≫ q = p ≫ w :=
    CommRingCat.hom_ext (RingHom.ext f.aug_comm)
  have ev : Spec.map v ≫ b.V.2.fromSpec = X.chart.V.2.fromSpec :=
    b.V.2.map_fromSpec X.chart.V.2 _
  have ew : Spec.map w ≫ b.U.2.fromSpec = X.chart.U.2.fromSpec :=
    b.U.2.map_fromSpec X.chart.U.2 _
  let l := CommRingCat.ofHom f.ring
  have h₁ : Spec.map l ≫ Spec.map j = Spec.map i ≫ Spec.map v :=
    (Spec.map_comp j l).symm.trans ((congrArg Spec.map e).trans (Spec.map_comp v i))
  have h₂ : Spec.map q ≫ Spec.map l = Spec.map w ≫ Spec.map p :=
    (Spec.map_comp l q).symm.trans ((congrArg Spec.map d).trans (Spec.map_comp p w))
  constructor
  · exact (Category.assoc (Spec.map l) (b.toAmbient r) E.g).trans
      ((congrArg (Spec.map l ≫ ·) (levelOver b r)).trans
        ((Category.assoc (Spec.map l) (Spec.map j) b.V.2.fromSpec).symm.trans
          ((congrArg (· ≫ b.V.2.fromSpec) h₁).trans
            ((Category.assoc _ _ _).trans (congrArg (Spec.map i ≫ ·) ev)))))
  · exact (Category.assoc (Spec.map q) (Spec.map l) (b.toAmbient r)).symm.trans
      ((congrArg (· ≫ b.toAmbient r) h₂).trans ((Category.assoc _ _ _).trans
        ((congrArg (Spec.map w ≫ ·) (levelClosed b r)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.j) ew)))))

private theorem levelOpen {E : Embedding H} {a b : EmbeddedChart E} {r : ℕ}
    (f : a.level r ⟶ b.level r) (h : (ambientSpec H).map f ≫ b.toAmbient r = a.toAmbient r) :
    Mono f ∧ ∀ {X : Object H} (g : X ⟶ b.level r), IsRestriction g →
      X.chart.V.1 ≤ a.V.1 → X.chart.U.1 ≤ a.U.1 → ∃ l, l ≫ f = g := by
  constructor
  · constructor
    intro X p q e
    apply levelExt (b := a) (s := r)
    have d := congrArg (ambientSpec H).map e
    erw [Functor.map_comp, Functor.map_comp] at d
    change (ambientSpec H).map p ≫ a.toAmbient r = (ambientSpec H).map q ≫ a.toAmbient r
    rw [← h]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.toAmbient r) d).trans
      (Category.assoc _ _ _))
  · intro X g hg hv hu
    have hb := congrArg (Ideal.map g.ring) (fiber_factorial_bound b.P r r le_rfl)
    erw [Ideal.map_pointwise_smul, map_natCast, g.pd.map_pdFiltration_eq hg.2, Ideal.map_bot] at hb
    obtain ⟨l, hl⟩ := (lift_envelope a r X hv hu _ (over_level g).1 (over_level g).2 hb).exists
    refine ⟨l, levelExt (b := b) (s := r) _ _ ?_⟩
    change (ambientSpec H).map (l ≫ f) ≫ b.toAmbient r = _
    erw [Functor.map_comp, Category.assoc, h]
    exact hl

/-- Paper: GB §6.3, p. 38. The restriction between two truncations only
requires containment on the closed and base opens. -/
theorem envelope_restriction {E : Embedding H} (a b : EmbeddedChart E)
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) {r s : ℕ} (h : r ≤ s) :
    ∃! f : a.level r ⟶ b.level s, Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r :=
  lift_envelope b s (a.level r) hv hu (a.toAmbient r) (levelOver a r) (levelClosed a r)
    (fiber_factorial_bound a.P r s h)

/-- At fixed precision, restrictions are monic and lift open restrictions
supported inside the smaller chart, without separatedness of the ambient. -/
theorem envelope_open {E : Embedding H} {a b : EmbeddedChart E} {r : ℕ}
    (f : a.level r ⟶ b.level r) (h : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r) :
    Mono f ∧ ∀ {X : Object H} (g : X ⟶ b.level r), IsRestriction g →
      X.chart.V.1 ≤ a.V.1 → X.chart.U.1 ≤ a.U.1 → ∃ l, l ≫ f = g :=
  levelOpen f h

/-- The substitution for a chart inclusion is monic. Every open restriction
of its target supported inside the smaller chart factors through it. -/
theorem diagonal_chart_open {E : Embedding H} [IsSeparated E.g] {a b : EmbeddedChart E}
    {i : Idx} (f : a.diagonal i ⟶ b.diagonal i)
    (hf : ∀ t, Spec.map (CommRingCat.ofHom f.ring) ≫ b.slot i t = a.slot i t) :
    Mono f ∧ ∀ {X : Object H} (g : X ⟶ b.diagonal i), IsRestriction g →
      X.chart.V.1 ≤ a.V.1 → X.chart.U.1 ≤ a.U.1 → ∃ l, l ≫ f = g := by
  let D := (powerWithCharts E i.1.len).1
  let B := (powerWithCharts E i.1.len).2
  apply levelOpen (a := boxChart (B a)) (b := boxChart (B b)) (r := i.2.unop) f
  apply D.joint
  intro t
  erw [Category.assoc, boxProjection, boxProjection]
  exact hf t

end

section
variable {E : Embedding H}
open scoped Simplicial
open CechComparison DiagonalConstruction
local notation "Idx" => SimplexCategory × ℕᵒᵖ

/-- The tensor substitutions on one chart respect the ambient projections. -/
theorem fixedNerve_slot (c : EmbeddedChart E) {i j : Idx} (g : i ⟶ j) (t) :
    Spec.map (CommRingCat.ofHom ((fixedNerve c).map g).unop.ring) ≫ c.slot i t =
      c.slot j (g.1.toOrderHom t) := by
  let p := CommRingCat.ofHom (AffineCris.factor c.base c.P.π c.P.surjective i.1.len i.2.unop t)
  change Spec.map (CommRingCat.ofHom (fixedLevelSub c g).hom.toRingHom) ≫ Spec.map p ≫ c.ambient = _
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ c.ambient)
    ((AffineCris.exists_nerve c.base c.P.π c.P.surjective).choose_spec.choose_spec g t)

private theorem diagonal_arrow_ext (c : EmbeddedChart E) (i : Idx) (r : ℕ)
    (f g : c.level r ⟶ c.diagonal i)
    (h : ∀ t, Spec.map (CommRingCat.ofHom f.ring) ≫ c.slot i t =
      Spec.map (CommRingCat.ofHom g.ring) ≫ c.slot i t) : f = g := by
  let L := AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop
  let map (u : c.level r ⟶ c.diagonal i) : L.B →ₐ[c.A] (c.P.fiber r).B := {
    __ := u.ring
    commutes' := by
      intro x
      refine (u.base_comm x).trans ?_
      exact congrArg (algebraMap c.A (c.P.fiber r).B)
        (ConcreteCategory.congr_hom (H.S.scheme.presheaf.map_id (op c.V.1)) x) }
  apply Hom.ext
  apply congrArg AlgHom.toRingHom (show map f = map g from ?_)
  apply level_hom_ext c.base c.P.π c.P.surjective i.1.len i.2.unop
    (c.P.fiber r).compatible (map f) (map g) f.pd g.pd
  intro t
  have ht := h t
  unfold EmbeddedChart.slot at ht
  erw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at ht
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ht)

/-- The diagonal of a fixed chart lifts to the tensor envelope. This also
characterizes the lift after lowering the source precision. -/
theorem envelope_diagonal (c : EmbeddedChart E) (i : Idx) (r : ℕ) (h : r ≤ i.2.unop) :
    ∃! f : c.level r ⟶ c.diagonal i, ∀ t,
      Spec.map (CommRingCat.ofHom f.ring) ≫ c.slot i t = c.toAmbient r := by
  let p : c.P.P →ₐ[c.A] (c.P.fiber r).B := { __ := c.P.parameterMap r, commutes' := fun _ ↦ rfl }
  obtain ⟨g, hg, hcomm, hfac⟩ := extend_level c.base c.P.π c.P.surjective i.1.len i.2.unop
    (c.P.fiber r) (AlgHom.id _ _) (fiber_factorial_bound _ _ _ h) (fun _ ↦ p)
    (fun _ ↦ AlgHom.ext (fiber_aug_parameter c.P r))
  let m : AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop ⟶ c.P.fiber r :=
    ⟨g, hg, hcomm.trans (AlgHom.id_comp _)⟩
  let f : c.level r ⟶ c.diagonal i := c.toChart.fixed.map m.op
  have hf (t) : Spec.map (CommRingCat.ofHom f.ring) ≫ c.slot i t = c.toAmbient r := by
    unfold EmbeddedChart.slot
    erw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a) ≫ c.ambient) (hfac t)
  exact ⟨f, hf, fun b hb ↦ diagonal_arrow_ext c i r b f (fun t ↦ (hb t).trans (hf t).symm)⟩

/-- The projection to any slot factors uniquely through the corresponding
truncated envelope, also after increasing the target precision. -/
theorem envelope_slot (c : EmbeddedChart E) (i : Idx) (t : Fin (i.1.len+1)) (s : ℕ) (h : i.2.unop ≤ s) :
    ∃! f : c.diagonal i ⟶ c.level s,
      Spec.map (CommRingCat.ofHom f.ring) ≫ c.toAmbient s = c.slot i t := by
  let X := AffineCris.level c.base c.P.π c.P.surjective i.1.len i.2.unop
  let p := CommRingCat.ofHom (AffineCris.factor c.base c.P.π c.P.surjective i.1.len i.2.unop t)
  apply lift_envelope c s (c.diagonal i) le_rfl le_rfl (c.slot i t)
  · let v : Spec (CommRingCat.of c.A) ⟶ H.S.scheme := c.V.2.fromSpec
    let j := CommRingCat.ofHom (algebraMap c.A c.P.P)
    let k := CommRingCat.ofHom (algebraMap c.A X.B)
    have he : j ≫ p = k := CommRingCat.hom_ext
      ((tensorToLevel c.base c.P.π c.P.surjective i.1.len i.2.unop).comp
        (PiTensorProduct.singleAlgHom t)).comp_algebraMap
    change (Spec.map p ≫ c.ambient) ≫ E.g = _ ≫ v
    exact (Category.assoc _ _ _).trans ((congrArg (Spec.map p ≫ ·) c.overBase).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ((Spec.map_comp j p).symm.trans
        (congrArg Spec.map he)))))
  · let q := CommRingCat.ofHom X.augmentation.toRingHom
    have he : p ≫ q = CommRingCat.ofHom c.P.π.toRingHom :=
      CommRingCat.hom_ext (level_factor_over c.base c.P.π c.P.surjective _ _ t)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.ambient)
      ((Spec.map_comp p q).symm.trans (congrArg Spec.map he))).trans c.square.w)
  · have hzero : (pdSystem X.B.dividedPowers).level (i.2.unop+1) = ⊥ :=
      truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot c.A _
        (RingHom.ker (AffineCris.tensorAugmentation c.base c.P.π i.1.len).toRingHom)
        ⟨(i.2.unop+1).factorial, Nat.factorial_pos _⟩ ⟨i.2.unop+1, Nat.zero_lt_succ _⟩
    exact le_bot_iff.mp (((pdSystem X.B.dividedPowers).anti (Nat.succ_le_succ h)).trans_eq hzero)

end

namespace BasisComplex
section
variable [LocallyOfFiniteType H.f]
attribute [local instance] finiteType

/-- Paper: GB (6.2.3), p. 33. The crystalline forms as abelian sheaves,
in the universe used for global sections on the crystalline basis. -/
@[expose] def abelian (H : Situation.{u}) [LocallyOfFiniteType H.f] :
    Crystal H ⥤ CochainComplex (Sheaf (zariski H) AddCommGrpCat.{u+1}) ℕ where
  obj F := {
    X k := ⟨_, Presheaf.isSheaf_comp_of_isSheaf _ _ AddCommGrpCat.uliftFunctor.{u+1,u} (isSheaf F k)⟩
    d i j := ⟨{
      app T := AddCommGrpCat.uliftFunctor.map ((((diagram H).obj F).obj T).d i j)
      naturality T U f := (AddCommGrpCat.uliftFunctor.map_comp _ _).symm.trans
        ((congrArg AddCommGrpCat.uliftFunctor.map ((((diagram H).obj F).map f).comm i j)).trans
          (AddCommGrpCat.uliftFunctor.map_comp _ _)) }⟩
    shape i j h := by
      ext T x
      exact congrArg (fun m ↦ ULift.up (m x.down)) (show
        ConcreteCategory.hom ((((diagram H).obj F).obj T).d i j) = 0 from
        congrArg ConcreteCategory.hom ((((diagram H).obj F).obj T).shape i j h))
    d_comp_d' i j k _ _ := by
      ext T x
      exact congrArg ULift.up (ConcreteCategory.congr_hom
        ((((diagram H).obj F).obj T).d_comp_d i j k) x.down) }
  map v := {
    f k := ⟨{
      app T := AddCommGrpCat.uliftFunctor.map ((((diagram H).map v).app T).f k)
      naturality T U f := (AddCommGrpCat.uliftFunctor.map_comp _ _).symm.trans
        ((congrArg AddCommGrpCat.uliftFunctor.map
          (HomologicalComplex.congr_hom (((diagram H).map v).naturality f) k)).trans
          (AddCommGrpCat.uliftFunctor.map_comp _ _)) }⟩
    comm' i j _ := by
      ext T x
      exact congrArg ULift.up (ConcreteCategory.congr_hom ((((diagram H).map v).app T).comm i j) x.down) }
  map_id F := by
    ext k T x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (NatTrans.congr_app ((diagram H).map_id F) T) k) x.down)
  map_comp v w := by
    ext k T x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (NatTrans.congr_app ((diagram H).map_comp v w) T) k) x.down)

@[instance_reducible] private def actionModule (F : Crystal H) (k : ℕ) (T : Object H) :
    Module Γ(H.S.scheme, ⊤) ((value F T).X k) :=
  let M := ((fixedCrystal F T.chart).deRhamComplex T.D).X k
  @Module.compHom _ _ M _ _ M.isModule _
    (H.S.scheme.presheaf.map (homOfLE le_top : T.chart.V.1 ⟶ ⊤).op).hom

private theorem action_form (F : Crystal H) (T : Object H) (k : ℕ) (a : Γ(H.S.scheme, ⊤)) m z :
    (actionModule F k T).smul a (form F T k m z) =
      form F T k ((show (rings H).obj (op T) from baseSection T a) • m) z :=
  (TensorProduct.smul_tmul' (R := T.D.B) (show T.D.B from baseSection T a)
    (show (fixedCrystal F T.chart).value T.D from m) (T.D.wedge fun i ↦ T.D.d (z i))).symm

private theorem action_restrict (F : Crystal H) {T U : Object H} (f : T ⟶ U)
    (k : ℕ) (x : Γ(H.S.scheme, ⊤)) (m) :
    (restrict F f).f k ((actionModule F k U).smul x m) =
      (actionModule F k T).smul x ((restrict F f).f k m) := by
  let t := ((restrict F f).f k).hom
  let μ (c : Object H) := @Module.toAddMonoidEnd _ _ _ _ (actionModule F k c) x
  suffices ht : t.comp (μ U) = (μ T).comp t from DFunLike.congr_fun ht m
  apply addHom_ext F U k
  intro n z
  change (restrict F f).f k ((actionModule F k U).smul x (form F U k n z)) =
    (actionModule F k T).smul x ((restrict F f).f k (form F U k n z))
  erw [action_form, restrict_form, restrict_form, action_form F T k x _ _]
  apply congrArg (fun n' ↦ form F T k n' (f.ring ∘ z))
  refine (((coefficients H).obj F).map_smul f.op (baseSection U x) n).trans ?_
  exact congrArg (fun t : (rings H).obj (op T) ↦ t •
    (show ((coefficients H).obj F).obj (op T) from ((coefficients H).obj F).map f.op n))
    (baseSection_map f x)

private def action (F : Crystal H) (k : ℕ) :
    Γ(H.S.scheme, ⊤) →+* CategoryTheory.End (((abelian H).obj F).X k).obj :=
  liftAction (actionOfModules ((diagram H).obj F ⋙ HomologicalComplex.eval _ upN k)
    (fun T ↦ actionModule F k T.unop) (fun f a m ↦ action_restrict F f.unop k a m))

/-- Paper: GB Proposition 6.3.3, p. 41. The same complex of crystalline
forms with its action of the global base ring. -/
def linear (F : Crystal H) :
    CochainComplex (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ℕ :=
  linearComplex ((abelian H).obj F) (action F) (by
    intro i j r
    ext T x
    let c := T.unop.chart
    let a : c.A := H.S.scheme.presheaf.map (homOfLE le_top).op r
    let m : ((fixedCrystal F c).deRhamComplex T.unop.D).X i := x.down
    exact congrArg ULift.up (map_smul
      (((fixedCrystal F c).deRhamComplex T.unop.D).d i j).hom a m))

/-- Read the linear complex in the chosen affine chart. -/
def linearRead (F : Crystal H) (T : Object H) (k : ℕ) :
    (value F T).X k ≃+ ((linear F).X k).obj.obj (op T) :=
  AddEquiv.ulift.symm

theorem linearRead_wedge_scalar (F : Crystal H) (T : Object H) (k : ℕ) (a : Γ(H.S.scheme, ⊤)) m ω :
    linearRead F T k (wedge F T k ((show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • m) ω) =
      a • linearRead F T k (wedge F T k m ω) :=
  congrArg ULift.up (TensorProduct.smul_tmul' (R := T.D.B) (show T.D.B from baseSection T a)
    (show (fixedCrystal F T.chart).value T.D from m) (T.D.wedge ω))

theorem linearRead_map (F : Crystal H) {T W : Object H} (f : T ⟶ W) (k : ℕ) x :
    ((linear F).X k).obj.map f.op (linearRead F W k x) =
      linearRead F T k ((restrict F f).f k x) := by
  exact Eq.refl _

theorem linearRead_scalar (F : Crystal H) (T : Object H) (k : ℕ) (a : Γ(H.S.scheme, ⊤)) m z :
    linearRead F T k (form F T k ((show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • m) z) =
      a • linearRead F T k (form F T k m z) :=
  congrArg ULift.up (action_form F T k a m z).symm

theorem linearRead_d (F : Crystal H) (T : Object H) (k : ℕ) (x) :
    linearRead F T (k+1) ((value F T).d k (k+1) x) =
      ((linear F).d k (k+1)).hom.app (op T) (linearRead F T k x) := by
  exact Eq.refl _

theorem linearRead_restrict (F : Crystal H) {T W : Object H} (f : T ⟶ W) (k : ℕ) m z :
    ((linear F).X k).obj.map f.op (linearRead F W k (form F W k m z)) =
      linearRead F T k (form F T k (((coefficients H).obj F).map f.op m) (f.ring ∘ z)) :=
  congrArg ULift.up (restrict_form F f k m z)

/-- Degree zero is generated freely by the empty exterior product. -/
theorem degree_zero (F : Crystal H) (T : Object H) :
    ∃ e : (value F T).X 0 ≃+ ((coefficients H).obj F).obj (op T),
      ∀ m z, e (form F T 0 m z) = m := by
  let X := T.D
  let M := (fixedCrystal F T.chart).value X
  let e := (TensorProduct.congr (LinearEquiv.refl X.B M)
    (DiagonalConstruction.formZero X)).trans (TensorProduct.rid X.B M)
  refine ⟨e.toAddEquiv, fun m z ↦ ?_⟩
  change (TensorProduct.rid X.B M) (m ⊗ₜ[X.B] DiagonalConstruction.formZero X (X.wedge _)) = m
  rw [DiagonalConstruction.formZero_wedge]
  exact (TensorProduct.rid_tmul (show M from m) (1 : X.B)).trans (one_smul X.B _)

end
end BasisComplex

end Masullo.GlobalCris
