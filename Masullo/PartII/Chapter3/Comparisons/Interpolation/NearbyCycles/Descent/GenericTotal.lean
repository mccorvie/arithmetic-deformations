module

public import Masullo.GeneralBases.Sec5

/-! Complete II.3.8.4.1. The augmentation of a cosimplicial family
of nonnegative complexes into its simple complex. This generalizes the
construction of Part I, §3.2.1 to abelian coefficients in any universe. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic

open CategoryTheory Limits AlgebraicTopology HomologicalComplex₂ Preadditive
open scoped Simplicial
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] AffineCris.cochainSigns

variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
    {K : CochainComplex V ℕ} {D E : SimplexCategory ⥤ CochainComplex V ℕ}

/-- Take alternating cofaces in the
cosimplicial direction. The second degree is the coefficient degree. -/
@[expose] public def doubleComplex (D : SimplexCategory ⥤ CochainComplex V ℕ) :
    HomologicalComplex₂ V upN upN :=
  (alternatingCofaceMapComplex _).obj D

/-- The simple complex in the first
quadrant with vertical sign `(-1)^p` in cosimplicial degree `p`. -/
@[expose] public def totalCochains (V : Type*) [Category* V] [Abelian V] [HasCountableCoproducts V] :
    (SimplexCategory ⥤ CochainComplex V ℕ) ⥤ CochainComplex V ℕ :=
  alternatingCofaceMapComplex _ ⋙ totalFunctor _ upN upN upN

variable (a : (Functor.const SimplexCategory).obj K ⟶ D)

private theorem aug_closed :
    a.app ⦋0⦌ ≫ (doubleComplex D).d 0 1 = 0 := by
  have eq (i : Fin 2) : a.app ⦋0⦌ ≫ D.map (SimplexCategory.δ i) = a.app ⦋1⦌ :=
    (a.naturality (SimplexCategory.δ i)).symm.trans (Category.id_comp _)
  have hd : (doubleComplex D).d 0 1 = AlternatingCofaceMapComplex.objD D 0 :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD D) 0
  rw [hd]
  change a.app ⦋0⦌ ≫ AlternatingCofaceMapComplex.objD D 0 = 0
  have hsum := Fin.sum_univ_two (fun i : Fin 2 ↦ (-1 : ℤ) ^ i.val • D.map (SimplexCategory.δ i))
  unfold AlternatingCofaceMapComplex.objD CosimplicialObject.δ
  erw [hsum]
  simp only [Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, comp_add, comp_neg,
    eq, add_neg_cancel]

private theorem aug_closed_f (q : ℕ) :
    (a.app ⦋0⦌).f q ≫ ((doubleComplex D).flip.X q).d 0 1 = 0 :=
  congrArg (fun f => f.f q) (aug_closed a)

/-- The horizontal augmentation in one coefficient degree. -/
public def rowAugmentation (q : ℕ) :
    (CochainComplex.single₀ V).obj (K.X q) ⟶ (doubleComplex D).flip.X q :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(a.app ⦋0⦌).f q, aug_closed_f a q⟩

/-- In cosimplicial degree zero the row map is the original cochain component. -/
public theorem rowAugmentation_f_zero (q : ℕ) :
    (rowAugmentation a q).f 0 = (a.app ⦋0⦌).f q :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def rowMap :
    ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj K ⟶
      (doubleComplex D).flip where
  f := rowAugmentation a
  comm' := by
    rintro p _ rfl
    apply HomologicalComplex.from_single_hom_ext
    change (rowAugmentation a p ≫ (doubleComplex D).flip.d p (p+1)).f 0 =
      ((CochainComplex.single₀ _).map (K.d p (p+1)) ≫ rowAugmentation a (p+1)).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, rowAugmentation_f_zero,
      rowAugmentation_f_zero, CochainComplex.single₀_map_f_zero]
    exact (a.app ⦋0⦌).comm p (p+1)

private theorem edge_d (B : HomologicalComplex₂ V upN upN) (q : ℕ) :
    B.ιTotal upN 0 q q (Nat.zero_add q) ≫ (B.total upN).d q (q+1) =
      (B.d 0 1).f q ≫ B.ιTotal upN 1 q (q+1) (Nat.add_comm _ _) +
        (B.X 0).d q (q+1) ≫ B.ιTotal upN 0 (q+1) (q+1) (Nat.zero_add _) := by
  rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel 0 1 from rfl) q (q+1) (Nat.add_comm _ _),
    B.d₂_eq upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _)]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ (0 : ℕ)) • _ = _
  rw [pow_zero, one_smul, one_smul]

/-- The actual edge cochain map of an
augmented diagram, with no choice of a map in the derived category. -/
public def totalAugmentation : K ⟶ (totalCochains V).obj D :=
  CochainComplex.ofHom
    (fun q => (a.app ⦋0⦌).f q ≫ (doubleComplex D).ιTotal upN 0 q q (Nat.zero_add q))
    (fun q => by
      have h : (a.app ⦋0⦌).f q ≫ ((doubleComplex D).d 0 1).f q = 0 := aug_closed_f a q
      have hh : (a.app ⦋0⦌).f q ≫ ((doubleComplex D).X 0).d q (q+1) =
          K.d q (q+1) ≫ (a.app ⦋0⦌).f (q+1) := (a.app ⦋0⦌).comm q (q+1)
      symm
      erw [Category.assoc, edge_d (doubleComplex D), comp_add, ← Category.assoc, h,
        zero_comp, zero_add, ← Category.assoc, hh, Category.assoc]
      rfl)

/-- Descent degree by degree in the
coefficients suffices for descent of the complex. -/
public theorem totalAugmentation_quasiIso (h : ∀ q, QuasiIso (rowAugmentation a q)) :
    QuasiIso (totalAugmentation a) := by
  apply AffineCris.quasiIso_of_columnEdge K (B := doubleComplex D) (rowMap a) h
  intro q
  rw [show ((rowMap a).f q).f 0 = _ from rowAugmentation_f_zero a q]
  rfl

/-- The augmentation lands in the summand of outer degree zero. -/
public theorem totalAugmentation_f (q : ℕ) :
    (totalAugmentation a).f q =
      (a.app ⦋0⦌).f q ≫ (doubleComplex D).ιTotal upN 0 q q (Nat.zero_add q) := by rfl

/-- A morphism of augmented diagrams acts on the simple complexes by
the map induced by its outer components. -/
public theorem totalAugmentation_naturality {L : CochainComplex V ℕ}
    (b : (Functor.const SimplexCategory).obj L ⟶ E) (f : K ⟶ L) (g : D ⟶ E)
    (he : a ≫ g = (Functor.const SimplexCategory).map f ≫ b) :
    totalAugmentation a ≫ (totalCochains V).map g = f ≫ totalAugmentation b := by
  apply HomologicalComplex.hom_ext
  intro q
  have h : (a.app ⦋0⦌).f q ≫ (g.app ⦋0⦌).f q = f.f q ≫ (b.app ⦋0⦌).f q :=
    congrArg (fun u => u.f q) (NatTrans.congr_app he ⦋0⦌)
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    totalAugmentation_f, totalAugmentation_f, Category.assoc]
  let m : doubleComplex D ⟶ doubleComplex E := (alternatingCofaceMapComplex _).map g
  exact (congrArg (_ ≫ ·) (ιTotal_map _ _ m upN 0 q q (Nat.zero_add q))).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
