module

public import Masullo.GeneralBases.Sec5a
public import Masullo.Foundations.Completion.Module
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Masullo.GeneralBases.Sec5_Imports

/-! # Derived affine crystalline sections (GB §5 and ADI Appendix A.5)

We resolve a diagram on the product of the simplex and precision categories
before taking precision limits and alternating cofaces. This retains maps of
diagrams of complexes over A. All total complexes are in the first quadrant.
-/

public section
noncomputable section

namespace Masullo.AffineCris

open CategoryTheory CategoryTheory.Limits Crystalline Opposite AlgebraicTopology
open scoped Simplicial TensorProduct
open Preadditive HomologicalComplex₂

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ModuleCat.hasLimitsOfShape

/-- The vertical differential in a first-quadrant total complex carries sign
(-1)^p on the summand in horizontal degree p. -/
@[expose, instance_reducible] def cochainSigns : ComplexShape.TensorSigns upN where
  ε' := MonoidHom.mk' (fun i ↦ (-1 : ℤˣ) ^ i.toAdd) (by simp [pow_add])
  rel_add p q r (h : p + 1 = q) := by change p+r+1 = q+r; omega
  add_rel p q r (h : p + 1 = q) := by change r+p+1 = r+q; omega
  ε'_succ := by rintro p q rfl; simp [pow_succ]

attribute [local instance] cochainSigns

section Complexes

variable {V : Type*} [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V]

/-- Paper: GB Proposition 5.2.1, p. 28. Take the ordinary limit of each precision
tower, then the cochain complex with differential the alternating sum of cofaces.
On a map of diagrams this uses its induced maps of limits. -/
@[expose] def cechAlexander (V : Type*) [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V] :
    (Idx ⥤ V) ⥤ CochainComplex V ℕ :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim ⋙ alternatingCofaceMapComplex V

theorem cechAlexander_preservesZero : (cechAlexander V).PreservesZeroMorphisms := by
  constructor
  intro D E
  ext q
  rw [HomologicalComplex.zero_f]
  let α := (Functor.curry.map (0 : D ⟶ E)).app ⦋q⦌
  exact limit.hom_ext (fun n ↦
    (limit.map_π α n).trans (by
      rw [show α.app n = 0 from rfl, comp_zero]
      exact zero_comp.symm))

attribute [instance] cechAlexander_preservesZero

/-- Paper: ADI Proposition A.5.2.2, p. 123. Applied to an injective resolution
of the full finite-level diagram, this is Tot over Δ of the derived precision limits.
The outer degree is the resolution degree, the inner degree the Čech degree. -/
@[expose] def totalAlexander (V : Type*) [Category* V] [Abelian V] [HasLimitsOfShape ℕᵒᵖ V]
    [HasCountableCoproducts V] :
    CochainComplex (Idx ⥤ V) ℕ ⥤ CochainComplex V ℕ :=
  (cechAlexander V).mapHomologicalComplex upN ⋙
    HomologicalComplex₂.totalFunctor V upN upN upN

section

omit [HasLimitsOfShape ℕᵒᵖ V] in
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

private theorem cech_zero_d (D : Idx ⥤ V) :
    ((cechAlexander V).obj D).d 0 1 =
      lim.map ((Functor.curry.obj D).map (SimplexCategory.δ (0 : Fin 2))) -
      lim.map ((Functor.curry.obj D).map (SimplexCategory.δ (1 : Fin 2))) := by
  let C := ((Functor.whiskeringRight _ _ _).obj (lim : (ℕᵒᵖ ⥤ V) ⥤ V)).obj
    (Functor.curry.obj D)
  refine (CochainComplex.of_d (fun n ↦ C.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD C) 0).trans ?_
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • CosimplicialObject.δ C i) = _
  simp only [Fin.sum_univ_two, Fin.val_zero,
    pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, sub_eq_add_neg]
  rfl

private theorem precision_lift_map {D E : Idx ⥤ V} {W : V}
    (r : (Functor.const Idx).obj W ⟶ D) (f : D ⟶ E) (q : SimplexCategory) :
    limit.lift ((Functor.curry.obj D).obj q)
        ⟨W, Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) r⟩ ≫
        lim.map ((Functor.curry.map f).app q) =
      limit.lift ((Functor.curry.obj E).obj q)
        ⟨W, Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) (r ≫ f)⟩ := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limit.map_π, limit.lift_π_assoc, limit.lift_π]
  rfl

end

/-- Paper: ADI equation (A.5.5), p. 123. The comparison from global sections
is restriction to tensor degree zero in every precision and inclusion into the
total complex. This formula fixes the chain map for any compatible cones. -/
theorem exists_sectionEdge [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (K : CochainComplex (Idx ⥤ V) ℕ)
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K) :
    let B := ((cechAlexander V).mapHomologicalComplex upN).obj K
    ∃ f : G ⟶ (totalAlexander V).obj K, ∀ p,
      f.f p = limit.lift ((Functor.curry.obj (K.X p)).obj ⦋0⦌)
        ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (r.f p)⟩ ≫
          HomologicalComplex₂.ιTotal B upN p 0 p (Nat.add_zero p) := by
  dsimp only
  let B : HomologicalComplex₂ V upN upN := ((cechAlexander V).mapHomologicalComplex upN).obj K
  let l (p : ℕ) : G.X p ⟶ (B.X p).X 0 := limit.lift ((Functor.curry.obj (K.X p)).obj ⦋0⦌)
    ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) (r.f p)⟩
  have hh (p : ℕ) : l p ≫ (B.d p (p+1)).f 0 = G.d p (p+1) ≫ l (p+1) := by
    refine (precision_lift_map (r.f p) (K.d p (p+1)) ⦋0⦌).trans ?_
    apply limit.hom_ext
    intro n
    erw [limit.lift_π, Category.assoc, limit.lift_π]
    exact NatTrans.congr_app (r.comm p (p+1)) (⦋0⦌, n)
  have hv (p : ℕ) : l p ≫ (B.X p).d 0 1 = 0 := by
    have eq (j : Fin 2) :
        l p ≫ lim.map ((Functor.curry.obj (K.X p)).map (SimplexCategory.δ j)) =
          limit.lift ((Functor.curry.obj (K.X p)).obj ⦋1⦌)
            ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋1⦌ ℕᵒᵖ) (r.f p)⟩ := by
      apply limit.hom_ext
      intro n
      erw [Category.assoc, limit.map_π, limit.lift_π_assoc, limit.lift_π]
      exact ((r.f p).naturality (Prod.mkHom (SimplexCategory.δ j) (𝟙 n))).symm.trans (Category.id_comp _)
    have hs := comp_sub (l p)
      (lim.map ((Functor.curry.obj (K.X p)).map (SimplexCategory.δ (0 : Fin 2))))
      (lim.map ((Functor.curry.obj (K.X p)).map (SimplexCategory.δ (1 : Fin 2))))
    exact (congrArg (fun d ↦ l p ≫ d) (cech_zero_d (K.X p))).trans
      (hs.trans (sub_eq_zero.mpr ((eq 0).trans (eq 1).symm)))
  refine ⟨CochainComplex.ofHom (fun p ↦ l p ≫ B.ιTotal upN p 0 p (Nat.add_zero p))
    (fun p ↦ ?_), fun _ ↦ rfl⟩
  symm
  change (l p ≫ B.ιTotal upN p 0 p _) ≫ (B.total upN).d p (p+1) =
    G.d p (p+1) ≫ l (p+1) ≫ B.ιTotal upN (p+1) 0 (p+1) _
  rw [Category.assoc, total_ι_d B p 0 p (Nat.add_zero p) (Nat.add_zero _) (by omega),
    comp_add, ← Category.assoc (l p), hh, Category.assoc, Linear.comp_units_smul, ← Category.assoc (l p),
    hv, zero_comp, smul_zero, add_zero]

/-- Paper: ADI equation (A.5.5), p. 123. The A-linear restriction map into
the resolved Čech–Alexander totalization. -/
@[expose] def sectionEdge [HasCountableCoproducts V] (G : CochainComplex V ℕ)
    (K : CochainComplex (Idx ⥤ V) ℕ)
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K) :
    G ⟶ (totalAlexander V).obj K := (exists_sectionEdge G K r).choose

section

private theorem totalAlexander_ι_map [HasCountableCoproducts V]
    {K L : CochainComplex (Idx ⥤ V) ℕ} (b : K ⟶ L) (p q n : ℕ) (h : p + q = n) :
    let B := ((cechAlexander V).mapHomologicalComplex upN).obj K
    let C := ((cechAlexander V).mapHomologicalComplex upN).obj L
    HomologicalComplex₂.ιTotal B upN p q n h ≫ ((totalAlexander V).map b).f n =
      ((cechAlexander V).map (b.f p)).f q ≫ HomologicalComplex₂.ιTotal C upN p q n h :=
  HomologicalComplex₂.ιTotal_map _ _ ((cechAlexander V).mapHomologicalComplex upN |>.map b)
    upN p q n h

private theorem precision_lift_pre {D : Idx ⥤ V} {W W' : V} (a : W ⟶ W')
    (r : (Functor.const Idx).obj W' ⟶ D) (q : SimplexCategory) :
    a ≫ limit.lift ((Functor.curry.obj D).obj q)
        ⟨W', Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) r⟩ =
      limit.lift ((Functor.curry.obj D).obj q)
        ⟨W, Functor.whiskerLeft (Prod.sectR q ℕᵒᵖ) ((Functor.const Idx).map a ≫ r)⟩ := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limit.lift_π, limit.lift_π]
  rfl

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. For any commutative square of
restrictions to finite levels the comparison square commutes as chain maps.
Both the coefficients and the presentation diagram may vary. -/
theorem sectionEdge_natural [HasCountableCoproducts V] {G H : CochainComplex V ℕ}
    {K L : CochainComplex (Idx ⥤ V) ℕ}
    (r : ((Functor.const Idx).mapHomologicalComplex upN).obj G ⟶ K)
    (s : ((Functor.const Idx).mapHomologicalComplex upN).obj H ⟶ L)
    (a : G ⟶ H) (b : K ⟶ L)
    (comm : r ≫ b = ((Functor.const Idx).mapHomologicalComplex upN).map a ≫ s) :
    sectionEdge G K r ≫ (totalAlexander V).map b = a ≫ sectionEdge H L s := by
  have h (p : ℕ) := congrArg (fun f ↦ HomologicalComplex.Hom.f f p) comm
  ext p
  have hr := (exists_sectionEdge G K r).choose_spec p
  have hs := (exists_sectionEdge H L s).choose_spec p
  change (sectionEdge G K r).f p ≫ ((totalAlexander V).map b).f p =
    a.f p ≫ (sectionEdge H L s).f p
  rw [show (sectionEdge G K r).f p = _ from hr, show (sectionEdge H L s).f p = _ from hs]
  erw [Category.assoc, totalAlexander_ι_map b p 0 p (Nat.add_zero p),
    ← Category.assoc, ← Category.assoc (a.f p)]
  have hl := precision_lift_map (r.f p) (b.f p) ⦋0⦌
  have hp := precision_lift_pre (a.f p) (s.f p) ⦋0⦌
  let lift (t : (Functor.const Idx).obj (G.X p) ⟶ L.X p) :
      G.X p ⟶ limit ((Functor.curry.obj (L.X p)).obj ⦋0⦌) :=
    limit.lift _ ⟨G.X p, Functor.whiskerLeft (Prod.sectR ⦋0⦌ ℕᵒᵖ) t⟩
  have hc := congrArg lift (h p)
  exact congrArg (fun f ↦ f ≫ _) (hl.trans (hc.trans hp.symm))

/-- Paper: GB Proposition 5.2.1, p. 28. The ordinary Čech complex maps to
the resolution totalization by the coefficient augmentation into resolution degree zero. -/
theorem exists_coefficientEdge [HasCountableCoproducts V] (D : Idx ⥤ V)
    (K : CochainComplex (Idx ⥤ V) ℕ) (a : D ⟶ K.X 0) (ha : a ≫ K.d 0 1 = 0) :
    let B := ((cechAlexander V).mapHomologicalComplex upN).obj K
    ∃ f : (cechAlexander V).obj D ⟶ (totalAlexander V).obj K, ∀ q,
      f.f q = ((cechAlexander V).map a).f q ≫ HomologicalComplex₂.ιTotal B upN 0 q q (Nat.zero_add q) := by
  dsimp only
  let B : HomologicalComplex₂ V upN upN := ((cechAlexander V).mapHomologicalComplex upN).obj K
  let f : (cechAlexander V).obj D ⟶ B.X 0 := (cechAlexander V).map a
  have hz (q : ℕ) : f.f q ≫ (B.d 0 1).f q = 0 := by
    have h := ((cechAlexander V).map_comp a (K.d 0 1)).symm.trans
      ((congrArg (cechAlexander V).map ha).trans ((cechAlexander V).map_zero _ _))
    exact (congrArg (fun g ↦ HomologicalComplex.Hom.f g q) h).trans
      (HomologicalComplex.zero_f _ _ q)
  refine ⟨CochainComplex.ofHom (fun q ↦ f.f q ≫ B.ιTotal upN 0 q q (Nat.zero_add q))
    (fun q ↦ ?_), fun _ ↦ rfl⟩
  symm
  change (f.f q ≫ B.ιTotal upN 0 q q _) ≫ (B.total upN).d q (q+1) =
    ((cechAlexander V).obj D).d q (q+1) ≫ f.f (q+1) ≫ B.ιTotal upN 0 (q+1) (q+1) _
  rw [Category.assoc, total_ι_d B 0 q q (Nat.zero_add q) (by omega) (Nat.zero_add _),
    show ComplexShape.ε₂ upN upN upN (0, q) = 1 from rfl, one_smul, comp_add,
    ← Category.assoc (f.f q), hz, zero_comp, zero_add,
    ← Category.assoc (f.f q), ← Category.assoc (((cechAlexander V).obj D).d q (q+1)),
    ← f.comm]

/-- Paper: GB Proposition 5.2.1, p. 28. Inclusion of the augmented coefficient
complex into the resolution totalization. -/
@[expose] def coefficientEdge [HasCountableCoproducts V] (D : Idx ⥤ V)
    (K : CochainComplex (Idx ⥤ V) ℕ) (a : D ⟶ K.X 0) (ha : a ≫ K.d 0 1 = 0) :
    (cechAlexander V).obj D ⟶ (totalAlexander V).obj K :=
  (exists_coefficientEdge D K a ha).choose

/-- Paper: ADI Proposition A.5.2.2, p. 123. The ordinary-complex comparison
commutes with maps of augmented diagrams before taking cohomology. -/
theorem coefficientEdge_natural [HasCountableCoproducts V] {D E : Idx ⥤ V}
    {K L : CochainComplex (Idx ⥤ V) ℕ} (a : D ⟶ K.X 0) (b : E ⟶ L.X 0)
    (ha : a ≫ K.d 0 1 = 0) (hb : b ≫ L.d 0 1 = 0)
    (f : D ⟶ E) (g : K ⟶ L) (comm : a ≫ g.f 0 = f ≫ b) :
    coefficientEdge D K a ha ≫ (totalAlexander V).map g =
      (cechAlexander V).map f ≫ coefficientEdge E L b hb := by
  ext q
  change (coefficientEdge D K a ha).f q ≫ ((totalAlexander V).map g).f q =
    ((cechAlexander V).map f).f q ≫ (coefficientEdge E L b hb).f q
  rw [show (coefficientEdge D K a ha).f q = _ from (exists_coefficientEdge D K a ha).choose_spec q,
    show (coefficientEdge E L b hb).f q = _ from (exists_coefficientEdge E L b hb).choose_spec q]
  erw [Category.assoc, totalAlexander_ι_map g 0 q q (Nat.zero_add q),
    ← Category.assoc, ← Category.assoc (((cechAlexander V).map f).f q)]
  have h := ((cechAlexander V).map_comp a (g.f 0)).symm.trans
    ((congrArg (cechAlexander V).map comm).trans ((cechAlexander V).map_comp f b))
  exact congrArg (fun t ↦ HomologicalComplex.Hom.f t q ≫ _) h

end Complexes

/-! Extend a first-quadrant bicomplex by zero on both axes. Each inclusion of a natural
antidiagonal into the integer antidiagonal induces an isomorphism of coproducts because
all added summands vanish. These isomorphisms identify the two total differentials and
transport the Stacks comparison theorem back to natural degrees. -/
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

/-- A columnwise quasi-isomorphism from a single row induces a quasi-isomorphism
from that row to the total complex, with components given by the edge inclusions. -/
theorem quasiIso_of_rowEdge {B : HomologicalComplex₂ V upN upN}
    (f : (row₀).obj G ⟶ B) (hf : ∀ p, QuasiIso (f.f p))
    (t : G ⟶ B.total upN)
    (ht : ∀ p, t.f p = (f.f p).f 0 ≫ B.ιTotal upN p 0 p rfl) : QuasiIso t := by
  have := rowInclusion_iso G
  have := total_quasiIso_of_columns f hf
  have he : t = rowInclusion G ≫ total.map f upN := by
    apply HomologicalComplex.hom_ext
    intro p
    rw [ht, HomologicalComplex.comp_f]
    exact (ιTotal_map _ _ f upN p 0 p rfl).symm
  rw [he]
  infer_instance

/-- The corresponding criterion for an edge in column zero. The Koszul flip
acts on its summand in bidegree `(0, q)` with sign one. -/
theorem quasiIso_of_columnEdge {B : HomologicalComplex₂ V upN upN}
    (f : (row₀).obj G ⟶ B.flip) (hf : ∀ q, QuasiIso (f.f q))
    (t : G ⟶ B.total upN)
    (ht : ∀ q, t.f q = (f.f q).f 0 ≫ B.ιTotal upN 0 q q (Nat.zero_add q)) : QuasiIso t := by
  have hq : QuasiIso (t ≫ (B.totalFlipIso upN).inv) := by
    apply quasiIso_of_rowEdge G f hf
    intro q
    rw [HomologicalComplex.comp_f, ht, Category.assoc, ιTotal_totalFlipIso_f_inv,
      show ComplexShape.σ upN upN upN 0 q = 1 by
        change (-1 : ℤˣ) ^ (0 * q) = 1
        rw [Nat.zero_mul, pow_zero], one_smul]
  exact (quasiIso_iff_comp_right t (B.totalFlipIso upN).inv).1 hq

end

section Comparison

/-- Paper: ADI equation (A.5.4), p. 123. Evaluation of a sheaf on the entire
finite-level diagram, preserving both cosimplicial maps and precision maps. -/
@[expose] def evaluate {C : Type*} [Category* C] (N : C ⥤ (AffineCris S)ᵒᵖ) :
    Sheaf (zariski S) (ModuleCat.{u+1} A) ⥤ C ⥤ ModuleCat.{u+1} A :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj N

theorem evaluate_preservesZero {C : Type*} [Category* C] (N : C ⥤ (AffineCris S)ᵒᵖ) :
    (evaluate N).PreservesZeroMorphisms := by
  constructor
  intro F G
  ext i
  rfl

attribute [instance] evaluate_preservesZero

/-- Paper: GB Proposition 5.2.1, p. 28. The restrictions of global sections of
a resolution give an augmented diagram, with its canonical component at every level. -/
theorem exists_restriction (N : Idx ⥤ (AffineCris S)ᵒᵖ) {F : Coeff S}
    (I : InjectiveResolution F.sheaf) :
    ∃ r : ((Functor.const Idx).mapHomologicalComplex upN).obj (derivedSections I) ⟶
        ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex,
      ∀ p i, (r.f p).app i = limit.π (I.cocomplex.X p).obj (N.obj i) := by
  let Q := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
  let K := ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex
  let r (p : ℕ) : (Functor.const Idx).obj ((derivedSections I).X p) ⟶ K.X p :=
    { app := fun i ↦ limit.π (I.cocomplex.X p).obj (N.obj i)
      naturality := fun {i j} f ↦ (Category.id_comp _).trans (limit.w _ (N.map f)).symm }
  refine ⟨CochainComplex.ofHom r (fun p ↦ ?_), fun _ _ ↦ rfl⟩
  apply NatTrans.ext
  funext i
  exact limit.map_π (Q.map (I.cocomplex.d p (p+1))) (N.obj i)

/-- Paper: ADI equation (A.5.5), p. 123. The augmentation restricts sections
of each term of the sheaf resolution along the nerve. -/
@[expose] def restriction (N : Idx ⥤ (AffineCris S)ᵒᵖ) {F : Coeff S}
    (I : InjectiveResolution F.sheaf) := (exists_restriction N I).choose

section

private theorem lift_exact_augmentation {C : Type*} [Category* C] [Abelian C] {X : C}
    (K : CochainComplex C ℕ) (a : X ⟶ K.X 0) [Mono a] (ha : a ≫ K.d 0 1 = 0)
    (h₀ : (ShortComplex.mk a (K.d 0 1) ha).Exact)
    (h : ∀ n, (K.sc' n (n+1) (n+2)).Exact) (L : InjectiveResolution X) :
    ∃ g : K ⟶ L.cocomplex, a ≫ g.f 0 = L.ι.f 0 := by
  let g₀ := Injective.factorThru (L.ι.f 0) a
  have comm₀ : a ≫ g₀ = L.ι.f 0 := Injective.comp_factorThru _ _
  have kill₀ : a ≫ (g₀ ≫ L.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, comm₀, L.ι_f_zero_comp_complex_d]
  let g₁ := h₀.descToInjective _ kill₀
  refine ⟨CochainComplex.mkHom K L.cocomplex g₀ g₁ (h₀.comp_descToInjective _ kill₀)
    (fun n ⟨f, f', w⟩ ↦ ?_), comm₀⟩
  have kill : K.d n (n+1) ≫ (f' ≫ L.cocomplex.d (n+1) (n+2)) = 0 := by
    rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact ⟨(h n).descToInjective _ kill, (h n).comp_descToInjective _ kill⟩

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. The evaluated sheaf resolution
maps to any injective resolution of the coefficient diagram over its augmentation. -/
theorem exists_resolutionMap [Algebra.FiniteType A S.R] (N : Idx ⥤ (AffineCris S)ᵒᵖ)
    (F : Coeff S) (hF : qcohaffine F) (I : InjectiveResolution F.sheaf)
    (L : InjectiveResolution ((evaluate N).obj F.sheaf)) :
    ∃ g : ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex ⟶ L.cocomplex,
      (evaluate N).map (I.ι.f 0) ≫ g.f 0 = L.ι.f 0 := by
  let Q := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj N
  let E := evaluate N
  let K := (E.mapHomologicalComplex upN).obj I.cocomplex
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits (Q ⋙ W))
  have hlim := KernelFork.mapIsLimit I.kernelFork I.isLimitKernelFork E
  have : Mono (E.map (I.ι.f 0)) := mono_of_isLimit_fork hlim
  have ha : E.map (I.ι.f 0) ≫ K.d 0 1 = 0 := by
    exact (E.map_comp _ _).symm.trans
      ((congrArg E.map I.ι_f_zero_comp_complex_d).trans (E.map_zero _ _))
  have h₀ : (ShortComplex.mk (E.map (I.ι.f 0)) (K.d 0 1) ha).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hlim
  refine lift_exact_augmentation K _ ha h₀ (fun n ↦ ?_) L
  have := RpiO F hF I
  have hq := HomologicalComplex.quasiIso_map_of_preservesHomology
    ((Q.mapHomologicalComplex upN).map I.ι) W
  have hz : (((E.mapHomologicalComplex upN).obj ((CochainComplex.single₀ _).obj F.sheaf))).ExactAt
      (n+1) :=
    HomologicalComplex.ExactAt.of_isZero (E.map_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 F.sheaf (n+1) (Nat.succ_ne_zero n)))
  have : QuasiIso ((E.mapHomologicalComplex upN).map I.ι) := hq
  have he := (quasiIsoAt_iff_exactAt _ _ hz).mp
    (inferInstance : QuasiIsoAt ((E.mapHomologicalComplex upN).map I.ι) (n+1))
  exact (HomologicalComplex.exactAt_iff' K n (n+1) (n+2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).mp he

/-- Paper: GB Proposition 5.2.1, p. 28. The first derived inverse limit
of a sequential tower vanishes exactly when one minus shift on the product
is surjective. The first index of the tower represents precision one. -/
@[expose] def VanishingLimOne (D : Idx ⥤ ModuleCat.{u+1} A) : Prop :=
  ∀ q : SimplexCategory, let T := (Functor.curry.obj D).obj q
    Function.Surjective (fun x : ∀ n : ℕ, T.obj (op n) ↦
      fun n ↦ x n - T.map (homOfLE (Nat.le_succ n)).op (x (n+1)))

section

open scoped PiTensorProduct Pointwise

variable {kind : AffineSiteKind}

private theorem hom_eq_of_ring_eq {X Y : AffineCris S kind} {f g : X ⟶ Y}
    (h : f.ring = g.ring) : f = g := by
  apply Hom.ext h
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

/-- The column augmentations give a map from the single-row bicomplex.
Its total composite with the inclusion of that row is the section edge. -/
private theorem sectionEdge_of_columns (N : Idx ⥤ (AffineCris S)ᵒᵖ) {F : Coeff S}
    (I : InjectiveResolution F.sheaf) (hc : ∀ p, QuasiIso (columnAugmentation N (I.cocomplex.X p).obj)) :
    QuasiIso (sectionEdge (derivedSections I) _ (restriction N I)) := by
  let V := ModuleCat.{u+1} A
  let K := ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex
  let G := derivedSections I
  let B : HomologicalComplex₂ V upN upN := ((cechAlexander V).mapHomologicalComplex upN).obj K
  let R : HomologicalComplex₂ V upN upN := ((CochainComplex.single₀ V).mapHomologicalComplex upN).obj G
  let f : R ⟶ B :=
    { f := fun p ↦ columnAugmentation N (I.cocomplex.X p).obj
      comm' := fun p q _ ↦ ((columnNatural N).naturality (I.cocomplex.d p q).hom).symm }
  have hf : QuasiIso (total.map f upN) := total_quasiIso_of_columns f hc
  have hi : IsIso (rowInclusion G) := rowInclusion_iso G
  have he : sectionEdge G K (restriction N I) = rowInclusion G ≫ total.map f upN := by
    apply HomologicalComplex.hom_ext
    intro p
    rw [show (sectionEdge G K (restriction N I)).f p = _ from (exists_sectionEdge G K (restriction N I)).choose_spec p]
    change _ = R.ιTotal upN p 0 p (Nat.add_zero p) ≫ (total.map f upN).f p
    rw [ιTotal_map]
    change _ = (columnAugmentation N (I.cocomplex.X p).obj).f 0 ≫ _
    rw [column_zero]
    congr 1
    apply limit.hom_ext
    intro n
    rw [limit.lift_π]
    exact ((exists_restriction N I).choose_spec p (⦋0⦌, n)).trans (globalToPrecision_π N _ _ _).symm
  rw [he]
  exact quasiIso_comp (rowInclusion G) (total.map f upN)

private theorem column_of_injective (H : PresentationTuples N) (Q : C ⥤ ModuleCat.{u + 1} A) [Injective Q] :
    QuasiIso (columnAugmentation N Q) := by
  have : QuasiIso ((columnNatural N).app (cofree Q.obj)) := cofree_column_quasiIso H Q.obj
  exact quasiIso_of_retractArrow (NatTrans.retractArrowApp (columnNatural N) (cofreeRetract Q))

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. Restrict a single sheaf
resolution to all presentations. Its Čech totalization receives a quasi-isomorphism
from the same crystalline sections complex, functorially in the finite-level cones. -/
theorem restriction_quasiIso [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (F : Coeff S) (hF : qcohaffine F) (I : InjectiveResolution F.sheaf) :
    let N := nerve S π hπ
    QuasiIso (sectionEdge (derivedSections I) _ (restriction N I)) := by
  have _ := hF
  let N := nerve S π hπ
  let H : PresentationTuples N := {
    Lift := fun X ↦ LiftSet S π X.unop
    point X := (liftSet_nonempty S π hπ X.unop).some
    tuple := liftTuple S π hπ
    injective := fun h ↦ liftTuple_injective S π hπ _ h
    map {_ _} a {_} f k := liftTuple_map S π hπ a f k
    bound X := (liftTuple_eventually_surjective S π hπ X.unop).choose
    surjective X q := (liftTuple_eventually_surjective S π hπ X.unop).choose_spec q _ le_rfl }
  let U := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
  have : U.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction _ _)
  apply sectionEdge_of_columns
  intro p
  have : Injective (I.cocomplex.X p).obj := U.injective_obj_of_injective (I.injective p)
  exact column_of_injective H _

/-- Paper: GB Proposition 5.2.1, p. 28. Apply the coefficient augmentation
to the chosen sheaf resolution at every precision and in every tensor degree. -/
@[expose] def ordinaryEdge (N : Idx ⥤ (AffineCris S)ᵒᵖ) {F : Coeff S}
    (I : InjectiveResolution F.sheaf) :=
  let E := evaluate N
  coefficientEdge (E.obj F.sheaf) ((E.mapHomologicalComplex upN).obj I.cocomplex)
    (E.map (I.ι.f 0)) ((E.map_comp _ _).symm.trans
      ((congrArg E.map I.ι_f_zero_comp_complex_d).trans (E.map_zero _ _)))

section

private theorem exists_sections_comparison {T : CrisBase A} (U : AffineCris T ⥤ AffineCris S)
    {F : Coeff S} {F' : Coeff T} (I : InjectiveResolution F.sheaf)
    (I' : InjectiveResolution F'.sheaf)
    (h : ((evaluate U.op).mapHomologicalComplex upN).obj I.cocomplex ⟶
      ((sheafToPresheaf (zariski T) _).mapHomologicalComplex upN).obj I'.cocomplex) :
    ∃ a : derivedSections I ⟶ derivedSections I',
      (∀ p, a.f p = limit.pre (I.cocomplex.X p).obj U.op ≫ lim.map (h.f p)) ∧
      ∀ p X, a.f p ≫ limit.π (I'.cocomplex.X p).obj X =
        limit.π (I.cocomplex.X p).obj (U.op.obj X) ≫ (h.f p).app X := by
  let a₀ (p : ℕ) : (derivedSections I).X p ⟶ (derivedSections I').X p :=
    limit.pre (I.cocomplex.X p).obj U.op ≫ lim.map (h.f p)
  have aπ (p : ℕ) (X : (AffineCris T)ᵒᵖ) :
      a₀ p ≫ limit.π (I'.cocomplex.X p).obj X =
        limit.π (I.cocomplex.X p).obj (U.op.obj X) ≫ (h.f p).app X := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun g ↦ limit.pre (I.cocomplex.X p).obj U.op ≫ g)
        (limit.map_π (h.f p) X)).trans (limit.pre_π_assoc _ _ _ _))
  let a : derivedSections I ⟶ derivedSections I' := CochainComplex.ofHom a₀ fun p ↦ by
    apply limit.hom_ext
    intro X
    calc
      _ = limit.π (I.cocomplex.X p).obj (U.op.obj X) ≫
            (I.cocomplex.d p (p+1)).hom.app (U.op.obj X) ≫ (h.f (p+1)).app X := by
        erw [Category.assoc, aπ, limit.map_π_assoc]
        rfl
      _ = limit.π (I.cocomplex.X p).obj (U.op.obj X) ≫
            (h.f p).app X ≫ (I'.cocomplex.d p (p+1)).hom.app X :=
        congrArg (fun g ↦ limit.π (I.cocomplex.X p).obj (U.op.obj X) ≫ g)
          (NatTrans.congr_app (h.comm p (p+1)) X).symm
      _ = _ := by
        erw [Category.assoc _ _ (limit.π (I'.cocomplex.X (p+1)).obj X), limit.map_π]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun g ↦ g ≫ (I'.cocomplex.d p (p+1)).hom.app X)
            (aπ p X).symm).trans (Category.assoc _ _ _))
  exact ⟨a, fun _ ↦ rfl, aπ⟩

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. A map of finite-level nerves over
a restriction of sites gives commuting squares for both comparison maps. The
horizontal maps are specified at the chain level by restriction of a global
section and evaluation of the given resolution map. For presentation changes
over affine opens take U = overOpen and t from nerve_change. -/
theorem comparison_naturality {T : CrisBase A} (U : AffineCris T ⥤ AffineCris S)
    (N : Idx ⥤ (AffineCris S)ᵒᵖ) (M : Idx ⥤ (AffineCris T)ᵒᵖ) (t : N ⟶ M ⋙ U.op)
    (F : Coeff S) (F' : Coeff T) (I : InjectiveResolution F.sheaf) (I' : InjectiveResolution F'.sheaf)
    (e : (evaluate U.op).obj F.sheaf ⟶ F'.sheaf.obj)
    (h : ((evaluate U.op).mapHomologicalComplex upN).obj I.cocomplex ⟶
      ((sheafToPresheaf (zariski T) _).mapHomologicalComplex upN).obj I'.cocomplex)
    (he : (evaluate U.op).map (I.ι.f 0) ≫ h.f 0 = e ≫ (I'.ι.f 0).hom) :
    let K := ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex
    let L := ((evaluate M).mapHomologicalComplex upN).obj I'.cocomplex
    let v := Functor.whiskerRight t F.sheaf.obj ≫ Functor.whiskerLeft M e
    ∃ (a : derivedSections I ⟶ derivedSections I') (b : K ⟶ L),
      (∀ p, a.f p = limit.pre (I.cocomplex.X p).obj U.op ≫ lim.map (h.f p)) ∧
      (∀ p i, (b.f p).app i = (I.cocomplex.X p).obj.map (t.app i) ≫ (h.f p).app (M.obj i)) ∧
      sectionEdge _ K (restriction N I) ≫ (totalAlexander _).map b =
        a ≫ sectionEdge _ L (restriction M I') ∧
      ordinaryEdge N I ≫ (totalAlexander _).map b =
        (cechAlexander _).map v ≫ ordinaryEdge M I' := by
  dsimp only
  let K := ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex
  let L := ((evaluate M).mapHomologicalComplex upN).obj I'.cocomplex
  obtain ⟨a, ha, aπ⟩ := exists_sections_comparison U I I' h
  let b₀ (p : ℕ) : K.X p ⟶ L.X p :=
    Functor.whiskerRight t (I.cocomplex.X p).obj ≫ Functor.whiskerLeft M (h.f p)
  let b : K ⟶ L := CochainComplex.ofHom b₀ fun p ↦ by
    apply NatTrans.ext
    funext i
    change (I.cocomplex.d p (p+1)).hom.app (N.obj i) ≫
        ((I.cocomplex.X (p+1)).obj.map (t.app i) ≫ (h.f (p+1)).app (M.obj i)) =
      ((I.cocomplex.X p).obj.map (t.app i) ≫ (h.f p).app (M.obj i)) ≫
        (I'.cocomplex.d p (p+1)).hom.app (M.obj i)
    exact (((I.cocomplex.d p (p+1)).hom.naturality_assoc (t.app i) _).symm.trans
      (congrArg (fun g ↦ (I.cocomplex.X p).obj.map (t.app i) ≫ g)
        (NatTrans.congr_app (h.comm p (p+1)) (M.obj i)).symm)).trans
      (Category.assoc _ _ _).symm
  refine ⟨a, b, ha, fun _ _ ↦ rfl, ?_, ?_⟩
  · apply sectionEdge_natural
    apply HomologicalComplex.Hom.ext
    funext p
    apply NatTrans.ext
    funext i
    have hN := (exists_restriction N I).choose_spec p i
    have hM := (exists_restriction M I').choose_spec p i
    change ((restriction N I).f p).app i ≫ (b₀ p).app i =
      a.f p ≫ ((restriction M I').f p).app i
    erw [show ((restriction N I).f p).app i = _ from hN,
      show ((restriction M I').f p).app i = _ from hM, aπ]
    exact limit.w_assoc _ (t.app i) _
  · dsimp only [ordinaryEdge]
    refine coefficientEdge_natural _ _ _ _ _ b ?_
    apply NatTrans.ext
    funext i
    change (I.ι.f 0).hom.app (N.obj i) ≫
        ((I.cocomplex.X 0).obj.map (t.app i) ≫ (h.f 0).app (M.obj i)) =
      (F.sheaf.obj.map (t.app i) ≫ e.app (M.obj i)) ≫ (I'.ι.f 0).hom.app (M.obj i)
    exact (((I.ι.f 0).hom.naturality_assoc (t.app i) _).symm.trans
      (congrArg (fun g ↦ F.sheaf.obj.map (t.app i) ≫ g)
        (NatTrans.congr_app he (M.obj i)))).trans (Category.assoc _ _ _).symm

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

private theorem crystal_surjective {F : Coeff S} (hF : IsCrystal F)
    {X Y : AffineCris S} (f : X ⟶ Y) (hf : Function.Surjective f.ring) :
    Function.Surjective (F.sheaf.obj.map f.op) := by
  let := f.ring.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := hF f
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  refine TensorProduct.inductionOn z ?_ ?_
  · intro b x
    obtain ⟨c, rfl⟩ := hf b
    refine ⟨c • x, (F.restrict_smul f c x).trans ?_⟩
    rw [← he x, ← e.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · intro x y hx hy
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, hx', hy', map_add]⟩

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. The precision quotients
give surjective transitions on a crystal and hence vanishing first derived limit. -/
theorem crystal_vanishingLimOne [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (F : Coeff S) (hF : IsCrystal F) :
    VanishingLimOne ((evaluate (nerve S π hπ)).obj F.sheaf) := by
  intro q
  dsimp only
  let N := nerve S π hπ
  let T := (Functor.curry.obj ((evaluate N).obj F.sheaf)).obj q
  have hs (n : ℕ) : Function.Surjective (T.map (homOfLE (Nat.le_succ n)).op) :=
    crystal_surjective hF _ (nerve_step_surjective π hπ q n)
  intro y
  let x : ∀ n : ℕ, T.obj (op n) :=
    Nat.rec 0 (fun n v ↦ (hs n (v - y n)).choose)
  refine ⟨x, funext (fun n ↦ ?_)⟩
  exact congrArg (x n - ·) ((hs n (x n - y n)).choose_spec) |>.trans (sub_sub_cancel _ _)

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

private theorem difference_of_diagram_injective (J : Idx ⥤ (ModuleCat.{u+1} A)) [Injective J] : HasEpiDifference J := by
  apply difference_of_split
  intro q n
  let f : (q, op (n+1)) ⟶ (q, op n) := Prod.mkHom (𝟙 q) (homOfLE (Nat.le_succ n)).op
  have : Epi f := ⟨fun {Z} g h he ↦ Prod.hom_ext
    (by have hh : 𝟙 q ≫ g.1 = 𝟙 q ≫ h.1 := congrArg Prod.fst he
        simpa only [Category.id_comp] using hh)
    (Subsingleton.elim _ _)⟩
  exact injective_map_epi J f

private theorem difference_of_sheaf_injective [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (J : Sheaf (zariski S) (ModuleCat.{u+1} A)) [Injective J] : HasEpiDifference ((evaluate (nerve S π hπ)).obj J) := by
  let N := nerve S π hπ
  let Q := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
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

private def evaluatedAugmentation {F : Coeff S} (N : Idx ⥤ (AffineCris S)ᵒᵖ)
    (I : InjectiveResolution F.sheaf) :
    (CochainComplex.single₀ _).obj ((evaluate N).obj F.sheaf) ⟶
      ((evaluate N).mapHomologicalComplex upN).obj I.cocomplex :=
  ((HomologicalComplex.singleMapHomologicalComplex (evaluate N) upN 0).app F.sheaf).inv ≫
    ((evaluate N).mapHomologicalComplex upN).map I.ι

private theorem evaluatedAugmentation_zero {F : Coeff S} (N : Idx ⥤ (AffineCris S)ᵒᵖ)
    (I : InjectiveResolution F.sheaf) : (evaluatedAugmentation N I).f 0 = (evaluate N).map (I.ι.f 0) := by
  let E := evaluate N
  let e := (HomologicalComplex.singleMapHomologicalComplex E upN 0).app F.sheaf
  have he : e.inv.f 0 = E.map (𝟙 F.sheaf) := by
    simpa only [e, Iso.app_inv, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
      Category.id_comp, eqToIso.hom, eqToIso.inv, eqToHom_refl] using
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self E upN 0 F.sheaf
  change e.inv.f 0 ≫ E.map (I.ι.f 0) = _
  rw [he, E.map_id]
  exact Category.id_comp (E.map (I.ι.f 0))

private theorem evaluatedAugmentation_quasiIso [Algebra.FiniteType A S.R]
    (N : Idx ⥤ (AffineCris S)ᵒᵖ) (F : Coeff S) (hF : qcohaffine F) (I : InjectiveResolution F.sheaf) :
    QuasiIso (evaluatedAugmentation N I) := by
  let Q := sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} A)).obj N
  have := RpiO F hF I
  have : QuasiIso (((evaluate N).mapHomologicalComplex upN).map I.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology ((Q.mapHomologicalComplex upN).map I.ι) W
  exact quasiIso_comp _ (((evaluate N).mapHomologicalComplex upN).map I.ι)

private theorem difference_single (D : Idx ⥤ (ModuleCat.{u+1} A)) (h : VanishingLimOne D) (n : ℕ) :
    HasEpiDifference (((CochainComplex.single₀ _).obj D).X n) := by
  cases n with
  | zero => exact fun q ↦ difference_epi_of_surjective ((towerAt q).obj D) (h q)
  | succ n =>
    have hz := HomologicalComplex.isZero_single_obj_X upN 0 D (n+1) (Nat.succ_ne_zero _)
    apply difference_of_split
    intro q k
    exact ⟨⟨0, (Functor.map_isZero ((evaluation _ _).obj (q, op k)) hz).eq_of_tgt _ _⟩⟩

private theorem single_edge_iso (D : Idx ⥤ (ModuleCat.{u+1} A)) :
    let K := (CochainComplex.single₀ _).obj D
    ∀ h : 𝟙 D ≫ K.d 0 1 = 0, IsIso (coefficientEdge D K (𝟙 D) h) := by
  intro K h
  let B : HomologicalComplex₂ (ModuleCat.{u+1} A) upN upN := ((cechAlexander (ModuleCat.{u+1} A)).mapHomologicalComplex upN).obj K
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  rw [show (coefficientEdge D K (𝟙 D) h).f n = _ from (exists_coefficientEdge D K (𝟙 D) h).choose_spec n,
    (cechAlexander (ModuleCat.{u+1} A)).map_id]
  change IsIso (𝟙 _ ≫ B.ιTotal upN 0 n n _)
  rw [Category.id_comp]
  apply iso_summand_of_zero (B.toGradedObject.isColimitCofanMapObj _ n)
  rintro ⟨⟨p,q⟩,hpq⟩ hne
  have hp : p ≠ 0 := by
    rintro rfl
    have hq : q = n := (Nat.zero_add q).symm.trans hpq
    exact hne (Subtype.ext (Prod.ext rfl hq))
  exact ((HomologicalComplex.eval (ModuleCat.{u+1} A) upN q).map_isZero
    ((cechAlexander (ModuleCat.{u+1} A)).map_isZero (HomologicalComplex.isZero_single_obj_X upN 0 D p hp)))
end

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. Resolving the cosimplicial tower
before taking precision limits computes crystalline derived global sections for
all quasi-coherent coefficients. Every lift of the augmentation gives the
comparison by restriction of global sections. -/
theorem chaoticH_derived [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (F : Coeff S) (hF : qcohaffine F) (I : InjectiveResolution F.sheaf)
    (L : InjectiveResolution ((evaluate (nerve S π hπ)).obj F.sheaf))
    (g : ((evaluate (nerve S π hπ)).mapHomologicalComplex upN).obj I.cocomplex ⟶ L.cocomplex)
    (hg : (evaluate (nerve S π hπ)).map (I.ι.f 0) ≫ g.f 0 = L.ι.f 0) :
    QuasiIso (sectionEdge (derivedSections I) L.cocomplex (restriction (nerve S π hπ) I ≫ g)) := by
  let N := nerve S π hπ
  let f := evaluatedAugmentation N I
  have h : f ≫ g = L.ι := HomologicalComplex.from_single_hom_ext
    ((congrArg (· ≫ g.f 0) (evaluatedAugmentation_zero N I)).trans hg)
  have := evaluatedAugmentation_quasiIso N F hF I
  have : QuasiIso (f ≫ g) := h.symm ▸ L.quasiIso
  have : QuasiIso g := (quasiIso_iff_comp_left f g).1 this
  have : QuasiIso ((totalAlexander _).map g) := total_comparison g
    (fun n ↦ @difference_of_sheaf_injective _ _ _ _ _ _ _ π hπ (I.cocomplex.X n) (I.injective n))
    (fun n ↦ @difference_of_diagram_injective _ (L.cocomplex.X n) (L.injective n))
  have := restriction_quasiIso π hπ F hF I
  have he := sectionEdge_natural (restriction N I) (restriction N I ≫ g)
    (𝟙 (derivedSections I)) g (by rw [((Functor.const Idx).mapHomologicalComplex upN).map_id, Category.id_comp])
  rw [Category.id_comp] at he
  rw [← he]
  exact quasiIso_comp _ _

/-- Paper: GB Proposition 5.2.1, p. 28. With vanishing first derived
inverse limits, the ordinary A-linear Čech–Alexander complex maps
quasi-isomorphically into the totalization of the restricted sheaf resolution. -/
theorem ordinary_quasiIso [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (F : Coeff S) (hF : qcohaffine F) (hlim : VanishingLimOne ((evaluate (nerve S π hπ)).obj F.sheaf))
    (I : InjectiveResolution F.sheaf) :
    QuasiIso (ordinaryEdge (nerve S π hπ) I) := by
  let N := nerve S π hπ
  let E := evaluate N
  let D := E.obj F.sheaf
  let K := (E.mapHomologicalComplex upN).obj I.cocomplex
  let U := (CochainComplex.single₀ _).obj D
  let f := evaluatedAugmentation N I
  have : QuasiIso f := evaluatedAugmentation_quasiIso N F hF I
  have : QuasiIso ((totalAlexander _).map f) := total_comparison f (difference_single D hlim)
    (fun n ↦ @difference_of_sheaf_injective _ _ _ _ _ _ _ π hπ (I.cocomplex.X n) (I.injective n))
  have h₀ : 𝟙 D ≫ U.d 0 1 = 0 := (HomologicalComplex.isZero_single_obj_X upN 0 D 1 (by decide)).eq_of_tgt _ _
  have hι : E.map (I.ι.f 0) ≫ K.d 0 1 = 0 := (E.map_comp _ _).symm.trans
    ((congrArg E.map I.ι_f_zero_comp_complex_d).trans (E.map_zero _ _))
  have comm : 𝟙 D ≫ f.f 0 = 𝟙 D ≫ E.map (I.ι.f 0) :=
    congrArg (𝟙 D ≫ ·) (evaluatedAugmentation_zero N I)
  have he := coefficientEdge_natural (𝟙 D) (E.map (I.ι.f 0)) h₀ hι (𝟙 D) f comm
  rw [(cechAlexander (ModuleCat.{u+1} A)).map_id, Category.id_comp] at he
  have := single_edge_iso D h₀
  change QuasiIso (coefficientEdge D K _ hι)
  rw [← he]
  exact quasiIso_comp _ _

/-- Paper: GB Proposition 5.2.1, p. 28. The unique derived comparison from
crystalline sections to the ordinary Čech–Alexander complex of the presentation
is given by the two augmentation maps of A-linear complexes. Both complexes
are supported in nonnegative degrees. -/
theorem chaoticH [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (F : Coeff S) (hF : qcohaffine F) (hlim : VanishingLimOne ((evaluate (nerve S π hπ)).obj F.sheaf))
    (I : InjectiveResolution F.sheaf) :
    letI := HasDerivedCategory.standard (ModuleCat.{u+1} A)
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u+1} A) ⋙ DerivedCategory.Q
    let E := evaluate (nerve S π hπ)
    let K := (E.mapHomologicalComplex upN).obj I.cocomplex
    let c := ordinaryEdge (nerve S π hπ) I
    let r := sectionEdge (derivedSections I) K (restriction (nerve S π hπ) I)
    ∃! e : Q.obj (derivedSections I) ≅ Q.obj ((cechAlexander _).obj (E.obj F.sheaf)),
      e.hom ≫ Q.map c = Q.map r := by
  intro Q _ _ c r
  let := HasDerivedCategory.standard (ModuleCat.{u+1} A)
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u+1} A)
  have hc : QuasiIso c := ordinary_quasiIso π hπ F hF hlim I
  have hr : QuasiIso r := restriction_quasiIso π hπ F hF I
  have : IsIso (Q.map c) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (E.map c)).mpr ((HomologicalComplex.quasiIso_extendMap_iff c _).mpr hc)
  have : IsIso (Q.map r) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (E.map r)).mpr ((HomologicalComplex.quasiIso_extendMap_iff r _).mpr hr)
  let e := asIso (Q.map r) ≪≫ (asIso (Q.map c)).symm
  have he : e.hom ≫ Q.map c = Q.map r := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun g ↦ Q.map r ≫ g) (IsIso.inv_hom_id (Q.map c))).trans (Category.comp_id _))
  refine ⟨e, he, fun e' he' ↦ Iso.ext ?_⟩
  exact (cancel_mono (Q.map c)).mp (he'.trans he.symm)

end Comparison

section

open AlgebraicGeometry
open scoped Pointwise
variable {kind : AffineSiteKind}

private theorem compatible_localization {B : DividedPowerRing.{u}} [Algebra A B]
    (h : DividedPowerRing.IsCompatible A B (algebraMap A B)) (b : B) :
    DividedPowerRing.IsCompatible A
      (.of (Localization.Away b) _
        (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)))
      ((algebraMap B (Localization.Away b)).comp (algebraMap A B)) := by
  obtain ⟨δ, hA, hB⟩ := h
  let l := algebraMap B (Localization.Away b)
  let ε := δ.mapOfIsLocalization (.powers b) (Localization.Away b)
  have hε := δ.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  have hI : (B.ideal + A.ideal.map (algebraMap A B)).map l =
      B.ideal.map l + A.ideal.map (l.comp (algebraMap A B)) := by
    simp only [Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map]
  have hE : ∃ γ : DividedPowers ((B.ideal + A.ideal.map (algebraMap A B)).map l),
      A.dividedPowers.IsDPMorphism γ (l.comp (algebraMap A B)) ∧
      (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
        γ (RingHom.id _) := by
    have hd := hε.comp _ hB
    have hh : (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
        ε (RingHom.id _) :=
      (B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers b) _ ε _).mpr hd
    exact ⟨ε, hε.comp _ hA, hh⟩
  change ∃ γ : DividedPowers (B.ideal.map l + A.ideal.map (l.comp (algebraMap A B))),
    A.dividedPowers.IsDPMorphism γ (l.comp (algebraMap A B)) ∧
    (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
      γ (RingHom.id _)
  rw [← hI]
  exact hE

private theorem extends_localization {R : Type u} [CommRing R] [Algebra A R]
    (h : A.dividedPowers.Extends (algebraMap A R)) (r : R) :
    A.dividedPowers.Extends ((algebraMap R (Localization.Away r)).comp (algebraMap A R)) := by
  obtain ⟨δ, hδ⟩ := h
  have hm := δ.isDPMorphism_mapOfIsLocalization (.powers r) (Localization.Away r)
  have he := Ideal.map_map (I := A.ideal) (algebraMap A R) (algebraMap R (Localization.Away r))
  have hE : ∃ ε : DividedPowers ((A.ideal.map (algebraMap A R)).map
      (algebraMap R (Localization.Away r))),
      A.dividedPowers.IsDPMorphism ε
        ((algebraMap R (Localization.Away r)).comp (algebraMap A R)) :=
    ⟨_, hm.comp _ hδ⟩
  change ∃ ε : DividedPowers (A.ideal.map
      ((algebraMap R (Localization.Away r)).comp (algebraMap A R))),
    A.dividedPowers.IsDPMorphism ε
      ((algebraMap R (Localization.Away r)).comp (algebraMap A R))
  rw [← he]
  exact hE

private def localizationBase (X : AffineCris S kind) (b : X.thickening.B) : CrisBase A where
  R := Localization.Away (X.thickening.augmentation b)
  extends_pd := by
    rw [IsScalarTower.algebraMap_eq A X.openBase.R]
    exact extends_localization X.openBase.extends_pd _

private def localizationThickening (X : AffineCris S kind) (b : X.thickening.B) :
    Cris (localizationBase X b) := by
  let B := X.thickening.B
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  let a := X.thickening.augmentation
  let aL : L →ₐ[A] Localization.Away (a b) := IsLocalization.Away.mapₐ _ _ a b
  refine {
    B := .of L _ δ
    compatible := ?_
    augmentation := aL
    surjective := ?_
    ker_eq := ?_
    bounded := ?_ }
  · exact compatible_localization X.thickening.compatible b
  · exact IsLocalization.Away.mapₐ_surjective_of_surjective (Aₚ := L)
      (Bₚ := Localization.Away (a b)) b X.thickening.surjective
  · have he := IsLocalization.ker_map (S := L) (Localization.Away (a b)) a.toRingHom
      (Submonoid.map_powers a.toRingHom b)
    exact he.trans (congrArg (Ideal.map l) X.thickening.ker_eq)
  · obtain ⟨m, n, hb⟩ := X.thickening.bounded
    have hd := B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
    refine ⟨m, n, ?_⟩
    have he := hd.map_pdFiltration_eq rfl n
    rw [← he, ← map_natCast l, ← Ideal.map_pointwise_smul, hb, Ideal.map_bot]

private def localizationObject (X : AffineCris S kind) (b : X.thickening.B) : AffineCris S kind where
  openBase := localizationBase X b
  inclusion := (IsScalarTower.toAlgHom A X.openBase.R
    (Localization.Away (X.thickening.augmentation b))).comp X.inclusion
  isOpen hk := by
    have := X.isOpen hk
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((algebraMap X.openBase.R (Localization.Away (X.thickening.augmentation b))).comp
        X.inclusion.toRingHom)))
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  thickening := localizationThickening X b

private def localizationArrow (X : AffineCris S kind) (b : X.thickening.B) :
    localizationObject X b ⟶ X where
  ring := IsScalarTower.toAlgHom A X.thickening.B (Localization.Away b)
  closed := IsScalarTower.toAlgHom A X.openBase.R (Localization.Away (X.thickening.augmentation b))
  pd := X.thickening.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  comm := by
    apply AlgHom.ext
    intro x
    let a := X.thickening.augmentation
    exact IsLocalization.map_eq (S := Localization.Away b)
      (Q := Localization.Away (a b)) (g := a.toRingHom)
      (M := .powers b) (T := .powers (a b))
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, (map_pow a.toRingHom b n).symm⟩) x
  over := rfl

private def ambientSpec (S : CrisBase A) (kind : AffineSiteKind) :
    AffineCris S kind ⥤ Scheme.{u} where
  obj X := Spec (CommRingCat.of X.thickening.B)
  map f := Spec.map (CommRingCat.ofHom f.ring.toRingHom)
  map_id _ := Spec.map_id _
  map_comp f g := Spec.map_comp (CommRingCat.ofHom g.ring.toRingHom) (CommRingCat.ofHom f.ring.toRingHom)

private theorem restriction_factor {X Y W : AffineCris S kind}
    (f : Y ⟶ X) (hf : IsRestriction f) (g : W ⟶ X)
    (hr : Set.range ((ambientSpec S kind).map g) ⊆ Set.range ((ambientSpec S kind).map f)) :
    ∃ k : W ⟶ Y, k ≫ f = g := by
  let F := ambientSpec S kind
  have hf' : IsOpenImmersion (F.map f) := hf.1
  let d : Spec (CommRingCat.of W.thickening.B) ⟶ Spec (CommRingCat.of Y.thickening.B) :=
    @IsOpenImmersion.lift _ _ _ (F.map f) (F.map g) hf' hr
  let k := (Spec.preimage d).hom
  have hk : k.comp f.ring.toRingHom = g.ring.toRingHom := by
    suffices he : CommRingCat.ofHom (k.comp f.ring.toRingHom) =
        CommRingCat.ofHom g.ring.toRingHom by exact congrArg CommRingCat.Hom.hom he
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage d) ≫ F.map f = F.map g
    rw [Spec.map_preimage]
    exact @IsOpenImmersion.lift_fac _ _ _ (F.map f) (F.map g) hf' hr
  let φ : Y.thickening.B →ₐ[A] W.thickening.B :=
    { __ := k
      commutes' := fun a ↦ by
        rw [← f.ring.commutes a]
        exact (RingHom.congr_fun hk _).trans (g.ring.commutes a) }
  have hp : Y.thickening.B.dividedPowers.IsDPMorphism W.thickening.B.dividedPowers k :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ hf.2.symm f.pd (hk.symm ▸ g.pd)
  let aY := Y.thickening.augmentation
  let aW := W.thickening.augmentation
  have hker : RingHom.ker aY.toRingHom ≤ RingHom.ker (aW.comp φ).toRingHom := by
    change RingHom.ker aY.toRingHom ≤ RingHom.ker (aW.toRingHom.comp k)
    rw [Y.thickening.ker_eq, ← RingHom.comap_ker, W.thickening.ker_eq]
    exact Ideal.map_le_iff_le_comap.mp hp.ideal_comp
  let c := aY.liftOfSurjective Y.thickening.surjective (aW.comp φ) hker
  have hc : c.comp aY = aW.comp φ := AlgHom.liftOfSurjective_comp _ _ _ _
  have he : c.comp f.closed = g.closed := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := X.thickening.surjective x
    exact (congrArg c (AlgHom.congr_fun f.comm y).symm).trans
      ((AlgHom.congr_fun hc (f.ring y)).trans
        ((congrArg aW (RingHom.congr_fun hk y)).trans (AlgHom.congr_fun g.comm y)))
  have ho : c.comp Y.inclusion = W.inclusion := by
    rw [← f.over, ← AlgHom.comp_assoc, he, g.over]
  exact ⟨⟨φ, c, hp, hc.symm, ho⟩, hom_eq_of_ring_eq (AlgHom.toRingHom_injective hk)⟩

private theorem localization_ambient_open (X : AffineCris S kind) (b : X.thickening.B) :
    IsOpenImmersion ((ambientSpec S kind).map (localizationArrow X b)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of X.thickening.B) b

private theorem localization_ambient_range (X : AffineCris S kind) (b : X.thickening.B) :
    Set.range ((ambientSpec S kind).map (localizationArrow X b)) =
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum X.thickening.B)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away b) b

private theorem exists_local_factor {X Y W : AffineCris S kind}
    (f : Y ⟶ X) (hf : IsRestriction f) (g : W ⟶ X)
    (x : (ambientSpec S kind).obj W)
    (hx : (ambientSpec S kind).map g x ∈ Set.range ((ambientSpec S kind).map f)) :
    ∃ (b : W.thickening.B) (k : localizationObject W b ⟶ Y),
      x ∈ Set.range ((ambientSpec S kind).map (localizationArrow W b)) ∧
      k ≫ f = localizationArrow W b ≫ g := by
  let F := ambientSpec S kind
  have hf' : IsOpenImmersion (F.map f) := hf.1
  have ho : IsOpen ((F.map g) ⁻¹' Set.range (F.map f)) :=
    (F.map f).isOpenEmbedding.isOpen_range.preimage (F.map g).continuous
  have hx' : x ∈ (F.map g) ⁻¹' Set.range (F.map f) := hx
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx' ho
  have hr := localization_ambient_range W b
  obtain ⟨k, hk⟩ := restriction_factor f hf (localizationArrow W b ≫ g) (by
    rw [Functor.map_comp]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hsub (hr ▸ Set.mem_range_self y))
  exact ⟨b, k, hr.symm ▸ hb, hk⟩

private theorem localization_restriction (X : AffineCris S) (a : X.thickening.B) :
    IsRestriction (localizationArrow X a) := ⟨localization_ambient_open _ _, rfl⟩

private theorem restriction_comp {U V W : AffineCris S} {f : U ⟶ V} {g : V ⟶ W}
    (hf : IsRestriction f) (hg : IsRestriction g) : IsRestriction (f ≫ g) := by
  have : IsOpenImmersion ((ambientSpec S .small).map f) := hf.1
  have : IsOpenImmersion ((ambientSpec S .small).map g) := hg.1
  constructor
  · change IsOpenImmersion ((ambientSpec S .small).map (f ≫ g))
    rw [Functor.map_comp]
    infer_instance
  · exact (Ideal.map_map _ _).symm.trans ((congrArg (Ideal.map f.ring.toRingHom) hg.2).trans hf.2)

/-- Covering by restrictions is already stable under pullback and transitivity. -/
private theorem covering_restrictions {X : AffineCris S} (s : Sieve X) :
    s ∈ zariski S .small X ↔ ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec S .small).map f) := by
  let J : GrothendieckTopology (AffineCris S) := {
    sieves X := {s | ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec S .small).map f)}
    top_mem' X := by
      intro p
      refine ⟨X, 𝟙 X, trivial, ⟨?_, ?_⟩, p, ?_⟩
      · change IsOpenImmersion (Spec.map (𝟙 _))
        infer_instance
      · exact Ideal.map_id _
      · rfl
    pullback_stable' := by
      intro X Y s g hs p
      obtain ⟨V, f, hsf, hf, hp⟩ := hs ((ambientSpec S .small).map g p)
      obtain ⟨a, k, ha, hk⟩ := exists_local_factor f hf g p hp
      have hsa : s (localizationArrow Y a ≫ g) := hk ▸ s.downward_closed hsf k
      exact ⟨_, localizationArrow Y a, hsa, localization_restriction _ _, ha⟩
    transitive' := by
      intro X s hs t ht p
      obtain ⟨Y, f, hsf, hf, y, rfl⟩ := hs p
      obtain ⟨Z, g, htg, hg, z, hz⟩ := ht hsf y
      exact ⟨Z, g ≫ f, htg, restriction_comp hg hf, z, congrArg ((ambientSpec S .small).map f) hz⟩ }
  constructor
  · intro hs
    exact (sInf_le (show J ∈ _ from fun _ _ hs ↦ hs) : zariski S ≤ J) X hs
  · intro hs
    apply (GrothendieckTopology.mem_sInf _ s).2
    intro J hJ
    exact hJ X s hs

private theorem forget_preserves_cover_colimits (S : CrisBase A) (X : AffineCris S) :
    PreservesColimitsOfShape ((zariski S).Cover X)ᵒᵖ (forget (ModuleCat.{u+1} A)) := by
  let D := ModuleCat.{u+1} A
  let U := ((zariski S).Cover X)ᵒᵖ
  let forgetModule : D ⥤ AddCommGrpCat.{u+1} := forget₂ _ _
  have : PreservesColimitsOfShape U forgetModule :=
    ModuleCat.forget₂PreservesColimitsOfShape.{u+1, u, u+1, u+1} A U
  have h : PreservesFilteredColimitsOfSize.{u+1, u+1} (forget AddCommGrpCat.{u+1}) :=
    AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
  have : PreservesColimitsOfShape U (forget AddCommGrpCat.{u+1}) :=
    h.preserves_filtered_colimits U
  exact Limits.comp_preservesColimitsOfShape forgetModule (forget AddCommGrpCat.{u+1})

private theorem factor_localization {W X : AffineCris S} (g : W ⟶ X) (a : X.thickening.B)
    (h : IsUnit (g.ring a)) : ∃ k, k ≫ localizationArrow X a = g := by
  apply restriction_factor _ (localization_restriction _ _) g
  rw [localization_ambient_range]
  rintro _ ⟨p, rfl⟩
  change a ∉ Ideal.comap g.ring.toRingHom p.asIdeal
  have := p.isPrime
  exact p.asIdeal.notMem_of_isUnit h

/-- A covering sieve closed under gluing across two coprime principal opens, including
the empty covering, contains the identity. The elements whose basic opens belong to the
sieve form an ideal. A covering supplies an element outside every maximal ideal. -/
private theorem covering_sieve_induction {X : AffineCris S} (s : Sieve X) (hs : s ∈ zariski S .small X)
    (empty : ∀ (Y : AffineCris S) (g : Y ⟶ X), IsEmpty (PrimeSpectrum Y.thickening.B) → s g)
    (pair : ∀ (Y : AffineCris S) (g : Y ⟶ X) (a b : Y.thickening.B), IsCoprime a b →
      s (localizationArrow Y a ≫ g) → s (localizationArrow Y b ≫ g) → s g) : s (𝟙 X) := by
  let good (a : X.thickening.B) := ∀ (Y : AffineCris S) (g : Y ⟶ X), IsUnit (g.ring a) → s g
  let K : Ideal X.thickening.B := {
    carrier := {a | good a}
    zero_mem' := by
      intro Y g h
      rw [map_zero, isUnit_zero_iff] at h
      exact empty _ _ (PrimeSpectrum.isEmpty_iff_subsingleton.mpr (subsingleton_of_zero_eq_one h))
    add_mem' := by
      intro a b ha hb Y g h
      rw [map_add] at h
      apply pair Y g (g.ring a) (g.ring b) (by
        obtain ⟨u, hu⟩ := h
        exact ⟨↑u⁻¹, ↑u⁻¹, by rw [← mul_add, ← hu, u.inv_mul]⟩)
      · exact ha _ _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g.ring a)) (g.ring a))
      · exact hb _ _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g.ring b)) (g.ring b))
    smul_mem' := by
      intro c a ha Y g h
      have hca : IsUnit (g.ring c * g.ring a) := by simpa only [smul_eq_mul, map_mul] using h
      exact ha Y g (IsUnit.mul_iff.mp hca).2 }
  have htop : K = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K h
    let p : PrimeSpectrum X.thickening.B := ⟨m, hm.isPrime⟩
    obtain ⟨Y, f, hsf, hf, hp⟩ := (covering_restrictions s).1 hs p
    obtain ⟨a, k, hpa, hk⟩ := exists_local_factor f hf (𝟙 X) p hp
    rw [localization_ambient_range] at hpa
    apply hpa
    apply hKm
    intro V g hg
    obtain ⟨l, hl⟩ := factor_localization g a hg
    have hsa : s (localizationArrow X a) := by
      simpa only [hk, Category.comp_id] using s.downward_closed hsf k
    exact hl ▸ s.downward_closed hsa l
  have hone : (1 : X.thickening.B) ∈ K := htop ▸ Submodule.mem_top
  exact hone X (𝟙 X) isUnit_one

private theorem localization_overlap_factor (X : AffineCris S) {r a : X.thickening.B} (h : a ∣ r) :
    ∃ k, k ≫ localizationArrow X a = localizationArrow X r :=
  factor_localization _ a (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away r) r h)

/-- The intersection of the principal opens at `a` and `b` is the principal open at `a * b`. -/
private def basicSquare (X : AffineCris S) (a b : X.thickening.B) : Square (AffineCris S) :=
  let p := localization_overlap_factor X (dvd_mul_right a b)
  let q := localization_overlap_factor X (dvd_mul_left b a)
  ⟨p.choose, q.choose, localizationArrow X a, localizationArrow X b, p.choose_spec.trans q.choose_spec.symm⟩

private theorem basicSquare_fac (X : AffineCris S) (a b : X.thickening.B) :
    (basicSquare X a b).f₁₂ ≫ localizationArrow X a = localizationArrow X (a * b) :=
  (localization_overlap_factor X (dvd_mul_right a b)).choose_spec

private theorem basicSquare_cover (X : AffineCris S) (a b : X.thickening.B) (h : IsCoprime a b) :
    Sieve.ofTwoArrows (localizationArrow X a) (localizationArrow X b) ∈ zariski S .small X := by
  apply (covering_restrictions _).2
  intro p
  have mem (c : X.thickening.B) (hc : c ∉ p.asIdeal) :
      p ∈ Set.range ((ambientSpec S .small).map (localizationArrow X c)) :=
    (localization_ambient_range X c).symm ▸ hc
  by_cases ha : a ∈ p.asIdeal
  · have hb : b ∉ p.asIdeal := by
      obtain ⟨c, d, e⟩ := h
      intro hb
      apply p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr ?_)
      exact e ▸ p.asIdeal.add_mem (p.asIdeal.mul_mem_left c ha) (p.asIdeal.mul_mem_left d hb)
    exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.right, localization_restriction X b, mem b hb⟩
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left, localization_restriction X a, mem a ha⟩

private theorem res_comp {P : (AffineCris S)ᵒᵖ ⥤ ModuleCat.{u+1} A} {X Y Z : AffineCris S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (z : P.obj (op Z)) :
    P.map (f ≫ g).op z = P.map f.op (P.map g.op z) :=
  congrArg (fun k : P.obj (op Z) ⟶ P.obj (op X) ↦ k z) (P.map_comp g.op f.op)

private theorem lift_section_pair {P : (AffineCris S)ᵒᵖ ⥤ ModuleCat.{u+1} A}
    {H : Sheaf (zariski S) (ModuleCat.{u+1} A)} (η : P ⟶ H.obj)
    (d : Square (AffineCris S))
    (hc : Sieve.ofTwoArrows d.f₂₄ d.f₃₄ ∈ (zariski S) d.X₄)
    (hi : Function.Injective (η.app (op d.X₁)))
    (hpair : ∀ x y, P.map d.f₁₂.op x = P.map d.f₁₃.op y →
      ∃! z, P.map d.f₂₄.op z = x ∧ P.map d.f₃₄.op z = y)
    (t : H.obj.obj (op d.X₄)) (v : P.obj (op d.X₂)) (w : P.obj (op d.X₃))
    (hv : η.app _ v = H.obj.map d.f₂₄.op t) (hw : η.app _ w = H.obj.map d.f₃₄.op t) :
    ∃ z, η.app _ z = t := by
  have hh : H.obj.map d.f₁₂.op (η.app _ v) = H.obj.map d.f₁₃.op (η.app _ w) := by
    rw [hv, hw, ← res_comp, ← res_comp, d.fac]
  have hp' : P.map d.f₁₂.op v = P.map d.f₁₃.op w := hi (by simpa only [NatTrans.naturality_apply] using hh)
  obtain ⟨z, ⟨hzv,hzw⟩, _⟩ := hpair v w hp'
  let eqs := Presheaf.equalizerSieve (F := H.obj) (η.app _ z) t
  have hle : Sieve.ofTwoArrows d.f₂₄ d.f₃₄ ≤ eqs := by
    rw [Sieve.ofTwoArrows, Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    rintro (_ | _)
    · change H.obj.map d.f₂₄.op (η.app _ z) = H.obj.map d.f₂₄.op t
      rw [← NatTrans.naturality_apply, hzv, hv]
    · change H.obj.map d.f₃₄.op (η.app _ z) = H.obj.map d.f₃₄.op t
      rw [← NatTrans.naturality_apply, hzw, hw]
  exact ⟨z, H.isSeparated _ eqs ((zariski S).superset_covering hle hc) _ _ (fun _ _ hf ↦ hf)⟩

private theorem sheaf_of_binary_patching (P : (AffineCris S)ᵒᵖ ⥤ ModuleCat.{u+1} A)
    (hempty : ∀ Y : AffineCris S, IsEmpty (PrimeSpectrum Y.thickening.B) → Subsingleton (P.obj (op Y)))
    (hpair : ∀ (Y : AffineCris S) (a b : Y.thickening.B), IsCoprime a b →
      let d := basicSquare Y a b
      ∀ x y, P.map d.f₁₂.op x = P.map d.f₁₃.op y →
        ∃! z, P.map d.f₂₄.op z = x ∧ P.map d.f₃₄.op z = y) :
    Presheaf.IsSheaf (zariski S) P := by
  let J := zariski S
  let D := ModuleCat.{u+1} A
  have : HasLimits D := ModuleCat.hasLimits
  have : ∀ X : AffineCris S, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D) :=
    forget_preserves_cover_colimits S
  have : J.WEqualsLocallyBijective D := by infer_instance
  let H := (presheafToSheaf J D).obj P
  let η := toSheafify J P
  have hinj (X : AffineCris S) : Function.Injective (η.app (op X)) := by
    intro x y h
    let s := Presheaf.equalizerSieve (F := P) x y
    have he := covering_sieve_induction s (Presheaf.equalizerSieve_mem J η x y h)
    have hx : s (𝟙 X) := he (fun Y g hY ↦ (hempty Y hY).elim _ _) (by
      intro Y g a b hab ha hb
      let d := basicSquare Y a b
      let x' := P.map g.op x
      let y' := P.map g.op y
      have qa : P.map d.f₂₄.op x' = P.map d.f₂₄.op y' := by
        change P.map (_ ≫ g).op x = P.map (_ ≫ g).op y at ha
        exact (res_comp d.f₂₄ g x).symm.trans (ha.trans (res_comp d.f₂₄ g y))
      have qb : P.map d.f₃₄.op x' = P.map d.f₃₄.op y' := by
        change P.map (_ ≫ g).op x = P.map (_ ≫ g).op y at hb
        exact (res_comp d.f₃₄ g x).symm.trans (hb.trans (res_comp d.f₃₄ g y))
      have hc : P.map d.f₁₂.op (P.map d.f₂₄.op y') = P.map d.f₁₃.op (P.map d.f₃₄.op y') :=
        (res_comp _ _ y').symm.trans ((congrArg (fun k : d.X₁ ⟶ Y ↦ P.map k.op y') d.fac).trans (res_comp _ _ y'))
      exact (hpair Y a b hab _ _ hc).unique ⟨qa,qb⟩ ⟨rfl,rfl⟩)
    change P.map (𝟙 (op X)) x = P.map (𝟙 (op X)) y at hx
    simpa only [P.map_id, ModuleCat.id_apply] using hx
  have hsurj (X : AffineCris S) : Function.Surjective (η.app (op X)) := by
    intro x
    let s := Presheaf.imageSieve η x
    have he := covering_sieve_induction s (Presheaf.imageSieve_mem J η x)
    have hx : s (𝟙 X) := he (by
      intro Y g hY
      refine ⟨0, ?_⟩
      apply H.isSeparated Y (⊥ : Sieve Y) ((covering_restrictions _).2 fun p ↦ (hY.false p).elim)
      exact fun _ _ hf ↦ hf.elim) (by
      intro Y g a b hab ha hb
      let d := basicSquare Y a b
      obtain ⟨v,hv⟩ := ha
      obtain ⟨w,hw⟩ := hb
      exact lift_section_pair (H := H) η d (basicSquare_cover Y a b hab)
        (hinj d.X₁) (hpair Y a b hab) (H.obj.map g.op x) v w
        (hv.trans (res_comp (P := H.obj) _ g x)) (hw.trans (res_comp (P := H.obj) _ g x)))
    obtain ⟨z,hz⟩ := hx
    exact ⟨z, hz.trans (congrArg (fun k : H.obj.obj (op X) ⟶ _ ↦ k x) (H.obj.map_id _))⟩
  have (X : (AffineCris S)ᵒᵖ) : IsIso (η.app X) := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨hinj X.unop, hsurj X.unop⟩
  have : IsIso η := NatIso.isIso_of_isIso_app _
  exact (Presheaf.isSheaf_of_iso_iff (asIso η)).2 H.property

end

section
open scoped KaehlerDifferential
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    {I : Ideal B} {J : Ideal C}
    (δ : DividedPowers I) (ε : DividedPowers J) (U : Submonoid B) [IsLocalization U C]

private theorem localized_relations
    (hIJ : I.map (algebraMap B C) = J)
    (hf : δ.IsDPMorphism ε (algebraMap B C)) :
    (dividedPowerDifferentialRelations (A := A) δ).localized' C U (KaehlerDifferential.map A A B C) =
      dividedPowerDifferentialRelations (A := A) ε := by
  let φ := KaehlerDifferential.map A A B C
  let D := (KaehlerDifferential.D A C).toLinearMap.toAddMonoidHom
  have hin (x : I) : algebraMap B C x ∈ J := hf.ideal_comp (Ideal.mem_map_of_mem _ x.property)
  have hφ (x : I) (n : ℕ) : φ (dividedPowerDifferentialRelation (A := A) δ x n) =
      dpRelation ε D (algebraMap B C x) n := by
    simp only [φ, dividedPowerDifferentialRelation, dpRelation, map_sub, map_smul,
      KaehlerDifferential.map_D]
    change _ - _ = KaehlerDifferential.D A C (ε.dpow (n+1) (algebraMap B C x)) -
      ε.dpow n (algebraMap B C x) • KaehlerDifferential.D A C (algebraMap B C x)
    rw [hf.dpow_comp _ x.property, hf.dpow_comp _ x.property, IsScalarTower.algebraMap_smul]
  rw [dividedPowerDifferentialRelations, Submodule.localized'_span]
  let V := Submodule.span C (φ '' Set.range fun z : I × ℕ ↦ dividedPowerDifferentialRelation (A := A) δ z.1 z.2)
  change V = _
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨⟨x,n⟩,rfl⟩,rfl⟩
    rw [hφ]
    change dividedPowerDifferentialRelation (A := A) ε ⟨_, hin x⟩ n ∈ dividedPowerDifferentialRelations (A := A) ε
    apply Submodule.subset_span
    exact ⟨(⟨_, hin x⟩, n), rfl⟩
  · rintro _ ⟨⟨x,n⟩,rfl⟩
    let E := algebraMap B C '' (I : Set B)
    have hE : E ⊆ J := by
      rintro _ ⟨b,hb,rfl⟩
      exact hin ⟨b,hb⟩
    have hgen : ∀ b ∈ E, ∀ n, dpRelation ε D b n ∈ V := by
      rintro _ ⟨b,hb,rfl⟩ n
      rw [← hφ ⟨b,hb⟩ n]
      exact Submodule.subset_span ⟨_, ⟨(⟨b,hb⟩,n), rfl⟩, rfl⟩
    have hx : x.val ∈ Submodule.span C E := hIJ.symm ▸ x.property
    exact dpRelation_mem_of_mem_span (D := D) (KaehlerDifferential.D A C).leibniz V hE hgen hx n

end

section
open scoped KaehlerDifferential
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    {I : Ideal B} {J : Ideal C}
    (δ : DividedPowers I) (ε : DividedPowers J) (U : Submonoid B) [IsLocalization U C]
private theorem localized_omega_map
    (hIJ : I.map (algebraMap B C) = J)
    (hf : δ.IsDPMorphism ε (algebraMap B C))
    (f : dividedPowerDifferentials (A := A) δ →ₗ[B] dividedPowerDifferentials (A := A) ε)
    (h : ∀ b, f (dividedPowerDifferential (A := A) δ b) = dividedPowerDifferential (A := A) ε (algebraMap B C b)) :
    IsLocalizedModule U f := by
  let T := dividedPowerDifferentialRelations (A := A) δ
  let φ := KaehlerDifferential.map A A B C
  let l := T.toLocalizedQuotient' C U φ
  let e := Submodule.quotEquivOfEq _ _ (localized_relations (A := A) δ ε U hIJ hf)
  let e' := e.restrictScalars B
  have he : f = e'.toLinearMap.comp l := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span B (Set.range (dividedPowerDifferential (A := A) δ)) :=
      by
        rw [dividedPowerDifferentials_span (A := A) δ]
        exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b,rfl⟩ := hw
      rw [h]
      change _ = e (Submodule.Quotient.mk (φ (KaehlerDifferential.D A B b)))
      rw [Submodule.quotEquivOfEq_mk, KaehlerDifferential.map_D]
      rfl
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul b x _ hx => rw [map_smul, map_smul, hx]
  rw [he]
  exact IsLocalizedModule.of_linearEquiv U l e'
end

section

open TensorProduct TauCeti

variable {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module B N]
    [AddCommGroup L] [Module C L]
private theorem patch_overlap
    (e : B ⊗[R] M ≃ₗ[B] N) (e' : C ⊗[R] M ≃ₗ[C] L)
    (h : N →ₛₗ[algebraMap B C] L)
    (hh : ∀ m, h (e (1 ⊗ₜ m)) = e' (1 ⊗ₜ m)) (z : B ⊗[R] M) :
    e' (((IsScalarTower.toAlgHom R B C).toLinearMap.rTensor M) z) = h (e z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    change e' (algebraMap B C b ⊗ₜ m) = h (e (b ⊗ₜ m))
    rw [show b ⊗ₜ[R] m = b • (1 ⊗ₜ[R] m) by rw [smul_tmul', smul_eq_mul, mul_one],
      show algebraMap B C b ⊗ₜ[R] m = algebraMap B C b • (1 ⊗ₜ[R] m) by rw [smul_tmul', smul_eq_mul, mul_one],
      e.map_smul, e'.map_smul, h.map_smulₛₗ, hh]
end
section

open TensorProduct TauCeti

variable {R B C T : Type*} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T] [Algebra B T] [Algebra C T]
    [IsScalarTower R B T] [IsScalarTower R C T] [Module.Flat R T]
    {M N L Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module B N]
    [AddCommGroup L] [Module C L] [AddCommGroup Q] [Module T Q]
private theorem patch_sections (sq : ExactSquare R B C T)
    (e₁ : B ⊗[R] M ≃ₗ[B] N) (e₂ : C ⊗[R] M ≃ₗ[C] L) (e₃ : T ⊗[R] M ≃ₗ[T] Q)
    (l : N →ₛₗ[algebraMap B T] Q) (r : L →ₛₗ[algebraMap C T] Q)
    (hl : ∀ m, l (e₁ (1 ⊗ₜ m)) = e₃ (1 ⊗ₜ m))
    (hr : ∀ m, r (e₂ (1 ⊗ₜ m)) = e₃ (1 ⊗ₜ m))
    (x : N) (y : L) (h : l x = r y) :
    ∃! m : M, e₁ (1 ⊗ₜ m) = x ∧ e₂ (1 ⊗ₜ m) = y := by
  let z := (e₁.symm x, e₂.symm y)
  have hz : patchingDifference R B C T M z = 0 := by
    rw [patchingDifference_apply, sub_eq_zero]
    apply e₃.injective
    rw [patch_overlap e₁ e₃ l hl, patch_overlap e₂ e₃ r hr]
    exact ((congrArg l (e₁.apply_symm_apply x)).trans h).trans (congrArg r (e₂.apply_symm_apply y)).symm
  obtain ⟨m, hm⟩ := (sq.exact_patchingDiagonal_patchingDifference M z).1 hz
  rw [patchingDiagonal_apply] at hm
  have h₁ : x = e₁ (1 ⊗ₜ m) := e₁.symm_apply_eq.mp (congrArg Prod.fst hm).symm
  have h₂ : y = e₂ (1 ⊗ₜ m) := e₂.symm_apply_eq.mp (congrArg Prod.snd hm).symm
  refine ⟨m, ⟨h₁.symm,h₂.symm⟩, fun n hn ↦ ?_⟩
  apply sq.injective_patchingDiagonal_of_flat_overlap M
  simp only [patchingDiagonal_apply]
  exact Prod.ext (e₁.injective (hn.1.trans h₁)) (e₂.injective (hn.2.trans h₂))
end

section Forms

/-- Paper: GB Corollary 5.2.2, p. 30. Surjective maps of ambient PD algebras
induce surjections on the coefficient modules. -/
@[expose] def PreservesSurjections (F : Coeff S) : Prop :=
  ∀ ⦃X Y : AffineCris S⦄ (f : X ⟶ Y), Function.Surjective f.ring →
    Function.Surjective (F.sheaf.obj.map f.op)

/-- Paper: GB Corollary 5.2.2, p. 30. A crystal takes PD ring surjections to
surjections of modules. -/
theorem crystal_preservesSurjections (F : Coeff S) (hF : IsCrystal F) :
    PreservesSurjections F := by
  intro X Y f hf
  exact crystal_surjective hF f hf

/-- An affine open of an affine scheme of finite type over A is still of
finite type over A. This supplies the hypothesis of the GB §2.2 conormal model. -/
theorem open_finiteType [Algebra.FiniteType A S.R] (X : AffineCris S) :
    Algebra.FiniteType A X.openBase.R := by
  let : Algebra S.R X.openBase.R := X.inclusion.toRingHom.toAlgebra
  have : IsScalarTower A S.R X.openBase.R :=
    IsScalarTower.of_algebraMap_eq' X.inclusion.comp_algebraMap.symm
  have := X.isOpen rfl
  have h : RingHom.FiniteType X.inclusion.toRingHom :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.LocallyOfFiniteType)
      (φ := CommRingCat.ofHom X.inclusion.toRingHom)).mp inferInstance
  have : Algebra.FiniteType S.R X.openBase.R := h
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType A S.R) this

attribute [local instance] open_finiteType

section

variable (F : Coeff S) (μ : ℕ)
local notation:max "sections" X:arg => F.sheaf.obj.obj (op X)

private def coeffSemi {X Y : AffineCris S} (f : X ⟶ Y) :
    sections Y →ₛₗ[f.ring.toRingHom] sections X where
  toFun := F.sheaf.obj.map f.op
  map_add' := map_add _
  map_smul' := F.restrict_smul f

private def rawSemi {X Y : AffineCris S} (f : X ⟶ Y) :
    (sections Y ⊗[Y.thickening.B]
    dividedPowerDifferentialForms (A := A) Y.thickening.B.dividedPowers μ) →ₛₗ[f.ring.toRingHom] (sections X ⊗[X.thickening.B]
    dividedPowerDifferentialForms (A := A) X.thickening.B.dividedPowers μ) :=
  TensorProduct.map (coeffSemi F f) (mapDifferentialFormsOfDPMorphism
    Y.thickening.B.ideal Y.thickening.B.dividedPowers X.thickening.B.dividedPowers f.ring f.pd μ)

private def rawValue (X : AffineCris S) : ModuleCat.{u+1} A :=
  letI : Module A (sections X ⊗[X.thickening.B]
    dividedPowerDifferentialForms (A := A) X.thickening.B.dividedPowers μ) := Module.compHom _ (algebraMap A X.thickening.B)
  ModuleCat.of A (sections X ⊗[X.thickening.B]
    dividedPowerDifferentialForms (A := A) X.thickening.B.dividedPowers μ)

private instance valueModule (X : AffineCris S) : Module X.thickening.B (rawValue F μ X) :=
  inferInstanceAs (Module X.thickening.B (sections X ⊗[X.thickening.B]
    dividedPowerDifferentialForms (A := A) X.thickening.B.dividedPowers μ))

private def rawMap {X Y : AffineCris S} (f : X ⟶ Y) : rawValue F μ Y ⟶ rawValue F μ X :=
  letI : Module A (sections X ⊗[X.thickening.B]
    dividedPowerDifferentialForms (A := A) X.thickening.B.dividedPowers μ) := Module.compHom _ (algebraMap A X.thickening.B)
  letI : Module A (sections Y ⊗[Y.thickening.B]
    dividedPowerDifferentialForms (A := A) Y.thickening.B.dividedPowers μ) := Module.compHom _ (algebraMap A Y.thickening.B)
  ModuleCat.ofHom {
    toFun := rawSemi F μ f
    map_add' := map_add _
    map_smul' a x := by
      change rawSemi F μ f ((algebraMap A Y.thickening.B a) • x) = (algebraMap A X.thickening.B a) • _
      exact ((rawSemi F μ f).map_smulₛₗ _ _).trans (congrArg (· • rawSemi F μ f x) (f.ring.commutes a)) }

/-- The restriction maps use functoriality of divided-power forms on the ambient rings. -/
private def rawPresheaf : (AffineCris S)ᵒᵖ ⥤ ModuleCat.{u+1} A where
  obj X := rawValue F μ X.unop
  map f := rawMap F μ f.unop
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change rawSemi F μ (𝟙 X.unop) z = z
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, hz, hw]
    | tmul x y =>
      apply congrArg₂ (TensorProduct.tmul _)
      · exact congrArg (fun k : sections X.unop ⟶ sections X.unop ↦ k x) (F.sheaf.obj.map_id X)
      · exact mapDifferentialFormsOfDPMorphism_id X.unop.thickening.B.ideal
          X.unop.thickening.B.dividedPowers μ _ y
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change rawSemi F μ (g.unop ≫ f.unop) z = rawSemi F μ g.unop (rawSemi F μ f.unop z)
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x y =>
      apply congrArg₂ (TensorProduct.tmul _)
      · exact congrArg (fun k : F.sheaf.obj.obj X ⟶ F.sheaf.obj.obj Z ↦ k x) (F.sheaf.obj.map_comp f g)
      · exact mapDifferentialFormsOfDPMorphism_comp X.unop.thickening.B.ideal X.unop.thickening.B.dividedPowers
          Y.unop.thickening.B.dividedPowers Z.unop.thickening.B.dividedPowers f.unop.ring g.unop.ring
          f.unop.pd g.unop.pd _ μ y

private theorem omega_equiv [Algebra.FiniteType A S.R] (T : AffineCris S) :
    ∃ e : T.thickening.Omega ≃ₗ[T.thickening.B] dividedPowerDifferentials (A := A) T.thickening.B.dividedPowers,
      ∀ b, e (T.thickening.d b) = dividedPowerDifferential (A := A) T.thickening.B.dividedPowers b := by
  let X := T.thickening
  let D := universalDividedPowerDerivation (A := A) (B := X.B)
  obtain ⟨h, hh, _⟩ := X.d_universal D
  obtain ⟨g, hg, _⟩ := dividedPowerDifferentials_lift X.B X.d
  obtain ⟨_, _, hu⟩ := X.d_universal X.d
  obtain ⟨_, _, gu⟩ := dividedPowerDifferentials_lift X.B D
  exact ⟨LinearEquiv.ofLinearMap h g
    ((gu _ fun b ↦ (congrArg h (hg b)).trans (hh b)).trans (gu _ (fun _ ↦ rfl)).symm)
    ((hu _ fun b ↦ (congrArg g (hh b)).trans (hg b)).trans (hu _ (fun _ ↦ rfl)).symm), hh⟩
section
private def linearOverBase {R T M N : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module T N] [Module R N] [IsScalarTower R T N]
    (g : M →ₛₗ[algebraMap R T] N) : M →ₗ[R] N where
  toFun := g
  map_add' := map_add g
  map_smul' r m := (g.map_smulₛₗ r m).trans (IsScalarTower.algebraMap_smul T r (g m))
end

private theorem raw_localized {X Y : AffineCris S} (f : X ⟶ Y)
    (a : Y.thickening.B) (hr : IsRestriction f) (hf : CartesianAt F f)
    (hlocal : letI := f.ring.toRingHom.toAlgebra
      IsLocalization.Away a X.thickening.B) :
    letI := f.ring.toRingHom.toAlgebra
    ∃ e : X.thickening.B ⊗[Y.thickening.B] (rawValue F μ Y) ≃ₗ[X.thickening.B]
      (rawValue F μ X), ∀ m, e (1 ⊗ₜ m) = rawSemi F μ f m := by
  let B := Y.thickening.B
  let C := X.thickening.B
  let : Algebra B C := f.ring.toRingHom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' f.ring.comp_algebraMap.symm
  have : IsLocalization.Away a C := hlocal
  let N := F.sheaf.obj.obj (op X)
  let : Module B N := Module.compHom N f.ring.toRingHom
  have : IsScalarTower B C N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let l := linearOverBase (R := B) (T := C) (N := N) (coeffSemi F f)
  obtain ⟨ec,hec⟩ := hf
  have : IsLocalizedModule (.powers a) l :=
    (isLocalizedModule_iff_isBaseChange (.powers a) C l).2 (IsBaseChange.of_equiv ec hec)
  let w := linearOverBase (R := B) (T := C) (mapDifferentialsOfDPMorphismₛₗ
    (A := A) B.ideal B.dividedPowers C.dividedPowers f.ring f.pd)
  have : IsLocalizedModule (.powers a) w :=
    localized_omega_map B.dividedPowers C.dividedPowers (.powers a) hr.2 f.pd w
      (mapDifferentialsOfDPMorphism_d (A := A) B.ideal B.dividedPowers C.dividedPowers f.ring f.pd)
  let ω := linearOverBase (R := B) (T := C) (mapDifferentialFormsOfDPMorphism
    (A := A) B.ideal B.dividedPowers C.dividedPowers f.ring f.pd μ)
  have : IsLocalizedModule (.powers a) ω :=
    IsLocalization.isLocalizedModule_of_exteriorPower C w μ (.powers a) ω
      (mapDifferentialFormsOfDPMorphism_ιMulti (A := A) B.ideal B.dividedPowers C.dividedPowers f.ring f.pd μ)
  let t := linearOverBase (R := B) (T := C) (rawSemi F μ f)
  have ht := IsLocalization.isLocalizedModule_of_tensor (.powers a) C l ω t (fun _ _ ↦ rfl)
  have hb := (isLocalizedModule_iff_isBaseChange (.powers a) C t).1 ht
  exact ⟨hb.equiv, fun m ↦ (hb.equiv_tmul 1 m).trans (one_smul _ _)⟩

private theorem raw_restrict_comp (F : Coeff S) (μ : ℕ) {X Y Z : AffineCris S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : rawValue F μ Z) :
    rawSemi F μ (f ≫ g) m = rawSemi F μ f (rawSemi F μ g m) := res_comp (P := rawPresheaf F μ) f g m

private theorem raw_localized_algebra (F : Coeff S) (μ : ℕ) {X Y : AffineCris S}
    (f : X ⟶ Y) (a : Y.thickening.B) (hr : IsRestriction f) (hf : CartesianAt F f)
    (alg : Algebra Y.thickening.B X.thickening.B) (hAlg : f.ring.toRingHom.toAlgebra = alg)
    (hlocal : @IsLocalization.Away Y.thickening.B _ a X.thickening.B _ alg) :
    letI := alg
    ∃ e : X.thickening.B ⊗[Y.thickening.B] (rawValue F μ Y) ≃ₗ[X.thickening.B]
      (rawValue F μ X), ∀ m, e (1 ⊗ₜ m) = rawSemi F μ f m := by
  subst alg
  exact raw_localized F μ f a hr hf hlocal

private theorem raw_binary_patch (F : Coeff S) (hF : qcohaffine F) (μ : ℕ)
    (X : AffineCris S) (a b : X.thickening.B) (hab : IsCoprime a b) :
    let P := rawPresheaf F μ
    let d := basicSquare X a b
    ∀ x y, P.map d.f₁₂.op x = P.map d.f₁₃.op y → ∃! z, P.map d.f₂₄.op z = x ∧ P.map d.f₃₄.op z = y := by
  intro P d x y hxy
  let R := X.thickening.B
  let B (c : R) := Localization.Away c
  let u (c : R) := localizationArrow X c
  let (c : R) : Module (B c) (rawValue F μ (localizationObject X c)) := valueModule F μ (localizationObject X c)
  have equiv (c : R) : ∃ e : (B c) ⊗[R] (rawValue F μ X) ≃ₗ[B c] rawValue F μ (localizationObject X c),
      ∀ m, e (1 ⊗ₜ m) = rawSemi F μ (u c) m :=
    raw_localized_algebra F μ (u c) c (localization_restriction X c)
      (hF _ (localization_restriction X c)) (inferInstanceAs (Algebra R (B c)))
      (toAlgebra_algebraMap (R := R) (S := B c))
      (inferInstanceAs (IsLocalization.Away c (B c)))
  let e (c : R) := (equiv c).choose
  have he (c : R) (m : rawValue F μ X) : e c (1 ⊗ₜ m) = rawSemi F μ (u c) m := (equiv c).choose_spec m
  let : Algebra (B a) (B (a*b)) := d.f₁₂.ring.toRingHom.toAlgebra
  let : Algebra (B b) (B (a*b)) := d.f₁₃.ring.toRingHom.toAlgebra
  have ha : d.f₁₂ ≫ u a = u (a*b) := basicSquare_fac X a b
  have hb : d.f₁₃ ≫ u b = u (a*b) := d.fac.symm.trans ha
  have : IsScalarTower R (B a) (B (a*b)) := IsScalarTower.of_algebraMap_eq' (congrArg (fun k ↦ Hom.ring k |>.toRingHom) ha.symm)
  have : IsScalarTower R (B b) (B (a*b)) := IsScalarTower.of_algebraMap_eq' (congrArg (fun k ↦ Hom.ring k |>.toRingHom) hb.symm)
  have hs := TauCeti.exactSquare_of_isCoprime (R₁ := B a) (R₂ := B b) (L := B (a*b)) hab
  let l : rawValue F μ (localizationObject X a) →ₛₗ[algebraMap (B a) (B (a*b))] rawValue F μ (localizationObject X (a*b)) := rawSemi F μ d.f₁₂
  let r : rawValue F μ (localizationObject X b) →ₛₗ[algebraMap (B b) (B (a*b))] rawValue F μ (localizationObject X (a*b)) := rawSemi F μ d.f₁₃
  have hl (m : rawValue F μ X) : l (e a (1 ⊗ₜ m)) = e (a*b) (1 ⊗ₜ m) := by
    rw [he, he]
    exact (raw_restrict_comp F μ d.f₁₂ (u a) m).symm.trans (congrArg (fun k ↦ rawSemi F μ k m) ha)
  have hr (m : rawValue F μ X) : r (e b (1 ⊗ₜ m)) = e (a*b) (1 ⊗ₜ m) := by
    rw [he, he]
    exact (raw_restrict_comp F μ d.f₁₃ (u b) m).symm.trans (congrArg (fun k ↦ rawSemi F μ k m) hb)
  obtain ⟨z, ⟨hz₁,hz₂⟩, hu⟩ := patch_sections hs (e a) (e b) (e (a*b)) l r hl hr x y hxy
  exact ⟨z, ⟨(he a z).symm.trans hz₁, (he b z).symm.trans hz₂⟩, fun z' ⟨h₁,h₂⟩ ↦
    hu z' ⟨(he a z').trans h₁, (he b z').trans h₂⟩⟩

private theorem raw_sheaf (F : Coeff S) (hF : qcohaffine F) (μ : ℕ) :
    Presheaf.IsSheaf (zariski S) (rawPresheaf F μ) := by
  apply sheaf_of_binary_patching _ _ (raw_binary_patch F hF μ)
  intro X h
  have := PrimeSpectrum.isEmpty_iff_subsingleton.mp h
  exact Module.subsingleton X.thickening.B (M := rawValue F μ X)

private def formCoeff (F : Coeff S) (hF : qcohaffine F) (μ : ℕ) : Coeff S where
  sheaf := ⟨rawPresheaf F μ, raw_sheaf F hF μ⟩
  action X := valueModule F μ X
  scalar _ _ _ := rfl
  restrict_smul f b x := (rawSemi F μ f).map_smulₛₗ b x

end

variable [Algebra.FiniteType A S.R]

/-- Paper: ADI Corollary A.5.2.3, p. 124. Sections of F tensor the sheaf of
PD μ-forms are the tensor products on affine thickenings. The restriction formula
on x tensor db₁ ∧ … ∧ dbμ specifies their maps on a generating family. -/
theorem exists_tensorForms (F : Coeff S) (hF : qcohaffine F) (μ : ℕ) :
    ∃ (G : Coeff S) (e : ∀ X : AffineCris S,
        (F.sheaf.obj.obj (op X)) ⊗[X.thickening.B] (⋀[X.thickening.B]^μ X.thickening.Omega) ≃ₗ[X.thickening.B]
          (G.sheaf.obj.obj (op X))),
      ∀ {X Y : AffineCris S} (f : X ⟶ Y) (x : F.sheaf.obj.obj (op Y))
        (b : Fin μ → Y.thickening.B),
        G.sheaf.obj.map f.op (e Y (x ⊗ₜ exteriorPower.ιMulti Y.thickening.B μ
          (fun i ↦ Y.thickening.d (b i)))) =
        e X ((F.sheaf.obj.map f.op x) ⊗ₜ exteriorPower.ιMulti X.thickening.B μ
          (fun i ↦ X.thickening.d (f.ring (b i)))) := by
  let e (X : AffineCris S) := (omega_equiv X).choose
  let w (X : AffineCris S) := exteriorPowerCongr μ (e X)
  let t (X : AffineCris S) := TensorProduct.congr (LinearEquiv.refl X.thickening.B (F.sheaf.obj.obj (op X))) (w X)
  have hw (X : AffineCris S) (b : Fin μ → X.thickening.B) :
      w X (exteriorPower.ιMulti X.thickening.B μ fun i ↦ X.thickening.d (b i)) =
      exteriorPower.ιMulti X.thickening.B μ fun i ↦ dividedPowerDifferential (A := A) X.thickening.B.dividedPowers (b i) := by
    exact (Crystalline.DividedPowerPolynomial.exteriorPowerCongr_ιMulti μ (e X) _).trans
      (congrArg _ (funext fun i ↦ (omega_equiv X).choose_spec (b i)))
  refine ⟨formCoeff F hF μ, t, ?_⟩
  intro X Y f x b
  change rawSemi F μ f (t Y _) = t X _
  rw [show ∀ X m z, t X (m ⊗ₜ z) = m ⊗ₜ (w X z) from fun _ _ _ ↦ rfl,
      show ∀ X m z, t X (m ⊗ₜ z) = m ⊗ₜ (w X z) from fun _ _ _ ↦ rfl, hw, hw]
  exact congrArg (fun z ↦ (F.sheaf.obj.map f.op x) ⊗ₜ[X.thickening.B] z)
    (mapDifferentialFormsOfDPMorphism_ιMulti_d Y.thickening.B.ideal Y.thickening.B.dividedPowers
      X.thickening.B.dividedPowers f.ring f.pd μ b)

/-- Paper: GB Corollary 5.2.2, p. 30. The tensor product of quasi-coherent
coefficients with the crystalline sheaf of exterior powers of PD differentials. -/
@[expose] def tensorForms (F : Coeff S) (hF : qcohaffine F) (μ : ℕ) : Coeff S :=
  (exists_tensorForms F hF μ).choose

/-! The first-order principal parts of an affine thickening have two sections.
Projection onto the differential coordinate sends their pullbacks on positive
forms to the identity and zero. The two sections agree on global sections of
every term of a resolution. -/
section

/-- First-order principal parts on the same affine open. -/
private def jet (X : AffineCris S) : AffineCris S :=
  { X with thickening := X.thickening.firstOrder }

private local instance jetAlgebra (X : AffineCris S) : Algebra X.thickening.B (jet X).thickening.B :=
  inferInstanceAs (Algebra X.thickening.B X.thickening.principalParts)

private def coords (X : AffineCris S) :
    (jet X).thickening.B ≃ₗ[X.thickening.B] X.thickening.B × X.thickening.Omega :=
  X.thickening.exists_principalParts_coordinates.choose

private def diagonal (X : AffineCris S) : X ⟶ jet X :=
  let p := X.thickening.firstOrder_sections.choose
  ⟨p.hom, AlgHom.id _ _, p.pd, p.over, rfl⟩

private def face (s : WalkingPair) (X : AffineCris S) : jet X ⟶ X :=
  let i := (X.thickening.firstOrder_sections.choose_spec.2 s).choose
  ⟨i.hom, AlgHom.id _ _, i.pd, i.over, rfl⟩

private theorem coords_fst (X : AffineCris S) (b : (jet X).thickening.B) :
    (coords X b).1 = (diagonal X).ring b := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := X.thickening.dividedSquare) b
  exact (X.thickening.exists_principalParts_coordinates.choose_spec.1 z).trans
    (RingHom.congr_fun X.thickening.firstOrder_sections.choose_spec.1 z).symm

private theorem coords_face (X : AffineCris S) (s : WalkingPair) (b : X.thickening.B) :
    coords X ((face s X).ring b) = (b, WalkingPair.casesOn (motive := fun _ ↦ X.thickening.Omega) s (X.thickening.d b) 0) := by
  let T := X.thickening
  let q : T.bOne →+* (jet X).thickening.B := Ideal.Quotient.mk T.dividedSquare
  have hi : (face s X).ring b = q (T.inclusion s b) :=
    RingHom.congr_fun (T.firstOrder_sections.choose_spec.2 s).choose_spec.1 b
  rw [hi]
  obtain ⟨_, hr, hk, _, _⟩ := T.exists_principalParts_coordinates.choose_spec
  cases s with
  | right => exact hr b
  | left =>
    obtain ⟨h, hd⟩ := T.d_apply b
    have eq := hk ⟨_, h⟩
    change coords X (q (T.inclusion .left b - T.inclusion .right b)) = (0, _) at eq
    erw [q.map_sub, (coords X).map_sub, show coords X (q (T.inclusion .right b)) = (b,0) from hr b] at eq
    rw [sub_eq_iff_eq_add] at eq
    exact eq.trans (Prod.ext (zero_add _) ((add_zero _).trans hd.symm))

private theorem diagonal_face (X : AffineCris S) (s : WalkingPair) :
    diagonal X ≫ face s X = 𝟙 X := by
  apply Hom.ext
  · exact AlgHom.ext fun x ↦ (coords_fst X _).symm.trans (congrArg Prod.fst (coords_face X s x))
  · rfl

private theorem coords_algebraMap (X : AffineCris S) (a : A) :
    coords X (algebraMap A (jet X).thickening.B a) = (algebraMap A X.thickening.B a, 0) :=
  ((face .right X).ring.commutes a) ▸ coords_face X .right _

private theorem coords_dpow (X : AffineCris S) {b : (jet X).thickening.B}
    (hb : b ∈ (jet X).thickening.B.ideal) (k : ℕ) :
    coords X ((jet X).thickening.B.dividedPowers.dpow (k+1) b) =
      (X.thickening.B.dividedPowers.dpow (k+1) (coords X b).1,
       X.thickening.B.dividedPowers.dpow k (coords X b).1 • (coords X b).2) := by
  have hx := (X.thickening.exists_principalParts_coordinates.choose_spec.2.2.2.1 b).mp hb
  have h := X.thickening.principalParts_dpow _ hx (coords X b).2 k
  change coords X ((jet X).thickening.B.dividedPowers.dpow (k+1) ((coords X).symm (coords X b))) = _ at h
  rwa [LinearEquiv.symm_apply_apply] at h

private def omegaModel (X : AffineCris S) := (omega_equiv X).choose

private def derivMap {X Y : AffineCris S} (f : X ⟶ Y) :
    Y.thickening.Omega →ₛₗ[f.ring.toRingHom] X.thickening.Omega :=
  let y := (omegaModel Y)
  let x := (omegaModel X)
  x.symm.toLinearMap.comp ((mapDifferentialsOfDPMorphismₛₗ
    (A := A) Y.thickening.B.ideal Y.thickening.B.dividedPowers X.thickening.B.dividedPowers
    f.ring f.pd).comp y.toLinearMap)

private theorem derivMap_d {X Y : AffineCris S} (f : X ⟶ Y) (b : Y.thickening.B) :
    derivMap f (Y.thickening.d b) = X.thickening.d (f.ring b) := by
  apply (omegaModel X).injective
  change omegaModel X ((omegaModel X).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change mapDifferentialsOfDPMorphism (A := A) _ _ _ f.ring f.pd
    (omegaModel Y (Y.thickening.d b)) = _
  rw [show omegaModel Y (Y.thickening.d b) = _ from (omega_equiv Y).choose_spec b,
    show omegaModel X (X.thickening.d (f.ring b)) = _ from (omega_equiv X).choose_spec _]
  exact mapDifferentialsOfDPMorphism_d _ _ _ _ _ _

private theorem d_span (X : AffineCris S) : Submodule.span X.thickening.B
    (Set.range X.thickening.d) = ⊤ := by
  let e := omegaModel X
  apply (Submodule.map_injective_of_injective e.injective)
  rw [Submodule.map_top, e.range, Submodule.map_span, ← Set.range_comp]
  exact (congrArg (fun f : X.thickening.B → _ ↦ Submodule.span X.thickening.B (Set.range f))
    (funext ((omega_equiv X).choose_spec))).trans (dividedPowerDifferentials_span _)

private theorem coords_mul (X : AffineCris S) (b c : (jet X).thickening.B) :
    coords X (b*c) = ((coords X b).1 * (coords X c).1,
      (coords X b).1 • (coords X c).2 + (coords X c).1 • (coords X b).2) :=
  X.thickening.exists_principalParts_coordinates.choose_spec.2.2.2.2 b c

private def jetRingMap {X Y : AffineCris S} (f : X ⟶ Y) :
    (jet Y).thickening.B →ₐ[A] (jet X).thickening.B where
  toFun b := (coords X).symm (f.ring (coords Y b).1, derivMap f (coords Y b).2)
  map_one' := by
    apply (coords X).injective
    rw [LinearEquiv.apply_symm_apply]
    have one (Z : AffineCris S) : coords Z 1 = (1, 0) := by
      simpa only [map_one] using coords_algebraMap Z 1
    simp only [one, map_one, map_zero]
  map_zero' := by simp only [map_zero, Prod.fst_zero, Prod.snd_zero]; exact (coords X).symm.map_zero
  map_add' b c := by
    apply (coords X).injective
    simp only [map_add, LinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  map_mul' b c := by
    apply (coords X).injective
    rw [LinearEquiv.apply_symm_apply, coords_mul, coords_mul]
    simp only [LinearEquiv.apply_symm_apply, map_mul]
    exact Prod.ext rfl (((derivMap f).map_add _ _).trans (congrArg₂ (· + ·)
      ((derivMap f).map_smulₛₗ _ _) ((derivMap f).map_smulₛₗ _ _)))
  commutes' a := by
    apply (coords X).injective
    rw [LinearEquiv.apply_symm_apply, coords_algebraMap, coords_algebraMap, map_zero, f.ring.commutes]

private theorem coords_jetRing {X Y : AffineCris S} (f : X ⟶ Y) (b : (jet Y).thickening.B) :
    coords X (jetRingMap f b) = (f.ring (coords Y b).1, derivMap f (coords Y b).2) :=
  LinearEquiv.apply_symm_apply ..

private def jetMap {X Y : AffineCris S} (f : X ⟶ Y) : jet X ⟶ jet Y where
  ring := jetRingMap f
  closed := f.closed
  over := f.over
  comm := by
    apply AlgHom.ext
    intro b
    have proj (Z : AffineCris S) (c : (jet Z).thickening.B) :
        (jet Z).thickening.augmentation c = Z.thickening.augmentation (coords Z c).1 :=
      (AlgHom.congr_fun (diagonal Z).comm c).symm.trans (congrArg _ (coords_fst Z c).symm)
    change (jet X).thickening.augmentation _ = f.closed ((jet Y).thickening.augmentation _)
    erw [proj, proj, coords_jetRing f b]
    exact AlgHom.congr_fun f.comm _
  pd := by
    have mem (Z : AffineCris S) := Z.thickening.exists_principalParts_coordinates.choose_spec.2.2.2.1
    have hm (b : (jet Y).thickening.B) (hb : b ∈ (jet Y).thickening.B.ideal) :
        jetRingMap f b ∈ (jet X).thickening.B.ideal := by
      apply (mem X _).mpr
      change (coords X (jetRingMap f b)).1 ∈ _
      rw [coords_jetRing]
      exact f.pd.ideal_comp (Ideal.mem_map_of_mem _ ((mem Y _).mp hb))
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨Ideal.map_le_iff_le_comap.mpr hm, ?_⟩
    rintro n hn b hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply (coords X).injective
    change coords X ((jet X).thickening.B.dividedPowers.dpow _ (jetRingMap f b)) = _
    erw [coords_dpow X (hm b hb), coords_jetRing f b, coords_jetRing f _, coords_dpow Y hb]
    exact Prod.ext (f.pd.dpow_comp _ ((mem Y _).mp hb))
      ((congrArg (· • derivMap f (coords Y b).2) (f.pd.dpow_comp _ ((mem Y _).mp hb))).trans
        ((derivMap f).map_smulₛₗ _ _).symm)

private theorem derivMap_id (X : AffineCris S) (v : X.thickening.Omega) :
    derivMap (𝟙 X) v = v := by
  apply (omegaModel X).injective
  change omegaModel X ((omegaModel X).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (mapDifferentialsOfDPMorphism_id (A := A) _ _) _

private theorem derivMap_comp {X Y Z : AffineCris S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (v : Z.thickening.Omega) : derivMap (f ≫ g) v = derivMap f (derivMap g v) := by
  apply (omegaModel X).injective
  change omegaModel X ((omegaModel X).symm _) =
    omegaModel X ((omegaModel X).symm (mapDifferentialsOfDPMorphismₛₗ _ _ _ f.ring f.pd
      ((omegaModel Y) ((omegaModel Y).symm _))))
  simp only [LinearEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (mapDifferentialsOfDPMorphism_comp (A := A) _ _ _ _
    g.ring f.ring g.pd f.pd) _).symm

private def jetFunctor (S : CrisBase A) [Algebra.FiniteType A S.R] : AffineCris S ⥤ AffineCris S where
  obj := jet
  map := jetMap
  map_id X := by
    apply Hom.ext
    · apply AlgHom.ext
      intro b
      apply (coords X).injective
      exact (coords_jetRing (𝟙 X) b).trans (Prod.ext rfl (derivMap_id X _))
    · rfl
  map_comp {X Y Z} f g := by
    apply Hom.ext
    · apply AlgHom.ext
      intro b
      apply (coords X).injective
      change coords X (jetRingMap (f ≫ g) b) = coords X (jetRingMap f (jetRingMap g b))
      rw [coords_jetRing, coords_jetRing, coords_jetRing, derivMap_comp]
      rfl
    · rfl

private theorem diagonal_natural {X Y : AffineCris S} (f : X ⟶ Y) :
    diagonal X ≫ jetMap f = f ≫ diagonal Y := by
  apply Hom.ext
  · apply AlgHom.ext
    intro b
    exact (coords_fst X _).symm.trans ((congrArg Prod.fst (coords_jetRing f b)).trans
      (congrArg f.ring (coords_fst Y b)))
  · rfl

private def jetFace (s : WalkingPair) : jetFunctor S ⟶ 𝟭 _ where
  app := face s
  naturality {X Y} f := by
    apply Hom.ext
    · apply AlgHom.ext
      intro b
      apply (coords X).injective
      change coords X (jetRingMap f ((face s Y).ring b)) = coords X ((face s X).ring (f.ring b))
      rw [coords_jetRing, coords_face, coords_face]
      cases s with
      | left => exact Prod.ext rfl (derivMap_d f b)
      | right => exact Prod.ext rfl (map_zero _)
    · rfl

/-- The second coordinate is a PD derivation along the diagonal. Its universal
linear map extracts the vertical part of a one-form on the first-order thickening. -/
private theorem exists_vertical (X : AffineCris S) :
    ∃ v : (jet X).thickening.Omega →ₛₗ[(diagonal X).ring.toRingHom] X.thickening.Omega,
      ∀ b, v ((jet X).thickening.d b) = (coords X b).2 := by
  let p := (diagonal X).ring
  let : Module (jet X).thickening.B X.thickening.Omega := Module.compHom _ p.toRingHom
  let l := (LinearMap.snd X.thickening.B X.thickening.B X.thickening.Omega).comp
    (coords X).toLinearMap
  let D : DividedPowerDerivation A (jet X).thickening.B (algebraMap A _) X.thickening.Omega :=
    { toDerivation := Derivation.mk' l.toAddMonoidHom.toIntLinearMap fun b c ↦ by
        exact (congrArg Prod.snd (coords_mul X b c)).trans (congrArg₂ (· + ·)
          (congrArg (· • (coords X c).2) (coords_fst X b)) (congrArg (· • (coords X b).2) (coords_fst X c)))
      map_ringHom' := fun a ↦ congrArg Prod.snd (coords_algebraMap X a)
      map_dpow' := fun n hn b hb ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        have h := (diagonal X).pd.dpow_comp (n := k) b hb
        exact (congrArg Prod.snd (coords_dpow X hb k)).trans (congrArg (· • (coords X b).2)
          ((congrArg (X.thickening.B.dividedPowers.dpow k) (coords_fst X b)).trans h)) }
  obtain ⟨v, hv, _⟩ := (jet X).thickening.d_universal D
  exact ⟨{ __ := v : _ →ₛₗ[p.toRingHom] _ }, hv⟩

private theorem diagonal_spec_surjective (X : AffineCris S) :
    Function.Surjective (PrimeSpectrum.comap (diagonal X).ring.toRingHom) := by
  let p := (diagonal X).ring.toRingHom
  have hp : Function.Surjective p := fun b ↦ ⟨(face .right X).ring b,
    (coords_fst X _).symm.trans (congrArg Prod.fst (coords_face X .right b))⟩
  intro z
  change z ∈ Set.range (PrimeSpectrum.comap p)
  rw [range_comap_of_surjective _ p hp]
  intro t ht
  have h : (coords X t).1 = 0 := (coords_fst X t).trans (RingHom.mem_ker.mp ht)
  have ht₂ : t * t = 0 := (coords X).injective (by
    rw [coords_mul, h, zero_mul, zero_smul, add_zero, map_zero]; rfl)
  exact (z.isPrime.mem_or_mem (ht₂ ▸ z.asIdeal.zero_mem)).elim id id

private theorem jet_cocontinuous (S : CrisBase A) [Algebra.FiniteType A S.R] :
    (jetFunctor S).IsCocontinuous (zariski S) (zariski S) := by
  constructor
  intro X s hs
  apply (covering_restrictions _).2
  intro p
  let B := ambientSpec S .small
  obtain ⟨Y, f, hsf, hf, hp⟩ := (covering_restrictions s).1 hs (B.map (diagonal X) p)
  obtain ⟨a, k, ha, hk⟩ := exists_local_factor f hf (diagonal X) p hp
  let l := localizationArrow X a
  refine ⟨_, l, ?_, localization_restriction X a, ha⟩
  change s (jetMap l)
  obtain ⟨g, hg⟩ := restriction_factor f hf (jetMap l) (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := diagonal_spec_surjective (localizationObject X a) z
    have eq : diagonal (localizationObject X a) ≫ jetMap l = k ≫ f :=
      (diagonal_natural l).trans hk.symm
    exact ⟨B.map k w, by
      change B.map (diagonal (localizationObject X a)) w = z at hw
      rw [← hw]
      exact (congrArg (fun g : localizationObject X a ⟶ jet X ↦ (B.map g) w) eq).symm⟩)
  exact hg ▸ s.downward_closed hsf g

private theorem tensor_generator_ext {R M V W B : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup V] [Module R V] [AddCommGroup W] (d : B → M)
    (hd : Submodule.span R (Set.range d) = ⊤) (μ : ℕ)
    (f g : (V ⊗[R] (⋀[R]^μ M)) →+ W)
    (h : ∀ (m : V) (b : Fin μ → B),
      f (m ⊗ₜ exteriorPower.ιMulti R μ (d ∘ b)) = g (m ⊗ₜ exteriorPower.ιMulti R μ (d ∘ b))) :
    f = g := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m v =>
    have hv : v ∈ Submodule.span R (exteriorPower.ιMulti R μ '' {a : Fin μ → M | Set.range a ⊆ Set.range d}) := by
      rw [exteriorPower.ιMulti_span_of_span R μ M hd]
      exact Submodule.mem_top
    induction hv using Submodule.span_induction generalizing m with
    | mem a ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp hu
      exact h m b
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | smul r x _ hx => rw [← TensorProduct.smul_tmul]; exact hx _

variable (F : Coeff S)
local notation:max "sections" X:arg => F.sheaf.obj.obj (op X)
private def formIso (hF : qcohaffine F) (μ : ℕ) (X : AffineCris S) : sections X ⊗[X.thickening.B]
    (⋀[X.thickening.B]^μ X.thickening.Omega) ≃ₗ[X.thickening.B] (tensorForms F hF μ).sheaf.obj.obj (op X) :=
  (exists_tensorForms F hF μ).choose_spec.choose X

private def generator (hF : qcohaffine F) (μ : ℕ) (X : AffineCris S) (m : sections X) (b : Fin μ → X.thickening.B) :
    (tensorForms F hF μ).sheaf.obj.obj (op X) :=
  formIso F hF μ X (m ⊗ₜ exteriorPower.ιMulti X.thickening.B μ (fun i ↦ X.thickening.d (b i)))

private theorem restrict_generator (hF : qcohaffine F) (μ : ℕ) {X Y : AffineCris S} (f : X ⟶ Y) (m : sections Y)
    (b : Fin μ → Y.thickening.B) : (tensorForms F hF μ).sheaf.obj.map f.op (generator F hF μ Y m b) =
      generator F hF μ X (F.sheaf.obj.map f.op m) (f.ring ∘ b) :=
  (exists_tensorForms F hF μ).choose_spec.choose_spec f m b

private theorem form_hom_ext (hF : qcohaffine F) (μ : ℕ) (X : AffineCris S) {W : ModuleCat.{u+1} A}
    {f g : (tensorForms F hF μ).sheaf.obj.obj (op X) ⟶ W}
    (h : ∀ m b, f (generator F hF μ X m b) = g (generator F hF μ X m b)) : f = g := by
  let e := formIso F hF μ X
  have he := tensor_generator_ext X.thickening.d (d_span X) μ
    (f.hom.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom)
    (g.hom.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom) h
  apply ModuleCat.hom_ext
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  exact DFunLike.congr_fun he w

private def transportForms (hF : qcohaffine F) (μ : ℕ) {X Y : AffineCris S} (f : X ⟶ Y)
    (v : Y.thickening.Omega →ₛₗ[f.ring.toRingHom] X.thickening.Omega) :
    (tensorForms F hF μ).sheaf.obj.obj (op Y) ⟶ (tensorForms F hF μ).sheaf.obj.obj (op X) :=
  let t := TensorProduct.map (coeffSemi F f) (ExteriorAlgebra.powMapₛₗ μ _ v)
  let l := (formIso F hF μ X).toLinearMap.comp (t.comp (formIso F hF μ Y).symm.toLinearMap)
  ModuleCat.ofHom {
    toFun := l
    map_add' := map_add _
    map_smul' a x := by
      change l (a • x) = a • l x
      rw [← (tensorForms F hF μ).scalar Y, ← (tensorForms F hF μ).scalar X, l.map_smulₛₗ]
      exact congrArg (· • l x) (f.ring.commutes a) }

private theorem transport_pure (hF : qcohaffine F) (μ : ℕ) {X Y : AffineCris S} (f : X ⟶ Y)
    (v : Y.thickening.Omega →ₛₗ[f.ring.toRingHom] X.thickening.Omega)
    (m : sections Y) (w : Fin μ → Y.thickening.Omega) :
    transportForms F hF μ f v (formIso F hF μ Y (m ⊗ₜ exteriorPower.ιMulti _ μ w)) =
      formIso F hF μ X ((F.sheaf.obj.map f.op m) ⊗ₜ exteriorPower.ιMulti _ μ (v ∘ w)) := by
  change formIso F hF μ X (TensorProduct.map _ (ExteriorAlgebra.powMapₛₗ μ _ v)
    ((formIso F hF μ Y).symm (formIso F hF μ Y _))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, ExteriorAlgebra.powMapₛₗ_ιMulti]
  rfl

private theorem restrict_eq_transport (hF : qcohaffine F) (μ : ℕ) {X Y : AffineCris S} (f : X ⟶ Y) :
    (tensorForms F hF μ).sheaf.obj.map f.op = transportForms F hF μ f (derivMap f) := by
  apply form_hom_ext F hF μ
  intro m b
  rw [restrict_generator]
  unfold generator
  rw [transport_pure]
  exact congrArg (fun w ↦ formIso F hF μ X (_ ⊗ₜ exteriorPower.ιMulti _ μ w))
    (funext fun i ↦ (derivMap_d f (b i)).symm)

private def verticalForms (hF : qcohaffine F) (μ : ℕ) (X : AffineCris S) :=
  transportForms F hF μ (diagonal X) (exists_vertical X).choose

private theorem vertical_generator (hF : qcohaffine F) (μ : ℕ) (X : AffineCris S) (m : sections (jet X)) (b : Fin μ → (jet X).thickening.B) :
    verticalForms F hF μ X (generator F hF μ (jet X) m b) =
      formIso F hF μ X ((F.sheaf.obj.map (diagonal X).op m) ⊗ₜ
        exteriorPower.ιMulti X.thickening.B μ (fun i ↦ (coords X (b i)).2)) := by
  unfold verticalForms generator
  rw [transport_pure]
  exact congrArg (fun w ↦ formIso F hF μ X (_ ⊗ₜ exteriorPower.ιMulti X.thickening.B μ w))
    (funext fun i ↦ (exists_vertical X).choose_spec (b i))

private def verticalNat (hF : qcohaffine F) (μ : ℕ) : (jetFunctor S).op ⋙ (tensorForms F hF μ).sheaf.obj ⟶ (tensorForms F hF μ).sheaf.obj where
  app X := verticalForms F hF μ X.unop
  naturality {X Y} f := by
    apply form_hom_ext F hF μ (jet X.unop)
    intro m b
    change verticalForms F hF μ Y.unop ((tensorForms F hF μ).sheaf.obj.map (jetMap f.unop).op _) =
      (tensorForms F hF μ).sheaf.obj.map f (verticalForms F hF μ X.unop _)
    have hr : (tensorForms F hF μ).sheaf.obj.map f = _ := restrict_eq_transport F hF μ f.unop
    rw [restrict_generator, vertical_generator, vertical_generator, hr, transport_pure]
    apply congrArg (formIso F hF μ Y.unop)
    apply congrArg₂ (TensorProduct.tmul _)
    · change F.sheaf.obj.map (diagonal Y.unop).op (F.sheaf.obj.map (jetMap f.unop).op m) =
        F.sheaf.obj.map f (F.sheaf.obj.map (diagonal X.unop).op m)
      have h := congrArg (fun k : Y.unop ⟶ jet X.unop ↦ F.sheaf.obj.map k.op m) (diagonal_natural f.unop)
      simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, Quiver.Hom.op_unop] using h
    · apply congrArg (exteriorPower.ιMulti _ μ)
      funext i
      exact congrArg Prod.snd (coords_jetRing f.unop (b i))

private theorem face_vertical (hF : qcohaffine F) (μ : ℕ) (s : WalkingPair) (X : AffineCris S) (hμ : 0 < μ) :
    (tensorForms F hF μ).sheaf.obj.map (face s X).op ≫ verticalForms F hF μ X =
      WalkingPair.casesOn (motive := fun _ ↦ (tensorForms F hF μ).sheaf.obj.obj (op X) ⟶ _) s (𝟙 _) 0 := by
  apply form_hom_ext F hF μ X
  intro m b
  change verticalForms F hF μ X ((tensorForms F hF μ).sheaf.obj.map (face s X).op _) = _
  rw [restrict_generator, vertical_generator]
  have hm : F.sheaf.obj.map (diagonal X).op (F.sheaf.obj.map (face s X).op m) = m := by
    have h := congrArg (fun k : X ⟶ X ↦ F.sheaf.obj.map k.op m) (diagonal_face X s)
    exact (show _ = F.sheaf.obj.map (𝟙 (op X)) m by
      simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, op_id] using h).trans
      (congrArg (fun k : sections X ⟶ sections X ↦ k m) (F.sheaf.obj.map_id (op X)))
  rw [hm]
  simp only [Function.comp_apply, coords_face]
  cases s with
  | left => rfl
  | right =>
    rw [(exteriorPower.ιMulti X.thickening.B μ).map_coord_zero (⟨0, hμ⟩ : Fin μ) rfl,
      TensorProduct.tmul_zero, map_zero]
    rfl

end

section
local notation "J" => zariski S
variable (T : AffineCris S ⥤ AffineCris S)

/-- Precompose with the endofunctor on thickenings, then sheafify. -/
private def pullOnSheaves : Sheaf J (ModuleCat.{u+1} A) ⥤ Sheaf J (ModuleCat.{u+1} A) :=
  sheafToPresheaf J _ ⋙ (Functor.whiskeringLeft _ _ _).obj T.op ⋙ presheafToSheaf J _

private local instance pullOnSheavesAdditive : (pullOnSheaves T).Additive := by
  unfold pullOnSheaves
  infer_instance

private theorem pull_preserves_homology [T.IsCocontinuous J J] : (pullOnSheaves T).PreservesHomology := by
  let V := ModuleCat.{u+1} A
  let adj := (T.op.ranAdjunction V).comp (sheafificationAdjunction J V)
  have e : pullOnSheaves T ⊣ T.sheafPushforwardCocontinuous V J J :=
    adj.restrictFullyFaithful (fullyFaithfulSheafToPresheaf J V) (Functor.FullyFaithful.id (Sheaf J V))
      (Iso.refl _) (Iso.refl _)
  have := e.isLeftAdjoint
  have : PreservesFiniteLimits (pullOnSheaves T) := by unfold pullOnSheaves; infer_instance
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels (pullOnSheaves T)

private def facePull (s : T ⟶ 𝟭 _) : 𝟭 (Sheaf J (ModuleCat.{u+1} A)) ⟶ (pullOnSheaves T) where
  app E := ⟨Functor.whiskerRight (NatTrans.op s) E.obj ≫ toSheafify J (T.op ⋙ E.obj)⟩
  naturality {E G} f := by
    apply Sheaf.hom_ext
    change f.hom ≫ Functor.whiskerRight (NatTrans.op s) G.obj ≫ _ =
      (Functor.whiskerRight (NatTrans.op s) E.obj ≫ _) ≫ sheafifyMap J (Functor.whiskerLeft T.op f.hom)
    rw [Category.assoc, ← toSheafify_naturality]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext X : 2
    exact (f.hom.naturality _).symm

private theorem sections_face_eq (s t : T ⟶ 𝟭 _) (E : Sheaf J (ModuleCat.{u+1} A)) :
    lim.map ((facePull T s).app E).hom = lim.map ((facePull T t).app E).hom := by
  apply limit.hom_ext
  intro X
  rw [limit.map_π, limit.map_π]
  change limit.π E.obj X ≫ E.obj.map (s.app X.unop).op ≫ _ =
    limit.π E.obj X ≫ E.obj.map (t.app X.unop).op ≫ _
  rw [limit.w_assoc, limit.w_assoc]

private def pullRetract {E : Sheaf J (ModuleCat.{u+1} A)} (r : T.op ⋙ E.obj ⟶ E.obj) : (pullOnSheaves T).obj E ⟶ E :=
  ⟨sheafifyLift J r E.property⟩

private theorem facePull_comp {E : Sheaf J (ModuleCat.{u+1} A)} (s : T ⟶ 𝟭 _) (r : T.op ⋙ E.obj ⟶ E.obj) :
    ((facePull T s).app E ≫ pullRetract T r).hom = Functor.whiskerRight (NatTrans.op s) E.obj ≫ r := by
  change (_ ≫ toSheafify J _) ≫ sheafifyLift J r E.property = _
  rw [Category.assoc, toSheafify_sheafifyLift]

private theorem lift_pull {E : Sheaf J (ModuleCat.{u+1} A)} (I : InjectiveResolution E) [T.IsCocontinuous J J]
    (r : (pullOnSheaves T).obj E ⟶ E) :
    ∃ b : ((pullOnSheaves T).mapHomologicalComplex upN).obj I.cocomplex ⟶ I.cocomplex,
      (pullOnSheaves T).map (I.ι.f 0) ≫ b.f 0 = r ≫ I.ι.f 0 := by
  have := pull_preserves_homology T
  let K := ((pullOnSheaves T).mapHomologicalComplex upN).obj I.cocomplex
  let a := (pullOnSheaves T).map (I.ι.f 0)
  have ha : a ≫ K.d 0 1 = 0 :=
    ((pullOnSheaves T).map_comp _ _).symm.trans
      ((congrArg (pullOnSheaves T).map I.ι_f_zero_comp_complex_d).trans ((pullOnSheaves T).map_zero _ _))
  have e₀ : (ShortComplex.mk a (K.d 0 1) ha).Exact := I.exact₀.map (pullOnSheaves T)
  have em (n : ℕ) : (K.sc' n (n+1) (n+2)).Exact := (I.exact_succ n).map (pullOnSheaves T)
  let g₀ := Injective.factorThru (r ≫ I.ι.f 0) a
  have comm₀ : a ≫ g₀ = r ≫ I.ι.f 0 := Injective.comp_factorThru _ _
  have kill₀ : a ≫ (g₀ ≫ I.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, comm₀, Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
  let g₁ := e₀.descToInjective _ kill₀
  refine ⟨CochainComplex.mkHom K I.cocomplex g₀ g₁ (e₀.comp_descToInjective _ kill₀)
    (fun n ⟨f, f', w⟩ ↦ ?_), comm₀⟩
  have kill : K.d n (n+1) ≫ (f' ≫ I.cocomplex.d (n+1) (n+2)) = 0 := by
    rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  exact ⟨(em n).descToInjective _ kill, (em n).comp_descToInjective _ kill⟩

/-- Two natural sections give the same map on global sections term by term.
If a morphism out of their pullback distinguishes them by the identity and zero,
lifting that morphism to a resolution makes the identity act as zero on cohomology. -/
private theorem derived_vanishing_of_faces [T.IsCocontinuous J J] {E : Sheaf J (ModuleCat.{u+1} A)}
    (s t : T ⟶ 𝟭 _) (r : T.op ⋙ E.obj ⟶ E.obj)
    (hs : Functor.whiskerRight (NatTrans.op s) E.obj ≫ r = 𝟙 E.obj)
    (ht : Functor.whiskerRight (NatTrans.op t) E.obj ≫ r = 0)
    (I : InjectiveResolution E) (i : ℕ) : IsZero ((derivedSections I).homology i) := by
  obtain ⟨b, hb⟩ := lift_pull T I (pullRetract T r)
  let K := ((pullOnSheaves T).mapHomologicalComplex upN).obj I.cocomplex
  let σ (v : T ⟶ 𝟭 _) : I.cocomplex ⟶ K :=
    { f := fun n ↦ (facePull T v).app (I.cocomplex.X n)
      comm' := fun n m _ ↦ ((facePull T v).naturality (I.cocomplex.d n m)).symm }
  have comm (v : T ⟶ 𝟭 _) : I.ι.f 0 ≫ ((σ v) ≫ b).f 0 =
      ((facePull T v).app E ≫ pullRetract T r) ≫ I.ι.f 0 := by
    change I.ι.f 0 ≫ (facePull T v).app _ ≫ b.f 0 = _
    have hn : I.ι.f 0 ≫ (facePull T v).app _ = (facePull T v).app E ≫ (pullOnSheaves T).map (I.ι.f 0) :=
      (facePull T v).naturality _
    rw [← Category.assoc, hn, Category.assoc, hb, Category.assoc]
  have h₁ : (facePull T s).app E ≫ pullRetract T r = 𝟙 E :=
    Sheaf.hom_ext ((facePull_comp T s r).trans hs)
  have h₀ : (facePull T t).app E ≫ pullRetract T r = 0 :=
    Sheaf.hom_ext ((facePull_comp T t r).trans ht)
  let k := σ s ≫ b - σ t ≫ b
  have h : Homotopy k (𝟙 I.cocomplex) := by
    apply InjectiveResolution.descHomotopy (𝟙 E)
    · rw [(CochainComplex.single₀ _).map_id, Category.id_comp]
      apply HomologicalComplex.from_single_hom_ext
      change I.ι.f 0 ≫ (((σ s) ≫ b).f 0 - ((σ t) ≫ b).f 0) = _
      rw [Preadditive.comp_sub, comm, comm, h₁, h₀]
      change 𝟙 E ≫ I.ι.f 0 - (0 : E ⟶ E) ≫ I.ι.f 0 = _
      erw [Category.id_comp, zero_comp, sub_zero]
    · rw [(CochainComplex.single₀ _).map_id, Category.id_comp, Category.comp_id]
  have : (lim : ((AffineCris S)ᵒᵖ ⥤ ModuleCat.{u+1} A) ⥤ _).Additive := by
    constructor
    intro X Y f g
    exact limit.hom_ext fun x ↦ by simp [Preadditive.add_comp, Preadditive.comp_add]
  let γ := (sheafToPresheaf J (ModuleCat.{u+1} A) ⋙ lim).mapHomologicalComplex upN
  have he : γ.map (σ s) = γ.map (σ t) := by
    apply HomologicalComplex.hom_ext
    exact fun n ↦ sections_face_eq T s t (I.cocomplex.X n)
  have hk : γ.map k = 0 := by
    dsimp only [k]
    rw [γ.map_sub, γ.map_comp, γ.map_comp, he, sub_self]
  have hh := ((sheafToPresheaf J (ModuleCat.{u+1} A) ⋙ lim).mapHomotopy h).homologyMap_eq i
  rw [show (sheafToPresheaf J (ModuleCat.{u+1} A) ⋙ lim).mapHomologicalComplex upN = γ from rfl, hk, γ.map_id,
    HomologicalComplex.homologyMap_zero, HomologicalComplex.homologyMap_id] at hh
  exact (IsZero.iff_id_eq_zero _).mpr hh.symm

end

/-- Paper: ADI Corollary A.5.2.3, p. 124. The derived tower calculation gives
the same positive-form vanishing for every quasi-coherent coefficient module. -/
theorem HFOmega_ADI (F : Coeff S) (hF : qcohaffine F) (μ : ℕ) (hμ : 0 < μ)
    (i : ℕ) (I : InjectiveResolution (tensorForms F hF μ).sheaf) :
    IsZero ((derivedSections I).homology i) := by
  have := jet_cocontinuous S
  apply derived_vanishing_of_faces (jetFunctor S) (jetFace .left) (jetFace .right)
    (verticalNat F hF μ) _ _ I i
  · apply NatTrans.ext
    funext X
    exact face_vertical F hF μ .left X.unop hμ
  · apply NatTrans.ext
    funext X
    exact face_vertical F hF μ .right X.unop hμ

/-- Paper: GB Corollary 5.2.2, p. 30. Positive form degree gives zero
crystalline cohomology in every cohomological degree when F preserves surjections. -/
theorem HFOmega (F : Coeff S) (hF : qcohaffine F) (hs : PreservesSurjections F)
    (μ : ℕ) (hμ : 0 < μ) (i : ℕ) (I : InjectiveResolution (tensorForms F hF μ).sheaf) :
    IsZero ((derivedSections I).homology i) := by
  have _ := hs
  exact HFOmega_ADI F hF μ hμ i I

end Forms

section StructureCrystal

/-- Paper: ADI Definition A.5.1.2, p. 123. The regular module in the
coefficient universe, with A-linear restrictions given by the ambient ring maps. -/
@[expose] def regularPresheaf (S : CrisBase A) : (AffineCris S)ᵒᵖ ⥤ ModuleCat.{u+1} A where
  obj X := ModuleCat.of A (ULift.{u+1} X.unop.thickening.B)
  map f := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (f.unop.ring.toLinearMap.comp ULift.moduleEquiv.toLinearMap))

theorem regular_isSheaf (S : CrisBase A) : Presheaf.IsSheaf (zariski S) (regularPresheaf S) := by
  have : HasLimitsOfSize.{u, u+1} (ModuleCat.{u+1} A) := ⟨fun _ _ ↦ inferInstance⟩
  apply (Presheaf.isSheaf_iff_isSheaf_comp (zariski S) (regularPresheaf S)
    (forget (ModuleCat.{u+1} A))).mpr
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  let P := structurePresheaf S ⋙ forget CommRingCat.{u}
  have h : Presieve.IsSheaf (zariski S) P :=
    (isSheaf_iff_isSheaf_of_type _ P).mp
      (Presheaf.isSheaf_comp_of_isSheaf (zariski S) (structurePresheaf S)
        (forget CommRingCat.{u}) (structure_isSheaf S))
  exact Presieve.isSheaf_comp_uliftFunctor _ h

/-- Paper: GB Lemma 5.1.3, p. 27. The structure sheaf acting on itself by multiplication. -/
@[expose] def structureModule (S : CrisBase A) : Coeff S where
  sheaf := ⟨regularPresheaf S, regular_isSheaf S⟩
  action X := inferInstanceAs (Module X.thickening.B (ULift.{u+1} X.thickening.B))
  scalar _ a x := ULift.ext (Algebra.smul_def a x.down).symm
  restrict_smul f b x := ULift.ext (map_mul f.ring b x.down)

section

open scoped Pointwise

private theorem moduleLimit_of_quotient_tower {R B : Type u} [CommRing R] [CommRing B]
    (a : R →+* B) (F : System B) (T : ℕᵒᵖ ⥤ ModuleCat.{u+1} R) :
    let K (n : ℕ) : Submodule B B := F.level n • ⊤
    let hanti : Antitone K := fun _ _ h ↦ Submodule.smul_mono (F.anti h) le_rfl
    ∀ (e : ∀ n, letI : Module R (B ⧸ K (n+1)) := Module.compHom _ a
        T.obj (op n) ≃ₗ[R] (B ⧸ K (n+1)))
      (_hc : ∀ (n : ℕ) (x : T.obj (op (n+1))),
        e n (T.map (homOfLE (Nat.le_succ n)).op x) =
          Submodule.factor (hanti (Nat.le_succ (n+1))) (e (n+1) x)),
    letI : Module R ↥(F.moduleLimit B) := Module.compHom _ a
    ∃ f : (↑(limit T) : Type (u+1)) ≃ₗ[R] ↥(F.moduleLimit B), ∀ x n,
      (f x).1 (n+1) = e n (limit.π T (op n) x) := by
  intro K hanti e hc
  let M := F.moduleLimit B
  let (n : ℕ) : Module R (B ⧸ K n) := Module.compHom _ a
  let : Module R ↥M := Module.compHom _ a
  let X := ModuleCat.of R (ULift.{u+1} ↥M)
  let p (n : ℕ) : X ⟶ T.obj (op n) := ModuleCat.ofHom
    { toFun := fun x ↦ (e n).symm (x.down.1 (n+1))
      map_add' := fun x y ↦ (e n).symm.map_add _ _
      map_smul' := fun r x ↦ (e n).symm.map_smul r (x.down.1 (n+1)) }
  have hp (n : ℕ) : p (n+1) ≫ T.map (homOfLE (Nat.le_succ n)).op = p n := by
    ext x
    exact (e n).injective ((hc n ((e (n+1)).symm (x.down.1 (n+2)))).trans
      ((congrArg (Submodule.factor (hanti (Nat.le_succ (n+1))))
        ((e (n+1)).apply_symm_apply _)).trans
        ((x.down.2 (n+1)).trans ((e n).apply_symm_apply _).symm)))
  let c : Cone T := ⟨X, NatTrans.ofOpSequence p
    (fun n ↦ (Category.id_comp _).trans (hp n).symm)⟩
  let v (s : Cone T) (x : s.pt) (n : ℕ) : B ⧸ K (n+1) :=
    e n (s.π.app (op n) x)
  let w (s : Cone T) (x : s.pt) : (n : ℕ) → B ⧸ K n :=
    fun | 0 => Submodule.factor (hanti (Nat.zero_le 1)) (v s x 0) | n+1 => v s x n
  have hw (s : Cone T) (x : s.pt) : w s x ∈ M := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      exact (hc n (s.π.app (op (n+1)) x)).symm.trans
        (congrArg (e n) (congrArg (fun f : s.pt ⟶ T.obj (op n) ↦ f x) (s.w (homOfLE (Nat.le_succ n)).op)))
  let lift (s : Cone T) : s.pt ⟶ X := ModuleCat.ofHom
    { toFun := fun x ↦ ULift.up ⟨w s x, hw s x⟩
      map_add' := fun x y ↦ ULift.ext (Subtype.ext (funext fun n ↦ by
        cases n with
        | zero =>
          exact (congrArg (Submodule.factor (hanti (Nat.zero_le 1)))
            (((e 0).toLinearMap.comp (s.π.app (op 0)).hom).map_add x y)).trans
            ((Submodule.factor (hanti (Nat.zero_le 1))).map_add _ _)
        | succ n => exact ((e n).toLinearMap.comp (s.π.app (op n)).hom).map_add x y))
      map_smul' := fun r x ↦ ULift.ext (Subtype.ext (funext fun n ↦ by
        cases n with
        | zero =>
          exact (congrArg (Submodule.factor (hanti (Nat.zero_le 1)))
            (((e 0).toLinearMap.comp (s.π.app (op 0)).hom).map_smul r x)).trans
            ((Submodule.factor (hanti (Nat.zero_le 1))).map_smul (a r) (v s x 0))
        | succ n => exact ((e n).toLinearMap.comp (s.π.app (op n)).hom).map_smul r x)) }
  have hl : IsLimit c := by
    refine ⟨lift, ?_, ?_⟩
    · intro s j
      obtain ⟨n⟩ := j
      ext x
      exact (e n).symm_apply_apply _
    · intro s m hm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      apply Subtype.ext
      funext n
      have he (n : ℕ) := congrArg (e n) (congrArg (fun f : s.pt ⟶ T.obj (op n) ↦ f x) (hm (op n)))
      have he' (n : ℕ) : (m x).down.1 (n+1) = v s x n :=
        ((e n).apply_symm_apply _).symm.trans (he n)
      cases n with
      | zero =>
        exact ((m x).down.2 0).symm.trans
          (congrArg (Submodule.factor (hanti (Nat.zero_le 1))) (he' 0))
      | succ n => exact he' n
  let i := limit.isoLimitCone ⟨c, hl⟩
  refine ⟨i.toLinearEquiv ≪≫ₗ ULift.moduleEquiv, fun x n ↦ ?_⟩
  exact ((e n).apply_symm_apply _).symm.trans
    (congrArg (e n) (congrArg (fun f : limit T ⟶ T.obj (op n) ↦ f x)
      (limit.isoLimitCone_hom_π ⟨c, hl⟩ (op n))))

end

open scoped PiTensorProduct Pointwise in
/-- Paper: GB Proposition 5.2.1, p. 28. For the structure crystal the precision
limit in each tensor degree agrees A-linearly with the factorial module completion
of the envelope. At precision n+1 the isomorphism identifies the two residue classes. -/
theorem structure_completion [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) (k : ℕ) :
    let E := compatibleEnvelope A (algebraMap A (⨂[A] (_ : Fin (k+1)), P))
      (RingHom.ker (tensorAugmentation S π k).toRingHom)
    let M := (pdSystem E.object.dividedPowers).moduleLimit E.object
    letI : Module A ↥M := Module.compHom ↥M (E.map.comp (algebraMap A _))
    let T := (Functor.curry.obj ((evaluate (nerve S π hπ)).obj (structureModule S).sheaf)).obj ⦋k⦌
    ∃ e : (↑(limit T) : Type (u+1)) ≃ₗ[A] ↥M, ∀ (x : ↑(limit T)) (n : ℕ) (b : E.object),
      ((e x).1 (n+1) = Submodule.Quotient.mk b) ↔
        (limit.π T (op n) x).down =
          (nerveIsoLevel S π hπ (⦋k⦌, op n)).inv.hom
            (Ideal.Quotient.mk (truncationIdeal E.object
              ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.zero_lt_succ _⟩) b) := by
  intro E M T
  let F := pdSystem E.object.dividedPowers
  let K (n : ℕ) : Submodule E.object E.object := F.level n • ⊤
  have hk (n : ℕ) : K n = F.level n := congrFun (System.regular_levels F) n
  have ha : Antitone K := fun _ _ h ↦ Submodule.smul_mono (F.anti h) le_rfl
  let a := E.map.comp (algebraMap A _)
  let (n : ℕ) : Module A (E.object ⧸ K n) := Module.compHom _ a
  let (n : ℕ) : Module A (E.object ⧸ F.level n) := Module.compHom _ a
  let ℓ (n : ℕ) := nerveIsoLevel S π hπ (⦋k⦌, op n)
  let L (n : ℕ) : (T.obj (op n)) ≃ₗ[A] (E.object ⧸ F.level (n+1)) :=
    ULift.moduleEquiv ≪≫ₗ
    LinearEquiv.ofLinearMap
      (ℓ n).hom.hom.toLinearMap (ℓ n).inv.hom.toLinearMap
      (LinearMap.ext fun x ↦ AlgHom.congr_fun (congrArg Cris.Hom.hom (ℓ n).inv_hom_id) x)
      (LinearMap.ext fun x ↦ AlgHom.congr_fun (congrArg Cris.Hom.hom (ℓ n).hom_inv_id) x)
  let e (n : ℕ) : T.obj (op n) ≃ₗ[A] (E.object ⧸ K (n+1)) :=
    let j := Submodule.quotEquivOfEq _ _ (hk (n+1)).symm
    L n ≪≫ₗ { toEquiv := j.toEquiv
              map_add' := j.map_add
              map_smul' := fun r x ↦ j.map_smul (a r) x }
  have he (n : ℕ) (b : E.object) :
      e n (ULift.up ((ℓ n).inv.hom (Ideal.Quotient.mk (F.level (n+1)) b))) =
        Submodule.Quotient.mk b := by
    exact (congrArg (Submodule.quotEquivOfEq _ _ (hk (n+1)).symm)
      (AlgHom.congr_fun (congrArg Cris.Hom.hom (ℓ n).inv_hom_id) _)).trans
      (Submodule.quotEquivOfEq_mk _ _ _ b)
  have hc (n : ℕ) (x : T.obj (op (n+1))) :
      e n (T.map (homOfLE (Nat.le_succ n)).op x) =
        Submodule.factor (ha (Nat.le_succ (n+1))) (e (n+1) x) := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (L (n+1) x)
    have hx : x = ULift.up ((ℓ (n+1)).inv.hom (Ideal.Quotient.mk (F.level (n+2)) b)) :=
      ((L (n+1)).symm_apply_apply x).symm.trans (congrArg (L (n+1)).symm hb.symm)
    have hs := RingHom.congr_fun (nerve_precision_step π hπ ⦋k⦌ n)
      (Ideal.Quotient.mk (F.level (n+2)) b)
    have ht : T.map (homOfLE (Nat.le_succ n)).op x =
        ULift.up ((ℓ n).inv.hom (Ideal.Quotient.mk (F.level (n+1)) b)) := by
      rw [hx]
      apply ULift.ext
      exact ((AlgHom.congr_fun (congrArg Cris.Hom.hom (ℓ n).hom_inv_id) _).symm.trans
        (congrArg (ℓ n).inv.hom hs))
    rw [ht, he, hx, he]
    rfl
  obtain ⟨f, hf⟩ := moduleLimit_of_quotient_tower a F T e hc
  refine ⟨f, fun x n b ↦ ?_⟩
  have h := hf x n
  change (f x).1 (n+1) = e n (limit.π T (op n) x) at h
  rw [h, ← he n b]
  exact ((e n).injective.eq_iff).trans ⟨congrArg ULift.down, congrArg ULift.up⟩

/-- Paper: GB Lemma 5.1.3, p. 27. The regular module is cartesian on all
arrows and is quasi-coherent on the Zariski site. -/
theorem structure_isCrystal (S : CrisBase A) : IsCrystal (structureModule S) := by
  intro X Y f
  let : Algebra Y.thickening.B X.thickening.B := f.ring.toRingHom.toAlgebra
  let e :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl X.thickening.B X.thickening.B)
      (ULift.moduleEquiv : ULift.{u+1} Y.thickening.B ≃ₗ[Y.thickening.B] Y.thickening.B) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid Y.thickening.B X.thickening.B X.thickening.B ≪≫ₗ
    ULift.moduleEquiv.symm
  refine ⟨e, fun x ↦ ULift.ext ?_⟩
  exact mul_one (f.ring x.down)

/-- Paper: GB Lemma 5.1.3, p. 27. Higher direct images of the structure
sheaf vanish, and the resolution augmentation identifies its zeroth direct image. -/
theorem RpiO_structure [Algebra.FiniteType A S.R] (I : InjectiveResolution (structureModule S).sheaf) :
    QuasiIso (((sheafToPresheaf (zariski S) (ModuleCat.{u+1} A)).mapHomologicalComplex upN).map I.ι) := by
  exact RpiO (structureModule S) (fun _ _ f _ ↦ structure_isCrystal S f) I

section

open AlgebraicGeometry
variable {T : CrisBase A}

section
variable (j : S.R →ₐ[A] T.R)
    (hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom)))

include hj in
private theorem cancel_open {B : Type u} [CommRing B] [Algebra A B]
    {a b : T.R →ₐ[A] B} (h : a.comp j = b.comp j) : a = b := by
  apply AlgHom.toRingHom_injective
  suffices h : CommRingCat.ofHom a.toRingHom = CommRingCat.ofHom b.toRingHom from
    congrArg CommRingCat.Hom.hom h
  apply Spec.map_injective
  apply (cancel_mono (Spec.map (CommRingCat.ofHom j.toRingHom))).mp
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact
    congrArg (fun t : S.R →ₐ[A] B ↦ Spec.map (CommRingCat.ofHom t.toRingHom)) h

private instance overOpenFull : (overOpen j hj).Full where
  map_surjective {X Y} f := by
    have h : (f.closed.comp Y.inclusion).comp j = X.inclusion.comp j := f.over
    exact ⟨⟨f.ring, f.closed, f.pd, f.comm, cancel_open j hj h⟩, rfl⟩

private instance overOpenFaithful : (overOpen j hj).Faithful where
  map_injective {X Y _ _} h := Hom.ext
    (congrArg (fun k : (overOpen j hj).obj X ⟶ (overOpen j hj).obj Y ↦ k.ring) h)
    (congrArg (fun k : (overOpen j hj).obj X ⟶ (overOpen j hj).obj Y ↦ k.closed) h)

private def liftOpen {X : AffineCris T} {Y : AffineCris S} (f : Y ⟶ (overOpen j hj).obj X) : AffineCris T where
  openBase := Y.openBase
  inclusion := f.closed.comp X.inclusion
  thickening := Y.thickening
  isOpen _ := by
    let a := CommRingCat.ofHom (f.closed.comp X.inclusion).toRingHom
    let b := CommRingCat.ofHom j.toRingHom
    have : IsOpenImmersion (Spec.map a ≫ Spec.map b) := by
      rw [← Spec.map_comp]
      have h : b ≫ a = CommRingCat.ofHom Y.inclusion.toRingHom :=
        congrArg (fun t : S.R →ₐ[A] Y.openBase.R ↦ CommRingCat.ofHom t.toRingHom) f.over
      rw [h]
      exact Y.isOpen rfl
    exact IsOpenImmersion.of_comp (Spec.map a) (Spec.map b)

private def liftOpenIso {X : AffineCris T} {Y : AffineCris S} (f : Y ⟶ (overOpen j hj).obj X) :
    (overOpen j hj).obj (liftOpen j hj f) ≅ Y where
  hom := ⟨AlgHom.id _ _, AlgHom.id _ _, (DividedPowers.DPMorphism.id _).isDPMorphism,
    rfl, f.over.symm⟩
  inv := ⟨AlgHom.id _ _, AlgHom.id _ _, (DividedPowers.DPMorphism.id _).isDPMorphism,
    rfl, f.over⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

private def liftOpenArrow {X : AffineCris T} {Y : AffineCris S} (f : Y ⟶ (overOpen j hj).obj X) :
    liftOpen j hj f ⟶ X := ⟨f.ring, f.closed, f.pd, f.comm, rfl⟩

end

section
universe w v
variable {C D : Type w} [Category.{v} C] [Category.{v} D] {V : Type*} [Category* V] [Abelian V]
    (U : C ⥤ D) [U.Full] [U.Faithful]
    [∀ F : C ⥤ V, U.HasPointwiseLeftKanExtension F]

private theorem lan_mono_at_image {P Q : C ⥤ V} (a : P ⟶ Q) [Mono a] (X : C) :
    Mono ((U.lan.map a).app (U.obj X)) := by
  have e := congr_app (U.lanUnit.naturality a) X
  change a.app X ≫ (U.lanUnit.app Q).app X =
    (U.lanUnit.app P).app X ≫ (U.lan.map a).app (U.obj X) at e
  rw [← IsIso.inv_comp_eq] at e
  rw [← e]
  infer_instance

private theorem lan_preserves_monos
    (lift : ∀ {X : C} {Y : D}, (U.obj X ⟶ Y) → Σ Z, U.obj Z ≅ Y) :
    (U.lan (H := V)).PreservesMonomorphisms := by
  constructor
  intro P Q a ha
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro Y
  by_cases h : Nonempty (CostructuredArrow U Y)
  · obtain ⟨c⟩ := h
    obtain ⟨X, e⟩ := lift c.hom
    have := lan_mono_at_image U a X
    have he := (U.lan.map a).naturality e.hom
    have hfac := (IsIso.inv_comp_eq _).2 he.symm
    rw [← hfac]
    infer_instance
  · have hc := U.isPointwiseLeftKanExtensionLeftKanExtensionUnit P Y
    have hz : IsZero ((U.lan.obj P).obj Y) := by
      rw [IsZero.iff_id_eq_zero]
      apply hc.hom_ext
      intro c
      exact (h ⟨c⟩).elim
    exact ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩
end
section
variable (j : S.R →ₐ[A] T.R)
    (hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom j.toRingHom)))
private theorem openContinuous :
    (overOpen j hj).IsContinuous (zariski T) (zariski S) := by
  let G := overOpen j hj
  apply Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ G fun f ↦ ⟨_, liftOpenIso j hj f⟩)
  constructor
  intro X s hs
  apply (GrothendieckTopology.mem_sInf _ _).2
  intro J hJ
  apply hJ
  intro p
  obtain ⟨Y, f, hf, hr, hp⟩ := (covering_restrictions s).1 hs p
  exact ⟨G.obj Y, G.map f, Sieve.image_mem_functorPushforward G s hf, hr, hp⟩

private theorem openCocontinuous :
    (overOpen j hj).IsCocontinuous (zariski T) (zariski S) := by
  let G := overOpen j hj
  constructor
  intro X s hs
  apply (GrothendieckTopology.mem_sInf _ _).2
  intro J hJ
  apply hJ
  intro p
  obtain ⟨Y, f, hf, hr, hp⟩ := (covering_restrictions s).1 hs p
  refine ⟨_, liftOpenArrow j hj f, ?_, hr, hp⟩
  exact s.downward_closed hf (liftOpenIso j hj f).hom

end

end

/-- Paper: ADI Proposition A.5.2.2, p. 123. On an affine open the structure
crystal can use the restriction of a common sheaf resolution. The identification
of complexes is over the identity on functions. Thus changes of charts can use
the restriction maps in comparison_naturality simultaneously. -/
theorem structure_open_resolution {T : CrisBase A} (j : S.R →ₐ[A] T.R)
    (hj : AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom j.toRingHom)))
    (I : InjectiveResolution (structureModule S).sheaf) :
    let E := evaluate (overOpen j hj).op
    ∃ (L : InjectiveResolution (structureModule T).sheaf)
      (h : (E.mapHomologicalComplex upN).obj I.cocomplex ≅
        ((sheafToPresheaf (zariski T) _).mapHomologicalComplex upN).obj L.cocomplex),
      E.map (I.ι.f 0) ≫ h.hom.f 0 = (L.ι.f 0).hom := by
  have := openContinuous j hj
  have := openCocontinuous j hj
  let V := ModuleCat.{u+1} A
  let G := overOpen j hj
  let res := G.sheafPushforwardContinuous V (zariski T) (zariski S)
  have : (G.op.lan (H := V)).PreservesMonomorphisms :=
    lan_preserves_monos G.op fun f ↦ ⟨_, (liftOpenIso j hj f.unop).symm.op⟩
  have : (Functor.sheafPullbackConstruction.sheafPullback G V (zariski T) (zariski S)).PreservesMonomorphisms := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  have : res.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G V (zariski T) (zariski S))
  have : res.IsLeftAdjoint := (G.sheafAdjunctionCocontinuous V (zariski T) (zariski S)).isLeftAdjoint
  have : res.IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G V (zariski T) (zariski S)).isRightAdjoint
  have : res.Additive := ⟨rfl⟩
  have : res.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels res
  let e := (HomologicalComplex.singleMapHomologicalComplex res upN 0).app (structureModule S).sheaf
  have : QuasiIso ((res.mapHomologicalComplex upN).map I.ι) := HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  let L : InjectiveResolution (structureModule T).sheaf :=
    { cocomplex := (res.mapHomologicalComplex upN).obj I.cocomplex
      ι := e.inv ≫ (res.mapHomologicalComplex upN).map I.ι
      injective := fun n ↦ res.injective_obj_of_injective (I.injective n)
      quasiIso := quasiIso_comp e.inv ((res.mapHomologicalComplex upN).map I.ι) }
  refine ⟨L, Iso.refl _, ?_⟩
  have he : e.inv.f 0 = 𝟙 _ := by
    have he' : e.inv.f 0 = res.map (𝟙 (structureModule S).sheaf) := by
      simpa only [e, Iso.app_inv, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
      Category.id_comp, eqToIso.hom, eqToIso.inv, eqToHom_refl, Functor.map_id] using
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self res upN 0 (structureModule S).sheaf
    exact he'.trans (res.map_id _)
  change (res.map (I.ι.f 0)).hom ≫ 𝟙 _ = (e.inv.f 0 ≫ res.map (I.ι.f 0)).hom
  rw [he, Category.id_comp, Category.comp_id]

/-- Paper: GB Remark 5.1.1, p. 27. Both resolutions used by the derived
comparison exist in the specified universes for any coefficient sheaf. -/
theorem resolutions_exist (F : Coeff S) (N : Idx ⥤ (AffineCris S)ᵒᵖ) :
    Nonempty (InjectiveResolution F.sheaf) ∧
    Nonempty (InjectiveResolution ((evaluate N).obj F.sheaf)) := by
  have : AB5 (ModuleCat.{u+1} A) := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} (ModuleCat.{u+1} A) := {}
  have : IsGrothendieckAbelian.{u+1} (Sheaf (zariski S) (ModuleCat.{u+1} A)) := {}
  have : IsGrothendieckAbelian.{u+1}
      (Sheaf (⊥ : GrothendieckTopology Idxᵒᵖ) (ModuleCat.{u+1} A)) := {}
  have : EnoughInjectives (Idx ⥤ ModuleCat.{u+1} A) :=
    EnoughInjectives.of_equivalence
      (((opOpEquivalence Idx).congrLeft).inverse ⋙ (sheafBotEquivalence _).inverse)
  exact ⟨HasInjectiveResolution.out, HasInjectiveResolution.out⟩

section

open AlgebraicGeometry
open scoped PiTensorProduct Pointwise

private theorem pd_morphism_of_bot {B C : DividedPowerRing.{u}} (f : B →+* C)
    (h : B.ideal = ⊥) : B.dividedPowers.IsDPMorphism C.dividedPowers f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem bot_pd_extends (hA : A.ideal = ⊥) {R : Type u} [CommRing R] (f : A →+* R) :
    A.dividedPowers.Extends f := by
  have h : A.ideal.map f = ⊥ := by rw [hA, Ideal.map_bot]
  let δ : DividedPowers (A.ideal.map f) := h.symm ▸ dividedPowersBot R
  exact ⟨δ, pd_morphism_of_bot (C := .of R _ δ) f hA⟩

private def trivialThickening (T : CrisBase A) : Cris T where
  B := .of T.R ⊥ (dividedPowersBot T.R)
  alg := T.alg
  compatible := by
    obtain ⟨δ, hδ⟩ := T.extends_pd
    generalize hI : A.ideal.map (algebraMap A T.R) = J at δ hδ
    have heq : (⊥ : Ideal T.R) + A.ideal.map (algebraMap A T.R) = J := by
      rw [Ideal.add_eq_sup, bot_sup_eq, hI]
    clear hI
    subst J
    exact ⟨δ, hδ, pd_morphism_of_bot (B := .of T.R ⊥ (dividedPowersBot T.R))
      (C := .of T.R _ δ) (RingHom.id T.R) rfl⟩
  augmentation := AlgHom.id _ _
  surjective := Function.surjective_id
  ker_eq := (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  bounded := ⟨1, 1, by
    dsimp only
    rw [PNat.one_coe, DividedPowers.pdFiltration_one]
    exact Submodule.smul_bot' _⟩

private def trivialBasicOpen (S : CrisBase A) (hA : A.ideal = ⊥) (s : S.R) : AffineCris S :=
  let f := algebraMap S.R (Localization.Away s)
  letI : Algebra A (Localization.Away s) := (f.comp (algebraMap A S.R)).toAlgebra
  let T : CrisBase A :=
    { R := Localization.Away s, extends_pd := bot_pd_extends hA (f.comp (algebraMap A S.R)) }
  { openBase := T
    inclusion := { toRingHom := f, commutes' := fun _ ↦ rfl }
    isOpen := fun _ ↦ Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of S.R) s
    thickening := trivialThickening T }

private theorem trivialBasicOpen_range (S : CrisBase A) (hA : A.ideal = ⊥) (s : S.R) :
    Set.range (PrimeSpectrum.comap (trivialBasicOpen S hA s).inclusion.toRingHom) =
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum S.R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away s) s

private theorem empty_open_sieve (S : CrisBase A) (hA : A.ideal = ⊥) :
    ∃ (Y : AffineCris S) (s : Sieve Y), s ∈ zariski S .small Y ∧ s ∉ indiscrete S .small Y := by
  let Y := trivialBasicOpen S hA 0
  refine ⟨Y, ⊥, ?_, ?_⟩
  · apply (GrothendieckTopology.mem_sInf _ _).2
    intro J hJ
    apply hJ Y ⊥
    intro p
    have hp : PrimeSpectrum.comap Y.inclusion.toRingHom p ∈
        Set.range (PrimeSpectrum.comap Y.inclusion.toRingHom) := ⟨p, rfl⟩
    have hh := trivialBasicOpen_range S hA 0
    exact ((PrimeSpectrum.mem_basicOpen _ _).mp (hh ▸ hp) (Ideal.zero_mem _)).elim
  · intro h
    have he : (⊥ : Sieve Y) = ⊤ := h
    have hid : (⊥ : Sieve Y) (𝟙 Y) := he.symm ▸ True.intro
    exact hid

private theorem eval_zero_not_open :
    ¬ IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℤ) (0 : ℤ)).toRingHom)) := by
  intro h
  let f := (Polynomial.aeval (R := ℤ) (0 : ℤ)).toRingHom
  let p : PrimeSpectrum (Polynomial ℤ) := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have hsp : p ⤳ PrimeSpectrum.comap f q :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  have hp : p ∈ Set.range (PrimeSpectrum.comap f) :=
    hsp.mem_open (IsOpenImmersion.isOpen_range (Spec.map (CommRingCat.ofHom f))) ⟨q, rfl⟩
  obtain ⟨r, hr⟩ := hp
  have hx : (Polynomial.X : Polynomial ℤ) ∈ (PrimeSpectrum.comap f r).asIdeal :=
    show f Polynomial.X ∈ r.asIdeal from (Polynomial.aeval_X (R := ℤ) (0 : ℤ)).symm ▸ r.asIdeal.zero_mem
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (hr ▸ hx))

private theorem tensor_pair {R P B : Type u} [CommRing R] [CommRing P] [CommRing B]
    [Algebra R P] [Algebra R B] (f : Fin 2 → P →ₐ[R] B) :
    ∃ g : (⨂[R] (_ : Fin 2), P) →ₐ[R] B,
      ∀ i : Fin 2, g.comp (PiTensorProduct.singleAlgHom i) = f i := by
  let l := (MultilinearMap.mkPiAlgebra R (Fin 2) B).compLinearMap (fun i ↦ (f i).toLinearMap)
  have hl (x : Fin 2 → P) : l x = ∏ i, f i (x i) := rfl
  have h₁ : l 1 = 1 := by simp only [hl, Pi.one_apply, map_one, Finset.prod_const_one]
  have hm (x y : Fin 2 → P) : l (x * y) = l x * l y := by
    simp only [hl, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  refine ⟨PiTensorProduct.liftAlgHom l h₁ hm, fun i ↦ AlgHom.ext fun x ↦ ?_⟩
  change PiTensorProduct.lift l (PiTensorProduct.tprod R (Pi.mulSingle i x)) = f i x
  rw [PiTensorProduct.lift.tprod, hl]
  rw [Finset.prod_eq_single i, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

private theorem distinct_nerve_factors [Algebra.FiniteType A S.R] {P : Type u} [CommRing P]
    [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (Y : Cris S) (f : Fin 2 → P →ₐ[A] Y.B) (hf : ∀ i, Y.augmentation.comp (f i) = π)
    (hb : Y.B.dividedPowers.pdFiltration 2 = ⊥) (x : P) (hx : f 0 x ≠ f 1 x) :
    nerveFactor S π hπ (⦋1⦌, op 1) 0 x ≠ nerveFactor S π hπ (⦋1⦌, op 1) 1 x := by
  obtain ⟨g, hg⟩ := tensor_pair f
  let P₂ := ⨂[A] (_ : Fin 2), P
  let b := algebraMap A P₂
  let J := RingHom.ker (tensorAugmentation S π 1).toRingHom
  have he : Y.augmentation.comp g = tensorAugmentation S π 1 := by
    apply PiTensorProduct.algHom_ext
    intro i
    rw [AlgHom.comp_assoc, hg, hf]
    exact ((exists_tensorAugmentation S π 1).exists.choose_spec i).symm
  let T : CompatibleTarget A b J :=
    { object := Y.B
      map := g.toRingHom
      carries := by
        rw [Ideal.map_le_iff_le_comap, ← Y.ker_eq, RingHom.comap_ker]
        exact (congrArg (fun h : P₂ →ₐ[A] S.R ↦ RingHom.ker h.toRingHom) he).ge
      compat := g.comp_algebraMap.symm ▸ Y.compatible }
  have hT : (((2 : ℕ) : Y.B) • Y.B.dividedPowers.pdFiltration 2) = (⊥ : Ideal Y.B) := by
    rw [hb, Submodule.smul_bot']
  obtain ⟨d, hd, _⟩ := truncatedCompatibleEnvelope_existsUnique A b J 2 2 T hT
  let e := nerveIsoLevel S π hπ (⦋1⦌, op 1)
  have hdf (i : Fin 2) : d (factor S π hπ 1 1 i x) = f i x :=
    (RingHom.congr_fun hd.1 (PiTensorProduct.singleAlgHom i x)).trans (AlgHom.congr_fun (hg i) x)
  intro h
  have h' : e.inv.hom (factor S π hπ 1 1 0 x) = e.inv.hom (factor S π hπ 1 1 1 x) := h
  have h'' := congrArg (d ∘ e.hom.hom) h'
  have hu : e.hom.hom.comp e.inv.hom = AlgHom.id _ _ := congrArg Cris.Hom.hom e.inv_hom_id
  exact hx ((hdf 0).symm.trans
    ((congrArg d (AlgHom.congr_fun hu _)).symm.trans
      (h''.trans ((congrArg d (AlgHom.congr_fun hu _)).trans (hdf 1)))))

end

/-- Joint witness on the integral polynomial line. The nonzero structure crystal
restricts to the proper open D(t). The big site also contains the closed subscheme
t = 0 over ℤ. The identity smooth presentation
has distinct tensor factors at precision two, and its precision towers have
vanishing first derived limit. -/
theorem polynomialLine_witness :
    let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
    ∃ hη : A.dividedPowers.Extends (algebraMap A (Polynomial ℤ)),
      let S : CrisBase A := { R := Polynomial ℤ, extends_pd := hη }
      letI : Algebra.Smooth A S.R :=
        ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
         inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
      let π := AlgHom.id A S.R
      let N := nerve S π Function.surjective_id
      let F := structureModule S
      ∃ X : AffineCris S,
        letI : Algebra A X.openBase.R := X.openBase.alg
        Set.range (PrimeSpectrum.comap X.inclusion.toRingHom) =
          (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℤ) : Set (PrimeSpectrum S.R)) ∧
        ¬ Function.Surjective (PrimeSpectrum.comap X.inclusion.toRingHom) ∧
        X.thickening.B.ideal = ⊥ ∧ Nontrivial (F.sheaf.obj.obj (op X)) ∧
        qcohaffine F ∧ IsCrystal F ∧
        PreservesSurjections F ∧ VanishingLimOne ((evaluate N).obj F.sheaf) ∧
        nerveFactor S π Function.surjective_id (⦋1⦌, op 1) 0 Polynomial.X ≠
          nerveFactor S π Function.surjective_id (⦋1⦌, op 1) 1 Polynomial.X ∧
        (∃ (Y : AffineCris S) (s : Sieve Y),
          s ∈ zariski S .small Y ∧ s ∉ indiscrete S .small Y) ∧
        ∃ Z : AffineCris S .big,
          letI : Algebra A Z.openBase.R := Z.openBase.alg
          Nontrivial Z.openBase.R ∧ Z.inclusion Polynomial.X = 0 ∧
          ¬ AlgebraicGeometry.IsOpenImmersion
            (AlgebraicGeometry.Spec.map (CommRingCat.ofHom Z.inclusion.toRingHom)) := by
  intro A
  obtain ⟨hη, hw⟩ := Cris.polynomialLine_witness
  refine ⟨hη, ?_⟩
  intro S π N F
  let : Algebra.Smooth A S.R :=
    ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
     inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
  let X := trivialBasicOpen S rfl Polynomial.X
  let : Algebra A X.openBase.R := X.openBase.alg
  have hX := trivialBasicOpen_range S rfl Polynomial.X
  let j : S.R →ₐ[A] ℤ := Polynomial.aeval (R := ℤ) (0 : ℤ)
  let p : PrimeSpectrum S.R := PrimeSpectrum.comap j.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  have hp : (Polynomial.X : S.R) ∈ p.asIdeal :=
    show j Polynomial.X ∈ (⊥ : Ideal ℤ) from Ideal.mem_bot.mpr (Polynomial.aeval_X (R := ℤ) (0 : ℤ))
  have hn : ¬ Function.Surjective (PrimeSpectrum.comap X.inclusion.toRingHom) := by
    intro h
    have hp' : p ∈ Set.range (PrimeSpectrum.comap X.inclusion.toRingHom) := h p
    have hh := (congrArg (fun s : Set (PrimeSpectrum S.R) ↦ p ∈ s) hX).mp hp'
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hh hp
  have hnonzero : Nontrivial X.thickening.B := by
    apply (IsLocalization.toLocalizationMap (Submonoid.powers (Polynomial.X : S.R))
      (Localization.Away (Polynomial.X : S.R))).nontrivial
    rintro ⟨n, hn⟩
    exact (pow_ne_zero n Polynomial.X_ne_zero) hn
  let Z₀ : CrisBase A := { R := ℤ, extends_pd := bot_pd_extends rfl (algebraMap A ℤ) }
  let Z : AffineCris S .big :=
    ⟨Z₀, j, fun h ↦ AffineSiteKind.noConfusion h, trivialThickening Z₀⟩
  have hc := structure_isCrystal S
  refine ⟨X, hX, hn, rfl, inferInstanceAs (Nontrivial (ULift X.thickening.B)),
    fun _ _ f _ ↦ hc f, hc, crystal_preservesSurjections F hc,
    crystal_vanishingLimOne π Function.surjective_id F hc, ?_,
    empty_open_sieve S rfl, Z, inferInstanceAs (Nontrivial ℤ), Polynomial.aeval_X _,
    eval_zero_not_open⟩
  let U := Cris.ofPresentation S π Function.surjective_id 1 1
  let : Algebra A U.B := U.alg
  let : Algebra A U.firstOrder.B := U.firstOrder.alg
  obtain ⟨f, i₀, i₁, hf, _, _, _, _, hne, hb, _⟩ := hw
  let g : Fin 2 → S.R →ₐ[A] U.firstOrder.B := ![i₀.hom.comp f, i₁.hom.comp f]
  refine distinct_nerve_factors π Function.surjective_id _ g ?_ hb Polynomial.X hne
  intro i
  fin_cases i
  · exact (AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun m ↦ m.comp f) i₀.over).trans hf)
  · exact (AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun m ↦ m.comp f) i₁.over).trans hf)

end StructureCrystal

end Masullo.AffineCris
