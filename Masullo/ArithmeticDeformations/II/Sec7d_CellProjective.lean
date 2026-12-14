module

public import Masullo.ArithmeticDeformations.II.Sec7d_CellChains
public import Masullo.ArithmeticDeformations.II.Sec7d_SimplexTensor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Projective terms of the cell complex

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
The proof refers to the usual resolution of the constant diagram on Δ.
For a nonempty finite tensor power, each dimension vector gives a projective
diagram of free modules on tuples of simplex maps. Postcomposition preserves
the vector, so lifts on these summands assemble into a lift on all cells.

The weight places cells of total dimension `n` in cohomological degree `-n`.
Only the projectivity results require a nonempty set of factors.
-/

public section
noncomputable section

namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory
open scoped Simplicial

variable {I : Type} [Fintype I] (R : Type) [CommRing R]
  {n : ℕ} {b c : SimplexCategory}

section Summands

/-- Inclusion of the free diagram for one dimension vector in total degree `n`. -/
def modulesι (d : {d : I → ℕ // ∑ i, d i = n}) :
    simplexHomFamily (fun i ↦ ⦋d.val i⦌) ⋙ ModuleCat.free R ⟶ modules R I n :=
  Functor.whiskerRight
    (show simplexHomFamily (fun i ↦ ⦋d.val i⦌) ⟶ cellFunctor I n from
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ ⟨d, x⟩
        naturality := fun _ _ _ ↦ rfl })
    (ModuleCat.free R)

@[simp↓] theorem modulesι_app_mk (d : {d : I → ℕ // ∑ i, d i = n})
    (x : ∀ i, ⦋d.val i⦌ ⟶ b) :
    ((modulesι R d).app b).hom (ModuleCat.freeMk x) = gen R (⟨d, x⟩ : Cells I b n) :=
  ModuleCat.free_map_apply (TypeCat.ofHom fun y ↦ (⟨d, y⟩ : Cells I b n)) x

variable {F : SimplexCategory ⥤ ModuleCat.{0} R}

/-- Extend a natural assignment on cells linearly to the whole diagram. -/
def modulesDesc (v : ∀ b, Cells I b n → F.obj b)
    (hv : ∀ ⦃b c⦄ (g : b ⟶ c) (x : Cells I b n), (F.map g).hom (v b x) = v c (post g x)) :
    modules R I n ⟶ F where
  app b := ModuleCat.freeDesc (M := F.obj b) (TypeCat.ofHom (v b))
  naturality b c g := by
    refine ModuleCat.free_hom_ext (X := Cells I b n) fun x ↦ ?_
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, Functor.comp_map, ModuleCat.free_map_apply,
      ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact (hv g x).symm

@[simp] theorem modulesDesc_gen (v : ∀ b, Cells I b n → F.obj b)
    (hv : ∀ ⦃b c⦄ (g : b ⟶ c) (x : Cells I b n), (F.map g).hom (v b x) = v c (post g x))
    (x : Cells I b n) :
    ((modulesDesc R v hv).app b).hom (gen R x) = v b x :=
  ModuleCat.freeDesc_apply (M := F.obj b) (TypeCat.ofHom (v b)) x

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the free diagram of cells of fixed total degree is projective
for a nonempty family of factors. Lift separately on each dimension vector. -/
instance modules_projective [Nonempty I] (n : ℕ) : Projective (modules R I n) where
  factors {E X} f e _ := by
    have lift (d : {d : I → ℕ // ∑ i, d i = n}) :
        ∃ l : simplexHomFamily (fun i ↦ ⦋d.val i⦌) ⋙ ModuleCat.free R ⟶ E,
          l ≫ e = modulesι R d ≫ f := by
      have := projective_free_simplex_family (R := R) (fun i ↦ ⦋d.val i⦌)
      exact Projective.factors (modulesι R d ≫ f) e
    choose l hl using lift
    let v (b : SimplexCategory) (x : Cells I b n) : E.obj b :=
      ((l x.1).app b).hom (ModuleCat.freeMk x.2)
    have hv : ∀ ⦃b c⦄ (g : b ⟶ c) (x : Cells I b n), (E.map g).hom (v b x) = v c (post g x) := by
      intro b c g x
      have h := (l x.1).naturality_apply g (ModuleCat.freeMk x.2)
      erw [Functor.comp_map, ModuleCat.free_map_apply] at h
      exact h.symm
    refine ⟨modulesDesc R v hv, NatTrans.ext (funext fun b ↦ gen_ext R fun x ↦ ?_)⟩
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, modulesDesc_gen]
    have h := NatTrans.congr_app (hl x.1) b
    rw [NatTrans.comp_app, NatTrans.comp_app] at h
    have hx := congrArg (fun k ↦ k.hom (ModuleCat.freeMk x.2)) h
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      modulesι_app_mk] at hx
    exact hx

end Summands

variable (r : LinearOrder I)

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: each chain term is projective in the cosimplicial module category. -/
instance chains_projective [Nonempty I] (n : ℕ) : Projective ((chains R r).X n) :=
  modules_projective R n

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the cell complex as a cohomologically indexed weight on Δ. -/
@[expose] def cellWeight : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ :=
  (chains R r).extend ComplexShape.embeddingDownNat

instance cellWeight_isStrictlyLE : (cellWeight R r).IsStrictlyLE 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyLE ((chains R r).extend ComplexShape.embeddingDownNat) 0)

instance cellWeight_projective [Nonempty I] (i : ℤ) : Projective ((cellWeight R r).X i) :=
  inferInstanceAs (Projective (((chains R r).extend ComplexShape.embeddingDownNat).X i))

/-- Boundedness above and projectivity of the terms give K-projectivity. -/
instance cellWeight_isKProjective [Nonempty I] : (cellWeight R r).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ 0

/-- The term in degree `-n` is the free diagram on the cells of total dimension `n`. -/
@[expose] def cellWeightXIso (n : ℕ) :
    (cellWeight R r).X (-(n : ℤ)) ≅ modules R I n :=
  (chains R r).extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f n)

/-- Evaluation of the degree isomorphism at a target simplex. -/
@[expose] def cellWeightXIsoApp (n : ℕ) (b : SimplexCategory) :
    ((cellWeight R r).X (-(n : ℤ))).obj b ≅ ModuleCat.of R (Cells I b n →₀ R) :=
  (cellWeightXIso R r n).app b

/-- The generator of the weight indexed by a cell. -/
@[expose] def cellWeightGen (x : Cells I b n) : ((cellWeight R r).X (-(n : ℤ))).obj b :=
  ((cellWeightXIso R r n).inv.app b).hom (gen R x)

@[simp] theorem cellWeightXIso_gen (x : Cells I b n) :
    ((cellWeightXIso R r n).hom.app b).hom (cellWeightGen R r x) = gen R x :=
  ConcreteCategory.congr_hom ((cellWeightXIso R r n).app b).inv_hom_id (gen R x)

@[simp] theorem cellWeightXIso_inv_gen (x : Cells I b n) :
    ((cellWeightXIso R r n).inv.app b).hom (gen R x) = cellWeightGen R r x := rfl

@[simp↓] theorem cellWeightXIsoApp_gen (x : Cells I b n) :
    (cellWeightXIsoApp R r n b).hom.hom (cellWeightGen R r x) = Finsupp.single x 1 :=
  cellWeightXIso_gen R r x

/-- The action of Δ on the weight postcomposes every coordinate. -/
@[simp] theorem cellWeight_map_gen (g : b ⟶ c) (x : Cells I b n) :
    (((cellWeight R r).X (-(n : ℤ))).map g).hom (cellWeightGen R r x) =
      cellWeightGen R r (post g x) := by
  have h := (cellWeightXIso R r n).inv.naturality g
  have hx := congrArg (fun k ↦ k.hom (gen R x)) h
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, map_gen, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hx
  exact hx.symm

section Evaluation

/-- Linear maps out of a term at a simplex are determined by their values on cells. -/
theorem cellWeight_gen_ext {M : ModuleCat.{0} R}
    {f g : ((cellWeight R r).X (-(n : ℤ))).obj b ⟶ M}
    (h : ∀ x : Cells I b n, f.hom (cellWeightGen R r x) = g.hom (cellWeightGen R r x)) :
    f = g := by
  apply (cancel_epi ((cellWeightXIso R r n).inv.app b)).mp
  exact gen_ext R h

variable {F : SimplexCategory ⥤ ModuleCat.{0} R}

/-- A diagram map out of degree `-n` is determined by its values on cells. -/
theorem cellWeight_hom_ext {f g : (cellWeight R r).X (-(n : ℤ)) ⟶ F}
    (h : ∀ b (x : Cells I b n),
      (f.app b).hom (cellWeightGen R r x) = (g.app b).hom (cellWeightGen R r x)) :
    f = g :=
  NatTrans.ext (funext fun b ↦ cellWeight_gen_ext R r (h b))

/-- Define a diagram map out of degree `-n` by its values on cells. -/
def cellWeightDesc (v : ∀ b, Cells I b n → F.obj b)
    (hv : ∀ ⦃b c⦄ (g : b ⟶ c) (x : Cells I b n), (F.map g).hom (v b x) = v c (post g x)) :
    (cellWeight R r).X (-(n : ℤ)) ⟶ F :=
  (cellWeightXIso R r n).hom ≫ modulesDesc R v hv

@[simp] theorem cellWeightDesc_gen (v : ∀ b, Cells I b n → F.obj b)
    (hv : ∀ ⦃b c⦄ (g : b ⟶ c) (x : Cells I b n), (F.map g).hom (v b x) = v c (post g x))
    (x : Cells I b n) :
    ((cellWeightDesc R r v hv).app b).hom (cellWeightGen R r x) = v b x := by
  rw [cellWeightDesc, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    cellWeightXIso_gen, modulesDesc_gen]

end Evaluation

/-- The cochain differential in the free diagram coordinates. -/
theorem cellWeight_d (n : ℕ) :
    (cellWeight R r).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (cellWeightXIso R r (n + 1)).hom ≫ differential R r n ≫ (cellWeightXIso R r n).inv := by
  refine ((chains R r).extend_d_eq ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f (n + 1)) (ComplexShape.embeddingDownNat_f n)).trans ?_
  exact congrArg (fun d ↦ (cellWeightXIso R r (n + 1)).hom ≫ d ≫ (cellWeightXIso R r n).inv)
    (chains_d R r n)

/-- The differential leaving degree zero vanishes. -/
@[simp] theorem cellWeight_d_zero : (cellWeight R r).d 0 1 = 0 :=
  ((cellWeight R r).isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _

/-- Transport of the chain boundary to the generators of the weight. -/
theorem cellWeight_d_gen_eq (x : Cells I b (n + 1)) :
    (((cellWeight R r).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app b).hom (cellWeightGen R r x) =
      ((cellWeightXIso R r n).inv.app b).hom
        ((((chains R r).d (n + 1) n).app b).hom (gen R x)) := by
  rw [cellWeight_d, NatTrans.comp_app, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    cellWeightXIso_gen, ModuleCat.hom_comp, LinearMap.comp_apply, chains_d]
  rfl

/-- Split the boundary by factor for use with `axis_gen_zero` and `axis_gen_succ`. -/
theorem cellWeight_d_gen_eq_sum (x : Cells I b (n + 1)) :
    (((cellWeight R r).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app b).hom (cellWeightGen R r x) =
      ∑ i, ((cellWeightXIso R r n).inv.app b).hom ((axis R r i n b).hom (gen R x)) := by
  rw [cellWeight_d_gen_eq, chains_d_gen_eq_sum, map_sum]

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the differential of a generator is the sum of the alternating
face boundaries of its positive-dimensional factors, with the tensor signs. -/
theorem cellWeight_d_gen (x : Cells I b (n + 1)) :
    (((cellWeight R r).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).app b).hom (cellWeightGen R r x) =
      ∑ i : {i : I // 0 < x.1.val i}, (-1 : R) ^ prefixDegree r x.1.val i.val •
        ∑ a : Fin (x.1.val i.val + 1), (-1 : R) ^ a.val •
          cellWeightGen R r (faceOfPos x i.val i.property a) := by
  rw [cellWeight_d_gen_eq, chains_d_gen]
  simp only [map_sum, map_smul, cellWeightXIso_inv_gen]

end Masullo.ADII.Higher.Weighted.Cell
