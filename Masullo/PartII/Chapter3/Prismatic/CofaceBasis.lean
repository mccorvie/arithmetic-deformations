module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Data.Finsupp.Basic
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial

/-! The coface argument of Bhatt and Scholze, Prisms and prismatic cohomology,
Lemma 5.4, for ADIV 5.1.2. A degreewise direct sum indexed by vertex labels
admits auxiliary codegeneracies. The actual codegeneracies need not take
basis vectors to basis vectors. -/

noncomputable section

namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicTopology

universe w u v
variable {C : Type u} [Category.{v} C] {M : Type w} [AddCommMonoid M]
variable {U V : CosimplicialObject C}

private abbrev Labels (M : Type w) [Zero M] (n : SimplexCategory) := Fin (n.len + 1) →₀ M

private def push {n m : SimplexCategory} (f : n ⟶ m) (s : Labels M n) : Labels M m :=
  Finsupp.mapDomain f.toOrderHom s

private def mask {n : SimplexCategory} (a : (Δ[1] : SSet.{0}).obj (op n))
    (s : Labels M n) : Labels M n :=
  s.filter fun i => (stdSimplex.objEquiv a).toOrderHom i = 1

private theorem push_mask {n m : SimplexCategory} (f : n ⟶ m)
    (a : (Δ[1] : SSet.{0}).obj (op m)) (s : Labels M n) :
    mask a (push f s) = push f (mask ((Δ[1] : SSet.{0}).map f.op a) s) := by
  unfold mask push
  change Finsupp.filter _ _ = Finsupp.mapDomain _ (Finsupp.filter
    (fun i => (stdSimplex.objEquiv a).toOrderHom (f.toOrderHom i) = 1) s)
  induction s using Finsupp.induction_linear with
  | zero => simp only [Finsupp.filter_zero, Finsupp.mapDomain_zero]
  | add x y hx hy => simp only [Finsupp.mapDomain_add, Finsupp.filter_add, hx, hy]
  | single i x =>
    rw [Finsupp.mapDomain_single]
    by_cases h : (stdSimplex.objEquiv a).toOrderHom (f.toOrderHom i) = 1
    · rw [Finsupp.filter_single_of_pos (fun j => (stdSimplex.objEquiv a).toOrderHom j = 1) h,
        Finsupp.filter_single_of_pos
          (fun j => (stdSimplex.objEquiv a).toOrderHom (f.toOrderHom j) = 1) h,
        Finsupp.mapDomain_single]
    · rw [Finsupp.filter_single_of_neg (fun j => (stdSimplex.objEquiv a).toOrderHom j = 1) h,
        Finsupp.filter_single_of_neg
          (fun j => (stdSimplex.objEquiv a).toOrderHom (f.toOrderHom j) = 1) h,
        Finsupp.mapDomain_zero]

private abbrev BasisMaps (M : Type w) [AddCommMonoid M] (U V : CosimplicialObject C) :=
  ∀ n : SimplexCategory, Labels M n → (U.obj n ⟶ V.obj n)

private abbrev BasisColimits (j : BasisMaps M U V) :=
  ∀ n, IsColimit (Cofan.mk (f := fun _ : Labels M n => U.obj n) (V.obj n) (j n))

variable (j : BasisMaps M U V) (col : BasisColimits j)

include col in
private theorem labels_ext {n : SimplexCategory} {X : C} (f g : V.obj n ⟶ X)
    (h : ∀ s, j n s ≫ f = j n s ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (col n) f g h

private def via {n m : SimplexCategory} (f : n ⟶ m) : V.obj n ⟶ V.obj m :=
  Cofan.IsColimit.desc (col n) (fun s => U.map f ≫ j m (push f s))

@[reassoc]
private theorem via_fac {n m : SimplexCategory} (f : n ⟶ m) (s : Labels M n) :
    j n s ≫ via j col f = U.map f ≫ j m (push f s) :=
  Cofan.IsColimit.fac (col n) (fun t => U.map f ≫ j m (push f t)) s

private def auxiliary : CosimplicialObject C where
  obj := V.obj
  map := via j col
  map_id n := by
    apply labels_ext j col
    intro s
    rw [via_fac, U.map_id, Category.id_comp, Category.comp_id]
    exact congrArg (j n) (Finsupp.mapDomain_id (v := s))
  map_comp {n m k} f g := by
    apply labels_ext j col
    intro s
    rw [via_fac, via_fac_assoc, via_fac, U.map_comp, Category.assoc]
    exact congrArg (fun t => U.map f ≫ U.map g ≫ j k t)
      (Finsupp.mapDomain_comp (v := s) (f := f.toOrderHom) (g := g.toOrderHom))

private def first : U ⟶ auxiliary j col where
  app n := j n 0
  naturality {n m} f := by
    change _ = j n 0 ≫ via j col f
    rw [via_fac]
    exact congrArg (fun t => U.map f ≫ j m t) (Finsupp.mapDomain_zero (f := f.toOrderHom)).symm

private def foldAt (n : SimplexCategory) : V.obj n ⟶ U.obj n :=
  Cofan.IsColimit.desc (col n) (fun _ => 𝟙 _)

@[reassoc]
private theorem fold_fac (n : SimplexCategory) (s : Labels M n) :
    j n s ≫ foldAt j col n = 𝟙 _ :=
  Cofan.IsColimit.fac (col n) (fun _ => 𝟙 _) s

private def foldMap : auxiliary j col ⟶ U where
  app := foldAt j col
  naturality {n m} f := by
    change via j col f ≫ foldAt j col m = foldAt j col n ≫ U.map f
    apply labels_ext j col
    intro s
    rw [via_fac_assoc, fold_fac, fold_fac_assoc, Category.comp_id]

private def cut (n : SimplexCategory) (a : (Δ[1] : SSet.{0}).obj (op n)) :
    V.obj n ⟶ V.obj n :=
  Cofan.IsColimit.desc (col n) (fun s => j n (mask a s))

@[reassoc]
private theorem cut_fac (n : SimplexCategory) (a : (Δ[1] : SSet.{0}).obj (op n))
    (s : Labels M n) : j n s ≫ cut j col n a = j n (mask a s) :=
  Cofan.IsColimit.fac (col n) (fun t => j n (mask a t)) s

variable [Preadditive C] [CategoryWithHomology C]

private theorem first_quasi :
    QuasiIso ((alternatingCofaceMapComplex C).map (first j col)) := by
  apply homotopyEquivalences_le_quasiIso C (.up ℕ)
  apply homotopyEquivalences_alternatingCofaceMapComplex_map
  refine ⟨foldMap j col, ?_, Relation.EqvGen.rel _ _ ⟨cut j col, ?_, ?_, ?_⟩⟩
  · have hs : first j col ≫ foldMap j col = 𝟙 U := by
      ext n
      exact fold_fac j col n 0
    rw [hs]
    exact Relation.EqvGen.refl _
  · intro n m f a
    change via j col f ≫ cut j col m a = cut j col n _ ≫ via j col f
    apply labels_ext j col
    intro s
    rw [via_fac_assoc, cut_fac, cut_fac_assoc, via_fac, push_mask]
  · intro n
    change cut j col n _ = foldAt j col n ≫ j n 0
    apply labels_ext j col
    intro s
    rw [cut_fac, fold_fac_assoc]
    apply congrArg (j n)
    change Finsupp.filter (fun _ => (0 : Fin 2) = 1) s = 0
    ext i
    simp
  · intro n
    change cut j col n _ = 𝟙 (V.obj n)
    apply labels_ext j col
    intro s
    rw [cut_fac, Category.comp_id]
    apply congrArg (j n)
    change Finsupp.filter (fun _ => (1 : Fin 2) = 1) s = s
    ext i
    simp

include col in
private theorem equal_d
    (hf : ∀ (n : ℕ) (i : Fin (n+2)) (s : Labels M ⦋n⦌),
      j ⦋n⦌ s ≫ V.δ i = U.δ i ≫ j ⦋n+1⦌ (push (SimplexCategory.δ i) s))
    (n : ℕ) :
    ((alternatingCofaceMapComplex C).obj (auxiliary j col)).d n (n+1) =
      ((alternatingCofaceMapComplex C).obj V).d n (n+1) := by
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change via j col (SimplexCategory.δ i) = V.δ i
  apply labels_ext j col
  intro s
  rw [via_fac, hf]
  rfl

/-- ADIV 5.1.2, auxiliary result. The zero summand inclusion is a quasi-isomorphism if
the summands in degree n are labelled by finitely supported vertex decorations and
cofaces insert a zero decoration. No compatibility of the basis with degeneracies
is required. This is the coface argument of Bhatt–Scholze, Lemma 5.4. -/
public theorem quasiIso_of_coface_basis (f : U ⟶ V)
    (ι : ∀ n : SimplexCategory, (Fin (n.len + 1) →₀ M) → (U.obj n ⟶ V.obj n))
    (hc : ∀ n, IsColimit (Cofan.mk (f := fun _ : Fin (n.len + 1) →₀ M => U.obj n)
      (V.obj n) (ι n)))
    (h0 : ∀ n, f.app n = ι n 0)
    (hf : ∀ (n : ℕ) (i : Fin (n+2)) (s : Fin (n+1) →₀ M),
      ι ⦋n⦌ s ≫ V.δ i = U.δ i ≫ ι ⦋n+1⦌ (Finsupp.mapDomain (SimplexCategory.δ i).toOrderHom s)) :
    QuasiIso ((alternatingCofaceMapComplex C).map f) := by
  let K := alternatingCofaceMapComplex C
  let e : K.obj (auxiliary ι hc) ≅ K.obj V :=
    HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl (V.obj ⦋n⦌)) (by
      intro i k h
      change i + 1 = k at h
      subst k
      exact (Category.id_comp ((K.obj V).d i (i + 1))).trans
        ((equal_d ι hc hf i).symm.trans (Category.comp_id _).symm))
  have eq : K.map f = K.map (first ι hc) ≫ e.hom := by
    ext n
    change f.app ⦋n⦌ = ι ⦋n⦌ 0 ≫ 𝟙 _
    rw [h0, Category.comp_id]
  change QuasiIso (K.map f)
  rw [eq]
  have : QuasiIso (K.map (first ι hc)) := first_quasi ι hc
  infer_instance

end Masullo.ADIV.PrimeComparison
