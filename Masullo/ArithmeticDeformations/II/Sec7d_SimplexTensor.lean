module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Masullo.ArithmeticDeformations.II.Sec7d_SimplexTensor_Imports

/-!
# Projective diagrams on the simplex category

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, lines 838–855), computes the
underlying limit by normalization or the usual resolution of the constant
diagram. The lemmas here support positive tensor powers of that resolution.

For a cosimplicial set with disjoint coface images in degree one, linearization
admits a contraction that inverts the zeroth coface on its image and kills
the remaining generators. In the opposite category this makes the alternating
face complex injective. Its normalized retract is injective too, so Dold–Kan
gives projectivity of the original diagram.

A nonempty tuple of simplex maps distinguishes the two vertices. Labelling
generators by vertices also gives the tensor result for general projectives.
-/

noncomputable section

namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CategoryTheory.Category Opposite SimplexCategory
open scoped Simplicial MonoidalCategory

section DoldKan

open AlgebraicTopology AlgebraicTopology.DoldKan

variable {C : Type*} [Category* C] [Abelian C]

/-- Extend the homotopy along a monomorphism one component at a time.
The induced null-homotopic map is the required extension of the chain map. -/
private theorem injective_of_contraction (K : ChainComplex C ℕ)
    (h : Homotopy (𝟙 K) 0) (hi : ∀ i, Injective (K.X i)) : Injective K := by
  refine ⟨fun {A B} f g _ ↦ ?_⟩
  let l : ∀ i j, B.X i ⟶ K.X j :=
    fun i j ↦ Injective.factorThru (f.f i ≫ h.hom i j) (g.f i)
  refine ⟨Homotopy.nullHomotopicMap l, ?_⟩
  have e : Homotopy.nullHomotopicMap h.hom = 𝟙 K := by
    rw [← h.sub_eq_nullHomotopicMap, sub_zero]
  rw [Homotopy.comp_nullHomotopicMap]
  simp only [l, Injective.comp_factorThru, ← Homotopy.comp_nullHomotopicMap, e, comp_id]

private theorem injective_of_alternating (X : SimplicialObject C)
    (h : Injective (AlternatingFaceMapComplex.obj X)) : Injective X := by
  apply (Abelian.DoldKan.equivalence.map_injective_iff X).mp
  have r : Retract (NormalizedMooreComplex.obj X) (AlternatingFaceMapComplex.obj X) :=
    ⟨inclusionOfMooreComplexMap X, PInftyToNormalizedMooreComplex X,
      (splitMonoInclusionOfMooreComplexMap X).id⟩
  exact r.injective

/-- Only the face identities of an extra degeneracy enter the alternating sum. -/
private def contraction (X : SimplicialObject C)
    (s : ∀ n : ℕ, X _⦋n⦌ ⟶ X _⦋n + 1⦌)
    (h₀ : ∀ n : ℕ, s n ≫ X.δ 0 = 𝟙 _)
    (h₁ : s 0 ≫ X.δ 1 = 0)
    (hs : ∀ (n : ℕ) (i : Fin (n + 2)), s (n + 1) ≫ X.δ i.succ = X.δ i ≫ s n) :
    Homotopy (𝟙 (AlternatingFaceMapComplex.obj X)) 0 where
  hom i := Pi.single (i + 1) (s i)
  zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
      simp [h₀, h₁]
    | succ i =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simp [Fin.sum_univ_succ (n := i + 2), h₀, Preadditive.sum_comp,
        Preadditive.comp_sum, hs, pow_succ]

end DoldKan

section Cofaces

variable (F : SimplexCategory ⥤ Type)

private theorem face_zero_section (n : ℕ) (x : F.obj ⦋n⦌) :
    F.map (σ 0) (F.map (δ (0 : Fin (n + 2))) x) = x := by
  have e : δ (0 : Fin (n + 2)) ≫ σ 0 = 𝟙 _ :=
    δ_comp_σ_self' (Fin.castSucc_zero.symm)
  rw [← F.map_comp_apply, e, F.map_id_apply]

private theorem face_comm (n : ℕ) (i : Fin (n + 2)) (x : F.obj ⦋n⦌) :
    F.map (δ i.succ) (F.map (δ 0) x) = F.map (δ 0) (F.map (δ i) x) := by
  have e : δ 0 ≫ δ i.succ = δ i ≫ δ 0 := by
    simpa only [Fin.castSucc_zero] using δ_comp_δ (Fin.zero_le i)
  rw [← F.map_comp_apply, ← F.map_comp_apply, e]

/-- In positive source degree, every positive coface has a retraction that
preserves the image of the zeroth coface. -/
private theorem face_retraction (n : ℕ) (i : Fin (n + 2)) :
    ∃ j : Fin (n + 1), δ i.succ ≫ σ j.succ = 𝟙 _ := by
  cases i using Fin.cases with
  | zero => exact ⟨0, δ_comp_σ_self' rfl⟩
  | succ j => exact ⟨j, δ_comp_σ_succ⟩

private theorem mem_face_zero (n : ℕ) (i : Fin (n + 2)) (x : F.obj ⦋n + 1⦌)
    (h : ∃ y, F.map (δ 0) y = F.map (δ i.succ) x) :
    ∃ y, F.map (δ 0) y = x := by
  obtain ⟨j, hj⟩ := face_retraction n i
  obtain ⟨y, hy⟩ := h
  have e : δ 0 ≫ σ j.succ = σ j ≫ δ 0 := by
    simpa only [Fin.castSucc_zero] using δ_comp_σ_of_le (Fin.zero_le j.castSucc)
  refine ⟨F.map (σ j) y, ?_⟩
  rw [← F.map_comp_apply, ← e, F.map_comp_apply, hy, ← F.map_comp_apply, hj,
    F.map_id_apply]

end Cofaces

section Linearization

variable (R : Type) [Ring R] (F : SimplexCategory ⥤ Type)

open Classical in
/-- On tuples of simplex maps this shifts all values down by one if possible,
and sends a tuple hitting the initial vertex to zero. -/
private def dropZero (n : ℕ) :
    (ModuleCat.free R).obj (F.obj ⦋n + 1⦌) ⟶ (ModuleCat.free R).obj (F.obj ⦋n⦌) :=
  ModuleCat.freeDesc (TypeCat.ofHom fun x ↦
    if ∃ y, F.map (δ 0) y = x then ModuleCat.freeMk (F.map (σ 0) x) else 0)

private theorem dropZero_face_zero (n : ℕ) (x : F.obj ⦋n⦌) :
    dropZero R F n (ModuleCat.freeMk (F.map (δ 0) x)) = ModuleCat.freeMk x := by
  rw [dropZero, ModuleCat.freeDesc_apply, TypeCat.ofHom_apply, ite_eq_left ⟨x, rfl⟩,
    face_zero_section]

private theorem dropZero_other (n : ℕ) (x : F.obj ⦋n + 1⦌)
    (hx : ¬ ∃ y, F.map (δ 0) y = x) :
    dropZero R F n (ModuleCat.freeMk x) = 0 := by
  rw [dropZero, ModuleCat.freeDesc_apply, TypeCat.ofHom_apply, ite_eq_right hx]

private theorem dropZero_section (n : ℕ) :
    (ModuleCat.free R).map (F.map (δ (0 : Fin (n + 2)))) ≫ dropZero R F n = 𝟙 _ := by
  refine ModuleCat.free_hom_ext fun x ↦ ?_
  rw [ModuleCat.comp_apply, ModuleCat.free_map_apply, dropZero_face_zero, ModuleCat.id_apply]

private theorem dropZero_one
    (h : ∀ x y : F.obj ⦋0⦌, F.map (δ 0) x ≠ F.map (δ 1) y) :
    (ModuleCat.free R).map (F.map (δ (1 : Fin 2))) ≫ dropZero R F 0 = 0 := by
  refine ModuleCat.free_hom_ext fun x ↦ ?_
  rw [ModuleCat.comp_apply, ModuleCat.free_map_apply]
  exact dropZero_other R F 0 _ (fun ⟨y, hy⟩ ↦ h y x hy)

private theorem dropZero_succ (n : ℕ) (i : Fin (n + 2)) :
    (ModuleCat.free R).map (F.map (δ i.succ)) ≫ dropZero R F (n + 1) =
      dropZero R F n ≫ (ModuleCat.free R).map (F.map (δ i)) := by
  refine ModuleCat.free_hom_ext fun x ↦ ?_
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.free_map_apply]
  by_cases hx : ∃ y, F.map (δ 0) y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [face_comm, dropZero_face_zero, dropZero_face_zero, ModuleCat.free_map_apply]
  · rw [dropZero_other R F n x hx, map_zero,
      dropZero_other R F _ _ (fun h ↦ hx (mem_face_zero F n i x h))]

private theorem free_projective (X : Type) : Projective ((ModuleCat.free R).obj X) :=
  ModuleCat.projective_of_free (Module.Basis.ofRepr (LinearEquiv.refl R (X →₀ R)))

/-- The free module diagram on a cosimplicial set is projective if the two
cofaces from degree zero have disjoint images. -/
public theorem projective_free_of_disjoint_cofaces
    (h : ∀ x y : F.obj ⦋0⦌, F.map (δ 0) x ≠ F.map (δ 1) y) :
    Projective (F ⋙ ModuleCat.free R) := by
  let E : CosimplicialObject (ModuleCat R) := F ⋙ ModuleCat.free R
  let X := (cosimplicialSimplicialEquiv (ModuleCat R)).functor.obj (op E)
  apply Injective.projective_iff_injective_op.mpr
  apply ((cosimplicialSimplicialEquiv (ModuleCat R)).map_injective_iff (op E)).mp
  apply injective_of_alternating X
  apply injective_of_contraction _ (contraction X (fun n ↦ (dropZero R F n).op)
    (fun n ↦ congrArg Quiver.Hom.op (dropZero_section R F n))
    (congrArg Quiver.Hom.op (dropZero_one R F h))
    (fun n i ↦ congrArg Quiver.Hom.op (dropZero_succ R F n i)))
  intro n
  exact Injective.projective_iff_injective_op.mp (free_projective R (F.obj ⦋n⦌))

end Linearization

section Representables

private theorem distinct_vertices {p : SimplexCategory} (x y : p ⟶ ⦋0⦌) :
    x ≫ δ (0 : Fin 2) ≠ y ≫ δ (1 : Fin 2) := by
  rw [δ_zero_eq_const, δ_one_eq_const]
  intro e
  exact one_ne_zero (congr_toOrderHom_apply e 0 : (1 : Fin 2) = 0)

variable (R : Type) [Ring R]

/-- The diagram sending `m` to the free module on `(p ⟶ m) × (q ⟶ m)` is projective.
Here the tensor of type-valued functors is the pointwise cartesian product. -/
public theorem projective_free_simplex_pair (p q : SimplexCategory) :
    Projective ((coyoneda.obj (op p) ⊗ coyoneda.obj (op q)) ⋙ ModuleCat.free R) := by
  apply projective_free_of_disjoint_cofaces
  intro x y e
  exact distinct_vertices x.1 y.1 (congrArg Prod.fst e)

/-- Tuples of simplex maps with common target, acted on by postcomposition. -/
@[expose, simps] public def simplexHomFamily {ι : Type} (p : ι → SimplexCategory) :
    SimplexCategory ⥤ Type where
  obj m := ∀ i, p i ⟶ m
  map f := TypeCat.ofHom fun x i ↦ x i ≫ f
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦ ?_
    exact comp_id (x i)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦ ?_
    exact (assoc (x i) f g).symm

/-- Linearizing a nonempty product of representables gives a projective diagram.
The sources may repeat, and the index type can be infinite. -/
public theorem projective_free_simplex_family {ι : Type} [Nonempty ι] (p : ι → SimplexCategory) :
    Projective (simplexHomFamily p ⋙ ModuleCat.free R) := by
  apply projective_free_of_disjoint_cofaces
  intro x y e
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact distinct_vertices (x i) (y i) (congrFun e i)

end Representables

section Tensor

variable {R : Type} [CommRing R]

/-- Label each element by a vertex so that the cofaces from degree zero have
disjoint images. Forgetting the label is surjective at every simplex. -/
private def generators (P : SimplexCategory ⥤ ModuleCat.{0} R) :
    SimplexCategory ⥤ Type :=
  coyoneda.obj (op ⦋0⦌) ⊗ (P ⋙ forget (ModuleCat R))

private def generatorMap (P : SimplexCategory ⥤ ModuleCat.{0} R) :
    generators P ⋙ ModuleCat.free R ⟶ P where
  app m := ModuleCat.freeDesc (TypeCat.ofHom fun x ↦ x.2)
  naturality m n f := by
    refine ModuleCat.free_hom_ext fun x ↦ ?_
    rw [Functor.comp_map, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    rfl

private theorem generatorMap_app_epi (P : SimplexCategory ⥤ ModuleCat.{0} R)
    (m : SimplexCategory) : Epi ((generatorMap P).app m) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  let y : (generators P).obj m := (SimplexCategory.const ⦋0⦌ m 0, x)
  exact ⟨ModuleCat.freeMk y, ModuleCat.freeDesc_apply (R := R) (M := P.obj m)
    (TypeCat.ofHom fun z : (generators P).obj m ↦ z.2) y⟩

private def generatorRetract (P : SimplexCategory ⥤ ModuleCat.{0} R) [Projective P] :
    Retract P (generators P ⋙ ModuleCat.free R) := by
  have h := generatorMap_app_epi P
  have e := NatTrans.epi_of_epi_app (generatorMap P)
  exact ⟨Projective.factorThru (𝟙 P) (generatorMap P), generatorMap P,
    Projective.factorThru_comp _ _⟩

private def freeTensorIso (R : Type) [CommRing R] (F G : SimplexCategory ⥤ Type) :
    (F ⋙ ModuleCat.free R) ⊗ (G ⋙ ModuleCat.free R) ≅ ((F ⊗ G) ⋙ ModuleCat.free R) :=
  Functor.Monoidal.μIso ((Functor.whiskeringRight SimplexCategory _ _).obj (ModuleCat.free R)) F G

/-- The pointwise tensor of two linear representables is projective. -/
public theorem projective_tensor_linear_representables (R : Type) [CommRing R]
    (p q : SimplexCategory) :
    Projective ((coyoneda.obj (op p) ⋙ ModuleCat.free R) ⊗
      (coyoneda.obj (op q) ⋙ ModuleCat.free R)) :=
  Projective.of_iso (freeTensorIso R _ _).symm (projective_free_simplex_pair R p q)

/-- Projective cosimplicial modules over a commutative ring are closed under
pointwise binary tensor. Iteration gives positive tensor powers. -/
public theorem projective_simplex_tensor (P Q : SimplexCategory ⥤ ModuleCat.{0} R)
    [Projective P] [Projective Q] : Projective (P ⊗ Q) := by
  have h : Projective ((generators P ⊗ generators Q) ⋙ ModuleCat.free R) := by
    apply projective_free_of_disjoint_cofaces
    intro x y e
    exact distinct_vertices x.1.1 y.1.1 (congrArg (fun z ↦ z.1.1) e)
  have ht := Projective.of_iso (freeTensorIso R (generators P) (generators Q)).symm h
  let a := generatorRetract P
  let b := generatorRetract Q
  let r : Retract (P ⊗ Q)
      ((generators P ⋙ ModuleCat.free R) ⊗ (generators Q ⋙ ModuleCat.free R)) :=
    ⟨a.i ⊗ₘ b.i, a.r ⊗ₘ b.r, by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, a.retract, b.retract,
        MonoidalCategory.id_tensorHom_id]⟩
  exact r.projective

end Tensor

end Masullo.ADII.Higher.Weighted
