module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Masullo.ArithmeticDeformations.II.Sec7g_TotalResolution_Basic_Imports

/-!
# The free double complex for bicosimplicial modules

ADII v1, Theorem 7.3.1, p. 16 (thm:descent). For the additive comparison
of the hypercover totalization with diagonal cochains, build the complex
corepresenting the simple cochains. The two directions are ordered so that
the vertical face sum in bidegree `(p, q)` acquires the sign `(-1)^p`.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.TotalResolution

open CategoryTheory Limits Opposite AlgebraicTopology Preadditive
open scoped Simplicial CategoryTheory.Prod
local notation "J" => SimplexCategory × SimplexCategory
local notation "D" => ComplexShape.down ℕ

variable (R : Type) [CommRing R]

/-- The free covariant representable at a pair of simplices. -/
@[expose] def representable (A : J) : J ⥤ ModuleCat.{0} R :=
  coyoneda.obj (op A) ⋙ ModuleCat.free R

/-- The basis vector indexed by a morphism from the representing object. -/
@[expose] def basis {A B : J} (u : A ⟶ B) : (representable R A).obj B :=
  ModuleCat.freeMk u

@[simp] theorem map_basis {A B C : J} (u : A ⟶ B) (v : B ⟶ C) :
    (representable R A).map v (basis R u) = basis R (u ≫ v) :=
  ModuleCat.free_map_apply _ _

/-- Precomposition on the free representables. -/
@[expose] def precomp {A B : J} (f : A ⟶ B) : representable R B ⟶ representable R A :=
  Functor.whiskerRight (coyoneda.map f.op) (ModuleCat.free R)

@[simp] theorem precomp_basis {A B C : J} (f : A ⟶ B) (u : B ⟶ C) :
    (precomp R f).app C (basis R u) = basis R (f ≫ u) :=
  ModuleCat.free_map_apply _ _

section

variable {R} {A : J} {F : J ⥤ ModuleCat.{0} R}

private def liftApp (x : F.obj A) (B : J) : (representable R A).obj B ⟶ F.obj B :=
  ModuleCat.freeDesc (↾fun u : A ⟶ B => F.map u x)

private theorem liftApp_basis (x : F.obj A) (B : J) (u : A ⟶ B) :
    liftApp x B (basis R u) = F.map u x :=
  ModuleCat.freeDesc_apply _ _

/-- Extend a value at the universal generator by naturality and linearity. -/
def lift (x : F.obj A) : representable R A ⟶ F where
  app := liftApp x
  naturality B C v := by
    apply ModuleCat.free_hom_ext
    intro u
    change ((representable R A).map v ≫ liftApp x C) (basis R u) =
      (liftApp x B ≫ F.map v) (basis R u)
    rw [ModuleCat.comp_apply, map_basis, ModuleCat.comp_apply, liftApp_basis, liftApp_basis,
      F.map_comp, ModuleCat.comp_apply]

@[simp] theorem lift_basis (x : F.obj A) {B : J} (u : A ⟶ B) :
    (lift x).app B (basis R u) = F.map u x :=
  ModuleCat.freeDesc_apply _ _

theorem representable_ext {f g : representable R A ⟶ F}
    (h : f.app A (basis R (𝟙 A)) = g.app A (basis R (𝟙 A))) : f = g := by
  apply NatTrans.ext
  funext B
  apply ModuleCat.free_hom_ext
  intro u
  change f.app B (basis R u) = g.app B (basis R u)
  have e : (representable R A).map u (basis R (𝟙 A)) = basis R u := by
    rw [map_basis, Category.id_comp]
  rw [← e, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.naturality, g.naturality,
    ModuleCat.comp_apply, ModuleCat.comp_apply, h]

/-- Free covariant Yoneda for module-valued diagrams. -/
@[expose] def homEquiv (A : J) (F : J ⥤ ModuleCat.{0} R) :
    (representable R A ⟶ F) ≃ₗ[R] F.obj A where
  toFun f := f.app A (basis R (𝟙 A))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := lift
  left_inv f := representable_ext (by rw [lift_basis, F.map_id, ModuleCat.id_apply])
  right_inv x := by simp only [lift_basis, F.map_id, ModuleCat.id_apply]

theorem homEquiv_apply (f : representable R A ⟶ F) :
    homEquiv A F f = f.app A (basis R (𝟙 A)) := rfl

theorem homEquiv_precomp {B : J} (u : A ⟶ B) (f : representable R A ⟶ F) :
    homEquiv B F (precomp R u ≫ f) = F.map u (homEquiv A F f) := by
  rw [homEquiv_apply, homEquiv_apply, NatTrans.comp_app, ModuleCat.comp_apply, precomp_basis,
    Category.comp_id, ← ModuleCat.comp_apply, ← f.naturality, ModuleCat.comp_apply,
    map_basis, Category.id_comp]

theorem homEquiv_natural {G : J ⥤ ModuleCat.{0} R} (f : representable R A ⟶ F) (u : F ⟶ G) :
    homEquiv A G (f ≫ u) = u.app A (homEquiv A F f) := rfl

instance projective_representable (A : J) : Projective (representable R A) where
  factors {E F} f e he := by
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (e.app A)).mp
      ((NatTrans.epi_iff_epi_app e).mp he A) (f.app A (basis R (𝟙 A)))
    refine ⟨lift x, representable_ext ?_⟩
    rw [NatTrans.comp_app, ModuleCat.comp_apply, lift_basis, E.map_id, ModuleCat.id_apply, hx]

end

/-- The bisimplicial free representables, in horizontal then vertical order. -/
@[expose] def bisimplicial : SimplicialObject (SimplicialObject (J ⥤ ModuleCat.{0} R)) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory SimplexCategory).inverse ⋙ coyoneda ⋙
    (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R))

/-- The two alternating face complexes of the bisimplicial diagram. -/
@[expose] def bicomplex : HomologicalComplex₂ (J ⥤ ModuleCat.{0} R) D D :=
  (alternatingFaceMapComplex _).obj (bisimplicial R ⋙ alternatingFaceMapComplex _)

theorem bicomplex_X (p q : ℕ) :
    ((bicomplex R).X p).X q = representable R (⦋p⦌, ⦋q⦌) := rfl

/-- The horizontal differential with its source and target written as free diagrams. -/
@[expose] def horizontalD (p q : ℕ) :
    representable R (⦋p + 1⦌, ⦋q⦌) ⟶ representable R (⦋p⦌, ⦋q⦌) :=
  ((bicomplex R).d (p + 1) p).f q

/-- The vertical differential before applying the totalization sign. -/
@[expose] def verticalD (p q : ℕ) :
    representable R (⦋p⦌, ⦋q + 1⦌) ⟶ representable R (⦋p⦌, ⦋q⦌) :=
  ((bicomplex R).X p).d (q + 1) q

theorem horizontal (p q : ℕ) :
    horizontalD R p q =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        precomp R (SimplexCategory.δ i ×ₘ 𝟙 ⦋q⦌) := by
  let X : SimplicialObject (ChainComplex (J ⥤ ModuleCat.{0} R) ℕ) :=
    bisimplicial R ⋙ alternatingFaceMapComplex _
  change (((alternatingFaceMapComplex _).obj X).d _ _).f q = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  exact (map_sum (HomologicalComplex.Hom.fAddMonoidHom
    (C₁ := X.obj (op ⦋p + 1⦌)) (C₂ := X.obj (op ⦋p⦌)) q)
    (fun i : Fin (p + 2) => (-1 : ℤ) ^ i.val • X.δ i) Finset.univ).trans rfl

theorem vertical (p q : ℕ) :
    verticalD R p q =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
        precomp R (𝟙 ⦋p⦌ ×ₘ SimplexCategory.δ i) :=
  alternatingFaceMapComplex_obj_d ((bisimplicial R).obj (op ⦋p⦌)) q

/-- The simple chain complex. -/
@[expose] def complex : ChainComplex (J ⥤ ModuleCat.{0} R) ℕ :=
  (bicomplex R).total D

/-- The inclusion of a bidegree in the simple complex. -/
@[expose] def ι (p q n : ℕ) (h : p + q = n) :
    representable R (⦋p⦌, ⦋q⦌) ⟶ (complex R).X n :=
  (bicomplex R).ιTotal D p q n h

/-- Construct a map out of a total degree by specifying it on all summands. -/
def desc {n : ℕ} {F : J ⥤ ModuleCat.{0} R}
    (f : ∀ p q : ℕ, p + q = n → (representable R (⦋p⦌, ⦋q⦌) ⟶ F)) :
    (complex R).X n ⟶ F :=
  (bicomplex R).totalDesc (c₁₂ := D) f

@[reassoc (attr := simp)] theorem ι_desc {n : ℕ} {F : J ⥤ ModuleCat.{0} R}
    (f : ∀ p q : ℕ, p + q = n → (representable R (⦋p⦌, ⦋q⦌) ⟶ F))
    (p q : ℕ) (h : p + q = n) : ι R p q n h ≫ desc R f = f p q h :=
  (bicomplex R).ι_totalDesc (c₁₂ := D) f p q h

theorem hom_ext {n : ℕ} {F : J ⥤ ModuleCat.{0} R} {f g : (complex R).X n ⟶ F}
    (e : ∀ p q : ℕ, ∀ h : p + q = n, ι R p q n h ≫ f = ι R p q n h ≫ g) : f = g :=
  HomologicalComplex₂.total.hom_ext D (K := bicomplex R) e

instance projective_X (n : ℕ) : Projective ((complex R).X n) where
  factors f e _ := by
    refine ⟨desc R (fun p q h => Projective.factorThru (ι R p q n h ≫ f) e), ?_⟩
    apply hom_ext
    intro p q h
    rw [ι_desc_assoc, Projective.factorThru_comp]

section Differential

private theorem ι_d_aux (p q n : ℕ) (h : p + q = n + 1) :
    ι R p q (n + 1) h ≫ (complex R).d (n + 1) n =
      (bicomplex R).d₁ D p q n + (bicomplex R).d₂ D p q n := by
  change (bicomplex R).ιTotal D p q (n + 1) h ≫ ((bicomplex R).total D).d _ _ = _
  rw [HomologicalComplex₂.total_d, comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]

private theorem d₁_eq (p q n : ℕ) (h : p + q = n) :
    (bicomplex R).d₁ D (p + 1) q n =
      horizontalD R p q ≫ ι R p q n h := by
  rw [(bicomplex R).d₁_eq D (show (D).Rel (p + 1) p from rfl) q n h]
  exact one_smul ℤˣ _

private theorem d₂_eq (p q n : ℕ) (h : p + q = n) :
    (bicomplex R).d₂ D p (q + 1) n =
      (-1 : ℤ) ^ p • (verticalD R p q ≫ ι R p q n h) := by
  rw [(bicomplex R).d₂_eq D p (show (D).Rel (q + 1) q from rfl) n h]
  change ((-1 : ℤˣ) ^ p : ℤˣ).val • (verticalD R p q ≫ ι R p q n h) = _
  rw [Units.val_pow_eq_pow_val]
  rfl

/-- On the horizontal edge only the horizontal differential survives. -/
@[reassoc] theorem ι_d_horizontal (p : ℕ) :
    ι R (p + 1) 0 (p + 1) rfl ≫ (complex R).d (p + 1) p =
      horizontalD R p 0 ≫ ι R p 0 p rfl := by
  rw [ι_d_aux, d₁_eq R p 0 p rfl, HomologicalComplex₂.d₂_eq_zero]
  · exact add_zero _
  simp

/-- On the vertical edge the sign is positive. -/
@[reassoc] theorem ι_d_vertical (q : ℕ) :
    ι R 0 (q + 1) (q + 1) (Nat.zero_add _) ≫ (complex R).d (q + 1) q =
      verticalD R 0 q ≫ ι R 0 q q (Nat.zero_add _) := by
  rw [ι_d_aux, d₂_eq R 0 q q (Nat.zero_add _), HomologicalComplex₂.d₁_eq_zero]
  · erw [zero_add, pow_zero, one_smul]
  simp

/-- Inside the first quadrant the vertical differential has the sign of
the horizontal degree. Use `horizontal` and `vertical` for the face sums. -/
@[reassoc] theorem ι_d (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    ι R (p + 1) (q + 1) (n + 1) h ≫ (complex R).d (n + 1) n =
      horizontalD R p (q + 1) ≫ ι R p (q + 1) n (by omega) +
        (-1 : ℤ) ^ (p + 1) •
          (verticalD R (p + 1) q ≫ ι R (p + 1) q n (by omega)) := by
  rw [ι_d_aux, d₁_eq R p (q + 1) n (by omega), d₂_eq R (p + 1) q n (by omega)]
  rfl

end Differential

section Cochains

open SimplexCategory

variable {R} {F : J ⥤ ModuleCat.{0} R} {n : ℕ}

/-- Maps out of the simple complex in degree `n` are families of values of
the bicosimplicial module on the antidiagonal of degree `n`. -/
def cochainsEquiv (F : J ⥤ ModuleCat.{0} R) (n : ℕ) :
    ((complex R).X n ⟶ F) ≃ₗ[R]
      (∀ i : {i : ℕ × ℕ // i.1 + i.2 = n}, F.obj (⦋i.val.1⦌, ⦋i.val.2⦌)) where
  toFun f i := homEquiv _ _ (ι R _ _ n i.property ≫ f)
  map_add' f g := by
    funext i
    rw [comp_add, map_add]
    rfl
  map_smul' r f := by
    funext i
    rw [Linear.comp_smul, map_smul]
    rfl
  invFun z := desc R (fun p q h => (homEquiv _ _).symm (z ⟨(p, q), h⟩))
  left_inv f := by
    apply hom_ext
    intro p q h
    rw [ι_desc, LinearEquiv.symm_apply_apply]
  right_inv z := by
    funext i
    simp only [ι_desc, LinearEquiv.apply_symm_apply]

theorem cochainsEquiv_apply (f : (complex R).X n ⟶ F) (p q : ℕ) (h : p + q = n) :
    cochainsEquiv F n f ⟨(p, q), h⟩ = homEquiv _ _ (ι R p q n h ≫ f) := by rfl

theorem cochainsEquiv_natural {G : J ⥤ ModuleCat.{0} R}
    (f : (complex R).X n ⟶ F) (u : F ⟶ G) (p q : ℕ) (h : p + q = n) :
    cochainsEquiv G n (f ≫ u) ⟨(p, q), h⟩ =
      u.app (⦋p⦌, ⦋q⦌) (cochainsEquiv F n f ⟨(p, q), h⟩) := by
  rw [cochainsEquiv_apply, cochainsEquiv_apply, ← Category.assoc, homEquiv_natural]

theorem homEquiv_horizontal {p q : ℕ} (f : representable R (⦋p⦌, ⦋q⦌) ⟶ F) :
    homEquiv _ F (horizontalD R p q ≫ f) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        F.map (δ i ×ₘ 𝟙 ⦋q⦌) (homEquiv _ F f) := by
  simp only [horizontal, sum_comp, zsmul_comp, map_sum, map_zsmul, homEquiv_precomp]

theorem homEquiv_vertical {p q : ℕ} (f : representable R (⦋p⦌, ⦋q⦌) ⟶ F) :
    homEquiv _ F (verticalD R p q ≫ f) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
        F.map (𝟙 ⦋p⦌ ×ₘ δ i) (homEquiv _ F f) := by
  simp only [vertical, sum_comp, zsmul_comp, map_sum, map_zsmul, homEquiv_precomp]

/-- Evaluation of the cochain differential on the horizontal edge. -/
theorem cochainsEquiv_d_horizontal (f : (complex R).X n ⟶ F) :
    cochainsEquiv F (n + 1) ((complex R).d (n + 1) n ≫ f) ⟨(n + 1, 0), rfl⟩ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        F.map (δ i ×ₘ 𝟙 ⦋0⦌) (cochainsEquiv F n f ⟨(n, 0), rfl⟩) := by
  simp only [cochainsEquiv_apply, ι_d_horizontal_assoc, homEquiv_horizontal]

/-- Evaluation of the cochain differential on the vertical edge. -/
theorem cochainsEquiv_d_vertical (f : (complex R).X n ⟶ F) :
    cochainsEquiv F (n + 1) ((complex R).d (n + 1) n ≫ f) ⟨(0, n + 1), Nat.zero_add _⟩ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        F.map (𝟙 ⦋0⦌ ×ₘ δ i)
          (cochainsEquiv F n f ⟨(0, n), Nat.zero_add _⟩) := by
  simp only [cochainsEquiv_apply, ι_d_vertical_assoc, homEquiv_vertical]

/-- Precomposition by the differential gives the two alternating coface
sums with the vertical sign determined by the horizontal degree. -/
theorem cochainsEquiv_d (f : (complex R).X n ⟶ F) (p q : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    cochainsEquiv F (n + 1) ((complex R).d (n + 1) n ≫ f) ⟨(p + 1, q + 1), h⟩ =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        F.map (δ i ×ₘ 𝟙 ⦋q + 1⦌)
          (cochainsEquiv F n f ⟨(p, q + 1), by dsimp; omega⟩)) +
      (-1 : ℤ) ^ (p + 1) • (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
        F.map (𝟙 ⦋p + 1⦌ ×ₘ δ i)
          (cochainsEquiv F n f ⟨(p + 1, q), by dsimp; omega⟩)) := by
  simp only [cochainsEquiv_apply, ι_d_assoc, add_comp, zsmul_comp, Category.assoc,
    map_add, map_zsmul, homEquiv_horizontal, homEquiv_vertical]

end Cochains

/-- The constant diagram resolved by the simple chain complex. -/
@[expose] def constant : J ⥤ ModuleCat.{0} R :=
  (Functor.const _).obj (ModuleCat.of R R)

/-- The map sending each generator of a representable to one. -/
def ε (A : J) : representable R A ⟶ constant R :=
  lift (F := constant R) (A := A) (1 : R)

@[simp] theorem ε_basis {A B : J} (u : A ⟶ B) :
    (ε R A).app B (basis R u) = (1 : R) :=
  lift_basis (F := constant R) (1 : R) u

@[reassoc (attr := simp)] theorem precomp_ε {A B : J} (f : A ⟶ B) :
    precomp R f ≫ ε R A = ε R B := by
  apply representable_ext
  rw [NatTrans.comp_app, ModuleCat.comp_apply, precomp_basis, ε_basis, ε_basis]

/-- The degree-zero augmentation. -/
def augmentation₀ : (complex R).X 0 ⟶ constant R :=
  desc R (fun _ _ _ => ε R _)

@[reassoc (attr := simp)] theorem ι_augmentation₀ :
    ι R 0 0 0 rfl ≫ augmentation₀ R = ε R (⦋0⦌, ⦋0⦌) :=
  ι_desc R (fun _ _ _ => ε R _) 0 0 rfl

theorem d_augmentation₀ : (complex R).d 1 0 ≫ augmentation₀ R = 0 := by
  apply hom_ext
  intro p q h
  have cases : p = 1 ∧ q = 0 ∨ p = 0 ∧ q = 1 := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ι_d_horizontal_assoc, ι_augmentation₀, horizontal, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      add_comp, neg_comp, precomp_ε, add_neg_cancel, comp_zero]
  · rw [ι_d_vertical_assoc, ι_augmentation₀, vertical, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      add_comp, neg_comp, precomp_ε, add_neg_cancel, comp_zero]

/-- Augment the simple complex to the constant diagram concentrated in degree zero. -/
def augmentation : complex R ⟶ (ChainComplex.single₀ _).obj (constant R) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨augmentation₀ R, d_augmentation₀ R⟩

@[simp] theorem augmentation_f_zero : (augmentation R).f 0 = augmentation₀ R :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end Masullo.ADII.Descent.TotalResolution
