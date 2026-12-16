module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Core

/-! Discrete commutative algebras over an arbitrary coefficient ring in
the positive commutative ℐ-chain algebra model of ADII v1 §7.2.
Using the actual single complex at every index makes its evaluation
agree strictly with the input of the simplex comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory HomologicalComplex Higher

/-- Forget the multiplication, retaining the given action of the base ring. -/
@[expose] def underlying (B : Type) [CommRing B] : CommAlgCat.{0} B ⥤ ModuleCat.{0} B :=
  forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B)

section
variable {B : Type} [CommRing B] (A : CommAlgCat.{0} B)
local notation "S₀" => single (ModuleCat B) (ComplexShape.up ℤ) 0

private def concentrated (A : CommAlgCat.{0} B) : CochainComplex (ModuleCat.{0} B) ℤ :=
  (S₀).obj (ModuleCat.of B A)

/-- Read a homogeneous coefficient, with zero as the only coefficient
available away from degree zero. -/
private def readCoeff (p : ℤ) : (concentrated A).X p →ₗ[B] A :=
  if hp : p = 0 then by subst p; exact LinearMap.id else 0

private def putCoeff (p : ℤ) : A →ₗ[B] (concentrated A).X p :=
  if hp : p = 0 then by subst p; exact LinearMap.id else 0

private theorem read_injective (p : ℤ) : Function.Injective (readCoeff A p) := by
  by_cases hp : p = 0
  · subst p
    exact fun _ _ h => h
  · have : Subsingleton ((concentrated A).X p) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of B A) p hp)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem graded_ext {p q : ℤ} (h : p = q)
    (x : (concentrated A).X p) (y : (concentrated A).X q)
    (hxy : readCoeff A p x = readCoeff A q y) : HEq x y := by
  subst q
  exact heq_of_eq (read_injective A p hxy)

private def product (p q : ℤ) :
    (concentrated A).X p →ₗ[B] (concentrated A).X q →ₗ[B] (concentrated A).X (p+q) :=
  ((LinearMap.mul B A).compl₁₂ (readCoeff A p) (readCoeff A q)).compr₂ (putCoeff A (p+q))

private theorem read_product (p q : ℤ) (x : (concentrated A).X p) (y : (concentrated A).X q) :
    readCoeff A (p+q) (product A p q x y) = readCoeff A p x * readCoeff A q y := by
  by_cases h : p+q = 0
  · change readCoeff A (p+q) (putCoeff A (p+q) (readCoeff A p x * readCoeff A q y)) = _
    rw [h]
    rfl
  by_cases hp : p = 0
  · have hq : q ≠ 0 := by omega
    simp only [readCoeff, dite_eq_right h, dite_eq_right hq, LinearMap.zero_apply, mul_zero]
  · simp only [readCoeff, dite_eq_right h, dite_eq_right hp, LinearMap.zero_apply, zero_mul]

private def external (A : CommAlgCat.{0} B) : ExternalProduct (CommRingCat.of B) where
  level _ := concentrated A
  rename _ := 𝟙 _
  rename_id _ := rfl
  rename_comp _ _ := (Category.id_comp _).symm
  positive _ _ := inferInstance
  unit := (1 : A)
  mul _ _ := product A

private theorem external_laws : (external A).Laws where
  unit_closed := rfl
  natural _ _ _ _ _ _ := rfl
  left_unit _ p x := by
    apply graded_ext A (zero_add p)
    exact (read_product A 0 p _ x).trans (one_mul _)
  right_unit _ p x := by
    apply graded_ext A (add_zero p)
    exact (read_product A p 0 x _).trans (mul_one _)
  assoc _ _ _ p q r x y z := by
    dsimp only [external] at x y z
    apply graded_ext A (add_assoc p q r)
    change readCoeff A _ (product A _ _ (product A _ _ x y) z) =
      readCoeff A _ (product A _ _ x (product A _ _ y z))
    rw [read_product, read_product, read_product, read_product, mul_assoc]
  comm _ _ p q x y := by
    dsimp only [external] at x y
    apply graded_ext A (add_comm p q)
    change readCoeff A _ (product A p q x y) =
      readCoeff A _ ((if Even (p*q) then (1 : ℤ) else -1) • product A q p y x)
    rw [map_zsmul, read_product, read_product]
    by_cases h : Even (p*q)
    · rw [ite_eq_left h, one_smul, mul_comm]
    · have hp : p ≠ 0 := fun hp => h (by rw [hp, zero_mul]; exact ⟨0, rfl⟩)
      simp only [readCoeff, dite_eq_right hp, LinearMap.zero_apply, zero_mul, mul_zero, smul_zero]
  leibniz I J p q x y := by
    have hd (K : FintypeCat.{0}) (i j : ℤ) (z : ((external A).level K).X i) :
        ((external A).level K).d i j z = 0 := rfl
    rw [hd _ _ _ _, hd I p (p+1) x, hd J q (q+1) y]
    erw [LinearMap.map_zero₂, LinearMap.map_zero]
    rw [map_zero, map_zero, smul_zero, add_zero]

private def atZero (A : CommAlgCat.{0} B) : ChainAlgebra (CommRingCat.of B) :=
  ⟨external A, external_laws A⟩

variable {A} {A' : CommAlgCat.{0} B} (f : A ⟶ A')

private theorem read_map (p : ℤ) (x : (concentrated A).X p) :
    readCoeff A' p (((S₀).map (ModuleCat.ofHom f.hom.toLinearMap)).f p x) =
      f.hom (readCoeff A p x) := by
  by_cases hp : p = 0
  · subst p
    rfl
  · simp only [readCoeff, dite_eq_right hp, LinearMap.zero_apply, map_zero]
    rfl

private def atZeroMap : ChainAlgebra.Hom (atZero A) (atZero A') where
  app _ := (S₀).map (ModuleCat.ofHom f.hom.toLinearMap)
  natural _ := (Category.id_comp _).trans (Category.comp_id _).symm
  unit := map_one f.hom
  mul _ _ p q x y := by
    dsimp only [atZero, external] at x y ⊢
    apply read_injective A' (p+q)
    erw [read_map f, read_product, read_product, read_map f, read_map f, map_mul]

end

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. The constant ℐ-diagram
of an ordinary algebra in degree zero, with its ordinary unit and
multiplication and the given algebra homomorphisms at every index. -/
def discrete (B : Type) [CommRing B] : DiscreteAlgebras (CommRingCat.of B) where
  embed := {
    obj := atZero
    map := atZeroMap
    map_id A := ChainAlgebra.Hom.ext (funext fun _ =>
      (single (ModuleCat B) (ComplexShape.up ℤ) 0).map_id (ModuleCat.of B A))
    map_comp f g := ChainAlgebra.Hom.ext (funext fun _ =>
      (single (ModuleCat B) (ComplexShape.up ℤ) 0).map_comp
        (ModuleCat.ofHom f.hom.toLinearMap) (ModuleCat.ofHom g.hom.toLinearMap)) }
  zero_off A _ p hp := isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of B A) p hp
  value A _ := Iso.refl (ModuleCat.of B A)
  injection _ {_} {_} _ := rfl
  map_value _ _ := rfl
  unit_value _ := rfl
  mul_value _ _ _ _ _ := rfl

/-- Evaluating the discrete functor gives the degree-zero complex strictly,
including on maps of algebras. -/
theorem discrete_evaluation (B : Type) [CommRing B] :
    (discrete B).embed ⋙ ChainAlgebra.evaluation (CommRingCat.of B) =
      underlying B ⋙ single (ModuleCat B) (ComplexShape.up ℤ) 0 := by rfl

end Masullo.ADII.Scholze.RelativeAlgebra

namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory HomologicalComplex Higher

/-- All finite-set levels of the chosen discrete diagram have the
same underlying single complex, strictly and naturally. -/
theorem discrete_level (B : Type) [CommRing B] (I : FintypeCat.{0}) :
    (discrete B).embed ⋙ SimplexWeights.coefficients I =
      underlying B ⋙ single (ModuleCat B) (ComplexShape.up ℤ) 0 := by rfl

/-- The transport along the strict level identification reads the given
degree-zero coefficient. -/
theorem discrete_level_zero (B : Type) [CommRing B] (I : FintypeCat.{0})
    (Y : CommAlgCat.{0} B) :
    ((eqToHom (discrete_level B I)).app Y).f 0 = ((discrete B).value Y I).hom := by rfl

end Masullo.ADII.Scholze.RelativeAlgebra
