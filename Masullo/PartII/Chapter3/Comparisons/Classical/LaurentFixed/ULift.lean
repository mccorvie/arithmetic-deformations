module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The triangles after change of universe

The target of the affine formula in ADIV v1, Theorem 5.5.1, p. 32,
uses the termwise lift from small abelian groups. We apply it before
localization at quasi-isomorphisms, exactly as in the affine comparison.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section

open CategoryTheory.Limits

private theorem exact_map_distinguished {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (T : Triangle (CochainComplex C ℤ)) (ht : Q.mapTriangle.obj T ∈ distTriang _) :
    (F.mapHomologicalComplex (.up ℤ) ⋙ Q).mapTriangle.obj T ∈ distTriang _ :=
  isomorphic_distinguished _ (F.mapDerivedCategory.map_distinguished _ ht) _
    ((Functor.mapTriangleIso F.mapDerivedCategoryFactors).symm.app T ≪≫
      (Functor.mapTriangleCompIso Q F.mapDerivedCategory).app T)

private def coneEq {C : Type*} [Category* C] [Abelian C] {X : CochainComplex C ℤ}
    {f g : X ⟶ X} (h : f = g) : mappingCone f ≅ mappingCone g :=
  eqToIso (congrArg (fun a : X ⟶ X => mappingCone a) h)

end

/-- Termwise universe lift followed by passage to the derived category. -/
@[expose, implicit_reducible] def lift :
    CochainComplex AddCommGrpCat.{u} ℤ ⥤ DerivedCategory AddCommGrpCat.{u+1} :=
  AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ) ⋙ Q

instance liftCommShift : lift.{u}.CommShift ℤ :=
  inferInstanceAs ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ) ⋙ Q).CommShift ℤ)

instance liftAdditive : lift.{u}.Additive :=
  inferInstanceAs ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ) ⋙ Q).Additive)

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K)

/-- The Frobenius fibre triangle stays distinguished after the termwise
universe lift. -/
theorem liftedFibre_distinguished (m : ℕ) :
    lift.{u}.mapTriangle.obj (mappingCocone.triangle (𝟙 _ - (reduction m).map φ)) ∈ distTriang _ :=
  exact_map_distinguished _ _ (mappingCocone_triangle_distinguished _)

/-- The second arrow of the lifted fibre triangle is one minus the actual
Frobenius on the lifted reduction. -/
theorem liftedFibre_mor₂ (m : ℕ) :
    (lift.{u}.mapTriangle.obj (mappingCocone.triangle (𝟙 _ - (reduction m).map φ))).mor₂ =
      𝟙 _ - lift.{u}.map ((reduction m).map φ) := by
  change lift.{u}.map (𝟙 _ - (reduction m).map φ) = _
  rw [Functor.map_sub]
  exact congrArg (· - lift.{u}.map ((reduction m).map φ)) (lift.{u}.map_id _)

/-- The lifted coefficient triangle on the reductions, before taking fibres. -/
theorem liftedCoefficients_distinguished (K : CochainComplex AddCommGrpCat.{u} ℤ)
    (m n k : ℕ) (hk : m * n = k) :
    lift.{u}.mapTriangle.obj (coefficientTriangle K m n k hk) ∈ distTriang _ :=
  exact_map_distinguished _ _ (coefficientTriangle_distinguished K m n k hk)

/-- The lifted coefficient triangle after taking Frobenius fibres. -/
theorem liftedTriangle_distinguished (m n k : ℕ) (hk : m * n = k) :
    lift.{u}.mapTriangle.obj (fixedTriangle φ m n k hk) ∈ distTriang _ :=
  exact_map_distinguished _ _ (fixedTriangle_distinguished φ m n k hk)

/-- Reduction in the larger derived category computes the actual lifted
fixed points. This also allows comparisons with a source that only lives
in the larger universe. -/
def liftedReductionIso (m : ℕ) :
    (derivedReduction m).obj (lift.{u}.obj (mappingCocone (𝟙 K - φ))) ≅
      lift.{u}.obj (mappingCocone (𝟙 _ - (reduction m).map φ)) :=
  let U := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)
  let X := mappingCocone (𝟙 K - φ)
  (derivedReductionIso m).app (U.obj X) ≪≫
    Q.mapIso (coneEq (show m • 𝟙 (U.obj X) = U.map (m • 𝟙 X) by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id])) ≪≫
    Q.mapIso (mappingCone.mapHomologicalComplexIso (m • 𝟙 X)
      AddCommGrpCat.uliftFunctor.{u+1,u}).symm ≪≫ lift.{u}.mapIso (fibreIso φ m).symm

/-- If the comparison of lifted fixed points modulo p is invertible in
the large derived category then the same holds at all powers. -/
theorem isIso_liftedFixedMap_pow (ψ : L ⟶ L) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ)
    (p : ℕ) (hp : IsIso (lift.{u}.map (fixedMap φ ψ p f hf))) (r : ℕ) :
    IsIso (lift.{u}.map (fixedMap φ ψ (p ^ r) f hf)) := by
  simp only [lift, Functor.comp_map, isIso_Q_map_iff_quasiIso,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology] at hp ⊢
  exact quasiIso_fixedMap_pow φ ψ f hf p hp r

section Tower

variable {D : Type*} [Category* D] [HasShift D ℤ]

/-- The three coefficient arrows connecting exponents 1, r + 1 and r.
We specify their endpoints before applying any functor. -/
structure PowerSystem (Y : ℕ → D) where
  /-- Inclusion of the first layer. -/
  inclusion (r : ℕ) : Y 1 ⟶ Y (r + 1)
  /-- Projection to exponent r. -/
  projection (r : ℕ) : Y (r + 1) ⟶ Y r
  /-- Connecting map to the shifted first layer. -/
  boundary (r : ℕ) : Y r ⟶ (Y 1)⟦(1 : ℤ)⟧

/-- The triangle associated with a step of a coefficient system. -/
@[expose] def PowerSystem.triangle {Y : ℕ → D} (S : PowerSystem Y) (r : ℕ) : Triangle D :=
  Triangle.mk (S.inclusion r) (S.projection r) (S.boundary r)

/-- Apply a functor to a system of coefficients, using its compatibility
with shifts in the last arrow. -/
@[expose] def PowerSystem.map {Y : ℕ → D} (S : PowerSystem Y) {E : Type*} [Category* E]
    [HasShift E ℤ] (F : D ⥤ E) [F.CommShift ℤ] : PowerSystem (fun r => F.obj (Y r)) where
  inclusion r := F.map (S.inclusion r)
  projection r := F.map (S.projection r)
  boundary r := F.map (S.boundary r) ≫ (F.commShiftIso 1).hom.app _

/-- Dévissage with a separately constructed source of coefficients, for
example derived sections on the étale site. Invertibility is tested solely
at exponent 1. -/
theorem PowerSystem.isIso_of_one [Preadditive D] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Limits.HasZeroObject D] [Pretriangulated D] {X Y : ℕ → D} (S : PowerSystem Y)
    (dist : ∀ r, 0 < r → S.triangle r ∈ distTriang _) (c : ∀ r, X r ⟶ Y r) (one : IsIso (c 1))
    (steps : ∀ r : ℕ, 0 < r →
      ∃ (i : X 1 ⟶ X (r + 1)) (j : X (r + 1) ⟶ X r) (δ : X r ⟶ (X 1)⟦(1 : ℤ)⟧),
        Triangle.mk i j δ ∈ distTriang _ ∧
        i ≫ c (r + 1) = c 1 ≫ S.inclusion r ∧
        j ≫ c r = c (r + 1) ≫ S.projection r ∧
        δ ≫ (c 1)⟦(1 : ℤ)⟧' = c r ≫ S.boundary r)
    (r : ℕ) (hr : 0 < r) : IsIso (c r) := by
  induction r, hr using Nat.le_induction with
  | base => exact one
  | succ r hr ih =>
    obtain ⟨i, j, δ, hT, hi, hj, hδ⟩ := steps r hr
    let u := Triangle.homMk (Triangle.mk i j δ) (S.triangle r)
      (c 1) (c (r + 1)) (c r) hi hj hδ
    exact isIso₂_of_isIso₁₃ u hT (dist r hr) one ih

end Tower

section

/-- The coefficient system of Frobenius fixed points, with the maps
induced by the coefficient resolutions. -/
@[expose] def powers {C : Type*} [Category* C] [Abelian C]
    {A : CochainComplex C ℤ} (a : A ⟶ A) (p : ℕ) :
    PowerSystem (fun r : ℕ => mappingCocone (𝟙 _ - (reduction (p ^ r)).map a)) where
  inclusion r := (fixedTriangle a (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])).mor₁
  projection r := (fixedTriangle a (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])).mor₂
  boundary r := (fixedTriangle a (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])).mor₃

/-- The lifted fixed points at levels 1, r + 1, r form a distinguished triangle. -/
theorem powerTriangle_distinguished (p r : ℕ) :
    ((powers φ p).map lift.{u}).triangle r ∈ distTriang _ :=
  liftedTriangle_distinguished φ (p ^ 1) (p ^ r) (p ^ (r + 1)) (by rw [pow_one, pow_succ'])

end

section

variable {X : DerivedCategory AddCommGrpCat.{u+1}}
  (c : X ⟶ lift.{u}.obj (mappingCocone (𝟙 K - φ)))

/-- An integral morphism into the lifted Frobenius fibre induces an
actual finite-level comparison, with no choice of a representative roof. -/
@[expose] def compare (m : ℕ) :
    (derivedReduction m).obj X ⟶ lift.{u}.obj (mappingCocone (𝟙 _ - (reduction m).map φ)) :=
  (derivedReduction m).map c ≫ (liftedReductionIso φ m).hom

/-- For a comparison defined in the large derived category it suffices
to establish invertibility of its finite-level map at p. -/
theorem isIso_compare_pow (p : ℕ) (hp : IsIso (compare φ c p)) (r : ℕ) :
    IsIso (compare φ c (p ^ r)) := by
  rw [compare, isIso_comp_right_iff] at hp ⊢
  exact isIso_derivedReduction_pow c p hp r

end

end Masullo.ADIV.PrimeComparison.FiniteFixed
