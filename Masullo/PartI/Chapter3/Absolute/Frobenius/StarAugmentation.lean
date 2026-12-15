module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Columns
public import Masullo.PartI.Chapter3.Absolute.Frobenius.K

/-! Complete I.3.5.2.2. Frobenius in the first column of the toric double complex. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Masullo.ADII.Affine PrimeAction ToricPresentation
open scoped Simplicial
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

local notation "S" => Polynomial ℤ
local notation "F(" p ")" => hCompletion ⋙ modulePrimeCompletion p
local notation "T(" p ")" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)
local notation "W(" b ")" => (Fin b ↪o Fin l)

attribute [local instance] affineTensorSigns jacksonBase

private def embedCoeffs (b : ℕ) :
    ((Fin b ↪o Fin l) → U.coeff) →ₗ[S] ((Fin b ↪o Fin l) → normalizedCoeff U.starred 0) :=
  LinearMap.pi fun i : Fin b ↪o Fin l =>
    ((U.includeStar).toLinearMap.comp (LinearMap.proj i)).codRestrict
      (normalizedCoeff U.starred 0) (by
        intro x
        rw [normalizedCoeff]
        exact Set.mem_univ _)

/-- The coefficient inclusion of the distinguished block on ordered forms. -/
public def firstColumn (b : ℕ) : U.K.X b ⟶ (U.column 0).X b :=
  ModuleCat.ofHom (R := S) (X := U.K.X b) (Y := (U.column 0).X b)
    (embedCoeffs U b)

/-- The augmentation factors through the summand in bidegree (0,b). -/
public theorem eta_firstColumn (b : ℕ) :
    U.eta.f b = firstColumn U b ≫ U.bicomplex.ιTotal (.up ℕ) 0 b b (Nat.zero_add b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact U.eta_apply b x

private def starIn : PC(U,p) →+* PC(U.blocks (0+1),p) :=
  primeCompletionMap p (toricMap U (U.blocks (0+1))
    (U.exists_rename (U.blocks (0+1)) (fun i => finProdFinEquiv (1, i)) U.starIndex_eval).choose)

private theorem starIn_unit (x : U.coeff) :
    starIn p U (toricUnit U p x) = toricUnit (U.blocks (0+1)) p (U.includeStar x) := by
  let m := toricMap U (U.blocks (0+1))
    (U.exists_rename (U.blocks (0+1)) (fun i => finProdFinEquiv (1, i)) U.starIndex_eval).choose
  exact AdicCompletion.mapₐ_of m _ (show coefficient U from x)

private theorem firstColumn_apply (b : ℕ) (J : W(b)) (x : U.K.X b) :
    ((firstColumn U b x) J).val = U.includeStar (x J) := rfl

private def kCoeff (b : ℕ) (J : W(b)) (x : (F(p)).obj (U.K.X b)) : PC(U,p) :=
  toricPadicEquiv U p (FrobeniusK.coeff p U b x J)

private theorem kCoeff_add (b : ℕ) (J : W(b)) (x y : (F(p)).obj (U.K.X b)) :
    kCoeff p U b J (x + y) = kCoeff p U b J x + kCoeff p U b J y := by
  have he := congrFun (map_add (FrobeniusK.coeff p U b) x y) J
  exact (congrArg (toricPadicEquiv U p) he).trans (map_add _ _ _)

private theorem kCoeff_unit (b : ℕ) (J : W(b)) (x : U.K.X b) :
    kCoeff p U b J (unit p (U.K.X b) x) = toricUnit U p (x J) :=
  (congrArg (toricPadicEquiv U p) (FrobeniusK.coeff_of p U b x J)).trans
    (toricPadicEquiv_of U p (x J))

private theorem firstColumn_coeff (b : ℕ) (J : W(b)) (x : (F(p)).obj (U.K.X b)) :
    coeff p U 0 b J ((F(p)).map (firstColumn U b) x) =
      starIn p U (kCoeff p U b J x) := by
  refine joint_ext p (U.blocks (0+1)) (U.K.X b)
    (U.termwise_h_complete U.K (Or.inr (Or.inr rfl)) b).surjective
    (fun y => coeff p U 0 b J ((F(p)).map (firstColumn U b) y))
    (fun y => starIn p U (kCoeff p U b J y)) ?_ ?_ ?_ x
  · intro y z
    rw [map_add ((F(p)).map (firstColumn U b)).hom, map_add]
  · intro y z
    rw [kCoeff_add, map_add]
  · intro y
    rw [map_unit, coeff_unit, kCoeff_unit, firstColumn_apply]
    exact (starIn_unit p U (y J)).symm

private theorem kCoeff_phi (b : ℕ) (J : W(b)) (x : (F(p)).obj (U.K.X b)) :
    kCoeff p U b J ((FrobeniusK.cochain p U).f b x) =
      toricWeight U p (Function.Embedding.refl _) J * toricOperation U p (kCoeff p U b J x) := by
  unfold kCoeff
  refine (congrArg (toricPadicEquiv U p) (FrobeniusK.coeff_cochain p U b x J)).trans ?_
  rw [map_mul, toricPadicEquiv_operation, map_prod, toricWeight]
  apply congrArg (· * _)
  refine Finset.prod_congr rfl fun j _ => ?_
  refine (toricPadicEquiv_of U p (U.polynomial
    (MvPolynomial.C (qInt p.val) * MvPolynomial.X (J j) ^ (p.val - 1)))).trans ?_
  rw [← toricPolynomial_apply, map_mul, map_pow]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. The first column square
commutes on every ordered wedge of the full Jackson complex. -/
public theorem firstColumn_phi (b : ℕ) :
    (F(p)).map (firstColumn U b) ≫ component p U 0 b =
      (FrobeniusK.cochain p U).f b ≫ (T(p)).map ((F(p)).map (firstColumn U b)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply coeff_ext p U (a := 0) (b := b)
  intro J
  refine (component_coeff p U 0 b J ((F(p)).map (firstColumn U b) x)).trans ?_
  refine Eq.trans ?_ (firstColumn_coeff p U b J ((FrobeniusK.cochain p U).f b x)).symm
  rw [firstColumn_coeff, kCoeff_phi]
  exact (weighted_star p U J (kCoeff p U b J x)).symm

end Masullo.ADII.Scholze.FrobeniusTotal
