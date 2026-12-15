module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Comparison
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–3005).
Complete, Theorem I.3.1.3.1, pp. 76–77 (`1:thm:hab-rat`, lines 5638–5703).

Descent for the actual localized enlargement, at each generating set.
All differentials are the alternating sums of cofaces used in §10.1.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open CategoryTheory AlgebraicTopology MvPolynomial
open _root_.Masullo.ADII.Affine
open ToricPresentation (blockIndex)
open scoped TensorProduct Simplicial

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "U[" A "," W "," n "]" => (ToricPresentation.blocks (stage A W) n)
local notation "D[" A "," W "," m "]" => (chart V[m] A W (algebraMap S K (cycl m)))
local notation "Branch[" ν "," m "," e "]" =>
  ((e = m ∧ (IsPrimePow m ∨ ν = Enlargement.ad)) ∨
    (e = 1 ∧ ¬ IsPrimePow m ∧ ν = Enlargement.ord))
local notation "Alt[" m "]" => (alternatingCofaceMapComplex (ModuleCat V[m]))

variable (ν : Enlargement) (A : SmoothZ) (W : generatingSets A.obj)
  {m e : ℕ} [NeZero m]

/-- The alternating-complex input `V ⊗ B^ν` with the genuine block maps.
The polynomial presentation used to construct `B^ν` is the one from `stage`. -/
@[expose] def localized (m : ℕ) [NeZero m] : CosimplicialObject (ModuleCat.{0} V[m]) where
  obj a := ModuleCat.of V[m] (V[m] ⊗[S] U[A,W,a.len].enlarged ν)
  map f := ModuleCat.ofHom (tensorBlock ν (stage A W) m f.toOrderHom).toLinearMap
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply localMap_injective U[A,W,a.len] ν m
    have h : blockIndex (e := W.val.card) (SimplexCategory.Hom.toOrderHom (𝟙 a)) = id := by
      funext t
      simp only [blockIndex, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
        id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
    exact (localMap_tensorBlock ν (stage A W) (SimplexCategory.Hom.toOrderHom (𝟙 a)) x).trans
      (by rw [h, rename_id_apply]; rfl)
  map_comp {a b c} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply localMap_injective U[A,W,c.len] ν m
    have h : blockIndex (e := W.val.card) (SimplexCategory.Hom.toOrderHom (f ≫ g)) =
        blockIndex g.toOrderHom ∘ blockIndex f.toOrderHom := by
      funext t
      simp only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply,
        SimplexCategory.comp_toOrderHom, OrderHom.comp_coe]
    change localMap _ ν m (tensorBlock ν (stage A W) m (f ≫ g).toOrderHom x) =
      localMap _ ν m (tensorBlock ν (stage A W) m g.toOrderHom
        (tensorBlock ν (stage A W) m f.toOrderHom x))
    erw [localMap_tensorBlock, localMap_tensorBlock, localMap_tensorBlock, h, rename_rename]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Isomorphism of the two
presentations of the pulled-back cosimplicial module. -/
def chartIso (hm : 1 < m) (he : Branch[ν,m,e]) :
    localized ν A W m ≅ (D[A,W,m].upstairs e).modules :=
  NatIso.ofComponents (fun a => (chartEquiv ν A W hm he a.len).toLinearEquiv.toModuleIso)
    (fun f => ModuleCat.hom_ext (LinearMap.ext (chartEquiv_natural ν A W hm he f.toOrderHom)))

local notation "Down[" A "," W "," m "]" => (Functor.obj Alt[m] (PolynomialNerve.modules D[A,W,m]))
local notation "Up[" ν "," A "," W "," m "]" => (Functor.obj Alt[m] (localized ν A W m))

private theorem exponent_ne_zero (hm : 1 < m) (he : Branch[ν,m,e]) : e ≠ 0 := by
  rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Descent by the finite
free power substitution, in every degree of the localized stage. -/
def stageDescent (hm : 1 < m) (he : Branch[ν,m,e]) :
    HomotopyEquiv Down[A,W,m] Up[ν,A,W,m] :=
  letI : NeZero e := ⟨exponent_ne_zero ν hm he⟩
  (D[A,W,m].descent e).trans
    (HomotopyEquiv.ofIso (Alt[m].mapIso (chartIso ν A W hm he).symm))

/-- Image of the pullback in the ambient polynomial algebra, for arbitrary
cochains. This determines the chain map by injectivity of `localMap`. -/
theorem stageDescent_hom (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    (x : D[A,W,m].ring n) :
    localMap U[A,W,n] ν m (((stageDescent ν A W hm he).hom.f n).hom x) = expand e x.val := by
  let _ : NeZero e := ⟨exponent_ne_zero ν hm he⟩
  let E := chartEquiv ν A W hm he n
  change localMap _ ν m (E.symm (((D[A,W,m].descent e).hom.f n).hom x)) = _
  rw [← chartEquiv_val ν A W hm he]
  change (E (E.symm _)).val = _
  erw [AlgEquiv.apply_symm_apply]
  exact (congrArg Subtype.val (D[A,W,m].descent_hom e n x)).trans (power_val _ _ _)

/-- Inverse in the same model. It extracts precisely the component with
divisible exponents in each of the `n+1` blocks. -/
theorem stageDescent_inv (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    (x : V[m] ⊗[S] U[A,W,n].enlarged ν) (d : Fin ((n+1)*W.val.card) →₀ ℕ) :
    (show D[A,W,m].ring n from ((stageDescent ν A W hm he).inv.f n).hom x).val.coeff d =
      (localMap U[A,W,n] ν m x).coeff (e • d) := by
  let _ : NeZero e := ⟨exponent_ne_zero ν hm he⟩
  let y := chartEquiv ν A W hm he n x
  have h : (show D[A,W,m].ring n from ((stageDescent ν A W hm he).inv.f n).hom x) =
      projection _ e (D[A,W,m].hasX n) y := D[A,W,m].descent_inv n y
  erw [h, projection_coeff]
  exact congrArg (fun z : MvPolynomial (Fin ((n+1)*W.val.card)) K => z.coeff (e • d)) (chartEquiv_val ν A W hm he n x)

/-- Descent is a quasi-isomorphism before reduction. -/
theorem quasiIso_stageDescent (hm : 1 < m) (he : Branch[ν,m,e]) :
    QuasiIso (stageDescent ν A W hm he).hom :=
  (stageDescent ν A W hm he).quasiIso_hom

local notation "F[" g "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars g) (ComplexShape.up ℕ))

/-- The same integral homotopy over any algebra of the local base. -/
def stageBaseChange (hm : 1 < m) (he : Branch[ν,m,e]) {T : Type} [CommRing T] (g : V[m] →+* T) :
    HomotopyEquiv (F[g].obj Down[A,W,m]) (F[g].obj Up[ν,A,W,m]) := by
  have : Limits.PreservesBinaryBiproducts (ModuleCat.extendScalars.{0} g) :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ModuleCat.extendScalars.{0} g).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact (ModuleCat.extendScalars g).mapHomotopyEquiv (stageDescent ν A W hm he)

/-- The scalar extension of the original pullback gives the forward map. -/
theorem stageBaseChange_hom (hm : 1 < m) (he : Branch[ν,m,e])
    {T : Type} [CommRing T] (g : V[m] →+* T) :
    (stageBaseChange ν A W hm he g).hom = F[g].map (stageDescent ν A W hm he).hom := by rfl

/-- Scalar extension preserves the quasi-isomorphism of the actual pullback. -/
theorem quasiIso_stageBaseChange (hm : 1 < m) (he : Branch[ν,m,e])
    {T : Type} [CommRing T] (g : V[m] →+* T) :
    QuasiIso (F[g].map (stageDescent ν A W hm he).hom) :=
  (stageBaseChange ν A W hm he g).quasiIso_hom

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The comparison modulo
`t^s`. In particular the same chain homotopy works at both precisions used
in computing the Bockstein. -/
def stageReduction (hm : 1 < m) (he : Branch[ν,m,e]) (s : ℕ) :
    let g := Ideal.Quotient.mk (Ideal.span {algebraMap S V[m] (cycl m) ^ s})
    HomotopyEquiv (F[g].obj Down[A,W,m]) (F[g].obj Up[ν,A,W,m]) :=
  stageBaseChange ν A W hm he _

end Masullo.ADII.Hab.PowerDescent
