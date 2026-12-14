module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Columns
import StacksFrontier.Examples.Completion.CompleteModuleCategory

/-! The horizontal and vertical chain rules for the actual completed
double complex of §I.1.7.1. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Masullo.ADII.Affine PrimeAction ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "F(" p ")" => hCompletion ⋙ modulePrimeCompletion p
local notation "T(" p ")" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)

local notation "W(" b ")" => (Fin b ↪o Fin l)

local notation "D(" a ")" => PC(U.blocks (a+1),p)
local notation "N(" a ")" => ModuleCat.of S (normalizedCoeff U.starred a)
local notation "col(" a "," b ")" => HomologicalComplex.X (column U a) b
local notation "G(" p ")" => (F(p)) ⋙ (T(p))

open SimplexCategory HomologicalComplex₂
attribute [local instance] affineTensorSigns

private theorem complete_summand (B : HomologicalComplex₂ (ModuleCat.{0} S) (.up ℕ) (.up ℕ))
    (a b : ℕ) (hc : IsAdicComplete Ih ((B.total (.up ℕ)).X (a+b))) :
    IsAdicComplete Ih ((B.X a).X b) := by
  let f (i j : ℕ) : (B.X i).X j ⟶ (B.X a).X b :=
    if hi : i = a then if hj : j = b then eqToHom (by rw [hi, hj]) else 0 else 0
  let g := B.totalDesc (c₁₂ := .up ℕ) (i₁₂ := a+b) (fun i j _ => f i j)
  let s := B.ιTotal (.up ℕ) a b (a+b) rfl
  have he : s ≫ g = 𝟙 _ := by
    dsimp only [g, s]
    rw [ι_totalDesc]
    simp only [f, dite_eq_left rfl, eqToHom_refl]
  exact Stacks.Examples.isAdicComplete_of_retraction s.hom g.hom (congrArg ModuleCat.Hom.hom he) hc

private theorem dense (a b : ℕ) : Function.Surjective (AdicCompletion.of Ih ((U.column a).X b)) :=
  (AdicCompletion.of_bijective_iff.mpr (complete_summand U.bicomplex a b
    (AdicCompletion.of_bijective_iff.mp
      (U.termwise_h_complete U.affineTotal (Or.inr (Or.inl rfl)) (a+b))))).surjective

private def inc (a : ℕ) : U.starred.obj ⦋a⦌ →+ D(a) :=
  AddMonoidHom.mk' (fun x => toricUnit (U.blocks (a+1)) p x)
    (fun x y => map_add (toricUnit (U.blocks (a+1)) p) x y)

private theorem original_formula (a b : ℕ) (J : W(b+1)) (x : W(b) → normalizedCoeff U.starred a) :
    (jacksonDifferential (U.normalizedPartial a) b x J).val =
      ∑ j : Fin (b+1), (-1 : ℤ)^j.val •
        (U.normalizedPartial a (J j) (x (j.succAboveOrderEmb.trans J))).val := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]

private theorem vertical_original (a b : ℕ) (J : W(b+1)) (x : (U.column a).X b) :
    (((U.column a).d b (b+1) x) J).val =
      ∑ j : Fin (b+1), (-1 : ℤ)^j.val •
        (U.normalizedPartial a (J j) (x (j.succAboveOrderEmb.trans J))).val := by
  have hd : (U.column a).d b (b+1) =
      ModuleCat.ofHom (jacksonDifferential (U.normalizedPartial a) b) := by
    simp only [column, jacksonComplex, CochainComplex.of_d]
  rw [hd]
  exact original_formula U a b J x

private theorem horizontal_original (a b : ℕ) (J : W(b)) (x : (U.column a).X b) :
    (((U.columnStep a).f b x) J).val =
      ∑ i : Fin (a+2), (-1 : ℤ)^i.val • U.starred.map (δ i) (x J).val := by
  have h₁ : ((U.columnStep a).f b x) J = normalizedStep U.starred a (x J) :=
    (U.exists_columnStep a).exists.choose_spec b x J
  rw [h₁]
  simp only [normalizedStep, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply]

/-- The completed relabeling sends the completion unit to the relabeled unit. -/
public theorem blocksMap_unit {a c : ℕ} (f : Fin (a+1) → Fin (c+1)) (x : (U.blocks a).coeff) :
    blocksMap p U f (toricUnit (U.blocks a) p x) =
      toricUnit (U.blocks c) p (U.blockMap f x) := by
  let m := toricMap (U.blocks a) (U.blocks c)
    ((U.blocks a).exists_rename (U.blocks c) (blockIndex f) (U.blockIndex_eval f)).choose
  exact AdicCompletion.mapₐ_of m _ (show coefficient (U.blocks a) from x)

/-- The signed Jackson sum on the completed terms. -/
public theorem coeff_vertical (a b : ℕ) (J : W(b+1)) (x : (F(p)).obj (col(a,b))) :
    coeff p U a (b+1) J ((F(p)).map ((U.column a).d b (b+1)) x) =
      ∑ j : Fin (b+1), (-1 : ℤ)^j.val • toricDerivative (U.blocks (a+1)) p (star a l (J j))
        (coeff p U a b (j.succAboveOrderEmb.trans J) x) := by
  let f := (U.column a).d b (b+1)
  refine joint_ext p (U.blocks (a+1)) (col(a,b)) (dense U a b)
    (fun z => coeff p U a (b+1) J ((F(p)).map f z))
    (fun z => ∑ j : Fin (b+1), (-1 : ℤ)^j.val • toricDerivative (U.blocks (a+1)) p
      (star a l (J j)) (coeff p U a b (j.succAboveOrderEmb.trans J) z)) ?_ ?_ ?_ x
  · intro y z
    rw [map_add ((F(p)).map f).hom, map_add]
  · intro y z
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  · intro y
    rw [map_unit, coeff_unit]
    refine (congrArg (inc p U a) (vertical_original U a b J y)).trans ?_
    simp only [map_sum, map_zsmul, coeff_unit]
    refine Finset.sum_congr rfl fun j _ => ?_
    let z := y (j.succAboveOrderEmb.trans J)
    have he : (U.normalizedPartial a (J j) z).val = U.starPartial a (J j) z.val :=
      (U.exists_normalizedPartial a (J j)).exists.choose_spec z
    exact congrArg (((-1 : ℤ)^j.val) • ·) ((congrArg (inc p U a) he).trans
      (toricDerivative_of (U.blocks (a+1)) p (star a l (J j)) z.val).symm)

private def coface {a : ℕ} (i : Fin (a+2)) : Fin (a+1) → Fin (a+2) := (δ i).toOrderHom

private def face {a : ℕ} (i : Fin (a+2)) : D(a) →ₐ[Sh] D(a+1) :=
  blocksMap p U (keepStar (coface i))

private theorem simplex_map {s t : SimplexCategory} (f : s ⟶ t)
    (a c : ℕ) (ha : s.len = a) (hc : t.len = c)
    (g : Fin (a+1) → Fin (c+1)) (hg : g = (ha ▸ hc ▸ (f.toOrderHom : Fin (s.len+1) → Fin (t.len+1))))
    (x : U.starred.obj s) :
    let u : U.starred.obj s ⟶ (U.blocks (a+1)).coeff := eqToHom (by subst a; rfl)
    let v : U.starred.obj t ⟶ (U.blocks (c+1)).coeff := eqToHom (by subst c; rfl)
    v (U.starred.map f x) = U.blockMap (keepStar g) (u x) := by
  subst a c g
  rfl

private theorem coface_map {a : ℕ} (i : Fin (a+2)) (x : U.starred.obj ⦋a⦌) :
    U.starred.map (δ i) x = U.blockMap (keepStar (coface i)) x :=
  simplex_map U (δ i) a (a+1) rfl rfl (coface i) rfl x

private theorem inc_face {a : ℕ} (i : Fin (a+2)) (x : U.starred.obj ⦋a⦌) :
    inc p U (a+1) (U.starred.map (δ i) x) =
      face p U i (toricUnit (U.blocks (a+1)) p x) := by
  refine (congrArg (inc p U (a+1)) (coface_map U i x)).trans ?_
  exact (blocksMap_unit p U (keepStar (coface i)) x).symm

/-- The completed coface sum still acts coefficientwise. -/
private theorem coeff_horizontal (a b : ℕ) (J : W(b)) (x : (F(p)).obj (col(a,b))) :
    coeff p U (a+1) b J ((F(p)).map ((U.columnStep a).f b) x) =
      ∑ i : Fin (a+2), (-1 : ℤ)^i.val • face p U i (coeff p U a b J x) := by
  let f := (U.columnStep a).f b
  refine joint_ext p (U.blocks (a+1+1)) (col(a,b)) (dense U a b)
    (fun z => coeff p U (a+1) b J ((F(p)).map f z))
    (fun z => ∑ i : Fin (a+2), (-1 : ℤ)^i.val • face p U i (coeff p U a b J z)) ?_ ?_ ?_ x
  · intro y z
    rw [map_add ((F(p)).map f).hom, map_add]
  · intro y z
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  · intro y
    rw [map_unit, coeff_unit]
    refine (congrArg (inc p U (a+1)) (horizontal_original U a b J y)).trans ?_
    simp only [map_sum, map_zsmul, coeff_unit]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (((-1 : ℤ)^i.val) • ·)
      (inc_face p U i (y J).val)

/-- Paper: Proposition I.3.5.2.2, p. 101. The weighted action commutes
with the vertical differential, with all signs. -/
public theorem vertical (a b : ℕ) :
    (F(p)).map ((U.column a).d b (b+1)) ≫ component p U a (b+1) =
      component p U a b ≫ (G(p)).map ((U.column a).d b (b+1)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply coeff_ext p U (a := a) (b := b+1)
  intro J
  let d := (F(p)).map ((U.column a).d b (b+1))
  refine (component_coeff p U a (b+1) J (d x)).trans ?_
  refine Eq.trans ?_ (coeff_vertical p U a b J (component p U a b x)).symm
  rw [show d = (F(p)).map ((U.column a).d b (b+1)) from rfl, coeff_vertical, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, component_coeff, weighted_omit]

/-- Paper: Equation (I.1.7.1.3), p. 47. The action commutes with the
completed normalized horizontal differential. -/
public theorem horizontal (a b : ℕ) :
    (F(p)).map ((U.columnStep a).f b) ≫ component p U (a+1) b =
      component p U a b ≫ (G(p)).map ((U.columnStep a).f b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply coeff_ext p U (a := a+1) (b := b)
  intro J
  refine (component_coeff p U (a+1) b J ((F(p)).map ((U.columnStep a).f b) x)).trans ?_
  refine Eq.trans ?_ (coeff_horizontal p U a b J (component p U a b x)).symm
  rw [coeff_horizontal, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, component_coeff]
  exact congrArg (((-1 : ℤ)^i.val) • ·)
    (weighted_map p U (coface i) J (coeff p U a b J x)).symm

end Masullo.ADII.Scholze.FrobeniusTotal
