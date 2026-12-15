module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Coefficients
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Normalization

/-! The action of Proposition I.3.5.2.2 on the completed normalized
columns in the double complex of (I.1.7.1.3). -/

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

section Additive

private instance hAdditive : hCompletion.Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    exact map_add (AdicCompletion.map Ih) f.hom g.hom

private instance pAdditive : (modulePrimeCompletion p).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun
      (map_add (AdicCompletion.map (Ideal.span {(p.val : Sh)})) f.hom g.hom) x

/-- The two successive completions preserve sums of morphisms. -/
public theorem completion_additive : (F(p)).Additive := inferInstance

end Additive

attribute [local instance] completion_additive

section Restriction

private def via {M : ModuleCat.{0} Sh} {L : Type} [AddCommGroup L] [Module Sh L]
    (e : M ≃ₗ[Sh] L) (w : L →ₛₗ[qPow (p : ℕ)] L) : M ⟶ (T(p)).obj M :=
  ModuleCat.ofHom (X := (M : Type)) (Y := ((T(p)).obj M : Type))
    { toFun := fun x => e.symm (w (e x))
      map_add' := fun x y => by rw [map_add e, map_add, map_add]; rfl
      map_smul' := fun s x => by rw [map_smul e, map_smulₛₗ, map_smul]; rfl }

private def identifyAt (a : SimplexCategory) :
    (diagram U.starred).obj a ≅ ModuleCat.of S (U.blocks (a.len+1)).coeff :=
  eqToIso rfl

private def starEquivAt (a : SimplexCategory) :
    (F(p)).obj ((diagram U.starred).obj a) ≃ₗ[Sh] D(a.len) :=
  ((F(p)).mapIso (identifyAt U a)).toLinearEquiv.trans (coeffEquiv p (U.blocks (a.len+1)))

private def ambientAction (a : SimplexCategory) {b : ℕ} (J : W(b)) :
    (F(p)).obj ((diagram U.starred).obj a) ⟶
    (G(p)).obj ((diagram U.starred).obj a) :=
  via p (starEquivAt p U a) (weighted p U a.len J)

private theorem ambient_apply (a : SimplexCategory) {b : ℕ} (J : W(b))
    (x : (F(p)).obj ((diagram U.starred).obj a)) :
    starEquivAt p U a (ambientAction p U a J x) =
      weighted p U a.len J (starEquivAt p U a x) :=
  (starEquivAt p U a).apply_symm_apply _

private theorem simplex_apply {a c : SimplexCategory} (f : a ⟶ c)
    (x : (F(p)).obj ((diagram U.starred).obj a)) :
    starEquivAt p U c ((F(p)).map ((diagram U.starred).map f) x) =
      blocksMap p U (keepStar f.toOrderHom) (starEquivAt p U a x) := by
  let g := ModuleCat.ofHom (U.blockMap (keepStar f.toOrderHom)).toLinearMap
  have he : (diagram U.starred).map f ≫ (identifyAt U c).hom = (identifyAt U a).hom ≫ g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  have hf := congrArg (fun m => (F(p)).map m) he
  rw [Functor.map_comp, Functor.map_comp] at hf
  exact (congrArg (coeffEquiv p (U.blocks (c.len+1))) (ConcreteCategory.congr_hom hf x)).trans
    (coeffEquiv_blocks p U (keepStar f.toOrderHom) ((F(p)).map (identifyAt U a).hom x))

private def weightedDiagram {b : ℕ} (J : W(b)) :
    diagram U.starred ⋙ (F(p)) ⟶ diagram U.starred ⋙ (G(p)) where
  app a := ambientAction p U a J
  naturality {a c} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (starEquivAt p U c).injective
    refine (ambient_apply p U c J ((F(p)).map ((diagram U.starred).map f) x)).trans ?_
    refine (congrArg (weighted p U c.len J) (simplex_apply p U f x)).trans ?_
    refine (weighted_map p U f.toOrderHom J (starEquivAt p U a x)).symm.trans ?_
    refine Eq.trans ?_ (simplex_apply p U f (ambientAction p U a J x)).symm
    exact congrArg (blocksMap p U (keepStar f.toOrderHom)) (ambient_apply p U a J x).symm

private def starEquivAux (a : SimplexCategory) (n : ℕ) (hn : a.len = n) :
    (F(p)).obj ((diagram U.starred).obj a) ≃ₗ[Sh] D(n) :=
  hn ▸ starEquivAt p U a

private theorem ambient_aux (a : SimplexCategory) (n : ℕ) (hn : a.len = n) {b : ℕ} (J : W(b))
    (x : (F(p)).obj ((diagram U.starred).obj a)) :
    starEquivAux p U a n hn (ambientAction p U a J x) =
      weighted p U n J (starEquivAux p U a n hn x) := by
  subst n
  exact ambient_apply p U a J x

private theorem starEquiv_unit (a : SimplexCategory) (n : ℕ) (hn : a.len = n)
    (x : U.starred.obj a) :
    let z : U.starred.obj a ⟶ (U.blocks (n+1)).coeff := eqToHom (by subst n; rfl)
    starEquivAux p U a n hn (unit p ((diagram U.starred).obj a) x) =
      toricUnit (U.blocks (n+1)) p (z x) := by
  subst n
  intro z
  refine (congrArg (coeffEquiv p (U.blocks (a.len+1))) (map_unit p (identifyAt U a).hom x)).trans ?_
  exact coeffEquiv_unit p (U.blocks (a.len+1)) _

private def starEquiv (a : ℕ) :
    (F(p)).obj ((diagram U.starred).obj ⦋a⦌) ≃ₗ[Sh] D(a) :=
  starEquivAux p U ⦋a⦌ a rfl

private def normalizedAction (a : ℕ) {b : ℕ} (J : W(b)) :
    (F(p)).obj (N(a)) ⟶ (G(p)).obj (N(a)) :=
  onNormalized U.starred (F(p)) (G(p)) (weightedDiagram p U J) a

end Restriction

private def asFamily (a b : ℕ) : col(a,b) ≅ ModuleCat.of S (W(b) → (N(a))) :=
  eqToIso rfl

private def coord (a b : ℕ) (J : W(b)) : col(a,b) ⟶ (diagram U.starred).obj ⦋a⦌ :=
  (asFamily U a b).hom ≫ entry (N(a)) J ≫ incl U.starred a

/-- Paper: Equation (I.1.7.1.3), p. 47. Extract the J-component of a
completed normalized form, viewed in the ambient joint completion. -/
public def coeff (a b : ℕ) (J : W(b)) : (F(p)).obj (col(a,b)) →ₗ[Sh] D(a) :=
  (starEquiv p U a).toLinearMap.comp ((F(p)).map (coord U a b J)).hom

private theorem coord_apply (a b : ℕ) (J : W(b)) (x : (F(p)).obj (col(a,b))) :
    (F(p)).map (coord U a b J) x =
      (F(p)).map (incl U.starred a) ((F(p)).map (entry (N(a)) J)
        ((F(p)).map (asFamily U a b).hom x)) := by
  rw [coord, Functor.map_comp, Functor.map_comp]
  rfl

/-- Equality in every exterior coefficient detects equality on a completed column. -/
public theorem coeff_ext {a b : ℕ} {x y : (F(p)).obj (col(a,b))}
    (he : ∀ J : W(b), coeff p U a b J x = coeff p U a b J y) : x = y := by
  apply ((F(p)).mapIso (asFamily U a b)).toLinearEquiv.injective
  apply entries_ext (F(p)) (N(a)) (ι := W(b))
  intro J
  apply incl_injective U.starred (F(p)) a
  have h₁ : (F(p)).map (coord U a b J) x = (F(p)).map (coord U a b J) y :=
    (starEquiv p U a).injective (he J)
  rw [coord_apply, coord_apply] at h₁
  exact h₁

/-- Paper: Proposition I.3.5.2.2, p. 101. The semilinear Frobenius in each
completed bidegree, restricted from all starred coefficients. -/
public def component (a b : ℕ) : (F(p)).obj (col(a,b)) ⟶ (G(p)).obj (col(a,b)) :=
  (F(p)).map (asFamily U a b).hom ≫
    familyMap (F(p)) (G(p)) (N(a)) (fun J : W(b) => normalizedAction p U a J) ≫
      (G(p)).map (asFamily U a b).inv

private theorem component_coord (a b : ℕ) (J : W(b)) :
    component p U a b ≫ (G(p)).map (coord U a b J) =
      (F(p)).map (coord U a b J) ≫ ambientAction p U ⦋a⦌ J := by
  rw [component, coord, Category.assoc, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_assoc, Functor.map_comp, ← Category.assoc _ ((G(p)).map (entry _ _)),
    familyMap_entry, Category.assoc]
  have hn : normalizedAction p U a J ≫ (G(p)).map (incl U.starred a) =
      (F(p)).map (incl U.starred a) ≫ ambientAction p U ⦋a⦌ J :=
    onNormalized_incl U.starred (F(p)) (G(p)) (weightedDiagram p U J) a
  rw [hn, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]

/-- The bidegree action on an arbitrary completed normalized form is
the weighted operation of Complete I.3.5.2.2 on each exterior symbol. -/
public theorem component_coeff (a b : ℕ) (J : W(b)) (x : (F(p)).obj (col(a,b))) :
    coeff p U a b J (component p U a b x) = weighted p U a J (coeff p U a b J x) := by
  have he := ConcreteCategory.congr_hom (component_coord p U a b J) x
  exact (congrArg (starEquiv p U a) he).trans
    (ambient_aux p U ⦋a⦌ a rfl J ((F(p)).map (coord U a b J) x))

/-- The exterior coefficient of the two successive completion units. -/
public theorem coeff_unit (a b : ℕ) (J : W(b)) (x : (U.column a).X b) :
    coeff p U a b J (unit p (col(a,b)) x) =
      toricUnit (U.blocks (a+1)) p (x J).val := by
  refine (congrArg (starEquiv p U a) (map_unit p (coord U a b J) x)).trans ?_
  refine (starEquiv_unit p U ⦋a⦌ a rfl (x J).val).trans ?_
  apply congrArg (toricUnit (U.blocks (a+1)) p)
  rfl

end Masullo.ADII.Scholze.FrobeniusTotal
