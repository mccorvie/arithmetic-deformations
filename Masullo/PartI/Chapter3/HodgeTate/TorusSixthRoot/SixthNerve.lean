module

public import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot.Base
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.ExtendScalars.Flat

/-! ADII v1, Theorem 10.2.1, pp. 33–34 and Complete, Remark I.3.1.3.3,
p. 78 (TeX 5808–5843). Ordinary specialization of the original Habiro nerve.

We use the ambient polynomial map only after extending scalars. Evaluation at
zero need not preserve the ideal of a presentation. The resulting contraction
commutes with relabelling and hence descends to the common nerve.
-/

noncomputable section
namespace Masullo.ADII.Hab.SixthNerve

open CategoryTheory Limits SimplexCategory AlgebraicTopology _root_.Masullo.ADII.Affine
open scoped TensorProduct Simplicial

local notation "S" => Polynomial ℤ
local notation "K" => CyclotomicField 6 ℚ
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Fₛ" => ModuleCat.extendScalars (evalZeta 6)
local notation "Fₕ" => ModuleCat.extendScalars (zetaHom 6)
local notation "U₀" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro))

section Coefficients

open ToricPresentation

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

private theorem zeta_s (s : S) : zetaHom 6 (algebraMap S Habiro s) = evalZeta 6 s := by
  rw [zetaHom, RingHom.comp_apply]
  exact (congrArg _ (proj_ofS 6 s)).trans (Ideal.Quotient.lift_mk _ _ _)

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The canonical map from the
specialized polynomial ring to the specialized original factorial completion. -/
public def coefficient (U : ToricPresentation e R) :
    letI := (evalZeta 6).toAlgebra
    letI := (zetaHom 6).toAlgebra
    K ⊗[S] P[e] →ₐ[K] K ⊗[Habiro] U.habiroEnvelope :=
  letI := (evalZeta 6).toAlgebra
  letI := (zetaHom 6).toAlgebra
  letI := ((algebraMap Habiro U.habiroEnvelope).comp (algebraMap S Habiro)).toAlgebra
  haveI : IsScalarTower S Habiro K := IsScalarTower.of_algebraMap_eq fun s => (zeta_s s).symm
  haveI : IsScalarTower S Habiro U.habiroEnvelope := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : P[e] →ₐ[S] U.habiroEnvelope :=
    { U.toHabiroEnvelope.comp (algebraMap P[e] (U.toAmbient.Bf U.J)) with
      commutes' := U.toHabiroEnvelope_algebraMap }
  (Algebra.TensorProduct.mapOfCompatibleSMul Habiro S K K U.habiroEnvelope).comp
    (Algebra.TensorProduct.map (AlgHom.id K K) f)

/-- The coefficient comparison sends a polynomial to its image in the actual envelope. -/
public theorem coefficient_tmul (U : ToricPresentation e R) (c : K) (p : P[e]) :
    letI := (evalZeta 6).toAlgebra
    letI := (zetaHom 6).toAlgebra
    coefficient U (c ⊗ₜ[S] p) =
      c ⊗ₜ[Habiro] U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) p) := by
  rfl

/-- A separate construction of the coefficient isomorphism suffices if it
has the prescribed formula on pure tensors. This works for additive, linear,
and algebra maps. -/
public theorem coefficient_bijective_of_tmul (U : ToricPresentation e R) :
    letI := (evalZeta 6).toAlgebra
    letI := (zetaHom 6).toAlgebra
    ∀ {F : Type*} [FunLike F (K ⊗[S] P[e]) (K ⊗[Habiro] U.habiroEnvelope)]
      [AddMonoidHomClass F (K ⊗[S] P[e]) (K ⊗[Habiro] U.habiroEnvelope)] (f : F),
      Function.Bijective f →
      (∀ (c : K) (p : P[e]), f (c ⊗ₜ[S] p) =
        c ⊗ₜ[Habiro] U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) p)) →
      Function.Bijective (coefficient U) := by
  intro F _ _ f hf ht
  let := (evalZeta 6).toAlgebra
  let := (zetaHom 6).toAlgebra
  have h : ⇑(coefficient U) = ⇑f := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul c p => exact (coefficient_tmul U c p).trans (ht c p).symm
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [h]
  exact hf

private theorem ambient_natural {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (p : P[e]) :
    habiroEnvelopeMap g (U.toHabiroEnvelope (algebraMap P[e] (U.toAmbient.Bf U.J) p)) =
      V.toHabiroEnvelope (algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom p)) := by
  rw [habiroEnvelopeMap_apply]
  apply congrArg V.toHabiroEnvelope
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J q).commutes p, fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J q).commutes (g.toRingHom p)]
  exact congrArg (V.toAmbient.includeFraction V.J q)
    (Subtype.ext (IsLocalization.map_eq (M := U.toAmbient.denoms q)
      (T := V.toAmbient.denoms q) (g.maps_denoms q) p))

private def arrow (U : ToricPresentation e R) :
    (Fₛ).obj (ModuleCat.of S P[e]) ⟶ (Fₕ).obj ((U₀).obj U.habiroEnvelope) :=
  letI := (evalZeta 6).toAlgebra
  letI := (zetaHom 6).toAlgebra
  ModuleCat.ofHom (X := K ⊗[S] P[e]) (Y := K ⊗[Habiro] U.habiroEnvelope)
    (coefficient U).toLinearMap

private theorem arrow_iso (U : ToricPresentation e R) (h : Function.Bijective (coefficient U)) :
    IsIso (arrow U) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr h

private theorem arrow_natural {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (v : Fin e → Fin k) (hg : g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom) :
    arrow U ≫ (Fₕ).map ((U₀).map (habiroEnvelopeMap g)) =
      (Fₛ).map (ModuleCat.ofHom (MvPolynomial.rename v (R := S)).toLinearMap) ≫ arrow V := by
  let := (zetaHom 6).toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro p
  have h := ambient_natural g p
  rw [hg] at h
  exact congrArg (fun x : V.habiroEnvelope => (1 : K) ⊗ₜ[Habiro] x) h

end Coefficients

/-! ### Contracting the alternating cochains, including the augmentation -/

section Contraction

variable {C : Type*} [Category* C] {X : CosimplicialObject C} {B : C}

/-- The extra codegeneracy identities needed for the unnormalized complex. -/
private structure Contraction (X : CosimplicialObject C) (B : C) where
  incl : B ⟶ X.obj ⦋0⦌
  eval : X.obj ⦋0⦌ ⟶ B
  drop : ∀ n : ℕ, X.obj ⦋n+1⦌ ⟶ X.obj ⦋n⦌
  split : incl ≫ eval = 𝟙 _
  closed : incl ≫ X.δ 0 = incl ≫ X.δ 1
  first : ∀ n, X.δ 0 ≫ drop n = 𝟙 _
  last : X.δ 1 ≫ drop 0 = eval ≫ incl
  rest : ∀ n (i : Fin (n+2)), X.δ i.succ ≫ drop (n+1) = drop n ≫ X.δ i

namespace Contraction

open Preadditive CochainComplex Stacks.CechPushforward

variable [Preadditive C] [HasZeroObject C] (t : Contraction X B)

local notation "L" => (Functor.obj (alternatingCofaceMapComplex C) X)

private theorem incl_d : t.incl ≫ AlternatingCofaceMapComplex.objD X 0 = 0 := by
  rw [AlternatingCofaceMapComplex.objD,
    Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, one_smul, comp_add, comp_neg, t.closed, add_neg_cancel]

private theorem degree_zero :
    𝟙 (X.obj ⦋0⦌) = AlternatingCofaceMapComplex.objD X 0 ≫ t.drop 0 + t.eval ≫ t.incl := by
  rw [AlternatingCofaceMapComplex.objD,
    Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, one_smul, add_comp, neg_comp, t.first, t.last, neg_add_cancel_right]

private theorem degree_succ (n : ℕ) :
    𝟙 (X.obj ⦋n+1⦌) = AlternatingCofaceMapComplex.objD X (n+1) ≫ t.drop (n+1) +
      t.drop n ≫ AlternatingCofaceMapComplex.objD X n := by
  rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
    one_smul, add_comp, t.first, sum_comp, AlternatingCofaceMapComplex.objD, comp_sum]
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_comp, zsmul_comp,
    t.rest, comp_zsmul, Finset.sum_neg_distrib, neg_add_cancel_right]

private def hom (i j : ℕ) : (L).X i ⟶ (L).X j :=
  if hij : j + 1 = i then hij ▸ t.drop j else 0

private theorem hom_step (n : ℕ) : t.hom (n+1) n = t.drop n :=
  dite_eq_left rfl

private def equivalence : HomotopyEquiv L ((single₀ C).obj B) where
  hom := (toSingle₀Equiv L B).symm t.eval
  inv := (fromSingle₀Equiv L B).symm ⟨t.incl, by
    rw [alternatingCofaceMapComplex_obj_d]
    exact t.incl_d⟩
  homotopyInvHomId := Homotopy.ofEq (by
    apply HomologicalComplex.to_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      fromSingle₀Equiv_symm_apply_f_zero (C := L), toSingle₀Equiv_symm_apply_f_zero (C := L)]
    exact t.split)
  homotopyHomInvId := Homotopy.symm
    { hom := t.hom
      zero := fun _ _ h => dite_eq_right (show ¬_ + 1 = _ from h)
      comm := fun n => by
        erw [Homotopy.dNext_cochainComplex, t.hom_step, HomologicalComplex.comp_f,
          HomologicalComplex.id_f]
        cases n with
        | zero =>
          erw [Homotopy.prevD_zero_cochainComplex, add_zero,
            toSingle₀Equiv_symm_apply_f_zero, fromSingle₀Equiv_symm_apply_f_zero]
          erw [alternatingCofaceMapComplex_obj_d]
          exact t.degree_zero
        | succ n =>
          erw [Homotopy.prevD_succ_cochainComplex, t.hom_step, toSingle₀Equiv_symm_apply_f_succ,
            zero_comp, add_zero]
          erw [alternatingCofaceMapComplex_obj_d, alternatingCofaceMapComplex_obj_d]
          exact t.degree_succ n }

end Contraction
end Contraction

/-! ### Polynomial blocks before specialization -/

section Blocks

open MvPolynomial

private def face (e : ℕ) {n : ℕ} (i : Fin (n+2)) :
    P[(n+1)*e] →ₐ[S] P[(n+2)*e] :=
  rename (ToricPresentation.blockIndex i.succAbove)

/-- On functions, insert a zero first block. The old block `j + 1` becomes block `j`. -/
private def erase (e n : ℕ) : P[(n+2)*e] →ₐ[S] P[(n+1)*e] :=
  aeval fun t =>
    let jv := finProdFinEquiv.symm t
    Fin.cases (motive := fun _ => P[(n+1)*e]) 0
      (fun j => X (finProdFinEquiv (j, jv.2))) jv.1

private def point (e : ℕ) : P[(0+1)*e] →ₐ[S] S := aeval fun _ => 0

private def constants (e : ℕ) : S →ₐ[S] P[(0+1)*e] := Algebra.ofId S _

private def labels {e k : ℕ} (v : Fin e → Fin k) (n : ℕ) :
    Fin ((n+1)*e) → Fin ((n+1)*k) := fun t =>
  let jv := finProdFinEquiv.symm t
  finProdFinEquiv (jv.1, v jv.2)

private theorem erase_first (e n : ℕ) :
    (erase e n).comp (face e 0) = AlgHom.id S _ := by
  ext t
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [AlgHom.comp_apply, face, rename_X, ToricPresentation.blockIndex,
    Fin.succAbove_zero, Equiv.symm_apply_apply, erase, aeval_X, Fin.cases_succ,
    AlgHom.id_apply]

private theorem erase_last (e : ℕ) :
    (erase e 0).comp (face e 1) = (constants e).comp (point e) := by
  ext t
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
  have hj : j = 0 := by omega
  rw [hj]
  simp only [AlgHom.comp_apply, face, rename_X, ToricPresentation.blockIndex,
    Equiv.symm_apply_apply, show (1 : Fin 2).succAbove 0 = 0 from rfl,
    erase, aeval_X, Fin.cases_zero, point, map_zero]

private theorem erase_rest (e n : ℕ) (i : Fin (n+2)) :
    (erase e (n+1)).comp (face e i.succ) = (face e i).comp (erase e n) := by
  ext t
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective t
  cases j using Fin.cases <;>
    simp only [AlgHom.comp_apply, face, rename_X, ToricPresentation.blockIndex,
      Equiv.symm_apply_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
      erase, aeval_X, Fin.cases_zero, Fin.cases_succ, map_zero]

private theorem point_labels {e k : ℕ} (v : Fin e → Fin k) :
    (point k).comp (rename (labels v 0)) = point e := by
  ext t
  simp only [AlgHom.comp_apply, point, rename_X, aeval_X]

private theorem erase_labels {e k : ℕ} (v : Fin e → Fin k) (n : ℕ) :
    (erase k n).comp (rename (labels v (n+1))) =
      (rename (labels v n)).comp (erase e n) := by
  ext t
  obtain ⟨⟨j, w⟩, rfl⟩ := finProdFinEquiv.surjective t
  cases j using Fin.cases <;>
    simp only [AlgHom.comp_apply, rename_X, labels, Equiv.symm_apply_apply,
      erase, aeval_X, Fin.cases_zero, Fin.cases_succ, map_zero]

end Blocks

/-! ### Polynomial coordinates on the actual terms -/

local notation "W[" e "," n "]" => (Functor.obj Fₛ (ModuleCat.of S P[(n+1)*e]))
local notation "B₀" => (Functor.obj Fₛ (ModuleCat.of S S))

section Coordinates

private def base {D E : Type} [CommRing D] [CommRing E] [Algebra S D] [Algebra S E]
    (f : D →ₐ[S] E) : (Fₛ).obj (ModuleCat.of S D) ⟶ (Fₛ).obj (ModuleCat.of S E) :=
  (Fₛ).map (ModuleCat.ofHom f.toLinearMap)

private theorem base_comp {D E T : Type} [CommRing D] [CommRing E] [CommRing T]
    [Algebra S D] [Algebra S E] [Algebra S T] (f : D →ₐ[S] E) (g : E →ₐ[S] T) :
    base f ≫ base g = base (g.comp f) := by
  rw [base, base, ← Functor.map_comp]
  rfl

private theorem base_id (D : Type) [CommRing D] [Algebra S D] :
    base (AlgHom.id S D) = 𝟙 _ :=
  (Fₛ).map_id (ModuleCat.of S D)

private theorem constants_comp (e : ℕ) {D : Type} [CommRing D] [Algebra S D]
    (f : P[(0+1)*e] →ₐ[S] D) : f.comp (constants e) = Algebra.ofId S D :=
  AlgHom.ext fun s => f.commutes s

private structure Coordinates (e : ℕ) (X : CosimplicialObject (ModuleCat.{0} K)) where
  iso : ∀ n, W[e,n] ≅ X.obj ⦋n⦌
  coface : ∀ n (i : Fin (n+2)), (iso n).hom ≫ X.δ i = base (face e i) ≫ (iso (n+1)).hom

namespace Coordinates

variable {e k : ℕ} {X Y : CosimplicialObject (ModuleCat.{0} K)} (u : Coordinates e X)

private def contraction : Contraction X B₀ where
  incl := base (constants e) ≫ (u.iso 0).hom
  eval := (u.iso 0).inv ≫ base (point e)
  drop n := (u.iso (n+1)).inv ≫ base (erase e n) ≫ (u.iso n).hom
  split := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, base_comp, constants_comp]
    exact base_id S
  closed := by
    rw [Category.assoc, Category.assoc, u.coface, u.coface,
      ← Category.assoc, ← Category.assoc, base_comp, base_comp, constants_comp, constants_comp]
  first n := by
    apply (cancel_epi (u.iso n).hom).mp
    rw [← Category.assoc, u.coface, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, base_comp, erase_first, base_id, Category.id_comp, Category.comp_id]
  last := by
    apply (cancel_epi (u.iso 0).hom).mp
    rw [← Category.assoc, u.coface, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, base_comp, erase_last, ← base_comp, ← Category.assoc,
      Iso.hom_inv_id_assoc, Category.assoc]
  rest n i := by
    apply (cancel_epi (u.iso (n+1)).hom).mp
    rw [← Category.assoc, u.coface, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, base_comp, erase_rest, ← base_comp, ← Category.assoc,
      Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, u.coface]

private theorem compatible (w : Coordinates k Y) (f : X ⟶ Y) (v : Fin e → Fin k)
    (hf : ∀ n, (u.iso n).hom ≫ f.app ⦋n⦌ =
      base (MvPolynomial.rename (labels v n) (R := S)) ≫ (w.iso n).hom) :
    u.contraction.incl ≫ f.app ⦋0⦌ = w.contraction.incl ∧
    f.app ⦋0⦌ ≫ w.contraction.eval = u.contraction.eval ∧
    ∀ n, f.app ⦋n+1⦌ ≫ w.contraction.drop n = u.contraction.drop n ≫ f.app ⦋n⦌ := by
  dsimp only [contraction]
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [Category.assoc, hf, ← Category.assoc, base_comp, constants_comp]
    rfl
  · apply (cancel_epi (u.iso 0).hom).mp
    rw [← Category.assoc, hf, Category.assoc, Iso.hom_inv_id_assoc, base_comp,
      point_labels, Iso.hom_inv_id_assoc]
  · apply (cancel_epi (u.iso (n+1)).hom).mp
    rw [← Category.assoc, hf, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      base_comp, erase_labels, ← base_comp, ← Category.assoc, Iso.hom_inv_id_assoc,
      Category.assoc, Category.assoc, hf]

end Coordinates
end Coordinates

private def specialize :
    (SimplexCategory ⥤ CommAlgCat.{0} Habiro) ⥤ CosimplicialObject (ModuleCat.{0} K) :=
  (Functor.whiskeringRight SimplexCategory _ _).obj ((U₀) ⋙ Fₕ)

section Finite

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

private def finiteCoordinates (U : ToricPresentation e R)
    (hc : ∀ n, Function.Bijective (coefficient (U.blocks n))) :
    Coordinates e (specialize.obj (cech habiroData U)) where
  iso n := @asIso _ _ _ _ (arrow (U.blocks n)) (arrow_iso (U.blocks n) (hc n))
  coface _ i :=
    arrow_natural (blockPresentationMap U (SimplexCategory.δ i).toOrderHom) _
      (blockPresentationMap_toRingHom U _)

private theorem finite_naturality (U : ToricPresentation e R) (V : ToricPresentation k R')
    (hu : ∀ n, Function.Bijective (coefficient (U.blocks n)))
    (hv : ∀ n, Function.Bijective (coefficient (V.blocks n)))
    (φ : R →ₐ[S] R') (v : Fin e → Fin k)
    (h : ∀ i, φ (U.ε (MvPolynomial.X i)) = V.ε (MvPolynomial.X (v i))) (n : ℕ) :
    ((finiteCoordinates U hu).iso n).hom ≫
        (specialize.map (substitution habiroData U V φ v h)).app ⦋n⦌ =
      base (MvPolynomial.rename (labels v n) (R := S)) ≫ ((finiteCoordinates V hv).iso n).hom := by
  obtain ⟨g, hgJ, hg, hsub⟩ := substitution_app habiroData U V φ v h ⦋n⦌
  change arrow (U.blocks n) ≫ (Fₕ).map
    ((U₀).map ((substitution habiroData U V φ v h).app ⦋n⦌)) = _
  rw [hsub]
  exact arrow_natural g (labels v n) hg

end Finite

private def baseIso : B₀ ≅ ModuleCat.of K K :=
  letI := (evalZeta 6).toAlgebra
  (TensorProduct.AlgebraTensorModule.rid S K K).toModuleIso

private def cochainEquivalence (D : SimplexCategory ⥤ CommAlgCat.{0} Habiro)
    (t : Contraction (specialize.obj D) B₀) :
    HomotopyEquiv (((Fₕ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).obj (D ⋙ U₀)))
      ((CochainComplex.single₀ (ModuleCat.{0} K)).obj (ModuleCat.of K K)) :=
  (HomotopyEquiv.ofIso
    ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (Fₕ)).app (D ⋙ U₀))).trans
    (t.equivalence.trans (HomotopyEquiv.ofIso ((CochainComplex.single₀ _).mapIso baseIso)))

/-- Paper: Complete Remark I.3.1.3.3, p. 78. For a fixed presentation, the
ordinary specialized alternating complex of the actual Čech nerve retracts
onto constants by setting the first block of variables to zero. -/
public def finiteEquivalence {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (hc : ∀ n, Function.Bijective (coefficient (U.blocks n))) :
    HomotopyEquiv (((Fₕ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).obj (cech habiroData U ⋙ U₀)))
      ((CochainComplex.single₀ (ModuleCat.{0} K)).obj (ModuleCat.of K K)) :=
  cochainEquivalence _ (finiteCoordinates U hc).contraction

/-! ### Descent of the contraction along the generating sets -/

section Descent

variable {J C : Type*} [Category* J] [Category* C] {B : C} {F : J ⥤ CosimplicialObject C}
    (c : Cocone F)

local notation "ev[" n "]" => (Functor.obj (evaluation SimplexCategory C) ⦋n⦌)

private theorem leg_comp {i j : J} (f : i ⟶ j) (n : ℕ) :
    (F.map f).app ⦋n⦌ ≫ (c.ι.app j).app ⦋n⦌ = (c.ι.app i).app ⦋n⦌ :=
  NatTrans.congr_app (c.w f) _

private theorem leg_face (j : J) {n : ℕ} (i : Fin (n+2)) :
    (F.obj j).δ i ≫ (c.ι.app j).app ⦋n+1⦌ = (c.ι.app j).app ⦋n⦌ ≫ c.pt.δ i :=
  CosimplicialObject.δ_naturality (c.ι.app j) i

private theorem descend {n : ℕ} (hc : IsColimit (ev[n].mapCocone c)) {Y : C}
    (a : ∀ i, (F.obj i).obj ⦋n⦌ ⟶ Y)
    (ha : ∀ i j (f : i ⟶ j), (F.map f).app ⦋n⦌ ≫ a j = a i) :
    ∃ b : c.pt.obj ⦋n⦌ ⟶ Y, ∀ i, (c.ι.app i).app ⦋n⦌ ≫ b = a i := by
  let d : Cocone (F ⋙ ev[n]) :=
    { pt := Y
      ι :=
        { app := a
          naturality := fun i j f => (ha i j f).trans (Category.comp_id _).symm } }
  exact ⟨hc.desc d, hc.fac d⟩

private theorem leg_ext {n : ℕ} (hc : IsColimit (ev[n].mapCocone c)) {Y : C}
    {a b : c.pt.obj ⦋n⦌ ⟶ Y}
    (h : ∀ i, (c.ι.app i).app ⦋n⦌ ≫ a = (c.ι.app i).app ⦋n⦌ ≫ b) : a = b :=
  hc.hom_ext h

variable [IsFiltered J]

private theorem incl_independent (t : ∀ j, Contraction (F.obj j) B)
    (hi : ∀ i j (f : i ⟶ j), (t i).incl ≫ (F.map f).app ⦋0⦌ = (t j).incl)
    (i j : J) :
    (t i).incl ≫ (c.ι.app i).app ⦋0⦌ = (t j).incl ≫ (c.ι.app j).app ⦋0⦌ := by
  rw [← leg_comp c (IsFiltered.leftToMax i j) 0, ← leg_comp c (IsFiltered.rightToMax i j) 0,
    ← Category.assoc, ← Category.assoc, hi, hi]

/-- Descend the evaluation and homotopy degreewise. Filteredness makes the
map of constants independent of the stage used to define it. -/
private def glue (t : ∀ j, Contraction (F.obj j) B)
    (hc : ∀ n, IsColimit (ev[n].mapCocone c))
    (ht : ∀ i j (f : i ⟶ j),
      (t i).incl ≫ (F.map f).app ⦋0⦌ = (t j).incl ∧
      (F.map f).app ⦋0⦌ ≫ (t j).eval = (t i).eval ∧
      ∀ n, (F.map f).app ⦋n+1⦌ ≫ (t j).drop n = (t i).drop n ≫ (F.map f).app ⦋n⦌) :
    Contraction c.pt B := by
  let i₀ : J := Classical.choice IsFiltered.nonempty
  let incl : B ⟶ c.pt.obj ⦋0⦌ := (t i₀).incl ≫ (c.ι.app i₀).app ⦋0⦌
  have hi (i : J) : (t i).incl ≫ (c.ι.app i).app ⦋0⦌ = incl :=
    incl_independent c t (fun i j f => (ht i j f).1) i i₀
  have he := descend c (hc 0) (fun i => (t i).eval) (fun i j f => (ht i j f).2.1)
  have hd (n : ℕ) := descend c (hc (n+1)) (Y := c.pt.obj ⦋n⦌)
    (fun i => (t i).drop n ≫ (c.ι.app i).app ⦋n⦌) (fun i j f => by
      rw [← Category.assoc, (ht i j f).2.2, Category.assoc, leg_comp])
  refine ⟨incl, he.choose, fun n => (hd n).choose, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hi i₀, Category.assoc, he.choose_spec, (t i₀).split]
  · rw [← hi i₀, Category.assoc, Category.assoc, ← leg_face,
      ← leg_face, ← Category.assoc, ← Category.assoc, (t i₀).closed]
  · intro n
    apply leg_ext c (hc n)
    intro i
    rw [← Category.assoc, ← leg_face, Category.assoc,
      (hd n).choose_spec, ← Category.assoc, (t i).first, Category.id_comp]
    exact (Category.comp_id _).symm
  · apply leg_ext c (hc 0)
    intro i
    rw [← Category.assoc, ← leg_face, Category.assoc,
      (hd 0).choose_spec, ← Category.assoc, (t i).last, Category.assoc, hi,
      ← Category.assoc _ he.choose, he.choose_spec]
  · intro n j
    apply leg_ext c (hc (n+1))
    intro i
    rw [← Category.assoc, ← leg_face, Category.assoc,
      (hd (n+1)).choose_spec, ← Category.assoc, (t i).rest, Category.assoc,
      leg_face, ← Category.assoc _ (hd n).choose, (hd n).choose_spec,
      Category.assoc]

end Descent

/-- The forgetful functor on algebras preserves filtered colimits, and the
extension of scalars preserves colimits as a left adjoint. -/
private def specializedColimit (A : SmoothZ) (n : ℕ) :
    IsColimit (((evaluation SimplexCategory (ModuleCat.{0} K)).obj ⦋n⦌).mapCocone
      (specialize.mapCocone (colimit.cocone (stages habiroData A)))) := by
  let := generatingSets_filtered A
  let F := stages habiroData A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌
  have h : IsColimit ((U₀).mapCocone (ev.mapCocone (colimit.cocone F))) := by
    apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit F))
  exact isColimitOfPreserves (Fₕ) h

private def commonContraction (A : SmoothZ)
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      Function.Bijective (coefficient U)) :
    Contraction (specialize.obj (common habiroData A)) B₀ := by
  let := generatingSets_filtered A
  let u := fun V : generatingSets A.obj =>
    finiteCoordinates (stage A V) (fun n => hc ((stage A V).blocks n))
  refine glue (specialize.mapCocone (colimit.cocone (stages habiroData A)))
    (fun V => (u V).contraction) (specializedColimit A) ?_
  intro V W i
  let hw : ∀ x ∈ V.val, x ∈ W.val := fun _ hx => leOfHom i hx
  exact (u V).compatible (u W) (specialize.map (stageMap habiroData (𝟙 A) V W hw))
    (labelMap (𝟙 A) V W hw)
    (finite_naturality _ _ _ _ _ _ (stage_eval_labelMap (𝟙 A) V W hw))

/-- Paper: Complete Remark I.3.1.3.3, p. 78. For every smooth algebra the
ordinary sixth-root specialization of the original total complex is homotopy
equivalent to the field in degree zero. The homotopy descends from evaluation
on the first polynomial block over all finite generating sets. -/
public def equivalence (A : SmoothZ)
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      Function.Bijective (coefficient U)) :
    HomotopyEquiv (((Fₕ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (totalComplex habiroData A))
      ((CochainComplex.single₀ (ModuleCat.{0} K)).obj (ModuleCat.of K K)) :=
  cochainEquivalence _ (commonContraction A hc)

attribute [local instance] HasDerivedCategory.standard

open HomologicalComplex
local notation "upN" => ComplexShape.embeddingUpNat

/-- Paper: Complete Remark I.3.1.3.3, p. 78. The ordinary specialization of
the integer-indexed original nerve represents the field placed in degree zero.
This applies to any smooth algebra over the integers. -/
public theorem total_iso (A : SmoothZ)
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      Function.Bijective (coefficient U)) :
    Nonempty (DerivedCategory.Q.obj (((Fₕ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((totalComplex habiroData A).extend upN)) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)) := by
  let E := equivalence A hc
  have := (quasiIso_extendMap_iff E.hom upN).mpr E.quasiIso_hom
  exact ⟨DerivedCategory.Q.mapIso
      (mapHomologicalComplexExtendIso (Fₕ) (totalComplex habiroData A) upN).symm ≪≫
    asIso (DerivedCategory.Q.map (extendMap E.hom upN)) ≪≫
    DerivedCategory.Q.mapIso (extendSingleIso upN (ModuleCat.of K K) 0 0 rfl)⟩

/-- Paper: Complete Remark I.3.1.3.3, p. 78. For the torus of ADII Theorem
10.2.1 the original total complex specializes termwise to a complex
quasi-isomorphic over the sixth cyclotomic field to the field in degree zero. -/
public theorem torus_iso
    (hc : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      Function.Bijective (coefficient U)) :
    Nonempty (DerivedCategory.Q.obj (((Fₕ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((totalComplex habiroData torus).extend upN)) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)) :=
  total_iso torus hc

end Masullo.ADII.Hab.SixthNerve
