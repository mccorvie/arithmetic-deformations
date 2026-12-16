module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Reduction

import Masullo.PartI.Chapter3.Relative.FramedComplex.RationalFrame.Transition

/-! The first Taylor comparison on the original special nerve.
ADII 9.3.1 and Complete I.3.5.5.1, p. 108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

section
variable {P Q C : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup C]

private theorem descend (p : P →+ Q) (f : P →+ C) (hp : Function.Surjective p)
    (h : ∀ x, p x = 0 → f x = 0) :
    ∃ g : Q →+ C, ∀ x, g (p x) = f x := by
  have hp' := hp
  choose s hs using hp'
  have he (x) : f (s (p x)) = f x :=
    sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by rw [map_sub, hs, sub_self]))
  refine ⟨{ toFun := fun y => f (s y)
            map_zero' := h _ (hs 0)
            map_add' := ?_ }, he⟩
  intro x y
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  rw [← map_add, he, he, he, map_add]

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

open RelFrame.Precision (gen gen_induction)
local notation "B[" i "]" => ((A) ⧸ (Ideal.span {hA} ^ i)) ⊗[ℤ] ℚ
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

open AlgebraicTopology
local notation "SN" => Functor.obj (specialModules F) E
local notation "SX[" i "]" => Functor.obj (SN) ⦋i⦌
local notation "DX[" i "]" => HomologicalComplex.X (W) i
local notation "alts" => alternatingCofaceMapComplex (ModuleCat R)
local notation "raw" => Functor.obj (alts) (SN)
local notation "fo[" i "]" => forms F E (f[1]) (rational R 1) (parameter_nilpotent R 1) i

variable (R) in
theorem first_parameter : (f[1]) hA = 0 := by
  have he : (f[1]) (hA ^ 1) = 0 := nil_pow hA 1
  exact (congrArg (f[1]) (pow_one hA).symm).trans he

variable (R) in
theorem first_factors : (g[1]).comp (constAug R) = f[1] :=
  RelFrame.Precision.factors_constAug _ (first_parameter R)

private theorem spec_surj (n : ℕ) (x : ↥(SX[n])) :
    ∃ y : ((expandedNerve F).obj E).obj ⦋n⦌, specializeAt F E ⦋n⦌ y = x :=
  specializeAt_surjective F E ⦋n⦌ x

section
variable (E)

private theorem exists_ordered (n : ℕ) :
    ∃ u : ↥(SX[n]) →+ ↥(M[g[1],DX[n]]), ∀ x, u (specializeAt F E ⦋n⦌ x) = fo[n] x := by
  refine descend (specializeAt F E ⦋n⦌).toAddMonoidHom (fo[n])
    (specializeAt_surjective F E ⦋n⦌) ?_
  intro x hx
  obtain ⟨y, rfl⟩ := (specializeAt_eq_zero F E ⦋n⦌ x).mp hx
  let z : ((expandedNerve F).obj E).obj ⦋n⦌ := y
  change fo[n] (scalars F E ⦋n⦌ hA * z) = 0
  rw [forms_smul, first_parameter, zero_smul]

/-- Ordered evaluation on the special coefficients before normalizing.
It factors the first Taylor evaluation through the actual quotient by h. -/
def ordered (n : ℕ) : ↥(SX[n]) →+ ↥(M[g[1],DX[n]]) :=
  (exists_ordered F E n).choose

theorem ordered_specialize (n : ℕ) (x : ((expandedNerve F).obj E).obj ⦋n⦌) :
    ordered F E n (specializeAt F E ⦋n⦌ x) = fo[n] x :=
  (exists_ordered F E n).choose_spec x

theorem ordered_smul (n : ℕ) (r : R) (x : ↥(SX[n])) :
    ordered F E n (r • x) = (g[1]) r • ordered F E n x := by
  obtain ⟨y, rfl⟩ := spec_surj F n x
  have he : r • specializeAt F E ⦋n⦌ y =
      specializeAt F E ⦋n⦌ (scalars F E ⦋n⦌ (constIncl R r) * y) := by
    erw [map_mul, specializeAt_scalars, constAug_constIncl]
    rfl
  erw [he, ordered_specialize, ordered_specialize, forms_smul]
  rfl

/-- On a word in the original labels the answer is its ordered wedge. -/
theorem ordered_word {n : ℕ} (x : Fin (n+1) → E.obj) :
    ordered F E n (specializeAt F E ⦋n⦌ (∏ i, label F E n i (x i))) =
      gen (g[1]) DX[n] (wedge E x) := by
  have hw : (∏ i, label F E n i (x i)) = word F E 1 (fun i => [x i]) := by
    simp only [word, slot, List.map_singleton, List.prod_singleton, map_one, one_mul]
  erw [hw, ordered_specialize, forms_word, map_one, one_smul]
  simp only [List.prod_singleton]

private theorem ordered_face (n : ℕ) (i : Fin (n+2))
    (x : ((expandedNerve F).obj E).obj ⦋n⦌) :
    ordered F E (n+1) ((SN).δ i (specializeAt F E ⦋n⦌ x)) =
      fo[n+1] (((expandedNerve F).obj E).map (SimplexCategory.δ i) x) :=
  (congrArg (ordered F E (n+1)) (ConcreteCategory.congr_hom
    (residue.naturality ((RelativeNerve.nerve F E).map (SimplexCategory.δ i))).symm x)).trans
      (ordered_specialize F E (n+1) _)

private theorem alt_apply (X : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) (z : X.obj ⦋n⦌) :
    ((alts).obj X).d n (n+1) z =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • X.δ i z := by
  have hd : ((alts).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  rw [hd]
  change (AlternatingCofaceMapComplex.objD X n).hom z = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

theorem ordered_d (n : ℕ) (x : ↥(SX[n])) :
    ordered F E (n+1) ((raw).d n (n+1) x) =
      (ModuleCat.extendScalars (g[1])).map ((W).d n (n+1)) (ordered F E n x) := by
  obtain ⟨y, rfl⟩ := spec_surj F n x
  have hd : ordered F E (n+1) ((raw).d n (n+1) (specializeAt F E ⦋n⦌ y)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        fo[n+1] (((expandedNerve F).obj E).map (SimplexCategory.δ i) y) := by
    erw [alt_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (map_zsmul _ _ _).trans (congrArg ((-1 : ℤ)^i.val • ·) (ordered_face F E n i y))
  erw [hd, ordered_specialize, Fin.sum_univ_succ]
  simp only [forms_later, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_smul, forms_first]

end

theorem ordered_natural (u : E ⟶ E') (n : ℕ) (x : ↥(SX[n])) :
    ordered F E' n (((specialModules F).map u).app ⦋n⦌ x) =
      (ModuleCat.extendScalars (g[1])).map (((relDeRham R).map u).f n) (ordered F E n x) := by
  obtain ⟨y, rfl⟩ := spec_surj F n x
  have he : ((specialModules F).map u).app ⦋n⦌ (specializeAt F E ⦋n⦌ y) =
      specializeAt F E' ⦋n⦌ (((expandedNerve F).map u).app ⦋n⦌ y) :=
    ConcreteCategory.congr_hom (residue.naturality ((nerveMap F u).app ⦋n⦌)).symm y
  erw [he, ordered_specialize, ordered_specialize, forms_natural]

end Masullo.ADII.Scholze.RelativeTotal.Precision
