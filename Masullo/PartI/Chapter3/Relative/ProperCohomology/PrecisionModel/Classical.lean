module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.PDForms
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Stages

/-! Finite evaluation on the ordinary PD diagram of the relative nerve.
Complete I.3.5.4.1 and I.3.5.5.1, pp. 106–108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory}

local notation "W" => Functor.obj (relDeRham R) E

open RelFrame.Precision (gen)
local notation "f[" i "]" => ratPrecMap R i
local notation "g[" i "]" => RingHom.comp (f[i]) (constIncl R)
local notation "M[" a "," N "]" => Functor.obj (ModuleCat.extendScalars a) N

local notation "DX[" i "]" => HomologicalComplex.X (W) i
local notation "fo[" i "]" => forms F E (f[1]) (rational R 1) (parameter_nilpotent R 1) i

local notation "U(" V "," a ")" => Functor.obj (stage F V) a
local notation "J(" D ")" => Ideal.span {algebraMap Habiro (CommAlgCat.carrier D) H}

open Crystalline DividedPowers Affine.ClassicalCech MvPolynomial
variable (V : generators F E)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "T[" n "]" => MvPolynomial (Fin (n+1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" n "]" => RelativeNerve.ordinary F V ⦋n⦌
local notation "D[" n "]" => DividedPowerEnvelope.object (O[n])

variable (n : ℕ)
local notation "Uₙ" => toric F V ⦋n⦌

/-- An additive test factors through an actual factorial residue. -/
@[expose] def FinitePD (D : DividedPowerRing.{0}) {M : Type} [AddCommGroup M]
    (u : complete D →+ M) : Prop :=
  ∃ k, ∀ x : complete D, x.val k = 0 → u x = 0

section
variable {M : Type} [AddCommGroup M]

private theorem special_of (y : (Uₙ).toAmbient.Bf (Uₙ).J) :
    stageSpecialize F V ⦋n⦌ ((Uₙ).toHabiroEnvelope y) =
      (pdSystem (D[n]).dividedPowers).of ((ordinaryIso F V ⦋n⦌).hom ((Uₙ).fractional.rho y)) := by
  apply Subtype.ext
  exact funext fun k => stageSpecialize_residue F V ⦋n⦌ _ k y rfl

/-- The integral filtration calculation identifies the two notions of
finite evaluation, including on non-polynomial residues. -/
theorem finitePD_iff (u : complete (D[n]) →+ M) :
    FinitePD (D[n]) u ↔
      StageBound (Uₙ) (fun z => u (stageSpecialize F V ⦋n⦌ z)) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x y he => sub_eq_zero.mp ?_⟩
    change u (stageSpecialize F V ⦋n⦌ x) - u (stageSpecialize F V ⦋n⦌ y) = 0
    rw [← map_sub]
    apply hk
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hx := stageSpecialize_residue F V ⦋n⦌ x k b hb.symm
    have hy := stageSpecialize_residue F V ⦋n⦌ y k b (he.symm.trans hb.symm)
    exact sub_eq_zero.mpr (hx.trans hy.symm)
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := stageSpecialize_surjective F V ⦋n⦌ x
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (z.val k)
    let i := ordinaryIso F V ⦋n⦌
    let G := (Uₙ).fractional
    have hm : i.hom (G.rho b) ∈ (pdSystem (D[n]).dividedPowers).level k :=
      Ideal.Quotient.eq_zero_iff_mem.mp
        ((stageSpecialize_residue F V ⦋n⦌ z k b hb.symm).symm.trans hx)
    have hg : G.rho b ∈ (pdSystem (R := (Uₙ).C) (Uₙ).specialEnvelope.object.dividedPowers).level k := by
      have he : i.inv (i.hom (G.rho b)) = G.rho b :=
        ConcreteCategory.congr_hom i.hom_inv_id (G.rho b)
      exact he ▸ (show i.inv (i.hom (G.rho b)) ∈
        (pdSystem (Uₙ).specialEnvelope.object.dividedPowers).level k from
          pd_le i.inv.isDPMorphism k hm)
    obtain ⟨a, ha, hab⟩ := (Set.ext_iff.mp (G.rho_image_H k) (G.rho b)).mpr hg
    have he : stageSpecialize F V ⦋n⦌ ((Uₙ).toHabiroEnvelope b) =
        stageSpecialize F V ⦋n⦌ ((Uₙ).toHabiroEnvelope a) := by
      rw [special_of, special_of]
      exact congrArg (fun t => (pdSystem (D[n]).dividedPowers).of (i.hom t)) hab.symm
    refine (hk z ((Uₙ).toHabiroEnvelope b) hb.symm).trans ((congrArg u he).trans ?_)
    exact (hk ((Uₙ).toHabiroEnvelope a) 0 (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans
      ((congrArg u (map_zero _)).trans (map_zero _))

end

/-- Ordered evaluation in the canonical ordinary PD presentation over A₀. -/
@[expose] def classicalForm : complete (D[n]) →+ ↥(M[g[1],DX[n]]) :=
  (stageForm F V n).comp (RelativeNerve.stagePD F V ⦋n⦌).symm.toAddEquiv.toAddMonoidHom

theorem classicalForm_apply (x : (stageComplex F V).X n) :
    classicalForm F V n (RelativeNerve.stagePD F V ⦋n⦌ x) = stageForm F V n x :=
  congrArg (stageForm F V n) ((RelativeNerve.stagePD F V ⦋n⦌).symm_apply_apply x)

/-- This calculation uses one factorial level of the ordinary PD envelope. -/
theorem classicalForm_finite : FinitePD (D[n]) (classicalForm F V n) := by
  apply (finitePD_iff F V n _).mpr
  have he (x : (Uₙ).habiroEnvelope) :
      classicalForm F V n (stageSpecialize F V ⦋n⦌ x) =
        fo[n] (insertStage F V ⦋n⦌ x) :=
    (classicalForm_apply F V n (Ideal.Quotient.mk (J(U(V,⦋n⦌))) x)).trans (stageForm_mk F V n x)
  simp only [he]
  exact (forms_bounded F E (f[1]) (rational R 1) (parameter_nilpotent R 1) n).2 V

section

/-- The coefficient test can be taken on an ordinary finite factorial
quotient. Its image on any completed class is computed on representatives. -/
theorem finitePD_factors {M : Type} [AddCommGroup M] (D : DividedPowerRing.{0})
    (u : complete D →+ M) (hu : FinitePD D u) :
    ∃ k, ∃ v : D ⧸ (pdSystem D.dividedPowers).level k →+ M,
      ∀ x : complete D, u x = v (x.val k) := by
  obtain ⟨k, hk⟩ := hu
  let P := pdSystem D.dividedPowers
  let g := u.comp P.of.toAddMonoidHom
  let v : D ⧸ P.level k →+ M := QuotientAddGroup.lift (P.level k).toAddSubgroup g
    (fun a ha => hk (P.of a) (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  refine ⟨k, v, fun x => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val k)
  rw [← ha]
  change u x = u (P.of a)
  erw [← sub_eq_zero, ← map_sub]
  exact hk _ (sub_eq_zero.mpr ha.symm)

end

/-- The ordinary finite PD test is unique given its values on ordinary
polynomial coefficients. No boundedness in a lifted ring is required. -/
theorem classical_ext {M : Type} [AddCommGroup M] [Module ℚ M]
    (u v : complete (D[n]) →+ M) (hu : FinitePD (D[n]) u) (hv : FinitePD (D[n]) v)
    (he : ∀ p : T[n], u (pdCoefficient F V ⦋n⦌ p) = v (pdCoefficient F V ⦋n⦌ p)) :
    u = v := by
  let r := stageSpecialize F V ⦋n⦌
  have hr : r (t((Uₙ).habiroEnvelope)) = 0 := by
    apply RingHom.mem_ker.mp
    dsimp only [r]
    rw [stageSpecialize_ker]
    exact Ideal.mem_span_singleton_self _
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, rfl⟩ := stageSpecialize_surjective F V ⦋n⦌ z
  refine stage_ext (Uₙ) (u.comp r.toAddMonoidHom) (v.comp r.toAddMonoidHom)
    ((finitePD_iff F V n u).mp hu) ((finitePD_iff F V n v).mp hv)
    ⟨1, fun y => ?_⟩ ⟨1, fun y => ?_⟩ (fun p => ?_) x
  · change u (r (_^1 * y)) = 0
    rw [pow_one, map_mul, hr, zero_mul, map_zero]
  · change v (r (_^1 * y)) = 0
    rw [pow_one, map_mul, hr, zero_mul, map_zero]
  · have hp := stageSpecialize_polynomial F V ⦋n⦌ p
    exact (congrArg u hp).trans ((he _).trans (congrArg v hp.symm))

/-- Compatibility in ordinary coordinates with the actual morphism of
PD envelopes induced by a substitution. -/
theorem classicalForm_substitution (f : E ⟶ E') (W' : generators F E')
    (h : ∀ x ∈ V.val, f.hom.hom x ∈ W'.val) (z : complete (D[n])) :
    classicalForm F W' n (completeMap (ordinaryMap F f V W' h (𝟙 ⦋n⦌)) z) =
      (ModuleCat.extendScalars (g[1])).map (((relDeRham R).map f).f n) (classicalForm F V n z) := by
  obtain ⟨x, rfl⟩ := stageSpecialize_surjective F V ⦋n⦌ z
  let y : (stageComplex F V).X n := Ideal.Quotient.mk (J(U(V,⦋n⦌))) x
  have he := stageSpecialize_natural F f V W' h (𝟙 ⦋n⦌) x
  exact (congrArg (classicalForm F W' n) he).trans
    ((classicalForm_apply F W' n (habiroFibre.map ((stageMap F f V W' h).app ⦋n⦌) y)).trans
      ((stageForm_substitution F V n f W' h y).trans
        (congrArg ((ModuleCat.extendScalars (g[1])).map (((relDeRham R).map f).f n))
          (classicalForm_apply F V n y).symm)))


/-- Ordered evaluation on the canonical variables of the ordinary
relative PD polynomial presentation, with one variable per vertex. -/
theorem classicalForm_word (x : Fin (n+1) → V.val) :
    classicalForm F V n (pdCoefficient F V ⦋n⦌ (∏ i, X (i, x i))) =
      gen (g[1]) DX[n] (wedge E (fun i => (x i).val)) := by
  let p := ∏ i, Y F V ⦋n⦌ i (x i)
  let z := coefficient F V ⦋n⦌ p
  have he : stageSpecialize F V ⦋n⦌ z = pdCoefficient F V ⦋n⦌ (∏ i, X (i, x i)) := by
    simp only [z, p, map_prod, stageSpecialize_Y]
  rw [← he]
  refine (classicalForm_apply F V n (Ideal.Quotient.mk (J(U(V,⦋n⦌))) z)).trans
    ((stageForm_mk F V n z).trans ((pdForm_poly F V n p).symm.trans (pdForm_word F V n x)))

/-- In the canonical ordinary presentation a polynomial coefficient gives
the same answer as its original toric lift. -/
theorem classicalForm_poly (p : P[d+(n+1)*V.val.card]) :
    classicalForm F V n (pdCoefficient F V ⦋n⦌ (reducePolynomial F V ⦋n⦌ p)) =
      fo[n] (insertStage F V ⦋n⦌ (coefficient F V ⦋n⦌ p)) := by
  let z := coefficient F V ⦋n⦌ p
  rw [← stageSpecialize_polynomial]
  exact (classicalForm_apply F V n (Ideal.Quotient.mk (J(U(V,⦋n⦌))) z)).trans
    (stageForm_mk F V n z)


end Masullo.ADII.Scholze.RelativeTotal.Precision
