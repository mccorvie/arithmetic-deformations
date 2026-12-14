module

public import Masullo.Bridges.Stacks.Envelope
public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.RingTheory.DividedPowers.Extension
public import Masullo.ArithmeticDeformations.IV.Sec5_FreePD_Completion
import Masullo.ArithmeticDeformations.IV.Sec5_FreePD_Imports

/-! ADIV v1, Theorem 5.1.2, pp. 28–29 (`thm:p-comparison`, lines 1572–1626).

Only the equations in the zeroth variables are extended to the free presentation.
We index a positive variable of order `j + 1` by `(i, j)`. The ordinary polynomial
description holds before completion and gives a polynomial description modulo p.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline MvPolynomial

universe u

section UniversalProperty

variable {S : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    {f : S →+* P} {I : Ideal P} {hI : S.ideal.map f ≤ I}
    (D : DividedPowerEnvelope S f I hI)

private theorem freePD_lift (B : DividedPowerRing.{u}) (b : P →+* B)
    (hb : I.map b ≤ B.ideal)
    (ha : S.dividedPowers.IsDPMorphism B.dividedPowers (b.comp f)) :
    ∃ g : D.object →+* B, g.comp D.algebraMap.toRingHom = b ∧
      D.object.dividedPowers.IsDPMorphism B.dividedPowers g := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f hI) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (D.homEquiv B a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((D.homEquiv B a).apply_symm_apply t)
  rw [D.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem freePD_ext (B : DividedPowerRing.{u}) {g h : D.object →+* B}
    (hg : D.object.dividedPowers.IsDPMorphism B.dividedPowers g)
    (hh : D.object.dividedPowers.IsDPMorphism B.dividedPowers h)
    (he : g.comp D.algebraMap.toRingHom = h.comp D.algebraMap.toRingHom) : g = h := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext D B (.mk' hg) (.mk' hh) ?_ he)
  have hs : g.comp D.structureMap.toRingHom = h.comp D.structureMap.toRingHom := by
    rw [← D.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, he]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact RingHom.congr_fun hs x

end UniversalProperty

section PolynomialExtension

variable {S : DividedPowerRing.{u}} {V : Type u}
    {I : Ideal (MvPolynomial V S)} {H : Ideal (MvPolynomial (V × ℕ) S)}
    {hI : S.ideal.map C ≤ I} {hH : S.ideal.map C ≤ H}
    (T : DividedPowerEnvelope S C I hI) (F : DividedPowerEnvelope S C H hH)

local notation "r" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "P" => MvPolynomial (V × ℕ) T.object.carrier
local notation "t" => T.algebraMap.toRingHom
local notation "f" => F.algebraMap.toRingHom
local notation "γ" => T.object.dividedPowers.mapOfFlat P

private theorem freePD_forward (h : I.map (r) = H) :
    ∃ g : F.object →+* P, F.object.dividedPowers.IsDPMorphism (γ) g ∧
      (g.comp (f)).comp (r) = C.comp (t) ∧
      ∀ i j, g (f (X (i, j + 1))) = X (i, j) := by
  let B := DividedPowerRing.of P _ (γ)
  let x : V × ℕ → P := fun (i, j) => Nat.casesOn j (C (t (X i))) (fun n => X (i, n))
  let b := eval₂Hom (C.comp T.structureMap.toRingHom) x
  have hC : b.comp C = C.comp T.structureMap.toRingHom := RingHom.ext (eval₂Hom_C _ _)
  have hr : b.comp (r) = C.comp (t) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
      exact (RingHom.congr_fun hC a).trans
        (congrArg C (RingHom.congr_fun T.algebraMap_comp a).symm)
    · intro i
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X,
        eval₂Hom_X']
      rfl
  have hc : T.object.dividedPowers.IsDPMorphism B.dividedPowers C :=
    DividedPowers.isDPMorphism_mapOfFlat _
  have hb : H.map b ≤ B.ideal := by
    rw [← h, Ideal.map_map, hr, ← Ideal.map_map]
    exact (Ideal.map_mono T.algebraMap.ideal_comp).trans hc.ideal_comp
  have ha : S.dividedPowers.IsDPMorphism B.dividedPowers (b.comp C) := by
    rw [hC]
    exact hc.comp _ T.structureMap.isDPMorphism
  obtain ⟨g, hg, hd⟩ := freePD_lift F B b hb ha
  refine ⟨g, hd, by rw [hg, hr], fun i j => ?_⟩
  exact (RingHom.congr_fun hg _).trans (eval₂Hom_X' _ _ _)

private theorem freePD_polynomial (h : I.map (r) = H) :
    ∃ e : F.object.carrier ≃+* P,
      F.object.dividedPowers.IsDPMorphism (γ) e.toRingHom ∧
      (γ).IsDPMorphism F.object.dividedPowers e.symm.toRingHom ∧
      (e.toRingHom.comp (f)).comp (r) = C.comp (t) ∧
      ∀ i j, e (f (X (i, j + 1))) = X (i, j) := by
  obtain ⟨g, hgd, hg, hx⟩ := freePD_forward T F h
  have hr : (r).comp C = C := RingHom.ext (rename_C _)
  let s := (envelopeIdealMap T F (r) h.le hr).val
  have hs : s.toRingHom.comp (t) = (f).comp (r) :=
    RingHom.ext (envelopeIdealMap_algebraMap T F (r) h.le hr)
  let b : P →+* F.object := eval₂Hom s.toRingHom fun ij => f (X (ij.1, ij.2 + 1))
  have hb : b.comp C = s.toRingHom := RingHom.ext (eval₂Hom_C _ _)
  have hbd : (γ).IsDPMorphism F.object.dividedPowers b :=
    (DividedPowers.isDPMorphism_mapOfFlat_iff _ _ b).2 (hb.symm ▸ s.isDPMorphism)
  have hgs : g.comp s.toRingHom = C := by
    let B := DividedPowerRing.of P _ (γ)
    refine freePD_ext T B (hgd.comp _ s.isDPMorphism)
      (DividedPowers.isDPMorphism_mapOfFlat _) ?_
    rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, hg]
  have hgb : g.comp b = RingHom.id P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (congrArg g (RingHom.congr_fun hb a)).trans (RingHom.congr_fun hgs a)
    · rintro ⟨i, j⟩
      exact (congrArg g (eval₂Hom_X' _ _ _)).trans (hx i j)
  have hbg : b.comp g = RingHom.id F.object := by
    refine freePD_ext F F.object (hbd.comp _ hgd)
      (DividedPowers.DPMorphism.id _).isDPMorphism ?_
    have he : ((b.comp g).comp (f)).comp (r) = (f).comp (r) := by
      rw [RingHom.comp_assoc] at hg
      rw [RingHom.comp_assoc, RingHom.comp_assoc, hg,
        ← RingHom.comp_assoc, hb, hs]
    rw [RingHom.id_comp]
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
        using RingHom.congr_fun he (C a)
    · rintro ⟨i, _ | j⟩
      · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
          using RingHom.congr_fun he (X i)
      · rw [RingHom.comp_apply, RingHom.comp_apply, hx, eval₂Hom_X']
  exact ⟨RingEquiv.ofRingHom g b hgb hbg, hgd, hbd, hg, hx⟩

end PolynomialExtension

section Ambient

variable (S : DividedPowerRing.{u}) {V : Type u} (J : Ideal (MvPolynomial V S))

local notation "r" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "t" => AlgHom.toRingHom (rename (R := S.carrier) (id : V → V))
local notation "tor" => ambientEnvelope S C (J.map (t))
local notation "free" => ambientEnvelope S C (J.map (r))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation "P" => MvPolynomial (V × ℕ) Dt
local notation "γ" => DividedPowers.mapOfFlat (DividedPowerRing.dividedPowers
  (DividedPowerEnvelope.object tor)) P

section

private theorem freePD_ideal :
    (J.map (t) ⊔ S.ideal.map C).map (r) = J.map (r) ⊔ S.ideal.map C := by
  have ht : (t) = RingHom.id _ := MvPolynomial.ringHom_ext (rename_C _) (rename_X _)
  have hr : (r).comp C = C := RingHom.ext (rename_C _)
  rw [ht, Ideal.map_id, Ideal.map_sup, Ideal.map_map, hr]

end

/-- Paper: ADIV v1, Theorem 5.1.2, p. 29. Before completion the free PD envelope is
the polynomial ring over the toric envelope, with variable `(i,j)` for order `j+1`. -/
def freePDEquiv : Df ≃+* P :=
  (freePD_polynomial (tor) (free) (freePD_ideal S J)).choose

/-- Both directions respect the divided powers extended from the coefficient ring. -/
theorem freePDEquiv_isDP :
    (free).object.dividedPowers.IsDPMorphism (γ) (freePDEquiv S J).toRingHom ∧
      (γ).IsDPMorphism (free).object.dividedPowers (freePDEquiv S J).symm.toRingHom := by
  have h := (freePD_polynomial (tor) (free) (freePD_ideal S J)).choose_spec
  exact ⟨h.1, h.2.1⟩

/-- The whole polynomial algebra in the zeroth variables maps into the coefficients. -/
theorem freePDEquiv_rename (a : MvPolynomial V S) :
    freePDEquiv S J ((free).algebraMap.toRingHom ((r) a)) =
      C ((tor).algebraMap.toRingHom a) :=
  RingHom.congr_fun
    (freePD_polynomial (tor) (free) (freePD_ideal S J)).choose_spec.2.2.1 a

/-- The structure map of the free envelope is the constant lift of the toric one. -/
theorem freePDEquiv_structureMap (a : S) :
    freePDEquiv S J ((free).structureMap a) = C ((tor).structureMap a) := by
  have he := freePDEquiv_rename S J (C a)
  have hr : (r) (C a) = C a := rename_C _ _
  rw [hr] at he
  exact (congrArg (freePDEquiv S J) (RingHom.congr_fun (free).algebraMap_comp a).symm).trans
    (he.trans (congrArg C (RingHom.congr_fun (tor).algebraMap_comp a)))

/-- The unraised coordinates are coefficients. -/
theorem freePDEquiv_X_zero (i : V) :
    freePDEquiv S J ((free).algebraMap.toRingHom (X (i, 0))) =
      C ((tor).algebraMap.toRingHom (X i)) := by
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
    using freePDEquiv_rename S J (X i)

/-- Each positive iterate becomes its own ordinary indeterminate. -/
theorem freePDEquiv_X_succ (i : V) (j : ℕ) :
    freePDEquiv S J ((free).algebraMap.toRingHom (X (i, j + 1))) = X (i, j) :=
  (freePD_polynomial (tor) (free) (freePD_ideal S J)).choose_spec.2.2.2 i j

/-- The section of the toric specialization is inclusion of constants. -/
@[expose] def freePDSection : Dt →+* Df :=
  (freePDEquiv S J).symm.toRingHom.comp C

/-- Specialization kills the positive iterates by evaluation at zero. -/
@[expose] def freePDSpecialization : Df →+* Dt :=
  (eval 0).comp (freePDEquiv S J).toRingHom

theorem freePDEquiv_section (x : Dt) :
    freePDEquiv S J (freePDSection S J x) = C x :=
  (freePDEquiv S J).apply_symm_apply _

theorem freePDSection_isDP :
    (tor).object.dividedPowers.IsDPMorphism (free).object.dividedPowers (freePDSection S J) :=
  (freePDEquiv_isDP S J).2.comp _ (DividedPowers.isDPMorphism_mapOfFlat _)

theorem freePDSpecialization_isDP :
    (free).object.dividedPowers.IsDPMorphism (tor).object.dividedPowers
      (freePDSpecialization S J) := by
  have h : (γ).IsDPMorphism (tor).object.dividedPowers (eval 0) := by
    apply (DividedPowers.isDPMorphism_mapOfFlat_iff _ _ _).2
    have he : (eval (0 : V × ℕ → Dt)).comp C = RingHom.id _ := RingHom.ext fun a => eval_C a
    rw [MvPolynomial.algebraMap_eq, he]
    exact (DividedPowers.DPMorphism.id _).isDPMorphism
  exact h.comp _ (freePDEquiv_isDP S J).1

theorem freePDSection_algebraMap :
    (freePDSection S J).comp (tor).algebraMap.toRingHom =
      (free).algebraMap.toRingHom.comp (r) := by
  apply RingHom.ext
  intro a
  exact (freePDEquiv S J).injective
    ((freePDEquiv_section S J _).trans (freePDEquiv_rename S J a).symm)

/-- The substitution on the presenting ring is the one in ADIV v1, p. 29. -/
theorem freePDSpecialization_algebraMap :
    let σ : MvPolynomial (V × ℕ) S →ₐ[S] MvPolynomial V S :=
      aeval fun ij => if ij.2 = 0 then X ij.1 else 0
    (freePDSpecialization S J).comp (free).algebraMap.toRingHom =
      (tor).algebraMap.toRingHom.comp σ.toRingHom := by
  intro σ
  apply MvPolynomial.ringHom_ext
  · intro a
    have hσ : σ.toRingHom (C a) = C a := σ.commutes a
    have he : (free).algebraMap.toRingHom (C a) = (free).structureMap a :=
      RingHom.congr_fun (free).algebraMap_comp a
    rw [RingHom.comp_apply, RingHom.comp_apply, hσ, he]
    exact (congrArg (eval 0) (freePDEquiv_structureMap S J a)).trans
      ((eval_C _).trans (RingHom.congr_fun (tor).algebraMap_comp a).symm)
  · rintro ⟨i, _ | j⟩
    · have hσ : σ.toRingHom (X (i, 0)) = X i := (aeval_X _ _).trans (ite_eq_left rfl)
      rw [RingHom.comp_apply, RingHom.comp_apply, hσ]
      exact (congrArg (eval 0) (freePDEquiv_X_zero S J i)).trans (eval_C _)
    · have hσ : σ.toRingHom (X (i, j + 1)) = 0 :=
        (aeval_X _ _).trans (ite_eq_right (Nat.succ_ne_zero j))
      rw [RingHom.comp_apply, RingHom.comp_apply, hσ, map_zero]
      exact (congrArg (eval 0) (freePDEquiv_X_succ S J i j)).trans (eval_X _)

theorem freePD_retract :
    (freePDSpecialization S J).comp (freePDSection S J) = RingHom.id Dt :=
  RingHom.ext fun a => (congrArg (eval 0) (freePDEquiv_section S J a)).trans (eval_C _)

end Ambient

section Reduction

variable (p : ℕ) (S : DividedPowerRing.{u}) {V : Type u} (J : Ideal (MvPolynomial V S))

local notation "r" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : V => (i, (0 : ℕ))))
local notation "t" => AlgHom.toRingHom (rename (R := S.carrier) (id : V → V))
local notation "tor" => ambientEnvelope S C (J.map (t))
local notation "free" => ambientEnvelope S C (J.map (r))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation:max "hat" R:arg => AdicCompletion (pI R) R
local notation:max "k" R:arg => algebraMap R (hat R)
local notation:max "π" R:arg => Ideal.Quotient.mk (pI R)

/-- Regularity of p transfers coefficientwise before completion as well. -/
theorem freePD_regular_uncompleted (ht : IsLeftRegular (p : Dt)) : IsLeftRegular (p : Df) := by
  intro x y h
  let e := freePDEquiv S J
  have he : e (p * x) = e (p * y) := congrArg e h
  rw [map_mul, map_mul, map_natCast, ← map_natCast (C : Dt →+* MvPolynomial (V × ℕ) Dt)] at he
  apply e.injective
  ext d
  apply ht
  simpa only [coeff_C_mul] using
    congrArg (fun z : MvPolynomial (V × ℕ) Dt => z.coeff d) he

/-- Regularity of p on the completed toric envelope suffices for the free one. -/
theorem freePD_regular (ht : IsLeftRegular (p : hat Dt)) : IsLeftRegular (p : hat Df) :=
  completedPolynomial_regular p (freePDEquiv S J) ht

/-- The completed section is used as a ring map, with no δ-compatibility required. -/
def freePDSectionHat : hat Dt →+* hat Df :=
  adicCompletionRingMap (freePDSection S J) (map_pAdicIdeal_le p _)

/-- The p-adic completion of evaluation at zero. -/
def freePDSpecializationHat : hat Df →+* hat Dt :=
  adicCompletionRingMap (freePDSpecialization S J) (map_pAdicIdeal_le p _)

theorem freePDSectionHat_comp :
    (freePDSectionHat p S J).comp (k Dt) = (k Df).comp (freePDSection S J) :=
  RingHom.ext fun a => adicCompletionRingMap_of _ (map_pAdicIdeal_le p _) a

theorem freePDSpecializationHat_comp :
    (freePDSpecializationHat p S J).comp (k Df) = (k Dt).comp (freePDSpecialization S J) :=
  RingHom.ext fun a => adicCompletionRingMap_of _ (map_pAdicIdeal_le p _) a

theorem freePD_retract_hat :
    (freePDSpecializationHat p S J).comp (freePDSectionHat p S J) = RingHom.id (hat Dt) := by
  rw [freePDSpecializationHat, freePDSectionHat, ← adicCompletionRingMap_comp,
    freePD_retract, adicCompletionRingMap_id]

/-- Paper: ADIV v1, Theorem 5.1.2, p. 29. Modulo p the completed free envelope
is polynomial in the positive iterates over the reduced completed toric envelope.
This equivalence requires no regularity hypothesis. -/
def freePDModPEquiv : (hat Df) ⧸ (pI (hat Df)) ≃+*
    MvPolynomial (V × ℕ) ((hat Dt) ⧸ (pI (hat Dt))) :=
  (completedPolynomial_modP p (freePDEquiv S J)).choose

/-- Compatibility of reduction with the polynomial description before completion. -/
theorem freePDModPEquiv_apply (x : Df) :
    freePDModPEquiv p S J (π (hat Df) (k Df x)) =
      MvPolynomial.map ((π (hat Dt)).comp (k Dt)) (freePDEquiv S J x) :=
  (completedPolynomial_modP p (freePDEquiv S J)).choose_spec x

theorem freePDModPEquiv_structureMap (a : S) :
    freePDModPEquiv p S J (π (hat Df) (k Df ((free).structureMap a))) =
      C (π (hat Dt) (k Dt ((tor).structureMap a))) := by
  rw [freePDModPEquiv_apply, freePDEquiv_structureMap, map_C, RingHom.comp_apply]

theorem freePDModPEquiv_X_zero (i : V) :
    freePDModPEquiv p S J (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, 0))))) =
      C (π (hat Dt) (k Dt ((tor).algebraMap.toRingHom (X i)))) := by
  rw [freePDModPEquiv_apply, freePDEquiv_X_zero, map_C, RingHom.comp_apply]

theorem freePDModPEquiv_X_succ (i : V) (j : ℕ) :
    freePDModPEquiv p S J (π (hat Df) (k Df ((free).algebraMap.toRingHom (X (i, j + 1))))) =
      X (i, j) := by
  rw [freePDModPEquiv_apply, freePDEquiv_X_succ, map_X]

section

private theorem freePD_mod_congr {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B)
    {x y : A} (h : π A x = π A y) : π B (g x) = π B (g y) := by
  rw [Ideal.Quotient.eq, ← map_sub]
  exact map_pAdicIdeal_le p g (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h))

end

/-- On all completed coefficients the section reduces to inclusion of constants. -/
theorem freePDModPEquiv_section (x : hat Dt) :
    freePDModPEquiv p S J (π (hat Df) (freePDSectionHat p S J x)) = C (π (hat Dt) x) := by
  obtain ⟨a, ha⟩ := completion_modP_surjective (A := Dt) p (π (hat Dt) x)
  rw [RingHom.comp_apply] at ha
  have hs : freePDSectionHat p S J (k Dt a) = k Df (freePDSection S J a) :=
    RingHom.congr_fun (freePDSectionHat_comp p S J) a
  rw [← freePD_mod_congr p (freePDSectionHat p S J) ha, ← ha, hs,
    freePDModPEquiv_apply, freePDEquiv_section, map_C, RingHom.comp_apply]

/-- On all completed elements the specialization reduces to evaluation at zero. -/
theorem freePDModPEquiv_specialization (x : hat Df) :
    π (hat Dt) (freePDSpecializationHat p S J x) =
      eval 0 (freePDModPEquiv p S J (π (hat Df) x)) := by
  obtain ⟨a, ha⟩ := completion_modP_surjective (A := Df) p (π (hat Df) x)
  rw [RingHom.comp_apply] at ha
  have hq : freePDSpecializationHat p S J (k Df a) = k Dt (freePDSpecialization S J a) :=
    RingHom.congr_fun (freePDSpecializationHat_comp p S J) a
  rw [← freePD_mod_congr p (freePDSpecializationHat p S J) ha, ← ha, hq,
    freePDModPEquiv_apply, eval_zero, constantCoeff_map, RingHom.comp_apply,
    freePDSpecialization, RingHom.comp_apply, eval_zero]
  rfl

section Reindex

variable {W : Type u} (K : Ideal (MvPolynomial W S)) (a : V → W)

local notation "r'" => AlgHom.toRingHom (rename (R := S.carrier) (fun i : W => (i, (0 : ℕ))))
local notation "t'" => AlgHom.toRingHom (rename (R := S.carrier) (id : W → W))
local notation "tor'" => ambientEnvelope S C (K.map (t'))
local notation "free'" => ambientEnvelope S C (K.map (r'))
local notation "Dt'" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor')
local notation "Df'" => DividedPowerRing.carrier (DividedPowerEnvelope.object free')
local notation "ρ" => Prod.map a (id : ℕ → ℕ)

/-- A relabelling of the two presentations commutes with inclusion of constants. -/
theorem freePDSection_reindex
    (b : (tor).object.dividedPowers.DPMorphism (tor').object.dividedPowers)
    (g : (free).object.dividedPowers.DPMorphism (free').object.dividedPowers)
    (hb : ∀ x, b ((tor).algebraMap.toRingHom x) = (tor').algebraMap.toRingHom (rename a x))
    (hg : ∀ x, g ((free).algebraMap.toRingHom x) = (free').algebraMap.toRingHom (rename ρ x)) :
    g.toRingHom.comp (freePDSection S J) = (freePDSection S K).comp b.toRingHom := by
  refine freePD_ext (tor) (free').object (g.isDPMorphism.comp _ (freePDSection_isDP S J))
    ((freePDSection_isDP S K).comp _ b.isDPMorphism) ?_
  apply RingHom.ext
  intro x
  have he : rename ρ ((r) x) = (r') (rename a x) := by
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_rename]
    rfl
  calc
    _ = g ((free).algebraMap.toRingHom ((r) x)) :=
      congrArg g (RingHom.congr_fun (freePDSection_algebraMap S J) x)
    _ = (free').algebraMap.toRingHom ((r') (rename a x)) := by rw [hg, he]
    _ = freePDSection S K ((tor').algebraMap.toRingHom (rename a x)) :=
      (RingHom.congr_fun (freePDSection_algebraMap S K) _).symm
    _ = _ := congrArg (freePDSection S K) (hb x).symm

/-- Under relabelling, apply the toric map on coefficients and keep each positive
iterate at the same order. This works for arbitrary maps of the variable sets. -/
theorem freePDEquiv_reindex
    (b : (tor).object.dividedPowers.DPMorphism (tor').object.dividedPowers)
    (g : (free).object.dividedPowers.DPMorphism (free').object.dividedPowers)
    (hb : ∀ x, b ((tor).algebraMap.toRingHom x) = (tor').algebraMap.toRingHom (rename a x))
    (hg : ∀ x, g ((free).algebraMap.toRingHom x) = (free').algebraMap.toRingHom (rename ρ x))
    (x : Df) :
    freePDEquiv S K (g x) = rename ρ (MvPolynomial.map b.toRingHom (freePDEquiv S J x)) := by
  let l := ((freePDEquiv S K).toRingHom.comp g.toRingHom).comp (freePDEquiv S J).symm.toRingHom
  let m := (rename (R := Dt') ρ).toRingHom.comp (MvPolynomial.map b.toRingHom)
  have hl : l = m := by
    apply MvPolynomial.ringHom_ext
    · intro y
      have hy : g (freePDSection S J y) = freePDSection S K (b y) :=
        RingHom.congr_fun (freePDSection_reindex S J K a b g hb hg) y
      change freePDEquiv S K (g (freePDSection S J y)) =
        rename ρ (MvPolynomial.map b.toRingHom (C y))
      rw [hy, freePDEquiv_section, map_C, rename_C]
      rfl
    · rintro ⟨i, j⟩
      have he := (freePDEquiv S J).symm_apply_eq.mpr (freePDEquiv_X_succ S J i j).symm
      change freePDEquiv S K (g ((freePDEquiv S J).symm (X (i, j)))) =
        rename ρ (MvPolynomial.map b.toRingHom (X (i, j)))
      rw [he, hg, rename_X, map_X, rename_X]
      exact freePDEquiv_X_succ S K (a i) j
  exact (congrArg (fun z => freePDEquiv S K (g z)) ((freePDEquiv S J).symm_apply_apply x)).symm.trans
    (RingHom.congr_fun hl (freePDEquiv S J x))

/-- Evaluation at zero also commutes with relabelling. -/
theorem freePDSpecialization_reindex
    (b : (tor).object.dividedPowers.DPMorphism (tor').object.dividedPowers)
    (g : (free).object.dividedPowers.DPMorphism (free').object.dividedPowers)
    (hb : ∀ x, b ((tor).algebraMap.toRingHom x) = (tor').algebraMap.toRingHom (rename a x))
    (hg : ∀ x, g ((free).algebraMap.toRingHom x) = (free').algebraMap.toRingHom (rename ρ x)) :
    (freePDSpecialization S K).comp g.toRingHom = b.toRingHom.comp (freePDSpecialization S J) := by
  apply RingHom.ext
  intro x
  change eval 0 (freePDEquiv S K (g x)) = b.toRingHom (eval 0 (freePDEquiv S J x))
  rw [freePDEquiv_reindex S J K a b g hb hg, eval_zero, constantCoeff_rename,
    constantCoeff_map, eval_zero]

/-- Coface formula on arbitrary residue classes. The two reduced maps need only
agree with the given PD maps on the images of the uncompleted envelopes. -/
theorem freePDModPEquiv_reindex
    (b : (tor).object.dividedPowers.DPMorphism (tor').object.dividedPowers)
    (g : (free).object.dividedPowers.DPMorphism (free').object.dividedPowers)
    (hb : ∀ x, b ((tor).algebraMap.toRingHom x) = (tor').algebraMap.toRingHom (rename a x))
    (hg : ∀ x, g ((free).algebraMap.toRingHom x) = (free').algebraMap.toRingHom (rename ρ x))
    (b₀ : (hat Dt) ⧸ (pI (hat Dt)) →+* (hat Dt') ⧸ (pI (hat Dt')))
    (g₀ : (hat Df) ⧸ (pI (hat Df)) →+* (hat Df') ⧸ (pI (hat Df')))
    (hb₀ : ∀ y, b₀ (π (hat Dt) (k Dt y)) = π (hat Dt') (k Dt' (b y)))
    (hg₀ : ∀ y, g₀ (π (hat Df) (k Df y)) = π (hat Df') (k Df' (g y)))
    (x : (hat Df) ⧸ (pI (hat Df))) :
    freePDModPEquiv p S K (g₀ x) =
      rename ρ (MvPolynomial.map b₀ (freePDModPEquiv p S J x)) := by
  have hc : ((π (hat Dt')).comp (k Dt')).comp b.toRingHom =
      b₀.comp ((π (hat Dt)).comp (k Dt)) := RingHom.ext fun y => (hb₀ y).symm
  obtain ⟨y, rfl⟩ := completion_modP_surjective (A := Df) p x
  rw [RingHom.comp_apply, hg₀, freePDModPEquiv_apply, freePDEquiv_reindex S J K a b g hb hg,
    freePDModPEquiv_apply, map_rename, map_map, map_map, hc]

end Reindex

end Reduction

end Masullo.ADIV.PrimeComparison
