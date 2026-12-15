module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Examples_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.1. Detection on the integral line and lifting finite étale algebras. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
universe u v w

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

namespace IntegralLine
open Crystalline

section
open scoped Pointwise

private def twoAdic : DividedPowerRing.{0} :=
  DividedPowerRing.of (PadicInt 2) _ (PadicInt.dividedPowers 2)

private theorem adic_square : (pdSystem twoAdic.dividedPowers).level 2 ≤ twoAdic.ideal ^ 2 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hy' := twoAdic.dividedPowers.pdFiltration_antitone (show 1 ≤ 2 by decide) hy
  rw [DividedPowers.pdFiltration_one] at hy'
  rw [pow_two]
  exact Ideal.mul_mem_mul (show ((Nat.factorial 2 : ℕ) : PadicInt 2) ∈ Ideal.span {((2 : ℕ) : PadicInt 2)} from
    Ideal.mem_span_singleton_self _) hy'

private theorem two_nonzero : (2 : twoAdic) ∉ twoAdic.ideal ^ 2 := by
  suffices h : (2 : PadicInt 2) ∉ (Ideal.span {((2 : ℕ) : PadicInt 2)}) ^ 2 from h
  rw [Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_ofNat]
  exact (by decide : (2 : ZMod 4) ≠ 0)

private theorem two_dpow : twoAdic.dividedPowers.dpow 2 2 = 2 := by
  have h : (2 : twoAdic) ∈ twoAdic.ideal := by
    change (2 : PadicInt 2) ∈ Ideal.span {((2 : ℕ) : PadicInt 2)}
    rw [Nat.cast_ofNat]
    exact Ideal.mem_span_singleton_self _
  have h' := twoAdic.dividedPowers.factorial_mul_dpow_eq_pow (n := 2) h
  rw [show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat, pow_two] at h'
  exact mul_left_cancel₀ (a := (2 : PadicInt 2)) (show (2 : PadicInt 2) ≠ 0 by norm_num) h'

private theorem level_two (A : DividedPowerRing.{0}) :
    (pdSystem A.dividedPowers).level 2 ≤ A.ideal :=
  (truncationIdeal_isSubDPIdeal A 2 2).isSubideal

/-- Detect the divided square in the conormal module by evaluation in
the 2-adic integers modulo the square of (2). -/
private theorem detect {A B : DividedPowerRing.{0}} {q : A →+* B}
    (hq : A.dividedPowers.IsDPMorphism B.dividedPowers q)
    (hinj : B.ideal.comap q ≤ A.ideal)
    {g : A →+* twoAdic} (hg : A.dividedPowers.IsDPMorphism twoAdic.dividedPowers g)
    {x : A} (hx : x ∈ A.ideal) (hqx : q x = 0) (hgx : g x = 2) :
    let H := RingHom.ker (pdMap hq)
    let z := (pdSystem A.dividedPowers).of (A.dividedPowers.dpow 2 x)
    ∃ hz : z ∈ H, H.toCotangent ⟨z,hz⟩ ≠ 0 ∧ (2 : ℕ) • H.toCotangent ⟨z,hz⟩ = 0 := by
  let F := pdSystem A.dividedPowers
  let H := RingHom.ker (pdMap hq)
  let w := A.dividedPowers.dpow 2 x
  have hw : F.of w ∈ H := by
    dsimp only [H, F, w]
    rw [RingHom.mem_ker, pdMap_of, ← hq.dpow_comp x hx, hqx,
      B.dividedPowers.dpow_eval_zero (by decide : 2 ≠ 0), map_zero]
  refine ⟨hw, ?_, ?_⟩
  · let π : F.limit →+* A ⧸ F.level 2 := (Pi.evalRingHom _ 2).comp F.limit.subtype
    let r := Ideal.Quotient.mk (F.level 2)
    have hi : H.map π ≤ A.ideal.map r := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.val 2)
      have hm : Ideal.quotientMap ((pdSystem B.dividedPowers).level 2) q (pd_le hq 2) (y.val 2) = 0 :=
        congrArg (fun z => z.val 2) (RingHom.mem_ker.mp hy)
      rw [← ha, Ideal.quotientMap_mk] at hm
      change y.val 2 ∈ A.ideal.map r
      rw [← ha]
      exact Ideal.mem_map_of_mem r (hinj (level_two B (Ideal.Quotient.eq_zero_iff_mem.mp hm)))
    intro he
    have hmem : F.of w ∈ H ^ 2 := (H.toCotangent_eq_zero _).mp he
    have hh : r w ∈ (A.ideal ^ 2).map r := by
      have h := Ideal.mem_map_of_mem π hmem
      rw [Ideal.map_pow] at h ⊢
      exact (pow_le_pow_left' hi 2) h
    obtain ⟨a, ha, haw⟩ := (Ideal.mem_map_iff_of_surjective r Ideal.Quotient.mk_surjective).mp hh
    have ha' : g a ∈ twoAdic.ideal ^ 2 := by
      have h := Ideal.mem_map_of_mem g ha
      rw [Ideal.map_pow] at h
      exact (pow_le_pow_left' hg.ideal_comp 2) h
    have hd : g (a - w) ∈ twoAdic.ideal ^ 2 :=
      adic_square (pd_le hg 2 (Ideal.Quotient.eq.mp haw))
    dsimp only [w] at hd
    rw [map_sub, ← hg.dpow_comp x hx, hgx, two_dpow] at hd
    exact two_nonzero ((sub_sub_cancel (g a) 2) ▸ (twoAdic.ideal ^ 2).sub_mem ha' hd)
  · rw [← map_nsmul, Ideal.toCotangent_eq_zero]
    have hh : F.of x ∈ H := RingHom.mem_ker.mpr ((pdMap_of hq x).trans
      ((congrArg _ hqx).trans (map_zero _)))
    change (2 : ℕ) • F.of (A.dividedPowers.dpow 2 x) ∈ H ^ 2
    have he := A.dividedPowers.factorial_mul_dpow_eq_pow (n := 2) hx
    rw [show Nat.factorial 2 = 2 by rfl] at he
    rw [← map_nsmul, nsmul_eq_mul,
      he, map_pow]
    exact Ideal.pow_mem_pow hh 2
end

section
variable {B : CrystalSpace.{0}} (C : DiagonalChart B.toBase)
local notation "D" => C.pdEnvelope 1
private def edgeVar (i : Fin 2) (v : C.V) : (D).object :=
  (D).algebraMap.toRingHom (MvPolynomial.X (i,v))

private theorem detector_map (α : Γ(B.scheme, C.U) →+* twoAdic) :
    ∃ g : (D).object →+* twoAdic, (D).object.dividedPowers.IsDPMorphism twoAdic.dividedPowers g ∧
      ∀ v : C.V, g (edgeVar C 1 v - edgeVar C 0 v) = 2 := by
  let ε := MvPolynomial.eval₂Hom (openScalars B.toBase C.U) (fun i : Fin 2 × C.V => i.2.val)
  let x := fun i : Fin 2 × C.V => α i.2.val + (if i.1 = 0 then 0 else 2)
  let b := MvPolynomial.eval₂Hom (α.comp (openScalars B.toBase C.U)) x
  let r := Ideal.Quotient.mk twoAdic.ideal
  have he : r.comp b = (r.comp α).comp ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    · intro i
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', x]
      apply Ideal.Quotient.eq.mpr
      rw [add_sub_cancel_left]
      split
      · exact Ideal.zero_mem _
      · change (2 : PadicInt 2) ∈ Ideal.span {((2 : ℕ) : PadicInt 2)}
        rw [Nat.cast_ofNat]
        exact Ideal.mem_span_singleton_self _
  have hK : (RingHom.ker ε).map b ≤ twoAdic.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change b x ∈ twoAdic.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun he x).trans
      ((congrArg (r.comp α) (RingHom.mem_ker.mp hx)).trans (map_zero _)))
  obtain ⟨g, hg, hd⟩ := AffineCharts.envelope_exists (D) twoAdic b hK (AffineCharts.isDPMorphism_bot _ _)
  refine ⟨g, hd, fun v => ?_⟩
  have h (i : Fin 2) : g (edgeVar C i v) = x (i,v) :=
    (RingHom.congr_fun hg (MvPolynomial.X (i,v))).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  rw [map_sub, h, h]
  simp only [x, one_ne_zero, ↓reduceIte, add_zero, add_sub_cancel_left]

private theorem folding_ideal :
    (C.pdEnvelope 0).object.ideal.comap (AffineCharts.substPD C (SimplexCategory.σ (n := 0) 0)) ≤
      (D).object.ideal := by
  let θ := SimplexCategory.σ (n := 0) 0
  let q := AffineCharts.substPD C θ
  obtain ⟨ε, _, hε, he⟩ := DiagonalChart.pdEnvelope_residue C 1
  obtain ⟨η, _, hη, hd⟩ := DiagonalChart.pdEnvelope_residue C 0
  have hq := (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.1
  have hw : ε = η.comp q := by
    apply FactorialCharts.augmentation_ext (D) _ _ hε.ge
    · intro x hx
      exact hη.ge (hq.ideal_comp (Ideal.mem_map_of_mem _ hx))
    rw [he]
    apply MvPolynomial.ringHom_ext
    · intro z
      have h := RingHom.congr_fun
        (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.2 (MvPolynomial.C z)
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((congrArg η (h.trans
        (congrArg (C.pdEnvelope 0).algebraMap.toRingHom (MvPolynomial.rename_C _ _)))).trans
          ((RingHom.congr_fun hd (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _))).symm
    · rintro ⟨i,v⟩
      exact (MvPolynomial.eval₂Hom_X' _ _ _).trans ((congrArg η
        (AffineCharts.subst_X (C := C) θ i v)).trans
          ((RingHom.congr_fun hd (MvPolynomial.X (θ.toOrderHom i,v))).trans
            (MvPolynomial.eval₂Hom_X' _ _ _))).symm
  intro y hy
  apply hε.le
  rw [hw]
  exact hη.ge hy

private theorem edge_class (v : C.V) {g : (D).object →+* twoAdic}
    (hg : (D).object.dividedPowers.IsDPMorphism twoAdic.dividedPowers g)
    (h : g (edgeVar C 1 v - edgeVar C 0 v) = 2) :
    let H := RingHom.ker (DiagonalChart.completedPDMap C.refines_refl (SimplexCategory.σ (n := 0) 0))
    let z := (pdSystem (D).object.dividedPowers).of
      ((D).object.dividedPowers.dpow 2 (edgeVar C 1 v - edgeVar C 0 v))
    ∃ hz : z ∈ H, H.toCotangent ⟨z,hz⟩ ≠ 0 ∧ (2 : ℕ) • H.toCotangent ⟨z,hz⟩ = 0 := by
  let θ := SimplexCategory.σ (n := 0) 0
  let x := edgeVar C 1 v - edgeVar C 0 v
  have hf : AffineCharts.substPD C θ x = 0 := by
    rw [show x = edgeVar C 1 v - edgeVar C 0 v from rfl, map_sub]
    exact sub_eq_zero.mpr ((AffineCharts.subst_X (C := C) θ 1 v).trans
      (AffineCharts.subst_X (C := C) θ 0 v).symm)
  have hx : x ∈ (D).object.ideal :=
    folding_ideal C (show AffineCharts.substPD C θ x ∈ (C.pdEnvelope 0).object.ideal by
      rw [hf]; exact Ideal.zero_mem _)
  exact detect (DiagonalChart.pdMap_exists C.refines_refl θ).exists.choose_spec.1
    (folding_ideal C) hg hx hf h

attribute [local instance] CrystalSpace.smooth

private theorem edges_distinct (v : C.V) {g : (D).object →+* twoAdic}
    (hg : (D).object.dividedPowers.IsDPMorphism twoAdic.dividedPowers g)
    (h : g (edgeVar C 1 v - edgeVar C 0 v) = 2) (hI : B.prism.I = ⊥) :
    DiagonalChart.coefficientMap B.normalization C.refines_refl (SimplexCategory.δ (n := 0) 0)
      (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) ≠
    DiagonalChart.coefficientMap B.normalization C.refines_refl (SimplexCategory.δ (n := 0) 1)
      (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) := by
  let N := B.normalization
  let q := C.reduction 0 N
  obtain ⟨e, he⟩ := C.discrete_fibre 0 N
  have hq : Function.Surjective q := by
    dsimp only [q, N]
    rw [← he]
    exact e.surjective.comp Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := hq ((C.pdEnvelope 0).algebraMap.toRingHom (MvPolynomial.X (0,v)))
  let p (i : Fin 2) := DiagonalChart.envelopeMap N C.refines_refl (SimplexCategory.δ (n := 0) i) x
  have hp (i : Fin 2) : C.reduction 1 N (p i) =
      edgeVar C ((SimplexCategory.δ (n := 0) i).toOrderHom 0) v := by
    let θ := SimplexCategory.δ (n := 0) i
    exact (RingHom.congr_fun (DiagonalChart.reduction_natural N C.refines_refl θ) x).symm.trans
      ((congrArg (AffineCharts.substPD C θ) hx).trans (AffineCharts.subst_X (C := C) θ 0 v))
  intro hw
  have hm : p 0 - p 1 ∈ C.precisionIdeal 1 N 2 2 := Ideal.Quotient.eq.mp
    (RingHom.congr_fun hw (Ideal.Quotient.mk (C.precisionIdeal 0 N 2 2) x))
  rw [DiagonalChart.precisionIdeal, hI, Ideal.bot_pow (by decide : (2 : ℕ+).val ≠ 0),
    Ideal.map_bot, bot_sup_eq] at hm
  have hl := C.reduction_upper 1 N 2 (Ideal.mem_map_of_mem (C.reduction 1 N) hm)
  have he' : g (C.reduction 1 N (p 0 - p 1)) ∈ twoAdic.ideal ^ 2 := adic_square (pd_le hg 2 hl)
  rw [map_sub (C.reduction 1 N), hp 0, hp 1] at he'
  exact two_nonzero (h ▸ (show g (edgeVar C 1 v - edgeVar C 0 v) ∈ twoAdic.ideal ^ 2 from he'))
end

section
variable {Gz : GlobalPrism ℤ} (e : (ℤ ⧸ Gz.I) ≃+* ℤ)

/-- The affine line over the special fibre of the integral prism. -/
@[expose] def lineMap :=
  Spec.map (CommRingCat.ofHom ((Polynomial.C : ℤ →+* Polynomial ℤ).comp e.toRingHom))

/-- Global sections of the integral affine line in polynomial coordinates. -/
@[expose] def lineSections :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).commRingCatIsoToRingEquiv

/-- The base acts by constant polynomials under the global sections identification. -/
theorem lineScalars (x : ℤ ⧸ Gz.I) :
    openScalars (lineMap e) ⊤ x = lineSections.symm (Polynomial.C (e x)) := by
  dsimp only [openScalars, lineMap]
  have ht : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (Polynomial ℤ))).Opens) ≤ ⊤)).op =
      𝟙 (op ⊤) := rfl
  rw [ht, CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The single generator of the polynomial ring presents the whole affine line. -/
@[expose] def lineChart : DiagonalChart (lineMap e) := by
  classical
  let E := lineSections
  let V : Finset Γ(Spec (CommRingCat.of (Polynomial ℤ)), ⊤) := {E.symm Polynomial.X}
  let w : V := ⟨_, Finset.mem_singleton_self _⟩
  let c := openScalars (lineMap e) ⊤
  let k := MvPolynomial.eval₂Hom c (Subtype.val : V → Γ(Spec (CommRingCat.of (Polynomial ℤ)), ⊤))
  let r := Polynomial.eval₂RingHom ((MvPolynomial.C (σ := V)).comp e.symm.toRingHom) (MvPolynomial.X w)
  have hr : k.comp r = E.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x
      change k (r (Polynomial.C x)) = E.symm (Polynomial.C x)
      have h₁ : r (Polynomial.C x) = MvPolynomial.C (e.symm x) := Polynomial.eval₂_C _ _
      have h₂ : k (MvPolynomial.C (e.symm x)) = c (e.symm x) := MvPolynomial.eval₂Hom_C _ _ _
      rw [h₁, h₂]
      exact (lineScalars e _).trans (congrArg (E.symm ∘ Polynomial.C) (e.apply_symm_apply x))
    · change k (r Polynomial.X) = E.symm Polynomial.X
      have h : r Polynomial.X = MvPolynomial.X w := Polynomial.eval₂_X _ _
      rw [h]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  exact ⟨⊤, isAffineOpen_top _, V, fun x => ⟨r (E x),
    (RingHom.congr_fun hr (E x)).trans (E.symm_apply_apply x)⟩⟩

/-- The affine line is smooth over the identified special fibre. -/
theorem lineSmooth : Smooth (lineMap e) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  apply (RingHom.Smooth.of_bijective e.bijective).comp
  change (algebraMap ℤ (Polynomial ℤ)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ Unit)

/-- Paper: Complete Example II.3.4.2.2, p. 185. For the polynomial presentation, detect
the second divided power in the conormal module of the completed PD
diagonal and the two coordinate substitutions at second precision. -/
theorem line_classes (N : Normalization Gz) (hI : Gz.I = ⊥) :
    letI := lineSmooth e
    let C := lineChart e
    (let D := C.pdEnvelope 1
     let H := RingHom.ker (DiagonalChart.completedPDMap C.refines_refl (SimplexCategory.σ (n := 0) 0))
     ∃ v : C.V, C.V = {v.val} ∧
       let t := fun i : Fin 2 => D.algebraMap.toRingHom (MvPolynomial.X (i,v))
       let z := (pdSystem D.object.dividedPowers).of (D.object.dividedPowers.dpow 2 (t 1 - t 0))
       ∃ hz : z ∈ H, H.toCotangent ⟨z,hz⟩ ≠ 0 ∧ (2 : ℕ) • H.toCotangent ⟨z,hz⟩ = 0) ∧
    DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 0)
      (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) ≠
    DiagonalChart.coefficientMap N C.refines_refl (SimplexCategory.δ (n := 0) 1)
      (le_refl (2 : ℕ+)) (le_refl (2 : ℕ+)) := by
  have : Smooth (lineMap e) := lineSmooth e
  let C := lineChart e
  let B := N.space (lineMap e)
  let v : C.V := ⟨lineSections.symm Polynomial.X, Finset.mem_singleton_self _⟩
  let α : Γ(B.scheme, C.U) →+* twoAdic :=
    (Int.castRingHom twoAdic).comp ((Polynomial.evalRingHom 0).comp lineSections.toRingHom)
  obtain ⟨g, hg, he⟩ := detector_map (B := B) C α
  exact ⟨⟨v, rfl, edge_class (B := B) C v hg (he v)⟩,
    edges_distinct (B := B) C v hg (he v) hI⟩
end

end IntegralLine

namespace NilEtale

open CategoryTheory.Limits

section
variable {A B C D : CommRingCat.{u}} {a : A ⟶ C} {p : A ⟶ B} {q : C ⟶ D} {b : B ⟶ D}

/-- A morphism of commutative rings that is both finite and étale. -/
@[expose] def finiteEtale (a : A ⟶ C) := a.hom.Finite ∧ a.hom.Etale

private def nilQuot (p : A ⟶ B) :=
  Function.Surjective p.hom ∧ ∀ x ∈ RingHom.ker p.hom, IsNilpotent x

private theorem change_base (h : IsPushout a p q b)
    {P : ∀ {S T : Type u} [CommRing S] [CommRing T], (S →+* T) → Prop}
    (hP : RingHom.IsStableUnderBaseChange @P) (ha : P a.hom) : P b.hom := by
  let := a.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := b.hom.toAlgebra
  let := (a ≫ q).hom.toAlgebra
  have : IsScalarTower A C D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B D := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout A C B D := CommRingCat.isPushout_iff_isPushout.mp h
  exact hP A C B D ha

private theorem change_etale (h : IsPushout a p q b) (ha : finiteEtale a) : finiteEtale b :=
  ⟨change_base h RingHom.finite_isStableUnderBaseChange ha.1,
    change_base h RingHom.Etale.isStableUnderBaseChange ha.2⟩

private theorem descend {E : CommRingCat.{u}} (hp : Function.Surjective p.hom)
    (f : A ⟶ E) (h : RingHom.ker p.hom ≤ RingHom.ker f.hom) : ∃ g : B ⟶ E, p ≫ g = f := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  exact ⟨CommRingCat.ofHom (p.hom.liftOfRightInverse s hs ⟨f.hom,h⟩),
    CommRingCat.hom_ext (RingHom.liftOfRightInverse_comp _ _ _ _)⟩

private theorem change_nil (h : IsPushout a p q b) (hp : nilQuot p) : nilQuot q := by
  refine ⟨change_base h.flip RingHom.surjective_isStableUnderBaseChange hp.1, ?_⟩
  let r := CommRingCat.ofHom (Ideal.Quotient.mk (nilradical C))
  obtain ⟨g, hg⟩ := descend hp.1 (a ≫ r) fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ((hp.2 x hx).map a.hom))
  intro x hx
  apply mem_nilradical.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have e := congrArg (fun t => t x) (h.inl_desc r g hg.symm)
  exact e.symm.trans ((congrArg (h.desc r g hg.symm).hom (RingHom.mem_ker.mp hx)).trans
    (map_zero _))

private theorem quotient_square (h : a ≫ q = p ≫ b) (hp : Function.Surjective p.hom)
    (hq : Function.Surjective q.hom)
    (hk : RingHom.ker q.hom = (RingHom.ker p.hom).map a.hom) :
    IsPushout a p q b := by
  refine IsPushout.mk' h (fun _ _ _ e _ => CommRingCat.hom_ext
    (RingHom.ext fun x => ?_)) ?_
  · obtain ⟨y, rfl⟩ := hq x
    exact congrArg (fun t => t y) e
  intro E f g w
  have hl : RingHom.ker q.hom ≤ RingHom.ker f.hom := by
    rw [hk, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (congrArg (fun t => t x) w).trans
      ((congrArg g.hom (RingHom.mem_ker.mp hx)).trans (map_zero g.hom))
  obtain ⟨d, hd⟩ := descend hq f hl
  refine ⟨d, hd, CommRingCat.hom_ext (RingHom.ext fun x => ?_)⟩
  obtain ⟨y, rfl⟩ := hp x
  have he : p ≫ b ≫ d = p ≫ g := by rw [← Category.assoc, ← h, Category.assoc, hd, w]
  exact congrArg (fun t => t y) he

/-- Lift an étale algebra along a surjection. A monic relation in the
residual algebra evaluates to a nilpotent element upstairs, so a power
of the same polynomial proves integrality of the lift. -/
private theorem lift_object (hp : nilQuot p) (hb : finiteEtale b) :
    ∃ (C : CommRingCat.{u}) (a : A ⟶ C) (q : C ⟶ D), finiteEtale a ∧ IsPushout a p q b := by
  let := p.hom.toAlgebra
  let := b.hom.toAlgebra
  let := (p ≫ b).hom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale B D := hb.2
  have : Module.Finite B D := hb.1
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) hp.1
  have : Module.Finite A D := Module.Finite.trans B D
  obtain ⟨S, hS, hA, hE, ψ, hs, hk⟩ := etale_lift_along_surjection A B D hp.1
  refine ⟨CommRingCat.of S, CommRingCat.ofHom (algebraMap A S), CommRingCat.ofHom ψ.toRingHom,
    ⟨RingHom.finite_algebraMap.mpr ?_, RingHom.etale_algebraMap.mpr hE⟩,
    quotient_square (CommRingCat.hom_ext (RingHom.ext ψ.commutes)) hp.1 hs hk⟩
  have hn : Ideal.IsLocallyNilpotent (RingHom.ker (ψ : S →+* D)) := by
    rw [hk]
    exact Ideal.IsLocallyNilpotent0544.map _ _ hp.2
  refine Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨⟨fun x => ?_⟩, inferInstance⟩
  obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := A) (ψ x)
  obtain ⟨n, he⟩ := hn (Polynomial.aeval x f)
    ((Polynomial.aeval_algHom_apply ψ x f).symm.trans hfx)
  exact ⟨f ^ n, hf.pow n, (map_pow _ _ _).trans he⟩

end

section
variable {A B C D E : CommRingCat.{u}}

/-- Uniqueness over a nil ideal reduces to the nilpotent case by taking
the differences on finitely many generators, as in StacksFrontier's
`Henselian.Pair.NilpotentFactorization`. -/
private theorem unique {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra R T] [Algebra.Etale R S] (p : T →+* U)
    (hn : ∀ x ∈ RingHom.ker p, IsNilpotent x) (f g : S →ₐ[R] T)
    (h : ∀ x, p (f x) = p (g x)) : f = g := by
  obtain ⟨n, e, he, -⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let d (i : Fin n) := f (e (MvPolynomial.X i)) - g (e (MvPolynomial.X i))
  let J := Ideal.span (Set.range d)
  have le : J ≤ RingHom.ker p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (map_sub p _ _).trans (sub_eq_zero.mpr (h _))
  have hJ := isNilpotent_of_fg hn le (Submodule.fg_span (Set.finite_range d))
  apply Algebra.FormallyUnramified.lift_unique J hJ
  apply (AlgHom.cancel_right he).mp
  exact MvPolynomial.algHom_ext fun i => Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i,rfl⟩)

private theorem lift_map {a : A ⟶ B} {q : C ⟶ D} (ha : finiteEtale a) (hq : nilQuot q)
    {b : A ⟶ C} {p : B ⟶ D} (h : a ≫ p = b ≫ q) :
    ∃! t : B ⟶ C, a ≫ t = b ∧ t ≫ q = p := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := (b ≫ q).hom.toAlgebra
  have : Algebra.Etale A B := ha.2
  let v : C →ₐ[A] D := { q.hom with commutes' := fun _ => rfl }
  let w : B →ₐ[A] D := { p.hom with commutes' := fun x => congrArg (fun t => t x) h }
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := v) hq.1
  obtain ⟨l, hl⟩ := main_theorem07K4 A B C (RingHom.ker v) hq.2 (e.symm.toAlgHom.comp w)
  have he (x : B) : q.hom (l x) = p.hom x :=
    (Ideal.quotientKerAlgEquivOfSurjective_mk (f := v) hq.1 (l x)).symm.trans
      ((congrArg e (DFunLike.congr_fun hl x)).trans (e.apply_symm_apply (w x)))
  refine ⟨CommRingCat.ofHom l.toRingHom,
    ⟨CommRingCat.hom_ext (RingHom.ext l.commutes), CommRingCat.hom_ext (RingHom.ext he)⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  let m : B →ₐ[A] C := { t.hom with commutes' := fun x => congrArg (fun z => z x) ht }
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (unique q.hom hq.2 m l fun x =>
    (congrArg (fun z => z x) ht').trans (he x).symm))

private theorem lift_iso {a : A ⟶ B} {q : C ⟶ D} {b : A ⟶ C} {p : B ⟶ D}
    (ha : finiteEtale a) (hb : finiteEtale b) (hp : nilQuot p) (hq : nilQuot q)
    (t : B ⟶ C) (h : a ≫ t = b) (w : t ≫ q = p) : IsIso t := by
  have H : a ≫ p = b ≫ q := by rw [← w, ← Category.assoc, h]
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := lift_map hb hp H.symm
  refine ⟨s, ?_, ?_⟩
  · exact (lift_map ha hp (rfl : a ≫ p = a ≫ p)).unique
      ⟨by rw [← Category.assoc, h, hs], by rw [Category.assoc, hs', w]⟩
      ⟨Category.comp_id _, Category.id_comp _⟩
  · exact (lift_map hb hq (rfl : b ≫ q = b ≫ q)).unique
      ⟨by rw [← Category.assoc, hs, h], by rw [Category.assoc, w, hs']⟩
      ⟨Category.comp_id _, Category.id_comp _⟩
end

section
variable {A B C D A' B' C' D' : CommRingCat.{u}}
  {a : A ⟶ C} {p : A ⟶ B} {q : C ⟶ D} {b : B ⟶ D}
  {a' : A' ⟶ C'} {p' : A' ⟶ B'} {q' : C' ⟶ D'} {b' : B' ⟶ D'}
  {u : A ⟶ A'} {v : B ⟶ B'} {w : D ⟶ D'} {t : C ⟶ C'}

/-- After base change the two algebras lift the same residual algebra.
Their comparison is an isomorphism by uniqueness of étale lifting. -/
private theorem transition (s : IsPushout a p q b) (s' : IsPushout a' p' q' b')
    (ha : finiteEtale a) (ha' : finiteEtale a') (hp' : nilQuot p')
    (hb : IsPushout b v w b') (h : p ≫ v = u ≫ p')
    (ht : a ≫ t = u ≫ a') (hw : t ≫ q' = q ≫ w) : IsPushout a u t a' := by
  let e := pushout.desc t a' ht
  have m : pushout.inr a u ≫ e = a' := pushout.inr_desc ..
  have k : IsPushout (pushout.inr a u) p' (e ≫ q') b' := by
    apply IsPushout.of_top _ _ (IsPushout.of_hasPushout a u)
    · rw [← h, ← Category.assoc, show pushout.inl a u ≫ e = t from pushout.inl_desc .., hw]
      exact s.paste_vert hb
    · rw [← Category.assoc, m, s'.w]
  have : IsIso e := lift_iso (change_etale (.of_hasPushout a u) ha) ha'
    (change_nil k hp') (change_nil s' hp') e m rfl
  exact (IsPushout.of_hasPushout a u).of_iso (.refl _) (.refl _) (.refl _) (asIso e)
    (by simp) (by simp) (by simp [e]) (by simp [e])
end

section
variable {J : Type*} [Category* J] {A B D : J ⥤ CommRingCat.{u}}

/-- Lift a cartesian diagram of finite étale algebras across a natural
family of nil quotients. The comparison to every pushout is invertible
by uniqueness applied to the two lifts of the same residual algebra. -/
private theorem lift_diagram (p : A ⟶ B) (b : B ⟶ D)
    (hp : ∀ i, nilQuot (p.app i)) (hb : ∀ i, finiteEtale (b.app i))
    (hs : ∀ {i j} (g : i ⟶ j), IsPushout (b.app i) (B.map g) (D.map g) (b.app j)) :
    ∃ (C : J ⥤ CommRingCat.{u}) (a : A ⟶ C), (∀ i, finiteEtale (a.app i)) ∧
      (∀ {i j} (g : i ⟶ j), IsPushout (a.app i) (A.map g) (C.map g) (a.app j)) ∧
      ∀ i, ∃ q : C.obj i ⟶ D.obj i, IsPushout (a.app i) (p.app i) q (b.app i) := by
  choose T a q ha s using fun i => lift_object (hp i) (hb i)
  have H {i j : J} (g : i ⟶ j) : ∃! t : T i ⟶ T j,
      a i ≫ t = A.map g ≫ a j ∧ t ≫ q j = q i ≫ D.map g := by
    apply lift_map (ha i) (change_nil (s j) (hp j))
    rw [← Category.assoc, (s i).w, Category.assoc, ← b.naturality, Category.assoc,
      (s j).w, ← Category.assoc, ← p.naturality, Category.assoc]
  let t {i j : J} (g : i ⟶ j) := (H g).exists.choose
  have ht {i j : J} (g : i ⟶ j) : a i ≫ t g = A.map g ≫ a j ∧ t g ≫ q j = q i ≫ D.map g :=
    (H g).exists.choose_spec
  let C : J ⥤ CommRingCat.{u} :=
    { obj := T
      map := t
      map_id := fun i => (H _).unique (ht _) ⟨by simp, by simp⟩
      map_comp := fun g k => (H _).unique (ht _)
        ⟨by rw [← Category.assoc, (ht g).1, Category.assoc, (ht k).1, A.map_comp, Category.assoc],
         by rw [Category.assoc, (ht k).2, ← Category.assoc, (ht g).2, D.map_comp, Category.assoc]⟩ }
  refine ⟨C, ⟨a, fun _ _ g => (ht g).1.symm⟩, ha, ?_, fun i => ⟨q i, s i⟩⟩
  intro i j g
  exact transition (s i) (s j) (ha i) (ha j) (hp j) (hs g) (p.naturality g).symm
    (ht g).1 (ht g).2
end

section
variable {X Z : Scheme.{u}} (p : Z ⟶ X) [IsFinite p] {U V : X.Opens}

private theorem affine_etale [Etale p] (hU : IsAffineOpen U) : finiteEtale (p.app U) := by
  refine ⟨p.finite_app U hU, ?_⟩
  rw [p.app_eq_appLE]
  exact HasRingHomProperty.appLE (P := @Etale) p inferInstance ⟨U,hU⟩
    ⟨_, hU.preimage p⟩ le_rfl

/-- Use the pullback by the identity of the base scheme, with the
smaller affine open on one copy and the larger one on the other. -/
private theorem affine_square (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ U) :
    IsPushout (p.app U) (X.presheaf.map (homOfLE e).op)
      (Z.presheaf.map (homOfLE (p.preimage_mono e)).op) (p.app V) := by
  have h : p ⁻¹ᵁ V = (𝟙 Z) ⁻¹ᵁ (p ⁻¹ᵁ U) ⊓ p ⁻¹ᵁ V := (inf_eq_right.mpr (p.preimage_mono e)).symm
  have H := (isIso_pushoutSection_iff (IsPullback.of_id_fst (f := p)) e le_rfl h).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ hU hV (hU.preimage p))
  rw [p.appLE_eq_app, p.appLE_eq_app] at H
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at H
  exact H
end

section
variable {J : Type*} [Category* J] {D T R : J ⥤ CommRingCat.{u}}

/-- Extend a diagram of finite étale algebras by a pointwise pushout.
Pasting with its defining squares proves cartesianity. -/
private theorem extend (a : D ⟶ T) (r : D ⟶ R)
    (ha : ∀ i, finiteEtale (a.app i))
    (ht : ∀ {i j} (g : i ⟶ j), IsPushout (a.app i) (D.map g) (T.map g) (a.app j)) :
    ∃ (S : J ⥤ CommRingCat.{u}) (b : R ⟶ S), (∀ i, finiteEtale (b.app i)) ∧
      (∀ {i j} (g : i ⟶ j), IsPushout (b.app i) (R.map g) (S.map g) (b.app j)) ∧
      ∀ i, IsIso (r.app i) → ∃ e : T.obj i ≅ S.obj i, a.app i ≫ e.hom = r.app i ≫ b.app i := by
  let S := pushout a r
  let b : R ⟶ S := pushout.inr _ _
  let t : T ⟶ S := pushout.inl _ _
  have h (i : J) : IsPushout (a.app i) (r.app i) (t.app i) (b.app i) :=
    (IsPushout.of_hasPushout a r).map ((evaluation J CommRingCat).obj i)
  refine ⟨S, b, fun i => change_etale (h i) (ha i), ?_, ?_⟩
  · intro i j g
    apply IsPushout.of_top _ (b.naturality g).symm (h i)
    rw [← r.naturality, ← t.naturality]
    exact (ht g).paste_vert (h j)
  · intro i hi
    have : IsIso (t.app i) := (h i).isIso_inl_of_isIso
    exact ⟨asIso _, (h i).w⟩
end

section
open ModuleCat

private theorem projective {A C : CommRingCat.{u}} {a : A ⟶ C} (ha : finiteEtale a) :
    letI := a.hom.toAlgebra
    Module.Projective A C := by
  let := a.hom.toAlgebra
  have : Algebra.Etale A C := ha.2
  have : Module.Finite A C := ha.1
  have := Module.FinitePresentation.of_finite_of_finitePresentation A C
  have := Algebra.Smooth.flat A C
  exact Module.Flat.projective_of_finitePresentation

private theorem pushout_iso {A B C D : CommRingCat.{u}} {a : A ⟶ C} {p : A ⟶ B}
    {q : C ⟶ D} {b : B ⟶ D} (h : IsPushout a p q b) :
    letI := a.hom.toAlgebra
    letI := b.hom.toAlgebra
    ∃ e : (extendScalars p.hom).obj (ModuleCat.of A C) ≅ ModuleCat.of B D,
      ∀ x : C, e.hom ((extendRestrictScalarsAdj p.hom).unit.app _ x) = q.hom x := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := (a ≫ q).hom.toAlgebra
  have : IsScalarTower A C D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B D := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout A B C D := CommRingCat.isPushout_iff_isPushout.mp h.flip
  refine ⟨(Algebra.IsPushout.equiv A B C D).toLinearEquiv.toModuleIso, fun x => ?_⟩
  exact (Algebra.IsPushout.equiv_tmul A B C D 1 x).trans (by rw [map_one, one_mul]; rfl)

variable {J : Type*} [Category* J] {R S : Jᵒᵖ ⥤ CommRingCat.{u}}

private def underlying (η : R ⟶ S) : PresheafOfModulesOfCommRing.{u} R :=
  PresheafOfModules.restrictScalarsObj (PresheafOfModules.unit _)
    (Functor.whiskerRight η (forget₂ CommRingCat RingCat))

private theorem underlying_cartesian (η : R ⟶ S)
    (he : ∀ i, finiteEtale (η.app i))
    (ht : ∀ {i j} (t : i ⟶ j), IsPushout (η.app i) (R.map t) (S.map t) (η.app j)) :
    FiniteCartesian R (underlying η) := by
  refine ⟨fun i => ⟨(he i).1, projective (he i)⟩, ?_⟩
  intro i j g
  obtain ⟨e, h⟩ := pushout_iso (ht g)
  have w : chartPullback R (underlying η) g = e.hom := by
    apply ExtendScalars.hom_ext
    intro x
    exact (chartPullback_one_tmul R (underlying η) g x).trans (h x).symm
  rw [w]
  exact e.isIso_hom
end
end NilEtale

namespace CoverCharts

section
variable {f} [Smooth f] {C E : DiagonalChart f} {a b : SimplexCategory}

/-- Compare the two augmentations on ordinary PD envelopes. Both kill
the PD ideal, so it suffices to compare polynomial evaluations. -/
private theorem augmentation_natural (g : C.Refines E) (θ : a ⟶ b) {m r n s : ℕ+}
    (hm : n ≤ m) (hr : s ≤ r) :
    (E.augmentation N b.len n s).comp (DiagonalChart.coefficientMap N g θ hm hr) =
      (X.presheaf.map (homOfLE g.subset).op).hom.comp (C.augmentation N a.len m r) := by
  let res := (X.presheaf.map (homOfLE g.subset).op).hom
  obtain ⟨ε, he, ke, pe⟩ := DiagonalChart.pdEnvelope_residue C a.len
  obtain ⟨η, hh, kh, ph⟩ := DiagonalChart.pdEnvelope_residue E b.len
  let k := (DiagonalChart.pdMap_exists g θ).exists.choose
  have hk := (DiagonalChart.pdMap_exists g θ).exists.choose_spec
  let σ := MvPolynomial.rename (R := A ⧸ G.I) fun i : Fin (a.len+1) × C.V =>
    (θ.toOrderHom i.1, (⟨res i.2.val, g.members _ i.2.property⟩ : E.V))
  have hσ : k.comp (C.pdEnvelope a.len).algebraMap.toRingHom =
      (E.pdEnvelope b.len).algebraMap.toRingHom.comp σ.toRingHom := hk.2
  have w : η.comp k = res.comp ε := by
    apply FactorialCharts.augmentation_ext (C.pdEnvelope a.len) _ _
    · intro x hx
      exact kh.ge (hk.1.ideal_comp (Ideal.mem_map_of_mem _ hx))
    · intro x hx
      exact (congrArg res (RingHom.mem_ker.mp (ke.ge hx))).trans (map_zero res)
    have hres : res.comp (openScalars f C.U) = openScalars f E.U := by
      have H : ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
          X.presheaf.map (homOfLE (le_top : C.U ≤ ⊤)).op) ≫
          X.presheaf.map (homOfLE g.subset).op =
          (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
          X.presheaf.map (homOfLE (le_top : E.U ≤ ⊤)).op := by
        simp only [Category.assoc, ← Functor.map_comp]
        rfl
      exact congrArg CommRingCat.Hom.hom H
    apply MvPolynomial.ringHom_ext
    · intro z
      exact (congrArg η ((RingHom.congr_fun hσ (MvPolynomial.C z)).trans
        (congrArg (E.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.rename_C _ _)))).trans
        (((RingHom.congr_fun ph (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _)).trans
          ((RingHom.congr_fun hres z).symm.trans (congrArg res
            ((RingHom.congr_fun pe (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _)).symm)))
    · intro i
      exact (congrArg η ((RingHom.congr_fun hσ (MvPolynomial.X i)).trans
        (congrArg (E.pdEnvelope b.len).algebraMap.toRingHom (MvPolynomial.rename_X _ _)))).trans
        (((RingHom.congr_fun ph (MvPolynomial.X _)).trans (MvPolynomial.eval₂Hom_X' _ _ _)).trans
          (congrArg res ((RingHom.congr_fun pe (MvPolynomial.X i)).trans
            (MvPolynomial.eval₂Hom_X' _ _ _)).symm))
  have we := DiagonalChart.augmentation_comp_quotient N C a.len m r ε he ke pe
  have wh := DiagonalChart.augmentation_comp_quotient N E b.len n s η hh kh ph
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  exact (RingHom.congr_fun wh (DiagonalChart.envelopeMap N g θ x)).trans
    ((congrArg η (RingHom.congr_fun (DiagonalChart.reduction_natural N g θ) x).symm).trans
      ((RingHom.congr_fun w (C.reduction a.len N x)).trans
        (congrArg res (RingHom.congr_fun we x).symm)))
end

section
variable [Smooth f]

/-- Include a chart at finite precision with its full open subset. -/
@[expose] def chart : PrecisionIndex f ⥤ (PrismaticOpen N f)ᵒᵖ where
  obj i := op ⟨i, ⊤⟩
  map t := Quiver.Hom.op (show PrismaticOpen.Hom _ _ from ⟨t, le_top⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "R" => PrismaticOpen.crystalRings f N
local notation "D" => chart f N ⋙ R

/-- Evaluate sections on the whole chart via its augmentation. -/
@[expose] def residue (i : PrecisionIndex f) : (D).obj i →+* Γ(X, i.1.1.U) :=
  (DiagonalChart.augmentation N i.1.1 i.1.2.len i.2.1 i.2.2).comp (Scheme.ΓSpecIso _).hom.hom

private theorem residue_square {i j : PrecisionIndex f} (g : i ⟶ j) :
    (D).map g ≫ CommRingCat.ofHom (residue f N j) =
      CommRingCat.ofHom (residue f N i) ≫
        X.presheaf.map (homOfLE (DiagonalChart.Refines.subset (leOfHom g.1.1))).op := by
  let u := DiagonalChart.coefficientMap N (leOfHom g.1.1) g.1.2
    (leOfHom g.2).1 (leOfHom g.2).2
  let x := (X.presheaf.map (homOfLE (DiagonalChart.Refines.subset (leOfHom g.1.1))).op).hom
  apply CommRingCat.hom_ext
  exact ((AffineCharts.spec_square (CommRingCat.ofHom u)
    (x.comp (i.1.1.augmentation N i.1.2.len i.2.1 i.2.2))
    (j.1.1.augmentation N j.1.2.len j.2.1 j.2.2)).mpr
      (augmentation_natural N (leOfHom g.1.1) g.1.2 (leOfHom g.2).1 (leOfHom g.2).2))

/-- The map from global sections to the residual affine is surjective with nil kernel. -/
theorem residue_nil (hc : G.IsICrystalline) (i : PrecisionIndex f) :
    Function.Surjective (residue f N i) ∧ ∀ x ∈ RingHom.ker (residue f N i), IsNilpotent x := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of
    (i.1.1.coefficient i.1.2.len N i.2.1 i.2.2))).commRingCatIsoToRingEquiv
  refine ⟨(DiagonalChart.augmentation_exists N i.1.1 i.1.2.len i.2.1 i.2.2).exists.choose_spec.1.comp
    e.surjective, fun x hx => ?_⟩
  have h := DiagonalChart.augmentation_nil N i.1.1 i.1.2.len hc i.2.1 i.2.2 (e x) hx
  exact (e.symm_apply_apply x) ▸ h.map e.symm.toRingHom

/-- Paper: Complete Example II.3.4.2.3, p. 185. Lift the restriction of the cover on
affine opens to the entire diagram of whole charts. -/
theorem lift_whole {Z : Scheme.{u}} (p : Z ⟶ X) [IsFinite p] [Etale p]
    (hn : ∀ i, Function.Surjective (residue f N i) ∧
      ∀ x ∈ RingHom.ker (residue f N i), IsNilpotent x) :
    ∃ (T : PrecisionIndex f ⥤ CommRingCat.{u}) (a : (D) ⟶ T),
      (∀ i, NilEtale.finiteEtale (a.app i)) ∧
      (∀ {i j} (t : i ⟶ j), IsPushout (a.app i) ((D).map t) (T.map t) (a.app j)) ∧
      ∀ i, ∃ φ : T.obj i ⟶ Γ(Z, p ⁻¹ᵁ i.1.1.U),
        IsPushout (a.app i) (CommRingCat.ofHom (residue f N i)) φ (p.app i.1.1.U) := by
  let U := chart f N ⋙ (PrismaticOpen.toOpens f N).op
  let B := U ⋙ X.presheaf
  let E := U ⋙ (TopologicalSpace.Opens.map p.base).op ⋙ Z.presheaf
  let π : (D) ⟶ B := ⟨fun i => CommRingCat.ofHom (residue f N i),
    fun _ _ g => residue_square f N g⟩
  let b : B ⟶ E := ⟨fun i => p.app i.1.1.U, fun _ _ g => p.naturality (U.map g)⟩
  exact NilEtale.lift_diagram π b hn (fun i => NilEtale.affine_etale p i.1.1.affine)
    fun {i j} g => NilEtale.affine_square p i.1.1.affine j.1.1.affine
      (DiagonalChart.Refines.subset (leOfHom g.1.1))

private def index : (PrismaticOpen N f)ᵒᵖ ⥤ PrecisionIndex f where
  obj i := i.unop.index
  map g := g.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private def toOpen : index f N ⋙ chart f N ⟶ 𝟭 _ where
  app i := (PrismaticOpen.inclusion (N := N) (f := f) ⟨i.unop.index, ⊤⟩ i.unop.W le_top).op
  naturality i j g := by
    apply Quiver.Hom.unop_inj
    apply (PrismaticOpen.Hom.eq_iff _ _).mpr
    exact (Category.comp_id g.unop.indices).trans (Category.id_comp g.unop.indices).symm

private def restrictOpen : index f N ⋙ (D) ⟶ R := Functor.whiskerRight (toOpen f N) (R)

/-- Paper: Complete Example II.3.4.2.3, p. 185. Extend the lifted algebras to the opens
by base change. Restriction to a whole chart is an isomorphism. -/
theorem extend_opens (T : PrecisionIndex f ⥤ CommRingCat.{u}) (a : (D) ⟶ T)
    (he : ∀ i, NilEtale.finiteEtale (a.app i))
    (ht : ∀ {i j} (t : i ⟶ j), IsPushout (a.app i) ((D).map t) (T.map t) (a.app j)) :
    ∃ (S : (PrismaticOpen N f)ᵒᵖ ⥤ CommRingCat.{u}) (η : R ⟶ S),
      (∀ i, NilEtale.finiteEtale (η.app i)) ∧
      (∀ {i j} (t : i ⟶ j), IsPushout (η.app i) ((R).map t) (S.map t) (η.app j)) ∧
      ∀ i, ∃ e : T.obj i ≅ S.obj ((chart f N).obj i), a.app i ≫ e.hom = η.app ((chart f N).obj i) := by
  obtain ⟨S, η, hη, hs, h⟩ := NilEtale.extend (Functor.whiskerLeft (index f N) a)
    (restrictOpen f N) (fun i => he i.unop.index) (fun {_ _} g => ht g.unop.indices)
  refine ⟨S, η, hη, hs, fun i => ?_⟩
  have hi : (restrictOpen f N).app ((chart f N).obj i) = 𝟙 ((D).obj i) :=
    (R).map_id ((chart f N).obj i)
  obtain ⟨e, he⟩ := h ((chart f N).obj i) (show IsIso ((R).map (𝟙 ((chart f N).obj i))) by infer_instance)
  exact ⟨e, he.trans ((congrArg (· ≫ η.app _) hi).trans (Category.id_comp _))⟩
end
end CoverCharts

/-- The additive sheaf condition on a cartesian finite étale algebra gives the ring sheaf condition. -/
theorem CoverCharts.sheaf [Smooth f]
    {S : (PrismaticOpen N f)ᵒᵖ ⥤ CommRingCat.{u}} (η : PrismaticOpen.crystalRings f N ⟶ S)
    (he : ∀ i, NilEtale.finiteEtale (η.app i))
    (ht : ∀ {i j} (g : i ⟶ j), IsPushout (η.app i) ((PrismaticOpen.crystalRings f N).map g)
      (S.map g) (η.app j)) : Presheaf.IsSheaf (PrismaticOpen.topology f N) S := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget (PrismaticOpen.topology f N) S (forget CommRingCat.{u})).mpr
  exact (Presheaf.isSheaf_iff_isSheaf_forget (PrismaticOpen.topology f N)
    (NilEtale.underlying η).presheaf (forget AddCommGrpCat)).mp
    (PrismaticOpen.cartesian_sheaf f N _ (NilEtale.underlying_cartesian η he ht))

end Masullo.ADIV
