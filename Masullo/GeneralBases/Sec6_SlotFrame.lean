module

public import Masullo.GeneralBases.Sec6_SlotLine
public import Masullo.GeneralBases.Sec5a
import StacksFrontier.RingTheory.Smooth.Lifting
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! The product of a framed chart has independent étale coordinates in
each slot. We give the mapping property of its truncation, using the
lifting arguments of §§3 and 5. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

open AffineCris
open scoped PiTensorProduct
variable {T : CrystalPresentation S}

/-- Formal unramifiedness plus finite generation gives uniqueness even when
the ideal of the thickening is only locally nilpotent. -/
private theorem nilLift_unique {P B C : Type*} [CommRing P] [CommRing B] [CommRing C]
    [Algebra P B] [Algebra P C] [Algebra.FiniteType P B] [Algebra.FormallyUnramified P B]
    (I : Ideal C) (hn : Ideal.IsLocallyNilpotent I) {f g : B →ₐ[P] C}
    (h : ∀ b, f b - g b ∈ I) : f = g := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := P) (A := B)
  let D := (fun b ↦ f b - g b) '' (s : Set B)
  let J := Ideal.span D
  have hJ : IsNilpotent J := isNilpotent_of_fg hn
    (Ideal.span_le.mpr (by rintro _ ⟨b, _, rfl⟩; exact h b))
    (Submodule.fg_span (s.finite_toSet.image _))
  apply Algebra.FormallyUnramified.ext J hJ
  have heq : (Ideal.Quotient.mkₐ P J).comp f = (Ideal.Quotient.mkₐ P J).comp g := by
    refine AlgHom.ext_of_adjoin_eq_top hs (fun b hb ↦ ?_)
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨b, hb, rfl⟩)
  exact AlgHom.congr_fun heq

/-- Prescribing lifts of the étale coordinates gives a unique lift of the
entire presenting algebra on any crystalline thickening. -/
private theorem coordinateLift (q : T.Frame) (X : Cris S) (v : Fin q.dim → X.B)
    (hv : ∀ i, X.augmentation (v i) = T.π (q.coord i)) :
    ∃! f : T.P →ₐ[A] X.B, X.augmentation.comp f = T.π ∧ ∀ j, f (q.coord j) = v j := by
  let C := MvPolynomial (Fin q.dim) A
  let p := MvPolynomial.aeval (R := A) q.coord
  let h := MvPolynomial.aeval (R := A) v
  let : Algebra C T.P := p.toRingHom.toAlgebra
  let : Algebra C X.B := h.toRingHom.toAlgebra
  let : Algebra.Etale C T.P := q.etale
  have he : X.augmentation.comp h = T.π.comp p := MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, h, p, MvPolynomial.aeval_X, hv]
  let I := RingHom.ker X.augmentation.toRingHom
  have hn : Ideal.IsLocallyNilpotent I := by
    rw [show I = X.B.ideal from X.ker_eq]
    obtain ⟨m, n, hb⟩ := X.bounded
    exact fun x hx ↦ ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot X.B.dividedPowers
      m.pos n.pos hb x hx⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective X.surjective
  let g : T.P →ₐ[C] X.B ⧸ I := {
    __ := (e.symm.toAlgHom.comp T.π).toRingHom
    commutes' := fun c ↦ e.injective (by
      change e (e.symm (T.π (p c))) = e (Ideal.Quotient.mk I (h c))
      exact (e.apply_symm_apply _).trans ((AlgHom.congr_fun he c).symm.trans
        (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective (h c)).symm)) }
  obtain ⟨l, hl⟩ := main_theorem07K4 C T.P X.B I hn g
  let f : T.P →ₐ[A] X.B := {
    __ := l.toRingHom
    commutes' := fun a ↦ (congrArg l (MvPolynomial.aeval_C q.coord a).symm).trans
      ((l.commutes (MvPolynomial.C a)).trans (MvPolynomial.aeval_C v a)) }
  have hf : X.augmentation.comp f = T.π := AlgHom.ext fun x ↦
    (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective (f x)).symm.trans
      ((congrArg e (AlgHom.congr_fun hl x)).trans (e.apply_symm_apply _))
  refine ⟨f, ⟨hf, fun j ↦ (congrArg l (MvPolynomial.aeval_X q.coord j).symm).trans
    ((l.commutes (MvPolynomial.X j)).trans (MvPolynomial.aeval_X v j))⟩, ?_⟩
  intro f' hf'
  have hp : f'.comp p = h := MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, h, p, MvPolynomial.aeval_X, hf'.2]
  let l' : T.P →ₐ[C] X.B := { __ := f'.toRingHom, commutes' := AlgHom.congr_fun hp }
  have hl' : l' = l := nilLift_unique I hn fun b ↦ by
    apply RingHom.mem_ker.mpr
    exact (X.augmentation.map_sub _ _).trans
      (sub_eq_zero.mpr ((AlgHom.congr_fun hf'.1 b).trans (AlgHom.congr_fun hf b).symm))
  exact AlgHom.ext fun x ↦ congrArg (fun z : T.P →ₐ[C] X.B ↦ z x) hl'

private theorem factor_at_level (T : CrystalPresentation S) (r : ℕ) (X : Cris S)
    (hb : (((r+1).factorial : ℕ) : X.B) • X.B.dividedPowers.pdFiltration (r+1) = ⊥)
    (f : T.P →ₐ[A] X.B) (hf : X.augmentation.comp f = T.π) :
    ∃! h : T.fiber r ⟶ X, h.hom.toRingHom.comp (T.parameterMap r) = f.toRingHom := by
  let m : ℕ+ := ⟨(r+1).factorial, Nat.factorial_pos _⟩
  let n : ℕ+ := ⟨r+1, Nat.zero_lt_succ _⟩
  let J := RingHom.ker T.π.toRingHom
  let U : CompatibleTarget A (algebraMap A T.P) J := {
    object := X.B
    map := f.toRingHom
    carries := Ideal.map_le_iff_le_comap.mpr fun x hx => by
      rw [← X.ker_eq]
      exact RingHom.mem_ker.mpr ((AlgHom.congr_fun hf x).trans (RingHom.mem_ker.mp hx))
    compat := f.comp_algebraMap ▸ X.compatible }
  obtain ⟨g, hg, huniq⟩ := truncatedCompatibleEnvelope_existsUnique A _ J m n U hb
  let g' : (T.fiber r).B →ₐ[A] X.B :=
    { __ := g
      commutes' := fun a => (DFunLike.congr_fun hg.1 (algebraMap A T.P a)).trans (f.commutes a) }
  let Y := T.fiber r
  have haug (t : T.P) : Y.augmentation (T.parameterMap r t) = T.π t :=
    DFunLike.congr_fun (Cris.presentation_augmentation S T.π T.surjective m n).choose_spec.1 t
  have hover : X.augmentation.comp g' = Y.augmentation := by
    ext y
    obtain ⟨t, ht⟩ := T.surjective (Y.augmentation y)
    have hz : y - T.parameterMap r t ∈ Y.B.ideal := by
      rw [← Y.ker_eq]
      apply RingHom.mem_ker.mpr
      change Y.augmentation (y - T.parameterMap r t) = 0
      rw [map_sub Y.augmentation, haug, ht, sub_self]
    have hz' := hg.2.ideal_comp (Ideal.mem_map_of_mem g hz)
    have hh : X.augmentation (g' (y - T.parameterMap r t)) = 0 :=
      RingHom.mem_ker.mp (X.ker_eq.symm ▸ hz')
    have he : g' (T.parameterMap r t) = f t := DFunLike.congr_fun hg.1 t
    rw [map_sub g', map_sub X.augmentation, he, show X.augmentation (f t) = T.π t from AlgHom.congr_fun hf t, ht,
      sub_eq_zero] at hh
    exact hh
  refine ⟨⟨g', hg.2, hover⟩, hg.1, fun h hh => ?_⟩
  exact Cris.Hom.ext (AlgHom.toRingHom_injective (huniq h.hom.toRingHom ⟨hh, h.pd⟩))

variable {P : Type u} [CommRing P] [Algebra A P]

private theorem tensor_hom_existsUnique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Type u} [CommRing Q] [Algebra A Q] (f : ι → P →ₐ[A] Q) :
    ∃! a : (⨂[A] _ : ι, P) →ₐ[A] Q, ∀ i, a.comp (PiTensorProduct.singleAlgHom i) = f i := by
  let m := (MultilinearMap.mkPiAlgebra A ι Q).compLinearMap (fun i ↦ (f i).toLinearMap)
  have hm (x : ι → P) : m x = ∏ i, f i (x i) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  have ha (i : ι) : a.comp (PiTensorProduct.singleAlgHom i) = f i := by
    apply AlgHom.ext
    intro x
    change PiTensorProduct.lift m (PiTensorProduct.tprod A (MonoidHom.mulSingle _ i x)) = f i x
    rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  exact ⟨a, ha, fun a' ha' ↦ PiTensorProduct.algHom_ext fun i ↦ (ha' i).trans (ha i).symm⟩

private theorem tensorAugmentation_single (π : P →ₐ[A] S.R) (k : ℕ) (i : Fin (k + 1)) :
    (tensorAugmentation S π k).comp (PiTensorProduct.singleAlgHom i) = π :=
  (exists_tensorAugmentation S π k).exists.choose_spec i

private theorem parameters (U : CrystalPresentation S) (n : ℕ) :
    ∃ p : U.P →ₐ[A] (U.fiber n).B, p.toRingHom = U.parameterMap n ∧
      (U.fiber n).augmentation.comp p = U.π :=
  ⟨{__ := U.parameterMap n, commutes' := fun _ ↦ rfl},rfl,
    AlgHom.toRingHom_injective (Cris.presentation_augmentation S U.π U.surjective
      ⟨(n+1).factorial,Nat.factorial_pos _⟩ ⟨n+1,Nat.succ_pos _⟩).choose_spec.1⟩

private theorem tensor_lift (q : T.Frame) (k : ℕ) (Z : Cris S)
    (v : Fin (k+1) × Fin q.dim → Z.B)
    (hv : ∀ i j, Z.augmentation (v (i,j)) = T.π (q.coord j)) :
    ∃! f : (⨂[A] _ : Fin (k+1), T.P) →ₐ[A] Z.B,
      Z.augmentation.comp f = tensorAugmentation S T.π k ∧
      ∀ i j, (f.comp (PiTensorProduct.singleAlgHom i)) (q.coord j) = v (i,j) := by
  choose p hp hu using fun i ↦ coordinateLift q Z (fun j ↦ v (i,j)) (hv i)
  obtain ⟨f,hf,h⟩ := tensor_hom_existsUnique p
  refine ⟨f,⟨PiTensorProduct.algHom_ext (fun i ↦ ?_), fun i j ↦ ?_⟩,fun g hg ↦ h g ?_⟩
  · rw [AlgHom.comp_assoc,hf,(hp i).1,tensorAugmentation_single]
  · rw [hf]; exact (hp i).2 j
  · intro i
    exact hu i _ ⟨by rw [← AlgHom.comp_assoc,hg.1,tensorAugmentation_single],hg.2 i⟩

/-- An arbitrary lift of all the coordinates, independently in each copy
of the presentation, determines a unique crystalline arrow. -/
public theorem lift_coordinates (q : T.Frame) (k n : ℕ) (Z : Cris S)
    (hZ : Bound Z n) (v : Fin (k+1) × Fin q.dim → Z.B)
    (hv : ∀ i, Z.augmentation (v i) = (level S T.π T.surjective k n).augmentation
      (factor S T.π T.surjective k n i.1 (q.coord i.2))) :
    ∃! u : level S T.π T.surjective k n ⟶ Z, ∀ i,
      u.hom (factor S T.π T.surjective k n i.1 (q.coord i.2)) = v i := by
  let U : CrystalPresentation S := {
    P := ⨂[A] _ : Fin (k+1), T.P
    smooth := tensorPower_smooth (A := A) (P := T.P) k
    π := tensorAugmentation S T.π k
    surjective := tensorAugmentation_surjective S T.π T.surjective k }
  let e (i : Fin (k+1)) := PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (k+1) ↦ T.P) i
  obtain ⟨p,rp,hp⟩ := parameters U n
  have he (i : Fin (k+1)) (j : Fin q.dim) : p (e i (q.coord j)) =
      factor S T.π T.surjective k n i (q.coord j) :=
    DFunLike.congr_fun rp _
  have hv' (i j) : Z.augmentation (v (i,j)) = T.π (q.coord j) := by
    refine (hv (i,j)).trans ?_
    change (U.fiber n).augmentation (factor S T.π T.surjective k n i (q.coord j)) = _
    rw [← he]
    exact (AlgHom.congr_fun hp _).trans (AlgHom.congr_fun (tensorAugmentation_single T.π k i) _)
  obtain ⟨f,⟨hf,hc⟩,hu⟩ := tensor_lift q k Z v hv'
  obtain ⟨u,hy,hyu⟩ := factor_at_level U n Z hZ f hf
  refine ⟨u,fun ⟨i,j⟩ ↦ ?_,fun g hg ↦ hyu g ?_⟩
  · exact (DFunLike.congr_fun hy (e i (q.coord j))).trans (hc i j)
  · have h : g.hom.comp p = f := hu (g.hom.comp p)
      ⟨AlgHom.ext fun z ↦ (AlgHom.congr_fun g.over (p z)).trans (AlgHom.congr_fun hp z), fun i j ↦ by
        change g.hom (p (e i (q.coord j))) = _
        rw [he]; exact hg (i,j)⟩
    rw [← rp]; exact congrArg AlgHom.toRingHom h

end Masullo.Slot
