module

public import Masullo.GeneralBases.PDPoly
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.GeneralBases.Sec2a_Imports

/-! # Divided power coordinates along a smooth section

GB v1, §2.1, Proposition 2.1.1 (`dqt`) and Remarks 2.1.2–2.1.3, pp. 4–5.
-/

public section
noncomputable section

namespace Masullo
open CategoryTheory
universe u

/-- Paper: GB Proposition 2.1.1, p. 4–5. For an augmented algebra smooth over
`R`, the chosen equations lift an `R`-basis of the conormal module of the section.
The augmentation splits the structure map since it is an `R`-algebra map to `R`. -/
structure SmoothSectionCoordinates {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (π : P →ₐ[R] R) (d : ℕ) where
  smooth : Algebra.Smooth R P
  f : Fin d → RingHom.ker π.toRingHom
  basis : Module.Basis (Fin d) R (RingHom.ker π.toRingHom).Cotangent
  class_eq_basis (i : Fin d) : (RingHom.ker π.toRingHom).toCotangent (f i) = basis i

namespace PDPoly

/-- Paper: GB Proposition 2.1.1, p. 5. The quotient of the PD polynomial algebra by
`m` times the `n`th PD filtration ideal of its augmentation ideal, with the image
ideal, its descended powers and compatibility over the given PD base. -/
@[expose] def truncatedTarget (d : ℕ) (R : DividedPowerRing.{u}) (m n : ℕ+) :
    CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X)) :=
  let T := compatibleTarget d R
  let K := truncationIdeal T.object m n
  let q := Ideal.Quotient.mk K
  let hK := truncationIdeal_isSubDPIdeal T.object m n
  let hInf : T.object.dividedPowers.IsSubDPIdeal (K ⊓ T.object.ideal) :=
    (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  let δ := DividedPowers.Quotient.dividedPowers T.object.dividedPowers hInf
  { object := .of (PDPoly R d ⧸ K) ((augIdeal R d).map q) δ
    map := q.comp T.map
    carries := (Ideal.map_map ..).symm.le.trans (Ideal.map_mono T.carries)
    compat := CompatibleTarget.quotient_compatible R _ _ T K hK.isSubideal δ
      (DividedPowers.Quotient.isDPMorphism T.object.dividedPowers hInf) }

section

private theorem truncatedTarget_quotient_isDPMorphism (d : ℕ) (R : DividedPowerRing.{u}) (m n : ℕ+) :
    let D := compatibleTarget d R
    let K := truncationIdeal D.object m n
    D.object.dividedPowers.IsDPMorphism (truncatedTarget d R m n).object.dividedPowers
      (Ideal.Quotient.mk K) := by
  let D := compatibleTarget d R
  let K := truncationIdeal D.object m n
  have hK := truncationIdeal_isSubDPIdeal D.object m n
  have hInf : D.object.dividedPowers.IsSubDPIdeal (K ⊓ D.object.ideal) :=
    (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  exact DividedPowers.Quotient.isDPMorphism D.object.dividedPowers hInf

end

/-- Paper: GB Proposition 2.1.1, p. 5. The quotient map takes the divided powers
of an augmented polynomial to the divided powers of its residue class. -/
theorem truncatedTarget_dpow_mk (d : ℕ) (R : DividedPowerRing.{u}) (m n : ℕ+)
    (k : ℕ) (x : PDPoly R d) (hx : x ∈ augIdeal R d) :
    let q := Ideal.Quotient.mk (truncationIdeal (compatibleTarget d R).object m n)
    (truncatedTarget d R m n).object.dividedPowers.dpow k (q x) = q ((gamma R d).dpow k x) := by
  exact ((truncatedTarget_quotient_isDPMorphism d R m n).map_dpow hx).symm

section

open scoped Pointwise

private theorem truncatedTarget_bounded (d : ℕ) (R : DividedPowerRing.{u}) (m n : ℕ+) :
    let Q := truncatedTarget d R m n
    ((m : ℕ) : Q.object) • Q.object.dividedPowers.pdFiltration n = ⊥ := by
  let D := compatibleTarget d R
  let K := truncationIdeal D.object m n
  let q := Ideal.Quotient.mk K
  have hq : (D.object.dividedPowers.pdFiltration n).map q =
      (truncatedTarget d R m n).object.dividedPowers.pdFiltration n :=
    (truncatedTarget_quotient_isDPMorphism d R m n).map_pdFiltration_eq rfl n
  have h : (((m : ℕ) : D.object) • D.object.dividedPowers.pdFiltration n).map q = ⊥ :=
    Ideal.map_quotient_self K
  rw [Ideal.map_pointwise_smul, map_natCast, hq] at h
  exact h

private theorem truncatedTarget_existsUnique (d : ℕ) (R : DividedPowerRing.{u}) (m n : ℕ+)
    (T : CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X)))
    (hT : ((m : ℕ) : T.object) • T.object.dividedPowers.pdFiltration n = ⊥) :
    let Q := truncatedTarget d R m n
    ∃! g : Q.object →+* T.object, g.comp Q.map = T.map ∧
      Q.object.dividedPowers.IsDPMorphism T.object.dividedPowers g := by
  let D := compatibleTarget d R
  let Q := truncatedTarget d R m n
  let K := truncationIdeal D.object m n
  let q := Ideal.Quotient.mk K
  have hq := truncatedTarget_quotient_isDPMorphism d R m n
  obtain ⟨f, hf, hu⟩ := isCompatibleEnvelope d R T
  have hkill : K.map f ≤ ⊥ := by
    show (((m : ℕ) : D.object) • D.object.dividedPowers.pdFiltration n).map f ≤ ⊥
    rw [Ideal.map_pointwise_smul, map_natCast, ← hT]
    exact smul_mono_right _ (hf.2.map_pdFiltration_le n)
  have hz : K ≤ RingHom.ker f := (Ideal.map_eq_bot_iff_le_ker f).mp (le_bot_iff.mp hkill)
  let g := Ideal.Quotient.lift K f hz
  have hg : g.comp q = f := Ideal.Quotient.lift_comp_mk K f hz
  have hgdp : Q.object.dividedPowers.IsDPMorphism T.object.dividedPowers g :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ q g rfl hq (hg.symm ▸ hf.2)
  refine ⟨g, ⟨?_, hgdp⟩, fun k hk ↦ ?_⟩
  · show g.comp (q.comp D.map) = T.map
    rw [← RingHom.comp_assoc, hg, hf.1]
  · show (k : (D.object ⧸ K) →+* T.object) = g
    apply Ideal.Quotient.ringHom_ext (I := K)
    exact (hu _ ⟨(RingHom.comp_assoc _ _ _).trans hk.1, hk.2.comp _ hq⟩).trans hg.symm

end

end PDPoly

variable (R : DividedPowerRing.{u}) {P : Type u} [CommRing P] [Algebra R P]
  (π : P →ₐ[R] R) {d : ℕ}

section

private theorem sub_section_mem_ker (x : P) :
    x - algebraMap R P (π x) ∈ RingHom.ker π.toRingHom := by
  show π (x - algebraMap R P (π x)) = 0
  rw [map_sub, π.commutes]
  exact sub_self (π x)

private def sectionCotangentProjection : P →ₗ[R] (RingHom.ker π.toRingHom).Cotangent :=
  let I := RingHom.ker π.toRingHom
  let proj : P →ₗ[R] I :=
    { toFun := fun x ↦ ⟨x - algebraMap R P (π x), sub_section_mem_ker R π x⟩
      map_add' := fun x y ↦ Subtype.ext (by
        simp only [map_add, Submodule.coe_add]
        abel)
      map_smul' := fun a x ↦ Subtype.ext (by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_smul, smul_sub]
        exact congrArg (a • x - ·) ((Algebra.linearMap R P).map_smul a (π x))) }
  (I.toCotangent.restrictScalars R).comp proj

private theorem sectionCotangentProjection_mem {x : P} (hx : x ∈ RingHom.ker π.toRingHom) :
    sectionCotangentProjection R π x = (RingHom.ker π.toRingHom).toCotangent ⟨x, hx⟩ := by
  have h : π x = 0 := RingHom.mem_ker.mp hx
  apply congrArg (RingHom.ker π.toRingHom).toCotangent
  exact Subtype.ext (show x - algebraMap R P (π x) = x by rw [h, map_zero, sub_zero])

private theorem sectionCotangentProjection_algebraMap (a : R) :
    sectionCotangentProjection R π (algebraMap R P a) = 0 := by
  rw [← map_zero (RingHom.ker π.toRingHom).toCotangent]
  apply congrArg (RingHom.ker π.toRingHom).toCotangent
  exact Subtype.ext (show algebraMap R P a - algebraMap R P (π (algebraMap R P a)) = 0 by
    rw [π.commutes]
    exact sub_self (algebraMap R P a))

private theorem sectionCotangentProjection_mul (x y : P) :
    sectionCotangentProjection R π (x * y) =
      π x • sectionCotangentProjection R π y + π y • sectionCotangentProjection R π x := by
  let I := RingHom.ker π.toRingHom
  let x₀ := algebraMap R P (π x)
  let y₀ := algebraMap R P (π y)
  let a : I := ⟨x - x₀, sub_section_mem_ker R π x⟩
  let b : I := ⟨y - y₀, sub_section_mem_ker R π y⟩
  have he : x * y - algebraMap R P (π (x * y)) =
      (π x • b + π y • a + a * b : I).val := by
    show x * y - algebraMap R P (π (x * y)) =
      π x • (y - y₀) + π y • (x - x₀) + (x - x₀) * (y - y₀)
    simp only [map_mul, Algebra.smul_def, x₀, y₀]
    ring
  have hab : I.toCotangent (a * b) = 0 :=
    (I.toCotangent_eq_zero _).mpr (pow_two I ▸ Ideal.mul_mem_mul a.property b.property)
  let q := I.toCotangent.restrictScalars R
  show I.toCotangent ⟨_, _⟩ = π x • q b + π y • q a
  calc
    _ = q (π x • b + π y • a + a * b) := congrArg I.toCotangent (Subtype.ext he)
    _ = _ := by rw [map_add, map_add, map_smul, map_smul,
      show q (a * b) = 0 from hab, add_zero]

end

section

variable {S : Type*} [CommRing S] [Algebra R S]

private theorem correct_coordinate_lift (c : SmoothSectionCoordinates π d) (N K : Ideal S)
    (hKN : K ≤ N) (hNK : N * K = ⊥) (v : Fin d → S) (f : P →ₐ[R] S)
    (hf : ∀ x ∈ RingHom.ker π.toRingHom, f x ∈ N)
    (hv : ∀ i, v i - f (c.f i) ∈ K) :
    ∃ g : P →ₐ[R] S, (∀ x ∈ RingHom.ker π.toRingHom, g x ∈ N) ∧
      ∀ i, g (c.f i) = v i := by
  -- The conormal basis prescribes the correction on the square-zero layer.
  let w := c.basis.constr R (fun i ↦ (⟨v i - f (c.f i), hv i⟩ : K))
  let l := w.comp (sectionCotangentProjection R π)
  let b := K.subtype.restrictScalars R ∘ₗ l
  have hb (x : P) : b x ∈ K := (l x).property
  have hzero (x : S) (hx : x ∈ N) (y : P) : x * b y = 0 :=
    Ideal.mem_bot.mp (hNK ▸ Ideal.mul_mem_mul hx (hb y))
  have hd (x y : P) : b (x * y) = f x * b y + f y * b x := by
    have h (z : P) : f z - algebraMap R S (π z) ∈ N := by
      simpa only [map_sub, f.commutes] using hf _ (sub_section_mem_ker R π z)
    have hh (a z : P) : algebraMap R S (π a) * b z = f a * b z := by
      rw [← sub_eq_zero, ← sub_mul]
      exact hzero _ (by simpa only [neg_sub] using N.neg_mem (h a)) z
    show (K.subtype.restrictScalars R) (w (sectionCotangentProjection R π (x * y))) = _
    rw [sectionCotangentProjection_mul, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    show π x • b y + π y • b x = _
    rw [Algebra.smul_def, Algebra.smul_def, hh, hh]
  have hbC (a : R) : b (algebraMap R P a) = 0 := by
    show (K.subtype.restrictScalars R) (w (sectionCotangentProjection R π (algebraMap R P a))) = _
    rw [sectionCotangentProjection_algebraMap, map_zero, map_zero]
  let g : P →ₐ[R] S :=
    { toFun := fun x ↦ f x + b x
      map_one' := by rw [map_one, ← (algebraMap R P).map_one, hbC, add_zero]
      map_zero' := by rw [map_zero, map_zero, add_zero]
      map_add' := fun x y ↦ by rw [map_add, map_add]; abel
      map_mul' := fun x y ↦ by
        rw [map_mul, hd, add_mul, mul_add, mul_add, hzero _ (hKN (hb x)), add_zero]
        ring
      commutes' := fun r ↦ by rw [f.commutes, hbC, add_zero] }
  refine ⟨g, fun x hx ↦ N.add_mem (hf x hx) (hKN (hb x)), fun i ↦ ?_⟩
  show f (c.f i) + (w (sectionCotangentProjection R π (c.f i)) : S) = v i
  rw [sectionCotangentProjection_mem R π (c.f i).property, c.class_eq_basis, Module.Basis.constr_basis,
    add_sub_cancel]

end

section

private theorem coordinates_span_sup_sq (c : SmoothSectionCoordinates π d) :
    let I := RingHom.ker π.toRingHom
    I ≤ Ideal.span (Set.range fun i ↦ (c.f i : P)) ⊔ I ^ 2 := by
  let I := RingHom.ker π.toRingHom
  let L := Ideal.span (Set.range fun i ↦ (c.f i : P))
  show I ≤ L ⊔ I ^ 2
  intro x hx
  let x' : I := ⟨x, hx⟩
  let v := I.toCotangent.restrictScalars R
  let a := c.basis.repr (v x')
  let y : I := ∑ i, a i • c.f i
  have hy : v y = v x' := by
    calc
      v y = ∑ i, a i • c.basis i := by
        rw [show y = ∑ i, a i • c.f i from rfl, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (map_smul v _ _).trans
          (congrArg (a i • ·) (c.class_eq_basis i))
      _ = v x' := c.basis.sum_repr _
  have hyL : (y : P) ∈ L := by
    let j := I.subtype.restrictScalars R
    show j y ∈ L
    rw [show y = ∑ i, a i • c.f i from rfl, map_sum]
    refine L.sum_mem fun i _ ↦ (map_smul j _ _).symm ▸ ?_
    rw [Algebra.smul_def]
    exact L.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  have hxy : x - (y : P) ∈ I ^ 2 := I.toCotangent_eq.mp hy.symm
  exact Submodule.mem_sup.mpr ⟨y, hyL, _, hxy, add_sub_cancel _ _⟩

end

section

private theorem equal_coordinate_lifts {S : Type*} [CommRing S] [Algebra R S]
    (c : SmoothSectionCoordinates π d) (N K : Ideal S) (hNK : N * K = ⊥)
    (f g : P →ₐ[R] S) (hf : ∀ x ∈ RingHom.ker π.toRingHom, f x ∈ N)
    (hg : ∀ x ∈ RingHom.ker π.toRingHom, g x ∈ N)
    (hmod : ∀ x, f x - g x ∈ K) (hcoord : ∀ i, f (c.f i) = g (c.f i)) : f = g := by
  let I := RingHom.ker π.toRingHom
  have hkill {x y : S} (hx : x ∈ N) (hy : y ∈ K) : x * y = 0 :=
    Ideal.mem_bot.mp (hNK ▸ Ideal.mul_mem_mul hx hy)
  have hL : ∀ x ∈ Ideal.span (Set.range fun i ↦ (c.f i : P)), f x = g x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hcoord i
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x hx h =>
      have hxI : x ∈ I :=
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (c.f i).property)) hx
      have hh := hkill (hg x hxI) (hmod a)
      apply sub_eq_zero.mp
      simp only [smul_eq_mul, map_mul, h]
      rwa [mul_comm (f a), mul_comm (g a), ← mul_sub]
  have hI2 : ∀ x ∈ I ^ 2, f x = g x := by
    rw [pow_two]
    intro x hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      apply sub_eq_zero.mp
      rw [map_mul, map_mul, show f a * f b - g a * g b =
        f a * (f b - g b) + g b * (f a - g a) by ring,
        hkill (hf a ha) (hmod b), hkill (hg b hb) (hmod a), zero_add]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  apply AlgHom.ext
  intro x
  let a := algebraMap R P (π x)
  obtain ⟨y, hy, z, hz, he⟩ :=
    Submodule.mem_sup.mp (coordinates_span_sup_sq R π c (sub_section_mem_ker R π x))
  have hx : x = y + z + a := (sub_add_cancel x a).symm.trans
    (congrArg (· + a) he.symm)
  rw [hx, map_add, map_add, map_add, map_add, hL y hy, hI2 z hz,
    show f a = g a from (f.commutes _).trans (g.commutes _).symm]

private theorem existsUnique_coordinate_lift (c : SmoothSectionCoordinates π d) (k : ℕ)
    (hk : 0 < k) {S : Type u} [CommRing S] [Algebra R S] (N : Ideal S) (hN : N ^ k = ⊥)
    (v : Fin d → S) (hv : ∀ i, v i ∈ N) :
    ∃! f : P →ₐ[R] S, (∀ x ∈ RingHom.ker π.toRingHom, f x ∈ N) ∧
      ∀ i, f (c.f i) = v i := by
  revert S
  induction k, hk using Nat.le_induction with
  | base =>
    intro S _ _ N hN v hv
    rw [pow_one] at hN
    subst N
    let f := (Algebra.ofId R S).comp π
    have hf (x : P) (hx : x ∈ RingHom.ker π.toRingHom) : f x = 0 := by
      show algebraMap R S (π x) = 0
      rw [show π x = 0 from RingHom.mem_ker.mp hx, map_zero]
    refine ⟨f, ⟨fun x hx ↦ Ideal.mem_bot.mpr (hf x hx), fun i ↦
      (hf _ (c.f i).property).trans (Ideal.mem_bot.mp (hv i)).symm⟩, ?_⟩
    intro g hg
    apply equal_coordinate_lifts R π c ⊥ ⊤ (by rw [Ideal.bot_mul])
      g f hg.1 (fun x hx ↦ Ideal.mem_bot.mpr (hf x hx)) (fun x ↦ Submodule.mem_top)
    exact fun i ↦ (hg.2 i).trans ((hf _ (c.f i).property).trans (Ideal.mem_bot.mp (hv i)).symm).symm
  | succ k hk ih =>
    intro S _ _ N hN v hv
    -- Lift the map modulo the last nonzero power and correct its coordinate values.
    let K := N ^ k
    let q := Ideal.Quotient.mkₐ R K
    let N' := N.map q.toRingHom
    have hKN : K ≤ N := Ideal.pow_le_self (Nat.ne_of_gt hk)
    have hNK : N * K = ⊥ := (pow_succ' N k).symm.trans hN
    have hK : IsNilpotent K := ⟨2, by
      rw [pow_two]
      exact le_bot_iff.mp ((Ideal.mul_mono_left hKN).trans hNK.le)⟩
    have hN' : N' ^ k = ⊥ := by
      rw [← Ideal.map_pow]
      exact Ideal.map_quotient_self K
    obtain ⟨f', hf', huniq⟩ := ih N' hN' (fun i ↦ q (v i)) (fun i ↦
      Ideal.mem_map_of_mem q.toRingHom (hv i))
    let : Algebra.Smooth R P := c.smooth
    obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift K hK f'
    have hq (x : P) : q (f x) = f' x := AlgHom.congr_fun hf x
    have hfN (x : P) (hx : x ∈ RingHom.ker π.toRingHom) : f x ∈ N := by
      have hh : f x ∈ N'.comap q.toRingHom := by
        show q (f x) ∈ N'
        rw [hq]
        exact hf'.1 x hx
      have hcomap : N'.comap q.toRingHom = N := by
        show (N.map (Ideal.Quotient.mk K)).comap (Ideal.Quotient.mk K) = N
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hKN]
      rwa [hcomap] at hh
    obtain ⟨g, hg⟩ := correct_coordinate_lift R π c N K hKN hNK v f hfN fun i ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      show q (v i - f (c.f i)) = 0
      rw [map_sub, hq, hf'.2, sub_self]
    refine ⟨g, hg, fun g' hg' ↦ ?_⟩
    have hred (h : P →ₐ[R] S)
        (hh : (∀ x ∈ RingHom.ker π.toRingHom, h x ∈ N) ∧ ∀ i, h (c.f i) = v i) :
        q.comp h = f' :=
      huniq _ ⟨fun x hx ↦ Ideal.mem_map_of_mem q.toRingHom (hh.1 x hx),
        fun i ↦ by rw [AlgHom.comp_apply, hh.2]⟩
    refine equal_coordinate_lifts R π c N K hNK g' g hg'.1 hg.1 (fun x ↦ ?_)
      (fun i ↦ (hg'.2 i).trans (hg.2 i).symm)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    show q (g' x - g x) = 0
    rw [map_sub, show q (g' x) = q (g x) from AlgHom.congr_fun ((hred g' hg').trans (hred g hg).symm) x,
      sub_self]

end

section

private theorem section_coordinates_existsUnique (c : SmoothSectionCoordinates π d)
    (B : DividedPowerRing.{u}) (b : R →+* B) (hB : B.ideal ≤ (⊥ : Ideal B).radical)
    (v : Fin d → B) (hv : ∀ i, v i ∈ B.ideal) :
    ∃! f : P →+* B, f.comp (algebraMap R P) = b ∧
      (RingHom.ker π.toRingHom).map f ≤ B.ideal ∧ ∀ i, f (c.f i) = v i := by
  let I := RingHom.ker π.toRingHom
  let : Algebra R B := b.toAlgebra
  let N := Ideal.span (Set.range v)
  have hNB : N ≤ B.ideal := Ideal.span_le.mpr (Set.range_subset_iff.mpr hv)
  have hNfg : N.FG := Submodule.fg_span (Set.finite_range v)
  obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hNB.trans hB) hNfg
  have hn : N ^ (j + 1) = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right j.le_succ).trans hj)
  obtain ⟨f, hf, _⟩ := existsUnique_coordinate_lift R π c (j + 1) j.succ_pos N hn v
    (fun i ↦ Ideal.subset_span (Set.mem_range_self i))
  have hfB : I.map f.toRingHom ≤ B.ideal :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ hNB (hf.1 x hx)
  refine ⟨f.toRingHom, ⟨RingHom.ext fun a ↦ f.commutes a, hfB, hf.2⟩, fun g hg ↦ ?_⟩
  let g' : P →ₐ[R] B := { g with commutes' := DFunLike.congr_fun hg.1 }
  -- Both maps land in one finitely generated nilpotent ideal on the section ideal.
  let K := I.map f.toRingHom ⊔ I.map g
  let : Algebra.Smooth R P := c.smooth
  have hI : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective π
    (fun a ↦ ⟨algebraMap R P a, π.commutes a⟩)
  have hKfg : K.FG := Submodule.FG.sup (hI.map f.toRingHom) (hI.map g)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ((sup_le hfB hg.2.1).trans hB) hKfg
  have hK : K ^ (k + 1) = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right k.le_succ).trans hk)
  have hfK (x : P) (hx : x ∈ I) : f x ∈ K := Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)
  have hgK (x : P) (hx : x ∈ I) : g' x ∈ K := Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx)
  have hvK (i : Fin d) : v i ∈ K := hf.2 i ▸ hfK _ (c.f i).property
  obtain ⟨_, _, huniq⟩ := existsUnique_coordinate_lift R π c (k + 1) k.succ_pos K hK v hvK
  exact congrArg AlgHom.toRingHom ((huniq g' ⟨hgK, hg.2.2⟩).trans
    (huniq f ⟨hfK, hf.2⟩).symm)

end

section

private theorem existsUnique_dpIso_of_unique_maps {S : Type*} [CommRing S]
    {A B : DividedPowerRing.{u}} (a : S →+* A) (b : S →+* B)
    (f : A →+* B) (hf : f.comp a = b) (hfd : A.dividedPowers.IsDPMorphism B.dividedPowers f)
    (g : B →+* A) (hg : g.comp b = a) (hgd : B.dividedPowers.IsDPMorphism A.dividedPowers g)
    (hAA : ∀ k : A →+* A, k.comp a = a →
      A.dividedPowers.IsDPMorphism A.dividedPowers k → k = RingHom.id A)
    (hBB : ∀ k : B →+* B, k.comp b = b →
      B.dividedPowers.IsDPMorphism B.dividedPowers k → k = RingHom.id B)
    (hAB : ∀ k : A →+* B, k.comp a = b →
      A.dividedPowers.IsDPMorphism B.dividedPowers k → k = f) :
    ∃! e : A ≅ B, e.hom.toRingHom.comp a = b := by
  let e : A ≅ B :=
    { hom := DividedPowers.DPMorphism.mk' hfd
      inv := DividedPowers.DPMorphism.mk' hgd
      hom_inv_id := DividedPowers.DPMorphism.ext
        (congrArg DFunLike.coe
          (hAA (g.comp f) (by rw [RingHom.comp_assoc, hf, hg]) (hgd.comp _ hfd)))
      inv_hom_id := DividedPowers.DPMorphism.ext
        (congrArg DFunLike.coe
          (hBB (f.comp g) (by rw [RingHom.comp_assoc, hg, hf]) (hfd.comp _ hgd))) }
  exact ⟨e, hf, fun e' he' ↦ Iso.ext (DividedPowers.DPMorphism.ext
    (congrArg DFunLike.coe (hAB e'.hom.toRingHom he' e'.hom.isDPMorphism)))⟩

end

section

private theorem coordinate_universal_over_polynomial (c : SmoothSectionCoordinates π d)
    (D : CompatibleTarget R (algebraMap R P) (RingHom.ker π.toRingHom))
    (T : CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X)))
    (hT : T.object.ideal ≤ (⊥ : Ideal T.object).radical)
    (hD : ∀ (V : CompatibleTarget R (algebraMap R P) (RingHom.ker π.toRingHom)),
      V.object = T.object → ∃! g : D.object →+* V.object, g.comp D.map = V.map ∧
        D.object.dividedPowers.IsDPMorphism V.object.dividedPowers g) :
    ∃! g : D.object →+* T.object,
      g.comp (D.map.comp (MvPolynomial.aeval (R := R) (fun i : Fin d ↦ (c.f i : P))).toRingHom) = T.map ∧
        D.object.dividedPowers.IsDPMorphism T.object.dividedPowers g := by
  let a := (MvPolynomial.aeval (R := R) (fun i : Fin d ↦ (c.f i : P))).toRingHom
  let I := RingHom.ker π.toRingHom
  let v (i : Fin d) := T.map (MvPolynomial.X i)
  have hv (i : Fin d) : v i ∈ T.object.ideal :=
    T.carries (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))
  have haC : a.comp MvPolynomial.C = algebraMap R P := RingHom.ext fun x ↦ MvPolynomial.aeval_C _ x
  have haX (i : Fin d) : a (MvPolynomial.X i) = c.f i := MvPolynomial.aeval_X _ i
  obtain ⟨f, hf, huniq⟩ :=
    section_coordinates_existsUnique R π c T.object (T.map.comp MvPolynomial.C) hT v hv
  let V : CompatibleTarget R (algebraMap R P) I := ⟨T.object, f, hf.2.1, hf.1.symm ▸ T.compat⟩
  obtain ⟨g, hg, hgu⟩ := hD V rfl
  have hfa : f.comp a = T.map := by
    apply MvPolynomial.ringHom_ext
    · intro x
      exact (congrArg f (DFunLike.congr_fun haC x)).trans (DFunLike.congr_fun hf.1 x)
    · intro i
      exact (congrArg f (haX i)).trans (hf.2.2 i)
  refine ⟨g, ⟨?_, hg.2⟩, fun k hk ↦ hgu k ⟨?_, hk.2⟩⟩
  · rw [← RingHom.comp_assoc, hg.1]
    exact hfa
  · apply huniq
    refine ⟨?_, ?_, ?_⟩
    · calc
        (k.comp D.map).comp (algebraMap R P) = (k.comp (D.map.comp a)).comp MvPolynomial.C := by
          exact (congrArg (fun z ↦ (k.comp D.map).comp z) haC.symm).trans
            (RingHom.ext fun _ ↦ rfl)
        _ = _ := congrArg (fun h ↦ h.comp MvPolynomial.C) hk.1
    · rw [← Ideal.map_map]
      exact (Ideal.map_mono D.carries).trans hk.2.ideal_comp
    · intro i
      exact (congrArg (k.comp D.map) (haX i).symm).trans (DFunLike.congr_fun hk.1 (MvPolynomial.X i))

private theorem coordinate_iso_of_universal (c : SmoothSectionCoordinates π d)
    (D : CompatibleTarget R (algebraMap R P) (RingHom.ker π.toRingHom))
    (T : CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X)))
    (Q : DividedPowerRing.{u} → Prop) (hD : Q D.object) (hT : Q T.object)
    (hnil : ∀ B : DividedPowerRing.{u}, Q B → B.ideal ≤ (⊥ : Ideal B).radical)
    (hDu : ∀ V : CompatibleTarget R (algebraMap R P) (RingHom.ker π.toRingHom), Q V.object →
      ∃! g : D.object →+* V.object, g.comp D.map = V.map ∧
        D.object.dividedPowers.IsDPMorphism V.object.dividedPowers g)
    (hTu : ∀ V : CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X)), Q V.object →
      ∃! g : T.object →+* V.object, g.comp T.map = V.map ∧
        T.object.dividedPowers.IsDPMorphism V.object.dividedPowers g) :
    ∃! e : T.object ≅ D.object,
      e.hom.toRingHom.comp T.map =
        D.map.comp (MvPolynomial.aeval (R := R) (fun i : Fin d ↦ (c.f i : P))).toRingHom := by
  let a := (MvPolynomial.aeval (R := R) (fun i : Fin d ↦ (c.f i : P))).toRingHom
  let b := D.map.comp a
  let W : CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X)) :=
    { object := D.object
      map := b
      carries := Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        show D.map (a (MvPolynomial.X i)) ∈ D.object.ideal
        rw [show a (MvPolynomial.X i) = c.f i from MvPolynomial.aeval_X _ i]
        exact D.carries (Ideal.mem_map_of_mem _ (c.f i).property)))
      compat := by
        show Crystalline.DividedPowerRing.IsCompatible R D.object (b.comp MvPolynomial.C)
        have ha : b.comp MvPolynomial.C = D.map.comp (algebraMap R P) :=
          RingHom.ext fun r ↦ congrArg D.map (MvPolynomial.aeval_C _ r)
        rw [ha]
        exact D.compat }
  have hWu (V : CompatibleTarget R (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)
      (Ideal.span (Set.range MvPolynomial.X))) (hV : Q V.object) :=
    coordinate_universal_over_polynomial R π c D V (hnil _ hV) fun Z hZ ↦ hDu Z (hZ.symm ▸ hV)
  obtain ⟨f, hf, hfu⟩ := hTu W hD
  obtain ⟨g, hg, _⟩ := hWu T hT
  refine existsUnique_dpIso_of_unique_maps T.map b f hf.1 hf.2 g hg.1 hg.2 ?_ ?_
    (fun k hk hkd ↦ hfu k ⟨hk, hkd⟩)
  · intro k hk hkd
    obtain ⟨_, _, hu⟩ := hTu T hT
    exact (hu k ⟨hk, hkd⟩).trans
      (hu _ ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩).symm
  · intro k hk hkd
    obtain ⟨_, _, hu⟩ := hWu W hD
    exact (hu k ⟨hk, hkd⟩).trans
      (hu _ ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩).symm

private theorem coordinate_iso_condition (c : SmoothSectionCoordinates π d)
    {A B : DividedPowerRing.{u}} (p : MvPolynomial (Fin d) R →+* A) (b : P →+* B)
    (s : R →+* A) (v : Fin d → A)
    (hs : ∀ r, p (MvPolynomial.C r) = s r) (hv : ∀ i, p (MvPolynomial.X i) = v i)
    (e : A ≅ B) :
    e.hom.toRingHom.comp p =
      b.comp (MvPolynomial.aeval (R := R) (fun i : Fin d ↦ (c.f i : P))).toRingHom ↔
    e.hom.toRingHom.comp s = b.comp (algebraMap R P) ∧
      ∀ i, e.hom (v i) = b (c.f i) := by
  constructor
  · intro h
    refine ⟨RingHom.ext fun r ↦ ?_, fun i ↦ ?_⟩
    · simpa only [RingHom.comp_apply, hs, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C] using DFunLike.congr_fun h (MvPolynomial.C r)
    · show e.hom.toRingHom (v i) = b (c.f i)
      simpa only [RingHom.comp_apply, hv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X] using
        DFunLike.congr_fun h (MvPolynomial.X i)
  · rintro ⟨h, hi⟩
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply, hs, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C] using DFunLike.congr_fun h r
    · intro i
      simpa only [RingHom.comp_apply, hv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X] using (show e.hom.toRingHom (v i) = b (c.f i) from hi i)

end

open scoped Pointwise in
/-- Paper: GB Proposition 2.1.1, p. 5. At every positive pair of levels the basis
lifts determine the unique divided power isomorphism over the coefficient ring
from the truncated PD polynomial algebra to the truncated compatible envelope.
It sends the residue class of each variable to the image of its chosen lift. -/
theorem truncatedCompatibleEnvelope_coordinates (c : SmoothSectionCoordinates π d) (m n : ℕ+) :
    let q := Ideal.Quotient.mk (truncationIdeal (PDPoly.compatibleTarget d R).object m n)
    let T := PDPoly.truncatedTarget d R m n
    let D := truncatedCompatibleEnvelope R (algebraMap R P) (RingHom.ker π.toRingHom) m n
    ∃! e : T.object ≅ D.object,
      e.hom.toRingHom.comp (q.comp (algebraMap R (PDPoly R d))) = D.map.comp (algebraMap R P) ∧
      ∀ i, e.hom (q (PDPoly.X R d i)) = D.map (c.f i) := by
  let I := RingHom.ker π.toRingHom
  let q := Ideal.Quotient.mk (truncationIdeal (PDPoly.compatibleTarget d R).object m n)
  let T := PDPoly.truncatedTarget d R m n
  let D := truncatedCompatibleEnvelope R (algebraMap R P) I m n
  let Q (B : DividedPowerRing.{u}) := ((m : ℕ) : B) • B.dividedPowers.pdFiltration n = ⊥
  have hnil (B : DividedPowerRing.{u}) (hB : Q B) : B.ideal ≤ (⊥ : Ideal B).radical :=
    fun x hx ↦ ⟨max m n, Ideal.mem_bot.mpr
      (pow_max_eq_zero_of_smul_pdFiltration_eq_bot B.dividedPowers m.pos n.pos hB x hx)⟩
  have h := coordinate_iso_of_universal R π c D T Q
    (truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot R (algebraMap R P) I m n)
    (PDPoly.truncatedTarget_bounded d R m n) hnil
    (truncatedCompatibleEnvelope_existsUnique R (algebraMap R P) I m n)
    (PDPoly.truncatedTarget_existsUnique d R m n)
  exact (existsUnique_congr fun e ↦ coordinate_iso_condition R π c T.map D.map
    (q.comp (algebraMap R (PDPoly R d))) (fun i ↦ q (PDPoly.X R d i))
    (fun r ↦ congrArg q (MvPolynomial.aeval_C (PDPoly.X R d) r))
    (fun i ↦ congrArg q (MvPolynomial.aeval_X (PDPoly.X R d) i)) e).mp h

section

open DividedPowerAlgebra in
private theorem compatible_of_split_augmentation (A B : DividedPowerRing.{u})
    (s : A →+* B) (r : B →+* A) (hs : r.comp s = RingHom.id A)
    (hr : RingHom.ker r = B.ideal) :
    Crystalline.DividedPowerRing.IsCompatible A B s := by
  classical
  let : Algebra A B := s.toAlgebra
  -- Present the split ring by divided power variables indexed by its augmentation ideal.
  let W := B.ideal
  let F := DividedPowerAlgebra A (W →₀ A)
  let a := algebraMap A F
  let K := augIdeal A (W →₀ A)
  let γ := augIdealFinsuppDividedPowers A W
  let L := DividedPowers.dividedPowerPolynomialIdeal A.ideal W
  obtain ⟨δ, hcoeff, hδ⟩ := exists_dividedPowers_dividedPowerPolynomialIdeal A W
  have hKL : K ≤ L := augIdeal_le_dividedPowerPolynomialIdeal A.ideal W
  have hinc : γ.IsDPMorphism δ (RingHom.id F) := by
    apply DividedPowers.IsDPMorphism.on_span _ _ (span_dpVariableGenerators_eq_augIdeal A W).symm
    · rintro _ ⟨j, i, hj, rfl⟩
      exact hKL (dp_mem_augIdeal hj _)
    · rintro n _ ⟨j, i, hj, rfl⟩
      let v : W →₀ A := Finsupp.single i 1
      have hγ (k : ℕ) := augIdealFinsuppDividedPowers_dpow_dp_one A W k v
      have hv : dp A 1 v ∈ K := dp_mem_augIdeal one_ne_zero v
      show γ.dpow n (dp A j v) = δ.dpow n (dp A j v)
      calc
        γ.dpow n (dp A j v) = (Nat.uniformBell n j : F) * dp A (n * j) v := by
          rw [← hγ j, γ.dpow_comp hj hv, hγ (n * j)]
        _ = δ.dpow n (dp A j v) := by rw [← hδ j v, δ.dpow_comp hj (hKL hv), hδ]
  let v : (W →₀ A) →ₗ[A] B := Finsupp.linearCombination A Subtype.val
  have hv (x : W →₀ A) : v x ∈ B.ideal := by
    rw [show v x = x.sum (fun i b ↦ b • (i : B)) from Finsupp.linearCombination_apply _ _]
    exact B.ideal.sum_mem fun i _ ↦ B.ideal.mul_mem_left _ i.property
  let f := lift B.dividedPowers v hv
  have hsingle (i : W) : v (Finsupp.single i 1) = (i : B) := by
    rw [show v = Finsupp.linearCombination A Subtype.val from rfl,
      Finsupp.linearCombination_single, one_smul]
  have hf : γ.IsDPMorphism B.dividedPowers f.toRingHom := by
    apply DividedPowers.IsDPMorphism.on_span _ _ (span_dpVariableGenerators_eq_augIdeal A W).symm
    · rintro _ ⟨j, i, hj, rfl⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_apply_dp]
      exact B.dividedPowers.dpow_mem hj (hv _)
    · rintro n _ ⟨j, i, hj, rfl⟩
      let w : W →₀ A := Finsupp.single i 1
      have hγ (k : ℕ) := augIdealFinsuppDividedPowers_dpow_dp_one A W k w
      rw [← hγ j, γ.dpow_comp hj (dp_mem_augIdeal one_ne_zero w), hγ (n * j), hγ j]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast]
      show _ * (lift B.dividedPowers v hv) (dp A (n * j) w) =
        B.dividedPowers.dpow n ((lift B.dividedPowers v hv) (dp A j w))
      rw [lift_apply_dp, lift_apply_dp, B.dividedPowers.dpow_comp hj (hv w)]
  have hvar (i : W) : f (dp A 1 (Finsupp.single i 1)) = i := by
    rw [lift_apply_dp, B.dividedPowers.dpow_one (hv _), hsingle]
  have hfK : K.map f.toRingHom = B.ideal := by
    refine le_antisymm hf.ideal_comp fun x hx ↦ ?_
    have hm := Ideal.mem_map_of_mem f.toRingHom
      (dp_mem_augIdeal one_ne_zero (Finsupp.single (⟨x, hx⟩ : W) 1))
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hvar] at hm
    exact hm
  have hfs : Function.Surjective f := by
    intro x
    have hx : x - s (r x) ∈ B.ideal := by
      rw [← hr, RingHom.mem_ker, map_sub, show r (s (r x)) = r x from DFunLike.congr_fun hs _,
        sub_self]
    exact ⟨dp A 1 (Finsupp.single (⟨x - s (r x), hx⟩ : W) 1) + a (r x), by
      rw [map_add, hvar, f.commutes]
      exact sub_add_cancel _ _⟩
  have hker : RingHom.ker f.toRingHom ≤ K := by
    intro x hx
    let z := augmentation A (W →₀ A) x
    have hz : x - a z ∈ K := sub_algebraMap_augmentation_mem x
    have hh := hf.ideal_comp (Ideal.mem_map_of_mem f.toRingHom hz)
    have hzero : f x = 0 := RingHom.mem_ker.mp hx
    rw [← hr, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      hzero, f.commutes, zero_sub, map_neg,
      show r (algebraMap A B z) = z from DFunLike.congr_fun hs z, neg_eq_zero] at hh
    exact mem_augIdeal_iff.mpr hh
  -- The kernel lies in the augmentation ideal, where the given powers control descent.
  have hkerδ : δ.IsSubDPIdeal (RingHom.ker f.toRingHom ⊓ L) := by
    refine ⟨inf_le_right, fun n hn x hx ↦ ⟨?_, δ.dpow_mem hn hx.2⟩⟩
    have hxK := hker hx.1
    have heq : δ.dpow n x = γ.dpow n x := hinc.dpow_comp x hxK
    show f.toRingHom (δ.dpow n x) = 0
    rw [heq, hf.map_dpow hxK, RingHom.mem_ker.mp hx.1, B.dividedPowers.dpow_eval_zero hn]
  have heq : f.toRingHom.comp a = s := RingHom.ext fun x ↦ f.commutes x
  have hmap : B.ideal + A.ideal.map s = L.map f.toRingHom := by
    show _ = (A.ideal.map a ⊔ K).map f.toRingHom
    rw [Ideal.map_sup, hfK, Ideal.map_map, heq, Ideal.add_eq_sup, sup_comm]
  let ε := DividedPowers.Quotient.OfSurjective.dividedPowers δ hfs hmap hkerδ
  have hε := DividedPowers.Quotient.OfSurjective.isDPMorphism δ hfs hmap hkerδ
  refine ⟨ε, ?_, ?_⟩
  · have hh : A.dividedPowers.IsDPMorphism ε (f.toRingHom.comp a) := hε.comp ε hcoeff
    rwa [heq] at hh
  · apply DividedPowers.IsDPMorphism.of_comp γ B.dividedPowers ε f.toRingHom (RingHom.id B) hfK.symm hf
    rw [RingHom.id_comp]
    exact hε.comp ε hinc

end

section

private theorem bot_isDPMorphism {S : Type u} [CommRing S] (B : DividedPowerRing.{u})
    (s : S →+* B) : (Crystalline.botDPRing S).dividedPowers.IsDPMorphism B.dividedPowers s := by
  apply DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem bot_compatible {S : Type u} [CommRing S] (B : DividedPowerRing.{u})
    (s : Crystalline.botDPRing S →+* B) :
    Crystalline.DividedPowerRing.IsCompatible (Crystalline.botDPRing S) B s := by
  have h : B.ideal + (Crystalline.botDPRing S).ideal.map s = B.ideal := by
    show B.ideal + (⊥ : Ideal (Crystalline.botDPRing S)).map s = B.ideal
    rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  show ∃ ε : DividedPowers (B.ideal + (Crystalline.botDPRing S).ideal.map s), _
  rw [h]
  exact ⟨B.dividedPowers, bot_isDPMorphism B s, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem zeroBaseEnvelope_retraction :
    let I := RingHom.ker π.toRingHom
    let D := compatibleEnvelope (Crystalline.botDPRing R) (algebraMap R P) I
    ∃ r : D.object →+* R, r.comp D.map = π.toRingHom ∧ RingHom.ker r = D.object.ideal := by
  classical
  let A := Crystalline.botDPRing R
  let s : A →+* P := algebraMap R P
  let I := RingHom.ker π.toRingHom
  let J := I ⊔ A.ideal.map s
  let E := ambientEnvelope A s I
  let D := compatibleEnvelope A s I
  have hJ : J = I := by
    show I ⊔ (⊥ : Ideal A).map s = I
    rw [Ideal.map_bot, sup_bot_eq]
  have hcarry : J.map D.map ≤ D.object.ideal := hJ.symm ▸ D.carries
  let b := DividedPowers.DPMorphism.mk' (bot_isDPMorphism D.object (D.map.comp s))
  let t : Crystalline.IdealPair.HomOver (Crystalline.IdealPair.Hom.ofRingHom s le_sup_right)
      (Crystalline.IdealPair.Hom.ofDPMorphism b) :=
    ⟨Crystalline.IdealPair.Hom.ofRingHom D.map hcarry, Crystalline.IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (E.homEquiv D.object b).symm t
  have hg : g.val.toRingHom.comp E.algebraMap.toRingHom = D.map := by
    have h := (E.homEquiv_apply D.object b g).symm.trans
      (congrArg Subtype.val ((E.homEquiv D.object b).apply_symm_apply t))
    exact congrArg Crystalline.IdealPair.Hom.toRingHom h
  let j := DividedPowers.DPMorphism.mk'
    ((compatibleEnvelopeIdeal A s I).toIsSubDPIdeal.isDPMorphism E.object.dividedPowers)
  let k := j.comp g.val
  have hk : k.toRingHom = RingHom.id E.object := by
    apply congrArg DividedPowers.DPMorphism.toRingHom
      (Crystalline.envelopeHom_ext E E.object k (.id _) ?_ ?_)
    · apply DividedPowers.DPMorphism.ext
      funext x
      show k.toRingHom (E.structureMap.toRingHom x) = E.structureMap.toRingHom x
      rw [← E.algebraMap_comp]
      exact DFunLike.congr_fun hg (s x)
    · show g.val.toRingHom.comp E.algebraMap.toRingHom = (RingHom.id E.object).comp _
      rw [RingHom.id_comp]
      exact hg
  have hDE : E.object.ideal = D.object.ideal := by
    refine le_antisymm (fun x hx ↦ ?_) (compatibleEnvelopeIdeal A s I).isSubideal
    have hh := g.val.ideal_comp (Ideal.mem_map_of_mem g.val.toRingHom hx)
    have he : g.val.toRingHom x = x := DFunLike.congr_fun hk x
    rw [he] at hh
    exact hh
  obtain ⟨_, p, hp, _, _, hpker, _⟩ :=
    Crystalline.dividedPowerEnvelope_factorization A s J le_sup_right E
  have hJI : J ≤ RingHom.ker π.toRingHom := hJ.le
  let v := Ideal.Quotient.lift J π.toRingHom hJI
  have hv : Function.Injective v := by
    apply (RingHom.injective_iff_ker_eq_bot v).2
    have hk' : RingHom.ker v = I.map (Ideal.Quotient.mk J) :=
      Ideal.ker_quotient_lift π.toRingHom hJI
    exact hk'.trans ((congrArg (Ideal.map (Ideal.Quotient.mk J)) hJ.symm).trans
      (Ideal.map_quotient_self J))
  refine ⟨v.comp p, ?_, ?_⟩
  · show (v.comp p).comp E.algebraMap.toRingHom = π.toRingHom
    rw [RingHom.comp_assoc, hp]
    exact Ideal.Quotient.lift_comp_mk _ _ _
  · show RingHom.ker (v.comp p) = D.object.ideal
    rw [RingHom.ker_comp_of_injective _ hv, hpker, hDE]

end

/-- Paper: GB Remark 2.1.2, p. 5. For a section with quotient `R`, the unique PD
isomorphism over `P` identifies the envelope over the zero PD ideal with the
compatible envelope over the given PD base.
Standard result: Berthelot–Ogus, *Notes on Crystalline Cohomology*, 3.20(6),
as applied in GB, p. 5. -/
theorem compatibleEnvelope_zeroBase_iso :
    let I := RingHom.ker π.toRingHom
    let D₀ := compatibleEnvelope (Crystalline.botDPRing R) (algebraMap R P) I
    let D := compatibleEnvelope R (algebraMap R P) I
    ∃! e : D₀.object ≅ D.object, e.hom.toRingHom.comp D₀.map = D.map := by
  let I := RingHom.ker π.toRingHom
  let A := Crystalline.botDPRing R
  let s := algebraMap R P
  let D₀ := compatibleEnvelope A s I
  let D := compatibleEnvelope R s I
  obtain ⟨r, hr, hrker⟩ := zeroBaseEnvelope_retraction R π
  have hrs : r.comp (D₀.map.comp s) = RingHom.id R := by
    rw [← RingHom.comp_assoc, hr]
    exact RingHom.ext fun x ↦ π.commutes x
  let T : CompatibleTarget A s I :=
    ⟨D.object, D.map, D.carries, bot_compatible D.object (D.map.comp s)⟩
  let T₀ : CompatibleTarget R s I :=
    ⟨D₀.object, D₀.map, D₀.carries,
      compatible_of_split_augmentation R D₀.object (D₀.map.comp s) r hrs hrker⟩
  obtain ⟨f, hf, hfuniq⟩ := compatibleEnvelope_isCompatibleEnvelope A s I T
  obtain ⟨g, hg, _⟩ := compatibleEnvelope_isCompatibleEnvelope R s I T₀
  refine existsUnique_dpIso_of_unique_maps D₀.map D.map f hf.1 hf.2 g hg.1 hg.2 ?_ ?_
    (fun k hk hkd ↦ hfuniq k ⟨hk, hkd⟩)
  · intro k hk hkd
    obtain ⟨_, _, huniq⟩ := compatibleEnvelope_isCompatibleEnvelope A s I D₀
    exact (huniq k ⟨hk, hkd⟩).trans
      (huniq _ ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩).symm
  · intro k hk hkd
    obtain ⟨_, _, huniq⟩ := compatibleEnvelope_isCompatibleEnvelope R s I D
    exact (huniq k ⟨hk, hkd⟩).trans
      (huniq _ ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩).symm

open scoped Pointwise in
/-- Paper: GB Remark 2.1.3, p. 5. If a positive integer annihilates the coefficient
ring, the coordinate isomorphism over the base identifies the full PD polynomial
algebra with the full compatible envelope and sends each variable to its lift. -/
theorem compatibleEnvelope_coordinates_of_natCast_eq_zero (c : SmoothSectionCoordinates π d)
    (m : ℕ+) (hm : ((m : ℕ) : R) = 0) :
    let T := PDPoly.compatibleTarget d R
    let D := compatibleEnvelope R (algebraMap R P) (RingHom.ker π.toRingHom)
    ∃! e : T.object ≅ D.object,
      e.hom.toRingHom.comp (algebraMap R (PDPoly R d)) = D.map.comp (algebraMap R P) ∧
      ∀ i, e.hom (PDPoly.X R d i) = D.map (c.f i) := by
  let I := RingHom.ker π.toRingHom
  let T := PDPoly.compatibleTarget d R
  let D := compatibleEnvelope R (algebraMap R P) I
  let Q (B : DividedPowerRing.{u}) := ((m : ℕ) : B) = 0
  have hzero (B : DividedPowerRing.{u}) (f : R →+* B) : Q B := by
    show ((m : ℕ) : B) = 0
    rw [← map_natCast f, hm, map_zero]
  have hnil (B : DividedPowerRing.{u}) (hB : Q B) : B.ideal ≤ (⊥ : Ideal B).radical := by
    intro x hx
    have hb : ((m : ℕ) : B) • B.dividedPowers.pdFiltration 1 = ⊥ := by
      show ((m : ℕ) : B) • B.dividedPowers.pdFiltration 1 = ⊥
      rw [show ((m : ℕ) : B) = 0 from hB, zero_smul, Ideal.zero_eq_bot]
    exact ⟨max (m : ℕ) 1, Ideal.mem_bot.mpr
      (pow_max_eq_zero_of_smul_pdFiltration_eq_bot B.dividedPowers m.pos Nat.one_pos hb x hx)⟩
  have h := coordinate_iso_of_universal R π c D T Q
    (hzero D.object (D.map.comp (algebraMap R P))) (hzero T.object (algebraMap R (PDPoly R d))) hnil
    (fun V _ ↦ compatibleEnvelope_isCompatibleEnvelope R (algebraMap R P) I V)
    (fun V _ ↦ PDPoly.isCompatibleEnvelope d R V)
  exact (existsUnique_congr fun e ↦ coordinate_iso_condition R π c T.map D.map
    (algebraMap R (PDPoly R d)) (PDPoly.X R d)
    (MvPolynomial.aeval_C (PDPoly.X R d)) (MvPolynomial.aeval_X (PDPoly.X R d)) e).mp h

-- TODO(later): the site and connection observations in Remark 2.1.3 need §2.2 and §5.

/-- Paper: GB proof of Proposition 2.1.1, p. 5. A single principal open
containing the section makes the chosen conormal lifts generate its ideal. -/
theorem exists_localizationAway_span_coordinates (c : SmoothSectionCoordinates π d) :
    let I := RingHom.ker π.toRingHom
    ∃ g : P, g - 1 ∈ I ∧
      I.map (algebraMap P (Localization.Away g)) =
        Ideal.span (Set.range fun i ↦ algebraMap P (Localization.Away g) (c.f i)) := by
  let I := RingHom.ker π.toRingHom
  let L := Ideal.span (Set.range fun i ↦ (c.f i : P))
  let q := Ideal.Quotient.mk L
  let Iq := I.map q
  have hLI : L ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (c.f i).property)
  let : Algebra.Smooth R P := c.smooth
  have hπ : Function.Surjective π := fun r ↦ ⟨algebraMap R P r, π.commutes r⟩
  have hfg : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective π hπ
  have hIq : Iq ≤ Iq • Iq := by
    have h := Ideal.map_mono (f := q) (coordinates_span_sup_sq R π c)
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, pow_two] at h
    exact h
  obtain ⟨g', hg', hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul Iq Iq (hfg.map q) hIq
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := L) g'
  have hg : g - 1 ∈ I := by
    rw [← map_one q, ← map_sub] at hg'
    have hcomap : Iq.comap q = I := by
      rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        show RingHom.ker q = L from Ideal.mk_ker,
        sup_eq_left.mpr hLI]
    exact hcomap ▸ hg'
  let loc := algebraMap P (Localization.Away g)
  refine ⟨g, hg, ?_⟩
  have hl : L.map loc = Ideal.span (Set.range fun i ↦ loc (c.f i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [← hl]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) (Ideal.map_mono hLI)
  have hx' : g * x ∈ L := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    exact hkill (q x) (Ideal.mem_map_of_mem q hx)
  have hm := Ideal.mem_map_of_mem loc hx'
  rw [map_mul] at hm
  have hu : IsUnit (loc g) := IsLocalization.Away.algebraMap_isUnit g
  exact (Ideal.unit_mul_mem_iff_mem (L.map loc) hu).mp hm

section

private theorem span_range_pow_le_ker {S : Type*} [CommRing S] {L : Ideal S} {N : ℕ}
    {e : ℕ} (he : 0 < e) (a : Fin e → S) (h : ∀ i, a i ^ N ∈ L) :
    Ideal.span (Set.range a) ^ (N * e) ≤ L := by
  induction e, he using Nat.le_induction with
  | base =>
    have ha : Set.range a = {a 0} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_one, eq_comm]
    rw [ha, Nat.mul_one, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h 0
  | succ e he ih =>
    have ha : Set.range a = Set.range (fun i : Fin e ↦ a i.succ) ∪ {a 0} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_union, Set.mem_singleton_iff, eq_comm,
        or_comm]
    rw [ha, Ideal.span_union, Nat.mul_succ]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le (ih _ fun i ↦ h i.succ) ?_)
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h 0

end

/-- Paper: GB proof of Proposition 2.1.1, p. 5. Given a nonempty finite list of
`e` generators of the section ideal, its ordinary power with exponent `m * n * e`
vanishes under the map to the truncated envelope. One can use a zero generator
for the zero ideal. -/
theorem pow_le_ker_truncatedCompatibleEnvelope (e : ℕ+) (a : Fin e → P)
    (ha : Ideal.span (Set.range a) = RingHom.ker π.toRingHom) (m n : ℕ+) :
    let I := RingHom.ker π.toRingHom
    let D := truncatedCompatibleEnvelope R (algebraMap R P) I m n
    I ^ ((m : ℕ) * (n : ℕ) * (e : ℕ)) ≤ RingHom.ker D.map := by
  let I := RingHom.ker π.toRingHom
  let D := truncatedCompatibleEnvelope R (algebraMap R P) I m n
  have hmn : max (m : ℕ) (n : ℕ) ≤ (m : ℕ) * (n : ℕ) := by
    exact max_le (Nat.le_mul_of_pos_right _ n.pos) (Nat.le_mul_of_pos_left _ m.pos)
  have hgen (i : Fin e) : a i ^ ((m : ℕ) * (n : ℕ)) ∈ RingHom.ker D.map := by
    have hai : a i ∈ I := by
      rw [show I = Ideal.span (Set.range a) from ha.symm]
      exact Ideal.subset_span (Set.mem_range_self i)
    have hi := D.carries (Ideal.mem_map_of_mem D.map hai)
    have hz := pow_max_eq_zero_of_smul_pdFiltration_eq_bot D.object.dividedPowers m.pos n.pos
      (truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot R (algebraMap R P) I m n)
      (D.map (a i)) hi
    rw [RingHom.mem_ker, map_pow, ← Nat.add_sub_of_le hmn, pow_add, hz, zero_mul]
  show I ^ ((m : ℕ) * (n : ℕ) * (e : ℕ)) ≤ RingHom.ker D.map
  exact (congrArg (fun J : Ideal P ↦ J ^ ((m : ℕ) * (n : ℕ) * (e : ℕ))) ha) ▸
    span_range_pow_le_ker e.pos a hgen

/-- Paper: GB proof of Proposition 2.1.1, p. 5. Localizing at any element
congruent to one modulo the section ideal induces an isomorphism at every
truncation. The commuting square with the presentation determines the PD map. -/
theorem truncatedCompatibleEnvelope_localizationAway (g : P) (hg : g - 1 ∈ RingHom.ker π.toRingHom)
    (m n : ℕ+) :
    let I := RingHom.ker π.toRingHom
    let loc := algebraMap P (Localization.Away g)
    let D := truncatedCompatibleEnvelope R (algebraMap R P) I m n
    let Dg := truncatedCompatibleEnvelope R (loc.comp (algebraMap R P)) (I.map loc) m n
    ∃! e : D.object ≅ Dg.object, e.hom.toRingHom.comp D.map = Dg.map.comp loc := by
  let I := RingHom.ker π.toRingHom
  let loc := algebraMap P (Localization.Away g)
  let b := algebraMap R P
  let D := truncatedCompatibleEnvelope R b I m n
  let Dg := truncatedCompatibleEnvelope R (loc.comp b) (I.map loc) m n
  let Tg : CompatibleTarget R b I :=
    { object := Dg.object
      map := Dg.map.comp loc
      carries := (Ideal.map_map ..).symm.le.trans Dg.carries
      compat := by simpa only [RingHom.comp_assoc] using Dg.compat }
  have hD := truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot R b I m n
  have hDg := truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot R (loc.comp b) (I.map loc) m n
  have hu : IsUnit (D.map g) := by
    have hz := pow_max_eq_zero_of_smul_pdFiltration_eq_bot D.object.dividedPowers
      m.pos n.pos hD (D.map (g - 1)) (D.carries (Ideal.mem_map_of_mem _ hg))
    have hnil : IsNilpotent (D.map (g - 1)) := ⟨_, hz⟩
    simpa only [map_sub, map_one, sub_add_cancel] using hnil.isUnit_add_one
  let l : Localization.Away g →+* D.object := IsLocalization.Away.lift g hu
  have hl : l.comp loc = D.map := IsLocalization.Away.lift_comp g hu
  let T : CompatibleTarget R (loc.comp b) (I.map loc) :=
    { object := D.object
      map := l
      carries := by rw [Ideal.map_map, hl]; exact D.carries
      compat := by simpa only [← RingHom.comp_assoc, hl] using D.compat }
  obtain ⟨f, hf, hfuniq⟩ := truncatedCompatibleEnvelope_existsUnique R b I m n Tg hDg
  obtain ⟨s, hs, _⟩ :=
    truncatedCompatibleEnvelope_existsUnique R (loc.comp b) (I.map loc) m n T hD
  have hs' : s.comp Tg.map = D.map := by
    show s.comp (Dg.map.comp loc) = D.map
    rw [← RingHom.comp_assoc, show s.comp Dg.map = l from hs.1, hl]
  refine existsUnique_dpIso_of_unique_maps D.map Tg.map f hf.1 hf.2 s hs' hs.2 ?_ ?_
    (fun k hk hkd ↦ hfuniq k ⟨hk, hkd⟩)
  · intro k hk hkd
    obtain ⟨_, _, huniq⟩ := truncatedCompatibleEnvelope_existsUnique R b I m n D hD
    exact (huniq k ⟨hk, hkd⟩).trans
      (huniq _ ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩).symm
  · intro k hk hkd
    obtain ⟨_, _, huniq⟩ :=
      truncatedCompatibleEnvelope_existsUnique R (loc.comp b) (I.map loc) m n Dg hDg
    have hk' : k.comp Dg.map = Dg.map := IsLocalization.ringHom_ext (.powers g)
      ((RingHom.comp_assoc loc Dg.map k).trans hk)
    exact (huniq k ⟨hk', hkd⟩).trans
      (huniq _ ⟨RingHom.id_comp _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩).symm

section

open Polynomial

private theorem polynomial_aeval_zero_ker (S : Type*) [CommRing S] :
    RingHom.ker (Polynomial.aeval (0 : S)).toRingHom = Ideal.span {(X : Polynomial S)} := by
  ext p
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  show Polynomial.aeval (0 : S) p = 0 ↔ p.coeff 0 = 0
  rw [Polynomial.coeff_zero_eq_aeval_zero]

private theorem polynomial_line_coordinates (S : Type*) [CommRing S] :
    ∃ c : SmoothSectionCoordinates (Polynomial.aeval (0 : S)) 1,
      (c.f 0 : Polynomial S) = X * (1 + X) := by
  let π : Polynomial S →ₐ[S] S := Polynomial.aeval 0
  let I := RingHom.ker π.toRingHom
  have hI : I = Ideal.span {(X : Polynomial S)} := polynomial_aeval_zero_ker S
  have hX : (X : Polynomial S) ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self _
  let x : I := ⟨X, hX⟩
  let y : I := ⟨X * (1 + X), I.mul_mem_right _ hX⟩
  let q := I.toCotangent.restrictScalars S
  have hy : q y = q x := by
    apply I.toCotangent_eq.mpr
    have h : (y : Polynomial S) - (x : Polynomial S) = X ^ 2 := by
      show X * (1 + X) - X = X ^ 2
      ring
    rw [h]
    exact Ideal.pow_mem_pow hX 2
  let l := LinearMap.toSpanSingleton S I.Cotangent (q x)
  have hl : Function.Bijective l := by
    constructor
    · intro a b hab
      have hab' : q (a • x) = q (b • x) := by
        rw [map_smul, map_smul]
        exact hab
      have h : Polynomial.C (a - b) * X ∈ I ^ 2 := by
        have hm := I.toCotangent_eq.mp hab'
        change a • (X : Polynomial S) - b • X ∈ I ^ 2 at hm
        simpa only [Polynomial.smul_eq_C_mul, map_sub, sub_mul] using hm
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      obtain ⟨p, hp⟩ := h
      have hc := congrArg (fun z : Polynomial S ↦ z.coeff 1) hp
      rw [Polynomial.coeff_C_mul_X, ite_eq_left rfl, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by decide)] at hc
      exact sub_eq_zero.mp hc
    · intro z
      obtain ⟨⟨p, hp⟩, rfl⟩ := I.toCotangent_surjective z
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hI ▸ hp)
      refine ⟨w.coeff 0, ?_⟩
      show w.coeff 0 • q x = _
      rw [← map_smul q]
      apply I.toCotangent_eq.mpr
      have h : (w.coeff 0 • x : I).val - p = (Polynomial.C (w.coeff 0) - w) * X := by
        show w.coeff 0 • (X : Polynomial S) - p = _
        rw [Polynomial.smul_eq_C_mul, sub_mul, hw, mul_comm X w]
      rw [h, pow_two]
      refine Ideal.mul_mem_mul ?_ hX
      show π (Polynomial.C (w.coeff 0) - w) = 0
      rw [map_sub, Polynomial.aeval_C, ← Polynomial.coeff_zero_eq_aeval_zero]
      exact sub_self (w.coeff 0)
  let e := LinearEquiv.ofBijective l hl
  let b := (Module.Basis.singleton (Fin 1) S).map e
  have hb (i : Fin 1) : b i = q x := by
    show e ((Module.Basis.singleton (Fin 1) S) i) = q x
    rw [Module.Basis.singleton_apply]
    exact LinearMap.toSpanSingleton_apply_one S I.Cotangent (q x)
  let : Algebra.Smooth S (MvPolynomial PUnit.{1} S) := ⟨inferInstance, inferInstance⟩
  exact ⟨⟨Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv S PUnit.{1}),
    fun _ ↦ y, b, fun i ↦ hy.trans (hb i).symm⟩, rfl⟩

private theorem polynomial_line_span_ne (S : Type*) [CommRing S] [Nontrivial S] :
    Ideal.span {(X : Polynomial S) * (1 + X)} ≠ Ideal.span {(X : Polynomial S)} := by
  intro h
  have hh : (X : Polynomial S) ∈ Ideal.span {(X : Polynomial S) * (1 + X)} :=
    h.symm ▸ Ideal.mem_span_singleton_self X
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hh
  have he : (X : Polynomial S) * 1 = X * ((1 + X) * y) := by
    rw [mul_one, ← mul_assoc]
    exact hy
  have hu := IsUnit.of_mul_eq_one y ((Polynomial.monic_X (R := S)).isRegular.1 he).symm
  exact Polynomial.not_isUnit_X_add_C (1 : S) (by rw [Polynomial.C_1, add_comm]; exact hu)

end

section

open scoped Pointwise

private theorem pdPoly_line_level_two (R : DividedPowerRing.{u}) (h2 : (2 : R) ≠ 0) :
    let T := PDPoly.truncatedTarget 1 R 2 2
    let t := T.map (MvPolynomial.X 0)
    PDPoly.X R 1 0 ^ 2 ≠ 0 ∧ t ^ 2 = 0 ∧ t ≠ 0 := by
  let D := PDPoly.compatibleTarget 1 R
  let K : Ideal (PDPoly R 1) := truncationIdeal D.object 2 2
  let q := Ideal.Quotient.mk K
  let x := PDPoly.X R 1 0
  let b := PDPoly.lineBasis R
  have hx : b 1 = x := by
    rw [PDPoly.lineBasis_apply, (PDPoly.gamma R 1).dpow_one (PDPoly.X_mem_augIdeal R 1 0)]
  have hsquare : x ^ 2 = (2 : PDPoly R 1) * b 2 := by
    rw [pow_two, ← hx]
    exact PDPoly.lineBasis_mul R 1 1
  have hdegrees {z : PDPoly R 1} (hz : z ∈ (PDPoly.gamma R 1).pdFiltration 2) :
      b.repr z 1 = 0 := by
    have hz' : z ∈ Submodule.span R (b '' Set.Ici 2) :=
      (PDPoly.line_pdFiltration_eq_span R 2) ▸
        (show z ∈ ((PDPoly.gamma R 1).pdFiltration 2).restrictScalars R from hz)
    clear hz
    induction hz' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨k, hk, rfl⟩ := h
      exact (b.repr_self_apply k 1).trans (ite_eq_right (by
        have hk' : 2 ≤ k := hk
        omega))
    | zero => rw [map_zero, Finsupp.zero_apply]
    | add p q _ _ hp hq => rw [map_add, Finsupp.add_apply, hp, hq, zero_add]
    | smul a p _ hp => rw [map_smul, Finsupp.smul_apply, hp, smul_zero]
  have h2b : b 2 ∈ (PDPoly.gamma R 1).pdFiltration 2 := by
    show b 2 ∈ ((PDPoly.gamma R 1).pdFiltration 2).restrictScalars R
    rw [PDPoly.line_pdFiltration_eq_span]
    exact Submodule.subset_span ⟨2, Set.mem_Ici.mpr (Nat.le_refl 2), rfl⟩
  have hcast : algebraMap R (PDPoly R 1) (2 : R) = 2 := by
    exact map_natCast (algebraMap R (PDPoly R 1)) 2
  have hpow : x ^ 2 = (2 : R) • b 2 := by
    rw [hsquare, Algebra.smul_def, hcast]
  have ht : (PDPoly.truncatedTarget 1 R 2 2).map (MvPolynomial.X 0) = q x :=
    congrArg q (MvPolynomial.aeval_X (PDPoly.X R 1) 0)
  refine ⟨fun h ↦ h2 ?_, ?_, ?_⟩
  · have hh := congrArg (fun z ↦ b.repr z 2) h
    rwa [hpow, map_smul, Finsupp.smul_apply, b.repr_self_apply, ite_eq_left rfl, smul_eq_mul,
      mul_one, map_zero, Finsupp.zero_apply] at hh
  · have hq0 : q x ^ 2 = 0 := by
      rw [← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      show x ^ 2 ∈ (2 : PDPoly R 1) • (PDPoly.gamma R 1).pdFiltration 2
      rw [hsquare]
      exact Submodule.smul_mem_pointwise_smul (b 2) (2 : PDPoly R 1)
        ((PDPoly.gamma R 1).pdFiltration 2) h2b
    exact (congrArg (fun z : (PDPoly.truncatedTarget 1 R 2 2).object ↦ z ^ 2) ht).trans hq0
  · rw [ht]
    intro h
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists x (2 : PDPoly R 1)
      ((PDPoly.gamma R 1).pdFiltration 2)).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have htwo (z : PDPoly R 1) : (2 : PDPoly R 1) • z = (2 : R) • z := by
      rw [smul_eq_mul, Algebra.smul_def, hcast]
    have hz' := congrArg (fun w : PDPoly R 1 ↦ b.repr w 1) hzx
    rw [htwo, map_smul, Finsupp.smul_apply, hdegrees hz, smul_zero, ← hx,
      b.repr_self_apply, ite_eq_left rfl] at hz'
    exact h2 (by rw [← one_add_one_eq_two, ← hz', zero_add])

end

/-- Paper: GB Proposition 2.1.1 and Remarks 2.1.2–2.1.3, p. 5. Joint witness on
the polynomial line over ℤ/4 with base ideal (2). Evaluation at zero has kernel
(X), and X(1+X) lifts a conormal basis and generates (X) after inverting 1+X.
At level (2,2) the coordinate survives and its nonzero square maps to zero. -/
theorem smoothSectionCoordinates_zmod_four_line :
    ∃ δ : DividedPowers (Ideal.span {(2 : ZMod 4)}),
      let R := DividedPowerRing.of (ZMod 4) _ δ
      let π : Polynomial R →ₐ[R] R := Polynomial.aeval 0
      let X : Polynomial R := Polynomial.X
      let g := 1 + X
      let I := RingHom.ker π.toRingHom
      let T := PDPoly.truncatedTarget 1 R 2 2
      let t := T.map (MvPolynomial.X 0)
      let D := truncatedCompatibleEnvelope R (algebraMap R (Polynomial R)) I 2 2
      (4 : R) = 0 ∧ (2 : R) ≠ 0 ∧ I = Ideal.span {X} ∧ g - 1 ∈ I ∧
      ∃ c : SmoothSectionCoordinates π 1,
        (c.f 0 : Polynomial R) = X * g ∧ Ideal.span {(c.f 0 : Polynomial R)} ≠ I ∧
        PDPoly.X R 1 0 ^ 2 ≠ 0 ∧ t ^ 2 = 0 ∧ t ≠ 0 ∧ D.map (c.f 0) ≠ 0 := by
  classical
  let J : Ideal (ZMod 4) := Ideal.span {2}
  have hJ : J ^ 2 = 0 := by
    show Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) ^ 2 = 0
    rw [Ideal.span_singleton_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, Ideal.span_singleton_zero,
      Ideal.zero_eq_bot]
  let δ := DividedPowers.OfSquareZero.dividedPowers hJ
  let R := DividedPowerRing.of (ZMod 4) J δ
  let : Nontrivial R := ⟨⟨0, 1, (by decide : (0 : ZMod 4) ≠ 1)⟩⟩
  let π : Polynomial R →ₐ[R] R := Polynomial.aeval 0
  let I := RingHom.ker π.toRingHom
  let X : Polynomial R := Polynomial.X
  let g := 1 + X
  have h4 : (4 : R) = 0 := ZMod.natCast_self 4
  have h2 : (2 : R) ≠ 0 := (by decide : (2 : ZMod 4) ≠ 0)
  have hI : I = Ideal.span {X} := polynomial_aeval_zero_ker R
  have hX : X ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self _
  have hg : g - 1 ∈ I := by
    show 1 + X - 1 ∈ I
    rwa [add_comm, add_sub_cancel_right]
  obtain ⟨c, hc⟩ := polynomial_line_coordinates R
  have hspan : Ideal.span {(c.f 0 : Polynomial R)} ≠ I := by
    rw [hc, hI]
    exact polynomial_line_span_ne R
  obtain ⟨hsq, ht2, ht⟩ := pdPoly_line_level_two R h2
  obtain ⟨e, he, _⟩ := truncatedCompatibleEnvelope_coordinates R π c 2 2
  let T := PDPoly.truncatedTarget 1 R 2 2
  let D := truncatedCompatibleEnvelope R (algebraMap R (Polynomial R)) I 2 2
  let t := T.map (MvPolynomial.X 0)
  let q := Ideal.Quotient.mk (truncationIdeal (PDPoly.compatibleTarget 1 R).object 2 2)
  have htq : t = q (PDPoly.X R 1 0) := congrArg q (MvPolynomial.aeval_X (PDPoly.X R 1) 0)
  have he0 : e.hom t = D.map (c.f 0) := (congrArg e.hom htq).trans (he.2 0)
  refine ⟨δ, h4, h2, hI, hg, c, hc, hspan, hsq, ht2, ht, fun hz ↦ ht ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  exact he0.trans (hz.trans e.hom.toRingHom.map_zero.symm)

end Masullo
