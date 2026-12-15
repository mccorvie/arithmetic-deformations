module

public import Masullo.AppendixA.Preparations.GaussianAnalogs
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import Masullo.AppendixA.Preparations.JacksonComplex_Imports

/-! Complete, Appendix A.

ADI v1, §2.2. Coordinates, scalings and the signed Jackson differential.
The base C may equal S or be a flat S-algebra as on p. 5. -/

public section
noncomputable section
namespace Masullo.ADI
open Masullo.ADII CategoryTheory
open scoped Classical
local notation "S" => Polynomial ℤ

/-- Paper: Complete Definition A.2.2.1, p. 459. A smooth algebra with a specified étale polynomial chart. -/
structure Chart (C B : Type*) [CommRing C] [Algebra S C] [CommRing B] [Algebra C B]
    [Algebra S B] (d : ℕ) where
  tower : IsScalarTower S C B
  flatBase : Module.Flat S C
  smooth : Algebra.Smooth C B
  map : MvPolynomial (Fin d) C →ₐ[C] B
  etale : map.toRingHom.Etale

namespace Chart
variable {C B : Type*} [CommRing C] [Algebra S C] [CommRing B] [Algebra C B]
  [Algebra S B] {d : ℕ} (g : Chart C B d)

local notation "H" => AdicCompletion (hIdeal B) B

/-- Paper: Complete Definition A.2.2.1, p. 459. The chart gives polynomial parameters
when its framing map is an algebra isomorphism. -/
@[expose] def IsPolynomial : Prop := Function.Bijective g.map

/-- Paper: Complete Definition A.2.2.1, p. 459. The coordinate in the completed algebra. -/
@[expose] def coord (i : Fin d) : H := algebraMap B H (g.map (MvPolynomial.X i))

/-- Paper: Complete Lemma A.2.2.3, p. 459. Continuity in both directions, identity on the special
fibre, and the images of all the coordinates characterize the lifted scaling. -/
@[expose] def IsScaling (i : Fin d) (α : H ≃ₐ[C] H) : Prop :=
  let τ := (hIdeal H).adicTopology
  @Continuous H H τ τ α ∧ @Continuous H H τ τ α.symm ∧
  (∀ b, AdicCompletion.evalOneₐ (hIdeal B) (α b) = AdicCompletion.evalOneₐ (hIdeal B) b) ∧
  ∀ j, α (g.coord j) = if j = i then algebraMap S H Polynomial.X * g.coord j else g.coord j

section

open scoped Pointwise

private theorem eval_ker_map {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  rw [← Ideal.map_pow]
  ext x
  have he : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
  have he' : AdicCompletion.evalₐ I n x = 0 ↔ AdicCompletion.eval I R n x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval I x (le_of_eq he.symm), hx, map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq he), hx, map_zero]
  rw [RingHom.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔ _
  rw [he', ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map]
  rfl

private theorem factor_eval {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  apply Ideal.Quotient.eq.mpr
  have ha : a.val m - a.val n ∈ (I ^ m • ⊤ : Ideal R) := SModEq.sub_mem.mp (a.property hmn)
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top, neg_sub] using
    (I ^ m • (⊤ : Ideal R)).neg_mem ha

private theorem factor_evalOne {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (hn : 1 ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (by simpa only [pow_one] using Ideal.pow_le_pow_right (I := I) hn)
      (AdicCompletion.evalₐ I n x) = AdicCompletion.evalOneₐ I x := by
  rw [← AdicCompletion.factorₐ_evalₐ_one, ← factor_eval I hn x,
    Ideal.Quotient.factor_comp_apply]

private theorem map_hIdeal {A D : Type*} [CommRing A] [CommRing D] [Algebra S A] [Algebra S D]
    (f : A →+* D) (hf : f (algebraMap S A h) = algebraMap S D h) :
    (hIdeal A).map f = hIdeal D := by
  simp only [hIdeal, Ideal.map_span, Set.image_singleton, hf]

local notation "P" => MvPolynomial (Fin d) C
local notation "I" => hIdeal B
local notation "Q" n:arg => B ⧸ I ^ n

private theorem hIdeal_fg : (I).FG := Submodule.fg_span_singleton _

private theorem completion_eval_ker (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom = (hIdeal H) ^ n := by
  rw [eval_ker_map I hIdeal_fg, map_hIdeal _ (IsScalarTower.algebraMap_apply S B H h).symm]

private def completionMapAt (f : B →ₐ[C] H) (hf : f (algebraMap S B h) = algebraMap S H h)
    (n : ℕ) : Q n →ₐ[C] Q n :=
  Ideal.Quotient.liftₐ _ ((AdicCompletion.evalₐ I n).restrictScalars C |>.comp f) <| by
    intro x hx
    apply (RingHom.mem_ker (f := (AdicCompletion.evalₐ I n).toRingHom)).mp
    rw [completion_eval_ker, ← map_hIdeal f.toRingHom hf, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx

private theorem completionMapAt_mk (f : B →ₐ[C] H)
    (hf : f (algebraMap S B h) = algebraMap S H h) (n : ℕ) (x : B) :
    completionMapAt f hf n (Ideal.Quotient.mk _ x) = AdicCompletion.evalₐ I n (f x) := rfl

private theorem completionMap_compat (f : B →ₐ[C] H)
    (hf : f (algebraMap S B h) = algebraMap S H h) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ C (Ideal.pow_le_pow_right hmn)).comp
      ((completionMapAt f hf n).comp ((AdicCompletion.evalₐ I n).restrictScalars C)) =
      (completionMapAt f hf m).comp ((AdicCompletion.evalₐ I m).restrictScalars C) := by
  ext1 x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hm : Ideal.Quotient.mk (I ^ m) y = AdicCompletion.evalₐ I m x := by
    rw [← factor_eval I hmn x, ← hy]
    rfl
  simp only [AlgHom.comp_apply, Ideal.Quotient.factorₐ_apply, AlgHom.restrictScalars_apply,
    ← hy, ← hm, completionMapAt_mk, factor_eval I hmn]

private def completionMap (f : B →ₐ[C] H) (hf : f (algebraMap S B h) = algebraMap S H h) :
    H →ₐ[C] H := AdicCompletion.liftAlgHom I
  (fun n ↦ (completionMapAt f hf n).comp ((AdicCompletion.evalₐ I n).restrictScalars C))
  (completionMap_compat f hf)

private theorem completionMap_eval (f : B →ₐ[C] H)
    (hf : f (algebraMap S B h) = algebraMap S H h) (n : ℕ) (x : H) :
    AdicCompletion.evalₐ I n (completionMap f hf x) =
      completionMapAt f hf n (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftAlgHom I _ (completionMap_compat f hf) n x

private theorem completionMap_of (f : B →ₐ[C] H)
    (hf : f (algebraMap S B h) = algebraMap S H h) (x : B) :
    completionMap f hf (algebraMap B H x) = f x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [completionMap_eval, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of, completionMapAt_mk]

private theorem completion_ext [IsScalarTower S C B] {f f' : H →ₐ[C] H}
    (he : ∀ b : B, f (algebraMap B H b) = f' (algebraMap B H b)) : f = f' := by
  ext1 x
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hxy : x - algebraMap B H y ∈ (hIdeal H) ^ n := by
    rw [← completion_eval_ker, RingHom.mem_ker]
    change AdicCompletion.evalₐ I n (x - algebraMap B H y) = 0
    rw [map_sub,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, hy, sub_self]
  have preserves (u : H →ₐ[C] H) :
      AdicCompletion.evalₐ I n (u x) = AdicCompletion.evalₐ I n (u (algebraMap B H y)) := by
    have hm : (hIdeal H).map u.toRingHom = hIdeal H := map_hIdeal _ (u.map_algebraMap h)
    have hh := Ideal.mem_map_of_mem u.toRingHom hxy
    rw [Ideal.map_pow, hm, ← completion_eval_ker, RingHom.mem_ker] at hh
    change AdicCompletion.evalₐ I n (u (x - algebraMap B H y)) = 0 at hh
    rwa [map_sub, map_sub, sub_eq_zero] at hh
  rw [preserves f, preserves f', he]

private theorem completion_continuous [IsScalarTower S C B] (f : H →ₐ[C] H) :
    @Continuous H H (hIdeal H).adicTopology (hIdeal H).adicTopology f := by
  let : WithIdeal H := ⟨hIdeal H⟩
  exact (WithIdeal.uniformContinuous_of_map_le
    (f := f.toRingHom) (map_hIdeal _ (f.map_algebraMap h)).le).continuous

private theorem etale_lift {D E : Type*} [CommRing D] [CommRing E] [Algebra C D] [Algebra C E]
    (p : D →ₐ[C] E) (hp : Function.Surjective p) (hn : IsNilpotent (RingHom.ker p.toRingHom))
    (f : P →ₐ[C] D) (v : B →ₐ[C] E) (hv : p.comp f = v.comp g.map) :
    ∃! u : B →ₐ[C] D, p.comp u = v ∧ u.comp g.map = f := by
  let : Algebra P B := g.map.toRingHom.toAlgebra
  let : Algebra P D := f.toRingHom.toAlgebra
  let : Algebra P E := (p.comp f).toRingHom.toAlgebra
  let : Algebra.Etale P B := g.etale.toAlgebra
  let : IsScalarTower C P B := IsScalarTower.of_algHom g.map
  let : IsScalarTower C P D := IsScalarTower.of_algHom f
  let p' : D →ₐ[P] E := { p.toRingHom with commutes' := fun _ ↦ rfl }
  let v' : B →ₐ[P] E :=
    { v.toRingHom with commutes' := fun x ↦ (AlgHom.congr_fun hv x).symm }
  let u' := Algebra.FormallySmooth.liftOfSurjective v' p' hp hn
  let u := u'.restrictScalars C
  have hu (x : B) : p (u x) = v x :=
    Algebra.FormallySmooth.liftOfSurjective_apply v' p' hp hn x
  refine ⟨u, ⟨AlgHom.ext hu, AlgHom.ext u'.commutes⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  let w' : B →ₐ[P] D := { w.toRingHom with commutes' := AlgHom.congr_fun hw' }
  have e : w' = u' := Algebra.FormallyUnramified.ext' p.toRingHom hn w' u'
    (fun x ↦ (AlgHom.congr_fun hw x).trans (hu x).symm)
  exact AlgHom.ext fun x ↦ AlgHom.congr_fun e x

private def specialMap : B →ₐ[C] B ⧸ I := Ideal.Quotient.mkₐ C I

private def specialFactor (n : ℕ) (hn : 0 < n) : Q n →ₐ[C] B ⧸ I :=
  Ideal.Quotient.factorₐ C (Ideal.pow_le_self hn.ne')

private theorem specialFactor_nilpotent (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker (specialFactor (C := C) (B := B) n hn).toRingHom) := by
  use n
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)) ^ n = ⊥
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl

private theorem etale_completion_lift (f : P →ₐ[C] H)
    (hf : ((AdicCompletion.evalOneₐ I).restrictScalars C).comp f = specialMap.comp g.map) :
    ∃! u : B →ₐ[C] H,
      ((AdicCompletion.evalOneₐ I).restrictScalars C).comp u = specialMap ∧ u.comp g.map = f := by
  let e (n : ℕ) := (AdicCompletion.evalₐ I n).restrictScalars C
  have lifts (n : ℕ) (hn : 0 < n) := etale_lift g (specialFactor n hn)
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self hn.ne' : I ^ n ≤ I)) (specialFactor_nilpotent (C := C) n hn)
    ((e n).comp f) specialMap (AlgHom.ext fun x ↦ by
      exact (factor_evalOne I hn (f x)).trans (AlgHom.congr_fun hf x))
  let u (n : ℕ) : B →ₐ[C] Q n := if hn : 0 < n then (lifts n hn).exists.choose
    else Ideal.Quotient.mkₐ C (I ^ n)
  have hu (n : ℕ) (hn : 0 < n) :
      (specialFactor n hn).comp (u n) = specialMap ∧ (u n).comp g.map = (e n).comp f := by
    simpa only [u, dite_eq_left hn] using (lifts n hn).exists.choose_spec
  have zero_subsingleton : Subsingleton (Q 0) := by
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  have compat {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorₐ C (Ideal.pow_le_pow_right hle)).comp (u n) = u m := by
    by_cases hm : 0 < m
    · have hn := hm.trans_le hle
      apply (lifts m hm).unique ?_ (hu m hm)
      constructor
      · rw [← AlgHom.comp_assoc, specialFactor, Ideal.Quotient.factorₐ_comp]
        exact (hu n hn).1
      · rw [AlgHom.comp_assoc, (hu n hn).2]
        exact AlgHom.ext fun x ↦ factor_eval I hle (f x)
    · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
      exact AlgHom.ext fun _ ↦ Subsingleton.elim _ _
  let U := AdicCompletion.liftAlgHom I u @compat
  have hEval (n : ℕ) (x : B) : AdicCompletion.evalₐ I n (U x) = u n x :=
    AdicCompletion.evalₐ_liftAlgHom I u @compat n x
  have hU : ((AdicCompletion.evalOneₐ I).restrictScalars C).comp U = specialMap := by
    ext1 x
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← factor_evalOne I (Nat.le_refl 1),
      hEval]
    exact AlgHom.congr_fun (hu 1 Nat.one_pos).1 x
  refine ⟨U, ⟨hU, ?_⟩, ?_⟩
  · apply AlgHom.ext
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AlgHom.comp_apply, hEval]
    by_cases hn : 0 < n
    · exact AlgHom.congr_fun (hu n hn).2 x
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      exact Subsingleton.elim _ _
  · rintro w ⟨hw, hw'⟩
    ext1 x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [hEval]
    by_cases hn : 0 < n
    · have he : (e n).comp w = u n := (lifts n hn).unique
        ⟨AlgHom.ext fun y ↦ (factor_evalOne I hn (w y)).trans (AlgHom.congr_fun hw y),
          by rw [AlgHom.comp_assoc, hw']⟩ (hu n hn)
      exact AlgHom.congr_fun he x
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      exact Subsingleton.elim _ _

end

section

local notation "I" => hIdeal B

private theorem scaling_hom_existsUnique (v : Fin d → H)
    (hv : ∀ j, AdicCompletion.evalOneₐ I (v j) = AdicCompletion.evalOneₐ I (g.coord j)) :
    ∃! f : H →ₐ[C] H,
      (∀ b, AdicCompletion.evalOneₐ I (f b) = AdicCompletion.evalOneₐ I b) ∧
      ∀ j, f (g.coord j) = v j := by
  let : IsScalarTower S C B := g.tower
  let f : MvPolynomial (Fin d) C →ₐ[C] H := MvPolynomial.aeval v
  have hf : ((AdicCompletion.evalOneₐ I).restrictScalars C).comp f = specialMap.comp g.map := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [f, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply, coord,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalOneₐ_of, specialMap, Ideal.Quotient.mkₐ_eq_mk] using hv j
  obtain ⟨u, hu, huniq⟩ := etale_completion_lift g f hf
  let F := completionMap u (u.map_algebraMap h)
  have hF : ∀ b, AdicCompletion.evalOneₐ I (F b) = AdicCompletion.evalOneₐ I b := by
    intro b
    rw [← factor_evalOne I (Nat.le_refl 1), completionMap_eval]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 b)
    rw [← hx, completionMapAt_mk, factor_evalOne I (Nat.le_refl 1)]
    have e := AlgHom.congr_fun hu.1 x
    rw [← factor_evalOne I (Nat.le_refl 1) b, ← hx]
    exact e
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · intro j
    rw [coord, completionMap_of]
    simpa only [AlgHom.comp_apply, f, MvPolynomial.aeval_X] using
      AlgHom.congr_fun hu.2 (MvPolynomial.X j)
  · rintro w ⟨hw, hw'⟩
    have e : w.comp (IsScalarTower.toAlgHom C B H) = u := by
      apply huniq
      constructor
      · exact AlgHom.ext fun x ↦ hw (algebraMap B H x)
      · exact MvPolynomial.algHom_ext fun j ↦ by
          simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, f, MvPolynomial.aeval_X,
            coord] using hw' j
    apply completion_ext
    intro x
    rw [completionMap_of]
    exact AlgHom.congr_fun e x

private theorem evalOne_q :
    AdicCompletion.evalOneₐ I (algebraMap S H Polynomial.X) = 1 := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of]
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, ← map_one (algebraMap S B),
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← h]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem q_isUnit : IsUnit (algebraMap S H Polynomial.X) := by
  have eq : (I).map (algebraMap B H) = hIdeal H :=
    map_hIdeal _ (IsScalarTower.algebraMap_apply S B H h).symm
  have : IsAdicComplete (hIdeal H) H := eq ▸
    (IsAdicComplete.map_algebraMap_iff I H).mpr (AdicCompletion.isAdicComplete hIdeal_fg)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (hIdeal H)
  rw [← map_one (algebraMap S H), ← map_sub, ← h, hIdeal]
  exact Ideal.subset_span (Set.mem_singleton _)

end

/-- Paper: Complete Lemma A.2.2.3, p. 459. Each coordinate admits a unique lifted scaling. -/
theorem existsUnique_scaling (i : Fin d) : ∃! α, g.IsScaling i α := by
  let : IsScalarTower S C B := g.tower
  let q := q_isUnit (B := B).unit
  let v (u : Hˣ) (j : Fin d) := if j = i then (u : H) * g.coord j else g.coord j
  have eq : (q : H) = algebraMap S H Polynomial.X := IsUnit.unit_spec _
  have eq₁ : AdicCompletion.evalOneₐ (hIdeal B) (q : H) = 1 := eq ▸ evalOne_q
  have eq₂ : AdicCompletion.evalOneₐ (hIdeal B) (↑q⁻¹ : H) = 1 := by
    have he := congrArg (AdicCompletion.evalOneₐ (hIdeal B)) q.mul_inv
    rwa [map_mul, eq₁, one_mul, map_one] at he
  have lift (u : Hˣ) (hu : AdicCompletion.evalOneₐ (hIdeal B) (u : H) = 1) :=
    scaling_hom_existsUnique g (v u) (fun j ↦ by
      by_cases hj : j = i <;> simp only [v, hj, ite_true, ite_false, map_mul, hu, one_mul])
  obtain ⟨f, hf, hfu⟩ := lift q eq₁
  obtain ⟨f', hf', _⟩ := lift q⁻¹ eq₂
  obtain ⟨e, _, heu⟩ := scaling_hom_existsUnique g g.coord (fun _ ↦ rfl)
  have fix_q (a : H →ₐ[C] H) : a (q : H) = q := eq ▸ a.map_algebraMap _
  have fix_inv (a : H →ₐ[C] H) : a (↑q⁻¹ : H) = ↑q⁻¹ := by
    apply q.isUnit.mul_right_injective
    change (q : H) * a (↑q⁻¹ : H) = (q : H) * (↑q⁻¹ : H)
    calc
      _ = a ((q : H) * (↑q⁻¹ : H)) := by rw [map_mul, fix_q]
      _ = _ := by rw [q.mul_inv, map_one]
  have inv (u w : Hˣ) (a b : H →ₐ[C] H)
      (ha : (∀ x, AdicCompletion.evalOneₐ (hIdeal B) (a x) =
        AdicCompletion.evalOneₐ (hIdeal B) x) ∧ ∀ j, a (g.coord j) = v u j)
      (hb : (∀ x, AdicCompletion.evalOneₐ (hIdeal B) (b x) =
        AdicCompletion.evalOneₐ (hIdeal B) x) ∧ ∀ j, b (g.coord j) = v w j)
      (hwu : (w : H) * (u : H) = 1) (hfix : a (w : H) = w) :
      a.comp b = AlgHom.id C H := by
    trans e
    · apply heu
      refine ⟨fun x ↦ (ha.1 (b x)).trans (hb.1 x), fun j ↦ ?_⟩
      by_cases hj : j = i <;> simp only [AlgHom.comp_apply, hb.2, v, hj, ite_true, ite_false,
        map_mul, hfix, ha.2, ← mul_assoc, hwu, one_mul]
    · exact (heu _ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
  let α := AlgEquiv.ofAlgHom f f' (inv q q⁻¹ f f' hf hf' q.inv_mul (fix_inv f))
    (inv q⁻¹ q f' f hf' hf q.mul_inv (fix_q f'))
  refine ⟨α, ⟨completion_continuous f, completion_continuous f', hf.1, ?_⟩, ?_⟩
  · intro j
    change f (g.coord j) = _
    simpa only [v, eq] using hf.2 j
  · intro β hβ
    apply AlgEquiv.ext
    exact AlgHom.congr_fun (hfu β.toAlgHom ⟨hβ.2.2.1, fun j ↦ by
      change β (g.coord j) = v q j
      simpa only [v, eq] using hβ.2.2.2 j⟩)

/-- Paper: Complete Lemma A.2.2.3, p. 459. The continuous automorphism scaling the ith coordinate. -/
def scaling (i : Fin d) : H ≃ₐ[C] H := (g.existsUnique_scaling i).exists.choose

/-- Paper: Complete Lemma A.2.2.3, p. 459. The chosen automorphism satisfies the scaling equations. -/
theorem scaling_spec (i : Fin d) : g.IsScaling i (g.scaling i) :=
  (g.existsUnique_scaling i).exists.choose_spec

/-- Paper: Complete Lemma A.2.2.3, p. 459. Independent scalings commute. -/
theorem scaling_commute (i j : Fin d) : Function.Commute (g.scaling i) (g.scaling j) := by
  let : IsScalarTower S C B := g.tower
  let f := (g.scaling i).toAlgHom.comp (g.scaling j).toAlgHom
  let f' := (g.scaling j).toAlgHom.comp (g.scaling i).toAlgHom
  have hi := (g.scaling_spec i).2.2
  have hj := (g.scaling_spec j).2.2
  have hmod : ∀ x, AdicCompletion.evalOneₐ (hIdeal B) (f x) =
      AdicCompletion.evalOneₐ (hIdeal B) x := fun x ↦ (hi.1 _).trans (hj.1 x)
  have hmod' : ∀ x, AdicCompletion.evalOneₐ (hIdeal B) (f' x) =
      AdicCompletion.evalOneₐ (hIdeal B) x := fun x ↦ (hj.1 _).trans (hi.1 x)
  have e : f = f' := (scaling_hom_existsUnique g (f ∘ g.coord) (fun k ↦ hmod _)).unique
    ⟨hmod, fun _ ↦ rfl⟩ ⟨hmod', fun k ↦ by
      change g.scaling j (g.scaling i (g.coord k)) = g.scaling i (g.scaling j (g.coord k))
      have fixes (ι : Fin d) : g.scaling ι (algebraMap S H Polynomial.X) =
          algebraMap S H Polynomial.X := (g.scaling ι).toAlgHom.map_algebraMap _
      have hi' := hi.2 k
      have hj' := hj.2 k
      by_cases hki : k = i
      · rw [ite_eq_left hki] at hi'
        by_cases hkj : k = j
        · rw [ite_eq_left hkj] at hj'
          simp only [hi', hj', map_mul, fixes]
        · rw [ite_eq_right hkj] at hj'
          simp only [hi', hj', map_mul, fixes]
      · rw [ite_eq_right hki] at hi'
        by_cases hkj : k = j
        · rw [ite_eq_left hkj] at hj'
          simp only [hi', hj', map_mul, fixes]
        · rw [ite_eq_right hkj] at hj'
          simp only [hi', hj']⟩
  exact AlgHom.congr_fun e

section

open scoped TensorProduct Pointwise

local notation "I" => hIdeal B
local notation "P" => MvPolynomial (Fin d) C
local notation "t" i:arg => g.map (MvPolynomial.X i)

include g in
private theorem h_mul_injective : Function.Injective (algebraMap S B h * ·) := by
  let : IsScalarTower S C B := g.tower
  let : Module.Flat S C := g.flatBase
  let : Algebra.Smooth C B := g.smooth
  have hr : IsSMulRegular S h := (IsRegular.of_ne_zero (by
    rw [h, ← Polynomial.C_1]
    exact Polynomial.X_sub_C_ne_zero (1 : ℤ))).left
  rw [IsScalarTower.algebraMap_apply S C B h]
  exact hr.of_flat.of_flat

include g in
private theorem h_cancel_mod (n : ℕ) {x y : B ⧸ I ^ (n + 1)}
    (e : Ideal.Quotient.mk _ (algebraMap S B h) * x =
      Ideal.Quotient.mk _ (algebraMap S B h) * y) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) x =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, hIdeal, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_succ'] at e
  obtain ⟨z, hz⟩ := e
  rw [mul_assoc] at hz
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, hIdeal,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨z, h_mul_injective g hz⟩

include g in
private theorem completed_h_mul_injective :
    Function.Injective (algebraMap S H h * ·) := by
  intro a b hab
  apply AdicCompletion.ext_evalₐ
  intro n
  have he := congrArg (AdicCompletion.evalₐ I (n + 1)) hab
  simp only [map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of] at he
  rw [← factor_eval I (Nat.le_succ n) a, ← factor_eval I (Nat.le_succ n) b]
  exact h_cancel_mod g n he

private theorem polynomial_X_regular_mod_constant {A σ : Type*} [CommRing A]
    (c : A) (i : σ) :
    IsSMulRegular (MvPolynomial σ A ⧸ Ideal.span {MvPolynomial.C c})
      (MvPolynomial.X i : MvPolynomial σ A) := by
  intro a b he
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk _ (MvPolynomial.X i) * Ideal.Quotient.mk _ x =
    Ideal.Quotient.mk _ (MvPolynomial.X i) * Ideal.Quotient.mk _ y at he
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, Ideal.mem_span_singleton,
    MvPolynomial.C_dvd_iff_dvd_coeff] at he
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, MvPolynomial.C_dvd_iff_dvd_coeff]
  intro m
  have hm := he (Finsupp.single i 1 + m)
  rw [MvPolynomial.coeff_X_mul m i (x - y)] at hm
  exact hm

private theorem coord_regular_mod (i : Fin d) (n : ℕ) :
    Function.Injective (Ideal.Quotient.mk (I ^ n) (t i) * ·) := by
  let : IsScalarTower S C B := g.tower
  let : Algebra P B := g.map.toRingHom.toAlgebra
  let : Algebra.Etale P B := g.etale.toAlgebra
  let c := algebraMap S C h ^ n
  let K : Ideal P := Ideal.span {MvPolynomial.C c}
  have hK : K.map (algebraMap P B) = I ^ n := by
    change (Ideal.span {MvPolynomial.C c}).map (algebraMap P B) = _
    rw [Ideal.map_span, Set.image_singleton, hIdeal, Ideal.span_singleton_pow]
    congr 2
    change g.map (MvPolynomial.C c) = _
    rw [← MvPolynomial.algebraMap_eq, g.map.commutes]
    change algebraMap C B (algebraMap S C h ^ n) = _
    rw [map_pow,
      ← IsScalarTower.algebraMap_apply S C B h]
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B K).symm
  let f := (e.toLinearMap.restrictScalars P).comp (TensorProduct.mk P B (P ⧸ K) 1)
  have hf : IsBaseChange B f := IsBaseChange.of_equiv e.toLinearEquiv (fun _ ↦ rfl)
  have hr := (polynomial_X_regular_mod_constant c i).of_flat_of_isBaseChange hf
  change IsSMulRegular (B ⧸ I ^ n) (algebraMap P B (MvPolynomial.X i))
  rw [← hK]
  exact hr

private theorem completed_coord_mul_injective (i : Fin d) :
    Function.Injective (g.coord i * ·) := by
  intro a b he
  apply AdicCompletion.ext_evalₐ
  intro n
  apply coord_regular_mod g i n
  simpa only [map_mul, coord, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of] using congrArg (AdicCompletion.evalₐ I n) he

private theorem jackson_denominator_injective (i : Fin d) :
    Function.Injective ((algebraMap S H h * g.coord i) * ·) := by
  intro a b he
  simp only [mul_assoc] at he
  exact completed_coord_mul_injective g i (completed_h_mul_injective g he)

private theorem scaling_mod_coord (i : Fin d) (n : ℕ) (hn : 0 < n) (b : H) :
    let J : Ideal B := Ideal.span {t i}
    let p := Ideal.Quotient.factor (le_sup_left : I ^ n ≤ I ^ n ⊔ J)
    p (AdicCompletion.evalₐ I n (g.scaling i b)) = p (AdicCompletion.evalₐ I n b) := by
  let : IsScalarTower S C B := g.tower
  let J : Ideal B := Ideal.span {t i}
  let K := I ^ n ⊔ J
  let L := I ⊔ J
  let hKL : K ≤ L := sup_le_sup (Ideal.pow_le_self hn.ne') le_rfl
  let p := Ideal.Quotient.factorₐ C hKL
  have hp : IsNilpotent (RingHom.ker p.toRingHom) := by
    use n
    change RingHom.ker (Ideal.Quotient.factor hKL) ^ n = ⊥
    rw [Ideal.Quotient.factor_ker, show L = I ⊔ J from rfl, Ideal.map_sup,
      Ideal.map_mk_eq_bot_of_le (show J ≤ K from le_sup_right), sup_bot_eq,
      ← Ideal.map_pow]
    exact Ideal.map_mk_eq_bot_of_le le_sup_left
  let e := (Ideal.Quotient.factorₐ C (le_sup_left : I ^ n ≤ K)).comp
    ((AdicCompletion.evalₐ I n).restrictScalars C)
  have pe (x : H) : p (e x) =
      Ideal.Quotient.factor (le_sup_left : I ≤ L) (AdicCompletion.evalOneₐ I x) := by
    change Ideal.Quotient.factor hKL
      (Ideal.Quotient.factor (le_sup_left : I ^ n ≤ K) (AdicCompletion.evalₐ I n x)) = _
    rw [Ideal.Quotient.factor_comp_apply, ← factor_evalOne I hn x,
      Ideal.Quotient.factor_comp_apply]
  let F := (g.scaling i).toAlgHom
  let inc := IsScalarTower.toAlgHom C B H
  let u := (e.comp F).comp inc
  let v := e.comp inc
  have hv (x : B) : v x = Ideal.Quotient.mk K x := by
    change Ideal.Quotient.factor (le_sup_left : I ^ n ≤ K)
      (AdicCompletion.evalₐ I n (algebraMap B H x)) = _
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, Ideal.Quotient.factor_mk]
  have he : u = v := by
    apply (etale_lift g p (Ideal.Quotient.factor_surjective hKL) hp
      (v.comp g.map) (p.comp v) (AlgHom.comp_assoc ..).symm).unique
    · constructor
      · apply AlgHom.ext
        intro x
        change p (e (g.scaling i (algebraMap B H x))) = p (e (algebraMap B H x))
        rw [pe, pe, (g.scaling_spec i).2.2.1]
      · apply MvPolynomial.algHom_ext
        intro j
        change e (g.scaling i (g.coord j)) = e (g.coord j)
        rw [(g.scaling_spec i).2.2.2]
        by_cases hj : j = i
        · subst j
          have hzero : e (g.coord i) = 0 := by
            change v (t i) = 0
            rw [hv, Ideal.Quotient.eq_zero_iff_mem]
            exact (le_sup_right : J ≤ K) (Ideal.mem_span_singleton_self _)
          rw [ite_eq_left rfl, map_mul, hzero, mul_zero]
        · rw [ite_eq_right hj]
    · exact ⟨rfl, rfl⟩
  let F₀ := F.comp inc
  have hh : F₀ (algebraMap S B h) = algebraMap S H h := F₀.map_algebraMap h
  have hF : F = completionMap F₀ hh :=
    completion_ext fun x ↦ (completionMap_of F₀ hh x).symm
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n b)
  change Ideal.Quotient.factor (le_sup_left : I ^ n ≤ K)
    (AdicCompletion.evalₐ I n (F b)) = _
  rw [hF, completionMap_eval, ← hx, completionMapAt_mk]
  exact (AlgHom.congr_fun he x).trans (by
    change e (algebraMap B H x) =
      Ideal.Quotient.factor (le_sup_left : I ^ n ≤ K) (Ideal.Quotient.mk _ x)
    rw [Ideal.Quotient.factor_mk]
    exact hv x)

private theorem coord_dvd_at (i : Fin d) (b : H) (n : ℕ) :
    AdicCompletion.evalₐ I n (g.coord i) ∣
      AdicCompletion.evalₐ I n (g.scaling i b - b) := by
  by_cases hn : 0 < n
  · let J : Ideal B := Ideal.span {t i}
    have he : AdicCompletion.evalₐ I n (g.scaling i b - b) ∈
        RingHom.ker (Ideal.Quotient.factor (le_sup_left : I ^ n ≤ I ^ n ⊔ J)) := by
      rw [RingHom.mem_ker, map_sub, map_sub, sub_eq_zero]
      exact scaling_mod_coord g i n hn b
    rw [Ideal.Quotient.factor_ker, Ideal.map_sup, Ideal.map_mk_eq_bot_of_le le_rfl,
      bot_sup_eq] at he
    change _ ∈ (Ideal.span {t i}).map _ at he
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at he
    simpa only [coord, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AdicCompletion.evalₐ_of] using he
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    have : Subsingleton (B ⧸ I ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact ⟨0, Subsingleton.elim _ _⟩

private theorem completion_mk_residues (z : ∀ n : ℕ, B ⧸ I ^ n)
    (hz : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (z n) = z m) :
    ∃ w : H, ∀ n, AdicCompletion.evalₐ I n w = z n := by
  have eq (n : ℕ) : (I ^ n • ⊤ : Ideal B) = I ^ n := by simp
  let w : H := ⟨fun n ↦ Ideal.Quotient.factor (le_of_eq (eq n).symm) (z n), by
    intro m n hmn
    change Submodule.factor (Submodule.pow_smul_top_le I B hmn)
      (Ideal.Quotient.factor (le_of_eq (eq n).symm) (z n)) =
      Ideal.Quotient.factor (le_of_eq (eq m).symm) (z m)
    rw [Submodule.factor_eq_factor, Ideal.Quotient.factor_comp_apply, ← hz hmn]
    exact (Ideal.Quotient.factor_comp_apply _ _ _).symm⟩
  refine ⟨w, fun n ↦ ?_⟩
  rw [← AdicCompletion.factor_eval_eq_evalₐ I w (le_of_eq (eq n)), AdicCompletion.eval_apply]
  rw [Submodule.factor_eq_factor]
  change Ideal.Quotient.factor (le_of_eq (eq n))
      (Ideal.Quotient.factor (le_of_eq (eq n).symm) (z n)) = z n
  rw [Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_eq, RingHom.id_apply]

private theorem scaling_diff_coord_dvd (i : Fin d) (b : H) :
    g.coord i ∣ g.scaling i b - b := by
  choose z hz using coord_dvd_at g i b
  have hc {m n : ℕ} (hmn : m ≤ n) :
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (z n) = z m := by
    apply coord_regular_mod g i m
    have e := congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)) (hz n)
    simp only [map_mul, factor_eval I hmn] at e
    simpa only [coord, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AdicCompletion.evalₐ_of] using e.symm.trans (hz m)
  obtain ⟨w, hw⟩ := completion_mk_residues z @hc
  exact ⟨w, AdicCompletion.ext_evalₐ fun n ↦ by rw [map_mul, hw, ← hz]⟩

end

/-- Paper: Complete Lemma A.2.2.3, p. 459. Division of the difference by htᵢ is exact and unique. -/
theorem existsUnique_difference (i : Fin d) (b : H) :
    ∃! z : H, algebraMap S H h * g.coord i * z = g.scaling i b - b := by
  obtain ⟨w, hw⟩ := scaling_diff_coord_dvd g i b
  have hzero : AdicCompletion.evalₐ (hIdeal B) 1 (g.scaling i b - b) = 0 := by
    have e := (g.scaling_spec i).2.2.1 b
    rw [map_sub, sub_eq_zero]
    apply (Ideal.quotientEquivAlgOfEq B (pow_one (hIdeal B))).injective
    exact e
  have hwzero : AdicCompletion.evalₐ (hIdeal B) 1 w = 0 := by
    apply coord_regular_mod g i 1
    rw [hw, map_mul] at hzero
    simpa only [coord, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of, mul_zero] using hzero
  have hm : w ∈ hIdeal H := by
    rw [← pow_one (hIdeal H), ← completion_eval_ker, RingHom.mem_ker]
    exact hwzero
  change w ∈ Ideal.span {algebraMap S H h} at hm
  rw [Ideal.mem_span_singleton] at hm
  obtain ⟨z, rfl⟩ := hm
  have hz : algebraMap S H h * g.coord i * z = g.scaling i b - b := by
    rw [hw]
    ac_rfl
  exact ⟨z, hz, fun y hy ↦ jackson_denominator_injective g i (hy.trans hz.symm)⟩

/-- Paper: Complete Definition A.2.2.4, p. 460. The exact quotients assemble into a C-linear operator. -/
theorem exists_jackson (i : Fin d) : ∃ D : H →ₗ[C] H,
    ∀ b, algebraMap S H h * g.coord i * D b = g.scaling i b - b := by
  choose D hD using fun b ↦ (g.existsUnique_difference i b).exists
  refine ⟨{ toFun := D, map_add' := ?_, map_smul' := ?_ }, hD⟩
  · intro a b
    apply jackson_denominator_injective g i
    dsimp only
    rw [hD, mul_add, hD, hD, map_add]
    abel
  · intro c b
    apply jackson_denominator_injective g i
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [hD, map_mul, AlgEquiv.commutes,
      mul_left_comm (algebraMap S H h * g.coord i) (algebraMap C H c), hD, mul_sub]

/-- Paper: Complete Definition A.2.2.4, p. 460. The ith Jackson derivative. -/
def jackson (i : Fin d) : H →ₗ[C] H := (g.exists_jackson i).choose

/-- Paper: Complete Definition A.2.2.4, p. 460. The defining divided-difference equation. -/
theorem jackson_spec (i : Fin d) (b : H) :
    algebraMap S H h * g.coord i * g.jackson i b = g.scaling i b - b :=
  (g.exists_jackson i).choose_spec b

local notation:max "Forms" r:arg => ((Fin r ↪o Fin d) → H)

/-- Paper: Complete Definition A.2.2.4, p. 460. In the coefficient of dtⱼ₀ ∧ ⋯ ∧ dtⱼᵣ,
omitting position a contributes the sign (−1)ᵃ. -/
def differential (r : ℕ) : Forms r →ₗ[C] Forms (r + 1) :=
  LinearMap.pi fun J ↦ ∑ a : Fin (r + 1), (-1 : C) ^ a.val •
    (g.jackson (J a)).comp (LinearMap.proj (a.succAboveOrderEmb.trans J))

/-- Paper: Complete Definition A.2.2.4, p. 460. Each alternating summand differentiates
the coefficient of the tuple obtained by deleting a single position. -/
theorem differential_apply (r : ℕ) (ω : Forms r) (J : Fin (r + 1) ↪o Fin d) :
    g.differential r ω J = ∑ a : Fin (r + 1), (-1 : C) ^ a.val •
      g.jackson (J a) (ω (a.succAboveOrderEmb.trans J)) := by
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

section

private theorem completed_basis_equiv {R M K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype K] (I : Ideal R) (b : Module.Basis K R M) :
    ∃ e : (K → AdicCompletion I R) ≃ₗ[AdicCompletion I R] AdicCompletion I M,
      ∀ i : K, e (fun j ↦ if j = i then 1 else 0) = AdicCompletion.of I M (b i) := by
  let ePi := AdicCompletion.piEquivOfFintype I (fun _ : K ↦ R)
  let eB := AdicCompletion.congr I b.equivFun.symm
  refine ⟨ePi.symm.trans eB, fun i ↦ ?_⟩
  let f := b.equivFun (b i)
  have he (j : K) :
      ePi (AdicCompletion.of I (K → R) f) j = if j = i then 1 else 0 := by
    rw [show ePi (AdicCompletion.of I (K → R) f) = AdicCompletion.pi I (fun _ ↦ R)
      (AdicCompletion.of I (K → R) f) from AdicCompletion.piEquivOfFintype_apply ..]
    change AdicCompletion.map I (LinearMap.proj j) (AdicCompletion.of I (K → R) f) = _
    rw [AdicCompletion.map_of, LinearMap.proj_apply, show f j = _ from b.equivFun_self i j]
    by_cases h : j = i
    · rw [h]
      simp only [ite_true]
      rfl
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  change eB (ePi.symm _) = _
  rw [← funext he, ePi.symm_apply_apply]
  change AdicCompletion.congr I b.equivFun.symm (AdicCompletion.of I (K → R) f) = _
  rw [AdicCompletion.congr_apply, AdicCompletion.map_of, LinearEquiv.coe_toLinearMap]
  exact congrArg (AdicCompletion.of I M) (b.equivFun.symm_apply_apply (b i))

private theorem coord_kaehler_basis :
    ∃ b : Module.Basis (Fin d) B Ω[B⁄C],
      ∀ j, b j = KaehlerDifferential.D C B (g.map (MvPolynomial.X j)) := by
  let P := MvPolynomial (Fin d) C
  let : Algebra P B := g.map.toRingHom.toAlgebra
  let : IsScalarTower C P B := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P B := g.etale.toAlgebra
  let eD := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale C P B
  let b := ((KaehlerDifferential.mvPolynomialBasis C (Fin d)).baseChange B).map eD
  have hb (j : Fin d) : b j = KaehlerDifferential.D C B (g.map (MvPolynomial.X j)) := by
    apply eD.symm.injective
    simp only [b, Module.Basis.map_apply, eD.symm_apply_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, eD]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      C P B (MvPolynomial.X j)).symm
  exact ⟨b, hb⟩

private theorem coord_exterior_basis (r : ℕ) :
    ∃ b : Module.Basis (Fin r ↪o Fin d) B (⋀[B]^r Ω[B⁄C]),
      ∀ J, b J = exteriorPower.ιMulti B r fun j ↦
        KaehlerDifferential.D C B (g.map (MvPolynomial.X (J j))) := by
  obtain ⟨b, hb⟩ := coord_kaehler_basis g
  let eJ := Set.powersetCard.ofFinEmbEquiv (n := r) (I := Fin d)
  refine ⟨(b.exteriorPower r).reindex eJ.symm, fun J ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply]
  change exteriorPower.ιMulti B r (b ∘ eJ.symm (eJ J)) = _
  rw [eJ.symm_apply_apply]
  exact congrArg (exteriorPower.ιMulti B r) (funext fun j ↦ hb (J j))

end

/-- Paper: Complete Definition A.2.2.4, p. 460. The coordinate module identifies with the
completion of the exterior power of the relative Kähler differentials. -/
theorem forms_equiv_completion (r : ℕ) :
    ∃ e : (Forms r) ≃ₗ[H] AdicCompletion (hIdeal B) (⋀[B]^r (Ω[B⁄C])),
      ∀ J : Fin r ↪o Fin d, e (fun J' ↦ if J' = J then 1 else 0) =
        AdicCompletion.of (hIdeal B) _ (exteriorPower.ιMulti B r fun j ↦
          KaehlerDifferential.D C B (g.map (MvPolynomial.X (J j)))) := by
  let : Finite (Fin r ↪o Fin d) := Finite.of_injective
    (fun J : Fin r ↪o Fin d ↦ (J : Fin r → Fin d)) (fun _ _ e ↦ RelEmbedding.ext (congrFun e))
  let : Fintype (Fin r ↪o Fin d) := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := coord_exterior_basis g r
  obtain ⟨e, he⟩ := completed_basis_equiv (hIdeal B) b
  exact ⟨e, fun J ↦ (he J).trans (congrArg (AdicCompletion.of (hIdeal B) _) (hb J))⟩

section

private theorem jackson_commute (i j : Fin d) : Function.Commute (g.jackson i) (g.jackson j) := by
  by_cases hij : i = j
  · subst j
    exact fun _ ↦ rfl
  let : IsScalarTower S C B := g.tower
  let a (k : Fin d) := algebraMap S H h * g.coord k
  have exchange (k l : Fin d) (hkl : k ≠ l) (b : H) :
      a k * (a l * g.jackson k (g.jackson l b)) =
        g.scaling k (g.scaling l b) - g.scaling k b - (g.scaling l b - b) := by
    have fixh : g.scaling k (algebraMap S H h) = algebraMap S H h :=
      (g.scaling k).toAlgHom.map_algebraMap h
    have fix : g.scaling k (a l) = a l := by
      dsimp only [a]
      rw [map_mul, fixh, (g.scaling_spec k).2.2.2, ite_eq_right hkl.symm]
    calc
      _ = a l * (a k * g.jackson k (g.jackson l b)) := mul_left_comm ..
      _ = a l * (g.scaling k (g.jackson l b) - g.jackson l b) := by rw [g.jackson_spec]
      _ = g.scaling k (a l * g.jackson l b) - a l * g.jackson l b := by
        rw [mul_sub, map_mul, fix]
      _ = _ := by rw [g.jackson_spec, map_sub]
  intro b
  apply (jackson_denominator_injective g i).comp (jackson_denominator_injective g j)
  change a i * (a j * g.jackson i (g.jackson j b)) = a i * (a j * g.jackson j (g.jackson i b))
  have hcomm : g.scaling i (g.scaling j b) = g.scaling j (g.scaling i b) :=
    g.scaling_commute i j b
  rw [exchange i j hij, mul_left_comm (a i), exchange j i (Ne.symm hij), hcomm]
  abel

end

/-- Paper: Complete Lemma A.2.2.5, p. 460. Consecutive differentials compose to zero. -/
theorem differential_squared (r : ℕ) :
    (g.differential (r + 1)).comp (g.differential r) = 0 := by
  apply LinearMap.ext
  intro ω
  funext J
  let f (p : Fin (r + 2) × Fin (r + 1)) : H :=
    (-1 : C) ^ (p.1.val + p.2.val) •
      g.jackson (J p.1) (g.jackson (J (p.1.succAbove p.2))
        (ω (p.2.succAboveOrderEmb.trans (p.1.succAboveOrderEmb.trans J))))
  have expand : (g.differential (r + 1)) (g.differential r ω) J = ∑ p, f p := by
    simp only [g.differential_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add,
      RelEmbedding.trans_apply, Fin.coe_succAboveOrderEmb, Fintype.sum_prod_type, f]
  rw [LinearMap.comp_apply, expand, LinearMap.zero_apply, Pi.zero_apply]
  let swap (p : Fin (r + 2) × Fin (r + 1)) := (p.1.succAbove p.2, p.2.predAbove p.1)
  apply Finset.sum_ninvolution swap
  · rintro ⟨a, b⟩
    have tuple :
        (b.predAbove a).succAboveOrderEmb.trans ((a.succAbove b).succAboveOrderEmb.trans J) =
          b.succAboveOrderEmb.trans (a.succAboveOrderEmb.trans J) := by
      apply RelEmbedding.ext
      intro k
      simp only [RelEmbedding.trans_apply, Fin.coe_succAboveOrderEmb,
        Fin.succAbove_succAbove_succAbove_predAbove]
    dsimp only [f, swap]
    rw [tuple, Fin.succAbove_succAbove_predAbove, Fin.neg_one_pow_succAbove_add_predAbove,
      jackson_commute g (J (a.succAbove b)) (J a) _, neg_smul, add_neg_cancel]
  · intro p _
    exact fun eq ↦ Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst eq)
  · intro p
    exact Finset.mem_univ _
  · rintro ⟨a, b⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove a b)
      (Fin.predAbove_predAbove_succAbove a b)

/-- Paper: Complete Definition A.2.2.4, p. 460. The Aomoto–Jackson cochain complex over C. -/
@[expose] def complex : CochainComplex (ModuleCat C) ℕ :=
  CochainComplex.of (fun r ↦ ModuleCat.of C (Forms r))
    (fun r ↦ ModuleCat.ofHom (g.differential r))
    (fun r ↦ ModuleCat.hom_ext (g.differential_squared r))

/-- Paper: Complete Lemma A.2.2.5, p. 460. The scaling in the twisted product rule acts on b. -/
theorem jackson_mul (i : Fin d) (a b : H) :
    g.jackson i (a * b) = g.jackson i a * g.scaling i b + a * g.jackson i b := by
  apply jackson_denominator_injective g i
  let k := algebraMap S H h * g.coord i
  change k * g.jackson i (a * b) =
    k * (g.jackson i a * g.scaling i b + a * g.jackson i b)
  calc
    _ = g.scaling i (a * b) - a * b := g.jackson_spec i (a * b)
    _ = (g.scaling i a - a) * g.scaling i b + a * (g.scaling i b - b) := by
      rw [map_mul, sub_mul, mul_sub]
      abel
    _ = _ := by
      rw [← g.jackson_spec i a, ← g.jackson_spec i b, mul_add, mul_assoc,
        mul_left_comm k a]

/-- Paper: Complete Lemma A.2.2.5, p. 460. The derivative of a coordinate is the Kronecker delta. -/
theorem jackson_coord (i j : Fin d) :
    g.jackson i (g.coord j) = if i = j then 1 else 0 := by
  apply jackson_denominator_injective g i
  dsimp only
  rw [g.jackson_spec, (g.scaling_spec i).2.2.2]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, h, map_sub, map_one, sub_mul, one_mul]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), mul_zero, sub_self]

end Chart

/-- Paper: Complete Example A.2.2.2, p. 459. Inverting the coordinate on the affine line
gives an étale chart with the localization map as framing. -/
theorem laurent_chart :
    let P := MvPolynomial (Fin 1) S
    let B := Localization.Away (MvPolynomial.X (0 : Fin 1) : P)
    ∃ g : Chart S B 1, ∀ f, g.map f = algebraMap P B f := by
  dsimp only
  let P := MvPolynomial (Fin 1) S
  let x : P := MvPolynomial.X 0
  let B := Localization.Away x
  let : Algebra.Etale P B := Algebra.Etale.of_isLocalizationAway x
  let : Algebra.Smooth P B := inferInstance
  let g : Chart S B 1 :=
    { tower := inferInstance
      flatBase := inferInstance
      smooth := Algebra.Smooth.comp S P B
      map := IsScalarTower.toAlgHom S P B
      etale := RingHom.etale_algebraMap.mpr (show Algebra.Etale P B from inferInstance) }
  exact ⟨g, fun _ ↦ rfl⟩

/-- Paper: Complete Example A.2.2.6, p. 461. On the polynomial line the coordinate and its
scaled image differ, and its Jackson derivative is the nonzero unit. -/
theorem line_chart_witness :
    ∃ g : Chart S (MvPolynomial (Fin 1) S) 1, g.map = AlgHom.id _ _ ∧ g.IsPolynomial ∧
      g.scaling 0 (g.coord 0) ≠ g.coord 0 ∧ g.jackson 0 (g.coord 0) = 1 ∧
      g.jackson 0 (g.coord 0) ≠ 0 ∧ g.differential 0 (fun _ ↦ g.coord 0) ≠ 0 ∧
      g.complex.d 0 1 ≠ 0 := by
  let P := MvPolynomial (Fin 1) S
  let H := AdicCompletion (hIdeal P) P
  let g : Chart S P 1 :=
    { tower := inferInstance
      flatBase := inferInstance
      smooth := inferInstance
      map := AlgHom.id S P
      etale := RingHom.Etale.of_bijective Function.bijective_id }
  let f : P →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
  have hf : hIdeal P ≤ RingHom.ker f := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change f (algebraMap S P h) = 0
    rw [MvPolynomial.algebraMap_eq]
    change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ : Fin 1 ↦ 0))
      (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C]
    change Polynomial.eval 1 h = 0
    rw [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  let e : H →+* ℤ := (Ideal.Quotient.lift _ f (fun _ hx ↦ hf hx)).comp
    (AdicCompletion.evalOneₐ (hIdeal P)).toRingHom
  have h1 : (1 : H) ≠ 0 := by
    intro eq
    apply one_ne_zero (α := ℤ)
    simpa only [map_one, map_zero] using congrArg e eq
  have hj : g.jackson 0 (g.coord 0) = 1 := by
    rw [g.jackson_coord, ite_eq_left rfl]
  have hsc : g.scaling 0 (g.coord 0) ≠ g.coord 0 := by
    intro eq
    have he := g.jackson_spec 0 (g.coord 0)
    rw [hj, eq, sub_self] at he
    apply h1
    apply Chart.jackson_denominator_injective g 0
    simpa only [mul_zero] using he
  have hd : g.differential 0 (fun _ ↦ g.coord 0) ≠ 0 := by
    intro eq
    let J : Fin 1 ↪o Fin 1 := (OrderIso.refl _).toOrderEmbedding
    have hJ : J 0 = 0 := rfl
    have ev := congrFun eq J
    rw [g.differential_apply, Fin.sum_univ_one, hJ] at ev
    exact h1 (by simpa only [Fin.val_zero, pow_zero, one_smul, hj, Pi.zero_apply] using ev)
  refine ⟨g, rfl, Function.bijective_id, hsc, hj, by rw [hj]; exact h1, hd, ?_⟩
  intro eq
  have hd0 : g.complex.d 0 (0 + 1) = ModuleCat.ofHom (g.differential 0) :=
    CochainComplex.of_d (fun r ↦ ModuleCat.of S ((Fin r ↪o Fin 1) → H))
      (fun r ↦ ModuleCat.ofHom (g.differential r)) 0
  have he : ModuleCat.ofHom (g.differential 0) = 0 := hd0.symm.trans eq
  apply hd
  have hz : g.differential 0 = 0 := by
    simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_zero] using congrArg ModuleCat.Hom.hom he
  rw [hz, LinearMap.zero_apply]

end Masullo.ADI
