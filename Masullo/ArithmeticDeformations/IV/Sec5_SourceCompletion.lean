module

public import Masullo.ArithmeticDeformations.IV.Sec2a
public import Masullo.ArithmeticDeformations.IV.Sec5Base
public import Masullo.ArithmeticDeformations.IV.Sec5_Division
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.DeltaRing.Completion
import Masullo.ArithmeticDeformations.IV.Sec5_SourceCompletion_Imports

/-!
# Flatness and the bounded prism on the completed source

ADIV v1, Theorem 5.1.2, pp. 28–29 (`thm:p-comparison`, lines 1572–1626).
Flatness of the saturated presentation along the closed fibre suffices for
flatness after completion. Only the coefficient ring needs to be Noetherian.
Then flat base change of the bounded prism from §1 gives the two formulas
for the Cartier ideal required by the marking construction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti TauCeti.DeltaRing

universe u

section

variable {B U : Type*} [CommRing B] [CommRing U] [Algebra B U]

/-- Flatness on the local rings along the closed fibre implies flatness
after reduction to that fibre. This also applies to every thickening. -/
theorem quotient_flat_of_flatAt (I : Ideal B)
    (h : ∀ (q : Ideal U) [q.IsPrime], I.map (algebraMap B U) ≤ q →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    Module.Flat (B ⧸ I) (U ⧸ I.map (algebraMap B U)) := by
  let J := I.map (algebraMap B U)
  apply Module.flat_of_isLocalized_maximal (R := B ⧸ I) (U ⧸ J) (U ⧸ J)
    (fun q _ => Localization.AtPrime q) (fun q _ => Algebra.linearMap _ _)
  intro m hm
  let q := m.comap (Ideal.Quotient.mk J)
  let V := Localization.AtPrime q
  let l := algebraMap U V
  let W := V ⧸ J.map l
  -- The localization at m of U/J is the quotient of U_q by J U_q.
  have hq : J ≤ q := fun a ha => show Ideal.Quotient.mk J a ∈ m from
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha) ▸ m.zero_mem
  have : IsLocalization.AtPrime W m := isLocalization_atPrime_quotient q V J m rfl
  let e := Ideal.quotEquivOfEq (Ideal.map_map (I := I) (algebraMap B U) l).symm
  let e' := IsLocalization.algEquiv m.primeCompl W (Localization.AtPrime m)
  have hf := ((RingHom.flat_quotientMap _ (h q hq) I).comp
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)).comp
    (RingHom.Flat.of_bijective (f := e'.toRingHom) e'.bijective)
  apply RingHom.flat_algebraMap_iff.mp
  convert hf using 1
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (IsScalarTower.algebraMap_apply (B ⧸ I) (U ⧸ J) (Localization.AtPrime m) _).trans
    (e'.commutes (Ideal.Quotient.mk J (algebraMap B U a))).symm

end

section

open CategoryTheory CategoryTheory.Limits

universe v

variable {B : Type u} [CommRing B] [IsNoetherianRing B]

/-- The module form of Stacks 0912 for the tower of adic quotients. -/
private theorem module_flat_completion (I : Ideal B) (M : Type u)
    [AddCommGroup M] [Module B M]
    (h : ∀ n : ℕ, Module.Flat (B ⧸ I ^ n) (M ⧸ (I ^ n • (⊤ : Submodule B M)))) :
    Module.Flat B (AdicCompletion I M) := by
  let F := quotientTower I M
  let act : ∀ n : ℕ, Module (B ⧸ I ^ n) (F.obj (.op n)) :=
    fun n => Module.instQuotientIdealSubmoduleHSMulTop M (I ^ n)
  have ht : ∀ n : ℕ, letI := act n
      IsScalarTower B (B ⧸ I ^ n) (F.obj (.op n)) := by
    intro n
    change IsScalarTower B (B ⧸ I ^ n) (M ⧸ (I ^ n • (⊤ : Submodule B M)))
    infer_instance
  have hs : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op) :=
    fun n => Submodule.factor_surjective (Submodule.pow_smul_top_le I M (Nat.le_succ n))
  have : Module.Flat B (limit.cone F).pt :=
    (flat_limit_and_tensor_limit_of_flat_quotients I F act ht h hs).1
  exact Module.Flat.of_linearEquiv
    ((adicCompletionIsLimit I M).conePointUniqueUpToIso (limit.isLimit F)).toLinearEquiv

/-- Work with a copy of U in the universe of the coefficient ring so that
the quotient tower belongs to the module category in the limit criterion. -/
private theorem flat_completion_equiv (I : Ideal B) {U : Type v} [CommRing U] [Algebra B U]
    {M : Type u} [AddCommGroup M] [Module B M] (e : M ≃ₗ[B] U)
    (h : ∀ (q : Ideal U) [q.IsPrime], I.map (algebraMap B U) ≤ q →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    (algebraMap B (AdicCompletion (I.map (algebraMap B U)) U)).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  have : Module.Flat B (AdicCompletion I M) := by
    apply module_flat_completion
    intro n
    have : Module.Flat (B ⧸ I ^ n) (U ⧸ (I ^ n).map (algebraMap B U)) := by
      apply quotient_flat_of_flatAt
      intro q _ hq
      rw [Ideal.map_pow] at hq
      exact h q (Ideal.IsPrime.le_of_pow_le hq)
    let J := (I ^ n).map (algebraMap B U)
    apply Module.Flat.of_linearEquiv (M := U ⧸ J)
    apply LinearEquiv.extendScalarsOfSurjective (R := B) Ideal.Quotient.mk_surjective
    exact (Submodule.Quotient.equiv _ (J.restrictScalars B) e (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Ideal.smul_top_eq_map])).trans
        (Submodule.Quotient.restrictScalarsEquiv B J)
  exact Module.Flat.of_linearEquiv ((adicCompletionLinearEquivMap I U).symm.trans
    ((AdicCompletion.congr I e).symm.restrictScalars B))

/-- Completion along an extended ideal is flat over the Noetherian base
when all local rings of the algebra above the ideal are flat over the base.
The module tower has surjective transitions and flat terms over the
corresponding base quotients, so Stacks 0912 applies. -/
theorem adicCompletion_flat_of_flatAt {U : Type v} [CommRing U] [Algebra B U] (I : Ideal B)
    (h : ∀ (q : Ideal U) [q.IsPrime], I.map (algebraMap B U) ≤ q →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    Module.Flat B (AdicCompletion (I.map (algebraMap B U)) U) := by
  -- Place both modules in the larger universe without changing the primes of U.
  let S := ULift.{v} B
  let e : S ≃+* B := ULift.ringEquiv
  let := ((algebraMap B U).comp e.toRingHom).toAlgebra
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv B e.symm
  let J := I.map e.symm.toRingHom
  have hJ : J.map (algebraMap S U) = I.map (algebraMap B U) := Ideal.map_map _ _
  have hf : (algebraMap S (AdicCompletion (J.map (algebraMap S U)) U)).Flat := by
    let : Module S U := Algebra.toModule
    let : Module S (ULift.{u} U) := ULift.module'
    refine flat_completion_equiv (U := U) J (ULift.moduleEquiv : ULift.{u} U ≃ₗ[S] U) ?_
    intro q _ hq
    rw [hJ] at hq
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp (h q hq)
  rw [hJ] at hf
  exact RingHom.flat_algebraMap_iff.mp ((RingHom.Flat.of_bijective
    (f := e.symm.toRingHom) e.symm.bijective).comp hf)

variable {U : Type v} [CommRing U] [Algebra B U]

/-- Flatness for the joint completion, with hypotheses in the form of
the local conclusion of `normalizedSourceJets_flatAt`. -/
theorem sourceCompletion_flat (p : ℕ) (d : B)
    (h : ∀ (q : Ideal U) [q.IsPrime], (p : B) ∈ q.comap (algebraMap B U) →
      d ∈ q.comap (algebraMap B U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    Module.Flat B (AdicCompletion (Ideal.span {(p : U)} ⊔
      Ideal.span {algebraMap B U d}) U) := by
  have hf := adicCompletion_flat_of_flatAt (U := U) (Ideal.span {(p : B)} ⊔ Ideal.span {d})
    fun q _ hq => h q
      (Ideal.map_le_iff_le_comap.mp hq (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      (Ideal.map_le_iff_le_comap.mp hq (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have he : (Ideal.span {(p : B)} ⊔ Ideal.span {d}).map (algebraMap B U) =
      Ideal.span {(p : U)} ⊔ Ideal.span {algebraMap B U d} := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_natCast]
  rwa [he] at hf

end

section

variable {B C : Type*} [CommRing B] [CommRing C]

/-- Flat base change preserves the same exponent for bounded power torsion.
Apply the equational criterion to the single relation pⁿ x = 0. -/
private theorem flat_power_torsion [Algebra B C] [Module.Flat B C] {p c : ℕ}
    (hb : ∀ x : B, (∃ n : ℕ, (p : B) ^ n * x = 0) → (p : B) ^ c * x = 0)
    (x : C) (hx : ∃ n : ℕ, (p : C) ^ n * x = 0) : (p : C) ^ c * x = 0 := by
  obtain ⟨n, hn⟩ := hx
  have hr : (p : B) ^ n • x = 0 := by
    simpa only [Algebra.smul_def, map_pow, map_natCast] using hn
  obtain ⟨k, a, y, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => (p : B) ^ n) (x := fun _ : Unit => x)
    (by simpa only [Fintype.sum_unique] using hr)
  have hs : (p : B) ^ c • x = 0 := by
    rw [show x = ∑ j, a () j • y j from he (), Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [smul_smul, hb _ ⟨n, by simpa only [Fintype.sum_unique] using hz j⟩, zero_smul]
  simpa only [Algebra.smul_def, map_pow, map_natCast] using hs

/-- A flat δ-map out of a bounded prism gives a bounded prism on the target
if it is complete for the prime and the extended Cartier ideal. -/
theorem boundedPrism_of_flat_deltaMap {p : ℕ} [Fact p.Prime] [DeltaRing p B] [DeltaRing p C]
    (P : Prism p B) (hb : P.IsBounded) (f : B →+* C) (hf : f.Flat) (hδ : IsDeltaMap p f)
    (hc : IsAdicComplete (Ideal.span {(p : C)} ⊔ P.ideal.map f) C) :
    ∃ Q : Prism p C, Q.IsBounded ∧ Q.ideal = P.ideal.map f := by
  let := f.toAlgebra
  have : Module.Flat B C := hf
  have hi : Module.Invertible C (P.ideal.map f) :=
    Module.Invertible.congr (LinearEquiv.ofBijective _
      (Ideal.liftBaseChange_idealMap_bijective C P.ideal))
  have hp := Ideal.mem_map_of_mem f P.natCast_mem_sup
  rw [map_natCast, Ideal.map_sup, Ideal.map_map, hδ.comp_frobenius, ← Ideal.map_map] at hp
  let Q : Prism p C := ⟨P.ideal.map f, hi, TauCeti.IsDerivedComplete.of_isAdicComplete, hp⟩
  obtain ⟨c, h⟩ := P.isBounded_iff.mp hb
  let := (Ideal.quotientMap (P.ideal.map f) f Ideal.le_comap_map).toAlgebra
  have : Module.Flat (B ⧸ P.ideal) (C ⧸ P.ideal.map f) := RingHom.flat_quotientMap f hf P.ideal
  exact ⟨Q, Q.isBounded_iff.mpr ⟨c, flat_power_torsion (C := C ⧸ P.ideal.map f) h⟩, rfl⟩

end

section

variable {B U : Type*} [CommRing B] [CommRing U] [Algebra B U] (p : ℕ) (d : B)
local notation "H" => Ideal.span {(p : U)} ⊔ Ideal.span {algebraMap B U d}
local notation "C" => AdicCompletion H U

/-- Joint completeness for the actual images of p and d in the completed algebra. -/
theorem sourceCompletion_complete :
    IsAdicComplete (Ideal.span {(p : C)} ⊔ Ideal.span {algebraMap B C d}) C := by
  have hfg : (H).FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hc : IsAdicComplete ((H).map (algebraMap U C)) C :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    map_natCast, ← IsScalarTower.algebraMap_apply B U C] at hc
  exact hc

end

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "d" => algebraMap A B (N.d p)
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local instance sourceCompletionPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The local B-flatness hypothesis on an arbitrary source algebra gives
flatness over both B and A on its joint completion. The composite in the
second conclusion is the coefficient map used for comparison. -/
theorem normalizedSourceCompletion_flat {U : Type*} [CommRing U] [Algebra B U]
    (h : ∀ (q : Ideal U) [q.IsPrime], (p.val : B) ∈ q.comap (algebraMap B U) →
      d ∈ q.comap (algebraMap B U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    let H := Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap B U d}
    let C := AdicCompletion H U
    Module.Flat B C ∧ ((algebraMap B C).comp (algebraMap A B)).Flat := by
  intro H C
  have : IsNoetherianRing A := N.noetherian
  let e := (completedBaseEquiv G p).symm
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have hb : (algebraMap A B).Flat := by
    rw [← e.toAlgHom.comp_algebraMap]
    exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp (.of_bijective e.bijective)
  have hf := sourceCompletion_flat p.val d h
  exact ⟨hf, hb.comp (RingHom.flat_algebraMap_iff.mpr hf)⟩

/-- The coefficient δ formula of a marking and flatness over the completed
base give a bounded prism on any jointly complete algebra. The two ideal
formulas are those for the marking and for the division presentation. -/
theorem normalized_boundedPrism_of_flat {C : Type*} [CommRing C] [Algebra B C] [DeltaRing p.val C]
    (hf : Module.Flat B C)
    (hc : IsAdicComplete (Ideal.span {(p.val : C)} ⊔ Ideal.span {algebraMap B C d}) C)
    (hδ : ∀ b : B, delta p.val (algebraMap B C b) = algebraMap B C
      ((completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))) :
    ∃ Q : Prism p.val C, Q.IsBounded ∧ Q.ideal = (J).map (algebraMap B C) ∧
      Q.ideal = Ideal.span {algebraMap B C d} := by
  let := G.completedDeltaRing p (N.bounded p)
  obtain ⟨P, hP, hb⟩ := G.comparison_boundedPrism p (N.bounded p)
  let e := (completedBaseEquiv G p).symm
  let f := (algebraMap B C).comp e.toRingHom
  have hflat : f.Flat := (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp
    (RingHom.flat_algebraMap_iff.mpr hf)
  have hmap : IsDeltaMap p.val f := by
    refine ⟨fun x => ?_⟩
    have hx := hδ (e x)
    rw [show completedBaseEquiv G p (e x) = x from e.symm_apply_apply x] at hx
    exact hx.symm
  have hJ : P.ideal.map f = (J).map (algebraMap B C) := by
    rw [hP, Ideal.map_map, Ideal.map_map]
    exact congrArg (fun g : A →+* C => (G.J p).map g)
      (RingHom.ext fun a => congrArg (algebraMap B C) (e.commutes a))
  have hd : P.ideal.map f = Ideal.span {algebraMap B C d} := by
    rw [hJ, ← N.generates, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  obtain ⟨Q, hQ, he⟩ := boundedPrism_of_flat_deltaMap P hb f hflat hmap (by rwa [hd])
  exact ⟨Q, hQ, he.trans hJ, he.trans hd⟩

/-- For the saturated division algebra it suffices to check flatness at
primes over (p,d). The δ-structures on the quotient and completion here
are the ones in `completedDivision_spec` and `completedDivision_marked`.
Use `(completedBase_delta N p).choose_spec` for the coefficient formula.
The equations may be redundant. -/
theorem completedDivision_flat_boundedPrism [DeltaRing p.val (CompletedBase G p)]
    {V E : Type*} (g : E → MvPolynomial V B)
    (hδ : ∀ b : B, delta p.val b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b))) :
    let P := FreeDeltaAlgebra p.val B (V ⊕ E)
    let K := divisionRelations p.val d g
    let I := deltaSaturation p.val (algebraMap B P d) K
    let U := P ⧸ I
    let H := Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap B U d}
    let C := AdicCompletion H U
    (∀ (q : Ideal U) [q.IsPrime], (p.val : B) ∈ q.comap (algebraMap B U) →
      d ∈ q.comap (algebraMap B U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) →
    letI := DeltaRing.quotient I (delta_mem_deltaSaturation p.val (algebraMap B P d) K)
    letI := DeltaRing.adicCompletion (show (p.val : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    Module.Flat B C ∧ ((algebraMap B C).comp (algebraMap A B)).Flat ∧
      ∃ Q : Prism p.val C, Q.IsBounded ∧ Q.ideal = (J).map (algebraMap B C) ∧
        Q.ideal = Ideal.span {algebraMap B C d} := by
  intro P K I U H C h
  let := DeltaRing.quotient I (delta_mem_deltaSaturation p.val (algebraMap B P d) K)
  let := DeltaRing.adicCompletion (show (p.val : U) ∈ H from
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨hB, hA⟩ := normalizedSourceCompletion_flat N p h
  refine ⟨hB, hA, normalized_boundedPrism_of_flat N p hB
    (sourceCompletion_complete p.val d) ?_⟩
  intro b
  exact ((completedDivision_spec p.val d g).1.map_delta b).symm.trans
    (congrArg (algebraMap B C) (hδ b))

end

end Masullo.ADIV.PrimeComparison
