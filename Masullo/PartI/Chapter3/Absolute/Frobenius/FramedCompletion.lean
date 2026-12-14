module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Universal
public import Mathlib.RingTheory.Regular.RegularSequence
import Masullo.PartI.Chapter3.Absolute.Frobenius.FrobLift
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Iterated
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Regular.Pair

/-! Proposition I.3.5.2.2, p. 101. Completing the framed comparison at a prime.

The framed terms are finite products of the h-completed chart ring. Regularity
of `p` modulo every power of `h` identifies their iterated completion with
completion at `(p,h)`. The actual unit then satisfies `PrimeAction.universal`.
This gives the isomorphism of the two completions by extending `framedEquiv`
and its inverse along the two units. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Masullo.ADII.Affine RingTheory.Sequence
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "red(" A ")" => A ⧸ (hIdeal(A))
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

namespace FramedCompletion

section Chart

/-- The pair `h,p` is weakly regular on the polynomial base. -/
theorem base_regular (p : Nat.Primes) : IsWeaklyRegular S [h, (p.val : S)] := by
  have he : h = Polynomial.X - Polynomial.C (1 : ℤ) := by simp only [h, map_one]
  have hh : Prime h := he ▸ Polynomial.prime_X_sub_C (1 : ℤ)
  have hn : ¬ h ∣ (p.val : S) := by
    rw [he, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_natCast]
    exact Int.natCast_ne_zero.mpr p.property.ne_zero
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff]
  refine ⟨IsSMulRegular.of_ne_zero hh.ne_zero, fun x y e => ?_⟩
  obtain ⟨z, hz⟩ := (hh.dvd_or_dvd (show h ∣ (p.val : S) * x from ⟨y, e.symm⟩)).resolve_left hn
  exact ⟨z, Submodule.mem_top, hz.symm⟩

/-- For a flat algebra already complete for `h`, the completed module is
`p`-torsion-free and the pair `h,p` is weakly regular over the completed base. -/
theorem regular_over_completed_base (p : Nat.Primes) (B : Type) [CommRing B]
    [Algebra S B] [Module.Flat S B] (hc : Function.Bijective (AdicCompletion.of Ih B)) :
    IsSMulRegular (AdicCompletion Ih B) (p.val : Sh) ∧
    IsWeaklyRegular (AdicCompletion Ih B) [algebraMap S Sh h, (p.val : Sh)] := by
  let e := LinearEquiv.ofBijective (AdicCompletion.of Ih B) hc
  have hp : IsSMulRegular B (p.val : S) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero
      (Nat.cast_ne_zero.mpr p.property.ne_zero))
  have hr : IsWeaklyRegular B [h, (p.val : S)] :=
    (isWeaklyRegular_map_algebraMap_iff B B _).mp (base_regular p).of_flat
  constructor
  · simpa only [map_natCast] using (isSMulRegular_algebraMap_iff Sh).mpr
      ((e.isSMulRegular_congr _).mp hp)
  · simpa only [List.map_cons, List.map_nil, map_natCast] using
      (isWeaklyRegular_map_algebraMap_iff Sh (AdicCompletion Ih B) _).mpr
        ((e.isWeaklyRegular_congr _).mp hr)

/-- Each exterior degree is a finite product of the h-completed chart ring.
Flatness of that ring and completeness of the framed terms give regularity
even in degrees with no exterior symbols. -/
theorem framed_terms_regular (p : Nat.Primes) {d k : ℕ} {R : Type} [CommRing R]
    [Algebra S R] (P : FramedPresentation d k R) (n : ℕ) :
    IsSMulRegular (((Hh).obj P.L).X n) (p.val : Sh) ∧
    IsWeaklyRegular (((Hh).obj P.L).X n) [algebraMap S Sh h, (p.val : Sh)] := by
  classical
  have : Algebra.Smooth S R := P.presentation.smooth
  have : IsNoetherianRing R := FrobLift.noetherian P.toEtaleFrame
  have : Module.Flat S hat(R) := Module.Flat.trans S R _
  have : Module.Flat S ((Fin n ↪o Fin d) → hat(R)) :=
    Module.Flat.trans S hat(R) _
  exact regular_over_completed_base p ((Fin n ↪o Fin d) → hat(R)) (P.etale_terms_complete n)

end Chart

section Principal

variable {B : Type} [CommRing B] {M : Type} [AddCommGroup M] [Module B M] {t a : B}

/-- Completing an already t-complete module at `a` gives a module complete
for the sum of the two principal ideals. -/
theorem complete_sup (hr : IsWeaklyRegular M [t, a]) (hc : IsAdicComplete (Ideal.span {t}) M) :
    IsAdicComplete (Ideal.span {a} ⊔ Ideal.span {t}) (AdicCompletion (Ideal.span {a}) M) := by
  let e := (AdicCompletion.congr (Ideal.span {a})
    (AdicCompletion.ofLinearEquiv (Ideal.span {t}) M)).restrictScalars B
  have ha (n : ℕ) : IsSMulRegular (M ⧸ (Ideal.span {t} ^ n • ⊤ : Submodule B M)) a := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simpa only [pow_one] using hr.isSMulRegular_quotSMulTop_pow n 1
  let u := e.trans (AdicCompletion.iteratedEquivSup M ha)
  have : IsAdicComplete (Ideal.span {a} ⊔ Ideal.span {t})
      (AdicCompletion (Ideal.span {a} ⊔ Ideal.span {t}) M) :=
    AdicCompletion.isAdicComplete ((Submodule.fg_span_singleton _).sup
      (Submodule.fg_span_singleton _))
  exact IsAdicComplete.of_linearEquiv u.symm

/-- The first projection detects divisibility by the generator in a
principal completion, including when the completion map has a kernel. -/
theorem eval_one_eq_zero (y : AdicCompletion (Ideal.span {a}) M) :
    AdicCompletion.eval (Ideal.span {a}) M 1 y = 0 ↔
      ∃ z : AdicCompletion (Ideal.span {a}) M, y = a • z := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
    (Submodule.fg_span_singleton _), pow_one, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨z, _, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, Submodule.mem_top, hz.symm⟩⟩

/-- The second scalar remains regular modulo the first on its own completion.
Reduce the relation modulo `a`, divide its right coefficient by `a`, then
cancel `a` on the completion. -/
theorem completed_pair_regular (hr : IsWeaklyRegular M [t, a]) (ha : IsSMulRegular M a) :
    PrimeAction.PairRegular t a (ModuleCat.of B (AdicCompletion (Ideal.span {a}) M)) := by
  refine ⟨hr.isSMulRegular_adicCompletion, fun x y he => ?_⟩
  let π := AdicCompletion.eval (Ideal.span {a}) M 1
  have hy : π y = 0 := by
    apply (hr.isSMulRegular_quotient_pow_smul_top 1).right_eq_zero_of_smul
    rw [← map_smul, ← he]
    exact (eval_one_eq_zero _).mpr ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := (eval_one_eq_zero _).mp hy
  exact ⟨z, ha.adicCompletion (he.trans ((congrArg (t • ·) hz).trans (smul_comm t a z)))⟩

/-- The actual principal completion unit compares regular terms modulo `(t,a)`.
For reflection, lift the coefficient of `t` through the first projection. -/
theorem unit_comparison (hr : IsWeaklyRegular M [t, a]) (ha : IsSMulRegular M a) :
    PrimeAction.PairComparison t a (ModuleCat.ofHom (AdicCompletion.of (Ideal.span {a}) M)) := by
  let I := Ideal.span {a}
  let π := AdicCompletion.eval I M 1
  have lift (y : AdicCompletion I M) : ∃ x : M, π y = π (AdicCompletion.of I M x) := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (π y)
    exact ⟨x, hx.symm⟩
  refine ⟨?_, completed_pair_regular hr ha, ?_, ?_⟩
  · rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
      TauCeti.isSMulRegular_quotSMulTop_iff] at hr
    refine ⟨hr.1, fun x y he => ?_⟩
    obtain ⟨z, _, hz⟩ := hr.2 x y he.symm
    exact ⟨z, hz.symm⟩
  · intro y
    obtain ⟨x, hx⟩ := lift y
    obtain ⟨z, hz⟩ := (eval_one_eq_zero (y - AdicCompletion.of I M x)).mp
      ((map_sub π _ _).trans (sub_eq_zero.mpr hx))
    exact ⟨x, 0, z, by rw [smul_zero, zero_add]; exact hz⟩
  · intro x b c he
    obtain ⟨u, hu⟩ := lift b
    have hv : π (AdicCompletion.of I M (x - t • u)) = 0 := by
      have hx : AdicCompletion.of I M x = t • b + a • c := he
      have hz : π (a • c) = 0 := (eval_one_eq_zero _).mpr ⟨c, rfl⟩
      rw [map_sub, map_smul, hx, map_sub, map_add, hz, add_zero, map_smul, map_smul, hu, sub_self]
    have hm : x - t • u ∈ I ^ 1 • (⊤ : Submodule B M) :=
      (Submodule.Quotient.mk_eq_zero _).mp hv
    rw [pow_one, Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨v, _, hv⟩ := hm
    exact ⟨u, v, sub_eq_iff_eq_add'.mp hv.symm⟩

end Principal

section Cochains

/-- A nonnegative cochain complex of adically complete modules is derived
complete. Use closure of derived complete modules under cohomology after
extending the complex by zero in negative degrees. -/
theorem derived_of_terms {B : Type} [CommRing B] (I : Ideal B)
    (C : CochainComplex (ModuleCat.{0} B) ℕ) (hc : ∀ n, IsAdicComplete I (C.X n)) :
    IsDerivedComplete I (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) := by
  let K := C.extend ComplexShape.embeddingUpNat
  have hK (j : ℤ) : IsDerivedCompleteModule I (K.X j) := by
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      have hX : IsDerivedCompleteModule I (C.X n) :=
        (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective B I (C.X n)).1
          (hc n)
      exact hX.of_iso (C.extendXIso ComplexShape.embeddingUpNat hn).symm
    · have : Subsingleton (K.X j) := ModuleCat.isZero_iff_subsingleton.mp
        (C.isZero_extend_X ComplexShape.embeddingUpNat j (fun i hi => hj ⟨i, hi⟩))
      exact IsDerivedCompleteModule.of_subsingleton _
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology K hK i).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) i).symm.app K)

/-- For a complex of h-complete terms with `p` regular both before and after
reduction by the regular element `h`, the termwise p-completion unit presents
derived p-completion. Its target is also derived complete for `(p,h)`. -/
theorem completion_unit (p : Nat.Primes) (C : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hc : ∀ n, IsAdicComplete (Ideal.span {algebraMap S Sh h}) (C.X n))
    (hr : ∀ n, IsSMulRegular (C.X n) (p.val : Sh) ∧
      IsWeaklyRegular (C.X n) [algebraMap S Sh h, (p.val : Sh)]) :
    let I : Ideal Sh := Ideal.span {(p.val : Sh)}
    let J : Ideal Sh := Ideal.span {algebraMap S Sh h}
    let Cp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj C
    let u := (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app C)
    IsDerivedComplete (I ⊔ J) ((Qh).obj Cp) ∧
      ∀ K : DerivedCategory (ModuleCat.{0} Sh), IsDerivedComplete I K →
        Function.Bijective (fun g : (Qh).obj Cp ⟶ K => u ≫ g) := by
  intro I J Cp u
  have hCp := derived_of_terms (I ⊔ J) Cp (fun n => complete_sup (hr n).2 (hc n))
  have hj : J ≤ I ⊔ J := le_sup_right
  exact ⟨hCp, PrimeAction.universal (algebraMap S Sh h) (p.val : Sh)
    (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app C)
    (fun n => unit_comparison (hr n).2 (hr n).1) (derived_of_terms J C hc)
    (fun r h => hCp r (hj h))⟩

end Cochains

/-- A comparison before completion lifts uniquely to an isomorphism between
any two completions satisfying the universal property for the same objects. -/
theorem existsUnique_iso {D : Type*} [Category* D] (complete : D → Prop)
    {L C Lp Cp : D} (e : L ≅ C) (uL : L ⟶ Lp) (uC : C ⟶ Cp)
    (hL : complete Lp ∧ ∀ K : D, complete K →
      Function.Bijective (fun g : Lp ⟶ K => uL ≫ g))
    (hC : complete Cp ∧ ∀ K : D, complete K →
      Function.Bijective (fun g : Cp ⟶ K => uC ≫ g)) :
    ∃! eP : Lp ≅ Cp, uL ≫ eP.hom = e.hom ≫ uC := by
  obtain ⟨f, hf⟩ := (hL.2 Cp hC.1).2 (e.hom ≫ uC)
  obtain ⟨g, hg⟩ := (hC.2 Lp hL.1).2 (e.inv ≫ uL)
  change uL ≫ f = e.hom ≫ uC at hf
  change uC ≫ g = e.inv ≫ uL at hg
  have hfg : f ≫ g = 𝟙 Lp := by
    apply (hL.2 Lp hL.1).1
    change uL ≫ f ≫ g = uL ≫ 𝟙 Lp
    rw [← Category.assoc, hf, Category.assoc, hg, e.hom_inv_id_assoc, Category.comp_id]
  have hgf : g ≫ f = 𝟙 Cp := by
    apply (hC.2 Cp hC.1).1
    change uC ≫ g ≫ f = uC ≫ 𝟙 Cp
    rw [← Category.assoc, hg, Category.assoc, hf, e.inv_hom_id_assoc, Category.comp_id]
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun _ he => Iso.ext ((hL.2 Cp hC.1).1 (he.trans hf.symm))⟩

end FramedCompletion

/-- Paper: Proposition I.3.5.2.2, p. 101. The actual termwise p-completion unit
of the framed Aomoto–Jackson complex exhibits derived p-completion. -/
theorem framed_derivedCompletion (p : Nat.Primes) {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : FramedPresentation d k R) :
    let I : Ideal Sh := Ideal.span {((p : ℕ) : Sh)}
    let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
    let uL : (Qh).obj ((Hh).obj P.L) ⟶ (Qh).obj Lp :=
      (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L))
    IsDerivedComplete I ((Qh).obj Lp) ∧
      ∀ K : DerivedCategory (ModuleCat.{0} Sh), IsDerivedComplete I K →
        Function.Bijective (fun g : (Qh).obj Lp ⟶ K => uL ≫ g) := by
  intro I Lp uL
  have hc (n : ℕ) : IsAdicComplete (Ideal.span {algebraMap S Sh h}) (((Hh).obj P.L).X n) := by
    change IsAdicComplete (Ideal.span {algebraMap S Sh h}) (AdicCompletion Ih (P.L.X n))
    rw [IsAdicComplete.span_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  obtain ⟨hd, hu⟩ := FramedCompletion.completion_unit p ((Hh).obj P.L) hc
    (FramedCompletion.framed_terms_regular p P)
  have hi : I ≤ I ⊔ Ideal.span {algebraMap S Sh h} := le_sup_left
  exact ⟨fun r hr => hd r (hi hr), hu⟩

/-- Paper: Proposition I.3.5.2.2, p. 101. The comparison of Theorem I.3.2.4.1
extends uniquely to the p-completed framed and common complexes, with the
specified completion maps on both sides. -/
theorem existsUnique_framedEquiv_completed (p : Nat.Primes) :
    ∀ {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
      (P : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj),
      let Lp := ((modulePrimeCompletion p).mapHomologicalComplex (.up ℕ)).obj ((Hh).obj P.L)
      let Cp := normalize (completedCommon p A)
      let uL : (Qh).obj ((Hh).obj P.L) ⟶ (Qh).obj Lp :=
        (Qh).map (((modulePrimeCompletionUnit p).mapHomologicalComplex (.up ℕ)).app ((Hh).obj P.L))
      let uC : (Qh).obj (cochains.obj A) ⟶ (Qh).obj Cp :=
        (Qh).map (normalizeMap (toCompletedCommon p A))
      ∃! eP : (Qh).obj Lp ≅ (Qh).obj Cp,
        uL ≫ eP.hom = (framedEquiv P A φ).hom ≫ uC := by
  intro d k R _ _ P A φ Lp Cp uL uC
  exact FramedCompletion.existsUnique_iso (IsDerivedComplete (Ideal.span {(p.val : Sh)}))
    (framedEquiv P A φ) uL uC (framed_derivedCompletion p P) (completedCommon_derivedCompletion p A)

end Masullo.ADII.Scholze
