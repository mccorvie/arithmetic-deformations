module

public import Masullo.PartI.Chapter3.PrimeComparison.PrimeEnvelope
import Masullo.PartI.Chapter3.Absolute.Frobenius.Comparison
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Masullo.PartI.Chapter1.TaylorModel.Reduction
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! A linear detector on the integral point. The residue vector of one is
part of a basis. Its coordinate on the resulting completed free module
is a retraction onto the completed base. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open scoped Pointwise
open CategoryTheory

section Lifting

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {I : Ideal R}

private theorem injective_lift {F : Type} [AddCommGroup F] [Module R F]
    (a t : R) (hI : I = Ideal.span {a,t}) [IsAdicComplete I F] [IsAdicComplete I M]
    (hr : PairRegular t a (ModuleCat.of R M)) (f : F →ₗ[R] M) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 → x ∈ I • (⊤ : Submodule R F)) : Function.Injective f := by
  let K := LinearMap.ker f
  have hK : I • (⊤ : Submodule R K) = ⊤ := by
    apply top_unique
    intro x _
    have hx := hk x.val x.property
    rw [hI, Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
      Submodule.ideal_span_singleton_smul] at hx
    obtain ⟨_, ⟨b, _, rfl⟩, _, ⟨c, _, rfl⟩, he⟩ := Submodule.mem_sup.mp hx
    change a • b + t • c = x.val at he
    have hz : a • f b + t • f c = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, he]
      exact x.property
    have hb : a • f b = t • -f c := by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hz
    obtain ⟨z, hzb⟩ := hr.cancel _ _ hb
    obtain ⟨w, hw⟩ := hf z
    have hb' : f b = t • f w := by rw [hw]; exact hzb
    have hc : f c + a • f w = 0 := hr.regular (by
      change t • (f c + a • f w) = t • (0 : M)
      rw [smul_add, smul_zero, smul_comm t a, ← hb', add_comm, hz])
    let u : K := ⟨b - t • w, by rw [LinearMap.mem_ker, map_sub, map_smul, hb', sub_self]⟩
    let v : K := ⟨c + a • w, by rw [LinearMap.mem_ker, map_add, map_smul, hc]⟩
    have hx' : a • u + t • v = x := by
      apply Subtype.ext
      change a • (b - t • w) + t • (c + a • w) = x.val
      rw [smul_sub, smul_add, smul_comm t a, ← he]
      abel
    rw [← hx', hI]
    exact Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert _ _)) Submodule.mem_top)
      (Submodule.smul_mem_smul
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) Submodule.mem_top)
  have hfg : I.FG := hI.symm ▸ Submodule.fg_span (Set.toFinite _)
  have hc : TauCeti.IsDerivedComplete I K :=
    TauCeti.IsDerivedComplete.ker .of_isAdicComplete .of_isAdicComplete f
  have hzero := hc.subsingleton_of_smul_top_eq_top hfg hK
  exact (injective_iff_map_eq_zero f).mpr fun x hx =>
    congrArg Subtype.val (hzero.elim (⟨x, hx⟩ : K) 0)

private theorem completed_bijective {F : Type} [AddCommGroup F] [Module R F]
    (a t : R) (hI : I = Ideal.span {a,t}) [IsAdicComplete I M]
    (hr : PairRegular t a (ModuleCat.of R M)) (g : F →ₗ[R] M)
    (hs : Function.Surjective ((I • (⊤ : Submodule R M)).mkQ.comp g))
    (hk : ∀ x, g x ∈ I • (⊤ : Submodule R M) → x ∈ I • (⊤ : Submodule R F)) :
    ∃ f : AdicCompletion I F →ₗ[R] M, Function.Bijective f ∧ ∀ x, f (AdicCompletion.of I F x) = g x := by
  let f := (AdicCompletion.ofLinearEquiv I M).symm.toLinearMap.comp
    ((AdicCompletion.map I g).restrictScalars R)
  have he (x : F) : f (AdicCompletion.of I F x) = g x := by
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of,
      LinearEquiv.coe_toLinearMap,
      ← AdicCompletion.ofLinearEquiv_apply, LinearEquiv.symm_apply_apply]
  have hfg : I.FG := hI.symm ▸ Submodule.fg_span (Set.toFinite _)
  have : IsAdicComplete I (AdicCompletion I F) := AdicCompletion.isAdicComplete hfg
  have hsur : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨AdicCompletion.of I F x, (congrArg (I • (⊤ : Submodule R M)).mkQ (he x)).trans hx⟩
  refine ⟨f, ⟨injective_lift a t hI hr f hsur ?_, hsur⟩, he⟩
  intro x hx
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I F 1 x)
  have hdiff : AdicCompletion.of I F y - x ∈ I • (⊤ : Submodule R (AdicCompletion I F)) := by
    have hn := AdicCompletion.pow_smul_top_eq_ker_eval (M := F) (n := 1) hfg
    conv_lhs at hn => rw [pow_one]
    rw [hn, LinearMap.mem_ker,
      map_sub, AdicCompletion.eval_of, sub_eq_zero]
    exact hy
  have hmem {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (l : A →ₗ[R] B) {z : A} (hz : z ∈ I • (⊤ : Submodule R A)) :
      l z ∈ I • (⊤ : Submodule R B) := by
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr x _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hf := hmem f hdiff
  rw [map_sub, he, hx, sub_zero] at hf
  have hv := Submodule.sub_mem _ (hmem (AdicCompletion.of I F) (hk _ hf)) hdiff
  rwa [sub_sub_cancel] at hv

private theorem lift_basis {ι : Type}
    (b : Module.Basis ι (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) (v : ι → M)
    (hv : ∀ i, (I • (⊤ : Submodule R M)).mkQ (v i) = b i) :
    let g := Finsupp.linearCombination R v
    Function.Surjective ((I • (⊤ : Submodule R M)).mkQ.comp g) ∧
    ∀ x, g x ∈ I • (⊤ : Submodule R M) → x ∈ I • (⊤ : Submodule R (ι →₀ R)) := by
  intro g
  let q := (I • (⊤ : Submodule R M)).mkQ
  let π := Ideal.Quotient.mk I
  have hb (x : ι →₀ R) :
      b.repr (q (g x)) = Finsupp.mapRange π (map_zero _) x := by
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, Finsupp.mapRange_zero]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      ext i
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply, map_add]
    | single i r =>
      rw [Finsupp.linearCombination_single, map_smul, hv]
      change b.repr (π r • b i) = _
      rw [map_smul, Module.Basis.repr_self, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul,
        mul_one]
  constructor
  · intro z
    obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective π (map_zero _) Ideal.Quotient.mk_surjective (b.repr z)
    exact ⟨x, b.repr.injective ((hb x).trans hx)⟩
  · intro x hx
    have hz : q (g x) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hx
    have he := hb x
    rw [hz, map_zero] at he
    rw [← x.sum_single]
    apply Submodule.sum_mem
    intro i _
    have hm : x i ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (DFunLike.congr_fun he.symm i)
    have hs := Submodule.smul_mem_smul hm
      (Submodule.mem_top : Finsupp.single i (1 : R) ∈ (⊤ : Submodule R (ι →₀ R)))
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at hs

/-- A nonzero residue vector in a complete module with a regular pair
can be sent to one in the completed base. Lift a residue basis containing
that vector and take its coordinate in the completed free module. -/
private theorem detector (a t : R) (hI : I = Ideal.span {a,t}) [I.IsMaximal]
    [IsAdicComplete I M] (hr : PairRegular t a (ModuleCat.of R M)) (m : M)
    (hm : m ∉ I • (⊤ : Submodule R M)) :
    ∃ L : M →ₗ[R] AdicCompletion I R, L m = 1 := by
  classical
  let := Ideal.Quotient.field I
  let q := (I • (⊤ : Submodule R M)).mkQ
  have hq : q m ≠ 0 := fun he => hm ((Submodule.Quotient.mk_eq_zero _).mp he)
  have hi : LinearIndepOn (R ⧸ I) id {q m} := .singleton hq
  let ι := ↥(hi.extend (Set.subset_univ _))
  let i : ι := ⟨q m, hi.subset_extend _ (Set.mem_singleton _)⟩
  let b := Module.Basis.extend hi
  choose w hw using fun j : ι => Submodule.Quotient.mk_surjective _ (b j)
  let v : ι → M := Function.update w i m
  have hv (j : ι) : q (v j) = b j := by
    by_cases he : j = i
    · subst j
      rw [show v i = m from Function.update_self ..]
      exact (Module.Basis.extend_apply_self hi i).symm
    · rw [show v j = w j from Function.update_of_ne he ..]
      exact hw j
  obtain ⟨hs, hk⟩ := lift_basis b v hv
  obtain ⟨f, hf, he⟩ := completed_bijective a t hI hr _ hs hk
  let e := LinearEquiv.ofBijective f hf
  let k : (ι →₀ R) →ₗ[R] R := Finsupp.lapply i
  let u := Finsupp.single i (1 : R)
  have hu : e (AdicCompletion.of I _ u) = m := by
    rw [LinearEquiv.ofBijective_apply, he, Finsupp.linearCombination_single, one_smul]
    exact Function.update_self ..
  refine ⟨((AdicCompletion.map I k).restrictScalars R).comp e.symm.toLinearMap, ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, (e.symm_apply_eq.mpr hu.symm),
    LinearMap.restrictScalars_apply, AdicCompletion.map_of,
    show k u = 1 from Finsupp.single_eq_same]
  exact map_one (algebraMap R (AdicCompletion I R))

end Lifting

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "sH" => algebraMap S Sh h

variable (p : Nat.Primes)

private theorem point_maximal : (Ideal.span {(p.val : Sh), sH}).IsMaximal := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let e := (Int.castRingHom (ZMod p.val)).comp completedBaseAug
  obtain ⟨hs, hk⟩ := Descent.specialFibre_quotient
  have he : Function.Surjective e := (ZMod.intCast_surjective (n := p.val)).comp hs
  have eq : Ideal.span {(p.val : Sh), sH} = RingHom.ker e := by
    rw [Ideal.span_insert, ← hk]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
    · intro x hx
      have hz : (completedBaseAug x : ZMod p.val) = 0 := hx
      obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      obtain ⟨y, rfl⟩ := hs u
      refine Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ y),
        x - p.val * y, ?_, add_sub_cancel _ _⟩
      rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hu, sub_self]
  exact eq.symm ▸ RingHom.ker_isMaximal_of_surjective e he

private theorem base_q_ne :
    let I := Ideal.span {(p.val : Sh), sH}
    let q := algebraMap Sh (AdicCompletion I Sh) (algebraMap S Sh Polynomial.X)
    q ^ p.val ≠ q := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let T := TrivSqZeroExt (ZMod p.val) (ZMod p.val)
  let ε : T := TrivSqZeroExt.inr 1
  have hε : ε ≠ 0 := fun he => one_ne_zero (α := ZMod p.val) (congrArg TrivSqZeroExt.snd he)
  have hε₂ : ε ^ 2 = 0 := by
    rw [pow_two]
    exact TrivSqZeroExt.inr_mul_inr _ _ _
  have hp : (p.val : T) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p.val) T), ZMod.natCast_self, map_zero]
  let g := Polynomial.eval₂RingHom (Int.castRingHom T) (ε + 1)
  have hg : g Polynomial.X = ε + 1 := Polynomial.eval₂_X _ _
  have hh : g h = ε := by
    change g (Polynomial.X - 1) = _
    rw [map_sub, hg, map_one, add_sub_cancel_right]
  have hle : Ideal.span {h} ^ 2 ≤ RingHom.ker g := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, hh, hε₂]
  obtain ⟨f, hf⟩ := extend_quotient _ g hle
  obtain ⟨n, hn⟩ := kills_power p (sH) f ⟨1, (pow_one _).trans hp⟩
    ⟨2, (congrArg (· ^ 2) ((hf h).trans hh)).trans hε₂⟩
  obtain ⟨k, hk⟩ := extend_quotient _ f hn
  intro I q he
  have : CharP T p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr hp
  have hq : k q = ε + 1 := (hk _).trans ((hf _).trans hg)
  have he' := congrArg k he
  rw [map_pow, hq, add_pow_char, pow_eq_zero_of_le p.property.two_le hε₂, one_pow] at he'
  exact hε (add_right_cancel he'.symm)

/-- Detect the distinct powers by a linear retraction onto the completed
base. After retraction one may pass to the dual numbers in characteristic p. -/
public theorem detect_q (B : CommAlgCat.{0} Sh) (ht : Function.Injective (parameter B * ·))
    (hc : ∀ x y : B, (p.val : B) * x = parameter B * y → parameter B ∣ x)
    (hne : ∀ x y : B, (p.val : B) * x ≠ 1 - parameter B * y) :
    let q := algebraMap Sh (primeCompletion p B) (algebraMap S Sh Polynomial.X)
    q ^ p.val ≠ q := by
  let I := Ideal.span {(p.val : Sh), sH}
  let C := AdicCompletion (primeIdeal p B) B
  have : I.IsMaximal := point_maximal p
  have : IsAdicComplete I C := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I C).mp
    have he : Ideal.map (algebraMap Sh B) I = primeIdeal p B := by
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
      rfl
    rw [he]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span (Set.toFinite _))
  have hcomp := coefficient_comparison p B ht hc
  have hne' : (1 : C) ∉ I • (⊤ : Submodule Sh C) := by
    intro hm
    dsimp only [I] at hm
    rw [Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
      Submodule.ideal_span_singleton_smul] at hm
    obtain ⟨_, ⟨b, _, rfl⟩, _, ⟨c, _, rfl⟩, he⟩ := Submodule.mem_sup.mp hm
    change (p.val : Sh) • b + (sH) • c = (1 : C) at he
    have he' : algebraMap B C 1 = (sH) • c + (p.val : Sh) • b := by rw [map_one, ← he, add_comm]
    obtain ⟨u, v, huv⟩ := hcomp.reflect 1 c b he'
    change (1 : B) = (sH) • (u : B) + (p.val : Sh) • (v : B) at huv
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast] at huv
    exact hne v u (eq_sub_of_add_eq (by rw [add_comm]; exact huv.symm))
  obtain ⟨L, hL⟩ := detector (p.val : Sh) (sH) (I := I) rfl hcomp.target (1 : C) hne'
  have hbase (s : Sh) : L (algebraMap Sh C s) = algebraMap Sh (AdicCompletion I Sh) s := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hL]
  intro q he
  have he' : (algebraMap Sh C (algebraMap S Sh Polynomial.X)) ^ p.val =
      algebraMap Sh C (algebraMap S Sh Polynomial.X) := he
  rw [← map_pow] at he'
  have hq := congrArg L he'
  rw [hbase, hbase, map_pow] at hq
  exact base_q_ne p hq

end Masullo.ADII.Scholze.PrimeAction
