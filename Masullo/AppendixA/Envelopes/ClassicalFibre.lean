module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.DeRham
import Masullo.AppendixA.Envelopes.ClassicalFibre_Imports

/-! Complete, Appendix A.

ADI v1, (3.3.15). The output at level N uses a representative at N+1. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory Crystalline CochainComplex
open scoped Classical TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace ClassicalFibre
variable (E : DividedPowerRing.{0})
local notation:max "Ω" r:arg => dividedPowerDifferentialForms (A := ℤ) E.dividedPowers r
local notation "F" => pdSystem E.dividedPowers
local notation:max "M" r:arg => System.moduleLimit (pdSystem E.dividedPowers) (Ω r)

section ClassicalFibreHelpers
open scoped Pointwise
local notation "Ω¹" => dividedPowerDifferentials (A := ℤ) E.dividedPowers
local notation "dd" => dividedPowerDifferential (A := ℤ) E.dividedPowers
local notation "Z[X]" => MvPolynomial (Fin 1) ℤ

private theorem cf_dd_mul (a b : E) : dd (a * b) = a • dd b + b • dd a := by
  unfold dividedPowerDifferential
  rw [Derivation.leibniz, map_add, map_smul, map_smul]

private theorem cf_dd_one : dd (1 : E) = 0 := by
  unfold dividedPowerDifferential
  rw [Derivation.map_one_eq_zero, map_zero]

private theorem cf_dd_natCast (m : ℕ) : dd (m : E) = 0 := by
  unfold dividedPowerDifferential
  rw [Derivation.map_natCast, map_zero]

private theorem cf_smul_mem {N : Type*} [AddCommGroup N] [Module E N] {I J K : Ideal E} {a : E} {ω : N}
    (ha : a ∈ I) (hω : ω ∈ J • (⊤ : Submodule E N)) (h : I * J ≤ K) :
    a • ω ∈ K • (⊤ : Submodule E N) := by
  refine Submodule.smul_mono_left h ?_
  rw [Submodule.mul_smul]
  exact Submodule.smul_mem_smul ha hω

private theorem cf_dd_word (l : List (ℕ × E)) (hl : ∀ p ∈ l, p.2 ∈ E.ideal) :
    dd ((l.map fun p ↦ E.dividedPowers.dpow p.1 p.2).prod) ∈
      E.dividedPowers.pdFiltration ((l.map Prod.fst).sum - 1) • (⊤ : Submodule E Ω¹) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, cf_dd_one]
    exact zero_mem _
  | cons p l ih =>
    obtain ⟨e, x⟩ := p
    have hx : x ∈ E.ideal := hl _ List.mem_cons_self
    have ih := ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    have hw := E.dividedPowers.list_prod_dpow_mem_pdFiltration l
      (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) le_rfl
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [cf_dd_mul]
    refine add_mem (cf_smul_mem E (E.dividedPowers.dpow_mem_pdFiltration hx) ih ?_) ?_
    · refine (E.dividedPowers.pdFiltration_mul_le _ _).trans
        (E.dividedPowers.pdFiltration_antitone ?_)
      omega
    · rcases e with _ | k
      · rw [E.dividedPowers.dpow_zero hx, cf_dd_one, smul_zero]
        exact zero_mem _
      · have h := dividedPowerDifferential_dpow (A := ℤ) E.dividedPowers ⟨x, hx⟩ k
        simp only at h
        rw [h, smul_smul]
        refine Submodule.smul_mem_smul ?_ Submodule.mem_top
        refine E.dividedPowers.pdFiltration_antitone ?_
          (E.dividedPowers.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul hw
            (E.dividedPowers.dpow_mem_pdFiltration hx)))
        omega

private theorem cf_dd_mem (n : ℕ) {h : E} (hh : h ∈ E.dividedPowers.pdFiltration (n+1)) :
    dd h ∈ E.dividedPowers.pdFiltration n • (⊤ : Submodule E Ω¹) := by
  have hle := E.dividedPowers.pdFiltration_antitone (Nat.le_succ n)
  rw [DividedPowers.pdFiltration_def] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hn, rfl⟩ := hx
    exact Submodule.smul_mono_left (E.dividedPowers.pdFiltration_antitone (by omega))
      (cf_dd_word E l hl)
  | zero =>
    have h0 := cf_dd_natCast E 0
    rw [Nat.cast_zero] at h0
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    unfold dividedPowerDifferential at hx hy ⊢
    rw [map_add, map_add]
    exact add_mem hx hy
  | smul a x hxs hx =>
    rw [smul_eq_mul, cf_dd_mul]
    refine add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem_smul (hle ?_) Submodule.mem_top)
    rw [DividedPowers.pdFiltration_def]
    exact hxs


private theorem cf_level (n : ℕ) :
    (F).level n = ((n.factorial : ℕ) : E) • E.dividedPowers.pdFiltration n := rfl

private theorem cf_dd_level (n : ℕ) {g : E} (hg : g ∈ (F).level (n+1)) :
    dd g ∈ (F).level n • (⊤ : Submodule E Ω¹) := by
  rw [cf_level] at hg
  obtain ⟨h, hh, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hg
  rw [smul_eq_mul, cf_dd_mul, cf_dd_natCast, smul_zero, add_zero]
  refine Submodule.smul_induction_on (p := fun ω ↦ (((n+1).factorial : ℕ) : E) • ω ∈ _)
    (cf_dd_mem E n hh) ?_ ?_
  · intro a ha m _
    rw [smul_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [cf_level]
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨((n+1 : ℕ) : E) * a, Ideal.mul_mem_left _ _ ha, ?_⟩
    rw [Nat.factorial_succ, Nat.cast_mul, smul_eq_mul, ← mul_assoc, mul_comm ((n.factorial : ℕ) : E)]
  · intro x y hx hy
    rw [smul_add]
    exact add_mem hx hy

private def cfD (r : ℕ) (y : Ω r) : Ω (r+1) :=
  (RestrictScalars.addEquiv ℤ E (Ω (r+1)))
    ((dividedPowerDeRhamComplex (A := ℤ) E.dividedPowers).differential r
      ((RestrictScalars.addEquiv ℤ E (Ω r)).symm y))

private theorem cfD_add (r : ℕ) (y y' : Ω r) : cfD E r (y + y') = cfD E r y + cfD E r y' := by
  simp only [cfD, map_add]

private theorem cfD_sub (r : ℕ) (y y' : Ω r) : cfD E r (y - y') = cfD E r y - cfD E r y' := by
  simp only [cfD, map_sub]

private theorem cfD_zero (r : ℕ) : cfD E r 0 = 0 := by
  simp only [cfD, map_zero]

private theorem cfD_cfD (r : ℕ) (y : Ω r) : cfD E (r+1) (cfD E r y) = 0 := by
  have h := LinearMap.congr_fun
    (dividedPowerDeRhamComplex_differential_squared (A := ℤ) E.dividedPowers r)
    ((RestrictScalars.addEquiv ℤ E (Ω r)).symm y)
  simp only [cfD, AddEquiv.symm_apply_apply]
  rw [LinearMap.comp_apply] at h
  rw [h, LinearMap.zero_apply, map_zero]

private theorem cfD_gen (r : ℕ) (a : E) (c : Fin r → E) :
    cfD E r (a • exteriorPower.ιMulti E r (fun j ↦ dd (c j))) =
      exteriorPower.ιMulti E (r+1) (Fin.cons (dd a) (fun j ↦ dd (c j))) := by
  have h := dividedPowerDeRhamComplex_differential_generator (A := ℤ) E.dividedPowers r
    (Fin.cons a c)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  have hf : (fun j ↦ dd ((Fin.cons a c : Fin (r+1) → E) j)) =
      Fin.cons (dd a) (fun j ↦ dd (c j)) := by
    funext j
    refine Fin.cases rfl (fun i ↦ rfl) j
  rw [hf] at h
  exact h

private theorem cfD_level (r n : ℕ) {y : Ω r}
    (hy : y ∈ (F).level (n+1) • (⊤ : Submodule E (Ω r))) :
    cfD E r y ∈ (F).level n • (⊤ : Submodule E (Ω (r+1))) := by
  have key : ∀ m : Ω r, ∀ a ∈ (F).level (n+1),
      cfD E r (a • m) ∈ (F).level n • (⊤ : Submodule E (Ω (r+1))) := by
    intro m
    have hm : m ∈ Submodule.span E (Set.range fun c : Fin r → E ↦
        exteriorPower.ιMulti E r fun i ↦ dd (c i)) := by
      rw [span_range_ιMulti_eq_top _ (dividedPowerDifferentials_span (A := ℤ) E.dividedPowers) r]
      trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      intro a ha
      rw [cfD_gen]
      let φ := (exteriorPower.ιMulti E (r+1)).toMultilinearMap.toLinearMap
        (Fin.cons 0 fun j ↦ dd (c j)) 0
      have hφ : ∀ ω, φ ω = exteriorPower.ιMulti E (r+1) (Fin.cons ω fun j ↦ dd (c j)) := by
        intro ω
        simp only [φ, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero,
          AlternatingMap.coe_multilinearMap]
      rw [← hφ]
      have h1 := Submodule.mem_map_of_mem (f := φ) (cf_dd_level E n ha)
      rw [Submodule.map_smul''] at h1
      exact Submodule.smul_mono le_rfl le_top h1
    | zero =>
      intro a _
      rw [smul_zero, cfD_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro a ha
      rw [smul_add, cfD_add]
      exact add_mem (hx a ha) (hy a ha)
    | smul b x _ hx =>
      intro a ha
      rw [smul_smul]
      exact hx _ (Ideal.mul_mem_right _ _ ha)
  refine Submodule.smul_induction_on (p := fun y ↦ cfD E r y ∈ _) hy ?_ ?_
  · intro a ha m _
    exact key m a ha
  · intro x y hx hy
    rw [cfD_add]
    exact add_mem hx hy


private theorem cfD_wd (r n : ℕ) {y y' : Ω r}
    (h : (Submodule.Quotient.mk y : Ω r ⧸ (F).level (n+1) • (⊤ : Submodule E (Ω r))) =
      Submodule.Quotient.mk y') :
    (Submodule.Quotient.mk (cfD E r y) : Ω (r+1) ⧸ (F).level n • (⊤ : Submodule E (Ω (r+1)))) =
      Submodule.Quotient.mk (cfD E r y') := by
  rw [Submodule.Quotient.eq] at h ⊢
  rw [← cfD_sub]
  exact cfD_level E r n h

private def cfRep {N : Type*} [AddCommGroup N] [Module E N] (K : Submodule E N) (q : N ⧸ K) : N :=
  (Submodule.Quotient.mk_surjective K q).choose

private theorem cfRep_spec {N : Type*} [AddCommGroup N] [Module E N] (K : Submodule E N) (q : N ⧸ K) :
    Submodule.Quotient.mk (cfRep E K q) = q :=
  (Submodule.Quotient.mk_surjective K q).choose_spec


private theorem cf_factor_mk {N : Type*} [AddCommGroup N] [Module E N] {K K' : Submodule E N}
    (H : K ≤ K') (y : N) :
    Submodule.factor H (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := rfl

private theorem cf_compat (r : ℕ) (x : M r) (n : ℕ) :
    (Submodule.Quotient.mk (cfRep E _ (x.val (n+1+1))) :
      Ω r ⧸ (F).level (n+1) • (⊤ : Submodule E (Ω r))) = x.val (n+1) := by
  have h : Submodule.factor _ (x.val (n+1+1)) = x.val (n+1) := x.property (n+1)
  rw [← h, ← cfRep_spec E _ (x.val (n+1+1)), cf_factor_mk, cfRep_spec]

private def cfDiffFun (r : ℕ) (x : M r) : M (r+1) :=
  ⟨fun n ↦ Submodule.Quotient.mk (cfD E r (cfRep E _ (x.val (n+1)))), by
    intro n
    dsimp only
    rw [cf_factor_mk]
    exact cfD_wd E r n (by rw [cfRep_spec, cf_compat])⟩

private theorem cfDiffFun_spec (r : ℕ) (x : M r) (n : ℕ) (y : Ω r)
    (h : x.val (n+1) = Submodule.Quotient.mk y) :
    (cfDiffFun E r x).val n = Submodule.Quotient.mk (cfD E r y) :=
  cfD_wd E r n (by rw [cfRep_spec, h])

private theorem cfDiffFun_add (r : ℕ) (x x' : M r) :
    cfDiffFun E r (x + x') = cfDiffFun E r x + cfDiffFun E r x' := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [Submodule.coe_add, Pi.add_apply,
    cfDiffFun_spec E r (x + x') n (cfRep E _ (x.val (n+1)) + cfRep E _ (x'.val (n+1)))
      (by rw [Submodule.Quotient.mk_add, cfRep_spec, cfRep_spec]; rfl),
    cfD_add, Submodule.Quotient.mk_add]
  rfl

private def cfDiff (r : ℕ) : M r →ₗ[ℤ] M (r+1) where
  toFun := cfDiffFun E r
  map_add' := cfDiffFun_add E r
  map_smul' c x := by
    rw [RingHom.id_apply]
    exact map_zsmul (AddMonoidHom.mk' (cfDiffFun E r) (cfDiffFun_add E r)) c x

private theorem cf_level_one_vanish (Φ : E →+* Z[X]) (hΦ : ∀ z ∈ E.ideal, Φ z = 0) {a : E}
    (ha : a ∈ (F).level 1) : Φ a = 0 := by
  change a ∈ ((Nat.factorial 1 : ℕ) : E) • E.dividedPowers.pdFiltration 1 at ha
  obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  rw [DividedPowers.pdFiltration_one] at hb
  rw [smul_eq_mul, map_mul, hΦ b hb, mul_zero]

private theorem cf_line_detect (Φ : E →+* Z[X]) (hΦ : ∀ z ∈ E.ideal, Φ z = 0) (e : E)
    (he : MvPolynomial.pderiv 0 (Φ e) ≠ 0) :
    (Submodule.Quotient.mk (exteriorPower.ιMulti E 1 (fun _ ↦ dd e)) :
      Ω 1 ⧸ (F).level 1 • (⊤ : Submodule E (Ω 1))) ≠ 0 := by
  let _ : Algebra E Z[X] := Φ.toAlgebra
  let D : Derivation ℤ E Z[X] := (MvPolynomial.pderiv (R := ℤ) (0 : Fin 1)).compAlgebraMap E
  have hD : ∀ a, D a = MvPolynomial.pderiv 0 (Φ a) := fun _ ↦ rfl
  let θ0 : Ω[E⁄ℤ] →ₗ[E] Z[X] := D.liftKaehlerDifferential
  have hrel : dividedPowerDifferentialRelations (A := ℤ) E.dividedPowers ≤ LinearMap.ker θ0 := by
    rw [dividedPowerDifferentialRelations, Submodule.span_le]
    rintro _ ⟨⟨x, n⟩, rfl⟩
    have h1 : Φ (E.dividedPowers.dpow (n+1) x) = 0 :=
      hΦ _ (E.dividedPowers.dpow_mem (Nat.succ_ne_zero n) x.property)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dividedPowerDifferentialRelation, map_sub,
      map_smul, θ0, Derivation.liftKaehlerDifferential_comp_D, hD, h1, hΦ x x.property, map_zero,
      smul_zero, sub_zero]
  let θ1 := (dividedPowerDifferentialRelations (A := ℤ) E.dividedPowers).liftQ θ0 hrel
  let θ : Ω 1 →ₗ[E] Z[X] := θ1 ∘ₗ (exteriorPower.oneEquiv E Ω¹).toLinearMap
  intro h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hz : θ (exteriorPower.ιMulti E 1 (fun _ ↦ dd e)) = 0 := by
    refine Submodule.smul_induction_on (p := fun ω ↦ θ ω = 0) h0 ?_ ?_
    · intro a ha m _
      rw [map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        cf_level_one_vanish E Φ hΦ ha, zero_mul]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  apply he
  rw [← hz]
  simp only [θ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, exteriorPower.oneEquiv_ιMulti, θ1,
    dividedPowerDifferential, θ0]
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Derivation.liftKaehlerDifferential_comp_D, hD]

private theorem cf_line_detect0 (Φ : E →+* Z[X]) (hΦ : ∀ z ∈ E.ideal, Φ z = 0) (v : Fin 0 → Ω¹) :
    (Submodule.Quotient.mk (exteriorPower.ιMulti E 0 v) :
      Ω 0 ⧸ (F).level 1 • (⊤ : Submodule E (Ω 0))) ≠ 0 := by
  let _ : Algebra E Z[X] := Φ.toAlgebra
  let θ : Ω 0 →ₗ[E] Z[X] := (Algebra.linearMap E Z[X]) ∘ₗ (exteriorPower.zeroEquiv E Ω¹).toLinearMap
  intro h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hz : θ (exteriorPower.ιMulti E 0 v) = 0 := by
    refine Submodule.smul_induction_on (p := fun ω ↦ θ ω = 0) h0 ?_ ?_
    · intro a ha m _
      rw [map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        cf_level_one_vanish E Φ hΦ ha, zero_mul]
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  simp only [θ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, exteriorPower.zeroEquiv_ιMulti,
    Algebra.linearMap_apply, map_one] at hz
  exact one_ne_zero hz

end ClassicalFibreHelpers

/-- Paper: Complete Proposition A.3.3.8, p. 473. The completed form a db₀ ∧ ⋯ ∧ dbᵣ₋₁
is the compatible family of residues of this PD differential form at all factorial levels. -/
def monomial (r : ℕ) (a : E) (b : Fin r → E) : M r :=
  let ω : Ω r := a • exteriorPower.ιMulti E r
    (fun j ↦ dividedPowerDifferential (A := ℤ) E.dividedPowers (b j))
  ⟨fun _ ↦ Submodule.Quotient.mk ω, fun _ ↦ Submodule.factor_mk _ ω⟩

/-- Paper: Complete Proposition A.3.3.8, p. 473. At each precision the completed monomial
is represented by the coefficient times the exterior product of the PD differentials. -/
theorem monomial_val (r : ℕ) (a : E) (b : Fin r → E) (n : ℕ) :
    (monomial E r a b).val n = Submodule.Quotient.mk
      (a • exteriorPower.ιMulti E r
        (fun j ↦ dividedPowerDifferential (A := ℤ) E.dividedPowers (b j))) := by
  rfl

/-- Paper: Complete Proposition A.3.3.8, p. 473. The PD de Rham differential extends uniquely
to factorial completions by taking input one order higher than output. -/
theorem exists_differential (r : ℕ) : ∃! d : M r →ₗ[ℤ] M (r+1),
    ∀ (x : M r) (n : ℕ) (y : Ω r),
      x.val (n+1) = Submodule.Quotient.mk y →
      (d x).val n = Submodule.Quotient.mk
        ((RestrictScalars.addEquiv ℤ E (Ω (r+1)))
          ((dividedPowerDeRhamComplex (A := ℤ) E.dividedPowers).differential r
            ((RestrictScalars.addEquiv ℤ E (Ω r)).symm y))) := by
  refine ⟨cfDiff E r, fun x n y h ↦ cfDiffFun_spec E r x n y h, fun d hd ↦ ?_⟩
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  exact (hd x n _ (cfRep_spec E _ _).symm).trans
    (cfDiffFun_spec E r x n _ (cfRep_spec E _ _).symm).symm

/-- Paper: Complete Proposition A.3.3.8, p. 473. The completed classical differential. -/
def differential (r : ℕ) : M r →ₗ[ℤ] M (r+1) := (exists_differential E r).exists.choose

section ClassicalFibreSpec

/-- The defining property of the completed differential, in terms of `cfD`. -/
private theorem cf_differential_spec (r : ℕ) (x : M r) (n : ℕ) (y : Ω r)
    (h : x.val (n+1) = Submodule.Quotient.mk y) :
    (differential E r x).val n = Submodule.Quotient.mk (cfD E r y) :=
  (exists_differential E r).exists.choose_spec x n y h

end ClassicalFibreSpec

/-- Paper: Complete Proposition A.3.3.8, p. 473. The completed differentials compose to zero. -/
theorem differential_squared (r : ℕ) :
    (differential E (r+1)).comp (differential E r) = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    cf_differential_spec E (r+1) _ n _
      (cf_differential_spec E r x (n+1) _ (cfRep_spec E _ (x.val (n+1+1))).symm),
    cfD_cfD, Submodule.Quotient.mk_zero]
  rfl

/-- Paper: Complete Proposition A.3.3.8, p. 473. Completed PD forms in a single degree as a
module over the integers. -/
@[expose] def term (r : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (M r)

/-- Paper: Complete Proposition A.3.3.8, p. 473. The differential between the bundled terms. -/
def dTerm (r : ℕ) : term E r ⟶ term E (r+1) := ModuleCat.ofHom (differential E r)

/-- Paper: Complete Proposition A.3.3.8, p. 473. Complex identity on the bundled maps. -/
theorem dTerm_comp (r : ℕ) : dTerm E r ≫ dTerm E (r+1) = 0 := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero]
  exact differential_squared E r

/-- Paper: Complete Proposition A.3.3.8, p. 473. Termwise factorial completion of the ordinary
PD de Rham complex over the integers. -/
@[expose] def complex : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (term E) (dTerm E) (dTerm_comp E)

section ClassicalFibreLine
local notation "dd" => dividedPowerDifferential (A := ℤ) E.dividedPowers
local notation "Z[X]" => MvPolynomial (Fin 1) ℤ

/-- A ring map to `ℤ[X]` killing the PD ideal and detecting `e` shows `d⁰ ≠ 0`. -/
private theorem cf_differential_ne_zero (Φ : E →+* Z[X]) (hΦ : ∀ z ∈ E.ideal, Φ z = 0) (e : E)
    (he : MvPolynomial.pderiv 0 (Φ e) ≠ 0) : differential E 0 ≠ 0 := by
  intro h0
  let c : Fin 0 → E := Fin.elim0
  have hx := cf_differential_spec E 0 (monomial E 0 e c) 1 _ (monomial_val E 0 e c 2)
  rw [h0, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply, cfD_gen] at hx
  have hf : (Fin.cons (dd e) (fun j ↦ dd (c j)) : Fin 1 → _) = fun _ ↦ dd e := by
    funext j
    refine Fin.cases rfl (fun i ↦ i.elim0) j
  rw [hf] at hx
  exact cf_line_detect E Φ hΦ e he hx.symm

/-- A ring map to `ℤ[X]` killing the PD ideal shows that the constant `1` survives in `H⁰`. -/
private theorem cf_homology_ne_zero (Φ : E →+* Z[X]) (hΦ : ∀ z ∈ E.ideal, Φ z = 0) :
    ¬ Limits.IsZero ((complex E).homology 0) := by
  intro hZ
  let K := complex E
  let c : Fin 0 → E := Fin.elim0
  let u : M 0 := monomial E 0 1 c
  have hu : differential E 0 u = 0 := by
    refine Subtype.ext (funext fun n ↦ ?_)
    rw [cf_differential_spec E 0 u n _ (monomial_val E 0 1 c (n+1)), cfD_gen, cf_dd_one,
      AlternatingMap.map_coord_zero _ (0 : Fin 1) (Fin.cons_zero _ _), Submodule.Quotient.mk_zero]
    rfl
  have hu0 : u ≠ 0 := by
    intro h
    have hv := congrArg (fun x ↦ x.val 1) h
    simp only [u, monomial_val, one_smul, ZeroMemClass.coe_zero, Pi.zero_apply] at hv
    exact cf_line_detect0 E Φ hΦ _ hv
  have hC : Limits.IsZero (K.cycles 0) :=
    hZ.of_iso (K.isoHomologyπ 0 0 (by simp) (by simp))
  let f : ModuleCat.of ℤ ℤ ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (M 0) u)
  have hf : f ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun t ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply]
    change differential E 0 (LinearMap.toSpanSingleton ℤ (M 0) u t) = 0
    rw [LinearMap.toSpanSingleton_apply, map_smul, hu, smul_zero]
  have h1 := K.liftCycles_i f 1 (by simp) hf
  rw [hC.eq_of_tgt (K.liftCycles f 1 _ hf) 0, Limits.zero_comp] at h1
  apply hu0
  have h2 : f.hom (1 : ℤ) = 0 := by
    rw [← h1, ModuleCat.hom_zero, LinearMap.zero_apply]
  have h3 : LinearMap.toSpanSingleton ℤ (M 0) u 1 = 0 := h2
  rwa [LinearMap.toSpanSingleton_apply, one_smul] at h3

end ClassicalFibreLine

end ClassicalFibre

namespace PolynomialPresentation

section LineHelpers

private def cfLine : PolynomialPresentation P[1] where
  vars := 1
  data :=
    { lambda := (toric_polynomial (Fin 1)).choose
      special := (toric_polynomial (Fin 1)).choose_spec.1
      adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := inferInstance
      ε := AlgHom.id S P[1]
      onto := Function.surjective_id
      arity := 0
      equation := Fin.elim0
      generates := by
        rw [Set.range_eq_empty, Ideal.span_empty]
        exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm }
  toric := (toric_polynomial (Fin 1)).choose_spec.2.2

private theorem cfLine_regular : cfLine.data.RegularEquations := by
  show RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
  rw [List.ofFn_zero]
  exact RingTheory.Sequence.IsRegular.nil _ _

private theorem cfLine_phi :
    let E := cfLine.data.classicalEnvelope
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P[cfLine.vars]))
    ∃ Φ : E.object →+* MvPolynomial (Fin 1) ℤ, (∀ z ∈ E.object.ideal, Φ z = 0) ∧
      Φ (red (MvPolynomial.X (0 : Fin 1) : P[1])) = MvPolynomial.X 0 := by
  intro E red
  obtain ⟨-, p, hp, -, -, hker, -⟩ := dividedPowerEnvelope_factorization _ _ _ _ E
  let ψ0 : P[1] →+* MvPolynomial (Fin 1) ℤ := MvPolynomial.map (Polynomial.evalRingHom 1)
  have hψ0 : ∀ a ∈ hIdeal P[1], ψ0 a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, MvPolynomial.algebraMap_eq]
    simp only [ψ0, MvPolynomial.map_C, Polynomial.coe_evalRingHom, ADII.h, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero, mul_zero]
  let ψ1 := Ideal.Quotient.lift (hIdeal P[1]) ψ0 hψ0
  have hψ1 : ∀ a ∈ (RingHom.ker cfLine.data.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal P[1])),
      ψ1 a = 0 := by
    intro a ha
    have hb : (RingHom.ker cfLine.data.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal P[1])) ≤ ⊥ := by
      refine Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_
      have hb0 : b = 0 := hb
      rw [hb0]
      exact Ideal.zero_mem _
    rw [Ideal.mem_bot.mp (hb ha), map_zero]
  let ψ2 := Ideal.Quotient.lift _ ψ1 hψ1
  refine ⟨ψ2.comp p, fun z hz ↦ ?_, ?_⟩
  · have h0 : p z = 0 := RingHom.mem_ker.mp (hker ▸ hz)
    exact (congrArg ψ2 h0).trans (map_zero ψ2)
  · have h1 := RingHom.congr_fun hp (Ideal.Quotient.mk (hIdeal P[1]) (MvPolynomial.X 0))
    have h2 : ψ2 (Ideal.Quotient.mk _ (Ideal.Quotient.mk (hIdeal P[1]) (MvPolynomial.X 0))) =
        MvPolynomial.X 0 := by
      simp only [ψ2, ψ1, ψ0, Ideal.Quotient.lift_mk, MvPolynomial.map_X]
    exact (congrArg ψ2 h1).trans h2

end LineHelpers

/-- Paper: Complete Proposition A.3.3.8, p. 473. Termwise extension along q ↦ 1 identifies the
envelope complex with completed classical PD forms. In (3.3.14)–(3.3.15) the
coefficient of dX_J specializes by the printed divided-power formula and the
exterior symbols become the differentials of the residual variables. The same
classical complex represents derived scalar extension. -/
theorem derived_special_fibre {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (_hr : T.data.RegularEquations) :
    let q := Polynomial.evalRingHom (1 : ℤ)
    letI : Algebra S ℤ := q.toAlgebra
    let G := (ModuleCat.extendScalars q).mapHomologicalComplex (.up ℕ)
    let E := T.data.classicalEnvelope
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P[T.vars]))
    let F := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} q).functor
    let emb := ComplexShape.embeddingUpNat
    ∃ f : G.obj T.complex ≅ ClassicalFibre.complex E.object,
      (∀ r (J : Fin r ↪o Fin T.vars) (p : P[T.vars]) (ν : Fin T.data.arity → ℕ),
        let z : T.complex.X r := fun I ↦
          if I = J then p • T.data.toCompleted (T.data.generator ν) else 0
        f.hom.f r ((1 : ℤ) ⊗ₜ[S] z) = ClassicalFibre.monomial E.object r
          (red p * ∏ i, E.object.dividedPowers.dpow (ν i) (red (T.data.equation i)))
          (fun j ↦ red (MvPolynomial.X (J j)))) ∧
      Nonempty (F.obj (DerivedCategory.Q.obj (T.complex.extend emb)) ≅
        DerivedCategory.Q.obj ((ClassicalFibre.complex E.object).extend emb)) := by sorry

/-- Paper: Complete Proposition A.3.3.8, p. 473. On the polynomial line with no equations,
the monomial dX of the residual coordinate survives factorial completion. -/
theorem monomial_line_witness :
    ∃ T : PolynomialPresentation P[1], T.vars = 1 ∧ T.data.arity = 0 ∧ T.data.RegularEquations ∧
      let E := T.data.classicalEnvelope
      let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P[T.vars]))
      ∃ i : Fin T.vars, ClassicalFibre.monomial E.object 1 1 (fun _ ↦ red (MvPolynomial.X i)) ≠ 0 := by
  refine ⟨cfLine, rfl, rfl, cfLine_regular, ?_⟩
  intro E red
  obtain ⟨Φ, hΦ, hX⟩ := cfLine_phi
  refine ⟨(0 : Fin 1), fun h0 ↦ ?_⟩
  have hv := congrArg (fun x ↦ x.val 1) h0
  simp only [ClassicalFibre.monomial_val, one_smul, ZeroMemClass.coe_zero, Pi.zero_apply] at hv
  refine ClassicalFibre.cf_line_detect E.object Φ hΦ _ (fun h ↦ ?_) hv
  have h1 : MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = 0 :=
    (congrArg (MvPolynomial.pderiv 0) hX).symm.trans h
  rw [MvPolynomial.pderiv_X_self] at h1
  exact one_ne_zero h1

/-- Paper: Complete Proposition A.3.3.8, p. 473. For the polynomial line with empty equations the
classical differential on the coordinate and the degree-zero cohomology are nonzero. -/
theorem classical_line_witness :
    let R := MvPolynomial (Fin 1) S
    ∃ T : PolynomialPresentation R, T.vars = 1 ∧ T.data.arity = 0 ∧ T.data.RegularEquations ∧
      let E := T.data.classicalEnvelope.object
      ClassicalFibre.differential E 0 ≠ 0 ∧
      ¬ Limits.IsZero ((ClassicalFibre.complex E).homology 0) := by
  intro R
  refine ⟨cfLine, rfl, rfl, cfLine_regular, ?_⟩
  intro E
  obtain ⟨Φ, hΦ, hX⟩ := cfLine_phi
  obtain ⟨e, hX⟩ : ∃ e, Φ e = MvPolynomial.X 0 := ⟨_, hX⟩
  refine ⟨ClassicalFibre.cf_differential_ne_zero E Φ hΦ e (fun h ↦ ?_),
    ClassicalFibre.cf_homology_ne_zero E Φ hΦ⟩
  have h1 : MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = 0 :=
    (congrArg (MvPolynomial.pderiv 0) hX).symm.trans h
  rw [MvPolynomial.pderiv_X_self] at h1
  exact one_ne_zero h1

end PolynomialPresentation
end Masullo.ADI
