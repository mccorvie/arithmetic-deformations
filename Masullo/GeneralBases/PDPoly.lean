module

public import Masullo.Bridges.Stacks.Envelope
public import Masullo.GeneralBases.Line
public import Mathlib.Data.Finsupp.Weight
public import StacksFrontier.RingTheory.DividedPowers.PolynomialUniversalProperty
import Masullo.GeneralBases.PDPoly_Imports

/-! # The divided power polynomial algebra and the factorial completion of the line

GB v1, §2.1, pp. 4–6. The distinguished ideal is the kernel of augmentation.
The coefficient ideal enters through compatibility over a divided power base.
-/

public section
noncomputable section
namespace Masullo

/-- Paper: GB §2.1 before Proposition 2.1.1, p. 4. The divided power polynomial
algebra in `d` variables over the commutative ring `R`. -/
@[expose] def PDPoly (R : Type*) [CommRing R] (d : ℕ) :=
  DividedPowerAlgebra R (Fin d →₀ R)

namespace PDPoly
variable (R : Type*) [CommRing R] (d : ℕ)

instance instCommRing : CommRing (PDPoly R d) :=
  inferInstanceAs (CommRing (DividedPowerAlgebra R (Fin d →₀ R)))

instance instAlgebra : Algebra R (PDPoly R d) :=
  inferInstanceAs (Algebra R (DividedPowerAlgebra R (Fin d →₀ R)))

/-- Paper: GB Proposition 2.1.1, p. 5. The polynomial variable indexed by `i`. -/
def X (i : Fin d) : PDPoly R d :=
  DividedPowers.dividedPowerPolynomialVariable R i

/-- Paper: GB Proposition 2.1.1, p. 5. The ideal of divided power polynomials
with zero constant term. -/
def augIdeal : Ideal (PDPoly R d) :=
  DividedPowerAlgebra.augIdeal R (Fin d →₀ R)

/-- Paper: GB Proposition 2.1.1, p. 5. The canonical divided powers on the
augmentation ideal over an arbitrary coefficient ring. -/
def gamma : DividedPowers (augIdeal R d) :=
  DividedPowerAlgebra.augIdealFinsuppDividedPowers R (Fin d)

/-- Paper: GB Proposition 2.1.1, p. 5. Each variable belongs to the augmentation ideal. -/
theorem X_mem_augIdeal (i : Fin d) : X R d i ∈ augIdeal R d := by
  exact DividedPowerAlgebra.dp_mem_augIdeal one_ne_zero _

/-- Paper: GB Proposition 2.1.1, p. 5. The divided powers of a coordinate
are the canonical generators of the divided power algebra on the free module. -/
theorem dpow_X (n : ℕ) (i : Fin d) :
    (gamma R d).dpow n (X R d i) = DividedPowerAlgebra.dp R n (Finsupp.single i 1) := by
  exact DividedPowerAlgebra.augIdealFinsuppDividedPowers_dpow_dp_one R (Fin d) n _

/-- Paper: GB Proposition 2.1.1, p. 5. The positive divided powers of the
variables generate the augmentation ideal as an ordinary ideal. -/
theorem augIdeal_eq_span : augIdeal R d = Ideal.span
    {x | ∃ (i : Fin d) (n : ℕ), 0 < n ∧ x = (gamma R d).dpow n (X R d i)} := by
  refine (DividedPowerAlgebra.span_dpVariableGenerators_eq_augIdeal R (Fin d)).symm.trans ?_
  congr 1
  ext x
  constructor
  · rintro ⟨n, i, hn, rfl⟩
    exact ⟨i, n, Nat.pos_of_ne_zero hn, (dpow_X R d n i).symm⟩
  · rintro ⟨i, n, hn, rfl⟩
    exact ⟨n, i, Nat.ne_of_gt hn, dpow_X R d n i⟩

section

private theorem gamma_to_polynomial (A : DividedPowerRing) (d : ℕ) :
    (DividedPowerAlgebra.augIdealFinsuppDividedPowers A (Fin d)).IsDPMorphism
      (DividedPowers.dividedPowerPolynomialDividedPowers A (Fin d))
      (RingHom.id (DividedPowerAlgebra A (Fin d →₀ A))) := by
  let δ := DividedPowers.dividedPowerPolynomialDividedPowers A (Fin d)
  have hle : DividedPowerAlgebra.augIdeal A (Fin d →₀ A) ≤
      DividedPowers.dividedPowerPolynomialIdeal A.ideal (Fin d) :=
    augIdeal_le_dividedPowerPolynomialIdeal A.ideal (Fin d)
  apply DividedPowers.IsDPMorphism.on_span _ _
    (DividedPowerAlgebra.span_dpVariableGenerators_eq_augIdeal A (Fin d)).symm
  · rintro x ⟨n, i, hn, rfl⟩
    exact hle (DividedPowerAlgebra.dp_mem_augIdeal hn _)
  · rintro m x ⟨n, i, hn, rfl⟩
    let v : Fin d →₀ A := Finsupp.single i 1
    let t := DividedPowerAlgebra.dp A 1 v
    let γ := DividedPowerAlgebra.augIdealFinsuppDividedPowers A (Fin d)
    have hγ (k : ℕ) : γ.dpow k t = DividedPowerAlgebra.dp A k v :=
      DividedPowerAlgebra.augIdealFinsuppDividedPowers_dpow_dp_one A (Fin d) k v
    have hδ (k : ℕ) : δ.dpow k t = DividedPowerAlgebra.dp A k v :=
      DividedPowers.dividedPowerPolynomialDividedPowers_dpow_variable A (Fin d) i k
    have ht : t ∈ DividedPowerAlgebra.augIdeal A (Fin d →₀ A) :=
      DividedPowerAlgebra.dp_mem_augIdeal one_ne_zero v
    show γ.dpow m (DividedPowerAlgebra.dp A n v) =
      δ.dpow m (DividedPowerAlgebra.dp A n v)
    calc
      _ = (Nat.uniformBell m n : DividedPowerAlgebra A (Fin d →₀ A)) *
          DividedPowerAlgebra.dp A (m * n) v := by
        rw [← hγ n, γ.dpow_comp hn ht, hγ (m * n)]
      _ = _ := by rw [← hδ n, δ.dpow_comp hn (hle ht), hδ (m * n)]

end

section

variable {B : Type*} [CommRing B] [Algebra R B] {I : Ideal B}

private theorem lift_isDPMorphism (δ : DividedPowers I) (v : (Fin d →₀ R) →ₗ[R] B)
    (hv : ∀ m, v m ∈ I) :
    (DividedPowerAlgebra.augIdealFinsuppDividedPowers R (Fin d)).IsDPMorphism δ
      (DividedPowerAlgebra.lift δ v hv).toRingHom := by
  let γ := DividedPowerAlgebra.augIdealFinsuppDividedPowers R (Fin d)
  apply DividedPowers.IsDPMorphism.on_span _ _
    (DividedPowerAlgebra.span_dpVariableGenerators_eq_augIdeal R (Fin d)).symm
  · rintro _ ⟨n, i, hn, rfl⟩
    exact (DividedPowerAlgebra.lift_apply_dp δ hv n _).symm ▸ δ.dpow_mem hn (hv _)
  · rintro m _ ⟨n, i, hn, rfl⟩
    have hX (j : ℕ) : γ.dpow j (X R d i) =
        DividedPowerAlgebra.dp R j (Finsupp.single i 1) := dpow_X R d j i
    rw [← hX n, γ.dpow_comp hn (X_mem_augIdeal R d i), hX (m * n), hX n]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      DividedPowerAlgebra.lift_apply_dp, δ.dpow_comp hn (hv (Finsupp.single i 1))]

end

section Envelope
variable (A : DividedPowerRing)

/-- Paper: GB §2.1 before Proposition 2.1.1, p. 4. The ordinary variable ideal
maps into the augmentation ideal under the polynomial presentation. -/
theorem map_variableIdeal_le :
    (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) A))).map
      (MvPolynomial.aeval (X A d)).toRingHom ≤ augIdeal A d := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, SetLike.mem_coe] using
    X_mem_augIdeal A d i

/-- Paper: GB §2.1 before Proposition 2.1.1, p. 4. The base divided powers and
the augmentation divided powers extend to common divided powers on the sum. -/
theorem base_compatible :
    Crystalline.DividedPowerRing.IsCompatible A
      (.of (PDPoly A d) (augIdeal A d) (gamma A d)) (algebraMap A (PDPoly A d)) := by
  let B := DividedPowerAlgebra A (Fin d →₀ A)
  let J := DividedPowerAlgebra.augIdeal A (Fin d →₀ A)
  let f := algebraMap A B
  have hsum : DividedPowers.dividedPowerPolynomialIdeal A.ideal (Fin d) = J + A.ideal.map f :=
    add_comm _ _
  show ∃ ε : DividedPowers (J + A.ideal.map f),
    A.dividedPowers.IsDPMorphism ε f ∧
      (DividedPowerAlgebra.augIdealFinsuppDividedPowers A (Fin d)).IsDPMorphism ε (RingHom.id B)
  rw [← hsum]
  exact ⟨_, DividedPowers.dividedPowerPolynomialCoefficient_isDPMorphism A (Fin d),
    gamma_to_polynomial A d⟩

/-- Paper: GB §2.1 before Proposition 2.1.1, p. 4. The polynomial presentation
with the augmentation ideal as its distinguished divided power ideal. -/
@[expose] def compatibleTarget : CompatibleTarget A
    (MvPolynomial.C : A →+* MvPolynomial (Fin d) A) (Ideal.span (Set.range MvPolynomial.X)) where
  object := .of (PDPoly A d) (augIdeal A d) (gamma A d)
  map := (MvPolynomial.aeval (X A d)).toRingHom
  carries := map_variableIdeal_le d A
  compat := by
    rw [show (MvPolynomial.aeval (X A d)).toRingHom.comp MvPolynomial.C =
      algebraMap A (PDPoly A d) from (MvPolynomial.aeval (X A d)).comp_algebraMap]
    exact base_compatible d A

/-- Paper: GB §2.1 before Proposition 2.1.1, p. 4. The polynomial algebra with
its augmentation divided powers is initial over the presentation for every PD base. -/
theorem isCompatibleEnvelope : IsCompatibleEnvelope A _ _ (compatibleTarget d A) := by
  intro T
  classical
  let f := T.map.comp (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)
  let : Algebra A T.object := f.toAlgebra
  let k (i : Fin d) := T.map (MvPolynomial.X i)
  have hk (i : Fin d) : k i ∈ T.object.ideal :=
    T.carries (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))
  let v : (Fin d →₀ A) →ₗ[A] T.object := Finsupp.linearCombination A k
  have hv (m : Fin d →₀ A) : v m ∈ T.object.ideal := by
    rw [show v m = m.sum (fun i a ↦ a • k i) from Finsupp.linearCombination_apply _ m]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_of_tower_mem _ _ (hk i)
  have hv_single (i : Fin d) (a : A) : v (Finsupp.single i a) = a • k i :=
    Finsupp.linearCombination_single _ a i
  let δ := T.object.dividedPowers
  let L := DividedPowerAlgebra.lift δ v hv
  have hLX (i : Fin d) : L (X A d i) = k i := by
    have h := DividedPowerAlgebra.lift_apply_dp δ hv 1 (Finsupp.single i 1)
    rw [hv_single, one_smul, δ.dpow_one (hk i)] at h
    exact h
  have hmapC (a : A) : (compatibleTarget d A).map (MvPolynomial.C a) =
      algebraMap A (PDPoly A d) a := MvPolynomial.aeval_C (X A d) a
  have hmapX (i : Fin d) : (compatibleTarget d A).map (MvPolynomial.X i) = X A d i :=
    MvPolynomial.aeval_X (X A d) i
  let l : (compatibleTarget d A).object →+* T.object := L.toRingHom
  refine ⟨l, ⟨MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_), lift_isDPMorphism A d δ v hv⟩,
    fun g hg ↦ ?_⟩
  · rw [RingHom.comp_apply, hmapC]
    exact L.commutes a
  · rw [RingHom.comp_apply, hmapX]
    exact hLX i
  · have hgC (a : A) : g (algebraMap A (PDPoly A d) a) = f a := by
      rw [← hmapC, ← RingHom.comp_apply, hg.1]
      rfl
    have hgX (i : Fin d) : g (X A d i) = k i := by
      rw [← hmapX, ← RingHom.comp_apply, hg.1]
    let G : DividedPowerAlgebra A (Fin d →₀ A) →ₐ[A] T.object :=
      { g with commutes' := hgC }
    have he : G.toLinearMap.comp (DividedPowerAlgebra.embed A (Fin d →₀ A)) = v := by
      apply Finsupp.lhom_ext
      intro i a
      calc
        G (DividedPowerAlgebra.embed A _ (Finsupp.single i a)) =
            a • G (X A d i) := by
          rw [← Finsupp.smul_single_one, map_smul, map_smul]
          rfl
        _ = v (Finsupp.single i a) := by rw [show G (X A d i) = k i from hgX i, hv_single]
    show G.toRingHom = L.toRingHom
    refine congrArg AlgHom.toRingHom ?_
    apply DividedPowerAlgebra.lift_unique δ hv
    intro n m
    have hγ := DividedPowerAlgebra.augIdealFinsuppDividedPowers_dpow_dp_one A (Fin d) n m
    have hgm : g (DividedPowerAlgebra.dp A 1 m) = v m :=
      congrArg (fun e : (Fin d →₀ A) →ₗ[A] T.object ↦ e m) he
    exact (congrArg g hγ.symm).trans
      ((hg.2.dpow_comp _ (DividedPowerAlgebra.dp_mem_augIdeal one_ne_zero m)).symm.trans
        (congrArg (δ.dpow n) hgm))

end Envelope

open Classical in
/-- Paper: GB §2.1 before Proposition 2.1.1, p. 4. Over the rational PD base with unit ideal,
the line is a compatible envelope and the base unit lies outside its augmentation ideal. -/
theorem rat_unitIdeal_envelope :
    let A := DividedPowerRing.of ℚ ⊤ (DividedPowers.RatAlgebra.dividedPowers ⊤)
    IsCompatibleEnvelope A _ _ (compatibleTarget 1 A) ∧
      (1 : A) ∈ A.ideal ∧ algebraMap A (PDPoly A 1) 1 ∉ augIdeal A 1 := by
  dsimp only
  refine ⟨isCompatibleEnvelope 1 _, Submodule.mem_top, ?_⟩
  intro h
  have h₁ : (1 : PDPoly ℚ 1) ∈ augIdeal ℚ 1 := by
    simpa only [map_one] using h
  have hz : DividedPowerAlgebra.augmentation ℚ (Fin 1 →₀ ℚ) 1 = 0 :=
    DividedPowerAlgebra.mem_augIdeal_iff.mp h₁
  rw [map_one] at hz
  exact one_ne_zero hz

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The divided monomial
basis, indexed by exponent vectors in the `d` variables. -/
def basis : Module.Basis (Fin d →₀ ℕ) R (PDPoly R d) :=
  DividedPowers.dividedPowerPolynomialMonomialBasis R (Fin d)

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The basis vector
of exponent `α` is the product of the indicated divided powers. -/
theorem basis_apply (α : Fin d →₀ ℕ) :
    basis R d α = ∏ i, (gamma R d).dpow (α i) (X R d i) := by
  simp only [dpow_X]
  exact (DividedPowers.dividedPowerPolynomialMonomialBasis_apply R α).trans
    (α.prod_fintype _ fun _ ↦ DividedPowerAlgebra.dp_zero)

/-- Paper: GB Proposition 2.1.1, p. 5. Membership in the augmentation ideal
is detected by the coefficient at the zero exponent. -/
theorem mem_augIdeal_iff (p : PDPoly R d) :
    p ∈ augIdeal R d ↔ (basis R d).repr p 0 = 0 := by
  classical
  let B := DividedPowerAlgebra R (Fin d →₀ R)
  let ε := DividedPowerAlgebra.augmentation R (Fin d →₀ R)
  have h : ε.toLinearMap = (Finsupp.lapply 0).comp (basis R d).repr.toLinearMap := by
    apply (basis R d).ext
    intro α
    show ε (basis R d α) = (basis R d).repr (basis R d α) 0
    rw [Module.Basis.repr_self_apply]
    exact (congrArg ε (DividedPowers.dividedPowerPolynomialMonomialBasis_apply R α)).trans
      (DividedPowers.augmentation_monomial R α)
  have hp : ε (p : B) = (basis R d).repr p 0 :=
    congrArg (fun f : B →ₗ[R] R ↦ f p) h
  exact DividedPowerAlgebra.mem_augIdeal_iff.trans (by rw [hp])

/-- Paper: GB worked example after Definition 2.1.4, p. 6. In several
variables the single-variable binomial factors multiply coordinatewise. -/
theorem basis_mul (α β : Fin d →₀ ℕ) :
    basis R d α * basis R d β =
      (∏ i, ((α i + β i).choose (α i) : PDPoly R d)) * basis R d (α + β) := by
  simp only [basis_apply, Finsupp.add_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [dpow_X]
  exact DividedPowerAlgebra.dp_mul.trans (nsmul_eq_mul _ _)

section

open scoped Pointwise

private def degreeSpan (N : ℕ) : Submodule R (PDPoly R d) :=
  Submodule.span R ((basis R d) '' {α : Fin d →₀ ℕ | N ≤ α.degree})

private theorem basis_single (i : Fin d) (n : ℕ) :
    basis R d (Finsupp.single i n) = (gamma R d).dpow n (X R d i) := by
  rw [dpow_X]
  exact (DividedPowers.dividedPowerPolynomialMonomialBasis_apply R _).trans
    (Finsupp.prod_single_index DividedPowerAlgebra.dp_zero)

private theorem degreeSpan_zero : degreeSpan R d 0 = ⊤ := by
  simp only [degreeSpan, Nat.zero_le, Set.ofPred_true, Set.image_univ, Module.Basis.span_eq]

private theorem degreeSpan_antitone : Antitone (degreeSpan R d) := by
  intro M N h
  exact Submodule.span_mono (Set.image_mono fun _ hα ↦ h.trans hα)

private theorem degreeSpan_mul {M N : ℕ} {x y : PDPoly R d}
    (hx : x ∈ degreeSpan R d M) (hy : y ∈ degreeSpan R d N) :
    x * y ∈ degreeSpan R d (M + N) := by
  have h : degreeSpan R d M * degreeSpan R d N ≤ degreeSpan R d (M + N) := by
    simp only [degreeSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro z hz
    obtain ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
    rw [basis_mul, ← Nat.cast_prod, ← nsmul_eq_mul]
    have hdeg : M + N ≤ (α + β).degree := by
      rw [map_add]
      exact Nat.add_le_add hα hβ
    have hb : basis R d (α + β) ∈ degreeSpan R d (M + N) :=
      Submodule.subset_span ⟨α + β, hdeg, rfl⟩
    exact (degreeSpan R d (M + N)).nsmul_mem hb _
  exact h (Submodule.mul_mem_mul hx hy)

private def degreeIdeal (N : ℕ) : Ideal (PDPoly R d) where
  __ := (degreeSpan R d N).toAddSubmonoid
  smul_mem' a x hx := by
    have ha : a ∈ degreeSpan R d 0 := by rw [degreeSpan_zero]; exact Submodule.mem_top
    show a • x ∈ degreeSpan R d N
    simpa only [smul_eq_mul, zero_add] using degreeSpan_mul R d ha hx

private theorem dpow_mem_degreeSpan (m : ℕ) {x : PDPoly R d}
    (hx : ∃ (i : Fin d) (n : ℕ), 0 < n ∧ x = (gamma R d).dpow n (X R d i)) :
    (gamma R d).dpow m x ∈ degreeSpan R d m := by
  obtain ⟨i, n, hn, rfl⟩ := hx
  rw [(gamma R d).dpow_comp (Nat.ne_of_gt hn) (X_mem_augIdeal R d i),
    ← basis_single, ← nsmul_eq_mul]
  have hdeg : m ≤ (Finsupp.single i (m * n)).degree := by
    rw [Finsupp.degree_single]
    exact Nat.le_mul_of_pos_right m hn
  exact (degreeSpan R d m).nsmul_mem (Submodule.subset_span ⟨_, hdeg, rfl⟩) _

private theorem dpow_word_mem_degreeSpan (l : List (ℕ × PDPoly R d))
    (hl : ∀ p ∈ l, ∃ (i : Fin d) (n : ℕ), 0 < n ∧ p.2 = (gamma R d).dpow n (X R d i)) :
    (l.map fun p ↦ (gamma R d).dpow p.1 p.2).prod ∈
      degreeSpan R d (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, degreeSpan_zero, Submodule.mem_top]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact degreeSpan_mul R d
      (dpow_mem_degreeSpan R d p.1 (hl p (List.mem_cons_self ..)))
      (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))

end

/-- Paper: GB worked example after Definition 2.1.4, p. 6. In `d` variables
the `N`th divided power ideal is spanned over the base by the divided monomials
of total degree at least `N`. The zero level is the whole module. -/
theorem pdFiltration_eq_span (N : ℕ) :
    ((gamma R d).pdFiltration N).restrictScalars R =
      Submodule.span R ((basis R d) '' {α : Fin d →₀ ℕ | N ≤ α.degree}) := by
  refine le_antisymm ?_ ?_
  · have h : (gamma R d).pdFiltration N ≤ degreeIdeal R d N := by
      rw [(gamma R d).pdFiltration_le_iff_of_eq_span (augIdeal_eq_span R d)]
      intro l hl hN
      exact degreeSpan_antitone R d hN (dpow_word_mem_degreeSpan R d l hl)
    exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨α, hα, rfl⟩
    simp only [SetLike.mem_coe, Submodule.restrictScalars_mem, basis_apply]
    exact (gamma R d).prod_dpow_mem_pdFiltration
      (fun i _ ↦ X_mem_augIdeal R d i) ((Finsupp.degree_eq_sum α) ▸ hα)

/-- Paper: GB worked example after Definition 2.1.4, p. 6. On the divided
power line the basis is indexed by the natural-number exponent. -/
def lineBasis : Module.Basis ℕ R (PDPoly R 1) :=
  (basis R 1).reindex (Finsupp.uniqueEquiv (0 : Fin 1))

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The `j`th line
basis vector is the `j`th divided power of its variable. -/
theorem lineBasis_apply (j : ℕ) :
    lineBasis R j = (gamma R 1).dpow j (X R 1 0) := by
  rw [lineBasis, Module.Basis.reindex_apply, Finsupp.uniqueEquiv_symm_apply, basis_single]

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The degree-zero
basis vector on the line is the unit. -/
theorem lineBasis_zero : lineBasis R 0 = 1 := by
  rw [lineBasis_apply, (gamma R 1).dpow_zero (X_mem_augIdeal R 1 0)]

/-- Paper: GB worked example after Definition 2.1.4, p. 6. Multiplication
of two basis vectors on the line gives the binomial coefficient times the
basis vector of their combined degree. -/
theorem lineBasis_mul (i j : ℕ) :
    lineBasis R i * lineBasis R j = ((i + j).choose i : PDPoly R 1) * lineBasis R (i + j) := by
  simp only [lineBasis_apply, (gamma R 1).mul_dpow (X_mem_augIdeal R 1 0)]

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The divided power
filtration on the line is the span of the basis vectors indexed by `j ≥ N`. -/
theorem line_pdFiltration_eq_span (N : ℕ) :
    ((gamma R 1).pdFiltration N).restrictScalars R =
      Submodule.span R (lineBasis R '' Set.Ici N) := by
  rw [pdFiltration_eq_span]
  congr 1
  have hdegree (α : Fin 1 →₀ ℕ) : α.degree = α 0 :=
    (Finsupp.degree_eq_sum α).trans (Fin.sum_univ_one α)
  have hb (α : Fin 1 →₀ ℕ) : basis R 1 α = lineBasis R (α 0) := by
    rw [basis_apply, Fin.prod_univ_one, lineBasis_apply]
  ext p
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α 0, hdegree α ▸ hα, (hb α).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Finsupp.single 0 j, by simpa only [Set.mem_ofPred_eq, Finsupp.degree_single, Set.mem_Ici] using hj,
      (hb (Finsupp.single 0 j)).trans (congrArg (lineBasis R) Finsupp.single_eq_same)⟩

/-- Paper: GB worked example after Definition 2.1.4, p. 6. Over the integers
each basis vector witnesses nonzero membership at its own filtration degree. -/
theorem lineBasis_mem_nonzero (j : ℕ) :
    lineBasis ℤ j ∈ (gamma ℤ 1).pdFiltration j ∧ lineBasis ℤ j ≠ 0 := by
  refine ⟨?_, (lineBasis ℤ).ne_zero j⟩
  rw [lineBasis_apply]
  exact (gamma ℤ 1).dpow_mem_pdFiltration (X_mem_augIdeal ℤ 1 0)

end PDPoly

namespace Line
open PDPoly

/-- Paper: GB worked example after Definition 2.1.4, p. 6. Read the exact
degree-`j` coefficient from a polynomial at level `j + 1`. -/
def completionCoeff (x : (pdSystem (gamma ℤ 1)).limit) (j : ℕ) : ℤ :=
  (lineBasis ℤ).repr (Quotient.out (x.val (j + 1))) j

section

open scoped Pointwise

private theorem line_mem_filtration_iff (N : ℕ) (p : PDPoly ℤ 1) :
    p ∈ (gamma ℤ 1).pdFiltration N ↔ ∀ j < N, (lineBasis ℤ).repr p j = 0 := by
  have h : p ∈ (gamma ℤ 1).pdFiltration N ↔
      p ∈ Submodule.span ℤ (lineBasis ℤ '' Set.Ici N) :=
    Iff.of_eq (congrArg (fun P : Submodule ℤ (PDPoly ℤ 1) ↦ p ∈ P)
      (line_pdFiltration_eq_span ℤ N))
  refine h.trans ((lineBasis ℤ).mem_span_image.trans (Finsupp.support_subset_iff.trans ?_))
  simp only [Set.mem_Ici, not_le]

private theorem mem_factorialLevel_iff (N : ℕ) (p : PDPoly ℤ 1) :
    p ∈ (pdSystem (gamma ℤ 1)).level N ↔
      (∀ j < N, (lineBasis ℤ).repr p j = 0) ∧
      ∀ j ≥ N, (N.factorial : ℤ) ∣ (lineBasis ℤ).repr p j := by
  let b := lineBasis ℤ
  have hscale (q : PDPoly ℤ 1) (j : ℕ) :
      b.repr ((N.factorial : PDPoly ℤ 1) • q) j = (N.factorial : ℤ) * b.repr q j := by
    rw [smul_eq_mul, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  show p ∈ (N.factorial : PDPoly ℤ 1) • (gamma ℤ 1).pdFiltration N ↔
    (∀ j < N, b.repr p j = 0) ∧ ∀ j ≥ N, (N.factorial : ℤ) ∣ b.repr p j
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq₀ := (line_mem_filtration_iff N q).mp hq
    simp only [hscale]
    exact ⟨fun j hj ↦ by rw [hq₀ j hj, mul_zero], fun j _ ↦ dvd_mul_right _ _⟩
  · rintro ⟨hl, hh⟩
    let a := (b.repr p).mapRange (fun z : ℤ ↦ z / (N.factorial : ℤ)) (Int.zero_ediv _)
    let q := b.repr.symm a
    have hq (j : ℕ) : b.repr q j = b.repr p j / (N.factorial : ℤ) := by
      simp only [q, a, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
    refine ⟨q, (line_mem_filtration_iff N q).mpr (fun j hj ↦ ?_), ?_⟩
    · rw [hq, hl j hj, Int.zero_ediv]
    · apply b.ext_elem_iff.mpr
      intro j
      rw [hscale, hq, mul_comm]
      exact Int.ediv_mul_cancel (by
        by_cases hj : j < N
        · rw [hl j hj]
          exact dvd_zero _
        · exact hh j (Nat.le_of_not_gt hj))

private theorem factorialLevel_mk_eq_iff (N : ℕ) (p q : PDPoly ℤ 1) :
    Ideal.Quotient.mk ((pdSystem (gamma ℤ 1)).level N) p = Ideal.Quotient.mk _ q ↔
      (∀ j < N, (lineBasis ℤ).repr p j = (lineBasis ℤ).repr q j) ∧
      ∀ j ≥ N, (N.factorial : ℤ) ∣ (lineBasis ℤ).repr p j - (lineBasis ℤ).repr q j := by
  rw [Ideal.Quotient.eq, mem_factorialLevel_iff]
  simp only [map_sub, Finsupp.sub_apply, sub_eq_zero]

private theorem completionCoeff_agrees (x : (pdSystem (gamma ℤ 1)).limit)
    (N : ℕ) (p : PDPoly ℤ 1) (hp : x.val N = Ideal.Quotient.mk _ p) :
    (∀ j < N, completionCoeff x j = (lineBasis ℤ).repr p j) ∧
      ∀ j ≥ N, (N.factorial : ℤ) ∣ completionCoeff x j - (lineBasis ℤ).repr p j := by
  have hout (j : ℕ) : Ideal.Quotient.mk _ (Quotient.out (x.val (j + 1))) = x.val (j + 1) :=
    Quotient.out_eq _
  constructor
  · intro j hj
    have h := (pdSystem (gamma ℤ 1)).compat x (Nat.succ_le_of_lt hj)
    rw [hp, Ideal.Quotient.factor_mk, ← hout] at h
    exact (((factorialLevel_mk_eq_iff (j + 1) p _).mp h).1 j (Nat.lt_succ_self j)).symm
  · intro j hj
    have h := (pdSystem (gamma ℤ 1)).compat x (Nat.le_succ_of_le hj)
    rw [hp, ← hout, Ideal.Quotient.factor_mk] at h
    exact ((factorialLevel_mk_eq_iff N _ p).mp h).2 j hj

end

/-- Paper: GB worked example after Definition 2.1.4, p. 6. A polynomial
represents a completed element at level `N` exactly when its coefficients
agree below `N` and agree modulo `N!` in every higher degree. -/
theorem level_eq_iff (x : (pdSystem (gamma ℤ 1)).limit) (N : ℕ) (p : PDPoly ℤ 1) :
    x.val N = Ideal.Quotient.mk _ p ↔
      (∀ j < N, completionCoeff x j = (lineBasis ℤ).repr p j) ∧
      ∀ j ≥ N, (N.factorial : ℤ) ∣ completionCoeff x j - (lineBasis ℤ).repr p j := by
  refine ⟨completionCoeff_agrees x N p, fun h ↦ ?_⟩
  let q := Quotient.out (x.val N)
  have hq : x.val N = Ideal.Quotient.mk _ q := (Quotient.out_eq _).symm
  obtain ⟨hl, hh⟩ := completionCoeff_agrees x N q hq
  rw [hq, factorialLevel_mk_eq_iff]
  refine ⟨fun j hj ↦ (hl j hj).symm.trans (h.1 j hj), fun j hj ↦ ?_⟩
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (h.2 j hj) (hh j hj)

/-- Paper: GB worked example after Definition 2.1.4, p. 6. Coefficients of a
completed element are eventually divisible by each factorial. -/
theorem completionCoeff_decays (x : (pdSystem (gamma ℤ 1)).limit) :
    Decays (completionCoeff x) := by
  apply (decays_iff _).mpr
  intro N
  let p := Quotient.out (x.val N)
  have hp : x.val N = Ideal.Quotient.mk _ p := (Quotient.out_eq _).symm
  obtain ⟨hl, hh⟩ := (level_eq_iff x N p).mp hp
  let s := ((lineBasis ℤ).repr p).support
  apply (printable_iff _ N).mpr
  refine ⟨(lineBasis ℤ).repr p, ⟨s.sup id + 1, fun j hj ↦ ?_⟩, fun j hj ↦ (hl j hj).symm, hh⟩
  apply Finsupp.notMem_support_iff.mp
  intro hjs
  have hle : j ≤ s.sup id := Finset.le_sup (f := id) hjs
  omega

section

private theorem exists_polynomial_approximation {a : ℕ → ℤ} (ha : Decays a) (N : ℕ) :
    ∃ p : PDPoly ℤ 1, (∀ j < N, (lineBasis ℤ).repr p j = a j) ∧
      ∀ j ≥ N, (N.factorial : ℤ) ∣ a j - (lineBasis ℤ).repr p j := by
  obtain ⟨b, ⟨k, hk⟩, hl, hh⟩ := (printable_iff a N).mp ((decays_iff a).mp ha N)
  let v := Finsupp.onFinset (Finset.range k) b (fun j h ↦
    Finset.mem_range.mpr (lt_of_not_ge (fun hj ↦ h (hk j hj))))
  refine ⟨(lineBasis ℤ).repr.symm v, ?_⟩
  simpa only [LinearEquiv.apply_symm_apply, v, Finsupp.onFinset_apply] using And.intro hl hh

private theorem approximation_step {a : ℕ → ℤ} {p q : PDPoly ℤ 1} (N : ℕ)
    (hp : (∀ j < N, (lineBasis ℤ).repr p j = a j) ∧
      ∀ j ≥ N, (N.factorial : ℤ) ∣ a j - (lineBasis ℤ).repr p j)
    (hq : (∀ j < N + 1, (lineBasis ℤ).repr q j = a j) ∧
      ∀ j ≥ N + 1, ((N + 1).factorial : ℤ) ∣ a j - (lineBasis ℤ).repr q j) :
    (pdSystem (gamma ℤ 1)).step N (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ p := by
  rw [System.step, Ideal.Quotient.factor_mk, factorialLevel_mk_eq_iff]
  refine ⟨fun j hj ↦ (hq.1 j (Nat.lt_succ_of_lt hj)).trans (hp.1 j hj).symm, fun j hj ↦ ?_⟩
  have hq' : (N.factorial : ℤ) ∣ a j - (lineBasis ℤ).repr q j := by
    by_cases h : j < N + 1
    · rw [hq.1 j h, sub_self]
      exact dvd_zero _
    · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial (Nat.le_succ N)))
        (hq.2 j (Nat.le_of_not_gt h))
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (hp.2 j hj) hq'

end

/-- Paper: GB worked example after Definition 2.1.4, p. 6. Every decaying
coefficient sequence comes from a unique compatible family of residue classes. -/
theorem completionCoeff_bijective :
    Function.Bijective (fun x : (pdSystem (gamma ℤ 1)).limit ↦
      (⟨completionCoeff x, completionCoeff_decays x⟩ : {a : ℕ → ℤ // Decays a})) := by
  constructor
  · intro x y e
    have h : completionCoeff x = completionCoeff y := congrArg Subtype.val e
    apply Subtype.ext
    funext N
    let p := Quotient.out (y.val N)
    have hy : y.val N = Ideal.Quotient.mk _ p := (Quotient.out_eq _).symm
    rw [hy]
    exact (level_eq_iff x N p).mpr (h.symm ▸ (level_eq_iff y N p).mp hy)
  · rintro ⟨a, ha⟩
    classical
    choose p hp using exists_polynomial_approximation ha
    let F := pdSystem (gamma ℤ 1)
    let x : F.limit := ⟨fun N ↦ Ideal.Quotient.mk _ (p N), by
      show (fun N ↦ Ideal.Quotient.mk (F.level N) (p N)) ∈ TauCeti.ringTowerLimit F.step
      rw [TauCeti.mem_ringTowerLimit]
      exact fun N ↦ approximation_step N (hp N) (hp (N + 1))⟩
    refine ⟨x, Subtype.ext (funext fun j ↦ ?_)⟩
    have h := (level_eq_iff x (j + 1) (p (j + 1))).mp rfl
    exact (h.1 j (Nat.lt_succ_self j)).trans ((hp (j + 1)).1 j (Nat.lt_succ_self j))

/-- Paper: GB worked example after Definition 2.1.4, p. 6. Coefficient
expansion identifies the factorial completion of the integral divided power
line with the sequences satisfying the factorial divisibility test. -/
def completionEquiv : (pdSystem (gamma ℤ 1)).limit ≃ {a : ℕ → ℤ // Decays a} :=
  Equiv.ofBijective _ completionCoeff_bijective

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The sequence
assigned to a completed element consists of its exact coefficients. -/
theorem completionEquiv_apply (x : (pdSystem (gamma ℤ 1)).limit) :
    (completionEquiv x).val = completionCoeff x := by
  rfl

/-- Paper: GB worked example after Definition 2.1.4, p. 6. A polynomial
embedded in the completion retains all its divided monomial coefficients. -/
theorem completionEquiv_of (p : PDPoly ℤ 1) (j : ℕ) :
    (completionEquiv ((pdSystem (gamma ℤ 1)).of p)).val j = (lineBasis ℤ).repr p j := by
  rw [completionEquiv_apply]
  exact ((level_eq_iff _ (j + 1) p).mp rfl).1 j (Nat.lt_succ_self j)

/-- Paper: GB worked example after Definition 2.1.4, p. 6. The series with
coefficient `j!` in degree `j` gives a nonzero element of the completion. -/
theorem exists_factorial_series :
    ∃ x : (pdSystem (gamma ℤ 1)).limit, x ≠ 0 ∧
      (completionEquiv x).val = fun j ↦ (j.factorial : ℤ) := by
  obtain ⟨x, hx⟩ := completionEquiv.surjective ⟨_, factorial_decays⟩
  have hcoeff (j : ℕ) : (completionEquiv x).val j = (j.factorial : ℤ) :=
    congrArg (fun a : {a : ℕ → ℤ // Decays a} ↦ a.val j) hx
  refine ⟨x, fun hz ↦ ?_, funext hcoeff⟩
  have h0 := hcoeff 0
  rw [hz, ← map_zero (pdSystem (gamma ℤ 1)).of, completionEquiv_of] at h0
  exact zero_ne_one (by simpa only [map_zero, Finsupp.zero_apply, Nat.factorial_zero,
    Nat.cast_one] using h0)

end Line
end Masullo
