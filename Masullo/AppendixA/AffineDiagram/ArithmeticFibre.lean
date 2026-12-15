module

public import Masullo.AppendixA.AffineDiagram.OrdinaryDeRham
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Masullo.AppendixA.AffineDiagram.ArithmeticFibre_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, pp. 46–48: Lemma 4.2.8, Definition 4.2.9 and Lemma 4.2.10.

The ordinary evaluation `e_{p,m,σ} : J_{p,m}(P_σ, I_σ) → D_{p,m}(R)[1/p]` of the primewise graph
complex, the arithmetic fiber
`F_m(σ) = fib((D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ) → W_m(R))` of a string, and its strict functoriality
on the category of strings. Its identification with `L_m(R, g) = q-Ω^•_{R,g}/hᵐ` at the last
object (Lemma 4.2.11), the compatibility of Lemmas 4.2.8 and 4.2.10 with reduction in `m`, and
the transition maps `F_{m+1} → F_m` are in `Sec4l`.

Mapping fibers are modeled by Mathlib's mapping cocones `CochainComplex.mappingCocone φ`, which are
by definition the shifted mapping cones `cone(φ)[−1]` of `ℤ`-indexed complexes, as in the printed
proof of Lemma 4.2.10; `ℕ`-indexed complexes are extended by zero.

Deviation (whole file): the printed Lemma 4.2.10 also produces a functor of `∞`-categories
`N𝒟 → N Ch(S_m) → D_∞(S_m)`. The derived `∞`-category is not available, so we record the strict
functor `𝒟 → Ch(S_m)` (which carries all the coherence data) and its composite with the
localization `Ch(S_m) → D(S_m)` to the derived (homotopy) category. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h)
open Masullo.ADI.Primewise
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Lemma 4.2.8: ordinary evaluation at a prime -/

section Evaluation

open scoped Classical

variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

/-- Paper: Complete Lemma A.4.2.9, p. 514. The primewise graph complex `E_{p,m}(σ) = J_{p,m}(P_σ, I_σ)` of
(4.2.12). -/
@[expose] def primeComplex (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} S) ℕ :=
  hPrecComplex p (idealAt Ch p σ hσ) m

/-- Paper: Complete Lemma A.4.2.9, p. 514. The polynomial form `b · dx_J` of the graph in `J_{p,m}(P_σ, I_σ)`,
for `b ∈ P_σ` over `S` and an increasing list `J` of variables of `P_σ`. -/
@[expose] def polyForm (σ : Str) (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ)) : (primeComplex Ch p m σ hσ).X r :=
  (fun K ↦ if K = J then
    (rectSystem p (envelopeAlg p (idealAt Ch p σ hσ)) m).of
      (algebraMap Pₚ[vars Ch σ hσ] (envelopeAlg p (idealAt Ch p σ hσ)) (toSp p _ b)) else 0 :
    (Fin r ↪o Fin (vars Ch σ hσ)) → envelopeHPrec p (idealAt Ch p σ hσ) m)

/-- Paper: Complete Lemma A.4.2.9, p. 514. Ordinary evaluation of a coefficient on the wedge `dx_J` under
the graph augmentation `P_σ → R = t(σ)` at precision `hᵐ`:
`c ↦ ε_σ(c) · dε_σ(x_{J₁}) ∧ ⋯ ∧ dε_σ(x_{J_r})`. -/
@[expose] def evalForm (σ : Str) (hσ : SpecialNonempty (last.obj σ)) {r : ℕ}
    (J : Fin r ↪o Fin (vars Ch σ hσ)) :
    Rm P[vars Ch σ hσ] m →ₗ[ℤ] ((dFunctor m).obj (last.obj σ)).X r :=
  AddMonoidHom.toIntLinearMap
    (((LinearMap.toSpanSingleton (Rm (last.obj σ).ring m)
        (⋀[Rm (last.obj σ).ring m]^r (Ω[Rm (last.obj σ).ring m⁄Sm m]))
        (exteriorPower.ιMulti (Rm (last.obj σ).ring m) r fun k ↦
          KaehlerDifferential.D (Sm m) (Rm (last.obj σ).ring m)
            (rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (J k)))))).toAddMonoidHom.comp
      (rmMap (aug Ch σ hσ) m).toRingHom.toAddMonoidHom :
      Rm P[vars Ch σ hσ] m →+ ((dFunctor m).obj (last.obj σ)).X r))

/-- Paper: Complete Lemma A.4.2.9, p. 514. The `p`-adic topology on the target: `x ↦ x` modulo `pⁿ`
vanishes. Used to state continuity of the integral part of `e_{p,m,σ}`. -/
@[expose] def IsContinuousEval (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (e : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ))) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∀ (r : ℕ) (x : (primeComplex Ch p m σ hσ).X r),
    (∀ J, hPrecToRect p (idealAt Ch p σ hσ) m a (x J) = 0) →
      (e.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
        (⋀[Rm (last.obj σ).ring m]^r (Ω[Rm (last.obj σ).ring m⁄Sm m]))).val n = 0

/-- Paper: Complete Lemma A.4.2.9, p. 514, display (A.4.2.9). For the graph `(P_σ, I_σ)` of a string with last
algebra `R` and each prime `p` there is a continuous cochain map
`e_{p,m,σ} : J_{p,m}(P_σ, I_σ) → D_{p,m}(R)[1/p]` which on polynomial forms applies `T_J⁻¹` in
the given exterior components and then evaluates coefficients and ordinary differentials under
`P_σ → R`. Its denominators are a power `pᵏ` with `k = 0` for `p > m`, and `pᵏ e_{p,m,σ}` is
continuous into `D_{p,m}(R)`.
Deviation: `D_{p,m}(R)[1/p]` is written `D_{p,m}(R) ⊗_ℤ ℚ`, the same module since the integers
prime to `p` act invertibly on the `p`-completion; the map is recorded through restriction of
scalars to `S`. The printed statement asserts only existence; the characterization on
polynomial forms is the construction in the printed proof, and with continuity it determines
the map: it is unique because polynomial forms span `J_{p,m}(P_σ, I_σ)` up to the denominators
`n · φʲ(d)` of the divided powers, which `S`-linearity clears in the `ℤ`-torsion-free target, and
continuity extends this to the completion. On a polynomial form `b · dx_J` we write
`T_J⁻¹(b̄) = c_m⁻¹ · y` with `y` integral, using the uniform denominator `c_m = taylorDenom m` of
(4.2.19) (`taylorDenom_clears`); since `P_σ/hᵐ` is `ℤ`-torsion-free, `y` is unique. -/
theorem exists_evalP (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! e : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (last.obj σ))),
      (∀ (r : ℕ) (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ)) (y : Rm P[vars Ch σ hσ] m),
        rmLocOf _ m y = (taylorDenom m : RmLoc P[vars Ch σ hσ] m) *
          taylorSetInv (Graph.identityChart (vars Ch σ hσ)) m J (rmLocOf _ m (rmMk _ m b)) →
        e.f r (polyForm Ch p m σ hσ b J) =
          (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
            (evalForm Ch m σ hσ J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
      ∃ k : ℕ, (m < p.val → k = 0) ∧
        ∃ e' : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
          (((p.val ^ k : ℕ) : ℤ) • e = e' ≫ (resC m).map (ratUnitC m _)) ∧
            IsContinuousEval Ch p m σ hσ e' := by
  sorry

/-- Paper: Complete Lemma A.4.2.9, p. 514, display (A.4.2.9). The ordinary evaluation `e_{p,m,σ}`. -/
def evalP (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    primeComplex Ch p m σ hσ ⟶ (resC m).obj ((ratCC m).obj ((dpFunctor m p).obj (last.obj σ))) :=
  (exists_evalP Ch p m σ hσ).exists.choose

/-- Paper: Complete Lemma A.4.2.9, p. 514. `evalP` is `T_J⁻¹` followed by ordinary evaluation on polynomial
forms, and has bounded `p`-power denominators with continuous integral part, integral for
`p > m`. -/
theorem evalP_spec (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (∀ (r : ℕ) (b : P[vars Ch σ hσ]) (J : Fin r ↪o Fin (vars Ch σ hσ)) (y : Rm P[vars Ch σ hσ] m),
      rmLocOf _ m y = (taylorDenom m : RmLoc P[vars Ch σ hσ] m) *
        taylorSetInv (Graph.identityChart (vars Ch σ hσ)) m J (rmLocOf _ m (rmMk _ m b)) →
      (evalP Ch p m σ hσ).f r (polyForm Ch p m σ hσ b J) =
        (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
          (evalForm Ch m σ hσ J y ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
    ∃ k : ℕ, (m < p.val → k = 0) ∧
      ∃ e' : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
        (((p.val ^ k : ℕ) : ℤ) • evalP Ch p m σ hσ = e' ≫ (resC m).map (ratUnitC m _)) ∧
          IsContinuousEval Ch p m σ hσ e' :=
  (exists_evalP Ch p m σ hσ).exists.choose_spec

/-- Paper: Complete Lemma A.4.2.9, p. 514. The denominators are bounded at fixed precision `m`: one positive
integer `N`, depending only on `m`, clears the denominators of `e_{p,m,σ}` for every string and
every prime simultaneously. This is the bound needed to take the product over all primes before
tensoring with `ℚ` in (4.2.13). -/
theorem evalP_bounded : ∃ N : ℕ, 0 < N ∧ ∀ (σ : Str) (hσ : SpecialNonempty (last.obj σ))
    (p : Nat.Primes), ∃ e' : primeComplex Ch p m σ hσ ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
      ((N : ℤ) • evalP Ch p m σ hσ = e' ≫ (resC m).map (ratUnitC m _)) := by
  sorry

/-- Paper: Complete Lemma A.4.2.9, p. 514. The evaluations commute with the face inclusions of (A.4.2.5):
`e_{p,m,σ} ∘ ι_* = D_{p,m}(f_{i_a b}) ∘ e_{p,m,τ}`. -/
theorem evalP_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceHPrecStr Ch p m ι hσ ≫ evalP Ch p m σ hσ =
      evalP Ch p m τ (specialNonempty_face ι hσ) ≫
        (resC m).map ((ratCC m).map ((dpFunctor m p).map (last.map ι))) := by
  sorry

section Sec4kWitness

private theorem sec4k_of_tmul_ne_zero {m' : ℕ} (p' : Nat.Primes) (M : ModuleCat.{0} (Sm m'))
    (ω : M) (lam : M →+ ℤ) (hlam : lam ω = 1) :
    ((AdicCompletion.of (Ideal.span {((p'.val : ℕ) : Sm m')}) M ω) ⊗ₜ[ℤ] (1 : ℚ) :
      AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m')}) M ⊗[ℤ] ℚ) ≠ 0 := by
  intro h0
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] (AdicCompletion.of (Ideal.span {((p'.val : ℕ) : Sm m')}) M ω) = 0 := by
    have h := congrArg (TensorProduct.comm ℤ _ _) h0
    rwa [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (AdicCompletion (Ideal.span {((p'.val : ℕ) : Sm m')}) M) 1)).1 h1
  have hn : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hs' : AdicCompletion.of (Ideal.span {((p'.val : ℕ) : Sm m')}) M ((s : ℤ) • ω) = 0 := by
    rw [map_zsmul]
    exact hs
  have hdvd : ∀ k : ℕ, ((p'.val ^ k : ℕ) : ℤ) ∣ (s : ℤ) := by
    intro k
    have hk := congrArg (AdicCompletion.eval _ _ k) hs'
    rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hk
    obtain ⟨y, -, hy⟩ := hk
    have h2 := congrArg lam hy
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_zsmul, hlam] at h2
    rw [nsmul_eq_mul, smul_eq_mul, mul_one] at h2
    exact ⟨lam y, h2.symm⟩
  have h3 := Int.natAbs_dvd_natAbs.2 (hdvd (s : ℤ).natAbs)
  rw [Int.natAbs_natCast] at h3
  have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hn) h3
  have h5 := Nat.lt_pow_self (n := (s : ℤ).natAbs) p'.prop.one_lt
  omega

private theorem sec4k_line_eval : ∃ φ : P[1] →+* ℤ, hIdeal P[1] ≤ RingHom.ker φ := by
  refine ⟨MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (RingHom.id ℤ) 1) (fun _ ↦ 0), ?_⟩
  rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  simp [Masullo.ADII.h, MvPolynomial.algebraMap_eq]

private theorem sec4k_line_special : Nontrivial (P[1] ⧸ hIdeal P[1]) := by
  obtain ⟨φ, hφ⟩ := sec4k_line_eval
  rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one]
  intro h1
  have h0 := hφ h1
  rw [RingHom.mem_ker, map_one] at h0
  exact one_ne_zero h0

private theorem sec4k_line_lam : ∃ lam : (⋀[Rm P[1] 1]^0 (Ω[Rm P[1] 1⁄Sm 1])) →+ ℤ,
    ∀ f, lam (exteriorPower.ιMulti (Rm P[1] 1) 0 f) = 1 := by
  obtain ⟨φ, hφ⟩ := sec4k_line_eval
  let φ' : Rm P[1] 1 →+* ℤ := Ideal.Quotient.lift (hIdeal P[1] ^ 1) φ
    (fun a ha ↦ hφ (by rwa [pow_one] at ha))
  refine ⟨φ'.toAddMonoidHom.comp
    (exteriorPower.zeroEquiv (Rm P[1] 1) (Ω[Rm P[1] 1⁄Sm 1])).toLinearMap.toAddMonoidHom,
    fun f ↦ ?_⟩
  show φ' (exteriorPower.zeroEquiv (Rm P[1] 1) (Ω[Rm P[1] 1⁄Sm 1])
    (exteriorPower.ιMulti (Rm P[1] 1) 0 f)) = 1
  rw [exteriorPower.zeroEquiv_ιMulti, map_one]

end Sec4kWitness

/-- Paper: Complete Lemma A.4.2.9, p. 514. Non-vacuity: on the identity edge of the polynomial line at
precision `h` the evaluation is nonzero in degree zero (it sends the constant `1` to `1`). -/
theorem evalP_witness : ∃ (R : AffObj) (hR : SpecialNonempty (last.obj (ofHom (𝟙 R)))),
    (evalP Ch p 1 (ofHom (𝟙 R)) hR).f 0 (polyForm Ch p 1 (ofHom (𝟙 R)) hR 1 OrderEmbedding.ofIsEmpty) ≠ 0 := by
  let R : AffObj := ⟨CommAlgCat.of S P[1], ⟨1, ⟨Graph.identityChart 1⟩⟩⟩
  have hR : SpecialNonempty (last.obj (ofHom (𝟙 R))) := sec4k_line_special
  refine ⟨R, hR, ?_⟩
  generalize (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin (vars Ch (ofHom (𝟙 R)) hR)) = J
  have hy : rmLocOf P[vars Ch (ofHom (𝟙 R)) hR] 1 1 =
      (taylorDenom 1 : RmLoc P[vars Ch (ofHom (𝟙 R)) hR] 1) *
        taylorSetInv (Graph.identityChart (vars Ch (ofHom (𝟙 R)) hR)) 1 J
          (rmLocOf _ 1 (rmMk _ 1 1)) := by
    simp [taylorDenom, taylorSetInv]
  rw [(evalP_spec Ch p 1 (ofHom (𝟙 R)) hR).1 0 1 J 1 hy]
  obtain ⟨lam, hlam⟩ := sec4k_line_lam
  have hq : ((taylorDenom 1 : ℕ) : ℚ)⁻¹ = 1 := by simp [taylorDenom]
  rw [hq]
  have hω : evalForm Ch 1 (ofHom (𝟙 R)) hR J 1 =
      LinearMap.toSpanSingleton (Rm P[1] 1) (⋀[Rm P[1] 1]^0 (Ω[Rm P[1] 1⁄Sm 1]))
        (exteriorPower.ιMulti (Rm P[1] 1) 0 fun k ↦ KaehlerDifferential.D (Sm 1) (Rm P[1] 1)
          (rmMap (aug Ch (ofHom (𝟙 R)) hR) 1 (rmMk _ 1 (MvPolynomial.X (J k)))))
        (rmMap (aug Ch (ofHom (𝟙 R)) hR) 1 1) := rfl
  refine sec4k_of_tmul_ne_zero p (((dFunctor 1).obj (last.obj (ofHom (𝟙 R)))).X 0)
    (evalForm Ch 1 (ofHom (𝟙 R)) hR J 1) lam ?_
  rw [hω, map_one]
  refine Eq.trans (congrArg lam ?_) (hlam fun k ↦ KaehlerDifferential.D (Sm 1) (Rm P[1] 1)
    (rmMap (aug Ch (ofHom (𝟙 R)) hR) 1 (rmMk _ 1 (MvPolynomial.X (J k)))))
  exact one_smul (Rm P[1] 1) _

end Evaluation



/-! ### Definition 4.2.9: the arithmetic complex of a string -/

section Fiber

variable (m : ℕ)

/-- Paper: Complete Definition A.4.2.10, p. 516. Extension by zero of `ℕ`-indexed complexes of `S_m`-modules
to `ℤ`-indexed complexes. -/
@[expose] def extZ : CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor _

/-- Extension by zero is additive. -/
instance instExtZAdditiveSec4k : (extZ m).Additive :=
  inferInstanceAs (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} (Sm m))).Additive

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.12). `∏_p D_{p,m}(R)`, the product over all
primes, taken before rationalization. -/
@[expose] def prodD (R : AffObj) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  ∏ᶜ fun p : Nat.Primes ↦ (dpFunctor m p).obj R

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.12). `W_m(R) = (∏_p D_{p,m}(R)) ⊗_ℤ ℚ`;
rationalization is taken after forming the product. -/
@[expose] def wComplex (R : AffObj) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (ratCC m).obj (prodD m R)

/-- Paper: Complete Definition A.4.2.10, p. 516. The map `D_m(R) ⊗ ℚ → W_m(R)` induced by the diagonal map
to the completions. -/
@[expose] def diagW (R : AffObj) : (ratCC m).obj ((dFunctor m).obj R) ⟶ wComplex m R :=
  (ratCC m).map (Pi.lift fun p ↦ pUnitC m p ((dFunctor m).obj R))

/-- Paper: Complete Definition A.4.2.10, p. 516. The unit `K → S_m ⊗_S K` of extension of scalars, as a map
of complexes of `S`-modules. -/
@[expose] def toSmUnitC (K : CochainComplex (ModuleCat.{0} S) ℕ) : K ⟶ (resC m).obj ((toSmC m).obj K) where
  f r := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.app (K.X r)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality (K.d i j)).symm

section Sec4kTranspose

/-- Transposition under extension/restriction of scalars along `S → S_m`, termwise on complexes. -/
private theorem sec4k_transpose_unique (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (g : K ⟶ (resC m).obj L) :
    ∃! e : (toSmC m).obj K ⟶ L, toSmUnitC m K ≫ (resC m).map e = g := by
  refine ⟨{ f := fun r ↦ ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv
      (K.X r) (L.X r)).symm (g.f r), comm' := ?_ }, ?_, ?_⟩
  · intro i j _
    have h1 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_left_symm
      (K.d i j) (g.f j)
    have h2 := (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_naturality_right_symm
      (g.f i) (L.d i j)
    have h3 : g.f i ≫ (ModuleCat.restrictScalars (algebraMap S (Sm m))).map (L.d i j) =
        K.d i j ≫ g.f j := g.comm i j
    exact (h2.symm.trans (congrArg _ h3)).trans h1
  · ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro e' he'
    ext r : 1
    have h : (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv _ _ (e'.f r) =
        g.f r :=
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).homEquiv_unit _ _ _).trans
        (HomologicalComplex.congr_hom he' r)
    exact (Equiv.eq_symm_apply _).2 h

end Sec4kTranspose

variable (Ch : Choices)

/-- Paper: Complete Definition A.4.2.10, p. 516. The evaluation `e_{p,m,σ}` as a map of complexes of
`S_m`-modules out of `S_m ⊗_S E_{p,m}(σ)`: the transpose of `evalP` under extension of scalars. -/
theorem exists_evalSm (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! e : (toSmC m).obj (primeComplex Ch p m σ hσ) ⟶ (ratCC m).obj ((dpFunctor m p).obj (last.obj σ)),
      toSmUnitC m _ ≫ (resC m).map e = evalP Ch p m σ hσ :=
  sec4k_transpose_unique m _ _ (evalP Ch p m σ hσ)

/-- Paper: Complete Definition A.4.2.10, p. 516. `e_{p,m,σ}` over `S_m`. -/
def evalSm (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (toSmC m).obj (primeComplex Ch p m σ hσ) ⟶ (ratCC m).obj ((dpFunctor m p).obj (last.obj σ)) :=
  (exists_evalSm m Ch p σ hσ).exists.choose

/-- Paper: Complete Definition A.4.2.10, p. 516. `evalSm` is the transpose of `evalP`. -/
theorem evalSm_spec (p : Nat.Primes) (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    toSmUnitC m _ ≫ (resC m).map (evalSm m Ch p σ hσ) = evalP Ch p m σ hσ :=
  (exists_evalSm m Ch p σ hσ).exists.choose_spec

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.12). `∏_p E_{p,m}(σ)`. -/
@[expose] def prodE (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  ∏ᶜ fun p : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch p m σ hσ)

section Sec4kIntegralForms

/-- Reduction modulo `hᵐ` is base change from `S` to `S_m`. -/
private theorem sec4k_rm_pushout (A : Type) [CommRing A] [Algebra S A] (m : ℕ)
    [Algebra A (Rm A m)] [IsScalarTower S A (Rm A m)] [IsScalarTower S (Sm m) (Rm A m)]
    (hA : algebraMap A (Rm A m) = (rmMk A m).toRingHom) :
    Algebra.IsPushout S (Sm m) A (Rm A m) := by
  let I : Ideal S := Ideal.span {h ^ m}
  let J : Ideal A := hIdeal A ^ m
  have hJ : (I • (⊤ : Submodule S A)) = J.restrictScalars S := by
    rw [Ideal.smul_top_eq_map]
    congr 1
    simp only [I, J, hIdeal, Ideal.map_span, Set.image_singleton, map_pow,
      Ideal.span_singleton_pow]
  let e : Sm m ⊗[S] A ≃ₗ[S] Rm A m :=
    (TensorProduct.quotTensorEquivQuotSMul A I).trans
      ((Submodule.quotEquivOfEq _ _ hJ).trans (Submodule.Quotient.restrictScalarsEquiv S J))
  refine ⟨IsBaseChange.of_equiv
    (e.extendScalarsOfSurjective («S» := Sm m) (algebraMap_Sm_surjective m)) (fun x ↦ ?_)⟩
  change e (1 ⊗ₜ x) = algebraMap A (Rm A m) x
  rw [hA]
  change (Submodule.Quotient.restrictScalarsEquiv S J)
    (Submodule.quotEquivOfEq _ _ hJ
      (TensorProduct.quotTensorEquivQuotSMul A I ((1 : S ⧸ I) ⊗ₜ x))) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk]
  rfl

/-- The exterior powers of differentials at precision `hᵐ` are torsion-free over `ℤ`. -/
private theorem sec4k_forms_torsionFree (A : AffObj) (m r : ℕ) :
    Module.IsTorsionFree ℤ (⋀[Rm A.ring m]^r (Ω[Rm A.ring m⁄Sm m])) := by
  obtain ⟨d, ⟨g⟩⟩ := A.admits
  let P := MvPolynomial (Fin d) S
  let B := Rm A.ring m
  let : Algebra P A.ring := g.map.toRingHom.toAlgebra
  let : IsScalarTower S P A.ring := IsScalarTower.of_algHom g.map
  let : Algebra.Etale P A.ring := g.etale.toAlgebra
  let : Algebra A.ring B := (rmMk A.ring m).toRingHom.toAlgebra
  let : IsScalarTower S A.ring B := IsScalarTower.of_algHom (rmMk A.ring m)
  let : IsScalarTower S (Sm m) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsPushout S (Sm m) A.ring B := sec4k_rm_pushout A.ring m rfl
  let : Algebra.Smooth S A.ring := g.smooth
  have : Module.Flat (Sm m) B := Module.Flat.isBaseChange S (Sm m) A.ring B Algebra.IsPushout.out
  have hm : (h ^ m : S).Monic := (Polynomial.monic_X_sub_C (1 : ℤ)).pow m
  have : Module.Free ℤ (Sm m) := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  have : Module.Flat ℤ B := Module.Flat.trans ℤ (Sm m) B
  let b := ((KaehlerDifferential.mvPolynomialBasis S (Fin d)).baseChange A.ring).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S P A.ring)
  let b' := (b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquiv S (Sm m) A.ring B)
  have : Module.Free B (⋀[B]^r (Ω[B⁄Sm m])) := Module.Free.of_basis (b'.exteriorPower r)
  have : Module.Flat ℤ (⋀[B]^r (Ω[B⁄Sm m])) := Module.Flat.trans ℤ B _
  infer_instance

end Sec4kIntegralForms

section Sec4kCompletion

open Submodule

private theorem sec4k_completion_prime_eq_zero {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) (q : ℕ) (hq : q.Prime)
    (x : AdicCompletion (Ideal.span {(p.val : R)}) M) (hx : q • x = 0) : x = 0 := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hmem (n : ℕ) (x : M) : x ∈ (I ^ n • ⊤ : Submodule R M) ↔
      ∃ y : M, p.val ^ n • y = x := by
    simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  apply AdicCompletion.ext
  intro n
  have he (k : ℕ) : q • AdicCompletion.eval I M k x = 0 := by rw [← map_nsmul, hx, map_zero]
  by_cases hqp : q = p.val
  · -- A residue killed by p at precision n + 1 vanishes at precision n.
    subst q
    obtain ⟨y, hy⟩ := (I ^ (n + 1) • (⊤ : Submodule R M)).mkQ_surjective
      (AdicCompletion.eval I M (n + 1) x)
    have hy' : p.val • y ∈ (I ^ (n + 1) • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, hy]
      exact he _
    obtain ⟨z, hz⟩ := (hmem (n + 1) _).1 hy'
    have hz' : p.val ^ n • z = y := by
      have : HasUniqueDiv M := HasUniqueDiv.of_isTorsionFree ℤ M
      apply nsmul_right_injective p.prop.ne_zero
      simpa only [pow_succ', mul_smul] using hz
    have hy0 : (I ^ n • (⊤ : Submodule R M)).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨z, hz'⟩)
    have htransition := congrArg (AdicCompletion.transitionMap I M (Nat.le_succ n)) hy
    simp only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] at htransition
    exact htransition.symm.trans hy0
  · -- A prime distinct from p is invertible on each residue module by Bézout.
    have hc : q.Coprime (p.val ^ n) :=
      p.prop.coprime_pow_of_not_dvd (fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq p.prop hq).1 hd).symm)
    obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule R M)).mkQ_surjective (AdicCompletion.eval I M n x)
    have hp0 : p.val ^ n • AdicCompletion.eval I M n x = 0 := by
      rw [← hy, ← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n _).2 ⟨y, rfl⟩)
    have hb := Nat.gcd_eq_gcd_ab q (p.val ^ n)
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    have hv := congrArg (fun a : ℤ ↦ a • AdicCompletion.eval I M n x) hb
    rw [one_smul, add_smul, mul_comm (q : ℤ), mul_smul, mul_comm ((p.val ^ n : ℕ) : ℤ),
      mul_smul, natCast_zsmul, natCast_zsmul, he, hp0, smul_zero, smul_zero, add_zero] at hv
    exact hv

/-- Completion at a prime preserves integer torsion-freeness. -/
private theorem sec4k_completion_torsionFree {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.IsTorsionFree ℤ M] (p : Nat.Primes) :
    Module.IsTorsionFree ℤ (AdicCompletion (Ideal.span {(p.val : R)}) M) := by
  let I : Ideal R := Ideal.span {(p.val : R)}
  have hnat (q : ℕ) : q ≠ 0 → Function.Injective (q • · : AdicCompletion I M → AdicCompletion I M) := by
    induction q using Nat.recOnMul with
    | zero => exact fun hn ↦ (hn rfl).elim
    | one =>
        intro _ x y hxy
        simpa only [one_nsmul] using hxy
    | prime q hq =>
        exact fun _ ↦ IsSMulRegular.of_right_eq_zero_of_smul (sec4k_completion_prime_eq_zero p q hq)
    | mul a b ha hb =>
        intro hab x y hxy
        apply hb (right_ne_zero_of_mul hab)
        apply ha (left_ne_zero_of_mul hab)
        simpa only [mul_smul] using hxy
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (hnat a.natAbs (Int.natAbs_ne_zero.mpr ha) ?_)
  have hx' : a.natAbs • x = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
    · rwa [← h]
    · rwa [h, neg_smul, neg_eq_zero] at hx
  exact hx'.trans (nsmul_zero _).symm

end Sec4kCompletion

section Sec4kRationalProduct

private theorem sec4k_rat_unit_injective (m : ℕ) (M : ModuleCat.{0} (Sm m))
    [Module.IsTorsionFree ℤ M] (x : M) (hx : (ratUnit m).app M x = 0) : x = 0 := by
  change x ⊗ₜ[ℤ] (1 : ℚ) = (0 : M ⊗[ℤ] ℚ) at hx
  have h := congrArg (TensorProduct.comm ℤ M ℚ) hx
  rw [TensorProduct.comm_tmul, map_zero] at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).1 h
  exact (smul_right_injective M (nonZeroDivisors.coe_ne_zero s)) (hs.trans (smul_zero _).symm)

/-- A common denominator reduces joint injectivity to the integral projections. -/
private theorem sec4k_rat_jointly_injective {ι : Type} (m : ℕ)
    (M : ModuleCat.{0} (Sm m)) (N : ι → ModuleCat.{0} (Sm m))
    (f : ∀ i, M ⟶ N i) (hN : ∀ i, Module.IsTorsionFree ℤ (N i))
    (hf : ∀ y : M, (∀ i, f i y = 0) → y = 0)
    (x : (ratC m).obj M) (hx : ∀ i, (ratC m).map (f i) x = 0) : x = 0 := by
  let z : M ⊗[ℤ] ℚ := x
  let c := TensorProduct.comm ℤ M ℚ
  let u := TensorProduct.mk ℤ ℚ M 1
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) u (c z)
  have hz : (s : ℤ) • z = y ⊗ₜ[ℤ] (1 : ℚ) := by
    apply c.injective
    rw [map_zsmul]
    exact hs.trans (TensorProduct.comm_tmul ℤ M ℚ y 1).symm
  have hs' : (s : ℤ) • x = (ratUnit m).app M y := hz
  have hy : y = 0 := hf y fun i ↦ by
    have := hN i
    apply sec4k_rat_unit_injective m (N i)
    have hn := congrArg (fun g : M ⟶ (ratC m).obj (N i) ↦ g y)
      ((ratUnit m).naturality (f i))
    change (ratUnit m).app (N i) (f i y) = (ratC m).map (f i) ((ratUnit m).app M y) at hn
    rw [hn, ← hs', map_zsmul, hx i, smul_zero]
  have hzero : c z = 0 := (IsLocalizedModule.smul_inj u s _ _).1 (by
    rw [smul_zero]
    exact hs.trans (hy ▸ map_zero u))
  exact c.injective (hzero.trans (map_zero c).symm)

private theorem sec4k_product_degree_jointly_injective {ι : Type} (m r : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (y : (∏ᶜ K).X r)
    (hy : ∀ i, (Pi.π K i).f r y = 0) : y = 0 := by
  let F := HomologicalComplex.eval (ModuleCat.{0} (Sm m)) (.up ℕ) r
  let cmp := piComparison F K
  have : IsIso cmp := inferInstanceAs (IsIso (piComparison F K))
  let e := ModuleCat.piIsoPi (fun i ↦ (K i).X r)
  apply (ModuleCat.mono_iff_injective (cmp ≫ e.hom)).1 inferInstance
  funext i
  have hi : cmp ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (Pi.π K i).f r := by
    rw [ModuleCat.piIsoPi_hom_ker_subtype]
    exact piComparison_comp_π F K i
  have hy' := congrArg (fun g : (∏ᶜ K).X r ⟶ (K i).X r ↦ g y) hi
  rw [map_zero, Pi.zero_apply]
  exact hy'.trans (hy i)

private theorem sec4k_rat_product_mono {ι : Type} (m : ℕ)
    (K : ι → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (hK : ∀ i r, Module.IsTorsionFree ℤ ((K i).X r)) :
    Mono (piComparison (ratCC m) K) := by
  apply HomologicalComplex.mono_of_mono_f
  intro r
  rw [ModuleCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  refine sec4k_rat_jointly_injective m ((∏ᶜ K).X r) (fun i ↦ (K i).X r)
    (fun i ↦ (Pi.π K i).f r) (fun i ↦ hK i r)
    (sec4k_product_degree_jointly_injective m r K) x (fun i ↦ ?_)
  have hi := HomologicalComplex.congr_hom (piComparison_comp_π (ratCC m) K i) r
  rw [HomologicalComplex.comp_f] at hi
  have hi' := congrArg (fun g : ((ratCC m).obj (∏ᶜ K)).X r ⟶ ((ratCC m).obj (K i)).X r ↦ g x) hi
  rw [ModuleCat.comp_apply, hx, map_zero] at hi'
  exact hi'.symm

end Sec4kRationalProduct

section Sec4kDivideEvaluation

/-- The map to the rationalized complex given in each degree by `x ↦ x ⊗ q`. -/
private def sec4k_ratUnitWith (m : ℕ) (q : ℚ) :
    𝟭 (CochainComplex (ModuleCat.{0} (Sm m)) ℕ) ⟶ ratCC m where
  app _K :=
    { f := fun _r ↦ ModuleCat.ofHom
        { toFun := fun x ↦ x ⊗ₜ[ℤ] q
          map_add' := fun x y ↦ TensorProduct.add_tmul x y q
          map_smul' := fun c x ↦ (TensorProduct.smul_tmul' c x q).symm }
      comm' := fun _ _ _ ↦ rfl }
  naturality _ _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

private theorem sec4k_clear_ratUnitWith (m : ℕ) (K : CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    {N : ℕ} (hN : 0 < N) :
    (N : ℤ) • (sec4k_ratUnitWith m (N : ℚ)⁻¹).app K = ratUnitC m K := by
  ext r x
  change (N : ℤ) • (x ⊗ₜ[ℤ] (N : ℚ)⁻¹) = x ⊗ₜ[ℤ] (1 : ℚ)
  rw [← TensorProduct.tmul_smul, zsmul_eq_mul, Int.cast_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Positive integer multiplication is injective on a rationalized abelian group. -/
private theorem sec4k_tensor_zsmul_injective (M : Type) [AddCommGroup M] {N : ℕ} (hN : 0 < N) :
    Function.Injective ((AddCommGroup.toIntModule (M := M ⊗[ℤ] ℚ)).smul (N : ℤ)) := by
  intro y z hyz
  let c := TensorProduct.comm ℤ M ℚ
  let s : nonZeroDivisors ℤ := ⟨(N : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hN.ne')⟩
  apply c.injective
  apply IsLocalizedModule.smul_injective (TensorProduct.mk ℤ ℚ M 1) s
  change (N : ℤ) • c y = (N : ℤ) • c z
  rw [← map_smul c, ← map_smul c]
  exact congrArg c ((int_smul_eq_zsmul _ _ _).trans (hyz.trans (int_smul_eq_zsmul _ _ _).symm))

end Sec4kDivideEvaluation

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.13) on p. 48. The single evaluation
`e_σ : ∏_p E_{p,m}(σ) → W_m(R)`, `(b_p)_p ↦ (e_{p,m,σ}(b_p))_p`: it exists because one integer
clears the denominators at the finitely many `p ≤ m` (Lemma 4.2.8), and it is characterized by
its components in `∏_p (D_{p,m}(R) ⊗ ℚ)`: the comparison `(∏_p D_{p,m}(R)) ⊗ ℚ → ∏_p (D_{p,m}(R) ⊗ ℚ)`
is injective because each `D_{p,m}(R)` is `ℤ`-torsion-free. -/
theorem exists_evalProd (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    ∃! e : prodE m Ch σ hσ ⟶ wComplex m (last.obj σ),
      e ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)) =
        Limits.Pi.map fun p ↦ evalSm m Ch p σ hσ := by
  obtain ⟨N, hN, hb⟩ := evalP_bounded Ch m
  choose integral hintegral using hb σ hσ
  choose t ht using fun p ↦ (sec4k_transpose_unique m _ _ (integral p)).exists
  have : (resC m).Additive := inferInstanceAs
    ((ModuleCat.restrictScalars (algebraMap S (Sm m))).mapHomologicalComplex (.up ℕ)).Additive
  have hclear (p : Nat.Primes) :
      t p ≫ ratUnitC m _ = (N : ℤ) • evalSm m Ch p σ hσ := by
    refine (sec4k_transpose_unique m _ _ ((N : ℤ) • evalP Ch p m σ hσ)).unique ?_ ?_
    · rw [Functor.map_comp, ← Category.assoc, ht p, hintegral p]
    · rw [Functor.map_zsmul, Preadditive.comp_zsmul, evalSm_spec]
  let D := fun p : Nat.Primes ↦ (dpFunctor m p).obj (last.obj σ)
  let E := fun p : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch p m σ hσ)
  let unit := sec4k_ratUnitWith m (N : ℚ)⁻¹
  let e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ D) :=
    Limits.Pi.map (f := E) (g := D) t ≫ unit.app (∏ᶜ D)
  have he : e ≫ piComparison (ratCC m) D =
      Limits.Pi.map (f := E) (g := fun p ↦ (ratCC m).obj (D p)) (fun p ↦ evalSm m Ch p σ hσ) := by
    apply Pi.hom_ext
    intro p
    have hnat : unit.app (∏ᶜ D) ≫ (ratCC m).map (Pi.π D p) =
        Pi.π D p ≫ unit.app (D p) := (unit.naturality (Pi.π D p)).symm
    simp only [e, Category.assoc, piComparison_comp_π, Limits.Pi.map_π, hnat, Limits.Pi.map_π_assoc]
    have hscaled : (N : ℤ) • (Pi.π E p ≫ t p ≫ unit.app (D p)) =
        (N : ℤ) • (Pi.π E p ≫ evalSm m Ch p σ hσ) := by
      calc
        _ = Pi.π E p ≫ t p ≫ ((N : ℤ) • unit.app (D p)) := by
          simp only [Preadditive.comp_zsmul]
        _ = _ := by
          rw [sec4k_clear_ratUnitWith m (D p) hN, hclear, Preadditive.comp_zsmul]
    ext r x
    apply sec4k_tensor_zsmul_injective ((D p).X r) hN
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hscaled r)) x
  have : Mono (piComparison (ratCC m) D) := sec4k_rat_product_mono m D fun p r ↦ by
    have : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
      sec4k_forms_torsionFree (last.obj σ) m r
    exact sec4k_completion_torsionFree p
  exact ⟨e, he, fun _ he' ↦ (cancel_mono (piComparison (ratCC m) D)).1 (he'.trans he.symm)⟩

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.13) on p. 48. The product evaluation `e_σ`. -/
def evalProd (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    prodE m Ch σ hσ ⟶ wComplex m (last.obj σ) :=
  (exists_evalProd m Ch σ hσ).exists.choose

/-- Paper: Complete Definition A.4.2.10, p. 516, display (A.4.2.13) on p. 48. `e_σ` has components `e_{p,m,σ}`. -/
theorem evalProd_spec (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    evalProd m Ch σ hσ ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)) =
      Limits.Pi.map fun p ↦ evalSm m Ch p σ hσ :=
  (exists_evalProd m Ch σ hσ).exists.choose_spec

/-- Paper: Complete Definition A.4.2.10, p. 516, display (ADI 4.2.14) on p. 48. The source
`(D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)` of the arithmetic fiber. -/
@[expose] def fiberSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (ratCC m).obj ((dFunctor m).obj (last.obj σ)) ⊞ prodE m Ch σ hσ

/-- Paper: Complete Definition A.4.2.10, p. 516, display (ADI 4.2.14) on p. 48. The difference `diag − e_σ`. -/
@[expose] def fiberMap (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiberSource m Ch σ hσ ⟶ wComplex m (last.obj σ) :=
  biprod.desc (diagW m (last.obj σ)) (-evalProd m Ch σ hσ)

/-- Paper: Complete Definition A.4.2.10, p. 516, display (ADI 4.2.14) on p. 48. The arithmetic complex
`F_m(σ) = fib(diag − e_σ)`, modeled by the mapping cocone (by definition the shifted mapping cone
`cone(diag − e_σ)[−1]`). -/
@[expose] def fiber (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  CochainComplex.mappingCocone ((extZ m).map (fiberMap m Ch σ hσ))

/-- Paper: Complete Definition A.4.2.10, p. 516. The projection from the fiber to the source
`(D_m(R) ⊗ ℚ) ⊕ ∏_p E_{p,m}(σ)`. -/
@[expose] def fiberToSource (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    fiber m Ch σ hσ ⟶ (extZ m).obj (fiberSource m Ch σ hσ) :=
  CochainComplex.mappingCocone.fst ((extZ m).map (fiberMap m Ch σ hσ))

/-- Paper: Complete Definition A.4.2.10, p. 516. Non-vacuity: for the singleton string of the polynomial line
the arithmetic fiber at precision `h` is not acyclic (it computes `L₁ = q-Ω/h`). -/
theorem fiber_witness : ∃ (R : AffObj) (hR : SpecialNonempty (last.obj (singleton R))),
    ¬ IsZero (DerivedCategory.Q.obj (fiber 1 Ch (singleton R) hR)) := by
  sorry

end Fiber

/-! ### Lemma 4.2.10: strict maps of arithmetic fibers -/

section Strict

variable (m : ℕ) (Ch : Choices)

/-- Paper: Complete Lemma A.4.2.11, p. 516. A face inclusion `ι : τ ↪ σ` acts on the source of the fiber by
ordinary pullback along the map of last algebras on the rational entry and by the maps of
primewise graphs on the primewise entries. -/
@[expose] def faceSource {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    fiberSource m Ch τ (specialNonempty_face ι hσ) ⟶ fiberSource m Ch σ hσ :=
  biprod.map ((ratCC m).map ((dFunctor m).map (last.map ι)))
    (Limits.Pi.map fun p ↦ (toSmC m).map (faceHPrecStr Ch p m ι hσ))

/-- Paper: Complete Lemma A.4.2.11, p. 516. A face inclusion acts on the common target `W_m` by the map of
last algebras. -/
@[expose] def faceW {τ σ : Str} (ι : τ ⟶ σ) :
    wComplex m (last.obj τ) ⟶ wComplex m (last.obj σ) :=
  (ratCC m).map (Limits.Pi.map fun p ↦ (dpFunctor m p).map (last.map ι))

section Sec4kFiberMapFace

private theorem sec4k_pUnitC_naturality (m : ℕ) (p : Nat.Primes)
    {K L : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : K ⟶ L) :
    pUnitC m p K ≫ ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map φ = φ ≫ pUnitC m p L := by
  ext r : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ AdicCompletion.map_of _ _ x)

private theorem sec4k_lift_map {m : ℕ} {X Y : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    {A B : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (u : ∀ p, A ⟶ X p) (v : ∀ p, B ⟶ Y p)
    (g : ∀ p, X p ⟶ Y p) (φ : A ⟶ B) (h : ∀ p, u p ≫ g p = φ ≫ v p) :
    (ratCC m).map (Pi.lift u) ≫ (ratCC m).map (Limits.Pi.map g) =
      (ratCC m).map φ ≫ (ratCC m).map (Pi.lift v) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  refine Pi.hom_ext _ _ fun p ↦ ?_
  simp [h]

private theorem sec4k_transpose_natural (m : ℕ) {K K' : CochainComplex (ModuleCat.{0} S) ℕ}
    {L L' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ} (φ : K ⟶ K') (ψ : L ⟶ L')
    (e : (toSmC m).obj K ⟶ L) (e' : (toSmC m).obj K' ⟶ L') (g : K ⟶ (resC m).obj L)
    (g' : K' ⟶ (resC m).obj L') (he : toSmUnitC m K ≫ (resC m).map e = g)
    (he' : toSmUnitC m K' ≫ (resC m).map e' = g') (hg : φ ≫ g' = g ≫ (resC m).map ψ) :
    (toSmC m).map φ ≫ e' = e ≫ ψ := by
  have hnat : toSmUnitC m K ≫ (resC m).map ((toSmC m).map φ) = φ ≫ toSmUnitC m K' := by
    ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality
      (φ.f r)).symm
  refine (sec4k_transpose_unique m _ _ (φ ≫ g')).unique ?_ ?_
  · rw [Functor.map_comp, ← Category.assoc, hnat, Category.assoc, he']
  · rw [Functor.map_comp, ← Category.assoc, he, hg]

private theorem sec4k_prod_cancel {m : ℕ}
    {X Y E E' : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (e : ∏ᶜ E ⟶ (ratCC m).obj (∏ᶜ X)) (e' : ∏ᶜ E' ⟶ (ratCC m).obj (∏ᶜ Y))
    (g : ∀ p, X p ⟶ Y p) (b : ∀ p, E p ⟶ E' p) (s : ∀ p, E p ⟶ (ratCC m).obj (X p))
    (s' : ∀ p, E' p ⟶ (ratCC m).obj (Y p))
    (he : e ≫ piComparison (ratCC m) X = Limits.Pi.map s)
    (he' : e' ≫ piComparison (ratCC m) Y = Limits.Pi.map s')
    (hs : ∀ p, b p ≫ s' p = s p ≫ (ratCC m).map (g p))
    (hmono : Mono (piComparison (ratCC m) Y)) :
    e ≫ (ratCC m).map (Limits.Pi.map g) = Limits.Pi.map b ≫ e' := by
  have hnat : (ratCC m).map (Limits.Pi.map g) ≫ piComparison (ratCC m) Y =
      piComparison (ratCC m) X ≫ Limits.Pi.map fun p ↦ (ratCC m).map (g p) := by
    refine Pi.hom_ext _ _ fun p ↦ ?_
    simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π, piComparison_comp_π_assoc,
      ← Functor.map_comp]
  rw [← cancel_mono (piComparison (ratCC m) Y), Category.assoc, Category.assoc, hnat, he',
    ← Category.assoc, he, Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
  exact congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ (hs p).symm)

private theorem sec4k_biprod_square {m : ℕ} {A A' E E' W W' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (d : A ⟶ W) (d' : A' ⟶ W') (e : E ⟶ W) (e' : E' ⟶ W') (a : A ⟶ A') (b : E ⟶ E') (w : W ⟶ W')
    (h1 : d ≫ w = a ≫ d') (h2 : e ≫ w = b ≫ e') :
    (extZ m).map (biprod.desc d (-e)) ≫ (extZ m).map w =
      (extZ m).map (biprod.map a b) ≫ (extZ m).map (biprod.desc d' (-e')) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
      biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, Preadditive.neg_comp,
      Preadditive.comp_neg, h1, h2]

/-- Compiled reduction of `fiberMap_face` (Lemma 4.2.10) to injectivity of the comparison
`(∏_p D_{p,m}(R)) ⊗ ℚ → ∏_p (D_{p,m}(R) ⊗ ℚ)` at the last algebra of `σ`. -/
private theorem sec4k_fiberMap_face_of_mono (m : ℕ) (Ch : Choices) {τ σ : Str} (ι : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ))
    (hmono : Mono (piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)))) :
    (extZ m).map (fiberMap m Ch τ (specialNonempty_face ι hσ)) ≫ (extZ m).map (faceW m ι) =
      (extZ m).map (faceSource m Ch ι hσ) ≫ (extZ m).map (fiberMap m Ch σ hσ) :=
  sec4k_biprod_square _ _ _ _ _ _ _
    (sec4k_lift_map _ _ _ _ fun p ↦
      sec4k_pUnitC_naturality m p ((dFunctor m).map (last.map ι)))
    (sec4k_prod_cancel _ _ _ _ _ _ (evalProd_spec m Ch τ (specialNonempty_face ι hσ))
      (evalProd_spec m Ch σ hσ)
      (fun p ↦ sec4k_transpose_natural m (faceHPrecStr Ch p m ι hσ)
        ((ratCC m).map ((dpFunctor m p).map (last.map ι)))
        (evalSm m Ch p τ (specialNonempty_face ι hσ)) (evalSm m Ch p σ hσ) _ _
        (evalSm_spec m Ch p τ (specialNonempty_face ι hσ)) (evalSm_spec m Ch p σ hσ)
        (evalP_face Ch p m ι hσ))
      hmono)

end Sec4kFiberMapFace

/-- Paper: Complete Lemma A.4.2.11, p. 516. Each face inclusion commutes strictly with the two arrows into
`W_m`, using Lemma 4.2.8 (`evalP_face`). -/
theorem fiberMap_face {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    (extZ m).map (fiberMap m Ch τ (specialNonempty_face ι hσ)) ≫ (extZ m).map (faceW m ι) =
      (extZ m).map (faceSource m Ch ι hσ) ≫ (extZ m).map (fiberMap m Ch σ hσ) := by
  refine sec4k_fiberMap_face_of_mono m Ch ι hσ (sec4k_rat_product_mono m _ ?_)
  intro p r
  have : Module.IsTorsionFree ℤ (((dFunctor m).obj (last.obj σ)).X r) :=
    sec4k_forms_torsionFree (last.obj σ) m r
  exact sec4k_completion_torsionFree p

/-- Paper: Complete Lemma A.4.2.11, p. 516. The cochain map of fibers `F_m(τ) → F_m(σ)` induced by a face
inclusion, by taking the shifted cone of the commutative square. -/
@[expose] def faceFiber {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    fiber m Ch τ (specialNonempty_face ι hσ) ⟶ fiber m Ch σ hσ :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
    ((extZ m).map (faceSource m Ch ι hσ)) ((extZ m).map (faceW m ι)) (fiberMap_face m Ch ι hσ))

section Sec4kFaceFiber

private theorem sec4k_cone_map_congr {m : ℕ} {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} (Sm m)) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₁ ≫ b' = a' ≫ φ₂) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm =
      CochainComplex.mappingCone.map φ₁ φ₂ a' b' comm' := by
  subst ha hb
  rfl

private theorem sec4k_biprod_map_id {m : ℕ} (X Y : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) :
    biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext' <;> simp

private theorem sec4k_biprod_map_comp {m : ℕ} {X Y X' Y' X'' Y'' : CochainComplex (ModuleCat.{0} (Sm m)) ℕ}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    biprod.map (f ≫ f') (g ≫ g') = biprod.map f g ≫ biprod.map f' g' := by
  apply biprod.hom_ext' <;> simp

private theorem sec4k_faceSource_id (m : ℕ) (Ch : Choices) (σ : Str)
    (hσ : SpecialNonempty (last.obj σ)) : faceSource m Ch (𝟙 σ) hσ = 𝟙 _ := by
  have h1 : (ratCC m).map ((dFunctor m).map (last.map (𝟙 σ))) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have h2 : (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (faceHPrecStr Ch p m (𝟙 σ) hσ)) =
      𝟙 (prodE m Ch σ hσ) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦
      (congrArg (toSmC m).map (faceHPrecStr_id Ch p m σ hσ)).trans ((toSmC m).map_id _))).trans
      Limits.Pi.map_id
  exact (congrArg₂ biprod.map h1 h2).trans (sec4k_biprod_map_id _ _)

private theorem sec4k_faceW_id (m : ℕ) (σ : Str) : faceW m (𝟙 σ) = 𝟙 _ := by
  have h : (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map (𝟙 σ))) =
      𝟙 (prodD m (last.obj σ)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])).trans Limits.Pi.map_id
  exact (congrArg (ratCC m).map h).trans ((ratCC m).map_id _)

private theorem sec4k_faceSource_comp (m : ℕ) (Ch : Choices) {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ)
    (hσ : SpecialNonempty (last.obj σ)) :
    faceSource m Ch (ι ≫ κ) hσ =
      faceSource m Ch ι (specialNonempty_face κ hσ) ≫ faceSource m Ch κ hσ := by
  have h1 : (ratCC m).map ((dFunctor m).map (last.map (ι ≫ κ))) =
      (ratCC m).map ((dFunctor m).map (last.map ι)) ≫
        (ratCC m).map ((dFunctor m).map (last.map κ)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
  have h2 : (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (faceHPrecStr Ch p m (ι ≫ κ) hσ)) =
      (Limits.Pi.map fun p : Nat.Primes ↦
        (toSmC m).map (faceHPrecStr Ch p m ι (specialNonempty_face κ hσ))) ≫
      (Limits.Pi.map fun p : Nat.Primes ↦ (toSmC m).map (faceHPrecStr Ch p m κ hσ)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦
      (congrArg (toSmC m).map (faceHPrecStr_comp Ch p m ι κ hσ)).trans
        ((toSmC m).map_comp _ _))).trans (Limits.Pi.map_comp_map _ _).symm
  exact (congrArg₂ biprod.map h1 h2).trans (sec4k_biprod_map_comp _ _ _ _)

private theorem sec4k_faceW_comp (m : ℕ) {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) :
    faceW m (ι ≫ κ) = faceW m ι ≫ faceW m κ := by
  have h : (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map (ι ≫ κ))) =
      (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map ι)) ≫
        (Limits.Pi.map fun p : Nat.Primes ↦ (dpFunctor m p).map (last.map κ)) :=
    (congrArg (fun q ↦ Limits.Pi.map q) (funext fun p ↦ by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp])).trans
      (Limits.Pi.map_comp_map _ _).symm
  exact (congrArg (ratCC m).map h).trans ((ratCC m).map_comp _ _)

end Sec4kFaceFiber

/-- Paper: Complete Lemma A.4.2.11, p. 516. The face maps of fibers respect composition on cochains. -/
theorem faceFiber_comp {ρ τ σ : Str} (ι : ρ ⟶ τ) (κ : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    faceFiber m Ch (ι ≫ κ) hσ = faceFiber m Ch ι (specialNonempty_face κ hσ) ≫ faceFiber m Ch κ hσ := by
  have ha : (extZ m).map (faceSource m Ch (ι ≫ κ) hσ) =
      (extZ m).map (faceSource m Ch ι (specialNonempty_face κ hσ)) ≫
        (extZ m).map (faceSource m Ch κ hσ) :=
    (congrArg (extZ m).map (sec4k_faceSource_comp m Ch ι κ hσ)).trans ((extZ m).map_comp _ _)
  have hb : (extZ m).map (faceW m (ι ≫ κ)) = (extZ m).map (faceW m ι) ≫ (extZ m).map (faceW m κ) :=
    (congrArg (extZ m).map (sec4k_faceW_comp m ι κ)).trans ((extZ m).map_comp _ _)
  have h := CochainComplex.mappingCone.map_comp _ _ _ _ _
    (fiberMap_face m Ch ι (specialNonempty_face κ hσ)) _ _ (fiberMap_face m Ch κ hσ)
  exact (congrArg (shiftFunctor _ (-1 : ℤ)).map
    ((sec4k_cone_map_congr _ _ ha hb _ _).trans h)).trans ((shiftFunctor _ (-1 : ℤ)).map_comp _ _)

/-- Paper: Complete Lemma A.4.2.11, p. 516. The identity face acts by the identity. -/
theorem faceFiber_id (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    faceFiber m Ch (𝟙 σ) hσ = 𝟙 _ := by
  have ha : (extZ m).map (faceSource m Ch (𝟙 σ) hσ) = 𝟙 _ :=
    (congrArg (extZ m).map (sec4k_faceSource_id m Ch σ hσ)).trans ((extZ m).map_id _)
  have hb : (extZ m).map (faceW m (𝟙 σ)) = 𝟙 _ :=
    (congrArg (extZ m).map (sec4k_faceW_id m σ)).trans ((extZ m).map_id _)
  have h := CochainComplex.mappingCone.map_id ((extZ m).map (fiberMap m Ch σ hσ))
  exact (congrArg (shiftFunctor _ (-1 : ℤ)).map
    ((sec4k_cone_map_congr _ _ ha hb _ _).trans h)).trans ((shiftFunctor _ (-1 : ℤ)).map_id _)

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.15). The assignment `σ ↦ F_m(σ)`, with the zero
complex on strings whose last special fiber is empty (Lemma 4.2.4), is a functor
`𝒟 → Ch(S_m)` whose face maps are `faceFiber`. -/
theorem exists_fiberFunctor : ∃ (F : Str ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
    (hobj : ∀ σ (hσ : SpecialNonempty (last.obj σ)), F.obj σ = fiber m Ch σ hσ),
    (∀ σ, ¬ SpecialNonempty (last.obj σ) → IsZero (F.obj σ)) ∧
      ∀ {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)),
        F.map ι = eqToHom (hobj τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
          eqToHom (hobj σ hσ).symm := by
  classical
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
  let obj : Str → CochainComplex (ModuleCat.{0} (Sm m)) ℤ := fun σ ↦
    if hσ : SpecialNonempty (last.obj σ) then fiber m Ch σ hσ else Z
  have hobj : ∀ σ (hσ : SpecialNonempty (last.obj σ)), obj σ = fiber m Ch σ hσ :=
    fun σ hσ ↦ by simp only [obj, hσ, ↓reduceDIte]
  have hzero : ∀ σ, ¬ SpecialNonempty (last.obj σ) → IsZero (obj σ) := fun σ hσ ↦ by
    have h0 : obj σ = Z := by simp only [obj, hσ, ↓reduceDIte]
    rw [h0]
    exact hZ
  let map : ∀ {τ σ : Str} (ι : τ ⟶ σ), obj τ ⟶ obj σ := fun {τ σ} ι ↦
    if hσ : SpecialNonempty (last.obj σ) then
      eqToHom (hobj τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
        eqToHom (hobj σ hσ).symm
    else 0
  have hmap : ∀ {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)),
      map ι = eqToHom (hobj τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
        eqToHom (hobj σ hσ).symm := fun ι hσ ↦ by simp only [map, hσ, ↓reduceDIte]
  refine ⟨{ obj := obj, map := map, map_id := ?_, map_comp := ?_ }, hobj, hzero, hmap⟩
  · intro σ
    by_cases hσ : SpecialNonempty (last.obj σ)
    · rw [hmap (𝟙 σ) hσ, faceFiber_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · exact (hzero σ hσ).eq_of_src _ _
  · intro ρ τ σ ι κ
    by_cases hσ : SpecialNonempty (last.obj σ)
    · rw [hmap (ι ≫ κ) hσ, hmap κ hσ, hmap ι (specialNonempty_face κ hσ),
        faceFiber_comp m Ch ι κ hσ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · exact (hzero σ hσ).eq_of_tgt _ _

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.15). The strict diagram `𝒟 → Ch(S_m)`. -/
def fiberFunctor : Str ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ :=
  (exists_fiberFunctor m Ch).choose

/-- Paper: Complete Lemma A.4.2.11, p. 516. `fiberFunctor` takes the value `F_m(σ)` on every string with
nonempty last special fiber. -/
theorem fiberFunctor_obj (σ : Str) (hσ : SpecialNonempty (last.obj σ)) :
    (fiberFunctor m Ch).obj σ = fiber m Ch σ hσ :=
  (exists_fiberFunctor m Ch).choose_spec.choose σ hσ

/-- Paper: Complete Lemma A.4.2.11, p. 516, with Lemma 4.2.4. `fiberFunctor` vanishes on strings with empty
last special fiber. -/
theorem isZero_fiberFunctor (σ : Str) (hσ : ¬ SpecialNonempty (last.obj σ)) :
    IsZero ((fiberFunctor m Ch).obj σ) :=
  (exists_fiberFunctor m Ch).choose_spec.choose_spec.1 σ hσ

/-- Paper: Complete Lemma A.4.2.11, p. 516. The maps of `fiberFunctor` are the face maps of fibers. -/
theorem fiberFunctor_map {τ σ : Str} (ι : τ ⟶ σ) (hσ : SpecialNonempty (last.obj σ)) :
    (fiberFunctor m Ch).map ι =
      eqToHom (fiberFunctor_obj m Ch τ (specialNonempty_face ι hσ)) ≫ faceFiber m Ch ι hσ ≫
        eqToHom (fiberFunctor_obj m Ch σ hσ).symm :=
  (exists_fiberFunctor m Ch).choose_spec.choose_spec.2 ι hσ

/-- Paper: Complete Lemma A.4.2.11, p. 516, display (A.4.2.15). The composite with localization,
`𝒟 → Ch(S_m) → D(S_m)`.
Deviation: the printed target is the derived `∞`-category `D_∞(S_m)` reached through nerves; we
record the image in the derived category (see the file header). -/
@[expose] def arithDiagram : Str ⥤ DerivedCategory (ModuleCat.{0} (Sm m)) :=
  fiberFunctor m Ch ⋙ DerivedCategory.Q

-- Lemma 4.2.10 also asserts compatibility with reduction from `m + 1` to `m`; the transition
-- `fiberStep : fiberFunctor (m + 1) ⟶ fiberFunctor m ⋙ resStepZ m` is constructed in `Sec4l` at
-- the cochain level, from the reductions of the three entries of the fiber (4.2.14).

end Strict

end Masullo.ADI.AffineDiagram
