module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalDivisionField
import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalReciprocity_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §8.1 (second part) and §§8.2–8.3, pp. 29–30 (TeX lines 2780–2985). The
complementary division labels and the sign torsor (Definition 8.3, (8.1.4)–(8.1.5)), the
unramified factors over the local integers (Lemma 8.4), the local Artin action
(Proposition 8.5, (8.2.1)–(8.2.2)), the norm subgroup at a prime-power level (Lemma 8.6,
(8.3.1)–(8.3.2)), the positive units and the sign image (Definition 8.7, (8.3.3)) and the
decomposition of w in F_{𝔭^m,S} (Lemma 8.8, (8.3.4)). The encoding of local reciprocity is
explained in Sec8a.

Encoding.
* Finite étale schemes over 𝒪_L are finite étale 𝒪_L-algebras U, labelled through their
  geometric special points U → k̄ (k the residue field of 𝒪_L), with arithmetic residue
  Frobenius acting on labels (`IsLabelledFactor`), as in Theorem 4.3(2)
  (`IsCompletedOrbitOrder`). Here k̄ carries Mathlib's algebra structure
  `AlgebraicClosure.instAlgebra`.
* Proposition 8.5 is recorded through three computations: the local Lubin–Tate and residue
  Frobenius action of rec_L(x) (`localSymbol_galois`), the formal idelic action (6.3.3) of
  the norm idèle (`localSymbol_idelic`), whose value is the class (8.2.1), and the value of a
  global realization ρ_{I,S} on the restriction of rec_L(x) (`localSymbol_realization`), the
  comparison with the signed global ray action. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

section UnramifiedFactors

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable (w : HeightOneSpectrum (𝓞 H))

local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)

/-- Paper: Complete Definition III.2.6.1.3, (III.2.6.1.4), p. 273. A finite étale scheme Spec U over 𝒪_L with
geometric special fibre labelled by a finite set X, on which arithmetic residue Frobenius
acts by φ: if Q = Frob ∘ P, that is Q(b) = P(b)^q with q = #(𝒪_L/w), then
label(Q) = φ(label(P)). -/
@[expose] def IsLabelledFactor {X : Type*} (U : Type*) [CommRing U] [Algebra Rw U]
    (label : (U →ₐ[Rw] kbar) ≃ X) (φ : X → X) : Prop :=
  Module.Finite Rw U ∧ Algebra.Etale Rw U ∧
    ∀ P Q : U →ₐ[Rw] kbar, (∀ b, Q b = P b ^ w.asIdeal.absNorm) → label Q = φ (label P)

/-- Paper: Complete Definition III.2.6.1.3, (III.2.6.1.5), p. 273. The fibre product of two labelled factors over
𝒪_L is a labelled factor with the product labels and the product Frobenius action. -/
theorem IsLabelledFactor.tensor {X₁ X₂ : Type*} {U₁ U₂ : Type uH} [CommRing U₁] [Algebra Rw U₁]
    [CommRing U₂] [Algebra Rw U₂] {l₁ : (U₁ →ₐ[Rw] kbar) ≃ X₁} {l₂ : (U₂ →ₐ[Rw] kbar) ≃ X₂}
    {φ₁ : X₁ → X₁} {φ₂ : X₂ → X₂} (h₁ : IsLabelledFactor w U₁ l₁ φ₁)
    (h₂ : IsLabelledFactor w U₂ l₂ φ₂) :
    ∃ l : (U₁ ⊗[Rw] U₂ →ₐ[Rw] kbar) ≃ X₁ × X₂,
      (∀ P, l P = (l₁ (P.comp Algebra.TensorProduct.includeLeft),
        l₂ (P.comp Algebra.TensorProduct.includeRight))) ∧
      IsLabelledFactor w (U₁ ⊗[Rw] U₂) l (Prod.map φ₁ φ₂) := by
  obtain ⟨hf₁, he₁, hF₁⟩ := h₁
  obtain ⟨hf₂, he₂, hF₂⟩ := h₂
  refine ⟨⟨fun P ↦ (l₁ (P.comp Algebra.TensorProduct.includeLeft),
      l₂ (P.comp Algebra.TensorProduct.includeRight)),
    fun x ↦ Algebra.TensorProduct.productMap (l₁.symm x.1) (l₂.symm x.2), fun P ↦ ?_, fun x ↦ ?_⟩,
    fun P ↦ rfl, inferInstance, ?_, fun P Q hPQ ↦ ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact Algebra.TensorProduct.ext' fun a b ↦ by
      simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · simp only [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right,
      Equiv.apply_symm_apply]
  · exact Algebra.Etale.comp Rw U₁ (U₁ ⊗[Rw] U₂)
  · exact Prod.ext (hF₁ _ _ fun a ↦ hPQ (a ⊗ₜ 1)) (hF₂ _ _ fun b ↦ hPQ (1 ⊗ₜ b))

variable {g : Ground F H} (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 F))

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. The prescription y ↦ (ξ mod J) y of (III.2.6.1.4) gives the
unramified factor Y_{J,w}: a finite étale 𝒪_L-scheme with geometric additive group A/J,
together with its addition (a comultiplication Δ) and its A-scalar action. For J = (1) this
is the one-element group. -/
theorem exists_complementaryFactor (hw : w.asIdeal.LiesOver v.asIdeal) (J : (Ideal (𝓞 F))⁰)
    (hJ : ¬ v.asIdeal ∣ J.val) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (label : (U →ₐ[Rw] kbar) ≃ (𝓞 F ⧸ J.val)),
      IsLabelledFactor w U label (fun y ↦ Ideal.Quotient.mk J.val ξ * y) ∧
      (∃ Δ : U →ₐ[Rw] U ⊗[Rw] U, ∀ P Q : U →ₐ[Rw] kbar,
        label ((Algebra.TensorProduct.productMap P Q).comp Δ) = label P + label Q) ∧
      ∀ a : 𝓞 F, ∃ μ : U →ₐ[Rw] U, ∀ P : U →ₐ[Rw] kbar,
        label (P.comp μ) = Ideal.Quotient.mk J.val a * label P := by
  sorry

variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. The prescription s ↦ δ s of (III.2.6.1.4) gives the sign torsor
D_{w,S}: a finite étale 𝒪_L-scheme with geometric set Σ_S on which the constant group Σ_S acts
simply transitively. Stated for every δ ∈ Σ_S, in particular δ_v = sgn_S(ξ_v). -/
theorem exists_signTorsor (δ : Signs) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (label : (U →ₐ[Rw] kbar) ≃ Signs),
      IsLabelledFactor w U label (fun t ↦ δ * t) ∧
      ∃ β : Signs →* (U ≃ₐ[Rw] U), ∀ (t : Signs) (P : U →ₐ[Rw] kbar),
        label (P.comp (β t).toAlgHom) = t * label P := by
  sorry

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. If δ_v = 1 the sign torsor splits over 𝒪_L: its algebra is the
product of |Σ_S| copies of 𝒪_L. -/
theorem signTorsor_split (U : Type uH) [CommRing U] [Algebra Rw U] (label : (U →ₐ[Rw] kbar) ≃ Signs)
    (h : IsLabelledFactor w U label (fun t ↦ (1 : Signs) * t)) :
    Nonempty (U ≃ₐ[Rw] (Signs → Rw)) := by
  sorry

/-- Paper: Complete Lemma III.2.6.1.4, p. 273. If δ_v ≠ 1 the sign torsor has |Σ_S|/2 components, each the
spectrum of the ring of integers R' of the unramified quadratic extension of L (a local
domain, finite free of rank two and étale over 𝒪_L). This includes residue characteristic
two. -/
theorem signTorsor_nonsplit (δ : Signs) (hδ : δ ≠ 1) (U : Type uH) [CommRing U] [Algebra Rw U]
    (label : (U →ₐ[Rw] kbar) ≃ Signs) (h : IsLabelledFactor w U label (fun t ↦ δ * t)) :
    ∃ (R' : Type uH) (_ : CommRing R') (_ : IsDomain R') (_ : Algebra Rw R'),
      IsLocalRing R' ∧ Module.Free Rw R' ∧ Module.finrank Rw R' = 2 ∧ Algebra.Etale Rw R' ∧
        Nonempty (U ≃ₐ[Rw] (Fin (Nat.card Signs / 2) → R')) := by
  sorry

end UnramifiedFactors

section LocalScheme

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (J : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.6.1.3, (III.2.6.1.5), p. 273. The local signed division scheme
Z_{I,S,w} = G_w[𝔭^m] ×_{𝒪_L} Y_{J,w} ×_{𝒪_L} D_{w,S} with I = 𝔭^m J, as Spec(D ⊗ U) where
Spec U = Y_{J,w} ×_{𝒪_L} D_{w,S}: U is finite étale with geometric labels (A/J) × Σ_S and
arithmetic residue Frobenius (y, s) ↦ (ξ y, δ_v s), δ_v = sgn_S(ξ) (8.1.4); β is the unit
action (y, s) ↦ (ē y, sgn_S(e) s) on the labels; and α is the action
e(P, y, s) = ([e]P, ē y, sgn_S(e) s) on Z, by the formal scalar [e] on the division factor.
These are the data of Theorem 4.3(2) (`IsCompletedOrbitOrder`). -/
@[expose] def IsLocalSignedScheme (U : Type*) [CommRing U] [Algebra Rw U]
    (label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)) (β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U))
    (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))) : Prop :=
  Module.Finite Rw U ∧ Algebra.Etale Rw U ∧
  (∀ (P Q : U →ₐ[Rw] kbar), (∀ b, Q b = P b ^ w.asIdeal.absNorm) →
    ∀ (ξ : 𝓞 F) (_ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
      (z : Fˣ), (z : F) = ξ →
      label Q = (Ideal.Quotient.mk J.val ξ * (label P).1, modulusSigns S z * (label P).2)) ∧
  (∀ e (P : U →ₐ[Rw] kbar), label (P.comp (β e).toAlgHom) =
    ((signedUnitHom J S e).1.val * (label P).1, (signedUnitHom J S e).2 * (label P).2)) ∧
  ∀ (e : (𝓞 F)ˣ) (f : PowerSeries Rw) (b : U),
    let scalar := (M.action.act (e : 𝓞 F)).toPowerSeries.map (algebraMap (𝓞 H) Rw)
    let proj := Ideal.Quotient.mk (M.divisionIdeal s m)
    α e (proj f ⊗ₜ[Rw] b) = proj (f.subst scalar) ⊗ₜ[Rw] β e b

/-- Paper: Complete Definition III.2.6.1.3 and Lemma III.2.6.1.4, p. 273. The local signed division scheme exists:
the product of the factors of Lemma 8.4 with the division algebra, with its unit action. -/
theorem exists_isLocalSignedScheme (hJ : ¬ v.asIdeal ∣ J.val) :
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U)
      (label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)) (β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U))
      (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))),
      IsLocalSignedScheme M s m J S U label β α := by
  sorry

/-- Paper: Complete Definition III.2.6.1.3, p. 273. The action in (III.2.6.1.5) factors through the diagonal unit
image E_{I,S}: a unit e with e ≡ 1 mod I and sgn_S(e) = 1 acts trivially on Z_{I,S,w}. -/
theorem IsLocalSignedScheme.unitAction_eq_one {U : Type*} [CommRing U] [Algebra Rw U]
    {label : (U →ₐ[Rw] kbar) ≃ ((𝓞 F ⧸ J.val) × Signs)} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))}
    (h : IsLocalSignedScheme M s m J S U label β α) (I : (Ideal (𝓞 F))⁰)
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (e : (𝓞 F)ˣ) (he : signedUnitHom I S e = 1) :
    α e = 1 := by
  sorry

end LocalScheme

section Witnesses

variable {H : Type uH} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))

local notation "Rw" => w.adicCompletionIntegers H
local notation "kbar" => AlgebraicClosure (IsLocalRing.ResidueField Rw)

/-- Paper: Complete Definition III.2.6.1.3 and Lemma III.2.6.1.4, p. 273. Non-vacuity of `IsLabelledFactor`, jointly
with a non-trivial Frobenius: 𝒪_L itself is the one-point factor, and the translation s ↦ −s
on SignType^× (δ_v ≠ 1 with one real place) has a labelled factor (the ring of integers of
the unramified quadratic extension). -/
theorem labelledFactor_witness :
    (∃ label : (Rw →ₐ[Rw] kbar) ≃ Unit, IsLabelledFactor w Rw label id) ∧
    ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U) (label : (U →ₐ[Rw] kbar) ≃ SignTypeˣ),
      IsLabelledFactor w U label (fun t ↦ -1 * t) := by
  sorry

end Witnesses

section LocalSymbol

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

/-- Paper: Complete Proposition III.2.6.2.1, proof, (III.2.6.2.2), p. 274. For x ∈ L^× the valuation of its norm is
the residue degree times its valuation: v_K(N_{L/K} x) = f v_L(x). -/
theorem adicOrd_norm [Algebra Kv Lw] (hKL : IsCompatibleCompletion v w s) (x : Lw) (hx : x ≠ 0) :
    adicOrd v (Algebra.norm Kv x) = localDegree v * adicOrd w x := by
  sorry

/-- Paper: Complete Proposition III.2.6.2.1, (III.2.6.2.1), p. 274, local Lubin–Tate side. For x ∈ L^×, n = v_L(x)
and u = N_{L/K}(x)/ξ^n ∈ 𝒪_K^×: rec_L(x) acts on G_w[𝔭^m](L̄) as the scalar u⁻¹ mod 𝔭^m (any
a ∈ A with a u ≡ 1 mod 𝔭^m), and on the residue field, hence on the unramified factors
Y_{J,w} and D_{w,S}, as the n-th power of arithmetic Frobenius (multiplication by ξ^n and
translation by δ_v^n, by (8.1.4)).
Deviation: the action on the geometric E_{I,S}-orbits of Z_{I,S,w} is recorded through its
two components; their combination in C_{I,S} is the class of `localSymbol_idelic`, and its
agreement with the global realization is `localSymbol_realization`. -/
theorem localSymbol_galois (Ω : Type*) [Field Ω] [Algebra Lw Ω] [Algebra Kv Lw] [Algebra Kv Ω]
    [IsScalarTower Kv Lw Ω] [IsAlgClosure Lw Ω] (hKL : IsCompatibleCompletion v w s)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)) (hrec : IsLocalArtinMap w recL) (x : Lwˣ) (n : ℤ)
    (hn : adicOrd w (x : Lw) = n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-n))
    (a : 𝓞 F) (ha : algebraMap (𝓞 F) Ov a * u - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ)) :
    (∀ P Q : (Lw ⊗[Rw] D) →ₐ[Lw] Ω, (∀ t, Q t = recL x (P t)) →
      IsScalarDivisionPoint M s m Ω a P Q) ∧
    IsResidueFrobeniusPower w (recL x) n := by
  sorry

variable {I J : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (places : DivisionPlaces H I S)

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Proposition III.2.6.2.1, (III.2.6.2.1), p. 274, and its proof, p. 30, formal idelic side. Let
I = 𝔭^m J with (𝔭, J) = 1 and let z ∈ K^× with v_K(z) = f n (for instance z = N_{L/K} x with
n = v_L(x), by (8.2.2)), u = z/ξ^n ∈ 𝒪_K^×. The formal idelic action (6.3.3) of the idèle
supported at v with component z is the class
[(u⁻¹ mod 𝔭^m, ξ^n mod J, δ_v^n)] ∈ C_{I,S}, δ_v = sgn_S(ξ): here b ∈ (A/I)^× is the Chinese
remainder residue with lift b' ≡ u⁻¹ mod 𝔭^m and b' ξ^{-n} ≡ 1 mod J. -/
theorem localSymbol_idelic (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (z : Kvˣ) (n : ℤ) (hn : adicOrd v (z : Kv) = localDegree v * n)
    (u : Ovˣ) (hu : ((u : Ov) : Kv) = (z : Kv) * algebraMap F Kv (ξ : F) ^ (-n))
    (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (hbv : algebraMap (𝓞 F) Ov b' * u - 1 ∈ localLevelIdeal I v)
    (hbJ : Ideal.Quotient.mk J.val (b' * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat)) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) =
      residueOrbitAction M places (QuotientGroup.mk (b, modulusSigns S ξF ^ n)) := by
  sorry

/-- Paper: Complete Proposition III.2.6.2.1, (III.2.6.2.1), p. 274, global Galois realization side. The action of
rec_L(x) agrees with the restriction to L of the signed global ray action: for a realization
ρ_{I,S} : Gal(Ω_H/H) → C_{I,S} (Section 7) and an H-embedding j : Ω_H ↪ Ω of an algebraic
closure of H into one of L = H_w, if σ ∈ Gal(Ω_H/H) is the restriction of rec_L(x) along j,
then ρ_{I,S}(σ) = [(u⁻¹ mod 𝔭^m, ξ^n mod J, δ_v^n)] ∈ C_{I,S}, with n = v_L(x),
u = N_{L/K}(x)/ξ^n and b ∈ (A/I)^× the Chinese remainder residue of `localSymbol_idelic`.
(The proof uses global–local Artin compatibility, [10, Ch. VI].) -/
theorem localSymbol_realization {ΩH : Type*} [Field ΩH] [Algebra H ΩH] [IsAlgClosure H ΩH]
    (Ω : Type*) [Field Ω] [Algebra Lw Ω] [Algebra Kv Lw] [Algebra Kv Ω]
    [IsScalarTower Kv Lw Ω] [IsAlgClosure Lw Ω] [Algebra H Ω] [IsScalarTower H Lw Ω]
    (j : ΩH →ₐ[H] Ω) (hKL : IsCompatibleCompletion v w s)
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    (ξ : 𝓞 F) (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    (recL : Lwˣ → (Ω ≃ₐ[Lw] Ω)) (hrec : IsLocalArtinMap w recL)
    (x : Lwˣ) (n : ℤ) (hn : adicOrd w (x : Lw) = n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = Algebra.norm Kv (x : Lw) * algebraMap F Kv (ξ : F) ^ (-n))
    (b : Resˣ) (b' : 𝓞 F) (hb' : Ideal.Quotient.mk I.val b' = b)
    (hbv : algebraMap (𝓞 F) Ov b' * u - 1 ∈ localLevelIdeal I v)
    (hbJ : Ideal.Quotient.mk J.val (b' * ξ ^ (-n).toNat) = Ideal.Quotient.mk J.val (ξ ^ n.toNat))
    {ρ : Gal(ΩH/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (σ : Gal(ΩH/H)) (hσ : ∀ y : ΩH, j (σ y) = recL x (j y)) :
    ρ σ = QuotientGroup.mk (b, modulusSigns S ξF ^ n) := by
  sorry

end LocalSymbol

section LocalSymbolWitness

local notation "Kp" v => HeightOneSpectrum.adicCompletion ℚ v
local notation "Zp" v => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

/-- Paper: Complete Proposition III.2.6.2.1, p. 274. Joint non-vacuity of the hypotheses of
`localSymbol_realization`, with a non-trivial value: over F = H = ℚ with v = w = (3),
J = (5), I = (15) = (3)(5), S = {∞}, ξ = 3, x = 3 ∈ ℚ_3^× (n = 1, u = 1), b' = 13 and ρ the
cyclotomic character mod 15, the class ρ(σ) = [(13 mod 15, +1)] is non-trivial in
C_{15,{∞}}, since E_{15,{∞}} = {(1, +1), (14, −1)}. -/
theorem localSymbol_realization_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v) (I J : (Ideal (𝓞 ℚ))⁰)
      (_ : Algebra ℚ (AlgebraicClosure (Kp v)))
      (_ : IsScalarTower ℚ (Kp v) (AlgebraicClosure (Kp v)))
      (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Kp v))
      (ξ : 𝓞 ℚ) (ξF : ℚˣ)
      (recL : (Kp v)ˣ → (AlgebraicClosure (Kp v) ≃ₐ[Kp v] AlgebraicClosure (Kp v)))
      (x : (Kp v)ˣ) (u : (Zp v)ˣ) (b : (𝓞 ℚ ⧸ I.val)ˣ) (b' : 𝓞 ℚ)
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass I AllReal)
      (σ : Gal(AlgebraicClosure ℚ/ℚ)),
      v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
      J.val = Ideal.span {(5 : 𝓞 ℚ)} ∧
      I = primeIdeal v ^ (1 : ℕ+).val * J ∧ ¬ v.asIdeal ∣ J.val ∧
      IsCompatibleCompletion v v s ∧
      algebraMap (𝓞 ℚ) (𝓞 ℚ) ξ = normParameter g v ⟨c.pi v, c.generates v⟩ ∧
      (ξF : ℚ) = ξ ∧
      IsLocalArtinMap v recL ∧
      adicOrd v (x : Kp v) = 1 ∧
      ((u : Zp v) : Kp v) = Algebra.norm (Kp v) (x : Kp v) * algebraMap ℚ (Kp v) (ξ : ℚ) ^ (-1 : ℤ) ∧
      Ideal.Quotient.mk I.val b' = b ∧
      algebraMap (𝓞 ℚ) (Zp v) b' * u - 1 ∈ localLevelIdeal I v ∧
      Ideal.Quotient.mk J.val (b' * ξ ^ (-1 : ℤ).toNat) = Ideal.Quotient.mk J.val (ξ ^ (1 : ℤ).toNat) ∧
      IsSignedRealization I AllReal g ρ ∧
      (∀ y : AlgebraicClosure ℚ, j (σ y) = recL x (j y)) ∧
      ρ σ ≠ 1 := by
  sorry

end LocalSymbolWitness

section PrimePower

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. The positive units E^+_S = {e ∈ A^× : sgn_S(e) = 1}. -/
@[expose] def positiveUnits : Subgroup (𝓞 F)ˣ :=
  (unitSignHom S).ker

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. Membership in E^+_S. -/
theorem mem_positiveUnits_iff (e : (𝓞 F)ˣ) : e ∈ positiveUnits S ↔ unitSignHom S e = 1 :=
  MonoidHom.mem_ker

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. The sign image Γ_S = sgn_S(A^×) ⊆ Σ_S. -/
@[expose] def unitSignImage : Subgroup Signs :=
  (unitSignHom S).range

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. Membership in Γ_S. -/
theorem mem_unitSignImage_iff (t : Signs) : t ∈ unitSignImage S ↔ ∃ e : (𝓞 F)ˣ, unitSignHom S e = t :=
  MonoidHom.mem_range

/-- Paper: Complete Definition III.2.6.3.2, (III.2.6.3.3), p. 275. The image of E^+_S in U = (A/𝔭^m)^× is the
subgroup `positiveUnitResidues` of (7.2.5). -/
theorem positiveUnits_map_eq (I : (Ideal (𝓞 F))⁰) :
    (positiveUnits S).map (Units.map (Ideal.Quotient.mk I.val).toMonoidHom) =
      positiveUnitResidues I S :=
  rfl

variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} (m : ℕ+) {I : (Ideal (𝓞 F))⁰}
variable (places : DivisionPlaces H I S)

local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

/-- Paper: Complete Lemma III.2.6.3.1, (III.2.6.3.1)–(III.2.6.3.2), pp. 274, 275. For I = 𝔭^m the kernel of the signed ray
character on idèles supported at v: the idèle with component z ∈ K^× at v acts trivially
under (6.3.3) exactly when z = ξ^k e h with k ∈ ℤ, e ∈ A^×, h ∈ 1 + 𝔭^m 𝒪_K and
δ_v^k sgn_S(e) = 1, where δ_v = sgn_S(ξ). -/
theorem idelicAction_primePower_ker (hI : I = primeIdeal v ^ (m : ℕ)) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (z : Kvˣ) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 ↔
      ∃ (k : ℤ) (e : (𝓞 F)ˣ) (h : Ov), (z : Kv) =
          algebraMap F Kv (ξ : F) ^ k * algebraMap F Kv ((e : 𝓞 F) : F) * (h : Kv) ∧
        h - 1 ∈ localLevelIdeal I v ∧ modulusSigns S ξF ^ k * unitSignHom S e = 1 := by
  sorry

end PrimePower

section Decomposition

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
variable {g : Ground F H} (c : CoherentGenerators g)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (m : ℕ+)
variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Lemma III.2.6.3.3, p. 275. At the prime-power level I = 𝔭^m, the inertia over H_w in the
point field F_{𝔭^m,S} of a realization (Lemma 7.5) is U/im(E^+_S): the ramification index of
w equals |U/im(E^+_S)|. (The group-level statement is `inertia_primePower_equiv`.) -/
theorem ramificationIdxIn_primePower (hw : w.asIdeal.LiesOver v.asIdeal)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)] :
    w.asIdeal.ramificationIdxIn (𝓞 (realizationField ρ)) =
      Nat.card ((𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val)ˣ ⧸ positiveUnitResidues (primeIdeal v ^ (m : ℕ)) S) := by
  sorry

/-- Paper: Complete Lemma III.2.6.3.3, p. 275. At the prime-power level I = 𝔭^m, the inertia subgroup over H_w
at any prime Q of F_{𝔭^m,S} lying over w is isomorphic to U/im(E^+_S). -/
theorem inertia_primePower_equiv (hw : w.asIdeal.LiesOver v.asIdeal)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)]
    (Q : Ideal (𝓞 (realizationField ρ))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    Nonempty (Q.inertia (realizationField ρ ≃ₐ[H] realizationField ρ) ≃*
      ((𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val)ˣ ⧸ positiveUnitResidues (primeIdeal v ^ (m : ℕ)) S)) := by
  sorry

/-- Paper: Complete Lemma III.2.6.3.3, p. 275. The residue degree of w in F_{𝔭^m,S} is the order of δ_v Γ_S in
Σ_S/Γ_S, where δ_v = sgn_S(ξ_v). -/
theorem inertiaDegIn_primePower (hw : w.asIdeal.LiesOver v.asIdeal) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)] :
    w.asIdeal.inertiaDegIn (𝓞 (realizationField ρ)) =
      orderOf (QuotientGroup.mk (modulusSigns S ξF) : Signs ⧸ unitSignImage S) := by
  sorry

/-- Paper: Complete Lemma III.2.6.3.3, (III.2.6.3.4), p. 275. The number of primes of F_{𝔭^m,S} over w is the index
[Σ_S : Γ_S⟨δ_v⟩]. -/
theorem primesOver_ncard_primePower (hw : w.asIdeal.LiesOver v.asIdeal) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    {ρ : Gal(Ω/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) S}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) S g ρ)
    [FiniteDimensional H (realizationField ρ)] :
    (w.asIdeal.primesOver (𝓞 (realizationField ρ))).ncard =
      (unitSignImage S ⊔ Subgroup.zpowers (modulusSigns S ξF)).index := by
  sorry

/-- Paper: Complete Lemma III.2.6.3.3, proof, p. 275. Group-theoretic part: in C_{𝔭^m,S}, the quotient by the
image of U × {1} (the inertia group) is Σ_S/Γ_S, by projection to the signs. -/
theorem signedResidueClass_quotient_inertia :
    ∃ e : SignedResidueClass (primeIdeal v ^ (m : ℕ)) S ⧸
        (signedResidueReduction S (primeIdeal v ^ (m : ℕ)) (unitLevel F)
          (le_unitLevel _)).ker ≃* (Signs ⧸ unitSignImage S),
      ∀ (b : (𝓞 F ⧸ (primeIdeal v ^ (m : ℕ)).val)ˣ) (t : Signs), e (QuotientGroup.mk (QuotientGroup.mk (b, t))) = QuotientGroup.mk t := by
  obtain ⟨e₁, he₁⟩ := signedResidueClass_unitLevel_equiv (F := F) S
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective _
    (signedResidueReduction_surjective S (primeIdeal v ^ (m : ℕ)) (unitLevel F)
      (le_unitLevel _))).trans e₁, fun b t ↦ ?_⟩
  exact he₁ _ t

end Decomposition

end Masullo.ADIII
