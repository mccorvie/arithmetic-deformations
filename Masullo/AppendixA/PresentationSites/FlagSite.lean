module

public import Masullo.AppendixA.PresentationSites.PolynomialDiagonal
import Masullo.AppendixA.PresentationSites.FlagSite_Imports

/-! Complete, Appendix A.

ADI v1, §5.5, pp. 62–66 (TeX lines 4187–4372): the site of flags of presentations of an algebra
with étale coordinates.

Definition 5.5.1 (`def:i46-word-ambient`, the distinguished polynomial presentation; the ambient
itself is `FlagData.wordDiagram` of `Sec5e`), Lemma 5.5.2 (`lem:i46-subwords`), Definition 5.5.3
(`def:i46-flag-site`), Example 5.5.1, Definition 5.5.4 (`def:i46-transported-flag`), Lemma 5.5.5
(`lem:i46-transported-flag`), Lemma 5.5.6 (`lem:flagcoeffreduction`), Proposition 5.5.7
(`prop:flagcoeffalexander`) and Lemma 5.5.8 (`lem:i46-not-initial`).

This module re-exports ADI §§5.1–5.4 (`Sec5a`–`Sec5g`). -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

universe u

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI
open Masullo.ADI.AffineDiagram (qis)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Sec5hTwoPositions

private theorem sec5h_a_ofFn_zero {α : Type*} {n : ℕ} (hn : n = 0) (f : Fin n → α) :
    List.ofFn f = [] := by
  subst hn
  exact List.ofFn_zero

private theorem sec5h_a_ofFn_one {α : Type*} {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hn.symm⟩] := by
  subst hn
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem sec5h_a_flatMap_two {α : Type*} (f : Fin 2 → List α) :
    (List.finRange 2).flatMap f = f 0 ++ f 1 := by
  simp [List.finRange_succ]

private theorem sec5h_a_flatMap_one {α : Type*} (f : Fin 1 → List α) :
    (List.finRange 1).flatMap f = f 0 := by
  simp [List.finRange_succ]

private theorem sec5h_a_filterMap_two {α : Type*} (f : Fin 2 → Option α) :
    (List.finRange 2).filterMap f = (f 0).toList ++ (f 1).toList := by
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
    List.filterMap_cons, List.filterMap_nil]
  have h1 : Fin.succ (0 : Fin 1) = 1 := rfl
  rw [h1]
  cases f 0 <;> cases f 1 <;> rfl

end Sec5hTwoPositions

/-! ### Definition 5.5.1 and Lemma 5.5.2: families of presentations and their sequences -/

section Flags

variable (R : Type) [CommRing R] [Algebra S R]

/-- Paper: Complete Definition A.5.5.1, p. 539, `def:i46-word-ambient`, ADI TeX lines 4189–4203. A family of
presentations with chosen regular equations (Definition 5.2.1) of a nonzero smooth `S`-algebra `R`,
indexed by a type in an arbitrary universe (it may contain every presentation with chosen equations),
with auxiliary
étale map `C = S[t₁, …, t_d] → R`, lifts and pair selectors (`FlagData`), and a distinguished index
`∗` at which `P = A_∗` is a toric polynomial presentation with étale coordinates `g` of the kind
used in Proposition 5.4.4. No étale coordinates are attached to the other presentations. -/
structure FlagFamily (I : Type u) extends FlagData R I where
  /-- `R` is nonzero. -/
  nonzero : Nontrivial R
  /-- `R` is smooth over `S`. -/
  smooth : Algebra.Smooth S R
  /-- The distinguished index `∗`. -/
  star : I
  /-- The number of étale coordinates at `∗`. -/
  dimStar : ℕ
  /-- The étale coordinates `g` at the distinguished presentation. -/
  chart : Chart S R dimStar
  /-- The distinguished toric polynomial presentation. -/
  framed : FramedPresentation chart
  /-- `A_∗ = P` is that presentation. -/
  star_eq : fam star = framedObj chart framed

variable {R} {I : Type u}

/-- Paper: Complete Lemma A.5.5.2, p. 539, `lem:i46-subwords`, ADI TeX lines 4207–4219. For every sequence `w` the
list `v_w` regularly generates the kernel of the augmentation of `A_w`, every subsequence inclusion
is admissible (preserves the filtrations of `eq:i46-marked-symbols`), and the resulting coefficient
maps compose at every precision. -/
theorem subwords (D : FlagData R I) :
    (∀ w, List.ofFn (D.wordPres w).equation = D.wordList w ∧
      RingTheory.Sequence.IsRegular (D.wordRing w) (List.ofFn (D.wordPres w).equation) ∧
      Ideal.span (Set.range (D.wordPres w).equation) = RingHom.ker (D.wordPres w).ε.toRingHom) ∧
      (∀ {w w'} (e : w ⟶ w'), IsAdmissible (D.wordPres w) (D.wordPres w') (D.wordMap e)) ∧
      ∀ {w w' w''} (e : w ⟶ w') (e' : w' ⟶ w'') (m N : ℕ),
        (D.wordDiagram ⋙ structureFunctor R m N).map (e ≫ e') =
          (D.wordDiagram ⋙ structureFunctor R m N).map e ≫
            (D.wordDiagram ⋙ structureFunctor R m N).map e' :=
  ⟨fun w ↦ ⟨(D.wordPres_spec w).1, (D.wordPres w).regular, (D.wordPres w).generates⟩,
    fun e ↦ D.wordMap_admissible e,
    fun e e' m N ↦ (D.wordDiagram ⋙ structureFunctor R m N).map_comp e e'⟩

/-- Paper: Complete Definition A.5.5.3, p. 539, `def:i46-flag-site`. The flag site `𝒫_I`: the opposite of the
category of sequences, with only maximal sieves covering. -/
@[expose] def flagTopology (I : Type u) : GrothendieckTopology (Word I)ᵒᵖ := ⊥

/-- Paper: Complete Definition A.5.5.3, p. 539. The discrete structure sheaf `𝒟_{I;m,N}` with value
`𝒪_{q;m,N}(A_w, v_w)`. -/
@[expose] def flagCoeff (D : FlagData R I) (m N : ℕ) : Word I ⥤ ModuleCat.{0} S :=
  D.wordDiagram ⋙ structureFunctor R m N

/-- Paper: Complete Definition A.5.5.3, p. 539, `eq:i46-flag-site`. The completed structure sheaf `𝒟_I` with
value `M_w = lim_{m,N} 𝒪_{q;m,N}(A_w, v_w)`, carrying the inverse limit topology
(`completedTopology` at `A_w`). -/
@[expose] def flagCoeffHat (D : FlagData R I) : Word I ⥤ ModuleCat.{0} S :=
  D.wordDiagram ⋙ completedStructure R

/-- Paper: Complete Definition A.5.5.3, p. 539, with Definition 5.3.3 and `scalarComparisons`. The completed
structure sheaf `𝒟_I` as a diagram of `Ŝ`-modules. -/
@[expose] def flagCoeffSh (D : FlagData R I) : Word I ⥤ ModuleCat.{0} Sh :=
  D.wordDiagram ⋙ completedStructureSh R

/-- Paper: Complete Example A.5.5.4, p. 540 (two positions with the same label). For `R = Aᵢ = S[t]` with the
identity augmentation and empty list, the identity étale coordinate map, the lift `t` (the lift maps to the parameter `t`, so the auxiliary
chart is the identity) and `sᵢᵢ = 1`:
the sequence `(i, i)` has chosen list `(t₁ − t₀, U₀₁ − 1)`, and of the two maps from `(i)` to
`(i, i)` the one omitting position `0` sends `t` to `t₁` and the one omitting position `1` sends `t`
to `t₀` (so the alternating differential on `t` is `t₁ − t₀`). -/
theorem twoPositions (T : SingleData (Graph.identityChart 1))
    (hT : T.f.data.arity = 0 ∧ T.dim = 1 ∧ T.sel = 1 ∧
      ∀ k, T.f.data.ε (T.lift k) = MvPolynomial.X 0) :
    let D := T.toFlag
    let t := T.lift ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hT.2.1.symm⟩
    let w : Word Unit := ⟨1, fun _ ↦ ()⟩
    D.selIn w 0 1 = 1 ∧
      D.wordList w = [D.factorIncl w 1 t - D.factorIncl w 0 t,
        D.pairVar w ⟨(0, 1), Fin.zero_lt_one⟩ * D.selIn w 0 1 - 1] ∧
      D.wordMap (faceHom (fun _ ↦ ()) 0) (D.factorIncl _ 0 t) = D.factorIncl w 1 t ∧
      D.wordMap (faceHom (fun _ ↦ ()) 1) (D.factorIncl _ 0 t) = D.factorIncl w 0 t := by
  intro D t w
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (Algebra.TensorProduct.productMap (D.factorIncl w 0) (D.factorIncl w 1))
      hT.2.2.1).trans (map_one _)
  · have e1 := sec5h_a_flatMap_two (fun b : Fin 2 ↦
      List.ofFn fun e ↦ D.factorIncl w b ((D.fam (w.letter b)).U.equation e))
    have z1 : ∀ b : Fin 2,
        (List.ofFn fun e ↦ D.factorIncl w b ((D.fam (w.letter b)).U.equation e)) = [] :=
      fun b ↦ sec5h_a_ofFn_zero hT.1 _
    rw [z1, z1] at e1
    have e2 := sec5h_a_flatMap_one (fun b : Fin 1 ↦ List.ofFn fun k ↦
      D.factorIncl w b.succ (D.lift _ k) - D.factorIncl w b.castSucc (D.lift _ k))
    have z2 : (List.ofFn fun k ↦ D.factorIncl w (0 : Fin 1).succ (D.lift _ k) -
        D.factorIncl w (0 : Fin 1).castSucc (D.lift _ k)) =
        [D.factorIncl w 1 t - D.factorIncl w 0 t] :=
      sec5h_a_ofFn_one hT.2.1 _
    rw [z2] at e2
    have e3 := sec5h_a_flatMap_two (fun b : Fin 2 ↦
      (List.finRange 2).filterMap fun c ↦
        if hbc : b < c then some (D.pairVar w ⟨(b, c), hbc⟩ * D.selIn w b c - 1) else none)
    rw [sec5h_a_filterMap_two, sec5h_a_filterMap_two] at e3
    have e3' : ((List.finRange 2).flatMap fun b : Fin 2 ↦
      (List.finRange 2).filterMap fun c ↦
        if hbc : b < c then some (D.pairVar w ⟨(b, c), hbc⟩ * D.selIn w b c - 1) else none) =
        [D.pairVar w ⟨(0, 1), Fin.zero_lt_one⟩ * D.selIn w 0 1 - 1] := by
      rw [e3]
      simp
    exact (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) e1 e2) e3')
  · exact (D.wordMap_spec (faceHom (fun _ ↦ ()) 0)).1 0 t
  · exact (D.wordMap_spec (faceHom (fun _ ↦ ()) 1)).1 0 t

end Flags

/-! ### Definition 5.5.4 and Lemma 5.5.5: transport along recorded isomorphisms -/

section Transported

variable {R : Type} [CommRing R] [Algebra S R] {I : Type u} (D : FlagData R I)

/-- Paper: Complete Definition A.5.5.5, p. 540, `def:i46-transported-flag`. A flag with a specified
presentation with chosen equations isomorphic (in `𝒯_R`) to the flagged one, the isomorphism being
recorded in the object. -/
structure TransportedFlag where
  /-- The underlying sequence. -/
  w : Word I
  /-- The specified isomorphic presentation. -/
  X : MarkedObj R
  /-- The recorded isomorphism `A_w ≅ A`. -/
  iso : D.wordDiagram.obj w ≅ X

/-- Paper: Complete Definition A.5.5.5, p. 540, `eq:i46-flag-zigzag`. Arrows are the subsequence inclusions;
on rings an arrow is the zigzag `A ←∼ A_w → A_{w'} →∼ A'`; composition is transport along the
recorded isomorphisms. -/
instance instCategoryTransportedFlagSec5h : Category (TransportedFlag D) where
  Hom a b := a.w ⟶ b.w
  id a := 𝟙 a.w
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Paper: Complete Definition A.5.5.5, p. 540, `eq:i46-flag-zigzag`. The ring arrow of a transported flag
arrow: `A ←∼ A_w → A_{w'} →∼ A'`. -/
@[expose] def transportedDiagram : TransportedFlag D ⥤ MarkedObj R where
  obj a := a.X
  map {a b} (f : a.w ⟶ b.w) := a.iso.inv ≫ D.wordDiagram.map f ≫ b.iso.hom
  map_id a := by
    change a.iso.inv ≫ D.wordDiagram.map (𝟙 a.w) ≫ a.iso.hom = 𝟙 a.X
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {a b c} (f : a.w ⟶ b.w) (g : b.w ⟶ c.w) := by
    change a.iso.inv ≫ D.wordDiagram.map (f ≫ g) ≫ c.iso.hom =
      (a.iso.inv ≫ D.wordDiagram.map f ≫ b.iso.hom) ≫ (b.iso.inv ≫ D.wordDiagram.map g ≫ c.iso.hom)
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Paper: Complete Lemma A.5.5.6, p. 540. Forgetting the isomorphic copies. -/
@[expose] def transportedForget : TransportedFlag D ⥤ Word I where
  obj a := a.w
  map f := f

/-- Paper: Complete Lemma A.5.5.6, p. 540, `lem:i46-transported-flag`. Forgetting the isomorphic copies is an
equivalence with the category of sequences, compatible with the structure modules: the recorded
isomorphisms form a natural isomorphism `A_{w} ≅ A` of diagrams in `𝒯_R`, hence identify the
actions on every discrete structure module. -/
theorem transportedFlag :
    (transportedForget D).IsEquivalence ∧
      ∃ e : transportedForget D ⋙ D.wordDiagram ≅ transportedDiagram D, ∀ a, e.hom.app a = a.iso.hom := by
  refine ⟨?_, ?_⟩
  · have hff : (transportedForget D).FullyFaithful :=
      { preimage := fun f ↦ f
        map_preimage := fun _ ↦ rfl
        preimage_map := fun _ ↦ rfl }
    have := hff.full
    have := hff.faithful
    have : (transportedForget D).EssSurj :=
      ⟨fun w ↦ ⟨⟨w, D.wordDiagram.obj w, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩
    exact { }
  · refine ⟨NatIso.ofComponents (fun a ↦ a.iso) ?_, fun a ↦ rfl⟩
    intro a b f
    change D.wordDiagram.map f ≫ b.iso.hom =
      a.iso.hom ≫ (a.iso.inv ≫ D.wordDiagram.map f ≫ b.iso.hom)
    rw [Iso.hom_inv_id_assoc]

end Transported

section Sec5hB

universe w v

/-- A cochain complex with zero differentials that is exact in degree `0` has zero term there. -/
private theorem sec5h_b_exact {V : Type w} [Category.{v} V] [Abelian V] (K : CochainComplex V ℕ)
    (hd : ∀ i j, K.d i j = 0) (hK : K.ExactAt 0) : IsZero (K.X 0) := by
  rw [HomologicalComplex.exactAt_iff] at hK
  exact hK.isZero_X₂ (hd _ _) (hd _ _)

/-- A complex whose image in the derived category is zero is exact in every degree. -/
private theorem sec5h_b_Q {V : Type w} [Category.{v} V] [Abelian V] [HasDerivedCategory V]
    (K : CochainComplex V ℤ) (hz : IsZero (DerivedCategory.Q.obj K)) (n : ℤ) : K.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have h1 : IsZero ((DerivedCategory.homologyFunctor V n).obj (DerivedCategory.Q.obj K)) :=
    (DerivedCategory.homologyFunctor V n).map_isZero hz
  exact h1.of_iso ((DerivedCategory.homologyFunctorFactors V n).app K).symm

end Sec5hB

section Sec5hForkC

/-- The evaluation `q ↦ 1`, `X ↦ 0` on the line. -/
private def sec5h_c_ev : P[1] →+* ℤ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom (1 : ℤ)) (fun _ ↦ 0)

private theorem sec5h_c_ev_h : sec5h_c_ev (algebraMap S P[1] h) = 0 := by
  rw [sec5h_c_ev, MvPolynomial.algebraMap_eq]
  change MvPolynomial.eval₂ (Polynomial.evalRingHom (1 : ℤ)) (fun _ ↦ 0) (MvPolynomial.C h) = 0
  rw [MvPolynomial.eval₂_C]
  change h.eval 1 = 0
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

/-- Specializing `q` to one sends a `q`-integer to the usual integer. -/
private theorem sec5h_c_n_qInt {K : Type} [CommRing K] (f : S →+* K) (hf : f h = 0) (m : ℕ) :
    f (qInt m) = (m : K) := by
  have hx : f Polynomial.X = 1 := by
    rw [h, map_sub, map_one] at hf
    exact sub_eq_zero.mp hf
  rw [Masullo.ADII.qInt_eq_sum, map_sum]
  simp only [map_pow, hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- A character of `R` killing `h` extends to the scalar localization of the ambient. -/
private theorem sec5h_c_n_rho {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) :
    ∃ ρ : Localization (scalarDenoms A) →+* ℚ,
      ∀ b : A, ρ (algebraMap A _ b) = χ (U.ε b) := by
  let ev : A →+* ℚ := χ.comp U.ε.toRingHom
  have hS : ∀ s : S, ev (algebraMap S A s) = (χ.comp (algebraMap S R)) s := fun s ↦
    congrArg χ (U.ε.commutes s)
  have hle : scalarDenoms A ≤ (IsUnit.submonoid ℚ).comap ev := by
    rw [scalarDenoms, Submonoid.closure_le]
    rintro _ ⟨n, rfl⟩
    change IsUnit (ev (algebraMap S A (qInt (n + 1))))
    rw [hS, sec5h_c_n_qInt (χ.comp (algebraMap S R)) hχ, isUnit_iff_ne_zero]
    exact_mod_cast Nat.succ_ne_zero n
  have hunit : ∀ y : scalarDenoms A, IsUnit (ev y) := fun y ↦ hle y.2
  exact ⟨IsLocalization.lift hunit, fun b ↦ IsLocalization.lift_eq hunit b⟩

/-- Such an extension kills the positive corrected powers of kernel elements. -/
private theorem sec5h_c_n_power {A R : Type} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0)
    (ρ : Localization (scalarDenoms A) →+* ℚ)
    (hρ : ∀ b : A, ρ (algebraMap A _ b) = χ (U.ε b)) (v : A) (hv : U.ε v = 0)
    (n : ℕ) (hn : 0 < n) : ρ (U.power n v) = 0 := by
  have hrec := congrArg ρ ((U.power_spec v).2 n hn)
  rw [map_mul, hρ, U.ε.commutes, map_sum] at hrec
  have hq : χ (algebraMap S R (qInt n)) = (n : ℚ) :=
    sec5h_c_n_qInt (χ.comp (algebraMap S R)) hχ n
  rw [hq] at hrec
  have hz : ∀ j ∈ Finset.Icc 1 n,
      ρ (algebraMap A (Localization (scalarDenoms A))
        ((algebraMap S A h) ^ (j - 1) * U.lambda.lambda j v) * U.power (n - j) v) = 0 := by
    intro j hj
    rw [map_mul, hρ, map_mul, map_mul, map_pow, map_pow, U.ε.commutes, hχ]
    obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
    · rw [U.lambda.lambda_one, hv, map_zero, mul_zero, zero_mul]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hj2), zero_mul, zero_mul]
  rw [Finset.sum_eq_zero hz] at hrec
  rcases mul_eq_zero.mp hrec with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.mpr hn.ne')
  · exact h0

/-- The class of `1` at precision `(1, 1)` is nonzero when `R` has a character to `ℚ` killing
`h`. -/
private theorem sec5h_c_n_one_ne_zero {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) :
    structureMk U 1 1 (U.generator fun _ ↦ 0) ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := sec5h_c_n_rho U χ hχ
  have hpow := sec5h_c_n_power U χ hχ ρ hρ
  have hsm : ∀ (c : A) (y : U.mixedSpan),
      ρ ((c • y : U.mixedSpan) : Localization (scalarDenoms A)) =
        χ (U.ε c) * ρ (y : Localization (scalarDenoms A)) := by
    intro c y
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hρ]
  let K : Submodule A U.mixedSpan :=
    { carrier := {y | ρ (y : Localization (scalarDenoms A)) = 0}
      add_mem' := fun {y z} hy hz ↦ by
        change ρ ((y + z : U.mixedSpan) : Localization (scalarDenoms A)) = 0
        rw [Submodule.coe_add, map_add, hy, hz, add_zero]
      zero_mem' := map_zero ρ
      smul_mem' := fun c y hy ↦ by
        change ρ ((c • y : U.mixedSpan) : Localization (scalarDenoms A)) = 0
        rw [hsm, hy, mul_zero] }
  have htail : U.tail 1 ≤ K := by
    rw [SitePresentation.tail, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    change ρ (U.mixed ν) = 0
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      have h1 : 1 ≤ ∑ i, ν i := hν
      rw [Finset.sum_eq_zero fun i _ ↦ hz i] at h1
      exact Nat.not_succ_le_zero 0 h1
    rw [SitePresentation.mixed, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    exact hpow _ (RingHom.mem_ker.mp hmem) _ (Nat.pos_of_ne_zero hi)
  have hlevel : U.level 1 1 ≤ K := by
    rw [SitePresentation.level]
    refine sup_le ?_ ?_
    · intro y hy
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      change ρ ((algebraMap S A h ^ 1 • w : U.mixedSpan) : Localization (scalarDenoms A)) = 0
      rw [hsm, pow_one, U.ε.commutes, hχ, zero_mul]
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact K.smul_mem _ (htail hw)
  intro h0
  have hmem : U.generator (fun _ ↦ 0) ∈ U.level 1 1 :=
    (Submodule.Quotient.mk_eq_zero _).mp h0
  have h1 : ρ (U.mixed fun _ ↦ 0) = 0 := hlevel hmem
  rw [SitePresentation.mixed, map_prod,
    Finset.prod_congr rfl fun i _ ↦ congrArg ρ (U.power_spec (U.equation i)).1] at h1
  simp only [map_one, Finset.prod_const_one] at h1
  exact one_ne_zero h1

/-- The completed structure sheaf has a nonzero value at every object when `R` has a character to
`ℚ` killing `h`. -/
private theorem sec5h_c_n_completed_nontrivial {R : Type} [CommRing R] [Algebra S R]
    (X : MarkedObj R)
    (χ : R →+* ℚ) (hχ : χ (algebraMap S R h) = 0) : Nontrivial ((completedStructure R).obj X) := by
  obtain ⟨φ, hφ, -⟩ := exists_toCompletedStructure X
  refine ⟨φ (X.U.generator fun _ ↦ 0), 0, fun h0 ↦ sec5h_c_n_one_ne_zero X.U χ hχ ?_⟩
  rw [← hφ 0, h0]
  exact map_zero ((limit.π (structureTower R) (Opposite.op 0)).app X).hom

/-- Substituting two elements congruent modulo an ideal of the tensor product. -/
private theorem sec5h_c_diag {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (J : Ideal (A ⊗[S] A')) (a : A) (a' : A')
    (hJ : (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A') a' -
      (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A') a ∈ J) (p : P[1]) :
    (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ a) p) -
      (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ a') p) ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes, sub_self]
    exact J.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have he : ∀ u v w z : A ⊗[S] A', u * w - v * z = w * (u - v) - v * (z - w) := by
      intro u v w z
      ring
    rw [he]
    exact J.sub_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hJ)

/-- Over the line with identity auxiliary chart, `1` is a pair selector for any two
presentations. -/
private theorem sec5h_c_sel {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (U : SitePresentation A P[1]) (U' : SitePresentation A' P[1]) (a : A) (a' : A')
    (ha : U.ε a = MvPolynomial.X 0) (ha' : U'.ε a' = MvPolynomial.X 0) :
    IsPairSelector U U' (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ a') (1 : A ⊗[S] A') := by
  have hid : ∀ p : P[1], U.ε (MvPolynomial.aeval (fun _ : Fin 1 ↦ a) p) = p := by
    intro p
    have hc : U.ε.comp (MvPolynomial.aeval (fun _ : Fin 1 ↦ a)) = AlgHom.id S P[1] := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, ha, Subsingleton.elim i 0]
      rfl
    exact DFunLike.congr_fun hc p
  have hid' : ∀ p : P[1], U'.ε (MvPolynomial.aeval (fun _ : Fin 1 ↦ a') p) = p := by
    intro p
    have hc : U'.ε.comp (MvPolynomial.aeval (fun _ : Fin 1 ↦ a')) = AlgHom.id S P[1] := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, ha', Subsingleton.elim i 0]
      rfl
    exact DFunLike.congr_fun hc p
  refine ⟨map_one _, ?_, ?_⟩
  · rw [mul_one, sub_self]
    exact Ideal.zero_mem _
  · intro x y hxy
    rw [one_mul]
    have hx : x - MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x) ∈ RingHom.ker U.ε.toRingHom := by
      rw [RingHom.mem_ker]
      change U.ε (x - MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x)) = 0
      rw [map_sub, hid, sub_self]
    have hy : y - MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x) ∈
        RingHom.ker U'.ε.toRingHom := by
      rw [RingHom.mem_ker]
      change U'.ε (y - MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x)) = 0
      rw [map_sub, hid', hxy, sub_self]
    have he : (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A') x -
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A') y =
        (Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
            (x - MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x)) +
          ((Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] A')
              (MvPolynomial.aeval (fun _ : Fin 1 ↦ a) (U.ε x)) -
            (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
              (MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x))) -
          (Algebra.TensorProduct.includeRight : A' →ₐ[S] A ⊗[S] A')
            (y - MvPolynomial.aeval (fun _ : Fin 1 ↦ a') (U.ε x)) := by
      rw [map_sub, map_sub]
      ring
    rw [he]
    refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))
    · refine sec5h_c_diag _ a a' ?_ _
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨(0 : Fin 1), rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hy))

private theorem sec5h_c_arity : 0 < (diagPres 1 1).arity := by
  have hl := congrArg List.length (diagPres_spec 1 1).1
  rw [List.length_ofFn] at hl
  have h1 : (diagList 1 1).length = 1 := rfl
  rw [hl, h1]
  exact Nat.zero_lt_one

/-- A two-index family over the line: the identity presentation with empty list at `false` and the
diagonal presentation `S[x₀, x₁] ↠ S[t]` with list `(x₁ − x₀)` at `true`. -/
private theorem sec5h_c_family :
    ∃ D : FlagFamily P[1] Bool, D.star = false ∧ D.framed.data.arity = 0 ∧
      0 < (D.fam true).U.arity ∧
      ∀ X : MarkedObj P[1], Nontrivial ((completedStructure P[1]).obj X) := by
  obtain ⟨T, hT0, -⟩ := repeatedWitness
  let fam : Bool → MarkedObj P[1] := fun b ↦
    bif b then diagObj 1 1 else framedObj (Graph.identityChart 1) T.f
  have hlift : ∀ i, (fam i).U.ε ((fam i).U.onto (MvPolynomial.X 0)).choose = MvPolynomial.X 0 :=
    fun i ↦ ((fam i).U.onto (MvPolynomial.X 0)).choose_spec
  refine ⟨{ fam := fam
            dim := 1
            aux := Graph.identityChart 1
            lift := fun i _ ↦ ((fam i).U.onto (MvPolynomial.X 0)).choose
            lift_spec := fun i k ↦ by
              rw [hlift i, Graph.identityChart_map, Subsingleton.elim k 0]
              rfl
            sel := fun _ _ ↦ 1
            sel_spec := fun i j ↦ sec5h_c_sel _ _ _ _ (hlift i) (hlift j)
            nonzero := inferInstance
            smooth := inferInstance
            star := false
            dimStar := 1
            chart := Graph.identityChart 1
            framed := T.f
            star_eq := rfl }, rfl, hT0, sec5h_c_arity, fun X ↦ ?_⟩
  refine sec5h_c_n_completed_nontrivial X ((Int.castRingHom ℚ).comp sec5h_c_ev) ?_
  rw [RingHom.comp_apply, sec5h_c_ev_h, map_zero]

end Sec5hForkC

/-! ### Lemma 5.5.6 and Proposition 5.5.7: the flag coefficients -/

section FlagCoefficients

variable {R : Type} [CommRing R] [Algebra S R] {I : Type u}

/-- Paper: Complete Lemma A.5.5.7, p. 540, proof ("We indicate where its hypotheses enter for an ambient `A`
which is `S`-flat and whose ordered regular list `v` has `S`-flat quotient `R`"), TeX lines 4268–4276.
The coefficient calculation of Proposition 3.3.7 for an arbitrary presentation with chosen equations
(Definition 5.2.1) with `S`-flat quotient: the double completion `𝒪_q(A, v)` is `h`-torsion-free and
`h`-adically complete, and reduction modulo `h` identifies it with the completion of the ordinary
divided power envelope of `A/hA ↠ R/hR` for the neighborhoods `N! J^{[N]}`, `A`-semilinearly, sending
the divided monomial `E_ν(v)` to `∏ᵢ γ_{νᵢ}(v̄ᵢ)`.

Deviation: Proposition 3.3.7 (`Presentation.completed_special`, `Sec3d`) is proved for presentations
of finite type with smooth quotient; this is its generalization to the ambients of Definition 5.2.1,
as required by the printed proof. -/
theorem siteCoeffReduction {A R' : Type} [CommRing A] [Algebra S A] [CommRing R'] [Algebra S R']
    (U : SitePresentation A R') (_hR : Module.Flat S R') :
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    IsSMulRegular U.completedModule (algebraMap S A h) ∧
      IsAdicComplete (hIdeal A) U.completedModule ∧
      ∃ ρ : U.completedModule →+ F.limit, Function.Surjective ρ ∧
        (∀ x, ρ x = 0 ↔ ∃ y, x = algebraMap S A h • y) ∧
        (∀ b x, ρ (b • x) = F.of (red b) * ρ x) ∧
        ∀ ν, ρ (U.toCompleted (U.generator ν)) =
          F.of (∏ i, E.object.dividedPowers.dpow (ν i) (red (U.equation i))) := by
  sorry

/-- Paper: Complete Lemma A.5.5.7, p. 540, `lem:flagcoeffreduction`, ADI TeX lines 4264–4276. For every sequence `w`
(and `R` flat over `S`, e.g. smooth) the double completion `M_w` of the coefficient module of
`(A_w ↠ R, v_w)` is `h`-torsion-free and `h`-adically complete, and its quotient by `h` is the
completion of the ordinary divided power envelope of `A_w/hA_w ↠ R/hR` for the neighborhoods
`N! J^{[N]}`. -/
theorem flagCoeffReduction (D : FlagData R I) (hR : Module.Flat S R) (w : Word I) :
    let U := D.wordPres w
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal (D.wordRing w)))
    IsSMulRegular U.completedModule (algebraMap S (D.wordRing w) h) ∧
      IsAdicComplete (hIdeal (D.wordRing w)) U.completedModule ∧
      ∃ ρ : U.completedModule →+ F.limit, Function.Surjective ρ ∧
        (∀ x, ρ x = 0 ↔ ∃ y, x = algebraMap S (D.wordRing w) h • y) ∧
        ∀ b x, ρ (b • x) = F.of (red b) * ρ x := by
  intro U E F red
  obtain ⟨h1, h2, ρ, hs, hk, hm, -⟩ := siteCoeffReduction U hR
  exact ⟨h1, h2, ρ, hs, hk, hm⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541. Relabelling sequences along a map of labels `σ : I' → I`
(a subfamily, or the constant sequences `(∗, …, ∗)` for `σ = const ∗`). -/
@[expose] def relabel {I' : Type u} (σ : I' → I) : Word I' ⥤ Word I where
  obj w := ⟨w.len, σ ∘ w.letter⟩
  map e := ⟨e.emb, fun b ↦ congrArg σ (e.compat b)⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541. Restriction to the relabelled sequences commutes with the
alternating coface differentials. -/
theorem altRestrict_comm {k : Type} [CommRing k] {I' : Type u} (σ : I' → I) (F : Word I ⥤ ModuleCat.{0} k) (i j : ℕ)
    (_hij : (ComplexShape.up ℕ).Rel i j) :
    ModuleCat.ofHom (LinearMap.pi fun w : Fin (i + 1) → I' ↦ LinearMap.proj (σ ∘ w)) ≫
        (altComplex (relabel σ ⋙ F)).d i j =
      (altComplex F).d i j ≫
        ModuleCat.ofHom (LinearMap.pi fun w : Fin (j + 1) → I' ↦ LinearMap.proj (σ ∘ w)) := by
  obtain rfl : i + 1 = j := _hij
  have hG : (altComplex (relabel σ ⋙ F)).d i (i + 1) = altD (relabel σ ⋙ F) i :=
    CochainComplex.of_d _ _ _
  have hF : (altComplex F).d i (i + 1) = altD F i := CochainComplex.of_d _ _ _
  rw [hG, hF]
  ext c
  funext w
  change (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        (((relabel σ ⋙ F).map (faceHom w j)).hom ∘ₗ LinearMap.proj (w ∘ j.succAbove)))
      (fun w' ↦ c (σ ∘ w')) =
    (∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((F.map (faceHom (σ ∘ w) j)).hom ∘ₗ LinearMap.proj ((σ ∘ w) ∘ j.succAbove))) c
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

/-- Paper: Complete Proposition A.5.5.8, p. 541. The restriction `r : C_I^• → C_{I'}^•` of alternating complexes
to the relabelled sequences (projection to their components). -/
@[expose] def altRestrict {k : Type} [CommRing k] {I' : Type u} (σ : I' → I) (F : Word I ⥤ ModuleCat.{0} k) :
    altComplex F ⟶ altComplex (relabel σ ⋙ F) where
  f n := ModuleCat.ofHom (LinearMap.pi fun w : Fin (n + 1) → I' ↦ LinearMap.proj (σ ∘ w))
  comm' := altRestrict_comm σ F

/-- Paper: Complete Proposition A.5.5.8, p. 541 ("compute `q-Ω^•_{R,g}` in `D(Ŝ)`"), with Proposition 3.4.3. The
image in the derived category of `Ŝ`-modules (in the universe `u` of the labels) of an `ℕ`-indexed
complex of `S`-modules: termwise `h`-adic completion with its `Ŝ`-action, lifted to the universe `u`,
extended by zero to negative degrees (for `u = 0` this is `overHat`, `Sec3i`). -/
@[expose] def overHatU : CochainComplex (ModuleCat.{0} S) ℕ ⥤ DerivedCategory (ModuleCat.{u} Sh) :=
  (Masullo.ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
    ((ModuleCat.uliftFunctor.{u, 0} Sh).mapHomologicalComplex (.up ℕ)) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete Proposition A.5.5.8, p. 541 (non-vacuity of `overHatU`). The image of `S` in degree zero is a
nonzero object of `D(Ŝ)` in every universe. -/
theorem overHatU_witness :
    ∃ C : CochainComplex (ModuleCat.{0} S) ℕ, ¬ IsZero (overHatU.{u}.obj C) := by
  refine ⟨(HomologicalComplex.single (ModuleCat.{0} S) (ComplexShape.up ℕ) 0).obj
    (ModuleCat.of S S), fun hz ↦ ?_⟩
  let C : CochainComplex (ModuleCat.{0} S) ℕ :=
    (HomologicalComplex.single (ModuleCat.{0} S) (ComplexShape.up ℕ) 0).obj (ModuleCat.of S S)
  let K : CochainComplex (ModuleCat.{u} Sh) ℕ :=
    ((ModuleCat.uliftFunctor.{u, 0} Sh).mapHomologicalComplex (.up ℕ)).obj
      ((Masullo.ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj C)
  have hz' : IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := hz
  have h0 := sec5h_b_Q _ hz' 0
  have h1 : K.ExactAt 0 :=
    (K.extend_exactAt_iff ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).mp h0
  have hd : ∀ i j, K.d i j = 0 := by
    intro i j
    change (ModuleCat.uliftFunctor.{u, 0} Sh).map
      (Masullo.ADII.ToricPresentation.hCompletion.map (C.d i j)) = 0
    rw [HomologicalComplex.single_obj_d, Functor.map_zero, Functor.map_zero]
  have h2 : IsZero ((ModuleCat.uliftFunctor.{u, 0} Sh).obj
      (Masullo.ADII.ToricPresentation.hCompletion.obj (ModuleCat.of S S))) :=
    sec5h_b_exact K hd h1
  refine Masullo.ADII.ToricPresentation.hCompletion_witness ?_
  rw [ModuleCat.isZero_iff_subsingleton] at h2 ⊢
  exact ⟨fun a b ↦ congrArg ULift.down (h2.elim (ULift.up a) (ULift.up b))⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541, `prop:flagcoeffalexander`, ADI TeX lines 4278–4334.
Restriction to the constant sequences `(∗, …, ∗)` in the distinguished polynomial presentation
induces a quasi-isomorphism `RΓ(𝒫_I, 𝒟_I) → RΓ(𝒫_{∗}, 𝒟_{∗})` of the alternating complexes; these
derived sections, formed from the `Ŝ`-diagram `𝒟_I` (`flagCoeffSh`), compute `q-Ω^•_{R,g}` in
`D(Ŝ)` (`g` the étale coordinates at `∗`); and restriction to any subfamily (an injective relabelling)
containing an index whose presentation is a toric polynomial presentation of this kind is a
quasi-isomorphism. -/
theorem flagCoeffAlexander (D : FlagFamily R I) :
    QuasiIso (altRestrict (fun _ : PUnit.{u + 1} ↦ D.star) (flagCoeffHat D.toFlagData)) ∧
      Nonempty ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} Sh) ⋙
          DerivedCategory.Q).obj (altComplex (flagCoeffSh D.toFlagData)) ≅
        overHatU.obj D.chart.complex) ∧
      ∀ {I' : Type u} (σ : I' → I), Function.Injective σ →
        (∃ (i' : I') (e : ℕ) (g' : Chart S R e) (f' : FramedPresentation g'),
          D.fam (σ i') = framedObj g' f') →
        QuasiIso (altRestrict σ (flagCoeffHat D.toFlagData)) := by
  sorry

/-- Paper: Complete Proposition A.5.5.8, p. 541, last sentence ("for nested subfamilies the restrictions
compose using the auxiliary data inherited from the whole family"): the triangle of restrictions
commutes on cochains. -/
theorem altRestrict_comp {k : Type} [CommRing k] {I' I'' : Type u} (σ : I' → I) (τ : I'' → I')
    (F : Word I ⥤ ModuleCat.{0} k) :
    altRestrict σ F ≫ altRestrict τ (relabel σ ⋙ F) = altRestrict (σ ∘ τ) F := by
  ext n c
  rfl

/-- Paper: Complete Proposition A.5.5.8, p. 541. Non-vacuity: there is a family with two indices over the line
`R = S[t]` (an identity-type presentation with empty list as `∗` and a second presentation with a
nonempty regular list), whose completed flag coefficients are nonzero on a sequence using both
labels. -/
theorem flagFamily_witness :
    ∃ (D : FlagFamily P[1] Bool), D.star = false ∧ D.framed.data.arity = 0 ∧
      0 < (D.fam true).U.arity ∧
      Nontrivial ((flagCoeffHat D.toFlagData).obj ⟨1, ![false, true]⟩) := by
  obtain ⟨D, hs, h0, h1, hn⟩ := sec5h_c_family
  exact ⟨D, hs, h0, h1, hn _⟩

/-- Paper: Complete Definition A.5.5.5 and Lemma A.5.5.6, p. 540 (joint non-vacuity). A transported flag over the
sequence `(false, true)` of a two-index family has a nonzero completed coefficient module. -/
theorem transportedWitness :
    ∃ (D : FlagFamily P[1] Bool) (a : TransportedFlag D.toFlagData),
      a.w = ⟨1, ![false, true]⟩ ∧
      Nontrivial (((transportedDiagram D.toFlagData) ⋙ completedStructure P[1]).obj a) := by
  obtain ⟨D, -, -, -, hn⟩ := sec5h_c_family
  exact ⟨D, ⟨⟨1, ![false, true]⟩, D.toFlagData.wordDiagram.obj ⟨1, ![false, true]⟩, Iso.refl _⟩,
    rfl, hn _⟩

/-- Paper: Complete Proposition A.5.5.8, p. 541 (joint non-vacuity of the subfamily clause). The subfamily
consisting of the distinguished index, which carries a framed polynomial presentation, satisfies the
premise of the restriction clause, and the actual restriction is nonzero in degree zero. -/
theorem flagRestrictionWitness :
    ∃ (D : FlagFamily P[1] Bool) (σ : Unit → Bool),
      D.star = false ∧ Function.Injective σ ∧ σ () = D.star ∧
      (∃ (e : ℕ) (g : Chart S P[1] e) (f : FramedPresentation g), D.fam (σ ()) = framedObj g f) ∧
      (altRestrict σ (flagCoeffHat D.toFlagData)).f 0 ≠ 0 := by
  obtain ⟨D, hs, -, -, hn⟩ := sec5h_c_family
  refine ⟨D, fun _ ↦ false, hs, fun a b _ ↦ Subsingleton.elim a b, hs.symm,
    ⟨D.dimStar, D.chart, D.framed, hs ▸ D.star_eq⟩, ?_⟩
  intro h0
  have := hn (D.toFlagData.wordDiagram.obj ⟨0, fun _ ↦ false⟩)
  obtain ⟨x, hx⟩ := exists_ne (0 : (completedStructure P[1]).obj
    (D.toFlagData.wordDiagram.obj ⟨0, fun _ ↦ false⟩))
  let F := flagCoeffHat D.toFlagData
  let L : (∀ w : Fin (0 + 1) → Bool, F.obj ⟨0, w⟩) →ₗ[S]
      (∀ w : Fin (0 + 1) → Unit, F.obj ⟨0, (fun _ : Unit ↦ false) ∘ w⟩) :=
    LinearMap.pi fun w ↦ LinearMap.proj ((fun _ : Unit ↦ false) ∘ w)
  have hL : L = 0 := congrArg ModuleCat.Hom.hom h0
  have h1 := congrFun (DFunLike.congr_fun hL (Pi.single (fun _ ↦ false) x)) (fun _ ↦ ())
  have h2 : (Pi.single (fun _ ↦ false) x : ∀ w : Fin (0 + 1) → Bool, F.obj ⟨0, w⟩)
      (fun _ ↦ false) = 0 := h1
  have h3 : (Pi.single (fun _ ↦ false) x : ∀ w : Fin (0 + 1) → Bool, F.obj ⟨0, w⟩)
      (fun _ ↦ false) = x := Pi.single_eq_same _ _
  exact hx (h3.symm.trans h2)

end FlagCoefficients

section Sec5hSeq

/-- The diagram equal to `S` on the pure-`b` sequences and `0` elsewhere. -/
private def sec5h_pure {I : Type u} (b : I) : Word I ⥤ ModuleCat.{0} S where
  obj w := ModuleCat.of S (PLift (∀ i, w.letter i = b) → S)
  map {w w'} e := ModuleCat.ofHom (LinearMap.funLeft S S
    (fun hw' : PLift (∀ i, w'.letter i = b) ↦
      (PLift.up fun i ↦ (e.compat i).symm.trans (hw'.down (e.emb i)) :
        PLift (∀ i, w.letter i = b))))
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem sec5h_cancel {M : Type} [AddCommGroup M] (c : M) :
    (1 : ℤ) • c + (-1 : ℤ) • c = 0 := by
  rw [one_smul, neg_smul, one_smul, add_neg_cancel]

private theorem sec5h_altD_apply {k : Type} [CommRing k] {I : Type u}
    (F : Word I ⥤ ModuleCat.{0} k) (m : ℕ) (x : altTerm F m) (v : Fin (m + 2) → I) :
    (altD F m).hom x v =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (faceHom v j)).hom (x (v ∘ j.succAbove)) := by
  refine (LinearMap.sum_apply Finset.univ (fun j : Fin (m + 2) ↦ ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.map (faceHom v j)).hom ∘ₗ LinearMap.proj (R := k)
      (φ := fun w : Fin (m + 1) → I ↦ F.obj ⟨m, w⟩) (v ∘ j.succAbove))) x).trans ?_
  rfl

private theorem sec5h_pure_cycle {I : Type u} (b : I) :
    ∃ x : (altComplex (sec5h_pure b)).X 0, x ≠ 0 ∧ ((altComplex (sec5h_pure b)).d 0 1).hom x = 0 := by
  let x : altTerm (sec5h_pure b) 0 := fun _ _ ↦ (1 : S)
  refine ⟨x, fun hx ↦ ?_, ?_⟩
  · have h1 : x (fun _ ↦ b) ⟨fun _ ↦ rfl⟩ = 0 :=
      congrFun (congrFun hx (fun _ ↦ b)) ⟨fun _ ↦ rfl⟩
    exact one_ne_zero h1
  · have hF : (altComplex (sec5h_pure b)).d 0 1 = altD (sec5h_pure b) 0 :=
      CochainComplex.of_d (altTerm (sec5h_pure b)) (altD (sec5h_pure b)) 0
    rw [hF]
    have key : ∀ v, (altD (sec5h_pure b) 0).hom x v = 0 := by
      intro v
      have hc : ∀ j : Fin (0 + 2),
          ((sec5h_pure b).map (faceHom v j)).hom (x (v ∘ j.succAbove)) =
            fun _ ↦ (1 : S) := fun _ ↦ rfl
      rw [sec5h_altD_apply, Finset.sum_congr rfl fun j _ ↦ congrArg _ (hc j)]
      refine (Fin.sum_univ_two _).trans ?_
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      exact sec5h_cancel _
    exact funext key

end Sec5hSeq

section Sec5hNotInitialHelpers

/-- The substitutions `t ↦ t + 1` and `t ↦ t - 1` of the line are mutually inverse. -/
private theorem sec5h_d_down_up (p : P[1]) :
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1]))
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1])) p) = p := by
  have hc : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1]))).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1]))) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one, MvPolynomial.aeval_X,
      sub_add_cancel, AlgHom.id_apply, Subsingleton.elim i 0]
  exact DFunLike.congr_fun hc p

private theorem sec5h_d_up_down (p : P[1]) :
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1]))
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1])) p) = p := by
  have hc : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 + 1 : P[1]))).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (MvPolynomial.X 0 - 1 : P[1]))) = AlgHom.id S P[1] := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one, MvPolynomial.aeval_X,
      add_sub_cancel_right, AlgHom.id_apply, Subsingleton.elim i 0]
  exact DFunLike.congr_fun hc p

/-- In a pre-`λ`-ring in which `1` is a line element, if `z` and `z + 1` are both line elements
then `z = 0` (compare the coefficients of `t²` in `λ_t(z + 1) = λ_t(z) λ_t(1)`). -/
private theorem sec5h_d_line_add_one {B : Type} [CommRing B] (Λ : TauCeti.PreLambdaStructure B)
    (h1 : Λ.IsLine 1) {z : B} (hz : Λ.IsLine z) (hz1 : Λ.IsLine (z + 1)) : z = 0 := by
  have hs := Λ.lambda_add_eq_add_sum 2 z 1
  rw [hz1.lambda_eq_zero le_rfl, hz.lambda_eq_zero le_rfl, zero_add] at hs
  have hf : (Finset.antidiagonal 2).filter (fun p : ℕ × ℕ ↦ p.2 ≠ 0) = {(1, 1), (0, 2)} := by
    decide
  rw [hf, Finset.sum_pair (by decide), Λ.lambda_one, Λ.lambda_one, mul_one,
    h1.lambda_eq_zero le_rfl, mul_zero, add_zero] at hs
  exact hs.symm

/-- Paper: Complete Lemma A.5.5.9, p. 542. For the presentation `S[y] ≅ S[t]`, `y ↦ t + 1`, in which `y` is a
line element, no line element lies over `t`: it would be `y - 1`, and `y - 1`, `1`, `y` cannot all
be line elements. -/
private theorem sec5h_d_core (V : SitePresentation P[1] P[1])
    (hV : V.lambda.IsLine (MvPolynomial.X 0))
    (hε : V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1))
    (z : P[1]) (hz : V.lambda.IsLine z) (hεz : V.ε z = MvPolynomial.X 0) : False := by
  have hz' : z = MvPolynomial.X 0 - 1 := by
    have h0 := sec5h_d_down_up z
    rw [← hε, hεz, MvPolynomial.aeval_X] at h0
    exact h0.symm
  have hz1 : V.lambda.IsLine (z + 1) := by
    rw [hz', sub_add_cancel]
    exact hV
  have h0 : z = 0 := sec5h_d_line_add_one V.lambda V.special.isLine_one hz hz1
  rw [h0, map_zero] at hεz
  exact MvPolynomial.X_ne_zero (R := S) (0 : Fin 1) hεz.symm

/-- Paper: Complete Lemma A.5.5.9, p. 542. The toric presentation `S[y] ≅ S[t]`, `y ↦ t + 1`, with empty
list. -/
private def sec5h_d_V : SitePresentation P[1] P[1] where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  ε := MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1)
  onto := fun p ↦ ⟨_, sec5h_d_up_down p⟩
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    refine ((RingHom.injective_iff_ker_eq_bot _).mp ?_).symm
    exact Function.LeftInverse.injective sec5h_d_down_up
  regular := by
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]

/-- Paper: Complete Lemma A.5.5.9, p. 542. No sequence ambient of a single framed presentation of the identity
chart of the line maps admissibly to `S[y] ≅ S[t]`, `y ↦ t + 1`: the image of the coordinate in the
factor at position `0` would be a line element over `t`. -/
private theorem sec5h_d_word (T : SingleData (Graph.identityChart 1))
    (V : SitePresentation P[1] P[1]) (hV : V.lambda.IsLine (MvPolynomial.X 0))
    (hε : V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1)) (w : Word Unit)
    (ρ : T.toFlag.wordRing w →ₐ[S] P[1]) (hρ : IsAdmissible (T.toFlag.wordPres w) V ρ) :
    False := by
  have hx : T.f.data.ε (MvPolynomial.X (T.f.coord 0)) = MvPolynomial.X 0 := by
    have h0 := DFunLike.congr_fun T.f.extendsChart (MvPolynomial.X 0)
    rw [Graph.identityChart_map, AlgHom.comp_apply, MvPolynomial.rename_X] at h0
    exact h0
  have hspec := T.toFlag.wordPres_spec w
  let x : (T.toFlag.fam (w.letter 0)).A := (MvPolynomial.X (T.f.coord 0) : P[T.f.vars])
  refine sec5h_d_core V hV hε (ρ (T.toFlag.factorIncl w 0 x)) ?_ ?_
  · refine (TauCeti.PreLambdaStructure.isLine_iff _).2 fun n hn ↦ ?_
    refine (hρ.1 n (T.toFlag.factorIncl w 0 x)).symm.trans ?_
    refine (congrArg ρ (hspec.2.2.2.1 0 n x)).trans ?_
    have hl : (T.toFlag.fam (w.letter 0)).U.lambda.lambda n x = 0 :=
      (T.f.toric (T.f.coord 0)).lambda_eq_zero hn
    rw [hl, map_zero, map_zero]
  · refine (DFunLike.congr_fun hρ.2.1 (T.toFlag.factorIncl w 0 x)).trans ?_
    exact (hspec.2.1 0 x).trans hx

/-- The identity presentation of the line `S[t]` with empty list (as in Example 5.5.1). -/
private def sec5h_w_pres : Presentation P[1] P[1] where
  lambda := (toric_polynomial (Fin 1)).choose
  special := (toric_polynomial (Fin 1)).choose_spec.1
  adams_q := fun _ hn ↦ (toric_polynomial (Fin 1)).choose_spec.2.1.adams_eq_pow hn
  flat := inferInstance
  finiteType := inferInstance
  smooth := (inferInstance : Algebra.Smooth S P[1])
  ε := AlgHom.id S P[1]
  onto := Function.surjective_id
  arity := 0
  equation := Fin.elim0
  generates := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm

private theorem sec5h_w_isEmptyArity : IsEmpty (Fin sec5h_w_pres.arity) :=
  inferInstanceAs (IsEmpty (Fin 0))

private theorem sec5h_w_isEmptyAux :
    IsEmpty {j : Fin 1 // j ∉ Set.range (Function.Embedding.refl (Fin 1))} :=
  ⟨fun j ↦ j.2 ⟨j.1, rfl⟩⟩

/-- The identity presentation of the line, framed for the identity chart. -/
private def sec5h_w_frame : FramedPresentation (Graph.identityChart 1) where
  toPolynomialPresentation := ⟨1, sec5h_w_pres, (toric_polynomial (Fin 1)).choose_spec.2.2⟩
  coord := Function.Embedding.refl _
  auxiliary := @Equiv.equivOfIsEmpty _ _ sec5h_w_isEmptyArity sec5h_w_isEmptyAux
  extendsChart := by
    change (AlgHom.id S P[1]).comp (MvPolynomial.rename id) = (Graph.identityChart 1).map
    rw [MvPolynomial.rename_id, Graph.identityChart_map]
    rfl
  regular := by
    change RingTheory.Sequence.IsRegular P[1] (List.ofFn (Fin.elim0 : Fin 0 → P[1]))
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsRegular.nil P[1] P[1]
  jacobian := by
    have := sec5h_w_isEmptyArity
    rw [Matrix.det_isEmpty]
    exact isUnit_one

/-- Single-presentation data for the identity presentation of the line, with selector `1`. -/
private def sec5h_w_single : SingleData (Graph.identityChart 1) where
  f := sec5h_w_frame
  dim := 1
  aux := Graph.identityChart 1
  lift := fun _ ↦ (MvPolynomial.X 0 : P[1])
  lift_spec := fun k ↦ by
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rw [Graph.identityChart_map]
    rfl
  sel := (1 : P[1] ⊗[S] P[1])
  sel_spec := sec5h_c_sel _ _ _ _ rfl rfl

end Sec5hNotInitialHelpers

/-! ### Lemma 5.5.8: failure of initiality -/

section NotInitial

/-- Paper: Complete Lemma A.5.5.9, p. 542, `lem:i46-not-initial`, first assertion, ADI TeX lines 4341–4357. For the
standard parameter `t` and the identity presentation of `R = S[t]` (toric, empty list; for a framed
presentation of the identity chart an empty list forces the augmentation to be the identity
coordinate change `P = S[t] ≅ R`), and the
toric presentation `S[y] ≅ R`, `y ↦ t + 1`, with empty regular kernel list, there is no admissible
map between them: a compatible map must send `t` to `y − 1`, whereas `Ψ²(y − 1) = y² − 1 ≠ (y − 1)²`.
Consequently the comma category `(j ↓ S[y])` of the single-presentation diagram is empty, and `j`
fails the homotopy initiality criterion on `𝒯_R`. -/
theorem notInitial_comma (T : SingleData (Graph.identityChart 1)) (hT : T.f.data.arity = 0)
    (V : SitePresentation P[1] P[1])
    (hVt : V.lambda.IsLine (MvPolynomial.X 0) ∧
      V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1) ∧ V.arity = 0) :
    (∀ ρ : P[T.f.vars] →ₐ[S] P[1], ¬ IsAdmissible (T.f.data.toSite T.f.regular) V ρ) ∧
      IsEmpty (CostructuredArrow (tensorDiagram T) ⟨CommAlgCat.of S P[1], V⟩) := by
  have _ := hT
  have hx : T.f.data.ε (MvPolynomial.X (T.f.coord 0)) = MvPolynomial.X 0 := by
    have h0 := DFunLike.congr_fun T.f.extendsChart (MvPolynomial.X 0)
    rw [Graph.identityChart_map, AlgHom.comp_apply, MvPolynomial.rename_X] at h0
    exact h0
  refine ⟨fun ρ hρ ↦ ?_, ⟨fun a ↦ ?_⟩⟩
  · refine sec5h_d_core V hVt.1 hVt.2.1 (ρ (MvPolynomial.X (T.f.coord 0))) ?_ ?_
    · refine (TauCeti.PreLambdaStructure.isLine_iff _).2 fun n hn ↦ ?_
      refine (hρ.1 n (MvPolynomial.X (T.f.coord 0))).symm.trans ?_
      exact (congrArg ρ ((T.f.toric (T.f.coord 0)).lambda_eq_zero hn)).trans (map_zero ρ)
    · exact (DFunLike.congr_fun hρ.2.1 (MvPolynomial.X (T.f.coord 0))).trans hx
  · exact sec5h_d_word T V hVt.1 hVt.2.1 a.left a.hom.1 a.hom.2

/-- Paper: Complete Lemma A.5.5.9, p. 542, second assertion, ADI TeX lines 4341–4357. In a category of sequences with
a second index `b ≠ a` (`a` playing the role of `∗`) the constant-`a` sequences need not compute
derived sections: the diagram equal to `ℤ` on the pure-`b` sequences (identities between them) and `0`
elsewhere has the nonzero global section `1` on the pure-`b` sequences, while its restriction to the
constant-`a` sequences vanishes; restriction is not a quasi-isomorphism. -/
theorem notInitial_sequences {I : Type u} (a b : I) (_hab : a ≠ b) :
    ∃ F : Word I ⥤ ModuleCat.{0} S, ¬ QuasiIso (altRestrict (fun _ : PUnit.{u + 1} ↦ a) F) := by
  refine ⟨sec5h_pure b, fun hq ↦ ?_⟩
  have hsub : Subsingleton (∀ w : Fin 1 → PUnit.{u + 1}, PLift (∀ _ : Fin 1, a = b) → S) :=
    ⟨fun _ _ ↦ funext fun _ ↦ funext fun p ↦ absurd (p.down 0) _hab⟩
  have hZ : IsZero ((altComplex (relabel (fun _ : PUnit.{u + 1} ↦ a) ⋙ sec5h_pure b)).X 0) :=
    @ModuleCat.isZero_of_subsingleton _ _
      (ModuleCat.of S (∀ w : Fin 1 → PUnit.{u + 1}, PLift (∀ _ : Fin 1, a = b) → S)) hsub
  have hL : (altComplex (relabel (fun _ : PUnit.{u + 1} ↦ a) ⋙ sec5h_pure b)).ExactAt 0 :=
    ShortComplex.exact_of_isZero_X₂ _ hZ
  have hK : (altComplex (sec5h_pure b)).ExactAt 0 :=
    (quasiIsoAt_iff_exactAt' (altRestrict (fun _ : PUnit.{u + 1} ↦ a) (sec5h_pure b)) 0 hL).1
      inferInstance
  have hex := (HomologicalComplex.exactAt_iff' (altComplex (sec5h_pure b)) 0 0 1
    (by simp) (by simp)).1 hK
  obtain ⟨x, hx0, hdx⟩ := sec5h_pure_cycle b
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex x hdx
  have hd0 : (altComplex (sec5h_pure b)).d 0 0 = 0 :=
    (altComplex (sec5h_pure b)).shape 0 0 (by simp)
  apply hx0
  rw [← hy]
  change ((altComplex (sec5h_pure b)).d 0 0).hom y = 0
  rw [hd0]
  rfl

/-- Paper: Complete Lemma A.5.5.9, p. 542. Joint non-vacuity: single-presentation data for the identity
presentation of `S[t]` exist, and so does the presentation `S[y] ≅ S[t]`, `y ↦ t + 1`, with empty
regular list (which admits its identity as an admissible endomorphism, so the obstruction concerns
the comparison with `j`). -/
theorem notInitial_witness :
    ∃ (T : SingleData (Graph.identityChart 1)) (V : SitePresentation P[1] P[1]),
      T.f.data.arity = 0 ∧
      V.lambda.IsLine (MvPolynomial.X 0) ∧
      V.ε = MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0 + 1) ∧ V.arity = 0 ∧
      IsAdmissible V V (AlgHom.id S P[1]) := by
  exact ⟨sec5h_w_single, sec5h_d_V, rfl, (toric_polynomial (Fin 1)).choose_spec.2.2 0, rfl, rfl,
    isAdmissible_id _⟩

end NotInitial

end Masullo.ADI.Globalization
