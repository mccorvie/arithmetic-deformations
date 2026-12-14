module

public import Masullo.ArithmeticDeformations.II.Sec10h
public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import Masullo.ArithmeticDeformations.II.Sec7h
import Masullo.ArithmeticDeformations.II.Sec10i_Imports

/-! ADII v1, §10.5, pp. 37–39 (TeX lines 2879–3117). The cyclotomic points `O_m ⊂ k_m`
of Habiro's ring, derived base change, the de Rham targets, the rational comparison of
Theorem 10.5.1 (pointwise, and natural with the specified normalization of `β_{t_m}` and
étale descent) and Example 10.5.1. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits

/-! ### The cyclotomic points `O_m` and `k_m` -/

section Points

local notation "S" => Polynomial ℤ

/-- Paper: §10.5, p. 37. A point of `ℋ`: a ring map `f : S → T` killing some `a_n`,
through `ℋ → S/(a_n)`. -/
@[expose] def habiroPoint {T : Type} [CommRing T] (f : S →+* T) (n : ℕ) (hn : f (a n) = 0) :
    Habiro →+* T :=
  (Ideal.Quotient.lift (habiroSystem.level n) f (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, hn, mul_zero])).comp (proj n)

/-- Paper: §10.5, p. 37. On `S` the point is the given map. -/
theorem habiroPoint_algebraMap {T : Type} [CommRing T] (f : S →+* T) (n : ℕ)
    (hn : f (a n) = 0) (s : S) : habiroPoint f n hn (algebraMap S Habiro s) = f s := by
  rw [habiroPoint, RingHom.comp_apply]
  exact (congrArg _ (proj_ofS n s)).trans (Ideal.Quotient.lift_mk _ _ _)

/-- Paper: §10.5, p. 37. For `m = 1` we use `t_1 = h`: indeed `Φ_1(q) = q − 1 = h`. -/
theorem cycl_one : cycl 1 = h := by
  rw [cycl, Polynomial.cyclotomic_one, h]

/-- Paper: Theorem 10.5.1 (proof), p. 37. `[1]_q = 1`. -/
theorem qInt_one : qInt 1 = 1 := by
  rw [qInt_eq_sum, Finset.sum_range_one, pow_zero]

/-- Paper: §10.5, p. 37. `O_m = ℤ[ζ_m] ⊂ k_m = ℚ(ζ_m)`. For `m = 1`, `O_1 = ℤ`. -/
@[expose] def Om (m : ℕ) [NeZero m] : Subalgebra ℤ (CyclotomicField m ℚ) :=
  Algebra.adjoin ℤ {zeta m}

/-- Paper: §10.5, p. 37. The element `ζ_m ∈ O_m`. -/
@[expose] def zetaO (m : ℕ) [NeZero m] : Om m := ⟨zeta m, Algebra.subset_adjoin rfl⟩

/-- Paper: §10.5, p. 37. The specialization `S → O_m`, `q ↦ ζ_m`. -/
@[expose] def evalZetaO (m : ℕ) [NeZero m] : S →+* Om m :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (zetaO m)

/-- Paper: §10.5, p. 37. `a_m(ζ_m) = 0`. -/
theorem evalZetaO_a (m : ℕ) [NeZero m] : evalZetaO m (a m) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hz : zetaO (n + 1) ^ (n + 1) = 1 :=
    Subtype.ext ((zeta_isPrimitiveRoot (n + 1)).pow_eq_one)
  rw [a_succ, map_mul, map_sub, map_one, map_pow, evalZetaO, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, hz, sub_self, mul_zero]

/-- Paper: §10.5, p. 37. The point `q ↦ ζ_m` of `ℋ` with values in `O_m`. -/
@[expose] def zetaOHom (m : ℕ) [NeZero m] : Habiro →+* Om m :=
  habiroPoint (evalZetaO m) m (evalZetaO_a m)

/-- Paper: §10.5, p. 37. `O_m` as an `ℋ`-module through `q ↦ ζ_m`. -/
@[expose] def OmModule (m : ℕ) [NeZero m] : ModuleCat.{0} Habiro :=
  (ModuleCat.restrictScalars (zetaOHom m)).obj (ModuleCat.of (Om m) (Om m))

/-- Paper: §10.5, p. 37. `k_m` as an `ℋ`-module through `q ↦ ζ_m`. -/
@[expose] def kmModule (m : ℕ) [NeZero m] : ModuleCat.{0} Habiro :=
  (ModuleCat.restrictScalars (zetaHom m)).obj
    (ModuleCat.of (CyclotomicField m ℚ) (CyclotomicField m ℚ))

end Points

/-! ### Derived base change and the de Rham targets -/

section Targets

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Equation (10.5.2), p. 37. Derived extension of scalars `K ↦ K ⊗ᴸ_R T` along a
ring map `f : R → T`. -/
@[expose] def derivedBaseChange {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (K : DerivedCategory (ModuleCat.{0} R)) : DerivedCategory (ModuleCat.{0} T) :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} f).functor.obj K

/-- Paper: Equation (10.5.2), p. 37. The algebraic de Rham complex
`Ω^•_{(A ⊗_ℤ T)/T}` of a smooth `ℤ`-algebra `A` after base change to `T`, as an object
of `D(T)`. For `T = k_m` it computes the de Rham cohomology of the affine scheme
`Spec(A ⊗ k_m)`. -/
@[expose] def deRhamOver (T : Type) [CommRing T] (A : SmoothZ) :
    DerivedCategory (ModuleCat.{0} T) :=
  DerivedCategory.Q.obj
    ((KaehlerDifferential.deRhamComplex T (TensorProduct ℤ T A.obj)).extend
      ComplexShape.embeddingUpNat)

/-- Paper: Equation (10.5.2), p. 37. The algebraic de Rham complex `Ω^•_{(A ⊗_ℤ T)/T}` of a
smooth `ℤ`-algebra `A` after base change to `T`, as a cochain complex (the complex
underlying `deRhamOver`). -/
@[expose] def deRhamComplexOver (T : Type) [CommRing T] (A : SmoothZ) :
    CochainComplex (ModuleCat.{0} T) ℕ :=
  KaehlerDifferential.deRhamComplex T (TensorProduct ℤ T A.obj)

end Targets

/-! ### Theorem 10.5.1 -/

section Rational

open CochainComplex.DerivedTensor
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Theorem 10.5.1, p. 37. The scalar `[m]_q`, `m ≥ 1`, is regular on `ℋ`, as a
product of the regular scalars `t_j`, `j ∣ m`, `j > 1`. -/
theorem qInt_isSMulRegular {m : ℕ} (hm : 1 ≤ m) :
    IsSMulRegular Habiro (algebraMap S Habiro (qInt m)) := by
  rw [qInt_eq_prod_cycl (by omega : 0 < m), map_prod]
  refine (Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb => ha.mul hb)
    isRegular_one.left fun j hj => ?_).isSMulRegular
  obtain ⟨hj1, hjm⟩ := Finset.mem_erase.mp hj
  have hj0 : j ≠ 0 := fun h0 => (Nat.pos_of_mem_divisors hjm).ne' h0
  exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨j, by omega, rfl⟩)).left

/-- Paper: Theorem 10.5.1, p. 37. Joint non-vacuity of the hypotheses of
`rational_comparison`: the derived cyclotomic completion `C_ν(A)` and its décalage
`Lη_{[m]_q} C_ν(A)` exist. -/
theorem rational_comparison_hypotheses (ν : Enlargement) (A : SmoothZ) (m : ℕ) [NeZero m] :
    ∃ C L : DerivedCategory (ModuleCat.{0} Habiro),
      IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C ∧
        IsLEta (algebraMap S Habiro (qInt m)) C L := by
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (derivedTotal (enlargedData ν) A)
  obtain ⟨L, hL⟩ := exists_isLEta (qInt_isSMulRegular (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))) C
  exact ⟨C, L, hC, hL⟩

/-- Paper: Theorem 10.5.1, p. 37. Joint non-vacuity of the hypotheses of
`rational_comparison_cycl`: the derived cyclotomic completion `C_ν(A)` and its décalage
`Lη_{t_m} C_ν(A)` by the regular scalar `t_m` exist. -/
theorem rational_comparison_cycl_hypotheses (ν : Enlargement) (A : SmoothZ) {m : ℕ}
    (hm : 1 < m) :
    ∃ C L : DerivedCategory (ModuleCat.{0} Habiro),
      IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C ∧
        IsLEta (algebraMap S Habiro (cycl m)) C L := by
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (derivedTotal (enlargedData ν) A)
  obtain ⟨L, hL⟩ := exists_isLEta
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)).left C
  exact ⟨C, L, hC, hL⟩

end Rational

section Sec10iNerveRegular

open CategoryTheory Limits _root_.Masullo.ADII.Affine
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

/-- Termwise regularity passes to the extension of a complex by zero. -/
private theorem sec10i_extend_regular {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℕ) (r : R) (hK : ∀ n, IsSMulRegular (K.X n) r)
    (i : ℤ) : IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) r := by
  by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := K.extendXIso ComplexShape.embeddingUpNat hn
    intro x y hxy
    have hxy' : r • x = r • y := hxy
    have h := congrArg e.hom.hom hxy'
    rw [map_smul, map_smul] at h
    exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance (hK n h)
  · have hz : IsZero ((K.extend ComplexShape.embeddingUpNat).X i) :=
      K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩)
    have := ModuleCat.subsingleton_of_isZero hz
    intro x y _
    exact Subsingleton.elim x y

/-- Regularity of a scalar passes to a filtered colimit of cosimplicial `ℋ`-algebras, in
each cosimplicial degree. -/
private theorem sec10i_colimit_regular {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro)) (n : ℕ) (t : Habiro)
    (h : ∀ k, IsSMulRegular ((F.obj k).obj ⦋n⦌) t) :
    IsSMulRegular ((colimit F).obj ⦋n⦌) t := by
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌
  let G := ev ⋙ forget (CommAlgCat.{0} Habiro)
  have hc : IsColimit (G.mapCocone (colimit.cocone F)) :=
    isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit F))
  intro x y hxy
  obtain ⟨k, (a : (F.obj k).obj ⦋n⦌), (b : (F.obj k).obj ⦋n⦌), ha, hb⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
  have ha' : ((colimit.ι F k).app ⦋n⦌).hom a = x := ha
  have hb' : ((colimit.ι F k).app ⦋n⦌).hom b = y := hb
  have hxy' : t • x = t • y := hxy
  rw [← ha', ← hb', ← map_smul, ← map_smul] at hxy'
  obtain ⟨W, u, hu⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hc (i := k) (t • a) (t • b)).mp hxy'
  have hu' : ((F.map u).app ⦋n⦌).hom (t • a) = ((F.map u).app ⦋n⦌).hom (t • b) := hu
  rw [map_smul, map_smul] at hu'
  have hW := h W hu'
  have hw : ∀ c : (F.obj k).obj ⦋n⦌, ((colimit.ι F k).app ⦋n⦌).hom c =
      ((colimit.ι F W).app ⦋n⦌).hom (((F.map u).app ⦋n⦌).hom c) := fun c =>
    (congrArg (fun φ : F.obj k ⟶ colimit F => (φ.app ⦋n⦌).hom c) (colimit.w F u)).symm
  rw [← ha', ← hb']
  exact (hw a).trans ((congrArg _ hW).trans (hw b).symm)

/-- Lemma 10.4.1 as a statement about the `ℋ`-module `B̂^ν`. -/
private theorem sec10i_envelope_regular {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) {m : ℕ} (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) :
    IsSMulRegular (U.enlargedEnvelope ν) (algebraMap S Habiro c) := by
  have key : algebraMap Habiro (U.enlargedEnvelope ν) (algebraMap S Habiro c) =
      (U.GνSystem ν).of (algebraMap S (U.enlarged ν) c) :=
    habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id _ c
  intro x y hxy
  have hxy' : algebraMap S Habiro c • x = algebraMap S Habiro c • y := hxy
  rw [Algebra.smul_def, Algebra.smul_def, key] at hxy'
  exact enlargedEnvelope_regular U ν hm hc hxy'

end Sec10iNerveRegular

section Rational

open CochainComplex.DerivedTensor
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Theorem 10.5.1 (proof), p. 37, with Lemma 10.4.1. For `m > 1` and
`c = t_m` or `c = [m]_q`, the scalar `c` is termwise regular on the nerve complex
`E_ν(A)` of (10.1.2): the terms are filtered colimits of the algebras `B̂^ν`, on which `c`
is regular by `enlargedEnvelope_regular`. -/
theorem nerve_regular (ν : Enlargement) (A : SmoothZ) {m : ℕ} (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) (i : ℤ) :
    IsSMulRegular (((totalComplex (enlargedData ν) A).extend ComplexShape.embeddingUpNat).X i)
      (algebraMap S Habiro c) := by
  have := Affine.generatingSets_filtered A
  exact sec10i_extend_regular _ _ (fun n => sec10i_colimit_regular (stages (enlargedData ν) A) n _
    fun V => sec10i_envelope_regular ((Affine.stage A V).blocks n) ν hm hc) i

end Rational

/-! ### Theorem 10.5.1: naturality, the normalization of `β_{t_m}`, and descent -/

section RationalNatural

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings Simplicial
open _root_.Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)
local notation "DR[" T "," A "]" => (deRhamComplexOver T A)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Example 10.6.1, p. 39 (also Theorem 10.5.1, p. 37). A polynomial as an element of
the enlargement `B^ν`. -/
@[expose] def ofPν {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (ν : Enlargement) (f : P[e]) : U.enlarged ν :=
  U.toEnlarged ν (algebraMap P[e] (U.toAmbient.Bf U.J) f)

/-- Paper: Equation (10.1.2), p. 32; Theorem 10.5.1, p. 37. The map of nerve complexes
`E_ν(A) → E_ν(B)` induced by a map `f : A → B` of smooth `ℤ`-algebras (pullback of the
cosimplicial algebras `E^•_ν`, then the alternating complex). -/
@[expose] def nerveArrow (ν : Enlargement) {A B : SmoothZ} (f : A ⟶ B) : E[ν,A] ⟶ E[ν,B] :=
  HomologicalComplex.extendMap
    ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).map
      (Functor.whiskerRight (commonMap (enlargedData ν) f)
        (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
          forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro))))
    ComplexShape.embeddingUpNat

/-- Paper: Theorem 10.5.1 (proof), pp. 37–38. The `e`-th power of the variable labelled
`i` in block `b` of the stage presentation `P_V(n)`, in the completed enlargement
`B̂^ν(P_V(n))`. -/
@[expose] def labelPower (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj)
    (n e : ℕ) (b : Fin (n+1)) (i : Fin V.val.card) :
    (((stage A V).blocks n).GνSystem ν).limit :=
  let U := (stage A V).blocks n
  (U.GνSystem ν).of (ofPν U ν (MvPolynomial.X (finProdFinEquiv (b, i)) ^ e))

/-- Paper: Equation (10.1.2), p. 32; Theorem 10.5.1 (proof), p. 38. An element of the stage
`B̂^ν(P_V(n))` as a degree-`n` cochain of the nerve `E_ν(A)`. -/
@[expose] def stageClass (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj) (n : ℕ)
    (b : (((stage A V).blocks n).GνSystem ν).limit) : E[ν,A].X (n : ℤ) :=
  let x : (totalComplex (enlargedData ν) A).X n :=
    ((colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌).hom b
  ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl).inv x

/-- Paper: Theorem 10.5.1, pp. 37–38 (TeX lines 2906–2920, 3060–3117). For `m > 1`, the
normalization of `β_{t_m}`: there is an isomorphism of complexes
`θ : Ω^•_{(A ⊗ k_m)/k_m} ≅ (H^•(E_ν(A)/t_m), β_{t_m}) ⊗_ℋ k_m` such that
* the raw fibre `E_ν(A) ⊗_ℋ k_m` computes `C_ν(A) ⊗ᴸ_ℋ k_m` for every choice of `C_ν(A)`;
* in each degree `i` the Bockstein term is identified with `H^i` of the raw fibre by the
  map sending the class of a representative `x` to the homology class of `1 ⊗ x`;
* `θ` sends the form `a₀ da₁ ∧ … ∧ daₙ` (labels `aⱼ` of a generating set `V`) to the class of
  the explicit cochain `X^e_{0,a₀} ∏ᵢ uᵢ` with `t_m uᵢ = X^e_{i,aᵢ} − X^e_{i−1,aᵢ}` (the
  divided differences), where `e = m` for prime powers or for `ν = Ad`, and `e = 1` for
  `ν = ord` and `m` not a prime power.
On the line at `m = 2` this pins `β_{t₂}[X²] = +[u₀₁]` (with `X₁² − X₀² = t₂ u₀₁`), which
the divisibility statements alone never test. -/
theorem beta_normalization (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro (cycl m)
    let D := DR[k,A]
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := bockstein t E[ν,A] (nerve_regular ν A hm (isCyclOrQInt_cycl m))
    let R := G.obj E[ν,A]
    ∃ θ : D.extend ComplexShape.embeddingUpNat ≅ G.obj W,
      (∀ C, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
        Nonempty (DerivedCategory.Q.obj R ≅ derivedBaseChange (zetaHom m) C)) ∧
      (∀ i, ∃ ρ : (G.obj W).X i ≅ R.homology i,
        ∀ x : decalageCycles t E[ν,A] i, ∃ z : R.cycles i,
          R.iCycles i z = (1 : k) ⊗ₜ[Habiro,zetaHom m] x.val ∧
          ρ.hom ((1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] i) x)) =
            R.homologyπ i z) ∧
      ∀ (V : generatingSets A.obj) (n : ℕ) (j : Fin (n+1) → Fin V.val.card) (e : ℕ),
        ((e = m ∧ (IsPrimePow m ∨ ν = .ad)) ∨ (e = 1 ∧ ¬ IsPrimePow m ∧ ν = .ord)) →
        let a := fun i => (1 : k) ⊗ₜ[ℤ] (V.val.equivFin.symm (j i)).val
        let α : D.X n := a 0 • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
          (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (a i.succ))
        let Y := labelPower ν A V n e
        let U := (stage A V).blocks n
        ∃ (u : Fin n → (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
          (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
            Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) ∧
          x.val = stageClass ν A V n (Y 0 (j 0) * ∏ i, u i) ∧
          θ.hom.f n ((D.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := n) rfl).inv α) =
            (1 : k) ⊗ₜ[Habiro,zetaHom m]
              (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) x) := by
  sorry

/-- Paper: Theorem 10.5.1, pp. 37–38 (TeX lines 2906–2920, 3060–3101). The rational
comparison as a natural equivalence, with étale descent. For `c = [m]_q` (`m ≥ 1`) or
`c = t_m` (`m > 1`), with `t` its image in `ℋ`, `c` is termwise regular on the nerve
`E_ν(A)`, and there are functors `K, D, W` from smooth `ℤ`-algebras to complexes over
`k_m = ℚ(ζ_m)` with:
* `K(A) ≅ η_t E_ν(A) ⊗_ℋ k_m` termwise, for every `A`, and `K(A)` computes
  `(Lη_t C_ν(A)) ⊗ᴸ_ℋ k_m` for every choice of `C_ν(A)` and of the décalage;
* `D(A) ≅ Ω^•_{(A ⊗ k_m)/k_m}` for every `A`;
* naturality: for every `f : A → B` the map `K(f)` is the base change of a map
  `u : η_t E_ν(A) → η_t E_ν(B)` restricting the nerve map `nerveArrow ν f`, and `D(f)` is
  the pullback of forms, `b da₁ ∧ … ∧ daₙ ↦ f(b) df(a₁) ∧ … ∧ df(aₙ)`;
* a zigzag `K → W ← D` of natural quasi-isomorphisms;
* normalization (p. 38, TeX lines 3062–3101; used at p. 44, TeX lines 3635–3636): for
  `m > 1` write `c = t_m b` with `b(ζ_m) ≠ 0` (for the primitive choice `b = 1`); then both
  legs land in the same Bockstein model `(H^•(E_ν(A)/t_m), β_{t_m}) ⊗_ℋ k_m` through one
  isomorphism `γ`, the right leg agrees with `beta_normalization`'s `θ` on forms, and the
  left leg sends the class of `x` in degree `n` to `b(ζ_m)ⁿ` times its Bockstein class.
  This rules out negating `l` and fixes the factor `(1+i)ⁿ` at `m = 4`, `c = [4]`;
* descent (p. 37, last sentence; TeX lines 2918–2919, with p. 38, TeX lines 3094–3101): on
  every smooth scheme `Y` the étale hypercohomologies of `K` and `D` agree, so the affine
  comparisons give the de Rham hypercohomology of `Y`.
This uses the explicit nerve as a model of the fibre; it does not construct a functorial
derived completion before specialization. The pointwise corollaries are
`rational_comparison` and `rational_comparison_cycl`. -/
theorem rational_natural (ν : Enlargement) (m : ℕ) [NeZero m] {c : S}
    (hc : c = qInt m ∨ 1 < m ∧ c = cycl m) :
    let k := CyclotomicField m ℚ
    let t := algebraMap S Habiro c
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let up := ComplexShape.embeddingUpNat
    ∃ (reg : ∀ (A : SmoothZ) i, IsSMulRegular (E[ν,A].X i) t)
      (K D W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} k) ℕ)
      (κ : ∀ A, (K.obj A).extend up ≅ G.obj (decalage t E[ν,A] (reg A)))
      (ω : ∀ A, D.obj A ≅ DR[k,A]) (l : K ⟶ W) (r : D ⟶ W),
      (∀ (A : SmoothZ) C L, IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C →
        IsLEta t C L → Nonempty (DerivedCategory.Q.obj ((K.obj A).extend up) ≅
          derivedBaseChange (zetaHom m) L)) ∧
      (∀ {A B : SmoothZ} (f : A ⟶ B),
        let g := Algebra.TensorProduct.map (AlgHom.id k k) f.hom.hom.toIntAlgHom
        let v := (ω A).inv ≫ D.map f ≫ (ω B).hom
        ∃ u : decalage t E[ν,A] (reg A) ⟶ decalage t E[ν,B] (reg B),
          (∀ i (x : decalageCycles t E[ν,A] i),
            ((u.f i).hom x : decalageCycles t E[ν,B] i).val = (nerveArrow ν f).f i x.val) ∧
          HomologicalComplex.extendMap (K.map f) up ≫ (κ B).hom = (κ A).hom ≫ G.map u ∧
          ∀ n (b : k ⊗[ℤ] A.obj) (x : Fin n → k ⊗[ℤ] A.obj),
            v.f n (b • exteriorPower.ιMulti (k ⊗[ℤ] A.obj) n
              (fun i => KaehlerDifferential.D k (k ⊗[ℤ] A.obj) (x i))) =
              g b • exteriorPower.ιMulti (k ⊗[ℤ] B.obj) n
                (fun i => KaehlerDifferential.D k (k ⊗[ℤ] B.obj) (g (x i)))) ∧
      (∀ A, QuasiIso (l.app A) ∧ QuasiIso (r.app A)) ∧
      (∀ hm : 1 < m, ∃ b : S, c = cycl m * b ∧ evalZeta m b ≠ 0 ∧
        ∀ A : SmoothZ,
          let t₀ := algebraMap S Habiro (cycl m)
          let Z := bockstein t₀ E[ν,A] (nerve_regular ν A hm (Or.inl rfl))
          ∃ γ : (W.obj A).extend up ≅ G.obj Z,
            HomologicalComplex.extendMap (r.app A) up ≫ γ.hom =
              HomologicalComplex.extendMap (ω A).hom up ≫
                (beta_normalization ν A hm).choose.hom ∧
            let π := (κ A).inv ≫ HomologicalComplex.extendMap (l.app A) up ≫ γ.hom
            ∀ (n : ℕ) (x : decalageCycles t E[ν,A] n),
              ∃ y : decalageCycles t₀ E[ν,A] n, y.val = x.val ∧
                π.f n ((1 : k) ⊗ₜ[Habiro,zetaHom m] x) =
                  (evalZeta m b ^ n) ⊗ₜ[Habiro,zetaHom m]
                    (Submodule.Quotient.mk (p := bocksteinRel t₀ E[ν,A] n) y)) ∧
      ∀ Y : Descent.smoothSchemes.FullSubcategory,
        Nonempty (Descent.etaleSections Y K ≅ Descent.etaleSections Y D) := by
  sorry

end RationalNatural

/-! ### Theorem 10.5.1: the pointwise statements

These are consequences of `beta_normalization` and `rational_natural`, so they are placed
after them. -/

section Sec10iPointwiseHelpers

attribute [local instance] HasDerivedCategory.standard

/-- A zigzag of quasi-isomorphisms of `ℕ`-indexed complexes gives an isomorphism in the
derived category of the extended complexes. -/
private theorem sec10i_zigzag_iso {k : Type} [CommRing k]
    {K D W DR : CochainComplex (ModuleCat.{0} k) ℕ} (l : K ⟶ W) (r : D ⟶ W) [QuasiIso l]
    [QuasiIso r] (ω : D ≅ DR) {X : DerivedCategory (ModuleCat.{0} k)}
    (e : DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) ≅ X) :
    Nonempty (X ≅ DerivedCategory.Q.obj (DR.extend ComplexShape.embeddingUpNat)) := by
  have hl : IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap l ComplexShape.embeddingUpNat)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have hr : IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap r ComplexShape.embeddingUpNat)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have hω : IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ω.hom ComplexShape.embeddingUpNat)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  exact ⟨e.symm ≪≫ asIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap l ComplexShape.embeddingUpNat)) ≪≫
    (asIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap r ComplexShape.embeddingUpNat))).symm ≪≫
    asIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ω.hom ComplexShape.embeddingUpNat))⟩

/-- The homology of an object of the derived category computed by a complex. -/
private theorem sec10i_homology_iso {k : Type} [CommRing k]
    {X : DerivedCategory (ModuleCat.{0} k)} (R : CochainComplex (ModuleCat.{0} k) ℤ)
    (e : DerivedCategory.Q.obj R ≅ X) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).obj X ≅ R.homology i) :=
  ⟨(DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) i).app R⟩

end Sec10iPointwiseHelpers

section RationalPointwise

open CochainComplex.DerivedTensor
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Theorem 10.5.1, p. 37. Rational comparison for the enlarged envelopes: for every
smooth finitely presented `ℤ`-algebra `A`, both `ν = ord, Ad` and every `m ≥ 1`,
`(Lη_{[m]_q} C_ν(A)) ⊗ᴸ_ℋ k_m ≃ Ω^•_{(A ⊗ k_m)/k_m}` in `D(k_m)`.
Deviation: the paper asserts a natural equivalence. `C_ν(A)` and `Lη` are recorded by the
relations `IsCyclotomicCompletion` and `IsLEta`, unique only up to non-unique isomorphism,
so the equivalence is stated for each `A` and every choice of `C_ν(A)` and of the
décalage. The natural version, with descent, is `rational_natural`. -/
theorem rational_comparison (ν : Enlargement) (A : SmoothZ) (m : ℕ) [NeZero m]
    {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C)
    (hL : IsLEta (algebraMap S Habiro (qInt m)) C L) :
    Nonempty (derivedBaseChange (zetaHom m) L ≅ deRhamOver (CyclotomicField m ℚ) A) := by
  obtain ⟨reg, K, D, W, κ, ω, l, r, h1, -, h3, -⟩ :=
    rational_natural ν m (c := qInt m) (Or.inl rfl)
  obtain ⟨e⟩ := h1 A C L hC hL
  have := (h3 A).1
  have := (h3 A).2
  exact sec10i_zigzag_iso (l.app A) (r.app A) (ω A) e

/-- Paper: Theorem 10.5.1, p. 37. For `m > 1` the same assertion holds with `t_m` in
place of `[m]_q`: `(Lη_{t_m} C_ν(A)) ⊗ᴸ_ℋ k_m ≃ Ω^•_{(A ⊗ k_m)/k_m}`.
Deviation: as in `rational_comparison`. -/
theorem rational_comparison_cycl (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) {C L : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C)
    (hL : IsLEta (algebraMap S Habiro (cycl m)) C L) :
    Nonempty (derivedBaseChange (zetaHom m) L ≅ deRhamOver (CyclotomicField m ℚ) A) := by
  obtain ⟨reg, K, D, W, κ, ω, l, r, h1, -, h3, -⟩ :=
    rational_natural ν m (c := cycl m) (Or.inr ⟨hm, rfl⟩)
  obtain ⟨e⟩ := h1 A C L hC hL
  have := (h3 A).1
  have := (h3 A).2
  exact sec10i_zigzag_iso (l.app A) (r.app A) (ω A) e

/-- Paper: Theorem 10.5.1, p. 37. For `m > 1` the cohomology in degree `i` of the raw
fibre `C_ν(A) ⊗ᴸ_ℋ k_m` is `Ω^i_{(A ⊗ k_m)/k_m}`.
Deviation: the paper says "canonically"; we record an isomorphism of `k_m`-modules for
each choice of `C_ν(A)`. -/
theorem rational_rawFibre_homology (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C) (i : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} (CyclotomicField m ℚ)) i).obj
        (derivedBaseChange (zetaHom m) C) ≅
      (KaehlerDifferential.deRhamComplex (CyclotomicField m ℚ)
        (TensorProduct ℤ (CyclotomicField m ℚ) A.obj)).X i) := by
  obtain ⟨θ, h1, h2, -⟩ := beta_normalization ν A hm
  obtain ⟨e⟩ := h1 C hC
  obtain ⟨ρ, -⟩ := h2 (i : ℤ)
  obtain ⟨e1⟩ := sec10i_homology_iso _ e (i : ℤ)
  exact ⟨e1 ≪≫ ρ.symm ≪≫ ((HomologicalComplex.eval _ _ (i : ℤ)).mapIso θ).symm ≪≫
    (KaehlerDifferential.deRhamComplex (CyclotomicField m ℚ)
      (TensorProduct ℤ (CyclotomicField m ℚ) A.obj)).extendXIso ComplexShape.embeddingUpNat
        (i := i) (i' := (i : ℤ)) rfl⟩

/-- Paper: Theorem 10.5.1, p. 37. For `m > 1`, `β_{t_m}` is the de Rham differential:
the Bockstein complex `(H^•(E_ν(A)/t_m), β_{t_m})` of the nerve, rationalized by the
termwise base change `− ⊗_ℋ k_m` (which is `− ⊗_ℤ ℚ` on modules killed by `t_m`), is
isomorphic as a complex to the de Rham complex `Ω^•_{(A ⊗ k_m)/k_m}`. The nerve
computes `C_ν(A)` modulo `t_m` by `enlarged_cyclotomic_quotient`.
Deviation: the paper identifies `H^i` with `Ω^i` by a specified map (`a` to its degree-zero
class and `da` to its Bockstein); we record an isomorphism of complexes here. The specified
normalization is `beta_normalization`. -/
theorem rational_bockstein_eq_deRham (ν : Enlargement) (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) :
    Nonempty (((ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (bockstein (algebraMap S Habiro (cycl m))
          ((totalComplex (enlargedData ν) A).extend ComplexShape.embeddingUpNat)
          (nerve_regular ν A hm (isCyclOrQInt_cycl m))) ≅
      (KaehlerDifferential.deRhamComplex (CyclotomicField m ℚ)
        (TensorProduct ℤ (CyclotomicField m ℚ) A.obj)).extend ComplexShape.embeddingUpNat) := by
  obtain ⟨θ, -⟩ := beta_normalization ν A hm
  exact ⟨θ.symm⟩

end RationalPointwise

/-! ### Example 10.5.1 -/

section Sec10iLineHelpers

open ToricPresentation

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- The Frobenius orbit of `[p]_q`: `φ^j([p]_q) = t_{p^{j+1}}`. -/
private theorem sec10i_orbit_qInt {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      algebraMap S P (cycl (p.val ^ (j + 1))) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ p.val :=
    (congrFun hφ _).trans (L.adams_q _ p.property.ne_zero)
  have key : ∀ j, (φ : P → P)^[j] (algebraMap S P (qInt p.val)) =
      ∑ i ∈ Finset.range p.val, ((algebraMap S P Polynomial.X) ^ (p.val ^ j)) ^ i := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]
  rw [← hφ, key, cycl, Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum]
  simp only [map_pow]

private theorem sec10i_mk_congr {M : Type*} [CommRing M] {N : Submonoid M} {a a' : M} {s s' : N}
    (ha : a = a') (hs : (s : M) = s') : Localization.mk a s = Localization.mk a' s' := by
  rw [ha, Subtype.ext hs]

private theorem sec10i_adams_iterate {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (p b : ℕ) (f : P) :
    (L.lambda.adams p)^[b + 1] f = L.lambda.adams (p ^ (b + 1)) f := by
  induction b with
  | zero => rw [zero_add, pow_one, Function.iterate_one]
  | succ b ih => rw [Function.iterate_succ_apply', ih, L.special.adams_adams, ← pow_succ']

/-- The Frobenius iterates `φ^b(ψ^p(f)/[p]_q)` of the first fraction lie in the `p`-primary
fractional factor. -/
private theorem sec10i_frac_iterate_mem {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (J : Ideal P) (p : Nat.Primes) {f : P} (hf : f ∈ J) (b : ℕ) :
    ∃ y : L.Ef J p, (y : Localization (L.denoms p)) =
      Localization.mk ((L.lambda.adams p.val)^[b + 1] f)
        ⟨(L.lambda.adams p.val)^[b] (algebraMap S P (qInt p.val)),
          (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
            (Submonoid.subset_closure ⟨b, rfl⟩)⟩ := by
  induction b with
  | zero => exact ⟨⟨L.fraction p f, Algebra.subset_adjoin ⟨f, hf, 0, rfl⟩⟩, rfl⟩
  | succ b ih =>
    obtain ⟨y, hy⟩ := ih
    have : Fact p.val.Prime := ⟨p.property⟩
    let := L.deltaRing p
    let := L.localizationDelta p
    have hfrobP : ∀ x : P, TauCeti.DeltaRing.frobenius p.val P x = L.lambda.adams p.val x :=
      fun x => (RingHom.congr_fun (TauCeti.DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
        (L.special.adamsRingHom p.property.ne_zero) _) x).trans
        (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x)
    have hmem : TauCeti.DeltaRing.frobenius p.val (Localization (L.denoms p))
        (y : Localization (L.denoms p)) ∈ L.Ef J p := by
      rw [TauCeti.DeltaRing.frobenius_apply]
      exact add_mem (pow_mem y.property _)
        (mul_mem (natCast_mem _ _) (L.delta_mem_Ef J p _ y.property))
    exact ⟨⟨_, hmem⟩,
      (congrArg (TauCeti.DeltaRing.frobenius p.val (Localization (L.denoms p))) hy).trans
        ((L.frobenius_localizationDelta_mk p _ _).trans
          (sec10i_mk_congr ((hfrobP _).trans (Function.iterate_succ_apply' _ _ _).symm)
            ((hfrobP _).trans (Function.iterate_succ_apply' _ _ _).symm)))⟩

/-- `t_{p^{b+1}}` is one of the denominators inverted in the `p`-primary factor. -/
private theorem sec10i_cycl_mem_denoms {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) (b : ℕ) : algebraMap S P (cycl (p.val ^ (b + 1))) ∈ L.denoms p := by
  rw [← sec10i_orbit_qInt L p b]
  exact (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨b, rfl⟩)

/-- For `f ∈ J` the fraction `ψ^{p^{b+1}}(f)/t_{p^{b+1}}` lies in the `p`-primary factor. -/
private theorem sec10i_exists_fraction {P : Type*} [CommRing P] [Algebra S P] (L : Ambient P)
    (J : Ideal P) (p : Nat.Primes) {f : P} (hf : f ∈ J) (b : ℕ) :
    ∃ y : L.Ef J p,
      algebraMap P (Localization (L.denoms p)) (algebraMap S P (cycl (p.val ^ (b + 1)))) * y =
        algebraMap P (Localization (L.denoms p)) (L.lambda.adams (p.val ^ (b + 1)) f) := by
  obtain ⟨y, hy⟩ := sec10i_frac_iterate_mem L J p hf b
  refine ⟨y, ?_⟩
  let d : L.denoms p := ⟨(L.lambda.adams p.val)^[b] (algebraMap S P (qInt p.val)),
    (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨b, rfl⟩)⟩
  have h1 : algebraMap P (Localization (L.denoms p)) d.val *
      Localization.mk ((L.lambda.adams p.val)^[b + 1] f) d =
        algebraMap P (Localization (L.denoms p)) ((L.lambda.adams p.val)^[b + 1] f) :=
    (congrArg (algebraMap P (Localization (L.denoms p)) d.val * ·)
      (Localization.mk_eq_mk'_apply _ d)).trans (IsLocalization.mk'_spec' _ _ d)
  rw [hy, ← sec10i_orbit_qInt L p b, ← sec10i_adams_iterate]
  exact h1

/-- In toric coordinates every Adams operation of positive order raises each variable to
its power. -/
private theorem sec10i_toric_adams_X {e : ℕ} (L : Ambient P[e]) (toric : L.IsToric) (i : Fin e)
    (m : ℕ) (hm : m ≠ 0) : L.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => rw [L.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := fun h0 => hm (by rw [h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    rw [← L.special.adams_adams, hb hb0, ← L.special.coe_adamsRingHom ha0, map_pow,
      L.special.coe_adamsRingHom ha0, ha ha0, ← pow_mul]

/-- A fraction of the `p`-primary factor with scalar denominator `c` and numerator `n`
gives `c · u = n` in `B`. -/
private theorem sec10i_include_spec {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation e R) (p : Nat.Primes) (c : S) (n : P[e])
    (y : V.toAmbient.Ef V.J p)
    (hy : algebraMap P[e] (Localization (V.toAmbient.denoms p)) (algebraMap S P[e] c) * y =
      algebraMap P[e] (Localization (V.toAmbient.denoms p)) n) :
    V.scalar c * V.toAmbient.includeFraction V.J p y =
      algebraMap P[e] (V.toAmbient.Bf V.J) n := by
  rw [ToricPresentation.scalar, ← (V.toAmbient.includeFraction V.J p).commutes,
    ← (V.toAmbient.includeFraction V.J p).commutes, ← map_mul]
  exact congrArg _ (Subtype.ext hy)

end Sec10iLineHelpers

section Line

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Example 10.5.1, pp. 38–39. The variable of block `j` in the two-block
presentation of a line. -/
@[expose] def lineVar (j : Fin 2) : P[(1 + 1) * 1] :=
  MvPolynomial.X (finProdFinEquiv (j, (0 : Fin 1)))

section Sec10iLineFraction

/-- The difference of the two block variables of a line lies in `J(1)`. -/
private theorem sec10i_lineVar_sub_mem {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation 1 R) : lineVar 1 - lineVar 0 ∈ (U.blocks 1).J := by
  refine RingHom.mem_ker.mpr ?_
  have h : (U.blocks 1).ε (lineVar 1 - lineVar 0) = 0 := by
    rw [U.blocks_eval, map_sub, lineVar, lineVar, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, sub_self]
  exact h

/-- At `m = p^{b+1}` the fraction `(X_1^m − X_0^m)/t_m` lies in the `p`-primary factor of
the two-block presentation of a line. -/
private theorem sec10i_line_fraction {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation 1 R) (p : Nat.Primes) (b : ℕ) :
    ∃ y : (U.blocks 1).toAmbient.Ef (U.blocks 1).J p,
      algebraMap P[(1 + 1) * 1] (Localization ((U.blocks 1).toAmbient.denoms p))
          (algebraMap S P[(1 + 1) * 1] (cycl (p.val ^ (b + 1)))) * y =
        algebraMap P[(1 + 1) * 1] (Localization ((U.blocks 1).toAmbient.denoms p))
          (lineVar 1 ^ (p.val ^ (b + 1)) - lineVar 0 ^ (p.val ^ (b + 1))) := by
  obtain ⟨y, hy⟩ := sec10i_exists_fraction (U.blocks 1).toAmbient (U.blocks 1).J p
    (sec10i_lineVar_sub_mem U) b
  refine ⟨y, hy.trans (congrArg _ ?_)⟩
  have hne : p.val ^ (b + 1) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [map_sub, lineVar, lineVar,
    sec10i_toric_adams_X (U.blocks 1).toAmbient (U.blocks 1).toric _ _ hne,
    sec10i_toric_adams_X (U.blocks 1).toAmbient (U.blocks 1).toric _ _ hne]

end Sec10iLineFraction

/-- Paper: Example 10.5.1, pp. 38–39. At `m = p^b` the element
`u_{01} = (X_1^m − X_0^m)/t_m` already belongs to the primewise envelope `B` of the
diagonal of a line: for any presentation of a line by one toric variable, the two-block
presentation has `t_m u_{01} = X_1^m − X_0^m` in `B`. -/
theorem lineFraction {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation 1 R) {m : ℕ}
    (hm : IsPrimePow m) :
    ∃ u : (U.blocks 1).toAmbient.Bf (U.blocks 1).J,
      (U.blocks 1).scalar (cycl m) * u =
        algebraMap P[(1 + 1) * 1] _ (lineVar 1 ^ m - lineVar 0 ^ m) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨y, hy⟩ := sec10i_line_fraction U ⟨p, hp.nat_prime⟩ b
  exact ⟨_, sec10i_include_spec (U.blocks 1) ⟨p, hp.nat_prime⟩ _ _ y hy⟩

/-- Paper: Example 10.5.1, pp. 38–39. Non-vacuity for the line: the identity evaluation
`S[T] → S[x]`, `T ↦ x`, is a presentation of the line by one toric variable (the identity
chart). -/
theorem line_chart : ∃ U : ToricPresentation 1 P[1], U.ε = AlgHom.id S P[1] :=
  ToricPresentation.exists_of_eval inferInstance _ Function.surjective_id

private theorem denominator_check (e : ℕ) :
    commonDenominators e ≤ nonZeroDivisors P[e] := by
  have hinj : Function.Injective (algebraMap S P[e]) := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.C_injective (Fin e) S
  refine Submonoid.closure_le.mpr ?_
  rintro x (⟨j, -, rfl⟩ | ⟨n, hn, rfl⟩)
  · refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    exact Polynomial.cyclotomic_ne_zero j ℤ (hinj (h0.trans (map_zero _).symm))
  · exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hn)

/-- Paper: Example 10.5.1, pp. 38–39. Joint non-vacuity for `lineFraction` and `line_cocycle`
on the identity chart of the line: at `m = 2` (a prime power) the two-block numerator
`X_1^m − X_0^m` is nonzero in the primewise envelope `B`. -/
theorem line_cocycle_inputs :
    ∃ U : ToricPresentation 1 P[1], U.ε = AlgHom.id S P[1] ∧
      IsPrimePow (2 : ℕ) ∧
      algebraMap P[(1+1)*1] ((U.blocks 1).toAmbient.Bf (U.blocks 1).J)
        (lineVar 1 ^ 2 - lineVar 0 ^ 2) ≠ 0 := by
  obtain ⟨U,hU⟩ := line_chart
  refine ⟨U,hU,Nat.prime_two.isPrimePow,?_⟩
  intro he
  have hc := congrArg (U.blocks 1).toCommon he
  rw [AlgHom.commutes, map_zero] at hc
  have inj : Function.Injective (algebraMap P[2] (Localization (commonDenominators 2))) :=
    IsLocalization.injective _ (denominator_check 2)
  have heq := inj (hc.trans (map_zero _).symm)
  let ev := MvPolynomial.aeval (R := S) (fun t : Fin ((1+1)*1) =>
    if (finProdFinEquiv.symm t : Fin (1+1) × Fin 1).1 = 1 then (1 : S) else 0)
  have ht := congrArg ev heq
  simp only [ev, lineVar, map_sub, map_pow, MvPolynomial.aeval_X, Equiv.symm_apply_apply, map_zero] at ht
  norm_num at ht

section Sec10iLineCocycle

private theorem sec10i_localized_coeff {P P' : Type} [CommRing P] [Algebra S P] [CommRing P']
    [Algebra S P'] {L : Ambient P} {J : Ideal P} {L' : Ambient P'} {J' : Ideal P'}
    (f : PresentationMap L J L' J') (p : Nat.Primes) (x : P) :
    f.localized p (algebraMap P (Localization (L.denoms p)) x) =
      algebraMap P' (Localization (L'.denoms p)) (f.toRingHom x) :=
  IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) x

/-- A coface `[1] → [2]` sends the fraction `(X_1^n − X_0^n)/c` to
`(X_{f(1)}^n − X_{f(0)}^n)/c`. -/
private theorem sec10i_coface_fraction {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation 1 R) (p : Nat.Primes) (c : S) (n : ℕ)
    (y : (U.blocks 1).toAmbient.Ef (U.blocks 1).J p)
    (hy : algebraMap P[(1 + 1) * 1] (Localization ((U.blocks 1).toAmbient.denoms p))
          (algebraMap S P[(1 + 1) * 1] c) * y =
        algebraMap P[(1 + 1) * 1] (Localization ((U.blocks 1).toAmbient.denoms p))
          (lineVar 1 ^ n - lineVar 0 ^ n)) (i : Fin 3) :
    algebraMap P[(2 + 1) * 1] (Localization ((U.blocks 2).toAmbient.denoms p))
        (algebraMap S P[(2 + 1) * 1] c) *
        (blockPresentationMap U (a := 1) (b := 2) i.succAbove).localized p y =
      algebraMap P[(2 + 1) * 1] (Localization ((U.blocks 2).toAmbient.denoms p))
        (MvPolynomial.X (finProdFinEquiv (i.succAbove 1, (0 : Fin 1))) ^ n -
          MvPolynomial.X (finProdFinEquiv (i.succAbove 0, (0 : Fin 1))) ^ n) := by
  have h := congrArg ((blockPresentationMap U (a := 1) (b := 2) i.succAbove).localized p) hy
  rw [map_mul, sec10i_localized_coeff, sec10i_localized_coeff, PresentationMap.over,
    blockPresentationMap_toRingHom] at h
  refine h.trans (congrArg _ ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, lineVar,
    MvPolynomial.rename_X, ToricPresentation.blockIndex, Equiv.symm_apply_apply]

/-- The fraction `u = (X_1^n − X_0^n)/t_{p^{b+1}}` of the `p`-primary factor is a cocycle:
`u₁₂ − u₀₂ + u₀₁ = 0`. -/
private theorem sec10i_cocycle {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation 1 R) (p : Nat.Primes) (b n : ℕ)
    (y : (U.blocks 1).toAmbient.Ef (U.blocks 1).J p)
    (hy : algebraMap P[(1 + 1) * 1] (Localization ((U.blocks 1).toAmbient.denoms p))
          (algebraMap S P[(1 + 1) * 1] (cycl (p.val ^ (b + 1)))) * y =
        algebraMap P[(1 + 1) * 1] (Localization ((U.blocks 1).toAmbient.denoms p))
          (lineVar 1 ^ n - lineVar 0 ^ n)) :
    ToricPresentation.fractionalMap
          (blockPresentationMap U (a := 1) (b := 2) (0 : Fin 3).succAbove)
          ((U.blocks 1).toAmbient.includeFraction (U.blocks 1).J p y) -
        ToricPresentation.fractionalMap
          (blockPresentationMap U (a := 1) (b := 2) (1 : Fin 3).succAbove)
          ((U.blocks 1).toAmbient.includeFraction (U.blocks 1).J p y) +
      ToricPresentation.fractionalMap
          (blockPresentationMap U (a := 1) (b := 2) (2 : Fin 3).succAbove)
          ((U.blocks 1).toAmbient.includeFraction (U.blocks 1).J p y) = 0 := by
  have hu : IsUnit (algebraMap P[(2 + 1) * 1] (Localization ((U.blocks 2).toAmbient.denoms p))
      (algebraMap S P[(2 + 1) * 1] (cycl (p.val ^ (b + 1))))) :=
    IsLocalization.map_units (Localization ((U.blocks 2).toAmbient.denoms p))
      (⟨_, sec10i_cycl_mem_denoms (U.blocks 2).toAmbient p b⟩ : (U.blocks 2).toAmbient.denoms p)
  have h0 := sec10i_coface_fraction U p _ n y hy 0
  have h1 := sec10i_coface_fraction U p _ n y hy 1
  have h2 := sec10i_coface_fraction U p _ n y hy 2
  have e01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have e00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have e11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have e10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have e21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  have e20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [e01, e00] at h0
  rw [e11, e10] at h1
  rw [e21, e20] at h2
  have hz : (blockPresentationMap U (a := 1) (b := 2) (0 : Fin 3).succAbove).localized p y -
      (blockPresentationMap U (a := 1) (b := 2) (1 : Fin 3).succAbove).localized p y +
      (blockPresentationMap U (a := 1) (b := 2) (2 : Fin 3).succAbove).localized p y = 0 := by
    refine (IsUnit.mul_right_eq_zero hu).mp ?_
    rw [mul_add, mul_sub, h0, h1, h2, ← map_sub, ← map_add]
    refine (congrArg _ ?_).trans (map_zero _)
    ring
  rw [ToricPresentation.fractionalMap_includeFraction,
    ToricPresentation.fractionalMap_includeFraction,
    ToricPresentation.fractionalMap_includeFraction, ← map_sub, ← map_add]
  exact (congrArg _ (Subtype.ext hz)).trans (map_zero _)

end Sec10iLineCocycle

/-- Paper: Example 10.5.1, pp. 38–39. On the identity chart of the line and at `m = p^b`, some
`u = u_{01}` with `t_m u = X_1^m − X_0^m` is a cocycle: its images under the three cofaces
`[1] → [2]` satisfy `u₁₂ − u₀₂ + u₀₁ = 0`. -/
theorem line_cocycle (U : ToricPresentation 1 P[1]) (hU : U.ε = AlgHom.id S P[1])
    {m : ℕ} (hm : IsPrimePow m) :
    let B := (U.blocks 1).toAmbient.Bf (U.blocks 1).J
    let δ := fun i : Fin 3 =>
      ToricPresentation.fractionalMap (blockPresentationMap U (a := 1) (b := 2) i.succAbove)
    ∃ u : B, (U.blocks 1).scalar (cycl m) * u =
        algebraMap P[(1 + 1) * 1] B (lineVar 1 ^ m - lineVar 0 ^ m) ∧
      δ 0 u - δ 1 u + δ 2 u = 0 := by
  intro B δ
  obtain ⟨p, k, hp, hk, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨y, hy⟩ := sec10i_line_fraction U ⟨p, hp.nat_prime⟩ b
  exact ⟨_, sec10i_include_spec (U.blocks 1) ⟨p, hp.nat_prime⟩ _ _ y hy,
    sec10i_cocycle U ⟨p, hp.nat_prime⟩ b _ y hy⟩

end Line

end Masullo.ADII.Hab
