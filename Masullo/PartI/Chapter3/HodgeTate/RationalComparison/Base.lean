module

public import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein
public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Pullbacks
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison_Imports

/-! Complete I.3.1.3.1. Cyclotomic points, the enlarged nerve and its fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits

/-! ### The cyclotomic points `O_m` and `k_m` -/

section Points

local notation "S" => Polynomial ℤ

/-- Paper: Complete §I.3.1.3. A point of `ℋ`: a ring map `f : S → T` killing some `a_n`,
through `ℋ → S/(a_n)`. -/
@[expose] def habiroPoint {T : Type} [CommRing T] (f : S →+* T) (n : ℕ) (hn : f (a n) = 0) :
    Habiro →+* T :=
  (Ideal.Quotient.lift (habiroSystem.level n) f (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, hn, mul_zero])).comp (proj n)

/-- Paper: Complete §I.3.1.3. On `S` the point is the given map. -/
theorem habiroPoint_algebraMap {T : Type} [CommRing T] (f : S →+* T) (n : ℕ)
    (hn : f (a n) = 0) (s : S) : habiroPoint f n hn (algebraMap S Habiro s) = f s := by
  rw [habiroPoint, RingHom.comp_apply]
  exact (congrArg _ (proj_ofS n s)).trans (Ideal.Quotient.lift_mk _ _ _)

/-- Paper: Complete §I.3.1.3. For `m = 1` we use `t_1 = h`: indeed `Φ_1(q) = q − 1 = h`. -/
theorem cycl_one : cycl 1 = h := by
  rw [cycl, Polynomial.cyclotomic_one, h]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. `[1]_q = 1`. -/
theorem qInt_one : qInt 1 = 1 := by
  rw [qInt_eq_sum, Finset.sum_range_one, pow_zero]

/-- Paper: Complete §I.3.1.3. `O_m = ℤ[ζ_m] ⊂ k_m = ℚ(ζ_m)`. For `m = 1`, `O_1 = ℤ`. -/
@[expose] def Om (m : ℕ) [NeZero m] : Subalgebra ℤ (CyclotomicField m ℚ) :=
  Algebra.adjoin ℤ {zeta m}

/-- Paper: Complete §I.3.1.3. The element `ζ_m ∈ O_m`. -/
@[expose] def zetaO (m : ℕ) [NeZero m] : Om m := ⟨zeta m, Algebra.subset_adjoin rfl⟩

/-- Paper: Complete §I.3.1.3. The specialization `S → O_m`, `q ↦ ζ_m`. -/
@[expose] def evalZetaO (m : ℕ) [NeZero m] : S →+* Om m :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (zetaO m)

/-- Paper: Complete §I.3.1.3. `a_m(ζ_m) = 0`. -/
theorem evalZetaO_a (m : ℕ) [NeZero m] : evalZetaO m (a m) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hz : zetaO (n + 1) ^ (n + 1) = 1 :=
    Subtype.ext ((zeta_isPrimitiveRoot (n + 1)).pow_eq_one)
  rw [a_succ, map_mul, map_sub, map_one, map_pow, evalZetaO, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, hz, sub_self, mul_zero]

/-- Paper: Complete §I.3.1.3. The point `q ↦ ζ_m` of `ℋ` with values in `O_m`. -/
@[expose] def zetaOHom (m : ℕ) [NeZero m] : Habiro →+* Om m :=
  habiroPoint (evalZetaO m) m (evalZetaO_a m)

/-- Paper: Complete §I.3.1.3. `O_m` as an `ℋ`-module through `q ↦ ζ_m`. -/
@[expose] def OmModule (m : ℕ) [NeZero m] : ModuleCat.{0} Habiro :=
  (ModuleCat.restrictScalars (zetaOHom m)).obj (ModuleCat.of (Om m) (Om m))

/-- Paper: Complete §I.3.1.3. `k_m` as an `ℋ`-module through `q ↦ ζ_m`. -/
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

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. Derived extension of scalars `K ↦ K ⊗ᴸ_R T` along a
ring map `f : R → T`. -/
@[expose] def derivedBaseChange {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (K : DerivedCategory (ModuleCat.{0} R)) : DerivedCategory (ModuleCat.{0} T) :=
  (derivedExtensionScalarsGeneral.{0, 0, 0} f).functor.obj K

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The algebraic de Rham complex
`Ω^•_{(A ⊗_ℤ T)/T}` of a smooth `ℤ`-algebra `A` after base change to `T`, as an object
of `D(T)`. For `T = k_m` it computes the de Rham cohomology of the affine scheme
`Spec(A ⊗ k_m)`. -/
@[expose] def deRhamOver (T : Type) [CommRing T] (A : SmoothZ) :
    DerivedCategory (ModuleCat.{0} T) :=
  DerivedCategory.Q.obj
    ((KaehlerDifferential.deRhamComplex T (TensorProduct ℤ T A.obj)).extend
      ComplexShape.embeddingUpNat)

/-- Paper: Complete Equation (I.3.1.3.6), p. 76. The algebraic de Rham complex `Ω^•_{(A ⊗_ℤ T)/T}` of a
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

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. The scalar `[m]_q`, `m ≥ 1`, is regular on `ℋ`, as a
product of the regular scalars `t_j`, `j ∣ m`, `j > 1`. -/
theorem qInt_isSMulRegular {m : ℕ} (hm : 1 ≤ m) :
    IsSMulRegular Habiro (algebraMap S Habiro (qInt m)) := by
  rw [qInt_eq_prod_cycl (by omega : 0 < m), map_prod]
  refine (Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb => ha.mul hb)
    isRegular_one.left fun j hj => ?_).isSMulRegular
  obtain ⟨hj1, hjm⟩ := Finset.mem_erase.mp hj
  have hj0 : j ≠ 0 := fun h0 => (Nat.pos_of_mem_divisors hjm).ne' h0
  exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨j, by omega, rfl⟩)).left

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Joint non-vacuity of the hypotheses of
`rational_comparison`: the derived cyclotomic completion `C_ν(A)` and its décalage
`Lη_{[m]_q} C_ν(A)` exist. -/
theorem rational_comparison_hypotheses (ν : Enlargement) (A : SmoothZ) (m : ℕ) [NeZero m] :
    ∃ C L : DerivedCategory (ModuleCat.{0} Habiro),
      IsCyclotomicCompletion (derivedTotal (enlargedData ν) A) C ∧
        IsLEta (algebraMap S Habiro (qInt m)) C L := by
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (derivedTotal (enlargedData ν) A)
  obtain ⟨L, hL⟩ := exists_isLEta (qInt_isSMulRegular (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))) C
  exact ⟨C, L, hC, hL⟩

/-- Paper: Complete Theorem I.3.1.3.1, p. 76. Joint non-vacuity of the hypotheses of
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

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76, with Lemma 10.4.1. For `m > 1` and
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

/-- Paper: ADII Example 10.6.1, p. 39 (also Theorem 10.5.1, p. 37). A polynomial as an element of
the enlargement `B^ν`. -/
@[expose] def ofPν {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
    (ν : Enlargement) (f : P[e]) : U.enlarged ν :=
  U.toEnlarged ν (algebraMap P[e] (U.toAmbient.Bf U.J) f)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42; Theorem 10.5.1, p. 37. The map of nerve complexes
`E_ν(A) → E_ν(B)` induced by a map `f : A → B` of smooth `ℤ`-algebras (pullback of the
cosimplicial algebras `E^•_ν`, then the alternating complex). -/
@[expose] def nerveArrow (ν : Enlargement) {A B : SmoothZ} (f : A ⟶ B) : E[ν,A] ⟶ E[ν,B] :=
  HomologicalComplex.extendMap
    ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).map
      (Functor.whiskerRight (commonMap (enlargedData ν) f)
        (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
          forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro))))
    ComplexShape.embeddingUpNat

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The `e`-th power of the variable labelled
`i` in block `b` of the stage presentation `P_V(n)`, in the completed enlargement
`B̂^ν(P_V(n))`. -/
@[expose] def labelPower (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj)
    (n e : ℕ) (b : Fin (n+1)) (i : Fin V.val.card) :
    (((stage A V).blocks n).GνSystem ν).limit :=
  let U := (stage A V).blocks n
  (U.GνSystem ν).of (ofPν U ν (MvPolynomial.X (finProdFinEquiv (b, i)) ^ e))

/-- Paper: Complete Equation (I.1.6.1.2), p. 42; Theorem 10.5.1 (proof), p. 38. An element of the stage
`B̂^ν(P_V(n))` as a degree-`n` cochain of the nerve `E_ν(A)`. -/
@[expose] def stageClass (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj) (n : ℕ)
    (b : (((stage A V).blocks n).GνSystem ν).limit) : E[ν,A].X (n : ℤ) :=
  let x : (totalComplex (enlargedData ν) A).X n :=
    ((colimit.ι (stages (enlargedData ν) A) V).app ⦋n⦌).hom b
  ((totalComplex (enlargedData ν) A).extendXIso ComplexShape.embeddingUpNat
    (i := n) (i' := n) rfl).inv x

end RationalNatural

end Masullo.ADII.Hab
