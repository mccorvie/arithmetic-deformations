module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.EtaFibre
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison_Imports
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Regular.Category

/-!
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5596–5659, 5771–5784).
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2906–2936, 3083–3094).

For the original prime-wise envelope, both derived fibres can be computed on the
nerve for every order greater than one. The comparison with differential forms
in Complete for this envelope is restricted to prime powers.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "E[" A "]" =>
  (HomologicalComplex.extend (totalComplex habiroData A) ComplexShape.embeddingUpNat)

section Scalars

/-- Both choices are products of primitive divisors of orders greater than one. -/
private theorem of_cycl_factors (P : S → Prop) (one : P 1)
    (mul : ∀ x y, P x → P y → P (x * y)) (h : ∀ j : ℕ, 1 < j → P (cycl j))
    {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) : P c := by
  rcases hc with rfl | rfl
  · exact h m hm
  · rw [qInt_eq_prod_cycl (by omega)]
    refine Finset.prod_induction _ P mul one fun j hj => h j ?_
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hj
    have := Nat.pos_of_mem_divisors hd
    omega

private theorem dvd_qInt_of_multiple {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c)
    {n : ℕ} (hn : 0 < n) (hd : m ∣ n) : c ∣ qInt n := by
  rw [qInt_eq_prod_cycl hn]
  rcases hc with rfl | rfl
  · exact Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩⟩)
  · rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.erase_subset_erase _ (Nat.divisors_subset_of_dvd hn.ne' hd))

/-- Each block of `m` factors contains a q-integer whose index is a multiple of `m`. -/
private theorem factorial_step {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c)
    (r : ℕ) : d r * c ∣ d (r + m) := by
  rw [d_eq_prod, d_eq_prod, Finset.prod_range_add]
  apply mul_dvd_mul_left
  have hmod := Nat.mod_lt r (show 0 < m by omega)
  let i := m - 1 - r % m
  have hi : i < m := by unfold i; omega
  have he : r + i + 1 = m * (r / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod r m
    unfold i
    omega
  exact (dvd_qInt_of_multiple hm hc (Nat.succ_pos _) (Dvd.intro _ he.symm)).trans
    (Finset.dvd_prod_of_mem (fun j => qInt (r + j + 1)) (Finset.mem_range.mpr hi))

private theorem factorial_power {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c)
    (r s : ℕ) : d r * c ^ s ∣ d (r + s * m) := by
  induction s with
  | zero => rw [pow_zero, mul_one, zero_mul, add_zero]
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
    exact (mul_dvd_mul_right ih _).trans (factorial_step hm hc _)

end Scalars

section Envelope

open scoped Pointwise
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Paper: Complete, Theorem I.1.4.2.1 (proof), p. 39. The primitive divisor and the
q-integer act injectively on the original algebra of fractions. Both become units
in the common localization into which that algebra embeds. -/
theorem fractional_regular {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) :
    IsLeftRegular (U.scalar c) := by
  have hd : algebraMap S P[e] c ∈ commonDenominators e :=
    of_cycl_factors (fun s => algebraMap S P[e] s ∈ commonDenominators e)
      (by rw [map_one]; exact one_mem _)
      (fun x y hx hy => by rw [map_mul]; exact mul_mem hx hy)
      (fun _ hj => cycl_mem_commonDenominators e hj) hm hc
  have hu : IsUnit (U.toCommon (U.scalar c)) := by
    rw [ToricPresentation.scalar, AlgHom.commutes]
    exact IsLocalization.map_units (Localization (commonDenominators e)) ⟨_, hd⟩
  intro x y hxy
  apply U.toCommon_injective
  apply hu.isRegular.left
  exact (map_mul U.toCommon _ _).symm.trans
    ((congrArg U.toCommon hxy).trans (map_mul U.toCommon _ _))

private theorem fractional_G (r : ℕ) :
    U.fractional.G r = U.scalar (d r) • U.fractional.F r := by
  cases r with
  | zero =>
    rw [d_zero, ToricPresentation.scalar, map_one, map_one, one_smul]
    rfl
  | succ r => rfl

/-- Use the cofinal level `H_(3(r+sm))` to divide into `G_r`, hence into `H_r`. -/
private theorem fractional_shrinks {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c)
    (s : ℕ) : U.fractional.HSystem.Shrinks (U.scalar (c ^ s)) := by
  intro r
  let N := r + s * m
  have hr : r ≤ N := Nat.le_add_right _ _
  refine ⟨3 * N, by omega, fun x hx => ?_⟩
  have hx' := U.fractional.H_three_le_G N hx
  rw [fractional_G] at hx'
  obtain ⟨y, hy, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx'
  obtain ⟨b, hb⟩ := factorial_power hm hc r s
  refine ⟨U.scalar (d r) • (U.scalar b * y), U.fractional.G_le_H r ?_, ?_⟩
  · rw [fractional_G]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      (Ideal.mul_mem_left _ _ (OrderRing.F_antitone' U.fractional hr hy))
  · rw [← he, smul_eq_mul, smul_eq_mul, show d N = _ from hb]
    simp only [ToricPresentation.scalar, map_mul]
    ac_rfl

/-- Paper: Complete, Theorem I.1.4.2.1, p. 39. For `m > 1`, both `Φ_m` and `[m]_q`
are regular on the original factorial completion with its Habiro scalar action. -/
theorem habiroEnvelope_regular {m : ℕ} (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) :
    IsSMulRegular U.habiroEnvelope (algebraMap S Habiro c) := by
  have hs := fractional_shrinks U hm hc 1
  rw [pow_one] at hs
  intro x y hxy
  change algebraMap S Habiro c • x = algebraMap S Habiro c • y at hxy
  rw [Algebra.smul_def, Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap] at hxy
  exact U.fractional.HSystem.regular _ (fractional_regular U hm hc) hs hxy

/-- Paper: Complete, Theorem I.1.4.2.1, p. 39, equation (I.1.4.2.2).
At every order greater than one, reduction modulo a power of either divisor
identifies the original algebra and its factorial completion. -/
theorem habiroEnvelope_quotient_bijective {m : ℕ} (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) (s : ℕ) :
    Function.Bijective (U.fractional.HSystem.reduce (U.scalar (c ^ s))) := by
  have hs := fractional_shrinks U hm hc s
  have hr : IsLeftRegular (U.scalar (c ^ s)) := by
    rw [ToricPresentation.scalar, map_pow, map_pow]
    exact (fractional_regular U hm hc).pow s
  exact ⟨U.fractional.HSystem.reduce_injective _ hs,
    U.fractional.HSystem.reduce_surjective _ hr hs⟩

end Envelope

section Nerve

open scoped Simplicial

/-- A class killed by the scalar is represented at a stage where its representative
is killed. This uses filteredness and requires no injectivity of the stage maps. -/
private theorem regular_at_colimit {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro)) (n : ℕ) (t : Habiro)
    (h : ∀ V, IsSMulRegular ((F.obj V).obj ⦋n⦌) t) :
    IsSMulRegular ((colimit F).obj ⦋n⦌) t := by
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌
  let G := ev ⋙ forget (CommAlgCat.{0} Habiro)
  have hc : IsColimit (G.mapCocone (colimit.cocone F)) :=
    isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit F))
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨V, (a : (F.obj V).obj ⦋n⦌), ha⟩ := Types.jointly_surjective _ hc x
  change ((colimit.ι F V).app ⦋n⦌).hom a = x at ha
  rw [← ha, ← map_smul, ← map_zero ((colimit.ι F V).app ⦋n⦌).hom] at hx
  obtain ⟨W, u, hu⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hc (i := V) (t • a) (0 : (F.obj V).obj ⦋n⦌)).mp hx
  change ((F.map u).app ⦋n⦌).hom (t • a) = ((F.map u).app ⦋n⦌).hom 0 at hu
  rw [map_smul, map_zero] at hu
  rw [← ha, ← colimit.w F u]
  change ((colimit.ι F W).app ⦋n⦌).hom (((F.map u).app ⦋n⦌).hom a) = 0
  rw [(h W).right_eq_zero_of_smul hu, map_zero]

private theorem regular_extend (K : CochainComplex (ModuleCat.{0} Habiro) ℕ) (t : Habiro)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (i : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) t := by
  by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := (K.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK n)
  · have := ModuleCat.subsingleton_of_isZero
      (K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76. For the original Habiro
nerve extended by zero, the primitive cyclotomic polynomial and the q-integer
are termwise regular for every order greater than one. -/
theorem habiro_nerve_regular (A : SmoothZ) {m : ℕ} (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) (i : ℤ) :
    IsSMulRegular (E[A].X i) (algebraMap S Habiro c) := by
  have := Affine.generatingSets_filtered A
  exact regular_extend _ _ (fun n => regular_at_colimit (stages habiroData A) n _
    fun V => habiroEnvelope_regular ((Affine.stage A V).blocks n) hm hc) i

end Nerve

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Completion

open Pretriangulated
open scoped Pointwise
local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro

/-- On a cone of the completion map, vanishing after reduction by a regular
scalar is equivalent to invertibility of the image of the multiplication map
in the two-term resolution. This criterion is multiplicative. -/
private theorem quotient_test {K C W : D} {η : K ⟶ C} {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧}
    (hd : Triangle.mk η v w ∈ distTriang D) {t : Habiro} (ht : IsSMulRegular Habiro t) :
    IsIso (((τ).map η).app ((ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {t})))) ↔
      IsIso (((ι₀) ⋙ (τ).obj W).map (t • 𝟙 H₀)) := by
  let T := canonicalDerivedTensorProduct Habiro
  let M := (ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {t}))
  let := T.commShift_left M
  have := T.exact_left M
  refine (Triangle.isZero₃_iff_isIso₁ _
    ((T.tensor.flip.obj M).map_distinguished _ hd)).symm.trans ?_
  change IsZero ((T.tensor.obj W).obj M) ↔ _
  have hspan : Ideal.span {t} = t • (⊤ : Submodule Habiro Habiro) :=
    (Ideal.mul_top _).symm.trans (Submodule.ideal_span_singleton_smul t ⊤)
  unfold M
  rw [hspan]
  let := T.commShift_right W
  have := T.exact_right W
  have hseq := IsSMulRegular.smulShortComplex_shortExact (M := H₀) ht
  exact Triangle.isZero₃_iff_isIso₁ _
    ((T.tensor.obj W).map_distinguished _ hseq.singleTriangle_distinguished)

private theorem quotient_test_mul (F : ModuleCat.{0} Habiro ⥤ D) {x y : Habiro}
    (hx : IsIso (F.map (x • 𝟙 H₀))) (hy : IsIso (F.map (y • 𝟙 H₀))) :
    IsIso (F.map ((x * y) • 𝟙 H₀)) := by
  have he : (x * y) • 𝟙 H₀ = (x • 𝟙 H₀) ≫ (y • 𝟙 H₀) := by
    rw [Linear.smul_comp, Category.id_comp, mul_smul]
  rw [he, Functor.map_comp]
  infer_instance

/-- Paper: Complete, Proposition I.1.6.2.1, p. 42, and Theorem I.3.1.3.1 (proof),
p. 76. The same completion morphism works for all powers of both divisors.
For the q-integer, apply the primitive quotient comparisons to each factor
of its cyclotomic factorization. This works for any input complex. -/
theorem cyclotomicCompletion_quotient_of_isCyclOrQInt {K C : D}
    (hC : IsCyclotomicCompletion K C) :
    ∃ η : K ⟶ C, ∀ {m : ℕ}, 1 < m → ∀ {c : S}, IsCyclOrQInt m c → ∀ {s : ℕ}, 1 ≤ s →
      let M := (ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (c ^ s)}))
      IsIso (((τ).map η).app M) := by
  obtain ⟨η, hη⟩ := cyclotomicCompletion_quotient hC
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  refine ⟨η, fun {m} hm {c} hc {s} hs => ?_⟩
  let F := (ι₀) ⋙ (τ).obj W
  let P := fun a : S => IsSMulRegular Habiro (algebraMap S Habiro (a ^ s)) ∧
    IsIso (F.map (algebraMap S Habiro (a ^ s) • 𝟙 H₀))
  have h : P c := by
    refine of_cycl_factors P ?_ ?_ ?_ hm hc
    · unfold P
      rw [one_pow, map_one, one_smul, F.map_id]
      exact ⟨IsSMulRegular.one _, inferInstance⟩
    · intro x y hx hy
      unfold P
      rw [mul_pow, map_mul]
      exact ⟨hx.1.mul hy.1, quotient_test_mul F hx.2 hy.2⟩
    · intro j hj
      have hj' : IsTaylorOrCyclotomic (cycl j) := Or.inr ⟨j, hj, rfl⟩
      have hr : IsSMulRegular Habiro (algebraMap S Habiro (cycl j ^ s)) := by
        rw [map_pow]
        exact (isRegular_of_isTaylorOrCyclotomic hj').left.isSMulRegular.pow s
      exact ⟨hr, (quotient_test hd hr).mp (hη hj' hs)⟩
  exact (quotient_test hd h.1).mpr h.2

end Completion

section Specialization

/-- Factor specialization through the regular primitive quotient, followed by
a flat map. The same comparison applies to the nerve and to its décalage. -/
private theorem primitive_comparison {m : ℕ} [NeZero m] (hm : 1 < m)
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) (algebraMap S Habiro (cycl m))) :
    IsIso ((derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)).comparison.app K) := by
  obtain ⟨g, hg, he⟩ := zetaHom_flat_factor hm
  rw [← he]
  apply isIso_baseChange_comparison_comp_flat _ g hg
  have ht := isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)
  exact Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht K hK

private theorem specialization_zero {m : ℕ} [NeZero m] (hm : 1 < m) {c : S}
    (hc : IsCyclOrQInt m c) : zetaHom m (algebraMap S Habiro c) = 0 := by
  rw [← RingHom.mem_ker, zetaHom_ker hm, Ideal.mem_span_singleton]
  apply map_dvd
  rcases hc with rfl | rfl
  · exact dvd_rfl
  · exact dvd_qInt_of_multiple hm (isCyclOrQInt_cycl m) (by omega) dvd_rfl

/-- Paper: Complete, Theorem I.3.1.3.1, p. 76. For either choice of scalar
the original nerve admits a cyclotomic completion and a derived décalage of
that completion, so the two fibre comparisons have simultaneous witnesses. -/
theorem habiro_rational_comparison_hypotheses (A : SmoothZ) {m : ℕ} (hm : 1 < m)
    {c : S} (hc : IsCyclOrQInt m c) :
    ∃ C L : DerivedCategory (ModuleCat.{0} Habiro),
      IsCyclotomicCompletion (derivedTotal habiroData A) C ∧
        IsLEta (algebraMap S Habiro c) C L := by
  have hr : IsSMulRegular Habiro (algebraMap S Habiro c) := by
    rcases hc with rfl | rfl
    · exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)).left
    · exact qInt_isSMulRegular hm.le
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion (derivedTotal habiroData A)
  obtain ⟨L, hL⟩ := exists_isLEta hr C
  exact ⟨C, L, hC, hL⟩

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 76, lines 5654–5658.
The termwise specialization of the original nerve computes the raw derived
fibre of every cyclotomic completion, for every order greater than one. -/
theorem habiro_beta_normalization_raw (A : SmoothZ) {m : ℕ} [NeZero m] (hm : 1 < m) :
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    let R := G.obj E[A]
    ∀ C, IsCyclotomicCompletion (derivedTotal habiroData A) C →
      Nonempty (DerivedCategory.Q.obj R ≅ derivedBaseChange (zetaHom m) C) := by
  intro G R C hC
  obtain ⟨η, hη⟩ := cyclotomicCompletion_zetaHom hC
  let L := derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom m)
  have h₁ : IsIso (L.functor.map η) := hη m hm
  have h₂ : IsIso (L.comparison.app E[A]) :=
    primitive_comparison hm E[A] (habiro_nerve_regular A hm (isCyclOrQInt_cycl m))
  exact ⟨(@asIso _ _ _ _ _ h₂).symm ≪≫ @asIso _ _ _ _ _ h₁⟩

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 76–78. At every order
greater than one, the specialization of the décalage of the original nerve
computes the derived fibre of every derived décalage of every cyclotomic
completion, for either the primitive divisor or the full q-integer. -/
theorem habiro_rational_natural_derived (A : SmoothZ) {m : ℕ} [NeZero m]
    (hm : 1 < m) {c : S} (hc : IsCyclOrQInt m c) :
    let t := algebraMap S Habiro c
    let G := (ModuleCat.extendScalars (zetaHom m)).mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ C L, IsCyclotomicCompletion (derivedTotal habiroData A) C →
      IsLEta t C L → Nonempty (DerivedCategory.Q.obj
        (G.obj (decalage t E[A] (habiro_nerve_regular A hm hc))) ≅
        derivedBaseChange (zetaHom m) L) := by
  intro t G C L hC hL
  let reg := habiro_nerve_regular A hm hc
  have hE : IsLEta t (derivedTotal habiroData A)
      (DerivedCategory.Q.obj (decalage t E[A] reg)) :=
    ⟨hL.1, E[A], reg, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨η, hη⟩ := cyclotomicCompletion_quotient_of_isCyclOrQInt hC
  have h := hη hm hc (s := 1) le_rfl
  rw [pow_one] at h
  obtain ⟨e⟩ := hE.baseChange_iso_of_quotient hL η h (zetaHom m) (specialization_zero hm hc)
  have hcomp := primitive_comparison hm (decalage t E[A] reg) fun i =>
    IsSMulRegular.submodule (decalageCycles t E[A] i) _
      (habiro_nerve_regular A hm (isCyclOrQInt_cycl m) i)
  exact ⟨(@asIso _ _ _ _ _ hcomp).symm ≪≫ e⟩

end Specialization

end Masullo.ADII.Hab
