module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Milnor
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.DerivedComplete.AdicKoszulTower

/-! Complete, Part I, Chapter 3.

ADII v1, (10.1.2) and Proposition 10.1.1, pp. 32–33.
Complete, (I.1.6.2.1) and Theorem I.1.6.4.3.

A cyclotomic quotient equivalence has a cone on which all the aᵣ act
invertibly. Such cones are left orthogonal to the products in the Milnor
triangle for any cyclotomic completion, hence also to the completion itself.
This gives uniqueness of extensions along the unit. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits Pretriangulated CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "S" => Polynomial ℤ
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "ι" => algebraMap S Habiro

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. Derived reduction by a
scalar of the Habiro ring, retaining the underlying Habiro module structure. -/
@[expose] def derivedReduction (r : Habiro) : D ⥤ D :=
  (τ).flip.obj ((ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r})))

section Reduction

private def scalarSeq (r : Habiro) : ShortComplex (ModuleCat.{0} Habiro) :=
  ShortComplex.mk (r • 𝟙 H₀)
    (ModuleCat.ofHom (Ideal.Quotient.mkₐ Habiro (Ideal.span {r})).toLinearMap) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right r y)))

private theorem scalarSeq_exact {r : Habiro} (hr : IsLeftRegular r) :
    (scalarSeq r).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun (y : Habiro) => ?_) hr
    (@Ideal.Quotient.mk_surjective Habiro _ (Ideal.span {r}) _)
  change Ideal.Quotient.mk (Ideal.span {r}) y = 0 ↔ ∃ x : Habiro, r * x = y
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private theorem tensor_scalar (K L : D) (r : Habiro) :
    ((τ).obj K).map (r • 𝟙 L) = r • 𝟙 (((τ).obj K).obj L) :=
  AdicKoszul.tensor_map_smul_id (canonicalDerivedTensorProduct Habiro).toGeneral K L r

private theorem scalarTriangle (K : D) {r : Habiro} (hr : IsLeftRegular r) :
    let T := canonicalDerivedTensorProduct Habiro
    letI := T.commShift_right K
    let G := T.tensor.obj K
    Triangle.mk (r • 𝟙 (G.obj ((ι₀).obj H₀))) (G.map ((ι₀).map (scalarSeq r).g))
      (G.mapTriangle.obj (scalarSeq_exact hr).singleTriangle).mor₃ ∈ distTriang D := by
  let T := canonicalDerivedTensorProduct Habiro
  let := T.commShift_right K
  let := T.exact_right K
  let G := T.tensor.obj K
  have he : G.map ((ι₀).map (r • 𝟙 H₀)) = r • 𝟙 (G.obj ((ι₀).obj H₀)) := by
    rw [Functor.map_smul, (ι₀).map_id]
    exact tensor_scalar K _ _
  dsimp only
  rw [← he]
  exact G.map_distinguished _ (scalarSeq_exact hr).singleTriangle_distinguished

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. A map becomes invertible
modulo a regular scalar exactly when that scalar acts invertibly on its cone. -/
theorem isIso_derivedReduction_map_iff {K C W : D} {η : K ⟶ C}
    {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang D)
    {r : Habiro} (hr : IsLeftRegular r) :
    IsIso ((derivedReduction r).map η) ↔ IsIso (r • 𝟙 W) := by
  let M := (ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let T := canonicalDerivedTensorProduct Habiro
  let := T.commShift_left M
  have := T.exact_left M
  refine (Triangle.isZero₃_iff_isIso₁ _ ((T.tensor.flip.obj M).map_distinguished _ hd)).symm.trans
    ((Triangle.isZero₃_iff_isIso₁ _ (scalarTriangle W hr)).trans ?_)
  let e := derivedTensorProductRightUnitorIso W
  change IsIso (r • 𝟙 ((T.tensor.obj W).obj ((ι₀).obj H₀))) ↔ IsIso (r • 𝟙 W)
  rw [← isIso_comp_right_iff _ e.hom, ← isIso_comp_left_iff e.hom (r • 𝟙 W),
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem reduction_annihilated (r : Habiro) (K : D) :
    r • 𝟙 ((derivedReduction r).obj K) = 0 := by
  let M := ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r})
  have hz : r • 𝟙 M = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change r • (m : Habiro ⧸ Ideal.span {r}) = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]
  change r • 𝟙 (((τ).obj K).obj ((ι₀).obj M)) = 0
  rw [← tensor_scalar, ← (ι₀).map_id, ← Functor.map_smul, hz, Functor.map_zero, Functor.map_zero]

/-- Derived reduction by r sends multiplication by r to zero. -/
theorem derivedReduction_map_scalar (r : Habiro) (K : D) :
    (derivedReduction r).map (r • 𝟙 K) = 0 := by
  let M := (ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let e : (derivedReduction r).obj K ≅ ((τ).obj M).obj K :=
    ((derivedTensorProductKoszulBraiding Habiro).iso.app K).app M
  have he : (derivedReduction r).map (r • 𝟙 K) ≫ e.hom =
      e.hom ≫ ((τ).obj M).map (r • 𝟙 K) :=
    NatTrans.congr_app ((derivedTensorProductKoszulBraiding Habiro).iso.hom.naturality
      (r • 𝟙 K)) M
  rw [← cancel_mono e.hom, he, tensor_scalar, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp, reduction_annihilated, zero_comp, zero_comp]

end Reduction

section Factors

private theorem invertible_a (W : D)
    (hw : ∀ {t : S}, IsTaylorOrCyclotomic t → IsIso (ι t • 𝟙 W)) (n : ℕ) :
    IsIso (ι (a n) • 𝟙 W) := by
  let P : S → Prop := fun x => IsIso (ι x • 𝟙 W)
  have mul (x y : S) (hx : P x) (hy : P y) : P (x * y) := by
    have e : ι (x * y) • 𝟙 W = (ι x • 𝟙 W) ≫ (ι y • 𝟙 W) := by
      rw [map_mul, mul_smul, Linear.smul_comp, Category.id_comp]
    dsimp only [P] at *
    rw [e]
    infer_instance
  have one : P 1 := by
    dsimp only [P]
    rw [map_one, one_smul]
    infer_instance
  have minus : P (-1) := by
    dsimp only [P]
    rw [map_neg, map_one, neg_smul, one_smul]
    exact ⟨-𝟙 W, by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg], by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg]⟩
  refine Finset.prod_induction _ P mul one fun j _ => ?_
  rw [← neg_sub, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos j) ℤ,
    ← neg_one_mul]
  refine mul _ _ minus (Finset.prod_induction _ P mul one fun m hm => ?_)
  have hm' : 1 ≤ m := Nat.pos_of_mem_divisors hm
  apply hw
  rcases hm'.eq_or_lt with h1 | h1
  · subst m
    exact Or.inl (Polynomial.cyclotomic_one ℤ)
  · exact Or.inr ⟨_, h1, rfl⟩

end Factors

/-- Reconstruction: the right orthogonal of the objects on which every aᵣ
acts invertibly. This is equivalent to being one's own cyclotomic derived limit
by `isCyclotomicallyComplete_iff` below. -/
@[expose] def IsCyclotomicallyComplete (Y : D) : Prop :=
  ∀ W : D, (∀ n, IsIso (ι (a n) • 𝟙 W)) → ∀ f : W ⟶ Y, f = 0

section Orthogonality

private theorem invertible_shift {W : D} {r : Habiro} (hw : IsIso (r • 𝟙 W)) (k : ℤ) :
    IsIso (r • 𝟙 (W⟦k⟧)) := by
  rw [← (shiftFunctor D k).map_id, ← Functor.map_smul]
  infer_instance

/-- Every derived reduction modulo aᵣ is already cyclotomically complete. -/
theorem isCyclotomicallyComplete_reduction (n : ℕ) (K : D) :
    IsCyclotomicallyComplete ((derivedReduction (ι (a n))).obj K) := by
  intro W hw f
  have := hw n
  rw [← cancel_epi (ι (a n) • 𝟙 W), comp_zero, Linear.smul_comp, Category.id_comp,
    ← Category.comp_id f, ← Linear.comp_smul, reduction_annihilated, comp_zero]

/-- Cyclotomically complete objects are closed under countable derived limits.
The product argument also controls maps that vanish under all the projections. -/
theorem IsCyclotomicallyComplete.of_derivedLimit {B : ℕᵒᵖ ⥤ D} {C : D}
    (hC : IsDerivedLimit B C) (hB : ∀ n : ℕ, IsCyclotomicallyComplete (B.obj ⟨n⟩)) :
    IsCyclotomicallyComplete C := by
  have hp : IsCyclotomicallyComplete (∏ᶜ fun n : ℕ => B.obj ⟨n⟩) := by
    intro W hw g
    apply Pi.hom_ext
    intro n
    rw [zero_comp]
    exact hB n W hw _
  obtain ⟨p, δ, hd⟩ := hC
  intro W hw f
  have hfp := hp W hw (f ≫ p)
  let F := shiftFunctor D (1 : ℤ)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hd (F.map f)
    (by rw [Triangle.mk_mor₁, ← F.map_comp, hfp, F.map_zero])
  apply F.map_injective
  rw [hg, hp _ (fun n => invertible_shift (hw n) 1) g, zero_comp, F.map_zero]

/-- Paper: Complete (I.1.6.1.2), p. 42. Every derived limit of the cyclotomic
quotients is cyclotomically complete. -/
theorem IsCyclotomicCompletion.complete {K C : D} (hC : IsCyclotomicCompletion K C) :
    IsCyclotomicallyComplete C :=
  IsCyclotomicallyComplete.of_derivedLimit (B := derivedQuotientTower K a a_dvd_succ) hC
    (fun n => isCyclotomicallyComplete_reduction n K)

private theorem bijective_of_orthogonal {K C W Y : D} {η : K ⟶ C}
    {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang D)
    (h₀ : ∀ f : W ⟶ Y, f = 0) (h₁ : ∀ f : W⟦(-1 : ℤ)⟧ ⟶ Y, f = 0) :
    Function.Bijective (fun f : C ⟶ Y => η ≫ f) := by
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [h₀ k, comp_zero]))
  · intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f (h₁ _)
    exact ⟨g, hg.symm⟩

/-- A map which is an equivalence modulo each aᵣ is universal for maps
into cyclotomically complete objects. -/
theorem bijective_precomp_of_cyclotomic_reduction {K C Y : D} {η : K ⟶ C}
    (hη : ∀ n, IsIso ((derivedReduction (ι (a n))).map η)) (hY : IsCyclotomicallyComplete Y) :
    Function.Bijective (fun f : C ⟶ Y => η ≫ f) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  have hw (n : ℕ) := (isIso_derivedReduction_map_iff hd (a_isRegular n).left).mp (hη n)
  exact bijective_of_orthogonal hd (hY W hw) (hY _ (fun n => invertible_shift (hw n) _))

end Orthogonality

namespace IsCyclotomicCompletion

variable {K C : D}

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. Choose a single unit
for the given derived limit, simultaneously preserving all indicated quotients. -/
def unit (hC : IsCyclotomicCompletion K C) : K ⟶ C :=
  (cyclotomicCompletion_quotient hC).choose

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The unit preserves every
positive power of a Taylor or cyclotomic divisor. -/
theorem unit_reduction (hC : IsCyclotomicCompletion K C) {t : S}
    (ht : IsTaylorOrCyclotomic t) {s : ℕ} (hs : 1 ≤ s) :
    IsIso ((derivedReduction (ι (t ^ s))).map hC.unit) :=
  (cyclotomicCompletion_quotient hC).choose_spec ht hs

/-- The unit preserves every term of the original cyclotomic quotient tower. -/
theorem unit_reduction_a (hC : IsCyclotomicCompletion K C) (n : ℕ) :
    IsIso ((derivedReduction (ι (a n))).map hC.unit) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle hC.unit
  refine (isIso_derivedReduction_map_iff hd (a_isRegular n).left).mpr
    (invertible_a W (fun {t} ht => ?_) n)
  apply (isIso_derivedReduction_map_iff hd (isRegular_of_isTaylorOrCyclotomic ht).left).mp
  have hi := hC.unit_reduction ht (le_refl 1)
  rwa [pow_one] at hi

/-- The universal property of the unit into any given cyclotomic derived limit.
In particular the target may be the cyclotomic derived limit of any other complex. -/
theorem unit_bijective (hC : IsCyclotomicCompletion K C) {Y : D}
    (hY : IsCyclotomicallyComplete Y) :
    Function.Bijective (fun g : C ⟶ Y => hC.unit ≫ g) :=
  bijective_precomp_of_cyclotomic_reduction hC.unit_reduction_a hY

/-- The unit out of an already complete object is invertible. -/
theorem isIso_unit (hC : IsCyclotomicCompletion K C) (hK : IsCyclotomicallyComplete K) :
    IsIso hC.unit := by
  obtain ⟨g, hg⟩ := (hC.unit_bijective hK).surjective (𝟙 K)
  change hC.unit ≫ g = 𝟙 K at hg
  refine ⟨g, hg, (hC.unit_bijective hC.complete).injective ?_⟩
  simp only [← Category.assoc, hg, Category.id_comp, Category.comp_id]

end IsCyclotomicCompletion

/-- Transfer the specified derived limit across an isomorphism in the first
slot of its Milnor triangle. -/
theorem IsCyclotomicCompletion.of_iso {K C L : D} (hC : IsCyclotomicCompletion K C)
    (e : L ≅ C) : IsCyclotomicCompletion K L := by
  obtain ⟨p, δ, hd⟩ := hC
  refine ⟨e.hom ≫ p, δ ≫ (shiftFunctor D (1 : ℤ)).map e.inv,
    isomorphic_distinguished _ hd _ (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · simp only [Triangle.mk_mor₁, Iso.refl_hom, Category.comp_id]
  · simp only [Triangle.mk_mor₂, Iso.refl_hom, Category.id_comp, Category.comp_id]
  · rw [Triangle.mk_mor₃, Triangle.mk_mor₃, Iso.refl_hom, Category.id_comp, Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, (shiftFunctor D (1 : ℤ)).map_id, Category.comp_id]

/-- The orthogonality criterion for cyclotomic completeness agrees with
being the derived limit of one's own reductions, including for unbounded complexes. -/
theorem isCyclotomicallyComplete_iff (K : D) :
    IsCyclotomicallyComplete K ↔ IsCyclotomicCompletion K K := by
  refine ⟨fun hK => ?_, fun hK => hK.complete⟩
  obtain ⟨C, hC⟩ := exists_isCyclotomicCompletion K
  have := hC.isIso_unit hK
  exact hC.of_iso (asIso hC.unit)

/-! ### The Taylor tower

We use the Milnor lifting lemma of §10.1 for the powers of h. The maps of
the regular two-term resolutions supply its boundary compatibility. -/

local notation "H" => algebraMap S Habiro h

section TaylorTower

private theorem power_regular (n : ℕ) : IsLeftRegular (ι (h ^ n)) := by
  rw [map_pow]
  exact IsLeftRegular.pow n (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left

private theorem quotient_compat {n m : ℕ} (hnm : n ≤ m) :
    (scalarSeq (ι (h ^ m))).g ≫
      (quotientTower (h ^ ·) h_pow_dvd_succ).map (homOfLE hnm).op =
        (scalarSeq (ι (h ^ n))).g := by
  let u : (Functor.const ℕᵒᵖ).obj H₀ ⟶ quotientTower (h ^ ·) h_pow_dvd_succ :=
    NatTrans.ofOpSequence (fun j => (scalarSeq (ι (h ^ j))).g) (fun j => by
      erw [Category.id_comp]
      unfold quotientTower
      erw [Functor.ofOpSequence_map_homOfLE_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      rfl)
  exact (u.naturality (homOfLE hnm).op).symm.trans (Category.id_comp _)

private def powerMap {n m : ℕ} (hnm : n ≤ m) (b : Habiro)
    (hb : ι (h ^ m) = ι (h ^ n) * b) :
    scalarSeq (ι (h ^ m)) ⟶ scalarSeq (ι (h ^ n)) :=
  ShortComplex.homMk (b • 𝟙 H₀) (𝟙 H₀)
    ((quotientTower (h ^ ·) h_pow_dvd_succ).map (homOfLE hnm).op) (by
      change (b • 𝟙 H₀) ≫ (ι (h ^ n) • 𝟙 H₀) = (ι (h ^ m) • 𝟙 H₀) ≫ 𝟙 H₀
      rw [hb, Linear.comp_smul, Category.comp_id, Category.comp_id, mul_smul])
    (by erw [Category.id_comp]; exact (quotient_compat hnm).symm)

private def powerTriangles (K : D) :
    Milnor.Quotients (derivedQuotientTower K (h ^ ·) h_pow_dvd_succ)
      (((τ).obj K).obj ((ι₀).obj H₀)) (fun n => ι (h ^ n)) := by
  let T := canonicalDerivedTensorProduct Habiro
  letI := T.commShift_right K
  let G := T.tensor.obj K
  refine ⟨fun n => G.map ((ι₀).map (scalarSeq (ι (h ^ n))).g),
    fun n => (G.mapTriangle.obj (scalarSeq_exact (power_regular n)).singleTriangle).mor₃,
    fun n => scalarTriangle K (power_regular n), ?_, ?_⟩
  · intro n m hnm
    exact (G.map_comp _ _).symm.trans (congrArg G.map
      (((ι₀).map_comp _ _).symm.trans (congrArg (ι₀).map (quotient_compat hnm))))
  · intro n m hnm b hb
    let φ := ShortComplex.ShortExact.singleTriangle.map (scalarSeq_exact (power_regular m))
      (scalarSeq_exact (power_regular n)) (powerMap hnm b hb)
    let ψ := G.mapTriangle.map φ
    have hψ : ψ.hom₁ = b • 𝟙 (G.obj ((ι₀).obj H₀)) := by
      change G.map ((ι₀).map (b • 𝟙 H₀)) = _
      rw [Functor.map_smul, (ι₀).map_id]
      exact tensor_scalar K _ _
    refine ψ.comm₃.symm.trans ?_
    erw [hψ, Functor.map_smul, (shiftFunctor D (1 : ℤ)).map_id, Linear.comp_smul]
    exact congrArg (b • ·) (Category.comp_id _)

private theorem power_unit_exists {K T : D} (hT : IsTaylorCompletion K T) :
    ∃ η : K ⟶ T, ∀ n, IsIso ((derivedReduction (ι (h ^ n))).map η) := by
  obtain ⟨η, hη⟩ := (powerTriangles K).exists_map hT
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  refine ⟨(derivedTensorProductRightUnitorIso K).inv ≫ η, fun n => ?_⟩
  have hi : IsIso ((derivedReduction (ι (h ^ n))).map η) :=
    (isIso_derivedReduction_map_iff hd (power_regular n)).mpr
      (hη hd _ (n * 2) (fun j => ⟨ι (h ^ n) ^ 2,
        by rw [pow_add, pow_mul, map_mul, map_pow _ (h ^ n)], dvd_refl _⟩))
  rw [Functor.map_comp]
  infer_instance

private theorem taylor_orthogonal {W Y : D} (hw : IsIso (H • 𝟙 W))
    (hy : IsDerivedCompleteAt Y H) (g : W ⟶ Y) : g = 0 :=
  DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hy
    ⟨fun _ _ he => (cancel_epi (H • 𝟙 W)).mp he,
      fun f => ⟨inv (H • 𝟙 W) ≫ f, IsIso.hom_inv_id_assoc _ _⟩⟩ g

end TaylorTower

/-- A map invertible modulo h induces bijections of maps to all derived
h-complete targets, without a completeness assumption on its source or target. -/
theorem bijective_precomp_of_taylor_reduction {K C Y : D} {η : K ⟶ C}
    (hη : IsIso ((derivedReduction H).map η)) (hY : IsDerivedCompleteAt Y H) :
    Function.Bijective (fun f : C ⟶ Y => η ≫ f) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  have hw := (isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp hη
  exact bijective_of_orthogonal hd (taylor_orthogonal hw hY)
    (taylor_orthogonal (invertible_shift hw _) hY)

/-- A derived h-complete object is cyclotomically complete, since a₁ = −h. -/
theorem isCyclotomicallyComplete_of_taylor {Y : D} (hy : IsDerivedCompleteAt Y H) :
    IsCyclotomicallyComplete Y := by
  intro W hw
  apply taylor_orthogonal _ hy
  have h₁ := hw 1
  have e : a 1 = -h := by rw [a, Finset.prod_range_one, zero_add, pow_one, h, neg_sub]
  rw [e, map_neg, neg_smul] at h₁
  exact ⟨-inv (-(H • 𝟙 W)), by rw [Preadditive.comp_neg, ← Preadditive.neg_comp,
    IsIso.hom_inv_id], by rw [Preadditive.neg_comp, ← Preadditive.comp_neg, IsIso.inv_hom_id]⟩

namespace IsTaylorCompletion

variable {K T : D}

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The unit to a given Taylor
derived limit, chosen to preserve the quotients modulo all powers of h. -/
def unit (hT : IsTaylorCompletion K T) : K ⟶ T :=
  (power_unit_exists hT).choose

/-- The Taylor unit induces an equivalence at each finite precision. -/
theorem unit_reduction (hT : IsTaylorCompletion K T) (n : ℕ) :
    IsIso ((derivedReduction (ι (h ^ n))).map hT.unit) :=
  (power_unit_exists hT).choose_spec n

/-- The universal property of derived Taylor completion. -/
theorem unit_bijective (hT : IsTaylorCompletion K T) {Y : D} (hY : IsDerivedCompleteAt Y H) :
    Function.Bijective (fun g : T ⟶ Y => hT.unit ≫ g) := by
  have hi := hT.unit_reduction 1
  rw [pow_one] at hi
  exact bijective_precomp_of_taylor_reduction hi hY

end IsTaylorCompletion
end Masullo.ADII.Hab
