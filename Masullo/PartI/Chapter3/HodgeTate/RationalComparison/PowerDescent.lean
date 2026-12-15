module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Completion
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Translation
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.PrimePower
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolMap

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–3005, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5703, 5754–5773).

`stageDescent` and `completedReduction` give the chain homotopy equivalences.
Here we track the divided differences in their forward map. This identifies
the images of the products with the stage representatives of `symbolMap`
without any computation of the cohomology of the additive group.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open MvPolynomial CategoryTheory
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "U[" A "," W "," n "]" => (ToricPresentation.blocks (stage A W) n)
local notation "D[" A "," W "," m "]" => (chart V[m] A W (algebraMap S K (cycl m)))
local notation "Branch[" ν "," m "," e "]" =>
  ((e = m ∧ (IsPrimePow m ∨ ν = Enlargement.ad)) ∨
    (e = 1 ∧ ¬ IsPrimePow m ∧ ν = Enlargement.ord))

variable (ν : Enlargement)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The exponent for the
specified enlargement and order. -/
def exponent (m : ℕ) : ℕ := by
  classical
  exact if IsPrimePow m ∨ ν = .ad then m else 1

/-- This exponent meets the side condition in the normalization of the symbols. -/
theorem exponent_spec (m : ℕ) : Branch[ν,m,exponent ν m] := by
  classical
  rw [exponent]
  split
  next h => exact .inl ⟨rfl, h⟩
  next h =>
    refine .inr ⟨rfl, fun hp => h (.inl hp), ?_⟩
    cases ν with
    | ord => rfl
    | ad => exact (h (.inr rfl)).elim

/-- Order one has the identity power substitution. The separate Taylor
comparison at that order does not use a cyclotomic fraction. -/
theorem exponent_one : exponent ν 1 = 1 := by
  rcases exponent_spec ν 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

/-- For any polynomial nerve, including any number of variables and blocks,
the order-one descent map is the identity on ambient polynomials. -/
theorem descent_one {V F : Type} [CommRing V] [CommRing F] [Algebra V F] {r : ℕ}
    (D : PolynomialNerve V F r) (n : ℕ) (x : D.ring n) :
    (show cover (D.ring n) 1 from ((D.descent 1).hom.f n).hom x).val = x.val :=
  (congrArg Subtype.val (D.descent_hom 1 n x)).trans
    ((power_val _ _ _).trans (expand_one_apply _))

section Images

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

private def imageHom : U.enlarged ν →+* MvPolynomial (Fin r) K :=
  (realize r).comp (U.enlarged ν).val.toRingHom

private theorem image_injective : Function.Injective (imageHom ν U) :=
  fun _ _ h => Subtype.ext (realize_injective r h)

private theorem image_power (e : ℕ) (i : Fin r) :
    imageHom ν U (ofPν U ν (X i ^ e)) = X i ^ e := by
  change realize r (U.toCommon (algebraMap (MvPolynomial (Fin r) S) _ (X i ^ e))) = _
  rw [U.toCommon.commutes, realize_poly, map_pow, map_X]

private theorem ring_sub {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (a b : B) :
    f (a - b) = f a - f b := map_sub f a b

private theorem image_diff (e : ℕ) (i j : Fin r) :
    imageHom ν U (ofPν U ν (X i ^ e) - ofPν U ν (X j ^ e)) = X i ^ e - X j ^ e := by
  rw [ring_sub, image_power, image_power]

private theorem image_scalar (s : S) :
    imageHom ν U (algebraMap S _ s) = C (algebraMap S K s) := by
  let Q := Localization (commonDenominators r)
  change realize r (algebraMap S Q s) = _
  rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin r) S) Q, realize_poly,
    MvPolynomial.algebraMap_eq, map_C]

end Images

variable (A : SmoothZ) (W : generatingSets A.obj) {m e : ℕ} [NeZero m]

private def translated (m n : ℕ) [NeZero m] (s : K)
    (hs : s = algebraMap V[m] K (algebraMap S V[m] (cycl m))) (ht : s ≠ 0) :
    MvPolynomial (Fin n × Fin W.val.card) ((chart V[m] A W s).ring 0) ≃ₐ[V[m]]
      (chart V[m] A W s).ring n := by
  subst s
  exact translationEquiv A W _ ht n

/-- The translation presentation at the cyclotomic parameter used in descent. -/
def stageTranslation (m : ℕ) [NeZero m] (n : ℕ) :
    MvPolynomial (Fin n × Fin W.val.card) (D[A,W,m].ring 0) ≃ₐ[V[m]] D[A,W,m].ring n := by
  have ht : algebraMap S K (cycl m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero m ℤ)
  exact translated A W m n _ (IsScalarTower.algebraMap_apply S V[m] K _) ht

section Cartesian

local notation "B[" n "]" => (V[m] ⊗[S] ToricPresentation.enlarged U[A,W,n] ν)

/-- Power substitution as an algebra map into the localized enlargement. -/
def stagePower (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ) :
    D[A,W,m].ring n →ₐ[V[m]] B[n] :=
  (chartEquiv ν A W hm he n).symm.toAlgHom.comp (power _ e)

/-- The algebra map in degree `n` is the forward map of the cochain equivalence. -/
theorem stagePower_apply (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    (x : D[A,W,m].ring n) :
    stagePower ν A W hm he n x = ((stageDescent ν A W hm he).hom.f n).hom x := by
  apply localMap_injective U[A,W,n] ν m
  rw [stageDescent_hom, ← chartEquiv_val ν A W hm he]
  change ((chartEquiv ν A W hm he n) ((chartEquiv ν A W hm he n).symm (power _ e x))).val = _
  erw [AlgEquiv.apply_symm_apply]
  exact power_val _ _ _

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The vertexwise
Cartesian square for the actual localized rings. The maps on each lifted
vertex use the block maps of the factorial presentation. -/
theorem stageCartesian (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    {T : Type} [CommRing T] [Algebra V[m] T]
    (f : D[A,W,m].ring n →ₐ[V[m]] T) (g : Fin (n+1) → B[0] →ₐ[V[m]] T)
    (h : ∀ p d, g p (stagePower ν A W hm he 0 d) = f (D[A,W,m].vertex p d)) :
    ∃! F : B[n] →ₐ[V[m]] T, (∀ d, F (stagePower ν A W hm he n d) = f d) ∧
      (∀ (p : Fin (n+1)) (z : B[0]), F (tensorBlock ν (stage A W) m (fun _ : Fin (0+1) => p) z) = g p z) := by
  let _ : NeZero e := ⟨by rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩
  let E := chartEquiv ν A W hm he
  let g' := fun p => (g p).comp (E 0).symm.toAlgHom
  obtain ⟨F, ⟨hp, hv⟩, hu⟩ := D[A,W,m].cartesian e f g' h
  have hn (p : Fin (n+1)) (z : B[0]) :
      E n (tensorBlock ν (stage A W) m (fun _ : Fin (0+1) => p) z) =
        (D[A,W,m].upstairs e).vertex p (E 0 z) :=
    chartEquiv_natural ν A W hm he _ z
  refine ⟨F.comp (E n).toAlgHom, ⟨?_, ?_⟩, ?_⟩
  · intro d
    change F (E n ((E n).symm (power _ e d))) = _
    erw [AlgEquiv.apply_symm_apply]
    exact hp d
  · intro p z
    change F (E n (tensorBlock _ _ _ _ z)) = _
    rw [hn]
    refine (hv p (E 0 z)).trans ?_
    exact congrArg (g p) ((E 0).symm_apply_apply z)
  · rintro F' ⟨hp', hv'⟩
    have eq : F'.comp (E n).symm.toAlgHom = F := by
      apply hu
      refine ⟨hp', ?_⟩
      intro p z
      obtain ⟨w, rfl⟩ := (E 0).surjective z
      change F' ((E n).symm ((D[A,W,m].upstairs e).vertex p (E 0 w))) =
        g p ((E 0).symm (E 0 w))
      rw [← hn, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hv']
    apply AlgHom.ext
    intro z
    exact (congrArg F' ((E n).symm_apply_apply z).symm).trans (AlgHom.congr_fun eq (E n z))

/-- On the original prime-power stage the same inverse extracts all
exponents divisible by the order, across every vertex. -/
theorem stageDescent_original_inv (hm : IsPrimePow m) (n : ℕ)
    (v : V[m]) (x : U[A,W,n].toAmbient.Bf U[A,W,n].J) (d : Fin ((n+1)*W.val.card) →₀ ℕ) :
    let P := MvPolynomial (Fin ((n+1)*W.val.card)) S
    let U := U[A,W,n]
    letI := ((algebraMap P (U.toAmbient.Bf U.J)).comp (algebraMap S P)).toAlgebra
    let y := originalEquiv U ν hm (v ⊗ₜ[S] x)
    let E := stageDescent ν A W hm.one_lt (e := m) (.inl ⟨rfl, .inl hm⟩)
    (show D[A,W,m].ring n from (E.inv.f n).hom y).val.coeff d =
      (v • realize _ (U.toCommon x)).coeff (m • d) := by
  intro P U y E
  refine (stageDescent_inv ν A W hm.one_lt (e := m) (.inl ⟨rfl, .inl hm⟩) n y d).trans ?_
  dsimp only [y]
  erw [originalEquiv_tmul, localMap_tmul]
  rfl

end Cartesian

local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)

/-- The product downstairs, with the function at the initial vertex, and
successive differences taken in the order later minus earlier. -/
def chartSymbol (m : ℕ) [NeZero m] (n : ℕ) (j : Fin (n+1) → Fin W.val.card) :
    D[A,W,m].ring n :=
  ⟨X idx((0 : Fin (n+1)),j 0) * ∏ i : Fin n, divided (algebraMap S K (cycl m))
      (X idx(i.succ,j i.succ) - X idx(i.castSucc,j i.succ)),
    (D[A,W,m].ring n).mul_mem (D[A,W,m].hasX n _) ((D[A,W,m].ring n).prod_mem fun i _ =>
      Algebra.subset_adjoin (Or.inr ⟨_, difference_mem A W i.castSucc i.succ (j i.succ), rfl⟩))⟩

/-- The underlying polynomial of the labelled chart symbol. -/
theorem chartSymbol_val (m : ℕ) [NeZero m] (n : ℕ) (j : Fin (n+1) → Fin W.val.card) :
    (chartSymbol A W m n j).val =
      X idx((0 : Fin (n+1)),j 0) * ∏ i : Fin n, divided (algebraMap S K (cycl m))
        (X idx(i.succ,j i.succ) - X idx(i.castSucc,j i.succ)) := by rfl

private theorem translated_symbol (m n : ℕ) [NeZero m] (s : K)
    (hs : s = algebraMap V[m] K (algebraMap S V[m] (cycl m))) (ht : s ≠ 0)
    (j : Fin (n+1) → Fin W.val.card) :
    (translated A W m n s hs ht (C ⟨X idx((0 : Fin (0+1)),j 0),
      (chart V[m] A W s).hasX 0 _⟩ * ∏ i : Fin n, X (i,j i.succ))).val =
      X idx((0 : Fin (n+1)),j 0) *
        ∏ i : Fin n, divided s (X idx(i.succ,j i.succ) - X idx(i.castSucc,j i.succ)) := by
  subst s
  rw [translated, translationEquiv_apply]
  let t := algebraMap S V[m] (cycl m)
  let F := ((chart V[m] A W (algebraMap V[m] K t)).ring n).val.comp (translation A W t K n)
  have hC (a : (chart V[m] A W (algebraMap V[m] K t)).ring 0) :
      F (C a) = rename (ToricPresentation.blockIndex (fun _ : Fin (0+1) => (0 : Fin (n+1)))) a.val :=
    translation_C A W t n a
  have hX (u : Fin n × Fin W.val.card) :
      F (X u) = divided (algebraMap V[m] K t) (difference u) := translation_X A W t u
  change F (C ⟨X idx((0 : Fin (0+1)),j 0), (chart V[m] A W (algebraMap V[m] K t)).hasX 0 _⟩ *
    ∏ i : Fin n, X (i,j i.succ)) = _
  simp only [map_mul, map_prod, hC, hX, rename_X, ToricPresentation.blockIndex,
    Equiv.symm_apply_apply]
  rfl

/-- The product with one translation variable per edge is exactly the
cochain used downstairs in the symbol comparison. -/
theorem stageTranslation_symbol (m : ℕ) [NeZero m] (n : ℕ)
    (j : Fin (n+1) → Fin W.val.card) :
    stageTranslation A W m n (C ⟨X idx((0 : Fin (0+1)),j 0), D[A,W,m].hasX 0 _⟩ *
      ∏ i : Fin n, X (i,j i.succ)) = chartSymbol A W m n j := by
  apply Subtype.ext
  exact translated_symbol A W m n _ (IsScalarTower.algebraMap_apply S V[m] K _)
    ((map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero m ℤ)) j

private theorem edge_lift (hm : 1 < m) (he : Branch[ν,m,e]) {n : ℕ}
    (p q : Fin (n+1)) (a : Fin W.val.card) :
    let U := U[A,W,n]
    ∃ u : U.enlarged ν,
      imageHom ν U u = expand e (divided (algebraMap S K (cycl m)) (X idx(q,a) - X idx(p,a))) ∧
      algebraMap S _ (cycl m) * u = ofPν U ν (X idx(q,a) ^ e) - ofPν U ν (X idx(p,a) ^ e) := by
  intro U
  let f : MvPolynomial (Fin ((n+1)*W.val.card)) ℤ := X idx(q,a) - X idx(p,a)
  have h : MvPolynomial.map (algebraMap ℤ S) f ∈ U.J := by
    rw [blocks_J]
    exact Ideal.subset_span ⟨_, difference_mem A W p q a, rfl⟩
  let u : U.enlarged ν := ⟨_, selected_frac_mem U ν hm he _ h⟩
  have he₀ : e ≠ 0 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hu : imageHom ν U u = expand e (divided (algebraMap S K (cycl m)) f) :=
    integral_frac U hm he₀ f
  refine ⟨u, hu, image_injective ν U ?_⟩
  have ht : algebraMap S K (cycl m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero m ℤ)
  rw [map_mul, image_scalar, hu, image_diff, divided,
    map_mul, expand_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  simp only [f, map_sub, map_X, expand_X]


/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The unreduced pullback to
the completed stage sends the product downstairs to the product of the
specified upstairs divided differences. The latter are unique by regularity. -/
theorem stagePullback_symbol (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    (j : Fin (n+1) → Fin W.val.card) :
    let Y := labelPower ν A W n e
    let U := U[A,W,n]
    ∀ u : Fin n → (U.GνSystem ν).limit,
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl m)) * u i =
        Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) →
      ((stagePullback ν A W hm he).f n).hom (chartSymbol A W m n j) =
        (1 : V[m]) ⊗ₜ[S] (Y 0 (j 0) * ∏ i, u i) := by
  intro Y U u hu
  let y := ofPν U ν (X idx((0 : Fin (n+1)),j 0) ^ e)
  choose v hv hv' using fun i : Fin n => edge_lift ν A W hm he i.castSucc i.succ (j i.succ)
  have ht : IsLeftRegular ((U.GνSystem ν).of (algebraMap S _ (cycl m))) :=
    enlargedEnvelope_regular U ν hm (isCyclOrQInt_cycl m)
  have h (i : Fin n) : (U.GνSystem ν).of (v i) = u i := by
    apply ht
    dsimp only
    rw [hu, ← map_mul]
    exact (congrArg (U.GνSystem ν).of (hv' i)).trans (ring_sub _ _ _)
  have hx : ((stageDescent ν A W hm he).hom.f n).hom (chartSymbol A W m n j) =
      (1 : V[m]) ⊗ₜ[S] (y * ∏ i, v i) := by
    apply localMap_injective U ν m
    rw [stageDescent_hom, localMap_tmul, one_smul]
    change expand e (chartSymbol A W m n j).val = imageHom ν U (y * ∏ i, v i)
    simp only [chartSymbol, map_mul, map_prod, expand_X, y, U, image_power, hv]
  rw [stagePullback_f, hx, completion_tmul, map_mul, map_prod]
  exact congrArg (fun z => (1 : V[m]) ⊗ₜ[S] (Y 0 (j 0) * z))
    (Finset.prod_congr rfl fun i _ => h i)

local notation "E[" ν "," A "]" =>
  (HomologicalComplex.extend (totalComplex (enlargedData ν) A) ComplexShape.embeddingUpNat)

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. On every labelled form the
representative for the existing comparison can be taken from the forward map
of power descent. This statement involves no hypothesis on cohomology. -/
theorem symbolMap_pullback (hm : 1 < m) (he : Branch[ν,m,e]) (n : ℕ)
    (j : Fin (n+1) → Fin W.val.card) :
    let U := U[A,W,n]
    let t := algebraMap S Habiro (cycl m)
    let k := CyclotomicField m ℚ
    ∃ (z : (U.GνSystem ν).limit) (x : decalageCycles t E[ν,A] n),
      ((stagePullback ν A W hm he).f n).hom (chartSymbol A W m n j) = (1 : V[m]) ⊗ₜ[S] z ∧
      x.val = stageClass ν A W n z ∧
      (symbolMap ν A hm).f n (labelForm k A W n j) =
        (1 : k) ⊗ₜ[Habiro,zetaHom m] (Submodule.Quotient.mk (p := bocksteinRel t E[ν,A] n) x) := by
  obtain ⟨u, x, hu, hx, hθ⟩ := symbolMap_label ν A hm W n j e he
  exact ⟨_, x, stagePullback_symbol ν A W hm he n j u hu, hx, hθ⟩

end Masullo.ADII.Hab.PowerDescent
