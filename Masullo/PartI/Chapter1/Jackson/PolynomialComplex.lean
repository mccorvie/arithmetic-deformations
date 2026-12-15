module

public import Masullo.PartI.Chapter1.Jackson.CoefficientDifferentials
import Masullo.PartI.Chapter1.Jackson.PolynomialComplex_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §5.2. The Jackson complex of a polynomial presentation. -/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S
attribute [local instance] jacksonBase

section Exterior

variable {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]

/-- Paper: ADII §5.2, p. 9. In the coefficient of an increasing (b + 1)-tuple I,
differentiate the coefficient with its j-th index omitted in direction Iⱼ.
The sign moves the new leftmost exterior symbol to position j, counting from zero. -/
@[expose] def jacksonDifferential (partialOp : Fin k → A →ₗ[S] A) (b : ℕ) :
    ((Fin b ↪o Fin k) → A) →ₗ[S] ((Fin (b + 1) ↪o Fin k) → A) :=
  LinearMap.pi fun I => ∑ j : Fin (b + 1), ((-1 : ℤ) ^ j.val) •
    ((partialOp (I j)).comp (LinearMap.proj (j.succAboveOrderEmb.trans I)))

section

private theorem jackson_swap_sign {b : ℕ} (u : Fin (b + 2)) (v : Fin (b + 1)) :
    (-1 : ℤ) ^ ((u.succAbove v).val + (v.predAbove u).val) =
      -((-1 : ℤ) ^ (u.val + v.val)) := by
  rcases lt_or_ge v.castSucc u with huv | huv
  · rw [Fin.succAbove_of_castSucc_lt _ _ huv, Fin.predAbove_of_castSucc_lt _ _ huv]
    have h : v.castSucc.val + (u.pred (Fin.ne_zero_of_lt huv)).val + 1 = u.val + v.val := by
      simp only [Fin.val_castSucc, Fin.val_pred] at *
      omega
    rw [← h, pow_succ, mul_neg_one, neg_neg]
  · rw [Fin.succAbove_of_le_castSucc _ _ huv, Fin.predAbove_of_le_castSucc _ _ huv]
    have h : v.succ.val + (u.castPred (Fin.ne_of_lt (lt_of_le_of_lt huv (Fin.castSucc_lt_last v)))).val =
        u.val + v.val + 1 := by
      simp only [Fin.val_succ, Fin.coe_castPred]
      omega
    rw [h, pow_succ, mul_neg_one]

end

/-- Paper: ADII §5.2, p. 9. Pairwise commutation cancels the two contributions
from each pair of omitted indices. -/
theorem jacksonDifferential_sq (partialOp : Fin k → A →ₗ[S] A)
    (comm : ∀ i j, Function.Commute (partialOp i) (partialOp j)) (b : ℕ) :
    (jacksonDifferential partialOp (b + 1)).comp (jacksonDifferential partialOp b) = 0 := by
  classical
  apply LinearMap.ext
  intro ω
  funext I
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, jacksonDifferential,
    LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    ← pow_add, ← Finset.sum_product']
  let swap : Fin (b + 2) × Fin (b + 1) → Fin (b + 2) × Fin (b + 1) :=
    fun uv => (uv.1.succAbove uv.2, uv.2.predAbove uv.1)
  refine Finset.sum_ninvolution swap ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩
    have h : (v.predAbove u).succAboveOrderEmb.trans ((u.succAbove v).succAboveOrderEmb.trans I) =
        v.succAboveOrderEmb.trans (u.succAboveOrderEmb.trans I) := by
      ext a
      simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply,
        Fin.succAbove_succAbove_succAbove_predAbove]
    simp only [swap, h, RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply,
      Fin.succAbove_succAbove_predAbove, jackson_swap_sign, neg_smul]
    rw [comm (I u) (I (u.succAbove v)) _, add_neg_cancel]
  · intro uv _ eq
    exact Fin.succAbove_ne uv.1 uv.2 (congrArg Prod.fst eq)
  · intro uv
    simp only [Finset.univ_product_univ, Finset.mem_univ]
  · rintro ⟨u, v⟩
    simp only [swap, Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]


/-- Paper: ADII §5.2, p. 9. The S-linear cochain complex for the indicated family
of commuting coordinate derivatives. Increasing tuples index a finite direct
sum in each degree, including one empty wedge in degree zero. -/
@[expose] def jacksonComplex (partialOp : Fin k → A →ₗ[S] A)
    (comm : ∀ i j, Function.Commute (partialOp i) (partialOp j)) : CochainComplex (ModuleCat S) ℕ :=
  CochainComplex.of (fun b => ModuleCat.of S ((Fin b ↪o Fin k) → A))
    (fun b => ModuleCat.ofHom (jacksonDifferential partialOp b))
    (fun b => congrArg ModuleCat.ofHom (jacksonDifferential_sq partialOp comm b))

end Exterior

variable {e k : ℕ} {R : Type*} [CommRing R] [Algebra S R] {U : Presentation P[e] R}
variable {B : CommAlgCat.{0} P[e]} {X : OrderRing U B} {Y : OrderRing U (completed B)}

section

open scoped TensorProduct

private theorem jacksonPolynomial_monomial (i : Fin e) (m : Fin e →₀ ℕ) (a : S) :
    jacksonPolynomial i (MvPolynomial.monomial m a) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a := by
  exact Finsupp.lsum_single S (fun d : Fin e →₀ ℕ =>
    qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a

private theorem jacksonPolynomial_commute (i j : Fin e) :
    Function.Commute (jacksonPolynomial i) (jacksonPolynomial j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  intro a
  induction a using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [jacksonPolynomial_monomial, LinearMap.map_smul, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero, smul_smul]
    rw [tsub_right_comm, mul_comm]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

private theorem rationalMap_includeRight_eq {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : K) :
    rationalMap f (Algebra.TensorProduct.includeRight x) =
      Algebra.TensorProduct.includeRight (f x) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem positive_denominator {K : Type*} [CommRing K]
    (m : Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)) :
    ∃ n : ℕ+, m.val = n.val := by
  obtain ⟨z, hz, hz'⟩ := m.property
  have hp : 0 < z := hz
  lift z to ℕ using hp.le
  refine ⟨⟨z, by exact_mod_cast hp⟩, ?_⟩
  change m.val = (z : K)
  simpa only [Int.cast_natCast, eq_intCast] using hz'.symm

private theorem rational_polynomial_representative {T : CommAlgCat.{0} P[e]} (m : ℕ)
    (surj : Function.Surjective (rationalMap
      (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := T) (Algebra.ofId _ _) m).toRingHom))
    (a : T) : ∃ (n : ℕ+) (b : P[e]),
      reduction T m (n.val • a) = reduction T m (algebraMap P[e] T b) := by
  let K := trunc (CommAlgCat.of P[e] P[e]) m
  let L := trunc T m
  let q := (truncMap (T := CommAlgCat.of P[e] P[e]) (T' := T) (Algebra.ofId _ _) m).toRingHom
  let ιK := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := K)
  let ιL := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := L)
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let : Algebra L (ℚ ⊗[ℤ] L) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  let N := Algebra.algebraMapSubmonoid L (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight ℚ (Submonoid.pos ℤ)
  have : IsLocalization N (ℚ ⊗[ℤ] L) := IsLocalization.tensorRight ℚ (Submonoid.pos ℤ)
  obtain ⟨r, hr⟩ := surj (ιL (reduction T m a))
  obtain ⟨⟨x, d⟩, hd⟩ := IsLocalization.surj M r
  obtain ⟨n, hn⟩ := positive_denominator d
  have hx : r * ιK d.val = ιK x := hd
  rw [hn, map_natCast] at hx
  have hr' : rationalMap q r = ιL (reduction T m a) := hr
  have hq := congrArg (rationalMap q) hx
  rw [map_mul, hr', map_natCast, show rationalMap q (ιK x) = ιL (q x)
    from rationalMap_includeRight_eq q x] at hq
  have hrel : ιL (n.val • reduction T m a) = ιL (q x) := by
    rw [map_nsmul, nsmul_eq_mul, mul_comm]
    exact hq
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists N (ℚ ⊗[ℤ] L)).mp hrel
  obtain ⟨l, hl⟩ := positive_denominator c
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (parameter (CommAlgCat.of P[e] P[e])) m) x
  have hb : q (Ideal.Quotient.mk (level (parameter (CommAlgCat.of P[e] P[e])) m) b) =
      reduction T m (algebraMap P[e] T b) := rfl
  refine ⟨l * n, l.val • b, ?_⟩
  rw [hl, ← nsmul_eq_mul, ← nsmul_eq_mul, smul_smul, hb] at hc
  simpa only [PNat.mul_coe, map_nsmul] using hc

private theorem CompletionPair.jackson_representative (c : CompletionPair X Y)
    (m : ℕ+) (a : completed B) : ∃ (n : ℕ+) (b : P[e]),
      reduction (completed B) m (n.val • a) =
        reduction (completed B) m (algebraMap P[e] (completed B) b) := by
  have hm : (m.val - 1) + 1 = m.val := Nat.sub_add_cancel m.pos
  cases c with
  | regular V =>
    have h := (rational_trunc V (m.val - 1)).surjective
    rw [hm] at h
    exact rational_polynomial_representative m h a
  | localPolynomial _ poly =>
    have h := (local_rational_trunc U poly (m.val - 1)).surjective
    rw [hm] at h
    exact rational_polynomial_representative m h a

private theorem rational_nsmul_cancel {K : Type*} [CommRing K] (n : ℕ+) {x y : ℚ ⊗[ℤ] K}
    (hxy : n.val • x = n.val • y) : x = y := by
  let h := (Nat.cast_ne_zero.mpr n.ne_zero : (n.val : ℚ) ≠ 0)
  exact (smul_right_injective (ℚ ⊗[ℤ] K) h) (by
    simpa only [Nat.cast_smul_eq_nsmul] using hxy)

end

/-- Paper: ADII §5.2, p. 9. The coordinate operators on D commute at each rational
h-adic precision and hence on the limit. -/
theorem CompletionPair.jacksonD_commute (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i j : Fin e) :
    Function.Commute (c.jacksonD toric i) (c.jacksonD toric j) := by
  intro a
  apply c.rationalResidues_injective
  funext m
  obtain ⟨n, b, hb⟩ := c.jackson_representative m a
  have hi := (c.exists_jacksonD toric i).exists.choose_spec
  have hj := (c.exists_jacksonD toric j).exists.choose_spec
  have hij := hi m n (c.jacksonD toric j a) (jacksonPolynomial j b) (hj m n a b hb)
  have hji := hj m n (c.jacksonD toric i a) (jacksonPolynomial i b) (hi m n a b hb)
  rw [jacksonPolynomial_commute i j b] at hij
  apply rational_nsmul_cancel n
  simpa only [CompletionPair.jacksonD, map_nsmul] using
    congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)) (hij.trans hji.symm)

section

private theorem CompletionPair.jacksonCcD_residue (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (z : Y.HLimit) (r : ℕ) (a : completed B)
    (ha : z.val (3 * (r + 1)) = Ideal.Quotient.mk _ a) :
    (c.jacksonCcD toric i z).val r = Ideal.Quotient.mk _ (c.jacksonD toric i a) := by
  rw [CompletionPair.jacksonCcD]
  exact (c.exists_jacksonCcD toric i).exists.choose_spec z r a ha

end

/-- Paper: ADII §5.2, p. 9. The extended operators on 𝓓 commute. -/
theorem CompletionPair.jacksonCcD_commute (c : CompletionPair X Y) (toric : U.toAmbient.IsToric) (i j : Fin e) :
    Function.Commute (c.jacksonCcD toric i) (c.jacksonCcD toric j) := by
  intro z
  apply Subtype.ext
  funext r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (3 * (3 * (r + 1) + 1)))
  rw [c.jacksonCcD_residue toric i _ r _ (c.jacksonCcD_residue toric j _ _ _ ha.symm),
    c.jacksonCcD_residue toric j _ r _ (c.jacksonCcD_residue toric i _ _ _ ha.symm),
    c.jacksonD_commute toric i j a]

/-- Paper: ADII §5.2, p. 9. The Jackson complex over D before passage to the
factorial completion. The embedding lists the distinguished coordinates in their chosen order. -/
@[expose] def CompletionPair.jacksonComplexD (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (block : Fin k ↪o Fin e) : CochainComplex (ModuleCat.{0} S) ℕ :=
  jacksonComplex (fun i => c.jacksonD toric (block i)) (fun i j => c.jacksonD_commute toric (block i) (block j))

/-- Paper: ADII §5.2, p. 9. The Jackson complex K of 𝓓 uses the identity embedding
for the whole presentation. In the relative complex only the listed block is differentiated. -/
@[expose] def CompletionPair.jacksonComplexCcD (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (block : Fin k ↪o Fin e) : CochainComplex (ModuleCat.{0} S) ℕ :=
  jacksonComplex (fun i => c.jacksonCcD toric (block i)) (fun i j => c.jacksonCcD_commute toric (block i) (block j))

section Relative

variable {e' : ℕ} {R' : Type*} [CommRing R'] [Algebra S R'] {U' : Presentation P[e'] R'}

section

variable {B' : CommAlgCat.{0} P[e']} {X' : OrderRing U' B'} {Y' : OrderRing U' (completed B')}

private theorem jacksonShift_of_notMem_vars (j : Fin e') (p : P[e']) (hp : j ∉ p.vars) :
    jacksonShift j p = p := by
  -- Compare the two evaluations only on variables occurring in the polynomial.
  have he := MvPolynomial.eval₂Hom_congr' (p₁ := p) (p₂ := p)
    (f₁ := algebraMap S P[e']) (f₂ := algebraMap S P[e'])
    (g₁ := fun l => if l = j then MvPolynomial.C Polynomial.X * MvPolynomial.X l
      else MvPolynomial.X l) (g₂ := MvPolynomial.X)
    rfl (fun l hl _ => ite_eq_right (show l ≠ j from fun eq => hp (eq ▸ hl))) rfl
  exact he.trans (MvPolynomial.aeval_X_left_apply p)

private theorem jacksonPolynomial_natural (f : P[e] →ₐ[S] P[e'])
    (i : Fin e) (j : Fin e') (fixed : f (MvPolynomial.X i) = MvPolynomial.X j)
    (independent : ∀ l ≠ i, j ∉ (f (MvPolynomial.X l)).vars) (b : P[e]) :
    jacksonPolynomial j (f b) = f (jacksonPolynomial i b) := by
  have hshift : (jacksonShift j).comp f = f.comp (jacksonShift i) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply]
    by_cases hl : l = i
    · subst l
      simp only [fixed, jacksonShift, MvPolynomial.aeval_X, ite_true,
        map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [jacksonShift_of_notMem_vars j _ (independent l hl)]
      simp only [jacksonShift, MvPolynomial.aeval_X, ite_eq_right hl]
  have hh : h ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [map_one] using (Polynomial.X_ne_C (1 : ℤ)))
  apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero j))
  have hf := congrArg f (jacksonPolynomial_difference i b)
  simp only [map_mul, map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, fixed] at hf
  have hs : jacksonShift j (f b) = f (jacksonShift i b) := DFunLike.congr_fun hshift b
  rw [jacksonPolynomial_difference, hs]
  exact hf.symm

private theorem jackson_map_coeff
    {L : Ambient P[e]} {J : Ideal P[e]} {L' : Ambient P[e']} {J' : Ideal P[e']}
    (f : PresentationMap L J L' J') (b : P[e]) :
    f.completedMap (algebraMap P[e] (completed (L.Bf J)) b) =
      algebraMap P[e'] (completed (L'.Bf J')) (f.toRingHom b) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hb : algebraMap P[e] (completed (L.Bf J)) b =
      toCompletion (L.Bf J) (L.includeFraction J p (algebraMap P[e] (L.Ef J p) b)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hf : (⟨f.localized p (algebraMap P[e] (L.Ef J p) b),
      f.maps_fraction p (algebraMap P[e] (L.Ef J p) b)⟩ : L'.Ef J' p) =
      algebraMap P[e'] (L'.Ef J' p) (f.toRingHom b) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) b
  rw [hb, f.completedMap_apply p, hf, AlgHom.commutes, AlgHom.commutes]

private theorem jackson_setup_map_coeff (V : Setup P[e] R) (W : Setup P[e'] R')
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J) (b : P[e]) :
    V.map W f (algebraMap P[e] V.D b) = algebraMap P[e'] W.D (f.toRingHom b) := by
  have hV : V.fractionEquiv.toRingHom (algebraMap P[e] V.D b) =
      algebraMap P[e] _ b := V.fractionEquiv.commutes b
  have hW : W.fractionEquiv.symm.toRingHom (algebraMap P[e'] _ (f.toRingHom b)) =
      algebraMap P[e'] W.D (f.toRingHom b) := W.fractionEquiv.symm.commutes _
  rw [Setup.map, RingHom.comp_apply, RingHom.comp_apply, hV, jackson_map_coeff, hW]

private theorem jacksonD_natural (c : CompletionPair X Y) (c' : CompletionPair X' Y')
    (toric : U.toAmbient.IsToric) (toric' : U'.toAmbient.IsToric) (i : Fin e) (j : Fin e')
    (g : completed B →+* completed B') (f : P[e] →ₐ[S] P[e'])
    (hg : ∀ b, g (algebraMap P[e] (completed B) b) = algebraMap P[e'] (completed B') (f b))
    (hf : ∀ b, jacksonPolynomial j (f b) = f (jacksonPolynomial i b)) (a : completed B) :
    c'.jacksonD toric' j (g a) = g (c.jacksonD toric i a) := by
  apply c'.rationalResidues_injective
  funext m
  have hp : g (parameter (completed B)) = parameter (completed B') := by
    rw [parameter, hg, AlgHom.commutes, parameter]
  have hle : level (parameter (completed B)) m ≤ (level (parameter (completed B')) m).comap g := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [level, Ideal.map_pow, Ideal.map_span, Set.image_singleton, hp]
    rfl
  let gm : trunc (completed B) m →+* trunc (completed B') m := Ideal.quotientMap _ g hle
  have hgm (x : completed B) : gm (reduction (completed B) m x) = reduction (completed B') m (g x) :=
    Ideal.quotientMap_mk
  obtain ⟨n, b, hb⟩ := c.jackson_representative m a
  have hb' := congrArg gm hb
  rw [hgm, hgm, map_nsmul, hg] at hb'
  have hi := (c.exists_jacksonD toric i).exists.choose_spec m n a b hb
  have hj := (c'.exists_jacksonD toric' j).exists.choose_spec m n (g a) (f b) hb'
  have hgi := congrArg gm hi
  rw [hgm, hgm, map_nsmul, hg, ← hf b] at hgi
  apply rational_nsmul_cancel n
  simpa only [CompletionPair.jacksonD, map_nsmul] using
    congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)) (hj.trans hgi.symm)

private theorem jacksonHLimit_natural (c : CompletionPair X Y) (c' : CompletionPair X' Y')
    (toric : U.toAmbient.IsToric) (toric' : U'.toAmbient.IsToric) (i : Fin e) (j : Fin e')
    (g : completed B →+* completed B') (hg : ∀ r, Y.H r ≤ (Y'.H r).comap g)
    (hD : ∀ a, c'.jacksonD toric' j (g a) = g (c.jacksonD toric i a)) (z : Y.HLimit) :
    c'.jacksonCcD toric' j (Y.mapHLimit Y' g hg z) =
      Y.mapHLimit Y' g hg (c.jacksonCcD toric i z) := by
  apply Subtype.ext
  funext r
  have hmap (w : Y.HLimit) (n : ℕ) :
      (Y.mapHLimit Y' g hg w).val n = Ideal.quotientMap (Y'.HSystem.level n) g
        (show Y.HSystem.level n ≤ (Y'.HSystem.level n).comap g from hg n) (w.val n) := rfl
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z.val (3 * (r + 1)))
  have hga : (Y.mapHLimit Y' g hg z).val (3 * (r + 1)) = Ideal.Quotient.mk _ (g a) := by
    rw [hmap, ← ha, Ideal.quotientMap_mk]
  rw [c'.jacksonCcD_residue toric' j _ r _ hga, hmap, c.jacksonCcD_residue toric i _ r _ ha.symm,
    Ideal.quotientMap_mk, hD]

end

/-- Paper: ADII §5.2, p. 10. On a presentation by a relatively regular list, the
map of completed algebras commutes with differentiation in a variable it fixes.
Images of all other variables omit that target variable. -/
theorem Setup.jacksonCcD_natural (V : Setup P[e] R) (W : Setup P[e'] R')
    (toric : V.toAmbient.IsToric) (toric' : W.toAmbient.IsToric)
    (f : PresentationMap V.toAmbient V.toPresentation.J W.toAmbient W.toPresentation.J)
    (i : Fin e) (j : Fin e') (fixed : f.toRingHom (MvPolynomial.X i) = MvPolynomial.X j)
    (independent : ∀ l ≠ i, j ∉ (f.toRingHom (MvPolynomial.X l)).vars) (z : V.ccD) :
    (CompletionPair.regular W).jacksonCcD toric' j (V.completedMap W f z) =
      V.completedMap W f ((CompletionPair.regular V).jacksonCcD toric i z) := by
  let F : P[e] →ₐ[S] P[e'] := { f.toRingHom with commutes' := f.over }
  exact jacksonHLimit_natural (.regular V) (.regular W) toric toric' i j (V.map W f) (V.map_H W f)
    (jacksonD_natural (.regular V) (.regular W) toric toric' i j (V.map W f) F
      (jackson_setup_map_coeff V W f) (jacksonPolynomial_natural F i j fixed independent)) z

/-- Paper: ADII §5.2, p. 10. For locally regular polynomial presentations the
fractional construction gives the same relative commutation law. Apply the
identity to each distinguished coordinate, allowing substitutions to identify
variables in the other factors. -/
theorem Presentation.jacksonCcD_natural (toric : U.toAmbient.IsToric) (toric' : U'.toAmbient.IsToric)
    (f : PresentationMap U.toAmbient U.J U'.toAmbient U'.J)
    (i : Fin e) (j : Fin e') (fixed : f.toRingHom (MvPolynomial.X i) = MvPolynomial.X j)
    (independent : ∀ l ≠ i, j ∉ (f.toRingHom (MvPolynomial.X l)).vars) :
    let poly : ∃ n, Nonempty (P[n] ≃ₐ[S] P[e]) := ⟨e, ⟨AlgEquiv.refl⟩⟩
    let poly' : ∃ n, Nonempty (P[n] ≃ₐ[S] P[e']) := ⟨e', ⟨AlgEquiv.refl⟩⟩
    ∀ z : U.localCcD poly,
      (CompletionPair.localPolynomial U' poly').jacksonCcD toric' j (U.localCompletedMap U' poly poly' f z) =
        U.localCompletedMap U' poly poly' f ((CompletionPair.localPolynomial U poly).jacksonCcD toric i z) := by
  intro poly poly' z
  let F : P[e] →ₐ[S] P[e'] := { f.toRingHom with commutes' := f.over }
  exact jacksonHLimit_natural (.localPolynomial U poly) (.localPolynomial U' poly') toric toric' i j
    f.completedMap (U.local_map_H U' poly poly' f)
    (jacksonD_natural (.localPolynomial U poly) (.localPolynomial U' poly') toric toric' i j
      f.completedMap F (jackson_map_coeff f) (jacksonPolynomial_natural F i j fixed independent)) z

end Relative

section

private theorem jacksonPolynomial_X_self (i : Fin e) :
    jacksonPolynomial i (MvPolynomial.X i) = 1 := by
  have hq : qInt 1 = 1 := by
    simp only [qInt_eq_sum, Finset.sum_range_one, pow_zero]
  rw [MvPolynomial.X, jacksonPolynomial_monomial, Finsupp.single_eq_same, hq, one_smul,
    tsub_self, MvPolynomial.monomial_zero', map_one]

private theorem CompletionPair.jacksonCcD_coeff (c : CompletionPair X Y) (toric : U.toAmbient.IsToric)
    (i : Fin e) (b : P[e]) :
    c.jacksonCcD toric i (algebraMap P[e] Y.HLimit b) =
      algebraMap P[e] Y.HLimit (jacksonPolynomial i b) := by
  calc
    _ = Y.HSystem.of (c.jacksonD toric i (algebraMap P[e] (completed B) b)) :=
      c.jacksonCcD_of toric i _
    _ = _ := congrArg Y.HSystem.of (c.jacksonD_coeff toric i b)

private theorem jackson_T_one_nonzero (V : Setup P[2] S) : (1 : V.toPresentation.T 1) ≠ 0 := by
  let ev : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let f := ev.comp V.ε.toRingHom
  have ha : V.toPresentation.a ^ (1 : ℕ) ≤ RingHom.ker f := by
    rw [pow_one, Presentation.a]
    apply sup_le
    · intro b hb
      have hb' : V.ε.toRingHom b = 0 := RingHom.mem_ker.mp hb
      exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, hb', map_zero])
    · apply Ideal.span_le.mpr
      intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      have hv : V.ε.toRingHom (algebraMap S P[2] h) = h := V.ε.commutes h
      apply RingHom.mem_ker.mpr
      rw [RingHom.comp_apply, hv]
      simp only [ev, h, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self]
  let q := Ideal.Quotient.lift (V.toPresentation.a ^ 1) f (fun _ hb => RingHom.mem_ker.mp (ha hb))
  let g : V.toPresentation.T 1 →ₐ[ℚ] ℚ := AlgHom.liftEquiv ℤ ℚ _ ℚ q.toIntAlgHom
  intro h
  exact one_ne_zero ((map_one g).symm.trans ((congrArg g h).trans (map_zero g)))

open scoped Pointwise in
private theorem jackson_ccD_coeff_eq_toT (V : Setup P[2] S) {b c : P[2]}
    (h : algebraMap P[2] V.ccD b = algebraMap P[2] V.ccD c) :
    V.toPresentation.toT 1 b = V.toPresentation.toT 1 c := by
  let Y := OrderRing.onD V
  have hq : Ideal.Quotient.mk (Y.HSystem.level 3) (algebraMap P[2] V.D b) =
      Ideal.Quotient.mk (Y.HSystem.level 3) (algebraMap P[2] V.D c) :=
    congrArg (fun z : V.ccD => z.val 3) h
  have hG : algebraMap P[2] V.D b - algebraMap P[2] V.D c ∈ Y.G 1 :=
    Y.H_three_le_G 1 (Ideal.Quotient.eq.mp hq)
  have hF : algebraMap P[2] V.D b - algebraMap P[2] V.D c ∈ Y.F 1 :=
    Submodule.smul_le_self_of_tower _ (Y.F 1) hG
  have ht : Y.tau 1 (algebraMap P[2] V.D b - algebraMap P[2] V.D c) = 0 := RingHom.mem_ker.mp hF
  have hone : (1 : ℕ+).val = 1 := rfl
  rwa [map_sub, sub_eq_zero, Y.tau_coeff, Y.tau_coeff, hone] at ht

private theorem jackson_wedge_coeff {A : Type*} [Ring A] [Module S A]
    (deriv : Fin 2 → A →ₗ[S] A) (comm : ∀ i j, Function.Commute (deriv i) (deriv j))
    (t : A) (ht : deriv 1 t = 1) :
    ((jacksonComplex deriv comm).d 1 2 (fun I => if I 0 = 0 then t else 0))
        (OrderEmbedding.id (Fin 2)) = -1 := by
  have h₀ : ((0 : Fin 2).succAboveOrderEmb.trans (OrderEmbedding.id (Fin 2))) 0 = 1 := rfl
  have h₁ : ((1 : Fin 2).succAboveOrderEmb.trans (OrderEmbedding.id (Fin 2))) 0 = 0 := rfl
  have hd : (jacksonComplex deriv comm).d 1 2 = ModuleCat.ofHom (jacksonDifferential deriv 1) :=
    CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin 2) → A))
      (fun b => ModuleCat.ofHom (jacksonDifferential deriv b)) 1
  calc
    _ = jacksonDifferential deriv 1 (fun I => if I 0 = 0 then t else 0) (OrderEmbedding.id (Fin 2)) :=
      congrArg (fun d : (jacksonComplex deriv comm).X 1 ⟶ (jacksonComplex deriv comm).X 2 =>
        d (fun I => if I 0 = 0 then t else 0) (OrderEmbedding.id (Fin 2))) hd
    _ = _ := by
      have hn : (1 : Fin 2) ≠ 0 := by decide
      simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, OrderEmbedding.coe_id, id_eq]
      rw [Fin.sum_univ_two]
      simp only [h₀, h₁, ite_eq_right hn, ite_true, map_zero, smul_zero, zero_add,
        Fin.val_one, pow_one, neg_one_zsmul, ht]

end

/-- Paper: ADII §5.2, p. 9. On the toric plane d(T₁ dT₀) has coefficient −1 on
dT₀ ∧ dT₁, both on D and on 𝓓. This tests the sign on a nonzero two-form. -/
theorem jackson_wedge_witness :
    let V := jackson_plane_setup.choose
    let toric := jackson_plane_setup.choose_spec.1
    let c := CompletionPair.regular V
    let t : P[2] := MvPolynomial.X 1
    let full := OrderEmbedding.id (Fin 2)
    let ω := fun I : Fin 1 ↪o Fin 2 => if I 0 = 0 then algebraMap P[2] V.D t else 0
    let ω' := fun I : Fin 1 ↪o Fin 2 => if I 0 = 0 then algebraMap P[2] V.ccD t else 0
    ((c.jacksonComplexD toric full).d 1 2 ω) full = -1 ∧
      ((c.jacksonComplexCcD toric full).d 1 2 ω') full = -1 ∧
      (-1 : V.ccD) ≠ 0 := by
  intro V toric c t full ω ω'
  refine ⟨?_, ?_, ?_⟩
  · apply jackson_wedge_coeff
    exact (c.jacksonD_coeff toric 1 (MvPolynomial.X 1)).trans (by rw [jacksonPolynomial_X_self, map_one])
  · apply jackson_wedge_coeff
    exact (c.jacksonCcD_coeff toric 1 (MvPolynomial.X 1)).trans (by rw [jacksonPolynomial_X_self, map_one])
  · apply neg_ne_zero.mpr
    intro hz
    have hz' : algebraMap P[2] V.ccD 1 = algebraMap P[2] V.ccD 0 := by
      rw [map_one, map_zero]
      exact hz
    have ht' := jackson_ccD_coeff_eq_toT V hz'
    rw [map_one, map_zero] at ht'
    exact jackson_T_one_nonzero V ht'

section

open TauCeti

private theorem lambda_map_of_adams {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (L : PreLambdaStructure A) (f : A →+* A)
    (hf : ∀ n a, f (L.adams n a) = L.adams n (f a)) (n : ℕ) (a : A) :
    f (L.lambda n a) = L.lambda n (f a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [L.lambda_zero, map_one]
    · have hs : f (∑ l ∈ Finset.Ico 1 n,
          (-1 : A) ^ (l + 1) * L.lambda l a * L.adams (n - l) a) =
          ∑ l ∈ Finset.Ico 1 n, (-1 : A) ^ (l + 1) * L.lambda l (f a) * L.adams (n - l) (f a) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro l hl
        simp only [map_mul, map_pow, map_neg, map_one, hf, ih l (Finset.mem_Ico.mp hl).2]
      have hm := hf n a
      rw [L.adams_eq_sum, L.adams_eq_sum, map_add, hs, add_right_inj] at hm
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at hm
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr hn)) hm

private theorem toric_power_map_adams (L : Ambient P[e]) (toric : L.IsToric)
    (f : P[e] →ₐ[S] P[e]) (powers : Fin e → ℕ)
    (hf : ∀ l, f (MvPolynomial.X l) = MvPolynomial.X l ^ powers l) (n : ℕ) :
    ∀ b, f (L.lambda.adams n b) = L.lambda.adams n (f b) := by
  induction n using Nat.recOnMul with
  | zero => simp only [L.lambda.adams_zero, AddMonoidHom.zero_apply, map_zero, implies_true]
  | one => simp only [L.lambda.adams_one, AddMonoidHom.id_apply, implies_true]
  | prime p hp =>
    let φ := L.special.adamsRingHom hp.ne_zero
    have hcoe : (φ : P[e] → P[e]) = L.lambda.adams p := L.special.coe_adamsRingHom hp.ne_zero
    have hφ : (f.toRingHom.comp φ) = φ.comp f.toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext
        · have he := RingHom.ext_int
            (((f.toRingHom.comp φ).comp MvPolynomial.C).comp Polynomial.C)
            (((φ.comp f.toRingHom).comp MvPolynomial.C).comp Polynomial.C)
          exact RingHom.congr_fun he
        · have hq : φ (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X ^ p := by
            simpa only [hcoe, MvPolynomial.algebraMap_eq] using L.adams_q p hp.ne_zero
          have hfix : f.toRingHom (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
            f.commutes _
          simp only [RingHom.comp_apply, hq, hfix, map_pow]
      · intro l
        have hX : φ (MvPolynomial.X l) = MvPolynomial.X l ^ p := by
          rw [hcoe]
          exact toric ⟨p, hp⟩ l
        have hF : f.toRingHom (MvPolynomial.X l) = MvPolynomial.X l ^ powers l := hf l
        simp only [RingHom.comp_apply, hF, hX, map_pow, ← pow_mul, mul_comm]
    intro b
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hcoe] using
      RingHom.congr_fun hφ b
  | mul n m hn hm =>
    intro b
    rw [← L.special.adams_adams, hn, hm, L.special.adams_adams]

private theorem jackson_plane_power_map (V : Setup P[2] S) (toric : V.toAmbient.IsToric)
    (origin : ∀ l : Fin 2, V.ε (MvPolynomial.X l) = 0) :
    ∃ f : PresentationMap V.toAmbient V.toPresentation.J V.toAmbient V.toPresentation.J,
      f.toRingHom (MvPolynomial.X 0) = MvPolynomial.X 0 ^ 2 ∧
      f.toRingHom (MvPolynomial.X 1) = MvPolynomial.X 1 ∧
      ∀ l ≠ (1 : Fin 2), 1 ∉ (f.toRingHom (MvPolynomial.X l)).vars := by
  let powers : Fin 2 → ℕ := fun l => if l = 0 then 2 else 1
  let F : P[2] →ₐ[S] P[2] := MvPolynomial.aeval fun l => MvPolynomial.X l ^ powers l
  have hF (l : Fin 2) : F (MvPolynomial.X l) = MvPolynomial.X l ^ powers l := MvPolynomial.aeval_X _ _
  have hn : (1 : Fin 2) ≠ 0 := by decide
  have hε : V.ε.comp F = V.ε := by
    apply MvPolynomial.algHom_ext
    intro l
    have hpos : powers l ≠ 0 := by
      simp only [powers]
      split_ifs <;> decide
    simp only [AlgHom.comp_apply, hF, map_pow, origin, zero_pow hpos]
  let f : PresentationMap V.toAmbient V.toPresentation.J V.toAmbient V.toPresentation.J :=
    { toPreLambdaHom :=
        { toRingHom := F.toRingHom
          map_lambda' := lambda_map_of_adams V.toAmbient.lambda F.toRingHom
            (toric_power_map_adams V.toAmbient toric F powers hF) }
      over := F.commutes
      carries := by
        change V.toPresentation.a ≤ V.toPresentation.a.comap F.toRingHom
        rw [Presentation.a]
        apply sup_le
        · intro b hb
          apply Ideal.mem_sup_left
          have hb' : V.ε b = 0 := RingHom.mem_ker.mp hb
          exact RingHom.mem_ker.mpr ((DFunLike.congr_fun hε b).trans hb')
        · apply Ideal.span_le.mpr
          intro b hb
          obtain rfl := Set.mem_singleton_iff.mp hb
          exact Ideal.mem_sup_right ((F.commutes h).symm ▸ Ideal.mem_span_singleton_self _) }
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (hF 0).trans (by simp only [powers, ite_true])
  · exact (hF 1).trans (by simp only [powers, ite_eq_right hn, pow_one])
  · intro l hl hv
    have hv' : 1 ∈ (MvPolynomial.X l ^ powers l : P[2]).vars := by
      simpa only [show f.toRingHom (MvPolynomial.X l) = MvPolynomial.X l ^ powers l from hF l] using hv
    have hvX := MvPolynomial.vars_pow _ _ hv'
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvX
    exact hl hvX.symm

private theorem jackson_regular_completed_coeff (V : Setup P[2] S)
    (f : PresentationMap V.toAmbient V.toPresentation.J V.toAmbient V.toPresentation.J) (b : P[2]) :
    V.completedMap V f (algebraMap P[2] V.ccD b) = algebraMap P[2] V.ccD (f.toRingHom b) := by
  let Y := OrderRing.onD V
  apply Subtype.ext
  funext r
  have hb : (V.completedMap V f (algebraMap P[2] V.ccD b)).val r =
      Ideal.quotientMap (Y.HSystem.level r) (V.map V f)
        (show Y.HSystem.level r ≤ (Y.HSystem.level r).comap (V.map V f) from V.map_H V f r)
        (Ideal.Quotient.mk (Y.HSystem.level r) (algebraMap P[2] V.D b)) := rfl
  rw [hb, Ideal.quotientMap_mk, jackson_setup_map_coeff]
  rfl

private theorem jackson_plane_not_idempotent :
    let V := jackson_plane_setup.choose
    let x : P[2] := MvPolynomial.X 0
    algebraMap P[2] V.ccD (x ^ 2) ≠ algebraMap P[2] V.ccD x := by
  intro V x he
  let c := CompletionPair.regular V
  let toric := jackson_plane_setup.choose_spec.1
  let b := MvPolynomial.C (qInt 2) * x
  have hx : jacksonPolynomial (0 : Fin 2) (x ^ 2) = b := jackson_plane_setup.choose_spec.2.2.2.1
  have hd := congrArg (c.jacksonCcD toric 0) he
  have hbD := (c.jacksonCcD_coeff toric 0 (x ^ 2)).trans (congrArg (algebraMap P[2] V.ccD) hx)
  have hxD := (c.jacksonCcD_coeff toric 0 x).trans
    (congrArg (algebraMap P[2] V.ccD) (jacksonPolynomial_X_self 0))
  have hd' : algebraMap P[2] V.ccD b = algebraMap P[2] V.ccD 1 :=
    hbD.symm.trans (hd.trans hxD)
  have ht := jackson_ccD_coeff_eq_toT V hd'
  have hx0 : V.toPresentation.toT 1 x = 0 := by
    have hxJ : x ∈ V.toPresentation.J := RingHom.mem_ker.mpr (jackson_plane_setup.choose_spec.2.2.1 0)
    have hxA : x ∈ V.toPresentation.a ^ 1 := by
      rw [pow_one]
      exact Ideal.mem_sup_left hxJ
    calc
      _ = Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk _ x) := rfl
      _ = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxA, map_zero]
  have hb : b = MvPolynomial.C (qInt 2) * x := rfl
  rw [map_one, hb, map_mul, hx0, mul_zero] at ht
  exact jackson_T_one_nonzero V ht.symm

end

/-- Paper: ADII §5.2, p. 10. Squaring T₀ fixes T₁ and preserves the augmentation
at the origin. It acts nontrivially on completed coefficients and leaves
differentiation in T₁ unchanged on the substituted coefficient T₀T₁. -/
theorem jackson_relative_witness :
    let V := jackson_plane_setup.choose
    let toric := jackson_plane_setup.choose_spec.1
    let x : P[2] := MvPolynomial.X 0
    let t : P[2] := MvPolynomial.X 1
    let inc := algebraMap P[2] V.ccD
    ∃ f : PresentationMap V.toAmbient V.toPresentation.J V.toAmbient V.toPresentation.J,
      f.toRingHom x = x ^ 2 ∧ f.toRingHom t = t ∧
      V.completedMap V f (inc x) ≠ inc x ∧
      (CompletionPair.regular V).jacksonCcD toric 1 (V.completedMap V f (inc (x * t))) = inc (x ^ 2) := by
  intro V toric x t inc
  obtain ⟨f, hx, ht, hind⟩ :=
    jackson_plane_power_map V toric jackson_plane_setup.choose_spec.2.2.1
  have hc (b : P[2]) : V.completedMap V f (inc b) = inc (f.toRingHom b) :=
    jackson_regular_completed_coeff V f b
  refine ⟨f, hx, ht, ?_, ?_⟩
  · rw [hc, hx]
    exact jackson_plane_not_idempotent
  · rw [Setup.jacksonCcD_natural V V toric toric f 1 1 ht hind]
    have hderiv : jacksonPolynomial (1 : Fin 2) (x * t) = x := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hzero : jacksonPolynomial (1 : Fin 2) x = 0 := by
        simp only [x, MvPolynomial.X, jacksonPolynomial_monomial, Finsupp.single_eq_of_ne hne,
          qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul]
      have hshift : jacksonShift (1 : Fin 2) x = x := by
        have hne' : (0 : Fin 2) ≠ 1 := Ne.symm hne
        simp only [x, jacksonShift, MvPolynomial.aeval_X, ite_eq_right hne']
      rw [jacksonPolynomial_mul, hzero, hshift, show jacksonPolynomial (1 : Fin 2) t = 1
        from jacksonPolynomial_X_self 1, zero_mul, zero_add, mul_one]
    have hd : (CompletionPair.regular V).jacksonCcD toric 1 (inc (x * t)) = inc x :=
      ((CompletionPair.regular V).jacksonCcD_coeff toric 1 (x * t)).trans (congrArg inc hderiv)
    rw [hd, hc, hx]

end Masullo.ADII
