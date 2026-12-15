module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Fractions
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Limits

/-! Complete, Proposition I.3.5.4.1, p. 106. Extend the Jackson derivative
to the actual h-factorial envelope, using G and H on the fractional ring.
The ordinary h-completion is used only to test rational order. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Hab
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
attribute [local instance] jacksonBase

variable {n : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation n T)
local notation "B" => U.toAmbient.Bf U.J
local notation "cU" => CompletionPair.localPolynomial U.toPresentation (Exists.intro n (Nonempty.intro AlgEquiv.refl))

section

private theorem preserves_pow {A : Type} [CommRing A] [Algebra S A] (D : A →ₗ[S] A)
    (m : ℕ) {x : A} (hx : x ∈ level (algebraMap S A h) m) :
    D x ∈ level (algebraMap S A h) m := by
  rw [level, Ideal.span_singleton_pow, ← map_pow] at hx ⊢
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  exact Ideal.mem_span_singleton.mpr ⟨D a,
    by rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]⟩

-- The uniqueness theorem in §5 is for S-linear endomorphisms of D.
-- Use the compatible maps on h-power quotients to put our map in its domain.
private theorem extend_linear (A : CommAlgCat.{0} P[n]) (D : A →ₗ[S] A) :
    ∃ g : completed A →ₗ[S] completed A,
      ∀ x : A, g (toCompletion A x) = toCompletion A (D x) := by
  let I : Ideal A := Ideal.span {parameter A}
  let K := AdicCompletion I A
  let J (m : ℕ) : Submodule A A := I ^ m • ⊤
  have stable (m : ℕ) : ∀ x ∈ J m, D x ∈ J m := by
    intro x hx
    have he : J m = level (algebraMap S A h) m := by
      change (I ^ m • ⊤ : Ideal A) = I ^ m
      rw [smul_eq_mul, Ideal.mul_top]
    rw [he] at hx ⊢
    exact preserves_pow D m hx
  let g (m : ℕ) : (A ⧸ J m) →ₗ[S] A ⧸ J m :=
    ((J m).restrictScalars S).mapQ ((J m).restrictScalars S) D (stable m)
  have compat {m r : ℕ} (hmr : m ≤ r) (x : A ⧸ J r) :
      AdicCompletion.transitionMap I A hmr (g r x) =
        g m (AdicCompletion.transitionMap I A hmr x) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (J r) x
    rfl
  let G (x : K) : K := ⟨fun m => g m (x.val m), fun hmr =>
    (compat hmr _).trans (congrArg _ (x.property hmr))⟩
  have smul (s : S) (x : completed A) (m : ℕ) :
      (show K from s • x).val m = s • (show K from x).val m := by
    have hs : algebraMap S (completed A) s = toCompletion A (algebraMap S A s) :=
      ((toCompletion A).commutes (algebraMap S P[n] s)).symm
    refine (congrArg (fun z : completed A => (show K from z).val m)
      ((Algebra.smul_def s x).trans (congrArg (· * x) hs))).trans ?_
    let y : K := x
    change Submodule.Quotient.mk (algebraMap S A s) * y.val m = s • y.val m
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (J m) (y.val m)
    rw [← hz]
    exact congrArg Submodule.Quotient.mk (Algebra.smul_def s z).symm
  refine ⟨{ toFun := G
            map_add' := fun x y => AdicCompletion.ext fun m =>
              map_add (g m) ((show K from x).val m) ((show K from y).val m)
            map_smul' := fun s x => AdicCompletion.ext fun m => ?_ }, fun _ => rfl⟩
  change g m ((show K from s • x).val m) = (show K from s • (show completed A from G x)).val m
  rw [smul, smul, map_smul]

end

/-- The coproduct derivative agrees with the §5 operator after h-completion.
The map to the completion need not be assumed injective. -/
theorem toCompletion_fractionPartial (i : Fin n) (x : B) :
    toCompletion B (fractionPartial U i x) =
      (cU).jacksonD U.toric i (toCompletion B x) := by
  obtain ⟨g, hg⟩ := extend_linear B (fractionPartial U i)
  have hc (b : P[n]) : g (algebraMap P[n] (completed B) b) =
      algebraMap P[n] (completed B) (jacksonPolynomial i b) := by
    rw [← (toCompletion B).commutes, hg, fractionPartial_coeff, AlgHom.commutes]
  have he : g = (cU).jacksonD U.toric i := by
    refine ((cU).exists_jacksonD U.toric i).unique ?_
      ((cU).exists_jacksonD U.toric i).exists.choose_spec
    intro m l a b hab
    have hd := preserves_pow g m.val (Ideal.Quotient.eq.mp hab)
    rw [map_sub, map_nsmul, hc] at hd
    exact Ideal.Quotient.eq.mpr hd
  rw [← he, hg]

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. On B the
rational order is tested in D, hence drops by at most one. -/
theorem fractionPartial_F (i : Fin n) (r : ℕ) {x : B}
    (hx : x ∈ U.fractional.F (r + 1)) : fractionPartial U i x ∈ U.fractional.F r := by
  let Y := OrderRing.localD U.toPresentation ⟨n, ⟨AlgEquiv.refl⟩⟩
  have hF (m : ℕ) : U.fractional.F m = (Y.F m).comap (toCompletion B).toRingHom := by
    cases m
    · exact Ideal.comap_top.symm
    · rfl
  rw [hF] at hx ⊢
  change toCompletion B (fractionPartial U i x) ∈ Y.F r
  rw [toCompletion_fractionPartial]
  exact (cU).jacksonD_F U.toric i r hx

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The
q-factorial weight at the higher level is divisible by the lower weight. -/
theorem fractionPartial_G (i : Fin n) (r : ℕ) {x : B}
    (hx : x ∈ U.fractional.G (r + 1)) : fractionPartial U i x ∈ U.fractional.G r := by
  cases r with
  | zero => exact Submodule.mem_top
  | succ r =>
    let k := r + 1
    have hx' : x ∈ algebraMap S B (d (k + 1)) • U.fractional.F (k + 1) := hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx'
    have hd : d (k + 1) = d k * qInt (k + 1) := by
      rw [d_eq_prod, Finset.prod_range_succ, ← d_eq_prod]
    change fractionPartial U i (algebraMap S B (d (k + 1)) • y) ∈
      algebraMap S B (d k) • U.fractional.F k
    rw [smul_eq_mul, ← Algebra.smul_def, map_smul, Algebra.smul_def, hd, map_mul, mul_assoc]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (U.fractional.F k).mul_mem_left _ (fractionPartial_F U i k hy), rfl⟩

/-- The reindexing used to calculate a residue of the continuous extension. -/
theorem fractionPartial_H (i : Fin n) (r : ℕ) {x : B}
    (hx : x ∈ U.fractional.H (3 * (r + 1))) : fractionPartial U i x ∈ U.fractional.H r :=
  U.fractional.G_le_H r (fractionPartial_G U i r (U.fractional.H_three_le_G (r + 1) hx))

section

private theorem envelope_extension (i : Fin n) :
    ∃ L : U.habiroEnvelope →+ U.habiroEnvelope,
      Residue.Extends U.fractional.HSystem (fun r => 3 * (r + 1))
        (fractionPartial U i).toAddMonoidHom L :=
  Residue.exists_extension _ _ _ (fun _ _ h => Nat.mul_le_mul_left 3 (Nat.succ_le_succ h))
    (fun r _ hx => fractionPartial_H U i r hx)

private theorem scalar_rep (c : Habiro) (r : ℕ) (s : S)
    (hs : (show habiroSystem.limit from c).val r = Ideal.Quotient.mk _ s) :
    (toHLimit U.fractional c).val r = Ideal.Quotient.mk _ (algebraMap S B s) :=
  Residue.map habiroSystem U.fractional.HSystem
    ((algebraMap P[n] B).comp (algebraMap S P[n]))
    (fun m => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H U.fractional m))) hs

private theorem envelope_linear (i : Fin n) (c : Habiro) (x : U.habiroEnvelope) :
    (envelope_extension U i).choose (c • x) = c • (envelope_extension U i).choose x := by
  let L : U.fractional.HSystem.limit →+ U.fractional.HSystem.limit :=
    (envelope_extension U i).choose
  have hL : Residue.Extends U.fractional.HSystem (fun r => 3 * (r + 1))
      (fractionPartial U i).toAddMonoidHom L := (envelope_extension U i).choose_spec
  rw [Algebra.smul_def, Algebra.smul_def]
  apply Subtype.ext
  funext r
  let m := 3 * (r + 1)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((show habiroSystem.limit from c).val m)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((show U.fractional.HSystem.limit from x).val m)
  let y : U.fractional.HSystem.limit := x
  have hsa : (toHLimit U.fractional c * y).val m = Ideal.Quotient.mk _ (s • a) := by
    rw [Algebra.smul_def, map_mul]
    exact congrArg₂ (· * ·) (scalar_rep U c m s hs.symm) ha.symm
  change (L (toHLimit U.fractional c * y)).val r =
    (toHLimit U.fractional c).val r * (L y).val r
  rw [hL _ _ _ hsa, hL _ y a ha.symm, scalar_rep U c r s
    (Residue.lower habiroSystem (show r ≤ m by unfold m; omega) hs.symm)]
  exact (congrArg (Ideal.Quotient.mk _) ((map_smul (fractionPartial U i) s a).trans
    (Algebra.smul_def _ _))).trans (map_mul _ _ _)

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The continuous
Habiro-linear Jackson operator on the h-factorial envelope itself. -/
def envelopePartial (i : Fin n) : U.habiroEnvelope →ₗ[Habiro] U.habiroEnvelope :=
  { (envelope_extension U i).choose with map_smul' := envelope_linear U i }

/-- Compute at any precision by a single finer fractional representative. -/
theorem envelopePartial_residue (i : Fin n) :
    Residue.Extends U.fractional.HSystem (fun r => 3 * (r + 1))
      (fractionPartial U i).toAddMonoidHom (envelopePartial U i).toAddMonoidHom :=
  (envelope_extension U i).choose_spec

/-- Compatibility with the map from B to the factorial completion. -/
theorem envelopePartial_of (i : Fin n) (x : B) :
    envelopePartial U i (U.toHabiroEnvelope x) = U.toHabiroEnvelope (fractionPartial U i x) :=
  (envelopePartial_residue U i).of x

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The full
twisted product rule on the completed ring. -/
theorem envelopePartial_mul (i : Fin n) (x y : U.habiroEnvelope) :
    envelopePartial U i (x * y) = envelopePartial U i x * y +
      (x + U.toHabiroEnvelope (algebraMap P[n] B (MvPolynomial.C h * MvPolynomial.X i)) *
        envelopePartial U i x) * envelopePartial U i y :=
  (envelopePartial_residue U i).mul (fun r => by omega) _ (fractionPartial_mul U i) x y

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. All coordinate
Jackson derivatives commute on the h-factorial completion. -/
theorem envelopePartial_commute (i j : Fin n) :
    Function.Commute (envelopePartial U i) (envelopePartial U j) :=
  (envelopePartial_residue U i).commute (envelopePartial_residue U j)
    (fractionPartial_commute U i j)

end Masullo.ADII.Scholze.RelativeNerve
