module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients.Complete
public import Masullo.PartI.Chapter3.Periods.PeriodRing.Quotients.Taylor

/-! Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`, lines 7898–7919).
The coefficient maps for the first equivalence. We use the period ring and
Taylor homomorphism of ADII v1, Theorem 9.2.1, p. 24 and §10.1, pp. 32–33.
All targets use the same Witt ring, with scalar structures specified locally
by the actual maps from the three source rings. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open Hab

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "Hpow(" R "," m ")" => Ideal.span {algebraMap S R (h ^ m)}

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]
  [Fact ¬IsUnit ((p : ℕ) : valuationRing C)]
  [IsAdicComplete (Ideal.span {((p : ℕ) : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p)

local notation "Ainf" => WittVector p (PreTilt (valuationRing C) p)
local notation "J(" e "," k "," m ")" => periodIdeal p C ε e k m

/-! ### Values of the coefficient maps -/

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The Habiro coefficient
homomorphism factors through the Taylor homomorphism to `Ŝ`. -/
@[expose] def habiroPeriod (hε : IsRootSystem p C ε) : Habiro →+* Ainf :=
  (periodBase p C ε hε).comp taylor

/-- The two homomorphisms have the same restriction to polynomials. -/
theorem habiroPeriod_algebraMap (hε : IsRootSystem p C ε) (s : S) :
    habiroPeriod p C ε hε (algebraMap S Habiro s) =
      periodBase p C ε hε (algebraMap S Sh s) := by
  rw [habiroPeriod, RingHom.comp_apply, taylor_algebraMap]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The Habiro map sends `q` to `[ε]`. -/
theorem habiroPeriod_q (hε : IsRootSystem p C ε) :
    habiroPeriod p C ε hε (algebraMap S Habiro Polynomial.X) = WittVector.teichmuller p ε :=
  (habiroPeriod_algebraMap p C ε hε _).trans (periodBase_spec p C ε hε).1

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The image of `h` from the completion. -/
theorem periodBase_h (hε : IsRootSystem p C ε) :
    periodBase p C ε hε (algebraMap S Sh h) = mu p C ε := by
  have hh : algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 :=
    (map_sub (algebraMap S Sh) Polynomial.X 1).trans (by rw [map_one])
  rw [hh, map_sub, map_one, (periodBase_spec p C ε hε).1, mu]

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The Habiro map sends `h` to `μ`. -/
theorem habiroPeriod_h (hε : IsRootSystem p C ε) :
    habiroPeriod p C ε hε (algebraMap S Habiro h) = mu p C ε :=
  (habiroPeriod_algebraMap p C ε hε _).trans (periodBase_h p C ε hε)

/-- Evaluation of the defining product of `a_r` at the Teichmüller lift. -/
theorem habiroPeriod_a (hε : IsRootSystem p C ε) (r : ℕ) :
    habiroPeriod p C ε hε (algebraMap S Habiro (a r)) =
      ∏ j ∈ Finset.range r, (1 - WittVector.teichmuller p ε ^ (j + 1)) := by
  simp only [a, map_prod, map_sub, map_one, map_pow, habiroPeriod_q]

/-- The same image, retaining the sign and the asymmetric q-factorial. -/
theorem habiroPeriod_a_eq (hε : IsRootSystem p C ε) (r : ℕ) :
    habiroPeriod p C ε hε (algebraMap S Habiro (a r)) =
      (-mu p C ε) ^ r * TauCeti.qFactorial (WittVector.teichmuller p ε) r := by
  simp only [a_eq, d_eq_prod, qInt_eq_sum, TauCeti.QCrys.qFactorial_eq_prod_range_qInteger,
    TauCeti.QCrys.qInteger_eq_sum, map_mul, map_pow, map_neg, map_prod, map_sum,
    habiroPeriod_h, habiroPeriod_q]

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The Habiro generators go into `(μ^r)`. -/
theorem habiroPeriod_a_mem (hε : IsRootSystem p C ε) (r : ℕ) :
    habiroPeriod p C ε hε (algebraMap S Habiro (a r)) ∈ Ideal.span {mu p C ε ^ r} := by
  rw [habiroPeriod_a_eq, neg_pow, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- The map on all compatible Habiro residues is continuous for the
cyclotomic source and the μ-adic target. The kernel of the `r`-th projection
already maps into `(μ^r)`. -/
theorem habiroPeriod_ker_proj (hε : IsRootSystem p C ε) (r : ℕ) :
    Ideal.map (habiroPeriod p C ε hε) (RingHom.ker (proj r)) ≤ Ideal.span {mu p C ε ^ r} := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have ht : x ∈ Hpow(Habiro,r) := by
    rw [← taylorLevel_ker, RingHom.mem_ker, taylorLevel, RingHom.comp_apply,
      RingHom.mem_ker.mp hx, map_zero]
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp ht
  rw [Ideal.mem_comap, map_mul, map_pow, map_pow, habiroPeriod_h, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. Divisibility holds before reduction modulo `p`. -/
theorem mu_mem_span_xi (hε : IsRootSystem p C ε) :
    mu p C ε ∈ Ideal.span {xi p C ε hε} :=
  Ideal.mem_span_singleton.mpr ⟨_, (xi_spec p C ε hε).symm⟩

/-- The image of the Taylor generator to power `m` lies in every `(p^k, ξ^m)`. -/
theorem mu_pow_mem_periodIdeal (hε : IsRootSystem p C ε) (k m : ℕ) :
    mu p C ε ^ m ∈ J(hε,k,m) :=
  Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd
    (Ideal.mem_span_singleton.mp (mu_mem_span_xi p C ε hε)) m)
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-! ### Descent to the finite coefficients -/

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The kernel containment on `ℋ`,
using exactly the generator of the derived Taylor quotient tower. -/
theorem habiroPeriod_le_ker (hε : IsRootSystem p C ε) (k m : ℕ) :
    Hpow(Habiro,m) ≤ RingHom.ker ((Ideal.Quotient.mk J(hε,k,m)).comp
      ((periodBase p C ε hε).comp taylor)) := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, ← habiroPeriod, map_pow, map_pow, habiroPeriod_h]
  exact mu_pow_mem_periodIdeal p C ε hε k m

/-- The kernel of the existing finite Taylor map is killed by coefficient
change at the same `m`, independently of the `p`-precision. -/
theorem taylorLevel_ker_le_period_ker (hε : IsRootSystem p C ε) (k m : ℕ) :
    RingHom.ker (taylorLevel m) ≤ RingHom.ker ((Ideal.Quotient.mk J(hε,k,m)).comp
      ((periodBase p C ε hε).comp taylor)) := by
  rw [taylorLevel_ker]
  exact habiroPeriod_le_ker p C ε hε k m

/-- The same kernel containment on the completed polynomial ring. -/
theorem periodBase_le_ker (hε : IsRootSystem p C ε) (k m : ℕ) :
    Hpow(Sh,m) ≤ RingHom.ker ((Ideal.Quotient.mk J(hε,k,m)).comp (periodBase p C ε hε)) := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, map_pow, map_pow, periodBase_h]
  exact mu_pow_mem_periodIdeal p C ε hε k m

/-- The corresponding containment on polynomials. -/
theorem periodPolynomial_le_ker (hε : IsRootSystem p C ε) (k m : ℕ) :
    Ih ^ m ≤ RingHom.ker ((Ideal.Quotient.mk J(hε,k,m)).comp
      ((periodBase p C ε hε).comp (algebraMap S Sh))) := by
  rw [taylorLevel_ideal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_pow, map_pow,
    periodBase_h]
  exact mu_pow_mem_periodIdeal p C ε hε k m

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The induced `ℋ`-algebra map.
The scalar action on the Witt ring is given by `periodBase ∘ Hab.taylor`. -/
def habiroPeriodQuotient (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
    (Habiro ⧸ Hpow(Habiro,m)) →ₐ[Habiro] (Ainf ⧸ J(hε,k,m)) :=
  letI : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
  Ideal.Quotient.liftₐ _ (Algebra.ofId Habiro _) (fun _ hx => habiroPeriod_le_ker p C ε hε k m hx)

/-- The induced `Ŝ`-algebra map for the same period quotient. -/
def periodBaseQuotient (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
    (Sh ⧸ Hpow(Sh,m)) →ₐ[Sh] (Ainf ⧸ J(hε,k,m)) :=
  letI : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
  Ideal.Quotient.liftₐ _ (Algebra.ofId Sh _) (fun _ hx => periodBase_le_ker p C ε hε k m hx)

/-- The induced `S`-algebra map on truncated polynomials. -/
def periodPolynomialQuotient (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (S ⧸ Ih ^ m) →ₐ[S] (Ainf ⧸ J(hε,k,m)) :=
  letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
  Ideal.Quotient.liftₐ _ (Algebra.ofId S _) (fun _ hx => periodPolynomial_le_ker p C ε hε k m hx)

/-- On representatives the quotient map is exactly the composite of the
existing Taylor and period homomorphisms followed by reduction. -/
theorem habiroPeriodQuotient_comp_mk (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
    (habiroPeriodQuotient p C ε hε k m).toRingHom.comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk J(hε,k,m)).comp ((periodBase p C ε hε).comp taylor) := by
  apply RingHom.ext
  intro x
  rfl

/-- The map from the completed quotient descends from `periodBase`. -/
theorem periodBaseQuotient_comp_mk (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
    (periodBaseQuotient p C ε hε k m).toRingHom.comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk J(hε,k,m)).comp (periodBase p C ε hε) := by
  apply RingHom.ext
  intro x
  rfl

/-- The polynomial quotient map is evaluation by the same `periodBase`. -/
theorem periodPolynomialQuotient_comp_mk (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (periodPolynomialQuotient p C ε hε k m).toRingHom.comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk J(hε,k,m)).comp
        ((periodBase p C ε hε).comp (algebraMap S Sh)) := by
  apply RingHom.ext
  intro x
  rfl

/-! ### Agreement and naturality -/

/-- The two coefficient changes are intertwined by reduction of the existing
Taylor map. This equality compares underlying ring homomorphisms since the
algebras have different base rings. -/
theorem habiroPeriodQuotient_eq_comp_taylor (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
    letI : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
    (habiroPeriodQuotient p C ε hε k m).toRingHom =
      (periodBaseQuotient p C ε hε k m).toRingHom.comp
        (taylorQuotient m).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, taylorQuotient_mk]
  rfl

/-- Changing coefficients on reduced series is the same as evaluating
their truncated polynomial. -/
theorem periodBaseQuotient_eq_comp_polynomial (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (periodBaseQuotient p C ε hε k m).toRingHom =
      (periodPolynomialQuotient p C ε hε k m).toRingHom.comp
        (completionTaylorEquiv m).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (completionTaylorEquiv m x)
  have hx : algebraMap S (Sh ⧸ Hpow(Sh,m)) s = x :=
    (completionTaylorEquiv m).injective (((completionTaylorEquiv m).commutes s).trans hs)
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, ← hs, ← hx]
  rfl

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The induced map on `ℋ/(h^m)`
is precisely the polynomial map transported along the Taylor equivalence. -/
theorem habiroPeriodQuotient_eq_comp_polynomial (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (habiroPeriodQuotient p C ε hε k m).toRingHom =
      (periodPolynomialQuotient p C ε hε k m).toRingHom.comp
        (habiroTaylorEquiv m).toRingEquiv.toRingHom := by
  rw [habiroPeriodQuotient_eq_comp_taylor, periodBaseQuotient_eq_comp_polynomial]
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, completionTaylorEquiv_taylorQuotient]

/-- The finite coefficient homomorphism out of `ℋ` reads only the existing
`m`-th Taylor level. -/
theorem periodPolynomialQuotient_comp_taylorLevel (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (periodPolynomialQuotient p C ε hε k m).toRingHom.comp (taylorLevel m) =
      (Ideal.Quotient.mk J(hε,k,m)).comp ((periodBase p C ε hε).comp taylor) := by
  rw [← habiroPeriodQuotient_comp_mk, habiroPeriodQuotient_eq_comp_polynomial]
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, habiroTaylorEquiv_mk]

/-- The finite coefficient homomorphism out of `Ŝ` reads only its reduction
at precision `m`. -/
theorem periodPolynomialQuotient_comp_eval (hε : IsRootSystem p C ε) (k m : ℕ) :
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (periodPolynomialQuotient p C ε hε k m).toRingHom.comp (AdicCompletion.evalₐ Ih m).toRingHom =
      (Ideal.Quotient.mk J(hε,k,m)).comp (periodBase p C ε hε) := by
  rw [← periodBaseQuotient_comp_mk, periodBaseQuotient_eq_comp_polynomial]
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, completionTaylorEquiv_mk, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

/-- Habiro coefficient change commutes with both quotient transitions. -/
theorem habiroPeriodQuotient_natural (hε : IsRootSystem p C ε) {k k' m m' : ℕ}
    (hk : k ≤ k') (hm : m ≤ m') :
    letI : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
    (Ideal.Quotient.factorₐ Habiro (periodIdeal_anti p C ε hε hk hm)).comp
        (habiroPeriodQuotient p C ε hε k' m') =
      (habiroPeriodQuotient p C ε hε k m).comp
        (Ideal.Quotient.factorₐ Habiro (hIdeal_anti Habiro hm)) := by
  let : Algebra Habiro Ainf := ((periodBase p C ε hε).comp taylor).toAlgebra
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Completed coefficient change commutes with both quotient transitions. -/
theorem periodBaseQuotient_natural (hε : IsRootSystem p C ε) {k k' m m' : ℕ}
    (hk : k ≤ k') (hm : m ≤ m') :
    letI : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
    (Ideal.Quotient.factorₐ Sh (periodIdeal_anti p C ε hε hk hm)).comp
        (periodBaseQuotient p C ε hε k' m') =
      (periodBaseQuotient p C ε hε k m).comp
        (Ideal.Quotient.factorₐ Sh (hIdeal_anti Sh hm)) := by
  let : Algebra Sh Ainf := (periodBase p C ε hε).toAlgebra
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Polynomial coefficient change commutes with both quotient transitions. -/
theorem periodPolynomialQuotient_natural (hε : IsRootSystem p C ε) {k k' m m' : ℕ}
    (hk : k ≤ k') (hm : m ≤ m') :
    letI : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
    (Ideal.Quotient.factorₐ S (periodIdeal_anti p C ε hε hk hm)).comp
        (periodPolynomialQuotient p C ε hε k' m') =
      (periodPolynomialQuotient p C ε hε k m).comp
        (Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right (I := Ih) hm)) := by
  let : Algebra S Ainf := ((periodBase p C ε hε).comp (algebraMap S Sh)).toAlgebra
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-! ### Uniqueness from the image of q -/

/-- At any finite precision the image of `q` determines the entire
homomorphism from the Habiro ring. -/
theorem habiroPeriod_mod_unique (hε : IsRootSystem p C ε) (k m : ℕ)
    (f : Habiro →+* Ainf ⧸ J(hε,k,m))
    (hf : f (algebraMap S Habiro Polynomial.X) =
      Ideal.Quotient.mk _ (WittVector.teichmuller p ε)) :
    f = (Ideal.Quotient.mk J(hε,k,m)).comp ((periodBase p C ε hε).comp taylor) := by
  let g := (Ideal.Quotient.mk J(hε,k,m)).comp (habiroPeriod p C ε hε)
  have hq : f (algebraMap S Habiro Polynomial.X) = g (algebraMap S Habiro Polynomial.X) := by
    rw [hf, RingHom.comp_apply, habiroPeriod_q]
  have he : f.comp (algebraMap S Habiro) = g.comp (algebraMap S Habiro) :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) hq
  have hs (s : S) : f (algebraMap S Habiro s) = g (algebraMap S Habiro s) :=
    RingHom.congr_fun he s
  have hg : g (algebraMap S Habiro (h ^ m)) = 0 :=
    RingHom.mem_ker.mp (habiroPeriod_le_ker p C ε hε k m (Ideal.mem_span_singleton_self _))
  refine RingHom.ext fun x => show f x = g x from ?_
  obtain ⟨s, hsx⟩ := Ideal.Quotient.mk_surjective (taylorLevel m x)
  have hd : x - algebraMap S Habiro s ∈ Hpow(Habiro,m) := by
    rw [← taylorLevel_ker, RingHom.mem_ker, map_sub, taylorLevel_algebraMap]
    exact sub_eq_zero.mpr hsx.symm
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hd
  rw [sub_eq_iff_eq_add.mp hy, map_add, map_add, map_mul, map_mul, hs, hs, hg,
    zero_mul, zero_mul]

/-- The full coefficient map is also unique. No separate continuity
hypothesis on a homomorphism sending `q` to `[ε]` is needed. -/
theorem habiroPeriod_unique (hε : IsRootSystem p C ε) (f : Habiro →+* Ainf)
    (hf : f (algebraMap S Habiro Polynomial.X) = WittVector.teichmuller p ε) :
    f = (periodBase p C ε hε).comp taylor := by
  apply RingHom.ext
  intro x
  have hu := existsUnique_period_lift p C ε hε
    (fun k m => Ideal.Quotient.mk _ (f x)) (fun _ _ => rfl)
  apply hu.unique (fun _ _ => rfl)
  intro k m
  exact (RingHom.congr_fun (habiroPeriod_mod_unique p C ε hε k m
    ((Ideal.Quotient.mk _).comp f) (congrArg (Ideal.Quotient.mk _) hf)) x).symm

end Masullo.ADII.Scholze
