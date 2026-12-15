module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Coefficients

/-!
ADII v1, Lemma 10.4.1, pp. 35–36 (TeX `lem:hab-prec`, lines 2798–2818).
Complete, Lemma I.3.1.2.1, pp. 74–75 (`1:lem:hab-prec`, lines 5500–5523).
The ordinary factorial completion maps to either enlargement. We compare the
quotients by h using the double quotients at all factorial levels.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNerve

open CategoryTheory ToricPresentation

section Limits

variable {A B : Type} [CommRing A] [CommRing B]
    (F : Masullo.System A) (G : Masullo.System B)
    (i : A →+* B) (a : A) (b : B)

private theorem completion_dvd (hc : F.ColonShrinks a) (x : F.limit) :
    F.of a ∣ x ↔ ∀ n, (F.addIdealMap (Ideal.span {a}) x).val n = 0 := by
  rw [← Ideal.mem_span_singleton, ← F.ker_addIdealMap_span a hc, RingHom.mem_ker]
  exact ⟨fun h n => congrArg (fun z : (F.addIdeal (Ideal.span {a})).limit => z.val n) h,
    fun h => Subtype.ext (funext h)⟩

private theorem completion_kernel (hi : ∀ n, F.level (id n) ≤ (G.level n).comap i)
    (hc : F.ColonShrinks a) (hd : G.ColonShrinks b)
    (hinj : ∀ n x, i x ∈ G.level n ⊔ Ideal.span {b} → x ∈ F.level n ⊔ Ideal.span {a})
    (x : F.limit) (hx : G.of b ∣ F.map G i id monotone_id hi x) : F.of a ∣ x := by
  apply (completion_dvd F a hc x).mpr
  intro n
  have h := (completion_dvd G b hd _).mp hx n
  rw [G.addIdealMap_apply] at h
  rw [F.addIdealMap_apply]
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.Quotient.factor _ (Ideal.quotientMap _ i (hi n) (x.val n)) = 0 at h
  rw [← hu] at h
  change Ideal.Quotient.mk (G.level n ⊔ Ideal.span {b}) (i u) = 0 at h
  rw [← hu, Ideal.Quotient.factor_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hinj n u (Ideal.Quotient.eq_zero_iff_mem.mp h))

private theorem completion_lift (hi : ∀ n, F.level (id n) ≤ (G.level n).comap i)
    (heq : i a = b) (hd : G.ColonShrinks b)
    (hinj : ∀ n x, i x ∈ G.level n ⊔ Ideal.span {b} → x ∈ F.level n ⊔ Ideal.span {a})
    (hs : ∀ y, ∃ x, b ∣ y - i x) (y : G.limit) :
    ∃ x : F.limit, G.of b ∣ y - F.map G i id monotone_id hi x := by
  let K := F.addIdeal (Ideal.span {a})
  let L := G.addIdeal (Ideal.span {b})
  let z := G.addIdealMap (Ideal.span {b}) y
  have lift (n : ℕ) : ∃ u, Ideal.Quotient.mk (L.level n) (i u) = z.val n := by
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (z.val n)
    obtain ⟨u, hu⟩ := hs v
    exact ⟨u, (Ideal.Quotient.eq.mpr (Ideal.mem_sup_right
      (Ideal.mem_span_singleton.mpr hu))).symm.trans hv⟩
  choose u hu using lift
  have hmem : (fun n => Ideal.Quotient.mk (K.level n) (u n)) ∈ K.limit := by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [Masullo.System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    apply hinj
    rw [map_sub]
    have he := L.compat z (Nat.le_succ n)
    rw [← hu, ← hu, Ideal.Quotient.factor_mk] at he
    exact Ideal.Quotient.eq.mp he
  obtain ⟨x, hx⟩ := F.addIdealMap_surjective (Ideal.span {a}) ⟨_, hmem⟩
  refine ⟨x, (completion_dvd G b hd _).mpr fun n => ?_⟩
  rw [map_sub]
  change z.val n - (G.addIdealMap _ _).val n = 0
  rw [sub_eq_zero, ← hu, G.addIdealMap_apply]
  have hx' : (F.addIdealMap (Ideal.span {a}) x).val n =
      Ideal.Quotient.mk (K.level n) (u n) := congrArg (fun w : K.limit => w.val n) hx
  rw [F.addIdealMap_apply] at hx'
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hv, Ideal.Quotient.factor_mk] at hx'
  change _ = Ideal.Quotient.factor _ (Ideal.quotientMap _ i (hi n) (x.val n))
  rw [← hv]
  change _ = Ideal.Quotient.mk (L.level n) (i v)
  apply Eq.symm
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact (show K.level n ≤ (L.level n).comap i from by
    apply sup_le
    · exact (hi n).trans (Ideal.comap_mono le_sup_left)
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_of_eq heq.symm))) (Ideal.Quotient.eq.mp hx')

end Limits

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    (U : ToricPresentation e R) (ν : Enlargement)

section Filtration

private theorem scalar (s : S) :
    U.toEnlarged ν (U.scalar s) = algebraMap S (U.enlarged ν) s := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply S P[e] (Localization (commonDenominators e))]
  exact U.toCommon.commutes _

private theorem quotient (s : ℕ) :
    (∀ y : U.enlarged ν, ∃ x, algebraMap S (U.enlarged ν) (h ^ s) ∣ y - U.toEnlarged ν x) ∧
    (∀ x, algebraMap S (U.enlarged ν) (h ^ s) ∣ U.toEnlarged ν x → U.scalar (h ^ s) ∣ x) := by
  have he : (Ideal.span {U.scalar (h ^ s)}).map (U.toEnlarged ν) =
      Ideal.span {algebraMap S (U.enlarged ν) (h ^ s)} := by
    rw [Ideal.map_span, Set.image_singleton, scalar]
  obtain ⟨hi, hs⟩ := enlarged_quotient_h_bijective U ν s
  constructor
  · intro y
    obtain ⟨z, hz⟩ := hs (Ideal.Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.quotientMap_mk] at hz
    exact ⟨x, Ideal.mem_span_singleton.mp (he ▸ Ideal.Quotient.eq.mp hz.symm)⟩
  · intro x hx
    have hz : Ideal.quotientMap ((Ideal.span {U.scalar (h ^ s)}).map (U.toEnlarged ν))
        (U.toEnlarged ν) Ideal.le_comap_map (Ideal.Quotient.mk _ x) = 0 := by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, he]
      exact Ideal.mem_span_singleton.mpr hx
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (hi (hz.trans (map_zero _).symm)))

private theorem order (n : ℕ) (x : U.toAmbient.Bf U.J) :
    U.toEnlarged ν x ∈ U.Fν ν (n+1) ↔ x ∈ U.fractional.F (n+1) := by
  let r : ℕ+ := ⟨n+1, Nat.succ_pos n⟩
  change U.taylorExpansion r (U.toCommon x) = 0 ↔ U.fractional.tau r x = 0
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (commonDenominators e) (U.toCommon x)
  have hx : x * algebraMap P[e] (U.toAmbient.Bf U.J) d.val =
      algebraMap P[e] (U.toAmbient.Bf U.J) p := by
    apply U.toCommon_injective
    rw [map_mul, AlgHom.commutes, AlgHom.commutes]
    exact hd
  have ht (a : P[e]) :
      U.taylorExpansion r (algebraMap P[e] _ a) = U.toPresentation.toT r a :=
    IsLocalization.lift_eq _ _
  have he : U.taylorExpansion r (U.toCommon x) = U.fractional.tau r x := by
    apply (U.isUnit_toT r d).mul_right_cancel
    conv_lhs => rw [← ht, ← map_mul, hd, ht]
    rw [← U.fractional.tau_coeff r d, ← map_mul, hx, U.fractional.tau_coeff]
  rw [he]

private theorem parameter_power (n : ℕ) :
    algebraMap S (U.enlarged ν) (h ^ (n+1)) ∈ U.Fν ν (n+1) := by
  rw [← scalar, order, ToricPresentation.scalar, map_pow, map_pow]
  exact h_pow_mem_F U.fractional _

private theorem level (n : ℕ) :
    U.fractional.G n ≤ (U.Gν ν n).comap (U.toEnlarged ν) := by
  cases n with
  | zero =>
    have h1 := U.a_mem_Gν ν 0
    rw [a, Finset.range_zero, Finset.prod_empty, map_one] at h1
    intro x _
    rw [Ideal.mem_comap]
    simpa only [mul_one] using (U.Gν ν 0).mul_mem_left (U.toEnlarged ν x) h1
  | succ n =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ U.fractional.F (n+1), U.scalar (d (n+1)) * y = x :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [Ideal.mem_comap, map_mul, scalar]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((order U ν n y).mpr hy)

-- Lift the order part at precision n+1 before multiplying by the factorial.
private theorem lift_level (n : ℕ) (y : U.enlarged ν) (hy : y ∈ U.Gν ν (n+1)) :
    ∃ x ∈ U.fractional.G (n+1), algebraMap S (U.enlarged ν) h ∣ y - U.toEnlarged ν x := by
  obtain ⟨v, hv, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨u, hu⟩ := (quotient U ν (n+1)).1 v
  have hmem := (U.Fν ν (n+1)).mem_of_dvd hu (parameter_power U ν n)
  have hf := (order U ν n u).mp (by simpa only [sub_sub_cancel] using sub_mem hv hmem)
  refine ⟨U.scalar (d (n+1)) * u,
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨u, hf, rfl⟩, ?_⟩
  rw [map_mul, scalar, ← mul_sub]
  exact dvd_mul_of_dvd_right ((map_dvd _ (dvd_pow_self h (Nat.succ_ne_zero n))).trans hu) _

private theorem reflect_level (n : ℕ) (x : U.toAmbient.Bf U.J)
    (hx : U.toEnlarged ν x ∈ U.Gν ν n ⊔ Ideal.span {algebraMap S (U.enlarged ν) h}) :
    x ∈ U.fractional.G n ⊔ Ideal.span {U.scalar h} := by
  cases n with
  | zero => exact Ideal.mem_sup_left (show x ∈ U.fractional.G 0 from Submodule.mem_top)
  | succ n =>
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu, hd⟩ := lift_level U ν n y hy
    have hq := (quotient U ν 1).2
    rw [pow_one] at hq
    have hd' : U.scalar h ∣ x - u := hq _ (by
      rw [map_sub, ← he, add_sub_right_comm]
      exact dvd_add hd (Ideal.mem_span_singleton.mp hz))
    exact Submodule.mem_sup.mpr ⟨u, hu, x-u, Ideal.mem_span_singleton.mpr hd', add_sub_cancel _ _⟩

end Filtration

section Completion

private def inclusionG : U.fractional.GSystem.limit →+* (U.GνSystem ν).limit :=
  U.fractional.GSystem.map (U.GνSystem ν) (U.toEnlarged ν) id monotone_id (level U ν)

private def inclusion : U.habiroEnvelope →+* U.enlargedEnvelope ν :=
  (inclusionG U ν).comp U.fractional.GHEquiv.symm.toRingHom

private theorem inclusion_val (x : U.fractional.HSystem.limit) (n : ℕ)
    (u : U.toAmbient.Bf U.J) (hu : Ideal.Quotient.mk _ u = x.val (3*n)) :
    (show (U.GνSystem ν).limit from inclusion U ν x).val n =
      Ideal.Quotient.mk _ (U.toEnlarged ν u) := by
  change Ideal.quotientMap _ _ (level U ν n)
    (Ideal.quotientMap _ (RingHom.id _) (U.fractional.H_three_le_G n) (x.val (3*n))) = _
  rw [← hu]
  rfl

private theorem inclusion_scalars (x : Habiro) :
    inclusion U ν (algebraMap Habiro U.habiroEnvelope x) =
      algebraMap Habiro (U.enlargedEnvelope ν) x := by
  apply Subtype.ext
  funext n
  let z : habiroSystem.limit := x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (z.val (3*n))
  have he : Ideal.Quotient.mk _ (U.scalar s) =
      (show U.fractional.HSystem.limit from algebraMap Habiro U.habiroEnvelope x).val (3*n) := by
    exact (congrArg (Ideal.quotientMap _ _ (show habiroSystem.level (3*n) ≤
      (U.fractional.H (3*n)).comap
        ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])) from
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (a_mem_H U.fractional _)))) hs)
  refine (inclusion_val U ν _ n _ he).trans ?_
  rw [scalar]
  have hx := habiroSystem.compat z (show n ≤ 3*n by omega)
  rw [← hs, Ideal.Quotient.factor_mk] at hx
  exact congrArg (Ideal.quotientMap _ _ (show habiroSystem.level n ≤
    (U.Gν ν n).comap (algebraMap S (U.enlarged ν)) from
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Gν ν n)))) hx

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. The actual inclusion of
fractional algebras extends to a map of their factorial completions. -/
def includeEnvelope : U.habiroEnvelope ⟶ U.enlargedEnvelope ν :=
  CommAlgCat.ofHom (R := Habiro) (X := (U.habiroEnvelope : Type))
    (Y := (U.enlargedEnvelope ν : Type))
    (show U.habiroEnvelope →ₐ[Habiro] U.enlargedEnvelope ν from
      { inclusion U ν with commutes' := inclusion_scalars U ν })

/-- On the image of a fraction the completed map is induced by
`toEnlarged` at every factorial level. -/
theorem includeEnvelope_of (x : U.toAmbient.Bf U.J) :
    includeEnvelope U ν (U.toHabiroEnvelope x) = (U.GνSystem ν).of (U.toEnlarged ν x) := by
  apply Subtype.ext
  funext n
  exact inclusion_val U ν (U.fractional.HSystem.of x) n x rfl

private theorem enlarged_colon :
    (U.GνSystem ν).ColonShrinks (algebraMap S (U.enlarged ν) h) := by
  refine fun n => ⟨n+1, Nat.le_succ n, fun x hx => ?_⟩
  apply Gν_colon U ν n 1
  rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_one, mul_comm]
  exact hx

private theorem smul_enlarged (x : U.enlargedEnvelope ν) :
    H • x = (U.GνSystem ν).of (algebraMap S (U.enlarged ν) h) *
      (show (U.GνSystem ν).limit from x) := by
  rw [Algebra.smul_def]
  exact congrArg (· * (show (U.GνSystem ν).limit from x))
    (habiroSystem.map_of (U.GνSystem ν) (algebraMap S (U.enlarged ν)) id monotone_id
      (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (U.a_mem_Gν ν r))) h)

private theorem smul_ordinary (x : U.fractional.GSystem.limit) :
    H • (show U.habiroEnvelope from U.fractional.GHEquiv x) =
      U.fractional.GHEquiv (U.fractional.GSystem.of (U.scalar h) * x) := by
  rw [Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap, map_mul]
  exact congrArg (· * U.fractional.GHEquiv x)
    (U.fractional.GSystem.map_of U.fractional.HSystem (RingHom.id _) id monotone_id
      U.fractional.G_le_H (U.scalar h)).symm

private theorem include_apply (x : U.fractional.GSystem.limit) :
    includeEnvelope U ν (U.fractional.GHEquiv x) = inclusionG U ν x :=
  congrArg (inclusionG U ν) (U.fractional.GHEquiv.symm_apply_apply x)

end Completion

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. Both completions are h-regular
and inclusion induces a bijection on the special fibres. -/
theorem includeEnvelope_reduction :
    Reduction H (Taylor.underlying.map (includeEnvelope U ν)) := by
  have hc : U.fractional.GSystem.ColonShrinks (U.scalar h) := by
    have hcol := U.fractional.G_colonShrinks 1
    rw [PNat.val_ofNat, pow_one] at hcol
    exact hcol
  have hd := enlarged_colon U ν
  refine ⟨(Taylor.reduction U).left, ?_, ?_, ?_⟩
  · intro x y hxy
    exact (U.GνSystem ν).regular_of_colonShrinks _ hd
      ((smul_enlarged U ν x).symm.trans (hxy.trans (smul_enlarged U ν y)))
  · intro y
    have hs := (quotient U ν 1).1
    rw [pow_one] at hs
    obtain ⟨x, z, hz⟩ := completion_lift U.fractional.GSystem (U.GνSystem ν) (U.toEnlarged ν)
      (U.scalar h) _ (level U ν) (scalar U ν h) hd (reflect_level U ν) hs y
    refine ⟨U.fractional.GHEquiv x, z, ?_⟩
    change (show U.enlargedEnvelope ν from y) - includeEnvelope U ν (U.fractional.GHEquiv x) =
      H • (show U.enlargedEnvelope ν from z)
    rw [include_apply, smul_enlarged]
    exact hz
  · intro x y he
    obtain ⟨u, hu⟩ := U.fractional.GHEquiv.surjective x
    have hx : (U.GνSystem ν).of (algebraMap S (U.enlarged ν) h) ∣ inclusionG U ν u :=
      ⟨y, (include_apply U ν u).symm.trans ((congrArg (includeEnvelope U ν) hu).trans
        (he.trans (smul_enlarged U ν y)))⟩
    obtain ⟨v, hv⟩ := completion_kernel U.fractional.GSystem (U.GνSystem ν) (U.toEnlarged ν)
      (U.scalar h) _ (level U ν) hc hd (reflect_level U ν) u hx
    exact ⟨U.fractional.GHEquiv v, hu.symm.trans
      ((congrArg U.fractional.GHEquiv hv).trans (smul_ordinary U v).symm)⟩

section Naturality

variable {U} {V : ToricPresentation k R'} (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)

private theorem coefficient_map (p : P[e]) :
    fractionalMap g (algebraMap P[e] (U.toAmbient.Bf U.J) p) =
      algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom p) := by
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J l).commutes p, fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J l).commutes (g.toRingHom p)]
  exact congrArg (V.toAmbient.includeFraction V.J l)
    (Subtype.ext (IsLocalization.map_eq (M := U.denoms l) (T := V.denoms l)
      (g.maps_denoms l) p))

-- Multiplication by the image of the denominator can be cancelled even
-- when the presenting map identifies variables.
private theorem fraction_square (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J)
    (x : U.toAmbient.Bf U.J) :
    enlargedMap g hg ν (U.toEnlarged ν x) = V.toEnlarged ν (fractionalMap g x) := by
  apply Subtype.ext
  change ToricPresentation.commonMap g (U.toCommon x) = V.toCommon (fractionalMap g x)
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (commonDenominators e) (U.toCommon x)
  have hx : x * algebraMap P[e] (U.toAmbient.Bf U.J) d.val =
      algebraMap P[e] (U.toAmbient.Bf U.J) p := by
    apply U.toCommon_injective
    rw [map_mul, AlgHom.commutes, AlgHom.commutes]
    exact hd
  have hmap (z : P[e]) : ToricPresentation.commonMap g (algebraMap P[e] _ z) =
      algebraMap P[k] _ (g.toRingHom z) :=
    IsLocalization.map_eq (commonDenominators_le_comap g) _
  apply ((IsLocalization.map_units (Localization (commonDenominators e)) d).map
    (ToricPresentation.commonMap g)).mul_right_cancel
  rw [← map_mul, hd, hmap, hmap, ← V.toCommon.commutes (g.toRingHom d.val), ← map_mul,
    ← coefficient_map g d.val, ← map_mul, hx, coefficient_map, AlgHom.commutes]

/-- Paper: Complete §I.3.1.2. Inclusion is natural for every map carrying
the presentation ideal into the target ideal. -/
theorem includeEnvelope_natural (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J) :
    habiroEnvelopeMap g ≫ includeEnvelope V ν =
      includeEnvelope U ν ≫ enlargedEnvelopeMap g hg ν := by
  ext x
  apply Subtype.ext
  funext n
  let z : U.fractional.HSystem.limit := x
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (z.val (3*n))
  have hv : Ideal.Quotient.mk _ (fractionalMap g u) =
      (show V.fractional.HSystem.limit from habiroEnvelopeMap g x).val (3*n) :=
    congrArg (Ideal.quotientMap _ _ (fractionalMap_H g (3*n))) hu
  refine (inclusion_val V ν _ n _ hv).trans ?_
  change _ = Ideal.quotientMap _ _ (enlargedMap_Gν g hg ν n)
    ((show (U.GνSystem ν).limit from inclusion U ν z).val n)
  rw [inclusion_val U ν z n u hu, ← fraction_square ν g hg u]
  rfl

end Naturality
end Masullo.ADII.Hab.TaylorNerve
