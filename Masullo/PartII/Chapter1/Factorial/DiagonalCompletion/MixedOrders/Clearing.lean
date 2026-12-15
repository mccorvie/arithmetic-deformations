module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Clearing denominators near the special fibre

Complete (2026-12-13), Lemma II.1.3.2.3, p. 145, lines 12070–12074.
An inclusion of A-algebras which becomes surjective on inverting elements
unit modulo I induces isomorphisms at every I-adic precision. We also allow
a further ideal in the quotient, for use with the weighted order filtration.
No completeness or finiteness hypothesis is needed.
-/

public section
noncomputable section

namespace Masullo.ADIV.MixedOrders

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

/-- Every element can be brought into the image of f by a scalar which
is a unit on the special fibre. The scalar may depend on the element. -/
@[expose] def Clears (I : Ideal A) (f : B →ₐ[A] C) : Prop :=
  ∀ z : C, ∃ d : A, IsUnit (Ideal.Quotient.mk I d) ∧
    ∃ y : B, algebraMap A C d * z = f y

variable {I : Ideal A} {f : B →ₐ[A] C}

section

/-- Normalize a clearing multiplier to be 1 at the requested precision. -/
private theorem multiplier {d : A} (hd : IsUnit (Ideal.Quotient.mk I d)) (s : ℕ) :
    ∃ a : A, a * d - 1 ∈ I ^ s := by
  by_cases hs : s = 0
  · exact ⟨0, by rw [hs, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
    ((Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I hs).mpr hd)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, Ideal.Quotient.eq.mp (by rw [mul_comm, map_mul, hb, map_one])⟩

private theorem scalar_error {d : A} (hd : d - 1 ∈ I) (x : B) :
    algebraMap A B d * x - x ∈ I.map (algebraMap A B) := by
  have h := (I.map (algebraMap A B)).mul_mem_right x (Ideal.mem_map_of_mem _ hd)
  rwa [map_sub, map_one, sub_mul, one_mul] at h

/-- Clear an entire finite sum of ideal multiples, keeping the result in
the original ideal. This is the contraction argument for injectivity. -/
private theorem clear_mem_map (hf : Clears I f) {J : Ideal B} {z : C} (hz : z ∈ J.map f) :
    ∃ d : A, IsUnit (Ideal.Quotient.mk I d) ∧
      ∃ y ∈ J, algebraMap A C d * z = f y := by
  change z ∈ Submodule.span C (f '' (J : Set B)) at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨1, isUnit_one.map _, y, hy, by rw [map_one, one_mul]⟩
  | zero => exact ⟨1, isUnit_one.map _, 0, J.zero_mem, by rw [mul_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, a, ha, ea⟩ := hx
    obtain ⟨e, he, b, hb, eb⟩ := hy
    refine ⟨d * e, by rw [map_mul]; exact hd.mul he,
      algebraMap A B e * a + algebraMap A B d * b,
      J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hb), ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, f.commutes, f.commutes, ← ea, ← eb,
      mul_add, mul_assoc, mul_left_comm (algebraMap A C d) _ x, mul_assoc]
  | smul x y _ hy =>
    obtain ⟨d, hd, a, ea⟩ := hf x
    obtain ⟨e, he, b, hb, eb⟩ := hy
    refine ⟨d * e, by rw [map_mul]; exact hd.mul he, a * b, J.mul_mem_left _ hb, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, ← ea, ← eb, mul_mul_mul_comm]

end

/-- Lift a class modulo Iˢ while remaining in the preimage of any specified
ideal M. In particular one may preserve vanishing in a rational jet. -/
theorem Clears.approx (hf : Clears I f) (s : ℕ) {M : Ideal C} {z : C} (hz : z ∈ M) :
    ∃ y : B, f y ∈ M ∧ f y - z ∈ (I ^ s).map (algebraMap A C) := by
  obtain ⟨d, hd, x, hx⟩ := hf z
  obtain ⟨a, ha⟩ := multiplier hd s
  refine ⟨algebraMap A B a * x, ?_⟩
  rw [map_mul, f.commutes, ← hx, ← mul_assoc, ← map_mul]
  exact ⟨M.mul_mem_left _ hz, scalar_error ha z⟩

/-- Extension followed by contraction fixes every ideal containing IˢB. -/
theorem Clears.comap_map (hf : Clears I f) (hi : Function.Injective f)
    (s : ℕ) {J : Ideal B} (hJ : (I ^ s).map (algebraMap A B) ≤ J) :
    (J.map f).comap f = J := by
  refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
  obtain ⟨d, hd, y, hy, he⟩ := clear_mem_map hf (show f x ∈ J.map f from hx)
  obtain ⟨a, ha⟩ := multiplier hd s
  have eq : algebraMap A B d * x = y := hi (by rw [map_mul, f.commutes, he])
  have hm : algebraMap A B (a * d) * x ∈ J := by
    rw [map_mul, mul_assoc, eq]
    exact J.mul_mem_left _ hy
  simpa only [sub_sub_cancel] using J.sub_mem hm (hJ (scalar_error ha x))

/-- The inclusion gives a canonical A-algebra equivalence on the quotients
by J and its extension, as soon as J includes a power of I. -/
def Clears.quotientEquiv (hf : Clears I f) (hi : Function.Injective f)
    (s : ℕ) {J : Ideal B} {K : Ideal C} (hJ : (I ^ s).map (algebraMap A B) ≤ J)
    (he : J.map f = K) : (B ⧸ J) ≃ₐ[A] (C ⧸ K) := by
  let q := Ideal.quotientMapₐ K f (Ideal.map_le_iff_le_comap.mp he.le)
  refine AlgEquiv.ofBijective q ⟨?_, ?_⟩
  · have hc : K.comap f ≤ J := by rw [← he, hf.comap_map hi s hJ]
    exact Ideal.quotientMap_injective' (f := f.toRingHom)
      (H := Ideal.map_le_iff_le_comap.mp he.le) hc
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, _, hy⟩ := hf.approx s (show x ∈ (⊤ : Ideal C) from Submodule.mem_top)
    have hK : (I ^ s).map (algebraMap A C) ≤ K := by
      rw [← he, ← f.comp_algebraMap, ← Ideal.map_map]
      exact Ideal.map_mono hJ
    exact ⟨Ideal.Quotient.mk _ y, Ideal.Quotient.eq.mpr (hK hy)⟩

/-- The forward map is induced by f, independent of clearing choices. -/
theorem Clears.quotientEquiv_mk (hf : Clears I f) (hi : Function.Injective f)
    (s : ℕ) {J : Ideal B} {K : Ideal C} (hJ : (I ^ s).map (algebraMap A B) ≤ J)
    (he : J.map f = K) (x : B) :
    hf.quotientEquiv hi s hJ he (Ideal.Quotient.mk J x) = Ideal.Quotient.mk K (f x) := by
  rfl

/-- Paper: Complete Lemma II.1.3.2.3, p. 145. Inclusion is an isomorphism modulo
every power of I. This applies to the ideal (p,I) as well, by monotonicity. -/
def Clears.modPowEquiv (hf : Clears I f) (hi : Function.Injective f) (s : ℕ) :
    (B ⧸ (I ^ s).map (algebraMap A B)) ≃ₐ[A] (C ⧸ (I ^ s).map (algebraMap A C)) :=
  hf.quotientEquiv hi s le_rfl
    (by rw [← Ideal.map_coe, Ideal.map_map, f.comp_algebraMap])

/-- Formula for the comparison modulo Iˢ on representatives. -/
theorem Clears.modPowEquiv_mk (hf : Clears I f) (hi : Function.Injective f) (s : ℕ) (x : B) :
    hf.modPowEquiv hi s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) :=
  hf.quotientEquiv_mk hi s le_rfl _ x

/-- Clearing also works at any larger ideal of definition. -/
theorem Clears.mono (hf : Clears I f) {H : Ideal A} (h : I ≤ H) : Clears H f := by
  intro z
  obtain ⟨d, hd, y, hy⟩ := hf z
  exact ⟨d, hd.map (Ideal.Quotient.factor h), y, hy⟩

/-- Naturality for a commuting square, allowing both the base precision
and the further quotient ideals to change. -/
theorem Clears.quotientEquiv_natural {B' C' : Type*} [CommRing B'] [CommRing C']
    [Algebra A B'] [Algebra A C'] {f' : B' →ₐ[A] C'}
    (hf : Clears I f) (hi : Function.Injective f) (hf' : Clears I f') (hi' : Function.Injective f')
    (s t : ℕ) {J : Ideal B} {K : Ideal C} {J' : Ideal B'} {K' : Ideal C'}
    (hJ : (I ^ s).map (algebraMap A B) ≤ J) (he : J.map f = K)
    (hJ' : (I ^ t).map (algebraMap A B') ≤ J') (he' : J'.map f' = K')
    (u : B →ₐ[A] B') (v : C →ₐ[A] C') (h : ∀ x, v (f x) = f' (u x))
    (hu : J ≤ J'.comap u) (hv : K ≤ K'.comap v) (z : B ⧸ J) :
    Ideal.quotientMapₐ K' v hv (hf.quotientEquiv hi s hJ he z) =
      hf'.quotientEquiv hi' t hJ' he' (Ideal.quotientMapₐ J' u hu z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [hf.quotientEquiv_mk, Ideal.quotient_map_mkₐ, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, hf'.quotientEquiv_mk, h]

/-- The jet images coincide whenever the target kills a power of I.
In particular both algebras have exactly the same integral denominator bounds. -/
theorem Clears.range_eq (hf : Clears I f) {T : Type*} [CommRing T]
    (τ : C →+* T) (r : ℕ) (hr : (I ^ r).map (algebraMap A C) ≤ RingHom.ker τ) :
    (τ.comp f.toRingHom).range = τ.range := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, _, hx⟩ := hf.approx r (show z ∈ (⊤ : Ideal C) from Submodule.mem_top)
    exact ⟨x, sub_eq_zero.mp ((map_sub τ _ _).symm.trans (RingHom.mem_ker.mp (hr hx)))⟩

/-- At precision s the contraction of M and M itself have identical images.
Take M to be the kernel of the order-r rational jet, independently of s. -/
theorem Clears.map_comap_mod (hf : Clears I f) (s : ℕ) (M : Ideal C) :
    let q := Ideal.Quotient.mk ((I ^ s).map (algebraMap A C))
    ((M.comap f).map f).map q = M.map q := by
  intro q
  refine le_antisymm (Ideal.map_mono Ideal.map_comap_le) (Ideal.map_le_iff_le_comap.mpr ?_)
  intro x hx
  obtain ⟨y, hy, he⟩ := hf.approx s hx
  have eq : q (f y) = q x := Ideal.Quotient.eq.mpr he
  rw [Ideal.mem_comap, ← eq]
  exact Ideal.mem_map_of_mem q (Ideal.mem_map_of_mem f hy)

/-- The ideal at base precision s and scalar weight b, for an order ideal M. -/
@[expose] def precision (I : Ideal A) (s : ℕ) (b : A) (M : Ideal B) : Ideal B :=
  (I ^ s).map (algebraMap A B) ⊔ Ideal.span {algebraMap A B b} * M

/-- Paper: Complete Definition II.1.4.1.1, p. 146. At every base precision one can
multiply the weight on the enlarged algebra by a scalar unit modulo I.
This includes the case where both algebras use exactly the same weight. -/
theorem Clears.map_precision (hf : Clears I f) (s : ℕ) (M : Ideal C)
    (b e : A) (he : IsUnit (Ideal.Quotient.mk I e)) :
    (precision I s b (M.comap f)).map f = precision I s (b * e) M := by
  let q := Ideal.Quotient.mk ((I ^ s).map (algebraMap A C))
  have hu : IsUnit (q (algebraMap A C e)) := by
    obtain ⟨a, ha⟩ := multiplier he s
    refine isUnit_of_mul_isUnit_right (x := q (algebraMap A C a)) ?_
    rw [← map_mul, ← map_mul]
    have h : q (algebraMap A C (a * e)) = q 1 := Ideal.Quotient.eq.mpr
      (by simpa only [map_sub, map_one] using Ideal.mem_map_of_mem (algebraMap A C) ha)
    rw [h, map_one]
    exact isUnit_one
  rw [precision, precision, Ideal.map_sup, ← Ideal.map_coe (f := f), Ideal.map_map,
    f.comp_algebraMap, ← Ideal.comap_map_quotientMk, ← Ideal.comap_map_quotientMk,
    Ideal.map_mul, Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    f.commutes, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    map_mul, map_mul, Ideal.span_singleton_mul_right_unit hu, hf.map_comap_mod]

/-- Substitutions are continuous for the base precisions. -/
theorem pow_le_comap (I : Ideal A) (f : B →ₐ[A] C) {s t : ℕ} (ht : t ≤ s) :
    (I ^ s).map (algebraMap A B) ≤ ((I ^ t).map (algebraMap A C)).comap f := by
  rw [← Ideal.map_le_iff_le_comap, ← Ideal.map_coe, Ideal.map_map, f.comp_algebraMap]
  exact Ideal.map_mono (Ideal.pow_le_pow_right ht)

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146. The finite comparisons commute
with substitutions and with all reductions to smaller base precisions. -/
theorem Clears.modPowEquiv_natural {B' C' : Type*} [CommRing B'] [CommRing C']
    [Algebra A B'] [Algebra A C'] {f' : B' →ₐ[A] C'}
    (hf : Clears I f) (hi : Function.Injective f) (hf' : Clears I f') (hi' : Function.Injective f')
    {s t : ℕ} (ht : t ≤ s) (u : B →ₐ[A] B') (v : C →ₐ[A] C') (h : ∀ x, v (f x) = f' (u x))
    (z : B ⧸ (I ^ s).map (algebraMap A B)) :
    Ideal.quotientMapₐ _ v (pow_le_comap I v ht) (hf.modPowEquiv hi s z) =
      hf'.modPowEquiv hi' t (Ideal.quotientMapₐ _ u (pow_le_comap I u ht) z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [hf.modPowEquiv_mk, Ideal.quotient_map_mkₐ, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, hf'.modPowEquiv_mk, h]

/-- The comparison at independent base and factorial precisions. -/
def Clears.precisionEquiv (hf : Clears I f) (hi : Function.Injective f) (s : ℕ)
    (M : Ideal C) (b e : A) (he : IsUnit (Ideal.Quotient.mk I e)) :
    (B ⧸ precision I s b (M.comap f)) ≃ₐ[A] (C ⧸ precision I s (b * e) M) :=
  hf.quotientEquiv hi s le_sup_left (hf.map_precision s M b e he)

/-- The finite coefficient comparison sends each fraction to its own class. -/
theorem Clears.precisionEquiv_mk (hf : Clears I f) (hi : Function.Injective f) (s : ℕ)
    (M : Ideal C) (b e : A) (he : IsUnit (Ideal.Quotient.mk I e)) (x : B) :
    hf.precisionEquiv hi s M b e he (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) :=
  hf.quotientEquiv_mk hi s le_sup_left (hf.map_precision s M b e he) x

end Masullo.ADIV.MixedOrders
