module

public import Masullo.PartII.Chapter3.PrimewiseComparison.SourceJets
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Changing the equations of the saturated source at a prime

Theorem II.3.7.1.2, pp. 202–204. Over p the entire complement of a prime
is stable under the Frobenius lift. We can thus compare two division algebras
directly in their local rings. Only the ideals generated together with the
orientation need to agree locally on the polynomial ring.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti TauCeti.DeltaRing

universe u

section
open TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [DeltaRing p R]
    (q : Ideal R) [hq : q.IsPrime]
local notation "L" => Localization.AtPrime q
local notation "ι" => algebraMap R L

/-- The Witt section extends at any prime above p. The two ghost components of
each denominator become units, even if the original ring has p-torsion. -/
theorem exists_deltaRing_atPrime (hp : (p : R) ∈ q) :
    ∃ _ : DeltaRing p L, IsDeltaMap p ι := by
  let w := (TruncatedWittVector.map 2 ι).comp (wittSection p R)
  have hw (s : q.primeCompl) : IsUnit (w s) := by
    rw [isUnit_iff_isUnit_ghostComponents, RingHom.comp_apply, map_coeff,
      wittSection_coeff_zero, ghostComponent_map]
    refine ⟨IsLocalization.map_units L s, ?_⟩
    rw [ghostComponent_one, wittSection_coeff_zero, wittSection_coeff_one,
      IsLocalization.AtPrime.isUnit_to_map_iff L q]
    intro h
    exact s.property (hq.mem_of_pow_mem _ ((q.add_mem_iff_left (q.mul_mem_right _ hp)).mp h))
  let v : L →+* TruncatedWittVector p 2 L := IsLocalization.lift hw
  have hv : v.comp ι = w := IsLocalization.lift_comp hw
  have hs : constantCoeff.comp v = RingHom.id L := by
    apply IsLocalization.ringHom_ext q.primeCompl
    rw [RingHom.comp_assoc, hv]
    exact RingHom.ext fun x => by
      simp only [w, RingHom.comp_apply, constantCoeff_apply, map_coeff,
        wittSection_coeff_zero, RingHom.id_apply]
  let := ofWittSection v hs
  refine ⟨this, ?_⟩
  rw [isDeltaMap_iff_wittSection_comp, wittSection_ofWittSection]
  exact hv

variable {B : Type u} [CommRing B] [Algebra B R] {T : Type*} [CommRing T] [Algebra B T]
    [DeltaRing p T] [DeltaRing p (Localization.AtPrime q)]

private theorem lift_delta_atPrime (hi : IsDeltaMap p ι) (f : R →ₐ[B] T)
    (hf : IsDeltaMap p f.toRingHom) (hu : ∀ s : q.primeCompl, IsUnit (f s)) :
    ∃ F : L →ₐ[B] T, IsDeltaMap p F.toRingHom ∧ ∀ x, F (ι x) = f x := by
  let F : L →ₐ[B] T := IsLocalization.liftAlgHom hu
  have hF : F.toRingHom.comp ι = f.toRingHom := IsLocalization.lift_comp hu
  refine ⟨F, ?_, DFunLike.congr_fun hF⟩
  rw [isDeltaMap_iff_wittSection_comp] at hi hf ⊢
  apply IsLocalization.ringHom_ext q.primeCompl
  rw [RingHom.comp_assoc, hF, hf, RingHom.comp_assoc, hi, ← RingHom.comp_assoc,
    ← map_comp, hF]

/-- Pulling the maximal ideal back along f makes the induced map local. -/
private theorem lift_delta_local [IsLocalRing T] (hi : IsDeltaMap p ι) (f : R →ₐ[B] T)
    (hf : IsDeltaMap p f.toRingHom) (he : q = (IsLocalRing.maximalIdeal T).comap f.toRingHom) :
    ∃ F : L →ₐ[B] T, IsLocalHom F ∧ IsDeltaMap p F.toRingHom ∧ ∀ x, F (ι x) = f x := by
  have hu (s : q.primeCompl) : IsUnit (f s) := by
    by_contra hs
    exact s.property (he.ge (show s.val ∈ (IsLocalRing.maximalIdeal T).comap f.toRingHom from hs))
  obtain ⟨F, hF, eF⟩ := lift_delta_atPrime q hi f hf hu
  have hle : IsLocalRing.maximalIdeal L ≤ (IsLocalRing.maximalIdeal T).comap F.toRingHom := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap,
      Ideal.comap_comap, show F.toRingHom.comp ι = f.toRingHom from RingHom.ext eF]
    exact he.le
  exact ⟨F, ⟨fun x => not_imp_not.mp (@hle x)⟩, hF, eF⟩

end

section
variable {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (q : Ideal R) [q.IsPrime]

private theorem regular_atPrime {d : B} (hd : IsLeftRegular (algebraMap B R d)) :
    IsLeftRegular (algebraMap B (Localization.AtPrime q) d) := by
  rw [IsScalarTower.algebraMap_apply B R (Localization.AtPrime q),
    isLeftRegular_iff_isRegular, isRegular_iff_mem_nonZeroDivisors]
  exact IsLocalization.nonZeroDivisors_le_comap q.primeCompl (Localization.AtPrime q)
    (isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hd))

private theorem map_le_atPrime_congr {r r' : Ideal R} [r.IsPrime] [r'.IsPrime]
    (e : r' = r) {I J : Ideal R}
    (h : I.map (algebraMap R (Localization.AtPrime r)) ≤
      J.map (algebraMap R (Localization.AtPrime r))) :
    I.map (algebraMap R (Localization.AtPrime r')) ≤
      J.map (algebraMap R (Localization.AtPrime r')) := by
  subst r'
  exact h

end

section
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E : Type*} (d : B) (g : E → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "Y" => fun i : V => (FreeDeltaAlgebra.X (Sum.inl i) 0 : P)
local notation "I" => deltaSaturation p (algebraMap B P d) (divisionRelations p d g)
local notation "U" => P ⧸ I
local notation "π" => Ideal.Quotient.mkₐ B I

/-- The polynomial map to the saturated quotient on the order-zero coordinates.
Its contraction agrees definitionally with successive contractions through the
quotient and the free algebra in `normalizedSourceJets_flatAt`. -/
@[expose] def divisionCoordinates : MvPolynomial V B →ₐ[B] U :=
  (π).comp (aeval Y)

/-- The variables go to the images of the free lifts used before completion. -/
theorem divisionCoordinates_X (i : V) :
    divisionCoordinates p d g (X i) = π (Y i) := by
  rw [divisionCoordinates, AlgHom.comp_apply, aeval_X]

/-- The ideal generated by d and all equations evaluates into (d) on the
saturated model. This also holds for an infinite family of equations. -/
theorem divisionCoordinates_le_comap :
    Ideal.span {C d} ⊔ Ideal.span (Set.range g) ≤
      (Ideal.span {algebraMap B U d}).comap (divisionCoordinates p d g).toRingHom := by
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.span_le.mpr ?_)
  · change divisionCoordinates p d g (algebraMap B (MvPolynomial V B) d) ∈
      Ideal.span {algebraMap B U d}
    rw [AlgHom.commutes]
    exact Ideal.mem_span_singleton_self _
  · rintro _ ⟨e, rfl⟩
    apply Ideal.mem_span_singleton.mpr
    change algebraMap B U d ∣ ((π).comp (aeval Y)) (g e)
    rw [comp_aeval]
    exact ⟨_, (divisionRelations_spec p d g).2 e⟩

/-- At a point of the saturated algebra above d, the contracted prime on
the polynomial ring contains d and all the equations. -/
theorem divisionCoordinates_le_prime (q : Ideal U) (hd : algebraMap B U d ∈ q) :
    Ideal.span {C d} ⊔ Ideal.span (Set.range g) ≤ q.comap (divisionCoordinates p d g).toRingHom :=
  (divisionCoordinates_le_comap p d g).trans
    (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).mpr hd))

end

section
open MvPolynomial
variable {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    {V : Type*} (y : MvPolynomial V B →ₐ[B] R) (q : Ideal R) [q.IsPrime]
local notation "L" => Localization.AtPrime q
local notation "ι" => algebraMap R L

private theorem local_dvd_of_mem {d : B} {J : Ideal (MvPolynomial V B)}
    (hy : J ≤ (Ideal.span {algebraMap B R d}).comap y.toRingHom)
    (x : MvPolynomial V B) :
    let r := q.comap y.toRingHom
    let l := algebraMap (MvPolynomial V B) (Localization.AtPrime r)
    l x ∈ J.map l → algebraMap B L d ∣ ι (y x) := by
  intro r l hx
  obtain ⟨s, hs, hsx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff r.primeCompl _ J x).mp hx
  have hu : IsUnit (ι (y s)) := (IsLocalization.AtPrime.isUnit_to_map_iff L q _).mpr hs
  have h : algebraMap B R d ∣ y (s * x) := Ideal.mem_span_singleton.mp (hy hsx)
  rw [IsScalarTower.algebraMap_apply B R L]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  rw [← map_mul, ← map_mul]
  exact Ideal.mem_span_singleton.mpr (map_dvd ι h)

end

section
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B]
    {V E E' : Type*} (d : B) (g : E → MvPolynomial V B) (h : E' → MvPolynomial V B)
local notation "P" => FreeDeltaAlgebra p B (V ⊕ E)
local notation "I" => deltaSaturation p (algebraMap B P d) (divisionRelations p d g)
local notation "U" => P ⧸ I
local notation "y" => divisionCoordinates p d g
local notation "P'" => FreeDeltaAlgebra p B (V ⊕ E')
local notation "I'" => deltaSaturation p (algebraMap B P' d) (divisionRelations p d h)
local notation "U'" => P' ⧸ I'
local notation "y'" => divisionCoordinates p d h
local notation "J" => Ideal.span {C d} ⊔ Ideal.span (Set.range g)
local notation "J'" => Ideal.span {C d} ⊔ Ideal.span (Set.range h)

variable (q : Ideal (FreeDeltaAlgebra p B (V ⊕ E) ⧸
    deltaSaturation p (algebraMap B (FreeDeltaAlgebra p B (V ⊕ E)) d) (divisionRelations p d g)))
    [q.IsPrime]
local notation "L" => Localization.AtPrime q
local notation "ι" => algebraMap U L

private theorem division_lift_atPrime [DeltaRing p (Localization.AtPrime q)] :
    letI := quotient I (delta_mem_deltaSaturation p _ (divisionRelations p d g))
    letI := quotient I' (delta_mem_deltaSaturation p _ (divisionRelations p d h))
    let r := q.comap (y).toRingHom
    let l := algebraMap (MvPolynomial V B) (Localization.AtPrime r)
    IsDeltaMap p ι → (J').map l ≤ (J).map l →
      ∃! f : U' →ₐ[B] L, IsDeltaMap p f.toRingHom ∧ ∀ x, f (y' x) = ι (y x) := by
  let := quotient I (delta_mem_deltaSaturation p _ (divisionRelations p d g))
  let := quotient I' (delta_mem_deltaSaturation p _ (divisionRelations p d h))
  intro r l hi hJ
  have hU : IsDeltaMap p (algebraMap B U) :=
    (isDeltaMap_quotient_mk (delta_mem_deltaSaturation p _ (divisionRelations p d g))).comp
      FreeDeltaAlgebra.isDeltaMap_algebraMap
  have hL : IsDeltaMap p (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B U L]
    exact hi.comp hU
  let t := (IsScalarTower.toAlgHom B U L).comp y
  have ht : ∀ e, algebraMap B L d ∣ aeval (fun i => t (X i)) (h e) := by
    have et : aeval (fun i => t (X i)) = t := by
      ext i
      rw [aeval_X]
    intro e
    rw [et]
    exact local_dvd_of_mem y q (divisionCoordinates_le_comap p d g) (h e)
      (hJ (Ideal.mem_map_of_mem l (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self e)))))
  have hl := divisionRelations_lift p d h hL (regular_atPrime q (divisionRelations_spec p d g).1)
    (fun i => t (X i)) ht
  obtain ⟨f, hf, huniq⟩ := hl
  have ef : f.comp y' = t := by
    ext i
    rw [AlgHom.comp_apply, divisionCoordinates_X, hf.2]
  refine ⟨f, ⟨hf.1, DFunLike.congr_fun ef⟩, fun k hk => huniq k ⟨hk.1, ?_⟩⟩
  intro i
  rw [← divisionCoordinates_X]
  exact hk.2 _

private theorem division_equiv_of_lifts (q' : Ideal U') [q'.IsPrime]
    [DeltaRing p (Localization.AtPrime q)] [DeltaRing p (Localization.AtPrime q')] :
    letI := quotient I (delta_mem_deltaSaturation p _ (divisionRelations p d g))
    letI := quotient I' (delta_mem_deltaSaturation p _ (divisionRelations p d h))
    let j := algebraMap U' (Localization.AtPrime q')
    IsDeltaMap p ι → IsDeltaMap p j →
    ∀ (f : U' →ₐ[B] L) (k : U →ₐ[B] Localization.AtPrime q'),
      IsDeltaMap p f.toRingHom → (∀ x, f (y' x) = ι (y x)) →
      IsDeltaMap p k.toRingHom → (∀ x, k (y x) = j (y' x)) →
      q' = (IsLocalRing.maximalIdeal L).comap f.toRingHom →
      ∃ e : L ≃ₐ[B] Localization.AtPrime q', ∀ x, e (ι (y x)) = j (y' x) := by
  let := quotient I (delta_mem_deltaSaturation p _ (divisionRelations p d g))
  let := quotient I' (delta_mem_deltaSaturation p _ (divisionRelations p d h))
  intro j hi hj f k hf hfy hk hky he
  obtain ⟨F, hloc, hF, eF⟩ := lift_delta_local q' hj f hf he
  -- Uniqueness on the global algebra suffices before k has been localized.
  have hFk : F.comp k = IsScalarTower.toAlgHom B U L := by
    apply (division_lift_atPrime p d g g q hi le_rfl).unique
    · refine ⟨hF.comp hk, fun x => ?_⟩
      rw [AlgHom.comp_apply, hky, eF, hfy]
    · exact ⟨hi, fun _ => rfl⟩
  -- The local map F reflects units, so k now extends to the local ring.
  have hv (s : q.primeCompl) : IsUnit (k s) := by
    apply IsUnit.of_map F
    rw [← AlgHom.comp_apply, hFk]
    exact IsLocalization.map_units L s
  obtain ⟨K, hK, eK⟩ := lift_delta_atPrime q hi k hk hv
  have hKf : K.comp f = IsScalarTower.toAlgHom B U' (Localization.AtPrime q') := by
    apply (division_lift_atPrime p d h h q' hj le_rfl).unique
    · refine ⟨hK.comp hf, fun x => ?_⟩
      rw [AlgHom.comp_apply, hfy, eK, hky]
    · exact ⟨hj, fun _ => rfl⟩
  have hKF : K.comp F = AlgHom.id B (Localization.AtPrime q') := by
    apply IsLocalization.algHom_ext q'.primeCompl
    exact AlgHom.ext fun x =>
      (congrArg K (eF x)).trans (DFunLike.congr_fun hKf x)
  have hFK : F.comp K = AlgHom.id B L := by
    apply IsLocalization.algHom_ext q.primeCompl
    exact AlgHom.ext fun x =>
      (congrArg F (eK x)).trans (DFunLike.congr_fun hFk x)
  exact ⟨AlgEquiv.ofAlgHom K F hKF hFK, fun x => (eK _).trans (hky x)⟩

/-- Local independence of the generators of the saturated division algebra.
It suffices that q lies over p and that the two ideals, including the
orientation, agree in the polynomial local ring. The corresponding prime
has the same contractions to the polynomial ring and to B. The isomorphism
fixes all polynomial coordinates. Neither family needs to be regular. -/
theorem divisionRelations_equiv_atPrime (hp : (p : U) ∈ q) :
    let r := q.comap (y).toRingHom
    let l := algebraMap (MvPolynomial V B) (Localization.AtPrime r)
    (J).map l = (J').map l →
      ∃ q' : Ideal U', ∃ _ : q'.IsPrime,
        q'.comap (y').toRingHom = r ∧
        q'.comap (algebraMap B U') = q.comap (algebraMap B U) ∧
        ∃ e : L ≃ₐ[B] Localization.AtPrime q',
          ∀ x, e (ι (y x)) = algebraMap U' (Localization.AtPrime q') (y' x) := by
  intro r l he
  let := quotient I (delta_mem_deltaSaturation p _ (divisionRelations p d g))
  let := quotient I' (delta_mem_deltaSaturation p _ (divisionRelations p d h))
  obtain ⟨δ, hi⟩ := exists_deltaRing_atPrime q hp
  obtain ⟨f, ⟨hf, hfy⟩, _⟩ := division_lift_atPrime p d g h q hi he.ge
  let q' := (IsLocalRing.maximalIdeal L).comap f.toRingHom
  have hq' : q'.IsPrime := Ideal.comap_isPrime _ _
  have hr : q'.comap (y').toRingHom = r := by
    apply Ideal.ext
    intro x
    change f (y' x) ∈ IsLocalRing.maximalIdeal L ↔ y x ∈ q
    rw [hfy, IsLocalization.AtPrime.to_map_mem_maximal_iff L q]
  have ha : q'.comap (algebraMap B U') = q.comap (algebraMap B U) := by
    apply Ideal.ext
    intro b
    change f (algebraMap B U' b) ∈ IsLocalRing.maximalIdeal L ↔ algebraMap B U b ∈ q
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B U L,
      IsLocalization.AtPrime.to_map_mem_maximal_iff L q]
  have hp' : (p : U') ∈ q' := by
    change f (p : U') ∈ IsLocalRing.maximalIdeal L
    rw [map_natCast, ← map_natCast ι, IsLocalization.AtPrime.to_map_mem_maximal_iff L q]
    exact hp
  obtain ⟨δ', hj⟩ := exists_deltaRing_atPrime q' hp'
  obtain ⟨k, ⟨hk, hky⟩, _⟩ :=
    division_lift_atPrime p d h g q' hj (map_le_atPrime_congr hr he.le)
  exact ⟨q', hq', hr, ha, division_equiv_of_lifts p d g h q q' hi hj f k hf hfy hk hky rfl⟩

end

section

private theorem source_flat_of_equiv {A B R S : Type*}
    [CommRing A] [CommRing B] [CommRing R] [CommRing S] [Algebra B R] [Algebra B S]
    (e : R ≃ₐ[B] S) (t : A →+* B)
    (hf : (algebraMap B S).Flat ∧ ((algebraMap B S).comp t).Flat) :
    (algebraMap B R).Flat ∧ ((algebraMap B R).comp t).Flat := by
  have he : e.symm.toAlgHom.toRingHom.Flat := RingHom.Flat.of_bijective e.symm.bijective
  rw [← e.symm.toAlgHom.comp_algebraMap, RingHom.comp_assoc]
  exact ⟨hf.1.comp he, hf.2.comp he⟩

private theorem fibreRegular_congr {R : Type*} [CommRing R]
    {r r' : Ideal R} [r.IsPrime] [r'.IsPrime] (e : r' = r) {I : Ideal R} {xs : List R}
    (h : sourceFibreRegularAt I r xs) : sourceFibreRegularAt I r' xs := by
  subst r'
  exact h

end

section
open MvPolynomial
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "d" => algebraMap A B (N.d p)
local instance sec5_localizationPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable [DeltaRing p.val (CompletedBase G p)] {V E E' : Type*}
    (g : E → MvPolynomial V (CompletedBase G p))
local notation "P" => FreeDeltaAlgebra p.val B (V ⊕ E)
local notation "I" => deltaSaturation p.val (algebraMap B P d) (divisionRelations p.val d g)
local notation "U" => P ⧸ I
local notation "y" => divisionCoordinates p.val d g
local notation "J" => Ideal.span {C d} ⊔ Ideal.span (Set.range g)

/-- Flatness of the original saturated presentation on a regular chart. Only
the chart h needs a finite, ordered regular family on the fibre. The global
equations g can include the orientation and arbitrary redundant equations. -/
theorem normalizedSourceJets_flatAt_of_local [Finite V] [Finite E']
    (hδ : ∀ b : B, delta p.val b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
    (h : E' → MvPolynomial V B) (es : List E') (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (q : Ideal U) [q.IsPrime] :
    let a := q.comap (algebraMap B U)
    let r := q.comap (y).toRingHom
    let l := algebraMap (MvPolynomial V B) (Localization.AtPrime r)
    let f := (algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)
    (p.val : B) ∈ a → d ∈ a →
    (J).map l = (Ideal.span {C d} ⊔ Ideal.span (Set.range h)).map l →
    sourceFibreRegularAt (a.map C) r (es.map h) →
      f.Flat ∧ (f.comp (algebraMap A B)).Flat := by
  intro a r l f hp hd he hreg
  have hpu : (p.val : U) ∈ q := by
    rw [← map_natCast (algebraMap B U)]
    exact hp
  obtain ⟨q', hq', hr, ha, e, _⟩ := divisionRelations_equiv_atPrime p.val d g h q hpu he
  have hf := normalizedSourceJets_flatAt N p h hδ es hes hall q'
    (ha.symm ▸ hp) (ha.symm ▸ hd) (fibreRegular_congr hr (ha.symm ▸ hreg))
  dsimp only [f]
  rw [← IsScalarTower.algebraMap_eq B _ _] at hf ⊢
  exact source_flat_of_equiv e (algebraMap A B) hf

/-- Closed-fibre flatness for the same full kernel generating family used in
`completedDivision_marked`. The regular chart may depend on the prime of the
polynomial ring. In particular, the orientation is allowed in the global
family even when its image vanishes on every fibre. -/
theorem normalizedSourceJets_flatAt_of_charts [Finite V]
    (hδ : ∀ b : B, delta p.val b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))
    (K : Ideal (MvPolynomial V B)) (hg : K = Ideal.span (Set.range g)) (hK : C d ∈ K)
    (charts : ∀ (r : Ideal (MvPolynomial V B)) [r.IsPrime], K ≤ r → (p.val : B) ∈ r.comap C →
      let l := algebraMap (MvPolynomial V B) (Localization.AtPrime r)
      ∃ (m : ℕ) (h : Fin m → MvPolynomial V B),
        K.map l = (Ideal.span {C d} ⊔ Ideal.span (Set.range h)).map l ∧
        sourceFibreRegularAt ((r.comap C).map C) r ((List.finRange m).map h))
    (q : Ideal U) [q.IsPrime]
    (hq : Ideal.span {(p.val : U)} ⊔ Ideal.span {algebraMap B U d} ≤ q) :
    let f := (algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)
    f.Flat ∧ (f.comp (algebraMap A B)).Flat := by
  let r := q.comap (y).toRingHom
  have ha : r.comap C = q.comap (algebraMap B U) := by
    exact (Ideal.comap_comap C (y).toRingHom).trans
      (congrArg (fun f : B →+* U => q.comap f) (y).comp_algebraMap)
  have hp : (p.val : B) ∈ q.comap (algebraMap B U) := by
    rw [Ideal.mem_comap, map_natCast]
    exact hq (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hd : algebraMap B U d ∈ q :=
    hq (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hJ : J = K := by rw [← hg, sup_eq_right.mpr (K.span_singleton_le_iff_mem.mpr hK)]
  have hr : K ≤ r := hJ ▸ divisionCoordinates_le_prime p.val d g q hd
  obtain ⟨m, h, he, hreg⟩ := charts r hr (ha.symm ▸ hp)
  rw [ha] at hreg
  exact normalizedSourceJets_flatAt_of_local N p g hδ h (List.finRange m)
    (List.nodup_finRange m) List.mem_finRange q hp hd (hJ.symm ▸ he) hreg

end

end Masullo.ADIV.PrimeComparison
