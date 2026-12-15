module

public import Masullo.PartII.Chapter1.Adams.Fractions
public import Mathlib.RingTheory.RingHom.Flat
import Masullo.PartII.Chapter1.Adams.Divisions_Imports
import TauCeti.RingTheory.DeltaRing.Subring

/-!
# The completed Adams envelope for a locally regular chart

Theorem II.3.7.1.2, p. 202, first paragraph of the proof.
Use the actual one-prime fraction algebra, which is closed under δ by construction.
Other primes contribute only units after joint completion. This gives the δ-structure
without choosing a globally regular list of equations.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti
open scoped nonZeroDivisors

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
variable {P : Type u} [CommRing P] [Algebra A P] (L : LambdaAlgebra G P) (K : Ideal P)
variable (p : Nat.Primes)
local instance resPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "U" => N.primeFractions L K p
local notation "F" => N.fractions L K
local notation "E" => N.envelope L K
local notation "V" => Localization (N.allDenoms P)

section

private theorem res_include (q : Nat.Primes) (x : P) :
    N.includeLocalization q (algebraMap P (Localization (N.primeDenoms P q)) x) =
      algebraMap P V x :=
  IsLocalization.map_eq (g := RingHom.id P) (N.primeDenoms_le q) x

private def res_inclusion : U →+* V :=
  (N.includeLocalization p).comp (Subalgebra.val U).toRingHom

private theorem res_inclusion_injective (hreg : N.allDenoms P ≤ nonZeroDivisors P) :
    Function.Injective (res_inclusion N L K p) := by
  have hi : Function.Injective (N.includeLocalization (P := P) p) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (N.primeDenoms P p) _).mpr
    intro x y
    refine ⟨fun h => congrArg _ h, fun h => ?_⟩
    rw [res_include, res_include] at h
    exact congrArg _ (IsLocalization.injective V hreg h)
  exact hi.comp Subtype.val_injective

private theorem res_other_units {T : Type*} [CommRing T] (g : P →+* T)
    [IsAdicComplete ((H).map (g.comp (algebraMap A P))) T] (q : Nat.Primes) (hne : p ≠ q) :
    ∀ s : N.primeDenoms P q, IsUnit (g s.val) := by
  let c := g.comp (algebraMap A P)
  let J := (H).map c
  have lift (x : A) (hx : IsUnit (Ideal.Quotient.mk ((H) ^ (1 : ℕ+).val) x)) :
      IsUnit (c x) := by
    have hl := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson J)
    apply hl.map_nonunit
    have h : (H) ^ (1 : ℕ+).val ≤ J.comap c := by
      rw [show (1 : ℕ+).val = 1 from rfl, pow_one]
      exact Ideal.le_comap_map
    exact hx.map (Ideal.quotientMap J c h)
  have hle : N.primeDenoms P q ≤ (IsUnit.submonoid T).comap g := by
    refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
    · have h := lift (q.val : A) (by rw [map_natCast]; exact N.prime_unit_mod p q hne 1)
      change IsUnit (g (q.val : P))
      simpa only [c, RingHom.comp_apply, map_natCast] using h
    · rintro _ ⟨j, rfl⟩
      exact lift _ (N.denom_unit_mod p q hne j 1)
  exact fun s => hle s.property

private theorem res_factor {S T W : Type*} [CommRing S] [CommRing T] [CommRing W]
    (i : S →+* W) (hi : Function.Injective i) (j : T →+* W)
    (h : ∀ x, j x ∈ i.range) : ∃ k : T →+* S, i.comp k = j := by
  let e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  let a := j.codRestrict i.range h
  exact ⟨e.symm.toRingHom.comp a, RingHom.ext fun x =>
    congrArg Subtype.val (e.apply_symm_apply (a x))⟩

/-- Each other prime factor lies in the localization of the p-factor at
elements becoming units both in the common localization and in the target. -/
private theorem res_extend {T : Type*} [CommRing T] (g : U →+* T)
    (hreg : N.allDenoms P ≤ nonZeroDivisors P)
    [IsAdicComplete ((H).map ((g.comp (algebraMap P U)).comp (algebraMap A P))) T] :
    ∃ k : F →+* T, k.comp (algebraMap P F) = g.comp (algebraMap P U) := by
  let i := res_inclusion N L K p
  let M := (IsUnit.submonoid V).comap i ⊓ (IsUnit.submonoid T).comap g
  have hi (s : M) : IsUnit (i s.val) := s.property.1
  have hg (s : M) : IsUnit (g s.val) := s.property.2
  let v : Localization M →+* V := IsLocalization.lift hi
  have hv : Function.Injective v := by
    apply (IsLocalization.lift_injective_iff (S := Localization M) hi).mpr
    intro x y
    refine ⟨fun h => ?_, fun h => congrArg _ (res_inclusion_injective N L K p hreg h)⟩
    simpa only [v, IsLocalization.lift_eq] using congrArg v h
  let b := (algebraMap (↥U) (Localization M)).comp (algebraMap P U)
  have hb (x : P) : v (b x) = algebraMap P V x :=
    (IsLocalization.lift_eq hi _).trans (res_include N p x)
  have hr (z : F) : (z : V) ∈ v.range := by
    obtain ⟨z, hz⟩ := z
    change z ∈ v.range
    induction hz using Algebra.adjoin_induction with
    | algebraMap x => exact ⟨b x, hb x⟩
    | add _ _ _ _ hx hy => exact v.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact v.range.mul_mem hx hy
    | mem z hz =>
      obtain ⟨q, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      by_cases he : p = q
      · subst q
        exact ⟨algebraMap (↥U) (Localization M) ⟨y, hy⟩, IsLocalization.lift_eq hi _⟩
      obtain ⟨⟨x,s⟩, hs⟩ := IsLocalization.surj (N.primeDenoms P q) y
      have hu := IsLocalization.map_units V (⟨s.val, N.primeDenoms_le q s.property⟩ :
        N.allDenoms P)
      have hm : algebraMap P U s.val ∈ M :=
        ⟨by change IsUnit (N.includeLocalization p (algebraMap P (Localization (N.primeDenoms P p)) s.val))
            rw [res_include]
            exact hu, res_other_units N p (g.comp (algebraMap P U)) q he s⟩
      have hbu : IsUnit (b s.val) := IsLocalization.map_units (Localization M) (⟨_, hm⟩ : M)
      obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hbu
      refine ⟨b x * t, ?_⟩
      apply (hbu.map v).isRegular.right
      have hys := congrArg (N.includeLocalization (P := P) q) hs
      change N.includeLocalization q (y * algebraMap P _ s.val) =
        N.includeLocalization q (algebraMap P _ x) at hys
      rw [map_mul, res_include, res_include] at hys
      dsimp only
      rw [← map_mul, mul_assoc, mul_comm t, ht, mul_one, hb, hb, hys]
  obtain ⟨k, hk⟩ := res_factor v hv (Subalgebra.val F).toRingHom hr
  let t : Localization M →+* T := IsLocalization.lift hg
  refine ⟨t.comp k, RingHom.ext fun x => ?_⟩
  have h : k (algebraMap P F x) = b x :=
    hv ((RingHom.congr_fun hk _).trans (hb x).symm)
  exact (congrArg t h).trans (IsLocalization.lift_eq hg _)

end

section

local notation "HP" => Ideal.map (algebraMap A P) (H)
local notation "HU" => Ideal.map (algebraMap P U) HP
local notation "C" => AdicCompletion HU (↥U)
local notation "D" => AdicCompletion (Ideal.map (algebraMap P E) HP) E
local notation "ι" => RingHom.comp (algebraMap E D) (algebraMap P E)
local notation "j" => RingHom.comp (algebraMap (↥U) C) (algebraMap P U)

private theorem res_delta_prime :
    ∃ δ : DeltaRing p.val C, ∀ x : P, δ.delta (j x) = j (canonicalDelta L.lambda p x) := by
  let W := Localization (N.primeDenoms P p)
  let := N.localizedDelta L p
  have closed (x : W) (hx : x ∈ U) : DeltaRing.delta p.val x ∈ U :=
    Algebra.mem_sInf.mpr fun S h => h.2 x ((show U ≤ S from sInf_le h) hx)
  let : DeltaRing p.val U := DeltaRing.subring (U).toSubring closed
  have hu : IsUnit (p.val : W) := by
    simpa only [map_natCast] using IsLocalization.map_units W
      (⟨(p.val : P), (le_sup_left : Submonoid.powers _ ≤ N.primeDenoms P p)
        (Submonoid.mem_powers _)⟩ : N.primeDenoms P p)
  have hδ (x : P) : DeltaRing.delta p.val (algebraMap P U x) =
      algebraMap P U (canonicalDelta L.lambda p x) := by
    apply Subtype.ext
    refine (DeltaRing.coe_delta_subring (U).toSubring closed (algebraMap P U x)).trans ?_
    apply hu.mul_left_cancel
    have h := (N.existsUnique_localizedDelta L p).exists.choose_spec x
    rw [adams_eq_pow_add_delta L.lambda L.special p x] at h
    symm
    simpa only [map_add, map_mul, map_pow, map_natCast, add_right_inj] using! h
  have hp : (p.val : ↥U) ∈ HU := by
    rw [← map_natCast (algebraMap P U), ← map_natCast (algebraMap A P)]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  exact ⟨DeltaRing.adicCompletion hp, fun x =>
    (DeltaRing.delta_adicCompletion_algebraMap hp _).trans (congrArg _ (hδ x))⟩

private theorem res_into_prime (hreg : N.allDenoms P ≤ nonZeroDivisors P) :
    ∃ a : D →+* C, a.comp ι = j := by
  let J := (H).map ((j).comp (algebraMap A P))
  have hc : IsAdicComplete J C := by
    have hfg : (HU).FG := Ideal.FG.map
      (Ideal.FG.map ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg) _) _
    have he : (HU).map (algebraMap (↥U) C) = J := by simp only [J, Ideal.map_map, RingHom.comp_assoc]
    exact he ▸ (IsAdicComplete.map_algebraMap_iff _ C).mpr (AdicCompletion.isAdicComplete hfg)
  obtain ⟨k, hk⟩ := res_extend N L K p (algebraMap (↥U) C) hreg
  have hI : (N.fractionIdeal L K).map k ≤ J := by
    refine (Ideal.map_map _ _).trans_le ?_
    rw [hk]
    exact (Ideal.map_map _ _).trans_le (Ideal.map_mono le_sup_right)
  let e : E →+* C := AdicCompletion.liftOfComplete k hI
  have he : e.comp (algebraMap P E) = j := RingHom.ext fun x =>
    (AdicCompletion.liftOfComplete_algebraMap k hI (algebraMap P F x)).trans (RingHom.congr_fun hk x)
  have hE : ((HP).map (algebraMap P E)).map e ≤ J := by
    refine (Ideal.map_map _ _).trans_le ?_
    rw [he]
    exact (Ideal.map_map _ _).le
  exact ⟨AdicCompletion.liftOfComplete e hE, RingHom.ext fun x =>
    (AdicCompletion.liftOfComplete_algebraMap e hE (algebraMap P E x)).trans
      (RingHom.congr_fun he x)⟩

private theorem res_from_prime [IsAdicComplete ((HP).map ι) D] :
    ∃ b : C →+* D, b.comp j = ι := by
  let f := (res_inclusion N L K p).codRestrict F fun z =>
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, z.val, z.property, rfl⟩)
  let k := (algebraMap E D).comp ((N.toEnvelope L K).toRingHom.comp f)
  have hk : k.comp (algebraMap P U) = ι := RingHom.ext fun x =>
    congrArg ((algebraMap E D).comp (N.toEnvelope L K).toRingHom)
      (show f (algebraMap P U x) = algebraMap P F x from Subtype.ext (res_include N p x))
  have hU : (HU).map k ≤ (HP).map ι := (Ideal.map_map _ _).trans_le (congrArg (HP).map hk).le
  exact ⟨AdicCompletion.liftOfComplete k hU, RingHom.ext fun x =>
    (AdicCompletion.liftOfComplete_algebraMap k hU _).trans (RingHom.congr_fun hk x)⟩

@[instance_reducible] private def res_retract_delta {W T : Type*} [CommRing W] [CommRing T] [DeltaRing p.val W]
    (a : T →+* W) (b : W →+* T) (h : ∀ x, b (a x) = x) : DeltaRing p.val T where
  delta x := b (DeltaRing.delta p.val (a x))
  delta_zero := by rw [map_zero, DeltaRing.delta_zero, map_zero]
  delta_one := by rw [map_one, DeltaRing.delta_one, map_zero]
  delta_add x y := by simp only [map_add, DeltaRing.delta_add, DeltaRing.map_addCorrection, h]
  delta_mul x y := by simp only [map_mul, DeltaRing.delta_mul, map_add, map_natCast, map_pow, h]

/-- Paper: Theorem II.3.7.1.2, p. 202. The completed envelope inherits the toric δ
from the one-prime algebra. Uniqueness of endomorphisms over the polynomial
ring suffices for the retraction, without a global list of equations. -/
theorem completedEnvelope_delta (hreg : N.allDenoms P ≤ nonZeroDivisors P)
    (hc : IsAdicComplete ((HP).map ι) D)
    (hext : ∀ f : D →+* D, f.comp ι = ι → f = RingHom.id _) :
    ∃ δ : DeltaRing p.val D, ∀ x : P, δ.delta (ι x) = ι (canonicalDelta L.lambda p x) := by
  obtain ⟨δ, hδ⟩ := res_delta_prime N L K p
  obtain ⟨a, ha⟩ := res_into_prime N L K p hreg
  obtain ⟨b, hb⟩ := res_from_prime N L K p
  have h : b.comp a = RingHom.id _ := hext _ (by rw [RingHom.comp_assoc, ha, hb])
  let := δ
  refine ⟨res_retract_delta p a b (RingHom.congr_fun h), fun x => ?_⟩
  exact (congrArg b ((congrArg δ.delta (RingHom.congr_fun ha x)).trans (hδ x))).trans
    (RingHom.congr_fun hb _)

end

section

/-- Paper: Theorem II.3.7.1.2, Equation (II.3.7.1.7), p. 202. The Adams operation on any equation has
an actual quotient by the orientation in the simultaneous fraction algebra. -/
theorem fraction_adams_dvd (x : P) (hx : x ∈ K) :
    algebraMap P F (algebraMap A P (N.d p)) ∣
      algebraMap P F (L.special.adamsRingHom p.property.ne_zero x) := by
  let z := N.fraction L p x
  have hz : z ∈ U := Algebra.mem_sInf.mpr fun _ h => h.1 x hx
  have hm : N.includeLocalization p z ∈ F :=
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, z, hz, rfl⟩)
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  rw [L.special.coe_adamsRingHom]
  change algebraMap P V (L.lambda.adams p.val x) =
    algebraMap P V (algebraMap A P (N.d p)) * N.includeLocalization p z
  have eq : z * algebraMap P _ (algebraMap A P (N.d p)) =
      algebraMap P (Localization (N.primeDenoms P p)) (L.lambda.adams p.val x) := by
    rw [show z = N.fraction L p x from rfl, Normalization.fraction, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have h := congrArg (N.includeLocalization (P := P) p) eq
  rw [map_mul, res_include, res_include, mul_comm] at h
  exact h.symm

-- The flat base change argument of §II.3.6.4 only uses flatness and completeness
-- of the target once its Frobenius is known.
private theorem res_torsionBound_flat {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [Module.Flat B C] (p : Nat.Primes) {c : ℕ} (hb : TorsionBound p c B) (x : C) {n : ℕ}
    (hx : (p.val : C) ^ n * x = 0) : (p.val : C) ^ c * x = 0 := by
  let r := (p.val : B) ^ n
  let s := (p.val : B) ^ c
  have ha (z : B) (hz : r * z = 0) : s * z = 0 := by
    cases n with
    | zero =>
      have he : z = 0 := by simpa only [r, pow_zero, one_mul] using hz
      rw [he, mul_zero]
    | succ n =>
      simpa only [nsmul_eq_mul, Nat.cast_pow] using
        hb z ⟨n+1, Nat.succ_pos _, by simpa only [nsmul_eq_mul, Nat.cast_pow] using hz⟩
  have hr : r • x = 0 := by simpa only [r, Algebra.smul_def, map_pow, map_natCast] using hx
  obtain ⟨k, a, y, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => r) (x := fun _ : Unit => x) (by simpa using hr)
  have hs : s • x = 0 := by
    have he' : x = ∑ j, a () j • y j := he ()
    rw [he', Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [smul_smul, ha _ (by simpa using hz j), zero_smul]
  simpa only [s, Algebra.smul_def, map_pow, map_natCast] using hs

private theorem res_cofinal_complete {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {I J : Ideal B} (hI : I.FG) (hJ : J.FG) (h : I.radical = J.radical)
    [IsAdicComplete (I.map f) C] : IsAdicComplete (J.map f) C := by
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ I.le_radical : I ≤ J.radical) hI
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h.symm ▸ J.le_radical : J ≤ I.radical) hJ
  apply IsAdicComplete.of_pow_le_of_pow_le (I := I.map f) (k := n) (l := m)
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hn
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hm

include N in
/-- Paper: Theorem II.3.7.1.2, p. 202. A flat, jointly complete algebra with compatible
Frobenius is a bounded prism for the extended Cartier ideal. -/
theorem resolution_prism_of_flat_complete {B : Type*} [CommRing B] [DeltaRing p.val B]
    (f : A →+* B) (hf : f.Flat) (hc : IsAdicComplete ((H).map f) B)
    (hφ : f.comp (G.phi p) = (DeltaRing.frobenius p.val B).comp f) :
    ∃ Q : Prism p.val B, Q.IsBounded ∧ Q.ideal = (G.J p).map f := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  let J := (G.J p).map f
  have hJ : J = Ideal.span {f (N.d p)} := by
    simp only [J, ← N.generates p, Ideal.map_span, Set.image_singleton]
  have hr : IsLeftRegular (f (N.d p)) := (N.denom_regular p 0).isSMulRegular.of_flat
  have hi : Module.Invertible B J := by
    rw [hJ]
    let l := LinearMap.toSpanSingleton B B (f (N.d p))
    have hl : Function.Injective l := (isLeftRegular_iff_isRegular.mp hr).right
    exact Module.Invertible.congr ((LinearEquiv.ofInjective l hl).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton _)))
  let K := Ideal.span {(p.val : A)} ⊔ G.J p
  have hK : K.map f = Ideal.span {(p.val : B)} ⊔ J := by
    simp only [K, J, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  have hcomplete : IsAdicComplete (Ideal.span {(p.val : B)} ⊔ J) B := hK ▸
    res_cofinal_complete f ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
      ((Submodule.fg_span_singleton _).sup (G.fg_J p)) (G.radical_eq p)
  have hprime : (p.val : B) ∈ J ⊔ J.map (DeltaRing.frobenius p.val B) := by
    have hp := Ideal.mem_map_of_mem f (G.prime_mem p)
    simpa only [map_natCast, Ideal.map_sup, J, Ideal.map_map, ← hφ, GlobalPrism.phi] using hp
  let Q : Prism p.val B := ⟨J, hi, TauCeti.IsDerivedComplete.of_isAdicComplete, hprime⟩
  refine ⟨Q, ?_, rfl⟩
  obtain ⟨c, hb⟩ := N.bounded p
  let g := Ideal.quotientMap J f Ideal.le_comap_map
  let := g.toAlgebra
  have : Module.Flat (A ⧸ G.J p) (B ⧸ J) := RingHom.flat_quotientMap f hf (G.J p)
  apply Q.isBounded_iff.mpr
  exact ⟨c, fun x ⟨_, hx⟩ => res_torsionBound_flat p hb (x : B ⧸ J) hx⟩

end

end Masullo.ADIV.PrimeComparison
