module

public import Masullo.PartIV.Chapter2.LocalShtukaSpaces
public import Masullo.PartIV.Chapter2.ModuliGroupoid
import Masullo.PartIV.Chapter2.AdicFamilySpecialization_Imports

/-! Complete §IV.2.8.3, pp. 437–438. The parameter Frobenius is the
identity. We retain the comparison on finite projectives and use the
transported factors of (IV.2.7.3.2), with the wrap at the distinguished leg. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Opposite

variable {p n : ℕ} [Fact p.Prime]
open Matrix.GeneralLinearGroup (map)
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {P : DeRhamPeriods p} {C : PeriodPoint P}
variable {Y : LegCurve p} {D : ShtukaDatum p n} {K : TateLevel p n}
variable {Z W : LegTest p}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {U : DivisionTower G v w p} {J : PeriodEvaluation P U}
variable {L : CyclicFactors J} {b : LegMap Z C.test}
variable {R S : Type} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
variable {r : ℕ}

local notation "Oₗ" => v.adicCompletionIntegers F
local notation "fᵥ" => Ideal.inertiaDeg (HeightOneSpectrum.asIdeal v) ℤ
local notation "Aᵢ[" Z "]" => WittVector p (PreTilt (LegTest.O Z) p)
local notation "φᵢ[" Z "]" => WittVector.frobeniusEquiv p (PreTilt (LegTest.O Z) p)
local notation "sᵥ" => canonicalLocalGround g (DivisionTower.hw U)
local notation "D₀[" R "]" => LocalDisc F H w R
local notation "t₀[" R "]" => familyDivisionFactor G v w R 1
local notation "π₀" => canonicalLocalUniformizer v
local notation "loc[" A "," z "]" => algebraMap A (Localization.Away z)

/-- Paper: Complete IV.2.8.3, p. 437. Relative W_L(U⁺) in its strict
π-adic presentation, with θ_{L,Z}, the lift from C and the cyclic splitting
obtained by base change from (IV.2.7.3.2). -/
structure RelativeWitt (L : CyclicFactors J) (b : LegMap Z C.test) where
  PZ : Type
  [ring : CommRing PZ]
  ol : Oₗ →+* PZ
  base : Aᵢ[Z] →+* PZ
  regular : IsRegular (ol π₀)
  complete : IsAdicComplete (Ideal.span {ol π₀}) PZ
  modπ : PZ →+* PreTilt Z.O p
  onto : Function.Surjective modπ
  kernel : RingHom.ker modπ = Ideal.span {ol π₀}
  coeff (x) : modπ (base x) = x.coeff 0
  φ : PZ ≃+* PZ
  phi_ol (x) : φ (ol x) = ol x
  phi_base (x) : φ (base x) = base ((φᵢ[Z] ^ fᵥ) x)
  θ : PZ →+* Z.O
  theta_base : θ.comp base = WittVector.fontaineTheta Z.O p
  fromC : J.W.P →+* PZ
  extend : fromC.comp J.W.ol = ol
  extend_base (x : P.A) :
    letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    fromC (J.W.base x) =
      base (WittVector.map (PreTilt.map p (b.plus.comp C.integers.toRingHom)) (P.witt x))
  extend_φ : fromC.comp J.W.φ.toRingHom = φ.toRingHom.comp fromC
  extend_θ : θ.comp fromC = b.plus.comp (C.integers.toRingHom.comp J.W.θL)
  ker_θ : RingHom.ker θ = (RingHom.ker J.W.θL).map fromC
  [zp : Algebra ℤ_[p] Aᵢ[Z]]
  scalars (x : ℤ_[p]) : Z.inc (algebraMap ℤ_[p] _ x) = Z.zp x
  split : letI := L.zpOL
          Aᵢ[Z] ⊗[ℤ_[p]] Oₗ ≃+* (Fin fᵥ → PZ)
  factors : letI := L.zpOL
            ∀ (x : Aᵢ[Z]) (o : Oₗ) (i : Fin fᵥ),
              split (x ⊗ₜ[ℤ_[p]] o) i = base (((φᵢ[Z]).symm ^ i.val) x) * ol o

attribute [instance] RelativeWitt.ring

/-- Paper: Complete IV.2.8.3, p. 437. The ramified periods and the cyclic
splitting are available over every affinoid test over C. -/
theorem relativeWitt_exists (L : CyclicFactors J) (b : LegMap Z C.test) :
    Nonempty (RelativeWitt L b) := by sorry

/-- Paper: Complete IV.2.8.3, p. 437. The source neighbourhood ideal
(ϖ,h) in D_{w,R₀}. -/
@[expose] def familyAdicIdeal (U : DivisionTower G v w p)
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] : Ideal D₀[R] :=
  let π := LocalDisc.fromBase F H w R (PowerSeries.C ((canonicalLocalGround g U.hw).intMap π₀))
  Ideal.span {π, familyDivisionFactor G v w R 0}

/-- Paper: Complete IV.2.8.3, p. 437. The weak topology on ramified
Witt vectors uses π and the Teichmüller lift of the tilt pseudouniformizer. -/
@[expose] def RelativeWitt.weakIdeal (B : RelativeWitt L b) : Ideal B.PZ :=
  Ideal.span {B.ol π₀, B.base (WittVector.teichmuller p (Z.ξ.coeff 0))}

/-- Paper: Complete IV.2.8.3.1 (sht:familysub), p. 437. Continuity in
terms of neighbourhood ideals, restriction to i₁ and Frobenius equivariance. -/
structure FamilySubstitution (B : RelativeWitt L b)
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] where
  u : D₀[R] →+* B.PZ
  continuous (m : ℕ) : ∃ k : ℕ, familyAdicIdeal U R ^ k ≤ (B.weakIdeal ^ m).comap u
  restriction : u.comp (LocalDisc.baseChange F H w (Algebra.ofId (𝓞 F) R)) =
    B.fromC.comp (J.i 1)
  equivariant : u.comp (familyLocalFrobenius G sᵥ R) = B.φ.toRingHom.comp u

variable {B : RelativeWitt L b}

/-- Paper: Complete IV.2.8.3.1, p. 437. Every parameter has Frobenius-fixed image. -/
theorem FamilySubstitution.fixed (u : FamilySubstitution B R) (a : R) :
    B.φ (u.u (PowerSeries.C (LocalCoeffRing.fromParam F H w R a))) =
      u.u (PowerSeries.C (LocalCoeffRing.fromParam F H w R a)) := by
  have h := RingHom.congr_fun u.equivariant (PowerSeries.C (LocalCoeffRing.fromParam F H w R a))
  exact h.symm.trans (congrArg u.u (familyLocalFrobenius_fromParam G sᵥ R a))

/-- Paper: Complete IV.2.8.3.1, p. 437. The image of t_v generates the leg ideal. -/
theorem FamilySubstitution.leg (u : FamilySubstitution B R) :
    Ideal.span {u.u t₀[R]} = RingHom.ker B.θ := by
  let a := Algebra.ofId (𝓞 F) R
  have f : (LocalDisc.baseChange F H w a).comp (LocalDisc.fromBase F H w (𝓞 F)) =
      LocalDisc.fromBase F H w R := by
    change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  have h : u.u t₀[R] = B.fromC (J.i 1 t₀[𝓞 F]) :=
    (congrArg u.u (RingHom.congr_fun f (G.localDivisionFactor v w 1)).symm).trans
      (RingHom.congr_fun u.restriction t₀[𝓞 F])
  rw [B.ker_θ, ← J.first_parameter, Ideal.map_span, Set.image_singleton, h]

section BaseContinuity

private theorem relativeWitt_mem_weakIdeal (B : RelativeWitt L b) (x : B.PZ)
    (h : (p : Z.O) ∣ (B.modπ x).untilt) : x ∈ B.weakIdeal := by
  obtain ⟨a, ha⟩ := h
  let θ := WittVector.fontaineTheta Z.O p
  obtain ⟨y, hy⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) (A := Z.O) a
  let z := WittVector.teichmuller p (B.modπ x) - (p : Aᵢ[Z]) * y
  have hz : z ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hy, WittVector.fontaineTheta_teichmuller,
      ha, sub_self]
  have hc : z.coeff 0 = B.modπ x := by
    dsimp only [z]
    rw [← WittVector.constantCoeff_apply, map_sub, map_mul]
    simp only [WittVector.constantCoeff_apply, WittVector.coeff_p_zero, zero_mul, sub_zero,
      WittVector.teichmuller_coeff_zero]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Z.kernel ▸ hz)
  have hmod : B.modπ x = Z.ξ.coeff 0 * q.coeff 0 := by
    rw [← hc, hq, WittVector.mul_coeff_zero]
  let t := B.base (WittVector.teichmuller p (Z.ξ.coeff 0))
  let u := B.base (WittVector.teichmuller p (q.coeff 0))
  have ht : x - t * u ∈ RingHom.ker B.modπ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hmod]
    simp only [t, u, B.coeff, WittVector.teichmuller_coeff_zero, sub_self]
  have hle : Ideal.span {B.ol π₀} ≤ B.weakIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hu : t * u ∈ B.weakIdeal :=
    Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact sub_add_cancel x (t * u) ▸ B.weakIdeal.add_mem (hle (B.kernel ▸ ht)) hu

private theorem baseSubstitution_weak (B : RelativeWitt L b) :
    familyAdicIdeal U (𝓞 F) ≤ B.weakIdeal.radical.comap (B.fromC.comp (J.i 1)) := by
  let j := B.fromC.comp (J.i 1)
  let a := (sᵥ).intMap π₀
  let E := (B.modπ.comp j).comp (LocalDisc.fromBase F H w (𝓞 F))
  let h := familyDivisionFactor G v w (𝓞 F) 0
  let q := v.asIdeal.absNorm - 1
  have hπ : E (PowerSeries.C a) = 0 := by
    have hpV : (p : w.adicCompletionIntegers H) ≠ 0 := fun hx =>
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
        (by simpa only [map_natCast, map_zero] using congrArg U.emb hx)
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      hpV
      (localUniformizer_irreducible sᵥ _ (canonicalLocalUniformizer_irreducible v))
    have hd := map_dvd (E.comp PowerSeries.C) hk.dvd
    have hp : (p : PreTilt Z.O p) = 0 := CharP.cast_eq_zero _ _
    rw [map_natCast, hp, map_pow, zero_dvd_iff] at hd
    let : IsReduced (PreTilt Z.O p) := TauCeti.isReduced_of_perfectRing (PreTilt Z.O p) p
    exact IsReduced.eq_zero _ ⟨k, hd⟩
  have hδ : B.modπ (j t₀[𝓞 F]) = (B.modπ (j h)) ^ q := by
    have hd : PowerSeries.C a ∣ G.localDivisionFactor v w 1 - PowerSeries.X ^ q := by
      rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
        G.localDivisionFactor_mod_uniformizer sᵥ _ (canonicalLocalUniformizer_irreducible v) 0,
        map_pow, PowerSeries.map_X, pow_zero, one_mul, sub_self]
    have hv := map_dvd E hd
    have hx : G.localDivisionFactor v w 0 = PowerSeries.X := by
      rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
    rw [hπ, map_sub, map_pow, ← hx, zero_dvd_iff, sub_eq_zero] at hv
    exact hv
  have hker : B.θ (j t₀[𝓞 F]) = 0 := by
    rw [← RingHom.mem_ker, B.ker_θ, ← J.first_parameter]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  let z := B.base (WittVector.teichmuller p (B.modπ (j t₀[𝓞 F])))
  have hz : z - j t₀[𝓞 F] ∈ RingHom.ker B.modπ := by
    rw [RingHom.mem_ker, map_sub, B.coeff, WittVector.teichmuller_coeff_zero, sub_self]
  have hz' := map_dvd B.θ (Ideal.mem_span_singleton.mp (B.kernel ▸ hz))
  have hθz : B.θ z = (B.modπ (j t₀[𝓞 F])).untilt := by
    exact (RingHom.congr_fun B.theta_base _).trans (WittVector.fontaineTheta_teichmuller _)
  rw [map_sub, hker, sub_zero, hθz, hδ, map_pow] at hz'
  have hpL : (p : Oₗ) ≠ 0 := fun hx =>
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
      (by simpa only [map_natCast, map_zero] using congrArg (U.emb.comp (sᵥ).intMap) hx)
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hpL
    (canonicalLocalUniformizer_irreducible v)
  have hd := map_dvd (B.θ.comp B.ol) he.dvd
  rw [map_natCast, map_pow] at hd
  have hp := hd.trans (pow_dvd_pow_of_dvd hz' e)
  rw [← pow_mul] at hp
  have hh : j h ∈ B.weakIdeal.radical := by
    refine ⟨q * e, relativeWitt_mem_weakIdeal B _ ?_⟩
    rwa [map_pow, map_pow]
  have hx : j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a)) ∈ B.weakIdeal := by
    apply (show RingHom.ker B.modπ ≤ B.weakIdeal by
      rw [B.kernel]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _)))
    exact RingHom.mem_ker.mpr hπ
  exact Ideal.span_le.mpr (Set.insert_subset_iff.mpr
    ⟨Ideal.le_radical hx, Set.singleton_subset_iff.mpr hh⟩)

end BaseContinuity

/-- Paper: Complete IV.2.8.3.1, p. 437. For R₀=A the original i₁ suffices. -/
theorem familySubstitution_base (B : RelativeWitt L b) :
    ∃ u : FamilySubstitution B (𝓞 F), u.u = B.fromC.comp (J.i 1) := by
  refine ⟨⟨B.fromC.comp (J.i 1), ?_, ?_, ?_⟩, rfl⟩
  · intro m
    have hfg : (familyAdicIdeal U (𝓞 F)).FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      ((Ideal.map_le_iff_le_comap).mpr (baseSubstitution_weak B)) (Ideal.FG.map hfg _)
    refine ⟨k * m, (Ideal.map_le_iff_le_comap).mp ?_⟩
    rw [Ideal.map_pow, pow_mul]
    exact Ideal.pow_right_mono hk m
  · rw [Algebra.ofId_self, LocalDisc.baseChange_id, RingHom.comp_id]
  · rw [RingHom.comp_assoc, J.first_equivariant, ← RingHom.comp_assoc,
      B.extend_φ, RingHom.comp_assoc]

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The composite still
identifies the source with the Frobenius pullback. -/
theorem FamilySubstitution.comp_frob (u : FamilySubstitution B S) (a : R →ₐ[𝓞 F] S) :
    (u.u.comp (LocalDisc.baseChange F H w a)).comp (familyLocalFrobenius G sᵥ R) =
      B.φ.toRingHom.comp (u.u.comp (LocalDisc.baseChange F H w a)) := by
  rw [RingHom.comp_assoc, LocalDisc.baseChange_comp_familyLocalFrobenius,
    ← RingHom.comp_assoc, u.equivariant, RingHom.comp_assoc]


/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Substitutions restrict by composition. -/
theorem FamilySubstitution.restrict (u : FamilySubstitution B S) (a : R →ₐ[𝓞 F] S) :
    ∃ t : FamilySubstitution B R, t.u = u.u.comp (LocalDisc.baseChange F H w a) := by
  have hb : (LocalDisc.baseChange F H w a).comp (LocalDisc.fromBase F H w R) =
      LocalDisc.fromBase F H w S := by
    change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
    rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
  have hi : (familyAdicIdeal U R).map (LocalDisc.baseChange F H w a) = familyAdicIdeal U S := by
    have h (x) := RingHom.congr_fun hb x
    dsimp only [familyAdicIdeal, familyDivisionFactor]
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    exact congrArg₂ (fun x y => Ideal.span {x, y}) (h _) (h _)
  refine ⟨⟨_, ?_, ?_, u.comp_frob a⟩, rfl⟩
  · intro m
    obtain ⟨k, hk⟩ := u.continuous m
    refine ⟨k, ?_⟩
    rw [← Ideal.comap_comap, ← Ideal.map_le_iff_le_comap, Ideal.map_pow, hi]
    exact hk
  · have h : a.comp (Algebra.ofId (𝓞 F) R) = Algebra.ofId (𝓞 F) S :=
      AlgHom.ext (fun x => a.commutes x)
    rw [RingHom.comp_assoc, ← LocalDisc.baseChange_comp, h, u.restriction]

local notation "ι[" Z "]" => algebraMap Aᵢ[Z] (Localization.Away (LegTest.ξ Z))
local notation "φι[" Z "]" => RingHom.comp ι[Z] (RingEquiv.toRingHom φᵢ[Z])
local notation "Dₜ[" R "]" => AdicLocalRing G v w R
local notation "l[" R "," i "]" =>
  legMap G sᵥ R (algebraMap D₀[R] Dₜ[R]) i
local notation "N[" u "," X "]" =>
  PullbackModule (RingHom.comp (FamilySubstitution.u u) (localFamilyDiscMap F H w R))
    (Shtuka.carrier X)
local notation "ΣN[" u "," X "]" => Fin fᵥ → N[u,X]
local notation "ξₗ" => RelativeWitt.base B (LegTest.ξ Z)
local notation "ℓ" => algebraMap (RelativeWitt.PZ B) (Localization.Away ξₗ)
local notation "deg" => v.asIdeal.ramificationIdx ℤ * fᵥ

variable {X : Shtuka.{0,0,0,0} G R r} {a : AdicExtensionAt X v w U.hw}
variable {u : FamilySubstitution B R}

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Base change of α by
u, then cyclic transport. The wrap uses the original α on generators,
after clearing a power of ξ. No global basis of the family is required. -/
structure FamilyCyclic (u : FamilySubstitution B R) (a : AdicExtensionAt X v w U.hw) where
  divides : u.u t₀[R] ∣ ξₗ
  extend : Dₜ[R] →+* Localization.Away ξₗ
  square : extend.comp (algebraMap D₀[R] Dₜ[R]) = (ℓ).comp u.u
  target : PullbackModule l[R,0] X.carrier →ₛₗ[extend] PullbackModule ℓ N[u,X]
  target_tmul (m : X.carrier) : target (PullbackModule.tmul l[R,0] 1 m) =
    PullbackModule.tmul ℓ 1 (PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) 1 m)
  [action : Module Aᵢ[Z] (ΣN[u,X])]
  scalar (s : Aᵢ[Z]) (x : ΣN[u,X]) (i : Fin fᵥ) :
    (s • x) i = B.base (((φᵢ[Z]).symm ^ i.val) s) • x i
  finite : Module.Finite Aᵢ[Z] (ΣN[u,X])
  projective : Module.Projective Aᵢ[Z] (ΣN[u,X])
  rank (q : PrimeSpectrum Aᵢ[Z]) : Module.rankAtStalk (R := Aᵢ[Z]) (ΣN[u,X]) q = r * (deg)
  linear : PullbackModule φι[Z] (ΣN[u,X]) ≃ₗ[Localization.Away Z.ξ]
    PullbackModule ι[Z] (ΣN[u,X])
  next (i j : Fin fᵥ) (h : i.val + 1 = j.val) (x : N[u,X]) :
    linear (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) =
      PullbackModule.tmul ι[Z] 1 (Pi.single j x)
  last (i : Fin fᵥ) (h : i.val + 1 = fᵥ) (s : B.PZ) (m : X.carrier) :
    let x := PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m
    ∃ (k : ℕ) (y : N[u,X]),
      (ℓ ξₗ ^ k * ℓ (B.φ s)) • target (a.adicComp (PullbackModule.tmul l[R,1] 1 m)) =
        PullbackModule.tmul ℓ 1 y ∧
      ι[Z] Z.ξ ^ k • linear (PullbackModule.tmul φι[Z] 1 (Pi.single i x)) =
        PullbackModule.tmul ι[Z] 1 (Pi.single ⟨0, L.positive⟩ y)

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The resulting
Frobenius has rank r[L:ℚ_p] and is invertible off the leg. -/
theorem familyCyclic_exists (u : FamilySubstitution B R) (a : AdicExtensionAt X v w U.hw) :
    Nonempty (FamilyCyclic u a) := by sorry

/-- Paper: Complete IV.2.8.3, p. 437. The rank in the cyclic formula is n = r[L:ℚ_p]. -/
theorem familyCyclic_rank (L : CyclicFactors J) (r : ℕ) :
    letI := L.qpL
    r * (deg) = r * Module.finrank ℚ_[p] (v.adicCompletion F) :=
  congrArg (r * ·) L.degree.symm

section PoleBounds

open Filter

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {z : A}
  {f g : A →+* Localization.Away z}

private theorem eventually_clear_tensor (hf : ∀ a : A, ∃ b, f b = loc[A,z] a)
    (x : PullbackModule f M) :
    ∀ᶠ k : ℕ in atTop, ∃ y : M, loc[A,z] z ^ k • x = PullbackModule.tmul f 1 y := by
  induction x using PullbackModule.inductionOn with
  | tmul s m =>
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj z s
    refine (eventually_ge_atTop n).mono fun k hk => ?_
    obtain ⟨b, hb⟩ := hf (a * z ^ (k - n))
    refine ⟨b • m, ?_⟩
    rw [PullbackModule.smul_tmul, PullbackModule.tmul_smul, one_mul, hb, map_mul,
      map_pow, ← ha, mul_assoc, ← pow_add, Nat.add_sub_of_le hk, mul_comm]
  | add x y hx hy =>
    refine (hx.and hy).mono fun k ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ?_
    exact ⟨a + b, by rw [smul_add, ha, hb, PullbackModule.tmul_add]⟩

private theorem eventually_clear_finite (hM : Module.Finite A M)
    (hf : ∀ a : A, ∃ b, f b = loc[A,z] a) (hg : ∀ a : A, ∃ b, f b = g a)
    (T : M →ₛₗ[g] PullbackModule f M) :
    ∀ᶠ k : ℕ in atTop, ∀ x : M, ∃ y : M, loc[A,z] z ^ k • T x = PullbackModule.tmul f 1 y := by
  obtain ⟨s, hs⟩ := hM.fg_top
  have he : ∀ᶠ k : ℕ in atTop, ∀ x ∈ s, ∃ y : M,
      loc[A,z] z ^ k • T x = PullbackModule.tmul f 1 y :=
    (eventually_all_finset s).mpr fun x _ => eventually_clear_tensor hf (T x)
  refine he.mono fun k hk x => ?_
  have hx : x ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h => exact hk x h
  | zero => exact ⟨0, by rw [map_zero, smul_zero, ← PullbackModule.toBase_apply, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, smul_add, ha, hb, PullbackModule.tmul_add]⟩
  | smul a x _ hx =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨b, hb⟩ := hg a
    exact ⟨b • y, by rw [T.map_smulₛₗ, smul_comm, hy, PullbackModule.smul_tmul,
      PullbackModule.tmul_smul, hb, one_mul, mul_one]⟩

end PoleBounds

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Both directions
are meromorphic with a uniform pole bound on an affinoid. -/
theorem FamilyCyclic.bounded (M : FamilyCyclic u a) :
    letI := M.action
    ∃ k : ℕ, ∀ x : ΣN[u,X],
      (∃ y : ΣN[u,X], ι[Z] Z.ξ ^ k • M.linear (PullbackModule.tmul φι[Z] 1 x) =
        PullbackModule.tmul ι[Z] 1 y) ∧
      (∃ y : ΣN[u,X], ι[Z] Z.ξ ^ k • M.linear.symm (PullbackModule.tmul ι[Z] 1 x) =
        PullbackModule.tmul φι[Z] 1 y) := by
  let := M.action
  have hι (x : Aᵢ[Z]) : ∃ y, ι[Z] y = ι[Z] x := ⟨x, rfl⟩
  have hφ (x : Aᵢ[Z]) : ∃ y, φι[Z] y = ι[Z] x :=
    ⟨(φᵢ[Z]).symm x, congrArg ι[Z] ((φᵢ[Z]).apply_symm_apply x)⟩
  have h := eventually_clear_finite M.finite hι (fun x => ⟨φᵢ[Z] x, rfl⟩)
    (M.linear.toLinearMap.comp (PullbackModule.toBase φι[Z] _))
  have h' := eventually_clear_finite M.finite hφ hφ
    (M.linear.symm.toLinearMap.comp (PullbackModule.toBase ι[Z] _))
  obtain ⟨k, hk, hk'⟩ := (h.and h').exists
  refine ⟨k, fun x => ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
    using And.intro (hk x) (hk' x)

section Analytic

/-- Paper: Complete IV.2.8.3, p. 437. Analytic comparison data. The two
restrictions compare global meromorphic sections on Y with the far-end
germ and the integral germ at the characteristic-p end, respectively.
Both comparisons commute with Frobenius and restrict to the same Witt sections.
The integral germ embeds Frobenius-equivariantly into the Witt vectors
of the characteristic-p boundary.
Deviation: the analytic rings and restrictions are interface parameters. -/
structure EndComparison (Y : LegCurve p) (Z : LegTest p) where
  far : FrobeniusEnd (p := p) φᵢ[Z] Z.ξ
  integral : Type
  [ring : CommRing integral]
  σ : integral ≃+* integral
  near : Localization.Away Z.ξ →+* integral
  frob (x : Aᵢ[Z]) : σ (near (ι[Z] x)) = near (ι[Z] (φᵢ[Z] x))
  etale : integral →+* WittVector p (Localization.Away (Z.ξ.coeff 0))
  etale_inj : Function.Injective etale
  etale_frob (x : integral) (k : ℕ) : (etale (σ x)).coeff k = (etale x).coeff k ^ p
  boundary (x : Aᵢ[Z]) : etale (near (ι[Z] x)) =
    WittVector.map (algebraMap _ (Localization.Away (Z.ξ.coeff 0))) x
  nonunit : ¬ IsUnit (p : integral)
  north : Type
  south : Type
  [ringN : CommRing north]
  [ringS : CommRing south]
  φN : north ≃+* north
  φS : south ≃+* south
  farMap : far.G →+* north
  nearMap : integral →+* south
  toN : Y.M Z →+* north
  toS : Y.M Z →+* south
  injN : Function.Injective toN
  injS : Function.Injective toS
  far_eq : toN.comp (Y.mer Z) = farMap.comp far.ι
  near_eq : toS.comp (Y.mer Z) = nearMap.comp near
  constants : toN.comp (Y.coeff Z) = farMap.comp far.coeff
  far_frob : φN.toRingHom.comp farMap = farMap.comp far.φ.toRingHom
  near_frob : φS.toRingHom.comp nearMap = nearMap.comp σ.toRingHom
  toN_frob : φN.toRingHom.comp toN = toN.comp (Y.φ Z).toRingHom
  toS_frob : φS.toRingHom.comp toS = toS.comp (Y.φ Z).toRingHom

attribute [instance] EndComparison.ring EndComparison.ringN EndComparison.ringS

/-- Paper: Complete IV.2.8.1 and IV.2.8.3, pp. 435, 437–438. Fix both
ends of the curve for all charts. Pullback on tests respects the integral
and far-end Frobenius modules and their comparisons with meromorphic sections. -/
structure LegEndSystem (Y : LegCurve p) where
  comp (Z : LegTest p) : EndComparison Y Z
  pullInt {W Z : LegTest p} (f : LegMap W Z) : (comp Z).integral →+* (comp W).integral
  pullInt_near {W Z : LegTest p} (f : LegMap W Z) (x : Aᵢ[Z]) :
    pullInt f ((comp Z).near (ι[Z] x)) =
      (comp W).near (ι[W] (WittVector.map (PreTilt.map p f.plus) x))
  pullInt_σ {W Z : LegTest p} (f : LegMap W Z) :
    (pullInt f).comp (comp Z).σ.toRingHom = (comp W).σ.toRingHom.comp (pullInt f)
  pullSouth {W Z : LegTest p} (f : LegMap W Z) : (comp Z).south →+* (comp W).south
  pullSouth_toS {W Z : LegTest p} (f : LegMap W Z) :
    (pullSouth f).comp (comp Z).toS = (comp W).toS.comp (Y.pull f)
  pullSouth_near {W Z : LegTest p} (f : LegMap W Z) :
    (pullSouth f).comp (comp Z).nearMap = (comp W).nearMap.comp (pullInt f)
  pullFar {W Z : LegTest p} (f : LegMap W Z) : (comp Z).far.G →+* (comp W).far.G
  pullFar_ι {W Z : LegTest p} (f : LegMap W Z) (x : Aᵢ[Z]) :
    pullFar f ((comp Z).far.ι (ι[Z] x)) =
      (comp W).far.ι (ι[W] (WittVector.map (PreTilt.map p f.plus) x))
  pullFar_φ {W Z : LegTest p} (f : LegMap W Z) :
    (pullFar f).comp (comp Z).far.φ.toRingHom = (comp W).far.φ.toRingHom.comp (pullFar f)
  pullFar_coeff {W Z : LegTest p} (f : LegMap W Z) :
    (pullFar f).comp (comp Z).far.coeff = (comp W).far.coeff
  pullNorth {W Z : LegTest p} (f : LegMap W Z) : (comp Z).north →+* (comp W).north
  pullNorth_toN {W Z : LegTest p} (f : LegMap W Z) :
    (pullNorth f).comp (comp Z).toN = (comp W).toN.comp (Y.pull f)
  pullNorth_far {W Z : LegTest p} (f : LegMap W Z) :
    (pullNorth f).comp (comp Z).farMap = (comp W).farMap.comp (pullFar f)

/-- Paper: Complete IV.2.8.3, p. 437. Both trivializations continued to
the meromorphic locus. At the integral end the frame is horizontal for
ordinary Frobenius. At the other end the chosen identification is with
bφ_p. Their transition is β, on which we impose the bound. -/
structure FramedFamilyCyclic (M : FamilyCyclic u a) (Y : LegCurve p)
    (ES : LegEndSystem Y) (D : ShtukaDatum p (r * (deg))) where
  ρ : letI := M.action
      EndFrame (ES.comp Z).far D M.linear
  T : letI := M.action
      PullbackModule (ES.comp Z).near (PullbackModule ι[Z] (ΣN[u,X])) ≃ₗ[(ES.comp Z).integral]
        (Fin (r * (deg)) → (ES.comp Z).integral)
  horizontal : letI := M.action
               ∀ x : ΣN[u,X],
                 T (PullbackModule.tmul (ES.comp Z).near 1
                   (M.linear (PullbackModule.tmul φι[Z] 1 x))) =
                   fun i => (ES.comp Z).σ (T (PullbackModule.tmul (ES.comp Z).near 1
                     (PullbackModule.tmul ι[Z] 1 x)) i)
  source : letI := M.action
           PullbackModule (Y.mer Z) (PullbackModule ι[Z] (ΣN[u,X])) ≃ₗ[Y.M Z]
             (Fin (r * (deg)) → Y.M Z)
  chart : LocalShtukaChart Y D Z
  south : letI := M.action
          ∀ (x : ΣN[u,X]) i, let y := PullbackModule.tmul ι[Z] 1 x
            (ES.comp Z).toS (source (PullbackModule.tmul (Y.mer Z) 1 y) i) =
              (ES.comp Z).nearMap (T (PullbackModule.tmul (ES.comp Z).near 1 y) i)
  north : letI := M.action
          ∀ (x : ΣN[u,X]) i, let y := PullbackModule.tmul ι[Z] 1 x
            (ES.comp Z).toN ((GeneralLinearGroup.toLin chart.β).toLinearEquiv
              (source (PullbackModule.tmul (Y.mer Z) 1 y)) i) =
              (ES.comp Z).farMap (ρ.frame (PullbackModule.tmul (ES.comp Z).far.ι 1 y) i)

/-- Paper: Complete Proposition IV.2.8.3.1, pp. 437–438. Over any affinoid test Z,
a cyclic family with a far-end framing ρ admits v-locally a horizontal integral
trivialization T, a meromorphic trivialization source, and a descent matrix β
matching ρ (Scholze–Weinstein, Definition 23.1.1 and Proposition 23.3.1).
Imposing BoundedModification on geometric fibres then yields FramedFamilyCyclic. -/
theorem family_framing_vLocal_exists
    (ES : LegEndSystem Y)
    {B : RelativeWitt L b} {X : Shtuka.{0,0,0,0} G R r}
    {a : AdicExtensionAt X v w U.hw} {u : FamilySubstitution B R}
    {D : ShtukaDatum p (r * (deg))}
    (M : FamilyCyclic u a)
    (ρ : letI := M.action; EndFrame (ES.comp Z).far D M.linear) :
    ∃ V : Sieve Z, V ∈ Y.v Z ∧
      ∀ ⦃W : LegTest p⦄ (f : LegMap W Z), V f.arrow →
        ∃ (BW : RelativeWitt L (f.arrow ≫ b.arrow))
          (ψ : B.PZ →+* BW.PZ)
          (uW : FamilySubstitution BW R)
          (MW : FamilyCyclic uW a)
          (ρW : letI := MW.action; EndFrame (ES.comp W).far D MW.linear)
          (T : letI := MW.action
               PullbackModule (ES.comp W).near (PullbackModule ι[W] (ΣN[uW,X])) ≃ₗ[(ES.comp W).integral]
                 (Fin (r * (deg)) → (ES.comp W).integral))
          (source : letI := MW.action
                    PullbackModule (Y.mer W) (PullbackModule ι[W] (ΣN[uW,X])) ≃ₗ[Y.M W]
                      (Fin (r * (deg)) → Y.M W))
          (β : GL (Fin (r * (deg))) (Y.M W)),
          ψ.comp B.base = BW.base.comp (WittVector.map (PreTilt.map p f.plus)) ∧
          ψ.comp B.ol = BW.ol ∧
          ψ.comp B.φ.toRingHom = BW.φ.toRingHom.comp ψ ∧
          uW.u = ψ.comp u.u ∧
          map (Y.coeff W) D.b * map (Y.φ W).toRingHom β = β ∧
          (letI := MW.action
           ∀ x : ΣN[uW,X],
             T (PullbackModule.tmul (ES.comp W).near 1 (MW.linear (PullbackModule.tmul φι[W] 1 x))) =
               fun i => (ES.comp W).σ (T (PullbackModule.tmul (ES.comp W).near 1 (PullbackModule.tmul ι[W] 1 x)) i)) ∧
          (letI := MW.action
           ∀ (x : ΣN[uW,X]) i, let y := PullbackModule.tmul ι[W] 1 x
             (ES.comp W).toS (source (PullbackModule.tmul (Y.mer W) 1 y) i) =
               (ES.comp W).nearMap (T (PullbackModule.tmul (ES.comp W).near 1 y) i)) ∧
          (letI := MW.action
           ∀ (x : ΣN[uW,X]) i, let y := PullbackModule.tmul ι[W] 1 x
             (ES.comp W).toN ((GeneralLinearGroup.toLin β).toLinearEquiv
               (source (PullbackModule.tmul (Y.mer W) 1 y)) i) =
               (ES.comp W).farMap (ρW.frame (PullbackModule.tmul (ES.comp W).far.ι 1 y) i)) ∧
          (letI := M.action; letI := MW.action
           ∀ (i : Fin fᵥ) (s : B.PZ) (m : X.carrier) (j : Fin (r * (deg))),
             let x := PullbackModule.tmul (u.u.comp (localFamilyDiscMap F H w R)) s m
             let xW := PullbackModule.tmul (uW.u.comp (localFamilyDiscMap F H w R)) (ψ s) m
             ρW.frame (PullbackModule.tmul (ES.comp W).far.ι 1 (PullbackModule.tmul ι[W] 1 (Pi.single i xW))) j =
               ES.pullFar f (ρ.frame (PullbackModule.tmul (ES.comp Z).far.ι 1 (PullbackModule.tmul ι[Z] 1 (Pi.single i x))) j)) := by
  sorry

end Analytic


section Moduli

variable {D' : ShtukaDatum p (r * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ))}
variable {ES : LegEndSystem Y}

/-- Paper: Complete IV.2.8.3, p. 437. A chart of Tᵃᵈ_{w,b,μ}(R₀).
The adic extension is only at w. The tail framing, taken as a germ, and
the bound belong to the data. The integral basis will be forgotten. -/
structure AdicFrame (C : PeriodPoint P) (L : CyclicFactors J) (Y : LegCurve p)
    (ES : LegEndSystem Y) (D : ShtukaDatum p (r * (deg)))
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] (Z : LegTest p) where
  b : LegMap Z C.test
  B : RelativeWitt L b
  X : Shtuka.{0,0,0,0} G R r
  a : AdicExtensionAt X v w U.hw
  u : FamilySubstitution B R
  M : FamilyCyclic u a
  framed : FramedFamilyCyclic M Y ES D

/-- Paper: Complete IV.2.8.3, p. 438. The meromorphic coordinates of
the generators in the transported summands, in the source frame. -/
@[expose] def AdicFrame.column (z : AdicFrame C L Y ES D' R Z)
    (i : Fin fᵥ) (s : z.B.PZ) (m : z.X.carrier) : Fin (r * (deg)) → Y.M Z :=
  letI := z.M.action
  let x := PullbackModule.tmul (z.u.u.comp (localFamilyDiscMap F H w R)) s m
  z.framed.source (PullbackModule.tmul (Y.mer Z) 1
    (PullbackModule.tmul ι[Z] 1 (Pi.single i x)))

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. A comparison under
change of parameters and test. Extend the actual adic comparison, intertwine
the substitutions, and transport both frames on generators, allowing an
integral change of basis on the source. -/
structure AdicTransport (ES : LegEndSystem Y) (t : R →ₐ[𝓞 F] S) (f : LegMap W Z)
    (y : AdicFrame C L Y ES D' S W) (z : AdicFrame C L Y ES D' R Z) where
  over : y.b.arrow = f.arrow ≫ z.b.arrow
  ψ : z.B.PZ →+* y.B.PZ
  base : ψ.comp z.B.base = y.B.base.comp (WittVector.map (PreTilt.map p f.plus))
  coeff : ψ.comp z.B.ol = y.B.ol
  frob : ψ.comp z.B.φ.toRingHom = y.B.φ.toRingHom.comp ψ
  evaluate : ψ.comp z.u.u = y.u.u.comp (LocalDisc.baseChange F H w t)
  e : ShtukaEquiv ((Shtuka.pullback G t r).obj z.X) y.X
  adic : (AdicShtuka.pullbackComp G t U.hw z.a.adicComp).trans
      (PullbackModule.mapEquiv l[S,0] e.toLinearEquiv) =
    (PullbackModule.mapEquiv l[S,1] e.toLinearEquiv).trans y.a.adicComp
  k : GL (Fin (r * (deg))) (Y.M W)
  integral (V : LegTest p) (h : V.Geometric) (j : LegMap V W) :
    ∃ m : GL (Fin (r * (deg))) ℤ_[p],
      map ((Y.expand V).comp (Y.pull j)) k = map ((algebraMap V.R V.K).comp V.zp) m
  frames (i : Fin fᵥ) (s : z.B.PZ) (x : z.X.carrier) :
    let x' := e.toLinearEquiv (PullbackModule.tmul (GlobalDisc.baseChange F H t) 1 x)
    y.column i (ψ s) x' = (GeneralLinearGroup.toLin k).toLinearEquiv (Y.pull f ∘ z.column i s x) ∧
    (GeneralLinearGroup.toLin y.framed.chart.β).toLinearEquiv (y.column i (ψ s) x') =
      Y.pull f ∘ (GeneralLinearGroup.toLin z.framed.chart.β).toLinearEquiv (z.column i s x)

/-- Paper: Complete IV.2.8.3, p. 437. The framed functor on tests over C,
with v-descent and the parameter ring held fixed. -/
@[expose] def adicLegFunctor (C : PeriodPoint P) (L : CyclicFactors J)
    (Y : LegCurve p) (ES : LegEndSystem Y) (D : ShtukaDatum p (r * (deg)))
    (R : Type) [CommRing R] [Algebra (𝓞 F) R] : LegCharts C.test where
  obj := AdicFrame C L Y ES D R
  base z := z.b.arrow
  relates f y z := Nonempty (AdicTransport ES (AlgHom.id (𝓞 F) R) f y z)
  over h := h.some.over

variable {K' : TateLevel p (r * (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ))}

section FrameComparison

private theorem frameColumns_ext {A B C E Q M I : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing E] [CommRing Q]
    [AddCommGroup M] [Module A M] [Fintype I] [DecidableEq I]
    {a : A →+* B} [Module C (I → PullbackModule a M)] {c : C →+* E} {e : E →+* Q}
    {Q' : Type*} [CommRing Q'] {d : Q →+* Q'}
    {V' : Type*} [AddCommGroup V'] [Module Q' V']
    {F G : PullbackModule e (PullbackModule c (I → PullbackModule a M)) →ₛₗ[d] V'}
    (h : ∀ i s m, F (PullbackModule.tmul e 1 (PullbackModule.tmul c 1 (Pi.single i
      (PullbackModule.tmul a s m)))) = G (PullbackModule.tmul e 1 (PullbackModule.tmul c 1
      (Pi.single i (PullbackModule.tmul a s m))))) : F = G := by
  let : RingHomCompTriple e d (d.comp e) := ⟨rfl⟩
  let : RingHomCompTriple c (d.comp e) ((d.comp e).comp c) := ⟨rfl⟩
  let Fc := F.comp (PullbackModule.toBase e _)
  let Gc := G.comp (PullbackModule.toBase e _)
  let Fa := Fc.comp (PullbackModule.toBase c _)
  let Ga := Gc.comp (PullbackModule.toBase c _)
  have hs (i : I) (x : PullbackModule a M) : Fa (Pi.single i x) = Ga (Pi.single i x) := by
    induction x using PullbackModule.inductionOn with
    | tmul s m =>
      simpa only [Fa, Ga, Fc, Gc, LinearMap.comp_apply, PullbackModule.toBase_apply] using h i s m
    | add x y hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]
  have ha : Fa = Ga := by
    apply LinearMap.ext
    intro x
    calc
      Fa x = Fa (∑ i, Pi.single i (x i)) := congrArg Fa (Finset.univ_sum_single x).symm
      _ = Ga (∑ i, Pi.single i (x i)) := by simp only [map_sum, hs]
      _ = Ga x := congrArg Ga (Finset.univ_sum_single x)
  have hc : Fc = Gc := by
    apply PullbackModule.semilinear_ext
    intro x
    simpa only [Fa, Ga, LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun ha x
  apply PullbackModule.semilinear_ext
  intro x
  simpa only [Fc, Gc, LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun hc x

private def pullVector {A B I : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (I → A) →ₛₗ[f] (I → B) where
  toFun x := f ∘ x
  map_add' x y := funext fun i => f.map_add (x i) (y i)
  map_smul' s x := funext fun i => f.map_mul s (x i)

private theorem pullVector_matrix {A B I : Type*} [CommRing A] [CommRing B] [Fintype I]
    [DecidableEq I] (f : A →+* B) (β : GL I A) (x : I → A) :
    pullVector f ((GeneralLinearGroup.toLin β).toLinearEquiv x) =
      (GeneralLinearGroup.toLin (map f β)).toLinearEquiv (pullVector f x) :=
  funext fun i => f.map_mulVec (β : Matrix I I A) x i

private theorem mapMatrix_comp {A B C I : Type*} [CommRing A] [CommRing B] [CommRing C] [Fintype I]
    [DecidableEq I] (f : A →+* B) (g : B →+* C) (β : GL I A) :
    map g (map f β) = map (g.comp f) β := rfl

private theorem transport_matrix {t : R →ₐ[𝓞 F] S} {f : LegMap W Z}
    {y : AdicFrame C L Y ES D' S W} {z : AdicFrame C L Y ES D' R Z}
    (h : AdicTransport ES t f y z) :
    map (Y.pull f) z.framed.chart.β = y.framed.chart.β * h.k := by
  let := z.M.action
  let act (β : GL (Fin (r * (deg))) (Y.M W)) := (GeneralLinearGroup.toLin β).toLinearEquiv
  let F := (act (map (Y.pull f) z.framed.chart.β)).toLinearMap.comp
    ((pullVector (Y.pull f)).comp z.framed.source.toLinearMap)
  let G := (act (y.framed.chart.β * h.k)).toLinearMap.comp
    ((pullVector (Y.pull f)).comp z.framed.source.toLinearMap)
  have he : F = G := by
    apply frameColumns_ext
    intro i s m
    obtain ⟨h₁, h₂⟩ := h.frames i s m
    have hmul (x : Fin (r * (deg)) → Y.M W) :
        act (y.framed.chart.β * h.k) x = act y.framed.chart.β (act h.k x) := by
      dsimp only [act]
      rw [map_mul, LinearMap.GeneralLinearGroup.toLinearEquiv_mul]
      rfl
    change act (map (Y.pull f) z.framed.chart.β) (pullVector (Y.pull f) (z.column i s m)) =
      act (y.framed.chart.β * h.k) (pullVector (Y.pull f) (z.column i s m))
    rw [← pullVector_matrix, hmul]
    exact h₂.symm.trans (congrArg (act y.framed.chart.β) h₁)
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : Fin (r * (deg)) → Y.M Z := Pi.single j 1
  have hx : pullVector (Y.pull f) x = Pi.single j 1 := by
    ext i
    change Y.pull f (x i) = (Pi.single j 1 : Fin (r * (deg)) → Y.M W) i
    by_cases hi : i = j
    · subst i
      simp only [x, Pi.single_eq_same, map_one]
    · simp only [x, Pi.single_eq_of_ne hi, map_zero]
  have hvec : act (map (Y.pull f) z.framed.chart.β) (pullVector (Y.pull f) x) =
      act (y.framed.chart.β * h.k) (pullVector (Y.pull f) x) := by
    obtain ⟨m, hm⟩ := z.framed.source.surjective x
    rw [← hm]
    exact DFunLike.congr_fun he m
  rw [hx] at hvec
  exact hvec

end FrameComparison

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The transported frames
give the same point after pullback. The columns range over all ramified
scalars in each summand. -/
theorem AdicTransport.point (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤)
    {t : R →ₐ[𝓞 F] S} {f : LegMap W Z} {y : AdicFrame C L Y ES D' S W}
    {z : AdicFrame C L Y ES D' R Z} (h : AdicTransport ES t f y z) :
    T.sht.obj.map f.arrow.op (T.point z.framed.chart) = T.point y.framed.chart := by
  let pullβ := map (Y.pull f) z.framed.chart.β
  have hd : map (Y.coeff W) D'.b * map (Y.φ W).toRingHom pullβ = pullβ := by
    have hβ := congrArg (map (Y.pull f)) z.framed.chart.descent
    rw [map_mul, mapMatrix_comp, Y.pull_coeff, mapMatrix_comp, Y.pull_φ] at hβ
    exact hβ
  have hb : BoundedModification (Z := W) (map (Y.expand W) pullβ) D'.μ := by
    intro V hV l
    let lf : LegMap V Z := l.arrow ≫ f.arrow
    obtain ⟨a, A, B, ha, hβ⟩ := z.framed.chart.bound V hV lf
    have hp : lf.punct = l.punct.comp f.punct := rfl
    refine ⟨a, A, B, ha, ?_⟩
    dsimp only [pullβ]
    rw [mapMatrix_comp (Y.expand W) l.punct,
      mapMatrix_comp (Y.pull f) (l.punct.comp (Y.expand W)), RingHom.comp_assoc, Y.pull_expand]
    rw [mapMatrix_comp (Y.expand Z) lf.punct, hp, RingHom.comp_assoc] at hβ
    exact hβ
  let zW : LocalShtukaChart Y D' W := ⟨pullβ, hd, hb⟩
  rw [T.natural f zW z.framed.chart rfl, T.orbit]
  intro V hV l
  obtain ⟨k, hk⟩ := h.integral V hV l
  refine ⟨⟨k, by rw [full]; exact Subgroup.mem_top _⟩, ?_⟩
  have hβ : zW.β = y.framed.chart.β * h.k := transport_matrix h
  rw [hβ, map_mul, hk]

/-- Paper: Complete Proposition IV.2.8.3.1 (sht:adicmap), p. 438. The
bounded modification of the cyclic Frobenius gives the natural map at full
integral level, over the unchanged untilt. -/
theorem adic_specializes (C : PeriodPoint P) (L : CyclicFactors J)
    (ES : LegEndSystem Y) (R : Type) [CommRing R] [Algebra (𝓞 F) R]
    (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤) :
    ∃ sp : LegMapOver (adicLegFunctor C L Y ES D' R) T.sht,
      ∀ Z (z : AdicFrame C L Y ES D' R Z), sp.app z = T.point z.framed.chart :=
  ⟨⟨fun {Z} (z : AdicFrame C L Y ES D' R Z) => T.point z.framed.chart,
    fun {_ _} _ _ _ h => AdicTransport.point T full h.some⟩, fun _ _ => rfl⟩

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. The adic specialization map. -/
def adicSpecialization (C : PeriodPoint P) (L : CyclicFactors J)
    (ES : LegEndSystem Y) (R : Type) [CommRing R] [Algebra (𝓞 F) R]
    (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤) :
    LegMapOver (adicLegFunctor C L Y ES D' R) T.sht := (adic_specializes C L ES R T full).choose

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. Specialization in the given frames. -/
theorem adicSpecialization_apply (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤)
    (z : AdicFrame C L Y ES D' R Z) :
    (adicSpecialization C L ES R T full).app z = T.point z.framed.chart :=
  (adic_specializes C L ES R T full).choose_spec Z z

/-- Paper: Complete Proposition IV.2.8.3.1, p. 438. A substitution over
S extending the original one gives the transported family and framing. -/
theorem adic_change_exists (t : R →ₐ[𝓞 F] S) (z : AdicFrame C L Y ES D' R Z)
    (u : FamilySubstitution z.B S) (h : z.u.u = u.u.comp (LocalDisc.baseChange F H w t)) :
    ∃ (X' : Shtuka.{0,0,0,0} G S r) (a' : AdicExtensionAt X' v w U.hw)
      (M' : FamilyCyclic u a') (F' : FramedFamilyCyclic M' Y ES D'),
      Nonempty (AdicTransport ES t (𝟙 Z) (AdicFrame.mk z.b z.B X' a' u M' F') z) := by sorry

/-- Paper: Complete Proposition IV.2.8.3.1 (sht:adicsp), p. 438. The map
commutes with parameter change and composition of substitutions, including
simultaneous pullback in the perfectoid test. -/
theorem adic_specializes_change (T : LocalShtukaSpace Y D' K') (full : K'.K = ⊤)
    {t : R →ₐ[𝓞 F] S} {f : LegMap W Z} {y : AdicFrame C L Y ES D' S W}
    {z : AdicFrame C L Y ES D' R Z} (h : AdicTransport ES t f y z) :
    T.sht.obj.map f.arrow.op ((adicSpecialization C L ES R T full).app z) =
      (adicSpecialization C L ES S T full).app y := by
  rw [adicSpecialization_apply, adicSpecialization_apply]
  exact h.point T full

end Moduli

end Masullo.PartIV.Shtukas
