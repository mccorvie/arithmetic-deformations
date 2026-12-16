module

public import Masullo.PartIV.Chapter2.ModularCurveCompletion
public import Masullo.PartIV.Chapter2.HarderNarasimhan
public import Masullo.PartIV.Chapter2.LubinTateCohomology
import Masullo.PartIV.Chapter2.ShimuraVarieties_Imports

/-! Complete §IV.2.9, pp. 438–441, and Summary, p. 441 (TeX 39007–39051).
The first-divisor flag construction and the adic construction are distinct. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Opposite
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n d : ℕ} [Fact p.Prime]
local notation "𝕜[" r "]" => AlgebraicClosure (ZMod r)
local notation "W₀[" r "]" => WittVector r 𝕜[r]
local notation "Q₀[" r "]" => FractionRing W₀[r]
local notation "ℤ₀" => 𝓞 ℚ
local notation "S₀" => GlobalDisc ℚ ℚ ℤ₀

/-- Paper: Complete Summary, p. 441. The first two discs above the
origin use the same parameter at ζₚ. The correction there occurs
with opposite signs, and summing over all divisors leaves the origin.
Deviation: E-056. The summary's q=1+h uses the negative of the
parameter of III.1.2.2.5. -/
theorem summary_cancellation {M : MultiplicativeBase} (ℓ : FirstDivision M p)
    (X : Shtuka.{0,0,0,0} M.G ℤ₀ n) (hf : HasFiniteSupport X) (U V : StableSubspace X) :
    let A := U.toSubmodule
    let B := V.toSubmodule
    let c := saturationCorrection X A B ℓ.hw
    let δ := fun j => rawSubspaceLocalDegree X (A ⊔ B) ℓ.hw j +
      rawSubspaceLocalDegree X (A ⊓ B) ℓ.hw j - rawSubspaceLocalDegree X A ℓ.hw j -
        rawSubspaceLocalDegree X B ℓ.hw j
    let q := 1 + ℓ.cyclo.h
    IsPrimitiveRoot (ℓ.leg.tower.ι 1 q) p ∧
      (ℓ.leg.tower.ι 2 q) ^ p = ℓ.leg.tower.ι 1 q ∧
      δ 0 = (c 0 : ℤ) - c 1 ∧ δ 1 = (c 1 : ℤ) - c 2 ∧
      (∑ᶠ j, δ j) = (c 0 : ℤ) ∧
      ∀ wt (h : ∀ w, 0 ≤ wt w),
        (hnRankDegree X hf wt h).IsHNSeries (hnFiltration X hf wt h) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, fun wt h => (hnFiltration_spec X hf wt h).2.2⟩
  · simpa only [pow_one] using ℓ.cyclo.primitive 1
  · let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
    let := ℓ.P.complete
    rw [← ℓ.cyclo.untilt 2, ← ℓ.cyclo.untilt 1]
    simpa only [pow_two, pow_one, Function.iterate_one, RingAut.mul_apply] using
      PreTilt.untilt_iterate_frobeniusEquiv_symm_pow
        ((frobeniusEquiv _ p).symm ℓ.cyclo.roots) 1
  · exact cancellation_at_divisor X ℓ.hw 0 (U.isStable _ _ ℓ.hw 0) (V.isStable _ _ ℓ.hw 0)
  · exact cancellation_at_divisor X ℓ.hw 1 (U.isStable _ _ ℓ.hw 1) (V.isStable _ _ ℓ.hw 1)
  · exact telescoping_sum_eq_origin_correction X ℓ.hw (U.isStable _ _ ℓ.hw) (V.isStable _ _ ℓ.hw)

/-- Paper: Complete Summary, p. 441. Test cancellation with a nonzero
interior correction and the two nontrivial adjacent Hodge types. -/
theorem summary_cancellation_witness :
    ∃ (M : MultiplicativeBase) (ℓ : FirstDivision M 2)
      (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (U V : StableSubspace X),
      let c := saturationCorrection X U.toSubmodule V.toSubmodule ℓ.hw
      HasFiniteSupport X ∧ U ≠ V ∧ c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 0 ∧
        hodgeType X ℓ.hw 0 = ![1,0] ∧ hodgeType X ℓ.hw 1 = ![0,-1] := by sorry

section Planes
variable {M : MultiplicativeBase} {ℓ : FirstDivision M p}
local notation "disc[" l "]" => DivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "t[" l "]" => divisionFactorDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "q[" l "]" => toDivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1 (1 + CyclotomicPoints.h (FirstDivision.cyclo l))

/-- Paper: Complete Summary, p. 441. Both flags are realized over ℤ
on a free plane. They have the same elementary divisors and different
reductions. Simultaneous choices are recorded in simultaneous_reductions.
Deviation: E-056, the second parameter is q=1−h in the canonical model. -/
theorem summary_planes (hp : 2 < p) (U : ShimuraUntilt ℓ) (S : SWClassification U) :
    let ζ := U.cyclotomic (ℓ.k.red q[ℓ])
    S.Ordinary (shimuraLine 0) ∧ S.Supersingular (shimuraLine ζ) ∧
    ∀ i : Bool, let a := if i then q[ℓ] else 0
                let V := shimuraLine (U.cyclotomic (ℓ.k.red a))
                FlagDefinedOver U.cyclotomic V ∧ (FlagDefinedOver U.rational V ↔ i = false) ∧
                ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier)
                  (y : ShimuraPoint ℓ 2), PlaneEdge ℓ a (X := X) e ∧
                  hodgeType X ℓ.hw 0 = ![1,0] ∧ y.U = U ∧ y.FromIntegral X ∧
                  y.flag = shimuraLine (y.U.cyclotomic (ℓ.k.red a)) := by
  obtain ⟨_, hcycloZero, hcycloQ, hratZero, hratQ, hord, hss⟩ := zero_and_q hp S
  refine ⟨hord, hss, fun i => ?_⟩
  let a := if i then q[ℓ] else 0
  obtain ⟨X, e, he, _⟩ := firstPlane_exists ℓ a
  obtain ⟨b⟩ := hodgeReduction_exists ℓ.k X
  obtain ⟨y, hy, _, hint, hflag⟩ := firstPlane_specializes U a X e he
  refine ⟨?_, ?_, X, e, y, he, (firstPlane_filtration a X e he b).1, hy, hint, hflag⟩
  · cases i
    · simpa only [Bool.false_eq_true, ite_false, map_zero] using hcycloZero
    · simpa only [ite_true] using hcycloQ
  · cases i
    · simpa only [Bool.false_eq_true, ite_false, map_zero, iff_true] using hratZero
    · simpa only [ite_true, Bool.true_eq_false, iff_false] using hratQ
end Planes

section Cohomology
open AlgebraicGeometry Limits Masullo.ADII.Scholze Masullo.ADII.Higher
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {C : DeformedDeRhamAlgebraModel G} (P : StructureComparisons G C)
variable (X : (smoothBSchemes H).FullSubcategory) (i : ℕ)
local notation "S" => PowerSeries (𝓞 H)
local notation "KX" => structureComplex G C X
local notation "Mi" => coh (A := S) KX (i : ℤ)

/-- Paper: Complete Summary, p. 441. On a smooth proper scheme, with
finiteness through i+2 and projectivity in degree i, de Rham dimension
at the origin bounds the rank above and the geometric étale fixed
vectors bound it below. The Frobenius therefore has full rank. -/
theorem summary_cohomology_rank (h : IsProper X.obj.hom) (hf : finiteThrough KX i)
    (hp : Module.Projective S Mi) (x : PlaceIndex F H) :
    let B := P.period X h x
    let W := B.A.toWittDVR
    let A := x.w.adicCompletionIntegers H
    let L := x.w.adicCompletion H
    let R := PullbackModule (x.w.adicCompletionIntegers H).subtype
      (coh (A := A) ((derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := A))).obj
        (localCompletion (g := g) x KX)) i)
    Module.Finite L R ∧
      Module.finrank S Mi ≤ Module.finrank L R ∧
      Module.finrank L R = geometricBetti B.etale i ∧
      geometricBetti B.etale i = fixedRank W (B.action i) ∧
      fixedRank W (B.action i) = reducedRank W (B.action i) ∧
      reducedRank W (B.action i) = Module.finrank S Mi ∧
      ∀ j, Function.Bijective (PullbackModule.map (punctureMap G x j)
        (linearizeCoh (directImagePsi G P X i x h hf))) := by
  obtain ⟨hfinite, hdeRham⟩ := rankUpper_origin G P X i x h hf
  obtain ⟨hbetti, hfixed, hreduced⟩ := rankLower G P X i x h hf hp
  have hupper := rankUpper G P X i x h hf
  have hrank := hupper.trans hbetti.le
  exact ⟨hfinite, hupper.trans hdeRham.ge, hdeRham, hbetti,
    le_antisymm hfixed (hreduced.trans hrank), le_antisymm hreduced (hrank.trans hfixed),
    directImage_edge G P X i x h hf hp⟩

/-- Paper: Complete Summary, p. 441. Theorem IV.2.5.3.1 and Corollary
IV.2.5.4.2 applied to a higher direct image evaluated at a point. -/
theorem summary_crystal_shtuka (A : FamilyAtPoint G C i)
    (hf : finiteThrough (structureComplex G C A.fibre) i)
    (hp : Module.Projective S (coh (structureComplex G C A.fibre) i)) :
    let M := coh (structureComplex G C A.fibre) i
    ∃ T : ShtukaOn G M (Module.finrank S M),
      InducesEdges G T.Y T.e (fun x => directImagePsi G P A.fibre i x (A.proper_fibre G) hf) ∧
      ∀ x, Module.finrank S M = geometricBetti (P.period A.fibre (A.proper_fibre G) x).etale i :=
  by
    obtain ⟨T, hT⟩ := relative_shtuka G P A hf hp
    exact ⟨T, hT, fun x => directImage_rank G P A.fibre i x (A.proper_fibre G) hf hp⟩

/-- Paper: Complete Summary, p. 441. Nonzero cohomological test on
the identity family in degree zero. -/
theorem summary_crystal_witness :
    ∃ (C : DeformedDeRhamAlgebraModel G) (P : StructureComparisons G C)
      (A : FamilyAtPoint G C 0) (x : PlaceIndex F H),
      let K := structureComplex G C A.fibre
      let B := P.period A.fibre (A.proper_fibre G) x
      IsIso A.f.hom.left ∧ IsProper A.fibre.obj.hom ∧ Module.Projective S (coh K 0) ∧
      Module.finrank S (coh K 0) = 1 ∧ fixedRank B.A.toWittDVR (B.action 0) = 1 ∧
      ∃ (hf : finiteThrough K 0) (T : ShtukaOn G (coh K 0) 1),
        InducesEdges G T.Y T.e (fun w => directImagePsi G P A.fibre 0 w (A.proper_fibre G) hf) :=
  by
    obtain ⟨C, P, A, hiso, _, hproper, _, _, ⟨e⟩, _, _, hf, T, hT⟩ := pointCrystal_witness G
    have habove : 1 < (Ideal.span {(2 : 𝓞 H)}).absNorm := by
      rw [show (2 : 𝓞 H) = ((2 : ℕ) : 𝓞 H) from rfl, Ideal.absNorm_span_natCast]
      exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Module.finrank_pos.ne' :
        Module.finrank ℤ (𝓞 H) ≠ 0)
    obtain ⟨I, hI, htwo⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 H)})
      (Ideal.absNorm_eq_one_iff.not.mp habove.ne')
    let w : HeightOneSpectrum (𝓞 H) := ⟨I, hI.isPrime, by
      intro hbot
      have hmem : (2 : 𝓞 H) ∈ I := htwo (Ideal.mem_span_singleton_self _)
      rw [hbot, Ideal.mem_bot] at hmem
      exact two_ne_zero hmem⟩
    let x : PlaceIndex F H := ⟨placeBelow F H w, w, liesOver_placeBelow F H w⟩
    have hp := Module.Projective.of_equiv e.symm
    have hrank := e.finrank_eq.trans (Module.finrank_self S)
    have hbetti := directImage_rank G P A.fibre 0 x (A.proper_fibre G) hf hp
    have hfixed := (rankLower G P A.fibre 0 x (A.proper_fibre G) hf hp).1
    exact ⟨C, P, A, x, hiso, hproper, hp, hrank, hfixed.symm.trans (hbetti.symm.trans hrank),
      hf, T, hT⟩
end Cohomology

section Adic
variable {M : MultiplicativeBase} (ℓ : FirstDivision M p)
local notation "Dₚ" => LocalDisc ℚ ℚ ℓ.v ℤ₀
local notation "Dₜ" => AdicLocalRing M.G ℓ.v ℓ.v ℤ₀
local notation "tₚ" => familyDivisionFactor M.G ℓ.v ℓ.v ℤ₀ 1
local notation "δ" => IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := Dₜ) tₚ)
local notation "J₁" => ℓ.leg.J
local notation "i₁" => PeriodEvaluation.i J₁ 1
local notation "ι" => algebraMap ℓ.leg.J.W.P (Localization.Away (i₁ tₚ))

local notation "rank₁" => 1 * (ℓ.v.asIdeal.ramificationIdx ℤ * ℓ.v.asIdeal.inertiaDeg ℤ)

/-- Paper: Complete Summary, p. 441. Joint test of the adic and cyclic
constructions on the Tate line. The single comparison is used at all
higher divisors. The bound, residue isocrystal and framing enter before
taking the point, including on the cover of family_framing_vLocal_exists.
Deviation: E-056. We substitute in q=1−h, equivalently 1+cyclo.h. -/
theorem summary_adic_line :
    let A := Matrix.diagonal (fun _ : Fin 1 => δ⁻¹.val)
    ∃ (D : ShtukaDatum p 1) (X : AdicMatrixExample ℓ A D)
      (Y : LegCurve p) (ES : LegEndSystem Y)
      (D' : ShtukaDatum p (rank₁)) (K : TateLevel p (rank₁))
      (T : LocalShtukaSpace Y D' K) (full : K.K = ⊤)
      (z : AdicFrame ℓ.C X.factors Y ES D' ℤ₀ ℓ.C.test),
      letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
      let V := (family_framing_vLocal_exists ES z.M z.framed.ρ).choose
      z.X = X.X ∧ z.b.arrow = 𝟙 ℓ.C.test ∧ z.u.u = z.B.fromC.comp (i₁) ∧
      i₁ (1 + ℓ.cyclo.h) = ℓ.leg.J.W.base (ℓ.P.witt.symm (WittVector.teichmuller p
        ((frobeniusEquiv _ p).symm ℓ.cyclo.roots))) ∧
      D.b.val 0 0 = (p : Q₀[p])⁻¹ ∧ D'.HasDegree 1 ∧ D'.μ = (fun _ => 1) ∧
      D'.Newton (fun _ => -1) ∧ D'.ShimuraAdmissible ∧
      Nonempty (CyclicComparison ℓ.C Y ES X.cyclic) ∧ V ∈ Y.v ℓ.C.test ∧
      (adicSpecialization ℓ.C X.factors ES ℤ₀ T full).app z = T.point z.framed.chart ∧
      map (Y.expand ℓ.C.test) z.framed.chart.β ≠ 1 ∧
      ∃ i s m, z.column i s m ≠ 0 := by sorry
end Adic

/-- Paper: Complete Summary, p. 441. At a chosen point of the modular
curve, the marked p-divisible group determines the marked deformation
with prime-to-p level. In particular every class is realized uniquely. -/
theorem summary_modular_curve (x : ModularPoint p) (R : ShimuraArtin p) (T : MarkedBT x R) :
    ∃ P : ModularDeformationComparison x, ∃! z,
      P.serreTate R (P.forget R z) = Quot.mk _ T := by
  obtain ⟨P⟩ := modular_curve_completion x
  let e := (P.forget R).trans (P.serreTate R)
  exact ⟨P, e.symm (Quot.mk _ T), e.apply_symm_apply _, fun _ h =>
    e.injective (h.trans (e.apply_symm_apply _).symm)⟩

end Masullo.PartIV.Shtukas
