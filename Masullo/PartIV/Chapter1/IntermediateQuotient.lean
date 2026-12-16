module

public import Masullo.PartIV.Chapter1.IntermediateQuotientAnnuli
public import Masullo.PartIV.Chapter1.IntermediateQuotientWitnesses
import Masullo.PartIV.Chapter1.IntermediateQuotient_Imports

/-! Complete §IV.1.8 (2026-12-13), the intermediate quotient, pp. 397–401. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)

/-!
Theorem IV.1.8.1.1 is `intermediate` in IntermediateQuotientGroups.
IntermediateQuotientGeometry and IntermediateQuotientActions give
`ainter`, `unitlemma` and `unitformula`. IntermediateQuotientStages
identifies the finite stages and their inverse limit. See
IntermediateQuotientProjections for `intermaps`,
IntermediateQuotientSpecialization for `interspec`, and
IntermediateQuotientCompletion and IntermediateQuotientImages for
`decomposition`, the six rows of (IV.1.8.5.2) and `continuous_formula`.
The joint input in `rational_input` also applies to the tests below.
-/

variable {A : ClosureData D} (p : Points M A) (e : Pinned p) (b : Above A)

section

private theorem moving_geometric_loop :
    ∃ x : Aut (fiber p.pc), thetaY p .geom (rightPi p.pc x) ≠ 1 ∧ scalar p.pc x ≠ 1 := by
  obtain ⟨N, _, γ, _, _, hγ, _⟩ := scalarSheet_example p
  obtain ⟨x, hx⟩ := right_surjective p .geom γ
  have hm : thetaY p .geom (rightPi p.pc x) ≠ 1 := by
    have hx' : rightPi p.pc x = γ := hx
    rw [hx']
    exact fun h => hγ (congrArg (fun t : Hat Eˣ => t.val N) h)
  refine ⟨x, hm, fun h => hm ?_⟩
  exact (compatibility p .geom x).trans
    ((congrArg (lambdaV F D.v) h).trans (map_one (lambdaV F D.v)))

-- A lift of the class of −1 cannot itself be an involution, so its square
-- is a nonidentity element of the kernel of topological abelianization.
private theorem closed_commutator_has_nonidentity (e : Pinned p) :
    ∃ σ : GE, σ ∈ (commutator GE).topologicalClosure ∧ σ ≠ 1 := by
  let := Field.absoluteGaloisGroup.commutator_closure_isNormal E
  let f := QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup E)).topologicalClosure
  let t := (thetaAb e.toCoordinates).symm (eta Eˣ (-1))
  have ht : orderOf t = 2 :=
    ((thetaAb e.toCoordinates).symm.toMulEquiv.orderOf_eq _).trans (local_minus_one_order D)
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk'_surjective _ t
  have hσo : orderOf (f σ) = 2 := by rw [show f σ = t from hσ, ht]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hsq, hne⟩ := orderOf_eq_prime_iff.mp hσo
  refine ⟨σ ^ 2, QuotientGroup.eq_one_iff _ |>.mp ((map_pow f σ 2).trans hsq), ?_⟩
  intro h
  apply no_involution D σ
  exact orderOf_eq_prime h (fun he => hne (he ▸ map_one f))

end

/-- The geometric comparison simultaneously detects a nontrivial scalar
and a nonidentity loop in the closed commutator. Specialization preserves
both, and the second loop is killed by the global map. -/
theorem geometric_example :
    ∃ (x y : Aut (fiber p.pc)) (z : geometricGroup e.toCoordinates),
      z.val = (e.overC (rightPi p.pc x), scalar p.pc x) ∧
      geometricCharacter e.toCoordinates z.val.1 ≠ 1 ∧
      (leftPi b.reduction p .geom x).2 ≠ 1 ∧
      leftPi b.reduction p .bar (geomSpec p x) = leftPi b.reduction p .geom x ∧
      leftPi b.reduction p .geom y = 1 ∧ e.overC (rightPi p.pc y) ≠ 1 ∧
      e.overC (rightPi p.pc y) ∈ (commutator GE).topologicalClosure ∧
      geomSpec p y ≠ 1 ∧ fromBar p (geomSpec p y) = arithSpec p (fromC p y) ∧
      continuousMap b p (p.fromC (rightPi p.pc y)) = 1 := by
  obtain ⟨x, hx, hxscalar⟩ := moving_geometric_loop p
  obtain ⟨t, ht, _⟩ := intergeom e.toCoordinates
  obtain ⟨σ, hσ, hσne⟩ := closed_commutator_has_nonidentity p e
  have hab : ab σ = 1 := QuotientGroup.eq_one_iff _ |>.mpr hσ
  have hpair : (σ, (1 : Dhat)) ∈ geometricGroup e.toCoordinates :=
    (mem_geometricGroup e.toCoordinates _).mpr
      (((congrArg (thetaAb e.toCoordinates) hab).trans
        (map_one (thetaAb e.toCoordinates))).trans (map_one (lambdaV F D.v)).symm)
  obtain ⟨y, hy⟩ := t.surjective ⟨_, hpair⟩
  have hy' : (e.overC (rightPi p.pc y), scalar p.pc y) = (σ, 1) :=
    (ht y).symm.trans (congrArg Subtype.val hy)
  have hyC : e.overC (rightPi p.pc y) = σ := congrArg Prod.fst hy'
  have hys : scalar p.pc y = 1 := congrArg Prod.snd hy'
  have hxbar : scalar p.pb (geomSpec p x) = scalar p.pc x :=
    congrArg Prod.snd (geomSpec_apply p e.toCoordinates x)
  have hyK : e.overK (p.fromC (rightPi p.pc y)) = (σ, 1) :=
    (e.toCoordinates.toGeneric _).trans (congrArg (fun τ => (τ, 1)) hyC)
  refine ⟨x, y, t x, ht x, ?_, hxscalar, ?_, ?_, hyC ▸ hσne, hyC ▸ hσ, ?_, ?_, ?_⟩
  · rw [ht x, geometricCharacter_apply]
    exact fun h => hx ((thetaAb_apply e.toCoordinates (rightPi p.pc x)).symm.trans h)
  · exact Prod.ext
      ((coefficient_bar b.reduction p _).trans (coefficient_geom b.reduction p _).symm) hxbar
  · exact Prod.ext (coefficient_geom b.reduction p _) hys
  · intro h
    have hyone := (geomSpec p).injective (h.trans (map_one (geomSpec p)).symm)
    apply hσne
    rw [← hyC, hyone, map_one]
    exact map_one e.overC
  · exact (DFunLike.congr_fun (interspec p) y).symm
  · rw [← e.overK.symm_apply_eq.mpr hyK.symm, continuous_formula p b e, hab]
    simp only [map_one, inv_one, mul_one, Prod.one_eq_mk]

section

private theorem frobenius_scalar_ne_one :
    eta Eˣ (localXi c D)⁻¹ ≠ 1 := by
  intro h
  have hη : eta Eˣ (localXi c D) = 1 := inv_eq_one.mp h
  have hunit : localXi c D = 1 := by
    apply TauCeti.ClassFieldTheory.injective_artinMap E
    simp only [← localReciprocity_apply F D.v, hη, map_one]
  have hpos : 0 < localDegree D.v := by
    rw [localDegree_eq_orderOf_sigma g]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hval : adicOrd D.v (localXi c D : E) = localDegree D.v :=
    adicOrd_normParameter c _ (xiInteger_spec c D)
  rw [hunit, Units.val_one, adicOrd, map_one, WithZero.log_one, neg_zero] at hval
  omega

end

/-- A nonidentity inertial element is visible before specialization in
both large generic comparisons. A second loop over arithmetic Frobenius
sees the signed coefficient correction with trivial geometric coordinate. -/
theorem arithmetic_example :
    ∃ (x y : Aut (fiber (point p .arith))) (s : inertia A),
      s.val ≠ 1 ∧ e.overK (rightPi (point p .arith) x) = (1, s.val) ∧
      scalar (point p .arith) x = 1 ∧ arithSpec p x = 1 ∧
      decompositionMap b p x = (jw b s.val, 1) ∧ jw b s.val ≠ 1 ∧
      continuousMap b p (rightPi (point p .arith) x) ≠ 1 ∧
      (e.overK (rightPi (point p .arith) y)).1 = 1 ∧
      res A (e.overK (rightPi (point p .arith) y)).2 = frobeniusAt D ∧
      (continuousMap b p (rightPi (point p .arith) y)).2 = eta Eˣ (localXi c D)⁻¹ ∧
      eta Eˣ (localXi c D)⁻¹ ≠ 1 ∧
      (decompositionMap b p y).1 ∈ decompositionGroup b ∧
      (leftPi b.reduction p .closed (arithSpec p y)).2 = scalar (point p .arith) y := by
  obtain ⟨e₀, _, τ, _, _, _, _, _, _, _, _, hτ, hτne, _⟩ := specialization_examples p
  let s : inertia A := ⟨(e₀.overK τ).2, hτ⟩
  have hs : s.val ≠ 1 := hτne
  have hpair : (((1 : GE), s.val), (1 : Dhat)) ∈
      Set.range (fun s : inertia A => (((1 : GE), s.val), (1 : Dhat))) := ⟨s, rfl⟩
  rw [← arithSpec_kernel p e.toCoordinates] at hpair
  obtain ⟨x, hx⟩ := hpair
  have hxK : e.overK (rightPi (point p .arith) x.val) = (1, s.val) := congrArg Prod.fst hx
  have hxs : scalar (point p .arith) x.val = 1 := congrArg Prod.snd hx
  have hxd : decompositionMap b p x.val = (jw b s.val, 1) := by
    have hp := decomposition_apply b e.toCoordinates (intergroup p .arith x.val)
    simpa only [ContinuousMulEquiv.symm_apply_apply, intergroup_apply, Prod.fst, Prod.snd, hxK,
      hxs] using hp
  have hj : jw b s.val ≠ 1 := fun h => hs (jw_injective b (h.trans (map_one (jw b)).symm))
  obtain ⟨ρ, hρ⟩ := res_surjective A (frobeniusAt D)
  obtain ⟨y, hy⟩ := right_surjective p .arith (e.overK.symm (1, ρ))
  have hyK : e.overK (rightPi (point p .arith) y) = (1, ρ) :=
    (congrArg e.overK hy).trans (e.overK.apply_symm_apply _)
  have hyV : e.overV (p.fromη (rightPi (point p .arith) y)) = (1, frobeniusAt D) := by
    exact (e.toCoordinates.toIntegral _).trans
      ((congrArg (fun z => (z.1, res A z.2)) hyK).trans (congrArg (fun z => (1, z)) hρ))
  have hyθ : (continuousMap b p (rightPi (point p .arith) y)).2 =
      eta Eˣ (localXi c D)⁻¹ := by
    show theta p (p.fromη (rightPi (point p .arith) y)) = _
    rw [← e.overV.symm_apply_eq.mpr hyV.symm]
    exact scalar_frobenius e
  refine ⟨x.val, y, s, hs, hxK, hxs, x.property, hxd, hj, ?_,
    congrArg Prod.fst hyK, ?_, hyθ, frobenius_scalar_ne_one (c := c) (D := D), ?_, ?_⟩
  · rw [continuous_square p b, hxd, map_one]
    exact fun h => hj (congrArg Prod.fst h)
  · exact (congrArg (fun z => res A z.2) hyK).trans hρ
  · exact ⟨p.genericProjection (rightPi (point p .arith) y), rfl⟩
  · exact congrArg Prod.snd (arithSpec_apply p e.toCoordinates y)

section

open Polynomial

local notation "Hur" => maximalUnramifiedExtension H
local notation "k" => IsLocalRing.ResidueField (D.w.w.adicCompletionIntegers H)

-- Both reductions send the minimal polynomial to the same polynomial.
-- Since it splits into integral roots, each reduced root occurs on both sides.
private theorem reduction_values (w₁ w₂ : Reduction D) (x : 𝓞 Hur) :
    ∃ y : 𝓞 Hur, w₂.red y = w₁.red x := by
  let : IsScalarTower ℤ (𝓞 H) Hur := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  let i := algebraMap (𝓞 H) (𝓞 Hur)
  let j := algebraMap (𝓞 Hur) Hur
  let f := minpoly (𝓞 H) (x : Hur)
  have hi : IsIntegral (𝓞 H) (x : Hur) := x.isIntegral_coe.tower_top
  have hm : f.Monic := minpoly.monic hi
  have hj : j.comp i = algebraMap (𝓞 H) Hur :=
    (IsScalarTower.algebraMap_eq (𝓞 H) (𝓞 Hur) Hur).symm
  have hs : ((f.map i).map j).Splits := by
    rw [map_map, hj, IsScalarTower.algebraMap_eq (𝓞 H) H Hur, ← map_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' H hi]
    exact maximalUnramifiedExtension_normal.splits (x : Hur)
  have hsplit : (f.map i).Splits := by
    apply hs.of_splits_map_of_injective RingOfIntegers.coe_injective
    intro t ht
    have ht0 := (mem_roots'.mp ht).2
    rw [IsRoot.def, map_map, eval_map, hj] at ht0
    exact ⟨⟨t, isIntegral_trans (R := ℤ) t ⟨f, hm, ht0⟩⟩, rfl⟩
  have hx : (f.map i).IsRoot x := by
    rw [IsRoot.def, eval_map, ← RingOfIntegers.coe_eq_zero_iff, hom_eval₂, hj]
    exact minpoly.aeval (𝓞 H) (x : Hur)
  have hw : w₁.red.comp i = w₂.red.comp i :=
    RingHom.ext fun z => (w₁.over z).trans (w₂.over z).symm
  have hx' := hx.map w₁.red
  rw [map_map, hw, ← map_map] at hx'
  have hne : ((f.map i).map w₂.red) ≠ 0 := ((hm.map i).map w₂.red).ne_zero
  rw [← mem_roots hne, hsplit.roots_map_of_ne_zero hne, Multiset.mem_map] at hx'
  obtain ⟨y, _, hy⟩ := hx'
  exact ⟨y, hy⟩

private theorem delta_frobenius_ne_one_of_reduction (w₁ w₂ : Reduction D)
    (h : delta w₁ (frobeniusAt D) ≠ 1) : delta w₂ (frobeniusAt D) ≠ 1 := by
  intro h₂
  have hfixed (y : 𝓞 Hur) : w₂.red y ^ Nat.card k = w₂.red y := by
    obtain ⟨z, hz, hzred⟩ := delta_frobenius w₂ y
    rw [h₂, AlgEquiv.one_apply] at hz
    exact hzred.symm.trans (congrArg w₂.red (RingOfIntegers.coe_injective hz))
  apply h
  have hδ : delta w₁ = 1 := (existsUnique_delta w₁).unique (delta_apply w₁) (by
    intro s x
    obtain ⟨y, hy⟩ := reduction_values w₁ w₂ x
    have hx : w₁.red x ^ Nat.card k = w₁.red x := hy ▸ hfixed y
    let f : k[X] := Polynomial.X ^ Nat.card k - Polynomial.X
    have hp : (f.map (algebraMap k (AlgebraicClosure k))).IsRoot (w₁.red x) := by
      simp only [f, IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
    have hsplit : f.Splits := Polynomial.splits_X_pow_nat_card_sub_X
    obtain ⟨a, ha⟩ := hsplit.mem_range_of_isRoot
      (X_pow_sub_X_ne_zero Finite.one_lt_card) hp
    exact ⟨x, rfl, by rw [← ha, s.commutes]⟩)
  rw [hδ]
  rfl

end

/-- The unramified coefficient image can itself be nontrivial. Take the
real quadratic field of discriminant 12 at the prime above 3. -/
theorem unramified_example :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (g₀ : Ground L L)
      (c₀ : CoherentGenerators g₀) (M₀ : IntegralModel c₀) (d : Place g₀)
      (A₀ : ClosureData d) (p₀ : Points M₀ A₀) (_ : Pinned p₀) (b₀ : Above A₀)
      (γ : Aut (fiber (point p₀ .arith))),
      Module.finrank ℚ L = 2 ∧ (∃ x : L, x ^ 2 = 3) ∧ d.q = 3 ∧
      delta b₀.reduction (frobeniusAt d) ≠ 1 ∧
      (leftPi b₀.reduction p₀ .arith γ).1 = delta b₀.reduction (frobeniusAt d) ∧
      (leftPi b₀.reduction p₀ .arith γ).1 ∈ residualGroup b₀.reduction ∧
      (leftPi b₀.reduction p₀ .arith γ).2 ≠ 1 := by
  obtain ⟨L, _, _, g₀, d, w, hdim, hroot, hq, hw⟩ := coefficient_example
  obtain ⟨c₀⟩ := coherentGenerators_nonempty g₀
  obtain ⟨M₀⟩ := globalRelativeFormalModule c₀
  obtain ⟨A₀⟩ := closureData_nonempty d
  obtain ⟨p₀⟩ := points_nonempty M₀ A₀
  obtain ⟨e₀⟩ := pinned_nonempty p₀
  obtain ⟨b₀⟩ := above_nonempty A₀
  let s := delta b₀.reduction (frobeniusAt d)
  have hs : s ≠ 1 := delta_frobenius_ne_one_of_reduction w b₀.reduction hw
  have hmem : s ∈ residualGroup b₀.reduction := ⟨frobeniusAt d, rfl⟩
  have hp : (s, ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Lˣ) (-1)) ∈
      (residualGroup b₀.reduction : Set _) ×ˢ (Set.univ : Set _) := ⟨hmem, Set.mem_univ _⟩
  rw [← image_arith p₀ b₀.reduction] at hp
  obtain ⟨γ, hγ⟩ := hp
  refine ⟨L, _, _, g₀, c₀, M₀, d, A₀, p₀, e₀, b₀, γ, hdim, hroot, hq, hs,
    congrArg Prod.fst hγ, ?_, ?_⟩
  · exact (congrArg Prod.fst hγ) ▸ hmem
  · intro h
    have hη := (congrArg Prod.snd hγ).symm.trans h
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply (orderOf_eq_prime_iff.mp (local_minus_one_order d)).2
    have hl := (lambdaV_apply L d.v (-1)).trans
      (congrArg (eta (d.v.adicCompletion L)ˣ) (Units.map_neg_one (algebraMap L (d.v.adicCompletion L))))
    exact hl.symm.trans ((congrArg (lambdaV L d.v) hη).trans (map_one (lambdaV L d.v)))

section Global

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

section

private theorem ne_one_of_scalar {G P S : Type*} [Monoid G] [Monoid P] [Monoid S]
    [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace S]
    (f : G →ₜ* P × S) {x : G} {d : S} (h : f x = (1, d)) (hd : d ≠ 1) : x ≠ 1 := by
  rintro rfl
  exact hd (congrArg Prod.snd (h.symm.trans (map_one f)))

end

/-- The two global generic loci record the same moving scalar as the
completed disc. Compare images in a common target without equating sources. -/
theorem generic_example :
    ∃ (x : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω)) (y : Aut (fiber p.pc)),
      let gH := genericPiMap F H H (AlgebraicClosure H) Ω x
      let gη := genericToLargePi M Ω gH
      let gX := genericToIntegralPi M H Ω gH
      gH ≠ 1 ∧ gη ≠ 1 ∧ gX ≠ 1 ∧
      largeCoordinates Ω M gη = decompositionMap b p (fromC p y) ∧
      globalCoordinates M Ω gX = leftPi b.reduction p .geom y ∧
      globalAtV D (globalCoordinates M Ω gX) = localAtV b.reduction p .geom (rightPi p.pc y) ∧
      thetaY p .geom (rightPi p.pc y) ≠ 1 := by
  obtain ⟨y, hy, hd⟩ := moving_geometric_loop p
  let d := scalar p.pc y
  have hm : ((1 : Gal(AlgebraicClosure H / H)), d) ∈
      ({1} : Set Gal(AlgebraicClosure H / H)) ×ˢ (Set.univ : Set Dhat) :=
    ⟨Set.mem_singleton _, Set.mem_univ _⟩
  rw [← image_global_geometric Ω] at hm
  obtain ⟨x, hx⟩ := hm
  let gH := genericPiMap F H H (AlgebraicClosure H) Ω x
  let gη := genericToLargePi M Ω gH
  let gX : Aut (globalFiber M Ω) := genericToIntegralPi M H Ω gH
  have hη : largeCoordinates Ω M gη = (1, d) :=
    (congrArg (arithPiToProd F H H Ω) ((genericToLargePi M Ω).symm_apply_apply gH)).trans hx
  have hX : globalCoordinates M Ω gX = (1, d) := by
    let : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    have hcoef : arithPiToGal F H H Ω gH = 1 := congrArg Prod.fst hx
    have hscalar : genericPiToScalar F H H Ω gH = d := congrArg Prod.snd hx
    exact ((integralPiToProd_spec M Ω).2.2 gH).trans
      (Prod.ext (hcoef ▸ map_one (AlgEquiv.restrictNormalHom _)) hscalar)
  have hyD : decompositionMap b p (fromC p y) = (1, d) := by
    have hpair := (intergroup_apply p .arith (fromC p y)).symm.trans (generic_horizontal p y)
    have hcoeff := (congrArg (jw b) (p.geometric_coefficients (rightPi p.pc y))).trans
      (map_one (jw b))
    exact (congrArg (fun z => (jw b (p.genericProjection z.1), z.2)) hpair).trans
      (congrArg (fun s => (s, d)) hcoeff)
  have hL : leftPi b.reduction p .geom y = (1, d) :=
    Prod.ext (coefficient_geom b.reduction p (rightPi p.pc y)) rfl
  have hXL := hX.trans hL.symm
  exact ⟨x, y, ne_one_of_scalar (arithPiToProd F H H Ω) hx hd,
    ne_one_of_scalar (largeCoordinates Ω M) hη hd, ne_one_of_scalar (globalCoordinates M Ω) hX hd,
    hη.trans hyD.symm, hXL,
    (congrArg (globalAtV D) hXL).trans (Prod.ext rfl (compatibility p .geom y).symm), hy⟩

section

private theorem arrows_eq {Q : Presentation D} {U W' : X M Q.base}
    {f h : LocalCompletion.Arrow Q U W'} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f
  cases h
  cases ha
  cases hφ
  rfl

private theorem continuous_completed_generic (Y : EquivariantFiniteEtaleCover M)
    (hY : continuousAtPlace M D Y) : (completedFamily (generic D) Y).ContinuousAction := by
  intro U S x
  let i : LocalCompletion.Map (Zv (generic D)) (Zv (integral D)) := ⟨invert D, le_rfl⟩
  let U' := i.onTest U
  let S' : Stable (Zv (integral D)) U' :=
    { group := S.group
      isOpen := S.isOpen
      act := fun a => i.onArrow (S.act a)
      scalar := S.scalar
      one := S.one
      mul := S.mul
      continuous := S.continuous }
  have hY' : (completedFamily (integral D) Y).ContinuousAction := hY
  let : TopologicalSpace ((completedFamily (integral D) Y).alg U').obj :=
    moduleTopology U'.test.carrier ((completedFamily (integral D) Y).alg U').obj
  refine (hY' U' S' x).congr fun a => ?_
  obtain ⟨f, hf⟩ := (discreteArrow_unique (S.act a)).exists
  let f' : DiscreteArrow U' U' :=
    ⟨f.d, f.φ, congrArg (fun t => t.comp i.coeff.hom) f.coeff, f.point⟩
  have hf' : f'.right = (denseMap (integral D)).onArrow (S'.act a) :=
    arrows_eq (congrArg (fun t => t.a) hf) (congrArg (fun t => t.φ) hf)
  exact (completedFamily_pull Y (S'.act a) f' hf' x).trans
    (completedFamily_pull Y (S.act a) f hf x).symm

private theorem continuous_restrict_large (Y : EquivariantFiniteEtaleCover M)
    (hY : continuousAtPlace M D Y) : largeAtV M D ((restrictIntegralToLarge M).obj Y) := by
  have h := congrArg (fun T : EquivariantFiniteEtaleCover M ⥤ W M (generic D) =>
    (T.obj Y).toFamily) (largePull_integral M (B := generic D) (Or.inl rfl))
  have h' : largeFamily (B := generic D) (Or.inl rfl) ((restrictIntegralToLarge M).obj Y) =
      completedFamily (generic D) Y := h
  show (largeFamily (B := generic D) (Or.inl rfl)
    ((restrictIntegralToLarge M).obj Y)).ContinuousAction
  rw [h']
  exact continuous_completed_generic Y hY

private theorem moved_sheet {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}}
    (γ : Aut Φ) (hγ : γ ≠ 1) : ∃ (Y : C) (v : Φ.obj Y), γ.asIso.hom.app Y v ≠ v := by
  by_contra! h
  apply hγ
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  exact FintypeCat.hom_ext _ _ (h Y)

private theorem induced_sheet_action {C C' : Type 1} [Category.{1} C] [Category.{1} C']
    {Φ : C ⥤ FintypeCat.{0}} {Ψ : C' ⥤ FintypeCat.{0}}
    (T : C ⥤ C') (r : Φ ≅ T ⋙ Ψ) (γ : Aut Ψ) (Y : C) (v : Φ.obj Y) :
    r.hom.app Y ((induced T r γ).asIso.hom.app Y v) =
      γ.asIso.hom.app (T.obj Y) (r.hom.app Y v) := by
  have h : (induced T r γ).asIso.hom ≫ r.hom =
      r.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom := by
    rw [induced_apply]
    show (r.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom ≫ r.inv) ≫ r.hom = _
    simp only [Category.assoc, r.inv_hom_id, Category.comp_id]
  simpa only [NatTrans.comp_app, FintypeCat.comp_apply, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] using congrArg (fun f : Φ ⟶ T ⋙ Ψ => f.app Y v) h

private theorem induced_moved_sheet {C C' : Type 1} [Category.{1} C] [Category.{1} C']
    {Φ : C ⥤ FintypeCat.{0}} {Ψ : C' ⥤ FintypeCat.{0}} (T : C ⥤ C') (r : Φ ≅ T ⋙ Ψ)
    (γ : Aut Ψ) (Y : C) (v : Φ.obj Y) (h : (induced T r γ).asIso.hom.app Y v ≠ v) :
    γ.asIso.hom.app (T.obj Y) (r.hom.app Y v) ≠ r.hom.app Y v := fun he =>
  h ((FintypeCat.equivEquivIso.symm (r.app Y)).injective ((induced_sheet_action T r γ Y v).trans he))

private theorem rightPi_fromC (y : Aut (fiber p.pc)) :
    rightPi (point p .arith) (fromC p y) = p.fromC (rightPi p.pc y) :=
  (congrArg Prod.fst (intergroup_apply p .arith (fromC p y))).symm.trans
    (congrArg Prod.fst (generic_horizontal p y))

private theorem continuous_moved_cover
    (s : globalFiber M Ω ≅ left M (generic D) ⋙ fiber (point p .arith))
    (hs : ∀ γ, globalCoordinates M Ω (induced (left M (generic D)) s γ) =
      leftPi b.reduction p .arith γ) :
    ∃ (Y : EquivariantFiniteEtaleCover M) (x : Aut (fiber p.pc))
      (v : (fiber (point p .arith)).obj ((left M (generic D)).obj Y)),
      largeAtV M D ((restrictIntegralToLarge M).obj Y) ∧
      (fromC p x).asIso.hom.app _ v ≠ v := by
  obtain ⟨N, _, τ, _, _, hτ, _⟩ := scalarSheet_example p
  obtain ⟨x, hx⟩ := right_surjective p .geom τ
  let L := left M (generic D)
  let z := fromC p x
  let γ := induced L s z
  let j := (continuousAtPlace M D).ι
  have hθ : thetaY p .arith (rightPi (point p .arith) z) ≠ 1 := by
    have hx' : rightPi p.pc x = τ := hx
    have he : thetaY p .arith (rightPi (point p .arith) z) = thetaC p τ :=
      (congrArg (thetaY p .arith) (rightPi_fromC p x)).trans (congrArg (thetaC p) hx')
    exact fun h => hτ (congrArg (fun t : Hat Eˣ => t.val N) (he.symm.trans h))
  have hq : quotient M Ω D γ ≠ 1 := by
    obtain ⟨u, hu, _⟩ := existsUnique_vCoordinates M Ω D
    have hc : (lambdaV F D.v) (globalCoordinates M Ω γ).2 =
        thetaY p .arith (rightPi (point p .arith) z) :=
      (congrArg (fun w => lambdaV F D.v w.2) (hs z)).trans (compatibility p .arith z).symm
    intro he
    have hu' := congrArg Prod.snd (hu γ)
    rw [he, map_one, Prod.snd_one, hc] at hu'
    exact hθ hu'.symm
  obtain ⟨Y, v, hv⟩ := moved_sheet _ hq
  have hv' := induced_moved_sheet j (Iso.refl (j ⋙ globalFiber M Ω)) γ Y v hv
  have hid : (Iso.refl (j ⋙ globalFiber M Ω)).hom.app Y v = v := FintypeCat.id_apply _ v
  have hγ : γ.asIso.hom.app Y.obj v ≠ v := by
    rw [hid] at hv'
    exact hv'
  exact ⟨Y.obj, x, s.hom.app Y.obj v, continuous_restrict_large Y.obj Y.property,
    induced_moved_sheet L s z Y.obj v hγ⟩

private theorem discrete_only_loop :
    ∃ y : Aut (fiber p.pc), rightPi p.pc y = 1 ∧ scalar p.pc y ≠ 1 := by
  let : Nontrivial (lambdaAll F).ker := lambdaAll_kernel_nontrivial F
  obtain ⟨d, hd⟩ := exists_ne (1 : (lambdaAll F).ker)
  have hd' : d.val ≠ 1 := fun h => hd (Subtype.ext h)
  have hv : lambdaV F D.v d.val = 1 :=
    (lambdaAll_apply F d.val D.v).symm.trans (congrFun d.property D.v)
  have hm : ((1 : Aut p.pc.fiber), d.val) ∈
      ({1} : Set (Aut (point p .geom).fiber)) ×ˢ ((lambdaV F D.v).toMonoidHom.ker : Set Dhat) :=
    ⟨Set.mem_singleton _, hv⟩
  rw [← right_kernel p .geom] at hm
  obtain ⟨y, hy⟩ := hm
  have hscalar : scalar p.pc y.val = d.val :=
    (congrArg Prod.snd (intergroup_apply p .geom y.val)).symm.trans (congrArg Prod.snd hy)
  exact ⟨y.val, y.property, hscalar ▸ hd'⟩

private theorem large_continuous_sheet_fixed :
    let T := largePull M (B := generic D) (Or.inl rfl)
    ∀ (r : largeGenericFiberFunctor M Ω ≅ T ⋙ fiber (point p .arith)),
      (∀ γ, largeCoordinates Ω M (induced T r γ) = decompositionMap b p γ) →
      ∀ (z : Aut (fiber (point p .arith))), rightPi (point p .arith) z = 1 →
      ∀ (Y : (largeAtV M D).FullSubcategory) (w : (fiber (point p .arith)).obj (T.obj Y.obj)),
        z.asIso.hom.app (T.obj Y.obj) w = w := by
  intro T r hr z hz Y w
  let Φ := largeGenericFiberFunctor M Ω
  let j := (largeAtV M D).ι
  let γ := induced T r z
  obtain ⟨_, u, hu, _⟩ := large_quotient Ω M D
  have hγ : induced j (Iso.refl (j ⋙ Φ)) γ = 1 := by
    apply u.injective
    rw [hu, hr z, ← continuous_square p b z]
    have hz' : rightPi (point p .arith) z = (1 : Aut p.η) := hz
    exact ((congrArg (continuousMap b p) hz').trans (map_one (continuousMap b p))).trans
      (map_one u).symm
  obtain ⟨t, ht⟩ := (FintypeCat.equivEquivIso.symm (r.app Y.obj)).surjective w
  have ht' : r.hom.app Y.obj t = w := ht
  have hfix : γ.asIso.hom.app Y.obj t = t := by
    have he := induced_sheet_action j (Iso.refl (j ⋙ Φ)) γ Y t
    rw [hγ] at he
    exact he.symm
  have he := induced_sheet_action T r z Y.obj t
  rw [hfix, ht'] at he
  exact he.symm

end

/-- Two finite covers on the large locus separate continuous and
discontinuous descent. A geometric loop moves sheets of the continuous
one after pullback, and another loop detects the discarded cover. -/
theorem pullback_example :
    let T := largePull M (B := generic D) (Or.inl rfl)
    let z := point p .arith
    ∃ (Y Z' : EquivariantFiniteEtaleCover M)
      (r : largeGenericFiberFunctor M Ω ≅ T ⋙ fiber z)
      (s : globalFiber M Ω ≅ left M (generic D) ⋙ fiber z)
      (x y : Aut (fiber p.pc))
      (v : (fiber z).obj ((left M (generic D)).obj Y))
      (v' : (fiber z).obj ((left M (generic D)).obj Z')),
      largeAtV M D ((restrictIntegralToLarge M).obj Y) ∧
      ¬ largeAtV M D ((restrictIntegralToLarge M).obj Z') ∧
      rightPi p.pc y = 1 ∧
      (fromC p x).asIso.hom.app _ v ≠ v ∧ (fromC p y).asIso.hom.app _ v' ≠ v' ∧
      largeCoordinates Ω M (induced T r (fromC p x)) = decompositionMap b p (fromC p x) ∧
      globalCoordinates M Ω (induced (left M (generic D)) s (fromC p y)) =
        leftPi b.reduction p .geom y := by
  obtain ⟨r, hr⟩ := decomposition b Ω p
  obtain ⟨s, hs⟩ := intermaps b.reduction p .arith Ω
  obtain ⟨Y, x, v, hY, hx⟩ := continuous_moved_cover p b Ω s hs
  obtain ⟨y, hy, hyd⟩ := discrete_only_loop p
  let T := largePull M (B := generic D) (Or.inl rfl)
  let L := left M (generic D)
  let z := fromC p y
  let β := induced L s z
  have hcoord : globalCoordinates M Ω β = leftPi b.reduction p .geom y :=
    (hs z).trans (Prod.ext
      (congrArg (coefficient b.reduction p .arith) (rightPi_fromC p y))
      ((congrArg Prod.snd (intergroup_apply p .arith z)).symm.trans
        (congrArg Prod.snd (generic_horizontal p y))))
  have hβ : β ≠ 1 := by
    intro h
    have he : (globalCoordinates M Ω β).2 = scalar p.pc y := congrArg Prod.snd hcoord
    exact hyd (he.symm.trans (congrArg Prod.snd
      ((congrArg (globalCoordinates M Ω) h).trans (map_one (globalCoordinates M Ω)))))
  obtain ⟨Z', v', hv'⟩ := moved_sheet β hβ
  have hm := induced_moved_sheet L s z Z' v' hv'
  refine ⟨Y, Z', r, s, x, y, v, s.hom.app Z' v', hY, ?_, hy, hx, hm, hr (fromC p x), hcoord⟩
  intro hZ
  let Z₀ : (largeAtV M D).FullSubcategory := ⟨(restrictIntegralToLarge M).obj Z', hZ⟩
  have hz : rightPi (point p .arith) z = 1 := (rightPi_fromC p y).trans
    ((congrArg p.fromC hy).trans (map_one p.fromC))
  have hobj : T.obj Z₀.obj = L.obj Z' :=
    Functor.congr_obj (largePull_integral M (B := generic D) (Or.inl rfl)) Z'
  have hall : ∀ w : (fiber (point p .arith)).obj (T.obj Z₀.obj), z.asIso.hom.app _ w = w :=
    large_continuous_sheet_fixed p b Ω r hr z hz Z₀
  rw [hobj] at hall
  exact hm (hall _)

end Global

end Masullo.PartIV.Chapter1.IntermediateQuotient
