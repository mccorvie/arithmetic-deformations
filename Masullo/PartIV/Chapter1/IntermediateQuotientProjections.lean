module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups
public import Masullo.PartIV.Chapter1.LocalGlobalFull
import Masullo.PartIV.Chapter1.IntermediateQuotientProjections_Imports

/-! Complete §IV.1.8 (2026-12-13), images and kernels of the two projections, p. 400. -/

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
local notation "Ehat" => Hat Eˣ
local notation "ΠB" => Gal((maximalUnramifiedExtension H) / H)

variable {A : ClosureData D} (w : Reduction D) (p : Points M A) (i : Locus)

/-- Paper: Complete IV.1.8.4, p. 400. On the coefficient part of P(Y)
take the actual action on constants, then δ_w for the chosen reduction. -/
@[expose] def coefficient : Aut (point p i).fiber →ₜ* ΠB :=
  (delta w).comp (p.integralProjection.comp (toIntegral p i))

/-- Paper: Complete IV.1.8.4, p. 400. Coefficient covers become trivial over C. -/
theorem coefficient_geom (γ : Aut p.pc.fiber) :
    coefficient w p .geom γ = 1 := by
  calc
    coefficient w p .geom γ = delta w (p.integralProjection (p.fromη (p.fromC γ))) := rfl
    _ = 1 := by rw [p.coefficient_residue, p.geometric_coefficients, map_one, map_one]

/-- Paper: Complete IV.1.8.4, p. 400. Specialize the coefficient before applying δ_w. -/
theorem coefficient_arith (e : Coordinates p) (γ : Aut p.η) :
    coefficient w p .arith γ = delta w (res A (e.overK γ).2) := by
  calc
    coefficient w p .arith γ = delta w (p.integralProjection (p.fromη γ)) := rfl
    _ = delta w (res A (e.overK γ).2) := by rw [p.coefficient_residue, e.coefficientsK]

/-- Paper: Complete IV.1.8.4, p. 400. The coefficient action is δ_w on the second factor. -/
theorem coefficient_disc (e : Coordinates p) (γ : Aut p.integralFiber) :
    coefficient w p .disc γ = delta w (e.overV γ).2 := by
  calc
    coefficient w p .disc γ = delta w (p.integralProjection γ) := rfl
    _ = delta w (e.overV γ).2 := congrArg (delta w) (e.coefficientsV γ).symm

/-- Paper: Complete IV.1.8.4, p. 400. The same coefficient action on S. -/
theorem coefficient_closed (e : Coordinates p) (γ : Aut p.s) :
    coefficient w p .closed γ = delta w (e.overSpecial γ).2 := by
  have h : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  calc
    coefficient w p .closed γ = delta w (p.integralProjection (p.fromS γ)) := rfl
    _ = delta w (e.overSpecial γ).2 := by
      rw [Coordinates.overSpecial, ContinuousMulEquiv.trans_apply, h, e.coefficientsV]

/-- Paper: Complete IV.1.8.4, p. 400. Coefficient action over the algebraic closure of k. -/
theorem coefficient_bar (γ : Aut p.pb.fiber) :
    coefficient w p .bar γ = 1 := by
  obtain ⟨e⟩ := localComparison p
  calc
    coefficient w p .bar γ = coefficient w p .closed (p.fromBar γ) := rfl
    _ = 1 := by rw [coefficient_closed w p e, e.horizontal, map_one]

/-- Paper: Complete (IV.1.8.4.1) (iv:interarrows), p. 400. The left
homomorphism to the global product in discrete monodromy coordinates. -/
@[expose] def leftPi : Aut (fiber (point p i)) →ₜ* ΠB × Dhat :=
  ((coefficient w p i).comp (rightPi (point p i))).prod (scalar (point p i))

/-- Paper: Complete Corollary IV.1.8.4.1 (iv:intermaps), p. 400.
The left homomorphism is induced by pulling back all global covers,
with the path chosen compatibly with the reduction above w. -/
theorem intermaps (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    ∃ path : globalFiber M Ω ≅ left M (base A i) ⋙ fiber (point p i),
      ∀ γ, globalCoordinates M Ω (induced (left M (base A i)) path γ) = leftPi w p i γ := by sorry

/-- Paper: Complete (IV.1.8.4.1), p. 400. The right arrow sends (g,d) to g. -/
theorem interarrows_right (x : middle p i) :
    rightPi (point p i) ((intergroup p i).symm x) = x.val.1 := by
  have h := intergroup_apply p i ((intergroup p i).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

/-- Paper: Complete (IV.1.8.4.1), p. 400. The left arrow sends (g,d) to (c_Y(g),d). -/
theorem interarrows_left (x : middle p i) :
    leftPi w p i ((intergroup p i).symm x) = (coefficient w p i x.val.1, x.val.2) := by
  have h := intergroup_apply p i ((intergroup p i).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact Prod.ext (congrArg (coefficient w p i) (congrArg Prod.fst h).symm)
    (congrArg Prod.snd h).symm

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. Surjectivity of the scalar-change arrow. -/
theorem right_surjective : Function.Surjective (rightPi (point p i)) := by
  intro g
  obtain ⟨d, hd⟩ := lambdaV_surjective D.v (thetaY p i g)
  let x : middle p i := ⟨(g, d), (mem_middle p i (g, d)).2 hd.symm⟩
  exact ⟨(intergroup p i).symm x, interarrows_right p i x⟩

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. The right kernel is
the entire kernel of λ_v, embedded in the second factor. -/
theorem right_kernel :
    Set.range (fun γ : (rightPi (point p i)).toMonoidHom.ker ↦
      (intergroup p i γ.val).val) =
      ({1} : Set (Aut (point p i).fiber)) ×ˢ ((lambdaV F D.v).toMonoidHom.ker : Set Dhat) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨γ, rfl⟩ := hx
    have hγ : rightPi (point p i) γ.val = 1 := γ.property
    dsimp only
    rw [intergroup_apply]
    refine ⟨hγ, ?_⟩
    show lambdaV F D.v (scalar (point p i) γ.val) = 1
    rw [← compatibility p i, hγ, map_one]
  · rintro ⟨g, d⟩ ⟨hg, hd⟩
    have hg' : g = 1 := hg
    subst g
    have hd' : lambdaV F D.v d = 1 := hd
    let x : middle p i := ⟨(1, d), (mem_middle p i (1, d)).2
      ((map_one (thetaY p i)).trans hd'.symm)⟩
    refine ⟨⟨(intergroup p i).symm x, interarrows_right p i x⟩, ?_⟩
    exact congrArg Subtype.val ((intergroup p i).apply_symm_apply x)

section

private theorem lift_geometric_loop (γ : Aut p.pc.fiber) :
    ∃ ζ : Aut (point p i).fiber, toIntegral p i ζ = p.fromη (p.fromC γ) := by
  cases i with
  | geom => exact ⟨γ, rfl⟩
  | arith => exact ⟨p.fromC γ, rfl⟩
  | disc => exact ⟨p.fromη (p.fromC γ), rfl⟩
  | closed => exact ⟨p.specialize (p.fromC γ), p.specialize_spec _⟩
  | bar =>
    refine ⟨p.geometricSpecialize γ, ?_⟩
    have h : p.specialize (p.fromC γ) = p.fromBar (p.geometricSpecialize γ) :=
      DFunLike.congr_fun p.specialization_square γ
    calc
      toIntegral p .bar (p.geometricSpecialize γ) =
          p.fromS (p.fromBar (p.geometricSpecialize γ)) := rfl
      _ = p.fromS (p.specialize (p.fromC γ)) := congrArg p.fromS h.symm
      _ = p.fromη (p.fromC γ) := p.specialize_spec _

end

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. The two entries in
the image of the left arrow can be prescribed independently. -/
theorem left_image : Set.range (leftPi w p i) =
    Set.range (coefficient w p i) ×ˢ (Set.univ : Set Dhat) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, rfl⟩
    exact ⟨⟨rightPi (point p i) γ, rfl⟩, Set.mem_univ _⟩
  · rintro ⟨a, d⟩ ⟨⟨g, hg⟩, _⟩
    obtain ⟨γ, hγ⟩ := thetaC_surjective p ((thetaY p i g)⁻¹ * lambdaV F D.v d)
    obtain ⟨ζ, hζ⟩ := lift_geometric_loop p i γ
    have hc : coefficient w p i ζ = 1 :=
      (congrArg (fun u ↦ delta w (p.integralProjection u)) hζ).trans (coefficient_geom w p γ)
    have ht : thetaY p i (g * ζ) = lambdaV F D.v d := by
      have h : thetaY p i ζ = (thetaY p i g)⁻¹ * lambdaV F D.v d :=
        (congrArg (theta p) hζ).trans hγ
      rw [map_mul, h, mul_inv_cancel_left]
    let x : middle p i := ⟨(g * ζ, d), (mem_middle p i _).2 ht⟩
    refine ⟨(intergroup p i).symm x, (interarrows_left w p i x).trans (Prod.ext ?_ rfl)⟩
    calc
      coefficient w p i (g * ζ) = coefficient w p i g := by rw [map_mul, hc, mul_one]
      _ = a := hg

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. The left kernel is
the intersection of coefficient and scalar kernels in the first factor. -/
theorem left_kernel :
    Set.range (fun γ : (leftPi w p i).toMonoidHom.ker ↦ (intergroup p i γ.val).val) =
      (((coefficient w p i).toMonoidHom.ker ⊓ (thetaY p i).toMonoidHom.ker :
        Subgroup (Aut (point p i).fiber)) : Set _) ×ˢ ({1} : Set Dhat) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨γ, rfl⟩ := hx
    have hγ : (coefficient w p i (rightPi (point p i) γ.val), scalar (point p i) γ.val) =
        (1, 1) := γ.property
    have hd : scalar (point p i) γ.val = 1 := congrArg Prod.snd hγ
    dsimp only
    rw [intergroup_apply]
    refine ⟨⟨congrArg Prod.fst hγ, ?_⟩, hd⟩
    show thetaY p i (rightPi (point p i) γ.val) = 1
    rw [compatibility p i, hd, map_one]
  · rintro ⟨g, d⟩ ⟨⟨hc, ht⟩, hd⟩
    have hd' : d = 1 := hd
    subst d
    have hc' : coefficient w p i g = 1 := hc
    have ht' : thetaY p i g = 1 := ht
    let x : middle p i := ⟨(g, 1), (mem_middle p i (g, 1)).2
      (ht'.trans (map_one (lambdaV F D.v)).symm)⟩
    refine ⟨⟨(intergroup p i).symm x, ?_⟩, ?_⟩
    · exact (interarrows_left w p i x).trans (Prod.ext hc' rfl)
    · exact congrArg Subtype.val ((intergroup p i).apply_symm_apply x)

/-- Paper: Complete Corollary IV.1.8.4.1, p. 400. Over C the geometric
kernel is precisely the closed commutator, with trivial discrete scalar. -/
theorem geometric_kernel (e : Coordinates p) :
    Set.range (fun γ : (leftPi w p .geom).toMonoidHom.ker ↦
      (e.overC (rightPi p.pc γ.val), scalar p.pc γ.val)) =
      ((commutator GE).topologicalClosure : Set GE) ×ˢ ({1} : Set Dhat) := by
  obtain ⟨t, ht, _⟩ := intergeom e
  have hcomm (σ : GE) :
      (σ, (1 : Dhat)) ∈ geometricGroup e ↔ σ ∈ (commutator GE).topologicalClosure := by
    rw [mem_geometricGroup]
    dsimp only
    rw [map_one, ← map_one (thetaAb e), (thetaAb e).injective.eq_iff]
    exact @QuotientGroup.eq_one_iff (Field.absoluteGaloisGroup E) _ _
      (Field.absoluteGaloisGroup.commutator_closure_isNormal E) σ
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, rfl⟩
    have hd : scalar p.pc γ.val = 1 :=
      congrArg Prod.snd (MonoidHom.mem_ker.mp γ.property)
    have hm := ht γ.val
    rw [hd] at hm
    exact ⟨(hcomm _).1 (hm ▸ (t γ.val).property), hd⟩
  · rintro ⟨σ, d⟩ ⟨hσ, hd⟩
    have hd' : d = 1 := hd
    subst d
    let x : geometricGroup e := ⟨(σ, 1), (hcomm σ).2 hσ⟩
    have hx : (e.overC (rightPi p.pc (t.symm x)), scalar p.pc (t.symm x)) = (σ, 1) :=
      (ht _).symm.trans (congrArg Subtype.val (t.apply_symm_apply x))
    refine ⟨⟨t.symm x, ?_⟩, hx⟩
    have hs := congrArg Prod.snd hx
    exact Prod.ext (coefficient_geom w p (rightPi p.pc (t.symm x))) hs

/-- Paper: Complete IV.1.8.4, p. 400. The global quotient π₁(𝒳) → Π⁽ᵛ⁾ in product coordinates. -/
@[expose] def globalAtV (D : Place g) :
    ΠB × Dhat →ₜ* ΠB × Hat (D.v.adicCompletion F)ˣ :=
  (ContinuousMonoidHom.fst ΠB Dhat).prod
    ((lambdaV F D.v).comp (ContinuousMonoidHom.snd ΠB Dhat))

/-- Paper: Complete IV.1.8.4, p. 400. The corresponding local map (c_Y, θ_Y). -/
@[expose] def localAtV : Aut (point p i).fiber →ₜ* ΠB × Ehat :=
  (coefficient w p i).prod (thetaY p i)

section

variable {P Q R S : Type*} [Group P] [Group Q] [Group R] [Group S]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace S]

private def matching_graph (a : P →ₜ* S) (b : P →ₜ* R) (d : Q →ₜ* R) :
    matching b.toMonoidHom d.toMonoidHom ≃ₜ*
      matching ((ContinuousMonoidHom.fst S Q).prod
        (d.comp (ContinuousMonoidHom.snd S Q))).toMonoidHom (a.prod b).toMonoidHom where
  toFun x := ⟨((a x.val.1, x.val.2), x.val.1),
    (mem_matching _ _ _).2 (Prod.ext rfl ((mem_matching _ _ _).1 x.property).symm)⟩
  invFun y := ⟨(y.val.2, y.val.1.2),
    (mem_matching _ _ _).2 (congrArg Prod.snd ((mem_matching _ _ _).1 y.property)).symm⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext
    (Prod.ext (congrArg Prod.fst ((mem_matching _ _ _).1 y.property)).symm rfl) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (Prod.ext (map_mul a x.val.1 y.val.1) rfl) rfl)
  continuous_toFun :=
    let hp := continuous_fst.comp continuous_subtypeVal
    let hq := continuous_snd.comp continuous_subtypeVal
    (((a.continuous.comp hp).prodMk hq).prodMk hp).subtype_mk _
  continuous_invFun :=
    (continuous_snd.comp continuous_subtypeVal |>.prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtypeVal))).subtype_mk _

end

/-- Paper: Complete IV.1.8.4, p. 400. The pullback over Π⁽ᵛ⁾ has the
actual two projections of the correspondence. -/
theorem over_v :
    ∃! e : Aut (fiber (point p i)) ≃ₜ*
      matching (globalAtV D).toMonoidHom (localAtV w p i).toMonoidHom,
      ∀ γ, (e γ).val = (leftPi w p i γ, rightPi (point p i) γ) := by
  let f := matching_graph (coefficient w p i) (thetaY p i) (lambdaV F D.v)
  let e := (intergroup p i).trans f
  have h (γ : Aut (fiber (point p i))) :
      (e γ).val = (leftPi w p i γ, rightPi (point p i) γ) := by
    calc
      (e γ).val = ((coefficient w p i ((intergroup p i γ).val.1),
          (intergroup p i γ).val.2), (intergroup p i γ).val.1) := rfl
      _ = _ := by rw [intergroup_apply]; rfl
  refine ⟨e, h, ?_⟩
  intro e' h'
  exact DFunLike.ext _ _ fun γ ↦ Subtype.ext ((h' γ).trans (h γ).symm)

end Masullo.PartIV.Chapter1.IntermediateQuotient
