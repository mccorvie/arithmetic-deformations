module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGroups
public import Masullo.PartIV.Chapter1.LocalGlobalCharacter
import Masullo.PartIV.Chapter1.IntermediateQuotientUnits_Imports

/-! Complete §IV.1.8 (2026-12-13), the valuation and unit coordinates, pp. 398–400. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Ehat" => Hat Eˣ
local notation "ιv" => Units.map (RingHom.toMonoidHom (algebraMap F E))

/-- Paper: Complete (IV.1.8.2.1), p. 398. A global scalar of order
one at v. Its image need not equal the uniformizer in Place. -/
structure Generator (D : Place g) where
  a : Fˣ
  order : adicOrd D.v (algebraMap F (D.v.adicCompletion F) a.val) = 1

/-- Paper: Complete IV.1.8.2, p. 398. A global element of valuation one exists. -/
theorem generator_nonempty (D : Place g) : Nonempty (Generator D) := by
  obtain ⟨b, hb, hval, -⟩ := D.generator
  obtain ⟨a, rfl⟩ := hb
  have h : Valued.v (algebraMap F (D.v.adicCompletion F) (a : F)) =
      WithZero.exp (-1 : ℤ) := hval
  exact ⟨⟨a, by rw [adicOrd, h, WithZero.log_exp, neg_neg]⟩⟩

/-- Paper: Complete (IV.1.8.2.1), p. 398. The image in Eˣ of the chosen generator. -/
@[expose] def Generator.localScalar (a : Generator D) : Eˣ := ιv a.a

/-- Paper: Complete (IV.1.8.2.1), p. 398. Γ₀ inside the abstract global group D. -/
@[expose] def gamma0 (D : Place g) : Subgroup Fˣ :=
  D.units.comap (Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom)

section

private theorem mem_units_iff_order_zero (x : Eˣ) :
    x ∈ D.units ↔ adicOrd D.v (x : E) = 0 := by
  have hval : x ∈ D.units ↔ Valued.v (x : E) = 1 := by
    rw [Place.units, MonoidHom.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
    · intro hx
      let b : D.v.adicCompletionIntegers F := ⟨x, hx.le⟩
      have hb : IsUnit b :=
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hx
      exact ⟨hb.unit, Units.ext (congrArg Subtype.val hb.unit_spec)⟩
  rw [hval, adicOrd, neg_eq_zero]
  constructor
  · intro h
    rw [h, WithZero.log_one]
  · intro h
    have hnz := (Valuation.ne_zero_iff (Valued.v : Valuation E _)).mpr x.ne_zero
    rw [← WithZero.exp_log hnz, h, WithZero.exp_zero]

end

/-- Paper: Complete IV.1.8.2, p. 398. Global units at v have order zero there and conversely. -/
theorem mem_gamma0 (x : Fˣ) : x ∈ gamma0 D ↔ adicOrd D.v (algebraMap F E x.val) = 0 :=
  mem_units_iff_order_zero (ιv x)

/-- Paper: Complete (IV.1.8.2.1), p. 398. Inclusion in the compact open Γ of §IV.1.6. -/
@[expose] def inclusion (D : Place g) : gamma0 D →* D.units :=
  ((Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom).comp
    (gamma0 D).subtype).codRestrict D.units (fun u ↦ u.property)

/-- Paper: Complete IV.1.8.2, p. 398. Density of the global units at v in the local unit group. -/
theorem inclusion_dense (D : Place g) : DenseRange (inclusion D) := by
  have h : Subtype.val '' Set.range (inclusion D) =
      ((D.denseScalars ⊓ D.units : Subgroup (D.v.adicCompletion F)ˣ) : Set _) := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨⟨u.val, rfl⟩, (inclusion D u).property⟩
    · rintro ⟨⟨u, rfl⟩, hu⟩
      exact ⟨inclusion D ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  exact Subtype.dense_iff.mpr ((congrArg closure h).trans D.density.2.2.2).ge

section

private def localOrder : Eˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (adicOrd D.v (x : E))
  map_one' := ofAdd_eq_one.mpr (by
    simp only [Units.val_one, adicOrd, map_one, WithZero.log_one, neg_zero])
  map_mul' x y := congrArg Multiplicative.ofAdd (by
    rw [Units.val_mul, adicOrd, adicOrd, adicOrd, map_mul,
      WithZero.log_mul ((Valuation.ne_zero_iff _).mpr x.ne_zero)
        ((Valuation.ne_zero_iff _).mpr y.ne_zero), neg_add]
    rfl)

private theorem localOrder_eq_one (x : Eˣ) :
    localOrder (D := D) x = 1 ↔ x ∈ D.units :=
  ofAdd_eq_one.trans (mem_units_iff_order_zero x).symm

private theorem order_of_power {G : Type*} [Group G] (f : G →* Multiplicative ℤ)
    (a : G) (ha : f a = Multiplicative.ofAdd (1 : ℤ)) (n : Multiplicative ℤ) :
    f (a ^ n.toAdd) = n := by
  rw [map_zpow, ha]
  exact (MonoidHom.apply_mint (Multiplicative ℤ) (MonoidHom.id _) n).symm

private theorem existsUnique_power_split {G : Type*} [CommGroup G]
    (f : G →* Multiplicative ℤ) (U : Subgroup G) (hU : ∀ x, x ∈ U ↔ f x = 1)
    (a : G) (ha : f a = Multiplicative.ofAdd (1 : ℤ)) :
    ∃! e : Multiplicative ℤ × U ≃* G, ∀ n u, e (n, u) = a ^ n.toAdd * u.val := by
  let p := (zpowersHom G a).coprod U.subtype
  have hp (n : Multiplicative ℤ) (u : U) : p (n, u) = a ^ n.toAdd * u.val := rfl
  have hf (n : Multiplicative ℤ) (u : U) : f (p (n, u)) = n := by
    rw [hp, map_mul, order_of_power f a ha, (hU _).mp u.property, mul_one]
  have hbij : Function.Bijective p := by
    constructor
    · rintro ⟨n, u⟩ ⟨m, v⟩ h
      have hnm := congrArg f h
      rw [hf, hf] at hnm
      subst m
      rw [hp, hp] at h
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro x
      let n := f x
      have hu : (a ^ n.toAdd)⁻¹ * x ∈ U := (hU _).mpr (by
        rw [map_mul, map_inv, order_of_power f a ha, inv_mul_cancel])
      exact ⟨(n, ⟨_, hu⟩), (hp _ _).trans (mul_inv_cancel_left _ _)⟩
  refine ⟨MulEquiv.ofBijective p hbij, hp, fun e he ↦ MulEquiv.ext ?_⟩
  rintro ⟨n, u⟩
  exact (he n u).trans (hp n u).symm

end

variable (a : Generator D)

/-- Paper: Complete (IV.1.8.2.1) (iv:unitdecomp), p. 398. Abstract global decomposition. -/
theorem global_decomposition :
    ∃! e : Multiplicative ℤ × gamma0 D ≃* Fˣ, ∀ n u,
      e (n, u) = a.a ^ n.toAdd * u.val :=
  existsUnique_power_split (localOrder.comp ιv) (gamma0 D)
    (fun x ↦ (localOrder_eq_one (ιv x)).symm) a.a
    (congrArg Multiplicative.ofAdd a.order)

/-- Paper: Complete (IV.1.8.2.1), p. 398. Local decomposition with the valuation topology. -/
theorem local_decomposition :
    ∃! e : Multiplicative ℤ × D.units ≃ₜ* Eˣ, ∀ n u,
      e (n, u) = a.localScalar ^ n.toAdd * u.val := by
  let f : Eˣ →* Multiplicative ℤ := localOrder
  have ha : f a.localScalar = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg Multiplicative.ofAdd a.order
  obtain ⟨e, he, -⟩ := existsUnique_power_split f D.units
    (fun x ↦ (localOrder_eq_one x).symm) a.localScalar ha
  have hf : Continuous f := by
    apply continuous_of_continuousAt_one f
    apply (continuousAt_const (y := (1 : Multiplicative ℤ))).congr_of_eventuallyEq
    filter_upwards [D.density.2.2.1.mem_nhds D.units.one_mem] with x hx
    exact (localOrder_eq_one x).mpr hx
  have hex (x : Eˣ) : a.localScalar ^ (e.symm x).1.toAdd * (e.symm x).2.val = x :=
    (he (e.symm x).1 (e.symm x).2).symm.trans (e.apply_symm_apply x)
  have hfst (x : Eˣ) : f x = (e.symm x).1 := by
    calc
      f x = f (a.localScalar ^ (e.symm x).1.toAdd * (e.symm x).2.val) :=
        congrArg f (hex x).symm
      _ = (e.symm x).1 := by
        rw [map_mul, order_of_power f a.localScalar ha,
          (localOrder_eq_one _).mpr (e.symm x).2.property, mul_one]
  have hsnd (x : Eˣ) : (a.localScalar ^ (f x).toAdd)⁻¹ * x = (e.symm x).2.val := by
    rw [hfst]
    exact (congrArg ((a.localScalar ^ (e.symm x).1.toAdd)⁻¹ * ·) (hex x).symm).trans
      (inv_mul_cancel_left _ _)
  have hpow : Continuous (fun n : Multiplicative ℤ ↦ a.localScalar ^ n.toAdd) :=
    continuous_of_discreteTopology
  let t : Multiplicative ℤ × D.units ≃ₜ* Eˣ :=
    { e with
      continuous_toFun := ((hpow.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd)).congr (fun z ↦ (he z.1 z.2).symm)
      continuous_invFun := (hf.congr hfst).prodMk
        (Topology.IsInducing.subtypeVal.continuous_iff.mpr
          (((hpow.comp hf).inv.mul continuous_id).congr hsnd)) }
  refine ⟨t, he, fun other hother ↦ ContinuousMulEquiv.ext ?_⟩
  rintro ⟨n, u⟩
  exact (hother n u).trans (he n u).symm

local notation "Zhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
local notation "Ghat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (gamma0 D))
local notation "intZ" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ))
local notation "intD" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ)
local notation "intU" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (gamma0 D))

section

open ProfiniteGrp.ProfiniteCompletion (completion etaFn)
open TauCeti.ProfiniteCompletion
  (continuousMonoidHomEquiv continuousMonoidHomEquiv_symm_apply_etaFn)

private def completionMap (G : Type) [Group G] : G →* completion (GrpCat.of G) :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom

/-- The coordinate map and the product of the two factor maps are inverse on dense images. -/
private theorem completed_product_equiv {X Y C P Q : Type*}
    [Monoid C] [Monoid P] [Monoid Q] [TopologicalSpace C] [TopologicalSpace P]
    [TopologicalSpace Q] [T2Space C] [T2Space P] [T2Space Q] [ContinuousMul C]
    (j : X × Y → C) (hJ : DenseRange j) (i : X → P) (hI : DenseRange i)
    (k : Y → Q) (hK : DenseRange k) (f : C →ₜ* P × Q)
    (r : P →ₜ* C) (s : Q →ₜ* C)
    (hf : ∀ x y, f (j (x, y)) = (i x, k y))
    (hg : ∀ x y, r (i x) * s (k y) = j (x, y)) :
    ∃ e : C ≃ₜ* P × Q, ∀ x y, e (j (x, y)) = (i x, k y) := by
  let g (z : P × Q) := r z.1 * s z.2
  have hcont : Continuous g :=
    (r.continuous.comp continuous_fst).mul (s.continuous.comp continuous_snd)
  have hl : g ∘ f = id := hJ.equalizer (hcont.comp f.continuous) continuous_id
    (funext fun ⟨x, y⟩ ↦ (congrArg g (hf x y)).trans (hg x y))
  have hr : f ∘ g = id := (hI.prodMap hK).equalizer (f.continuous.comp hcont) continuous_id
    (funext fun ⟨x, y⟩ ↦ (congrArg f (hg x y)).trans (hf x y))
  exact ⟨{ toFun := f
           invFun := g
           left_inv := congrFun hl
           right_inv := congrFun hr
           map_mul' := f.map_mul
           continuous_toFun := f.continuous
           continuous_invFun := hcont }, hf⟩

private theorem complete_abstract_product {X Y G : Type} [Group X] [Group Y] [Group G]
    (e : X × Y ≃* G) :
    ∃ d : completion (GrpCat.of G) ≃ₜ* completion (GrpCat.of X) × completion (GrpCat.of Y),
      ∀ x y, d (etaFn (GrpCat.of G) (e (x, y))) =
        (etaFn (GrpCat.of X) x, etaFn (GrpCat.of Y) y) := by
  let p := (completionMap X).prodMap (completionMap Y)
  let f₀ := p.comp e.symm.toMonoidHom
  let f := (continuousMonoidHomEquiv G _).symm f₀
  let q := (completionMap G).comp e.toMonoidHom
  let r₀ := q.comp (MonoidHom.inl X Y)
  let s₀ := q.comp (MonoidHom.inr X Y)
  let r := (continuousMonoidHomEquiv X _).symm r₀
  let s := (continuousMonoidHomEquiv Y _).symm s₀
  have hJ : DenseRange (fun z ↦ etaFn (GrpCat.of G) (e z)) :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of G)).mono (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective v
      exact ⟨z, rfl⟩)
  refine completed_product_equiv _ hJ _
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of X)) _
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Y)) f r s ?_ ?_
  · intro x y
    exact (continuousMonoidHomEquiv_symm_apply_etaFn G _ f₀ (e (x, y))).trans
      (congrArg p (e.symm_apply_apply (x, y)))
  · intro x y
    have hr := continuousMonoidHomEquiv_symm_apply_etaFn X _ r₀ x
    have hs := continuousMonoidHomEquiv_symm_apply_etaFn Y _ s₀ y
    calc
      _ = q (x, 1) * q (1, y) := congrArg₂ (· * ·) hr hs
      _ = q (x, y) := by rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

private theorem complete_local_product {G U : Type} [Group G] [Group U]
    [TopologicalSpace G] [TopologicalSpace U] [IsTopologicalGroup G] [IsTopologicalGroup U]
    [CompactSpace U] [T2Space U] [TotallyDisconnectedSpace U]
    (e : Multiplicative ℤ × U ≃ₜ* G) :
    ∃ b : Hat G ≃ₜ* Zhat × U, ∀ n u, b (eta G (e (n, u))) = (intZ n, u) := by
  let p : Multiplicative ℤ × U →ₜ* Zhat × U :=
    (⟨completionMap (Multiplicative ℤ), continuous_of_discreteTopology⟩ :
      Multiplicative ℤ →ₜ* Zhat).prodMap (ContinuousMonoidHom.id U)
  let f₀ := p.comp e.symm.toContinuousMonoidHom
  let q : G →ₜ* Hat G := ⟨eta G, continuous_eta G⟩
  let r₀ := (q.toMonoidHom.comp e.toMulEquiv.toMonoidHom).comp
    (MonoidHom.inl (Multiplicative ℤ) U)
  let r := (continuousMonoidHomEquiv (Multiplicative ℤ) _).symm r₀
  let s := (q.comp e.toContinuousMonoidHom).comp
    (⟨MonoidHom.inr (Multiplicative ℤ) U, continuous_const.prodMk continuous_id⟩ :
      U →ₜ* Multiplicative ℤ × U)
  have hJ : DenseRange (fun z ↦ eta G (e z)) := (denseRange_eta G).mono (by
    rintro _ ⟨v, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective v
    exact ⟨z, rfl⟩)
  refine completed_product_equiv _ hJ _
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of (Multiplicative ℤ))) _
    Function.surjective_id.denseRange (lift f₀) r s ?_ ?_
  · intro n u
    exact (lift_eta f₀ (e (n, u))).trans (congrArg p (e.symm_apply_apply (n, u)))
  · intro n u
    have hr := continuousMonoidHomEquiv_symm_apply_etaFn (Multiplicative ℤ) _ r₀ n
    calc
      _ = q (e (n, 1)) * q (e (1, u)) := congrArg (· * s u) hr
      _ = q (e (n, u)) := by rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

private theorem extend_unit_inclusion (P : Place g) :
    ∃! l : completion (GrpCat.of (gamma0 P)) →ₜ* P.units,
      ∀ u, l (etaFn (GrpCat.of (gamma0 P)) u) = inclusion P u := by
  let : CompactSpace P.units := isCompact_iff_compactSpace.mp P.density.2.1
  let : TotallyDisconnectedSpace (P.v.adicCompletion F)ˣ :=
    Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let l := (continuousMonoidHomEquiv (gamma0 P) P.units).symm (inclusion P)
  have hl := continuousMonoidHomEquiv_symm_apply_etaFn (gamma0 P) P.units (inclusion P)
  refine ⟨l, hl, fun l' hl' ↦ TauCeti.ProfiniteCompletion.continuousMonoidHom_ext _ ?_⟩
  exact fun u ↦ (hl' u).trans (hl u).symm

end

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. The common valuation
factor and the unit coordinates in both completions, normalized on powers and units. -/
theorem completed_decomposition (a : Generator D) :
    ∃ (d : Dhat ≃ₜ* Zhat × Ghat) (b : Ehat ≃ₜ* Zhat × D.units)
      (l : Ghat →ₜ* D.units),
      (∀ (n : Multiplicative ℤ) (u : gamma0 D),
        d (intD (a.a ^ n.toAdd * u.val)) = (intZ n, intU u)) ∧
      (∀ (n : Multiplicative ℤ) (u : D.units),
        b (eta Eˣ (a.localScalar ^ n.toAdd * u.val)) = (intZ n, u)) ∧
      (∀ u : gamma0 D, l (intU u) = inclusion D u) ∧
      ∀ x, b (lambdaV F D.v x) = ((d x).1, l (d x).2) := by
  obtain ⟨e, he, -⟩ := global_decomposition a
  obtain ⟨t, ht, -⟩ := local_decomposition a
  obtain ⟨d, hd⟩ := complete_abstract_product e
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let : TotallyDisconnectedSpace Eˣ :=
    Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨b, hb⟩ := complete_local_product t
  obtain ⟨l, hl, -⟩ := extend_unit_inclusion D
  have hd' (n : Multiplicative ℤ) (u : gamma0 D) :
      d (intD (a.a ^ n.toAdd * u.val)) = (intZ n, intU u) :=
    congrArg (fun x ↦ d (intD x)) (he n u).symm |>.trans (hd n u)
  have hb' (n : Multiplicative ℤ) (u : D.units) :
      b (eta Eˣ (a.localScalar ^ n.toAdd * u.val)) = (intZ n, u) :=
    congrArg (fun x ↦ b (eta Eˣ x)) (ht n u).symm |>.trans (hb n u)
  refine ⟨d, b, l, hd', hb', hl, ?_⟩
  have hleft : Continuous (fun x ↦ b (lambdaV F D.v x)) :=
    b.continuous.comp (lambdaV F D.v).continuous
  have hright : Continuous (fun x ↦ ((d x).1, l (d x).2)) :=
    (continuous_fst.comp d.continuous).prodMk (l.continuous.comp
      (continuous_snd.comp d.continuous))
  refine congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Fˣ)).equalizer
    hleft hright (funext fun x ↦ ?_))
  obtain ⟨⟨n, u⟩, rfl⟩ := e.surjective x
  simp only [Function.comp_apply]
  rw [he, lambdaV_apply, map_mul, map_zpow, hd']
  exact (hb' n (inclusion D u)).trans (congrArg (intZ n, ·) (hl u).symm)

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. The global unit projection. -/
def globalUnits (a : Generator D) : Dhat →ₜ* Ghat :=
  (ContinuousMonoidHom.snd Zhat Ghat).comp (completed_decomposition a).choose.toContinuousMonoidHom

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 399. The local unit projection. -/
def localUnits (a : Generator D) : Ehat →ₜ* D.units :=
  (ContinuousMonoidHom.snd Zhat D.units).comp
    (completed_decomposition a).choose_spec.choose.toContinuousMonoidHom

/-- Paper: Complete proof of Theorem IV.1.8.1.1, p. 400. Completion of the dense unit inclusion. -/
theorem existsUnique_unitMap (D : Place g) :
    ∃! l : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (gamma0 D)) →ₜ* D.units,
      ∀ u : gamma0 D, l (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (gamma0 D)) u) =
        inclusion D u :=
  extend_unit_inclusion D

/-- Paper: Complete IV.1.8.3, p. 400. The extension of Γ₀ → Γ to the abstract completion. -/
def unitMap (D : Place g) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (gamma0 D)) →ₜ* D.units :=
  (existsUnique_unitMap D).exists.choose

/-- Paper: Complete IV.1.8.3, p. 400. The extension agrees with inclusion on Γ₀. -/
theorem unitMap_apply (u : gamma0 D) : unitMap D (intU u) = inclusion D u :=
  (existsUnique_unitMap D).exists.choose_spec u

/-- Paper: Complete IV.1.8.3, p. 400. The global projection drops the valuation coordinate. -/
theorem globalUnits_apply (n : ℤ) (u : gamma0 D) :
    globalUnits a (intD (a.a ^ n * u.val)) = intU u :=
  congrArg Prod.snd ((completed_decomposition a).choose_spec.choose_spec.choose_spec.1
    (Multiplicative.ofAdd n) u)

/-- Paper: Complete IV.1.8.3, p. 400. The local projection drops the valuation coordinate. -/
theorem localUnits_apply (n : ℤ) (u : D.units) :
    localUnits a (eta Eˣ (a.localScalar ^ n * u.val)) = u :=
  congrArg Prod.snd ((completed_decomposition a).choose_spec.choose_spec.choose_spec.2.1
    (Multiplicative.ofAdd n) u)

/-- Paper: Complete IV.1.8.3, p. 400. The unit coordinates commute with λ_v. -/
theorem units_compatible (x : Dhat) :
    localUnits a (lambdaV F D.v x) = unitMap D (globalUnits a x) := by
  have h := (completed_decomposition a).choose_spec.choose_spec.choose_spec
  have hl : (completed_decomposition a).choose_spec.choose_spec.choose = unitMap D :=
    (existsUnique_unitMap D).unique h.2.2.1 (existsUnique_unitMap D).exists.choose_spec
  exact (congrArg Prod.snd (h.2.2.2 x)).trans (DFunLike.congr_fun hl (globalUnits a x))

end Masullo.PartIV.Chapter1.IntermediateQuotient
