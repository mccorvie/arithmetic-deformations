module

public import Masullo.PartIV.Chapter2.ModuliGroupoid
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Masullo.PartIV.Chapter2.ModuliLocalConditions_Imports

/-! Complete IV.2.2.1, p. 414, and IV.2.2.4, pp. 415–416. Local lattice
comparisons, their base change, and restriction of the moduli problem by full local conditions.
The order-zero condition requires the punctured comparison to identify the two lattices. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII

section LatticeRestriction

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-! ### Local conditions `𝒵_x` via 2-fibre product (p. 414) -/

section LocalConditions

variable {g : Ground F H} {c : CoherentGenerators g}
variable (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)

/-- Paper: Complete IV.2.2.1, p. 414. The source lattice is the Frobenius pullback of
the restriction of the global module to the preceding disc. -/
@[expose] def shtukaSrcLat (X : Shtuka G R r) (x : PunctureIndex F H) :
    Vect (DivisionDisc G x.v x.w R (x.level + 1)) r :=
  let V : Vect (GlobalDisc F H R) r := ⟨X.carrier, X.rank_eq⟩
  let V1 := (Vect.pullback (globalToDivisionDisc G x.v x.w R x.level) r).obj V
  let V2 := (Vect.pullback (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level) r).obj V1
  { carrier := PullbackModule (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
      (PullbackModule (globalToDivisionDisc G x.v x.w R x.level) X.carrier)
    addCommGroup := inferInstance
    module := inferInstance
    finite := V2.finite
    projective := V2.projective
    rank_eq := V2.rank_eq }

/-- Paper: Complete IV.2.2.1, p. 414. The target lattice is the restriction of the global
module to the current disc. -/
@[expose] def shtukaTgtLat (X : Shtuka G R r) (x : PunctureIndex F H) :
    Vect (DivisionDisc G x.v x.w R (x.level + 1)) r :=
  let V : Vect (GlobalDisc F H R) r := ⟨X.carrier, X.rank_eq⟩
  let V1 := (Vect.pullback (globalToDivisionDisc G x.v x.w R (x.level + 1)) r).obj V
  { carrier := PullbackModule (globalToDivisionDisc G x.v x.w R (x.level + 1)) X.carrier
    addCommGroup := inferInstance
    module := inferInstance
    finite := V1.finite
    projective := V1.projective
    rank_eq := V1.rank_eq }

private theorem shtukaToLocalLattice_comm {X Y : Shtuka G R r} (e : ShtukaEquiv X Y)
    (x : PunctureIndex F H) :
    let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
      (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
    (PullbackModule.mapEquiv ι
        (PullbackModule.mapEquiv (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
          (PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R x.level)
            e.toLinearEquiv))).trans
      (((frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level Y.carrier).trans
        (Y.edge x.v x.w x.liesOver x.level)).trans
        (divisionToPuncturedEquiv G x.v x.w R (x.level + 1) Y.carrier).symm) =
      (((frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level X.carrier).trans
        (X.edge x.v x.w x.liesOver x.level)).trans
        (divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier).symm).trans
      (PullbackModule.mapEquiv ι
        (PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R (x.level + 1))
          e.toLinearEquiv)) := by
  dsimp only
  let s := canonicalLocalGround g x.liesOver
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let srcX := frobDivisionToPuncturedEquiv G s R x.level X.carrier
  let srcY := frobDivisionToPuncturedEquiv G s R x.level Y.carrier
  let tgtX := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier
  let tgtY := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) Y.carrier
  let φ := e.toLinearEquiv.toLinearMap
  -- Check naturality of the two reassociations before using the edge square.
  have hsrc : srcY.toLinearMap.comp
        (PullbackModule.map ι (PullbackModule.map (divisionDiscFrob G R s x.level)
          (PullbackModule.map (globalToDivisionDisc G x.v x.w R x.level) φ))) =
      (PullbackModule.map (puncturedDiscFrob G R s x.level)
        (PullbackModule.map (globalToPuncturedDisc G x.v x.w R x.level) φ)).comp
        srcX.toLinearMap := by
    apply PullbackModule.semilinear_ext
    intro z
    induction z using PullbackModule.inductionOn with
    | tmul a z =>
      induction z using PullbackModule.inductionOn with
      | tmul b m =>
        simp only [ι, srcX, srcY, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          PullbackModule.map_tmul, frobDivisionToPuncturedEquiv_tmul]
      | add m n hm hn => rw [PullbackModule.tmul_add, PullbackModule.tmul_add, map_add, map_add, hm, hn]
    | add z w hz hw => rw [PullbackModule.tmul_add, map_add, map_add, hz, hw]
  have htgt : tgtY.toLinearMap.comp
        (PullbackModule.map ι (PullbackModule.map (globalToDivisionDisc G x.v x.w R (x.level + 1)) φ)) =
      (PullbackModule.map (globalToPuncturedDisc G x.v x.w R (x.level + 1)) φ).comp
        tgtX.toLinearMap := by
    apply PullbackModule.semilinear_ext
    intro z
    induction z using PullbackModule.inductionOn with
    | tmul a m =>
      simp only [ι, tgtX, tgtY, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PullbackModule.map_tmul, divisionToPuncturedEquiv_tmul]
    | add z w hz hw => rw [PullbackModule.tmul_add, map_add, map_add, hz, hw]
  apply LinearEquiv.ext
  intro z
  apply tgtY.injective
  have hs := LinearMap.congr_fun hsrc z
  have ht := LinearMap.congr_fun htgt
    (tgtX.symm (X.edge x.v x.w x.liesOver x.level (srcX z)))
  have hc := LinearMap.congr_fun (e.comm x.v x.w x.liesOver x.level) (srcX z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hs ht hc
  simp only [tgtY, LinearEquiv.trans_apply, ← LinearEquiv.coe_toLinearMap (PullbackModule.mapEquiv _ _),
    PullbackModule.mapEquiv_toLinearMap, LinearEquiv.apply_symm_apply]
  exact (congrArg (Y.edge x.v x.w x.liesOver x.level) hs).trans (hc.trans ht.symm)

/-- Paper: Complete IV.2.2.1, p. 414. Functor from `Sht_{G,r}(R)` to the product of local
groupoids of two lattices (`f_{j+1}^* M^+_j`, `M^+_{j+1}`) and a comparison (`α_{w, j+1}`). -/
@[expose] def shtukaToLocalLattice :
    Shtuka G R r ⥤
      PiGroupoid (fun x : PunctureIndex F H =>
        LocalLatticeGroupoid (DivisionDisc G x.v x.w R (x.level + 1))
          (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
          (algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
            (PuncturedDivisionDisc G x.v x.w R (x.level + 1))) r) where
  obj X :=
    ⟨fun x =>
      { srcLat := shtukaSrcLat G R r X x
        tgtLat := shtukaTgtLat G R r X x
        comp :=
          ((frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level
              X.carrier).trans (X.edge x.v x.w x.liesOver x.level)).trans
            (divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier).symm }⟩
  map e :=
    ⟨fun x =>
      { homSrc :=
          PullbackModule.mapEquiv (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
            (PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R x.level) e.toLinearEquiv)
        homTgt :=
          PullbackModule.mapEquiv (globalToDivisionDisc G x.v x.w R (x.level + 1)) e.toLinearEquiv
        comm := by exact shtukaToLocalLattice_comm G R r e x }⟩
  map_id X := by
    apply PiGroupoid.Hom.ext
    intro x
    apply LocalLatticeGroupoid.Hom.ext
    · apply LinearEquiv.toLinearMap_injective
      rw [PullbackModule.mapEquiv_toLinearMap, PullbackModule.mapEquiv_toLinearMap]
      change PullbackModule.map _ (PullbackModule.map _ LinearMap.id) = LinearMap.id
      rw [PullbackModule.map_id, PullbackModule.map_id]
    · apply LinearEquiv.toLinearMap_injective
      rw [PullbackModule.mapEquiv_toLinearMap]
      exact PullbackModule.map_id _ X.carrier
  map_comp {X Y Z} e₁ e₂ := by
    apply PiGroupoid.Hom.ext
    intro x
    apply LocalLatticeGroupoid.Hom.ext
    · apply LinearEquiv.toLinearMap_injective
      change (PullbackModule.mapEquiv _ (PullbackModule.mapEquiv _
          (e₁.toLinearEquiv.trans e₂.toLinearEquiv))).toLinearMap =
        (PullbackModule.mapEquiv _ (PullbackModule.mapEquiv _ e₂.toLinearEquiv)).toLinearMap.comp
          (PullbackModule.mapEquiv _ (PullbackModule.mapEquiv _ e₁.toLinearEquiv)).toLinearMap
      simp only [PullbackModule.mapEquiv_toLinearMap]
      rw [← PullbackModule.map_comp, ← PullbackModule.map_comp]
      rfl
    · apply LinearEquiv.toLinearMap_injective
      change (PullbackModule.mapEquiv _ (e₁.toLinearEquiv.trans e₂.toLinearEquiv)).toLinearMap =
        (PullbackModule.mapEquiv _ e₂.toLinearEquiv).toLinearMap.comp
          (PullbackModule.mapEquiv _ e₁.toLinearEquiv).toLinearMap
      simp only [PullbackModule.mapEquiv_toLinearMap]
      exact PullbackModule.map_comp _ _ _

/-- Characterizing equation for `shtukaToLocalLattice` on lattice carriers. -/
theorem shtukaToLocalLattice_obj_carriers (X : Shtuka G R r) (x : PunctureIndex F H) :
    (((shtukaToLocalLattice G R r).obj X).eval x).srcLat.carrier =
        PullbackModule (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
          (PullbackModule (globalToDivisionDisc G x.v x.w R x.level) X.carrier) ∧
      (((shtukaToLocalLattice G R r).obj X).eval x).tgtLat.carrier =
        PullbackModule (globalToDivisionDisc G x.v x.w R (x.level + 1)) X.carrier := by
  exact ⟨rfl, rfl⟩

/-- Paper: Complete IV.2.2.1, p. 414. The local lattice comparison is the edge `α_{w,j+1}`
transported to the punctured pullbacks of the two lattices. -/
theorem shtukaToLocalLattice_obj_comp (X : Shtuka G R r) (x : PunctureIndex F H) :
    (((shtukaToLocalLattice G R r).obj X).eval x).comp =
      ((frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level
          X.carrier).trans (X.edge x.v x.w x.liesOver x.level)).trans
        (divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier).symm := by
  rfl

/-- Inclusion functor `∏_x FullSubgroupoid (Z x) ⥤ ∏_x 𝒞 x` for a family of full subgroupoids. -/
@[expose] def piFullSubgroupoidIncl {ι : Type*} {𝒞 : ι → Type*} [∀ x, Groupoid (𝒞 x)]
    (Z : ∀ x, 𝒞 x → Prop) :
    PiGroupoid (fun x => FullSubgroupoid (Z x)) ⥤ PiGroupoid 𝒞 where
  obj y := ⟨fun x => (y.eval x).val⟩
  map f := ⟨fun x => f.eval x⟩
  map_id _ := by apply PiGroupoid.Hom.ext; intro _; rfl
  map_comp _ _ := by apply PiGroupoid.Hom.ext; intro _; rfl

/-- Paper: Complete IV.2.2.1, p. 414. The pointwise two-fibre product for predicates on the
local lattice-comparison groupoids at a single parameter ring. -/
@[expose] def ShtukaWithLocalCondition.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)
    (Z : ∀ x : PunctureIndex F H,
      LocalLatticeGroupoid.{max uH uR, max uH uR, max uH uR uM}
        (DivisionDisc G x.v x.w R (x.level + 1))
        (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
        (algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
          (PuncturedDivisionDisc G x.v x.w R (x.level + 1))) r → Prop) : Type _ :=
  TwoFiberProduct (shtukaToLocalLattice.{uF, uH, uR, uM} G R r) (piFullSubgroupoidIncl Z)

instance instGroupoidShtukaWithLocalCondition.{uF, uH, uR, uM}
    {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
    (R : Type uR) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)
    (Z : ∀ x : PunctureIndex F H,
      LocalLatticeGroupoid.{max uH uR, max uH uR, max uH uR uM}
        (DivisionDisc G x.v x.w R (x.level + 1))
        (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
        (algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
          (PuncturedDivisionDisc G x.v x.w R (x.level + 1))) r → Prop) :
    Groupoid (ShtukaWithLocalCondition.{uF, uH, uR, uM} G R r Z) :=
  inferInstanceAs (Groupoid (TwoFiberProduct
    (shtukaToLocalLattice.{uF, uH, uR, uM} G R r) (piFullSubgroupoidIncl Z)))

end LocalConditions

end LatticeRestriction

section LatticeBaseChange

/-- The commuting ring square identifies the two orders of scalar extension to the new
punctured disc. -/
@[expose] def puncturedPullbackEquiv {A B P Q : Type*}
    [CommRing A] [CommRing B] [CommRing P] [CommRing Q]
    (f : A →+* B) (k : P →+* Q) {ι : A →+* P} {ι' : B →+* Q}
    (h : k.comp ι = ι'.comp f) {M : Type*} [AddCommGroup M] [Module A M] :
    PullbackModule ι' (PullbackModule f M) ≃ₗ[Q] PullbackModule k (PullbackModule ι M) :=
  ((PullbackModule.compEquiv f ι' M).trans (PullbackModule.congr h.symm M)).trans
    (PullbackModule.compEquiv ι k M).symm

section

variable {A B P Q : Type*} [CommRing A] [CommRing B] [CommRing P] [CommRing Q]

private theorem puncturedPullbackEquiv_def (f : A →+* B) (k : P →+* Q)
    {ι : A →+* P} {ι' : B →+* Q} (h : k.comp ι = ι'.comp f)
    {M : Type*} [AddCommGroup M] [Module A M] :
    puncturedPullbackEquiv f k h (M := M) =
      ((PullbackModule.compEquiv f ι' M).trans (PullbackModule.congr h.symm M)).trans
        (PullbackModule.compEquiv ι k M).symm := rfl

private theorem puncturedPullbackEquiv_natural (f : A →+* B) (k : P →+* Q)
    {ι : A →+* P} {ι' : B →+* Q} (h : k.comp ι = ι'.comp f)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) :
    (PullbackModule.mapEquiv ι' (PullbackModule.mapEquiv f e)).trans
        (puncturedPullbackEquiv f k h) =
      (puncturedPullbackEquiv f k h).trans
        (PullbackModule.mapEquiv k (PullbackModule.mapEquiv ι e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    simp (config := { congrConsts := false }) only
      [↓puncturedPullbackEquiv_def, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      PullbackModule.mapEquiv_tmul, PullbackModule.compEquiv_tmul,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.congr_tmul]
  | add z w hz hw => rw [PullbackModule.tmul_add, map_add, map_add, hz, hw]

private theorem pullbackMapEquiv_trans (k : P →+* Q)
    {M N T : Type*} [AddCommGroup M] [Module P M] [AddCommGroup N] [Module P N]
    [AddCommGroup T] [Module P T] (e : M ≃ₗ[P] N) (d : N ≃ₗ[P] T) :
    PullbackModule.mapEquiv k (e.trans d) =
      (PullbackModule.mapEquiv k e).trans (PullbackModule.mapEquiv k d) := by
  apply LinearEquiv.toLinearMap_injective
  simp only [LinearEquiv.coe_trans, PullbackModule.mapEquiv_toLinearMap, PullbackModule.map_comp]

private theorem pullbackMapEquiv_symm (k : P →+* Q)
    {M N : Type*} [AddCommGroup M] [Module P M] [AddCommGroup N] [Module P N]
    (e : M ≃ₗ[P] N) :
    PullbackModule.mapEquiv k e.symm = (PullbackModule.mapEquiv k e).symm := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro n
  simp only [LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_tmul,
    PullbackModule.mapEquiv_symm_tmul]

private theorem pullback_ext_comp {f : A →+* B} {k : B →+* Q}
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module Q N]
    {φ ψ : PullbackModule f M →ₛₗ[k] N}
    (h : letI : RingHomCompTriple f k (k.comp f) := ⟨rfl⟩
         φ.comp (PullbackModule.toBase f M) = ψ.comp (PullbackModule.toBase f M)) : φ = ψ := by
  apply PullbackModule.semilinear_ext
  intro m
  simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using LinearMap.congr_fun h m

private theorem puncturedPullbackEquiv_tmul (f : A →+* B) (k : P →+* Q)
    {ι : A →+* P} {ι' : B →+* Q} (h : k.comp ι = ι'.comp f)
    {M : Type*} [AddCommGroup M] [Module A M] (q : Q) (b : B) (m : M) :
    puncturedPullbackEquiv f k h (PullbackModule.tmul ι' q (PullbackModule.tmul f b m)) =
      PullbackModule.tmul k (q * ι' b) (PullbackModule.tmul ι 1 m) := by
  simp (config := { congrConsts := false }) only
    [↓puncturedPullbackEquiv_def, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

end

variable {A B P Q : Type*} [CommRing A] [CommRing B] [CommRing P] [CommRing Q]
variable {ι : A →+* P} {ι' : B →+* Q} {r : ℕ}
variable (f : A →+* B) (k : P →+* Q)

/-- The two lattices extend along the disc map and the comparison extends along the
punctured-disc map. -/
@[expose] def pullbackLattices (h : k.comp ι = ι'.comp f)
    (X : LocalLatticeGroupoid A P ι r) : LocalLatticeGroupoid B Q ι' r where
  srcLat := (Vect.pullback f r).obj X.srcLat
  tgtLat := (Vect.pullback f r).obj X.tgtLat
  comp := ((puncturedPullbackEquiv f k h).trans (PullbackModule.mapEquiv k X.comp)).trans
    (puncturedPullbackEquiv f k h).symm

private theorem pullbackLattices_comm (h : k.comp ι = ι'.comp f)
    {X Y : LocalLatticeGroupoid A P ι r} (e : X ⟶ Y) :
    (Vect.pullback ι' r).map ((Vect.pullback f r).map e.homSrc) ≫
        (pullbackLattices f k h Y).comp =
      (pullbackLattices f k h X).comp ≫
        (Vect.pullback ι' r).map ((Vect.pullback f r).map e.homTgt) := by
  let es : X.srcLat.carrier ≃ₗ[A] Y.srcLat.carrier := e.homSrc
  let et : X.tgtLat.carrier ≃ₗ[A] Y.tgtLat.carrier := e.homTgt
  let cX : PullbackModule ι X.srcLat.carrier ≃ₗ[P] PullbackModule ι X.tgtLat.carrier := X.comp
  let cY : PullbackModule ι Y.srcLat.carrier ≃ₗ[P] PullbackModule ι Y.tgtLat.carrier := Y.comp
  have hcomm : (PullbackModule.mapEquiv ι es).trans cY =
      cX.trans (PullbackModule.mapEquiv ι et) := e.comm
  change (PullbackModule.mapEquiv ι' (PullbackModule.mapEquiv f es)).trans
      (((puncturedPullbackEquiv f k h).trans (PullbackModule.mapEquiv k cY)).trans
        (puncturedPullbackEquiv f k h).symm) =
    (((puncturedPullbackEquiv f k h).trans (PullbackModule.mapEquiv k cX)).trans
      (puncturedPullbackEquiv f k h).symm).trans
        (PullbackModule.mapEquiv ι' (PullbackModule.mapEquiv f et))
  apply LinearEquiv.ext
  intro z
  apply (puncturedPullbackEquiv f k h (M := Y.tgtLat.carrier)).injective
  have hsrc := LinearEquiv.congr_fun (puncturedPullbackEquiv_natural f k h es) z
  have htgt := LinearEquiv.congr_fun (puncturedPullbackEquiv_natural f k h et)
    ((puncturedPullbackEquiv f k h).symm
      (PullbackModule.mapEquiv k cX (puncturedPullbackEquiv f k h z)))
  have hk := congrArg (PullbackModule.mapEquiv k) hcomm
  simp only [pullbackMapEquiv_trans] at hk
  have hz := LinearEquiv.congr_fun hk (puncturedPullbackEquiv f k h z)
  simp (config := { congrConsts := false }) only
    [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hsrc htgt hz ⊢
  rw [hsrc, hz, htgt]

/-- Paper: Complete IV.2.2.1, p. 414. A commuting square of disc and punctured-disc rings
extends both lattices along the unpunctured map and the comparison along the punctured map. -/
@[expose] def LocalLatticeGroupoid.baseChange (h : k.comp ι = ι'.comp f) :
    LocalLatticeGroupoid A P ι r ⥤ LocalLatticeGroupoid B Q ι' r where
  obj := pullbackLattices f k h
  map e := ⟨(Vect.pullback f r).map e.homSrc, (Vect.pullback f r).map e.homTgt,
    by exact pullbackLattices_comm f k h e⟩
  map_id _ := LocalLatticeGroupoid.Hom.ext ((Vect.pullback f r).map_id _)
    ((Vect.pullback f r).map_id _)
  map_comp e d := LocalLatticeGroupoid.Hom.ext ((Vect.pullback f r).map_comp e.homSrc d.homSrc)
    ((Vect.pullback f r).map_comp e.homTgt d.homTgt)

end LatticeBaseChange

section LocalSubstacks

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (x : PunctureIndex F H) (r : ℕ)

/-- Paper: Complete IV.2.2.1, p. 414. Local lattice groupoid at a given puncture and parameter. -/
@[expose] def LocalLattice (R : Type u) [CommRing R] [Algebra (𝓞 F) R] : Type (u + 1) :=
  LocalLatticeGroupoid.{u, u, u} (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1)) (algebraMap _ _) r

instance instGroupoidLocalLattice (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    Groupoid (LocalLattice G x r R) :=
  inferInstanceAs (Groupoid (LocalLatticeGroupoid _ _ _ r))

/-- Paper: Complete IV.2.2.1, p. 414. Change parameters in the local lattice groupoid. -/
@[expose] def LocalLattice.baseChange {R S : Type u}
    [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S) :
    LocalLattice G x r R ⥤ LocalLattice G x r S :=
  LocalLatticeGroupoid.baseChange (DivisionDisc.baseChange G x.v x.w (x.level + 1) f)
    (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f)
    (RingHom.ext (PuncturedDivisionDisc.baseChange_algebraMap G x.v x.w (x.level + 1) f))

/-- Paper: Complete IV.2.2.1, p. 414. Restriction of the global module and its
comparison to a specified puncture. -/
@[expose] def shtukaLocalLattice (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    Shtuka.{u, u, u, u} G R r ⥤ LocalLattice G x r R where
  obj X := ((shtukaToLocalLattice G R r).obj X).eval x
  map e := ((shtukaToLocalLattice G R r).map e).eval x
  map_id X := congrArg (fun e => PiGroupoid.Hom.eval e x)
    ((shtukaToLocalLattice G R r).map_id X)
  map_comp e d := congrArg (fun f => PiGroupoid.Hom.eval f x)
    ((shtukaToLocalLattice G R r).map_comp e d)

/-- Paper: Complete IV.2.2.1, p. 414. Local restriction commutes with change of parameters. -/
theorem shtukaLocalLattice_baseChange {R S : Type u}
    [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S) :
    Nonempty ((shtukaLocalLattice G x r R ⋙ LocalLattice.baseChange G x r f) ≅
      (Shtuka.pullback G f r ⋙ shtukaLocalLattice G x r S)) := by
  let s := canonicalLocalGround g x.liesOver
  let b := GlobalDisc.baseChange F H f
  let bD (j : ℕ) := DivisionDisc.baseChange G x.v x.w j f
  let bP (j : ℕ) := PuncturedDivisionDisc.baseChange G x.v x.w j f
  let dR (j : ℕ) := globalToDivisionDisc G x.v x.w R j
  let dS (j : ℕ) := globalToDivisionDisc G x.v x.w S j
  let pR (j : ℕ) := globalToPuncturedDisc G x.v x.w R j
  let pS (j : ℕ) := globalToPuncturedDisc G x.v x.w S j
  let fR := divisionDiscFrob G R s x.level
  let fS := divisionDiscFrob G S s x.level
  let fpR := puncturedDiscFrob G R s x.level
  let fpS := puncturedDiscFrob G S s x.level
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let ι' := algebraMap (DivisionDisc G x.v x.w S (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w S (x.level + 1))
  let hι : (bP (x.level + 1)).comp ι = ι'.comp (bD (x.level + 1)) :=
    RingHom.ext (PuncturedDivisionDisc.baseChange_algebraMap G x.v x.w (x.level + 1) f)
  have hd (j : ℕ) : (bD j).comp (dR j) = (dS j).comp b := by
    simp only [b, bD, dR, dS, globalToDivisionDisc, ← RingHom.comp_assoc,
      DivisionDisc.baseChange_comp_toDivisionDisc]
    rw [RingHom.comp_assoc, LocalDisc.baseChange_comp_localFamilyDiscMap, RingHom.comp_assoc]
  have hf : (bD (x.level + 1)).comp fR = fS.comp (bD x.level) :=
    DivisionDisc.baseChange_comp_divisionDiscFrob G s x.level f
  have hp (j : ℕ) : (bP j).comp (pR j) = (pS j).comp b :=
    PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G x.v x.w j f
  have hfp : (bP (x.level + 1)).comp fpR = fpS.comp (bP x.level) :=
    PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob G s x.level f
  have hs : (fpS.comp (pS x.level)).comp b = (bP (x.level + 1)).comp (fpR.comp (pR x.level)) := by
    rw [RingHom.comp_assoc, ← hp, ← RingHom.comp_assoc]
    rw [← RingHom.comp_assoc (pR x.level) fpR (bP (x.level + 1)), hfp]
  let et (j : ℕ) (M : Type u) [AddCommGroup M] [Module (GlobalDisc F H R) M] :=
    puncturedPullbackEquiv (dR j) (dS j) (hd j).symm (M := M)
  let es (M : Type u) [AddCommGroup M] [Module (GlobalDisc F H R) M] :=
    (puncturedPullbackEquiv fR fS hf.symm (M := PullbackModule (dR x.level) M)).trans
      (PullbackModule.mapEquiv fS (et x.level M))
  let pt (M : Type u) [AddCommGroup M] [Module (GlobalDisc F H R) M] :=
    puncturedPullbackEquiv (pR (x.level + 1)) (pS (x.level + 1)) (hp (x.level + 1)).symm (M := M)
  let ps (M : Type u) [AddCommGroup M] [Module (GlobalDisc F H R) M] :=
    (((PullbackModule.compEquiv (pS x.level) fpS (PullbackModule b M)).trans
      (PullbackModule.compEquiv b (fpS.comp (pS x.level)) M)).trans
        ((PullbackModule.congr hs M).trans
          (PullbackModule.compEquiv (fpR.comp (pR x.level)) (bP (x.level + 1)) M).symm)).trans
      (PullbackModule.mapEquiv (bP (x.level + 1)) (PullbackModule.compEquiv (pR x.level) fpR M).symm)
  let comp (X : Shtuka.{u, u, u, u} G R r) :
      ((shtukaLocalLattice G x r R ⋙ LocalLattice.baseChange G x r f).obj X) ⟶
        ((Shtuka.pullback G f r ⋙ shtukaLocalLattice G x r S).obj X) := by
    let M := X.carrier
    let sR := frobDivisionToPuncturedEquiv G s R x.level M
    let sS := frobDivisionToPuncturedEquiv G s S x.level (PullbackModule b M)
    let tR := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) M
    let tS := divisionToPuncturedEquiv G x.v x.w S (x.level + 1) (PullbackModule b M)
    let sqSrc := puncturedPullbackEquiv (bD (x.level + 1)) (bP (x.level + 1)) hι
      (M := PullbackModule fR (PullbackModule (dR x.level) M))
    let sqTgt := puncturedPullbackEquiv (bD (x.level + 1)) (bP (x.level + 1)) hι
      (M := PullbackModule (dR (x.level + 1)) M)
    let α := X.edge x.v x.w x.liesOver x.level
    let α' := Shtuka.pullbackEdge G f x.liesOver x.level α
    -- The edge passes through the old punctured modules after extension to the new ring.
    have hα : α' = ((ps M).trans (PullbackModule.mapEquiv (bP (x.level + 1)) α)).trans (pt M) := by
      apply LinearEquiv.ext
      intro z
      simp (config := { congrConsts := false }) only
        [α', Shtuka.pullbackEdge, ps, pt, ↓puncturedPullbackEquiv_def, b, bP, pR, pS, fpR, fpS, s, M,
        pullbackMapEquiv_trans, LinearEquiv.trans_apply]
    -- Each transport square agrees on the image of the global module in the iterated pullback.
    have hsrc : ((PullbackModule.mapEquiv ι' (es M)).trans sS).trans (ps M) =
        sqSrc.trans (PullbackModule.mapEquiv (bP (x.level + 1)) sR) := by
      apply LinearEquiv.toLinearMap_injective
      apply pullback_ext_comp
      apply pullback_ext_comp
      apply pullback_ext_comp
      apply pullback_ext_comp
      apply LinearMap.ext
      intro m
      simp (config := { congrConsts := false }) only
        [LinearMap.comp_apply, PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, ps, es, et, sqSrc, sR, sS, ι, ι', fR, fS, fpR, fpS, dR, dS, pR, pS,
        PullbackModule.mapEquiv_tmul, PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul,
        PullbackModule.compEquiv_symm_tmul, puncturedPullbackEquiv_tmul,
        frobDivisionToPuncturedEquiv_tmul, map_one, mul_one]
    have htgt : (PullbackModule.mapEquiv ι' (et (x.level + 1) M)).trans tS =
        (sqTgt.trans (PullbackModule.mapEquiv (bP (x.level + 1)) tR)).trans (pt M) := by
      apply LinearEquiv.toLinearMap_injective
      apply pullback_ext_comp
      apply pullback_ext_comp
      apply pullback_ext_comp
      apply LinearMap.ext
      intro m
      simp (config := { congrConsts := false }) only
        [LinearMap.comp_apply, PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, et, pt, sqTgt, tR, tS, ι, ι', dR, dS, pR, pS, PullbackModule.mapEquiv_tmul,
        puncturedPullbackEquiv_tmul, divisionToPuncturedEquiv_tmul, map_one, mul_one]
    refine ⟨es M, et (x.level + 1) M, ?_⟩
    change (PullbackModule.mapEquiv ι' (es M)).trans ((sS.trans α').trans tS.symm) =
      ((sqSrc.trans (PullbackModule.mapEquiv (bP (x.level + 1)) ((sR.trans α).trans tR.symm))).trans
        sqTgt.symm).trans (PullbackModule.mapEquiv ι' (et (x.level + 1) M))
    apply LinearEquiv.ext
    intro z
    apply tS.injective
    have hz := LinearEquiv.congr_fun hsrc z
    have hw := LinearEquiv.congr_fun htgt
      (sqTgt.symm (PullbackModule.mapEquiv (bP (x.level + 1)) ((sR.trans α).trans tR.symm) (sqSrc z)))
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hz hw ⊢
    rw [hα]
    simp only [LinearEquiv.trans_apply]
    rw [hz, hw]
    simp only [pullbackMapEquiv_trans, pullbackMapEquiv_symm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  refine ⟨NatIso.ofComponents (fun X => asIso (comp X)) ?_⟩
  intro X Y e
  apply LocalLatticeGroupoid.Hom.ext
  · change (PullbackModule.mapEquiv (bD (x.level + 1))
        (PullbackModule.mapEquiv fR (PullbackModule.mapEquiv (dR x.level) e.toLinearEquiv))).trans
          (es Y.carrier) = (es X.carrier).trans
        (PullbackModule.mapEquiv fS
          (PullbackModule.mapEquiv (dS x.level) (PullbackModule.mapEquiv b e.toLinearEquiv)))
    apply LinearEquiv.toLinearMap_injective
    apply pullback_ext_comp
    apply pullback_ext_comp
    apply pullback_ext_comp
    apply LinearMap.ext
    intro m
    simp (config := { congrConsts := false }) only
      [LinearMap.comp_apply, PullbackModule.toBase_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, es, et, PullbackModule.mapEquiv_tmul, puncturedPullbackEquiv_tmul,
      map_one, mul_one]
  · exact puncturedPullbackEquiv_natural (dR (x.level + 1)) (dS (x.level + 1))
      (hd (x.level + 1)).symm e.toLinearEquiv

/-- Paper: Complete IV.2.2.1, p. 414. A local condition is a replete full substack condition
on the local lattices, stable under parameter change and detected by faithfully flat covers
and by restrictions to the components of a finite disjoint union. -/
structure LocalCondition where
  mem (R : Type u) [CommRing R] [Algebra (𝓞 F) R] : LocalLattice G x r R → Prop
  iso {R : Type u} [CommRing R] [Algebra (𝓞 F) R] {X Y : LocalLattice G x r R} :
    (X ⟶ Y) → mem R X → mem R Y
  pull {R S : Type u} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
      (f : R →ₐ[𝓞 F] S) (X : LocalLattice G x r R) :
    mem R X → mem S ((LocalLattice.baseChange G x r f).obj X)
  local_ff {R S : Type u} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
      [Algebra R S] [IsScalarTower (𝓞 F) R S] (_ : Module.FaithfullyFlat R S)
      (X : LocalLattice G x r R) :
    mem S ((LocalLattice.baseChange G x r (IsScalarTower.toAlgHom (𝓞 F) R S)).obj X) → mem R X
  empty (R : Type u) [CommRing R] [Algebra (𝓞 F) R] [Subsingleton R]
      (X : LocalLattice G x r R) : mem R X
  prod {R S : Type u} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]
      (X : LocalLattice G x r (R × S)) :
    mem R ((LocalLattice.baseChange G x r (AlgHom.fst (𝓞 F) R S)).obj X) →
    mem S ((LocalLattice.baseChange G x r (AlgHom.snd (𝓞 F) R S)).obj X) → mem (R × S) X

/-- Paper: Complete IV.2.2.1, p. 414. The full substack with unrestricted local comparisons. -/
@[expose] def LocalCondition.unrestricted : LocalCondition G x r where
  mem := fun R [_inst : CommRing R] [_instA : Algebra (𝓞 F) R] _ => True
  iso _ _ := trivial
  pull _ _ _ := trivial
  local_ff _ _ _ := trivial
  empty := fun R [_inst : CommRing R] [_instA : Algebra (𝓞 F) R] [_h : Subsingleton R] _ => trivial
  prod _ _ _ := trivial

/-- Paper: Complete IV.2.2.1, p. 414, and IV.2.2.4, p. 415. The order-zero condition requires
the comparison to extend an isomorphism of the two lattices. -/
@[expose] def LocalLattice.IsZeroOrder (R : Type u) [CommRing R] [Algebra (𝓞 F) R]
    (X : LocalLattice G x r R) : Prop :=
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  ∃ e : X.srcLat ⟶ X.tgtLat, (Vect.pullback ι r).map e = X.comp

theorem LocalLattice.IsZeroOrder.of_iso {R : Type u} [CommRing R] [Algebra (𝓞 F) R]
    {X Y : LocalLattice G x r R} (f : X ⟶ Y) (h : LocalLattice.IsZeroOrder G x r R X) :
    LocalLattice.IsZeroOrder G x r R Y := by
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  obtain ⟨e, he⟩ := h
  change (Vect.pullback ι r).map e = X.comp at he
  refine ⟨Groupoid.inv f.homSrc ≫ e ≫ f.homTgt, ?_⟩
  change (Vect.pullback ι r).map (Groupoid.inv f.homSrc ≫ e ≫ f.homTgt) = Y.comp
  rw [Functor.map_comp, Functor.map_comp, he, ← f.comm, ← Category.assoc,
    ← Functor.map_comp, Groupoid.inv_comp, (Vect.pullback ι r).map_id, Category.id_comp]

theorem LocalLattice.IsZeroOrder.baseChange {R S : Type u} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S) (X : LocalLattice G x r R)
    (h : LocalLattice.IsZeroOrder G x r R X) :
    LocalLattice.IsZeroOrder G x r S ((LocalLattice.baseChange G x r f).obj X) := by
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let ι' := algebraMap (DivisionDisc G x.v x.w S (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w S (x.level + 1))
  let d := DivisionDisc.baseChange G x.v x.w (x.level + 1) f
  let p := PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f
  let hsq : p.comp ι = ι'.comp d :=
    RingHom.ext (PuncturedDivisionDisc.baseChange_algebraMap G x.v x.w (x.level + 1) f)
  obtain ⟨e, he⟩ := h
  let φ : X.srcLat.carrier ≃ₗ[DivisionDisc G x.v x.w R (x.level + 1)] X.tgtLat.carrier := e
  let cX : PullbackModule ι X.srcLat.carrier ≃ₗ[PuncturedDivisionDisc G x.v x.w R (x.level + 1)]
      PullbackModule ι X.tgtLat.carrier := X.comp
  have hc : PullbackModule.mapEquiv ι φ = cX := he
  refine ⟨(Vect.pullback d r).map e, ?_⟩
  change PullbackModule.mapEquiv ι' (PullbackModule.mapEquiv d φ) =
    ((puncturedPullbackEquiv d p hsq).trans (PullbackModule.mapEquiv p cX)).trans
      (puncturedPullbackEquiv d p hsq).symm
  rw [← hc, ← puncturedPullbackEquiv_natural d p hsq φ, LinearEquiv.trans_assoc,
    LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]

/-! ### Detecting order zero on a cover

In the notation of Complete IV.2.2.2, pp. 414–415, write `d` for the division factor.
We test the comparison and its inverse in finite free coordinates. An entry `b / d^n`
is integral exactly when `d^n ∣ b`, since puncturing is injective. This test only uses
`b` modulo `d^n`, so we can represent it before completion. Clearing the uniformizer
denominator then leaves a divisibility test in the local power series ring. -/

section Puncturing

open PowerSeries

-- At a finite coefficient stage the error from a pure power of X is nilpotent.
private theorem regular_series_stage {V T : Type*} [CommRing V] [CommRing T]
    (π : V) (d : PowerSeries V) (n : ℕ)
    (hd : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) d = X ^ n)
    (f : V →+* T) (m : ℕ) (hf : f π ^ m = 0) :
    IsRegular (PowerSeries.map f d) := by
  have hdvd (i : ℕ) : π ∣ coeff i (X ^ n - d) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map,
      map_sub, map_pow, map_X, hd, sub_self, map_zero]
  choose b hb using hdvd
  have he : X ^ n - d = C π * PowerSeries.mk b := by
    apply PowerSeries.ext
    intro i
    rw [hb, coeff_C_mul, coeff_mk]
  have hzero : (X ^ n - PowerSeries.map f d) ^ m = 0 := by
    have h := congrArg (PowerSeries.map f) he
    rw [map_sub, map_pow, map_X, map_mul, map_C] at h
    rw [h, mul_pow, ← map_pow, hf, map_zero, zero_mul]
  rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul]
  intro z hz
  have eq (i : ℕ) : (X ^ n) ^ i * z = (X ^ n - PowerSeries.map f d) ^ i * z := by
    induction i with
    | zero => rw [pow_zero, pow_zero]
    | succ i ih =>
      rw [pow_succ', mul_assoc, ih, pow_succ, mul_assoc, sub_mul, hz, sub_zero, mul_left_comm]
  have hx : IsRegular (X : PowerSeries T) := ⟨X_mul_injective, mul_X_injective⟩
  exact ((hx.pow n).pow m).left (by dsimp only; rw [eq, hzero, zero_mul, mul_zero])

private theorem family_factor_regular (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    IsRegular (familyDivisionFactor G x.v x.w R (x.level + 1)) := by
  let s := canonicalLocalGround g x.liesOver
  let π := canonicalLocalUniformizer x.v
  have hπ := canonicalLocalUniformizer_irreducible x.v
  have hd := G.localDivisionFactor_mod_uniformizer s π hπ x.level
  let p := LocalCoeffRing.π F H x.w R
  let f := LocalCoeffRing.fromInt F H x.w R
  have hz (m : ℕ) : (p m).comp f (s.intMap π) ^ m = 0 := by
    rw [← map_pow, RingHom.comp_apply, LocalCoeffRing.π_fromInt]
    have ht : algebraMap (x.w.adicCompletionIntegers H) (LocalCoeffQuot H x.w m)
        (s.intMap π ^ m) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← localUniformizer_span_eq_maximalIdeal s π hπ, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    rw [ht, TensorProduct.zero_tmul]
  suffices IsRegular (PowerSeries.map f (G.localDivisionFactor x.v x.w (x.level + 1))) from this
  rw [← isLeftRegular_iff_isRegular]
  intro a b hab
  apply PowerSeries.ext
  intro i
  apply (LocalCoeffRing.isRingTowerLimit F H x.w R).ext
  intro m
  have h := regular_series_stage _ _ _ hd ((p m).comp f) m (hz m)
  rw [PowerSeries.map_comp, RingHom.comp_apply] at h
  rw [← coeff_map, ← coeff_map]
  exact congrArg (coeff i) (h.left (by
    simpa only [map_mul] using congrArg (PowerSeries.map (p m)) hab))

private theorem puncturing_injective (R : Type u) [CommRing R] [Algebra (𝓞 F) R] :
    Function.Injective (algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
      (PuncturedDivisionDisc G x.v x.w R (x.level + 1))) := by
  have hr : IsRegular (divisionFactorInv G x.v x.w R (x.level + 1)) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (IsLocalization.nonZeroDivisors_le_comap
        (Submonoid.powers (localDiscUniformizer F H x.v x.w R)) (LocalDiscInv F H x.v x.w R)
        (family_factor_regular G x R).mem_nonZeroDivisors)
  have hd : IsRegular (divisionFactorDisc G x.v x.w R (x.level + 1)) := hr.adicCompletion
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr hd.mem_nonZeroDivisors)

end Puncturing

section LatticeEntries

variable {A B P Q : Type u} [CommRing A] [CommRing B] [CommRing P] [CommRing Q]
variable {ι : A →+* P} {ι' : B →+* Q}
variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

-- Test all coordinates in finite free modules, so that no choice of a splitting
-- needs to be compatible with base change.
private def IsLatticeEntry (e : PullbackModule ι M ≃ₗ[P] PullbackModule ι N) (a : P) : Prop :=
  ∃ (m : M) (n : ℕ) (l : N →ₗ[A] (Fin n → A)) (i : Fin n),
    PullbackModule.piEquiv ι n (PullbackModule.map ι l (e (PullbackModule.tmul ι 1 m))) i = a

private theorem lattice_toBase_injective [Module.Flat A N] (hi : Function.Injective ι) :
    Function.Injective (PullbackModule.toBase ι N) := by
  let l : A →ₗ[A] ScalarTarget ι := Algebra.linearMap A (ScalarTarget ι)
  have hl : Function.Injective l := hi
  intro a b h
  apply (TensorProduct.lid A N).symm.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := N) l hl
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, show l 1 = 1 from ι.map_one]
  rw [PullbackModule.toBase_apply, PullbackModule.toBase_apply] at h
  exact h

private theorem lift_integral_entries [Module.Finite A N] [Module.Projective A N]
    (hi : Function.Injective ι) (e : PullbackModule ι M ≃ₗ[P] PullbackModule ι N)
    (h : ∀ a, IsLatticeEntry e a → ∃ b, ι b = a) :
    ∃ u : M →ₗ[A] N, ∀ m, PullbackModule.toBase ι N (u m) = e (PullbackModule.toBase ι M m) := by
  obtain ⟨n, σ, hσ⟩ := Module.Finite.exists_fin' A N
  obtain ⟨l, hl⟩ := Module.projective_lifting_property σ LinearMap.id hσ
  have hex (m : M) : ∃ y, PullbackModule.toBase ι N y = e (PullbackModule.toBase ι M m) := by
    let z := e (PullbackModule.tmul ι 1 m)
    have hc (i : Fin n) : ∃ b, ι b = PullbackModule.piEquiv ι n (PullbackModule.map ι l z) i :=
      h _ ⟨m, n, l, i, rfl⟩
    choose b hb using hc
    have he : PullbackModule.tmul ι 1 b = PullbackModule.map ι l z := by
      apply (PullbackModule.piEquiv ι n).injective
      funext i
      simp only [PullbackModule.piEquiv_tmul, one_mul, hb]
    refine ⟨σ b, ?_⟩
    rw [PullbackModule.toBase_apply, ← PullbackModule.map_tmul, he,
      ← LinearMap.comp_apply, ← PullbackModule.map_comp, hl, PullbackModule.map_id,
      LinearMap.id_apply, PullbackModule.toBase_apply]
  choose u hu using hex
  exact ⟨{ toFun := u
           map_add' := fun a b => lattice_toBase_injective hi (by
             rw [map_add, hu, hu, hu, map_add, map_add])
           map_smul' := fun a b => lattice_toBase_injective hi (by
             rw [RingHom.id_apply, LinearMap.map_smulₛₗ, hu, hu, LinearMap.map_smulₛₗ, map_smul]) },
         hu⟩

private theorem equiv_of_integral_entries [Module.Finite A M] [Module.Projective A M]
    [Module.Finite A N] [Module.Projective A N]
    (hi : Function.Injective ι) (e : PullbackModule ι M ≃ₗ[P] PullbackModule ι N)
    (h : ∀ a, IsLatticeEntry e a ∨ IsLatticeEntry e.symm a → ∃ b, ι b = a) :
    ∃ u : M ≃ₗ[A] N, PullbackModule.mapEquiv ι u = e := by
  obtain ⟨u, hu⟩ := lift_integral_entries hi e (fun a ha => h a (.inl ha))
  obtain ⟨v, hv⟩ := lift_integral_entries hi e.symm (fun a ha => h a (.inr ha))
  have huv : u.comp v = LinearMap.id := by
    ext a
    apply lattice_toBase_injective hi
    rw [LinearMap.comp_apply, hu, hv, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
  have hvu : v.comp u = LinearMap.id := by
    ext a
    apply lattice_toBase_injective hi
    rw [LinearMap.comp_apply, hv, hu, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
  refine ⟨LinearEquiv.ofLinearMap u v huv hvu, LinearEquiv.toLinearMap_injective ?_⟩
  apply PullbackModule.semilinear_ext
  intro m
  simpa only [LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_tmul,
    LinearEquiv.coe_ofLinearMap, PullbackModule.toBase_apply] using hu m

private theorem lattice_entry_baseChange (f : A →+* B) (k : P →+* Q)
    (hsq : k.comp ι = ι'.comp f) (e : PullbackModule ι M ≃ₗ[P] PullbackModule ι N)
    (d : PullbackModule f M ≃ₗ[B] PullbackModule f N)
    (hd : PullbackModule.mapEquiv ι' d =
      ((puncturedPullbackEquiv f k hsq).trans (PullbackModule.mapEquiv k e)).trans
        (puncturedPullbackEquiv f k hsq).symm)
    {a : P} (ha : IsLatticeEntry e a) : ∃ b, ι' b = k a := by
  obtain ⟨m, n, l, i, rfl⟩ := ha
  let coord := (PullbackModule.piEquiv (k.comp ι) n).toLinearMap.comp
    (PullbackModule.map (k.comp ι) l)
  let sq := puncturedPullbackEquiv f k hsq (M := N)
  let t := PullbackModule.compEquiv ι k N
  have left (y : PullbackModule f N) :
      coord (t (sq (PullbackModule.tmul ι' 1 y))) i =
        ι' (PullbackModule.piEquiv f n (PullbackModule.map f l y) i) := by
    induction y using PullbackModule.inductionOn with
    | tmul b z =>
      simp only [coord, sq, t, puncturedPullbackEquiv_tmul, PullbackModule.compEquiv_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
        PullbackModule.piEquiv_tmul, map_one, one_mul, mul_one, map_mul, ← RingHom.comp_apply, hsq]
    | add y z hy hz => simp only [PullbackModule.tmul_add, map_add, Pi.add_apply, hy, hz]
  have right (y : PullbackModule ι N) :
      coord (t (PullbackModule.tmul k 1 y)) i =
        k (PullbackModule.piEquiv ι n (PullbackModule.map ι l y) i) := by
    induction y using PullbackModule.inductionOn with
    | tmul b z =>
      simp only [coord, t, PullbackModule.compEquiv_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul, PullbackModule.piEquiv_tmul,
        one_mul, map_mul, RingHom.comp_apply]
    | add y z hy hz => simp only [PullbackModule.tmul_add, map_add, Pi.add_apply, hy, hz]
  have h := LinearEquiv.congr_fun hd (PullbackModule.tmul ι' 1 (PullbackModule.tmul f 1 m))
  simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, puncturedPullbackEquiv_tmul,
    map_one, mul_one, LinearEquiv.eq_symm_apply] at h
  refine ⟨PullbackModule.piEquiv f n (PullbackModule.map f l (d (PullbackModule.tmul f 1 m))) i, ?_⟩
  rw [← left, ← right]
  exact congrArg (fun z => coord (t z) i) h

private theorem entries_of_local_lift {R S : Type u} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S) (X : LocalLattice G x r R)
    (h : LocalLattice.IsZeroOrder G x r S ((LocalLattice.baseChange G x r f).obj X)) :
    let i := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
      (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
    let e : PullbackModule i X.srcLat.carrier ≃ₗ[PuncturedDivisionDisc G x.v x.w R (x.level + 1)]
      PullbackModule i X.tgtLat.carrier := X.comp
    ∀ a, IsLatticeEntry e a ∨ IsLatticeEntry e.symm a →
      ∃ b, algebraMap (DivisionDisc G x.v x.w S (x.level + 1))
        (PuncturedDivisionDisc G x.v x.w S (x.level + 1)) b =
          PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f a := by
  intro i e a ha
  let g := DivisionDisc.baseChange G x.v x.w (x.level + 1) f
  let k := PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f
  let i' := algebraMap (DivisionDisc G x.v x.w S (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w S (x.level + 1))
  have hs : k.comp i = i'.comp g :=
    RingHom.ext (PuncturedDivisionDisc.baseChange_algebraMap G x.v x.w (x.level + 1) f)
  obtain ⟨d, hd⟩ := h
  let d' : PullbackModule g X.srcLat.carrier ≃ₗ[DivisionDisc G x.v x.w S (x.level + 1)]
      PullbackModule g X.tgtLat.carrier := d
  have he : PullbackModule.mapEquiv i' d' =
      ((puncturedPullbackEquiv g k hs).trans (PullbackModule.mapEquiv k e)).trans
        (puncturedPullbackEquiv g k hs).symm := hd
  rcases ha with ha | ha
  · exact lattice_entry_baseChange g k hs e d' he ha
  · refine lattice_entry_baseChange g k hs e.symm d'.symm ?_ ha
    rw [pullbackMapEquiv_symm, he, LinearEquiv.trans_symm, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, pullbackMapEquiv_symm, LinearEquiv.trans_assoc]

end LatticeEntries

section Divisibility

private theorem completion_approx {A : Type u} [CommRing A] (d : A) (n : ℕ)
    (a : AdicCompletion (Ideal.span {d}) A) :
    ∃ b : A, algebraMap A (AdicCompletion (Ideal.span {d}) A) d ^ n ∣
      a - algebraMap A (AdicCompletion (Ideal.span {d}) A) b := by
  simpa only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow,
    Ideal.mem_span_singleton] using
    AdicCompletion.exists_sub_algebraMap_mem_map_pow (Submodule.fg_span_singleton d) n a

private theorem completion_dvd {A : Type u} [CommRing A] (d : A) (n : ℕ) (a : A) :
    algebraMap A (AdicCompletion (Ideal.span {d}) A) d ^ n ∣
      algebraMap A (AdicCompletion (Ideal.span {d}) A) a ↔ d ^ n ∣ a := by
  simpa only [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow,
    Ideal.mem_span_singleton] using
    AdicCompletion.algebraMap_mem_map_pow_iff (I := Ideal.span {d}) (x := a) n

private theorem away_dvd {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) [IsLocalization.Away π B] (d y : A) :
    algebraMap A B d ∣ algebraMap A B y ↔ ∃ m : ℕ, d ∣ π ^ m * y := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj π b
    have h : algebraMap A B (π ^ k * y) = algebraMap A B (d * z) := by
      rw [mul_comm, map_mul, map_pow, hb, mul_assoc, hz, map_mul]
    obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq π h
    exact ⟨l + k, π ^ l * z, by rw [pow_add, mul_assoc, hl, mul_left_comm]⟩
  · rintro ⟨m, hm⟩
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := B) π m).dvd_mul_left.mp
    rw [← map_pow, ← map_mul]
    exact map_dvd _ hm

variable {R S : Type u} [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]

private theorem local_base_series (f : R →ₐ[𝓞 F] S) (a : PowerSeries (x.w.adicCompletionIntegers H)) :
    LocalDisc.baseChange F H x.w f (LocalDisc.fromBase F H x.w R a) =
      LocalDisc.fromBase F H x.w S a :=
  RingHom.congr_fun ((PowerSeries.map_comp (LocalCoeffRing.fromInt F H x.w R)
    (LocalCoeffRing.baseChange F H x.w f)).symm.trans
      (congrArg PowerSeries.map (LocalCoeffRing.baseChange_comp_fromInt F H x.w f))) a

private theorem local_factor_map (f : R →ₐ[𝓞 F] S) :
    LocalDisc.baseChange F H x.w f (familyDivisionFactor G x.v x.w R (x.level + 1)) =
      familyDivisionFactor G x.v x.w S (x.level + 1) :=
  local_base_series x f (G.localDivisionFactor x.v x.w (x.level + 1))

private theorem inv_factor_map (f : R →ₐ[𝓞 F] S) :
    LocalDiscInv.baseChange F H x.v x.w f (divisionFactorInv G x.v x.w R (x.level + 1)) =
      divisionFactorInv G x.v x.w S (x.level + 1) :=
  (LocalDiscInv.baseChange_algebraMap x.v x.w f
    (familyDivisionFactor G x.v x.w R (x.level + 1))).trans
    (congrArg (algebraMap _ (LocalDiscInv F H x.v x.w S)) (local_factor_map G x f))

private theorem disc_factor_map (f : R →ₐ[𝓞 F] S) :
    DivisionDisc.baseChange G x.v x.w (x.level + 1) f (divisionFactorDisc G x.v x.w R (x.level + 1)) =
      divisionFactorDisc G x.v x.w S (x.level + 1) :=
  (DivisionDisc.baseChange_algebraMap G x.v x.w (x.level + 1) f
    (divisionFactorInv G x.v x.w R (x.level + 1))).trans
    (congrArg (algebraMap _ (DivisionDisc G x.v x.w S (x.level + 1))) (inv_factor_map G x f))

-- After clearing the puncture denominator, integrality is a single divisibility
-- test. Take a representative modulo this power before the final completion.
private theorem zeroOrder_of_inv_dvd (X : LocalLattice G x r R)
    (test : ∀ (n : ℕ) (y : LocalDiscInv F H x.v x.w R),
      (∀ (S : Type u) [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S),
        LocalLattice.IsZeroOrder G x r S ((LocalLattice.baseChange G x r f).obj X) →
        divisionFactorInv G x.v x.w S (x.level + 1) ^ n ∣ LocalDiscInv.baseChange F H x.v x.w f y) →
      divisionFactorInv G x.v x.w R (x.level + 1) ^ n ∣ y) :
    LocalLattice.IsZeroOrder G x r R X := by
  let i := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let e : PullbackModule i X.srcLat.carrier ≃ₗ[PuncturedDivisionDisc G x.v x.w R (x.level + 1)]
      PullbackModule i X.tgtLat.carrier := X.comp
  refine equiv_of_integral_entries (puncturing_injective G x R) e ?_
  intro a ha
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (divisionFactorDisc G x.v x.w R (x.level + 1)) a
  obtain ⟨y, hy⟩ := completion_approx (divisionFactorInv G x.v x.w R (x.level + 1)) n b
  have hd : divisionFactorDisc G x.v x.w R (x.level + 1) ^ n ∣ b := by
    refine (dvd_sub_left (b := b) ((completion_dvd
      (divisionFactorInv G x.v x.w R (x.level + 1)) n y).mpr (test n y ?_))).mp hy
    intro S _ _ f hf
    obtain ⟨z, hz⟩ := entries_of_local_lift G x r f X hf a ha
    let g := DivisionDisc.baseChange G x.v x.w (x.level + 1) f
    have hg : divisionFactorDisc G x.v x.w S (x.level + 1) ^ n ∣ g b := by
      refine ⟨z, puncturing_injective G x S ?_⟩
      have ht := congrArg (PuncturedDivisionDisc.baseChange G x.v x.w (x.level + 1) f) hb
      rw [map_mul, map_pow, PuncturedDivisionDisc.baseChange_algebraMap,
        PuncturedDivisionDisc.baseChange_algebraMap, disc_factor_map, ← hz] at ht
      rw [map_mul, map_pow, mul_comm]
      exact ht.symm
    have hsub : divisionFactorDisc G x.v x.w R (x.level + 1) ^ n ∣
        b - algebraMap (LocalDiscInv F H x.v x.w R) (DivisionDisc G x.v x.w R (x.level + 1)) y := hy
    have hmap := map_dvd (DivisionDisc.baseChange G x.v x.w (x.level + 1) f) hsub
    rw [map_pow, disc_factor_map, map_sub, DivisionDisc.baseChange_algebraMap] at hmap
    exact (completion_dvd (divisionFactorInv G x.v x.w S (x.level + 1)) n
      (LocalDiscInv.baseChange F H x.v x.w f y)).mp ((dvd_sub_right hg).mp hmap)
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, (IsLocalization.Away.algebraMap_pow_isUnit
    (S := PuncturedDivisionDisc G x.v x.w R (x.level + 1))
    (divisionFactorDisc G x.v x.w R (x.level + 1)) n).mul_left_inj.mp ?_⟩
  rw [hb, hz, map_mul, map_pow, mul_comm]

-- Clearing the uniformizer denominator reduces the test to the local power series ring.
private theorem zeroOrder_of_local_dvd (X : LocalLattice G x r R)
    (test : ∀ (d : LocalDisc F H x.w R), (∀ (S : Type u) [CommRing S] [Algebra (𝓞 F) S]
        (f : R →ₐ[𝓞 F] S), IsRegular (LocalDisc.baseChange F H x.w f d)) →
      ∀ y : LocalDisc F H x.w R,
        (∀ (S : Type u) [CommRing S] [Algebra (𝓞 F) S] (f : R →ₐ[𝓞 F] S),
          LocalLattice.IsZeroOrder G x r S ((LocalLattice.baseChange G x r f).obj X) →
          ∃ m : ℕ, LocalDisc.baseChange F H x.w f d ∣ LocalDisc.baseChange F H x.w f
            (localDiscUniformizer F H x.v x.w R ^ m * y)) →
        ∃ m : ℕ, d ∣ localDiscUniformizer F H x.v x.w R ^ m * y) :
    LocalLattice.IsZeroOrder G x r R X := by
  apply zeroOrder_of_inv_dvd G x r X
  intro n a ha
  let π := localDiscUniformizer F H x.v x.w R
  let d := familyDivisionFactor G x.v x.w R (x.level + 1)
  obtain ⟨l, y, hy⟩ := IsLocalization.Away.surj π a
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := LocalDiscInv F H x.v x.w R) π l).dvd_mul_right.mp
  rw [hy]
  suffices algebraMap _ (LocalDiscInv F H x.v x.w R) (d ^ n) ∣
      algebraMap _ (LocalDiscInv F H x.v x.w R) y by
    rw [map_pow] at this
    exact this
  apply (away_dvd π _ _).mpr
  refine test (d ^ n) (fun S _ _ f => ?_) y ?_
  · dsimp only [d]
    rw [map_pow, local_factor_map G x f]
    exact (family_factor_regular G x S).pow n
  intro S _ _ f hf
  let p := LocalDisc.baseChange F H x.w f
  have hπ : p π = localDiscUniformizer F H x.v x.w S :=
    local_base_series x f (PowerSeries.C (algebraMap (𝓞 H) (x.w.adicCompletionIntegers H)
      (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer x.v))))
  have h' := dvd_mul_of_dvd_left (ha S f hf)
    (LocalDiscInv.baseChange F H x.v x.w f ((algebraMap _ (LocalDiscInv F H x.v x.w R) π) ^ l))
  rw [← map_mul, hy, LocalDiscInv.baseChange_algebraMap] at h'
  have h'' : algebraMap _ (LocalDiscInv F H x.v x.w S) (p (d ^ n)) ∣
      algebraMap _ (LocalDiscInv F H x.v x.w S) (p y) := by
    have hd : p d = familyDivisionFactor G x.v x.w S (x.level + 1) := local_factor_map G x f
    rw [map_pow, hd, map_pow]
    exact h'
  obtain ⟨m, hm⟩ := (away_dvd (localDiscUniformizer F H x.v x.w S) _ _).mp h''
  refine ⟨m, ?_⟩
  rw [map_mul, map_pow (LocalDisc.baseChange F H x.w f) π, hπ]
  exact hm

-- The quotient of the two local series agrees on the overlap by regularity.
-- This uses only the equalizer before localization and completion.
private theorem dvd_of_equalizer {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {p q : B →+* C} (h : IsEqualizerRingSeq f p q)
    {d y : A} (hd : IsRegular (p (f d))) (hy : f d ∣ f y) : d ∣ y := by
  obtain ⟨b, hb⟩ := hy
  have heq (a : A) : p (f a) = q (f a) := (h.2 _).mpr ⟨a, rfl⟩
  have hbc : p b = q b := by
    apply hd.left
    dsimp only
    rw [← map_mul, ← hb, heq y, heq d, ← map_mul, ← hb]
  obtain ⟨z, hz⟩ := (h.2 b).mp hbc
  exact ⟨z, h.1 (by rw [map_mul, hz, hb])⟩

end Divisibility

theorem LocalLattice.IsZeroOrder.descend {R S : Type u} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing S] [Algebra (𝓞 F) S] [Algebra R S] [IsScalarTower (𝓞 F) R S]
    (hff : Module.FaithfullyFlat R S) (X : LocalLattice G x r R)
    (h : LocalLattice.IsZeroOrder G x r S
      ((LocalLattice.baseChange G x r (IsScalarTower.toAlgHom (𝓞 F) R S)).obj X)) :
    LocalLattice.IsZeroOrder G x r R X := by
  apply zeroOrder_of_local_dvd G x r X
  intro d hd y hy
  obtain ⟨m, hm⟩ := hy S (descentMap F R S) h
  refine ⟨m, dvd_of_equalizer (localDisc_equalizer x.w hff) ?_ hm⟩
  rw [← RingHom.comp_apply, ← LocalDisc.baseChange_comp]
  exact hd _ _

theorem LocalLattice.IsZeroOrder.of_subsingleton (R : Type u) [CommRing R] [Algebra (𝓞 F) R]
    [Subsingleton R] (X : LocalLattice G x r R) : LocalLattice.IsZeroOrder G x r R X := by
  let D := DivisionDisc G x.v x.w R (x.level + 1)
  let P := PuncturedDivisionDisc G x.v x.w R (x.level + 1)
  let C : LocalCoeffRing F H x.w R →+* LocalDisc F H x.w R := PowerSeries.C
  let η : R →+* D := (toDivisionDisc G x.v x.w R (x.level + 1)).comp
    (C.comp (LocalCoeffRing.fromParam F H x.w R))
  let ι := algebraMap D P
  let : Subsingleton D := subsingleton_of_zero_eq_one (by
    rw [← map_zero η, ← map_one η, Subsingleton.elim (0 : R) 1])
  let : Subsingleton P := subsingleton_of_zero_eq_one (by
    rw [← map_zero ι, ← map_one ι, Subsingleton.elim (0 : D) 1])
  obtain ⟨⟨e⟩, _⟩ := (vect_zero_ring_isPoint D r).2 X.srcLat X.tgtLat
  refine ⟨e, ?_⟩
  exact ((vect_zero_ring_isPoint P r).2
    ((Vect.pullback ι r).obj X.srcLat) ((Vect.pullback ι r).obj X.tgtLat)).2.elim _ _

section CoefficientProduct

open scoped TensorProduct

variable (w : HeightOneSpectrum (𝓞 H))
variable (R S : Type u) [CommRing R] [Algebra (𝓞 F) R] [CommRing S] [Algebra (𝓞 F) S]

-- Split the tensor product at each truncation and check the inverse respects the tower.
private theorem localCoeff_product :
    Function.Bijective ((LocalCoeffRing.baseChange F H w (AlgHom.fst (𝓞 F) R S)).prod
      (LocalCoeffRing.baseChange F H w (AlgHom.snd (𝓞 F) R S))) := by
  let fst := AlgHom.fst (𝓞 F) R S
  let snd := AlgHom.snd (𝓞 F) R S
  let E (n : ℕ) := TensorProduct.prodRight (𝓞 F) (𝓞 F) (LocalCoeffQuot H w n) R S
  have hproj (n : ℕ) (z : LocalCoeffQuot H w n ⊗[𝓞 F] (R × S)) :
      ((Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w n)) fst) z,
       (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w n)) snd) z) = E n z := by
    induction z using TensorProduct.inductionOn with
    | tmul a t => rfl
    | add a b ha hb =>
      simpa only [map_add, Prod.mk_add_mk] using congrArg₂ (· + ·) ha hb
  have hstep (n : ℕ) (z : LocalCoeffQuot H w (n + 1) ⊗[𝓞 F] (R × S)) :
      E n (localCoeffTowerStep F H w (R × S) n z) =
        (localCoeffTowerStep F H w R n (E (n + 1) z).1,
         localCoeffTowerStep F H w S n (E (n + 1) z).2) := by
    induction z using TensorProduct.inductionOn with
    | tmul a t => rfl
    | add a b ha hb =>
      simpa only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] using congrArg₂ (· + ·) ha hb
  have hπ (n : ℕ) (z : LocalCoeffRing F H w (R × S)) :
      (LocalCoeffRing.π F H w R n (LocalCoeffRing.baseChange F H w fst z),
       LocalCoeffRing.π F H w S n (LocalCoeffRing.baseChange F H w snd z)) =
        E n (LocalCoeffRing.π F H w (R × S) n z) := by
    simpa only [LocalCoeffRing.π_baseChange] using hproj n (LocalCoeffRing.π F H w (R × S) n z)
  refine ⟨fun z z' he => (LocalCoeffRing.isRingTowerLimit F H w (R × S)).ext fun n => ?_, ?_⟩
  · apply (E n).injective
    rw [← hπ, ← hπ]
    exact Prod.ext (congrArg (LocalCoeffRing.π F H w R n ∘ Prod.fst) he)
      (congrArg (LocalCoeffRing.π F H w S n ∘ Prod.snd) he)
  · rintro ⟨a, b⟩
    let coords (n : ℕ) := (E n).symm (LocalCoeffRing.π F H w R n a, LocalCoeffRing.π F H w S n b)
    have recover (n : ℕ) : E n (coords n) =
        (LocalCoeffRing.π F H w R n a, LocalCoeffRing.π F H w S n b) :=
      (E n).apply_symm_apply _
    have hcoords (n : ℕ) : localCoeffTowerStep F H w (R × S) n (coords (n + 1)) = coords n := by
      apply (E n).injective
      rw [hstep, recover, recover]
      exact Prod.ext ((LocalCoeffRing.isRingTowerLimit F H w R).τ_π n a)
        ((LocalCoeffRing.isRingTowerLimit F H w S).τ_π n b)
    let lim := LocalCoeffRing.isRingTowerLimit F H w (R × S)
    let z := lim.lift coords hcoords
    have hpair (n : ℕ) := hπ n z
    simp only [z, lim.π_lift, recover] at hpair
    refine ⟨z, Prod.ext ?_ ?_⟩
    · exact (LocalCoeffRing.isRingTowerLimit F H w R).ext fun n => congrArg Prod.fst (hpair n)
    · exact (LocalCoeffRing.isRingTowerLimit F H w S).ext fun n => congrArg Prod.snd (hpair n)

private theorem powerSeries_product {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} (h : Function.Bijective (f.prod g)) :
    Function.Bijective ((PowerSeries.map f).prod (PowerSeries.map g)) := by
  constructor
  · intro a b hab
    apply PowerSeries.ext
    intro n
    apply h.injective
    have he := congrArg (fun z => (PowerSeries.coeff n z.1, PowerSeries.coeff n z.2)) hab
    simpa only [RingHom.prod_apply, PowerSeries.coeff_map] using he
  · rintro ⟨a, b⟩
    have hc (n : ℕ) := h.surjective (PowerSeries.coeff n a, PowerSeries.coeff n b)
    choose c hc using hc
    refine ⟨PowerSeries.mk c, Prod.ext ?_ ?_⟩
    · apply PowerSeries.ext
      intro n
      simp only [RingHom.prod_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact congrArg Prod.fst (hc n)
    · apply PowerSeries.ext
      intro n
      simp only [RingHom.prod_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact congrArg Prod.snd (hc n)

private theorem localDisc_product :
    Function.Bijective ((LocalDisc.baseChange F H w (AlgHom.fst (𝓞 F) R S)).prod
      (LocalDisc.baseChange F H w (AlgHom.snd (𝓞 F) R S))) :=
  powerSeries_product (localCoeff_product (F := F) w R S)

private theorem dvd_of_components {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} (h : Function.Bijective (f.prod g)) (d π y : A)
    (hf : ∃ m : ℕ, f d ∣ f (π ^ m * y)) (hg : ∃ m : ℕ, g d ∣ g (π ^ m * y)) :
    ∃ m : ℕ, d ∣ π ^ m * y := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  have hm' : f d ∣ f (π ^ (m + n) * y) := by
    rw [add_comm, pow_add, mul_assoc, map_mul]
    exact dvd_mul_of_dvd_right hm _
  have hn' : g d ∣ g (π ^ (m + n) * y) := by
    rw [pow_add, mul_assoc, map_mul]
    exact dvd_mul_of_dvd_right hn _
  obtain ⟨b, hb⟩ := hm'
  obtain ⟨c, hc⟩ := hn'
  obtain ⟨a, ha⟩ := h.surjective (b, c)
  refine ⟨m + n, a, h.injective ?_⟩
  rw [map_mul (f.prod g) d a, ha]
  exact Prod.ext hb hc

end CoefficientProduct

theorem LocalLattice.IsZeroOrder.of_prod {R S : Type u} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing S] [Algebra (𝓞 F) S] (X : LocalLattice G x r (R × S))
    (h₁ : LocalLattice.IsZeroOrder G x r R
      ((LocalLattice.baseChange G x r (AlgHom.fst (𝓞 F) R S)).obj X))
    (h₂ : LocalLattice.IsZeroOrder G x r S
      ((LocalLattice.baseChange G x r (AlgHom.snd (𝓞 F) R S)).obj X)) :
    LocalLattice.IsZeroOrder G x r (R × S) X := by
  apply zeroOrder_of_local_dvd G x r X
  intro d _ y h
  exact dvd_of_components (localDisc_product (F := F) x.w R S) d _ y
    (h R (AlgHom.fst (𝓞 F) R S) h₁) (h S (AlgHom.snd (𝓞 F) R S) h₂)

/-- Paper: Complete IV.2.2.4, p. 415. The full local condition of order zero at the puncture
`x`, with its base-change and descent properties. -/
@[expose] def LocalCondition.zeroOrder : LocalCondition G x r where
  mem := fun R [CommRing R] [Algebra (𝓞 F) R] X => LocalLattice.IsZeroOrder G x r R X
  iso f h := LocalLattice.IsZeroOrder.of_iso G x r f h
  pull f X h := LocalLattice.IsZeroOrder.baseChange G x r f X h
  local_ff hff X h := LocalLattice.IsZeroOrder.descend G x r hff X h
  empty := fun R [CommRing R] [Algebra (𝓞 F) R] [Subsingleton R] X =>
    LocalLattice.IsZeroOrder.of_subsingleton G x r R X
  prod X h₁ h₂ := LocalLattice.IsZeroOrder.of_prod G x r X h₁ h₂

/-- Paper: Complete IV.2.2.1, p. 414, and IV.2.2.4, p. 415. On shtukas the order-zero
predicate on the two lattices and their comparison amounts to identifying the lattices of
§IV.2.1. -/
theorem LocalLattice.isZeroOrder_shtuka_iff (R : Type u) [CommRing R] [Algebra (𝓞 F) R]
    (X : Shtuka.{u, u, u, u} G R r) :
    LocalLattice.IsZeroOrder G x r R
      ⟨shtukaSrcLat G R r X x, shtukaTgtLat G R r X x,
        ((frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level
          X.carrier).trans (X.edge x.v x.w x.liesOver x.level)).trans
            (divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier).symm⟩ ↔
      IdentifiesLattices X x.v x.w x.liesOver x.level := by
  let ι := algebraMap (DivisionDisc G x.v x.w R (x.level + 1))
    (PuncturedDivisionDisc G x.v x.w R (x.level + 1))
  let i := divisionToPuncturedEquiv G x.v x.w R (x.level + 1) X.carrier
  let s := frobDivisionToPuncturedEquiv G (canonicalLocalGround g x.liesOver) R x.level X.carrier
  let α := X.edge x.v x.w x.liesOver x.level
  change (∃ e : PullbackModule (divisionDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
        (PullbackModule (globalToDivisionDisc G x.v x.w R x.level) X.carrier)
        ≃ₗ[DivisionDisc G x.v x.w R (x.level + 1)]
        PullbackModule (globalToDivisionDisc G x.v x.w R (x.level + 1)) X.carrier,
      PullbackModule.mapEquiv ι e = (s.trans α).trans i.symm) ↔ _
  rw [identifiesLattices_iff]
  refine ⟨fun ⟨e, he⟩ => ⟨e, ?_⟩, fun ⟨e, he⟩ => ⟨e, ?_⟩⟩
  · have h := congrArg LinearEquiv.toLinearMap he
    rw [PullbackModule.mapEquiv_toLinearMap] at h
    change PullbackModule.map _ e.toLinearMap =
      i.symm.toLinearMap.comp (α.toLinearMap.comp s.toLinearMap) at h
    change i.toLinearMap.comp ((PullbackModule.map ι e.toLinearMap).comp s.symm.toLinearMap) =
      α.toLinearMap
    rw [h]
    ext z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  · apply LinearEquiv.toLinearMap_injective
    rw [PullbackModule.mapEquiv_toLinearMap]
    change PullbackModule.map ι e.toLinearMap =
      i.symm.toLinearMap.comp (α.toLinearMap.comp s.toLinearMap)
    change i.toLinearMap.comp ((PullbackModule.map ι e.toLinearMap).comp s.symm.toLinearMap) =
      α.toLinearMap at he
    rw [← he]
    ext z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Paper: Complete IV.2.2.1, p. 414, and IV.2.2.4, p. 415. On shtukas the order-zero
condition amounts to identifying the lattices of §IV.2.1. -/
theorem LocalCondition.zeroOrder_shtuka_iff (R : Type u) [CommRing R] [Algebra (𝓞 F) R]
    (X : Shtuka.{u, u, u, u} G R r) :
    (LocalCondition.zeroOrder G x r).mem R ((shtukaLocalLattice G x r R).obj X) ↔
      IdentifiesLattices X x.v x.w x.liesOver x.level :=
  LocalLattice.isZeroOrder_shtuka_iff G x r R X

/-- Paper: Complete IV.2.2.1, p. 414. The two-fibre product with the local conditions
specified over the whole parameter category. -/
@[expose] def ShtukaWithLocalConditions (R : Type u) [CommRing R] [Algebra (𝓞 F) R]
    (Z : ∀ x : PunctureIndex F H, LocalCondition G x r) : Type (u + 1) :=
  ShtukaWithLocalCondition.{u, u, u, u} G R r (fun x => (Z x).mem R)

instance instGroupoidShtukaWithLocalConditions (R : Type u) [CommRing R] [Algebra (𝓞 F) R]
    (Z : ∀ x : PunctureIndex F H, LocalCondition G x r) :
    Groupoid (ShtukaWithLocalConditions G r R Z) :=
  instGroupoidShtukaWithLocalCondition.{u, u, u, u} G R r (fun x => (Z x).mem R)

end LocalSubstacks

end Masullo.PartIV.Shtukas
