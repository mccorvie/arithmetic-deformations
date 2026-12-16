module

public import Masullo.PartIV.Chapter2.FamilyBaseChange
public import Masullo.PartIV.Chapter2.Groupoids
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.Flat.LocallyFree

/-! Complete Part IV, Chapter 2, §IV.2.2.1 ("The groupoid of shtukas", pp. 413–414) and the
basis / action-groupoid half of §IV.2.2.2 ("The calculation with a basis", p. 414):
* The index types `PlaceIndex` (`x = w ∣ v`) and `PunctureIndex` (`x = (w ∣ v, j + 1)`).
* The moduli diagrams `shtukaDiagram` and `adicShtukaDiagram`, giving the homotopy-equalizer
  description (IV.2.2.1.1) (`sht:moduli`) and its explicit groupoid equivalences with
  `Shtuka G R r` and `AdicShtuka G R r`.
* Functorial pullback along `f : R →ₐ[A] R'` and its compatibility with identities and
  composition (p. 413).
* Zariski-local existence of bases on `Spec R` (semilocality of `B ⊗_A R_𝔭`, `h ∈ Jac(S_R)`,
  and Zariski-local freeness into the essential image of the action groupoid (IV.2.2.2.1), p. 414). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct Matrix

section ModuliInstantiations

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-! ### Index types and moduli diagrams (`sht:moduli`) -/

/-- Paper: Complete IV.2.2.1, p. 413. Place index `x = w` (with `w ∣ v`) for the adic moduli
functor `Sht^{ad}_{G,r}` with target rings `L_{x,R} = U_{w,R}`. -/
structure PlaceIndex (F H : Type*) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] where
  v : HeightOneSpectrum (𝓞 F)
  w : HeightOneSpectrum (𝓞 H)
  liesOver : w.asIdeal.LiesOver v.asIdeal

/-- Paper: Complete IV.2.2.1, p. 413. Puncture index `x = (w, j)` (`j ≥ 1`, stored as
`level : ℕ` representing `j = level + 1`, matching `Shtukas.lean`) for the punctured moduli
functor `Sht_{G,r}` with target rings `L_{x,R} = P_{w, level + 1, R}`. -/
structure PunctureIndex (F H : Type*) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] where
  v : HeightOneSpectrum (𝓞 F)
  w : HeightOneSpectrum (𝓞 H)
  liesOver : w.asIdeal.LiesOver v.asIdeal
  level : ℕ

section Diagrams
variable {g : Ground F H} {c : CoherentGenerators g}
variable (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1) (`sht:moduli`), p. 413. The two-leg moduli diagram
for the punctured moduli functor `Sht_{G,r}(R)`: base `S_R`, indices `x = (w ∣ v, j + 1)`,
targets `L_{x,R} = P_{w, j + 1, R}`, leg `i_x` via `i_w`, and leg `s_x` via `f_{j+1}^* ∘ i_{w,j}`
(which equals the map via `φ_w ∘ i_w` by `shtukaDiagram_sMap_eq_legMap`). -/
@[expose] def shtukaDiagram :
    ModuliDiagram (GlobalDisc F H R) (PunctureIndex F H)
      (fun x => PuncturedDivisionDisc G x.v x.w R (x.level + 1)) where
  iMap x := globalToPuncturedDisc G x.v x.w R (x.level + 1)
  sMap x :=
    (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level).comp
      (globalToPuncturedDisc G x.v x.w R x.level)

/-- Paper: Complete IV.2.2.1, p. 413. The Frobenius leg `s_x` of `shtukaDiagram` agrees with
the map `S_R → P_{w, j + 1, R}` via `φ_w ∘ i_w`. -/
theorem shtukaDiagram_sMap_eq_legMap (x : PunctureIndex F H) :
    (shtukaDiagram G R).sMap x =
      legMap G (canonicalLocalGround g x.liesOver) R
        (toPuncturedDisc G x.v x.w R (x.level + 1)) 1 := by
  change (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level).comp
      ((toPuncturedDisc G x.v x.w R x.level).comp (localFamilyDiscMap F H x.w R)) =
    (toPuncturedDisc G x.v x.w R (x.level + 1)).comp
      (((familyLocalFrobenius G (canonicalLocalGround g x.liesOver) R) ^ 1).comp
        (localFamilyDiscMap F H x.w R))
  rw [pow_one, ← RingHom.comp_assoc, puncturedDiscFrob_comp_toPuncturedDisc, RingHom.comp_assoc]

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1) (`sht:moduli`), p. 413. The two-leg moduli diagram
for the adic variant `Sht^{ad}_{G,r}(R)`: base `S_R`, indices `x = w ∣ v`, targets
`L_{x,R} = U_{w,R}`, leg `i_x` via `i_w`, and leg `s_x` via `φ_w ∘ i_w`. -/
@[expose] def adicShtukaDiagram :
    ModuliDiagram (GlobalDisc F H R) (PlaceIndex F H)
      (fun x => AdicLocalRing G x.v x.w R) where
  iMap x :=
    legMap G (canonicalLocalGround g x.liesOver) R
      (algebraMap (LocalDisc F H x.w R) (AdicLocalRing G x.v x.w R)) 0
  sMap x :=
    legMap G (canonicalLocalGround g x.liesOver) R
      (algebraMap (LocalDisc F H x.w R) (AdicLocalRing G x.v x.w R)) 1

end Diagrams

/-! ### Groupoid structures and equivalence with (IV.2.2.1.1) -/

section GroupoidStructures

variable {g : Ground F H} {c : CoherentGenerators g}

section
variable {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R] {r₁ r₂ r₃ : ℕ}

@[ext] theorem ShtukaEquiv.ext {X : Shtuka G R r₁} {Y : Shtuka G R r₂}
    {e₁ e₂ : ShtukaEquiv X Y} (h : e₁.toLinearEquiv = e₂.toLinearEquiv) : e₁ = e₂ := by
  cases e₁; cases e₂; cases h; rfl

@[ext] theorem AdicShtukaEquiv.ext {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    {e₁ e₂ : AdicShtukaEquiv X Y} (h : e₁.toLinearEquiv = e₂.toLinearEquiv) : e₁ = e₂ := by
  cases e₁; cases e₂; cases h; rfl

/-- Identity isomorphism of an adic shtuka. -/
@[expose] def AdicShtukaEquiv.refl (X : AdicShtuka G R r₁) : AdicShtukaEquiv X X where
  toLinearEquiv := LinearEquiv.refl (GlobalDisc F H R) X.carrier
  comm v w hw := by
    rw [LinearEquiv.refl_toLinearMap, PullbackModule.map_id, PullbackModule.map_id,
      LinearMap.comp_id, LinearMap.id_comp]

theorem adicShtukaEquiv_symm_comm {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    (e : AdicShtukaEquiv X Y) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (X.adicComp v w hw).toLinearMap.comp
        (PullbackModule.map
          (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1)
          e.toLinearEquiv.symm.toLinearMap) =
      (PullbackModule.map
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)
        e.toLinearEquiv.symm.toLinearMap).comp
        (Y.adicComp v w hw).toLinearMap := by
  apply PullbackModule.semilinear_ext
  intro y
  have hcomm := LinearMap.congr_fun (e.comm v w hw)
    (PullbackModule.tmul
      (legMap G (canonicalLocalGround g hw) R
        (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1)
      1 (e.toLinearEquiv.symm y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
    LinearEquiv.apply_symm_apply] at hcomm ⊢
  apply (PullbackModule.mapEquiv
    (legMap G (canonicalLocalGround g hw) R
      (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) e.toLinearEquiv).injective
  rw [← LinearEquiv.coe_toLinearMap, PullbackModule.mapEquiv_toLinearMap, ← LinearMap.comp_apply,
    ← PullbackModule.map_comp]
  have hcomp : e.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap = LinearMap.id := by
    ext z; simp
  rw [hcomp, PullbackModule.map_id, LinearMap.id_apply, ← hcomm]

/-- Inverse of an isomorphism of adic shtukas. -/
@[expose] def AdicShtukaEquiv.symm {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    (e : AdicShtukaEquiv X Y) : AdicShtukaEquiv Y X where
  toLinearEquiv := e.toLinearEquiv.symm
  comm := adicShtukaEquiv_symm_comm e

theorem adicShtukaEquiv_trans_comm {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    {Z : AdicShtuka G R r₃} (e₁ : AdicShtukaEquiv X Y) (e₂ : AdicShtukaEquiv Y Z)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (Z.adicComp v w hw).toLinearMap.comp
        (PullbackModule.map
          (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1)
          (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap) =
      (PullbackModule.map
        (legMap G (canonicalLocalGround g hw) R
          (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0)
        (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap).comp
        (X.adicComp v w hw).toLinearMap := by
  have hmap : (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap =
      e₂.toLinearEquiv.toLinearMap.comp e₁.toLinearEquiv.toLinearMap := rfl
  rw [hmap, PullbackModule.map_comp, PullbackModule.map_comp, ← LinearMap.comp_assoc,
    e₂.comm v w hw, LinearMap.comp_assoc, e₁.comm v w hw, ← LinearMap.comp_assoc]

/-- Composition of isomorphisms of adic shtukas. -/
@[expose] def AdicShtukaEquiv.trans {X : AdicShtuka G R r₁} {Y : AdicShtuka G R r₂}
    {Z : AdicShtuka G R r₃} (e₁ : AdicShtukaEquiv X Y) (e₂ : AdicShtukaEquiv Y Z) :
    AdicShtukaEquiv X Z where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  comm := adicShtukaEquiv_trans_comm e₁ e₂

end

/-- Paper: Complete IV.2.2.1, p. 413. Groupoid structure on `Shtuka G R r` with `ShtukaEquiv`
as morphisms. -/
instance instGroupoidShtuka (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) : Groupoid (Shtuka G R r) where
  Hom X Y := ShtukaEquiv X Y
  id X := ShtukaEquiv.refl X
  comp e₁ e₂ := e₁.trans e₂
  id_comp _ := by apply ShtukaEquiv.ext; rfl
  comp_id _ := by apply ShtukaEquiv.ext; rfl
  assoc _ _ _ := by apply ShtukaEquiv.ext; rfl
  inv e := e.symm
  inv_comp e := by apply ShtukaEquiv.ext; exact LinearEquiv.symm_trans_self e.toLinearEquiv
  comp_inv e := by apply ShtukaEquiv.ext; exact LinearEquiv.self_trans_symm e.toLinearEquiv

/-- Paper: Complete IV.2.2.1, p. 413. Groupoid structure on `AdicShtuka G R r` with
`AdicShtukaEquiv` as morphisms. -/
instance instGroupoidAdicShtuka (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) : Groupoid (AdicShtuka G R r) where
  Hom X Y := AdicShtukaEquiv X Y
  id X := AdicShtukaEquiv.refl X
  comp e₁ e₂ := e₁.trans e₂
  id_comp _ := by apply AdicShtukaEquiv.ext; rfl
  comp_id _ := by apply AdicShtukaEquiv.ext; rfl
  assoc _ _ _ := by apply AdicShtukaEquiv.ext; rfl
  inv e := e.symm
  inv_comp e := by apply AdicShtukaEquiv.ext; exact LinearEquiv.symm_trans_self e.toLinearEquiv
  comp_inv e := by apply AdicShtukaEquiv.ext; exact LinearEquiv.self_trans_symm e.toLinearEquiv

section ModuliEquivHelpers
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

private theorem mapEquiv_apply_eq_map (h : A →+* C) {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (z : PullbackModule h M) :
    PullbackModule.mapEquiv h e z = PullbackModule.map h e.toLinearMap z := by
  rw [← PullbackModule.mapEquiv_toLinearMap]
  rfl

/-- The commutation relation for comparison isomorphisms can be expressed as an equality of
the composites of their underlying linear maps. -/
theorem equiv_comm_iff (f1 f0 : A →+* C) {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N)
    (α : PullbackModule f1 M ≃ₗ[C] PullbackModule f0 M)
    (β : PullbackModule f1 N ≃ₗ[C] PullbackModule f0 N) :
    ((PullbackModule.mapEquiv f1 e).trans β = α.trans (PullbackModule.mapEquiv f0 e)) ↔
      (β.toLinearMap.comp (PullbackModule.map f1 e.toLinearMap) =
        (PullbackModule.map f0 e.toLinearMap).comp α.toLinearMap) := by
  constructor
  · intro h
    have h' := congrArg LinearEquiv.toLinearMap h
    change β.toLinearMap.comp (PullbackModule.mapEquiv f1 e).toLinearMap =
      (PullbackModule.mapEquiv f0 e).toLinearMap.comp α.toLinearMap at h'
    simpa only [PullbackModule.mapEquiv_toLinearMap] using h'
  · intro h
    apply LinearEquiv.toLinearMap_injective
    change β.toLinearMap.comp (PullbackModule.mapEquiv f1 e).toLinearMap =
      (PullbackModule.mapEquiv f0 e).toLinearMap.comp α.toLinearMap
    simpa only [PullbackModule.mapEquiv_toLinearMap] using h

private theorem compEquiv_symm_comm_aux (f : A →+* B) (g : B →+* C) (h : A →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N)
    (α : PullbackModule g (PullbackModule f M) ≃ₗ[C] PullbackModule h M)
    (β : PullbackModule g (PullbackModule f N) ≃ₗ[C] PullbackModule h N)
    (hcomm : β.toLinearMap.comp (PullbackModule.map g (PullbackModule.map f e.toLinearMap)) =
      (PullbackModule.map h e.toLinearMap).comp α.toLinearMap) :
    (PullbackModule.mapEquiv (g.comp f) e).trans ((PullbackModule.compEquiv f g N).symm.trans β) =
      ((PullbackModule.compEquiv f g M).symm.trans α).trans (PullbackModule.mapEquiv h e) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  have hc := LinearMap.congr_fun hcomm (PullbackModule.tmul g 1 (PullbackModule.tmul f 1 m))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul] at hc
  change β ((PullbackModule.compEquiv f g N).symm
      (PullbackModule.mapEquiv (g.comp f) e (PullbackModule.tmul (g.comp f) 1 m))) =
    PullbackModule.mapEquiv h e (α ((PullbackModule.compEquiv f g M).symm
      (PullbackModule.tmul (g.comp f) 1 m)))
  rw [PullbackModule.mapEquiv_tmul, PullbackModule.compEquiv_symm_tmul,
    PullbackModule.compEquiv_symm_tmul, mapEquiv_apply_eq_map]
  exact hc

/-- Transporting a comparison across tensor reassociation preserves its commutation relation. -/
theorem compEquiv_comm_aux (f : A →+* B) (g : B →+* C) (h : A →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N)
    (α : PullbackModule (g.comp f) M ≃ₗ[C] PullbackModule h M)
    (β : PullbackModule (g.comp f) N ≃ₗ[C] PullbackModule h N)
    (hcomm : (PullbackModule.mapEquiv (g.comp f) e).trans β =
      α.trans (PullbackModule.mapEquiv h e)) :
    ((PullbackModule.compEquiv f g N).trans β).toLinearMap.comp
        (PullbackModule.map g (PullbackModule.map f e.toLinearMap)) =
      (PullbackModule.map h e.toLinearMap).comp
        ((PullbackModule.compEquiv f g M).trans α).toLinearMap := by
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    have hc := congrArg (fun k => k (PullbackModule.tmul (g.comp f) (g b) m)) hcomm
    change β (PullbackModule.mapEquiv (g.comp f) e (PullbackModule.tmul (g.comp f) (g b) m)) =
      PullbackModule.mapEquiv h e (α (PullbackModule.tmul (g.comp f) (g b) m)) at hc
    rw [PullbackModule.mapEquiv_tmul, mapEquiv_apply_eq_map] at hc
    change β (PullbackModule.compEquiv f g N
        (PullbackModule.map g (PullbackModule.map f e.toLinearMap)
          (PullbackModule.tmul g 1 (PullbackModule.tmul f b m)))) =
      PullbackModule.map h e.toLinearMap
        (α (PullbackModule.compEquiv f g M (PullbackModule.tmul g 1 (PullbackModule.tmul f b m))))
    rw [PullbackModule.map_tmul, PullbackModule.map_tmul, PullbackModule.compEquiv_tmul,
      PullbackModule.compEquiv_tmul, one_mul]
    exact hc
  | add x y hx hy =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.tmul_add,
      map_add] at hx hy ⊢
    rw [hx, hy]

/-- Reassociating the source of a comparison and then undoing that reassociation recovers
the comparison. -/
theorem compEquiv_cancel_left_aux (f : A →+* B) (g : B →+* C) (h : A →+* C)
    {M : Type*} [AddCommGroup M] [Module A M]
    (α : PullbackModule g (PullbackModule f M) ≃ₗ[C] PullbackModule h M) :
    ((PullbackModule.compEquiv f g M).trans
        ((PullbackModule.compEquiv f g M).symm.trans α)).toLinearMap.comp
      (PullbackModule.map g (PullbackModule.map f (LinearEquiv.refl A M).toLinearMap)) =
    (PullbackModule.map h (LinearEquiv.refl A M).toLinearMap).comp α.toLinearMap := by
  rw [LinearEquiv.refl_toLinearMap, PullbackModule.map_id, PullbackModule.map_id,
    PullbackModule.map_id, LinearMap.comp_id, LinearMap.id_comp]
  apply LinearMap.ext
  intro z
  change α ((PullbackModule.compEquiv f g M).symm (PullbackModule.compEquiv f g M z)) = α z
  rw [LinearEquiv.symm_apply_apply]

private theorem compEquiv_cancel_right_aux (f : A →+* B) (g : B →+* C) (h : A →+* C)
    {M : Type*} [AddCommGroup M] [Module A M]
    (α : PullbackModule (g.comp f) M ≃ₗ[C] PullbackModule h M) :
    (PullbackModule.mapEquiv (g.comp f) (LinearEquiv.refl A M)).trans α =
      ((PullbackModule.compEquiv f g M).symm.trans
        ((PullbackModule.compEquiv f g M).trans α)).trans
      (PullbackModule.mapEquiv h (LinearEquiv.refl A M)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro m
  change α (PullbackModule.mapEquiv (g.comp f) (LinearEquiv.refl A M)
      (PullbackModule.tmul (g.comp f) 1 m)) =
    PullbackModule.mapEquiv h (LinearEquiv.refl A M)
      (α (PullbackModule.compEquiv f g M
        ((PullbackModule.compEquiv f g M).symm (PullbackModule.tmul (g.comp f) 1 m))))
  rw [PullbackModule.mapEquiv_tmul, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply,
    mapEquiv_apply_eq_map, LinearEquiv.refl_toLinearMap, PullbackModule.map_id, LinearMap.id_apply]

end ModuliEquivHelpers

section ModuliEquivs
variable (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1), p. 413. A shtuka gives its global module and a
comparison between the two scalar extensions at each puncture. -/
@[expose] def shtukaToModuliFunctor :
    Shtuka G R r ⥤ (shtukaDiagram G R).toGroupoid r where
  obj X :=
    { obj := ⟨X.carrier, X.rank_eq⟩
      iso := ⟨fun x =>
        (PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R x.level)
          (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level) X.carrier).symm.trans
          (X.edge x.v x.w x.liesOver x.level)⟩ }
  map {X Y} e :=
    { hom := e.toLinearEquiv
      comm := by
        apply PiGroupoid.Hom.ext
        intro x
        exact compEquiv_symm_comm_aux
          (globalToPuncturedDisc G x.v x.w R x.level)
          (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level)
          (globalToPuncturedDisc G x.v x.w R (x.level + 1))
          e.toLinearEquiv (X.edge x.v x.w x.liesOver x.level) (Y.edge x.v x.w x.liesOver x.level)
          (e.comm x.v x.w x.liesOver x.level) }
  map_id _ := by apply HomotopyEqualizer.Hom.ext; rfl
  map_comp _ _ := by apply HomotopyEqualizer.Hom.ext; rfl

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1), p. 413. The comparisons of a moduli object give
the edges of a punctured shtuka. -/
@[expose] def moduliToShtukaFunctor :
    (shtukaDiagram G R).toGroupoid r ⥤ Shtuka G R r where
  obj X :=
    { carrier := X.obj.carrier
      addCommGroup := X.obj.addCommGroup
      module := X.obj.module
      finite := X.obj.finite
      projective := X.obj.projective
      rank_eq := X.obj.rank_eq
      edge v w hw j :=
        (PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
          (puncturedDiscFrob G R (canonicalLocalGround g hw) j) X.obj.carrier).trans
          (X.iso.eval ⟨v, w, hw, j⟩) }
  map {X Y} f :=
    { toLinearEquiv := f.hom
      comm := fun v w hw j =>
        compEquiv_comm_aux
          (globalToPuncturedDisc G v w R j)
          (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (globalToPuncturedDisc G v w R (j + 1))
          f.hom (X.iso.eval ⟨v, w, hw, j⟩) (Y.iso.eval ⟨v, w, hw, j⟩)
          (congrArg (fun h : PiGroupoid.Hom _ _ => h.eval ⟨v, w, hw, j⟩) f.comm) }
  map_id _ := by apply ShtukaEquiv.ext; rfl
  map_comp _ _ := by apply ShtukaEquiv.ext; rfl

/-- The counit of the shtuka groupoid equivalence acts as the identity on the global module. -/
@[expose] def shtukaEquivModuli_counitHom (X : (shtukaDiagram G R).toGroupoid r) :
    (moduliToShtukaFunctor G R r ⋙ shtukaToModuliFunctor G R r).obj X ⟶ X where
  hom := LinearEquiv.refl (GlobalDisc F H R) X.obj.carrier
  comm := by
    apply PiGroupoid.Hom.ext
    intro x
    let f := globalToPuncturedDisc G x.v x.w R x.level
    let g' := puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level
    let h := globalToPuncturedDisc G x.v x.w R (x.level + 1)
    exact compEquiv_cancel_right_aux f g' h (X.iso.eval x)

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1) (`sht:moduli`), p. 413. Explicit equivalence of
groupoids identifying `Shtuka G R r` (Definition IV.2.1.2.1) with the homotopy equalizer
`Eq^h(Vect_r(S_R) ⇉ ∏_{w,j} Vect_r(P_{w,j,R}))`. -/
@[expose] def shtukaEquivModuli : Shtuka G R r ≌ (shtukaDiagram G R).toGroupoid r where
  functor := shtukaToModuliFunctor G R r
  inverse := moduliToShtukaFunctor G R r
  unitIso := NatIso.ofComponents
    (fun X =>
      asIso ({ toLinearEquiv := LinearEquiv.refl (GlobalDisc F H R) X.carrier
               comm := fun v w hw j =>
                 compEquiv_cancel_left_aux
                   (globalToPuncturedDisc G v w R j)
                   (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
                   (globalToPuncturedDisc G v w R (j + 1))
                   (X.edge v w hw j) } :
        X ⟶ (shtukaToModuliFunctor G R r ⋙ moduliToShtukaFunctor G R r).obj X))
    (fun _ => by apply ShtukaEquiv.ext; rfl)
  counitIso := NatIso.ofComponents
    (fun X =>
      { hom := shtukaEquivModuli_counitHom G R r X
        inv := Groupoid.inv (shtukaEquivModuli_counitHom G R r X)
        hom_inv_id := Groupoid.comp_inv (shtukaEquivModuli_counitHom G R r X)
        inv_hom_id := Groupoid.inv_comp (shtukaEquivModuli_counitHom G R r X) })
    (fun _ => by apply HomotopyEqualizer.Hom.ext; rfl)
  functor_unitIso_comp _ := by apply HomotopyEqualizer.Hom.ext; rfl

/-- Characterizing equation for `shtukaEquivModuli` on objects. -/
theorem shtukaEquivModuli_functor_obj (X : Shtuka G R r) :
    (shtukaEquivModuli G R r).functor.obj X =
      { obj := ⟨X.carrier, X.rank_eq⟩
        iso := ⟨fun x =>
          (PullbackModule.compEquiv (globalToPuncturedDisc G x.v x.w R x.level)
            (puncturedDiscFrob G R (canonicalLocalGround g x.liesOver) x.level) X.carrier).symm.trans
            (X.edge x.v x.w x.liesOver x.level)⟩ } := by
  rfl

/-- Paper: Complete IV.2.2.1, (IV.2.2.1.1) (`sht:moduli`), p. 413. Explicit equivalence of
groupoids identifying `AdicShtuka G R r` (Definition IV.2.1.2.2) with the homotopy equalizer
`Eq^h(Vect_r(S_R) ⇉ ∏_w Vect_r(U_{w,R}))`. -/
@[expose] def adicShtukaEquivModuli : AdicShtuka G R r ≌ (adicShtukaDiagram G R).toGroupoid r where
  functor :=
    { obj := fun X =>
        { obj := ⟨X.carrier, X.rank_eq⟩
          iso := ⟨fun x => X.adicComp x.v x.w x.liesOver⟩ }
      map := fun e =>
        { hom := e.toLinearEquiv
          comm := by
            apply PiGroupoid.Hom.ext
            intro x
            exact (equiv_comm_iff _ _ e.toLinearEquiv _ _).mpr (e.comm x.v x.w x.liesOver) }
      map_id := fun _ => by apply HomotopyEqualizer.Hom.ext; rfl
      map_comp := fun _ _ => by apply HomotopyEqualizer.Hom.ext; rfl }
  inverse :=
    { obj := fun X =>
        { carrier := X.obj.carrier
          addCommGroup := X.obj.addCommGroup
          module := X.obj.module
          finite := X.obj.finite
          projective := X.obj.projective
          rank_eq := X.obj.rank_eq
          adicComp := fun v w hw => X.iso.eval ⟨v, w, hw⟩ }
      map := fun f =>
        { toLinearEquiv := f.hom
          comm := fun v w hw =>
            (equiv_comm_iff _ _ f.hom _ _).mp
              (congrArg (fun h : PiGroupoid.Hom _ _ => h.eval ⟨v, w, hw⟩) f.comm) }
      map_id := fun _ => by apply AdicShtukaEquiv.ext; rfl
      map_comp := fun _ _ => by apply AdicShtukaEquiv.ext; rfl }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by apply AdicShtukaEquiv.ext; rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    apply HomotopyEqualizer.Hom.ext; rfl)
  functor_unitIso_comp _ := by apply HomotopyEqualizer.Hom.ext; rfl

/-- Characterizing equation for `adicShtukaEquivModuli` on objects. -/
theorem adicShtukaEquivModuli_functor_obj (X : AdicShtuka G R r) :
    (adicShtukaEquivModuli G R r).functor.obj X =
      { obj := ⟨X.carrier, X.rank_eq⟩
        iso := ⟨fun x => X.adicComp x.v x.w x.liesOver⟩ } := by
  rfl

end ModuliEquivs

end GroupoidStructures

/-! ### Pullback along `R → R'` (p. 413) -/

section PullbackFunctor

variable {g : Ground F H} {c : CoherentGenerators g}

section PullbackComparisonHelpers

variable {A A' L L' : Type*} [CommRing A] [CommRing A'] [CommRing L] [CommRing L']
variable {a : A →+* A'} {b : L →+* L'} {l : A →+* L} {l' : A' →+* L'}
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

private def baseChangeLeg (h : l'.comp a = b.comp l) (M : Type*) [AddCommGroup M] [Module A M] :
    PullbackModule l' (PullbackModule a M) ≃ₗ[L'] PullbackModule b (PullbackModule l M) :=
  ((PullbackModule.compEquiv a l' M).trans (PullbackModule.congr h M)).trans
    (PullbackModule.compEquiv l b M).symm

private theorem baseChangeLeg_tmul (h : l'.comp a = b.comp l) (t : L') (s : A') (m : M) :
    baseChangeLeg h M (PullbackModule.tmul l' t (PullbackModule.tmul a s m)) =
      PullbackModule.tmul b (t * l' s) (PullbackModule.tmul l 1 m) := by
  simp only [baseChangeLeg, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

private theorem baseChangeLeg_natural (h : l'.comp a = b.comp l) (e : M ≃ₗ[A] N) :
    (PullbackModule.mapEquiv l' (PullbackModule.mapEquiv a e)).trans (baseChangeLeg h N) =
      (baseChangeLeg h M).trans (PullbackModule.mapEquiv b (PullbackModule.mapEquiv l e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul s m =>
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
      baseChangeLeg_tmul]
  | add x y hx hy =>
    simp only [PullbackModule.tmul_add, map_add, hx, hy]

private theorem linearTransAssoc {U V W Z : Type*}
    [AddCommGroup U] [Module L U] [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] [AddCommGroup Z] [Module L Z]
    (e : U ≃ₗ[L] V) (f : V ≃ₗ[L] W) (g : W ≃ₗ[L] Z) :
    (e.trans f).trans g = e.trans (f.trans g) :=
  rfl

private theorem mapEquiv_trans_aux (b : L →+* L') {U V W : Type*}
    [AddCommGroup U] [Module L U] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (x : U ≃ₗ[L] V) (y : V ≃ₗ[L] W) :
    PullbackModule.mapEquiv b (x.trans y) =
      (PullbackModule.mapEquiv b x).trans (PullbackModule.mapEquiv b y) := by
  apply LinearEquiv.toLinearMap_injective
  apply PullbackModule.semilinear_ext
  intro z
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul]

private theorem pullbackComparison_natural {s : A →+* L} {s' : A' →+* L'}
    (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (e : M ≃ₗ[A] N) (α : PullbackModule s M ≃ₗ[L] PullbackModule l M)
    (β : PullbackModule s N ≃ₗ[L] PullbackModule l N)
    (hcomm : (PullbackModule.mapEquiv s e).trans β = α.trans (PullbackModule.mapEquiv l e)) :
    (PullbackModule.mapEquiv s' (PullbackModule.mapEquiv a e)).trans
        (((baseChangeLeg hs N).trans (PullbackModule.mapEquiv b β)).trans
          (baseChangeLeg hi N).symm) =
      (((baseChangeLeg hs M).trans (PullbackModule.mapEquiv b α)).trans
          (baseChangeLeg hi M).symm).trans (PullbackModule.mapEquiv l' (PullbackModule.mapEquiv a e)) := by
  have hc := congrArg (PullbackModule.mapEquiv b) hcomm
  rw [mapEquiv_trans_aux, mapEquiv_trans_aux] at hc
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro z
  have hs' := DFunLike.congr_fun (baseChangeLeg_natural hs e) z
  have hi' := DFunLike.congr_fun (baseChangeLeg_natural hi e)
    ((baseChangeLeg hi M).symm (PullbackModule.mapEquiv b α (baseChangeLeg hs M z)))
  have hc' := DFunLike.congr_fun hc (baseChangeLeg hs M z)
  apply (baseChangeLeg hi N).injective
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    at hs' hi' hc' ⊢
  rw [hs', hc', hi']

variable {C D A'' L'' : Type*} [CommRing C] [CommRing D] [CommRing A''] [CommRing L'']

private theorem pullback_ext_outer {k : A' →+* C} {d : C →+* D}
    {N : Type*} [AddCommGroup N] [Module D N]
    {φ ψ : PullbackModule k (PullbackModule a M) →ₛₗ[d] N}
    (h : ∀ m, φ (PullbackModule.tmul k 1 (PullbackModule.tmul a 1 m)) =
      ψ (PullbackModule.tmul k 1 (PullbackModule.tmul a 1 m))) : φ = ψ := by
  apply PullbackModule.semilinear_ext
  let : RingHomCompTriple k d (d.comp k) := ⟨rfl⟩
  have h' : φ.comp (PullbackModule.toBase k (PullbackModule a M)) =
      (ψ.comp (PullbackModule.toBase k (PullbackModule a M)) :
      PullbackModule a M →ₛₗ[d.comp k] N) :=
    PullbackModule.semilinear_ext (by simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using h)
  simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun h'

private def pullbackId {a : A →+* A} (h : a = RingHom.id A) (M : Type*)
    [AddCommGroup M] [Module A M] : PullbackModule a M ≃ₗ[A] M :=
  (PullbackModule.congr h M).trans (TensorProduct.lid A M)

private theorem pullbackId_tmul {a : A →+* A} (h : a = RingHom.id A) (s : A) (m : M) :
    pullbackId h M (PullbackModule.tmul a s m) = s • m := by
  exact (congrArg (TensorProduct.lid A M) (PullbackModule.congr_tmul h s m)).trans
    (TensorProduct.lid_tmul m s)

private def pullbackComparison {s : A →+* L} {s' : A' →+* L'}
    (hs : s'.comp a = b.comp s) (hi : l'.comp a = b.comp l)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule l M) :
    PullbackModule s' (PullbackModule a M) ≃ₗ[L'] PullbackModule l' (PullbackModule a M) :=
  ((baseChangeLeg hs M).trans (PullbackModule.mapEquiv b α)).trans (baseChangeLeg hi M).symm

private theorem baseChangeLeg_id {a : A →+* A} {b : L →+* L}
    (ha : a = RingHom.id A) (hb : b = RingHom.id L) (h : l.comp a = b.comp l) :
    (baseChangeLeg h M).trans (pullbackId hb (PullbackModule l M)) =
      PullbackModule.mapEquiv l (pullbackId ha M) := by
  apply LinearEquiv.toLinearMap_injective
  apply pullback_ext_outer
  intro m
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, baseChangeLeg_tmul,
    map_one, mul_one, pullbackId_tmul, one_smul, PullbackModule.mapEquiv_tmul]

private theorem pullbackComparison_id {a : A →+* A} {b : L →+* L} {s : A →+* L}
    (ha : a = RingHom.id A) (hb : b = RingHom.id L) (hs : s.comp a = b.comp s)
    (hi : l.comp a = b.comp l) (α : PullbackModule s M ≃ₗ[L] PullbackModule l M) :
    (PullbackModule.mapEquiv s (pullbackId ha M)).trans α =
      (pullbackComparison hs hi α).trans (PullbackModule.mapEquiv l (pullbackId ha M)) := by
  apply LinearEquiv.toLinearMap_injective
  apply pullback_ext_outer
  intro m
  rw [← baseChangeLeg_id ha hb hi]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul,
    pullbackId_tmul, one_smul, pullbackComparison, baseChangeLeg_tmul, map_one, mul_one,
    LinearEquiv.apply_symm_apply]

private def pullbackCompEquiv {k : A' →+* A''} {c : A →+* A''} (h : k.comp a = c) (M : Type*)
    [AddCommGroup M] [Module A M] : PullbackModule k (PullbackModule a M) ≃ₗ[A''] PullbackModule c M :=
  (PullbackModule.compEquiv a k M).trans (PullbackModule.congr h M)

private theorem pullbackCompEquiv_tmul {k : A' →+* A''} {c : A →+* A''} (h : k.comp a = c)
    (t : A'') (s : A') (m : M) :
    pullbackCompEquiv h M (PullbackModule.tmul k t (PullbackModule.tmul a s m)) =
      PullbackModule.tmul c (t * k s) m := by
  simp only [pullbackCompEquiv, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul]

private theorem pullback_ext_three {k : A' →+* A''} {j : A'' →+* C} {d : C →+* D}
    {N : Type*} [AddCommGroup N] [Module D N]
    {φ ψ : PullbackModule j (PullbackModule k (PullbackModule a M)) →ₛₗ[d] N}
    (h : ∀ m, φ (PullbackModule.tmul j 1 (PullbackModule.tmul k 1 (PullbackModule.tmul a 1 m))) =
      ψ (PullbackModule.tmul j 1 (PullbackModule.tmul k 1 (PullbackModule.tmul a 1 m)))) :
    φ = ψ := by
  apply PullbackModule.semilinear_ext
  let : RingHomCompTriple j d (d.comp j) := ⟨rfl⟩
  have h' : φ.comp (PullbackModule.toBase j (PullbackModule k (PullbackModule a M))) =
      (ψ.comp (PullbackModule.toBase j (PullbackModule k (PullbackModule a M))) :
        PullbackModule k (PullbackModule a M) →ₛₗ[d.comp j] N) :=
    pullback_ext_outer (by simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using h)
  simpa only [LinearMap.comp_apply, PullbackModule.toBase_apply] using DFunLike.congr_fun h'

private theorem baseChangeLeg_comp {a' : A' →+* A''} {a'' : A →+* A''} {b' : L' →+* L''}
    {b'' : L →+* L''} {l'' : A'' →+* L''} (ha : a'.comp a = a'') (hb : b'.comp b = b'')
    (h : l'.comp a = b.comp l) (h' : l''.comp a' = b'.comp l')
    (h'' : l''.comp a'' = b''.comp l) :
    ((baseChangeLeg h' (PullbackModule a M)).trans
        (PullbackModule.mapEquiv b' (baseChangeLeg h M))).trans
      (pullbackCompEquiv hb (PullbackModule l M)) =
      (PullbackModule.mapEquiv l'' (pullbackCompEquiv ha M)).trans (baseChangeLeg h'' M) := by
  apply LinearEquiv.toLinearMap_injective
  apply pullback_ext_three
  intro m
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, baseChangeLeg_tmul,
    PullbackModule.mapEquiv_tmul, pullbackCompEquiv_tmul, map_one, mul_one]

private theorem pullbackComparison_comp {a' : A' →+* A''} {a'' : A →+* A''} {b' : L' →+* L''}
    {b'' : L →+* L''} {l'' : A'' →+* L''} {s : A →+* L} {s' : A' →+* L'} {s'' : A'' →+* L''}
    (ha : a'.comp a = a'') (hb : b'.comp b = b'')
    (hi : l'.comp a = b.comp l) (hi' : l''.comp a' = b'.comp l') (hi'' : l''.comp a'' = b''.comp l)
    (hs : s'.comp a = b.comp s) (hs' : s''.comp a' = b'.comp s') (hs'' : s''.comp a'' = b''.comp s)
    (α : PullbackModule s M ≃ₗ[L] PullbackModule l M) :
    (PullbackModule.mapEquiv s'' (pullbackCompEquiv ha M)).trans (pullbackComparison hs'' hi'' α) =
      (pullbackComparison hs' hi' (pullbackComparison hs hi α)).trans
        (PullbackModule.mapEquiv l'' (pullbackCompEquiv ha M)) := by
  apply LinearEquiv.toLinearMap_injective
  apply pullback_ext_three
  intro m
  let z := PullbackModule.tmul s'' 1 (PullbackModule.tmul a' 1 (PullbackModule.tmul a 1 m))
  apply (baseChangeLeg hi'' M).injective
  have h := DFunLike.congr_fun (baseChangeLeg_comp ha hb hi hi' hi'')
    (pullbackComparison hs' hi' (pullbackComparison hs hi α) z)
  simp only [LinearEquiv.trans_apply] at h
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  rw [← h]
  simp only [z, pullbackComparison, LinearEquiv.trans_apply, baseChangeLeg_tmul,
    PullbackModule.mapEquiv_tmul, pullbackCompEquiv_tmul, map_one, mul_one, LinearEquiv.apply_symm_apply]

end PullbackComparisonHelpers

section
variable (G : IntegralModel c) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
variable [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')

/-- Base-change comparison isomorphism for `Shtuka.pullback` at a puncture `(v, w, j)`. -/
@[expose] def Shtuka.pullbackEdge {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (α : PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R j) M)
        ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w R (j + 1)) M) :
    PullbackModule (puncturedDiscFrob G R' (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R' j)
          (PullbackModule (GlobalDisc.baseChange F H f) M))
        ≃ₗ[PuncturedDivisionDisc G v w R' (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w R' (j + 1))
          (PullbackModule (GlobalDisc.baseChange F H f) M) :=
  let sR := (puncturedDiscFrob G R (canonicalLocalGround g hw) j).comp
    (globalToPuncturedDisc G v w R j)
  let sR' := (puncturedDiscFrob G R' (canonicalLocalGround g hw) j).comp
    (globalToPuncturedDisc G v w R' j)
  let bcP := PuncturedDivisionDisc.baseChange G v w (j + 1) f
  let hs : sR'.comp (GlobalDisc.baseChange F H f) = bcP.comp sR := by
    rw [RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w j f,
      ← RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob G
        (canonicalLocalGround g hw) j f, RingHom.comp_assoc]
  let e1 := PullbackModule.compEquiv (globalToPuncturedDisc G v w R' j)
    (puncturedDiscFrob G R' (canonicalLocalGround g hw) j)
    (PullbackModule (GlobalDisc.baseChange F H f) M)
  let e2 := PullbackModule.compEquiv (GlobalDisc.baseChange F H f) sR' M
  let e3 := PullbackModule.congr hs M
  let e4 := (PullbackModule.compEquiv sR bcP M).symm
  let e5 := PullbackModule.mapEquiv bcP
    ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
      (puncturedDiscFrob G R (canonicalLocalGround g hw) j) M).symm.trans α)
  let e6 := PullbackModule.compEquiv (globalToPuncturedDisc G v w R (j + 1)) bcP M
  let e7 := PullbackModule.congr
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f) M
  let e8 := (PullbackModule.compEquiv (GlobalDisc.baseChange F H f)
    (globalToPuncturedDisc G v w R' (j + 1)) M).symm
  (((e1.trans e2).trans (e3.trans e4)).trans e5).trans ((e6.trans e7).trans e8)

theorem Shtuka.pullbackEdge_comm {r : ℕ} {X Y : Shtuka G R r} (e : ShtukaEquiv X Y)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (Shtuka.pullbackEdge G f hw j (Y.edge v w hw j)).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R' (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R' j)
            (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e.toLinearEquiv).toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R' (j + 1))
        (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e.toLinearEquiv).toLinearMap).comp
        (Shtuka.pullbackEdge G f hw j (X.edge v w hw j)).toLinearMap := by
  let d := globalToPuncturedDisc G v w R j
  let d' := globalToPuncturedDisc G v w R' j
  let q := puncturedDiscFrob G R (canonicalLocalGround g hw) j
  let q' := puncturedDiscFrob G R' (canonicalLocalGround g hw) j
  let i := globalToPuncturedDisc G v w R (j + 1)
  let i' := globalToPuncturedDisc G v w R' (j + 1)
  let a := GlobalDisc.baseChange F H f
  let b := PuncturedDivisionDisc.baseChange G v w (j + 1) f
  have hs : (q'.comp d').comp a = b.comp (q.comp d) := by
    dsimp only [q', d', a, b, q, d]
    rw [RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w j f,
      ← RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob G
        (canonicalLocalGround g hw) j f, RingHom.comp_assoc]
  have hi : i'.comp a = b.comp i :=
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f).symm
  let α := (PullbackModule.compEquiv d q X.carrier).symm.trans (X.edge v w hw j)
  let β := (PullbackModule.compEquiv d q Y.carrier).symm.trans (Y.edge v w hw j)
  have h := pullbackComparison_natural hs hi e.toLinearEquiv α β
    (compEquiv_symm_comm_aux d q i e.toLinearEquiv _ _ (e.comm v w hw j))
  have hc := compEquiv_comm_aux d' q' i' (PullbackModule.mapEquiv a e.toLinearEquiv) _ _ h
  simpa only [Shtuka.pullbackEdge, baseChangeLeg, LinearEquiv.trans_symm,
    PullbackModule.congr_symm, LinearEquiv.symm_symm, linearTransAssoc] using hc

/-- Paper: Complete IV.2.2.1, p. 413. Pullback functor `Sht_{G,r}(R) ⥤ Sht_{G,r}(R')` along
an `A`-algebra homomorphism `f : R →ₐ[A] R'`: sends `M` to `S_{R'} ⊗_{S_R} M` and extends each
comparison along `P_{w,j,R} → P_{w,j,R'}`. -/
@[expose] def Shtuka.pullback (r : ℕ) : Shtuka G R r ⥤ Shtuka G R' r where
  obj X :=
    let V := (Vect.pullback (GlobalDisc.baseChange F H f) r).obj ⟨X.carrier, X.rank_eq⟩
    { carrier := V.carrier
      addCommGroup := V.addCommGroup
      module := V.module
      finite := V.finite
      projective := V.projective
      rank_eq := V.rank_eq
      edge := fun v w hw j => Shtuka.pullbackEdge G f hw j (X.edge v w hw j) }
  map e :=
    { toLinearEquiv := PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e.toLinearEquiv
      comm := Shtuka.pullbackEdge_comm G f e }
  map_id X := by
    apply ShtukaEquiv.ext
    apply LinearEquiv.toLinearMap_injective
    rw [PullbackModule.mapEquiv_toLinearMap]
    exact PullbackModule.map_id (GlobalDisc.baseChange F H f) X.carrier
  map_comp {X Y Z} e₁ e₂ := by
    apply ShtukaEquiv.ext
    apply LinearEquiv.toLinearMap_injective
    change (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f)
        (e₁.toLinearEquiv.trans e₂.toLinearEquiv)).toLinearMap =
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e₂.toLinearEquiv).toLinearMap.comp
        (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e₁.toLinearEquiv).toLinearMap
    rw [PullbackModule.mapEquiv_toLinearMap, PullbackModule.mapEquiv_toLinearMap,
      PullbackModule.mapEquiv_toLinearMap]
    exact PullbackModule.map_comp (GlobalDisc.baseChange F H f)
      e₂.toLinearEquiv.toLinearMap e₁.toLinearEquiv.toLinearMap

/-- Base-change comparison isomorphism for `AdicShtuka.pullback` at a place `(v, w)`. -/
@[expose] def AdicShtuka.pullbackComp {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (α : PullbackModule (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) M
        ≃ₗ[AdicLocalRing G v w R]
        PullbackModule (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) M) :
    PullbackModule (legMap G (canonicalLocalGround g hw) R'
            (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 1)
          (PullbackModule (GlobalDisc.baseChange F H f) M)
        ≃ₗ[AdicLocalRing G v w R']
        PullbackModule (legMap G (canonicalLocalGround g hw) R'
            (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 0)
          (PullbackModule (GlobalDisc.baseChange F H f) M) :=
  let bcU := AdicLocalRing.baseChange G v w f
  let l1R := legMap G (canonicalLocalGround g hw) R
    (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1
  let l0R := legMap G (canonicalLocalGround g hw) R
    (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0
  let l1R' := legMap G (canonicalLocalGround g hw) R'
    (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 1
  let l0R' := legMap G (canonicalLocalGround g hw) R'
    (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 0
  let e1 := PullbackModule.compEquiv (GlobalDisc.baseChange F H f) l1R' M
  let e2 := PullbackModule.congr
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 1).symm M
  let e3 := (PullbackModule.compEquiv l1R bcU M).symm
  let e4 := PullbackModule.mapEquiv bcU α
  let e5 := PullbackModule.compEquiv l0R bcU M
  let e6 := PullbackModule.congr
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0) M
  let e7 := (PullbackModule.compEquiv (GlobalDisc.baseChange F H f) l0R' M).symm
  (((e1.trans e2).trans e3).trans e4).trans ((e5.trans e6).trans e7)

theorem AdicShtuka.pullbackComp_comm {r : ℕ} {X Y : AdicShtuka G R r} (e : AdicShtukaEquiv X Y)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    (AdicShtuka.pullbackComp G f hw (Y.adicComp v w hw)).toLinearMap.comp
        (PullbackModule.map
          (legMap G (canonicalLocalGround g hw) R'
            (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 1)
          (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e.toLinearEquiv).toLinearMap) =
      (PullbackModule.map
        (legMap G (canonicalLocalGround g hw) R'
          (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) 0)
        (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e.toLinearEquiv).toLinearMap).comp
        (AdicShtuka.pullbackComp G f hw (X.adicComp v w hw)).toLinearMap := by
  let l (n : ℕ) := legMap G (canonicalLocalGround g hw) R
    (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) n
  let l' (n : ℕ) := legMap G (canonicalLocalGround g hw) R'
    (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) n
  let a := GlobalDisc.baseChange F H f
  let b := AdicLocalRing.baseChange G v w f
  have h (n : ℕ) : (l' n).comp a = b.comp (l n) :=
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f n).symm
  have hc := pullbackComparison_natural (h 1) (h 0) e.toLinearEquiv
    (X.adicComp v w hw) (Y.adicComp v w hw) ((equiv_comm_iff _ _ _ _ _).mpr (e.comm v w hw))
  have hmap := (equiv_comm_iff _ _ _ _ _).mp hc
  simpa only [AdicShtuka.pullbackComp, baseChangeLeg, LinearEquiv.trans_symm,
    PullbackModule.congr_symm, LinearEquiv.symm_symm, linearTransAssoc] using hmap

/-- Paper: Complete IV.2.2.1, p. 413. Pullback functor `Sht^{ad}_{G,r}(R) ⥤ Sht^{ad}_{G,r}(R')`
along `f : R →ₐ[A] R'`. -/
@[expose] def AdicShtuka.pullback (r : ℕ) : AdicShtuka G R r ⥤ AdicShtuka G R' r where
  obj X :=
    let V := (Vect.pullback (GlobalDisc.baseChange F H f) r).obj ⟨X.carrier, X.rank_eq⟩
    { carrier := V.carrier
      addCommGroup := V.addCommGroup
      module := V.module
      finite := V.finite
      projective := V.projective
      rank_eq := V.rank_eq
      adicComp := fun v w hw => AdicShtuka.pullbackComp G f hw (X.adicComp v w hw) }
  map e :=
    { toLinearEquiv := PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e.toLinearEquiv
      comm := AdicShtuka.pullbackComp_comm G f e }
  map_id X := by
    apply AdicShtukaEquiv.ext
    apply LinearEquiv.toLinearMap_injective
    rw [PullbackModule.mapEquiv_toLinearMap]
    exact PullbackModule.map_id (GlobalDisc.baseChange F H f) X.carrier
  map_comp {X Y Z} e₁ e₂ := by
    apply AdicShtukaEquiv.ext
    apply LinearEquiv.toLinearMap_injective
    change (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f)
        (e₁.toLinearEquiv.trans e₂.toLinearEquiv)).toLinearMap =
      (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e₂.toLinearEquiv).toLinearMap.comp
        (PullbackModule.mapEquiv (GlobalDisc.baseChange F H f) e₁.toLinearEquiv).toLinearMap
    rw [PullbackModule.mapEquiv_toLinearMap, PullbackModule.mapEquiv_toLinearMap,
      PullbackModule.mapEquiv_toLinearMap]
    exact PullbackModule.map_comp (GlobalDisc.baseChange F H f)
      e₂.toLinearEquiv.toLinearMap e₁.toLinearEquiv.toLinearMap

end

section PuncturedComparisonHelpers

-- Recover the square for the original two-step source from the square for the composite leg.
private theorem edge_comm_of_comparison {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (d : A →+* B) (q : B →+* C) (i : A →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N)
    (α : PullbackModule q (PullbackModule d M) ≃ₗ[C] PullbackModule i M)
    (β : PullbackModule q (PullbackModule d N) ≃ₗ[C] PullbackModule i N)
    (h : (PullbackModule.mapEquiv (q.comp d) e).trans
        ((PullbackModule.compEquiv d q N).symm.trans β) =
      ((PullbackModule.compEquiv d q M).symm.trans α).trans (PullbackModule.mapEquiv i e)) :
    β.toLinearMap.comp (PullbackModule.map q (PullbackModule.map d e.toLinearMap)) =
      (PullbackModule.map i e.toLinearMap).comp α.toLinearMap := by
  simpa only [LinearEquiv.trans_symm_cancel_left] using compEquiv_comm_aux d q i e _ _ h

variable (G : IntegralModel c) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
  [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
  (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)

private theorem puncturedFrobLeg_baseChange :
    ((puncturedDiscFrob G R' (canonicalLocalGround g hw) j).comp
      (globalToPuncturedDisc G v w R' j)).comp (GlobalDisc.baseChange F H f) =
    (PuncturedDivisionDisc.baseChange G v w (j + 1) f).comp
      ((puncturedDiscFrob G R (canonicalLocalGround g hw) j).comp
        (globalToPuncturedDisc G v w R j)) := by
  rw [RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w j f,
    ← RingHom.comp_assoc, ← PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob G
      (canonicalLocalGround g hw) j f, RingHom.comp_assoc]

private theorem pullbackEdge_asComparison {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    (α : PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R j) M)
        ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
        PullbackModule (globalToPuncturedDisc G v w R (j + 1)) M) :
    (PullbackModule.compEquiv (globalToPuncturedDisc G v w R' j)
      (puncturedDiscFrob G R' (canonicalLocalGround g hw) j)
      (PullbackModule (GlobalDisc.baseChange F H f) M)).symm.trans
        (Shtuka.pullbackEdge G f hw j α) =
      pullbackComparison (puncturedFrobLeg_baseChange G f hw j)
        (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f).symm
        ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
          (puncturedDiscFrob G R (canonicalLocalGround g hw) j) M).symm.trans α) := by
  simp only [Shtuka.pullbackEdge, pullbackComparison, baseChangeLeg, LinearEquiv.trans_symm,
    PullbackModule.congr_symm, LinearEquiv.symm_symm, linearTransAssoc,
    LinearEquiv.symm_trans_cancel_left]

end PuncturedComparisonHelpers

/-- Paper: Complete IV.2.2.1, p. 413. Pullback along `id_R` is canonically isomorphic to the
identity on `Sht_{G,r}(R)`. -/
theorem Shtuka.pullback_id_equiv (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (X : Shtuka G R r) :
    Nonempty (ShtukaEquiv ((Shtuka.pullback G (AlgHom.id (𝓞 F) R) r).obj X) X) := by
  let f := AlgHom.id (𝓞 F) R
  let a := GlobalDisc.baseChange F H f
  let : Module (GlobalDisc F H R) (PullbackModule a X.carrier) := instModulePullbackModule a X.carrier
  let e := pullbackId (GlobalDisc.baseChange_id F H R) X.carrier
  refine ⟨⟨e, fun v w hw j => ?_⟩⟩
  let d := globalToPuncturedDisc G v w R j
  let q := puncturedDiscFrob G R (canonicalLocalGround g hw) j
  have h := pullbackComparison_id (GlobalDisc.baseChange_id F H R)
    (PuncturedDivisionDisc.baseChange_id G v w (j + 1) R)
    (puncturedFrobLeg_baseChange G f hw j)
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f).symm
    ((PullbackModule.compEquiv d q X.carrier).symm.trans (X.edge v w hw j))
  rw [← pullbackEdge_asComparison G f hw j] at h
  have hmap := edge_comm_of_comparison d q (globalToPuncturedDisc G v w R (j + 1)) e _ _ h
  dsimp only [Shtuka.pullback, Vect.pullback]
  exact hmap

/-- Paper: Complete IV.2.2.1, p. 413. Pullback of shtukas commutes with composition `R → R' → R''`
(since (IV.2.1.1.1) fixes the parameters). -/
theorem Shtuka.pullback_comp_equiv (G : IntegralModel c) {R R' R'' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') (r : ℕ) (X : Shtuka G R r) :
    Nonempty (ShtukaEquiv ((Shtuka.pullback G g' r).obj ((Shtuka.pullback G f r).obj X))
      ((Shtuka.pullback G (g'.comp f) r).obj X)) := by
  let a := GlobalDisc.baseChange F H f
  let a' := GlobalDisc.baseChange F H g'
  let a'' := GlobalDisc.baseChange F H (g'.comp f)
  let : Module (GlobalDisc F H R') (PullbackModule a X.carrier) := instModulePullbackModule a X.carrier
  let : Module (GlobalDisc F H R'') (PullbackModule a' (PullbackModule a X.carrier)) :=
    instModulePullbackModule a' (PullbackModule a X.carrier)
  let : Module (GlobalDisc F H R'') (PullbackModule a'' X.carrier) :=
    instModulePullbackModule a'' X.carrier
  let e := pullbackCompEquiv (GlobalDisc.baseChange_comp F H g' f).symm X.carrier
  refine ⟨⟨e, fun v w hw j => ?_⟩⟩
  let s := canonicalLocalGround g hw
  have h := pullbackComparison_comp (GlobalDisc.baseChange_comp F H g' f).symm
    (PuncturedDivisionDisc.baseChange_comp G v w (j + 1) g' f).symm
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) f).symm
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) g').symm
    (PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc G v w (j + 1) (g'.comp f)).symm
    (puncturedFrobLeg_baseChange G f hw j)
    (puncturedFrobLeg_baseChange G g' hw j)
    (puncturedFrobLeg_baseChange G (g'.comp f) hw j)
    ((PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
      (puncturedDiscFrob G R s j) X.carrier).symm.trans (X.edge v w hw j))
  rw [← pullbackEdge_asComparison G (g'.comp f) hw j, ← pullbackEdge_asComparison G f hw j,
    ← pullbackEdge_asComparison G g' hw j] at h
  have hmap := edge_comm_of_comparison (globalToPuncturedDisc G v w R'' j)
    (puncturedDiscFrob G R'' s j) (globalToPuncturedDisc G v w R'' (j + 1)) e _ _ h
  dsimp only [Shtuka.pullback, Vect.pullback]
  exact hmap

section AdicComparisonHelpers

variable (G : IntegralModel c) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
  [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
  (hw : w.asIdeal.LiesOver v.asIdeal)

private theorem pullbackComp_asComparison {M : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M]
    (α : PullbackModule (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 1) M
        ≃ₗ[AdicLocalRing G v w R]
        PullbackModule (legMap G (canonicalLocalGround g hw) R
            (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) 0) M) :
    AdicShtuka.pullbackComp G f hw α =
      pullbackComparison
        (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 1).symm
        (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0).symm α := by
  simp only [AdicShtuka.pullbackComp, pullbackComparison, baseChangeLeg, LinearEquiv.trans_symm,
    PullbackModule.congr_symm, LinearEquiv.symm_symm, linearTransAssoc]

end AdicComparisonHelpers

/-- Paper: Complete IV.2.2.1, p. 413. Pullback along `id_R` is canonically isomorphic to the
identity on `Sht^{ad}_{G,r}(R)`. -/
theorem AdicShtuka.pullback_id_equiv (G : IntegralModel c) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] (r : ℕ) (X : AdicShtuka G R r) :
    Nonempty (AdicShtukaEquiv ((AdicShtuka.pullback G (AlgHom.id (𝓞 F) R) r).obj X) X) := by
  let f := AlgHom.id (𝓞 F) R
  let e := pullbackId (GlobalDisc.baseChange_id F H R) X.carrier
  refine ⟨⟨e, fun v w hw => ?_⟩⟩
  have h := pullbackComparison_id (GlobalDisc.baseChange_id F H R)
    (AdicLocalRing.baseChange_id G v w R)
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 1).symm
    (AdicLocalRing.baseChange_comp_legMap G (canonicalLocalGround g hw) f 0).symm (X.adicComp v w hw)
  let : Module (GlobalDisc F H R) (PullbackModule (GlobalDisc.baseChange F H f) X.carrier) :=
    instModulePullbackModule (GlobalDisc.baseChange F H f) X.carrier
  have hmap := (equiv_comm_iff _ _ e _ _).mp h
  dsimp only [AdicShtuka.pullback, Vect.pullback]
  rw [pullbackComp_asComparison G (AlgHom.id (𝓞 F) R) hw]
  exact hmap

/-- Paper: Complete IV.2.2.1, p. 413. Pullback of adic shtukas commutes with composition
`R → R' → R''`. -/
theorem AdicShtuka.pullback_comp_equiv (G : IntegralModel c) {R R' R'' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') (r : ℕ) (X : AdicShtuka G R r) :
    Nonempty (AdicShtukaEquiv ((AdicShtuka.pullback G g' r).obj ((AdicShtuka.pullback G f r).obj X))
      ((AdicShtuka.pullback G (g'.comp f) r).obj X)) := by
  let a := GlobalDisc.baseChange F H f
  let a' := GlobalDisc.baseChange F H g'
  let a'' := GlobalDisc.baseChange F H (g'.comp f)
  let : Module (GlobalDisc F H R') (PullbackModule a X.carrier) := instModulePullbackModule a X.carrier
  let : Module (GlobalDisc F H R'') (PullbackModule a' (PullbackModule a X.carrier)) :=
    instModulePullbackModule a' (PullbackModule a X.carrier)
  let : Module (GlobalDisc F H R'') (PullbackModule a'' X.carrier) :=
    instModulePullbackModule a'' X.carrier
  let e := pullbackCompEquiv (GlobalDisc.baseChange_comp F H g' f).symm X.carrier
  refine ⟨⟨e, fun v w hw => ?_⟩⟩
  let s := canonicalLocalGround g hw
  have h := pullbackComparison_comp (GlobalDisc.baseChange_comp F H g' f).symm
    (AdicLocalRing.baseChange_comp G v w g' f).symm
    (AdicLocalRing.baseChange_comp_legMap G s f 0).symm
    (AdicLocalRing.baseChange_comp_legMap G s g' 0).symm
    (AdicLocalRing.baseChange_comp_legMap G s (g'.comp f) 0).symm
    (AdicLocalRing.baseChange_comp_legMap G s f 1).symm
    (AdicLocalRing.baseChange_comp_legMap G s g' 1).symm
    (AdicLocalRing.baseChange_comp_legMap G s (g'.comp f) 1).symm (X.adicComp v w hw)
  have hmap := (equiv_comm_iff _ _ e _ _).mp h
  dsimp only [AdicShtuka.pullback, Vect.pullback]
  rw [pullbackComp_asComparison G g' hw, pullbackComp_asComparison G (g'.comp f) hw,
    pullbackComp_asComparison G f hw]
  exact hmap

end PullbackFunctor

/-! ### Zariski-local existence of bases (p. 414) -/

section ZariskiLocalFreeness

section CoefficientRingHelpers

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type*} [CommRing R] [Algebra (𝓞 F) R]

private theorem coefficientRing_finite :
    Module.Finite R ((𝓞 H) ⊗[𝓞 F] R) := by
  let e := Algebra.TensorProduct.commRight (𝓞 F) R (𝓞 H)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

variable {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R']

private def coefficientBaseChange (f : R →ₐ[𝓞 F] R') :
    ((𝓞 H) ⊗[𝓞 F] R) →+* ((𝓞 H) ⊗[𝓞 F] R') :=
  (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom

private theorem coefficientBaseChange_isLocalization [Algebra R R'] [IsScalarTower (𝓞 F) R R']
    (S : Submonoid R) [IsLocalization S R'] :
    let _ : Algebra ((𝓞 H) ⊗[𝓞 F] R) ((𝓞 H) ⊗[𝓞 F] R') :=
      (coefficientBaseChange (H := H) (IsScalarTower.toAlgHom (𝓞 F) R R')).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid ((𝓞 H) ⊗[𝓞 F] R) S) ((𝓞 H) ⊗[𝓞 F] R') := by
  let f := IsScalarTower.toAlgHom (𝓞 F) R R'
  let : Algebra ((𝓞 H) ⊗[𝓞 F] R) ((𝓞 H) ⊗[𝓞 F] R') :=
    (coefficientBaseChange (H := H) f).toAlgebra
  have : IsScalarTower (𝓞 H) ((𝓞 H) ⊗[𝓞 F] R) ((𝓞 H) ⊗[𝓞 F] R') := by
    apply IsScalarTower.of_algebraMap_eq'
    ext x
    show x ⊗ₜ[𝓞 F] (1 : R') =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f (x ⊗ₜ[𝓞 F] (1 : R))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  apply IsLocalization.tensorProduct_tensorProduct_right (𝓞 F) (𝓞 H) S R'
  ext x
  show Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f ((1 : 𝓞 H) ⊗ₜ[𝓞 F] x) =
    (1 : 𝓞 H) ⊗ₜ[𝓞 F] algebraMap R R' x
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl


private theorem constantCoeff_baseChange (f : R →ₐ[𝓞 F] R') :
    (PowerSeries.constantCoeff : GlobalDisc F H R' →+* _).comp (GlobalDisc.baseChange F H f) =
      (coefficientBaseChange (H := H) f).comp
        (PowerSeries.constantCoeff : GlobalDisc F H R →+* _) := by
  let b := coefficientBaseChange (H := H) f
  have h (x : PowerSeries ((𝓞 H) ⊗[𝓞 F] R)) :
      PowerSeries.constantCoeff (PowerSeries.map b x) = b (PowerSeries.constantCoeff x) := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using PowerSeries.coeff_map b 0 x
  exact RingHom.ext h


end CoefficientRingHelpers

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Paper: Complete IV.2.2.2, p. 414. For every prime ideal `𝔭` of `R`, the ring
`B ⊗_A R_𝔭` is semilocal (has finitely many maximal ideals). -/
theorem globalDisc_semilocal_of_localization (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (p : PrimeSpectrum R) :
    Set.Finite { m : Ideal ((𝓞 H) ⊗[𝓞 F] Localization.AtPrime p.asIdeal) | m.IsMaximal } := by
  let Rp := Localization.AtPrime p.asIdeal
  let Bp := (𝓞 H) ⊗[𝓞 F] Rp
  have : Module.Finite Rp Bp := coefficientRing_finite (F := F) (H := H) (R := Rp)
  refine (Algebra.QuasiFinite.finite_primesOver (S := Bp) (IsLocalRing.maximalIdeal Rp)).subset ?_
  intro m hm
  let : m.IsMaximal := hm
  exact ⟨hm.isPrime, ⟨(IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Rp) m)).symm⟩⟩

/-- Paper: Complete IV.2.2.2, p. 414. The power-series parameter `h = PowerSeries.X` belongs to
the Jacobson radical of `S_R = (B ⊗_A R)⟦h⟧`. -/
theorem globalDisc_X_mem_jacobson (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    (PowerSeries.X : GlobalDisc F H R) ∈ Ideal.jacobson (⊥ : Ideal (GlobalDisc F H R)) := by
  have h : (PowerSeries.X : PowerSeries ((𝓞 H) ⊗[𝓞 F] R)) ∈
      Ring.jacobson (PowerSeries ((𝓞 H) ⊗[𝓞 F] R)) := by
    rw [Ring.mem_jacobson_iff]
    intro y
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_one, zero_add]
    exact isUnit_one
  rw [Ideal.jacobson_bot]
  exact h

section LocalizedBasisHelpers
variable {R A B U N : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B]
  [AddCommGroup U] [Module A U] [AddCommGroup N] [Module A N]

private theorem localizedMap_baseChange_surjective_iff (S : Submonoid R)
    [IsLocalization (Algebra.algebraMapSubmonoid A S) B]
    [Module R U] [IsScalarTower R A U] [Module R N] [IsScalarTower R A N] (φ : U →ₗ[A] N) :
    Function.Surjective (LocalizedModule.map S (φ.restrictScalars R)) ↔
      Function.Surjective (φ.baseChange B) := by
  let : Algebra R B := .compHom B (algebraMap R A)
  let : IsScalarTower R A B := .of_algebraMap_eq' rfl
  let f := TensorProduct.mk A B U 1
  let g := TensorProduct.mk A B N 1
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid A S) f := inferInstanceAs
    (IsLocalizedModule (Algebra.algebraMapSubmonoid A S) (TensorProduct.mk A B U 1))
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid A S) g := inferInstanceAs
    (IsLocalizedModule (Algebra.algebraMapSubmonoid A S) (TensorProduct.mk A B N 1))
  let fR := f.restrictScalars R
  let gR := g.restrictScalars R
  have : IsLocalizedModule S fR := IsLocalizedModule.restrictScalars S f
  have : IsLocalizedModule S gR := IsLocalizedModule.restrictScalars S g
  have he : IsLocalizedModule.map S fR gR (φ.restrictScalars R) =
      (φ.baseChange B).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext S fR gR
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply]
    simp only [LinearMap.restrictScalars_apply, fR, gR, f, g, TensorProduct.mk_apply,
      LinearMap.baseChange_tmul]
  rw [LocalizedModule.coe_map_eq fR gR, he, EquivLike.comp_surjective,
    EquivLike.surjective_comp, LinearMap.coe_restrictScalars]

private theorem spreadCoefficientSurjection (p : Ideal R) [p.IsPrime]
    [IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) B]
    [Module R U] [IsScalarTower R A U] [Module R N] [IsScalarTower R A N]
    [Module.FinitePresentation A U] [Module.Finite R N]
    (σ : (B ⊗[A] U) →ₗ[B] B ⊗[A] N) (hs : Function.Surjective σ) :
    ∃ a ∉ p, ∃ φ : U →ₗ[A] N,
      Function.Surjective (LocalizedModule.map (Submonoid.powers a) (φ.restrictScalars R)) := by
  let T := Algebra.algebraMapSubmonoid A p.primeCompl
  let f := TensorProduct.mk A B U 1
  let g := TensorProduct.mk A B N 1
  have : IsLocalizedModule T f := inferInstanceAs
    (IsLocalizedModule (Algebra.algebraMapSubmonoid A p.primeCompl) (TensorProduct.mk A B U 1))
  have : IsLocalizedModule T g := inferInstanceAs
    (IsLocalizedModule (Algebra.algebraMapSubmonoid A p.primeCompl) (TensorProduct.mk A B N 1))
  obtain ⟨φ, -, -, hφ⟩ := Module.exists_localizedMap_surjective_of_surjective T f g
    (ϕ := σ.restrictScalars A) hs
  have he : IsLocalizedModule.map T f g φ = (φ.baseChange B).restrictScalars A := by
    apply IsLocalizedModule.linearMap_ext T f g
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply]
    simp only [LinearMap.restrictScalars_apply, f, g, TensorProduct.mk_apply, LinearMap.baseChange_tmul]
  rw [he] at hφ
  obtain ⟨a, ha, hlocal⟩ := Module.exists_localizedMap_away_surjective_of_localizedMap_atPrime_surjective
    p (φ.restrictScalars R) ((localizedMap_baseChange_surjective_iff p.primeCompl φ).mpr hφ)
  exact ⟨a, ha, φ, hlocal⟩

end LocalizedBasisHelpers

section FiniteProjectiveBasisHelpers

private theorem vect_equiv_pi_of_reduction {A B : Type*} [CommRing A] [CommRing B]
    (b : A →+* B) (hb : Function.Surjective b) (hjac : RingHom.ker b ≤ Ring.jacobson A)
    {r : ℕ} (N : Vect A r) (e : PullbackModule b N.carrier ≃ₗ[B] (Fin r → B)) :
    Nonempty (N.carrier ≃ₗ[A] (Fin r → A)) := by
  let : Algebra A B := b.toAlgebra
  let I := RingHom.ker b
  let q : (A ⧸ I) ≃ₐ[A] B := AlgEquiv.ofCommutes (RingHom.quotientKerEquivOfSurjective hb)
    (RingHom.quotientKerEquivOfSurjective_apply_mk hb)
  let Q := I • (⊤ : Submodule A N.carrier)
  let p : (N.carrier ⧸ Q) ≃ₗ[A] B ⊗[A] N.carrier :=
    (TensorProduct.quotTensorEquivQuotSMul N.carrier I).symm.trans (q.toLinearEquiv.rTensor N.carrier)
  let e' : B ⊗[A] N.carrier ≃ₗ[B] (Fin r → B) := e
  let t : (Fin r → A) →ₗ[A] (Fin r → B) :=
    LinearMap.pi fun i => (Algebra.linearMap A B).comp (LinearMap.proj i)
  have ht : Function.Surjective t := by
    intro y
    choose x hx using fun i => hb (y i)
    exact ⟨x, funext hx⟩
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property Q.mkQ
    (p.symm.toLinearMap.comp ((e'.symm.restrictScalars A).toLinearMap.comp t))
    (Submodule.mkQ_surjective Q)
  have hsurj : Function.Surjective φ := φ.surjective_of_surjective_comp_mkQ I hjac <| by
    rw [hφ]
    exact p.symm.surjective.comp (e'.symm.surjective.comp ht)
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq hsurj fun m hm =>
    ((Vect.freeObj A r).rank_eq ⟨m, hm.isPrime⟩).trans (N.rank_eq ⟨m, hm.isPrime⟩).symm
  exact ⟨(LinearEquiv.ofBijective φ hbij).symm⟩

private theorem vect_basis_of_semilocal {A : Type*} [CommRing A] [Finite (MaximalSpectrum A)]
    {r : ℕ} (N : Vect A r) : Nonempty (Module.Basis (Fin r) A N.carrier) := by
  refine Module.nonempty_basis_of_flat_of_finrank_eq A N.carrier r fun m => ?_
  let : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let p : PrimeSpectrum (A ⧸ m.asIdeal) := ⟨⊥, inferInstance⟩
  have h := Module.rankAtStalk_baseChange (R := A) (M := N.carrier) (S := A ⧸ m.asIdeal) p
  rw [congrFun (Module.rankAtStalk_eq_finrank_of_free
    (R := A ⧸ m.asIdeal) (M := (A ⧸ m.asIdeal) ⊗[A] N.carrier)) p] at h
  exact h.trans (N.rank_eq _)


private theorem tensor_equiv_pi_of_surjective {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (N : Vect A r) (φ : (Fin r → A) →ₗ[A] N.carrier)
    (hφ : Function.Surjective (φ.baseChange B)) :
    Nonempty ((B ⊗[A] N.carrier) ≃ₗ[B] (Fin r → B)) := by
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq hφ fun m hm => by
    let p : PrimeSpectrum B := ⟨m, hm.isPrime⟩
    have h : Module.rankAtStalk (Fin r → A) (p.comap (algebraMap A B)) = r :=
      (Vect.freeObj A r).rank_eq _
    rw [Module.rankAtStalk_baseChange (S := B) (M := Fin r → A) p,
      Module.rankAtStalk_baseChange (S := B) (M := N.carrier) p, h, N.rank_eq]
  exact ⟨(LinearEquiv.ofBijective _ hbij).symm.trans (TensorProduct.piScalarRight A B B (Fin r))⟩

end FiniteProjectiveBasisHelpers

section GlobalDiscLocalBasisHelpers

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem globalDisc_equiv_pi_near_prime (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (M : Vect (GlobalDisc F H R) r) (p : PrimeSpectrum R) :
    ∃ k ∉ p.asIdeal, Nonempty (PullbackModule
        (GlobalDisc.baseChange F H (IsScalarTower.toAlgHom (𝓞 F) R (Localization.Away k))) M.carrier
      ≃ₗ[GlobalDisc F H (Localization.Away k)] (Fin r → GlobalDisc F H (Localization.Away k))) := by
  let C := (𝓞 H) ⊗[𝓞 F] R
  let b : GlobalDisc F H R →+* C := PowerSeries.constantCoeff
  let N := (Vect.pullback b r).obj M
  let Rp := Localization.AtPrime p.asIdeal
  let Cp := (𝓞 H) ⊗[𝓞 F] Rp
  let fp := IsScalarTower.toAlgHom (𝓞 F) R Rp
  let bp := coefficientBaseChange (H := H) fp
  let : Algebra C Cp := bp.toAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid C p.asIdeal.primeCompl) Cp :=
    coefficientBaseChange_isLocalization (F := F) (H := H) p.asIdeal.primeCompl
  have : Finite {m : Ideal Cp | m.IsMaximal} := Set.Finite.to_subtype
    (globalDisc_semilocal_of_localization (F := F) (H := H) R p)
  have : Finite (MaximalSpectrum Cp) :=
    Finite.of_injective (fun m => (⟨m.asIdeal, m.isMaximal⟩ : {m : Ideal Cp | m.IsMaximal}))
      (fun _ _ h => MaximalSpectrum.ext (congrArg Subtype.val h))
  let Np := (Vect.pullback bp r).obj N
  obtain ⟨basis⟩ := vect_basis_of_semilocal Np
  let e : Cp ⊗[C] N.carrier ≃ₗ[Cp] (Fin r → Cp) := basis.equivFun
  let σ := (TensorProduct.piScalarRight C Cp Cp (Fin r)).trans e.symm
  let : Module R N.carrier := Module.compHom N.carrier (algebraMap R C)
  have : IsScalarTower R C N.carrier := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite R C := coefficientRing_finite (F := F) (H := H) (R := R)
  have : Module.Finite R N.carrier := Module.Finite.trans C N.carrier
  obtain ⟨k, hk, φ, hφ⟩ := spreadCoefficientSurjection p.asIdeal σ.toLinearMap σ.surjective
  refine ⟨k, hk, ?_⟩
  let Rk := Localization.Away k
  let Ck := (𝓞 H) ⊗[𝓞 F] Rk
  let fk := IsScalarTower.toAlgHom (𝓞 F) R Rk
  let bk := coefficientBaseChange (H := H) fk
  let : Algebra C Ck := bk.toAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid C (Submonoid.powers k)) Ck :=
    coefficientBaseChange_isLocalization (F := F) (H := H) (Submonoid.powers k)
  have hs := (localizedMap_baseChange_surjective_iff (B := Ck) (Submonoid.powers k) φ).mp hφ
  obtain ⟨ek⟩ := tensor_equiv_pi_of_surjective N φ hs
  let c : GlobalDisc F H Rk →+* Ck := PowerSeries.constantCoeff
  let Mk := (Vect.pullback (GlobalDisc.baseChange F H fk) r).obj M
  let ek' : PullbackModule bk (PullbackModule b M.carrier) ≃ₗ[Ck] (Fin r → Ck) := ek
  have hker : RingHom.ker c ≤ Ring.jacobson (GlobalDisc F H Rk) := by
    have hX := globalDisc_X_mem_jacobson (F := F) (H := H) Rk
    rw [Ideal.jacobson_bot] at hX
    refine le_trans ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX))
    intro x hx
    exact Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr (RingHom.mem_ker.mp hx))
  exact vect_equiv_pi_of_reduction c PowerSeries.constantCoeff_surj hker Mk
    ((baseChangeLeg (constantCoeff_baseChange (F := F) (H := H) fk) M.carrier).trans ek')

end GlobalDiscLocalBasisHelpers

/-- Paper: Complete IV.2.2.2, p. 414. Every finite projective `S_R`-module `M` of constant rank `r`
admits a basis Zariski locally on `Spec R`: there exists a finite standard open cover
`{Spec R_{f_k}}` (`∑ R f_k = R`) over each piece of which `M ⊗_{S_R} S_{R_{f_k}}` is free of
rank `r`. -/
theorem globalDisc_projective_locally_free_zariski (R : Type*) [CommRing R] [Algebra (𝓞 F) R]
    (r : ℕ) (M : Vect (GlobalDisc F H R) r) :
    ∃ (n : ℕ) (f : Fin n → R),
      Ideal.span (Set.range f) = ⊤ ∧
      ∀ k : Fin n,
        Nonempty (PullbackModule
            (GlobalDisc.baseChange F H
              (IsScalarTower.toAlgHom (𝓞 F) R (Localization.Away (f k)))) M.carrier
          ≃ₗ[GlobalDisc F H (Localization.Away (f k))]
            (Fin r → GlobalDisc F H (Localization.Away (f k)))) := by
  classical
  let s : Set R := { f | Nonempty (PullbackModule
      (GlobalDisc.baseChange F H (IsScalarTower.toAlgHom (𝓞 F) R (Localization.Away f))) M.carrier
        ≃ₗ[GlobalDisc F H (Localization.Away f)] (Fin r → GlobalDisc F H (Localization.Away f))) }
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := (Ideal.span s).exists_le_maximal h
    obtain ⟨f, hf, hfree⟩ := globalDisc_equiv_pi_near_prime R r M ⟨m, hm.isPrime⟩
    exact hf (hle (Ideal.subset_span (s := s) hfree))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  let e := Fintype.equivFin (↥t)
  let f : Fin (Fintype.card (↥t)) → R := fun k => (e.symm k : R)
  have hr : Set.range f = (t : Set R) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  exact ⟨_, f, hr.symm ▸ ht, fun k => hts (e.symm k).property⟩

/-- Paper: Complete IV.2.2.2, p. 414. Consequence for stackifying (IV.2.2.2.1): every object of
`Sht_{G,r}(R)` lies Zariski-locally on `Spec R` in the essential image of the action groupoid
`[∏_x GL_r(P_{x, R_{f_k}}) / GL_r(S_{R_{f_k}})]` (and likewise for `Sht^{ad}_{G,r}`). -/
theorem shtuka_locally_in_actionGroupoid_zariski {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)
    (X : Shtuka G R r) :
    ∃ (n : ℕ) (f : Fin n → R),
      Ideal.span (Set.range f) = ⊤ ∧
      ∀ k : Fin n,
        let fk := IsScalarTower.toAlgHom (𝓞 F) R (Localization.Away (f k))
        ∃ C : ActionGroupoid (GL (Fin r) (GlobalDisc F H (Localization.Away (f k))))
            ((shtukaDiagram G (Localization.Away (f k))).GLProd r),
          Nonempty (((shtukaDiagram G (Localization.Away (f k))).actionToModuli r).obj C ⟶
            (shtukaEquivModuli G (Localization.Away (f k)) r).functor.obj
              ((Shtuka.pullback G fk r).obj X)) := by
  obtain ⟨n, f, hf, hfree⟩ :=
    globalDisc_projective_locally_free_zariski R r ⟨X.carrier, X.rank_eq⟩
  refine ⟨n, f, hf, fun k => ?_⟩
  let Rk := Localization.Away (f k)
  let fk := IsScalarTower.toAlgHom (𝓞 F) R Rk
  let Y := (shtukaEquivModuli G Rk r).functor.obj ((Shtuka.pullback G fk r).obj X)
  exact ((shtukaDiagram G Rk).actionToModuli_essImage r Y).mpr (hfree k)

/-- Paper: Complete IV.2.2.2, (IV.2.2.2.1), p. 414. The adic action groupoid is likewise
Zariski locally essentially surjective on the parameter scheme. -/
theorem adicShtuka_locally_in_actionGroupoid_zariski {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ)
    (X : AdicShtuka G R r) :
    ∃ (n : ℕ) (f : Fin n → R),
      Ideal.span (Set.range f) = ⊤ ∧
      ∀ k : Fin n,
        let fk := IsScalarTower.toAlgHom (𝓞 F) R (Localization.Away (f k))
        ∃ C : ActionGroupoid (GL (Fin r) (GlobalDisc F H (Localization.Away (f k))))
            ((adicShtukaDiagram G (Localization.Away (f k))).GLProd r),
          Nonempty (((adicShtukaDiagram G (Localization.Away (f k))).actionToModuli r).obj C ⟶
            (adicShtukaEquivModuli G (Localization.Away (f k)) r).functor.obj
              ((AdicShtuka.pullback G fk r).obj X)) := by
  obtain ⟨n, f, hf, hfree⟩ :=
    globalDisc_projective_locally_free_zariski R r ⟨X.carrier, X.rank_eq⟩
  refine ⟨n, f, hf, fun k => ?_⟩
  let Rk := Localization.Away (f k)
  let fk := IsScalarTower.toAlgHom (𝓞 F) R Rk
  let Y := (adicShtukaEquivModuli G Rk r).functor.obj ((AdicShtuka.pullback G fk r).obj X)
  exact ((adicShtukaDiagram G Rk).actionToModuli_essImage r Y).mpr (hfree k)

end ZariskiLocalFreeness

end ModuliInstantiations

end Masullo.PartIV.Shtukas
