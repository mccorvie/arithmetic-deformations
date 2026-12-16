module

public import Masullo.PartIV.Chapter2.DivisionDiscs
public import Masullo.PartIV.Chapter2.PullbackModule
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

/-! ### Shtukas of rank `r` (Definition IV.2.1.2.1) -/

/-! ### Private functoriality helpers for `PullbackModule` -/

section PullbackComm

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

/-- Inverting a global isomorphism that intertwines two Frobenius edges. -/
private theorem pullback_symm_comm {i : A →+* B} {f : B →+* C} {k : A →+* C}
    {a : PullbackModule f (PullbackModule i M) →ₗ[C] PullbackModule k M}
    {b : PullbackModule f (PullbackModule i N) →ₗ[C] PullbackModule k N} (e : M ≃ₗ[A] N)
    (h : b.comp (PullbackModule.map f (PullbackModule.map i e.toLinearMap)) =
      (PullbackModule.map k e.toLinearMap).comp a) :
    a.comp (PullbackModule.map f (PullbackModule.map i e.symm.toLinearMap)) =
      (PullbackModule.map k e.symm.toLinearMap).comp b := by
  have h₁ : (PullbackModule.map k e.symm.toLinearMap).comp
      (PullbackModule.map k e.toLinearMap) = LinearMap.id := by
    rw [← PullbackModule.map_comp, LinearEquiv.symm_comp, PullbackModule.map_id]
  have h₂ : (PullbackModule.map f (PullbackModule.map i e.toLinearMap)).comp
      (PullbackModule.map f (PullbackModule.map i e.symm.toLinearMap)) = LinearMap.id := by
    rw [← PullbackModule.map_comp, ← PullbackModule.map_comp, LinearEquiv.comp_symm,
      PullbackModule.map_id, PullbackModule.map_id]
  calc a.comp (PullbackModule.map f (PullbackModule.map i e.symm.toLinearMap))
      = (((PullbackModule.map k e.symm.toLinearMap).comp
          (PullbackModule.map k e.toLinearMap)).comp a).comp
          (PullbackModule.map f (PullbackModule.map i e.symm.toLinearMap)) := by
        rw [h₁, LinearMap.id_comp]
    _ = ((PullbackModule.map k e.symm.toLinearMap).comp b).comp
          ((PullbackModule.map f (PullbackModule.map i e.toLinearMap)).comp
            (PullbackModule.map f (PullbackModule.map i e.symm.toLinearMap))) := by
        rw [LinearMap.comp_assoc a, ← h]; simp only [LinearMap.comp_assoc]
    _ = (PullbackModule.map k e.symm.toLinearMap).comp b := by rw [h₂, LinearMap.comp_id]

/-- Composing two global maps that intertwine Frobenius edges. -/
private theorem pullback_trans_comm {i : A →+* B} {f : B →+* C} {k : A →+* C}
    {a : PullbackModule f (PullbackModule i M) →ₗ[C] PullbackModule k M}
    {b : PullbackModule f (PullbackModule i N) →ₗ[C] PullbackModule k N}
    {d : PullbackModule f (PullbackModule i P) →ₗ[C] PullbackModule k P}
    (φ : M →ₗ[A] N) (ψ : N →ₗ[A] P)
    (hφ : b.comp (PullbackModule.map f (PullbackModule.map i φ)) =
      (PullbackModule.map k φ).comp a)
    (hψ : d.comp (PullbackModule.map f (PullbackModule.map i ψ)) =
      (PullbackModule.map k ψ).comp b) :
    d.comp (PullbackModule.map f (PullbackModule.map i (ψ.comp φ))) =
      (PullbackModule.map k (ψ.comp φ)).comp a := by
  rw [PullbackModule.map_comp, PullbackModule.map_comp, PullbackModule.map_comp,
    ← LinearMap.comp_assoc, hψ, LinearMap.comp_assoc, hφ, LinearMap.comp_assoc]

end PullbackComm

section ShtukaDefs

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g}

/-- Paper: Complete Definition IV.2.1.2.1 (`sht:definition`, `sht:edge`), p. 411. A shtuka of
constant rank `r` for `G` over an `A`-algebra `R` consists of a finite projective `S_R`-module `M`
of constant rank `r` (meaning `rankAtStalk M p = r` at every prime `p ∈ Spec S_R`, which makes the
zero-ring case a point) together with, for every `v`, `w ∣ v` and `j : ℕ` (indexing the
`(j + 1)`-th division divisor, matching `DivisionSeries.lean`), a `P_{j+1}`-linear isomorphism
`α_{w, j+1} : f_{j+1}^* M_j ≃ₗ[P_{j+1}] M_{j+1}`. No return map at the origin (`j = 0`) and no
commutation across distinct primes is imposed. -/
structure Shtuka (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (r : ℕ) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module (GlobalDisc F H R) carrier]
  [finite : Module.Finite (GlobalDisc F H R) carrier]
  [projective : Module.Projective (GlobalDisc F H R) carrier]
  rank_eq (p : PrimeSpectrum (GlobalDisc F H R)) :
    Module.rankAtStalk (R := GlobalDisc F H R) carrier p = r
  edge (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
      (PullbackModule (globalToPuncturedDisc G v w R j) carrier)
      ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
      PullbackModule (globalToPuncturedDisc G v w R (j + 1)) carrier

attribute [instance] Shtuka.addCommGroup Shtuka.module Shtuka.finite Shtuka.projective

section Morphisms
variable {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R] {r₁ r₂ r₃ : ℕ}

/-- Auxiliary to Complete Definition IV.2.1.2.1, p. 411. A general linear morphism of shtukas
is a single `S_R`-linear map of global modules intertwining all local comparisons
`α_{w, j+1}` (`j : ℕ`). -/
structure ShtukaHom (X : Shtuka G R r₁) (Y : Shtuka G R r₂) where
  toLinearMap : X.carrier →ₗ[GlobalDisc F H R] Y.carrier
  comm (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (Y.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j) toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1)) toLinearMap).comp
        (X.edge v w hw j).toLinearMap

/-- Paper: Complete Definition IV.2.1.2.1, p. 411. An isomorphism of shtukas is a single
`S_R`-linear isomorphism of global modules intertwining all local comparisons `α_{w, j+1}`. -/
structure ShtukaEquiv (X : Shtuka G R r₁) (Y : Shtuka G R r₂) where
  toLinearEquiv : X.carrier ≃ₗ[GlobalDisc F H R] Y.carrier
  comm (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (Y.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j) toLinearEquiv.toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1)) toLinearEquiv.toLinearMap).comp
        (X.edge v w hw j).toLinearMap

/-- Identity isomorphism of a shtuka. -/
@[expose] def ShtukaEquiv.refl (X : Shtuka G R r₁) : ShtukaEquiv X X where
  toLinearEquiv := LinearEquiv.refl (GlobalDisc F H R) X.carrier
  comm v w hw j := by
    rw [LinearEquiv.refl_toLinearMap, PullbackModule.map_id, PullbackModule.map_id,
      PullbackModule.map_id, LinearMap.comp_id, LinearMap.id_comp]

theorem shtukaEquiv_symm_comm {X : Shtuka G R r₁} {Y : Shtuka G R r₂} (e : ShtukaEquiv X Y)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (X.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j)
            e.toLinearEquiv.symm.toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1))
        e.toLinearEquiv.symm.toLinearMap).comp (Y.edge v w hw j).toLinearMap :=
  pullback_symm_comm e.toLinearEquiv (e.comm v w hw j)

/-- Inverse of an isomorphism of shtukas. -/
@[expose] def ShtukaEquiv.symm {X : Shtuka G R r₁} {Y : Shtuka G R r₂} (e : ShtukaEquiv X Y) :
    ShtukaEquiv Y X where
  toLinearEquiv := e.toLinearEquiv.symm
  comm := shtukaEquiv_symm_comm e

theorem shtukaEquiv_trans_comm {X : Shtuka G R r₁} {Y : Shtuka G R r₂} {Z : Shtuka G R r₃}
    (e₁ : ShtukaEquiv X Y) (e₂ : ShtukaEquiv Y Z) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    (Z.edge v w hw j).toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j)
            (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1))
        (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap).comp
        (X.edge v w hw j).toLinearMap :=
  pullback_trans_comm e₁.toLinearEquiv.toLinearMap e₂.toLinearEquiv.toLinearMap
    (e₁.comm v w hw j) (e₂.comm v w hw j)

/-- Composition of isomorphisms of shtukas. -/
@[expose] def ShtukaEquiv.trans {X : Shtuka G R r₁} {Y : Shtuka G R r₂} {Z : Shtuka G R r₃}
    (e₁ : ShtukaEquiv X Y) (e₂ : ShtukaEquiv Y Z) : ShtukaEquiv X Z where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  comm := shtukaEquiv_trans_comm e₁ e₂

/-- Paper: Complete IV.2.1.2, p. 412 (unnumbered display after Definition IV.2.1.2.1).
The two-iteration composite comparison:
`f_{j+2}^* f_{j+1}^* M_j --(f_{j+2}^* α_{w, j+1})--> f_{j+2}^* M_{j+1} --(α_{w, j+2})--> M_{j+2}`. -/
@[expose] def Shtuka.edgeComp₂ (X : Shtuka G R r₁) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) (j + 1))
      (PullbackModule (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
        (PullbackModule (globalToPuncturedDisc G v w R j) X.carrier))
      ≃ₗ[PuncturedDivisionDisc G v w R (j + 2)]
      PullbackModule (globalToPuncturedDisc G v w R (j + 2)) X.carrier :=
  (PullbackModule.mapEquiv (puncturedDiscFrob G R (canonicalLocalGround g hw) (j + 1))
    (X.edge v w hw j)).trans (X.edge v w hw (j + 1))
end Morphisms

section LatticeEquivs
variable (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)

/-- Canonical scalar-extension isomorphism `P_j ⊗_{P^+_j} M^+_j ≃ₗ[P_j] M_j`. -/
@[expose] def divisionToPuncturedEquiv (M : Type*) [AddCommGroup M] [Module (GlobalDisc F H R) M] :
    PullbackModule (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j))
      (PullbackModule (globalToDivisionDisc G v w R j) M)
      ≃ₗ[PuncturedDivisionDisc G v w R j]
      PullbackModule (globalToPuncturedDisc G v w R j) M :=
  PullbackModule.compEquiv (globalToDivisionDisc G v w R j)
    (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)) M

@[simp] theorem divisionToPuncturedEquiv_tmul {M : Type*} [AddCommGroup M]
    [Module (GlobalDisc F H R) M] (p : PuncturedDivisionDisc G v w R j)
    (a : DivisionDisc G v w R j) (m : M) :
    divisionToPuncturedEquiv G v w R j M
        (PullbackModule.tmul
          (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)) p
          (PullbackModule.tmul (globalToDivisionDisc G v w R j) a m)) =
      PullbackModule.tmul (globalToPuncturedDisc G v w R j)
        (p * algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j) a) m :=
  PullbackModule.compEquiv_tmul _ _ p a m

@[simp] theorem divisionToPuncturedEquiv_symm_tmul {M : Type*} [AddCommGroup M]
    [Module (GlobalDisc F H R) M] (p : PuncturedDivisionDisc G v w R j) (m : M) :
    (divisionToPuncturedEquiv G v w R j M).symm
        (PullbackModule.tmul (globalToPuncturedDisc G v w R j) p m) =
      PullbackModule.tmul
        (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)) p
        (PullbackModule.tmul (globalToDivisionDisc G v w R j) 1 m) :=
  PullbackModule.compEquiv_symm_tmul _ _ p m
end LatticeEquivs

section FrobLatticeEquivs
variable (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)

theorem frobDivisionToPunctured_ringHom_eq :
    ((algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))).comp
        (divisionDiscFrob G R s j)).comp (globalToDivisionDisc G v w R j) =
      (puncturedDiscFrob G R s j).comp (globalToPuncturedDisc G v w R j) := by
  rw [← puncturedDiscFrob_comp_algebraMap G R s j, RingHom.comp_assoc]; rfl

/-- Canonical scalar-extension isomorphism
`P_{j+1} ⊗_{P^+_{j+1}} (f_{j+1}^* M^+_j) ≃ₗ[P_{j+1}] f_{j+1}^* M_j`. -/
@[expose] def frobDivisionToPuncturedEquiv (M : Type*) [AddCommGroup M]
    [Module (GlobalDisc F H R) M] :
    PullbackModule (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
      (PullbackModule (divisionDiscFrob G R s j)
        (PullbackModule (globalToDivisionDisc G v w R j) M))
      ≃ₗ[PuncturedDivisionDisc G v w R (j + 1)]
      PullbackModule (puncturedDiscFrob G R s j)
        (PullbackModule (globalToPuncturedDisc G v w R j) M) :=
  let e1 := PullbackModule.compEquiv (divisionDiscFrob G R s j)
    (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
    (PullbackModule (globalToDivisionDisc G v w R j) M)
  let e2 := PullbackModule.compEquiv (globalToDivisionDisc G v w R j)
    ((algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))).comp
      (divisionDiscFrob G R s j)) M
  let e3 := PullbackModule.congr (frobDivisionToPunctured_ringHom_eq G s R j) M
  let e4 := (PullbackModule.compEquiv (globalToPuncturedDisc G v w R j)
    (puncturedDiscFrob G R s j) M).symm
  (e1.trans e2).trans (e3.trans e4)

@[simp] theorem frobDivisionToPuncturedEquiv_tmul {M : Type*} [AddCommGroup M]
    [Module (GlobalDisc F H R) M] (p : PuncturedDivisionDisc G v w R (j + 1))
    (a : DivisionDisc G v w R (j + 1)) (b : DivisionDisc G v w R j) (m : M) :
    frobDivisionToPuncturedEquiv G s R j M
        (PullbackModule.tmul
          (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))) p
          (PullbackModule.tmul (divisionDiscFrob G R s j) a
            (PullbackModule.tmul (globalToDivisionDisc G v w R j) b m))) =
      PullbackModule.tmul (puncturedDiscFrob G R s j)
        (p * algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)) a *
          algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1))
            (divisionDiscFrob G R s j b))
        (PullbackModule.tmul (globalToPuncturedDisc G v w R j) 1 m) := by
  simp only [frobDivisionToPuncturedEquiv, LinearEquiv.trans_apply,
    PullbackModule.compEquiv_tmul, PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul,
    RingHom.comp_apply]

@[simp] theorem frobDivisionToPuncturedEquiv_symm_tmul {M : Type*} [AddCommGroup M]
    [Module (GlobalDisc F H R) M] (p : PuncturedDivisionDisc G v w R (j + 1))
    (q : PuncturedDivisionDisc G v w R j) (m : M) :
    (frobDivisionToPuncturedEquiv G s R j M).symm
        (PullbackModule.tmul (puncturedDiscFrob G R s j) p
          (PullbackModule.tmul (globalToPuncturedDisc G v w R j) q m)) =
      PullbackModule.tmul
        (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
        (p * puncturedDiscFrob G R s j q)
        (PullbackModule.tmul (divisionDiscFrob G R s j) 1
          (PullbackModule.tmul (globalToDivisionDisc G v w R j) 1 m)) := by
  simp only [frobDivisionToPuncturedEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    PullbackModule.compEquiv_tmul, PullbackModule.congr_symm, PullbackModule.congr_tmul,
    PullbackModule.compEquiv_symm_tmul]
end FrobLatticeEquivs

/-- Paper: Complete Definition IV.2.1.2.1, p. 411; Proposition IV.2.1.2.3, p. 412.
The edge isomorphism `α_{w, j+1} : f_{j+1}^* M_j ≃ₗ[P_{j+1}] M_{j+1}` identifies the two lattices
`f_{j+1}^* M^+_j` and `M^+_{j+1}` when it arises by scalar extension along `P^+_{j+1} → P_{j+1}`
from a `P^+_{j+1}`-linear isomorphism `α^+ : f_{j+1}^* M^+_j ≃ₗ[P^+_{j+1}] M^+_{j+1}`. For a
rank-1 shtuka this means zero order along the `(j + 1)`-th division divisor `d_{v, j+1}`. -/
@[expose] def IdentifiesLattices {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R]
    {r : ℕ} (X : Shtuka G R r) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) : Prop :=
  ∃ e : PullbackModule (divisionDiscFrob G R (canonicalLocalGround g hw) j)
          (PullbackModule (globalToDivisionDisc G v w R j) X.carrier)
          ≃ₗ[DivisionDisc G v w R (j + 1)]
          PullbackModule (globalToDivisionDisc G v w R (j + 1)) X.carrier,
    (divisionToPuncturedEquiv G v w R (j + 1) X.carrier).toLinearMap.comp
        ((PullbackModule.map
          (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
          e.toLinearMap).comp
          (frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) R j X.carrier).symm.toLinearMap) =
      (X.edge v w hw j).toLinearMap

/-- Characterizing equivalence unfolding `IdentifiesLattices`. -/
theorem identifiesLattices_iff {G : IntegralModel c} {R : Type*} [CommRing R] [Algebra (𝓞 F) R]
    {r : ℕ} (X : Shtuka G R r) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    IdentifiesLattices X v w hw j ↔
      ∃ e : PullbackModule (divisionDiscFrob G R (canonicalLocalGround g hw) j)
              (PullbackModule (globalToDivisionDisc G v w R j) X.carrier)
              ≃ₗ[DivisionDisc G v w R (j + 1)]
              PullbackModule (globalToDivisionDisc G v w R (j + 1)) X.carrier,
        (divisionToPuncturedEquiv G v w R (j + 1) X.carrier).toLinearMap.comp
            ((PullbackModule.map
              (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
              e.toLinearMap).comp
              (frobDivisionToPuncturedEquiv G (canonicalLocalGround g hw) R j X.carrier).symm.toLinearMap) =
          (X.edge v w hw j).toLinearMap :=
  Iff.rfl

section LatticeNaturality
variable (G : IntegralModel c) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)
variable {M N : Type*} [AddCommGroup M] [Module (GlobalDisc F H R) M] [AddCommGroup N]
  [Module (GlobalDisc F H R) N]

/-- Naturality of `divisionToPuncturedEquiv` in the global module. -/
private theorem divisionToPuncturedEquiv_natural (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (φ : M →ₗ[GlobalDisc F H R] N) :
    (divisionToPuncturedEquiv G v w R j N).toLinearMap.comp
        (PullbackModule.map
          (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j))
          (PullbackModule.map (globalToDivisionDisc G v w R j) φ)) =
      (PullbackModule.map (globalToPuncturedDisc G v w R j) φ).comp
        (divisionToPuncturedEquiv G v w R j M).toLinearMap := by
  apply PullbackModule.semilinear_ext
  intro x
  induction x using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      divisionToPuncturedEquiv_tmul]
  | add x y hx hy => rw [PullbackModule.tmul_add, map_add, map_add, hx, hy]

/-- Naturality of the inverse of `frobDivisionToPuncturedEquiv` in the global module. -/
private theorem frobDivisionToPuncturedEquiv_symm_natural {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (φ : M →ₗ[GlobalDisc F H R] N) :
    (frobDivisionToPuncturedEquiv G s R j N).symm.toLinearMap.comp
        (PullbackModule.map (puncturedDiscFrob G R s j)
          (PullbackModule.map (globalToPuncturedDisc G v w R j) φ)) =
      (PullbackModule.map
        (algebraMap (DivisionDisc G v w R (j + 1)) (PuncturedDivisionDisc G v w R (j + 1)))
        (PullbackModule.map (divisionDiscFrob G R s j)
          (PullbackModule.map (globalToDivisionDisc G v w R j) φ))).comp
        (frobDivisionToPuncturedEquiv G s R j M).symm.toLinearMap := by
  apply PullbackModule.semilinear_ext
  intro x
  induction x using PullbackModule.inductionOn with
  | tmul a m =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.map_tmul,
      frobDivisionToPuncturedEquiv_symm_tmul]
  | add x y hx hy => rw [PullbackModule.tmul_add, map_add, map_add, hx, hy]

end LatticeNaturality

/-- Paper: Complete Definition IV.2.1.2.1, p. 411. The lattice-identification condition is
invariant under isomorphism of shtukas. -/
theorem IdentifiesLattices.of_equiv {G : IntegralModel c} {R : Type*} [CommRing R]
    [Algebra (𝓞 F) R] {r₁ r₂ : ℕ} {X : Shtuka G R r₁} {Y : Shtuka G R r₂} (e : ShtukaEquiv X Y)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) (hX : IdentifiesLattices X v w hw j) :
    IdentifiesLattices Y v w hw j := by
  obtain ⟨α, hα⟩ := hX
  refine ⟨((PullbackModule.mapEquiv (divisionDiscFrob G R (canonicalLocalGround g hw) j)
    (PullbackModule.mapEquiv (globalToDivisionDisc G v w R j) e.toLinearEquiv.symm)).trans α).trans
    (PullbackModule.mapEquiv (globalToDivisionDisc G v w R (j + 1)) e.toLinearEquiv), ?_⟩
  have hY : (Y.edge v w hw j).toLinearMap =
      (PullbackModule.map (globalToPuncturedDisc G v w R (j + 1))
        e.toLinearEquiv.toLinearMap).comp ((X.edge v w hw j).toLinearMap.comp
          (PullbackModule.map (puncturedDiscFrob G R (canonicalLocalGround g hw) j)
            (PullbackModule.map (globalToPuncturedDisc G v w R j)
              e.toLinearEquiv.symm.toLinearMap))) := by
    rw [shtukaEquiv_symm_comm e v w hw j, ← LinearMap.comp_assoc, ← PullbackModule.map_comp,
      LinearEquiv.comp_symm, PullbackModule.map_id, LinearMap.id_comp]
  rw [hY, ← hα, LinearEquiv.coe_trans, LinearEquiv.coe_trans, PullbackModule.mapEquiv_toLinearMap,
    PullbackModule.mapEquiv_toLinearMap, PullbackModule.mapEquiv_toLinearMap,
    PullbackModule.map_comp, PullbackModule.map_comp]
  simp only [LinearMap.comp_assoc]
  rw [frobDivisionToPuncturedEquiv_symm_natural, ← LinearMap.comp_assoc,
    divisionToPuncturedEquiv_natural, LinearMap.comp_assoc]

end ShtukaDefs

end Masullo.PartIV.Shtukas
