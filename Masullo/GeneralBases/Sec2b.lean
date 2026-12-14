module

public import Masullo.Bridges.Stacks.Envelope
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.DividedPowerDerivation
public import StacksFrontier.AlgebraicGeometry.Crystalline.ModuleDifferentials.FirstOrderExtension
import Masullo.GeneralBases.Sec2b_Imports

/-! # The affine crystalline category and its divided power differentials (GB §2.2) -/

public section
noncomputable section

namespace Masullo

open CategoryTheory Crystalline
open scoped Pointwise TensorProduct Classical

universe u v

/-- Paper: GB §2.2, p. 7. An algebra R over the PD base to which the base powers extend. -/
structure CrisBase (A : DividedPowerRing.{u}) where
  R : Type u
  [commRing : CommRing R]
  [alg : Algebra A R]
  extends_pd : A.dividedPowers.Extends (algebraMap A R)

attribute [instance] CrisBase.commRing CrisBase.alg

/-- Paper: GB Definition 2.2.1, p. 7. An augmented compatible PD algebra over the base,
with distinguished ideal the kernel and a positive multiple of a positive PD level zero. -/
structure Cris {A : DividedPowerRing.{u}} (S : CrisBase A) where
  B : DividedPowerRing.{u}
  [alg : Algebra A B]
  compatible : Crystalline.DividedPowerRing.IsCompatible A B (algebraMap A B)
  augmentation : B →ₐ[A] S.R
  surjective : Function.Surjective augmentation
  ker_eq : RingHom.ker augmentation.toRingHom = B.ideal
  bounded : ∃ m n : ℕ+, ((m : ℕ) : B) • B.dividedPowers.pdFiltration n = ⊥

attribute [instance] Cris.alg

namespace Cris

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

/-- Paper: GB Definition 2.2.1, p. 7. A forward map of augmented PD algebras over A. -/
@[ext] structure Hom (X Y : Cris S) where
  hom : X.B →ₐ[A] Y.B
  pd : DividedPowers.IsDPMorphism X.B.dividedPowers Y.B.dividedPowers hom.toRingHom
  over : Y.augmentation.comp hom = X.augmentation

/-- Paper: GB Definition 2.2.1, p. 7. Composition is composition of the underlying algebra maps. -/
instance instCategory : Category (Cris S) where
  Hom := Hom
  id X := ⟨AlgHom.id A X.B, (DividedPowers.DPMorphism.id X.B.dividedPowers).isDPMorphism, rfl⟩
  comp f g := ⟨g.hom.comp f.hom, g.pd.comp _ f.pd, by rw [← AlgHom.comp_assoc, g.over, f.over]⟩

section

private theorem pdMap_of_ideal_eq_bot {B C : DividedPowerRing.{u}} (g : B →+* C)
    (h : B.ideal = ⊥) : B.dividedPowers.IsDPMorphism C.dividedPowers g := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem compatible_of_extends {R : Type u} [CommRing R] (f : A →+* R)
    (h : A.dividedPowers.Extends f) :
    Crystalline.DividedPowerRing.IsCompatible A (.of R ⊥ (dividedPowersBot R)) f := by
  obtain ⟨δ, hδ⟩ := h
  generalize hI : A.ideal.map f = I at δ hδ
  have hsum : (⊥ : Ideal R) + A.ideal.map f = I := by
    rw [Ideal.add_eq_sup, bot_sup_eq, hI]
  clear hI
  subst I
  exact ⟨δ, hδ, pdMap_of_ideal_eq_bot
    (B := .of R ⊥ (dividedPowersBot R)) (C := .of R _ δ) (RingHom.id R) rfl⟩

private theorem compatibleTarget_augmentation {P : Type u} [CommRing P] [Algebra A P]
    (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (D : CompatibleTarget A (algebraMap A P) (RingHom.ker π.toRingHom))
    (hD : ∀ T : CompatibleTarget A (algebraMap A P) (RingHom.ker π.toRingHom),
      T.object.ideal = ⊥ →
      ∃! g : D.object →+* T.object, g.comp D.map = T.map ∧
        D.object.dividedPowers.IsDPMorphism T.object.dividedPowers g) :
    ∃ g : D.object →+* S.R, g.comp D.map = π.toRingHom ∧
      Function.Surjective g ∧ RingHom.ker g = D.object.ideal := by
  let J := RingHom.ker π.toRingHom
  have hbase : π.toRingHom.comp (algebraMap A P) = algebraMap A S.R :=
    RingHom.ext π.commutes
  let T : CompatibleTarget A (algebraMap A P) J := {
    object := .of S.R ⊥ (dividedPowersBot _)
    map := π.toRingHom
    carries := ((Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl).le
    compat := by
      apply compatible_of_extends
      rw [hbase]
      exact S.extends_pd }
  obtain ⟨g, hg, _⟩ := hD T rfl
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨D.map x, DFunLike.congr_fun hg.1 x⟩
  have hle : D.object.ideal ≤ RingHom.ker g :=
    (Ideal.map_eq_bot_iff_le_ker g).mp (le_bot_iff.mp hg.2.1)
  let q := Ideal.Quotient.mk D.object.ideal
  have hsub : D.object.dividedPowers.IsSubDPIdeal (D.object.ideal ⊓ D.object.ideal) := by
    rw [inf_idem]
    exact ⟨le_rfl, fun _ _ _ hx ↦ D.object.dividedPowers.dpow_mem (by assumption) hx⟩
  let δ := DividedPowers.Quotient.dividedPowers D.object.dividedPowers hsub
  have hq := DividedPowers.Quotient.isDPMorphism D.object.dividedPowers hsub
  let U : CompatibleTarget A (algebraMap A P) J := {
    object := .of (D.object ⧸ D.object.ideal) _ δ
    map := q.comp D.map
    carries := by rw [← Ideal.map_map]; exact Ideal.map_mono D.carries
    compat := D.quotient_compatible A _ J _ le_rfl δ hq }
  have hU : U.object.ideal = ⊥ := Ideal.map_quotient_self _
  let s := Ideal.Quotient.lift J U.map (fun x hx ↦
    Ideal.mem_bot.mp (hU ▸ U.carries (Ideal.mem_map_of_mem _ hx)))
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let r := s.comp e.symm.toRingEquiv.toRingHom
  have hr : r.comp π.toRingHom = U.map := by
    ext x
    exact congrArg s (Ideal.quotientKerAlgEquivOfSurjective_symm_apply hπ x) |>.trans rfl
  obtain ⟨a, _, ha⟩ := hD U hU
  have hcomp : r.comp g = q := (ha _ ⟨by rw [RingHom.comp_assoc, hg.1]; exact hr,
    (pdMap_of_ideal_eq_bot (B := T.object) (C := U.object) r rfl).comp _ hg.2⟩).trans
    (ha _ ⟨rfl, hq⟩).symm
  refine ⟨g, hg.1, hg_surj, le_antisymm (fun x hx ↦ ?_) hle⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← DFunLike.congr_fun hcomp x, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

end

section Presentations

variable {P : Type u} [CommRing P] [Algebra A P]

/-- Paper: GB Definition 2.2.1 (smooth presentations), p. 7. The truncated envelope maps
onto R with its distinguished ideal as kernel, and its augmentation extends π. -/
theorem presentation_augmentation (S : CrisBase A)
    [Algebra.FiniteType A S.R] [Algebra.Smooth A P] (π : P →ₐ[A] S.R)
    (hπ : Function.Surjective π) (m n : ℕ+) :
    let Q := truncatedCompatibleEnvelope A (algebraMap A P) (RingHom.ker π.toRingHom) m n
    letI := (Q.map.comp (algebraMap A P)).toAlgebra
    ∃ q : Q.object →ₐ[A] S.R, q.toRingHom.comp Q.map = π.toRingHom ∧
      Function.Surjective q ∧ RingHom.ker q.toRingHom = Q.object.ideal := by
  let J := RingHom.ker π.toRingHom
  let Q := truncatedCompatibleEnvelope A (algebraMap A P) J m n
  let := (Q.map.comp (algebraMap A P)).toAlgebra
  obtain ⟨g, hg, hsurj, hker⟩ := compatibleTarget_augmentation π hπ Q (fun T hT ↦ by
    apply truncatedCompatibleEnvelope_existsUnique
    have hlevel : T.object.dividedPowers.pdFiltration n = ⊥ :=
      le_bot_iff.mp (hT ▸ T.object.dividedPowers.pdFiltration_le_self n.ne_zero)
    rw [hlevel, Submodule.smul_bot'])
  exact ⟨{ __ := g
           commutes' := fun a ↦ (DFunLike.congr_fun hg (algebraMap A P a)).trans (π.commutes a) },
    hg, hsurj, hker⟩

/-- Paper: GB Definition 2.2.1 (smooth presentations), p. 7. The object with ring the
(m,n)-truncated compatible envelope of the presentation ideal. -/
@[expose] def ofPresentation (S : CrisBase A)
    [Algebra.FiniteType A S.R] [Algebra.Smooth A P] (π : P →ₐ[A] S.R)
    (hπ : Function.Surjective π) (m n : ℕ+) : Cris S :=
  let J := RingHom.ker π.toRingHom
  let Q := truncatedCompatibleEnvelope A (algebraMap A P) J m n
  letI := (Q.map.comp (algebraMap A P)).toAlgebra
  let h := presentation_augmentation S π hπ m n
  { B := Q.object
    compatible := Q.compat
    augmentation := h.choose
    surjective := h.choose_spec.2.1
    ker_eq := h.choose_spec.2.2
    bounded := ⟨m, n, truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A _ J m n⟩ }

section

private theorem pdMap_to_ideal_eq_bot {B C : DividedPowerRing.{u}} (g : B →+* C)
    (h : C.ideal = ⊥) (hg : B.ideal ≤ RingHom.ker g) :
    B.dividedPowers.IsDPMorphism C.dividedPowers g := by
  have hzero (x : B) (hx : x ∈ B.ideal) : g x = 0 := RingHom.mem_ker.mp (hg hx)
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨h ▸ ((Ideal.map_eq_bot_iff_le_ker g).mpr hg).le, fun n hn x hx ↦ ?_⟩
  rw [hzero x hx, C.dividedPowers.dpow_eval_zero hn,
    hzero _ (B.dividedPowers.dpow_mem hn hx)]

end

/-- Paper: GB Remark 2.2.2, p. 7. A smooth presentation lifts across the given thickening. -/
theorem exists_lift (X : Cris S) [Algebra.FiniteType A S.R] [Algebra.Smooth A P]
    (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) :
    ∃ f : P →ₐ[A] X.B, X.augmentation.comp f = π := by
  have _ := hπ
  let e := Ideal.quotientKerAlgEquivOfSurjective X.surjective
  have hnil : Ideal.IsLocallyNilpotent (RingHom.ker X.augmentation.toRingHom) := by
    rw [X.ker_eq]
    obtain ⟨m, n, hb⟩ := X.bounded
    exact fun x hx ↦ ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot
      X.B.dividedPowers m.pos n.pos hb x hx⟩
  obtain ⟨f, hf⟩ := main_theorem07K4 A P X.B _ hnil (e.symm.toAlgHom.comp π)
  exact ⟨f, AlgHom.ext fun x ↦ (Ideal.quotientKerAlgEquivOfSurjective_mk X.surjective
    (f x)).symm.trans ((congrArg e (AlgHom.congr_fun hf x)).trans (e.apply_symm_apply _))⟩

/-- Paper: GB Remark 2.2.2 (crismap), p. 7. Each lift induces a unique morphism from
the (N!,N)-truncation over the lift, where N is the maximum of the given bounds. -/
theorem lift_from_factorial_envelope (X : Cris S) [Algebra.FiniteType A S.R]
    [Algebra.Smooth A P] (π : P →ₐ[A] S.R) (hπ : Function.Surjective π)
    (m n : ℕ+) (hb : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥)
    (f : P →ₐ[A] X.B) (hf : X.augmentation.comp f = π) :
    let N := max m n
    let k : ℕ+ := ⟨(N : ℕ).factorial, Nat.factorial_pos _⟩
    let Q := truncatedCompatibleEnvelope A (algebraMap A P) (RingHom.ker π.toRingHom) k N
    ∃! g : ofPresentation S π hπ k N ⟶ X, g.hom.toRingHom.comp Q.map = f.toRingHom := by
  let N := max m n
  let k : ℕ+ := ⟨(N : ℕ).factorial, Nat.factorial_pos _⟩
  let J := RingHom.ker π.toRingHom
  let Q := truncatedCompatibleEnvelope A (algebraMap A P) J k N
  let Y := ofPresentation S π hπ k N
  let T : CompatibleTarget A (algebraMap A P) J := {
    object := X.B
    map := f.toRingHom
    carries := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      rw [← X.ker_eq]
      exact RingHom.mem_ker.mpr
        ((AlgHom.congr_fun hf x).trans (RingHom.mem_ker.mp hx))
    compat := f.comp_algebraMap ▸ X.compatible }
  have hbound : ((k : ℕ) : X.B) • X.B.dividedPowers.pdFiltration N = ⊥ := by
    have hN : (N : ℕ) = max (m : ℕ) (n : ℕ) := rfl
    simpa only [show (k : ℕ) = (N : ℕ).factorial from rfl, hN] using
      factorial_smul_pdFiltration_eq_bot X.B.dividedPowers m.pos n.pos hb
  obtain ⟨g, hg, huniq⟩ := truncatedCompatibleEnvelope_existsUnique A _ J k N T hbound
  let gAlg : Y.B →ₐ[A] X.B := {
    __ := g
    commutes' := fun a ↦ (DFunLike.congr_fun hg.1 (algebraMap A P a)).trans (f.commutes a) }
  have hY : Y.augmentation.toRingHom.comp Q.map = π.toRingHom :=
    (presentation_augmentation S π hπ k N).choose_spec.1
  let R : CompatibleTarget A (algebraMap A P) J := {
    object := .of S.R ⊥ (dividedPowersBot _)
    map := π.toRingHom
    carries := ((Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl).le
    compat := compatible_of_extends _ (π.comp_algebraMap.symm ▸ S.extends_pd) }
  have hR : ((k : ℕ) : R.object) • R.object.dividedPowers.pdFiltration N = ⊥ := by
    have hlevel : R.object.dividedPowers.pdFiltration N = ⊥ :=
      le_bot_iff.mp (R.object.dividedPowers.pdFiltration_le_self N.ne_zero)
    rw [hlevel, Submodule.smul_bot']
  obtain ⟨r, _, hr⟩ := truncatedCompatibleEnvelope_existsUnique A _ J k N R hR
  have hover : X.augmentation.comp gAlg = Y.augmentation := by
    apply AlgHom.toRingHom_injective
    exact (hr _ ⟨by
      rw [RingHom.comp_assoc, hg.1]
      exact congrArg AlgHom.toRingHom hf,
      (pdMap_to_ideal_eq_bot (C := R.object) X.augmentation.toRingHom rfl
        X.ker_eq.ge).comp _ hg.2⟩).trans
      (hr _ ⟨hY, pdMap_to_ideal_eq_bot (B := Y.B) (C := R.object)
        Y.augmentation.toRingHom rfl Y.ker_eq.ge⟩).symm
  refine ⟨⟨gAlg, hg.2, hover⟩, hg.1, fun g' hg' ↦ ?_⟩
  apply Hom.ext
  exact AlgHom.toRingHom_injective (huniq _ ⟨hg', g'.pd⟩)

end Presentations

/-- Paper: GB §2.2 (structure functor), p. 8. The crystalline structure ring functor
takes an object to its ring and a morphism to the underlying ring homomorphism. -/
@[expose] def structureFunctor : Cris S ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of X.B
  map f := CommRingCat.ofHom f.hom.toRingHom

section Diagonal

open CategoryTheory.Limits

variable (X : Cris S)

local notation "T" => X.B ⊗[A] X.B
local notation "μ" => Algebra.TensorProduct.lmul' (S := X.B) A

-- The tensor algebra is augmented by tensor multiplication followed by B → R.
local notation "E" => compatibleEnvelope A (algebraMap A T)
  (RingHom.ker (AlgHom.toRingHom (X.augmentation.comp μ)))
local notation "ι" => pairFunction (C := X.B →ₐ[A] T)
  Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight

/-- Paper: GB §2.2 (construction of B(1)), p. 8. The smallest sub-PD-ideal containing
the differences between each included divided power and the divided power of its inclusion. -/
@[expose] def diagonalRelations [Algebra.FiniteType A S.R] : (E).object.dividedPowers.SubDPIdeal :=
  DividedPowers.SubDPIdeal.span (E).object.dividedPowers
    {y | ∃ (s : WalkingPair) (x : X.B) (r : ℕ+), x ∈ X.B.ideal ∧
      let i := (E).map.comp (ι s).toRingHom
      y = i (X.B.dividedPowers.dpow r x) - (E).object.dividedPowers.dpow r (i x)}

/-- The quotient by a sub-PD-ideal with its induced divided powers on the image ideal. -/
@[expose] def pdQuotient (D : DividedPowerRing.{u}) (K : D.dividedPowers.SubDPIdeal) :
    DividedPowerRing.{u} :=
  let hK := K.toIsSubDPIdeal
  .of (D ⧸ K.carrier) (D.ideal.map (Ideal.Quotient.mk K.carrier))
    (DividedPowers.Quotient.dividedPowers D.dividedPowers
      ((inf_eq_left.mpr hK.isSubideal).symm ▸ hK))

/-- Paper: GB §2.2 (B(1), J_D), p. 8. The PD ring B(1) is the quotient of the
tensor envelope by both families of relations. Its distinguished ideal is J_D. -/
@[expose] def bOne [Algebra.FiniteType A S.R] : DividedPowerRing.{u} :=
  pdQuotient (E).object X.diagonalRelations

/-- Paper: GB §2.2 (B(1)), p. 8. The canonical map from the tensor square to B(1). -/
@[expose] def tensorToBOne [Algebra.FiniteType A S.R] : T →+* X.bOne :=
  (Ideal.Quotient.mk X.diagonalRelations.carrier).comp (E).map

/-- Paper: GB §2.2 (B(1)), p. 8. The two maps i₁ and i₂ from B into B(1). -/
@[expose] def inclusion [Algebra.FiniteType A S.R] (s : WalkingPair) : X.B →+* X.bOne :=
  X.tensorToBOne.comp (ι s).toRingHom

section

private theorem pdQuotient_mk_pd (D : DividedPowerRing.{u})
    (L : D.dividedPowers.SubDPIdeal) :
    D.dividedPowers.IsDPMorphism (pdQuotient D L).dividedPowers
      (Ideal.Quotient.mk L.carrier) :=
  DividedPowers.Quotient.isDPMorphism D.dividedPowers
    ((inf_eq_left.mpr L.toIsSubDPIdeal.isSubideal).symm ▸ L.toIsSubDPIdeal)

private theorem tensorMultiplication_inclusion (s : WalkingPair) (b : X.B) :
    μ (ι s b) = b := by
  cases s
  · exact AlgHom.congr_fun Algebra.TensorProduct.lmul'_comp_includeLeft b
  · exact AlgHom.congr_fun Algebra.TensorProduct.lmul'_comp_includeRight b

private theorem envelope_inclusion_mem (s : WalkingPair) {b : X.B} (hb : b ∈ X.B.ideal) :
    (E).map (ι s b) ∈ (E).object.ideal := by
  apply (E).carries
  apply Ideal.mem_map_of_mem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    X.tensorMultiplication_inclusion, ← RingHom.mem_ker]
  exact X.ker_eq.ge hb

end

/-- Paper: GB §2.2 (B(1)), p. 8. Both maps to the quotient preserve the given PD structure. -/
theorem inclusion_pd [Algebra.FiniteType A S.R] (s : WalkingPair) :
    DividedPowers.IsDPMorphism X.B.dividedPowers X.bOne.dividedPowers (X.inclusion s) := by
  let q := Ideal.Quotient.mk X.diagonalRelations.carrier
  let i := (E).map.comp (ι s).toRingHom
  have hq := pdQuotient_mk_pd (E).object X.diagonalRelations
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr fun b hb ↦
    hq.ideal_comp (Ideal.mem_map_of_mem q (X.envelope_inclusion_mem s hb)), ?_⟩
  intro n hn b hb
  have hi : i b ∈ (E).object.ideal := X.envelope_inclusion_mem s hb
  have hrel : i (X.B.dividedPowers.dpow n b) - (E).object.dividedPowers.dpow n (i b) ∈
      X.diagonalRelations.carrier := by
    rw [diagonalRelations, DividedPowers.SubDPIdeal.span_carrier_eq_dpow_span _ (by
      rintro _ ⟨t, x, r, hx, rfl⟩
      exact (E).object.ideal.sub_mem
        (X.envelope_inclusion_mem t (X.B.dividedPowers.dpow_mem r.ne_zero hx))
        ((E).object.dividedPowers.dpow_mem r.ne_zero (X.envelope_inclusion_mem t hx)))]
    apply Ideal.subset_span
    refine ⟨1, one_ne_zero, _, ⟨s, b, ⟨n, Nat.pos_of_ne_zero hn⟩, hb, rfl⟩, ?_⟩
    exact ((E).object.dividedPowers.dpow_one ((E).object.ideal.sub_mem
      (X.envelope_inclusion_mem s (X.B.dividedPowers.dpow_mem hn hb))
      ((E).object.dividedPowers.dpow_mem hn hi))).symm
  show X.bOne.dividedPowers.dpow n (q (i b)) = q (i (X.B.dividedPowers.dpow n b))
  exact (hq.dpow_comp (n := n) _ hi).trans (Ideal.Quotient.eq.mpr hrel).symm

section

private theorem diagonalRelations_le_ker [Algebra.FiniteType A S.R] {C : DividedPowerRing.{u}}
    (f : T →+* C) (g : (E).object →+* C)
    (hg : g.comp (E).map = f)
    (hgd : (E).object.dividedPowers.IsDPMorphism C.dividedPowers g)
    (hf : ∀ s : WalkingPair,
      X.B.dividedPowers.IsDPMorphism C.dividedPowers (f.comp (ι s).toRingHom)) :
    X.diagonalRelations.carrier ≤ RingHom.ker g := by
  let L := DividedPowers.SubDPIdeal.mk' (DividedPowers.isSubDPIdeal_ker _ _ hgd)
  have hrel : X.diagonalRelations ≤ L := by
    apply sInf_le
    rintro _ ⟨s, b, n, hb, rfl⟩
    have hi := X.envelope_inclusion_mem s hb
    refine ⟨?_, (E).object.ideal.sub_mem
      (X.envelope_inclusion_mem s (X.B.dividedPowers.dpow_mem n.ne_zero hb))
      ((E).object.dividedPowers.dpow_mem n.ne_zero hi)⟩
    apply RingHom.mem_ker.mpr
    have hcomp (a : X.B) : g ((E).map (ι s a)) = f (ι s a) :=
      DFunLike.congr_fun hg (ι s a)
    rw [map_sub, sub_eq_zero]
    exact (hcomp _).trans (((hf s).map_dpow (n := (n : ℕ)) hb).trans
      ((congrArg (C.dividedPowers.dpow n) (hcomp b).symm).trans
        (hgd.map_dpow hi).symm))
  exact fun _ hx ↦ (hrel hx).1

private theorem bOne_desc [Algebra.FiniteType A S.R]
    (U : CompatibleTarget A (algebraMap A T)
      (RingHom.ker (X.augmentation.comp μ).toRingHom))
    (hf : ∀ s : WalkingPair, X.B.dividedPowers.IsDPMorphism U.object.dividedPowers
      (U.map.comp (ι s).toRingHom)) :
    ∃! p : X.bOne ⟶ U.object, p.toRingHom.comp X.tensorToBOne = U.map := by
  obtain ⟨g, hg, hu⟩ := compatibleEnvelope_isCompatibleEnvelope A (algebraMap A T)
    (RingHom.ker (X.augmentation.comp μ).toRingHom) U
  let q := Ideal.Quotient.mk X.diagonalRelations.carrier
  have hq : (E).object.dividedPowers.IsDPMorphism X.bOne.dividedPowers q :=
    pdQuotient_mk_pd (E).object X.diagonalRelations
  let p : X.bOne →+* U.object := Ideal.Quotient.lift _ g fun x hx ↦
    RingHom.mem_ker.mp (X.diagonalRelations_le_ker U.map g hg.1 hg.2 hf hx)
  have hp : p.comp q = g := Ideal.Quotient.lift_comp_mk ..
  have hpd : X.bOne.dividedPowers.IsDPMorphism U.object.dividedPowers p :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ q p rfl hq (hp.symm ▸ hg.2)
  refine ⟨⟨p, hpd.1, hpd.2⟩, ?_, fun p' hp' ↦ ?_⟩
  · exact (RingHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun f ↦ f.comp (E).map) hp).trans hg.1)
  · have heq : p'.toRingHom = p := Ideal.Quotient.ringHom_ext
      ((hu _ ⟨(RingHom.comp_assoc _ _ _).trans hp', p'.isDPMorphism.comp _ hq⟩).trans hp.symm)
    ext x
    exact DFunLike.congr_fun heq x

end

/-- Paper: GB §2.2 (I(1)), p. 8. Tensor multiplication descends uniquely as a PD map. -/
theorem existsUnique_multiplication [Algebra.FiniteType A S.R] :
    ∃! p : X.bOne ⟶ X.B, p.toRingHom.comp X.tensorToBOne = (μ).toRingHom := by
  let U : CompatibleTarget A (algebraMap A T)
      (RingHom.ker (X.augmentation.comp μ).toRingHom) := {
    object := X.B
    map := (μ).toRingHom
    carries := Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      X.ker_eq.le (RingHom.mem_ker.mpr (RingHom.mem_ker.mp hx))
    compat := (μ).comp_algebraMap ▸ X.compatible }
  apply X.bOne_desc U
  intro s
  have h : U.map.comp (ι s).toRingHom = RingHom.id X.B :=
    RingHom.ext (X.tensorMultiplication_inclusion s)
  rw [h]
  exact (DividedPowers.DPMorphism.id X.B.dividedPowers).isDPMorphism

/-- Paper: GB §2.2 (I(1)), p. 8. The multiplication B(1) → B extending tensor multiplication. -/
def multiplication [Algebra.FiniteType A S.R] : X.bOne ⟶ X.B :=
  X.existsUnique_multiplication.exists.choose

/-- Paper: GB §2.2 (I(1)), p. 8. On pure tensors the PD multiplication has value bb′. -/
theorem multiplication_tensor [Algebra.FiniteType A S.R] (b b' : X.B) :
    X.multiplication (X.tensorToBOne (b ⊗ₜ[A] b')) = b * b' := by
  exact (DFunLike.congr_fun X.existsUnique_multiplication.exists.choose_spec _).trans
    (Algebra.TensorProduct.lmul'_apply_tmul (R := (A : Type u)) b b')

/-- Paper: GB §2.2 (J_D), p. 8. The distinguished ideal is the augmentation ideal over R. -/
theorem bOne_augmentation_ker [Algebra.FiniteType A S.R] :
    RingHom.ker (X.augmentation.toRingHom.comp X.multiplication.toRingHom) = X.bOne.ideal := by
  let π := X.augmentation.comp μ
  have hπ : Function.Surjective π := X.surjective.comp fun b ↦
    ⟨ι .right b, X.tensorMultiplication_inclusion .right b⟩
  obtain ⟨g, hg, _, hker⟩ := compatibleTarget_augmentation π hπ E (fun U _ ↦
    compatibleEnvelope_isCompatibleEnvelope A (algebraMap A T) (RingHom.ker π.toRingHom) U)
  let q := Ideal.Quotient.mk X.diagonalRelations.carrier
  let ε := X.augmentation.toRingHom.comp X.multiplication.toRingHom
  let U : CompatibleTarget A (algebraMap A T) (RingHom.ker π.toRingHom) := {
    object := .of S.R ⊥ (dividedPowersBot _)
    map := π.toRingHom
    carries := ((Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl).le
    compat := compatible_of_extends _ (π.comp_algebraMap.symm ▸ S.extends_pd) }
  have hq : (E).object.dividedPowers.IsDPMorphism X.bOne.dividedPowers q :=
    pdQuotient_mk_pd (E).object X.diagonalRelations
  have hε : X.bOne.dividedPowers.IsDPMorphism U.object.dividedPowers ε :=
    (pdMap_to_ideal_eq_bot (B := X.B) (C := U.object) X.augmentation.toRingHom rfl
      X.ker_eq.ge).comp _ X.multiplication.isDPMorphism
  obtain ⟨a, _, ha⟩ := compatibleEnvelope_isCompatibleEnvelope A (algebraMap A T)
    (RingHom.ker π.toRingHom) U
  have hmult : X.multiplication.toRingHom.comp X.tensorToBOne = (μ).toRingHom :=
    X.existsUnique_multiplication.exists.choose_spec
  have heq : ε.comp q = g := (ha _ ⟨by
    exact (RingHom.comp_assoc _ _ _).trans ((RingHom.comp_assoc _ _ _).trans
      (congrArg (fun f ↦ X.augmentation.toRingHom.comp f) hmult)),
    hε.comp _ hq⟩).trans
    (ha _ ⟨hg, pdMap_to_ideal_eq_bot (B := (E).object) (C := U.object) g rfl hker.ge⟩).symm
  have hcomap := RingHom.comap_ker ε q
  rw [heq, hker] at hcomap
  exact (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _).symm.trans
    (congrArg (Ideal.map q) hcomap)

/-- Paper: GB §2.2 (I(1)), p. 8. The diagonal ideal with the divided powers restricted
from J_D. -/
@[expose] def iOne [Algebra.FiniteType A S.R] : X.bOne.dividedPowers.SubDPIdeal :=
  let p := X.multiplication.toRingHom
  have h : RingHom.ker p ≤ X.bOne.ideal := by
    rw [← X.bOne_augmentation_ker]
    exact fun _ hz ↦ (congrArg X.augmentation (RingHom.mem_ker.mp hz)).trans X.augmentation.map_zero
  DividedPowers.SubDPIdeal.mk' ((inf_eq_left.mpr h) ▸
    DividedPowers.isSubDPIdeal_ker _ _ X.multiplication.isDPMorphism)

/-- Paper: GB §2.2 (I(1)^[2]), p. 8. The second PD filtration ideal for the powers
restricted to the diagonal kernel. -/
@[expose] def dividedSquare [Algebra.FiniteType A S.R] : Ideal X.bOne :=
  (X.iOne.toIsSubDPIdeal.dividedPowers X.bOne.dividedPowers).pdFiltration 2

local notation "K" => X.iOne.carrier
local notation "relations" => Submodule.comap (Submodule.subtype X.iOne.carrier) X.dividedSquare

/-- Paper: GB §2.2 (divided power differentials), p. 8. The conormal quotient
I(1)/I(1)^[2], with the submodule in the numerator obtained by inverse image. -/
@[expose] def Omega [Algebra.FiniteType A S.R] : Type u := K ⧸ relations

instance instOmegaAddCommGroup [Algebra.FiniteType A S.R] : AddCommGroup X.Omega :=
  inferInstanceAs (AddCommGroup (K ⧸ relations))

/-- Paper: GB §2.2 (divided power differentials), p. 8. Scalars from B act through i₂. -/
instance instOmegaModule [Algebra.FiniteType A S.R] : Module X.B X.Omega :=
  Module.compHom (K ⧸ relations) (X.inclusion .right)

local notation "cl" => Submodule.Quotient.mk (p := relations)

section

variable [Algebra.FiniteType A S.R]

private theorem multiplication_inclusion (s : WalkingPair) (b : X.B) :
    X.multiplication (X.inclusion s b) = b :=
  (DFunLike.congr_fun X.existsUnique_multiplication.exists.choose_spec _).trans
    (X.tensorMultiplication_inclusion s b)

private theorem inclusion_algebraMap (s : WalkingPair) (a : A) :
    X.inclusion s (algebraMap A X.B a) = X.tensorToBOne (algebraMap A T a) :=
  congrArg X.tensorToBOne ((ι s).commutes a)

private theorem iOne_mem_iff (z : X.bOne) : z ∈ K ↔ X.multiplication z = 0 :=
  RingHom.mem_ker

private theorem dividedSquare_le_kernel : X.dividedSquare ≤ K :=
  (X.iOne.toIsSubDPIdeal.dividedPowers X.bOne.dividedPowers).pdFiltration_le_self (by decide)

private theorem ker_mul_mem_dividedSquare {y z : X.bOne} (hy : y ∈ K) (hz : z ∈ K) :
    y * z ∈ X.dividedSquare :=
  (X.iOne.toIsSubDPIdeal.dividedPowers X.bOne.dividedPowers).pow_le_pdFiltration 2
    (by rw [pow_two]; exact Ideal.mul_mem_mul hy hz)

private theorem dpow_add_mod_dividedSquare {t a : X.bOne} (ht : t ∈ K)
    (ha : a ∈ X.bOne.ideal) (k : ℕ) :
    let q := Ideal.Quotient.mk X.dividedSquare
    let δ := X.bOne.dividedPowers
    q (δ.dpow (k + 1) (t + a)) = q (δ.dpow (k + 1) a) + q (δ.dpow k a) * q t := by
  let q := Ideal.Quotient.mk X.dividedSquare
  let δ := X.bOne.dividedPowers
  have ht' := X.iOne.toIsSubDPIdeal.isSubideal ht
  have hvanish (j : ℕ) : q (δ.dpow (1 + (j + 1)) t) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← X.iOne.toIsSubDPIdeal.dpow_eq_of_mem δ ht]
    exact (X.iOne.toIsSubDPIdeal.dividedPowers δ).dpow_mem_pdFiltration_of_le
      (by omega) ht
  show q (δ.dpow (k + 1) (t + a)) = q (δ.dpow (k + 1) a) + q (δ.dpow k a) * q t
  rw [δ.dpow_add' ht' ha, map_sum, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [map_mul, δ.dpow_zero ht', one_mul, Nat.sub_zero, Nat.add_sub_cancel,
    δ.dpow_one ht', hvanish, zero_mul, Finset.sum_const_zero, zero_add, add_comm, mul_comm]

private def diagonalRep : X.B →+ K where
  toFun b := ⟨X.inclusion .left b - X.inclusion .right b, (X.iOne_mem_iff _).mpr
    (by
      show X.multiplication.toRingHom _ = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((X.multiplication_inclusion .left b).trans
        (X.multiplication_inclusion .right b).symm))⟩
  map_zero' := Subtype.ext (by simp only [map_zero, sub_self]; rfl)
  map_add' b c := Subtype.ext (by
    show X.inclusion .left (b + c) - X.inclusion .right (b + c) = _
    rw [map_add, map_add]
    show _ = (X.inclusion .left b - X.inclusion .right b) +
      (X.inclusion .left c - X.inclusion .right c)
    abel)

end

/-- Paper: GB Remark 2.2.3, p. 8. There is a PD derivation taking b to the class of
i₁(b) − i₂(b) in the conormal quotient. -/
theorem exists_diagonalDerivation [Algebra.FiniteType A S.R] :
    ∃ d : DividedPowerDerivation A X.B (algebraMap A X.B) X.Omega,
      ∀ b : X.B, ∃ h : X.inclusion .left b - X.inclusion .right b ∈ K,
        d b = cl ⟨_, h⟩ := by
  let d₀ : X.B →+ X.Omega := (Submodule.mkQ relations).toAddMonoidHom.comp X.diagonalRep
  let l := X.inclusion .left
  let r := X.inclusion .right
  let δ := X.B.dividedPowers
  have hmul (b c : X.B) : d₀ (b * c) = b • d₀ c + c • d₀ b := by
    show cl (X.diagonalRep (b * c)) = cl
      (r b • X.diagonalRep c + r c • X.diagonalRep b)
    apply (Submodule.Quotient.eq relations).mpr
    show l (b * c) - r (b * c) -
      (r b * (l c - r c) + r c * (l b - r b)) ∈ X.dividedSquare
    rw [map_mul, map_mul, show l b * l c - r b * r c -
      (r b * (l c - r c) + r c * (l b - r b)) = (l b - r b) * (l c - r c) by ring]
    exact X.ker_mul_mem_dividedSquare (X.diagonalRep b).property (X.diagonalRep c).property
  refine ⟨⟨Derivation.mk' d₀.toIntLinearMap hmul, ?_, ?_⟩, fun b ↦
    ⟨(X.diagonalRep b).property, rfl⟩⟩
  · intro a
    show cl (X.diagonalRep (algebraMap A X.B a)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    show l (algebraMap A X.B a) - r (algebraMap A X.B a) ∈ X.dividedSquare
    rw [X.inclusion_algebraMap, X.inclusion_algebraMap, sub_self]
    exact X.dividedSquare.zero_mem
  · intro n hn x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    show cl (X.diagonalRep (δ.dpow (k + 1) x)) =
      cl (r (δ.dpow k x) • X.diagonalRep x)
    apply (Submodule.Quotient.eq relations).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let q := Ideal.Quotient.mk X.dividedSquare
    show q (l (δ.dpow (k + 1) x) - r (δ.dpow (k + 1) x) -
      r (δ.dpow k x) * (l x - r x)) = 0
    have h : q (X.bOne.dividedPowers.dpow (k + 1)
        ((X.diagonalRep x : X.bOne) + X.inclusion .right x)) =
        q (X.bOne.dividedPowers.dpow (k + 1) (X.inclusion .right x)) +
          q (X.bOne.dividedPowers.dpow k (X.inclusion .right x)) * q (X.diagonalRep x) :=
      X.dpow_add_mod_dividedSquare (X.diagonalRep x).property
      ((X.inclusion_pd .right).ideal_comp (Ideal.mem_map_of_mem r hx)) k
    have heq : (X.diagonalRep x : X.bOne) + X.inclusion .right x =
        X.inclusion .left x := sub_add_cancel _ _
    rw [heq, (X.inclusion_pd .left).dpow_comp _ hx,
      (X.inclusion_pd .right).dpow_comp _ hx, (X.inclusion_pd .right).dpow_comp _ hx] at h
    have h' : q (l (δ.dpow (k + 1) x)) =
        q (r (δ.dpow (k + 1) x)) + q (r (δ.dpow k x)) * q (l x - r x) := h
    rw [map_sub, map_sub, map_mul, h', add_sub_cancel_left, sub_self]

/-- Paper: GB Remark 2.2.3, p. 8. The universal A-linear divided power derivation d. -/
def d [Algebra.FiniteType A S.R] : DividedPowerDerivation A X.B (algebraMap A X.B) X.Omega :=
  X.exists_diagonalDerivation.choose

/-- Paper: GB Remark 2.2.3, p. 8. Evaluation of d is the first inclusion minus the second. -/
theorem d_apply [Algebra.FiniteType A S.R] (b : X.B) :
    ∃ h : X.inclusion .left b - X.inclusion .right b ∈ K, X.d b = cl ⟨_, h⟩ := by
  exact X.exists_diagonalDerivation.choose_spec b

section

private theorem extension_dpow_succ {B : DividedPowerRing.{u}} {L : Type v}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (k : ℕ) (y : TrivSqZeroExt B L) (hy : y ∈ firstOrderExtensionIdeal B L) :
    (firstOrderExtension_dividedPowers B L).choose.dpow (k + 1) y =
      (B.dividedPowers.dpow (k + 1) y.fst, B.dividedPowers.dpow k y.fst • y.snd) := by
  cases k with
  | zero =>
    have hy' : y.fst ∈ B.ideal := hy
    rw [(firstOrderExtension_dividedPowers B L).choose.dpow_one hy,
      B.dividedPowers.dpow_one hy', B.dividedPowers.dpow_zero hy', one_smul]
    exact TrivSqZeroExt.ext rfl rfl
  | succ k =>
    obtain ⟨hfst, hsnd⟩ :=
      (firstOrderExtension_dividedPowers B L).choose_spec.1 (k + 2) y (by omega) hy
    exact TrivSqZeroExt.ext hfst hsnd

private theorem extension_graph_pd_iff {B : DividedPowerRing.{u}} {L : Type v}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (D : B → L) (g : B →+* TrivSqZeroExt B L) (hg : ∀ x, g x = (x, D x)) :
    B.dividedPowers.IsDPMorphism (firstOrderExtension_dividedPowers B L).choose g ↔
      ∀ (k : ℕ) (x : B), x ∈ B.ideal →
        D (B.dividedPowers.dpow (k + 1) x) = B.dividedPowers.dpow k x • D x := by
  rw [DividedPowers.isDPMorphism_iff]
  have hmem (x : B) (hx : x ∈ B.ideal) : g x ∈ firstOrderExtensionIdeal B L := by
    rw [hg]
    exact hx
  refine ⟨fun h k x hx ↦ ?_, fun h ↦
    ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun n hn x hx ↦ ?_⟩⟩
  · have he := h.2 (k + 1) (Nat.succ_ne_zero k) x hx
    rw [extension_dpow_succ k _ (hmem x hx), hg, hg] at he
    exact (congrArg TrivSqZeroExt.snd he).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [extension_dpow_succ k _ (hmem x hx), hg, hg]
    exact TrivSqZeroExt.ext rfl (h k x hx).symm

private theorem extension_compatible {B : DividedPowerRing.{u}} {L : Type u}
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L]
    (f : A →+* B) (hf : Crystalline.DividedPowerRing.IsCompatible A B f) :
    Crystalline.DividedPowerRing.IsCompatible A
      (.of (TrivSqZeroExt B L) _ (firstOrderExtension_dividedPowers B L).choose)
      ((TrivSqZeroExt.inlHom B L).comp f) := by
  obtain ⟨ε, hA, hB⟩ := hf
  let C := DividedPowerRing.of B _ ε
  let R := TrivSqZeroExt B L
  let i := TrivSqZeroExt.inlHom B L
  let p := (TrivSqZeroExt.fstHom B B L).toRingHom
  let J := firstOrderExtensionIdeal B L
  let J' := firstOrderExtensionIdeal C L
  have hsum : J + A.ideal.map (i.comp f) = J' := by
    rw [Ideal.add_eq_sup, ← Ideal.map_map]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact Ideal.comap_mono (show B.ideal ≤ B.ideal + A.ideal.map f by
        rw [Ideal.add_eq_sup]
        exact le_sup_left)
    · exact Ideal.map_le_iff_le_comap.mpr (fun x hx ↦
        show p (i x) ∈ C.ideal from (show A.ideal.map f ≤ C.ideal by
          rw [show C.ideal = B.ideal + A.ideal.map f from rfl, Ideal.add_eq_sup]
          exact le_sup_right) hx)
    · intro y hy
      have hy' : y.fst ∈ B.ideal ⊔ A.ideal.map f := by
        rw [← Ideal.add_eq_sup]
        exact hy
      obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp hy'
      let a : TrivSqZeroExt B L := (x, y.snd)
      have hyx : a ∈ J := hx
      have hdecomp : a + i z = y := by
        refine TrivSqZeroExt.ext ?_ ?_
        · exact he
        · exact add_zero y.snd
      exact hdecomp ▸ Submodule.add_mem_sup hyx (Ideal.mem_map_of_mem i hz)
  let δ := (firstOrderExtension_dividedPowers C L).choose
  let γ := (firstOrderExtension_dividedPowers B L).choose
  have hbase : A.dividedPowers.IsDPMorphism δ (i.comp f) :=
    (firstOrderExtension_dividedPowers C L).choose_spec.2.comp _ hA
  have hJ : J ≤ J' := by rw [← hsum, Ideal.add_eq_sup]; exact le_sup_left
  have hpres : γ.IsDPMorphism δ (RingHom.id R) := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [Ideal.map_id]; exact hJ, fun n hn y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hy' : y.fst ∈ B.ideal := hy
    show δ.dpow (k + 1) y = γ.dpow (k + 1) y
    refine (extension_dpow_succ (B := C) k y (hJ hy)).trans
      (Eq.trans ?_ (extension_dpow_succ (B := B) k y hy).symm)
    refine TrivSqZeroExt.ext ?_ ?_
    · exact hB.dpow_comp (n := k + 1) _ hy'
    · exact congrArg (· • y.snd) (hB.dpow_comp (n := k) _ hy')
  show ∃ η : DividedPowers (J + A.ideal.map (i.comp f)), _ ∧ _
  exact hsum.symm ▸ (show ∃ η : DividedPowers J',
    A.dividedPowers.IsDPMorphism η (i.comp f) ∧ γ.IsDPMorphism η (RingHom.id R) from
    ⟨δ, hbase, hpres⟩)

private def extensionRing (B : DividedPowerRing.{u}) (L : Type u)
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L] :
    DividedPowerRing.{u} :=
  .of (TrivSqZeroExt B L) _ (firstOrderExtension_dividedPowers B L).choose

private theorem extensionProjection_pd (B : DividedPowerRing.{u}) (L : Type u)
    [AddCommGroup L] [Module B L] [Module Bᵐᵒᵖ L] [IsCentralScalar B L] :
    (extensionRing B L).dividedPowers.IsDPMorphism B.dividedPowers
      (TrivSqZeroExt.fstHom B B L).toRingHom := by
  show (firstOrderExtension_dividedPowers B L).choose.IsDPMorphism B.dividedPowers
    (TrivSqZeroExt.fstHom B B L).toRingHom
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (congrArg TrivSqZeroExt.fst (extension_dpow_succ (B := B) k y hy)).symm

private theorem tensorRingHom_ext {R : Type*} [CommRing R] {f g : T →+* R}
    (h : ∀ s : WalkingPair, ∀ b : X.B, f (ι s b) = g (ι s b)) : f = g := by
  apply RingHom.ext
  intro z
  refine TensorProduct.inductionOn z (fun b c ↦ ?_) (fun y z hy hz ↦ ?_)
  ·
    have hbc : ι .left b * ι .right c = b ⊗ₜ[A] c := by
      show (b ⊗ₜ[A] (1 : X.B)) * ((1 : X.B) ⊗ₜ[A] c) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hbc, map_mul, map_mul, h, h]
  · rw [map_add, map_add, hy, hz]

private theorem existsUnique_graph_desc [Algebra.FiniteType A S.R] {L : Type u}
    [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]
    (D : DividedPowerDerivation A X.B (algebraMap A X.B) L) :
    ∃! g : X.bOne ⟶ extensionRing X.B L,
      (∀ x : X.B, g.toRingHom (X.inclusion .left x) = (x, D x)) ∧
      (∀ x : X.B, g.toRingHom (X.inclusion .right x) = (x, 0)) := by
  let C := extensionRing X.B L
  let l := graphRingHom D
  let r := TrivSqZeroExt.inlHom X.B L
  let b := r.comp (algebraMap A X.B)
  let : Algebra A C := b.toAlgebra
  let L₁ : X.B →ₐ[A] C := {
    __ := l
    commutes' := fun a ↦ TrivSqZeroExt.ext rfl (D.map_ringHom a) }
  let R₁ : X.B →ₐ[A] C := { __ := r, commutes' := fun _ ↦ rfl }
  let F := Algebra.TensorProduct.lift L₁ R₁ (fun _ _ ↦ Commute.all _ _)
  have hF (s : WalkingPair) : F.comp (ι s) = pairFunction L₁ R₁ s := by
    cases s
    · exact Algebra.TensorProduct.lift_comp_includeLeft _ _ _
    · exact Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  let p := (TrivSqZeroExt.fstHom X.B X.B L).toRingHom
  have hmul : p.comp F.toRingHom = (μ).toRingHom := X.tensorRingHom_ext (fun s x ↦
    (congrArg p (AlgHom.congr_fun (hF s) x)).trans
      ((show p (pairFunction L₁ R₁ s x) = x by cases s <;> rfl).trans
        (X.tensorMultiplication_inclusion s x).symm))
  let U : CompatibleTarget A (algebraMap A T)
      (RingHom.ker (X.augmentation.comp μ).toRingHom) := {
    object := C
    map := F.toRingHom
    carries := Ideal.map_le_iff_le_comap.mpr fun y hy ↦ by
      have hp : p (F y) = μ y := DFunLike.congr_fun hmul y
      show p (F y) ∈ X.B.ideal
      rw [hp]
      exact X.ker_eq.le (RingHom.mem_ker.mpr (RingHom.mem_ker.mp hy))
    compat := F.comp_algebraMap ▸ extension_compatible (L := L) (algebraMap A X.B) X.compatible }
  obtain ⟨g, hg, hu⟩ := X.bOne_desc U (fun s ↦ by
    have he : F.toRingHom.comp (ι s).toRingHom = (pairFunction L₁ R₁ s).toRingHom :=
      congrArg AlgHom.toRingHom (hF s)
    show X.B.dividedPowers.IsDPMorphism C.dividedPowers (F.toRingHom.comp (ι s).toRingHom)
    rw [he]
    cases s
    · exact (extension_graph_pd_iff D l (fun _ ↦ rfl)).mpr fun k x hx ↦
        D.map_dpow (k + 1) (Nat.succ_pos k) x hx
    · exact (firstOrderExtension_dividedPowers X.B L).choose_spec.2)
  refine ⟨g, ⟨?_, ?_⟩, fun g' hg' ↦ ?_⟩
  · exact fun x ↦ (DFunLike.congr_fun hg (ι .left x)).trans (AlgHom.congr_fun (hF .left) x)
  · exact fun x ↦ (DFunLike.congr_fun hg (ι .right x)).trans (AlgHom.congr_fun (hF .right) x)
  apply hu
  apply X.tensorRingHom_ext
  intro s x
  cases s
  · exact (hg'.1 x).trans (AlgHom.congr_fun (hF .left) x).symm
  · exact (hg'.2 x).trans (AlgHom.congr_fun (hF .right) x).symm

end

/-- Paper: GB Remark 2.2.3, p. 8. For an ordinary A-derivation into L, its graph in
the trivial square-zero extension preserves divided powers exactly when the derivation
satisfies the positive divided power chain rule. Taking D = 0 gives the zero section. -/
theorem graph_pd_iff [Algebra.FiniteType A S.R] {L : Type v}
    [AddCommGroup L] [Module X.B L] [Module A L]
    [IsScalarTower A X.B L] (D : Derivation A X.B L) :
    letI : Module X.Bᵐᵒᵖ L := Module.compHom L (RingEquiv.toOpposite X.B).symm.toRingHom
    letI : IsCentralScalar X.B L := ⟨fun _ _ ↦ rfl⟩
    let δ := (firstOrderExtension_dividedPowers X.B L).choose
    (∃ g : X.B →+* TrivSqZeroExt X.B L, (∀ x, g x = (x, D x)) ∧
      DividedPowers.IsDPMorphism X.B.dividedPowers δ g) ↔
      ∀ (k : ℕ) (x : X.B), x ∈ X.B.ideal →
        D (X.B.dividedPowers.dpow (k + 1) x) = X.B.dividedPowers.dpow k x • D x := by
  let : Module X.Bᵐᵒᵖ L := Module.compHom L (RingEquiv.toOpposite X.B).symm.toRingHom
  let : IsCentralScalar X.B L := ⟨fun _ _ ↦ rfl⟩
  let g : X.B →+* TrivSqZeroExt X.B L := {
    toFun := fun x ↦ (x, D x)
    map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero
    map_zero' := TrivSqZeroExt.ext rfl D.map_zero
    map_add' := fun x y ↦ TrivSqZeroExt.ext rfl (D.map_add x y)
    map_mul' := fun x y ↦ TrivSqZeroExt.ext rfl (D.leibniz x y) }
  exact ⟨fun ⟨f, hf, hpd⟩ ↦ (extension_graph_pd_iff D f hf).mp hpd,
    fun h ↦ ⟨g, fun _ ↦ rfl, (extension_graph_pd_iff D g (fun _ ↦ rfl)).mpr h⟩⟩

/-- Paper: GB Remark 2.2.4, p. 8. The divided square of the diagonal ideal is stable
under the divided powers on J_D, so those powers descend to the quotient. -/
theorem dividedSquare_isSubDPIdeal [Algebra.FiniteType A S.R] :
    X.bOne.dividedPowers.IsSubDPIdeal X.dividedSquare := by
  let hK := X.iOne.toIsSubDPIdeal
  let δ := X.bOne.dividedPowers
  have hs := (hK.dividedPowers δ).isSubDPIdeal_pdFiltration (n := 2) (by decide)
  refine ⟨X.dividedSquare_le_kernel.trans hK.isSubideal, fun n hn _ hz ↦ ?_⟩
  exact hK.dpow_eq_of_mem δ (X.dividedSquare_le_kernel hz) ▸ hs.dpow_mem n hn hz

/-- Paper: GB Remark 2.2.4, p. 8. The first-order ring B(1)/I(1)^[2] with the
quotient divided powers on the image of J_D. -/
@[expose] def principalParts [Algebra.FiniteType A S.R] : DividedPowerRing.{u} :=
  pdQuotient X.bOne (.mk' X.dividedSquare_isSubDPIdeal)

local notation "q₁" => Ideal.Quotient.mk X.dividedSquare

/-- Paper: GB Remark 2.2.4, p. 8. The second section supplies the B-algebra structure
on the ring of first-order principal parts. -/
instance instPrincipalPartsAlgebra [Algebra.FiniteType A S.R] : Algebra X.B X.principalParts :=
  ((q₁).comp (X.inclusion .right)).toAlgebra

section

variable [Algebra.FiniteType A S.R]

private def kernelComponent (z : X.bOne) : K :=
  ⟨z - X.inclusion .right (X.multiplication z), (X.iOne_mem_iff _).mpr (by
    show X.multiplication.toRingHom _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (X.multiplication_inclusion .right _).symm)⟩

private theorem kernelComponent_section (b : X.B) :
    X.kernelComponent (X.inclusion .right b) = 0 := by
  apply Subtype.ext
  show X.inclusion .right b - X.inclusion .right (X.multiplication (X.inclusion .right b)) = 0
  rw [X.multiplication_inclusion, sub_self]

private theorem kernelComponent_kernel (z : K) : X.kernelComponent z = z := by
  apply Subtype.ext
  show (z : X.bOne) - X.inclusion .right (X.multiplication z) = z
  rw [(X.iOne_mem_iff _).mp z.property, map_zero, sub_zero]

private def omegaClass (z : K) : X.Omega := cl z

private theorem kernelClass_mul (y z : X.bOne) :
    X.omegaClass (X.kernelComponent (y * z)) =
      X.multiplication y • X.omegaClass (X.kernelComponent z) +
        X.multiplication z • X.omegaClass (X.kernelComponent y) := by
  let r := X.inclusion .right
  let p := X.multiplication.toRingHom
  show cl (X.kernelComponent (y * z)) =
    cl (r (p y) • X.kernelComponent z + r (p z) • X.kernelComponent y)
  apply (Submodule.Quotient.eq relations).mpr
  show y * z - r (p (y * z)) -
    (r (p y) * (z - r (p z)) + r (p z) * (y - r (p y))) ∈ X.dividedSquare
  rw [map_mul p, map_mul r, show y * z - r (p y) * r (p z) -
    (r (p y) * (z - r (p z)) + r (p z) * (y - r (p y))) =
      (y - r (p y)) * (z - r (p z)) by ring]
  exact X.ker_mul_mem_dividedSquare (X.kernelComponent y).property (X.kernelComponent z).property

private local instance instOmegaOppositeModule : Module X.Bᵐᵒᵖ X.Omega :=
  Module.compHom X.Omega (RingEquiv.toOpposite X.B).symm.toRingHom

private local instance instOmegaCentralScalar : IsCentralScalar X.B X.Omega :=
  ⟨fun _ _ ↦ rfl⟩

private def diagonalCoordinates : X.bOne →+* TrivSqZeroExt X.B X.Omega where
  toFun z := (X.multiplication z, cl (X.kernelComponent z))
  map_zero' := TrivSqZeroExt.ext (map_zero X.multiplication.toRingHom) (by
    show (cl (X.kernelComponent 0) : X.Omega) = 0
    have hz : X.kernelComponent 0 = 0 := Subtype.ext (by
      show (0 : X.bOne) - X.inclusion .right (X.multiplication.toRingHom 0) = 0
      rw [map_zero, map_zero, sub_zero])
    rw [hz, Submodule.Quotient.mk_zero])
  map_one' := TrivSqZeroExt.ext (map_one X.multiplication.toRingHom) (by
    show (cl (X.kernelComponent 1) : X.Omega) = 0
    rw [← (X.inclusion .right).map_one, X.kernelComponent_section, Submodule.Quotient.mk_zero])
  map_add' y z := TrivSqZeroExt.ext (map_add X.multiplication.toRingHom y z) (by
    show cl (X.kernelComponent (y + z)) = cl (X.kernelComponent y + X.kernelComponent z)
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    let p := X.multiplication.toRingHom
    let r := X.inclusion .right
    show y + z - r (p (y + z)) = (y - r (p y)) + (z - r (p z))
    rw [map_add p, map_add r]
    abel)
  map_mul' y z :=
    TrivSqZeroExt.ext (map_mul X.multiplication.toRingHom y z) (X.kernelClass_mul y z)

private theorem principalParts_mk_mem_ideal (z : X.bOne) :
    (q₁ z : X.principalParts) ∈ X.principalParts.ideal ↔ z ∈ X.bOne.ideal := by
  have h : (X.bOne.ideal.map q₁).comap q₁ = X.bOne.ideal := by
    rw [Ideal.comap_map_of_surjective q₁ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr X.dividedSquare_isSubDPIdeal.isSubideal]
  exact SetLike.ext_iff.mp h z

private theorem diagonalCoordinates_ker :
    RingHom.ker X.diagonalCoordinates = X.dividedSquare := by
  ext z
  rw [RingHom.mem_ker]
  constructor
  · intro h
    have hp : X.multiplication z = 0 := congrArg TrivSqZeroExt.fst h
    have hd : (cl (X.kernelComponent z) : X.Omega) = 0 := congrArg TrivSqZeroExt.snd h
    have hm : z ∈ K := (X.iOne_mem_iff _).mpr hp
    rw [X.kernelComponent_kernel ⟨z, hm⟩] at hd
    exact (Submodule.Quotient.mk_eq_zero relations).mp hd
  · intro hz
    have hm := X.dividedSquare_le_kernel hz
    refine TrivSqZeroExt.ext (x := X.diagonalCoordinates z) (y := 0)
      ((X.iOne_mem_iff _).mp hm) ?_
    show (cl (X.kernelComponent z) : X.Omega) = 0
    rw [X.kernelComponent_kernel ⟨z, hm⟩]
    exact (Submodule.Quotient.mk_eq_zero relations).mpr hz

end

/-- Paper: GB Remark 2.2.4, p. 8. The second section identifies the first-order ring,
as a B-module, with B × Ω. Multiplication is the trivial square-zero extension law.
The first coordinate is induced by multiplication, the augmentation ideal is I ⊕ Ω,
and the kernel coordinate is the given quotient class. -/
theorem exists_principalParts_coordinates [Algebra.FiniteType A S.R] :
    ∃ e : X.principalParts ≃ₗ[X.B] X.B × X.Omega,
      (∀ z : X.bOne, (e (q₁ z)).1 = X.multiplication z) ∧
      (∀ b : X.B, e (q₁ (X.inclusion .right b)) = (b, 0)) ∧
      (∀ z : K, e (q₁ z) = (0, cl z)) ∧
      (∀ y : X.principalParts, y ∈ X.principalParts.ideal ↔ (e y).1 ∈ X.B.ideal) ∧
      (∀ y z : X.principalParts, e (y * z) =
        ((e y).1 * (e z).1, (e y).1 • (e z).2 + (e z).1 • (e y).2)) := by
  let : Module X.Bᵐᵒᵖ X.Omega := Module.compHom X.Omega (RingEquiv.toOpposite X.B).symm.toRingHom
  let : IsCentralScalar X.B X.Omega := ⟨fun _ _ ↦ rfl⟩
  let q : X.bOne →+* X.principalParts := q₁
  let g : X.principalParts →+* TrivSqZeroExt X.B X.Omega :=
    Ideal.Quotient.lift X.dividedSquare X.diagonalCoordinates
      (fun z hz ↦ RingHom.mem_ker.mp (X.diagonalCoordinates_ker.ge hz))
  have hright (b : X.B) : g (q (X.inclusion .right b)) = (b, 0) :=
    TrivSqZeroExt.ext (X.multiplication_inclusion .right b) (by
      show (cl (X.kernelComponent (X.inclusion .right b)) : X.Omega) = 0
      rw [X.kernelComponent_section, Submodule.Quotient.mk_zero])
  have hleft (z : K) : g (q z) = (0, cl z) :=
    TrivSqZeroExt.ext ((X.iOne_mem_iff _).mp z.property)
      (congrArg Submodule.Quotient.mk (X.kernelComponent_kernel z))
  let coords (y : TrivSqZeroExt X.B X.Omega) : X.B × X.Omega := (y.fst, y.snd)
  let f : X.principalParts →ₗ[X.B] X.B × X.Omega := {
    toFun := fun y ↦ coords (g y)
    map_add' := fun y z ↦ congrArg coords (map_add g y z)
    map_smul' := fun b y ↦ by
      rw [Algebra.smul_def, map_mul]
      have h : g (algebraMap X.B X.principalParts b) = (b, 0) := hright b
      rw [h]
      refine Prod.ext rfl ?_
      show b • (g y).snd + (g y).fst • (0 : X.Omega) = b • (g y).snd
      rw [smul_zero, add_zero] }
  have hi : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal
    _ (fun _ hz ↦ RingHom.mem_ker.mp (X.diagonalCoordinates_ker.ge hz))
    X.diagonalCoordinates_ker.le
  have hs : Function.Surjective f := by
    rintro ⟨b, l⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective relations l
    refine ⟨q (X.inclusion .right b) + q z, ?_⟩
    show coords (g (_ + _)) = _
    rw [map_add, hright, hleft]
    exact Prod.ext (add_zero b) (zero_add _)
  let e := LinearEquiv.ofBijective f ⟨hi, hs⟩
  refine ⟨e, fun _ ↦ rfl, hright, hleft, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (X.principalParts_mk_mem_ideal z).trans
      ((SetLike.ext_iff.mp X.bOne_augmentation_ker z).symm.trans
        (SetLike.ext_iff.mp X.ker_eq (X.multiplication z)))
  · intro y z
    show coords (g (y * z)) = _
    rw [map_mul]
    rfl

/-- Paper: GB Remark 2.2.4 (B(1)pd), p. 8. The positive divided powers on I ⊕ Ω
have components δₐ(x) and δₐ₋₁(x)z. The index k+1 includes the first divided power. -/
theorem principalParts_dpow [Algebra.FiniteType A S.R]
    (x : X.B) (hx : x ∈ X.B.ideal) (z : X.Omega) (k : ℕ) :
    let e := X.exists_principalParts_coordinates.choose
    e (X.principalParts.dividedPowers.dpow (k + 1) (e.symm (x, z))) =
      (X.B.dividedPowers.dpow (k + 1) x, X.B.dividedPowers.dpow k x • z) := by
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨_, hright, hkernel, _, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  let q : X.bOne →+* X.principalParts := q₁
  let a := X.inclusion .right x
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective relations z
  have ha : a ∈ X.bOne.ideal :=
    (X.inclusion_pd .right).ideal_comp (Ideal.mem_map_of_mem _ hx)
  have ht : (t : X.bOne) ∈ X.bOne.ideal := X.iOne.toIsSubDPIdeal.isSubideal t.property
  have hqt : e (q t) = (0, X.omegaClass t) := hkernel t
  have hqa : e (q a) = (x, 0) := hright x
  have hy : e.symm (x, X.omegaClass t) = q ((t : X.bOne) + a) := by
    apply e.injective
    rw [e.apply_symm_apply, map_add q, e.map_add, hqt, hqa]
    exact Prod.ext (zero_add x).symm (add_zero (X.omegaClass t)).symm
  have hq : X.bOne.dividedPowers.IsDPMorphism X.principalParts.dividedPowers q :=
    pdQuotient_mk_pd X.bOne (.mk' X.dividedSquare_isSubDPIdeal)
  have hsum : q (X.bOne.dividedPowers.dpow (k + 1) ((t : X.bOne) + a)) =
      q (X.bOne.dividedPowers.dpow (k + 1) a) + q (X.bOne.dividedPowers.dpow k a) * q t :=
    X.dpow_add_mod_dividedSquare t.property ha k
  show e (X.principalParts.dividedPowers.dpow (k + 1) (e.symm (x, X.omegaClass t))) =
    (X.B.dividedPowers.dpow (k + 1) x, X.B.dividedPowers.dpow k x • X.omegaClass t)
  have hmul' (y z : X.principalParts) : e (y * z) =
      ((e y).1 * (e z).1, (e y).1 • (e z).2 + (e z).1 • (e y).2) := hmul y z
  rw [hy, hq.dpow_comp _ (X.bOne.ideal.add_mem ht ha), hsum, e.map_add, hmul']
  have hpow (j : ℕ) :
      e (q (X.bOne.dividedPowers.dpow j a)) = (X.B.dividedPowers.dpow j x, 0) :=
    (congrArg (fun y ↦ e (q y)) ((X.inclusion_pd .right).dpow_comp x hx)).trans (hright _)
  rw [hpow, hpow, hqt]
  exact Prod.ext (by simp only [Prod.fst_add, mul_zero, add_zero])
    (by
      show 0 + (X.B.dividedPowers.dpow k x • X.omegaClass t + (0 : X.B) •
        (0 : X.Omega)) = X.B.dividedPowers.dpow k x • X.omegaClass t
      rw [zero_smul, add_zero, zero_add])

section

private def moduleFiltration {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (F : ℕ → Ideal B) : ℕ → Submodule B M
  | 0 => ⊥
  | k + 1 => F k • ⊤

private theorem moduleFiltration_smul {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {F : ℕ → Ideal B} (hF : ∀ j k, F j * F k ≤ F (j + k))
    {j k : ℕ} {b : B} {z : M} (hb : b ∈ F j) (hz : z ∈ moduleFiltration F k) :
    b • z ∈ moduleFiltration F (j + k) := by
  cases k with
  | zero =>
    have hz0 : z = 0 := by
      simpa only [Submodule.mem_bot] using (show z ∈ (⊥ : Submodule B M) from hz)
    rw [hz0, smul_zero]
    exact Submodule.zero_mem _
  | succ k =>
    show b • z ∈ F (j + k) • (⊤ : Submodule B M)
    apply Submodule.smul_mono_left (hF j k)
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hb hz

private theorem principalParts_word [Algebra.FiniteType A S.R]
    (l : List (ℕ × X.principalParts))
    (hl : ∀ p ∈ l, p.2 ∈ X.principalParts.ideal) :
    let e := X.exists_principalParts_coordinates.choose
    let F := X.B.dividedPowers.pdFiltration
    let w := (l.map Prod.fst).sum
    let y := (l.map fun p ↦ X.principalParts.dividedPowers.dpow p.1 p.2).prod
    (e y).1 ∈ F w ∧ (e y).2 ∈ moduleFiltration F w := by
  let e := X.exists_principalParts_coordinates.choose
  let δ := X.principalParts.dividedPowers
  let F := X.B.dividedPowers.pdFiltration
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  have hone : e 1 = (1, 0) := by
    have h : (q₁ ((X.inclusion .right) 1) : X.principalParts) = 1 :=
      ((q₁).comp (X.inclusion .right)).map_one
    exact (congrArg e h).symm.trans (hsection 1)
  have htop : (1 : X.B) ∈ F 0 := by
    show (1 : X.B) ∈ X.B.dividedPowers.pdFiltration 0
    rw [X.B.dividedPowers.pdFiltration_zero]
    exact Submodule.mem_top
  have hpow (n : ℕ) (y : X.principalParts) (hy : y ∈ X.principalParts.ideal) :
      (e (δ.dpow n y)).1 ∈ F n ∧ (e (δ.dpow n y)).2 ∈ moduleFiltration F n := by
    cases n with
    | zero =>
      rw [δ.dpow_zero hy, hone]
      exact ⟨htop, Submodule.zero_mem _⟩
    | succ k =>
      have he : e.symm ((e y).1, (e y).2) = y := e.symm_apply_apply y
      have h : e (δ.dpow (k + 1) (e.symm ((e y).1, (e y).2))) =
          (X.B.dividedPowers.dpow (k + 1) (e y).1,
            X.B.dividedPowers.dpow k (e y).1 • (e y).2) :=
        X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
      rw [he] at h
      rw [h]
      exact ⟨X.B.dividedPowers.dpow_mem_pdFiltration ((hideal y).mp hy),
        Submodule.smul_mem_smul
          (X.B.dividedPowers.dpow_mem_pdFiltration ((hideal y).mp hy)) Submodule.mem_top⟩
  induction l with
  | nil =>
    show (e 1).1 ∈ F 0 ∧ (e 1).2 ∈ moduleFiltration F 0
    rw [hone]
    exact ⟨htop, Submodule.zero_mem _⟩
  | cons p l ih =>
    obtain ⟨hp₁, hp₂⟩ := hpow p.1 p.2 (hl p List.mem_cons_self)
    obtain ⟨ht₁, ht₂⟩ := ih fun _ hx ↦ hl _ (List.mem_cons_of_mem _ hx)
    let w := (l.map Prod.fst).sum
    let z := (l.map fun p ↦ δ.dpow p.1 p.2).prod
    show (e (δ.dpow p.1 p.2 * z)).1 ∈ F (p.1 + w) ∧
      (e (δ.dpow p.1 p.2 * z)).2 ∈ moduleFiltration F (p.1 + w)
    have h := hmul (δ.dpow p.1 p.2) z
    refine ⟨(congrArg Prod.fst h).symm ▸
      X.B.dividedPowers.pdFiltration_mul_le p.1 w (Ideal.mul_mem_mul hp₁ ht₁), ?_⟩
    have hF := X.B.dividedPowers.pdFiltration_mul_le
    exact (congrArg Prod.snd h).symm ▸
      (moduleFiltration F (p.1 + w)).add_mem
        (moduleFiltration_smul hF hp₁ ht₂)
        (Nat.add_comm w p.1 ▸ moduleFiltration_smul hF ht₁ hp₂)

end

/-- Paper: GB Remark 2.2.4 (B(1)pd), p. 8. The bound on the full PD filtration
passes from level n on I to level n+1 on the first-order thickening. -/
theorem principalParts_bound [Algebra.FiniteType A S.R] (m n : ℕ+)
    (hb : ((m : ℕ) : X.B) • X.B.dividedPowers.pdFiltration n = ⊥) :
    ((m : ℕ) : X.principalParts) • X.principalParts.dividedPowers.pdFiltration ((n : ℕ) + 1) =
      ⊥ := by
  let c : X.B := (m : ℕ)
  let F := X.B.dividedPowers.pdFiltration
  let e := X.exists_principalParts_coordinates.choose
  have hkill (b : X.B) (h : b ∈ F n) : c * b = 0 :=
    Ideal.mem_bot.mp (hb ▸ Submodule.smul_mem_pointwise_smul b c (F n) h)
  have hkill' (z : X.Omega) (h : z ∈ F n • (⊤ : Submodule X.B X.Omega)) : c • z = 0 := by
    refine Submodule.smul_induction_on h (fun b hb v _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [← mul_smul, hkill b hb, zero_smul]
    · rw [smul_add, hu, hv, add_zero]
  let f := DistribSMul.toLinearMap X.principalParts X.principalParts ((m : ℕ) : X.principalParts)
  have hle : X.principalParts.dividedPowers.pdFiltration ((n : ℕ) + 1) ≤
      (LinearMap.ker f : Ideal X.principalParts) := by
    apply X.principalParts.dividedPowers.pdFiltration_le_iff.mpr
    intro l hl hw
    let p := (l.map fun q ↦ X.principalParts.dividedPowers.dpow q.1 q.2).prod
    have ⟨hfst, hsnd⟩ := X.principalParts_word l hl
    have h₁ : (e p).1 ∈ F n :=
      X.B.dividedPowers.pdFiltration_antitone (by omega) hfst
    have h₂ : (e p).2 ∈ F n • (⊤ : Submodule X.B X.Omega) := by
      let w := (l.map Prod.fst).sum
      have h : (e p).2 ∈ moduleFiltration F w := hsnd
      cases hw' : w with
      | zero => exact (by omega : False).elim
      | succ k =>
        rw [hw'] at h
        exact Submodule.smul_mono_left (X.B.dividedPowers.pdFiltration_antitone
          (show (n : ℕ) ≤ k by omega)) h
    apply LinearMap.mem_ker.mpr
    apply e.injective
    show e (((m : ℕ) : X.principalParts) • p) = e 0
    rw [Nat.cast_smul_eq_nsmul X.principalParts, ← Nat.cast_smul_eq_nsmul X.B,
      e.map_smul, e.map_zero]
    exact Prod.ext (hkill _ h₁) (hkill' _ h₂)
  apply le_bot_iff.mp
  rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
  exact hle

section

variable [Algebra.FiniteType A S.R]

private def principalPartsProjection : X.principalParts →+* X.B :=
  Ideal.Quotient.lift X.dividedSquare X.multiplication.toRingHom
    (fun _ hz ↦ (X.iOne_mem_iff _).mp (X.dividedSquare_le_kernel hz))

private theorem principalPartsProjection_mk (z : X.bOne) :
    X.principalPartsProjection (q₁ z) = X.multiplication z := rfl

private theorem principalParts_mk_pd :
    X.bOne.dividedPowers.IsDPMorphism X.principalParts.dividedPowers q₁ :=
  pdQuotient_mk_pd X.bOne (.mk' X.dividedSquare_isSubDPIdeal)

private theorem principalPartsProjection_pd :
    X.principalParts.dividedPowers.IsDPMorphism X.B.dividedPowers X.principalPartsProjection :=
  DividedPowers.IsDPMorphism.of_comp _ _ _ q₁ X.principalPartsProjection rfl
    X.principalParts_mk_pd X.multiplication.isDPMorphism

private theorem principalParts_compatible :
    Crystalline.DividedPowerRing.IsCompatible A X.principalParts
      ((algebraMap X.B X.principalParts).comp (algebraMap A X.B)) := by
  let q : X.bOne →+* X.principalParts := q₁
  let V : CompatibleTarget A (algebraMap A T)
      (RingHom.ker (X.augmentation.comp μ).toRingHom) := {
    object := X.bOne
    map := X.tensorToBOne
    carries := by
      show (RingHom.ker (X.augmentation.comp μ).toRingHom).map
        ((Ideal.Quotient.mk X.diagonalRelations.carrier).comp (E).map) ≤ _
      rw [← Ideal.map_map]
      exact Ideal.map_mono (E).carries
    compat := (E).quotient_compatible A (algebraMap A T) _ _
      X.diagonalRelations.toIsSubDPIdeal.isSubideal X.bOne.dividedPowers
      (pdQuotient_mk_pd (E).object X.diagonalRelations) }
  have h := V.quotient_compatible A (algebraMap A T) _ X.dividedSquare
    X.dividedSquare_isSubDPIdeal.isSubideal X.principalParts.dividedPowers X.principalParts_mk_pd
  have hbase : (q.comp V.map).comp (algebraMap A T) =
      (algebraMap X.B X.principalParts).comp (algebraMap A X.B) :=
    RingHom.ext fun a ↦ congrArg q (X.inclusion_algebraMap .right a).symm
  exact hbase ▸ h

end

/-- Paper: GB Remark 2.2.4, p. 8. The first-order ring is compatible with the base.
Its augmentation is induced by multiplication followed by B → R, and its kernel
is precisely the ideal carrying the quotient powers. -/
theorem principalParts_augmentation [Algebra.FiniteType A S.R] :
    letI := ((algebraMap X.B X.principalParts).comp (algebraMap A X.B)).toAlgebra
    ∃ ε : X.principalParts →ₐ[A] S.R,
      ε.toRingHom.comp q₁ = X.augmentation.toRingHom.comp X.multiplication.toRingHom ∧
      Function.Surjective ε ∧ RingHom.ker ε.toRingHom = X.principalParts.ideal ∧
      Crystalline.DividedPowerRing.IsCompatible A X.principalParts
        (algebraMap A X.principalParts) := by
  let q : X.bOne →+* X.principalParts := q₁
  let := ((algebraMap X.B X.principalParts).comp (algebraMap A X.B)).toAlgebra
  let ε : X.principalParts →ₐ[A] S.R := {
    __ := X.augmentation.toRingHom.comp X.principalPartsProjection
    commutes' := fun a ↦ (congrArg X.augmentation
      (X.multiplication_inclusion .right (algebraMap A X.B a))).trans (X.augmentation.commutes a) }
  have hε : ε.toRingHom.comp q = X.augmentation.toRingHom.comp X.multiplication.toRingHom :=
    rfl
  refine ⟨ε, hε, X.surjective.comp (fun b ↦
    ⟨q (X.inclusion .right b), X.multiplication_inclusion .right b⟩), ?_,
    X.principalParts_compatible⟩
  have hcomap := RingHom.comap_ker ε.toRingHom q
  rw [hε, X.bOne_augmentation_ker] at hcomap
  exact (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _).symm.trans
    (congrArg (Ideal.map q) hcomap)

/-- Paper: GB Remark 2.2.4, p. 8. First-order principal parts as an object of Cris(R/A). -/
@[expose] def firstOrder [Algebra.FiniteType A S.R] : Cris S :=
  letI := ((algebraMap X.B X.principalParts).comp (algebraMap A X.B)).toAlgebra
  let h := X.principalParts_augmentation
  { B := X.principalParts
    compatible := h.choose_spec.2.2.2
    augmentation := h.choose
    surjective := h.choose_spec.2.1
    ker_eq := h.choose_spec.2.2.1
    bounded := X.bounded.elim fun m hm ↦ hm.elim fun n hn ↦
      ⟨m, n + 1, X.principalParts_bound m n hn⟩ }

/-- Paper: GB Remark 2.2.4, p. 8. Both tensor inclusions are sections of the map
induced by multiplication, as morphisms in the crystalline category. -/
theorem firstOrder_sections [Algebra.FiniteType A S.R] :
    ∃ p : X.firstOrder ⟶ X, p.hom.toRingHom.comp q₁ = X.multiplication.toRingHom ∧
      ∀ s : WalkingPair, ∃ i : X ⟶ X.firstOrder,
        i.hom.toRingHom = (q₁).comp (X.inclusion s) ∧ i ≫ p = 𝟙 X := by
  let Y := X.firstOrder
  let q : X.bOne →+* Y.B := q₁
  let p : Y.B →ₐ[A] X.B := {
    __ := X.principalPartsProjection
    commutes' := fun a ↦ (X.principalPartsProjection_mk _).trans
      (X.multiplication_inclusion .right (algebraMap A X.B a)) }
  have hε : Y.augmentation.toRingHom.comp q =
      X.augmentation.toRingHom.comp X.multiplication.toRingHom :=
    X.principalParts_augmentation.choose_spec.1
  have hp : X.augmentation.comp p = Y.augmentation :=
    AlgHom.toRingHom_injective (Ideal.Quotient.ringHom_ext hε.symm)
  refine ⟨⟨p, X.principalPartsProjection_pd, hp⟩, rfl, fun s ↦ ?_⟩
  let i : X.B →ₐ[A] Y.B := {
    __ := q.comp (X.inclusion s)
    commutes' := fun a ↦ congrArg q ((X.inclusion_algebraMap s a).trans
      (X.inclusion_algebraMap .right a).symm) }
  have hi : Y.augmentation.comp i = X.augmentation := by
    apply AlgHom.ext
    intro b
    exact (DFunLike.congr_fun hε (X.inclusion s b)).trans
      (congrArg X.augmentation (X.multiplication_inclusion s b))
  refine ⟨⟨i, X.principalParts_mk_pd.comp _ (X.inclusion_pd s), hi⟩, rfl, ?_⟩
  apply Hom.ext
  exact AlgHom.ext (X.multiplication_inclusion s)

/-- Paper: GB (2.2.1), p. 8. The conormal inclusion and multiplication form a short
exact sequence of B-modules split by the second section. The maps are specified on
quotient representatives. -/
theorem principalParts_splitExact [Algebra.FiniteType A S.R] :
    ∃ (j : X.Omega →ₗ[X.B] X.principalParts) (p : X.principalParts →ₗ[X.B] X.B)
      (s : X.B →ₗ[X.B] X.principalParts),
      (∀ z : K, j (cl z) = q₁ z) ∧
      (∀ z : X.bOne, p (q₁ z) = X.multiplication z) ∧
      (∀ b : X.B, s b = q₁ (X.inclusion .right b)) ∧
      Function.Injective j ∧ Function.Exact j p ∧ Function.Surjective p ∧
      p.comp s = LinearMap.id := by
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨hfst, hsection, hkernel, _, _⟩ := X.exists_principalParts_coordinates.choose_spec
  let j := e.symm.toLinearMap.comp (LinearMap.inr X.B X.B X.Omega)
  let p := (LinearMap.fst X.B X.B X.Omega).comp e.toLinearMap
  let s := e.symm.toLinearMap.comp (LinearMap.inl X.B X.B X.Omega)
  have hj (z : X.Omega) : j z = e.symm (0, z) := rfl
  have hp (y : X.principalParts) : p y = (e y).1 := rfl
  have hs (b : X.B) : s b = e.symm (b, 0) := rfl
  have hsplit (b : X.B) : p (s b) = b := by
    rw [hp, hs, e.apply_symm_apply]
  refine ⟨j, p, s, fun z ↦ ?_, hfst, fun b ↦ ?_,
    e.symm.injective.comp LinearMap.inr_injective, ?_,
    fun b ↦ ⟨s b, hsplit b⟩, LinearMap.ext hsplit⟩
  · exact e.injective ((e.apply_symm_apply (0, X.omegaClass z)).trans (hkernel z).symm)
  · exact e.injective ((e.apply_symm_apply (b, 0)).trans (hsection b).symm)
  · intro y
    constructor
    · intro hy
      refine ⟨(e y).2, e.injective ?_⟩
      rw [hj, e.apply_symm_apply]
      exact Prod.ext hy.symm rfl
    · rintro ⟨z, rfl⟩
      rw [hp, hj, e.apply_symm_apply]

section

variable [Algebra.FiniteType A S.R] {L : Type u}
    [AddCommGroup L] [Module X.B L] [Module X.Bᵐᵒᵖ L] [IsCentralScalar X.B L]

private theorem graph_desc_kills_dividedSquare (g : X.bOne ⟶ extensionRing X.B L)
    (hg : ∀ y : X.bOne, (g.toRingHom y).fst = X.multiplication y) :
    X.dividedSquare ≤ RingHom.ker g.toRingHom := by
  let hK := X.iOne.toIsSubDPIdeal
  let δ := hK.dividedPowers X.bOne.dividedPowers
  let p : X.bOne →+* TrivSqZeroExt X.B L := g.toRingHom
  have hzero (x : X.bOne) (hx : x ∈ K) : (p x).fst = 0 :=
    (hg x).trans ((X.iOne_mem_iff _).mp hx)
  have hhigh (j : ℕ) (x : X.bOne) (hx : x ∈ K) : p (δ.dpow (j + 2) x) = 0 := by
    have hx' := hK.isSubideal hx
    have hmap : p (X.bOne.dividedPowers.dpow (j + 2) x) =
        (firstOrderExtension_dividedPowers X.B L).choose.dpow (j + 2) (p x) :=
      g.isDPMorphism.map_dpow hx'
    have hmem : p x ∈ firstOrderExtensionIdeal X.B L :=
      g.ideal_comp (Ideal.mem_map_of_mem g.toRingHom hx')
    rw [hK.dpow_eq_of_mem _ hx, hmap, extension_dpow_succ (B := X.B) (j + 1) _ hmem]
    refine TrivSqZeroExt.ext ?_ ?_
    · show X.B.dividedPowers.dpow (j + 2) (p x).fst = 0
      rw [hzero x hx, X.B.dividedPowers.dpow_eval_zero (by omega)]
    · show X.B.dividedPowers.dpow (j + 1) (p x).fst • (p x).snd = 0
      rw [hzero x hx, X.B.dividedPowers.dpow_eval_zero (by omega), zero_smul]
  apply δ.pdFiltration_le_iff.mpr
  intro l
  induction l with
  | nil =>
    intro _ hn
    simp only [List.map_nil, List.sum_nil] at hn
    omega
  | cons a l ih =>
    intro hl hw
    have hx := hl a List.mem_cons_self
    have ht : ∀ q ∈ l, q.2 ∈ K := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    let z := (l.map fun q ↦ δ.dpow q.1 q.2).prod
    show p (δ.dpow a.1 a.2 * z) = 0
    have hweight : 2 ≤ a.1 + (l.map Prod.fst).sum := hw
    rw [map_mul]
    rcases a with ⟨k, x⟩
    cases k with
    | zero =>
      rw [δ.dpow_zero hx, map_one, one_mul]
      exact ih ht (by simpa only [zero_add] using hweight)
    | succ k =>
      cases k with
      | zero =>
        have hz : z ∈ K := δ.pdFiltration_le_self one_ne_zero
          (δ.list_prod_dpow_mem_pdFiltration l ht (show 1 ≤ (l.map Prod.fst).sum by
            simpa only [Nat.add_comm 1, Nat.succ_le_succ_iff] using hweight))
        rw [δ.dpow_one hx]
        exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul, hzero x hx, zero_mul]; rfl)
          (by rw [TrivSqZeroExt.snd_mul, hzero x hx, hzero z hz, op_smul_eq_smul,
            zero_smul, zero_smul, add_zero]; rfl)
      | succ j => rw [hhigh j x hx, zero_mul]

private theorem coordinates_inclusion_left (b : X.B) :
    X.exists_principalParts_coordinates.choose (q₁ (X.inclusion .left b)) = (b, X.d b) := by
  let q : X.bOne →+* X.principalParts := q₁
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨_, hr, hk, _, _⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨hb, hdb⟩ := X.d_apply b
  let z : K := ⟨_, hb⟩
  have hz : (z : X.bOne) + X.inclusion .right b = X.inclusion .left b := sub_add_cancel _ _
  have he : e (q z) = (0, X.d b) := (hk z).trans (congrArg (fun w ↦ ((0 : X.B), w)) hdb.symm)
  have hright : e (q (X.inclusion .right b)) = (b, 0) := hr b
  show e (q (X.inclusion .left b)) = _
  rw [← hz, map_add q, e.map_add, he, hright]
  exact Prod.ext (zero_add b) (add_zero (X.d b))

private theorem exists_pd_coordinate_map (f : X.Omega →ₗ[X.B] L) :
    ∃ F : X.principalParts →+* TrivSqZeroExt X.B L,
      (∀ y, let e := X.exists_principalParts_coordinates.choose
        F y = ((e y).1, f (e y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism (extensionRing X.B L).dividedPowers F := by
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨_, hr, _, hi, hm⟩ := X.exists_principalParts_coordinates.choose_spec
  have hone : e 1 = (1, 0) := (congrArg e
    ((q₁).comp (X.inclusion .right)).map_one).symm.trans (hr 1)
  let φ (y : X.B × X.Omega) : TrivSqZeroExt X.B L := (y.1, f y.2)
  let F : X.principalParts →+* TrivSqZeroExt X.B L := {
    toFun := fun y ↦ φ (e y)
    map_zero' := by rw [e.map_zero]; exact TrivSqZeroExt.ext rfl (f.map_zero)
    map_one' := by rw [hone]; exact TrivSqZeroExt.ext rfl (f.map_zero)
    map_add' y z := by rw [e.map_add]; exact TrivSqZeroExt.ext rfl (f.map_add _ _)
    map_mul' y z := by
      have he : e (y * z) = ((e y).1 * (e z).1,
          (e y).1 • (e z).2 + (e z).1 • (e y).2) := hm y z
      rw [he]
      refine TrivSqZeroExt.ext rfl ?_
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      show f ((e y).1 • (e z).2 + (e z).1 • (e y).2) =
        (e y).1 • f (e z).2 + (e z).1 • f (e y).2
      rw [f.map_add, f.map_smul, f.map_smul] }
  refine ⟨F, fun _ ↦ rfl, ?_⟩
  show X.principalParts.dividedPowers.IsDPMorphism
    (firstOrderExtension_dividedPowers X.B L).choose F
  apply (DividedPowers.isDPMorphism_iff _ _ F).mpr
  have hmem (y : X.principalParts) (hy : y ∈ X.principalParts.ideal) :
      F y ∈ firstOrderExtensionIdeal X.B L := (hi y).mp hy
  refine ⟨Ideal.map_le_iff_le_comap.mpr hmem, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let a := (e y).1
  let z := (e y).2
  have hd : e (X.principalParts.dividedPowers.dpow (k + 1) (e.symm (a, z))) =
      (X.B.dividedPowers.dpow (k + 1) a, X.B.dividedPowers.dpow k a • z) :=
    X.principalParts_dpow a ((hi y).mp hy) z k
  have hy' : e.symm (a, z) = y := e.symm_apply_apply y
  rw [hy'] at hd
  rw [extension_dpow_succ (B := X.B) k _ (hmem y hy)]
  refine Eq.trans ?_ (congrArg φ hd).symm
  exact TrivSqZeroExt.ext rfl (f.map_smul _ _).symm

private theorem d_universal_same_universe
    (D : DividedPowerDerivation A X.B (algebraMap A X.B) L) :
    ∃! f : X.Omega →ₗ[X.B] L, ∀ b : X.B, f (X.d b) = D b := by
  obtain ⟨g, ⟨hl, hr⟩, hu⟩ := X.existsUnique_graph_desc D
  let pr := (TrivSqZeroExt.fstHom X.B X.B L).toRingHom
  let gp : X.bOne ⟶ X.B := DividedPowers.DPMorphism.mk'
    ((extensionProjection_pd X.B L).comp _ g.isDPMorphism)
  have hgp : gp.toRingHom.comp X.tensorToBOne = (μ).toRingHom := by
    apply X.tensorRingHom_ext
    intro s b
    have he : pr (g.toRingHom (X.inclusion s b)) = b := by
      cases s
      · exact congrArg pr (hl b)
      · exact congrArg pr (hr b)
    exact he.trans (X.tensorMultiplication_inclusion s b).symm
  have hp : gp = X.multiplication :=
    X.existsUnique_multiplication.unique hgp X.existsUnique_multiplication.exists.choose_spec
  let q : X.bOne →+* X.principalParts := q₁
  let G : X.principalParts →+* TrivSqZeroExt X.B L :=
    Ideal.Quotient.lift X.dividedSquare g.toRingHom (fun y hy ↦ RingHom.mem_ker.mp
      (X.graph_desc_kills_dividedSquare g
        (fun y ↦ congrArg (fun t : X.bOne ⟶ X.B ↦ t.toRingHom y) hp) hy))
  obtain ⟨j, _, _, hj, _, _, _, _, _, _⟩ := X.principalParts_splitExact
  have hGb (b : X.B) : G (algebraMap X.B X.principalParts b) = TrivSqZeroExt.inl b := hr b
  let f : X.Omega →ₗ[X.B] L := {
    toFun := fun z ↦ (G (j z)).snd
    map_add' := fun y z ↦ by rw [j.map_add, map_add]; rfl
    map_smul' := fun b z ↦ by
      rw [j.map_smul, Algebra.smul_def, map_mul, hGb, TrivSqZeroExt.inl_mul_eq_smul]
      rfl }
  refine ⟨f, fun b ↦ ?_, fun f' hf' ↦ ?_⟩
  · obtain ⟨hb, he⟩ := X.d_apply b
    let z : K := ⟨_, hb⟩
    have hd : X.d b = X.omegaClass z := he
    have hq : j (X.omegaClass z) = q z := hj z
    show (G (j (X.d b))).snd = D b
    rw [hd, hq]
    show (g.toRingHom (X.inclusion .left b - X.inclusion .right b)).snd = D b
    rw [map_sub, hl, hr]
    exact sub_zero _
  · obtain ⟨F, hF, hFpd⟩ := X.exists_pd_coordinate_map f'
    let g' : X.bOne ⟶ extensionRing X.B L :=
      DividedPowers.DPMorphism.mk' (hFpd.comp _ X.principalParts_mk_pd)
    obtain ⟨_, hright, hkernel, _, _⟩ := X.exists_principalParts_coordinates.choose_spec
    have hge : g' = g := by
      apply hu
      constructor
      · intro b
        have he := congrArg (fun z : X.B × X.Omega ↦
          ((z.1, f' z.2) : TrivSqZeroExt X.B L)) (X.coordinates_inclusion_left b)
        exact (hF _).trans (he.trans (TrivSqZeroExt.ext rfl (hf' b)))
      · intro b
        have he := congrArg (fun z : X.B × X.Omega ↦
          ((z.1, f' z.2) : TrivSqZeroExt X.B L)) (hright b)
        exact (hF _).trans (he.trans (TrivSqZeroExt.ext rfl f'.map_zero))
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective relations z
    have hy : j (X.omegaClass y) = q y := hj y
    have he : F (q y) = (0, f' (X.omegaClass y)) := (hF _).trans
      (congrArg (fun z : X.B × X.Omega ↦ ((z.1, f' z.2) : TrivSqZeroExt X.B L)) (hkernel y))
    have hc := congrArg (fun t : X.bOne ⟶ extensionRing X.B L ↦
      (t.toRingHom y).snd) hge
    show f' (X.omegaClass y) = (G (j (X.omegaClass y))).snd
    rw [hy]
    exact (congrArg TrivSqZeroExt.snd he).symm.trans hc

end

/-- Paper: GB Remark 2.2.3, p. 8. Every PD derivation into a B-module factors uniquely
through d by a B-linear map (Stacks Project, Tags 07HV and 07IW). -/
theorem d_universal [Algebra.FiniteType A S.R] {L : Type v} [AddCommGroup L] [Module X.B L]
    (D : DividedPowerDerivation A X.B (algebraMap A X.B) L) :
    ∃! f : X.Omega →ₗ[X.B] L, ∀ b : X.B, f (X.d b) = D b := by
  let M := dividedPowerDifferentials (A := A) X.B.dividedPowers
  let : Module X.Bᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite X.B).symm.toRingHom
  let : IsCentralScalar X.B M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨g, hg, _⟩ := X.d_universal_same_universe (universalDividedPowerDerivation (A := A))
  obtain ⟨f, hf, _⟩ := dividedPowerDifferentials_lift X.B D
  have hspan : Submodule.span X.B (Set.range X.d) = ⊤ := by
    let W := Submodule.span X.B (Set.range X.d)
    let Q := X.Omega ⧸ W
    let : Module X.Bᵐᵒᵖ Q := Module.compHom Q (RingEquiv.toOpposite X.B).symm.toRingHom
    let : IsCentralScalar X.B Q := ⟨fun _ _ ↦ rfl⟩
    have h := X.d_universal_same_universe (0 : DividedPowerDerivation A X.B (algebraMap A X.B) Q)
    have hz : W.mkQ = (0 : X.Omega →ₗ[X.B] Q) := h.unique
      (fun b ↦ (Submodule.Quotient.mk_eq_zero W).mpr
        (Submodule.subset_span (Set.mem_range_self b))) (fun _ ↦ rfl)
    apply top_unique
    intro z _
    exact (Submodule.Quotient.mk_eq_zero W).mp (DFunLike.congr_fun hz z)
  refine ⟨f.comp g, fun b ↦ ?_, fun f' hf' ↦ ?_⟩
  · exact (congrArg f (hg b)).trans (hf b)
  · exact LinearMap.ext_on_range hspan (fun b ↦ (hf' b).trans
      ((congrArg f (hg b)).trans (hf b)).symm)

end Diagonal

section

local notation "ℤpd" => DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)

private theorem polynomial_d_ne_zero
    {hη : (ℤpd).dividedPowers.Extends (algebraMap (ℤpd) (Polynomial ℤ))}
    (Y : Cris ({ R := Polynomial ℤ, extends_pd := hη } : CrisBase (ℤpd)))
    (y : Y.B) (hy : Y.augmentation y = Polynomial.X) :
    Y.d y ≠ 0 := by
  let R := Polynomial ℤ
  let : Algebra (ℤpd) Y.B := Y.alg
  let : Module Y.B R := Module.compHom R Y.augmentation.toRingHom
  let d₀ := (Polynomial.derivative (R := ℤ)).toAddMonoidHom.comp
    Y.augmentation.toRingHom.toAddMonoidHom
  have hmul (x z : Y.B) : d₀ (x * z) = x • d₀ z + z • d₀ x := by
    show Polynomial.derivative (Y.augmentation (x * z)) =
      Y.augmentation x * Polynomial.derivative (Y.augmentation z) +
        Y.augmentation z * Polynomial.derivative (Y.augmentation x)
    rw [map_mul, Polynomial.derivative_mul, mul_comm (Y.augmentation z), add_comm]
  let dInt :=
    letI : Algebra ℤ Y.B := Ring.toIntAlgebra Y.B
    show Derivation ℤ Y.B R from Derivation.mk' d₀.toIntLinearMap hmul
  let D : DividedPowerDerivation (ℤpd) Y.B (algebraMap (ℤpd) Y.B) R := {
    toDerivation := dInt
    map_ringHom' := fun a ↦ by
      show Polynomial.derivative (Y.augmentation (algebraMap (ℤpd) Y.B a)) = 0
      rw [Y.augmentation.commutes]
      exact Polynomial.derivative_C
    map_dpow' := fun n hn x hx ↦ by
      have hd := Y.B.dividedPowers.dpow_mem hn.ne' hx
      have hzero : Y.augmentation (Y.B.dividedPowers.dpow n x) = 0 :=
        RingHom.mem_ker.mp (Y.ker_eq.ge hd)
      have hx0 : Y.augmentation x = 0 := RingHom.mem_ker.mp (Y.ker_eq.ge hx)
      show Polynomial.derivative (Y.augmentation (Y.B.dividedPowers.dpow n x)) =
        Y.B.dividedPowers.dpow (n - 1) x • Polynomial.derivative (Y.augmentation x)
      rw [hzero, hx0, map_zero, smul_zero] }
  obtain ⟨f, hf, _⟩ := Y.d_universal D
  intro hz
  have hzero : f (Y.d y) = 0 := hz ▸ f.map_zero
  have hone : D y = 1 := by
    show Polynomial.derivative (Y.augmentation y) = 1
    exact (congrArg Polynomial.derivative hy).trans Polynomial.derivative_X
  exact zero_ne_one (hzero.symm.trans ((hf y).trans hone))

end

/-- Joint witness for GB Definition 2.2.1 and Remarks 2.2.2–2.2.4, pp. 7–8.
Use the identity smooth presentation of the integral polynomial line with zero base
ideal. At level (1,1), a lift of the variable has nonzero differential. The difference
of its two first-order images is nonzero in the first-order PD ideal, whose second PD
filtration level vanishes. The second section still carries the variable to an element
with nonzero differential. -/
theorem polynomialLine_witness :
    let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
    ∃ hη : A.dividedPowers.Extends (algebraMap A (Polynomial ℤ)),
      let S : CrisBase A := { R := Polynomial ℤ, extends_pd := hη }
      letI : Algebra.Smooth A S.R :=
        ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
         inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
      let π := AlgHom.id A S.R
      let X := ofPresentation S π Function.surjective_id 1 1
      letI : Algebra A X.B := X.alg
      letI : Algebra A X.firstOrder.B := X.firstOrder.alg
      ∃ (f : S.R →ₐ[A] X.B) (i₁ i₂ : X ⟶ X.firstOrder),
        let b := f Polynomial.X
        X.augmentation.comp f = π ∧ X.d b ≠ 0 ∧
        i₁.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left) ∧
        i₂.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right) ∧
        i₁.hom b - i₂.hom b ∈ X.firstOrder.B.ideal ∧ i₁.hom b ≠ i₂.hom b ∧
        X.firstOrder.B.dividedPowers.pdFiltration 2 = ⊥ ∧ X.firstOrder.d (i₂.hom b) ≠ 0 := by
  let A := DividedPowerRing.of ℤ ⊥ (dividedPowersBot ℤ)
  let a := algebraMap A (Polynomial ℤ)
  have ha : A.ideal.map a = ⊥ := Ideal.map_bot
  let ε : DividedPowers (A.ideal.map a) := ha.symm ▸ dividedPowersBot (Polynomial ℤ)
  have hη : A.dividedPowers.Extends a :=
    ⟨ε, pdMap_of_ideal_eq_bot (B := A) (C := .of (Polynomial ℤ) _ ε) a rfl⟩
  refine ⟨hη, ?_⟩
  let S : CrisBase A := { R := Polynomial ℤ, extends_pd := hη }
  let : Algebra.Smooth A S.R :=
    ⟨inferInstanceAs (Algebra.FormallySmooth ℤ (Polynomial ℤ)),
     inferInstanceAs (Algebra.FinitePresentation ℤ (Polynomial ℤ))⟩
  let π := AlgHom.id A S.R
  let X := ofPresentation S π Function.surjective_id 1 1
  let : Algebra A X.B := X.alg
  let : Algebra A X.firstOrder.B := X.firstOrder.alg
  obtain ⟨f, hf⟩ := X.exists_lift π Function.surjective_id
  let b := f (Polynomial.X : S.R)
  have hb : X.augmentation b = Polynomial.X := AlgHom.congr_fun hf _
  have hdb := polynomial_d_ne_zero X b hb
  obtain ⟨_, _, hi⟩ := X.firstOrder_sections
  obtain ⟨i₁, hi₁, _⟩ := hi .left
  obtain ⟨i₂, hi₂, _⟩ := hi .right
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  have hε : X.firstOrder.augmentation.toRingHom.comp q =
      X.augmentation.toRingHom.comp X.multiplication.toRingHom :=
    X.principalParts_augmentation.choose_spec.1
  have haug (s : CategoryTheory.Limits.WalkingPair) (i : X ⟶ X.firstOrder)
      (hi : i.hom.toRingHom = q.comp (X.inclusion s)) :
      X.firstOrder.augmentation (i.hom b) = Polynomial.X :=
    (congrArg X.firstOrder.augmentation (DFunLike.congr_fun hi b)).trans
      ((DFunLike.congr_fun hε (X.inclusion s b)).trans
        ((congrArg X.augmentation (X.multiplication_inclusion s b)).trans hb))
  have haug₁ := haug .left i₁ hi₁
  have haug₂ := haug .right i₂ hi₂
  refine ⟨f, i₁, i₂, hf, hdb, hi₁, hi₂, ?_, ?_, ?_,
    polynomial_d_ne_zero X.firstOrder _ haug₂⟩
  · apply X.firstOrder.ker_eq.le
    apply RingHom.mem_ker.mpr
    exact (X.firstOrder.augmentation.toRingHom.map_sub _ _).trans (sub_eq_zero.mpr
      (haug₁.trans haug₂.symm))
  · intro he
    let e := X.exists_principalParts_coordinates.choose
    have hq : q (X.inclusion .left b) = q (X.inclusion .right b) :=
      (DFunLike.congr_fun hi₁ b).symm.trans (he.trans (DFunLike.congr_fun hi₂ b))
    have hl := X.coordinates_inclusion_left b
    have hr := X.exists_principalParts_coordinates.choose_spec.2.1 b
    exact hdb (congrArg Prod.snd (hl.symm.trans ((congrArg e hq).trans hr)))
  · have h := truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A (algebraMap A S.R)
      (RingHom.ker π.toRingHom) 1 1
    have h' := X.principalParts_bound 1 1 h
    show X.principalParts.dividedPowers.pdFiltration ((1 : ℕ) + 1) = ⊥
    simpa only [PNat.one_coe, Nat.cast_one, one_smul] using h'

end Cris
end Masullo
