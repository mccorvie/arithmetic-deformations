module

public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient
public import StacksFrontier.AlgebraicGeometry.Crystalline.Compatibility
public import Masullo.GeneralBases.Completion
import Masullo.Bridges.Stacks.Envelope_Imports

public section
noncomputable section
namespace Masullo
open Crystalline

universe u
variable (A : DividedPowerRing.{u}) {B : Type u} [CommRing B]
  (f : A →+* B) (J : Ideal B)

/-- The ordinary envelope when the base ideal maps into J, e.g. ADII at h = 0
over the zero PD ideal. The general GB construction needs a different interface. -/
@[expose] def ordinaryEnvelope (h : A.ideal.map f ≤ J) : DividedPowerEnvelope A f J h :=
  dividedPowerEnvelope A f J h

/-- An ordinary envelope uses exactly the same PD structure as our completion. -/
@[expose] def envelopeLevels (h : A.ideal.map f ≤ J) :=
  pdSystem (ordinaryEnvelope A f J h).object.dividedPowers

/-- Paper: GB §2.1, p. 4. A compatible target can have nonzero image of the base ideal
outside its distinguished ideal. -/
structure CompatibleTarget where
  object : DividedPowerRing.{u}
  map : B →+* object
  carries : J.map map ≤ object.ideal
  compat : Crystalline.DividedPowerRing.IsCompatible A object (map.comp f)

/-- Paper: GB §2.1, p. 4. A unique divided power morphism over the presenting
algebra maps the compatible envelope to each compatible target. -/
@[expose] def IsCompatibleEnvelope (D : CompatibleTarget A f J) : Prop :=
  ∀ T : CompatibleTarget A f J,
    ∃! g : D.object →+* T.object, g.comp D.map = T.map ∧
      DividedPowers.IsDPMorphism D.object.dividedPowers T.object.dividedPowers g

/-- The ordinary envelope along the sum of the presenting ideal and the extended base ideal. -/
@[expose] def ambientEnvelope :=
  ordinaryEnvelope A f (J ⊔ A.ideal.map f) le_sup_right

section CompatibleEnvelope

open scoped Classical

/-- Paper: GB §2.1, p. 4. The sub-PD-ideal generated in the ambient envelope by the
images of the elements of the presenting ideal. -/
def compatibleEnvelopeIdeal : (ambientEnvelope A f J).object.dividedPowers.SubDPIdeal :=
  let E := ambientEnvelope A f J
  DividedPowers.SubDPIdeal.span E.object.dividedPowers (E.algebraMap.toRingHom '' (J : Set B))

/-- Paper: GB §2.1, p. 4. As an ordinary ideal, the canonical ideal is spanned
by the positive divided powers of the images of elements of the presenting ideal. -/
theorem compatibleEnvelopeIdeal_eq_span :
    let E := ambientEnvelope A f J
    (compatibleEnvelopeIdeal A f J).carrier = Ideal.span
      {y | ∃ (k : ℕ) (x : B), 0 < k ∧ x ∈ J ∧
        y = E.object.dividedPowers.dpow k (E.algebraMap.toRingHom x)} := by
  let E := ambientEnvelope A f J
  have hJ : E.algebraMap.toRingHom '' (J : Set B) ⊆ E.object.ideal := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ J ⊔ A.ideal.map f := (le_sup_left : J ≤ _) hx
    exact E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx')
  rw [compatibleEnvelopeIdeal, DividedPowers.SubDPIdeal.span_carrier_eq_dpow_span _ hJ]
  apply congrArg Ideal.span
  ext y
  constructor
  · rintro ⟨k, hk, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨k, x, Nat.pos_of_ne_zero hk, hx, rfl⟩
  · rintro ⟨k, x, hk, hx, rfl⟩
    exact ⟨k, hk.ne', _, ⟨x, hx, rfl⟩, rfl⟩

/-- Paper: GB §2.1, p. 4. The presenting map carries J into the generated PD ideal. -/
theorem compatibleEnvelope_carries :
    J.map (ambientEnvelope A f J).algebraMap.toRingHom ≤
      (compatibleEnvelopeIdeal A f J).carrier := by
  rw [compatibleEnvelopeIdeal_eq_span]
  let E := ambientEnvelope A f J
  refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ Ideal.subset_span ?_
  have hx' : x ∈ J ⊔ A.ideal.map f := (le_sup_left : J ≤ _) hx
  have he := E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx')
  exact ⟨1, x, Nat.one_pos, hx, (E.object.dividedPowers.dpow_one he).symm⟩

section

private theorem envelope_exists {L : Ideal B} {hL : A.ideal.map f ≤ L}
    (E : DividedPowerEnvelope A f L hL) (C : DividedPowerRing.{u}) (b : B →+* C)
    (hb : L.map b ≤ C.ideal)
    (ha : A.dividedPowers.IsDPMorphism C.dividedPowers (b.comp f)) :
    ∃ g : E.object →+* C, g.comp E.algebraMap.toRingHom = b ∧
      E.object.dividedPowers.IsDPMorphism C.dividedPowers g := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom f hL) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv C a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((E.homEquiv C a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem envelope_hom_ext {L : Ideal B} {hL : A.ideal.map f ≤ L}
    (E : DividedPowerEnvelope A f L hL) (C : DividedPowerRing.{u})
    {g g' : E.object →+* C}
    (hg : E.object.dividedPowers.IsDPMorphism C.dividedPowers g)
    (hg' : E.object.dividedPowers.IsDPMorphism C.dividedPowers g')
    (h : g.comp E.algebraMap.toRingHom = g'.comp E.algebraMap.toRingHom) : g = g' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E C (.mk' hg) (.mk' hg') ?_ h)
  have hcomp : g.comp E.structureMap.toRingHom = g'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

private theorem ambientEnvelope_ideal_eq :
    let E := ambientEnvelope A f J
    E.object.ideal =
      (compatibleEnvelopeIdeal A f J).carrier ⊔ A.ideal.map (E.algebraMap.toRingHom.comp f) := by
  let E := ambientEnvelope A f J
  let K := compatibleEnvelopeIdeal A f J
  let L := K.carrier ⊔ A.ideal.map (E.algebraMap.toRingHom.comp f)
  have hbase := E.structureMap.isDPMorphism
  rw [← E.algebraMap_comp] at hbase
  have hL : E.object.dividedPowers.IsSubDPIdeal L :=
    E.object.dividedPowers.isSubDPIdeal_sup K.toIsSubDPIdeal
      (DividedPowers.isSubDPIdeal_map hbase)
  let C := DividedPowerRing.of E.object L (hL.dividedPowers E.object.dividedPowers)
  have hAC : A.dividedPowers.IsDPMorphism C.dividedPowers (E.algebraMap.toRingHom.comp f) := by
    refine ⟨le_sup_right, ?_⟩
    intro k x hx
    have hx' : (E.algebraMap.toRingHom.comp f) x ∈ L :=
      (le_sup_right : A.ideal.map (E.algebraMap.toRingHom.comp f) ≤ L)
        (Ideal.mem_map_of_mem _ hx)
    exact (DividedPowers.IsSubDPIdeal.dpow_eq_of_mem _ hL hx').trans (hbase.dpow_comp x hx)
  have hBC : (J ⊔ A.ideal.map f).map E.algebraMap.toRingHom ≤ C.ideal := by
    rw [Ideal.map_sup, Ideal.map_map]
    exact sup_le ((compatibleEnvelope_carries A f J).trans le_sup_left) le_sup_right
  obtain ⟨g, hg, hgdp⟩ := envelope_exists A f E C E.algebraMap.toRingHom hBC hAC
  have hg_id : g = RingHom.id E.object := by
    have hgdp' : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers g := by
      simpa only [RingHom.id_comp] using (hL.isDPMorphism E.object.dividedPowers).comp _ hgdp
    apply envelope_hom_ext A f E E.object hgdp'
      (show E.object.dividedPowers.IsDPMorphism _ (RingHom.id E.object) from
        (DividedPowers.DPMorphism.id E.object.dividedPowers).isDPMorphism)
    simpa only [RingHom.id_comp] using hg
  exact le_antisymm (by simpa only [hg_id, Ideal.map_id] using hgdp.ideal_comp) hL.isSubideal

private theorem compatible_of_common_extension {S : Type u} [CommRing S]
    {I L : Ideal S} {δ : DividedPowers I} {ε : DividedPowers L} (b : A →+* S)
    (hL : I + A.ideal.map b = L)
    (hA : A.dividedPowers.IsDPMorphism ε b)
    (hI : δ.IsDPMorphism ε (RingHom.id S)) :
    Crystalline.DividedPowerRing.IsCompatible A (.of S I δ) b := by
  subst L
  exact ⟨ε, hA, hI⟩

end

/-- Paper: GB §2.1, p. 4. The restricted powers and the powers on the base admit
a common extension on the sum with the image of the base ideal. -/
theorem compatibleEnvelope_compat :
    let E := ambientEnvelope A f J
    let K := compatibleEnvelopeIdeal A f J
    Crystalline.DividedPowerRing.IsCompatible A
      (.of E.object K.carrier (K.toIsSubDPIdeal.dividedPowers E.object.dividedPowers))
      (E.algebraMap.toRingHom.comp f) := by
  let E := ambientEnvelope A f J
  refine compatible_of_common_extension A (E.algebraMap.toRingHom.comp f)
    (Ideal.add_eq_sup.trans (ambientEnvelope_ideal_eq A f J).symm) ?_
    ((compatibleEnvelopeIdeal A f J).toIsSubDPIdeal.isDPMorphism _)
  simpa only [E.algebraMap_comp] using E.structureMap.isDPMorphism

/-- Paper: GB §2.1, p. 4. The compatible envelope has the ambient envelope's ring
and structure map, with divided powers restricted to the PD ideal generated by J. -/
@[expose] def compatibleEnvelope : CompatibleTarget A f J :=
  let E := ambientEnvelope A f J
  let K := compatibleEnvelopeIdeal A f J
  { object := .of E.object K.carrier (K.toIsSubDPIdeal.dividedPowers E.object.dividedPowers)
    map := E.algebraMap.toRingHom
    carries := compatibleEnvelope_carries A f J
    compat := compatibleEnvelope_compat A f J }

/-- Paper: GB §2.1, p. 4. On the canonical ideal the compatible envelope's
divided powers agree with the ambient divided powers. -/
theorem compatibleEnvelope_dpow_eq (k : ℕ) {x : (ambientEnvelope A f J).object}
    (hx : x ∈ (compatibleEnvelopeIdeal A f J).carrier) :
    (compatibleEnvelope A f J).object.dividedPowers.dpow k x =
      (ambientEnvelope A f J).object.dividedPowers.dpow k x := by
  exact DividedPowers.IsSubDPIdeal.dpow_eq_of_mem _
    (compatibleEnvelopeIdeal A f J).toIsSubDPIdeal hx

section

/-- Agreement on the canonical ideal and on the image of the base forces agreement on their sum. -/
private theorem ambientEnvelope_hom_isDPMorphism (T : CompatibleTarget A f J)
    {ε : DividedPowers (T.object.ideal + A.ideal.map (T.map.comp f))}
    (hA : A.dividedPowers.IsDPMorphism ε (T.map.comp f))
    (hT : T.object.dividedPowers.IsDPMorphism ε (RingHom.id T.object))
    {g : (ambientEnvelope A f J).object →+* T.object}
    (hg : g.comp (compatibleEnvelope A f J).map = T.map)
    (hgd : (compatibleEnvelope A f J).object.dividedPowers.IsDPMorphism
      T.object.dividedPowers g) :
    (ambientEnvelope A f J).object.dividedPowers.IsDPMorphism ε g := by
  let E := ambientEnvelope A f J
  let K := compatibleEnvelopeIdeal A f J
  let b := E.algebraMap.toRingHom.comp f
  let S := (K.carrier : Set E.object) ∪ (b '' (A.ideal : Set A))
  have hspan : E.object.ideal = Ideal.span S := by
    calc
      E.object.ideal = K.carrier ⊔ A.ideal.map b := ambientEnvelope_ideal_eq A f J
      _ = Ideal.span S := by
        simp only [S, Ideal.span_union, Ideal.span_eq]
        rfl
  have hb : g.comp b = T.map.comp f := by
    calc
      g.comp b = (g.comp (compatibleEnvelope A f J).map).comp f :=
        (RingHom.comp_assoc _ _ _).symm
      _ = _ := congrArg (fun k : B →+* T.object => k.comp f) hg
  have he : A.dividedPowers.IsDPMorphism E.object.dividedPowers b := by
    dsimp only [b]
    rw [E.algebraMap_comp]
    exact E.structureMap.isDPMorphism
  have hgen : ∀ y ∈ S, g y ∈ T.object.ideal + A.ideal.map (T.map.comp f) ∧
      ∀ k, g (E.object.dividedPowers.dpow k y) = ε.dpow k (g y) := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · have hgy := hgd.ideal_comp (Ideal.mem_map_of_mem g hy)
      refine ⟨hT.ideal_comp (Ideal.mem_map_of_mem _ hgy), fun k ↦ ?_⟩
      calc
        g (E.object.dividedPowers.dpow k y) =
            g ((compatibleEnvelope A f J).object.dividedPowers.dpow k y) :=
          congrArg g (compatibleEnvelope_dpow_eq A f J k hy).symm
        _ = T.object.dividedPowers.dpow k (g y) := hgd.map_dpow hy
        _ = ε.dpow k (g y) := (hT.dpow_comp (g y) hgy).symm
    · have hb' (z : A) : g (b z) = (T.map.comp f) z := DFunLike.congr_fun hb z
      refine ⟨by rw [hb']; exact hA.ideal_comp (Ideal.mem_map_of_mem _ hx), fun k ↦ ?_⟩
      rw [he.dpow_comp x hx, hb', hb', hA.dpow_comp x hx]
  exact DividedPowers.IsDPMorphism.on_span _ _ hspan
    (fun y hy ↦ (hgen y hy).1) (fun y hy ↦ (hgen y hy).2 _)

end

/-- Paper: GB §2.1, p. 4. The compatible envelope is initial among all compatible
targets of the presenting pair over the given PD base. -/
theorem compatibleEnvelope_isCompatibleEnvelope :
    IsCompatibleEnvelope A f J (compatibleEnvelope A f J) := by
  intro T
  let E := ambientEnvelope A f J
  obtain ⟨ε, hA, hT⟩ := T.compat
  let C := DividedPowerRing.of T.object _ ε
  have hTC : T.object.ideal ≤ C.ideal := by
    simpa only [Ideal.map_id] using hT.ideal_comp
  have hBC : (J ⊔ A.ideal.map f).map T.map ≤ C.ideal := by
    rw [Ideal.map_sup, Ideal.map_map]
    exact sup_le (T.carries.trans hTC) hA.ideal_comp
  obtain ⟨g, hg, hgd⟩ := envelope_exists A f E C T.map hBC hA
  have hgJ : (compatibleEnvelopeIdeal A f J).carrier.map g ≤ T.object.ideal := by
    rw [Ideal.map_le_iff_le_comap, compatibleEnvelopeIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨k, x, hk, hx, rfl⟩
    have hxK := compatibleEnvelope_carries A f J (Ideal.mem_map_of_mem _ hx)
    have hxE := (compatibleEnvelopeIdeal A f J).isSubideal hxK
    have hxT := T.carries (Ideal.mem_map_of_mem _ hx)
    have hgx : g (E.algebraMap.toRingHom x) = T.map x := DFunLike.congr_fun hg x
    show g (E.object.dividedPowers.dpow k (E.algebraMap.toRingHom x)) ∈ T.object.ideal
    rw [hgd.map_dpow hxE, hgx]
    exact (hT.dpow_comp (T.map x) hxT).symm ▸ T.object.dividedPowers.dpow_mem hk.ne' hxT
  refine ⟨g, ⟨hg, ⟨hgJ, ?_⟩⟩, ?_⟩
  · intro k x hx
    calc
      T.object.dividedPowers.dpow k (g x) = ε.dpow k (g x) :=
        (hT.dpow_comp (g x) (hgJ (Ideal.mem_map_of_mem g hx))).symm
      _ = g (E.object.dividedPowers.dpow k x) :=
        hgd.dpow_comp x ((compatibleEnvelopeIdeal A f J).isSubideal hx)
      _ = g ((compatibleEnvelope A f J).object.dividedPowers.dpow k x) :=
        congrArg g (compatibleEnvelope_dpow_eq A f J k hx).symm
  · intro g' hg'
    exact envelope_hom_ext A f E C
      (ambientEnvelope_hom_isDPMorphism A f J T hA hT hg'.1 hg'.2) hgd (hg'.1.trans hg.symm)

end CompatibleEnvelope

open scoped Pointwise

section Nilpotence

variable {R : Type u} [CommRing R] {I : Ideal R} (δ : DividedPowers I)

/-- Paper: GB §2.1, p. 4. If m annihilates the nth PD filtration ideal, then N!
annihilates the Nth one for N equal to the larger of the two positive indices. -/
theorem factorial_smul_pdFiltration_eq_bot {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : (m : R) • δ.pdFiltration n = ⊥) :
    ((max m n).factorial : R) • δ.pdFiltration (max m n) = ⊥ := by
  have _ := hn
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hm (le_max_left m n)
  have hle : δ.pdFiltration (max m n) ≤ δ.pdFiltration n :=
    δ.pdFiltration_antitone (le_max_right m n)
  apply eq_bot_iff.mpr
  calc
    ((max m n).factorial : R) • δ.pdFiltration (max m n) =
        (d : R) • ((m : R) • δ.pdFiltration (max m n)) := by
      rw [hd, Nat.cast_mul, mul_comm (m : R), mul_smul]
    _ ≤ (d : R) • ((m : R) • δ.pdFiltration n) :=
      smul_mono_right _ (smul_mono_right _ hle)
    _ = ⊥ := by rw [h, Submodule.smul_bot']

/-- Paper: GB §2.1, p. 4. Under the same annihilation hypothesis every element
of the distinguished ideal has vanishing ordinary Nth power for N = max m n. -/
theorem pow_max_eq_zero_of_smul_pdFiltration_eq_bot {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : (m : R) • δ.pdFiltration n = ⊥) (x : R) (hx : x ∈ I) :
    x ^ (max m n) = 0 := by
  have hx' := δ.dpow_mem_pdFiltration (n := max m n) hx
  have hz := Submodule.smul_mem_pointwise_smul _ ((max m n).factorial : R) _ hx'
  rw [factorial_smul_pdFiltration_eq_bot δ hm hn h, smul_eq_mul,
    δ.factorial_mul_dpow_eq_pow hx] at hz
  exact Ideal.mem_bot.mp hz

end Nilpotence

section Truncation

/-- Paper: GB §2.1, p. 4. At positive indices (m,n) the truncation kills the
pointwise multiple by m of the nth divided power filtration ideal. -/
@[expose] def truncationIdeal (R : DividedPowerRing.{u}) (m n : ℕ+) : Ideal R :=
  ((m : ℕ) : R) • R.dividedPowers.pdFiltration n

/-- Paper: GB §2.1, p. 4. The ideal killed in the truncation is stable under
positive divided powers, so the divided powers descend to the quotient. -/
theorem truncationIdeal_isSubDPIdeal (R : DividedPowerRing.{u}) (m n : ℕ+) :
    R.dividedPowers.IsSubDPIdeal (truncationIdeal R m n) := by
  let L := R.dividedPowers.pdFiltration n
  let a : R := (m : ℕ)
  have hL := R.dividedPowers.isSubDPIdeal_pdFiltration n.ne_zero
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x a L).mp hx
    exact R.ideal.smul_mem a (hL.isSubideal hy)
  · intro k hk x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x a L).mp hx
    refine (Submodule.mem_smul_pointwise_iff_exists _ a L).mpr
      ⟨a ^ (k - 1) * R.dividedPowers.dpow k y, L.mul_mem_left _ (hL.dpow_mem k hk hy), ?_⟩
    rw [smul_eq_mul, smul_eq_mul, R.dividedPowers.dpow_mul (hL.isSubideal hy),
      ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk.pos]

/-- Paper: GB §2.1, p. 4. Base compatibility descends along a quotient by an
ideal contained in the distinguished ideal when the quotient map preserves divided powers. -/
theorem CompatibleTarget.quotient_compatible (D : CompatibleTarget A f J) (K : Ideal D.object)
    (hK : K ≤ D.object.ideal) (δ : DividedPowers (D.object.ideal.map (Ideal.Quotient.mk K)))
    (hq : D.object.dividedPowers.IsDPMorphism δ (Ideal.Quotient.mk K)) :
    Crystalline.DividedPowerRing.IsCompatible A (.of (D.object ⧸ K) _ δ)
      (((Ideal.Quotient.mk K).comp D.map).comp f) := by
  let q := Ideal.Quotient.mk K
  obtain ⟨ε, hA, hD⟩ := D.compat
  have hKD : D.object.dividedPowers.IsSubDPIdeal K := by
    simpa only [Ideal.mk_ker, inf_eq_left.mpr hK] using
      D.object.dividedPowers.isSubDPIdeal_ker δ hq
  have hKε : ε.IsSubDPIdeal K := by
    simpa only [Ideal.map_id] using DividedPowers.isSubDPIdeal_map_of_isSubDPIdeal hD hKD
  have hInf : ε.IsSubDPIdeal (K ⊓ (D.object.ideal + A.ideal.map (D.map.comp f))) :=
    (inf_eq_left.mpr hKε.isSubideal).symm ▸ hKε
  let εq := DividedPowers.Quotient.dividedPowers ε hInf
  have hεq := DividedPowers.Quotient.isDPMorphism ε hInf
  have hδq : D.object.dividedPowers.IsDPMorphism εq ((RingHom.id (D.object ⧸ K)).comp q) := by
    simpa only [RingHom.comp_id, RingHom.id_comp] using hεq.comp εq hD
  have hδ := DividedPowers.IsDPMorphism.of_comp _ _ _ q (RingHom.id (D.object ⧸ K)) rfl hq hδq
  have hsum : D.object.ideal.map q + A.ideal.map ((q.comp D.map).comp f) =
      (D.object.ideal + A.ideal.map (D.map.comp f)).map q := by
    simp only [Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map, RingHom.comp_assoc]
  exact compatible_of_common_extension A _ hsum
    (by simpa only [RingHom.comp_assoc] using hεq.comp εq hA) hδ

/-- Paper: GB §2.1, p. 4. The truncated compatible envelope is the quotient
of the compatible envelope by m times the nth PD power of its canonical ideal,
with distinguished ideal the image of that ideal and with induced divided powers. -/
@[expose] def truncatedCompatibleEnvelope (m n : ℕ+) : CompatibleTarget A f J :=
  let D := compatibleEnvelope A f J
  let K := truncationIdeal D.object m n
  let q := Ideal.Quotient.mk K
  let hK := truncationIdeal_isSubDPIdeal D.object m n
  let hInf : D.object.dividedPowers.IsSubDPIdeal (K ⊓ D.object.ideal) :=
    (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  let δ := DividedPowers.Quotient.dividedPowers D.object.dividedPowers hInf
  { object := .of (D.object ⧸ K) (D.object.ideal.map q) δ
    map := q.comp D.map
    carries := by
      rw [← Ideal.map_map]
      exact Ideal.map_mono D.carries
    compat := CompatibleTarget.quotient_compatible A f J D K hK.isSubideal δ
      (DividedPowers.Quotient.isDPMorphism D.object.dividedPowers hInf) }

/-- Paper: GB §2.1, p. 4. The quotient map takes the divided powers of each
element of the canonical ideal to the divided powers of its residue class. -/
theorem truncatedCompatibleEnvelope_isDPMorphism (m n : ℕ+) :
    let D := compatibleEnvelope A f J
    let Q := truncatedCompatibleEnvelope A f J m n
    DividedPowers.IsDPMorphism D.object.dividedPowers Q.object.dividedPowers
      (Ideal.Quotient.mk (truncationIdeal D.object m n)) := by
  let D := compatibleEnvelope A f J
  let K := truncationIdeal D.object m n
  have hK := truncationIdeal_isSubDPIdeal D.object m n
  have hInf : D.object.dividedPowers.IsSubDPIdeal (K ⊓ D.object.ideal) :=
    (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  exact DividedPowers.Quotient.isDPMorphism D.object.dividedPowers hInf

/-- Paper: GB §2.1, p. 4. The quotient itself satisfies the annihilation
condition on the nth PD filtration ideal of its distinguished ideal. -/
theorem truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot (m n : ℕ+) :
    let Q := truncatedCompatibleEnvelope A f J m n
    ((m : ℕ) : Q.object) • Q.object.dividedPowers.pdFiltration n = ⊥ := by
  let D := compatibleEnvelope A f J
  let Q := truncatedCompatibleEnvelope A f J m n
  let K := truncationIdeal D.object m n
  have hmap : (D.object.dividedPowers.pdFiltration n).map (Ideal.Quotient.mk K) =
      Q.object.dividedPowers.pdFiltration n :=
    (truncatedCompatibleEnvelope_isDPMorphism A f J m n).map_pdFiltration_eq rfl n
  have h := Ideal.map_quotient_self K
  have h' : (((m : ℕ) : D.object) • D.object.dividedPowers.pdFiltration n).map
      (Ideal.Quotient.mk K) = ⊥ := h
  rw [Ideal.map_pointwise_smul, map_natCast, hmap] at h'
  exact h'

/-- Paper: GB §2.1, p. 4. Every compatible target whose nth PD ideal is
annihilated by m admits a unique divided power map from the truncation over B. -/
theorem truncatedCompatibleEnvelope_existsUnique (m n : ℕ+) (T : CompatibleTarget A f J)
    (hT : ((m : ℕ) : T.object) • T.object.dividedPowers.pdFiltration n = ⊥) :
    let Q := truncatedCompatibleEnvelope A f J m n
    ∃! g : Q.object →+* T.object, g.comp Q.map = T.map ∧
      DividedPowers.IsDPMorphism Q.object.dividedPowers T.object.dividedPowers g := by
  let D := compatibleEnvelope A f J
  let Q := truncatedCompatibleEnvelope A f J m n
  let K := truncationIdeal D.object m n
  let q := Ideal.Quotient.mk K
  have hq := truncatedCompatibleEnvelope_isDPMorphism A f J m n
  obtain ⟨d, hd, huniq⟩ := compatibleEnvelope_isCompatibleEnvelope A f J T
  have hkill : K.map d ≤ ⊥ := by
    show (((m : ℕ) : D.object) • D.object.dividedPowers.pdFiltration n).map d ≤ ⊥
    rw [Ideal.map_pointwise_smul, map_natCast, ← hT]
    exact smul_mono_right _ (hd.2.map_pdFiltration_le n)
  have hzero : ∀ x ∈ K, d x = 0 :=
    fun x hx ↦ Ideal.mem_bot.mp (hkill (Ideal.mem_map_of_mem _ hx))
  let g := Ideal.Quotient.lift K d hzero
  have hg : g.comp q = d := Ideal.Quotient.lift_comp_mk K d hzero
  have hgdp : Q.object.dividedPowers.IsDPMorphism T.object.dividedPowers g := by
    apply DividedPowers.IsDPMorphism.of_comp _ _ _ q g rfl hq
    rw [hg]
    exact hd.2
  refine ⟨g, ⟨?_, hgdp⟩, ?_⟩
  · show g.comp (q.comp D.map) = T.map
    rw [← RingHom.comp_assoc, hg, hd.1]
  · intro g' hg'
    apply Ideal.Quotient.ringHom_ext
    refine (huniq (g'.comp q) ⟨?_, hg'.2.comp _ hq⟩).trans hg.symm
    exact (RingHom.comp_assoc D.map q g').trans hg'.1

section

private theorem isDPMorphism_of_bot {R S : Type*} [CommRing R] [CommRing S]
    {I : Ideal R} {L : Ideal S} {δ : DividedPowers I} {ε : DividedPowers L}
    (g : R →+* S) (hI : I = ⊥) : δ.IsDPMorphism ε g := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (hI.trans Ideal.span_empty.symm) ?_ ?_
  · intro x hx
    exact (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

end

/-- Paper: GB §2.1, p. 4. If the base divided powers extend to B/J, the
(1,1)-truncation identifies with B/J via the presenting map. -/
theorem truncatedCompatibleEnvelope_one_one
    (h : A.dividedPowers.Extends ((Ideal.Quotient.mk J).comp f)) :
    let Q := truncatedCompatibleEnvelope A f J 1 1
    ∃ e : Q.object ≃+* B ⧸ J, e.toRingHom.comp Q.map = Ideal.Quotient.mk J := by
  let Q := truncatedCompatibleEnvelope A f J 1 1
  let π := Ideal.Quotient.mk J
  obtain ⟨ε, hε⟩ := h
  let T : CompatibleTarget A f J :=
    { object := .of (B ⧸ J) ⊥ (dividedPowersBot _)
      map := π
      carries := (Ideal.map_quotient_self J).le
      compat := compatible_of_common_extension A (π.comp f)
        (by rw [Ideal.add_eq_sup, bot_sup_eq]) hε (isDPMorphism_of_bot _ rfl) }
  have hT : (((1 : ℕ+) : ℕ) : T.object) • T.object.dividedPowers.pdFiltration 1 = ⊥ := by
    simp only [PNat.one_coe, Nat.cast_one, DividedPowers.pdFiltration_one, one_smul]
    rfl
  obtain ⟨g, hg, _⟩ := truncatedCompatibleEnvelope_existsUnique A f J 1 1 T hT
  have hQ := truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A f J 1 1
  have hQ0 : Q.object.ideal = ⊥ := by
    simpa only [PNat.one_coe, Nat.cast_one, DividedPowers.pdFiltration_one, one_smul] using hQ
  have hkill : ∀ x ∈ J, Q.map x = 0 := fun x hx ↦
    Ideal.mem_bot.mp (hQ0 ▸ Q.carries (Ideal.mem_map_of_mem _ hx))
  let s := Ideal.Quotient.lift J Q.map hkill
  have hs : s.comp π = Q.map := Ideal.Quotient.lift_comp_mk J Q.map hkill
  have hright : g.comp s = RingHom.id (B ⧸ J) := by
    apply Ideal.Quotient.ringHom_ext
    calc
      (g.comp s).comp π = g.comp Q.map := (RingHom.comp_assoc _ _ _).trans
        (congrArg (fun k => g.comp k) hs)
      _ = π := hg.1
      _ = (RingHom.id (B ⧸ J)).comp π := (RingHom.id_comp _).symm
  have hleft : s.comp g = RingHom.id Q.object := by
    obtain ⟨d, _, huniq⟩ := truncatedCompatibleEnvelope_existsUnique A f J 1 1 Q hQ
    have hcomp : (s.comp g).comp Q.map = Q.map :=
      (RingHom.comp_assoc _ _ _).trans ((congrArg (fun k => s.comp k) hg.1).trans hs)
    exact (huniq _ ⟨hcomp, isDPMorphism_of_bot _ hQ0⟩).trans
      (huniq _ ⟨RingHom.id_comp _, isDPMorphism_of_bot _ hQ0⟩).symm
  exact ⟨RingEquiv.ofRingHom g s hright hleft, hg.1⟩

end Truncation

section

private theorem zmod_two_mul_eq_zero_of_mem_span_eight {x : ZMod 16}
    (hx : x ∈ Ideal.span ({8} : Set (ZMod 16))) : 2 * x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have h : (2 : ZMod 16) * 8 = 0 := by decide
  rw [← mul_assoc, h, zero_mul]

end

/-- Joint witness for GB §2.1, p. 4. In ℤ/16 the square-zero base ideal (4) admits
divided powers with (8) as a sub-PD-ideal. The class of 8 survives the
(2,1)-truncation since the identity map into the pair (ℤ/16, (8)) is a bounded target. -/
theorem compatibleEnvelope_zmod_witness :
    let R := ZMod 16
    let I₀ : Ideal R := Ideal.span {4}
    let J : Ideal R := Ideal.span {8}
    ∃ (η : DividedPowers I₀) (δ : DividedPowers J),
      let A := DividedPowerRing.of R I₀ η
      let f := RingHom.id R
      let Q := truncatedCompatibleEnvelope A f J 2 1
      (¬ I₀.map f ≤ J) ∧ Crystalline.DividedPowerRing.IsCompatible A (.of R J δ) f ∧
        η.Extends ((Ideal.Quotient.mk J).comp f) ∧ (2 : R) • δ.pdFiltration 1 = ⊥ ∧
        (8 : R) ∈ J ∧ Q.map 8 ≠ 0 := by
  classical
  let R := ZMod 16
  let I₀ : Ideal R := Ideal.span {4}
  let J : Ideal R := Ideal.span {8}
  have h44 : (4 : R) * 4 = 0 := (by decide : (4 : ZMod 16) * 4 = 0)
  have hI₂ : I₀ ^ 2 = 0 := by
    dsimp only [I₀]
    rw [pow_two, Ideal.span_singleton_mul_span_singleton, h44,
      Ideal.span_singleton_zero, Ideal.zero_eq_bot]
  have h24 : (2 : R) * 4 = 8 := (by decide : (2 : ZMod 16) * 4 = 8)
  have hJI : J ≤ I₀ :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨2, h24.symm.trans (mul_comm _ _)⟩
  let η := DividedPowers.OfSquareZero.dividedPowers hI₂
  have hJ : η.IsSubDPIdeal J := by
    refine ⟨hJI, ?_⟩
    intro k hk x hx
    rcases eq_or_ne k 1 with rfl | hk'
    · rwa [η.dpow_one (hJI hx)]
    · have hk₂ : 2 ≤ k := by omega
      exact (DividedPowers.OfSquareZero.dpow_of_two_le hI₂ hk₂ x).symm ▸ J.zero_mem
  let δ := hJ.dividedPowers η
  let A := DividedPowerRing.of R I₀ η
  let f := RingHom.id R
  have hcompat : Crystalline.DividedPowerRing.IsCompatible A (.of R J δ) f :=
    compatible_of_common_extension A f
      (by
        show J + I₀.map (RingHom.id R) = I₀
        rw [Ideal.map_id, Ideal.add_eq_sup, sup_eq_right.mpr hJI])
      (DividedPowers.DPMorphism.id η).isDPMorphism (hJ.isDPMorphism η)
  have hext : η.Extends ((Ideal.Quotient.mk J).comp f) := by
    dsimp only [f]
    rw [RingHom.comp_id]
    have hInf : η.IsSubDPIdeal (J ⊓ I₀) := (inf_eq_left.mpr hJI).symm ▸ hJ
    exact ⟨_, DividedPowers.Quotient.isDPMorphism η hInf⟩
  have h8 : (8 : R) ≠ 0 := (by decide : (8 : ZMod 16) ≠ 0)
  have hNot : ¬ I₀.map f ≤ J := by
    intro h
    dsimp only [f] at h
    rw [Ideal.map_id] at h
    have h4J : (4 : R) ∈ J := h (Ideal.subset_span (Set.mem_singleton 4))
    exact h8 (h24.symm.trans (zmod_two_mul_eq_zero_of_mem_span_eight h4J))
  have hbound : (2 : R) • δ.pdFiltration 1 = ⊥ := by
    rw [DividedPowers.pdFiltration_one]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (2 : R) J).mp hx
    exact Ideal.mem_bot.mpr (zmod_two_mul_eq_zero_of_mem_span_eight hy)
  let T : CompatibleTarget A f J :=
    ⟨.of R J δ, f, (Ideal.map_id J).le, hcompat⟩
  obtain ⟨g, hg, _⟩ := truncatedCompatibleEnvelope_existsUnique A f J 2 1 T hbound
  refine ⟨η, δ, hNot, hcompat, hext, hbound, Ideal.subset_span (Set.mem_singleton 8), ?_⟩
  intro hz
  apply h8
  exact (DFunLike.congr_fun hg.1 8).symm.trans ((congrArg g hz).trans (map_zero g))

end Masullo
