module

public import Masullo.Foundations.Completion.Colon
public import Masullo.GeneralBases.Completion
public import StacksFrontier.RingTheory.DividedPowers.Ring.Basic

/-!
# Factorial completion of the classical divided power envelopes

ADII v1, Proposition 7.2.2, p. 15. The maps used for classical Čech evaluation
can take values in an already completed envelope. We use the divided powers of
GB Remark 2.1.5 and measure continuity by the original quotient projections.
The factorial levels of the new PD ideal need only be contained in their kernels.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory
open scoped Pointwise

universe u
variable (D : DividedPowerRing.{u})

/-- Paper: GB Remark 2.1.5, p. 6. The factorial completion with its coordinatewise
divided powers, bundled for use as the target of an envelope map. -/
@[expose] def pdCompletion : DividedPowerRing.{u} :=
  .of (pdSystem D.dividedPowers).limit _ (completedDividedPowers D.dividedPowers)

/-- The canonical PD morphism into the factorial completion. -/
@[expose] def toPDCompletion : D ⟶ pdCompletion D :=
  DividedPowers.DPMorphism.mk' (isDPMorphism_completedDividedPowers D.dividedPowers)

/-- Each coordinate of the canonical image is the corresponding quotient class. -/
theorem toPDCompletion_val (a : D) (n : ℕ) :
    (toPDCompletion D a).val n = Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) a :=
  rfl

/-- The first factorial level is exactly the distinguished ideal. -/
theorem factorialLevel_one : (pdSystem D.dividedPowers).level 1 = D.ideal := by
  change ((Nat.factorial 1 : ℕ) : D) • D.dividedPowers.pdFiltration 1 = _
  rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]

/-- The completed ideal is detected by a single coordinate. At level zero the
quotient is trivial, and all positive levels map to level one. -/
theorem mem_pdCompletion_ideal_iff (x : pdCompletion D) :
    x ∈ (pdCompletion D).ideal ↔ x.val 1 = 0 := by
  refine (mem_completedPDIdeal_iff D.dividedPowers x).trans ?_
  constructor
  · intro hx
    obtain ⟨a, ha, he⟩ := hx 1
    rw [← he, Ideal.Quotient.eq_zero_iff_mem, factorialLevel_one]
    exact ha
  · intro hx n
    cases n with
    | zero =>
      have : Subsingleton (D ⧸ (pdSystem D.dividedPowers).level 0) := by
        apply Ideal.Quotient.subsingleton_iff.mpr
        change ((Nat.factorial 0 : ℕ) : D) • D.dividedPowers.pdFiltration 0 = ⊤
        rw [Nat.factorial_zero, Nat.cast_one, one_smul, DividedPowers.pdFiltration_zero]
      exact ⟨0, D.ideal.zero_mem, Subsingleton.elim _ _⟩
    | succ n =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
      refine ⟨a, ?_, ha⟩
      have h := (pdSystem D.dividedPowers).compat x (Nat.succ_le_succ (Nat.zero_le n))
      rw [← ha, Ideal.Quotient.factor_mk, hx, Ideal.Quotient.eq_zero_iff_mem,
        factorialLevel_one] at h
      exact h

/-- Projection to the quotient of factorial order `n`. -/
def pdProjection (n : ℕ) : pdCompletion D →+* D ⧸ (pdSystem D.dividedPowers).level n :=
  TauCeti.ringTowerLimit.π (A := fun k => D ⧸ (pdSystem D.dividedPowers).level k)
    (pdSystem D.dividedPowers).step n

/-- The projection reads the corresponding coordinate of a compatible family. -/
theorem pdProjection_apply (n : ℕ) (x : pdCompletion D) : pdProjection D n x = x.val n :=
  TauCeti.ringTowerLimit.π_apply (A := fun k => D ⧸ (pdSystem D.dividedPowers).level k)
    (pdSystem D.dividedPowers).step n x

/-- The quotient projections exhibit the underlying ring as a tower limit. -/
theorem pdProjection_isLimit :
    TauCeti.IsRingTowerLimit (A := fun n => D ⧸ (pdSystem D.dividedPowers).level n)
      (pdSystem D.dividedPowers).step (pdProjection D) :=
  TauCeti.isRingTowerLimit_ringTowerLimit (A := fun n => D ⧸ (pdSystem D.dividedPowers).level n)
    (pdSystem D.dividedPowers).step

/-- Reduction of the completion to the original residue ring. -/
def pdResidue : pdCompletion D →+* D ⧸ D.ideal :=
  (Ideal.quotEquivOfEq (factorialLevel_one D)).toRingHom.comp (pdProjection D 1)

/-- Reduction on canonical images is the original quotient map. -/
theorem pdResidue_toPDCompletion (a : D) :
    pdResidue D (toPDCompletion D a) = Ideal.Quotient.mk D.ideal a := by
  rw [pdResidue, RingHom.comp_apply, pdProjection_apply, toPDCompletion_val]
  exact Ideal.quotEquivOfEq_mk (factorialLevel_one D) a

/-- The completed PD ideal is the kernel of reduction modulo the original ideal. -/
theorem ker_pdResidue : RingHom.ker (pdResidue D) = (pdCompletion D).ideal := by
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker, mem_pdCompletion_ideal_iff]
  rw [pdResidue, RingHom.comp_apply, pdProjection_apply]
  exact (Ideal.quotEquivOfEq (factorialLevel_one D)).map_eq_zero_iff

section

/-- The coordinate formula of GB Remark 2.1.5 gives congruence even for order
zero, where the whole ring need not be contained in the PD ideal. -/
private theorem factorialLevel_inf (n : ℕ) :
    D.dividedPowers.IsSubDPIdeal ((pdSystem D.dividedPowers).level n ⊓ D.ideal) := by
  apply (DividedPowers.isSubDPIdeal_inf_iff _).mpr
  intro k a b ha hb hab
  let x := (pdSystem D.dividedPowers).of b
  have hx : x ∈ completedPDIdeal D.dividedPowers :=
    (mem_completedPDIdeal_iff _ _).mpr fun _ => ⟨b, hb, rfl⟩
  apply Ideal.Quotient.eq.mp
  exact (completedDividedPowers_apply _ k x hx n a ha (Ideal.Quotient.eq.mpr hab)).symm.trans
    (completedDividedPowers_apply _ k x hx n b hb rfl)

end

/-- At order `n` both the original quotient map and the projection of the
completion preserve the quotient divided powers. The quotient's own factorial
level `n` vanishes. -/
theorem pdProjection_dividedPowers (n : ℕ) :
    let q := Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n)
    ∃ δ : DividedPowers (D.ideal.map q), D.dividedPowers.IsDPMorphism δ q ∧
      (pdCompletion D).dividedPowers.IsDPMorphism δ (pdProjection D n) ∧
      (pdSystem δ).level n = ⊥ := by
  intro q
  let δ := DividedPowers.Quotient.dividedPowers D.dividedPowers (factorialLevel_inf D n)
  have hq : D.dividedPowers.IsDPMorphism δ q :=
    DividedPowers.Quotient.isDPMorphism _ _
  refine ⟨δ, hq, ⟨Ideal.map_le_iff_le_comap.mpr ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨a, ha, he⟩ := (mem_completedPDIdeal_iff D.dividedPowers x).mp hx n
    rw [Ideal.mem_comap, pdProjection_apply, ← he]
    exact Ideal.mem_map_of_mem _ ha
  · intro k x hx
    obtain ⟨a, ha, he⟩ := (mem_completedPDIdeal_iff D.dividedPowers x).mp hx n
    rw [pdProjection_apply, pdProjection_apply, ← he]
    exact (hq.dpow_comp a ha).trans (completedDividedPowers_apply _ k x hx n a ha he).symm
  · have h : ((n.factorial : D) • D.dividedPowers.pdFiltration n).map q = ⊥ :=
      Ideal.map_quotient_self _
    rw [Ideal.map_pointwise_smul, map_natCast, hq.map_pdFiltration_eq rfl n] at h
    exact h

variable {D} {E T : DividedPowerRing.{u}}

/-- A PD map into the completion sends the source factorial level of order `n`
into the kernel of the target projection of the same order. -/
theorem pdProjection_map_eq_zero (f : E ⟶ pdCompletion D) (n : ℕ) (a : E)
    (ha : a ∈ (pdSystem E.dividedPowers).level n) : pdProjection D n (f a) = 0 := by
  obtain ⟨δ, _, hπ, hz⟩ := pdProjection_dividedPowers D n
  have h : pdProjection D n (f a) ∈ (pdSystem δ).level n :=
    pd_le (hπ.comp δ f.isDPMorphism) n ha
  rwa [hz, Ideal.mem_bot] at h

section Extension

variable (f : E ⟶ pdCompletion D)

/-- Descend to each quotient before applying the universal property of the tower. -/
private theorem exists_liftRingHom :
    ∃ g : pdCompletion E →+* pdCompletion D, ∀ (x : pdCompletion E) (n : ℕ) (a : E),
      Ideal.Quotient.mk ((pdSystem E.dividedPowers).level n) a = x.val n →
        (g x).val n = (f a).val n := by
  let φ (n : ℕ) := (Ideal.Quotient.lift ((pdSystem E.dividedPowers).level n)
    ((pdProjection D n).comp f.toRingHom) (pdProjection_map_eq_zero f n)).comp (pdProjection E n)
  have hφ (x : pdCompletion E) (n : ℕ) (a : E)
      (ha : Ideal.Quotient.mk ((pdSystem E.dividedPowers).level n) a = x.val n) :
      φ n x = (f a).val n := by
    simp only [φ, RingHom.comp_apply, pdProjection_apply, ← ha, Ideal.Quotient.lift_mk]
    rfl
  have hcomp (n : ℕ) : ((pdSystem D.dividedPowers).step n).comp (φ (n + 1)) = φ n := by
    apply RingHom.ext
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
    have hb := (pdSystem E.dividedPowers).compat x (Nat.le_succ n)
    rw [← ha, Ideal.Quotient.factor_mk] at hb
    rw [RingHom.comp_apply, hφ x _ a ha, hφ x _ a hb]
    exact (pdSystem D.dividedPowers).compat (f a) (Nat.le_succ n)
  refine ⟨(pdProjection_isLimit D).liftRingHom φ hcomp, fun x n a ha => ?_⟩
  rw [← pdProjection_apply, (pdProjection_isLimit D).π_liftRingHom φ hcomp]
  exact hφ x n a ha

/-- A ring extension with the stated representative formula automatically
preserves all divided powers. -/
private theorem liftRingHom_isDPMorphism (g : pdCompletion E →+* pdCompletion D)
    (hg : ∀ (x : pdCompletion E) (n : ℕ) (a : E),
      Ideal.Quotient.mk ((pdSystem E.dividedPowers).level n) a = x.val n →
        (g x).val n = (f a).val n) :
    (pdCompletion E).dividedPowers.IsDPMorphism (pdCompletion D).dividedPowers g := by
  have hmem (x : pdCompletion E) (hx : x ∈ (pdCompletion E).ideal) :
      g x ∈ (pdCompletion D).ideal := by
    rw [mem_pdCompletion_ideal_iff] at hx ⊢
    rw [hg x 1 0 ((map_zero _).trans hx.symm)]
    exact congrArg (fun y : pdCompletion D => y.val 1) (map_zero f.toRingHom)
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun {x} => hmem x), ?_⟩
  intro k x hx
  apply (pdProjection_isLimit D).ext
  intro n
  obtain ⟨a, ha, he⟩ := (mem_completedPDIdeal_iff E.dividedPowers x).mp hx n
  obtain ⟨δ, _, hπ, _⟩ := pdProjection_dividedPowers D n
  have he' : pdProjection D n (g x) = pdProjection D n (f.toRingHom a) := by
    rw [pdProjection_apply, pdProjection_apply]
    exact hg x n a he
  rw [hπ.map_dpow (hmem x hx), he', hπ.dpow_comp _ (f.ideal_comp (Ideal.mem_map_of_mem _ ha)),
    f.dpow_comp _ ha, pdProjection_apply, pdProjection_apply]
  exact (hg _ n _ (completedDividedPowers_apply _ k x hx n a ha he).symm).symm

end Extension

/-- Paper: ADII Proposition 7.2.2, p. 15. For the classical comparison, extend
a PD map into a completed envelope across the factorial completion of its source. -/
def liftPD (f : E ⟶ pdCompletion D) : pdCompletion E ⟶ pdCompletion D :=
  DividedPowers.DPMorphism.mk' (liftRingHom_isDPMorphism f _ (exists_liftRingHom f).choose_spec)

/-- Any representative at the requested precision computes the image there. -/
theorem liftPD_val (f : E ⟶ pdCompletion D) (x : pdCompletion E) (n : ℕ) (a : E)
    (ha : Ideal.Quotient.mk ((pdSystem E.dividedPowers).level n) a = x.val n) :
    (liftPD f x).val n = (f a).val n :=
  (exists_liftRingHom f).choose_spec x n a ha

/-- The extension agrees with the given map on canonical images. -/
theorem liftPD_apply_of (f : E ⟶ pdCompletion D) (a : E) :
    liftPD f (toPDCompletion E a) = f a :=
  Subtype.ext (funext fun n => liftPD_val f _ n a rfl)

/-- Restricting the extension recovers the original PD morphism. -/
theorem toPDCompletion_liftPD (f : E ⟶ pdCompletion D) :
    toPDCompletion E ≫ liftPD f = f :=
  ConcreteCategory.hom_ext _ _ (liftPD_apply_of f)

/-- The extension preserves each factorial order. -/
theorem liftPD_preserves_order (f : E ⟶ pdCompletion D) (n : ℕ) (x y : pdCompletion E)
    (h : x.val n = y.val n) : (liftPD f x).val n = (liftPD f y).val n := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  exact (liftPD_val f x n a ha).trans (liftPD_val f y n a (ha.trans h)).symm

/-- Continuity for the inverse limit filtrations. For every output precision
some input precision suffices. These filtrations use the projection kernels. -/
@[expose] def FactorialContinuous (g : pdCompletion E ⟶ pdCompletion D) : Prop :=
  ∀ n, ∃ m, ∀ x y : pdCompletion E, x.val m = y.val m → (g x).val n = (g y).val n

/-- The extension is continuous with no loss of precision. -/
theorem liftPD_continuous (f : E ⟶ pdCompletion D) : FactorialContinuous (liftPD f) :=
  fun n => ⟨n, liftPD_preserves_order f n⟩

/-- A composite of continuous PD morphisms of completions is continuous. -/
theorem FactorialContinuous.comp {g : pdCompletion E ⟶ pdCompletion D}
    {h : pdCompletion D ⟶ pdCompletion T} (hh : FactorialContinuous h)
    (hg : FactorialContinuous g) : FactorialContinuous (g ≫ h) := by
  intro n
  obtain ⟨m, hm⟩ := hh n
  obtain ⟨l, hl⟩ := hg m
  exact ⟨l, fun x y hxy => hm _ _ (hl x y hxy)⟩

/-- Continuous morphisms of factorial completions are determined by their
values on the original ring. The two continuity bounds can differ. -/
theorem pdCompletion_hom_ext {g h : pdCompletion E ⟶ pdCompletion D}
    (hg : FactorialContinuous g) (hh : FactorialContinuous h)
    (he : toPDCompletion E ≫ g = toPDCompletion E ≫ h) : g = h := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext n
  obtain ⟨m, hm⟩ := hg n
  obtain ⟨l, hl⟩ := hh n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (max m l))
  have rep (i : ℕ) (hi : i ≤ max m l) : (toPDCompletion E a).val i = x.val i := by
    have e := (pdSystem E.dividedPowers).compat x hi
    rw [← ha, Ideal.Quotient.factor_mk] at e
    exact e
  have e : g (toPDCompletion E a) = h (toPDCompletion E a) :=
    ConcreteCategory.congr_hom he a
  exact (hm _ _ (rep m (le_max_left _ _))).symm.trans
    ((congrArg (fun y : pdCompletion D => y.val n) e).trans (hl _ _ (rep l (le_max_right _ _))))

/-- The universal property used for ADII Proposition 7.2.2. A PD morphism
into a completed envelope admits a unique continuous PD extension from the
completed source. -/
theorem existsUnique_liftPD (f : E ⟶ pdCompletion D) :
    ∃! g : pdCompletion E ⟶ pdCompletion D, FactorialContinuous g ∧ toPDCompletion E ≫ g = f :=
  ⟨liftPD f, ⟨liftPD_continuous f, toPDCompletion_liftPD f⟩, fun _ hg =>
    pdCompletion_hom_ext hg.1 (liftPD_continuous f) (hg.2.trans (toPDCompletion_liftPD f).symm)⟩

/-- Extending the canonical image gives the identity of the completion. -/
theorem liftPD_toPDCompletion (D : DividedPowerRing.{u}) :
    liftPD (toPDCompletion D) = 𝟙 (pdCompletion D) := by
  apply pdCompletion_hom_ext (liftPD_continuous _) (fun n => ⟨n, fun _ _ h => h⟩)
  rw [toPDCompletion_liftPD, Category.comp_id]

/-- Two successive extensions agree with extension of the composite on the
original source. -/
theorem liftPD_comp (f : E ⟶ pdCompletion D) (g : D ⟶ pdCompletion T) :
    liftPD f ≫ liftPD g = liftPD (f ≫ liftPD g) := by
  apply pdCompletion_hom_ext ((liftPD_continuous g).comp (liftPD_continuous f))
    (liftPD_continuous _)
  rw [← Category.assoc, toPDCompletion_liftPD, toPDCompletion_liftPD]

/-- Paper: ADII Proposition 7.2.2, p. 15. Factorial completion acts functorially
on PD rings, in particular on maps between the classical envelopes. -/
@[expose] def pdCompletionFunctor : DividedPowerRing.{u} ⥤ DividedPowerRing.{u} where
  obj := pdCompletion
  map {_ D} f := liftPD (f ≫ toPDCompletion D)
  map_id D := by rw [Category.id_comp, liftPD_toPDCompletion]
  map_comp f g := by rw [liftPD_comp, Category.assoc, Category.assoc, toPDCompletion_liftPD]

/-- The underlying ring map is the existing map on compatible quotient families. -/
theorem pdCompletionFunctor_map (f : E ⟶ D) :
    (pdCompletionFunctor.map f).toRingHom = pdMap f.isDPMorphism := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  refine (liftPD_val (f ≫ toPDCompletion D) x n a ha).trans ?_
  change Ideal.Quotient.mk _ (f.toRingHom a) =
    Ideal.quotientMap _ f.toRingHom (pd_le f.isDPMorphism n) (x.val n)
  rw [← ha, Ideal.quotientMap_mk]

/-- In unbundled form, the existing ring map on factorial completions
preserves the divided powers of GB Remark 2.1.5. -/
theorem pdMap_isDPMorphism {R S : Type u} [CommRing R] [CommRing S]
    {I : Ideal R} {J : Ideal S} {γ : DividedPowers I} {δ : DividedPowers J}
    {f : R →+* S} (hf : γ.IsDPMorphism δ f) :
    (completedDividedPowers γ).IsDPMorphism (completedDividedPowers δ) (pdMap hf) := by
  let g : DividedPowerRing.of R I γ ⟶ DividedPowerRing.of S J δ :=
    DividedPowers.DPMorphism.mk' hf
  have h := (pdCompletionFunctor.map g).isDPMorphism
  rw [pdCompletionFunctor_map] at h
  exact h

/-- The canonical maps into the factorial completions are natural in the PD ring. -/
@[expose] def toPDCompletionNat : 𝟭 DividedPowerRing.{u} ⟶ pdCompletionFunctor where
  app := toPDCompletion
  naturality {_ D} f := (toPDCompletion_liftPD (f ≫ toPDCompletion D)).symm

/-- A square of vertex maps into completed envelopes that commutes on the
original rings still commutes after extension. -/
theorem liftPD_naturality {E' D' : DividedPowerRing.{u}} (i : E ⟶ E') (j : D ⟶ D')
    (f : E ⟶ pdCompletion D) (g : E' ⟶ pdCompletion D')
    (h : f ≫ pdCompletionFunctor.map j = i ≫ g) :
    liftPD f ≫ pdCompletionFunctor.map j = pdCompletionFunctor.map i ≫ liftPD g := by
  change liftPD f ≫ liftPD (j ≫ toPDCompletion D') = liftPD (i ≫ toPDCompletion E') ≫ liftPD g
  rw [liftPD_comp, liftPD_comp, Category.assoc, toPDCompletion_liftPD]
  exact congrArg liftPD h

end Masullo.ADII.Affine.ClassicalCech
