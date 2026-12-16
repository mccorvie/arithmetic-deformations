module

public import Masullo.PartIV.Chapter1.UniversalCoversIntegral
public import Masullo.PartIV.Chapter1.LocalCompletionComparison
public import Masullo.PartIV.Chapter1.LocalCompletionGeometry
public import Masullo.PartIV.Chapter1.LocalCompletionFinite
public import Masullo.PartIV.Chapter1.LocalGlobalComparison
public import Masullo.PartIV.Chapter1.IntermediateQuotient
public import Masullo.PartIV.Chapter1.ScalarGlobalCFT
public import Mathlib.CategoryTheory.Galois.Action
import Masullo.PartIV.Chapter1.UniversalCoversLocal_Imports

/-! Complete (2026-12-13), §IV.1.10.3, pp. 406–407 (iv:localuniv, iv:unilist). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.UniversalCovers

open Masullo.ADIII NumberField CategoryTheory TauCeti
open scoped TensorProduct

open LocalCompletion LocalGlobalComparison ScalarGlobalCFT IsDedekindDomain

local notation "Ext" B => FiniteGaloisIntermediateField B (AlgebraicClosure B)
local notation "Abs" B => Gal(AlgebraicClosure B / B)

section EquivariantMaps

variable {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}}

private theorem lift_equivariant [(PreGaloisCategory.functorToAction Φ).Full]
    {X Y : C} (f : Φ.obj X → Φ.obj Y)
    (hf : ∀ γ : Aut Φ, ∀ x, f (γ.asIso.hom.app X x) = γ.asIso.hom.app Y (f x)) :
    ∃ u : X ⟶ Y, ∀ x, Φ.map u x = f x := by
  let J := PreGaloisCategory.functorToAction Φ
  let a : J.obj X ⟶ J.obj Y :=
    { hom := FintypeCat.homMk f
      comm := fun γ ↦ FintypeCat.hom_ext _ _ (hf γ) }
  refine ⟨J.preimage a, fun x ↦ ?_⟩
  exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom (J.map_preimage a)) x

end EquivariantMaps

section Product

variable {C : Type*} [Category C] {Φ : C ⥤ FintypeCat.{0}}
variable {B R : Type} [Field B] [Field R]

/-- Paper: Complete IV.1.10.3, p. 406. Replacement of one factor by a finite Galois
extension. The pinned first projection already includes Frobenius descent. The identity
label means the inclusion in the fixed closure. -/
structure Factor (π : Aut Φ →* Abs B) (L : Ext B) where
  X : Pointed Φ
  regular : Regular X ((AlgEquiv.restrictNormalHom L).comp π)

/-- Paper: Complete IV.1.10.3.1, p. 407. Fibre product over the local quotient, with
the two prescribed projection maps on sheets. -/
structure ProductLevel {π : Aut Φ →* Abs B} {ρ : Aut Φ →* Abs R}
    {L : Ext B} {N : Ext R} (X : Factor π L) (Y : Factor ρ N) where
  level : Pointed Φ
  first : level.cover ⟶ X.X.cover
  second : level.cover ⟶ Y.X.cover
  product : Limits.IsLimit (Limits.BinaryFan.mk first second)
  regular : Regular level (((AlgEquiv.restrictNormalHom L).comp π).prod
    ((AlgEquiv.restrictNormalHom N).comp ρ))
  labels : ∀ x, regular.label x =
    (X.regular.label (Φ.map first x), Y.regular.label (Φ.map second x))

/-- Paper: Complete IV.1.10.3.1, p. 407. Transition by restriction of embeddings. -/
theorem factor_transition [(PreGaloisCategory.functorToAction Φ).Full]
    {π : Aut Φ →* Abs B} {L L' : Ext B} (h : L ≤ L')
    (X : Factor π L) (Y : Factor π L') :
    ∃ f : Y.X.cover ⟶ X.X.cover, Φ.map f Y.X.sheet = X.X.sheet ∧
      ∀ x t, L.val (X.regular.label (Φ.map f x) t) =
        L'.val (Y.regular.label x (IntermediateField.inclusion
          (show L.toIntermediateField ≤ L'.toIntermediateField from h) t)) := by
  let j := IntermediateField.inclusion (show L.toIntermediateField ≤ L'.toIntermediateField from h)
  let : Algebra L L' := j.toAlgebra
  let : IsScalarTower B L L' := IsScalarTower.of_algebraMap_eq fun b ↦ (j.commutes b).symm
  let r : Gal(L'/B) →* Gal(L/B) := AlgEquiv.restrictNormalHom L
  have hr (σ : Gal(L'/B)) (t : L) : j (r σ t) = σ (j t) :=
    AlgEquiv.restrictNormal_commutes σ L t
  have hcomp (σ : Abs B) :
      r (AlgEquiv.restrictNormalHom L' σ) = AlgEquiv.restrictNormalHom L σ := by
    apply AlgEquiv.ext
    intro t
    apply L.toIntermediateField.val.injective
    calc
      _ = L'.val ((AlgEquiv.restrictNormalHom L' σ) (j t)) :=
        congrArg L'.val (hr (AlgEquiv.restrictNormalHom L' σ) t)
      _ = σ (L.val t) := AlgEquiv.restrictNormalHom_apply L'.toIntermediateField σ (j t)
      _ = _ := (AlgEquiv.restrictNormalHom_apply L.toIntermediateField σ t).symm
  obtain ⟨f, hf⟩ := lift_equivariant (fun x ↦ X.regular.label.symm (r (Y.regular.label x)))
    (fun γ x ↦ X.regular.label.injective (by
      simp only [Equiv.apply_symm_apply, X.regular.action, Y.regular.action,
        MonoidHom.comp_apply, map_mul, hcomp]))
  refine ⟨f, X.regular.label.injective ?_, fun x t ↦ ?_⟩
  · rw [hf, Equiv.apply_symm_apply, Y.regular.marked, map_one, X.regular.marked]
  · rw [hf, Equiv.apply_symm_apply]
    exact congrArg L'.val (hr (Y.regular.label x) t)

section KrullNeighborhoods

private theorem fixing_subgroup_basis {B : Type*} [Field B] {s : Set (Abs B)}
    (hs : s ∈ nhds 1) :
    ∃ L : Ext B, (L.toIntermediateField.fixingSubgroup : Set (Abs B)) ⊆ s := by
  obtain ⟨L, hfin, hnormal, hL⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal B (AlgebraicClosure B) s).mp hs
  let L₀ := L ⊓ separableClosure B (AlgebraicClosure B)
  have hsep : Algebra.IsSeparable B L₀ :=
    (le_separableClosure_iff B (AlgebraicClosure B) L₀).mp inf_le_right
  have hfin₀ : FiniteDimensional B L₀ :=
    .of_injective (IntermediateField.inclusion (E := L₀) inf_le_left).toLinearMap
      (IntermediateField.inclusion_injective inf_le_left)
  have hnormal₀ : Normal B L₀ := inferInstanceAs
    (Normal B ↥(L ⊓ separableClosure B (AlgebraicClosure B)))
  let T : Ext B :=
    { toIntermediateField := L₀
      finiteDimensional := hfin₀
      isGalois := isGalois_iff.mpr ⟨hsep, hnormal₀⟩ }
  refine ⟨T, ?_⟩
  have hfix : T.toIntermediateField.fixingSubgroup = L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_inf_separableClosure L
  rw [hfix]
  exact hL

end KrullNeighborhoods

/-- Paper: Complete IV.1.10.3.1, p. 407. Product levels are cofinal. -/
theorem product_cofinal (U : OpenSubgroup ((Abs B) × (Abs R))) :
    ∃ (L : Ext B) (N : Ext R),
      L.toIntermediateField.fixingSubgroup.prod N.toIntermediateField.fixingSubgroup ≤
        U.toSubgroup := by
  have hU : (U : Set ((Abs B) × (Abs R))) ∈ nhds ((1 : Abs B), (1 : Abs R)) :=
    U.isOpen.mem_nhds U.one_mem
  rw [nhds_prod_eq] at hU
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨L, hL⟩ := fixing_subgroup_basis hs
  obtain ⟨N, hN⟩ := fixing_subgroup_basis ht
  exact ⟨L, N, fun _ hx ↦ hst ⟨hL hx.1, hN hx.2⟩⟩

end Product

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g} {A : ClosureData D} {p : Points M A} (e : Pinned p)
local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "Fq" => IsLocalRing.ResidueField O

/-- Paper: Complete IV.1.10.3, p. 406. Match k'/k with K'/K by the residue action.
The kernel condition says exactly that K' is the corresponding unramified extension. -/
structure Unramified (A : ClosureData D) (N : Ext k) where
  field : Ext K
  reduction : FiniteChange.ResidueOf A field.toIntermediateField N.toIntermediateField
  residue : field.toIntermediateField.fixingSubgroup =
    N.toIntermediateField.fixingSubgroup.comap (res A).toMonoidHom

section ResidueLifts

open Polynomial

private theorem finite_residue_root {J B C : Type*} [Field J] [IsAlgClosed J]
    [Field B] [Fintype B] [NormedField C] [IsUltrametricDist C]
    {D' : Type*} [Field D'] (j : J →+* C) (red : normedFieldPlus C →+* D')
    (i : B →+* D') (a : B) :
    ∃ (x : J) (z : normedFieldPlus C),
      j x = z ∧ red z = i a ∧ x ^ Fintype.card B = x ∧
      ∀ (y : J) (w : normedFieldPlus C), j y = w → red w = i a →
        y ^ Fintype.card B = y → y = x := by
  let m := Fintype.card B
  have hm : 1 < m := Fintype.one_lt_card
  let R := (normedFieldPlus C).comap j
  let f : R →+* D' := red.comp (j.restrict _ _ fun _ hx ↦ hx)
  let F : R[X] := Polynomial.X ^ m - Polynomial.X
  have hJ : F.map R.subtype = Polynomial.X ^ m - Polynomial.X := by
    simp only [F, Polynomial.map_sub, Polynomial.map_pow, map_X]
  have hD : F.map f = Polynomial.X ^ m - Polynomial.X := by
    simp only [F, Polynomial.map_sub, Polynomial.map_pow, map_X]
  have hsplit : F.Splits := by
    apply (IsAlgClosed.splits (F.map R.subtype)).of_splits_map_of_injective
      (Subring.subtype_injective R)
    intro x hx
    rw [hJ, mem_roots (X_pow_sub_X_ne_zero hm), IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero] at hx
    have hj : ‖j x‖ ^ m = ‖j x‖ := by rw [← norm_pow, ← map_pow, hx]
    have hb : ‖j x‖ ≤ 1 := by
      by_contra h
      exact (pow_lt_pow_right₀ (not_le.mp h) hm).ne (by rw [pow_one, hj])
    exact ⟨⟨x, hb⟩, rfl⟩
  have hred : (F.map f).roots = (Finset.univ : Finset B).val.map i := by
    have hbase := _root_.FiniteField.roots_X_pow_card_sub_X B
    have hs : (Polynomial.X ^ m - Polynomial.X : B[X]).Splits := by
      rw [splits_iff_card_roots, natDegree_X_pow_sub_X hm, hbase,
        Finset.card_val, Finset.card_univ]
    rw [← hbase, ← hs.roots_map_of_ne_zero]
    · rw [hD, Polynomial.map_sub, Polynomial.map_pow, map_X]
    · simp only [Polynomial.map_sub, Polynomial.map_pow, map_X]
      exact X_pow_sub_X_ne_zero hm
  have hne : F.map f ≠ 0 := hD ▸ X_pow_sub_X_ne_zero hm
  have hroots := hsplit.roots_map_of_ne_zero hne
  have hnodup : (F.roots.map f).Nodup := by
    rw [← hroots, hred]
    exact (Finset.univ : Finset B).nodup.map i.injective
  have ha : i a ∈ (F.map f).roots := by
    rw [hred]
    exact Multiset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  rw [hroots, Multiset.mem_map] at ha
  obtain ⟨x, hx, hxa⟩ := ha
  have hF : F ≠ 0 := fun h ↦ hne (h ▸ Polynomial.map_zero f)
  have hxpow : x ^ m = x := by
    rw [mem_roots hF, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at hx
    exact hx
  refine ⟨x.val, ⟨j x, x.property⟩, rfl, hxa, congrArg Subtype.val hxpow, ?_⟩
  intro y w hy hwa hypow
  let y' : R := ⟨y, by
    show ‖j y‖ ≤ 1
    rw [hy]
    exact w.property⟩
  have hy'pow : y' ^ m = y' := Subtype.ext hypow
  have hy' : y' ∈ F.roots := by
    rw [mem_roots hF, IsRoot.def]
    exact (show (Polynomial.X ^ m - Polynomial.X : R[X]).eval y' = 0 by
      rw [eval_sub, eval_pow, eval_X, hy'pow, sub_self])
  have hy'a : f y' = i a := (congrArg red (Subtype.ext hy)).trans hwa
  exact congrArg Subtype.val
    (Multiset.inj_on_of_nodup_map hnodup y' hy' x hx (hy'a.trans hxa.symm))

private theorem finite_level_of_open_normal {B : Type*} [Field B] [PerfectField B]
    (U : OpenSubgroup (Abs B)) (hU : U.toSubgroup.Normal) :
    ∃ L : Ext B, L.toIntermediateField.fixingSubgroup = U.toSubgroup := by
  let S : ClosedSubgroup (Abs B) := ⟨U.toSubgroup, U.isClosed⟩
  let L : IntermediateField B (AlgebraicClosure B) := IntermediateField.fixedField S.toSubgroup
  have hL : L.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField S
  have hfin : FiniteDimensional B L := (InfiniteGalois.isOpen_iff_finite L).mp
    (hL.symm ▸ U.isOpen)
  have hgal : IsGalois B L := (InfiniteGalois.normal_iff_isGalois L).mp (hL.symm ▸ hU)
  exact ⟨{ toIntermediateField := L, finiteDimensional := hfin, isGalois := hgal }, hL⟩

end ResidueLifts

/-- Paper: Complete IV.1.10.3, p. 406. Every residue level occurs. -/
theorem unramified_exists (A : ClosureData D) (N : Ext k) :
    Nonempty (Unramified A N) := by
  let S := N.toIntermediateField.fixingSubgroup
  let V₀ : OpenSubgroup (Abs k) := ⟨S, N.toIntermediateField.fixingSubgroup_isOpen⟩
  let U := V₀.comap (res A).toMonoidHom (res A).continuous
  have hS : S.Normal := by
    dsimp only [S]
    rw [← N.toIntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  obtain ⟨L, hL⟩ := finite_level_of_open_normal U (hS.comap (res A).toMonoidHom)
  have hr : L.toIntermediateField.fixingSubgroup = S.comap (res A).toMonoidHom := hL
  refine ⟨⟨L, ?_, hr⟩⟩
  intro a
  constructor
  · intro ha
    let : Finite N := Module.finite_of_finite k
    let := Fintype.ofFinite N
    obtain ⟨x, z, hx, hz, hpow, huniq⟩ :=
      finite_residue_root A.emb A.red N.toIntermediateField.toSubring.subtype (⟨a, ha⟩ : N)
    refine ⟨⟨x, ?_⟩, z, hx, hz⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField, hr,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ a ha
    obtain ⟨w, hw, hw'⟩ := res_spec A σ x z hx
    have hres : A.red w = a := hw'.trans ((congrArg (res A σ) hz).trans hfix)
    exact huniq _ w hw hres (by rw [← map_pow, hpow])
  · rintro ⟨x, z, hx, hz⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup N.toIntermediateField,
      IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨σ, rfl⟩ := res_surjective A τ
    have hσ : σ ∈ L.toIntermediateField.fixingSubgroup := by
      rw [hr]
      exact hτ
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val x.property
    obtain ⟨w, hw, hw'⟩ := res_spec A σ x.val z hx
    have hwz : w = z := Subtype.ext (hw.symm.trans ((congrArg A.emb hfix).trans hx))
    exact (congrArg (res A σ) hz).symm.trans (hw'.symm.trans (hwz ▸ hz))

/-- Paper: Complete IV.1.10.3.1, p. 407. All and only the levels split by inertia
are retained on the integral space. -/
theorem unramified_iff (A : ClosureData D) (L : Ext K) :
    inertia A ≤ L.toIntermediateField.fixingSubgroup ↔
      ∃ N : Ext k, ∃ u : Unramified A N, u.field = L := by
  let r := (res A).toMonoidHom
  constructor
  · intro h
    let H₀ := L.toIntermediateField.fixingSubgroup
    let S := H₀.map r
    have hpre : S.comap r = H₀ := Subgroup.comap_map_eq_self h
    have : T2Space (Abs k) := krullTopology_t2
    have hquot : Topology.IsQuotientMap r :=
      .of_surjective_continuous (res_surjective A) (res A).continuous
    have hopen : IsOpen (S : Set (Abs k)) := hquot.isOpen_preimage.mp
      (show IsOpen ((S.comap r : Subgroup (Abs K)) : Set (Abs K)) by
        rw [hpre]
        exact L.toIntermediateField.fixingSubgroup_isOpen)
    have hnormal : H₀.Normal := by
      dsimp only [H₀]
      rw [← L.toIntermediateField.restrictNormalHom_ker]
      exact MonoidHom.normal_ker _
    obtain ⟨N, hN⟩ := finite_level_of_open_normal ⟨S, hopen⟩
      (hnormal.map r (res_surjective A))
    obtain ⟨u⟩ := unramified_exists A N
    have hfix : u.field.toIntermediateField.fixingSubgroup = H₀ := by
      rw [u.residue, show N.toIntermediateField.fixingSubgroup = S from hN]
      exact hpre
    refine ⟨N, u, FiniteGaloisIntermediateField.val_injective ?_⟩
    simpa only [H₀, InfiniteGalois.fixedField_fixingSubgroup] using
      congrArg IntermediateField.fixedField hfix
  · rintro ⟨N, u, rfl⟩
    rw [u.residue]
    exact Subgroup.ker_le_comap r _

/-- Paper: Complete IV.1.10.3, p. 406. V_M on the five spaces. The first factor
acts through the same pinned G_E, with the q-Frobenius return map of (IV.1.6.3.4).
All five are restrictions of one integral cover. -/
structure First (L : Ext E) where
  integral : Factor (Φ := p.integralFiber) ((MonoidHom.fst _ _).comp e.overV.toMulEquiv.toMonoidHom) L
  generic : Factor (Φ := p.η) ((MonoidHom.fst _ _).comp e.overK.toMulEquiv.toMonoidHom) L
  special : Factor (Φ := p.s) ((MonoidHom.fst _ _).comp e.overSpecial.toMulEquiv.toMonoidHom) L
  geometric : Factor (Φ := p.pc.fiber) e.overC.toMulEquiv.toMonoidHom L
  closed : Factor (Φ := p.pb.fiber) e.overBar.toMulEquiv.toMonoidHom L

/-- Paper: Complete IV.1.10.3, p. 406. V^K' over the generic space, with coefficient
algebra K' on every test. -/
structure GenericConstants (N : Ext K) where
  factor : Factor (Φ := p.η) ((MonoidHom.snd _ _).comp e.overK.toMulEquiv.toMonoidHom) N
  etale : Algebra.Etale K N
  coeff : letI := etale
          Constants (Q := Zη D) (RingHom.id K)
            (CommAlgCat.FiniteEtale.of K N) factor.X.cover

/-- Paper: Complete IV.1.10.3.1, p. 407. The integral and special coefficient covers.
The integral closure of V is used before restriction, k' on the special fibre. -/
structure ClosedConstants (N : Ext k) where
  u : Unramified A N
  integral : Factor (Φ := p.integralFiber) ((MonoidHom.snd _ _).comp e.overV.toMulEquiv.toMonoidHom) N
  special : Factor (Φ := p.s) ((MonoidHom.snd _ _).comp e.overSpecial.toMulEquiv.toMonoidHom) N
  etale : Algebra.Etale k N
  coeff : letI := etale
          Constants (Q := Zs D) (RingHom.id k)
            (CommAlgCat.FiniteEtale.of k N) special.X.cover

/-- Paper: Complete IV.1.10.3.1, p. 407. Table (IV.1.10.3.1) with both projections,
distinguished sheets, and the regular actions of the five indicated deck groups. -/
structure Table where
  V₁ : ∀ L : Ext E, First e L
  Vη : ∀ N : Ext K, GenericConstants e N
  V₀ : ∀ N : Ext k, ClosedConstants e N
  arith : ∀ L N, ProductLevel (V₁ L).generic (Vη N).factor
  disc : ∀ L N, ProductLevel (V₁ L).integral (V₀ N).integral
  closed : ∀ L N, ProductLevel (V₁ L).special (V₀ N).special

/-- Paper: Complete IV.1.10.3.1, p. 407. Simultaneous existence in the pinned coordinates. -/
theorem table_exists : Nonempty (Table e) := by sorry

variable {e} (T : Table e)

section FiniteDetection

open Filter FintypeCatDiscrete

variable {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}

-- Full faithfulness on equivariant maps of sheets suffices for a given family of covers.
private def Detects (Φ : C ⥤ FintypeCat.{0}) : Prop :=
  ∀ {X Y : C} (f : Φ.obj X → Φ.obj Y),
    (∀ γ : Aut Φ, ∀ x, f (γ.asIso.hom.app X x) = γ.asIso.hom.app Y (f x)) →
    ∃! u : X ⟶ Y, ∀ x, Φ.map u x = f x

-- A condition on two fibres that holds for all natural automorphisms
-- already follows from naturality on a finite collection of objects.
private theorem finite_detection {X Y : C}
    (P : (Φ.obj X → Φ.obj X) → (Φ.obj Y → Φ.obj Y) → Prop)
    (h : ∀ γ : Aut Φ, P (γ.asIso.hom.app X) (γ.asIso.hom.app Y)) :
    ∃ s : Finset C, ∀ (R : ObjectProperty C), (∀ Z ∈ s, R Z) →
      ∀ (hx : R X) (hy : R Y) (γ : Aut (R.ι ⋙ Φ)),
        P (γ.asIso.hom.app ⟨X, hx⟩) (γ.asIso.hom.app ⟨Y, hy⟩) := by
  classical
  by_contra! bad
  choose R hs hx hy γ hbad using bad
  let U := Ultrafilter.of (atTop : Filter (Finset C))
  have hev (Z : C) : ∀ᶠ s in U, R s Z :=
    ((eventually_ge_atTop ({Z} : Finset C)).mono fun s hzs ↦
      hs s Z (hzs (Finset.mem_singleton_self Z))).filter_mono (Ultrafilter.of_le _)
  have hperm (Z : C) : ∃ a : Equiv.Perm (Φ.obj Z), ∀ᶠ s in U,
      ∀ hz : R s Z, FintypeCat.equivEquivIso a = (γ s).asIso.app ⟨Z, hz⟩ := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact (hev Z).mono fun s hz ↦ ⟨FintypeCat.equivEquivIso.symm ((γ s).asIso.app ⟨Z, hz⟩),
      fun _ ↦ Equiv.apply_symm_apply _ _⟩
  choose a ha using hperm
  let b (Z : C) : Φ.obj Z ≅ Φ.obj Z := FintypeCat.equivEquivIso (a Z)
  have nat : ∀ {Z W} (f : Z ⟶ W), Φ.map f ≫ (b W).hom = (b Z).hom ≫ Φ.map f := by
    intro Z W f
    obtain ⟨s, ⟨hz, hw⟩, hz', hw'⟩ := ((hev Z |>.and (hev W)).and ((ha Z).and (ha W))).exists
    rw [show b Z = _ from hz' hz, show b W = _ from hw' hw]
    exact (γ s).asIso.hom.naturality
      (ObjectProperty.homMk (P := R s) (X := ⟨Z, hz⟩) (Y := ⟨W, hw⟩) f)
  obtain ⟨s, hx', hy'⟩ := ((ha X).and (ha Y)).exists
  have hp : P (b X).hom (b Y).hom := h (Aut.of (NatIso.ofComponents b (fun f ↦ nat f)))
  rw [show b X = _ from hx' (hx s), show b Y = _ from hy' (hy s)] at hp
  exact hbad s hp

variable {G : Type 1} [Group G] [TopologicalSpace G]
  (J : C ≌ ContAction FintypeCat.{0} G)
  (α : J.functor ⋙ forget₂ _ FintypeCat ≅ Φ)

private def stageLoop (g : G) : Aut Φ :=
  let ρ : (J.functor ⋙ forget₂ _ FintypeCat) ≅ (J.functor ⋙ forget₂ _ FintypeCat) :=
    NatIso.ofComponents (fun Z ↦ FintypeCat.equivEquivIso
      (MulAction.toPerm (β := (J.functor.obj Z).obj.V) g))
      (fun f ↦ ((J.functor.map f).hom.comm g).symm)
  Aut.of (α.symm ≪≫ ρ ≪≫ α)

include J α in
private theorem action_detects : Detects Φ := by
  intro X Y f hf
  let u : J.functor.obj X ⟶ J.functor.obj Y := ObjectProperty.homMk
    { hom := α.hom.app X ≫ FintypeCat.homMk f ≫ α.inv.app Y
      comm := fun g ↦ by
        apply FintypeCat.hom_ext
        intro x
        have h := hf (stageLoop J α g) (α.hom.app X x)
        have hx := ConcreteCategory.congr_hom (α.hom_inv_id_app X) x
        have hy (z) := ConcreteCategory.congr_hom (α.hom_inv_id_app Y) z
        change α.inv.app X (α.hom.app X x) = x at hx
        change ∀ z, α.inv.app Y (α.hom.app Y z) = z at hy
        change f (α.hom.app X (((J.functor.obj X).obj.ρ g).asHom
          (α.inv.app X (α.hom.app X x)))) =
          α.hom.app Y (((J.functor.obj Y).obj.ρ g).asHom (α.inv.app Y (f (α.hom.app X x)))) at h
        rw [hx] at h
        exact (congrArg (α.inv.app Y) h).trans (hy _) }
  have hh (v : X ⟶ Y) : (∀ x, Φ.map v x = f x) ↔ J.functor.map v = u := by
    have hv := α.hom.naturality v
    constructor
    · intro h
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      have he : Φ.map v = FintypeCat.homMk f := FintypeCat.hom_ext _ _ h
      rw [he] at hv
      exact (Iso.eq_comp_inv (α.app Y)).mpr hv
    · intro h x
      simp only [Functor.comp_map, h] at hv
      have he : α.hom.app X ≫ FintypeCat.homMk f ≫ α.inv.app Y ≫ α.hom.app Y =
          α.hom.app X ≫ Φ.map v := by
        rw [← hv]
        exact ((Category.assoc _ _ _).trans (congrArg (α.hom.app X ≫ ·)
          (Category.assoc _ _ _))).symm
      rw [α.inv_hom_id_app, Category.comp_id] at he
      exact ConcreteCategory.congr_hom ((cancel_epi (α.hom.app X)).mp he.symm) x
  exact ⟨J.functor.preimage u, (hh _).mpr (J.functor.map_preimage u), fun v h ↦
    J.functor.map_injective (((hh v).mp h).trans (J.functor.map_preimage u).symm)⟩

private theorem detects_comp {B : Type 1} [Category.{1} B] (F : B ⥤ C)
    (hF : ∀ X Y, Function.Bijective (F.map (X := X) (Y := Y)))
    (h : Detects Φ) : Detects (F ⋙ Φ) := by
  intro X Y f hf
  obtain ⟨u, hu, huniq⟩ := h (X := F.obj X) (Y := F.obj Y) f
    (fun γ ↦ hf (Aut.of (Functor.isoWhiskerLeft F γ.asIso)))
  obtain ⟨v, hv⟩ := (hF X Y).surjective u
  subst u
  exact ⟨v, hu, fun w hw ↦ (hF X Y).injective (huniq (F.map w) hw)⟩

end FiniteDetection

section LocalDetection

open IntermediateQuotient FintypeCatDiscrete

private theorem finite_stage_contains (a : Generator D) (i : Locus) (hi : i ≠ .bar)
    (s : Finset (W M (base A i))) :
    ∃ N : Level D, ∀ Y ∈ s, atStage a N M A i Y := by
  classical
  have single (Y : W M (base A i)) : ∃ N, atStage a N M A i Y := by
    cases i with
    | geom => exact (common_stage a Y Y (.inr (.inl ⟨A, rfl⟩))).imp fun _ h ↦ h.1
    | arith => exact (common_stage a Y Y (.inl rfl)).imp fun _ h ↦ h.1
    | disc =>
      let Z := (IntermediateQuotient.restrict M (reduce D)).obj Y
      exact (common_stage a Z Z (.inr (.inr rfl))).imp fun _ h ↦ h.1
    | closed => exact (common_stage a Y Y (.inr (.inr rfl))).imp fun _ h ↦ h.1
    | bar => exact (hi rfl).elim
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊤, inferInstance⟩, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert X s _ ih =>
    obtain ⟨N, hn⟩ := single X
    rcases s.eq_empty_or_nonempty with rfl | ⟨Y, hy⟩
    · exact ⟨N, fun Z hz ↦ (Finset.mem_singleton.mp hz).symm ▸ hn⟩
    obtain ⟨R, hr⟩ := ih
    obtain ⟨L, hl, hx, _⟩ := refinement a N i X Y R hn (hr Y hy)
    refine ⟨L, fun Z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    obtain ⟨L', hl', _, hz'⟩ := refinement a N i X Z R hn (hr Z hz)
    have he : L' = L := by
      cases L'
      cases L
      have h := hl'.trans hl.symm
      simp only at h
      cases h
      rfl
    exact he ▸ hz'

-- Choose the stage after extracting the finite set that forces equivariance.
-- This avoids needing to extend arbitrary automorphisms of a stage to the whole fibre.
private theorem discrete_detects (p : Points M A) (i : Locus) (hi : i ≠ .bar) :
    Detects (fiber (point p i)) := by
  classical
  intro X Y f hf
  obtain ⟨s, hs⟩ := finite_detection (Φ := fiber (point p i)) (X := X) (Y := Y)
    (fun u v ↦ ∀ x, f (u x) = v (f x)) hf
  obtain ⟨a⟩ := generator_nonempty D
  obtain ⟨N, hn⟩ := finite_stage_contains a i hi (insert X (insert Y s))
  let R := atStage a N M A i
  have hx : R X := hn X (Finset.mem_insert_self _ _)
  have hy : R Y := hn Y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨J, ⟨α⟩⟩ := finitestage a N p i hi
  obtain ⟨u, hu, huniq⟩ := action_detects J α (X := ⟨X, hx⟩) (Y := ⟨Y, hy⟩) f
    (hs R (fun Z hz ↦ hn Z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))) hx hy)
  exact ⟨u.hom, hu, fun v hv ↦ congrArg (fun w ↦ R.ι.map w)
    (huniq (ObjectProperty.homMk v) hv)⟩

private theorem local_detects (p : Points M A) (i : Locus) (hi : i ≠ .bar)
    (hb : MainBase (base A i)) : Detects (point p i).fiber := by
  refine detects_comp (right M (base A i)) ?_ (discrete_detects p i hi)
  intro X Y
  have h := dense_morphisms hb X Y
  constructor
  · intro u v huv
    exact h.injective (Cover.Hom.ext (congrArg W.Hom.app huv))
  · intro u
    obtain ⟨v, hv⟩ := h.surjective ⟨u.app, u.natural⟩
    exact ⟨v, W.Hom.ext (congrArg Cover.Hom.app hv)⟩

end LocalDetection

section RegularSystems

open FintypeCatDiscrete
open scoped CategoryTheory.PreGaloisCategory

variable {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}

private theorem map_ext_of_detects (h : Detects Φ) {X Y : C} {u v : X ⟶ Y}
    (hu : ∀ x, Φ.map u x = Φ.map v x) : u = v :=
  (h (X := X) (Y := Y) (Φ.map v)
    (fun γ x ↦ (PreGaloisCategory.mulAction_naturality Φ γ v x).symm)).unique hu (fun _ ↦ rfl)

private theorem pointed_map_of_stabilizer (h : Detects Φ) {X : Pointed Φ}
    {G : Type} [Group G] {q : Aut Φ →* G} (R : Regular X q) {Y : C} (y : Φ.obj Y)
    (hk : q.ker ≤ MulAction.stabilizer (Aut Φ) y) :
    ∃ u : X.cover ⟶ Y, Φ.map u X.sheet = y := by
  choose t ht using R.transitive
  have eq (x : Φ.obj X.cover) (γ : Aut Φ) (hx : γ • X.sheet = x) : t x • y = γ • y := by
    have ht' : q (t x) = R.label x := by
      exact ((congrArg R.label (ht x)).symm.trans
        ((R.action _ _).trans (by rw [R.marked, mul_one]))).symm
    have hg : q γ = R.label x := by
      rw [← hx]
      exact ((R.action γ _).trans (by rw [R.marked, mul_one])).symm
    have hm : γ⁻¹ * t x ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ht', hg, inv_mul_cancel]
    have hy : (γ⁻¹ * t x) • y = y := hk hm
    rw [mul_smul] at hy
    exact inv_smul_eq_iff.mp hy
  obtain ⟨u, hu⟩ := (h (X := X.cover) (Y := Y) (fun x ↦ t x • y)
    (fun γ x ↦ (eq _ (γ * t x) ((mul_smul _ _ _).trans
      (congrArg (γ • ·) (ht x)))).trans
      (mul_smul _ _ _))).exists
  exact ⟨u, (hu _).trans ((eq _ 1 (one_smul _ _)).trans (one_smul _ _))⟩

private theorem represents_of_cofinal (h : Detects Φ) {I : Type} {X : I → Pointed Φ}
    {G : I → Type} [∀ i, Group (G i)] {q : ∀ i, Aut Φ →* G i}
    (R : ∀ i, Regular (X i) (q i))
    (hc : ∀ U : OpenSubgroup (Aut Φ), ∃ i, (q i).ker ≤ U.toSubgroup) :
    Represents X := by
  let stab {Y : C} (y : Φ.obj Y) : OpenSubgroup (Aut Φ) :=
    ⟨MulAction.stabilizer (Aut Φ) y, stabilizer_isOpen _ _⟩
  refine ⟨(hc ⊤).nonempty, fun i j ↦ ?_, fun i Y u v huv ↦ ?_, fun Y y ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hc (stab (X i).sheet ⊓ stab (X j).sheet)
    obtain ⟨u, hu⟩ := pointed_map_of_stabilizer h (R l) (X i).sheet (fun _ hx ↦ (hl hx).1)
    obtain ⟨v, hv⟩ := pointed_map_of_stabilizer h (R l) (X j).sheet (fun _ hx ↦ (hl hx).2)
    exact ⟨l, u, v, hu, hv⟩
  · apply map_ext_of_detects h
    intro x
    obtain ⟨γ, rfl⟩ := (R i).transitive x
    exact (PreGaloisCategory.mulAction_naturality Φ γ u _).symm.trans
      ((congrArg (γ • ·) huv).trans (PreGaloisCategory.mulAction_naturality Φ γ v _))
  · obtain ⟨i, hi⟩ := hc (stab y)
    exact ⟨i, pointed_map_of_stabilizer h (R i) y hi⟩

private theorem restrict_ker {B : Type} [Field B] (L : Ext B) (σ : Abs B) :
    AlgEquiv.restrictNormalHom L σ = 1 ↔ σ ∈ L.toIntermediateField.fixingSubgroup := by
  rw [← L.toIntermediateField.restrictNormalHom_ker]
  exact Iff.rfl

private theorem field_represents {B : Type} [Field B] (h : Detects Φ)
    (π : Aut Φ ≃ₜ* Abs B) (X : ∀ L : Ext B, Factor π.toMulEquiv.toMonoidHom L) :
    Represents (fun L ↦ (X L).X) := by
  apply represents_of_cofinal h (fun L ↦ (X L).regular)
  intro U
  obtain ⟨L, hL⟩ := fixing_subgroup_basis (B := B)
    ((U.isOpen.preimage π.symm.continuous).mem_nhds
      (show π.symm 1 ∈ U by rw [map_one]; exact U.one_mem))
  refine ⟨L, fun γ hγ ↦ ?_⟩
  have hg : π.symm (π γ) ∈ U := hL ((restrict_ker L (π γ)).mp hγ)
  rwa [π.symm_apply_apply] at hg

end RegularSystems

/-- Paper: Complete IV.1.10.3.1, p. 407. The system over C. -/
theorem universal_C : Represents (fun L ↦ (T.V₁ L).geometric.X) := by
  exact field_represents (local_detects p .geom (by intro h; cases h) (.inr (.inr ⟨A, rfl⟩)))
    e.overC (fun L ↦ (T.V₁ L).geometric)

/-- Paper: Complete IV.1.10.3.1, p. 407. The geometric special system. -/
theorem universal_bar : Represents (fun L ↦ (T.V₁ L).closed.X) := by sorry

section ProductSystems

variable {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}

private theorem product_represents {B R : Type} [Field B] [Field R] (h : Detects Φ)
    (π : Aut Φ ≃ₜ* (Abs B) × (Abs R))
    {X : ∀ L : Ext B, Factor ((MonoidHom.fst _ _).comp π.toMulEquiv.toMonoidHom) L}
    {Y : ∀ N : Ext R, Factor ((MonoidHom.snd _ _).comp π.toMulEquiv.toMonoidHom) N}
    (Z : ∀ L N, ProductLevel (X L) (Y N)) :
    Represents (fun i : (Ext B) × (Ext R) ↦ (Z i.1 i.2).level) := by
  apply represents_of_cofinal h (fun i ↦ (Z i.1 i.2).regular)
  intro U
  let W : OpenSubgroup ((Abs B) × (Abs R)) :=
    ⟨U.toSubgroup.comap π.symm.toMulEquiv.toMonoidHom, U.isOpen.preimage π.symm.continuous⟩
  obtain ⟨L, N, hW⟩ := product_cofinal W
  refine ⟨(L, N), fun γ hγ ↦ ?_⟩
  have hg : π.symm (π γ) ∈ U := hW (show π γ ∈
      L.toIntermediateField.fixingSubgroup.prod N.toIntermediateField.fixingSubgroup from
    ⟨(restrict_ker L _).mp (congrArg Prod.fst (MonoidHom.mem_ker.mp hγ)),
     (restrict_ker N _).mp (congrArg Prod.snd (MonoidHom.mem_ker.mp hγ))⟩)
  rwa [π.symm_apply_apply] at hg

end ProductSystems

/-- Paper: Complete IV.1.10.3.1, p. 407. The arithmetic generic system. -/
theorem universal_eta :
    Represents (fun i : (Ext E) × (Ext K) ↦ (T.arith i.1 i.2).level) := by
  exact product_represents (local_detects p .arith (by intro h; cases h) (.inr (.inl rfl)))
    e.overK (X := fun L ↦ (T.V₁ L).generic) (Y := fun N ↦ (T.Vη N).factor) T.arith

/-- Paper: Complete IV.1.10.3.1, p. 407. The integral system. -/
theorem universal_integral :
    Represents (fun i : (Ext E) × (Ext k) ↦ (T.disc i.1 i.2).level) := by
  exact product_represents (local_detects p .disc (by intro h; cases h) (.inl rfl))
    e.overV (X := fun L ↦ (T.V₁ L).integral) (Y := fun N ↦ (T.V₀ N).integral) T.disc

section SpecialDetection

variable {C : Type 1} [Category.{1} C] {Φ Ψ : C ⥤ FintypeCat.{0}}

private theorem detects_iso (α : Φ ≅ Ψ) (h : Detects Φ) : Detects Ψ := by
  intro X Y f hf
  let g : Φ.obj X → Φ.obj Y := fun x ↦ α.inv.app Y (f (α.hom.app X x))
  have inv (Z : C) (x : Φ.obj Z) : α.inv.app Z (α.hom.app Z x) = x :=
    ConcreteCategory.congr_hom (α.hom_inv_id_app Z) x
  have hom (Z : C) (x : Ψ.obj Z) : α.hom.app Z (α.inv.app Z x) = x :=
    ConcreteCategory.congr_hom (α.inv_hom_id_app Z) x
  have hg (γ : Aut Φ) (x : Φ.obj X) : g (γ.asIso.hom.app X x) = γ.asIso.hom.app Y (g x) := by
    have he : f (α.hom.app X (γ.asIso.hom.app X (α.inv.app X (α.hom.app X x)))) =
        α.hom.app Y (γ.asIso.hom.app Y (g x)) :=
      hf (Aut.of (α.symm ≪≫ γ.asIso ≪≫ α)) (α.hom.app X x)
    rw [inv] at he
    exact (congrArg (α.inv.app Y) he).trans (inv _ _)
  obtain ⟨u, hu, hu'⟩ := h (X := X) (Y := Y) g hg
  refine ⟨u, fun x ↦ ?_, fun v hv ↦ hu' v fun x ↦ ?_⟩
  · have he : Ψ.map u x = α.hom.app Y (Φ.map u (α.inv.app X x)) :=
      (congrArg (Ψ.map u) (hom _ x)).symm.trans
        (ConcreteCategory.congr_hom (α.hom.naturality u).symm _)
    rw [he, hu]
    dsimp only [g]
    rw [hom, hom]
  · exact (congrArg (Φ.map v) (inv _ x)).symm.trans
      ((ConcreteCategory.congr_hom (α.inv.naturality v).symm _).trans
        (congrArg (α.inv.app Y) (hv _)))

private theorem detects_essential {B : Type 1} [Category.{1} B] (F : B ⥤ C)
    [F.IsEquivalence] (h : Detects (F ⋙ Φ)) : Detects Φ := by
  let equiv := F.asEquivalence
  intro X Y f hf
  let α := Functor.isoWhiskerRight equiv.counitIso Φ ≪≫ Φ.leftUnitor
  exact detects_iso α
    (detects_comp equiv.inverse (Functor.FullyFaithful.ofFullyFaithful equiv.inverse).map_bijective h)
    (X := X) (Y := Y) f hf

private theorem special_detects (p : Points M A) : Detects p.s := by
  let _ := germs D M
  intro X Y f hf
  exact detects_essential (Φ := p.s) ((sToV D).restrict M)
    (local_detects p .disc (by intro h; cases h) (.inl rfl)) (X := X) (Y := Y) f hf

end SpecialDetection

/-- Paper: Complete IV.1.10.3.1, p. 407. The arithmetic special system. -/
theorem universal_special :
    Represents (fun i : (Ext E) × (Ext k) ↦ (T.closed i.1 i.2).level) := by
  exact product_represents (special_detects p)
    e.overSpecial (X := fun L ↦ (T.V₁ L).special) (Y := fun N ↦ (T.V₀ N).special) T.closed

section PointedRestriction

variable {C B : Type 1} [Category.{1} C] [Category.{1} B]
    {Φ : C ⥤ FintypeCat.{0}} {Ψ : B ⥤ FintypeCat.{0}}

private theorem lift_sheet_iso (h : Detects Φ) {X Y : C}
    (f : Φ.obj X ≃ Φ.obj Y)
    (hf : ∀ γ : Aut Φ, ∀ x, f (γ.asIso.hom.app X x) = γ.asIso.hom.app Y (f x)) :
    ∃ u : X ≅ Y, ∀ x, Φ.map u.hom x = f x := by
  obtain ⟨u, hu⟩ := (h (X := X) (Y := Y) f hf).exists
  obtain ⟨v, hv⟩ := (h (X := Y) (Y := X) f.symm fun γ y ↦ f.injective (by
    rw [Equiv.apply_symm_apply, hf, Equiv.apply_symm_apply])).exists
  have huv : u ≫ v = 𝟙 X := by
    apply map_ext_of_detects h
    intro x
    rw [Φ.map_comp, Φ.map_id]
    exact (hv _).trans ((congrArg f.symm (hu _)).trans (f.symm_apply_apply x))
  have hvu : v ≫ u = 𝟙 Y := by
    apply map_ext_of_detects h
    intro y
    rw [Φ.map_comp, Φ.map_id]
    exact (hu _).trans ((congrArg f (hv _)).trans (f.apply_symm_apply y))
  exact ⟨⟨u, v, huv, hvu⟩, hu⟩

private theorem pointed_restriction (h : Detects Φ) (F : B ⥤ C) (α : Ψ ≅ F ⋙ Φ)
    {X : Pointed Ψ} {Y : Pointed Φ} {G J : Type} [Group G] [Group J]
    {q : Aut Ψ →* G} {r : Aut Φ →* J} (R : Regular X q) (S : Regular Y r)
    (a : G ≃* J) (ha : ∀ γ, a (q (induced F α γ)) = r γ) :
    ∃ u : F.obj X.cover ≅ Y.cover,
      Φ.map u.hom (α.hom.app X.cover X.sheet) = Y.sheet := by
  let l : Φ.obj (F.obj X.cover) ≃ Ψ.obj X.cover :=
    FintypeCat.equivEquivIso.symm (α.symm.app X.cover)
  have hl (γ : Aut Φ) (x : Φ.obj (F.obj X.cover)) :
      l (γ.asIso.hom.app _ x) = (induced F α γ).asIso.hom.app X.cover (l x) := by
    rw [induced_apply]
    exact congrArg (fun t ↦ l (γ.asIso.hom.app (F.obj X.cover) t))
      (ConcreteCategory.congr_hom (α.inv_hom_id_app X.cover) x).symm
  let f := l.trans (R.label.trans (a.toEquiv.trans S.label.symm))
  have hf (x) : S.label (f x) = a (R.label (l x)) := S.label.apply_symm_apply _
  obtain ⟨u, hu⟩ := lift_sheet_iso h (X := F.obj X.cover) (Y := Y.cover) f
    (fun γ x ↦ S.label.injective (by rw [hf, hl, R.action, map_mul, ha, S.action, hf]))
  refine ⟨u, S.label.injective ?_⟩
  have hm : l (α.hom.app X.cover X.sheet) = X.sheet :=
    ConcreteCategory.congr_hom (α.hom_inv_id_app X.cover) X.sheet
  rw [hu, hf, hm, R.marked, map_one, S.marked]

end PointedRestriction

section SpecialCoordinates

private theorem overSpecial_apply (e : Pinned p) (γ : Aut p.s) :
    e.overSpecial γ = e.overV (p.fromS γ) :=
  congrArg e.overV (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS
    p.fromS.continuous p.fromS_bijective) γ)

end SpecialCoordinates

/-- Paper: Complete IV.1.10.3.1, p. 407. The unramified levels specialize on the
coefficient factor by reduction to k', leaving the first factor unchanged. -/
theorem local_specialization (L : Ext E) (N : Ext k) :
    ∃ f : ((sToV D).restrict M).obj (T.disc L N).level.cover ≅ (T.closed L N).level.cover,
      p.s.map f.hom (T.disc L N).level.sheet = (T.closed L N).level.sheet := by
  refine pointed_restriction (special_detects p) ((sToV D).restrict M)
    (Iso.refl p.integralFiber) (T.disc L N).regular (T.closed L N).regular
    (MulEquiv.refl _) (fun γ ↦ ?_)
  exact congrArg (fun x : (Abs E) × (Abs k) ↦
    (AlgEquiv.restrictNormalHom L x.1, AlgEquiv.restrictNormalHom N x.2))
    (overSpecial_apply e γ).symm

section ResidueEquivalence

private theorem residue_equiv {N : Ext k} (u : Unramified A N) :
    ∃ a : Gal(N/k) ≃* Gal(u.field/K), ∀ γ : Abs K,
      a (AlgEquiv.restrictNormalHom N (res A γ)) =
        AlgEquiv.restrictNormalHom u.field γ := by
  let f : (Abs K) →* Gal(N/k) := (AlgEquiv.restrictNormalHom N).comp (res A).toMonoidHom
  let r : (Abs K) →* Gal(u.field/K) := AlgEquiv.restrictNormalHom u.field
  have hf : Function.Surjective f :=
    (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k)).comp (res_surjective A)
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  have h : f.ker = r.ker := by
    ext γ
    exact (restrict_ker N (res A γ)).trans ((Subgroup.ext_iff.mp u.residue γ).symm.trans
      (restrict_ker u.field γ).symm)
  let l := QuotientGroup.liftEquiv f.ker hf rfl
  let m := QuotientGroup.liftEquiv f.ker hr h
  exact ⟨l.symm.trans m, fun γ ↦ congrArg m (l.symm_apply_apply (QuotientGroup.mk γ))⟩

end ResidueEquivalence

section IntegralResidue

open Algebra.TensorProduct

-- Nakayama kills the module of differentials once it vanishes on the closed fibre.
private theorem etale_of_special_field {R S l : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [Field l] [Algebra (IsLocalRing.ResidueField R) l]
    [Algebra.IsSeparable (IsLocalRing.ResidueField R) l]
    (a : IsLocalRing.ResidueField R ⊗[R] S ≃ₐ[IsLocalRing.ResidueField R] l) :
    Algebra.Etale R S := by
  let κ := IsLocalRing.ResidueField R
  have : Algebra.FormallyEtale κ l := Algebra.FormallyEtale.of_isSeparable κ l
  have : Algebra.FormallyEtale κ (κ ⊗[R] S) := Algebra.FormallyEtale.of_equiv a.symm
  have : Algebra.FormallyUnramified R S := by
    constructor
    let _ : Algebra S (κ ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    have : Module.Finite R (KaehlerDifferential R S) := Module.Finite.trans S _
    exact (IsLocalRing.subsingleton_tensorProduct (R := R)).mp
      (KaehlerDifferential.tensorKaehlerEquivBase R κ S (κ ⊗[R] S)).subsingleton
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

-- Uniqueness of the finite-field root forces its lift into the prescribed fixed field.
private theorem integral_residue_map {N : Ext k} (u : Unramified A N) :
    letI : Algebra V u.field := ((algebraMap K u.field).comp (algebraMap V K)).toAlgebra
    ∃ r : integralClosure V u.field →+* N, Function.Surjective r ∧
      ∀ v : V, r (algebraMap V _ v) = algebraMap k N (IsLocalRing.residue V v) := by
  let : Algebra V u.field := ((algebraMap K u.field).comp (algebraMap V K)).toAlgebra
  let J := integralClosure V u.field
  let j := A.emb.comp u.field.val.toRingHom
  have hj : (algebraMap (normedFieldPlus A.C) A.C).comp A.integers =
      j.comp (algebraMap V u.field) := by
    refine RingHom.ext fun v ↦ ?_
    exact (RingHom.congr_fun A.over v).trans
      ((RingHom.congr_fun A.extendsK (v : K)).symm.trans
        (congrArg A.emb (IntermediateField.coe_algebraMap_apply u.field.toIntermediateField _).symm))
  let w : J →+* normedFieldPlus A.C := (j.comp J.val.toRingHom).codRestrict _ fun x ↦
    normedFieldPlus_isIntegrallyClosed _ _ (IsIntegral.map_of_comp_eq A.integers j hj x.property)
  let r : J →+* N := (A.red.comp w).codRestrict N.toIntermediateField.toSubring fun x ↦
    (u.reduction _).mpr ⟨x.val, w x, rfl, rfl⟩
  refine ⟨r, fun y ↦ ?_, fun v ↦ ?_⟩
  · let : Finite N := Module.finite_of_finite k
    let := Fintype.ofFinite N
    obtain ⟨x, z, hx, hz, hp, hu⟩ :=
      finite_residue_root A.emb A.red N.toIntermediateField.toSubring.subtype y
    have hm : x ∈ u.field.toIntermediateField := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup u.field.toIntermediateField, u.residue,
        IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨t, ht, ht'⟩ := res_spec A σ x z hx
      exact hu _ t ht (ht'.trans ((congrArg (res A σ) hz).trans
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ y.val y.property)))
        (by rw [← map_pow, hp])
    have hi : IsIntegral V (⟨x, hm⟩ : u.field) := by
      refine ⟨Polynomial.X ^ Fintype.card N - Polynomial.X,
        Polynomial.monic_X_pow_sub ?_, ?_⟩
      · rw [Polynomial.degree_X]
        exact_mod_cast (Fintype.one_lt_card (α := N))
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, sub_eq_zero]
        exact Subtype.ext hp
    let b : J := ⟨⟨x, hm⟩, hi⟩
    exact ⟨b, Subtype.ext ((congrArg A.red (show w b = z from Subtype.ext hx)).trans hz)⟩
  · have hw : w (algebraMap V J v) = A.integers v := Subtype.ext (RingHom.congr_fun hj v).symm
    exact Subtype.ext (((congrArg A.red hw).trans (RingHom.congr_fun A.residue v)).trans
      (IntermediateField.coe_algebraMap_apply N.toIntermediateField _).symm)

-- Surjectivity and equality of the two degrees identify the entire special fibre.
private theorem residue_base_change {R B L N : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [IsLocalRing R] [Field B] [Algebra R B] [IsFractionRing R B]
    [Field L] [Algebra B L] [FiniteDimensional B L] [Algebra.IsSeparable B L]
    [Algebra R L] [IsScalarTower R B L]
    [Field N] [Algebra (IsLocalRing.ResidueField R) N]
    [FiniteDimensional (IsLocalRing.ResidueField R) N]
    [Algebra.IsSeparable (IsLocalRing.ResidueField R) N]
    (hd : Module.finrank B L = Module.finrank (IsLocalRing.ResidueField R) N)
    (r : integralClosure R L →+* N) (hr : Function.Surjective r)
    (hb : ∀ v : R, r (algebraMap R _ v) =
      algebraMap (IsLocalRing.ResidueField R) N (IsLocalRing.residue R v)) :
    let J := integralClosure R L
    Module.Finite R J ∧ Algebra.Etale R J ∧
      Nonempty (IsLocalRing.ResidueField R ⊗[R] J ≃ₐ[IsLocalRing.ResidueField R] N) := by
  intro J
  let κ := IsLocalRing.ResidueField R
  have ht : Module.IsTorsionFree R L := .trans_faithfulSMul R B L
  have hfin : Module.Finite R J := IsIntegralClosure.finite R B L J
  have hfree : Module.Free R J := IsIntegralClosure.module_free R B L J
  have he : Module.finrank κ (κ ⊗[R] J) = Module.finrank κ N :=
    Module.finrank_baseChange.trans ((IsIntegralClosure.rank R B L J).trans hd)
  let : Algebra R N := ((algebraMap κ N).comp (IsLocalRing.residue R)).toAlgebra
  have : IsScalarTower R κ N := IsScalarTower.of_algebraMap_eq' rfl
  let g₀ : J →ₐ[R] N := { r with commutes' := hb }
  let f : κ ⊗[R] J →ₐ[κ] N := Algebra.TensorProduct.lift (Algebra.ofId κ N) g₀
    (fun _ _ ↦ Commute.all _ _)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hr y
    refine ⟨1 ⊗ₜ[R] x, ?_⟩
    dsimp only [f]
    rw [lift_tmul, map_one, one_mul]
    rfl
  let b := AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := f.toLinearMap)).mpr hs, hs⟩
  exact ⟨hfin, etale_of_special_field b, ⟨b⟩⟩

private theorem integral_residue_equiv {N : Ext k} (u : Unramified A N) :
    letI : Algebra V u.field := ((algebraMap K u.field).comp (algebraMap V K)).toAlgebra
    let J := integralClosure V u.field
    Module.Finite V J ∧ Algebra.Etale V J ∧ Nonempty (k ⊗[V] J ≃ₐ[k] N) := by
  let : Algebra V u.field := ((algebraMap K u.field).comp (algebraMap V K)).toAlgebra
  have : IsScalarTower V K u.field := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨a, _⟩ := residue_equiv u
  obtain ⟨r, hr, hb⟩ := integral_residue_map u
  exact residue_base_change (B := K) (L := u.field) (N := N)
    ((IsGalois.card_aut_eq_finrank K u.field).symm.trans
      ((Nat.card_congr a.symm.toEquiv).trans (IsGalois.card_aut_eq_finrank k N))) r hr hb

end IntegralResidue

section IntegralConstants

-- The public constants_exist takes a field. Use the same tensor family as
-- LocalCompletionCoefficients over the valuation ring before reduction.
variable {Q : Presentation D}

open Algebra.TensorProduct

private theorem tensorRingHom_ext {R B C S : Type*} [CommRing R] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R B] [Algebra R C]
    {f h : B ⊗[R] C →+* S}
    (heq : ∀ b t, f (b ⊗ₜ[R] t) = h (b ⊗ₜ[R] t)) : f = h := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b t => exact heq b t
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[reducible] private def constantFamily {R : Type} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{0} R) : Family M Q where
  alg U :=
    letI := (U.coeff.comp l).toAlgebra
    CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[R] T.obj)
  pull {U W} f :=
    letI := (U.coeff.comp l).toAlgebra
    letI := (W.coeff.comp l).toAlgebra
    mapRingHom (RingHom.id R) f.φ.toRingHom (RingHom.id T.obj)
      (congrArg (fun ψ : Q.base.R →+* W.test.carrier ↦ ψ.comp l) f.coeff) rfl

private theorem constantFamily_pull_tmul {R : Type} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{0} R) {U W : X M Q.base}
    (f : LocalCompletion.Arrow Q U W) (b : U.test.carrier) (t : T.obj) :
    letI := (U.coeff.comp l).toAlgebra
    letI := (W.coeff.comp l).toAlgebra
    (constantFamily l T).pull f (b ⊗ₜ[R] t) = f.φ.toRingHom b ⊗ₜ[R] t := by
  let _ := (U.coeff.comp l).toAlgebra
  let _ := (W.coeff.comp l).toAlgebra
  exact mapRingHom_tmul (RingHom.id R) f.φ.toRingHom (RingHom.id T.obj)
    (congrArg (fun ψ : Q.base.R →+* W.test.carrier ↦ ψ.comp l) f.coeff) rfl b t

private theorem constantFamily_cartesian {R : Type} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{0} R) {U W : X M Q.base} (f : LocalCompletion.Arrow Q U W) :
    Cartesian (R := (constantFamily l T).alg U) (S := (constantFamily l T).alg W)
      f ((constantFamily l T).pull f) := by
  let _ := (U.coeff.comp l).toAlgebra
  let _ := (W.coeff.comp l).toAlgebra
  let _ := f.φ.toRingHom.toAlgebra
  let _ : IsScalarTower R U.test.carrier W.test.carrier :=
    IsScalarTower.of_algebraMap_eq'
      (congrArg (fun ψ : Q.base.R →+* W.test.carrier ↦ ψ.comp l) f.coeff).symm
  refine ⟨cancelBaseChange R U.test.carrier W.test.carrier W.test.carrier T.obj, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      rw [cancelBaseChange_tmul, constantFamily_pull_tmul, Algebra.smul_def, mul_one]
      rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

private theorem constantFamily_continuous {R : Type} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{0} R) :
    (constantFamily (M := M) l T).ContinuousAction := by
  intro U S z
  let _ := (U.coeff.comp l).toAlgebra
  let _ : TopologicalSpace (U.test.carrier ⊗[R] T.obj) :=
    moduleTopology U.test.carrier (U.test.carrier ⊗[R] T.obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier (U.test.carrier ⊗[R] T.obj)
  let _ := ModuleTopology.continuousSMul U.test.carrier (U.test.carrier ⊗[R] T.obj)
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
      have h := (S.continuous b).smul
        (continuous_const (y := (1 : U.test.carrier) ⊗ₜ[R] t))
      refine h.congr fun a ↦ ?_
      calc
        _ = (S.act a).φ.toRingHom b ⊗ₜ[R] t := by
          exact (TensorProduct.smul_tmul' _ (1 : U.test.carrier) t).trans
            (congrArg (fun s ↦ s ⊗ₜ[R] t) (mul_one _))
        _ = _ := (constantFamily_pull_tmul l T (S.act a) b t).symm
  | add x y hx hy =>
      exact (hx.add hy).congr fun a ↦ (map_add ((constantFamily l T).pull (S.act a)) x y).symm

@[reducible] private def constantCover {R : Type} [CommRing R] (l : R →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{0} R) : Cover M Q where
  toFamily := constantFamily l T
  descent :=
    { cartesian := constantFamily_cartesian l T
      identity := by
        intro U f _ hφ
        let _ := (U.coeff.comp l).toAlgebra
        apply tensorRingHom_ext
        intro b t
        rw [constantFamily_pull_tmul, hφ]
        rfl
      composition := by
        intro U W Z f h j _ hφ
        let _ := (U.coeff.comp l).toAlgebra
        let _ := (W.coeff.comp l).toAlgebra
        let _ := (Z.coeff.comp l).toAlgebra
        apply tensorRingHom_ext
        intro b t
        rw [RingHom.comp_apply, constantFamily_pull_tmul, constantFamily_pull_tmul,
          constantFamily_pull_tmul, hφ]
        rfl
      continuous := constantFamily_continuous l T }

private theorem cartesian_algebraMap {U W : X M Q.base} (Y : Cover M Q)
    (f : LocalCompletion.Arrow Q U W) (a : U.test.carrier) :
    Y.pull f (algebraMap _ _ a) = algebraMap W.test.carrier (Y.alg W).obj (f.φ.toRingHom a) := by
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  rw [← he]
  calc
    _ = e ((a • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : W.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one a)).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact e.commutes (f.φ.toRingHom a)

private theorem cover_iso_of_natural {Y Z' : Cover M Q}
    (b : ∀ U : X M Q.base, (Y.alg U).obj ≃ₐ[U.test.carrier] (Z'.alg U).obj)
    (h : ∀ {U W} (f : LocalCompletion.Arrow Q U W) x,
      b W (Y.pull f x) = Z'.pull f (b U x)) : Nonempty (Z' ≅ Y) := by
  let u : Z' ⟶ Y := ⟨fun U ↦ (b U).toAlgHom, h⟩
  let v : Y ⟶ Z' := ⟨fun U ↦ (b U).symm.toAlgHom, by
    intro U W f x
    apply (b W).injective
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, h, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply]⟩
  exact ⟨⟨u, v, Cover.Hom.ext (funext fun U ↦ AlgHom.ext (b U).apply_symm_apply),
    Cover.Hom.ext (funext fun U ↦ AlgHom.ext (b U).symm_apply_apply)⟩⟩

variable {R L : Type} [CommRing R] [Field L] [Algebra R L]
    (l : L →+* Q.base.R) (J : CommAlgCat.FiniteEtale.{0} R)
    {N : CommAlgCat.FiniteEtale.{0} L} (a : L ⊗[R] J.obj ≃ₐ[L] N.obj)
    {Y : Cover M Q} (s : Constants l N Y)

private theorem reduced_tensor (U : X M Q.base) :
    letI := (U.coeff.comp (l.comp (algebraMap R L))).toAlgebra
    ∃ b : U.test.carrier ⊗[R] J.obj ≃ₐ[U.test.carrier] (Y.alg U).obj,
      ∀ (x : U.test.carrier) (t : J.obj), b (x ⊗ₜ[R] t) =
        algebraMap U.test.carrier (Y.alg U).obj x * s.inc U (a (1 ⊗ₜ[R] t)) := by
  let _ := (U.coeff.comp (l.comp (algebraMap R L))).toAlgebra
  let _ := (U.coeff.comp l).toAlgebra
  let _ : IsScalarTower R L U.test.carrier := .of_algebraMap_eq' rfl
  obtain ⟨b, hb⟩ := s.baseChange U
  refine ⟨(cancelBaseChange R L U.test.carrier U.test.carrier J.obj).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl a).trans b), fun x t ↦ ?_⟩
  rw [AlgEquiv.trans_apply, cancelBaseChange_symm_tmul, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, ← hb, ← b.commutes,
    ← map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]
  rfl

-- Cancelling the intermediate base change identifies the two covers on every test.
include a s in
private theorem constant_reduction :
    Nonempty (Y ≅ constantCover (l.comp (algebraMap R L)) J) := by
  choose b hb using reduced_tensor l J a s
  refine cover_iso_of_natural (Y := constantCover (l.comp (algebraMap R L)) J) b ?_
  intro U U' f z
  let _ := (U.coeff.comp (l.comp (algebraMap R L))).toAlgebra
  let _ := (U'.coeff.comp (l.comp (algebraMap R L))).toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul x t =>
    rw [constantFamily_pull_tmul, hb, hb, map_mul, cartesian_algebraMap]
    exact congrArg (_ * ·) (RingHom.congr_fun (s.natural f) _).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem integral_evaluation (J : CommAlgCat.FiniteEtale.{0} V)
    {Y : Cover M (Z D)} (a : Y ≅ constantCover (RingHom.id V) J)
    (U : X M (LocalCompletion.integral D)) :
    letI : Algebra V U.test.carrier := U.toV.toAlgebra
    Nonempty (U.test.carrier ⊗[V] J.obj ≃ₐ[U.test.carrier] (Y.alg U).obj) := by
  rw [← U.comm]
  let W : Cover M (Z D) := constantCover (RingHom.id V) J
  exact ⟨AlgEquiv.ofAlgHom (a.hom.app U) (a.inv.app U)
    (congrArg (fun f : Y ⟶ Y ↦ f.app U) a.hom_inv_id)
    (congrArg (fun f : W ⟶ W ↦ f.app U) a.inv_hom_id)⟩

end IntegralConstants

section

variable (e)

/-- Paper: Complete IV.1.10.3, p. 406. The coefficient factor on an integral test uses
the integers of the unramified extension. -/
theorem integral_coefficients {N : Ext k}
    (Z₀ : ClosedConstants e N) (U : X M (LocalCompletion.integral D)) :
    letI : Algebra V Z₀.u.field :=
      ((algebraMap K Z₀.u.field).comp (algebraMap V K)).toAlgebra
    letI : Algebra V U.test.carrier := U.toV.toAlgebra
    Nonempty (U.test.carrier ⊗[V] (integralClosure V Z₀.u.field) ≃ₐ[U.test.carrier]
      (Z₀.integral.X.cover.alg U).obj) := by
  let : Algebra V Z₀.u.field :=
    ((algebraMap K Z₀.u.field).comp (algebraMap V K)).toAlgebra
  obtain ⟨hfin, het, ⟨a⟩⟩ := integral_residue_equiv Z₀.u
  let J := CommAlgCat.FiniteEtale.of V (integralClosure V Z₀.u.field)
  let _ := Z₀.etale
  obtain ⟨b⟩ := constant_reduction (Q := Zs D) (RingHom.id k) J
    (N := CommAlgCat.FiniteEtale.of k N) a Z₀.coeff
  let R := (sToV D).restrict M
  have : R.IsEquivalence := germs D M
  obtain ⟨i, _⟩ := pointed_restriction (Φ := p.s) (Ψ := p.integralFiber)
    (special_detects p) R (Iso.refl p.integralFiber)
    Z₀.integral.regular Z₀.special.regular (MulEquiv.refl _)
    (fun γ ↦ congrArg (AlgEquiv.restrictNormalHom N : (Abs k) →* Gal(N/k))
      (congrArg Prod.snd (overSpecial_apply e γ).symm))
  exact integral_evaluation J (Y := Z₀.integral.X.cover) (R.preimageIso (i ≪≫ b)) U

end

/-- Paper: Complete IV.1.10.3.1, p. 407. Restriction selects the unramified levels. -/
theorem local_restriction (L : Ext E) (N : Ext k) :
    ∃ f : ((ηToV D).restrict M).obj (T.disc L N).level.cover ≅
        (T.arith L (T.V₀ N).u.field).level.cover,
      p.η.map f.hom (p.integralPath.hom.app _ (T.disc L N).level.sheet) =
        (T.arith L (T.V₀ N).u.field).level.sheet := by
  obtain ⟨a, ha⟩ := residue_equiv (T.V₀ N).u
  refine pointed_restriction (local_detects p .arith (by intro h; cases h) (.inr (.inl rfl)))
    ((ηToV D).restrict M) p.integralPath (T.disc L N).regular
    (T.arith L (T.V₀ N).u.field).regular ((MulEquiv.refl _).prodCongr a) (fun γ ↦ ?_)
  exact (congrArg (fun x : (Abs E) × (Abs k) ↦
    (AlgEquiv.restrictNormalHom L x.1, a (AlgEquiv.restrictNormalHom N x.2)))
    (e.toCoordinates.toIntegral γ)).trans (Prod.ext rfl (ha (e.overK γ).2))

/-- Paper: Complete IV.1.10.3.1, p. 407. Coefficient sheets split on geometric fibres.
The orbit of the distinguished sheet is the first factor times the identity. -/
theorem geometric_splitting (L : Ext E) (N : Ext K) (R : Ext k) :
    (Set.range (fun γ : Aut p.pc.fiber ↦ (T.arith L N).regular.label
      ((p.fromC γ).asIso.hom.app _ (T.arith L N).level.sheet)) =
        (Set.univ : Set Gal(L/E)) ×ˢ ({1} : Set Gal(N/K))) ∧
    (Set.range (fun γ : Aut p.pb.fiber ↦ (T.closed L R).regular.label
      ((p.fromBar γ).asIso.hom.app _ (T.closed L R).level.sheet)) =
        (Set.univ : Set Gal(L/E)) ×ˢ ({1} : Set Gal(R/k))) := by
  have hr : Function.Surjective (AlgEquiv.restrictNormalHom L : (Abs E) →* Gal(L/E)) :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E)
  constructor
  · have h (γ : Aut p.pc.fiber) :
        (T.arith L N).regular.label
          ((p.fromC γ).asIso.hom.app _ (T.arith L N).level.sheet) =
          (AlgEquiv.restrictNormalHom L (e.overC γ), 1) := by
      rw [(T.arith L N).regular.action, (T.arith L N).regular.marked, mul_one]
      change (AlgEquiv.restrictNormalHom L (e.overK (p.fromC γ)).1,
        AlgEquiv.restrictNormalHom N (e.overK (p.fromC γ)).2) = _
      rw [e.toCoordinates.toGeneric, map_one]
    ext x
    simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff, h]
    constructor
    · rintro ⟨γ, rfl⟩
      rfl
    · intro hx
      obtain ⟨γ, hγ⟩ := (hr.comp e.overC.surjective) x.1
      exact ⟨γ, Prod.ext hγ hx.symm⟩
  · have h (γ : Aut p.pb.fiber) :
        (T.closed L R).regular.label
          ((p.fromBar γ).asIso.hom.app _ (T.closed L R).level.sheet) =
          (AlgEquiv.restrictNormalHom L (e.overBar γ), 1) := by
      rw [(T.closed L R).regular.action, (T.closed L R).regular.marked, mul_one]
      change (AlgEquiv.restrictNormalHom L (e.overSpecial (p.fromBar γ)).1,
        AlgEquiv.restrictNormalHom R (e.overSpecial (p.fromBar γ)).2) = _
      rw [e.toCoordinates.horizontal, map_one]
    ext x
    simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff, h]
    constructor
    · rintro ⟨γ, rfl⟩
      rfl
    · intro hx
      obtain ⟨γ, hγ⟩ := (hr.comp e.overBar.surjective) x.1
      exact ⟨γ, Prod.ext hγ hx.symm⟩

/-- Paper: Complete IV.1.10.3.1, p. 407. The pointed first factor is preserved by
restriction to the generic and then the geometric generic fibre. -/
theorem first_generic (L : Ext E) :
    (∃ f : ((ηToV D).restrict M).obj (T.V₁ L).integral.X.cover ≅ (T.V₁ L).generic.X.cover,
      p.η.map f.hom (p.integralPath.hom.app _ (T.V₁ L).integral.X.sheet) =
        (T.V₁ L).generic.X.sheet) ∧
    (∃ f : ((cToη A).restrict M).obj (T.V₁ L).generic.X.cover ≅ (T.V₁ L).geometric.X.cover,
      p.pc.fiber.map f.hom (T.V₁ L).generic.X.sheet = (T.V₁ L).geometric.X.sheet) := by
  constructor
  · refine pointed_restriction (Φ := p.η) (Ψ := p.integralFiber)
      (local_detects p .arith (by intro h; cases h) (.inr (.inl rfl)))
      ((ηToV D).restrict M) p.integralPath (T.V₁ L).integral.regular
      (T.V₁ L).generic.regular (MulEquiv.refl _) (fun γ ↦ ?_)
    have he := congrArg Prod.fst (e.toCoordinates.toIntegral γ)
    exact congrArg (AlgEquiv.restrictNormalHom L : (Abs E) →* Gal(L/E)) he
  · refine pointed_restriction (Φ := p.pc.fiber) (Ψ := p.η)
      (local_detects p .geom (by intro h; cases h) (.inr (.inr ⟨A, rfl⟩)))
      ((cToη A).restrict M) (Iso.refl p.η) (T.V₁ L).generic.regular
      (T.V₁ L).geometric.regular (MulEquiv.refl _) (fun γ ↦ ?_)
    have he := congrArg Prod.fst (e.toCoordinates.toGeneric γ)
    exact congrArg (AlgEquiv.restrictNormalHom L : (Abs E) →* Gal(L/E)) he

/-- Paper: Complete IV.1.10.3.1, p. 407. On the geometric special fibre the pointed
first factor is unchanged. -/
theorem first_closed (L : Ext E) :
    ∃ f : ((barToS D).restrict M).obj (T.V₁ L).special.X.cover ≅ (T.V₁ L).closed.X.cover,
      p.pb.fiber.map f.hom (T.V₁ L).special.X.sheet = (T.V₁ L).closed.X.sheet := by sorry

/-- Paper: Complete IV.1.10.3.1, p. 407. The first factor extends uniquely with its
continuous action. The lifted isomorphism is determined by the specified special one. -/
theorem extend_first (L : Ext E) :
    ∃ f : ((sToV D).restrict M).obj (T.V₁ L).integral.X.cover ≅ (T.V₁ L).special.X.cover,
      p.s.map f.hom (T.V₁ L).integral.X.sheet = (T.V₁ L).special.X.sheet ∧
      ∀ (Y : Cover M (Z D)) (h : ((sToV D).restrict M).obj Y ≅ (T.V₁ L).special.X.cover),
        ∃! u : Y ≅ (T.V₁ L).integral.X.cover, ((sToV D).restrict M).mapIso u ≪≫ f = h := by
  let F₀ := (sToV D).restrict M
  let _ : F₀.IsEquivalence := germs D M
  obtain ⟨f, hf⟩ := pointed_restriction (Φ := p.s) (Ψ := p.integralFiber)
    (special_detects p) F₀ (Iso.refl p.integralFiber)
    (T.V₁ L).integral.regular (T.V₁ L).special.regular (MulEquiv.refl _)
    (fun γ ↦ congrArg (AlgEquiv.restrictNormalHom L : (Abs E) →* Gal(L/E))
      (congrArg Prod.fst (overSpecial_apply e γ).symm))
  refine ⟨f, hf, fun Y h ↦ ?_⟩
  let u := F₀.preimageIso (h ≪≫ f.symm)
  have hu : F₀.map u.hom ≫ f.hom = h.hom := by
    rw [show F₀.map u.hom = h.hom ≫ f.inv from F₀.map_preimage _, Category.assoc,
      f.inv_hom_id, Category.comp_id]
  refine ⟨u, Iso.ext hu, fun v hv ↦ Iso.ext (F₀.map_injective ?_)⟩
  exact (cancel_mono f.hom).mp ((congrArg Iso.hom hv).trans hu.symm)

/-- Paper: Complete IV.1.10.3, p. 407. On finite étale covers over `V_L → Z_{w,C}`,
pullback along the finite cover `V_L` corresponds under the first-projection equivalence
`Cover M (ZC A) ≌ (FEt E)ᵒᵖ` to base change `B ↦ L ⊗_E B` of finite étale algebras. -/
theorem geometric_slice_baseChange (L : Ext E) :
    ∃ (P : (CommAlgCat.FiniteEtale.{0} E)ᵒᵖ ≌ Cover M (ZC A))
      (Q : (CommAlgCat.FiniteEtale.{0} L)ᵒᵖ ≌ Over (T.V₁ L).geometric.X.cover)
      (pull : (CommAlgCat.FiniteEtale.{0} E)ᵒᵖ ⥤ (CommAlgCat.FiniteEtale.{0} L)ᵒᵖ)
      (extend : ∀ B, (pull.obj B).unop.obj ≃ₐ[L] L ⊗[E] B.unop.obj),
      (∀ (N : Ext E) (B : CommAlgCat.FiniteEtale.{0} E) (_ : B.obj ≃ₐ[E] N),
        Nonempty (P.functor.obj (Opposite.op B) ≅ (T.V₁ N).geometric.X.cover)) ∧
      (∀ B B' (f : B ⟶ B') t, extend B ((pull.map f).unop.hom.hom t) =
        Algebra.TensorProduct.map (AlgHom.id L L) f.unop.hom.hom (extend B' t)) ∧
      ∀ B, ∃ f : (Q.functor.obj (pull.obj B)).left ⟶ P.functor.obj B,
        Nonempty (Limits.IsLimit (Limits.BinaryFan.mk f (Q.functor.obj (pull.obj B)).hom)) := by
  sorry

-- TODO(later): construct the Lubin–Tate punctured division tower for `L` over `C` modulo `Lˣ`
-- and Weinstein's geometric norm pullback functor from `Cover M (ZC A)` identifying its finite
-- étale covers with `Over (T.V₁ L).geometric.X.cover` (Complete IV.1.10.3, p. 407; [W, §4.5, Prop. 4.5.1]).

section AbsoluteNorm

private theorem closure_comparison {B U : Type*} [Field B] [Field U] (f : B →+* U)
    (h : letI := f.toAlgebra; Algebra.IsAlgebraic B U) :
    ∃ j : AlgebraicClosure B ≃+* AlgebraicClosure U,
      (∀ x : B, j (algebraMap B (AlgebraicClosure B) x) = algebraMap U (AlgebraicClosure U) (f x)) ∧
      ∀ (σ : Gal(AlgebraicClosure U/U)) x,
        j ((show Gal(AlgebraicClosure B/B) from Field.absoluteGaloisGroup.map f σ) x) = σ (j x) := by
  let := f.toAlgebra
  let j : AlgebraicClosure B →ₐ[B] AlgebraicClosure U := IsAlgClosed.lift
  let := j.toAlgebra
  let e₀ := AlgEquiv.ofBijective j (algebraMap_algebraicClosure_bijective B U)
  refine ⟨e₀.toRingEquiv, fun x ↦ j.commutes x, fun σ x ↦ ?_⟩
  exact absoluteGaloisGroup_mapOfAlgebra_commutes B U σ x

private theorem absolute_map_closure_equiv {B U : Type*} [Field B] [Field U]
    [Algebra B U] [Algebra.IsAlgebraic B U] :
    ∃ j : AlgebraicClosure B ≃ₐ[B] AlgebraicClosure U,
      ∀ (σ : Gal(AlgebraicClosure U/U)) x,
        j ((show Gal(AlgebraicClosure B/B) from
          Field.absoluteGaloisGroup.map (algebraMap B U) σ) x) = σ (j x) := by
  have h : letI := (algebraMap B U).toAlgebra; Algebra.IsAlgebraic B U := by
    rw [toAlgebra_algebraMap]
    infer_instance
  obtain ⟨j, hj, hσ⟩ := closure_comparison (algebraMap B U) h
  exact ⟨AlgEquiv.ofCommutes (e := j) hj, hσ⟩

private theorem absolute_map_range {B : Type*} [Field B]
    (L : Ext B) :
    (Field.absoluteGaloisGroup.map (algebraMap B L)).toMonoidHom.range =
      L.toIntermediateField.fixingSubgroup := by
  obtain ⟨j, hj⟩ := absolute_map_closure_equiv (B := B) (U := L)
  let i := IsScalarTower.toAlgHom B L (AlgebraicClosure L)
  let l : L →ₐ[B] AlgebraicClosure B := j.symm.toAlgHom.comp i
  have hl : l.fieldRange = L.toIntermediateField :=
    AlgHom.fieldRange_of_normal («E» := L.toIntermediateField) l
  have hfix (σ : Gal(AlgebraicClosure B/B)) :
      σ ∈ L.toIntermediateField.fixingSubgroup ↔ ∀ x ∈ l.fieldRange, σ x = x := by
    rw [hl, IntermediateField.mem_fixingSubgroup_iff]
  have hji (x : L) : j (l x) = i x := j.apply_symm_apply (i x)
  apply Subgroup.ext
  intro σ
  let σ' : Gal(AlgebraicClosure B/B) := σ
  change _ ↔ σ' ∈ L.toIntermediateField.fixingSubgroup
  rw [hfix σ']
  constructor
  · rintro ⟨τ, hτ⟩ x ⟨y, rfl⟩
    change (show Gal(AlgebraicClosure B/B) from
      Field.absoluteGaloisGroup.map (algebraMap B L) τ) = σ' at hτ
    apply j.injective
    let τ' : Gal(AlgebraicClosure L/L) := τ
    calc
      j (σ' (l y)) = τ' (j (l y)) := by
        rw [← hτ]
        exact hj τ' (l y)
      _ = j (l y) := by
        rw [hji]
        exact τ'.commutes y
  · intro hσ
    let τ₀ := j.symm.trans (σ'.trans j)
    have hτ₀ (x : L) : τ₀ (i x) = i x := by
      change j (σ' (j.symm (i x))) = i x
      exact (congrArg j (hσ (l x) ⟨x, rfl⟩)).trans (hji x)
    let τ : Gal(AlgebraicClosure L/L) := AlgEquiv.ofCommutes (e := τ₀) hτ₀
    refine ⟨τ, ?_⟩
    change (show Gal(AlgebraicClosure B/B) from
      Field.absoluteGaloisGroup.map (algebraMap B L) τ) = σ'
    refine AlgEquiv.ext fun x ↦ j.injective ?_
    calc
      _ = τ (j x) := hj τ x
      _ = j (σ' x) := congrArg (fun z ↦ j (σ' z)) (j.symm_apply_apply x)

end AbsoluteNorm

/-- Paper: Complete IV.1.10.3, p. 407. Degree and image on geometric fundamental groups. -/
theorem norm_degree (L : Ext E) :
    Nat.card (p.pc.fiber.obj (T.V₁ L).geometric.X.cover) = Module.finrank E L ∧
    (Field.absoluteGaloisGroup.map (algebraMap E L)).toMonoidHom.range =
      L.toIntermediateField.fixingSubgroup ∧
    L.toIntermediateField.fixingSubgroup.index = Module.finrank E L := by
  refine ⟨?_, absolute_map_range L, L.toIntermediateField.finrank_eq_fixingSubgroup_index.symm⟩
  exact (Nat.card_congr (T.V₁ L).geometric.regular.label).trans
    (IsGalois.card_aut_eq_finrank E L)

/-- Paper: Complete IV.1.10.3, p. 407. The local field hypotheses of the completed norm
hold simultaneously on every finite extension in the first factor. -/
theorem norm_topology (L : Ext E) :
    ∃ (_ : ValuativeRel L) (_ : TopologicalSpace L),
      IsNonarchimedeanLocalField L ∧ IsModuleTopology E L := by
  let v : ValuativeRel L := algebraicExtensionValuativeRel E L
  let t : TopologicalSpace L := algebraicExtensionNormedFieldTopology E L
  have hL : IsNonarchimedeanLocalField L := finiteExtension_isNonarchimedeanLocalField E L
  have hval : ValuativeExtension E L := algebraicExtension_valuativeExtension E L
  have hsmul : @ContinuousSMul E L _ (normalizedNormedFieldTopology E) t := by
    rw [normalizedNormedField_topology_eq]
    exact continuousSMul_of_algebraMap E L (continuous_algebraMap_of_valuativeExtension E L)
  refine ⟨v, t, hL, ?_⟩
  let baseNorm := normalizedNontriviallyNormedField E
  have hcomplete := normalizedNormedField_completeSpace E
  rw [← normalizedNormedField_topology_eq E]
  let := baseNorm
  exact isModuleTopologyOfFiniteDimensional

section CompletedNorm

open TauCeti.ClassFieldTheory

private theorem completed_artin_equiv (B : Type) [Field B] [CharZero B]
    [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B] :
    ∃ R : Hat Bˣ ≃ₜ* Field.absoluteGaloisGroupAbelianization B,
      ∀ x, R (eta Bˣ x) = artinMap B x := by
  let f := lift (⟨artinMap B, continuous_artinMap B⟩ :
    Bˣ →ₜ* Field.absoluteGaloisGroupAbelianization B)
  have hf (x : Bˣ) : f (eta Bˣ x) = artinMap B x := lift_eta _ x
  let r := profiniteCompletionArtinEquiv B
  let g := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Bˣ (Hat Bˣ)).symm (eta Bˣ)
  let inv := g.comp r.symm.toContinuousMonoidHom
  have hr (x : Bˣ) : r (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Bˣ) x) =
      artinMap B x := (profiniteCompletionArtinEquiv_apply B _).trans
        (profiniteCompletionArtinMap_etaFn B x)
  have hl : Function.LeftInverse inv f := by
    refine congr_fun ((denseRange_eta Bˣ).equalizer
      (inv.continuous.comp f.continuous) continuous_id ?_)
    funext x
    simp only [inv, ContinuousMonoidHom.coe_comp, Function.comp_apply, hf, ← hr x,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.symm_apply_apply, g,
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
  have hd : Dense (Set.range f) := by
    refine (denseRange_artinMap B).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨eta Bˣ x, hf x⟩
  have hc : IsClosed (Set.range f) := f.continuous.isClosedMap.isClosed_range
  have hs : Function.Surjective f :=
    Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_eq)
  exact ⟨ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous ⟨hl.injective, hs⟩,
    fun x ↦ (congr_fun (ContinuousMulEquiv.coe_ofBijectiveOfCompact f f.continuous
      ⟨hl.injective, hs⟩) (eta Bˣ x)).trans (hf x)⟩

private theorem artin_norm_for_absolute_map {B U : Type} [Field B] [Field U]
    [Algebra B U] [FiniteDimensional B U] [Algebra.IsSeparable B U]
    [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
    [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [ValuativeExtension B U] (x : Uˣ) (σ : Gal(AlgebraicClosure U/U))
    (hσ : ab σ = artinMap U x) :
    ab (Field.absoluteGaloisGroup.map (algebraMap B U) σ) =
      artinMap B (Algebra.normUnits B x) := by
  obtain ⟨j, hj⟩ := absolute_map_closure_equiv (B := B) (U := U)
  let i := j.symm.toAlgHom.comp (IsScalarTower.toAlgHom B U (AlgebraicClosure U))
  let ι : U →ₐ[B] SeparableClosure B := i.codRestrict _ fun y ↦
    (map_mem_separableClosure_iff i).mpr (Algebra.IsSeparable.isSeparable B y)
  obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj B U ι j.symm.toRingEquiv
    (fun _ ↦ rfl)
  let σ' : Field.absoluteGaloisGroup B := Field.absoluteGaloisGroup.map (algebraMap B U) σ
  have hconj := hγ σ σ' fun y ↦ j.injective (by
    calc
      j (j.symm (σ y)) = σ y := j.apply_symm_apply _
      _ = σ (j (j.symm y)) := (congrArg σ (j.apply_symm_apply y)).symm
      _ = j ((show Gal(AlgebraicClosure B/B) from σ') (j.symm y)) := (hj σ _).symm)
  let q : Field.absoluteGaloisGroup B →* Field.absoluteGaloisGroupAbelianization B :=
    QuotientGroup.mk' _
  have hq : q (absoluteGaloisGroupExtend B U ι σ) = q σ' := by
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (q γ), mul_assoc, mul_inv_cancel, mul_one]
  exact hq.symm.trans (artinMap_norm U ι x σ hσ)

private theorem image_sup_ker {G J : Type*} [Group G] [Group J]
    (q : G →* J) (H : Subgroup G) :
    q '' ((H ⊔ q.ker : Subgroup G) : Set G) = q '' (H : Set G) := by
  have h : (H ⊔ q.ker).map q = H.map q := by
    rw [Subgroup.map_sup, Subgroup.map_ker_self, sup_bot_eq]
  exact congrArg (fun S : Subgroup J ↦ (S : Set J)) h

private theorem abelian_image_inf {B : Type} [Field B] [PerfectField B]
    (L : Ext B) :
    ab '' ((L.toIntermediateField ⊓ maximalAbelianExtension B (AlgebraicClosure B)).fixingSubgroup :
      Set (Abs B)) = ab '' (L.toIntermediateField.fixingSubgroup : Set (Abs B)) := by
  let H₀ := L.toIntermediateField.fixingSubgroup
  let M₀ := maximalAbelianExtension B (AlgebraicClosure B)
  let q : (Abs B) →* Field.absoluteGaloisGroupAbelianization B :=
    QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup B)).topologicalClosure
  have hker : M₀.fixingSubgroup = q.ker := by
    exact (fixingSubgroup_maximalAbelianExtension B (AlgebraicClosure B)).trans
      (QuotientGroup.ker_mk' _).symm
  have hs : (L.toIntermediateField ⊓ M₀).fixingSubgroup =
      H₀ ⊔ M₀.fixingSubgroup := by
    have : T2Space (Abs B) := krullTopology_t2
    have : M₀.fixingSubgroup.Normal := by
      rw [fixingSubgroup_maximalAbelianExtension]
      exact Subgroup.is_normal_topologicalClosure _
    have hsClosed : IsClosed ((H₀ ⊔ M₀.fixingSubgroup : Subgroup (Abs B)) : Set (Abs B)) := by
      rw [Subgroup.mul_normal]
      exact (L.toIntermediateField.fixingSubgroup_isClosed.isCompact.mul
        M₀.fixingSubgroup_isClosed_of_isAlgebraic.isCompact).isClosed
    let S : ClosedSubgroup (Abs B) := ⟨_, hsClosed⟩
    have hS := InfiniteGalois.fixingSubgroup_fixedField S
    simpa only [S, Subgroup.fixedField_sup, H₀,
      InfiniteGalois.fixedField_fixingSubgroup] using hS
  change q '' ((L.toIntermediateField ⊓ M₀).fixingSubgroup : Set (Abs B)) =
    q '' (H₀ : Set (Abs B))
  rw [hs, hker]
  exact image_sup_ker q H₀

end CompletedNorm

/-- Paper: Complete IV.1.10.3, p. 407. Completed norm on abelianizations with the local
Artin normalizations. Its image fixes exactly L ∩ Eᵃᵇ in Eᵃᵇ.
Reference: Milne [Mil, Chapter I, §1], cited on p. 407. Provable from TauCeti. -/
theorem completed_norm (L : Ext E) [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [IsModuleTopology E L] :
    ∃ (N : Hat (Lˣ) →ₜ* Hat Eˣ)
      (recL : Hat (Lˣ) ≃ₜ* Field.absoluteGaloisGroupAbelianization L),
      (∀ x, recL (eta _ x) = ClassFieldTheory.artinMap L x) ∧
      (∀ x, N (eta _ x) = eta _ (Units.map (Algebra.norm E) x)) ∧
      (∀ σ : Field.absoluteGaloisGroup L,
        localReciprocity F D.v (N (recL.symm (ab σ))) =
          ab (Field.absoluteGaloisGroup.map (algebraMap E L) σ)) ∧
      Set.range (fun x ↦ localReciprocity F D.v (N x)) =
        ab '' ((L.toIntermediateField ⊓ maximalAbelianExtension E (AlgebraicClosure E)).fixingSubgroup :
          Set (Abs E)) := by
  let f : E →ₗ[E] L := (Algebra.ofId E L).toLinearMap
  have hf : Continuous (algebraMap E L) := IsModuleTopology.continuous_of_linearMap f
  have hval : ValuativeExtension E L := ValuativeExtension.of_continuous_algebraMap hf
  obtain ⟨recL, hrL⟩ := completed_artin_equiv (L : Type)
  let n : Lˣ →ₜ* Eˣ := ⟨Algebra.normUnits E, continuous_normUnits E L⟩
  let N := lift ((⟨eta Eˣ, continuous_eta Eˣ⟩ : Eˣ →ₜ* Hat Eˣ).comp n)
  have hn (x : Lˣ) : Algebra.normUnits E x = Units.map (Algebra.norm E) x :=
    Units.ext (Algebra.coe_normUnits E x)
  have hN (x : Lˣ) : N (eta Lˣ x) = eta Eˣ (Units.map (Algebra.norm E) x) :=
    (lift_eta _ x).trans (congrArg (eta Eˣ) (hn x))
  let mapGal := Field.absoluteGaloisGroup.map (algebraMap E L)
  let q : Field.absoluteGaloisGroup E →ₜ* Field.absoluteGaloisGroupAbelianization E :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let d := TopologicalAbelianization.lift (q.comp mapGal)
  have hd (σ : Gal(AlgebraicClosure L/L)) : d (ab σ) = ab (mapGal σ) :=
    TopologicalAbelianization.lift_mk (q.comp mapGal) σ
  have hnorm (x : Hat Lˣ) : localReciprocity F D.v (N x) = d (recL x) := by
    refine congr_fun ((denseRange_eta Lˣ).equalizer
      ((localReciprocity F D.v).continuous.comp N.continuous)
      (d.continuous.comp recL.continuous) ?_) x
    funext x
    change localReciprocity F D.v (N (eta Lˣ x)) = d (recL (eta Lˣ x))
    rw [hN, localReciprocity_apply, ← hn x]
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk'_surjective
      (commutator (Field.absoluteGaloisGroup L)).topologicalClosure (recL (eta Lˣ x))
    have hσ' : ab σ = ClassFieldTheory.artinMap L x := hσ.trans (hrL x)
    exact (artin_norm_for_absolute_map x σ hσ').symm.trans
      ((hd σ).symm.trans (congrArg d hσ))
  refine ⟨N, recL, hrL, hN, fun σ ↦ ?_, ?_⟩
  · exact (hnorm _).trans ((congrArg d (recL.apply_symm_apply (ab σ))).trans (hd σ))
  · rw [abelian_image_inf L]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨σ, hσ⟩ := QuotientGroup.mk'_surjective
        (commutator (Field.absoluteGaloisGroup L)).topologicalClosure (recL x)
      have hmem : mapGal σ ∈ mapGal.toMonoidHom.range := ⟨σ, rfl⟩
      exact ⟨mapGal σ, absolute_map_range L ▸ hmem,
        (hd σ).symm.trans ((congrArg d hσ).trans (hnorm x).symm)⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hσ' : (show Field.absoluteGaloisGroup E from σ) ∈ mapGal.toMonoidHom.range :=
        absolute_map_range L ▸ hσ
      obtain ⟨τ, hτ⟩ := hσ'
      refine ⟨recL.symm (ab τ), (hnorm _).trans ?_⟩
      exact (congrArg d (recL.apply_symm_apply (ab τ))).trans ((hd τ).trans (congrArg q hτ))

section Special

local instance instPrimeUniversalCoversLocal : Fact D.w.p.Prime := ⟨D.w.prime⟩
local instance instLTUniversalCoversLocal (A : ClosureData D) :
    Fact (¬IsUnit (D.w.p : ltIntegers A)) := ⟨lt_nonunit A⟩

/-- Paper: Complete IV.1.10.3, p. 407. The completed division field and its tilt, using
the integers of (IV.1.6.3.4) and the fixed embedding of E. -/
structure DivisionFields (A : ClosureData D) where
  R : Type
  [field : Field R]
  [base : Algebra E R]
  [integers : Algebra (ltIntegers A) R]
  [fractions : IsFractionRing (ltIntegers A) R]
  emb : R →+* A.C
  integral : ∀ x : ltIntegers A, emb (algebraMap (ltIntegers A) R x) = x.val
  ground : ∀ x : O, emb (algebraMap E R x.val) = (A.integers (D.loc.intMap x)).val
  flat : Type
  [flatField : Field flat]
  [plus : Algebra (PreTilt (ltIntegers A) D.w.p) flat]
  [flatFractions : IsFractionRing (PreTilt (ltIntegers A) D.w.p) flat]

attribute [instance] DivisionFields.field DivisionFields.base DivisionFields.integers
  DivisionFields.fractions DivisionFields.flatField DivisionFields.plus DivisionFields.flatFractions

/-- Paper: Complete IV.1.10.3, p. 407. These fraction fields exist. -/
theorem division_fields_exist (A : ClosureData D) : Nonempty (DivisionFields A) := by
  let S := Set.range (fun x : O ↦ (A.integers (D.loc.intMap x) : A.C)) ∪
    {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0}
  let R := (Subfield.closure S).topologicalClosure
  let I := ltIntegers A
  let i : I →+* R := (ltIntegers A).subtype.codRestrict R.toSubring
    fun x ↦ x.property.1
  let : Algebra I R := i.toAlgebra
  let v := (NormedField.valuation («K» := A.C)).comap R.subtype
  have hv : v.Integers I := by
    refine ⟨fun x y h ↦ Subtype.ext (congrArg (fun t : R ↦ t.val) h), ?_, ?_⟩
    · intro x
      exact x.property.2
    · intro x hx
      exact ⟨⟨x.val, x.property, hx⟩, rfl⟩
  let j₀ : O →+* A.C := (normedFieldPlus A.C).subtype.comp (A.integers.comp D.loc.intMap)
  let j : O →+* R := j₀.codRestrict R.toSubring fun x ↦
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_union_left _ ⟨x, rfl⟩))
  have hπ : j D.π ≠ 0 := by
    have hvπ : (D.w.π : K) ≠ 0 :=
      Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
    have hjπ : R.subtype (j D.π) = A.inc (D.w.π : K) := by
      rw [← D.common]
      exact RingHom.congr_fun A.over _
    intro h
    apply hvπ
    apply A.inc.injective
    rw [← hjπ, h, map_zero, map_zero]
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun x hx ↦ ?_
    by_contra hx₀
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx₀ D.prime
    rw [map_mul, map_pow] at hx
    exact (mul_ne_zero ((u.isUnit.map j).ne_zero) (pow_ne_zero n hπ)) hx
  let jE : E →+* R := IsFractionRing.lift hj
  let : IsDomain (PreTilt I D.w.p) := PreTilt.isDomain R v I hv D.w.p
  refine ⟨{ R := R
            field := inferInstance
            base := jE.toAlgebra
            integers := i.toAlgebra
            fractions := hv.isFractionRing
            emb := R.subtype
            integral := fun _ ↦ rfl
            ground := fun x ↦ congrArg R.subtype (IsFractionRing.lift_algebraMap hj x)
            flat := FractionRing (PreTilt I D.w.p)
            flatField := inferInstance
            plus := inferInstance
            flatFractions := inferInstance }⟩

variable (B : DivisionFields A)

/-- Paper: Complete IV.1.10.3, p. 407. Tilt the integral closure in a finite algebra
and invert the nonzero elements of the base tilt. -/
@[expose] def IsTilt {I R : Type} [CommRing I] [Field R] [Algebra I R]
    (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : I))]
    (L : Type) [Field L] [Algebra (PreTilt I p) L]
    (T : Type) [CommRing T] [Algebra R T] (S : CommAlgCat.FiniteEtale.{0} L) : Prop :=
  letI : Algebra I T := ((algebraMap R T).comp (algebraMap I R)).toAlgebra
  let J := integralClosure I T
  ∃ h : ¬IsUnit (p : J),
    letI : Fact (¬IsUnit (p : J)) := ⟨h⟩
    letI := (PreTilt.map p (algebraMap I J)).toAlgebra
    Nonempty (S.obj ≃ₐ[L] L ⊗[PreTilt I p] (PreTilt J p))

/-- Paper: Complete IV.1.10.3, p. 407. The finite étale algebra of (IV.1.10.3.2),
with the tensor factors commuted. -/
structure SpecialAlgebra (L : Ext E) where
  obj : CommAlgCat.FiniteEtale.{0} B.flat
  tilt : IsTilt (I := ltIntegers A) (R := B.R) D.w.p B.flat (B.R ⊗[E] L) obj

/-- Paper: Complete IV.1.10.3, p. 407. Tilting the finite tensor algebra factor by
factor gives a finite étale algebra with unchanged rank. -/
theorem special_finite (L : Ext E) :
    ∃ S : SpecialAlgebra B L, Module.finrank B.flat S.obj.obj = Module.finrank E L := by sorry

/-- Paper: Complete IV.1.10.3, p. 407. The first factor over the standard special
puncture before the unit quotient, after extension of residue coefficients.
The parameter comes from the pinned Lubin–Tate division points. The partial q-Frobenius
lifts to absolute q-power Frobenius on the tilted first factor. -/
theorem special_algebra (L : Ext E)
    (hstd : (series D M D.π).map (IsLocalRing.residue V) = PowerSeries.X ^ D.q) :
    ∃ (S : SpecialAlgebra B L) (U : X M (LocalCompletion.special D))
      (t : TowerParameter D.w M) (l : B.flat →+* U.test.carrier)
      (f : Fq →+* B.flat) (r : Fq →+* k),
      (∀ x : O, r (IsLocalRing.residue O x) = IsLocalRing.residue V (D.loc.intMap x)) ∧
      (∀ x : Fq, f x = algebraMap (PreTilt (ltIntegers A) D.w.p) B.flat
        (e.b.parameter.e (residueStage D (PowerSeries.C x)))) ∧
      l (algebraMap (PreTilt (ltIntegers A) D.w.p) B.flat
        (e.b.parameter.e (residueStage D PowerSeries.X))) = t.root U.toIntegralLocalTest 0 ∧
      (letI := f.toAlgebra
       letI := r.toAlgebra
       letI : Algebra B.flat U.test.carrier := l.toAlgebra
       ∃ φ : (B.flat ⊗[Fq] k) ≃ₐ[B.flat] U.test.carrier,
         (∀ x, φ (1 ⊗ₜ[Fq] x) = U.coeff x) ∧
         ∃ (ψ : U.test.carrier ⊗[B.flat] S.obj.obj ≃ₐ[U.test.carrier]
             ((T.V₁ L).special.X.cover.alg U).obj) (a : LocalCompletion.Arrow (Zs D) U U),
           (a.a : E) = D.π ∧
           (∀ b, a.φ.toRingHom (l b) = l (b ^ D.q)) ∧
           ∀ b, (T.V₁ L).special.X.cover.pull a (ψ (1 ⊗ₜ[B.flat] b)) =
             ψ (1 ⊗ₜ[B.flat] (b ^ D.q))) := by sorry

end Special

section RegularLabels

variable {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}

private theorem regular_labels (h : Detects Φ) (X : Pointed Φ)
    {G : Type} [Group G] (q : Aut Φ →* G) (hq : Function.Surjective q)
    (l : Φ.obj X.cover ≃ G) (hm : l X.sheet = 1)
    (act : ∀ γ x, l (γ.asIso.hom.app X.cover x) = q γ * l x) :
    ∃ R : Regular X q, R.label = l := by
  have hr (δ : Aut X.cover) (x : Φ.obj X.cover) :
      l (Φ.map δ.asIso.hom x) = l x * l (Φ.map δ.asIso.hom X.sheet) := by
    obtain ⟨γ, hg⟩ := hq (l x)
    have hx : γ.asIso.hom.app X.cover X.sheet = x :=
      l.injective (by rw [act, hm, mul_one, hg])
    rw [← hx, ← FunctorToFintypeCat.naturality, act, act, hm, mul_one]
  let d : Aut X.cover →* Gᵐᵒᵖ :=
    { toFun := fun δ ↦ MulOpposite.op (l (Φ.map δ.asIso.hom X.sheet))
      map_one' := by
        apply congrArg MulOpposite.op
        exact (congrArg l (ConcreteCategory.congr_hom (Φ.map_id _) _)).trans hm
      map_mul' := fun δ ε ↦ by
        apply MulOpposite.unop_injective
        change l (Φ.map (ε.asIso.hom ≫ δ.asIso.hom) X.sheet) = _
        rw [Φ.map_comp, FintypeCat.comp_apply, hr]
        rfl }
  have hd : Function.Bijective d := by
    constructor
    · intro δ ε he
      exact Aut.ext (Iso.ext (map_ext_of_detects h fun x ↦ l.injective
        ((hr δ x).trans ((congrArg (l x * ·) (congrArg MulOpposite.unop he)).trans
          (hr ε x).symm))))
    · intro v
      let f := l.trans ((Equiv.mulRight v.unop).trans l.symm)
      have hf (x) : l (f x) = l x * v.unop := l.apply_symm_apply _
      obtain ⟨u, hu⟩ := lift_sheet_iso h (X := X.cover) (Y := X.cover) f
        (fun γ x ↦ l.injective (by rw [hf, act, act, hf, mul_assoc]))
      refine ⟨Aut.of u, MulOpposite.unop_injective ?_⟩
      exact (congrArg l (hu X.sheet)).trans ((hf _).trans (by rw [hm, one_mul]))
  exact ⟨⟨hq, l, hm, act, MulEquiv.ofBijective d hd, hr⟩, rfl⟩

end RegularLabels

section PairActions

open FintypeCatDiscrete

variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : ContAction FintypeCat.{0} G} {I : Type} [Finite I]

private theorem paired_action (f : I → A.obj.V) (g : I → B.obj.V)
    (hinj : ∀ i j, f i = f j → g i = g j → i = j)
    (hs : ∀ (γ : G) i, ∃ j, f j = γ • f i ∧ g j = γ • g i) :
    ∃ (Z : ContAction FintypeCat.{0} G) (u : Z ⟶ A) (v : Z ⟶ B) (l : Z.obj.V ≃ I),
      ∀ x, u.hom.hom x = f (l x) ∧ v.hom.hom x = g (l x) := by
  classical
  choose act h₁ h₂ using hs
  let : Fintype I := Fintype.ofFinite I
  let : MulAction G I :=
    { smul := act
      one_smul := fun i ↦ hinj _ _ ((h₁ 1 i).trans (one_smul _ _)) ((h₂ 1 i).trans (one_smul _ _))
      mul_smul := fun a b i ↦ hinj _ _ (by
        change f (act (a * b) i) = f (act a (act b i))
        rw [h₁, h₁, h₁, mul_smul]) (by
        change g (act (a * b) i) = g (act a (act b i))
        rw [h₂, h₂, h₂, mul_smul]) }
  let W := Action.FintypeCat.ofMulAction G (FintypeCat.of I)
  have hc : Action.isContinuous _ G W := by
    have triv (T : Action FintypeCat.{0} G) (h : T.IsContinuous) :
        ∃ U : OpenSubgroup G, Action.trivialOnSet _ U T := by
      change Action.isContinuous _ _ T at h
      rwa [Action.isContinuous_eq_iSup, ObjectProperty.prop_iSup_iff] at h
    obtain ⟨U, hu⟩ := triv _ A.property
    obtain ⟨V₀, hv⟩ := triv _ B.property
    apply Action.trivialOnSet_le_isContinuous (U ⊓ V₀)
    intro γ hγ
    have ha : (A.obj.ρ γ).asHom = 𝟙 A.obj.V := congrArg End.asHom (hu γ hγ.1)
    have hb : (B.obj.ρ γ).asHom = 𝟙 B.obj.V := congrArg End.asHom (hv γ hγ.2)
    apply End.ext
    exact FintypeCat.hom_ext _ _ fun i ↦ hinj (act γ i) i
      ((h₁ γ i).trans (ConcreteCategory.congr_hom ha (f i)))
      ((h₂ γ i).trans (ConcreteCategory.congr_hom hb (g i)))
  let Z : ContAction FintypeCat.{0} G := ⟨W, hc⟩
  let u : Z ⟶ A := ObjectProperty.homMk
    { hom := FintypeCat.homMk f
      comm := fun γ ↦ FintypeCat.hom_ext _ _ (h₁ γ) }
  let v : Z ⟶ B := ObjectProperty.homMk
    { hom := FintypeCat.homMk g
      comm := fun γ ↦ FintypeCat.hom_ext _ _ (h₂ γ) }
  exact ⟨Z, u, v, Equiv.refl _, fun _ ↦ ⟨rfl, rfl⟩⟩

variable {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}

-- For the pointed component we need just the invariant subset of the product
-- indexed by the image of the matching subgroup, together with its two projections.
private def RealizesPairs (Φ : C ⥤ FintypeCat.{0}) : Prop :=
  ∀ {I : Type} [Finite I] {X Y : C} (f : I → Φ.obj X) (g : I → Φ.obj Y),
    (∀ i j, f i = f j → g i = g j → i = j) →
    (∀ (γ : Aut Φ) i, ∃ j, f j = γ.asIso.hom.app X (f i) ∧ g j = γ.asIso.hom.app Y (g i)) →
    ∃ (Z : C) (u : Z ⟶ X) (v : Z ⟶ Y) (l : Φ.obj Z ≃ I),
      ∀ x, Φ.map u x = f (l x) ∧ Φ.map v x = g (l x)

private theorem stage_pairs (J : C ≌ ContAction FintypeCat.{0} G)
    (α : J.functor ⋙ forget₂ _ FintypeCat ≅ Φ) : RealizesPairs Φ := by
  intro I _ X Y f g hinj hs
  let a (Z : C) : Φ.obj Z ≃ (J.functor.obj Z).obj.V :=
    FintypeCat.equivEquivIso.symm (α.symm.app Z)
  have ha (γ : G) (Z : C) (x : Φ.obj Z) :
      a Z ((stageLoop J α γ).asIso.hom.app Z x) = γ • a Z x :=
    ConcreteCategory.congr_hom (α.hom_inv_id_app Z) (γ • a Z x)
  obtain ⟨W, u, v, l, hl⟩ := paired_action (A := J.functor.obj X) (B := J.functor.obj Y)
    (fun i ↦ a X (f i)) (fun i ↦ a Y (g i))
    (fun i j hij hij' ↦ hinj i j ((a X).injective hij) ((a Y).injective hij')) (by
      intro γ i
      obtain ⟨j, hj, hj'⟩ := hs (stageLoop J α γ) i
      exact ⟨j, (congrArg (a X) hj).trans (ha _ _ _), (congrArg (a Y) hj').trans (ha _ _ _)⟩)
  let Z := J.inverse.obj W
  let c := J.counitIso.app W
  let b : Φ.obj Z ≃ W.obj.V := (a Z).trans
    (FintypeCat.equivEquivIso.symm ((forget₂ _ FintypeCat).mapIso c))
  have hm {T : C} (w : W ⟶ J.functor.obj T) (x : Φ.obj Z) :
      a T (Φ.map (J.functor.preimage (c.hom ≫ w)) x) = w.hom.hom (b x) := by
    have h := α.inv.naturality (J.functor.preimage (c.hom ≫ w))
    rw [Functor.comp_map, J.functor.map_preimage] at h
    exact ConcreteCategory.congr_hom h x
  exact ⟨Z, J.functor.preimage (c.hom ≫ u), J.functor.preimage (c.hom ≫ v), b.trans l,
    fun x ↦ ⟨(a X).injective ((hm u x).trans (hl _).1),
      (a Y).injective ((hm v x).trans (hl _).2)⟩⟩

end PairActions

section DiscretePairs

open IntermediateQuotient FintypeCatDiscrete

private theorem discrete_pairs (p : Points M A) (i : Locus) (hi : i ≠ .bar) :
    RealizesPairs (fiber (point p i)) := by
  classical
  intro I _ X Y f g hinj hf
  obtain ⟨s, hs⟩ := finite_detection (Φ := fiber (point p i)) (X := X) (Y := Y)
    (fun u v ↦ ∀ t, ∃ j, f j = u (f t) ∧ g j = v (g t)) hf
  obtain ⟨a⟩ := generator_nonempty D
  obtain ⟨N, hn⟩ := finite_stage_contains a i hi (insert X (insert Y s))
  let R := atStage a N M A i
  have hx : R X := hn X (Finset.mem_insert_self _ _)
  have hy : R Y := hn Y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨J, ⟨α⟩⟩ := finitestage a N p i hi
  obtain ⟨Z, u, v, l, hl⟩ := stage_pairs J α (X := ⟨X, hx⟩) (Y := ⟨Y, hy⟩) f g hinj
    (hs R (fun Z hz ↦ hn Z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))) hx hy)
  exact ⟨Z.obj, u.hom, v.hom, l, hl⟩

end DiscretePairs

section Components

private theorem regular_pair {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}
    (h : Detects Φ) (hp : RealizesPairs Φ) {X Y : C} {G : Type} [Group G]
    (q : Aut Φ →* G) (hq : Function.Surjective q)
    (f : G → Φ.obj X) (g : G → Φ.obj Y)
    (hinj : ∀ i j, f i = f j → g i = g j → i = j)
    (ha : ∀ (γ : Aut Φ) i, f (q γ * i) = γ.asIso.hom.app X (f i) ∧
      g (q γ * i) = γ.asIso.hom.app Y (g i)) :
    ∃ (Z : Pointed Φ) (u : Z.cover ⟶ X) (v : Z.cover ⟶ Y) (r : Regular Z q),
      ∀ x, Φ.map u x = f (r.label x) ∧ Φ.map v x = g (r.label x) := by
  have : Finite G := Finite.of_injective (fun i ↦ (f i, g i))
    (fun i j e ↦ hinj i j (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨Z, u, v, l, hl⟩ := hp (X := X) (Y := Y) f g hinj (fun γ i ↦ ⟨_, ha γ i⟩)
  let W : Pointed Φ := ⟨Z, l.symm 1⟩
  have hact (γ : Aut Φ) (x : Φ.obj Z) :
      l (γ.asIso.hom.app Z x) = q γ * l x := by
    apply hinj
    · exact (hl _).1.symm.trans ((PreGaloisCategory.mulAction_naturality Φ γ u x).symm.trans
        ((congrArg (γ.asIso.hom.app X) (hl x).1).trans (ha γ _).1.symm))
    · exact (hl _).2.symm.trans ((PreGaloisCategory.mulAction_naturality Φ γ v x).symm.trans
        ((congrArg (γ.asIso.hom.app Y) (hl x).2).trans (ha γ _).2.symm))
  obtain ⟨r, hr⟩ := regular_labels h W q hq l (l.apply_symm_apply 1) hact
  exact ⟨W, u, v, r, fun x ↦ by rw [hr]; exact hl x⟩

end Components

namespace Intermediate

open IntermediateQuotient
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "SubD" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)

variable (p : Points M A) (i : Locus)

/-- Paper: Complete IV.1.10.3, p. 407. The matching subgroup is closed. -/
theorem matching_closed : IsClosed (middle p i : Set (Aut (point p i).fiber × Dhat)) := by
  exact isClosed_eq ((thetaY p i).continuous.comp continuous_fst)
    ((lambdaV F D.v).continuous.comp continuous_snd)

/-- Paper: Complete IV.1.10.3, p. 407. Intersections with open product subgroups give a
neighbourhood basis at one in the group defined by θ_Y(g) = λ_v(d). -/
theorem matching_basis (s : Set (middle p i)) :
    s ∈ nhds 1 ↔ ∃ (V₀ : OpenSubgroup (Aut (point p i).fiber)) (U : OpenSubgroup Dhat),
      ∀ x : middle p i, x.val.1 ∈ V₀ → x.val.2 ∈ U → x ∈ s := by
  rw [nhds_subtype_eq_comap, nhds_prod_eq]
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp h
    obtain ⟨v, hv, u, hu, hsub⟩ := Filter.mem_prod_iff.mp ht
    obtain ⟨v', hv', vo, v1⟩ := mem_nhds_iff.mp hv
    obtain ⟨u', hu', uo, u1⟩ := mem_nhds_iff.mp hu
    obtain ⟨V₀, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one vo v1
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one uo u1
    exact ⟨V₀.toOpenSubgroup, U.toOpenSubgroup, fun x hx hy ↦
      hts (hsub ⟨hv' (hV hx), hu' (hU hy)⟩)⟩
  · rintro ⟨V₀, U, h⟩
    exact Filter.mem_comap.mpr ⟨_, Filter.prod_mem_prod (V₀.isOpen.mem_nhds V₀.one_mem)
      (U.isOpen.mem_nhds U.one_mem), fun x hx ↦ h x hx.1 hx.2⟩

/-- Paper: Complete IV.1.10.3, p. 407. Project the matching subgroup to the two finite
groups, retaining its actual image. -/
@[expose] def paired {G : Type} [Group G] (q : Aut (point p i).fiber →* G) (U : SubD) :
    middle p i →* G × (Fˣ ⧸ U.toSubgroup) :=
  (q.prodMap (project U)).comp (middle p i).subtype

/-- Paper: Complete IV.1.10.3, p. 407. The pointed connected component in the product of
the two pullbacks. Its sheets are exactly the orbit of (1,1). Its deck group is the
image of the matching subgroup, with our opposite convention. -/
structure Component {G : Type} [Group G] {q : Aut (point p i).fiber →* G}
    {Z : Pointed (point p i).fiber} (R : UniversalCovers.Regular Z q) (U : SubD) where
  scalarCover : IntermediateQuotient.Regular M (base A i) U
  level : Pointed (fiber (point p i))
  localMap : level.cover ⟶ (right M (base A i)).obj Z.cover
  scalarMap : level.cover ⟶ scalarCover.Y
  orbit : UniversalCovers.Regular level
    ((paired p i q U).rangeRestrict.comp (intergroup p i).toMulEquiv.toMonoidHom)
  localLabel : ∀ x, R.label ((fiber (point p i)).map localMap x) = (orbit.label x).val.1
  scalarLabel : ∀ x, Sheet (point p i) scalarCover
    ((fiber (point p i)).map scalarMap x) (orbit.label x).val.2

variable {I : Type} {G : I → Type} [∀ j, Group (G j)]
    {q : ∀ j, Aut (point p i).fiber →* G j} {X : I → Pointed (point p i).fiber}
    (R : ∀ j, UniversalCovers.Regular (X j) (q j))

section ComponentSheets

private theorem scalar_sheet_embedding {B : Base D} (z : Point M ⟨B, ⊤⟩) {N : SubD}
    (S : IntermediateQuotient.Regular M B N) :
    ∃ t : (Fˣ ⧸ N.toSubgroup) ↪ (fiber z).obj S.Y, (∀ r, Sheet z S (t r) r) ∧
      ∀ γ : Aut (fiber z), ∀ r, t (project N (scalar z γ) * r) =
        γ.asIso.hom.app S.Y (t r) := by
  classical
  choose t ht using fun r ↦ (sheet_unique z S r).exists
  have hi : Function.Injective t := by
    intro r s hrs
    by_contra h
    let b := (S.split z.x).symm (Pi.single r (1 : z.x.test.carrier))
    have hs : Sheet z S (t r) s := hrs.symm ▸ ht s
    have he := (ht r b).symm.trans (hs b)
    simp only [b, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
      map_one, map_zero] at he
    exact one_ne_zero he
  exact ⟨⟨t, hi⟩, ht, fun γ r ↦ (sheet_unique z S _).unique (ht _)
    (scalar_apply z S γ _ _ (ht r))⟩

private theorem right_action {B : Base D} (z : Point M ⟨B, ⊤⟩)
    (γ : Aut (fiber z)) (Y : Cover M ⟨B, ⊤⟩) (x : z.fiber.obj Y) :
    (rightPi z γ).asIso.hom.app Y x =
      γ.asIso.hom.app ((right M B).obj Y) x := by
  exact congrArg (fun σ : Aut z.fiber ↦ σ.asIso.hom.app Y x)
    (induced_apply (Ψ := fiber z) (right M B) (Iso.refl z.fiber) γ)

end ComponentSheets

section OneComponent

private theorem component_nonempty (hi : i ≠ .bar) {G : Type} [Group G]
    {q : Aut (point p i).fiber →* G} {Z : Pointed (point p i).fiber}
    (r : UniversalCovers.Regular Z q) (N : SubD) : Nonempty (Component p i r N) := by
  let z := point p i
  obtain ⟨S⟩ := regular_nonempty M (base A i) N
  obtain ⟨t, ht, hact⟩ := scalar_sheet_embedding z S
  let w := paired p i q N
  let b := w.rangeRestrict.comp (intergroup p i).toMulEquiv.toMonoidHom
  have hb : Function.Surjective b :=
    w.rangeRestrict_surjective.comp (intergroup p i).surjective
  let f (j : w.range) := r.label.symm j.val.1
  let g (j : w.range) := t j.val.2
  have inj (j j' : w.range) (hf : f j = f j') (hg : g j = g j') : j = j' :=
    Subtype.ext (Prod.ext (r.label.symm.injective hf) (t.injective hg))
  have hγ (γ : Aut (fiber z)) :
      (b γ).val = (q (rightPi z γ), project N (scalar z γ)) :=
    congrArg (q.prodMap (project N)) (intergroup_apply p i γ)
  have act (γ : Aut (fiber z)) (j : w.range) :
      f (b γ * j) = γ.asIso.hom.app ((right M (base A i)).obj Z.cover) (f j) ∧
      g (b γ * j) = γ.asIso.hom.app S.Y (g j) := by
    constructor
    · rw [← right_action z γ Z.cover]
      apply r.label.injective
      rw [r.action]
      dsimp only [f]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg (· * j.val.1) (congrArg Prod.fst (hγ γ))
    · exact (congrArg t (congrArg (· * j.val.2) (congrArg Prod.snd (hγ γ)))).trans (hact γ _)
  obtain ⟨X, u, v, o, ho⟩ := regular_pair (discrete_detects p i hi) (discrete_pairs p i hi)
    (X := (right M (base A i)).obj Z.cover) (Y := S.Y) b hb f g inj act
  exact ⟨⟨S, X, u, v, o, fun x ↦ (congrArg r.label (ho x).1).trans (r.label.apply_symm_apply _),
    fun x ↦ (ho x).2.symm ▸ ht (o.label x).val.2⟩⟩

end OneComponent

/-- Paper: Complete IV.1.10.3, p. 407. Existence of the pointed components at every
finite stage of each of the four spaces in (IV.1.8.1.1). -/
theorem components_exist (hi : i ≠ .bar) :
    Nonempty (∀ j U, Component p i (R j) U) := by
  exact ⟨fun j U ↦ (component_nonempty p i hi (R j) U).some⟩

section KernelBasis

open FintypeCatDiscrete
open scoped CategoryTheory.PreGaloisCategory

variable {C : Type 1} [Category.{1} C] {Φ : C ⥤ FintypeCat.{0}}
    {I : Type} {X : I → Pointed Φ} {G : I → Type} [∀ i, Group (G i)]
    {q : ∀ i, Aut Φ →* G i}

-- Exhaustivity makes the intersection of sheet stabilizers trivial. Compactness
-- of the complement of U then puts one stabilizer inside U.
private theorem kernel_basis (R : ∀ i, UniversalCovers.Regular (X i) (q i)) (hX : Represents X)
    (U : OpenSubgroup (Aut Φ)) : ∃ i, (q i).ker ≤ U.toSubgroup := by
  let S (i : I) := {γ : Aut Φ | γ • (X i).sheet = (X i).sheet}
  have hc (i) : IsClosed (S i) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have le {i : I} {Y : C} (f : (X i).cover ⟶ Y) {γ : Aut Φ} (hγ : γ ∈ S i) :
      γ • Φ.map f (X i).sheet = Φ.map f (X i).sheet :=
    (PreGaloisCategory.mulAction_naturality Φ γ f _).trans (congrArg (Φ.map f) hγ)
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨l, f, g, hf, hg⟩ := hX.common i j
    exact ⟨l, fun γ hγ ↦ by simpa only [S, Set.mem_ofPred_eq, hf] using le f hγ,
      fun γ hγ ↦ by simpa only [S, Set.mem_ofPred_eq, hg] using le g hγ⟩
  have hi : Disjoint (U : Set (Aut Φ))ᶜ (⋂ i, S i) := by
    refine Set.disjoint_left.mpr fun γ hγ hs ↦ hγ ?_
    have he : γ = 1 := by
      apply Aut.ext
      apply Iso.ext
      apply NatTrans.ext
      funext Y
      apply FintypeCat.hom_ext
      intro y
      obtain ⟨i, f, rfl⟩ := hX.exhaustive Y y
      exact le f (Set.mem_iInter.mp hs i)
    exact he.symm ▸ U.one_mem
  have := hX.inhabited
  obtain ⟨i, hi⟩ := U.isOpen.isClosed_compl.isCompact.elim_directed_family_closed S hc hi hd
  refine ⟨i, fun γ hγ ↦ Classical.byContradiction fun hg ↦ Set.disjoint_left.mp hi hg ?_⟩
  exact (R i).label.injective (((R i).action γ _).trans
    (by rw [MonoidHom.mem_ker.mp hγ, one_mul]))

end KernelBasis

section ScalarBasis

private theorem scalar_basis (U : OpenSubgroup Dhat) :
    ∃ N : SubD, (project N).ker ≤ U.toSubgroup := by
  let η : Fˣ →* Dhat := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Fˣ)).hom
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N : SubD := { toSubgroup := U.toSubgroup.comap η }
  refine ⟨N, ?_⟩
  have hs : ((project N).ker : Set Dhat) ⊆ (U : Set Dhat) := by
    rw [project_ker]
    exact closure_minimal (Set.image_subset_iff.mpr fun _ hx ↦ hx) U.isClosed
  exact hs

end ScalarBasis

/-- Paper: Complete IV.1.10.3, p. 407. Apply this to the corresponding row of the local
universal table. The system of components represents the fibre of W(Y). -/
theorem intermediate_universal (hi : i ≠ .bar) (hX : Represents X)
    (C : ∀ j U, Component p i (R j) U) :
    Represents (fun j : I × SubD ↦ (C j.1 j.2).level) := by
  apply represents_of_cofinal (discrete_detects p i hi) (fun j ↦ (C j.1 j.2).orbit)
  intro U
  let e₀ := intergroup p i
  obtain ⟨V₀, W₀, hw⟩ := (matching_basis p i (e₀.symm ⁻¹' (U : Set _))).mp
    ((U.isOpen.preimage e₀.symm.continuous).mem_nhds
      (show e₀.symm 1 ∈ U by rw [map_one]; exact U.one_mem))
  obtain ⟨j, hj⟩ := kernel_basis R hX V₀
  obtain ⟨N, hn⟩ := scalar_basis W₀
  refine ⟨(j, N), fun γ hγ ↦ ?_⟩
  have he : paired p i (q j) N (e₀ γ) = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hγ)
  have hg : e₀.symm (e₀ γ) ∈ U := hw (e₀ γ)
    (hj (MonoidHom.mem_ker.mpr (congrArg Prod.fst he)))
    (hn (MonoidHom.mem_ker.mpr (congrArg Prod.snd he)))
  rwa [e₀.symm_apply_apply] at hg

end Intermediate

end Masullo.PartIV.Chapter1.UniversalCovers
