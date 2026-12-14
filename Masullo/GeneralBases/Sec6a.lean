module

public import Masullo.GeneralBases.Sec3
public import StacksFrontier.AlgebraicGeometry.Crystalline.Scheme
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Masullo.GeneralBases.Sec6a_Imports

/-! # The affine basis of the global crystalline site

A chart remembers affine opens in both the base and the closed scheme. Refining
the base open is allowed in a covering. This gives the Zariski site of GB §6.1
on a basis, including when neither scheme is affine. -/

public section
noncomputable section

namespace Masullo.GlobalCris

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct Pointwise

universe u

/-- Paper: GB Definition 6.1.1, p. 30. The base has a quasi-coherent PD ideal.
Its powers extend to the extended ideal on X, expressed on affine charts. -/
structure Situation where
  S : DividedPowerScheme.{u}
  X : Scheme.{u}
  f : X ⟶ S.scheme
  extends_pd (V : S.scheme.affineOpens) (U : X.affineOpens) (h : U.1 ≤ f ⁻¹ᵁ V.1) :
    (S.dividedPowers.dividedPowers (op V.1)).Extends (f.appLE V.1 U.1 h).hom

variable {H : Situation.{u}}

/-- Paper: GB §6.1, p. 31. A pair of affine opens with the closed open over the base open. -/
structure Chart (H : Situation.{u}) where
  V : H.S.scheme.affineOpens
  U : H.X.affineOpens
  over : U.1 ≤ H.f ⁻¹ᵁ V.1

/-- Paper: GB §6.1, p. 31. The divided power ring of the chosen affine base open. -/
@[expose] def Chart.A (c : Chart H) : DividedPowerRing.{u} :=
  H.S.dividedPowers.toDividedPowerRing (op c.V.1)

/-- Paper: GB §6.1, p. 31. Sections of the closed open with their given base map. -/
@[expose] def Chart.base (c : Chart H) : CrisBase c.A where
  R := Γ(H.X, c.U.1)
  alg := (H.f.appLE c.V.1 c.U.1 c.over).hom.toAlgebra
  extends_pd := H.extends_pd c.V c.U c.over

/-- Paper: GB Definition 6.1.1, p. 30. An object on the affine basis. Section 2
supplies the surjective augmentation, the compatible PD kernel, and the bound.
On an affine, a bound m J^[k] = 0 implies n! J^[n] = 0 for n ≥ max(m,k). -/
structure Object (H : Situation.{u}) where
  chart : Chart H
  D : Cris chart.base

/-- Paper: GB Definition 6.1.1(i), p. 30. Every affine basis object has a
single positive factorial bound on its PD ideal. -/
theorem Object.factorial_bound (T : Object H) :
    ∃ n : ℕ+, (((n : ℕ).factorial : T.D.B) • T.D.B.dividedPowers.pdFiltration n) = ⊥ := by
  obtain ⟨m, k, h⟩ := T.D.bounded
  let n : ℕ+ := ⟨max (m : ℕ) (k : ℕ), m.pos.trans_le (le_max_left _ _)⟩
  have hk : (k : ℕ) ≤ (n : ℕ) := le_max_right _ _
  have hm : (m : ℕ) ≤ (n : ℕ) := le_max_left _ _
  obtain ⟨d, hd⟩ := Nat.dvd_factorial m.pos hm
  refine ⟨n, le_bot_iff.mp ?_⟩
  calc
    _ = (d : T.D.B) • ((m : ℕ) : T.D.B) • T.D.B.dividedPowers.pdFiltration n := by
      rw [hd, Nat.cast_mul, mul_comm, mul_smul]
    _ ≤ (d : T.D.B) • ((m : ℕ) : T.D.B) • T.D.B.dividedPowers.pdFiltration k :=
      smul_mono_right _ (smul_mono_right _ (T.D.B.dividedPowers.pdFiltration_antitone hk))
    _ = ⊥ := by rw [h, Submodule.smul_bot']

/-- Paper: GB Definition 6.1.1, p. 30. A geometric arrow restricts the two
opens and gives a PD map in the reverse direction over their base and quotient. -/
@[ext] structure Hom (T T' : Object H) where
  baseLE : T.chart.V.1 ≤ T'.chart.V.1
  openLE : T.chart.U.1 ≤ T'.chart.U.1
  ring : T'.D.B →+* T.D.B
  pd : T'.D.B.dividedPowers.IsDPMorphism T.D.B.dividedPowers ring
  base_comm (a : T'.chart.A) : ring (algebraMap _ T'.D.B a) =
    algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE baseLE).op a)
  aug_comm (b : T'.D.B) : T.D.augmentation (ring b) =
    H.X.presheaf.map (homOfLE openLE).op (T'.D.augmentation b)

instance instObjectCategory : Category (Object H) where
  Hom := Hom
  id T := ⟨le_rfl, le_rfl, RingHom.id _, (DividedPowers.DPMorphism.id _).isDPMorphism,
    fun a ↦ by simp [id], fun b ↦ by simp [id]⟩
  comp f g := ⟨f.baseLE.trans g.baseLE, f.openLE.trans g.openLE, f.ring.comp g.ring,
    f.pd.comp _ g.pd, fun a ↦ by
      refine (congrArg f.ring (g.base_comm a)).trans ((f.base_comm _).trans ?_)
      exact congrArg (algebraMap _ _ ) ((ConcreteCategory.congr_hom
        (H.S.scheme.presheaf.map_comp (homOfLE g.baseLE).op (homOfLE f.baseLE).op) a).symm),
    fun b ↦ by
      refine (f.aug_comm (g.ring b)).trans ((congrArg _ (g.aug_comm b)).trans ?_)
      exact (ConcreteCategory.congr_hom
        (H.X.presheaf.map_comp (homOfLE g.openLE).op (homOfLE f.openLE).op) _).symm⟩

/-- Paper: GB Definition 6.1.1, p. 30. Open restrictions are cartesian on the
closed ideal and open immersions on the thickening. -/
@[expose] def IsRestriction {T T' : Object H} (f : T ⟶ T') : Prop :=
  IsOpenImmersion (Spec.map (CommRingCat.ofHom f.ring)) ∧ T'.D.B.ideal.map f.ring = T.D.B.ideal

/-- Paper: GB Definition 6.1.1, p. 30. Zariski covers of the ambient affine
thickening generate the topology, including refinements of the chosen charts. -/
@[expose] def zariski (H : Situation.{u}) : GrothendieckTopology (Object H) :=
  sInf {J | ∀ (T : Object H) (s : Sieve T),
    (∀ p : PrimeSpectrum T.D.B, ∃ (T' : Object H) (f : T' ⟶ T),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring)) → s ∈ J T}

/-- Paper: GB Definition 6.1.1, p. 30. Sections of the crystalline structure
presheaf on a basis object are the ambient ring. -/
@[expose] def rings (H : Situation.{u}) : (Object H)ᵒᵖ ⥤ RingCat.{u} where
  obj T := RingCat.of T.unop.D.B
  map f := RingCat.ofHom f.unop.ring

section

private def ambientSpec (H : Situation.{u}) : Object H ⥤ Scheme.{u} where
  obj T := Spec (CommRingCat.of T.D.B)
  map f := Spec.map (CommRingCat.ofHom f.ring)
  map_id _ := Spec.map_id _
  map_comp f g := Spec.map_comp (CommRingCat.ofHom g.ring) (CommRingCat.ofHom f.ring)

private def closedToAmbient (T : Object H) :
    Spec Γ(H.X, T.chart.U.1) ⟶ (ambientSpec H).obj T :=
  Spec.map (CommRingCat.ofHom T.D.augmentation.toRingHom)

private theorem closedToAmbient_homeomorph (T : Object H) :
    IsHomeomorph (closedToAmbient T) := by
  apply PrimeSpectrum.isHomeomorph_comap T.D.augmentation.toRingHom
  · intro x
    obtain ⟨y, hy⟩ := T.D.surjective x
    exact ⟨1, Nat.zero_lt_one, y, hy.trans (pow_one x).symm⟩
  rw [T.D.ker_eq]
  obtain ⟨n, hn⟩ := T.factorial_bound
  intro x hx
  refine mem_nilradical.mpr ⟨n, ?_⟩
  rw [← T.D.B.dividedPowers.factorial_mul_dpow_eq_pow hx, ← Ideal.mem_bot, ← hn]
  exact Submodule.smul_mem_pointwise_smul _ _ _
    (T.D.B.dividedPowers.dpow_mem_pdFiltration_of_le le_rfl hx)

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange in
private theorem base_ideal_restrict (S : DividedPowerScheme.{u}) (V W : S.scheme.affineOpens)
    (h : W.1 ≤ V.1) :
    (sectionIdeal S.scheme.sheaf S.ideal (op V.1)).map
      (S.scheme.presheaf.map (homOfLE h).op).hom =
      sectionIdeal S.scheme.sheaf S.ideal (op W.1) := by
  let : Algebra Γ(S.scheme, V.1) Γ(S.scheme, W.1) := algebraOfLE S.scheme h
  let φ := (S.scheme.presheaf.map (homOfLE h).op).hom
  let M : S.scheme.Modules := S.ideal.toSheafOfModules
  let : M.IsQuasicoherent := S.isQuasicoherent
  let := moduleOfLE M h
  let := isScalarTowerOfLE M h
  have hM := isBaseChange_restrictₗ M W.2 V.2 h
  let I := (sectionIdeal S.scheme.sheaf S.ideal (op V.1)).map φ
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro x hx
    exact S.ideal.toSubmodule.map_mem (homOfLE h).op hx
  · intro x hx
    refine hM.inductionOn (motive := fun y : Γ(M, W.1) ↦ y.val ∈ I)
      (⟨x, hx⟩ : Γ(M, W.1)) ?_ ?_ ?_
    · intro y
      exact Ideal.mem_map_of_mem φ y.2
    · intro r y hy
      exact I.mul_mem_left r hy
    · intro y z hy hz
      exact I.add_mem hy hz

private theorem localization_compatible {A A' B : DividedPowerRing.{u}} {L : Type u}
    [CommRing L] [Algebra B L] (b : B) [IsLocalization.Away b L]
    {i : A →+* B} {j : A' →+* L} {v : A →+* A'}
    (hv : A.dividedPowers.IsDPMorphism A'.dividedPowers v) (hI : A.ideal.map v = A'.ideal)
    (h : j.comp v = (algebraMap B L).comp i) (hi : DividedPowerRing.IsCompatible A B i) :
    DividedPowerRing.IsCompatible A'
      (.of L _ (B.dividedPowers.mapOfIsLocalization (.powers b) L)) j := by
  obtain ⟨γ, hA, hB⟩ := hi
  let l := algebraMap B L
  let ε := γ.mapOfIsLocalization (.powers b) L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  have hε := γ.isDPMorphism_mapOfIsLocalization (.powers b) L
  have hδ : δ.IsDPMorphism ε (RingHom.id L) :=
    (B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers b) L ε _).2
      (hε.comp _ hB)
  have hAA' : A.dividedPowers.IsDPMorphism ε (j.comp v) := h ▸ hε.comp _ hA
  have hA' : A'.dividedPowers.IsDPMorphism ε j :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ hI.symm hv hAA'
  have he : (B.ideal + A.ideal.map i).map l = B.ideal.map l + A'.ideal.map j := by
    rw [Ideal.add_eq_sup, Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map, ← hI,
      Ideal.map_map, h]
  change ∃ γ' : DividedPowers (B.ideal.map l + A'.ideal.map j),
    A'.dividedPowers.IsDPMorphism γ' j ∧ δ.IsDPMorphism γ' (RingHom.id L)
  rw [← he]
  exact ⟨ε, hA', hδ⟩

private def Away {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (b : R) : Prop :=
  letI := φ.toAlgebra
  IsLocalization.Away b B

private theorem restrictCris_away {A A' : DividedPowerRing.{u}} {S : CrisBase A} {S' : CrisBase A'}
    (T : Cris S) (a : A) (b : T.B) (hab : algebraMap A T.B a ∣ b)
    (v : A →+* A') (w : S.R →+* S'.R)
    (hv : letI := v.toAlgebra; IsLocalization.Away a A')
    (hw : letI := w.toAlgebra; IsLocalization.Away (T.augmentation b) S'.R)
    (hvdp : A.dividedPowers.IsDPMorphism A'.dividedPowers v)
    (hvI : A.ideal.map v = A'.ideal)
    (hbase : (algebraMap A' S'.R).comp v = w.comp (algebraMap A S.R)) :
    ∃ (D : Cris S') (f : T.B →+* D.B),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) ∧ T.B.ideal.map f = D.B.ideal ∧
      Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.basicOpen b ∧
      T.B.dividedPowers.IsDPMorphism D.B.dividedPowers f ∧
      f.comp (algebraMap A T.B) = (algebraMap A' D.B).comp v ∧
      D.augmentation.toRingHom.comp f = w.comp T.augmentation.toRingHom ∧ Away f b := by
  let : Algebra A A' := v.toAlgebra
  let : Algebra S.R S'.R := w.toAlgebra
  let L := Localization.Away b
  let l := algebraMap T.B L
  let i := algebraMap A T.B
  let φ : A' →+* L := IsLocalization.Away.lift a
    (g := l.comp i) (IsLocalization.Away.isUnit_of_dvd (S := L) b hab)
  have hφ : φ.comp v = l.comp i := IsLocalization.Away.lift_comp a (g := l.comp i) _
  let δ := T.B.dividedPowers.mapOfIsLocalization (.powers b) L
  let B := DividedPowerRing.of L _ δ
  let : Algebra A' B := φ.toAlgebra
  let π := T.augmentation.toRingHom
  have hpow : (Submonoid.powers b).map π = .powers (T.augmentation b) :=
    Submonoid.map_powers π b
  have : IsLocalization ((Submonoid.powers b).map π) S'.R := hpow.symm ▸ hw
  let α : L →+* S'.R := IsLocalization.map _ π (Submonoid.powers b).le_comap_map
  have hα : α.comp l = w.comp π :=
    IsLocalization.map_comp (M := .powers b) (T := (Submonoid.powers b).map π)
      (Submonoid.powers b).le_comap_map
  have hπ : π.comp i = algebraMap A S.R := RingHom.ext T.augmentation.commutes
  have hc : α.comp φ = algebraMap A' S'.R := by
    apply IsLocalization.ringHom_ext (.powers a)
    change (α.comp φ).comp v = (algebraMap A' S'.R).comp v
    rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hα, RingHom.comp_assoc, hπ, hbase]
  have hpd := T.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
  have hbound : ∃ m n : ℕ+, ((m : ℕ) : L) • δ.pdFiltration n = ⊥ := by
    obtain ⟨m, n, hn⟩ := T.bounded
    refine ⟨m, n, ?_⟩
    rw [← hpd.map_pdFiltration_eq rfl n, ← map_natCast l, ← Ideal.map_pointwise_smul,
      hn, Ideal.map_bot]
  let D : Cris S' := {
    B := B
    alg := φ.toAlgebra
    compatible := localization_compatible b hvdp hvI hφ T.compatible
    augmentation := { __ := α, commutes' := RingHom.congr_fun hc }
    surjective := IsLocalization.map_surjective_of_surjective (.powers b) L S'.R
      (g := π) T.surjective
    ker_eq := (IsLocalization.ker_map (S := L) S'.R π hpow).trans
      (congrArg (Ideal.map l) T.ker_eq)
    bounded := hbound }
  exact ⟨D, l, Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of T.B) b, rfl,
    PrimeSpectrum.localization_away_comap_range L b, hpd, hφ.symm, hα, by
      dsimp only [Away, l]
      rw [toAlgebra_algebraMap]
      infer_instance⟩

private theorem restrictCris {A A' : DividedPowerRing.{u}} {S : CrisBase A} {S' : CrisBase A'}
    (T : Cris S) (a : A) (b : T.B) (hab : algebraMap A T.B a ∣ b)
    (v : A →+* A') (w : S.R →+* S'.R)
    (hv : letI := v.toAlgebra; IsLocalization.Away a A')
    (hw : letI := w.toAlgebra; IsLocalization.Away (T.augmentation b) S'.R)
    (hvdp : A.dividedPowers.IsDPMorphism A'.dividedPowers v)
    (hvI : A.ideal.map v = A'.ideal)
    (hbase : (algebraMap A' S'.R).comp v = w.comp (algebraMap A S.R)) :
    ∃ (D : Cris S') (f : T.B →+* D.B),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) ∧ T.B.ideal.map f = D.B.ideal ∧
      Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.basicOpen b ∧
      T.B.dividedPowers.IsDPMorphism D.B.dividedPowers f ∧
      f.comp (algebraMap A T.B) = (algebraMap A' D.B).comp v ∧
      D.augmentation.toRingHom.comp f = w.comp T.augmentation.toRingHom := by
  obtain ⟨D, f, h₁, h₂, h₃, h₄, h₅, h₆, _⟩ :=
    restrictCris_away T a b hab v w hv hw hvdp hvI hbase
  exact ⟨D, f, h₁, h₂, h₃, h₄, h₅, h₆⟩

private theorem exists_basicRestriction_away (T : Object H) (a : T.chart.A) (b : T.D.B)
    (hab : algebraMap T.chart.A T.D.B a ∣ b) :
    ∃ (T' : Object H) (f : T' ⟶ T), T'.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) a ∧
      T'.chart.U.1 = H.X.basicOpen (U := T.chart.U.1) (T.D.augmentation b) ∧
      IsRestriction f ∧ Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen b ∧ Away f.ring b := by
  let Va := H.S.scheme.basicOpen (U := T.chart.V.1) a
  let ab : Γ(H.X, T.chart.U.1) := T.D.augmentation b
  let Ub := H.X.basicOpen (U := T.chart.U.1) ab
  let ha := H.S.scheme.basicOpen_le (U := T.chart.V.1) a
  let hb := H.X.basicOpen_le (U := T.chart.U.1) ab
  have hover : Ub ≤ H.f ⁻¹ᵁ Va := by
    let π : T.D.B →+* Γ(H.X, T.chart.U.1) := T.D.augmentation.toRingHom
    have hd : π (algebraMap T.chart.A T.D.B a) ∣ ab := map_dvd π hab
    obtain ⟨d, hd⟩ := hd
    have he : ab = H.f.appLE T.chart.V.1 T.chart.U.1 T.chart.over a * d :=
      hd.trans (congrArg (· * d) (T.D.augmentation.commutes a))
    dsimp only [Ub, Va]
    rw [he, H.X.basicOpen_mul,
      Scheme.basicOpen_appLE H.f T.chart.U.1 T.chart.V.1 T.chart.over a]
    exact inf_le_left.trans inf_le_right
  let c : Chart H := ⟨⟨Va, T.chart.V.2.basicOpen a⟩, ⟨Ub, T.chart.U.2.basicOpen ab⟩, hover⟩
  let v : T.chart.A →+* c.A := (H.S.scheme.presheaf.map (homOfLE ha).op).hom
  let w : T.chart.base.R →+* c.base.R := (H.X.presheaf.map (homOfLE hb).op).hom
  have hbase : (algebraMap c.A c.base.R).comp v = w.comp (algebraMap T.chart.A T.chart.base.R) :=
    congrArg CommRingCat.Hom.hom ((H.f.map_appLE hover (homOfLE ha).op).trans
      (H.f.appLE_map T.chart.over (homOfLE hb).op).symm)
  obtain ⟨D, l, hl, hI, hr, hpd, hv, hw, hloc⟩ := restrictCris_away T.D a b hab v w
    (T.chart.V.2.isLocalization_basicOpen a) (T.chart.U.2.isLocalization_basicOpen ab)
    (H.S.dividedPowers.naturality (homOfLE ha).op) (base_ideal_restrict H.S T.chart.V c.V ha) hbase
  let T' : Object H := ⟨c, D⟩
  let f : T' ⟶ T := ⟨ha, hb, l, hpd, RingHom.congr_fun hv, RingHom.congr_fun hw⟩
  exact ⟨T', f, rfl, rfl, ⟨hl, hI⟩, hr, hloc⟩

private theorem exists_basicRestriction (T : Object H) (a : T.chart.A) (b : T.D.B)
    (hab : algebraMap T.chart.A T.D.B a ∣ b) :
    ∃ (T' : Object H) (f : T' ⟶ T), T'.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) a ∧
      T'.chart.U.1 = H.X.basicOpen (U := T.chart.U.1) (T.D.augmentation b) ∧
      IsRestriction f ∧ Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen b := by
  obtain ⟨U, f, hv, hu, hf, hr, _⟩ := exists_basicRestriction_away T a b hab
  exact ⟨U, f, hv, hu, hf, hr⟩

private theorem affineRes_epi {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : U ≤ V) :
    Epi (X.presheaf.map (homOfLE e).op) := by
  let φ := X.presheaf.map (homOfLE e).op
  have : IsOpenImmersion (Spec.map φ ≫ hV.fromSpec) :=
    (hV.map_fromSpec hU _).symm ▸ inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : IsOpenImmersion (Spec.map φ) := IsOpenImmersion.of_comp _ hV.fromSpec
  constructor
  intro Z i j h
  apply Spec.map_injective
  apply (cancel_mono (Spec.map φ)).mp
  simpa only [Spec.map_comp] using congrArg Spec.map h

private theorem hom_eq_of_ring_eq {T W : Object H} {f g : T ⟶ W} (h : f.ring = g.ring) :
    f = g := Hom.ext h

private theorem restriction_factor {T V W : Object H} (f : V ⟶ T) (hf : IsRestriction f)
    (g : W ⟶ T) (hV : W.chart.V.1 ≤ V.chart.V.1) (hU : W.chart.U.1 ≤ V.chart.U.1)
    (hr : Set.range ((ambientSpec H).map g) ⊆ Set.range ((ambientSpec H).map f)) :
    ∃ k : W ⟶ V, k ≫ f = g := by
  let F := ambientSpec H
  have : IsOpenImmersion (F.map f) := hf.1
  let d : Spec (CommRingCat.of W.D.B) ⟶ Spec (CommRingCat.of V.D.B) :=
    @IsOpenImmersion.lift _ _ _ (F.map f) (F.map g) hf.1 hr
  let k := (Spec.preimage d).hom
  have hk : k.comp f.ring = g.ring := by
    suffices h : CommRingCat.ofHom (k.comp f.ring) = CommRingCat.ofHom g.ring by
      exact congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage d) ≫ F.map f = F.map g
    rw [Spec.map_preimage]
    exact @IsOpenImmersion.lift_fac _ _ _ (F.map f) (F.map g) hf.1 hr
  have hpd : V.D.B.dividedPowers.IsDPMorphism W.D.B.dividedPowers k :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ hf.2.symm f.pd (hk.symm ▸ g.pd)
  refine ⟨⟨hV, hU, k, hpd, ?_, ?_⟩, hom_eq_of_ring_eq hk⟩
  · let v := H.S.scheme.presheaf.map (homOfLE f.baseLE).op
    let w := H.S.scheme.presheaf.map (homOfLE hV).op
    have : Epi v := affineRes_epi V.chart.V.2 T.chart.V.2 f.baseLE
    have h : v ≫ CommRingCat.ofHom (k.comp (algebraMap V.chart.A V.D.B)) =
        v ≫ w ≫ CommRingCat.ofHom (algebraMap W.chart.A W.D.B) := by
      ext x
      have hx := ConcreteCategory.congr_hom
        (H.S.scheme.presheaf.map_comp (homOfLE f.baseLE).op (homOfLE hV).op) x
      exact (congrArg k (f.base_comm x).symm).trans <|
        (RingHom.congr_fun hk _).trans <| (g.base_comm x).trans <|
          congrArg (algebraMap W.chart.A W.D.B) hx
    exact ConcreteCategory.congr_hom ((cancel_epi v).mp h)
  · let v := H.X.presheaf.map (homOfLE f.openLE).op
    let w := H.X.presheaf.map (homOfLE hU).op
    have : Epi (CommRingCat.ofHom f.ring) := by
      constructor
      intro Z i j h
      apply Spec.map_injective
      apply (cancel_mono (F.map f)).mp
      change Spec.map i ≫ Spec.map (CommRingCat.ofHom f.ring) =
        Spec.map j ≫ Spec.map (CommRingCat.ofHom f.ring)
      simpa only [Spec.map_comp] using congrArg Spec.map h
    have h : CommRingCat.ofHom f.ring ≫ CommRingCat.ofHom (W.D.augmentation.toRingHom.comp k) =
        CommRingCat.ofHom f.ring ≫ CommRingCat.ofHom V.D.augmentation.toRingHom ≫ w := by
      ext x
      have hx := ConcreteCategory.congr_hom
        (H.X.presheaf.map_comp (homOfLE f.openLE).op (homOfLE hU).op) (T.D.augmentation x)
      exact (congrArg W.D.augmentation (RingHom.congr_fun hk x)).trans <|
        (g.aug_comm x).trans <| hx.trans (congrArg w (f.aug_comm x).symm)
    exact ConcreteCategory.congr_hom ((cancel_epi (CommRingCat.ofHom f.ring)).mp h)

private def closedMap {V T : Object H} (f : V ⟶ T) :
    Spec Γ(H.X, V.chart.U.1) ⟶ Spec Γ(H.X, T.chart.U.1) :=
  Spec.map (H.X.presheaf.map (homOfLE f.openLE).op)

private theorem closedMap_toAmbient {V T : Object H} (f : V ⟶ T) :
    closedMap f ≫ closedToAmbient T = closedToAmbient V ≫ (ambientSpec H).map f := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact (f.aug_comm x).symm

private theorem closedMap_fromSpec {V T : Object H} (f : V ⟶ T) :
    closedMap f ≫ T.chart.U.2.fromSpec = V.chart.U.2.fromSpec :=
  T.chart.U.2.map_fromSpec V.chart.U.2 _

private theorem mem_basicOpen_augmentation (W : Object H) (b : W.D.B)
    (p : Spec Γ(H.X, W.chart.U.1)) :
    closedToAmbient W p ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum W.D.B)) ↔
      W.chart.U.2.fromSpec p ∈ H.X.basicOpen (U := W.chart.U.1) (W.D.augmentation b) := by
  have e := W.chart.U.2.fromSpec_preimage_basicOpen (W.D.augmentation b)
  exact (SetLike.ext_iff.mp e p).symm

private theorem closed_point_in_chart {T V W : Object H} (f : V ⟶ T) (g : W ⟶ T)
    (q : Spec Γ(H.X, W.chart.U.1))
    (hp : (ambientSpec H).map g (closedToAmbient W q) ∈ Set.range ((ambientSpec H).map f)) :
    W.chart.U.2.fromSpec q ∈ V.chart.U.1 := by
  let F := ambientSpec H
  obtain ⟨p', he⟩ := hp
  obtain ⟨q', rfl⟩ := (closedToAmbient_homeomorph V).surjective p'
  have hcf := congrArg (fun t : Spec Γ(H.X, V.chart.U.1) ⟶ F.obj T ↦ t q')
    (closedMap_toAmbient f)
  have hcg := congrArg (fun t : Spec Γ(H.X, W.chart.U.1) ⟶ F.obj T ↦ t q)
    (closedMap_toAmbient g)
  have hq : closedMap f q' = closedMap g q :=
    (closedToAmbient_homeomorph T).injective <| hcf.trans (he.trans hcg.symm)
  have hcf' := congrArg (fun t : Spec Γ(H.X, V.chart.U.1) ⟶ H.X ↦ t q')
    (closedMap_fromSpec f)
  have hcg' := congrArg (fun t : Spec Γ(H.X, W.chart.U.1) ⟶ H.X ↦ t q)
    (closedMap_fromSpec g)
  have he' := hcf'.symm.trans ((congrArg T.chart.U.2.fromSpec hq).trans hcg')
  change W.chart.U.2.fromSpec q ∈ (V.chart.U.1 : Set H.X)
  rw [← he', ← V.chart.U.2.range_fromSpec]
  exact Set.mem_range_self q'

private theorem exists_local_factor_away {T V W : Object H} (f : V ⟶ T) (hf : IsRestriction f)
    (g : W ⟶ T) (p : (ambientSpec H).obj W)
    (hp : (ambientSpec H).map g p ∈ Set.range ((ambientSpec H).map f)) :
    ∃ (Z : Object H) (l : Z ⟶ W) (k : Z ⟶ V),
      IsRestriction l ∧ p ∈ Set.range ((ambientSpec H).map l) ∧ k ≫ f = l ≫ g ∧
      ∃ (a : W.chart.A) (b : W.D.B), algebraMap W.chart.A W.D.B a ∣ b ∧
        Z.chart.V.1 = H.S.scheme.basicOpen (U := W.chart.V.1) a ∧
        Set.range (PrimeSpectrum.comap l.ring) = PrimeSpectrum.basicOpen b ∧ Away l.ring b := by
  let F := ambientSpec H
  obtain ⟨q, rfl⟩ := (closedToAmbient_homeomorph W).surjective p
  let x := W.chart.U.2.fromSpec q
  have hxW : x ∈ W.chart.U.1 := by
    change x ∈ (W.chart.U.1 : Set H.X)
    rw [← W.chart.U.2.range_fromSpec]
    exact Set.mem_range_self q
  have hxV : x ∈ V.chart.U.1 := closed_point_in_chart f g q hp
  obtain ⟨a, haV, ha⟩ := W.chart.V.2.exists_basicOpen_le
    (⟨H.f x, V.chart.over hxV⟩ : V.chart.V.1) (W.chart.over hxW)
  obtain ⟨c, hcV, hc⟩ := W.chart.U.2.exists_basicOpen_le (⟨x, hxV⟩ : V.chart.U.1) hxW
  obtain ⟨b, hb⟩ := W.D.surjective c
  have hbq := (mem_basicOpen_augmentation W b q).2 (hb.symm ▸ hc)
  let d := algebraMap W.chart.A W.D.B a
  have hdq : closedToAmbient W q ∈ (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum W.D.B)) := by
    apply (mem_basicOpen_augmentation W d q).2
    have he' : W.D.augmentation d = H.f.appLE W.chart.V.1 W.chart.U.1 W.chart.over a :=
      W.D.augmentation.commutes a
    rw [he', Scheme.basicOpen_appLE H.f W.chart.U.1 W.chart.V.1 W.chart.over a]
    exact ⟨hxW, ha⟩
  have : IsOpenImmersion (F.map f) := hf.1
  obtain ⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, heq, heV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show closedToAmbient W q ∈ (F.map g) ⁻¹' Set.range (F.map f) from hp)
      ((F.map f).isOpenEmbedding.isOpen_range.preimage (F.map g).continuous)
  obtain ⟨Z, l, hZV, hZU, hl, hr, hloc⟩ :=
    exists_basicRestriction_away W a (d * (b * e)) (dvd_mul_right _ _)
  have hU : Z.chart.U.1 ≤ V.chart.U.1 := by
    let π : W.D.B →+* Γ(H.X, W.chart.U.1) := W.D.augmentation.toRingHom
    have he' : π (d * (b * e)) = π d * (c * π e) := by
      rw [map_mul, map_mul, show π b = c from hb]
    rw [hZU]
    change H.X.basicOpen (π (d * (b * e))) ≤ V.chart.U.1
    rw [he', H.X.basicOpen_mul, H.X.basicOpen_mul]
    exact inf_le_right.trans (inf_le_left.trans hcV)
  have hr' : Set.range (F.map l) = (PrimeSpectrum.basicOpen (d * (b * e)) : Set (PrimeSpectrum W.D.B)) := hr
  have hV : Z.chart.V.1 ≤ V.chart.V.1 := by
    rw [hZV]
    exact haV
  obtain ⟨k, hk⟩ := restriction_factor f hf (l ≫ g) hV hU (by
    rw [Functor.map_comp]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply heV
    have hy := Set.mem_range_self (f := F.map l) y
    rw [hr'] at hy
    rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul] at hy
    exact hy.2.2)
  refine ⟨Z, l, k, hl, ?_, hk, a, d * (b * e), dvd_mul_right _ _, hZV, hr, hloc⟩
  rw [hr', PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
  exact ⟨hdq, hbq, heq⟩

private theorem exists_local_factor {T V W : Object H} (f : V ⟶ T) (hf : IsRestriction f)
    (g : W ⟶ T) (p : (ambientSpec H).obj W)
    (hp : (ambientSpec H).map g p ∈ Set.range ((ambientSpec H).map f)) :
    ∃ (Z : Object H) (l : Z ⟶ W) (k : Z ⟶ V),
      IsRestriction l ∧ p ∈ Set.range ((ambientSpec H).map l) ∧ k ≫ f = l ≫ g := by
  obtain ⟨Z, l, k, hl, hq, e, _⟩ := exists_local_factor_away f hf g p hp
  exact ⟨Z, l, k, hl, hq, e⟩

private theorem scheme_hom_eq_locally {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, ∃ (W : Scheme.{u}) (l : W ⟶ X), IsOpenImmersion l ∧
      x ∈ Set.range l ∧ l ≫ f = l ≫ g) : f = g := by
  choose W l hl hx hfg using h
  let U : X.OpenCover := Scheme.Cover.mkOfCovers X W l (fun x ↦ ⟨x, hx x⟩) hl
  exact U.hom_ext f g hfg

private theorem compatible_on_intersection {X V W : Object H}
    (f : V ⟶ X) (g : W ⟶ X) (hg : IsRestriction g) {E : Scheme.{u}}
    (d : (ambientSpec H).obj V ⟶ E) (e : (ambientSpec H).obj W ⟶ E)
    (h : ∀ {Z} (l : Z ⟶ V) (k : Z ⟶ W), l ≫ f = k ≫ g →
      (ambientSpec H).map l ≫ d = (ambientSpec H).map k ≫ e) :
    pullback.fst ((ambientSpec H).map f) ((ambientSpec H).map g) ≫ d =
      pullback.snd ((ambientSpec H).map f) ((ambientSpec H).map g) ≫ e := by
  let F := ambientSpec H
  have : IsOpenImmersion (F.map g) := hg.1
  let fst := pullback.fst (F.map f) (F.map g)
  let snd := pullback.snd (F.map f) (F.map g)
  have hfst : IsOpenImmersion fst := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
  have hpb : fst ≫ F.map f = snd ≫ F.map g := pullback.condition
  apply scheme_hom_eq_locally
  intro p
  have hp : F.map f (fst p) ∈ Set.range (F.map g) :=
    ⟨snd p, (congrArg (fun m ↦ m p) hpb).symm⟩
  obtain ⟨Z, l, k, hl, ⟨z, hz⟩, hk⟩ := exists_local_factor g hg f (fst p) hp
  have hm : F.map l ≫ F.map f = F.map k ≫ F.map g := by rw [← F.map_comp, ← F.map_comp, hk]
  let t := pullback.lift (F.map l) (F.map k) hm
  have h₁ : t ≫ fst = F.map l := pullback.lift_fst _ _ _
  have h₂ : t ≫ snd = F.map k := pullback.lift_snd _ _ _
  have ht : IsOpenImmersion (t ≫ fst) := h₁.symm ▸ hl.1
  refine ⟨F.obj Z, t, IsOpenImmersion.of_comp t fst, ⟨z, ?_⟩, ?_⟩
  · exact fst.isOpenEmbedding.injective ((congrArg (fun m ↦ m z) h₁).trans hz)
  · rw [← Category.assoc, ← Category.assoc, h₁, h₂]
    exact h l k hk.symm

private theorem ambient_glue {X : Object H} (s : Sieve X)
    (hs : ∀ p : (ambientSpec H).obj X, ∃ (Y : Object H) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec H).map f))
    (E : Scheme.{u}) :
    Presieve.IsSheafFor ((ambientSpec H).op ⋙ yoneda.obj E) s.arrows := by
  let F := ambientSpec H
  choose Y f hfs hf hp using hs
  let U : (F.obj X).OpenCover := Scheme.Cover.mkOfCovers (F.obj X) (fun i ↦ F.obj (Y i))
    (fun i ↦ F.map (f i)) (fun x ↦ ⟨x, hp x⟩) (fun i ↦ (hf i).1)
  intro t ht
  let d (i : U.I₀) : U.X i ⟶ E := t (f i) (hfs i)
  have hglue : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ d i =
      pullback.snd (U.f i) (U.f j) ≫ d j := by
    intro i j
    apply compatible_on_intersection (f i) (f j) (hf j)
    intro Z l k hk
    exact ht l k (hfs i) (hfs j) hk
  let v := U.glueMorphisms d hglue
  have hv (i : U.I₀) : U.f i ≫ v = d i := U.ι_glueMorphisms _ _ i
  refine ⟨v, ?_, ?_⟩
  · intro W g hg
    change F.map g ≫ v = t g hg
    apply scheme_hom_eq_locally
    intro p
    let i : U.I₀ := F.map g p
    obtain ⟨Z, l, k, hl, hp', hk⟩ := exists_local_factor (f i) (hf i) g p (hp i)
    refine ⟨F.obj Z, F.map l, hl.1, hp', ?_⟩
    have hcomp : F.map l ≫ F.map g = F.map k ≫ U.f i := by
      change F.map l ≫ F.map g = F.map k ≫ F.map (f i)
      rw [← F.map_comp, ← F.map_comp, hk]
    calc
      _ = (F.map k ≫ U.f i) ≫ v :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hcomp)
      _ = F.map k ≫ d i := (Category.assoc _ _ _).trans (congrArg (F.map k ≫ ·) (hv i))
      _ = _ := ht k l (hfs i) hg hk
  · intro e he
    exact U.hom_ext e v fun i ↦ (he (f i) (hfs i)).trans (hv i).symm

private theorem ambient_yoneda_isSheaf (H : Situation.{u}) (E : Scheme.{u}) :
    Presieve.IsSheaf (zariski H) ((ambientSpec H).op ⋙ yoneda.obj E) := by
  let P := (ambientSpec H).op ⋙ yoneda.obj E
  apply Presieve.isSheaf_of_le P (J₂ := Sheaf.finestTopology {P})
  · apply sInf_le
    intro X s hs
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    rintro Q hQ W g
    rw [Set.mem_singleton_iff.mp hQ]
    apply ambient_glue
    intro p
    let F := ambientSpec H
    obtain ⟨V, f, hf, hf', hp⟩ := hs (F.map g p)
    obtain ⟨Z, l, k, hl, hp', hk⟩ := exists_local_factor f hf' g p hp
    refine ⟨Z, l, ?_, hl, hp'⟩
    change s (l ≫ g)
    exact hk ▸ s.downward_closed hf k
  · exact Sheaf.sheaf_for_finestTopology {P} (Set.mem_singleton P)

/-- Sections on an affine spectrum are morphisms to the affine line. -/
private theorem ringSections_isSheaf (H : Situation.{u}) :
    Presieve.IsSheaf (zariski H) (rings H ⋙ forget RingCat.{u}) := by
  let F := ambientSpec H
  let A := CommRingCat.of (MvPolynomial PUnit.{u+1} ℤ)
  let z : A := MvPolynomial.X PUnit.unit
  let eval (T : Object H) (x : T.D.B) : A →+* T.D.B :=
    MvPolynomial.eval₂Hom (Int.castRingHom T.D.B) (fun _ ↦ x)
  have he (T : Object H) (x : T.D.B) : eval T x z = x := MvPolynomial.eval₂Hom_X' ..
  let e (T : Object H) : (F.obj T ⟶ Spec A) ≃ T.D.B := {
    toFun d := (Spec.preimage (R := A) (S := CommRingCat.of T.D.B) d).hom z
    invFun x := Spec.map (CommRingCat.ofHom (eval T x))
    left_inv := by
      intro d
      let f := Spec.preimage (R := A) (S := CommRingCat.of T.D.B) d
      have hf : eval T (f.hom z) = f.hom := by
        apply MvPolynomial.ringHom_ext
        · exact RingHom.congr_fun (RingHom.ext_int ((eval T (f.hom z)).comp MvPolynomial.C)
            (f.hom.comp MvPolynomial.C))
        · rintro ⟨⟩
          exact he _ _
      change Spec.map (CommRingCat.ofHom (eval T (f.hom z))) = d
      rw [hf]
      exact Spec.map_preimage d
    right_inv := by
      intro x
      change (Spec.preimage (Spec.map (CommRingCat.ofHom (eval T x)))).hom z = x
      rw [Spec.preimage_map]
      exact he T x }
  let i : F.op ⋙ yoneda.obj (Spec A) ≅ rings H ⋙ forget RingCat.{u} :=
    NatIso.ofComponents (fun T ↦ (e T.unop).toIso) (by
      intro V W f
      apply ConcreteCategory.hom_ext
      intro d
      let d' : Spec (CommRingCat.of V.unop.D.B) ⟶ Spec A := d
      have hd : Spec.preimage (F.map f.unop ≫ d') =
          Spec.preimage d' ≫ CommRingCat.ofHom f.unop.ring := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
        rfl
      exact ConcreteCategory.congr_hom hd z)
  exact Presieve.isSheaf_iso (zariski H) i (ambient_yoneda_isSheaf H (Spec A))

end

/-- Paper: GB Definition 6.1.1, p. 30. Ambient rings satisfy Zariski descent. -/
theorem rings_isSheaf (H : Situation.{u}) : Presheaf.IsSheaf (zariski H) (rings H) := by
  intro E T s hs t ht
  let P := rings H ⋙ forget RingCat.{u}
  have h := ringSections_isSheaf H s hs
  let τ {W : Object H} (f : W ⟶ T) (hf : s f) : E ⟶ RingCat.of W.D.B := t f hf
  let family (x : E) : Presieve.FamilyOfElements P s.arrows := fun _ f hf ↦ τ f hf x
  have hc (x : E) : (family x).Compatible := by
    intro V W Z f g a b ha hb e
    have he : τ a ha ≫ RingCat.ofHom f.ring = τ b hb ≫ RingCat.ofHom g.ring :=
      ht f g ha hb e
    exact ConcreteCategory.congr_hom he x
  let r (x : E) : T.D.B := h.amalgamate (family x) (hc x)
  have hr (x : E) {W : Object H} (f : W ⟶ T) (hf : s f) :
      f.ring (r x) = τ f hf x := h.valid_glue (hc x) f hf
  have ext (x y : T.D.B) (hh : ∀ {W : Object H} (f : W ⟶ T), s f → f.ring x = f.ring y) :
      x = y := h.isSeparatedFor.ext (fun _ _ hf ↦ hh _ hf)
  let g : E →+* T.D.B := {
    toFun := r
    map_one' := ext _ _ fun f hf ↦ by rw [hr _ f hf, map_one, map_one]
    map_zero' := ext _ _ fun f hf ↦ by rw [hr _ f hf, map_zero, map_zero]
    map_mul' := fun x y ↦ ext _ _ fun f hf ↦ by
      rw [hr _ f hf, map_mul (τ f hf).hom, map_mul f.ring, hr _ f hf, hr _ f hf]
    map_add' := fun x y ↦ ext _ _ fun f hf ↦ by
      rw [hr _ f hf, map_add (τ f hf).hom, map_add f.ring, hr _ f hf, hr _ f hf] }
  refine ⟨RingCat.ofHom g, ?_, ?_⟩
  · intro W f hf
    exact RingCat.hom_ext (RingHom.ext fun x ↦ hr x f hf)
  · intro e he
    apply RingCat.hom_ext
    exact RingHom.ext fun x ↦ ext _ _ fun f hf ↦ by
      have h' : e ≫ RingCat.ofHom f.ring = τ f hf := he f hf
      exact (ConcreteCategory.congr_hom h' x).trans (hr x f hf).symm

/-- Paper: GB Definition 6.1.2, p. 31. The adjoint of the restriction map is
the canonical extension-of-scalars map on these two affine thickenings. -/
@[expose] def CartesianAt (F : PresheafOfModules.{u} (rings H)) {T T' : Object H}
    (f : T ⟶ T') : Prop :=
  IsIso (((ModuleCat.extendRestrictScalarsAdj f.ring).homEquiv
    (F.obj (op T')) (F.obj (op T))).symm (F.map f.op))

/-- Paper: GB Definition 6.1.2, p. 31. Quasi-coherence on every ambient scheme
is localization of sections on its affine open restrictions. -/
@[expose] def IsQuasiCoherent (F : PresheafOfModules.{u} (rings H)) : Prop :=
  Presheaf.IsSheaf (zariski H) F.presheaf ∧
    ∀ ⦃T T' : Object H⦄ (f : T ⟶ T'), IsRestriction f → CartesianAt F f

/-- Paper: GB Definition 6.1.2, p. 31. A quasi-coherent crystal satisfies
base change along every arrow of the affine basis. -/
@[expose] def IsCrystal (F : PresheafOfModules.{u} (rings H)) : Prop :=
  IsQuasiCoherent F ∧ ∀ ⦃T T' : Object H⦄ (f : T ⟶ T'), CartesianAt F f

/-- Paper: GB Definition 6.1.2, p. 31. The category of quasi-coherent crystals. -/
def Crystal (H : Situation.{u}) := ObjectProperty.FullSubcategory (IsCrystal (H := H))

instance instCrystalCategory : Category (Crystal H) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (IsCrystal (H := H))))

/-- The underlying module and its scalar-linear restriction maps. -/
def coefficients (H : Situation.{u}) : Crystal H ⥤ PresheafOfModules.{u} (rings H) :=
  ObjectProperty.ι (IsCrystal (H := H))

/-- The crystal condition is a property of a module presheaf. In particular
every morphism of the underlying module presheaves lifts to the crystals. -/
theorem coefficients_full (H : Situation.{u}) : (coefficients H).Full :=
  inferInstanceAs (ObjectProperty.ι (IsCrystal (H := H))).Full

/-- The underlying coefficient presheaf satisfies the sheaf and crystalline base-change conditions. -/
theorem coefficients_isCrystal (F : Crystal H) : IsCrystal ((coefficients H).obj F) :=
  F.property

/-- A morphism of crystals is determined by its maps on coefficients. -/
theorem coefficients_faithful (H : Situation.{u}) : (coefficients H).Faithful :=
  inferInstanceAs (ObjectProperty.ι (IsCrystal (H := H))).Faithful

/-- Package a crystalline module presheaf as a crystal with those coefficients. -/
theorem exists_crystal_of_isCrystal (F : PresheafOfModules.{u} (rings H)) (hF : IsCrystal F) :
    ∃ E : Crystal H, (coefficients H).obj E = F :=
  ⟨⟨F, hF⟩, rfl⟩

/-- Paper: GB §6.1, p. 31. The structure sheaf is a quasi-coherent crystal
simultaneously satisfying descent, localization, and unrestricted base change. -/
theorem structure_crystal (H : Situation.{u}) : IsCrystal (PresheafOfModules.unit (rings H)) := by
  let G := forget₂ RingCat.{u} AddCommGrpCat.{u}
  have : PreservesLimitsOfSize.{u, u+1} G :=
    (Adjunction.ofIsRightAdjoint G).rightAdjoint_preservesLimits
  have hsheaf : Presheaf.IsSheaf (zariski H) (PresheafOfModules.unit (rings H)).presheaf :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ G (rings_isSheaf H)
  have hcart {T T' : Object H} (f : T ⟶ T') :
      CartesianAt (PresheafOfModules.unit (rings H)) f := by
    let φ := f.ring
    let := φ.toAlgebra
    let : Module T'.D.B T.D.B := Module.compHom T.D.B φ
    let e : (ModuleCat.extendScalars φ).obj (ModuleCat.of T'.D.B T'.D.B) ≅ ModuleCat.of T.D.B T.D.B :=
      (TensorProduct.AlgebraTensorModule.rid T'.D.B T.D.B T.D.B).toModuleIso
    let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv
      (ModuleCat.of T'.D.B T'.D.B) (ModuleCat.of T.D.B T.D.B)
    have he : adj e.hom = (PresheafOfModules.unit (rings H)).map f.op := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x ↦ mul_one (φ x)
    change IsIso (adj.symm _)
    rw [← he, adj.symm_apply_apply]
    infer_instance
  exact ⟨⟨hsheaf, fun _ _ f _ ↦ hcart f⟩, @hcart⟩

/-- Paper: GB §6.1, p. 31. The regular crystalline module on the global site. -/
def structureCrystal (H : Situation.{u}) : Crystal H :=
  ⟨PresheafOfModules.unit (rings H), structure_crystal H⟩

/-- On the affine basis the regular crystal has the structure rings and
their own restriction maps. -/
theorem coefficients_structureCrystal (H : Situation.{u}) :
    (coefficients H).obj (structureCrystal H) = PresheafOfModules.unit (rings H) := by
  rfl

/-- Paper: GB §6.1, p. 31. The inclusion of the fixed-open thickenings of §3. -/
@[expose] def Chart.fixed (c : Chart H) : (Cris c.base)ᵒᵖ ⥤ Object H where
  obj T := ⟨c, T.unop⟩
  map f := ⟨le_rfl, le_rfl, f.unop.hom.toRingHom, f.unop.pd,
    fun a ↦ by simp [id],
    fun b ↦ by simpa [id] using DFunLike.congr_fun f.unop.over b⟩

/-- Paper: GB §6.1, p. 31. The restriction on fixed-open thickenings
satisfies the scalar-extension condition of §3. -/
theorem fixed_isCrystal (F : Crystal H) (c : Chart H) :
    Masullo.IsCrystal (S := c.base) ((PresheafOfModules.pushforward₀ c.fixed (rings H)).obj
      ((coefficients H).obj F)) := by
  intro X Y f
  exact (coefficients_isCrystal F).2 (c.fixed.map f.op)

/-- Paper: GB §6.1, p. 31. The affine crystal used to compute the local
first-order connection and the coefficient-valued PD de Rham differential. -/
@[expose] def fixedCrystal (F : Crystal H) (c : Chart H) [Algebra.FiniteType c.A c.base.R] :
    Masullo.Crystal c.base :=
  ⟨(PresheafOfModules.pushforward₀ c.fixed (rings H)).obj ((coefficients H).obj F),
    fixed_isCrystal F c⟩

/-- Paper: GB §6.1, p. 31. A closed immersion into a smooth scheme over the
given PD base, with its specified factorization of the structure map. -/
structure Embedding (H : Situation.{u}) where
  Y : Scheme.{u}
  j : H.X ⟶ Y
  g : Y ⟶ H.S.scheme
  over : j ≫ g = H.f
  [closed : IsClosedImmersion j]
  [smooth : Smooth g]

attribute [instance] Embedding.closed Embedding.smooth

/-- Paper: GB §6.1, p. 31. An affine open of the ambient scheme over an affine
base open. Its intersection with X is the chosen closed open, and its ring
presentation is identified with that very pullback square. -/
structure EmbeddedChart (E : Embedding H) extends Chart H where
  P : CrystalPresentation toChart.base
  ambient : Spec (CommRingCat.of P.P) ⟶ E.Y
  [ambientOpen : IsOpenImmersion ambient]
  overBase : ambient ≫ E.g =
    Spec.map (CommRingCat.ofHom (algebraMap toChart.A P.P)) ≫ V.2.fromSpec
  square : IsPullback (Spec.map (CommRingCat.ofHom P.π.toRingHom)) U.2.fromSpec ambient E.j
  [finiteType : Algebra.FiniteType toChart.A toChart.base.R]

attribute [instance] EmbeddedChart.ambientOpen EmbeddedChart.finiteType

/-- Paper: GB §6.1, p. 31. The finite thickening at printed precision n+1
on an embedded chart is the actual quotient of the compatible envelope. -/
@[expose] def EmbeddedChart.level {E : Embedding H} (c : EmbeddedChart E) (n : ℕ) : Object H :=
  ⟨c.toChart, c.P.fiber n⟩

section

private theorem frame_of_standardSmooth {A : DividedPowerRing.{u}} {S : CrisBase A}
    (P : CrystalPresentation S) (h : (algebraMap A P.P).IsStandardSmooth) :
    Nonempty P.Frame := by
  obtain ⟨d, g, hg, hge⟩ := h.exists_etale_mvPolynomial
  let q : Fin d → P.P := fun j ↦ g (MvPolynomial.X j)
  have hq : (MvPolynomial.aeval q).toRingHom = g := MvPolynomial.ringHom_ext
    (fun a ↦ (MvPolynomial.aeval_C q a).trans (RingHom.congr_fun hg a).symm)
    (MvPolynomial.aeval_X q)
  refine ⟨⟨d, q, ?_⟩⟩
  rw [hq]
  exact hge.toAlgebra

private theorem framed_of_smooth (E : Embedding H) (V : H.S.scheme.Opens) (W : E.Y.Opens)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hWV : W ≤ E.g ⁻¹ᵁ V) (hsm : (E.g.appLE V W hWV).hom.IsStandardSmooth) :
    ∃ c : EmbeddedChart E, c.U.1 = E.j ⁻¹ᵁ W ∧ Nonempty c.P.Frame ∧ c.V.1 = V ∧
      c.ambient.opensRange = W := by
  let U := E.j ⁻¹ᵁ W
  have hU : IsAffineOpen U := hW.preimage E.j
  have e : U ≤ (E.j ≫ E.g) ⁻¹ᵁ V := E.j.preimage_mono hWV
  have hover : U ≤ H.f ⁻¹ᵁ V := E.over ▸ e
  let c : Chart H := ⟨⟨V, hV⟩, ⟨U, hU⟩, hover⟩
  let φ := E.g.appLE V W hWV
  let : Algebra c.A Γ(E.Y, W) := φ.hom.toAlgebra
  have hs : Algebra.Smooth c.A Γ(E.Y, W) := hsm.smooth.toAlgebra
  have hc : φ ≫ E.j.app W = H.f.appLE V U hover := by
    calc
      _ = (E.j ≫ E.g).appLE V U e :=
        (congrArg (φ ≫ ·) (E.j.app_eq_appLE (U := W))).trans
          (Scheme.Hom.appLE_comp_appLE E.j E.g V W U hWV le_rfl)
      _ = _ := by
        generalize he : E.j ≫ E.g = f at e ⊢
        have hf := he.symm.trans E.over
        cases hf
        rfl
  let π : Γ(E.Y, W) →ₐ[c.A] c.base.R := {
    __ := (E.j.app W).hom
    commutes' := ConcreteCategory.congr_hom hc }
  let P : CrystalPresentation c.base := {
    P := Γ(E.Y, W)
    algebra := φ.hom.toAlgebra
    smooth := hs
    π := π
    surjective := E.j.app_surjective W hW }
  have hf : Algebra.FiniteType c.A c.base.R := Algebra.FiniteType.of_surjective π (E.j.app_surjective W hW)
  have hsq : IsPullback (Spec.map (E.j.app W)) hU.fromSpec hW.fromSpec E.j :=
    IsOpenImmersion.isPullback _ _ _ _
      (by
        rw [E.j.app_eq_appLE]
        exact (IsAffineOpen.SpecMap_appLE_fromSpec E.j hW hU le_rfl).symm)
      (by rw [hW.opensRange_fromSpec, hU.opensRange_fromSpec])
  let a : EmbeddedChart E := {
    toChart := c
    P := P
    ambient := hW.fromSpec
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec E.g hV hW hWV).symm
    square := hsq
    finiteType := hf }
  exact ⟨a, rfl, frame_of_standardSmooth P hsm, rfl, hW.opensRange_fromSpec⟩

end

/-- Paper: GB §6.1, p. 31. Framed ambient affine charts cover X. -/
theorem framed_charts_cover (E : Embedding H) (x : H.X) :
    ∃ c : EmbeddedChart E, x ∈ c.U.1 ∧ Nonempty c.P.Frame := by
  obtain ⟨V, hV, W, hW, hx, hWV, hsm⟩ := Smooth.exists_isStandardSmooth E.g (E.j x)
  obtain ⟨a, ha, hq, _⟩ := framed_of_smooth E V W hV hW hWV hsm
  exact ⟨a, by rw [ha]; exact hx, hq⟩

/-- Paper: GB §6.1, p. 31. The map from the truncated envelope of the
presentation to the fixed ambient smooth scheme. -/
@[expose] def EmbeddedChart.toAmbient {E : Embedding H} (c : EmbeddedChart E) (r : ℕ) :
    Spec (CommRingCat.of (c.P.fiber r).B) ⟶ E.Y :=
  Spec.map (CommRingCat.ofHom (c.P.parameterMap r)) ≫ c.ambient

section

private theorem embeddedChart_closed_open {E : Embedding H} (c : EmbeddedChart E) :
    c.U.1 = E.j ⁻¹ᵁ c.ambient.opensRange := by
  have hi := IsAffineOpen.isOpenImmersion_fromSpec c.U.2
  have h := @IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    _ _ _ _ E.j _ c.U.2.fromSpec c.ambient c.ambientOpen hi c.square ⊤
  rw [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.image_top_eq_opensRange, c.U.2.opensRange_fromSpec] at h
  exact h

private theorem spec_map_ring_injective {R S : Type u} [CommRing R] [CommRing S]
    {f g : R →+* S} (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) :
    f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem presentation_restriction {E : Embedding H} (a b : EmbeddedChart E)
    (hV : a.V.1 ≤ b.V.1) (hY : a.ambient.opensRange ≤ b.ambient.opensRange)
    (hU : a.U.1 ≤ b.U.1) :
    ∃ p : b.P.P →+* a.P.P,
      Spec.map (CommRingCat.ofHom p) ≫ b.ambient = a.ambient ∧
      p.comp (algebraMap b.toChart.A b.P.P) = (algebraMap a.toChart.A a.P.P).comp
        (H.S.scheme.presheaf.map (homOfLE hV).op).hom ∧
      a.P.π.toRingHom.comp p = (H.X.presheaf.map (homOfLE hU).op).hom.comp b.P.π.toRingHom := by
  let d := IsOpenImmersion.lift b.ambient a.ambient hY
  let p := (Spec.preimage d).hom
  have hd : Spec.map (CommRingCat.ofHom p) ≫ b.ambient = a.ambient := by
    change Spec.map (Spec.preimage d) ≫ b.ambient = a.ambient
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨p, hd, ?_, ?_⟩
  · apply spec_map_ring_injective
    let av : Spec (CommRingCat.of a.toChart.A) ⟶ H.S.scheme := a.V.2.fromSpec
    let bv : Spec (CommRingCat.of b.toChart.A) ⟶ H.S.scheme := b.V.2.fromSpec
    let v : CommRingCat.of b.toChart.A ⟶ CommRingCat.of a.toChart.A :=
      CommRingCat.ofHom (H.S.scheme.presheaf.map (homOfLE hV).op).hom
    let ia := CommRingCat.ofHom (algebraMap a.toChart.A a.P.P)
    let ib := CommRingCat.ofHom (algebraMap b.toChart.A b.P.P)
    have ha : Spec.map ia ≫ av = a.ambient ≫ E.g := a.overBase.symm
    have hb : Spec.map ib ≫ bv = b.ambient ≫ E.g := b.overBase.symm
    have hv : Spec.map v ≫ bv = av := b.V.2.map_fromSpec a.V.2 (homOfLE hV).op
    change Spec.map (ib ≫ CommRingCat.ofHom p) = Spec.map (v ≫ ia)
    rw [Spec.map_comp, Spec.map_comp]
    have : IsOpenImmersion bv := IsAffineOpen.isOpenImmersion_fromSpec b.V.2
    apply (cancel_mono bv).mp
    rw [Category.assoc, hb, ← Category.assoc, hd, Category.assoc, hv, ha]
  · apply spec_map_ring_injective
    let au : Spec (CommRingCat.of a.toChart.base.R) ⟶ H.X := a.U.2.fromSpec
    let bu : Spec (CommRingCat.of b.toChart.base.R) ⟶ H.X := b.U.2.fromSpec
    let w : CommRingCat.of b.toChart.base.R ⟶ CommRingCat.of a.toChart.base.R :=
      CommRingCat.ofHom (H.X.presheaf.map (homOfLE hU).op).hom
    let πa := CommRingCat.ofHom a.P.π.toRingHom
    let πb := CommRingCat.ofHom b.P.π.toRingHom
    have ha : Spec.map πa ≫ a.ambient = au ≫ E.j := a.square.w
    have hb : Spec.map πb ≫ b.ambient = bu ≫ E.j := b.square.w
    have hw : Spec.map w ≫ bu = au := b.U.2.map_fromSpec a.U.2 (homOfLE hU).op
    change Spec.map (CommRingCat.ofHom p ≫ πa) = Spec.map (πb ≫ w)
    rw [Spec.map_comp, Spec.map_comp]
    apply (cancel_mono b.ambient).mp
    rw [Category.assoc, hd, ha, Category.assoc, hb, ← Category.assoc, hw]

private theorem compatible_restrict_base {A A' B : DividedPowerRing.{u}}
    {v : A →+* A'} {j : A' →+* B} (hI : A.ideal.map v = A'.ideal)
    (hv : A.dividedPowers.IsDPMorphism A'.dividedPowers v)
    (h : DividedPowerRing.IsCompatible A' B j) :
    DividedPowerRing.IsCompatible A B (j.comp v) := by
  obtain ⟨δ, hδ, hB⟩ := h
  change ∃ γ : DividedPowers (B.ideal + A.ideal.map (j.comp v)),
    A.dividedPowers.IsDPMorphism γ (j.comp v) ∧
      B.dividedPowers.IsDPMorphism γ (RingHom.id B)
  rw [← Ideal.map_map, hI]
  exact ⟨δ, hδ.comp _ hv, hB⟩

private theorem fiber_aug_parameter {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (t : ℕ) (p : P.P) :
    (P.fiber t).augmentation (P.parameterMap t p) = P.π p :=
  RingHom.congr_fun (Cris.presentation_augmentation S P.π P.surjective
    ⟨(t+1).factorial, Nat.factorial_pos _⟩ ⟨t+1, Nat.zero_lt_succ _⟩).choose_spec.1 p

private theorem fiber_factorial_bound {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (r s : ℕ) (h : r ≤ s) :
    ((s+1).factorial : (P.fiber r).B) • (P.fiber r).B.dividedPowers.pdFiltration (s+1) = ⊥ := by
  have hzero : (pdSystem (P.fiber r).B.dividedPowers).level (r+1) = ⊥ :=
    truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A (algebraMap A P.P)
      (RingHom.ker P.π.toRingHom) ⟨(r+1).factorial, Nat.factorial_pos _⟩
      ⟨r+1, Nat.zero_lt_succ _⟩
  exact le_bot_iff.mp (((pdSystem (P.fiber r).B.dividedPowers).anti
    (Nat.succ_le_succ h)).trans_eq hzero)

private theorem fiber_map_aug {A : DividedPowerRing.{u}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) (s : ℕ)
    {C : Type u} [CommRing C] (g k : (P.fiber s).B →+* C)
    (hg : (P.fiber s).B.ideal ≤ RingHom.ker g)
    (hk : (P.fiber s).B.ideal ≤ RingHom.ker k)
    (h : g.comp (P.parameterMap s) = k.comp (P.parameterMap s)) : g = k := by
  apply RingHom.ext
  intro x
  obtain ⟨p, hp⟩ := P.surjective ((P.fiber s).augmentation x)
  have hx : x - P.parameterMap s p ∈ (P.fiber s).B.ideal := by
    rw [← (P.fiber s).ker_eq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, fiber_aug_parameter, hp, sub_self]
  have h₁ := RingHom.mem_ker.mp (hg hx)
  have h₂ := RingHom.mem_ker.mp (hk hx)
  rw [map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((RingHom.congr_fun h p).trans h₂.symm)

private theorem levelRestriction_iff {E : Embedding H} {a b : EmbeddedChart E} {r s : ℕ}
    (p : b.P.P →+* a.P.P) (hp : Spec.map (CommRingCat.ofHom p) ≫ b.ambient = a.ambient)
    (k : (b.P.fiber s).B →+* (a.P.fiber r).B) :
    Spec.map (CommRingCat.ofHom k) ≫ b.toAmbient s = a.toAmbient r ↔
      k.comp (b.P.parameterMap s) = (a.P.parameterMap r).comp p := by
  change _ ≫ (Spec.map (CommRingCat.ofHom (b.P.parameterMap s)) ≫ b.ambient) =
    Spec.map (CommRingCat.ofHom (a.P.parameterMap r)) ≫ a.ambient ↔ _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hp, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, cancel_mono]
  exact ⟨spec_map_ring_injective, fun e ↦ by rw [e]⟩

end

/-- Paper: GB §6.1, p. 31. Restriction of a finite envelope to a smaller
ambient affine chart is the unique crystalline arrow over the ambient scheme. -/
theorem existsUnique_levelRestriction {E : Embedding H} (a b : EmbeddedChart E)
    (hV : a.V.1 ≤ b.V.1) (hY : a.ambient.opensRange ≤ b.ambient.opensRange) (r s : ℕ)
    (h : r ≤ s) : ∃! f : a.level r ⟶ b.level s,
      Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s = a.toAmbient r := by
  have hU : a.U.1 ≤ b.U.1 := by
    rw [embeddedChart_closed_open a, embeddedChart_closed_open b]
    exact E.j.preimage_mono hY
  obtain ⟨p, hp, hpV, hpU⟩ := presentation_restriction a b hV hY hU
  let v := (H.S.scheme.presheaf.map (homOfLE hV).op).hom
  let w := (H.X.presheaf.map (homOfLE hU).op).hom
  let t := (a.P.parameterMap r).comp p
  let A := b.toChart.A
  let B := (a.P.fiber r).B
  let i := algebraMap A b.P.P
  have hbase : t.comp i = (algebraMap a.toChart.A B).comp v := by
    have he : p.comp i = (algebraMap a.toChart.A a.P.P).comp v := hpV
    exact (RingHom.comp_assoc i p (a.P.parameterMap r)).trans <|
      (congrArg (fun g : A →+* a.P.P ↦ (a.P.parameterMap r).comp g) he).trans
        (RingHom.comp_assoc v (algebraMap a.toChart.A a.P.P) (a.P.parameterMap r)).symm
  let T : CompatibleTarget A i (RingHom.ker b.P.π.toRingHom) := {
    object := B
    map := t
    carries := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change t x ∈ B.ideal
      rw [← (a.P.fiber r).ker_eq]
      apply RingHom.mem_ker.mpr
      have hx' := RingHom.congr_fun hpU x
      change a.P.π (p x) = w (b.P.π x) at hx'
      change (a.P.fiber r).augmentation (a.P.parameterMap r (p x)) = 0
      rw [fiber_aug_parameter, hx', show b.P.π x = 0 from hx]
      exact map_zero w
    compat := hbase.symm ▸ compatible_restrict_base (base_ideal_restrict H.S b.V a.V hV)
      (H.S.dividedPowers.naturality (homOfLE hV).op) (a.P.fiber r).compatible }
  obtain ⟨l, ⟨hl, hpd⟩, huniq⟩ := truncatedCompatibleEnvelope_existsUnique A i
    (RingHom.ker b.P.π.toRingHom) ⟨(s+1).factorial, Nat.factorial_pos _⟩
    ⟨s+1, Nat.zero_lt_succ _⟩ T (fiber_factorial_bound a.P r s h)
  have hl' : l.comp (b.P.parameterMap s) = t := hl
  have ha : (a.P.fiber r).augmentation.toRingHom.comp l =
      w.comp (b.P.fiber s).augmentation.toRingHom := by
    apply fiber_map_aug b.P s
    · intro y hy
      change l y ∈ RingHom.ker (a.P.fiber r).augmentation.toRingHom
      rw [(a.P.fiber r).ker_eq]
      exact hpd.ideal_comp (Ideal.mem_map_of_mem l hy)
    · intro y hy
      apply RingHom.mem_ker.mpr
      exact (congrArg w (RingHom.mem_ker.mp ((b.P.fiber s).ker_eq.symm ▸ hy))).trans (map_zero _)
    · apply RingHom.ext
      intro y
      change (a.P.fiber r).augmentation (l (b.P.parameterMap s y)) =
        w ((b.P.fiber s).augmentation (b.P.parameterMap s y))
      have he : l (b.P.parameterMap s y) = t y := RingHom.congr_fun hl' y
      rw [he, fiber_aug_parameter b.P]
      change (a.P.fiber r).augmentation (a.P.parameterMap r (p y)) = w (b.P.π y)
      rw [fiber_aug_parameter a.P]
      exact RingHom.congr_fun hpU y
  let f : a.level r ⟶ b.level s :=
    ⟨hV, hU, l, hpd, fun x ↦ (RingHom.congr_fun hl' (i x)).trans
      (RingHom.congr_fun hbase x), RingHom.congr_fun ha⟩
  refine ⟨f, (levelRestriction_iff p hp l).2 hl', ?_⟩
  intro k hk
  exact hom_eq_of_ring_eq (huniq k.ring ⟨(levelRestriction_iff p hp k.ring).1 hk, k.pd⟩)

/-- Paper: GB Proposition 6.1.6, p. 31. A system of quasi-coherent modules
with integrable PD quasi-nilpotent connections, given on the basis of framed
affines. At each precision the chart restrictions satisfy descent for modules
by scalar extension. They commute with reduction and are horizontal for the
finite connections. The local objects carry the limits and their projections. -/
structure GlobalMIC (E : Embedding H) where
  mic (c : EmbeddedChart E) (q : c.P.Frame) : CrystalMIC q
  res {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
      (f : a.level r ⟶ b.level r)
      (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r) :
    (mic b qb).system.level r →ₛₗ[(show (b.P.fiber r).B →+* (a.P.fiber r).B from f.ring)] (mic a qa).system.level r
  identity (a : EmbeddedChart E) (q : a.P.Frame) (r : ℕ) (h) (m) :
    res q q r (𝟙 (a.level r)) h m = m
  compose {a b c : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (qc : c.P.Frame)
      (r : ℕ) (f : a.level r ⟶ b.level r) (g : b.level r ⟶ c.level r) (hf hg hfg) (m) :
    res qa qc r (f ≫ g) hfg m = res qa qb r f hf (res qb qc r g hg m)
  baseChange {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
      (f : a.level r ⟶ b.level r) (hf) :
    letI := (show (b.P.fiber r).B →+* (a.P.fiber r).B from f.ring).toAlgebra
    ∃ e : (a.P.fiber r).B ⊗[(b.P.fiber r).B] (mic b qb).system.level r ≃ₗ[(a.P.fiber r).B]
            (mic a qa).system.level r, ∀ m, e (1 ⊗ₜ m) = res qa qb r f hf m
  reduction {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
      (f : a.level r ⟶ b.level r) (g : a.level (r+1) ⟶ b.level (r+1)) (hf hg) (m) :
    res qa qb r f hf ((mic b qb).system.step r m) =
      (mic a qa).system.step r (res qa qb (r+1) g hg m)
  horizontal {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
      (f : a.level r ⟶ b.level r) (hf) :
    let A := mic a qa
    let B := mic b qb
    ∃ t : B.system.level r ⊗[(b.P.fiber r).B] (b.P.fiber r).Omega →+
          A.system.level r ⊗[(a.P.fiber r).B] (a.P.fiber r).Omega,
      (∀ m z, t (m ⊗ₜ (b.P.fiber r).d z) = res qa qb r f hf m ⊗ₜ (a.P.fiber r).d (f.ring z)) ∧
      ∀ m m', res qa qb r f hf (B.system.proj r m) = A.system.proj r m' →
        t (B.connection.eval r m) = A.connection.eval r m'

/-- Paper: GB Proposition 6.1.6, p. 31. Horizontal morphisms of systems on
the affine charts commute with the restriction maps of each sheaf. -/
@[ext] structure GlobalMIC.Hom {E : Embedding H} (M N : GlobalMIC E) where
  app (c : EmbeddedChart E) (q : c.P.Frame) : M.mic c q ⟶ N.mic c q
  natural {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
      (f : a.level r ⟶ b.level r) (h) (m) :
    (app a qa).app r (M.res qa qb r f h m) = N.res qa qb r f h ((app b qb).app r m)

instance instGlobalMICCategory {E : Embedding H} : Category (GlobalMIC E) where
  Hom := GlobalMIC.Hom
  id _ := ⟨fun _ _ ↦ 𝟙 _, fun _ _ _ _ _ _ ↦ rfl⟩
  comp f g := ⟨fun c q ↦ f.app c q ≫ g.app c q, fun qa qb r t h m ↦
    (congrArg ((g.app _ qa).app r) (f.natural qa qb r t h m)).trans (g.natural qa qb r t h _)⟩
  id_comp f := GlobalMIC.Hom.ext (by funext c q; exact Category.id_comp _)
  comp_id f := GlobalMIC.Hom.ext (by funext c q; exact Category.comp_id _)
  assoc f g h := GlobalMIC.Hom.ext (by funext c q; exact Category.assoc _ _ _)

/-! ## The equivalence of GB Proposition 6.1.6

Apply Proposition 3.2.8 on each framed chart. The first-order thickenings
give the naturality of the connection as the chart varies. To descend
morphisms and objects we need restrictions along all arrows of thickenings,
including those which change both opens of the chart.

* `factor_fixed` reduces arrows into a fixed chart to one universal arrow.
* `evaluation_full` glues the affine lifts of horizontal morphisms.
* `changeChart` and `change_comp` give functorial restrictions between the
  local inverse images, using horizontality and affine full faithfulness.
* `atlas_descent` glues a cartesian family on a covering collection of
  thickenings. Applying this to the framed charts gives essential surjectivity.
-/

section GlobalEquivalence
variable {E : Embedding H}

section FirstOrder
variable {a b : Chart H} [Algebra.FiniteType a.A a.base.R] [Algebra.FiniteType b.A b.base.R]
  {X : Cris b.base} {Y : Cris a.base}

private theorem omegaMap (f : (Object.mk a Y : Object H) ⟶ Object.mk b X) :
    ∃ g : X.Omega →ₛₗ[(show X.B →+* Y.B from f.ring)] Y.Omega, ∀ b, g (X.d b) = Y.d (f.ring b) := by
  let φ := (show X.B →+* Y.B from f.ring)
  let : Algebra X.B Y.B := φ.toAlgebra
  let : Module X.B Y.Omega := Module.compHom Y.Omega φ
  let : IsScalarTower X.B Y.B Y.Omega := IsScalarTower.of_compHom X.B Y.B Y.Omega
  let D : DividedPowerDerivation b.A X.B (algebraMap b.A X.B) Y.Omega :=
    { toDerivation := Y.d.toDerivation.compAlgebraMap X.B
      map_ringHom' := fun x ↦ (congrArg Y.d (f.base_comm x)).trans (Y.d.map_ringHom _)
      map_dpow' := fun n hn x hx ↦
        (congrArg Y.d (f.pd.map_dpow hx)).trans
          ((Y.d.map_dpow n hn (φ x) (f.pd.ideal_comp (Ideal.mem_map_of_mem φ hx))).trans
            (congrArg (· • Y.d (φ x)) (f.pd.map_dpow hx).symm)) }
  obtain ⟨g, hg, _⟩ := X.d_universal D
  exact ⟨{ toFun := g, map_add' := g.map_add, map_smul' := g.map_smul }, hg⟩

private theorem principalMap (φ : X.B →+* Y.B) (hpd : X.B.dividedPowers.IsDPMorphism Y.B.dividedPowers φ)
    (τ : X.Omega →ₛₗ[φ] Y.Omega) :
    ∃ g : X.principalParts →+* Y.principalParts,
      (∀ y, Y.exists_principalParts_coordinates.choose (g y) =
        (φ (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2)) ∧
      X.principalParts.dividedPowers.IsDPMorphism Y.principalParts.dividedPowers g := by
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.principalParts := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨_, hsection, _, hideal, hmul⟩ := X.exists_principalParts_coordinates.choose_spec
  obtain ⟨_, hsection', _, hideal', hmul'⟩ := Y.exists_principalParts_coordinates.choose_spec
  let U : X.B × X.Omega →+ Y.B × Y.Omega :=
    φ.toAddMonoidHom.prodMap τ.toAddMonoidHom
  let g₀ := e'.symm.toAddMonoidHom.comp (U.comp e.toAddMonoidHom)
  have hg (y : X.principalParts) : e' (g₀ y) = (φ (e y).1, τ (e y).2) :=
    e'.apply_symm_apply _
  have he : e (1 : X.principalParts) = (1, 0) :=
    (congrArg e ((q.comp (X.inclusion .right)).map_one).symm).trans (hsection 1)
  have he' : e' (1 : Y.principalParts) = (1, 0) :=
    (congrArg e' ((q'.comp (Y.inclusion .right)).map_one).symm).trans (hsection' 1)
  let g : X.principalParts →+* Y.principalParts :=
    { g₀ with
      map_one' := e'.injective (by
        show e' (g₀ 1) = e' 1
        rw [hg, he, he', map_one, map_zero])
      map_mul' := fun x y ↦ e'.injective (by
        show e' (g₀ (x * y)) = e' (g₀ x * g₀ y)
        rw [hg, hmul, hmul', hg, hg]
        exact Prod.ext (φ.map_mul _ _) (by
          simp only [map_add, map_smulₛₗ]
          rfl)) }
  have hgp (y : X.principalParts) : e' (g y) = (φ (e y).1, τ (e y).2) := hg y
  have hideals : X.principalParts.ideal.map g ≤ Y.principalParts.ideal := by
    refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (hideal' (g y)).mpr ?_
    rw [hgp]
    exact hpd.ideal_comp (Ideal.mem_map_of_mem φ ((hideal y).mp hy))
  refine ⟨g, hgp, (DividedPowers.isDPMorphism_iff _ _ _).mpr ⟨hideals, fun n hn y hy ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hdp : e (X.principalParts.dividedPowers.dpow (k+1) y) =
      (X.B.dividedPowers.dpow (k+1) (e y).1, X.B.dividedPowers.dpow k (e y).1 • (e y).2) := by
    have h := X.principalParts_dpow (e y).1 ((hideal y).mp hy) (e y).2 k
    dsimp only at h
    exact (congrArg (fun w ↦ e (X.principalParts.dividedPowers.dpow (k+1) w))
      (e.symm_apply_apply y)).symm.trans h
  have hdp' : e' (Y.principalParts.dividedPowers.dpow (k+1) (g y)) =
      (Y.B.dividedPowers.dpow (k+1) (φ (e y).1),
        Y.B.dividedPowers.dpow k (φ (e y).1) • τ (e y).2) := by
    have hmem : φ (e y).1 ∈ Y.B.ideal :=
      hpd.ideal_comp (Ideal.mem_map_of_mem φ ((hideal y).mp hy))
    have h := Y.principalParts_dpow (φ (e y).1) hmem (τ (e y).2) k
    dsimp only at h
    have h' : e'.symm (φ (e y).1, τ (e y).2) = g y := e'.symm_apply_eq.mpr (hgp y).symm
    exact (congrArg (fun w ↦ e' (Y.principalParts.dividedPowers.dpow (k+1) w)) h').symm.trans h
  apply e'.injective
  rw [hdp', hgp, hdp]
  exact Prod.ext (hpd.dpow_comp _ ((hideal y).mp hy)) (by
    rw [map_smulₛₗ]
    exact congrArg (· • τ (e y).2) (hpd.dpow_comp _ ((hideal y).mp hy)))

private theorem principalProjection_coord {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (p : X.firstOrder ⟶ X)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (y : X.firstOrder.B) : p.hom y = (X.exists_principalParts_coordinates.choose y).1 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (DFunLike.congr_fun hp z).trans (X.exists_principalParts_coordinates.choose_spec.1 z).symm

private theorem principalLeftCoordinates {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (X : Cris S) (b : X.B) :
    X.exists_principalParts_coordinates.choose
      (Ideal.Quotient.mk X.dividedSquare (X.inclusion .left b)) = (b, X.d b) := by
  let q : X.bOne →+* X.principalParts := Ideal.Quotient.mk X.dividedSquare
  let e := X.exists_principalParts_coordinates.choose
  obtain ⟨h, hd⟩ := X.d_apply b
  let z : X.iOne.carrier := ⟨_, h⟩
  have hz : (z : X.bOne) + X.inclusion .right b = X.inclusion .left b := sub_add_cancel _ _
  show e (q (X.inclusion .left b)) = _
  have hq : e (q z) = (0, X.d b) :=
    (X.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
      (congrArg (fun w ↦ ((0 : X.B), w)) hd.symm)
  have hr : e (q (X.inclusion .right b)) = (b, 0) :=
    X.exists_principalParts_coordinates.choose_spec.2.1 b
  rw [← hz, q.map_add, e.map_add, hq, hr]
  exact Prod.ext (zero_add _) (add_zero _)

private theorem firstOrderMap (f : (Object.mk a Y : Object H) ⟶ Object.mk b X)
    (τ : X.Omega →ₛₗ[(show X.B →+* Y.B from f.ring)] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.ring b))
    (p : X.firstOrder ⟶ X) (p' : Y.firstOrder ⟶ Y)
    (hp : p.hom.toRingHom.comp (Ideal.Quotient.mk X.dividedSquare) = X.multiplication.toRingHom)
    (hp' : p'.hom.toRingHom.comp (Ideal.Quotient.mk Y.dividedSquare) = Y.multiplication.toRingHom)
    (l r : X ⟶ X.firstOrder) (l' r' : Y ⟶ Y.firstOrder)
    (hl : l.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .left))
    (hr : r.hom.toRingHom = (Ideal.Quotient.mk X.dividedSquare).comp (X.inclusion .right))
    (hl' : l'.hom.toRingHom = (Ideal.Quotient.mk Y.dividedSquare).comp (Y.inclusion .left))
    (hr' : r'.hom.toRingHom = (Ideal.Quotient.mk Y.dividedSquare).comp (Y.inclusion .right)) :
    ∃ g : (Object.mk a Y.firstOrder : Object H) ⟶ Object.mk b X.firstOrder,
      g ≫ b.fixed.map l.op = a.fixed.map l'.op ≫ f ∧ g ≫ b.fixed.map r.op = a.fixed.map r'.op ≫ f ∧
      ∀ y, Y.exists_principalParts_coordinates.choose (g.ring y) =
        (f.ring (X.exists_principalParts_coordinates.choose y).1,
          τ (X.exists_principalParts_coordinates.choose y).2) := by
  obtain ⟨g₀, hg₀, hpd⟩ := principalMap (X := X) (Y := Y) f.ring f.pd τ
  let e := X.exists_principalParts_coordinates.choose
  let e' := Y.exists_principalParts_coordinates.choose
  have hg (y : X.firstOrder.B) : e' (g₀ y) = (f.ring (e y).1, τ (e y).2) := hg₀ y
  have hL (b : X.B) : g₀ (l.hom b) = l'.hom (f.ring b) := e'.injective (by
    have h₁ : e (l.hom b) = (b, X.d b) :=
      (congrArg e (DFunLike.congr_fun hl b)).trans (principalLeftCoordinates X b)
    have h₂ : e' (l'.hom (f.ring b)) = (f.ring b, Y.d (f.ring b)) :=
      (congrArg e' (DFunLike.congr_fun hl' (f.ring b))).trans (principalLeftCoordinates Y _)
    rw [hg, h₁, h₂]
    exact Prod.ext rfl (hτ b))
  have hR (b : X.B) : g₀ (r.hom b) = r'.hom (f.ring b) := e'.injective (by
    have h₁ : e (r.hom b) = (b, 0) := (congrArg e (DFunLike.congr_fun hr b)).trans
      (X.exists_principalParts_coordinates.choose_spec.2.1 b)
    have h₂ : e' (r'.hom (f.ring b)) = (f.ring b, 0) :=
      (congrArg e' (DFunLike.congr_fun hr' (f.ring b))).trans
        (Y.exists_principalParts_coordinates.choose_spec.2.1 (f.ring b))
    rw [hg, h₁, h₂]
    exact Prod.ext rfl τ.map_zero)
  have hP (y : X.firstOrder.B) : p'.hom (g₀ y) = f.ring (p.hom y) :=
    (principalProjection_coord Y p' hp' _).trans
      ((congrArg Prod.fst (hg y)).trans (congrArg f.ring (principalProjection_coord X p hp y).symm))
  let g : (Object.mk a Y.firstOrder : Object H) ⟶ Object.mk b X.firstOrder :=
    ⟨f.baseLE, f.openLE, g₀, hpd, fun t ↦ (congrArg g₀ (r.hom.commutes t).symm).trans
      ((hR _).trans ((congrArg r'.hom (f.base_comm t)).trans (r'.hom.commutes _))),
      fun y ↦ (DFunLike.congr_fun p'.over (g₀ y)).symm.trans
        ((congrArg Y.augmentation (hP y)).trans
          ((f.aug_comm _).trans (congrArg _ (DFunLike.congr_fun p.over y))))⟩
  exact ⟨g, Hom.ext (RingHom.ext hL), Hom.ext (RingHom.ext hR), hg⟩

private def coeffRes (F : Crystal H) (f : (Object.mk a Y : Object H) ⟶ Object.mk b X) :
    (fixedCrystal F b).value X →ₛₗ[(show X.B →+* Y.B from f.ring)] (fixedCrystal F a).value Y :=
  ((coefficients H).obj F).restrictₛₗ f.op

private theorem coeffRes_comp (F : Crystal H) {c : Chart H} [Algebra.FiniteType c.A c.base.R]
    {Z : Cris c.base} (f : (Object.mk a Y : Object H) ⟶ Object.mk b X)
    (g : (Object.mk c Z : Object H) ⟶ Object.mk a Y) (m) :
    coeffRes F g (coeffRes F f m) = coeffRes F (g ≫ f) m :=
  (((coefficients H).obj F).map_comp_apply f.op g.op m).symm

private theorem connection_natural (F : Crystal H) (f : (Object.mk a Y : Object H) ⟶ Object.mk b X)
    (τ : X.Omega →ₛₗ[(show X.B →+* Y.B from f.ring)] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.ring b))
    (m : (fixedCrystal F b).value X) :
    TensorProduct.map (coeffRes F f) τ ((fixedCrystal F b).connection X m) =
      (fixedCrystal F a).connection Y (coeffRes F f m) := by
  obtain ⟨p, hp, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨p', hp', hsec'⟩ := Y.firstOrder_sections
  obtain ⟨l', hl', _⟩ := hsec' .left
  obtain ⟨r', hr', _⟩ := hsec' .right
  obtain ⟨g, hgl, hgr, hg⟩ := firstOrderMap f τ hτ p p' hp hp' l r l' r' hl hr hl' hr'
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.firstOrder.B := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨ι, _, hι, hιc⟩ := ((fixedCrystal F b).existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨ι', hi', hι', hιc'⟩ := ((fixedCrystal F a).existsUnique_connection Y).exists.choose_spec l' r' hl' hr'
  have commute (i : X ⟶ X.firstOrder) (j : Y ⟶ Y.firstOrder)
      (h : g ≫ b.fixed.map i.op = a.fixed.map j.op ≫ f) (n : (fixedCrystal F b).value X) :
      coeffRes F g (coeffRes F (b.fixed.map i.op) n) = coeffRes F (a.fixed.map j.op) (coeffRes F f n) :=
    (coeffRes_comp F (b.fixed.map i.op) g n).trans
      ((congrArg (fun k : (Object.mk a Y.firstOrder : Object H) ⟶ Object.mk b X ↦ coeffRes F k n) h).trans
        (coeffRes_comp F f (a.fixed.map j.op) n).symm)
  have hmap (t : (fixedCrystal F b).value X ⊗[X.B] X.Omega) :
      coeffRes F g (ι t) = ι' (TensorProduct.map (coeffRes F f) τ t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, map_add, map_add, map_add, ht, hu]
    | tmul n w =>
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (τ (Submodule.Quotient.mk z))
        have hq (z : X.iOne.carrier) :
            X.exists_principalParts_coordinates.choose (q z) = (0, Submodule.Quotient.mk z) :=
          X.exists_principalParts_coordinates.choose_spec.2.2.1 z
        have hq' : Y.exists_principalParts_coordinates.choose (q' z') =
            (0, Submodule.Quotient.mk z') := Y.exists_principalParts_coordinates.choose_spec.2.2.1 z'
        have hgq : g.ring (q z) = q' z' :=
          Y.exists_principalParts_coordinates.choose.injective (by
            rw [hg, hq, hq']
            exact Prod.ext f.ring.map_zero hz'.symm)
        let α : X.Omega := Submodule.Quotient.mk z
        let β : Y.Omega := Submodule.Quotient.mk z'
        have hβα : β = τ α := hz'
        have hi : ι (n ⊗ₜ[X.B] α) =
            q z • coeffRes F (b.fixed.map r.op) n := hι n z
        show coeffRes F g (ι (n ⊗ₜ[X.B] α)) =
          ι' (TensorProduct.map (coeffRes F f) τ (n ⊗ₜ[X.B] α))
        rw [hi, map_smulₛₗ, TensorProduct.map_tmul, ← hβα]
        refine Eq.trans ?_ (hι' _ _).symm
        exact congrArg₂ (fun (k : Y.firstOrder.B) (v : (fixedCrystal F a).value Y.firstOrder) ↦ k • v)
          hgq (commute r r' hgr n)
  have hc : ι ((fixedCrystal F b).connection X m) = coeffRes F (b.fixed.map l.op) m - coeffRes F (b.fixed.map r.op) m := hιc m
  have hc' : ι' ((fixedCrystal F a).connection Y (coeffRes F f m)) =
      coeffRes F (a.fixed.map l'.op) (coeffRes F f m) -
        coeffRes F (a.fixed.map r'.op) (coeffRes F f m) := hιc' _
  apply hi'
  rw [← hmap, hc, hc', map_sub]
  exact congrArg₂ (· - ·) (commute l l' hgl m) (commute r r' hgr m)

end FirstOrder

private def fixedFunctor (c : EmbeddedChart E) : Crystal H ⥤ Masullo.Crystal c.toChart.base :=
  ObjectProperty.lift (Masullo.IsCrystal (S := c.toChart.base))
    (coefficients H ⋙ PresheafOfModules.pushforward₀ c.toChart.fixed (rings H))
    (fun F ↦ fixed_isCrystal F c.toChart)

private def localEquivalence (c : EmbeddedChart E) (q : c.P.Frame) :=
  (crystals_equiv_integrable_connections c.P q).choose

private def localFunctor (c : EmbeddedChart E) (q : c.P.Frame) : Crystal H ⥤ CrystalMIC q :=
  fixedFunctor c ⋙ (localEquivalence c q).functor

private def evaluation (F : Crystal H) (c : EmbeddedChart E) (q : c.P.Frame) (r : ℕ) :
    ((localFunctor c q).obj F).system.level r ≃ₗ[(c.P.fiber r).B]
      (fixedCrystal F c.toChart).value (c.P.fiber r) :=
  (crystals_equiv_integrable_connections c.P q).choose_spec.choose (fixedCrystal F c.toChart) r

private theorem evaluation_connection (F : Crystal H) (c : EmbeddedChart E) (q : c.P.Frame)
    (r : ℕ) (m) :
    ((evaluation F c q r).toLinearMap.rTensor (c.P.fiber r).Omega)
        (((localFunctor c q).obj F).connection.eval r m) =
      (fixedCrystal F c.toChart).connection (c.P.fiber r)
        (evaluation F c q r (((localFunctor c q).obj F).system.proj r m)) :=
  (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.2.1
    (fixedCrystal F c.toChart) r m

private theorem evaluation_map {F G : Crystal H} (g : F ⟶ G)
    (c : EmbeddedChart E) (q : c.P.Frame) (r : ℕ) (m) :
    evaluation G c q r (((localFunctor c q).map g).app r m) =
      ((coefficients H).map g).app (op (c.level r)) (evaluation F c q r m) :=
  (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.2.2
    _ _ ((fixedFunctor c).map g) r m

private theorem evaluation_step (F : Crystal H) (c : EmbeddedChart E) (q : c.P.Frame)
    (r : ℕ) (f : c.level r ⟶ c.level (r+1)) (hf : f.ring = c.P.ringStep r) (m) :
    evaluation F c q r (((localFunctor c q).obj F).system.step r m) =
      ((coefficients H).obj F).map f.op (evaluation F c q (r+1) m) := by
  obtain ⟨g, hg⟩ := c.P.exists_fiberArrow r
  have h : c.toChart.fixed.map g.op = f := Hom.ext (hg.trans hf.symm)
  rw [← h]
  exact (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.1
    (fixedCrystal F c.toChart) r g hg m

private def localRes (F : Crystal H) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r) :
    ((localFunctor b qb).obj F).system.level r →ₛₗ[(show (b.P.fiber r).B →+* (a.P.fiber r).B from f.ring)]
      ((localFunctor a qa).obj F).system.level r :=
  let φ : (b.P.fiber r).B →+* (a.P.fiber r).B := f.ring
  let ρ : (fixedCrystal F b.toChart).value (b.P.fiber r) →ₛₗ[φ]
      (fixedCrystal F a.toChart).value (a.P.fiber r) := ((coefficients H).obj F).restrictₛₗ f.op
  (evaluation F a qa r).symm.toLinearMap.comp (ρ.comp (evaluation F b qb r).toLinearMap)

private theorem evaluation_res (F : Crystal H) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r) (m) :
    evaluation F a qa r (localRes F qa qb r f m) =
      ((coefficients H).obj F).map f.op (evaluation F b qb r m) :=
  (evaluation F a qa r).apply_symm_apply _

private theorem localRes_id (F : Crystal H) (a : EmbeddedChart E)
    (q : a.P.Frame) (r : ℕ) (m) : localRes F q q r (𝟙 _) m = m := by
  apply (evaluation F a q r).injective
  rw [evaluation_res]
  change ((coefficients H).obj F).map (𝟙 _) _ = _
  rw [PresheafOfModules.map_id]
  rfl

private theorem localRes_comp (F : Crystal H) {a b c : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (qc : c.P.Frame) (r : ℕ)
    (f : a.level r ⟶ b.level r) (g : b.level r ⟶ c.level r) (m) :
    localRes F qa qc r (f ≫ g) m = localRes F qa qb r f (localRes F qb qc r g m) := by
  apply (evaluation F a qa r).injective
  rw [evaluation_res, evaluation_res, evaluation_res]
  exact ((coefficients H).obj F).map_comp_apply g.op f.op _

private theorem localRes_naturality {F G : Crystal H} (g : F ⟶ G) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r) (m) :
    (((localFunctor a qa).map g).app r) (localRes F qa qb r f m) =
      localRes G qa qb r f ((((localFunctor b qb).map g).app r) m) := by
  apply (evaluation G a qa r).injective
  rw [evaluation_map, evaluation_res, evaluation_res, evaluation_map]
  exact (PresheafOfModules.naturality_apply ((coefficients H).map g) f.op _)

private theorem localRes_baseChange (F : Crystal H) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r) :
    letI := (show (b.P.fiber r).B →+* (a.P.fiber r).B from f.ring).toAlgebra
    ∃ e : (a.P.fiber r).B ⊗[(b.P.fiber r).B] ((localFunctor b qb).obj F).system.level r
        ≃ₗ[(a.P.fiber r).B] ((localFunctor a qa).obj F).system.level r,
      ∀ m, e (1 ⊗ₜ m) = localRes F qa qb r f m := by
  let φ : (b.P.fiber r).B →+* (a.P.fiber r).B := f.ring
  let := φ.toAlgebra
  let V := (fixedCrystal F b.toChart).value (b.P.fiber r)
  let W := (fixedCrystal F a.toChart).value (a.P.fiber r)
  let adj := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv V W
  let ρ : V ⟶ (ModuleCat.restrictScalars φ).obj W := ((coefficients H).obj F).map f.op
  have : IsIso (adj.symm ρ) := (coefficients_isCrystal F).2 f
  let e := (asIso (adj.symm ρ)).toLinearEquiv
  let h := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (a.P.fiber r).B (a.P.fiber r).B)
    (evaluation F b qb r)
  refine ⟨h.trans (e.trans (evaluation F a qa r).symm), fun m ↦ ?_⟩
  apply (evaluation F a qa r).injective
  rw [evaluation_res]
  change evaluation F a qa r ((evaluation F a qa r).symm (e (h (1 ⊗ₜ m)))) = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.AlgebraTensorModule.congr_tmul]
  exact congrArg (fun k : V ⟶ (ModuleCat.restrictScalars φ).obj W ↦ k (evaluation F b qb r m))
    (adj.apply_symm_apply ρ)

private theorem cancel_ambient {R B P : Type u} [CommRing R] [CommRing B] [CommRing P]
    {Y : Scheme.{u}} (i : Spec (CommRingCat.of P) ⟶ Y) [Mono i] (v : P →+* B)
    (f g : B →+* R)
    (h : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom v) ≫ i =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom v) ≫ i) :
    f.comp v = g.comp v := by
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem truncatedMap_ext {A : DividedPowerRing.{u}} {P : Type u} [CommRing P]
    (i : A →+* P) (J : Ideal P) (m n : ℕ+) (T : CompatibleTarget A i J)
    (hT : ((m : ℕ) : T.object) • T.object.dividedPowers.pdFiltration n = ⊥)
    (k l : (truncatedCompatibleEnvelope A i J m n).object →+* T.object)
    (hk : k.comp (truncatedCompatibleEnvelope A i J m n).map = T.map)
    (hl : l.comp (truncatedCompatibleEnvelope A i J m n).map = T.map)
    (hk' : (truncatedCompatibleEnvelope A i J m n).object.dividedPowers.IsDPMorphism T.object.dividedPowers k)
    (hl' : (truncatedCompatibleEnvelope A i J m n).object.dividedPowers.IsDPMorphism T.object.dividedPowers l) :
    k = l :=
  (truncatedCompatibleEnvelope_existsUnique A i J m n T hT).unique ⟨hk, hk'⟩ ⟨hl, hl'⟩

private theorem level_ext_over_ambient {a b : EmbeddedChart E} {r s : ℕ} (hrs : r ≤ s)
    {f g : a.level r ⟶ b.level s}
    (h : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient s =
      Spec.map (CommRingCat.ofHom g.ring) ≫ b.toAmbient s) : f = g := by
  let i := algebraMap b.toChart.A b.P.P
  let t := f.ring.comp (b.P.parameterMap s)
  have ht : g.ring.comp (b.P.parameterMap s) = t :=
    cancel_ambient b.ambient (b.P.parameterMap s) g.ring f.ring h.symm
  let v := (H.S.scheme.presheaf.map (homOfLE f.baseLE).op).hom
  have hb : t.comp i = (algebraMap a.toChart.A (a.P.fiber r).B).comp v :=
    RingHom.ext f.base_comm
  let Q := truncatedCompatibleEnvelope b.toChart.A i (RingHom.ker b.P.π.toRingHom)
    ⟨(s+1).factorial, Nat.factorial_pos _⟩ ⟨s+1, Nat.zero_lt_succ _⟩
  let T : CompatibleTarget b.toChart.A i (RingHom.ker b.P.π.toRingHom) := {
    object := (a.P.fiber r).B
    map := t
    carries := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      exact f.pd.ideal_comp (Ideal.mem_map_of_mem f.ring (Q.carries (Ideal.mem_map_of_mem Q.map hx)))
    compat := hb.symm ▸ compatible_restrict_base (base_ideal_restrict H.S b.V a.V f.baseLE)
      (H.S.dividedPowers.naturality _) (a.P.fiber r).compatible }
  apply Hom.ext
  exact truncatedMap_ext i _ ⟨(s+1).factorial, Nat.factorial_pos _⟩ ⟨s+1, Nat.zero_lt_succ _⟩
    T (fiber_factorial_bound a.P r s hrs) f.ring g.ring rfl ht f.pd g.pd

private def stepArrow (c : EmbeddedChart E) (r : ℕ) : c.level r ⟶ c.level (r+1) :=
  c.toChart.fixed.map (c.P.exists_fiberArrow r).choose.op

private theorem stepArrow_ring (c : EmbeddedChart E) (r : ℕ) : (stepArrow c r).ring = c.P.ringStep r :=
  (c.P.exists_fiberArrow r).choose_spec

private theorem spec_comp_to {R B P : Type u} [CommRing R] [CommRing B] [CommRing P]
    {Y : Scheme.{u}} (f : B →+* R) (g : P →+* B) (t : Spec (CommRingCat.of P) ⟶ Y) :
    Spec.map (CommRingCat.ofHom (f.comp g)) ≫ t =
      Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) ≫ t := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

private theorem spec_comp_triangle {R B P : Type u} [CommRing R] [CommRing B] [CommRing P]
    {Y : Scheme.{u}} (f : B →+* R) (g : P →+* B) (t : Spec (CommRingCat.of P) ⟶ Y)
    (s : Spec (CommRingCat.of B) ⟶ Y) (v : Spec (CommRingCat.of R) ⟶ Y)
    (hs : Spec.map (CommRingCat.ofHom g) ≫ t = s)
    (hv : Spec.map (CommRingCat.ofHom f) ≫ s = v) :
    Spec.map (CommRingCat.ofHom (f.comp g)) ≫ t = v := by rw [spec_comp_to, hs, hv]

private theorem stepArrow_ambient (c : EmbeddedChart E) (r : ℕ) :
    Spec.map (CommRingCat.ofHom (stepArrow c r).ring) ≫ c.toAmbient (r+1) = c.toAmbient r := by
  have h : (stepArrow c r).ring.comp (c.P.parameterMap (r+1)) = c.P.parameterMap r := by
    rw [stepArrow_ring]
    exact RingHom.ext fun _ ↦ rfl
  exact (spec_comp_to (stepArrow c r).ring (c.P.parameterMap (r+1)) c.ambient).symm.trans
    (congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k) ≫ c.ambient) h)

private theorem localRes_step (F : Crystal H) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r)
    (g : a.level (r+1) ⟶ b.level (r+1))
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r)
    (hg : Spec.map (CommRingCat.ofHom g.ring) ≫ b.toAmbient (r+1) = a.toAmbient (r+1)) (m) :
    localRes F qa qb r f (((localFunctor b qb).obj F).system.step r m) =
      ((localFunctor a qa).obj F).system.step r (localRes F qa qb (r+1) g m) := by
  have h : f ≫ stepArrow b r = stepArrow a r ≫ g := by
    apply level_ext_over_ambient (Nat.le_succ r)
    exact (spec_comp_triangle f.ring (stepArrow b r).ring _ _ _ (stepArrow_ambient b r) hf).trans
      (spec_comp_triangle (stepArrow a r).ring g.ring _ _ _ hg (stepArrow_ambient a r)).symm
  apply (evaluation F a qa r).injective
  rw [evaluation_res, evaluation_step F b qb r (stepArrow b r) (stepArrow_ring b r),
    evaluation_step F a qa r (stepArrow a r) (stepArrow_ring a r), evaluation_res]
  let P := (coefficients H).obj F
  exact (P.map_comp_apply (stepArrow b r).op f.op _).symm.trans
    ((P.congr_map_apply (congrArg Quiver.Hom.op h) _).trans
      (P.map_comp_apply g.op (stepArrow a r).op _))

private theorem localRes_horizontal (F : Crystal H) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r) :
    let A := (localFunctor a qa).obj F
    let B := (localFunctor b qb).obj F
    ∃ t : B.system.level r ⊗[(b.P.fiber r).B] (b.P.fiber r).Omega →+
          A.system.level r ⊗[(a.P.fiber r).B] (a.P.fiber r).Omega,
      (∀ m z, t (m ⊗ₜ (b.P.fiber r).d z) = localRes F qa qb r f m ⊗ₜ (a.P.fiber r).d (f.ring z)) ∧
      ∀ m m', localRes F qa qb r f (B.system.proj r m) = A.system.proj r m' →
        t (B.connection.eval r m) = A.connection.eval r m' := by
  intro A B
  let X := b.P.fiber r
  let Y := a.P.fiber r
  obtain ⟨τ, hτ⟩ := omegaMap (X := X) (Y := Y) f
  let t := TensorProduct.map (localRes F qa qb r f) τ
  refine ⟨t.toAddMonoidHom, fun m z ↦ (TensorProduct.map_tmul _ _ _ _).trans
    (congrArg (localRes F qa qb r f m ⊗ₜ ·) (hτ z)), fun m m' he ↦ ?_⟩
  let u := evaluation F b qb r
  let v := evaluation F a qa r
  let ub := u.toLinearMap.rTensor X.Omega
  let va := v.toLinearMap.rTensor Y.Omega
  have hmap (z : B.system.level r ⊗[X.B] X.Omega) :
      va (t z) = TensorProduct.map (coeffRes F f) τ (ub z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul n w =>
        exact congrArg (· ⊗ₜ[Y.B] τ w) (evaluation_res F qa qb r f n)
  apply (v.rTensor Y.Omega).injective
  change va (t (B.connection.eval r m)) = va (A.connection.eval r m')
  rw [hmap, show ub (B.connection.eval r m) = _ from evaluation_connection F b qb r m,
    show va (A.connection.eval r m') = _ from evaluation_connection F a qa r m']
  exact (connection_natural F f τ hτ _).trans (congrArg ((fixedCrystal F a.toChart).connection Y)
    ((evaluation_res F qa qb r f _).symm.trans (congrArg v he)))

private def chartSystem (E : Embedding H) (F : Crystal H) : GlobalMIC E where
  mic c q := (localFunctor c q).obj F
  res qa qb r f _ := localRes F qa qb r f
  identity c q r _ := localRes_id F c q r
  compose qa qb qc r f g _ _ _ := localRes_comp F qa qb qc r f g
  baseChange qa qb r f _ := localRes_baseChange F qa qb r f
  reduction qa qb r f g hf hg := localRes_step F qa qb r f g hf hg
  horizontal qa qb r f _ := localRes_horizontal F qa qb r f

private def evaluationFunctor (E : Embedding H) : Crystal H ⥤ GlobalMIC E where
  obj := chartSystem E
  map g := {
    app := fun c q ↦ (localFunctor c q).map g
    natural := fun qa qb r f _ ↦ localRes_naturality g qa qb r f }
  map_id F := GlobalMIC.Hom.ext (funext fun c ↦ funext fun q ↦ (localFunctor c q).map_id F)
  map_comp f g := GlobalMIC.Hom.ext (funext fun c ↦ funext fun q ↦ (localFunctor c q).map_comp f g)

section ChangeChart
variable {A : DividedPowerRing.{u}} {S : CrisBase A}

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

/-- Quotient a bounded compatible envelope by the kernel on its PD ideal.
The quotient embeds in the product of the target and the closed ring. -/
private theorem pairQuotient {P : Type u} [CommRing P] [Algebra A P]
    (π : P →ₐ[A] S.R) (hπ : Function.Surjective π) {B : DividedPowerRing.{u}}
    (D : CompatibleTarget A (algebraMap A P) (RingHom.ker π.toRingHom))
    (m n : ℕ+) (hb : ((m : ℕ) : D.object) • D.object.dividedPowers.pdFiltration n = ⊥)
    (a : D.object →+* S.R) (ha : a.comp D.map = π.toRingHom)
    (hk : RingHom.ker a = D.object.ideal)
    (b : D.object →+* B) (hpd : D.object.dividedPowers.IsDPMorphism B.dividedPowers b) :
    ∃ (Z : Cris S) (i : Z.B →+* B) (p : P →+* Z.B),
      Z.B.dividedPowers.IsDPMorphism B.dividedPowers i ∧
      i.comp p = b.comp D.map ∧ Z.augmentation.toRingHom.comp p = π.toRingHom ∧
      p.comp (algebraMap A P) = algebraMap A Z.B ∧
      ∀ x y, i x = i y → Z.augmentation x = Z.augmentation y → x = y := by
  let W := D.object
  let K := RingHom.ker b ⊓ W.ideal
  have hK : W.dividedPowers.IsSubDPIdeal K := W.dividedPowers.isSubDPIdeal_ker _ hpd
  have hInf : W.dividedPowers.IsSubDPIdeal (K ⊓ W.ideal) := (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  let q := Ideal.Quotient.mk K
  let Q := DividedPowerRing.of (W ⧸ K) (W.ideal.map q)
    (DividedPowers.Quotient.dividedPowers W.dividedPowers hInf)
  have hq : W.dividedPowers.IsDPMorphism Q.dividedPowers q :=
    DividedPowers.Quotient.isDPMorphism W.dividedPowers hInf
  let i : Q →+* B := Ideal.Quotient.lift K b fun _ hx ↦ RingHom.mem_ker.mp hx.1
  let p := q.comp D.map
  let : Algebra A Q := (p.comp (algebraMap A P)).toAlgebra
  have hK0 : ∀ x ∈ K, a x = 0 := fun _ hx ↦ RingHom.mem_ker.mp (hk.symm ▸ hx.2)
  let aug := Ideal.Quotient.lift K a hK0
  let Z : Cris S := {
    B := Q
    compatible := D.quotient_compatible A _ _ K hK.isSubideal _ hq
    augmentation := { __ := aug
                      commutes' := fun t ↦ (RingHom.congr_fun ha (algebraMap A P t)).trans (π.commutes t) }
    surjective := fun r ↦ by
      obtain ⟨t, rfl⟩ := hπ r
      exact ⟨p t, RingHom.congr_fun ha t⟩
    ker_eq := (Ideal.ker_quotient_lift a hK0).trans (congrArg (Ideal.map q) hk)
    bounded := ⟨m, n, by
      have he := congrArg (Ideal.map q) hb
      rw [Ideal.map_pointwise_smul, map_natCast, hq.map_pdFiltration_eq
        (show W.ideal.map q = Q.ideal from rfl) n, Ideal.map_bot] at he
      exact he⟩ }
  refine ⟨Z, i, p, DividedPowers.IsDPMorphism.of_comp _ _ _ q i rfl hq hpd, rfl, ha, rfl, ?_⟩
  intro x y hx hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := K) y
  apply Ideal.Quotient.eq.mpr
  refine ⟨RingHom.mem_ker.mpr ?_, hk ▸ RingHom.mem_ker.mpr ?_⟩
  · rw [map_sub]; exact sub_eq_zero.mpr hx
  · rw [map_sub]; exact sub_eq_zero.mpr hy

private theorem pairFactor {Z X : Cris S} {B : DividedPowerRing.{u}}
    (i : Z.B →+* B) (hi : Z.B.dividedPowers.IsDPMorphism B.dividedPowers i)
    (he : ∀ x y, i x = i y → Z.augmentation x = Z.augmentation y → x = y)
    (l : X.B →ₐ[A] Z.B) (hl : Z.augmentation.comp l = X.augmentation)
    (hd : X.B.dividedPowers.IsDPMorphism B.dividedPowers (i.comp l.toRingHom)) :
    X.B.dividedPowers.IsDPMorphism Z.B.dividedPowers l.toRingHom := by
  have h (x : X.B) (hx : x ∈ X.B.ideal) : l x ∈ Z.B.ideal := by
    rw [← Z.ker_eq]
    exact RingHom.mem_ker.mpr ((AlgHom.congr_fun hl x).trans (RingHom.mem_ker.mp (X.ker_eq.symm ▸ hx)))
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr fun x ↦ h x, fun n hn x hx ↦ he _ _ ?_ ?_⟩
  · exact (hi.dpow_comp _ (h x hx)).symm.trans (hd.dpow_comp _ hx)
  · exact (RingHom.mem_ker.mp (Z.ker_eq.symm ▸ Z.B.dividedPowers.dpow_mem hn (h x hx))).trans
      (RingHom.mem_ker.mp (Z.ker_eq.symm ▸ h _ (X.B.dividedPowers.dpow_mem hn hx))).symm

/-- Pull back a thickening along a map of closed rings. Using the compatible
envelope of the ring of pairs ensures compatibility even if the base PD ideal
does not map into the augmentation ideal. -/
private theorem pairExists (S : CrisBase A) {B : DividedPowerRing.{u}} {R : Type u}
    [CommRing R] (u : A →+* B) (v : S.R →+* R) (w : B →+* R)
    (hu : DividedPowerRing.IsCompatible A B u)
    (hw : Function.Surjective w) (hk : RingHom.ker w = B.ideal)
    (hc : w.comp u = v.comp (algebraMap A S.R))
    (m n : ℕ+) (hb : ((m : ℕ) : B) • B.dividedPowers.pdFiltration n = ⊥) :
    ∃ (Z : Cris S) (i : Z.B →+* B), Z.B.dividedPowers.IsDPMorphism B.dividedPowers i ∧
      i.comp (algebraMap A Z.B) = u ∧ w.comp i = v.comp Z.augmentation.toRingHom ∧
      ∀ (X : Cris S) (f : X.B →+* B), X.B.dividedPowers.IsDPMorphism B.dividedPowers f →
        f.comp (algebraMap A X.B) = u → w.comp f = v.comp X.augmentation.toRingHom →
        ∃! g : X ⟶ Z, i.comp g.hom.toRingHom = f := by
  let P := (w.comp (RingHom.fst B S.R)).eqLocus (v.comp (RingHom.snd B S.R))
  let a : A →+* P := (u.prod (algebraMap A S.R)).codRestrict P (RingHom.congr_fun hc)
  let : Algebra A P := a.toAlgebra
  let j := (RingHom.fst B S.R).comp P.subtype
  let π : P →ₐ[A] S.R := { __ := (RingHom.snd B S.R).comp P.subtype, commutes' := fun _ ↦ rfl }
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨b, h⟩ := hw (v x)
    exact ⟨⟨(b, x), h⟩, rfl⟩
  let J := RingHom.ker π.toRingHom
  let D := truncatedCompatibleEnvelope A a J m n
  let T : CompatibleTarget A a J := {
    object := B
    map := j
    carries := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
      change j x ∈ B.ideal
      rw [← hk]
      exact RingHom.mem_ker.mpr (x.property.trans ((congrArg v (RingHom.mem_ker.mp hx)).trans (map_zero _)))
    compat := hu }
  obtain ⟨b, ⟨hj, hpd⟩, _⟩ := truncatedCompatibleEnvelope_existsUnique A a J m n T hb
  obtain ⟨k, hπk, _, hk'⟩ := compatibleTarget_augmentation (S := S) π hπ D (fun U hU ↦ by
    apply truncatedCompatibleEnvelope_existsUnique
    have h : U.object.dividedPowers.pdFiltration n = ⊥ :=
      le_bot_iff.mp (hU ▸ U.object.dividedPowers.pdFiltration_le_self n.ne_zero)
    rw [h, Submodule.smul_bot'])
  obtain ⟨Z, i, p, hi, hip, hap, hp, he⟩ := pairQuotient (S := S) π hπ (B := B) D m n
    (truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A a J m n) k hπk hk' b hpd
  have hpi : i.comp p = j := hip.trans hj
  refine ⟨Z, i, hi, by rw [← hp, ← RingHom.comp_assoc, hpi]; rfl, ?_, ?_⟩
  · ext z
    obtain ⟨x, hx⟩ := hπ (Z.augmentation z)
    have h : z - p x ∈ Z.B.ideal := by
      rw [← Z.ker_eq, RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr ((RingHom.congr_fun hap x).trans hx).symm
    have h' := hi.ideal_comp (Ideal.mem_map_of_mem i h)
    have hz : w (i z) = w (i (p x)) := by
      rw [← hk, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at h'
      exact h'
    exact hz.trans ((congrArg w (RingHom.congr_fun hpi x)).trans (x.property.trans (congrArg v hx)))
  · intro X f hf hfA hfR
    let d := (f.prod X.augmentation.toRingHom).codRestrict P (RingHom.congr_fun hfR)
    let l : X.B →ₐ[A] Z.B := {
      __ := p.comp d
      commutes' := fun t ↦ (congrArg p (show d (algebraMap A X.B t) = a t from
        Subtype.ext (Prod.ext (RingHom.congr_fun hfA t) (X.augmentation.commutes t)))).trans
          (RingHom.congr_fun hp t) }
    have hl : Z.augmentation.comp l = X.augmentation := AlgHom.ext fun x ↦ RingHom.congr_fun hap (d x)
    have hf' : i.comp l.toRingHom = f := RingHom.ext fun x ↦ RingHom.congr_fun hpi (d x)
    refine ⟨⟨l, pairFactor i hi he l hl (hf'.symm ▸ hf), hl⟩, hf', fun g hg ↦ ?_⟩
    exact Cris.Hom.ext (AlgHom.ext fun x ↦ he _ _ ((RingHom.congr_fun hg x).trans
      (RingHom.congr_fun hf' x).symm) ((AlgHom.congr_fun g.over x).trans (AlgHom.congr_fun hl x).symm))

end ChangeChart

private structure Under (T : Object H) (c : Chart H) : Prop where
  v : T.chart.V.1 ≤ c.V.1
  u : T.chart.U.1 ≤ c.U.1

/-- Every arrow from `T` into a thickening on `c` factors uniquely through
the same thickening `Z` on `c`. This also compares arrows with different targets. -/
private theorem factor_fixed (T : Object H) (c : Chart H) (h : Under T c) :
    ∃ (Z : Cris c.base) (p : T ⟶ Object.mk c Z),
      ∀ (X : Cris c.base) (f : T ⟶ Object.mk c X), ∃! g : X ⟶ Z, p ≫ c.fixed.map g.op = f := by
  let v : c.A →+* T.chart.A := (H.S.scheme.presheaf.map (homOfLE h.v).op).hom
  let w : c.base.R →+* T.chart.base.R := (H.X.presheaf.map (homOfLE h.u).op).hom
  let u := (algebraMap T.chart.A T.D.B).comp v
  have hc : T.D.augmentation.toRingHom.comp u = w.comp (algebraMap c.A c.base.R) :=
    (RingHom.ext fun t ↦ T.D.augmentation.commutes (v t)).trans
      (congrArg CommRingCat.Hom.hom ((H.f.map_appLE T.chart.over (homOfLE h.v).op).trans
        (H.f.appLE_map c.over (homOfLE h.u).op).symm))
  obtain ⟨m, n, hb⟩ := T.D.bounded
  obtain ⟨Z, i, hi, hiA, hiR, hZ⟩ := pairExists c.base (B := T.D.B) u w T.D.augmentation.toRingHom
    (compatible_restrict_base (base_ideal_restrict H.S c.V T.chart.V h.v)
      (H.S.dividedPowers.naturality _) T.D.compatible) T.D.surjective T.D.ker_eq hc m n hb
  refine ⟨Z, ⟨h.v, h.u, i, hi, RingHom.congr_fun hiA, RingHom.congr_fun hiR⟩, fun X f ↦ ?_⟩
  obtain ⟨g, hg, huniq⟩ := hZ X f.ring f.pd (RingHom.ext f.base_comm) (RingHom.ext f.aug_comm)
  exact ⟨g, Hom.ext hg, fun g' he ↦ huniq _ (congrArg Hom.ring he)⟩

section Scalars
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
  {f : R →+* S} {g : S →+* T}

/-- The universal property of a cartesian restriction, expressed without
choosing algebra structures for composites of ring homomorphisms. -/
private def Universal (i : M →ₛₗ[f] N) : Prop :=
  ∀ {C : Type u} [CommRing C] (v : S →+* C) (W : ModuleCat.{u} C)
    (a : M →ₛₗ[v.comp f] W), ∃! b : N →ₛₗ[v] W, ∀ x, b (i x) = a x

private theorem tensorUniversal (i : M →ₛₗ[f] N)
    (hi : letI := f.toAlgebra
          ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ m, e (1 ⊗ₜ m) = i m) : Universal i := by
  let := f.toAlgebra
  obtain ⟨e, he⟩ := hi
  intro C _ v W a
  let : Module S W := Module.compHom W v
  let : Module R W := Module.compHom W (v.comp f)
  have : IsScalarTower R S W := IsScalarTower.of_compHom R S W
  let a' : M →ₗ[R] W := { toFun := a, map_add' := a.map_add, map_smul' := a.map_smulₛₗ }
  let l := a'.liftBaseChange S
  let b : N →ₛₗ[v] W := {
    toFun y := l (e.symm y)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun s y ↦ by rw [map_smul, map_smul]; rfl }
  have hb (m : M) : b (i m) = a m := by
    change l (e.symm (i m)) = _
    rw [← he, LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]; rfl
  refine ⟨b, hb, fun b' hb' ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul s m =>
    rw [show s ⊗ₜ[R] m = s • (1 ⊗ₜ[R] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, he, map_smulₛₗ, map_smulₛₗ, hb, hb']

private theorem universal_of_iso (i : M ⟶ (ModuleCat.restrictScalars f).obj N)
    (hi : IsIso (((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm i))
    (l : M →ₛₗ[f] N) (hl : ∀ m, i m = l m) : Universal l := by
  apply tensorUniversal
  let adj := (ModuleCat.extendRestrictScalarsAdj f).homEquiv M N
  let := f.toAlgebra
  exact ⟨(asIso (adj.symm i)).toLinearEquiv, fun m ↦
    (congrArg (fun k : M ⟶ (ModuleCat.restrictScalars f).obj N ↦ k m) (adj.apply_symm_apply i)).trans
      (hl m)⟩

private def seqMap (a : M →ₛₗ[f] N) (b : N →ₛₗ[g] L) : M →ₛₗ[g.comp f] L :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  b.comp a

private theorem Universal.ext {i : M →ₛₗ[f] N} (hi : Universal i)
    (a b : N →ₛₗ[g] L) (h : ∀ x, a (i x) = b (i x)) (y : N) : a y = b y := by
  have e : a = b := (hi g L (seqMap i b)).unique h (fun _ ↦ rfl)
  exact DFunLike.congr_fun e y

private theorem Universal.comp {i : M →ₛₗ[f] N} {j : N →ₛₗ[g] L}
    (hi : Universal i) (hj : Universal j) (k : M →ₛₗ[g.comp f] L)
    (h : ∀ x, j (i x) = k x) : Universal k := by
  intro C _ v W a
  obtain ⟨b, hb, _⟩ := hi (v.comp g) W a
  obtain ⟨c, hc, _⟩ := hj v W b
  refine ⟨c, fun x ↦ by rw [← h, hc, hb], fun d hd ↦ LinearMap.ext (hj.ext d c ?_)⟩
  exact hi.ext (g := v.comp g) (seqMap j d) (seqMap j c) fun x ↦
    ((congrArg d (h x)).trans (hd x)).trans ((hc _).trans (hb x)).symm

end Scalars

private theorem smallSmooth {Y S : Scheme.{u}} (f : Y ⟶ S) [Smooth f] {V : S.Opens} (hV : IsAffineOpen V)
    {W₀ : Y.Opens} (hW₀ : IsAffineOpen W₀) (e : W₀ ≤ f ⁻¹ᵁ V) (y : Y) (hx₀ : y ∈ W₀) :
    ∃ (W : Y.Opens) (_ : IsAffineOpen W) (_ : y ∈ W) (hWV : W ≤ f ⁻¹ᵁ V),
      (f.appLE V W hWV).hom.IsStandardSmooth ∧ W ≤ W₀ := by
  have hs := RingHom.smooth_iff_locally_isStandardSmooth.mp (f.smooth_appLE hV hW₀ e)
  obtain ⟨s, hs, hsm⟩ := (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp hs
  have he := iSup_basicOpen_of_span_eq_top (X := Y) W₀ _ hs
  have hm : y ∈ (⨆ i ∈ (s : Set Γ(Y, W₀)), Y.basicOpen i) := he.symm ▸ hx₀
  obtain ⟨r, hr, hx⟩ : ∃ r ∈ s, y ∈ Y.basicOpen r := by simpa using hm
  let W := Y.basicOpen r
  have hW : IsAffineOpen W := hW₀.basicOpen r
  have hWV : W ≤ f ⁻¹ᵁ V := (Y.basicOpen_le r).trans e
  have hsm : (f.appLE V W hWV).hom.IsStandardSmooth := by
    rw [← f.appLE_map e (homOfLE (Y.basicOpen_le r)).op]
    have : IsLocalization.Away r Γ(Y, Y.basicOpen r) := hW₀.isLocalization_basicOpen r
    exact hsm r hr _
  exact ⟨W, hW, hx, hWV, hsm, Y.basicOpen_le r⟩

private theorem subchart (E : Embedding H) (V : H.S.scheme.Opens) (hV : IsAffineOpen V)
    (x : H.X) (hxV : H.f x ∈ V) (O : E.Y.Opens) (hxO : E.j x ∈ O) :
    ∃ c : EmbeddedChart E, x ∈ c.U.1 ∧ Nonempty c.P.Frame ∧ c.V.1 = V ∧
      c.ambient.opensRange ≤ O := by
  have hx : E.j x ∈ O ⊓ E.g ⁻¹ᵁ V :=
    ⟨hxO, show (E.j ≫ E.g) x ∈ V by rwa [E.over]⟩
  obtain ⟨W₀, hW₀, hx₀, hw⟩ := exists_isAffineOpen_mem_and_subset hx
  have e : W₀ ≤ E.g ⁻¹ᵁ V := fun _ h ↦ (hw h).2
  obtain ⟨W, hW, hx, hWV, hsm, hle⟩ := smallSmooth E.g hV hW₀ e _ hx₀
  obtain ⟨a, hx', hq, ha, ha'⟩ := framed_of_smooth E V W hV hW hWV hsm
  exact ⟨a, by rw [hx']; exact hx, hq, ha, ha'.le.trans (hle.trans (fun _ h ↦ (hw h).1))⟩

private def valAt (F : Crystal H) (T : Object H) : ModuleCat.{u} T.D.B :=
  ((coefficients H).obj F).obj (op T)

private def resAt (F : Crystal H) {T W : Object H} (p : T ⟶ W) :
    valAt F W →ₛₗ[p.ring] valAt F T :=
  ((coefficients H).obj F).restrictₛₗ p.op

private theorem resAt_comp (F : Crystal H) {T U V : Object H} (p : T ⟶ U) (q : U ⟶ V) (x) :
    resAt F p (resAt F q x) = resAt F (p ≫ q) x :=
  (((coefficients H).obj F).map_comp_apply q.op p.op x).symm

private theorem resAt_id (F : Crystal H) (T : Object H) (x) :
    resAt F (𝟙 T) x = x := by
  let P := (coefficients H).obj F
  change P.map (𝟙 (op T)) x = _
  rw [P.map_id]; rfl

private theorem resAt_bc (F : Crystal H) {T W : Object H} (p : T ⟶ W) :
    Universal (resAt F p) :=
  universal_of_iso (M := valAt F W) (N := valAt F T) (f := p.ring)
    (((coefficients H).obj F).map p.op) ((coefficients_isCrystal F).2 p) _ (fun _ ↦ rfl)

private theorem Under.pre {U T : Object H} {c : Chart H} (h : Under T c) (f : U ⟶ T) :
    Under U c := ⟨f.baseLE.trans h.v, f.openLE.trans h.u⟩

private def fixedApp {F G : Crystal H} {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (k : fixedCrystal F b ⟶ fixedCrystal G b) (X : Cris b.base) :
    valAt F ⟨b, X⟩ →ₗ[X.B] valAt G ⟨b, X⟩ := (k.hom.app (op (op X))).hom

private theorem extendFixed {F G : Crystal H} {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (k : fixedCrystal F b ⟶ fixedCrystal G b) {T : Object H} (hT : Under T b) :
    ∃ l : valAt F T →ₗ[T.D.B] valAt G T, ∀ (X : Cris b.base) (f : T ⟶ Object.mk b X) m,
      l (resAt F f m) = resAt G f (fixedApp k X m) := by
  obtain ⟨Z, p, hp⟩ := factor_fixed T b hT
  obtain ⟨l, hl, _⟩ := resAt_bc F p (RingHom.id _) (valAt G T)
    (seqMap (f := RingHom.id _) (g := p.ring) (fixedApp k Z) (resAt G p))
  refine ⟨l, fun X f m ↦ ?_⟩
  obtain ⟨g, rfl, _⟩ := hp X f
  have e : fixedApp k Z (resAt F (b.fixed.map g.op) m) =
      resAt G (b.fixed.map g.op) (fixedApp k X m) := ConcreteCategory.congr_hom (k.hom.naturality g.op.op) m
  exact (congrArg l (resAt_comp F p (b.fixed.map g.op) m).symm).trans <|
    (hl _).trans <| (congrArg (resAt G p) e).trans (resAt_comp G p _ _)

private theorem extendFixed_natural {F G : Crystal H} {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (k : fixedCrystal F b ⟶ fixedCrystal G b) {U T : Object H} (f : U ⟶ T) (hT : Under T b) (m) :
    (extendFixed k (hT.pre f)).choose (resAt F f m) =
      resAt G f ((extendFixed k hT).choose m) := by
  obtain ⟨Z, p, _⟩ := factor_fixed T b hT
  refine Universal.ext (g := f.ring) (L := valAt G U) (resAt_bc F p)
    (seqMap (f := f.ring) (g := RingHom.id _) (resAt F f) (extendFixed k (hT.pre f)).choose)
    (seqMap (f := RingHom.id _) (g := f.ring) (extendFixed k hT).choose (resAt G f)) ?_ m
  intro x
  change (extendFixed k (hT.pre f)).choose (resAt F f (resAt F p x)) =
    resAt G f ((extendFixed k hT).choose (resAt F p x))
  rw [resAt_comp, (extendFixed k (hT.pre f)).choose_spec, (extendFixed k hT).choose_spec, resAt_comp]

private theorem chartPointing (T : Object H) (b : EmbeddedChart E) (h : Under T b.toChart) :
    ∃ r, Nonempty (T ⟶ b.level r) := by
  obtain ⟨Z, p, _⟩ := factor_fixed T b.toChart h
  obtain ⟨m, n, hb⟩ := Z.bounded
  obtain ⟨f, hf⟩ := Z.exists_lift b.P.π b.P.surjective
  obtain ⟨g, _⟩ := (Z.lift_from_factorial_envelope b.P.π b.P.surjective m n hb f hf).exists
  let N := max m n
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero N.ne_zero
  have he : N = (⟨r+1, Nat.zero_lt_succ _⟩ : ℕ+) := Subtype.ext hr
  change Cris.ofPresentation _ b.P.π b.P.surjective
    ⟨(N : ℕ).factorial, Nat.factorial_pos _⟩ N ⟶ Z at g
  rw [he] at g
  exact ⟨r, ⟨p ≫ b.toChart.fixed.map g.op⟩⟩

private theorem around (E : Embedding H) (T : Object H) (O : E.Y.Opens)
    (hO : T.chart.U.1 ≤ E.j ⁻¹ᵁ O) (point : PrimeSpectrum T.D.B) :
    ∃ (Z : Object H) (f : Z ⟶ T), IsRestriction f ∧ point ∈ Set.range (PrimeSpectrum.comap f.ring) ∧
      ∃ c : EmbeddedChart E, Nonempty c.P.Frame ∧ Under Z c.toChart ∧
        c.V.1 = T.chart.V.1 ∧ c.ambient.opensRange ≤ O := by
  obtain ⟨q, rfl⟩ := (closedToAmbient_homeomorph T).surjective point
  let x := T.chart.U.2.fromSpec q
  have hx : x ∈ T.chart.U.1 := by
    change x ∈ (T.chart.U.1 : Set H.X)
    rw [← T.chart.U.2.range_fromSpec]
    exact Set.mem_range_self q
  obtain ⟨c, hc, hq, hv, ho⟩ := subchart E _ T.chart.V.2 x (T.chart.over hx) O (hO hx)
  obtain ⟨z, hzU, hz⟩ := T.chart.U.2.exists_basicOpen_le (⟨x, hc⟩ : c.U.1) hx
  obtain ⟨b, rfl⟩ := T.D.surjective z
  obtain ⟨Z, f, _, hu, hf, hr⟩ := exists_basicRestriction T 1 b (by rw [map_one]; exact one_dvd _)
  exact ⟨Z, f, hf, hr.symm ▸ (mem_basicOpen_augmentation T b q).2 hz,
    c, hq, ⟨f.baseLE.trans hv.ge, hu.le.trans hzU⟩, hv, ho⟩

private def localSieve (E : Embedding H) (T : Object H) : Sieve T where
  arrows := fun {U} _ ↦ ∃ c : EmbeddedChart E, Nonempty c.P.Frame ∧ Under U c.toChart
  downward_closed := fun ⟨c, q, hc⟩ f ↦ ⟨c, q, hc.pre f⟩

private theorem localSieve_cover (E : Embedding H) (T : Object H) :
    localSieve E T ∈ zariski H T := by
  apply (GrothendieckTopology.mem_sInf _ _).2
  intro J hJ
  apply hJ
  intro p
  obtain ⟨Z, f, hf, hp, c, q, hc, _⟩ := around E T ⊤ (fun _ _ ↦ trivial) p
  exact ⟨Z, f, ⟨c, q, hc⟩, hf, hp⟩

private theorem valAt_sheaf (F : Crystal H) :
    Presieve.IsSheaf (zariski H) (((coefficients H).obj F).presheaf ⋙ forget AddCommGrpCat.{u}) :=
  Presieve.isSheaf_iso (zariski H) (Functor.isoWhiskerLeft ((coefficients H).obj F).presheaf AddCommGrpCat.coyonedaObjIsoForget)
    ((coefficients_isCrystal F).1.1 _)

private theorem valAt_ext (F : Crystal H) {T : Object H} (x y : valAt F T)
    (h : ∀ p : PrimeSpectrum T.D.B, ∃ (Z : Object H) (f : Z ⟶ T),
      IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring) ∧ resAt F f x = resAt F f y) :
    x = y := by
  let s : Sieve T := {
    arrows := fun {_} f ↦ resAt F f x = resAt F f y
    downward_closed := fun {U V} {f} hf g ↦
      (resAt_comp F g f x).symm.trans ((congrArg (resAt F g) hf).trans (resAt_comp F g f y)) }
  have hs : s ∈ zariski H T := by
    apply (GrothendieckTopology.mem_sInf _ _).2
    intro J hJ
    apply hJ
    intro p
    obtain ⟨U, f, hf, hp, he⟩ := h p
    exact ⟨U, f, he, hf, hp⟩
  exact (valAt_sheaf F s hs).isSeparatedFor.ext (fun _ _ hf ↦ hf)

private def ChartMaps (E : Embedding H) (F G : Crystal H) :=
  { app : ∀ c : EmbeddedChart E, c.P.Frame → (fixedCrystal F c.toChart ⟶ fixedCrystal G c.toChart) //
    ∀ {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ)
    (f : a.level r ⟶ b.level r)
    (_hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r) (m),
    fixedApp (app a qa) (a.P.fiber r) (resAt F f m) =
      resAt G f (fixedApp (app b qb) (b.P.fiber r) m) }

namespace ChartMaps
variable {F G : Crystal H}

private theorem nested (k : ChartMaps E F G) {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame)
    (hV : a.V.1 ≤ b.V.1) (hY : a.ambient.opensRange ≤ b.ambient.opensRange)
    {T : Object H} (ha : Under T a.toChart) (hb : Under T b.toChart) (x : valAt F T) :
    (extendFixed (k.1 a qa) ha).choose x = (extendFixed (k.1 b qb) hb).choose x := by
  obtain ⟨r, ⟨p⟩⟩ := chartPointing T a ha
  obtain ⟨f, hf, _⟩ := existsUnique_levelRestriction a b hV hY r r le_rfl
  apply Universal.ext (resAt_bc F (p ≫ f)) (g := RingHom.id T.D.B)
  intro m
  refine Eq.trans ?_ ((extendFixed (k.1 b qb) hb).choose_spec _ (p ≫ f) m).symm
  exact (congrArg _ (resAt_comp F p f m).symm).trans <|
    ((extendFixed (k.1 a qa) ha).choose_spec (a.P.fiber r) p _).trans <|
      (congrArg (resAt G p) (k.2 qa qb r f hf m)).trans (resAt_comp G p f _)

private theorem independent (k : ChartMaps E F G) {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame)
    {T : Object H} (ha : Under T a.toChart) (hb : Under T b.toChart) (x : valAt F T) :
    (extendFixed (k.1 a qa) ha).choose x = (extendFixed (k.1 b qb) hb).choose x := by
  apply valAt_ext
  intro p
  let O := a.ambient.opensRange ⊓ b.ambient.opensRange
  have hO : T.chart.U.1 ≤ E.j ⁻¹ᵁ O := fun _ hx ↦
    ⟨(ha.u.trans (embeddedChart_closed_open a).le) hx,
     (hb.u.trans (embeddedChart_closed_open b).le) hx⟩
  obtain ⟨Z, f, hf, hp, c, ⟨qc⟩, hc, hv, ho⟩ := around E T O hO p
  refine ⟨Z, f, hf, hp, ?_⟩
  rw [← extendFixed_natural _ f ha, ← extendFixed_natural _ f hb]
  exact (k.nested qc qa (hv.le.trans ha.v) (ho.trans inf_le_left) hc (ha.pre f) _).symm.trans
    (k.nested qc qb (hv.le.trans hb.v) (ho.trans inf_le_right) hc (hb.pre f) _)

private theorem glue (k : ChartMaps E F G) (T : Object H) (m : valAt F T) :
    ∃ y : valAt G T, ∀ {U : Object H} (f : U ⟶ T) (a : EmbeddedChart E)
      (q : a.P.Frame) (ha : Under U a.toChart),
      resAt G f y = (extendFixed (k.1 a q) ha).choose (resAt F f m) := by
  let s := localSieve E T
  let P := ((coefficients H).obj G).presheaf ⋙ forget AddCommGrpCat.{u}
  have hs := valAt_sheaf G s (localSieve_cover E T)
  have he {U : Object H} (f : U ⟶ T) (hf : s f) :
      ∃ y : valAt G U, ∀ (a : EmbeddedChart E) (q : a.P.Frame) (ha : Under U a.toChart),
        y = (extendFixed (k.1 a q) ha).choose (resAt F f m) := by
    obtain ⟨a, ⟨q⟩, ha⟩ := hf
    exact ⟨_, fun b q' hb ↦ k.independent q q' ha hb _⟩
  let z : Presieve.FamilyOfElements P s.arrows := fun _ f hf ↦ (he f hf).choose
  have hres {U V : Object H} (f : U ⟶ T) (hf : s f) (g : V ⟶ U) :
      resAt G g (z f hf) = z (g ≫ f) (s.downward_closed hf g) := by
    obtain ⟨a, ⟨q⟩, ha⟩ := hf
    dsimp only [z]
    rw [(he f ⟨a, ⟨q⟩, ha⟩).choose_spec a q ha, (he (g ≫ f) ⟨a, ⟨q⟩, ha.pre g⟩).choose_spec a q (ha.pre g),
      ← extendFixed_natural _ g ha, resAt_comp]
  have hc : z.Compatible := by
    intro U V W f g i j hi hj e
    exact (hres i hi f).trans (by rw [e]; exact (hres j hj g).symm)
  refine ⟨hs.amalgamate z hc, fun f a q ha ↦ ?_⟩
  have hf : s f := ⟨a, ⟨q⟩, ha⟩
  exact (hs.valid_glue hc f hf).trans ((he f hf).choose_spec a q ha)

private theorem extLocal (E : Embedding H) {T : Object H} (x y : valAt G T)
    (h : ∀ {U : Object H} (f : U ⟶ T) (a : EmbeddedChart E), ∀ (_ : a.P.Frame),
      Under U a.toChart → resAt G f x = resAt G f y) : x = y := by
  apply (valAt_sheaf G _ (localSieve_cover E T)).isSeparatedFor.ext
  rintro U f ⟨a, ⟨q⟩, ha⟩
  exact h f a q ha

private def linear (k : ChartMaps E F G) (T : Object H) : valAt F T →ₗ[T.D.B] valAt G T where
  toFun x := (k.glue T x).choose
  map_add' x y := by
    apply extLocal E
    intro U f a q ha
    rw [(k.glue T _).choose_spec f a q ha, map_add, map_add,
      map_add, (k.glue T x).choose_spec f a q ha, (k.glue T y).choose_spec f a q ha]
  map_smul' s x := by
    apply extLocal E
    intro U f a q ha
    rw [(k.glue T _).choose_spec f a q ha, map_smulₛₗ, map_smul,
      map_smulₛₗ, (k.glue T x).choose_spec f a q ha]
    rfl

private theorem natural (k : ChartMaps E F G) {U T : Object H} (f : U ⟶ T) (x : valAt F T) :
    k.linear U (resAt F f x) = resAt G f (k.linear T x) := by
  apply extLocal E
  intro V g a q ha
  change resAt G g (k.glue U _).choose = resAt G g (resAt G f (k.glue T _).choose)
  rw [resAt_comp, (k.glue T x).choose_spec _ a q ha, (k.glue U _).choose_spec g a q ha, resAt_comp]

private def descend (k : ChartMaps E F G) : F ⟶ G :=
  ObjectProperty.homMk (show (coefficients H).obj F ⟶ (coefficients H).obj G from
    { app := fun X ↦ ModuleCat.ofHom (k.linear X.unop)
      naturality := fun f ↦ ModuleCat.hom_ext (LinearMap.ext (k.natural f.unop)) })

private theorem descend_app (k : ChartMaps E F G) (a : EmbeddedChart E) (q : a.P.Frame) (X : Cris a.toChart.base)
    (x : valAt F ⟨a.toChart, X⟩) :
    k.linear ⟨a.toChart, X⟩ x = fixedApp (k.1 a q) X x := by
  let T : Object H := ⟨a.toChart, X⟩
  have h : Under T a.toChart := ⟨le_rfl, le_rfl⟩
  exact (resAt_id G T _).symm.trans (((k.glue T x).choose_spec (𝟙 T) a q h).trans
    (((extendFixed (k.1 a q) h).choose_spec X (𝟙 T) x).trans (resAt_id G T _)))

end ChartMaps

private theorem adjoint_epi_ext {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (A : L ⊣ R) {X : C} {Y Z : D} (ρ : X ⟶ R.obj Y)
    (he : IsIso ((A.homEquiv X Y).symm ρ)) (v w : Y ⟶ Z)
    (h : ρ ≫ R.map v = ρ ≫ R.map w) : v = w := by
  apply (cancel_epi ((A.homEquiv X Y).symm ρ)).mp
  apply (A.homEquiv X Z).injective
  simpa only [A.homEquiv_naturality_right, Equiv.apply_symm_apply] using h

private theorem app_eq_pullback {F G : PresheafOfModules.{u} (rings H)} (α β : F ⟶ G)
    {T U : Object H} (f : T ⟶ U) (hf : CartesianAt F f) (h : α.app (op U) = β.app (op U)) :
    α.app (op T) = β.app (op T) := by
  apply adjoint_epi_ext (ModuleCat.extendRestrictScalarsAdj f.ring) (F.map f.op) hf
  exact (α.naturality f.op).trans ((congrArg (· ≫ G.map f.op) h).trans (β.naturality f.op).symm)

private theorem app_eq_of_eq_on_levels {F G : Crystal H} (E : Embedding H)
    (α β : (coefficients H).obj F ⟶ (coefficients H).obj G)
    (h : ∀ (c : EmbeddedChart E), Nonempty c.P.Frame → ∀ r, α.app (op (c.level r)) = β.app (op (c.level r))) :
    α = β := by
  let FG := PresheafOfModules.toPresheaf (rings H)
  apply FG.map_injective
  apply NatTrans.ext
  funext T
  let S : Sieve T.unop := {
    arrows := fun {W} _ ↦ ∃ (b : EmbeddedChart E), Nonempty b.P.Frame ∧ ∃ r, Nonempty (W ⟶ b.level r)
    downward_closed := fun ⟨b, q, r, ⟨k⟩⟩ j ↦ ⟨b, q, r, ⟨j ≫ k⟩⟩ }
  have hS : S ∈ zariski H T.unop := by
    apply (GrothendieckTopology.mem_sInf _ _).2
    intro J hJ
    apply hJ
    intro x
    obtain ⟨Z, l, hl, hx, c, q, hc, _⟩ := around E T.unop ⊤ (fun _ _ ↦ trivial) x
    exact ⟨Z, l, ⟨c, q, chartPointing Z c hc⟩, hl, hx⟩
  have hG := (coefficients_isCrystal G).1.1
  apply hG.hom_ext ⟨S, hS⟩
  intro I
  obtain ⟨b, q, r, ⟨k⟩⟩ := I.hf
  have ht := app_eq_pullback α β k ((coefficients_isCrystal F).2 k) (h b q r)
  have he : (FG.map α).app (op I.Y) = (FG.map β).app (op I.Y) :=
    congrArg (fun z ↦ (forget₂ _ AddCommGrpCat).map z) ht
  exact ((FG.map α).naturality I.f.op).symm.trans
    ((congrArg (_ ≫ ·) he).trans ((FG.map β).naturality I.f.op))

private theorem evaluation_faithful (E : Embedding H) : (evaluationFunctor E).Faithful where
  map_injective {F G} {g h} he := by
    have hc : (coefficients H).map g = (coefficients H).map h := by
      apply app_eq_of_eq_on_levels E
      rintro c ⟨q⟩ r
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨m, rfl⟩ := (evaluation F c q r).surjective x
      exact (evaluation_map g c q r m).symm.trans
        ((congrArg (fun k : (evaluationFunctor E).obj F ⟶ (evaluationFunctor E).obj G ↦
          evaluation G c q r ((k.app c q).app r m)) he).trans (evaluation_map h c q r m))
    exact ObjectProperty.hom_ext _ hc

/-- An arrow between evaluated systems lifts uniquely to a crystal morphism on each fixed chart. -/
private theorem chartMapPreimage {F G : Crystal H}
    (h : (evaluationFunctor E).obj F ⟶ (evaluationFunctor E).obj G)
    (c : EmbeddedChart E) (q : c.P.Frame) :
    ∃! k : fixedCrystal F c.toChart ⟶ fixedCrystal G c.toChart,
      (localEquivalence c q).functor.map k = h.app c q := by
  let e := (localEquivalence c q).functor
  exact ⟨e.preimage (h.app c q), e.map_preimage _, fun k hk ↦
    e.map_injective (hk.trans (e.map_preimage _).symm)⟩

private def chartMap {F G : Crystal H}
    (h : (evaluationFunctor E).obj F ⟶ (evaluationFunctor E).obj G)
    (c : EmbeddedChart E) (q : c.P.Frame) :=
  (chartMapPreimage h c q).exists.choose

private theorem chartMap_eval {F G : Crystal H}
    (h : (evaluationFunctor E).obj F ⟶ (evaluationFunctor E).obj G)
    (c : EmbeddedChart E) (q : c.P.Frame) (r : ℕ) (m) :
    (chartMap h c q).hom.app (op (op (c.P.fiber r))) (evaluation F c q r m) =
      evaluation G c q r ((h.app c q).app r m) := by
  have k := (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.2.2
    _ _ (chartMap h c q) r m
  exact k.symm.trans (congrArg (fun t : (localFunctor c q).obj F ⟶ (localFunctor c q).obj G ↦
    evaluation G c q r (t.app r m)) (chartMapPreimage h c q).exists.choose_spec)

private theorem chartMap_compatible {F G : Crystal H}
    (h : (evaluationFunctor E).obj F ⟶ (evaluationFunctor E).obj G) {a b : EmbeddedChart E}
    (qa : a.P.Frame) (qb : b.P.Frame) (r : ℕ) (f : a.level r ⟶ b.level r)
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r)
    (m : (fixedCrystal F b.toChart).value (b.P.fiber r)) :
    (chartMap h a qa).hom.app (op (op (a.P.fiber r))) (((coefficients H).obj F).map f.op m) =
      ((coefficients H).obj G).map f.op ((chartMap h b qb).hom.app (op (op (b.P.fiber r))) m) := by
  obtain ⟨m, rfl⟩ := (evaluation F b qb r).surjective m
  exact (congrArg (fun z ↦ (chartMap h a qa).hom.app _ z) (evaluation_res F qa qb r f m).symm).trans
    ((chartMap_eval h a qa r _).trans ((congrArg (evaluation G a qa r) (h.natural qa qb r f hf m)).trans
      ((evaluation_res G qa qb r f _).trans
        (congrArg (fun z ↦ ((coefficients H).obj G).map f.op z) (chartMap_eval h b qb r m).symm))))

private theorem evaluation_full (E : Embedding H) : (evaluationFunctor E).Full where
  map_surjective {F G} h := by
    let k : ChartMaps E F G := ⟨chartMap h,
      fun qa qb r f hf ↦ chartMap_compatible h qa qb r f hf⟩
    refine ⟨k.descend, GlobalMIC.Hom.ext (funext fun c ↦ funext fun q ↦ ?_)⟩
    have e : (fixedFunctor c).map k.descend = chartMap h c q := by
      apply ObjectProperty.hom_ext
      apply PresheafOfModules.hom_ext
      intro X
      exact ModuleCat.hom_ext (LinearMap.ext (k.descend_app c q X.unop.unop))
    exact (congrArg (localEquivalence c q).functor.map e).trans
      (chartMapPreimage h c q).exists.choose_spec

private def chartIso {M N : GlobalMIC E} (i : ∀ c q, M.mic c q ≅ N.mic c q)
    (compatible : ∀ {a b : EmbeddedChart E} (qa : a.P.Frame) (qb : b.P.Frame) r
      (f : a.level r ⟶ b.level r) hf m, ((i a qa).hom.app r) (M.res qa qb r f hf m) =
        N.res qa qb r f hf (((i b qb).hom.app r) m)) : M ≅ N where
  hom := ⟨fun c q ↦ (i c q).hom, compatible⟩
  inv := ⟨fun c q ↦ (i c q).inv, by
    intro a b qa qb r f hf m
    have h (c : EmbeddedChart E) (q : c.P.Frame) (z : (N.mic c q).system.level r) :
        (i c q).hom.app r ((i c q).inv.app r z) = z :=
      congrArg (fun k : N.mic c q ⟶ N.mic c q ↦ k.app r z) (i c q).inv_hom_id
    have k (z : (M.mic a qa).system.level r) :
        (i a qa).inv.app r ((i a qa).hom.app r z) = z :=
      congrArg (fun k : M.mic a qa ⟶ M.mic a qa ↦ k.app r z) (i a qa).hom_inv_id
    exact (congrArg (fun z ↦ (i a qa).inv.app r (N.res qa qb r f hf z)) (h b qb m).symm).trans
      ((congrArg ((i a qa).inv.app r) (compatible qa qb r f hf _).symm).trans (k _))⟩
  hom_inv_id := GlobalMIC.Hom.ext (funext fun c ↦ funext fun q ↦ (i c q).hom_inv_id)
  inv_hom_id := GlobalMIC.Hom.ext (funext fun c ↦ funext fun q ↦ (i c q).inv_hom_id)

section
variable {R B : Type u} [CommRing R] [CommRing B] {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}

private def semiHom (i : R →+* B) (p : V →ₛₗ[i] W) : V ⟶ (ModuleCat.restrictScalars i).obj W :=
  (ModuleCat.homEquiv (M := V) (N := (ModuleCat.restrictScalars i).obj W)).symm
    (show V →ₗ[R] (ModuleCat.restrictScalars i).obj W from
      { toFun := fun x ↦ p x, map_add' := p.map_add, map_smul' := p.map_smulₛₗ })

private theorem iso_of_universal (i : R →+* B) (p : V →ₛₗ[i] W)
    (h : Universal p) : IsIso (((ModuleCat.extendRestrictScalarsAdj i).homEquiv V W).symm (semiHom i p)) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} i
  let e (U : ModuleCat.{u} B) := adj.homEquiv V U
  let b := (e W).symm (semiHom i p)
  have he (U : ModuleCat.{u} B) (f : W ⟶ U) (x : V) : e U (b ≫ f) x = f (p x) := by
    have hb : e U (b ≫ f) = semiHom i p ≫ (ModuleCat.restrictScalars i).map f :=
      (adj.homEquiv_naturality_right b f).trans (congrArg (· ≫ _) ((e W).apply_symm_apply _))
    rw [hb]; rfl
  rw [isIso_iff_coyoneda_map_bijective]
  have h := h (RingHom.id B)
  · intro U
    constructor
    · intro f g hfg
      let t : V →ₛₗ[i] U := { toFun := fun x ↦ f (p x)
                              map_add' := fun x y ↦ by rw [map_add, map_add]
                              map_smul' := fun a x ↦ by rw [map_smulₛₗ, map_smul] }
      refine ModuleCat.hom_ext ((h U t).unique (fun _ ↦ rfl) (fun x ↦ ?_))
      exact (he U g x).symm.trans ((congrArg (fun m ↦ e U m x) hfg.symm).trans (he U f x))
    · intro y
      let t : V →ₛₗ[i] U :=
        { toFun := e U y, map_add' := (e U y).hom.map_add, map_smul' := (e U y).hom.map_smul }
      obtain ⟨f, hf⟩ := (h U t).exists
      exact ⟨ModuleCat.ofHom f, (e U).injective (ModuleCat.hom_ext
        (LinearMap.ext fun x ↦ (he U (ModuleCat.ofHom f) x).trans (hf x)))⟩

private theorem baseModule (f : R →+* B) (V : ModuleCat.{u} R) :
    ∃ (W : ModuleCat.{u} B) (p : V →ₛₗ[f] W), Universal p := by
  let W := (ModuleCat.extendScalars f).obj V
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv V W
  let a := e (𝟙 W)
  let p : V →ₛₗ[f] W := { toFun := a, map_add' := a.hom.map_add, map_smul' := a.hom.map_smul }
  refine ⟨W, p, universal_of_iso a ?_ p fun _ ↦ rfl⟩
  rw [show e.symm a = 𝟙 W from e.symm_apply_apply _]
  infer_instance

private theorem universal_cancel {T : Type u} [CommRing T] {L : ModuleCat.{u} T}
    {f : R →+* B} {g : B →+* T} (i : V →ₛₗ[f] W) (j : W →ₛₗ[g] L)
    (k : V →ₛₗ[g.comp f] L) (hi : Universal i) (hk : Universal k)
    (e : ∀ x, j (i x) = k x) : Universal j := by
  intro C _ v N a
  obtain ⟨b, hb, _⟩ := hk v N (seqMap (f := f) (g := v.comp g) i a)
  refine ⟨b, Universal.ext hi (g := v.comp g) (seqMap j b) a (fun x ↦
    (congrArg b (e x)).trans (hb x)), fun d hd ↦ LinearMap.ext (Universal.ext hk d b ?_)⟩
  intro x
  rw [← e, hd]
  exact ((congrArg b (e x)).trans (hb x)).symm

private theorem universal_equiv {f : R →+* B} {N : ModuleCat.{u} B}
    (i : V →ₛₗ[f] W) (j : V →ₛₗ[f] N) (hi : Universal i) (hj : Universal j) :
    ∃ e : W ≃ₗ[B] N, ∀ x, e (i x) = j x := by
  obtain ⟨a, ha, _⟩ := hi (RingHom.id _) N j
  obtain ⟨b, hb, _⟩ := hj (RingHom.id _) W i
  have hl : Function.LeftInverse b a := Universal.ext hi (g := RingHom.id _)
    (b.comp a) LinearMap.id fun x ↦ (congrArg b (ha x)).trans (hb x)
  have hr : Function.RightInverse b a := Universal.ext hj (g := RingHom.id _)
    (a.comp b) LinearMap.id fun x ↦ (congrArg a (hb x)).trans (ha x)
  exact ⟨LinearEquiv.ofBijective a ⟨hl.injective, hr.surjective⟩, ha⟩

end

private def fixedRes {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (K : Masullo.Crystal b.base) {X Y : Cris b.base} (f : X ⟶ Y) :
    K.value X →ₛₗ[f.hom.toRingHom] K.value Y := K.obj.restrictₛₗ f.op.op

private theorem fixedRes_bc {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (K : Masullo.Crystal b.base) {X Y : Cris b.base} (f : X ⟶ Y) :
    Universal (fixedRes K f) :=
  universal_of_iso (f := f.hom.toRingHom) (M := K.value X) (N := K.value Y)
    (K.obj.map f.op.op) (K.property f) _ (fun _ ↦ rfl)

private structure Relative {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (K : Masullo.Crystal b.base) (T : Object H) where
  obj : ModuleCat.{u} T.D.B
  ι {X : Cris b.base} (f : T ⟶ Object.mk b X) :
    K.value X →ₛₗ[(show X.B →+* T.D.B from f.ring)] obj
  bc {X : Cris b.base} (f : T ⟶ Object.mk b X) : Universal (ι f)
  comp {X Y : Cris b.base} (f : T ⟶ Object.mk b Y) (g : X ⟶ Y) (x) :
    ι (f ≫ b.fixed.map g.op) x = ι f (fixedRes K g x)

private theorem relative_exists {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    (K : Masullo.Crystal b.base) (T : Object H) (hT : Under T b) :
    Nonempty (Relative K T) := by
  obtain ⟨Z, p, hp⟩ := factor_fixed T b hT
  obtain ⟨W, i, hi⟩ := baseModule p.ring (K.value Z)
  have hg {X : Cris b.base} (f : T ⟶ Object.mk b X) :
      ∃ l : K.value X →ₛₗ[(show X.B →+* T.D.B from f.ring)] W, Universal l ∧
        ∀ (g : X ⟶ Z), p ≫ b.fixed.map g.op = f → ∀ x, l x = i (fixedRes K g x) := by
    obtain ⟨g, rfl, hg⟩ := hp X f
    let l := seqMap (fixedRes K g) i
    refine ⟨l, Universal.comp (fixedRes_bc K g) hi l (fun _ ↦ rfl), fun g' e x ↦ ?_⟩
    rw [hg g' e]; rfl
  refine ⟨W, fun f ↦ (hg f).choose, fun f ↦ (hg f).choose_spec.1, ?_⟩
  intro X Y f g x
  obtain ⟨a, ha, _⟩ := hp Y f
  have h : p ≫ b.fixed.map (g ≫ a).op = f ≫ b.fixed.map g.op := Hom.ext
    (congrArg (fun t ↦ RingHom.comp t g.hom.toRingHom) (congrArg Hom.ring ha))
  exact ((hg _).choose_spec.2 _ h x).trans <|
    (congrArg i (K.obj.map_comp_apply g.op.op a.op.op x)).trans ((hg f).choose_spec.2 a ha _).symm

private theorem relativeArrow {b : Chart H} [Algebra.FiniteType b.A b.base.R]
    {K : Masullo.Crystal b.base} {U T : Object H} (P : Relative K T) (Q : Relative K U)
    (h : Under T b) (f : U ⟶ T) :
    ∃ l : P.obj →ₛₗ[f.ring] Q.obj, Universal l ∧
      ∀ {X : Cris b.base} (p : T ⟶ Object.mk b X) x, l (P.ι p x) = Q.ι (f ≫ p) x := by
  obtain ⟨Z, p, hp⟩ := factor_fixed T b h
  obtain ⟨l, hl, _⟩ := P.bc p f.ring Q.obj (Q.ι (f ≫ p))
  refine ⟨l, universal_cancel _ l _ (P.bc p) (Q.bc (f ≫ p)) hl, ?_⟩
  intro X g x
  obtain ⟨i, rfl, _⟩ := hp X g
  exact (congrArg l (P.comp p i x)).trans ((hl _).trans (Q.comp (f ≫ p) i x).symm)

/-- Base change between two fixed-open crystals along all arrows between
their thickenings, natural in each variable. -/
private structure Transition {b a : Chart H} [Algebra.FiniteType b.A b.base.R]
    [Algebra.FiniteType a.A a.base.R] (K : Masullo.Crystal b.base) (L : Masullo.Crystal a.base) where
  send {X : Cris b.base} {Y : Cris a.base} (f : (Object.mk a Y : Object H) ⟶ Object.mk b X) :
    K.value X →ₛₗ[(show X.B →+* Y.B from f.ring)] L.value Y
  bc {X : Cris b.base} {Y : Cris a.base} (f : (Object.mk a Y : Object H) ⟶ Object.mk b X) :
    Universal (send f)
  pre {X X' : Cris b.base} {Y : Cris a.base} (f : (Object.mk a Y : Object H) ⟶ Object.mk b X)
      (g : X' ⟶ X) (m) : send (f ≫ b.fixed.map g.op) m = send f (fixedRes K g m)
  post {X : Cris b.base} {Y Y' : Cris a.base} (f : (Object.mk a Y : Object H) ⟶ Object.mk b X)
      (g : Y ⟶ Y') (m) : send (a.fixed.map g.op ≫ f) m = fixedRes L g (send f m)

private theorem pullCrystal {b a : Chart H} [Algebra.FiniteType b.A b.base.R]
    [Algebra.FiniteType a.A a.base.R] (K : Masullo.Crystal b.base)
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) :
    ∃ L : Masullo.Crystal a.base, Nonempty (Transition K L) := by
  let T (X : Cris a.base) : Object H := ⟨a, X⟩
  have h (X : Cris a.base) : Under (T X) b := ⟨hv, hu⟩
  let P (X : Cris a.base) := (relative_exists K (T X) (h X)).some
  let l {X Y : Cris a.base} (i : X ⟶ Y) := relativeArrow (P X) (P Y) (h X) (a.fixed.map i.op)
  have hi (X : Cris a.base) (m) : (l (𝟙 X)).choose m = m := by
    obtain ⟨Z, p, _⟩ := factor_fixed _ _ (h X)
    exact Universal.ext ((P X).bc p) (g := RingHom.id _) (l (𝟙 X)).choose LinearMap.id
      (fun x ↦ (l _).choose_spec.2 p x) m
  have hc {X Y Z : Cris a.base} (i : X ⟶ Y) (j : Y ⟶ Z) (m) :
      (l (i ≫ j)).choose m = (l j).choose ((l i).choose m) := by
    obtain ⟨W, p, _⟩ := factor_fixed _ _ (h X)
    refine Universal.ext ((P X).bc p) (l (i ≫ j)).choose
      (seqMap (l i).choose (l j).choose) (fun x ↦ ?_) m
    exact ((l (i ≫ j)).choose_spec.2 p x).trans (((congrArg (l j).choose
      ((l i).choose_spec.2 p x)).trans ((l j).choose_spec.2 _ x)).symm)
  let D : PresheafOfModules.{u} (crystallineRings a.base) := {
    obj X := (P X.unop.unop).obj
    map i := semiHom i.unop.unop.hom.toRingHom (l i.unop.unop).choose
    map_id X := ModuleCat.hom_ext (LinearMap.ext (hi X.unop.unop))
    map_comp i j := ModuleCat.hom_ext (LinearMap.ext (hc i.unop.unop j.unop.unop)) }
  let L : Masullo.Crystal a.base := ⟨D, fun {_ _} i ↦ iso_of_universal i.hom.toRingHom (l i).choose
    (l i).choose_spec.1⟩
  exact ⟨L, ⟨{
    send := fun {_ Y} f ↦ (P Y).ι f
    bc := fun {_ Y} f ↦ (P Y).bc f
    pre := fun {_ _ Y} f i x ↦ (P Y).comp f i x
    post := fun f g x ↦ ((l g).choose_spec.2 f x).symm }⟩⟩

section
variable {a b : Chart H} [Algebra.FiniteType a.A a.base.R] [Algebra.FiniteType b.A b.base.R]
  {X : Cris b.base} {Y : Cris a.base}
  {K : Masullo.Crystal b.base} {L : Masullo.Crystal a.base}
private theorem transition_natural (D : Transition K L) (f : (Object.mk a Y : Object H) ⟶ Object.mk b X)
    (τ : X.Omega →ₛₗ[(show X.B →+* Y.B from f.ring)] Y.Omega) (hτ : ∀ b, τ (X.d b) = Y.d (f.ring b))
    (m : K.value X) :
    TensorProduct.map (D.send f) τ (K.connection X m) =
      L.connection Y (D.send f m) := by
  obtain ⟨p, hp, hsec⟩ := X.firstOrder_sections
  obtain ⟨l, hl, _⟩ := hsec .left
  obtain ⟨r, hr, _⟩ := hsec .right
  obtain ⟨p', hp', hsec'⟩ := Y.firstOrder_sections
  obtain ⟨l', hl', _⟩ := hsec' .left
  obtain ⟨r', hr', _⟩ := hsec' .right
  obtain ⟨g, hgl, hgr, hg⟩ := firstOrderMap f τ hτ p p' hp hp' l r l' r' hl hr hl' hr'
  let q : X.bOne →+* X.firstOrder.B := Ideal.Quotient.mk X.dividedSquare
  let q' : Y.bOne →+* Y.firstOrder.B := Ideal.Quotient.mk Y.dividedSquare
  obtain ⟨ι, _, hι, hιc⟩ := (K.existsUnique_connection X).exists.choose_spec l r hl hr
  obtain ⟨ι', hi', hι', hιc'⟩ := (L.existsUnique_connection Y).exists.choose_spec l' r' hl' hr'
  have commute (i : X ⟶ X.firstOrder) (j : Y ⟶ Y.firstOrder)
      (h : g ≫ b.fixed.map i.op = a.fixed.map j.op ≫ f) (n : K.value X) :
      D.send g (fixedRes K i n) = fixedRes L j (D.send f n) :=
    (D.pre g i n).symm.trans
      ((congrArg (fun k : (Object.mk a Y.firstOrder : Object H) ⟶ Object.mk b X ↦ D.send k n) h).trans
        (D.post f j n))
  have hmap (t : K.value X ⊗[X.B] X.Omega) :
      D.send g (ι t) = ι' (TensorProduct.map (D.send f) τ t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, map_add, map_add, map_add, ht, hu]
    | tmul n w =>
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (τ (Submodule.Quotient.mk z))
        have hq (z : X.iOne.carrier) :
            X.exists_principalParts_coordinates.choose (q z) = (0, Submodule.Quotient.mk z) :=
          X.exists_principalParts_coordinates.choose_spec.2.2.1 z
        have hq' : Y.exists_principalParts_coordinates.choose (q' z') =
            (0, Submodule.Quotient.mk z') := Y.exists_principalParts_coordinates.choose_spec.2.2.1 z'
        have hgq : g.ring (q z) = q' z' :=
          Y.exists_principalParts_coordinates.choose.injective (by
            rw [hg, hq, hq']
            exact Prod.ext f.ring.map_zero hz'.symm)
        let α : X.Omega := Submodule.Quotient.mk z
        let β : Y.Omega := Submodule.Quotient.mk z'
        have hβα : β = τ α := hz'
        have hi : ι (n ⊗ₜ[X.B] α) =
            q z • fixedRes K r n := hι n z
        show D.send g (ι (n ⊗ₜ[X.B] α)) =
          ι' (TensorProduct.map (D.send f) τ (n ⊗ₜ[X.B] α))
        rw [hi, map_smulₛₗ, TensorProduct.map_tmul, ← hβα]
        refine Eq.trans ?_ (hι' _ _).symm
        exact congrArg₂ (fun (k : Y.firstOrder.B) (v : L.value Y.firstOrder) ↦ k • v)
          hgq (commute r r' hgr n)
  have hc : ι (K.connection X m) = fixedRes K l m - fixedRes K r m := hιc m
  have hc' : ι' (L.connection Y (D.send f m)) =
      fixedRes L l' (D.send f m) -
        fixedRes L r' (D.send f m) := hιc' _
  apply hi'
  rw [← hmap, hc, hc', map_sub]
  exact congrArg₂ (· - ·) (commute l l' hgl m) (commute r r' hgr m)

end

section
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {P : CrystalPresentation S} {q : P.Frame}
  {M N : CrystalMIC q}

private theorem mic_ext {f g : M ⟶ N} (h : ∀ r x, f.app r x = g.app r x) : f = g := by
  apply CrystalMIC.hom_ext_limit
  refine LinearMap.ext fun x ↦ N.system.separated _ _ fun r ↦ ?_
  rw [← f.commutes, ← g.commutes, h]

private theorem mic_step (f : M ⟶ N) (r : ℕ) (x) :
    f.app r (M.system.step r x) = N.system.step r (f.app (r+1) x) := by
  obtain ⟨m, rfl⟩ := M.system.proj_surjective _ x
  rw [M.system.compat, f.commutes, f.commutes, N.system.compat]

private theorem mic_hom (l : ∀ r, M.system.level r →ₗ[(P.fiber r).B] N.system.level r)
    (s : ∀ r x, l r (M.system.step r x) = N.system.step r (l (r+1) x))
    (c : ∀ r x y, l r (M.system.proj r x) = N.system.proj r y →
      (l r).rTensor (P.fiber r).Omega (M.connection.eval r x) = N.connection.eval r y) :
    ∃ f : M ⟶ N, ∀ r x, f.app r x = l r x := by
  have h (m : M.system.limit) := N.system.lift (fun r ↦ l r (M.system.proj r m))
    (fun r ↦ (s r _).symm.trans (congrArg (l r) (M.system.compat r m)))
  let g : M.system.limit →ₗ[P.CompletedRing] N.system.limit := {
    toFun m := (h m).choose
    map_add' := fun x y ↦ N.system.separated _ _ fun r ↦ by
      rw [(h _).choose_spec, map_add, map_add, map_add, (h _).choose_spec, (h _).choose_spec]
    map_smul' := fun a x ↦ N.system.separated _ _ fun r ↦ by
      rw [(h _).choose_spec, map_smulₛₗ, map_smul, map_smulₛₗ, (h _).choose_spec]; rfl }
  exact ⟨{ hom := g, app := l, commutes := fun r x ↦ ((h x).choose_spec r).symm
           horizontal := fun r x ↦ c r x _ ((h x).choose_spec r).symm }, fun _ _ ↦ rfl⟩

private theorem mic_iso (l : ∀ r, M.system.level r ≃ₗ[(P.fiber r).B] N.system.level r)
    (s : ∀ r x, l r (M.system.step r x) = N.system.step r (l (r+1) x))
    (c : ∀ r x y, l r (M.system.proj r x) = N.system.proj r y →
      (l r).toLinearMap.rTensor (P.fiber r).Omega (M.connection.eval r x) = N.connection.eval r y) :
    ∃ i : M ≅ N, ∀ r x, i.hom.app r x = l r x := by
  obtain ⟨f, hf⟩ := mic_hom (M := M) (N := N) (fun r ↦ (l r).toLinearMap) s c
  have h : ∃ g : N ⟶ M, ∀ r x, g.app r x = (l r).symm x := by
    refine mic_hom (M := N) (N := M) (fun r ↦ (l r).symm.toLinearMap) ?_ ?_
    · intro r x
      apply (l r).injective
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, s]
    · intro r x y h
      have he := c r y x ((l r).symm_apply_eq.mp h).symm
      exact (l r |>.rTensor (P.fiber r).Omega).symm_apply_eq.mpr he.symm
  obtain ⟨g, hg⟩ := h
  have hfg : f ≫ g = 𝟙 M := mic_ext fun r x ↦
    (hg r _).trans ((congrArg (l r).symm (hf r x)).trans ((l r).symm_apply_apply _))
  have hgf : g ≫ f = 𝟙 N := mic_ext fun r x ↦
    (hf r _).trans ((congrArg (l r) (hg r x)).trans ((l r).apply_symm_apply _))
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

private def isoLevel (i : M ≅ N) (r : ℕ) :
    M.system.level r ≃ₗ[(P.fiber r).B] N.system.level r :=
  LinearEquiv.ofLinearMap (i.hom.app r) (i.inv.app r)
    (congrArg (fun f : N ⟶ N ↦ f.app r) i.inv_hom_id)
    (congrArg (fun f : M ⟶ M ↦ f.app r) i.hom_inv_id)

private theorem span_range_d_eq_top (X : Cris S) :
    Submodule.span X.B (Set.range X.d) = ⊤ := by
  let p := Submodule.span X.B (Set.range X.d)
  have hq : p.mkQ = 0 := (X.d_universal (0 : Crystalline.DividedPowerDerivation A X.B
      (algebraMap A X.B) (X.Omega ⧸ p))).unique
    (fun b ↦ Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span ⟨b, rfl⟩))
    (fun _ ↦ rfl)
  rw [eq_top_iff]
  intro ω _
  have : p.mkQ ω = 0 := by rw [hq]; rfl
  exact (Submodule.Quotient.mk_eq_zero p).mp this

private theorem tensor_omega_addMonoidHom_ext {X : Cris S} {V : Type*} [AddCommGroup V]
    [Module X.B V] {G : Type*} [AddCommGroup G]
    {f g : V ⊗[X.B] X.Omega →+ G}
    (h : ∀ (m : V) (b : X.B), f (m ⊗ₜ[X.B] X.d b) = g (m ⊗ₜ[X.B] X.d b)) :
    f = g := by
  ext z
  refine TensorProduct.inductionOn z (fun m ω ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  have hω : ω ∈ Submodule.span X.B (Set.range X.d) := by
    rw [span_range_d_eq_top]; trivial
  induction hω using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact h m b
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul c x _ hx =>
    rw [← TensorProduct.smul_tmul]
    exact hx (c • m)
end

section
variable {c : EmbeddedChart E} {q : c.P.Frame} {M : CrystalMIC q}
  {K : Masullo.Crystal c.toChart.base}

private def evalLevel (K : Masullo.Crystal c.toChart.base) (q : c.P.Frame) (r : ℕ) :
    ((localEquivalence c q).functor.obj K).system.level r ≃ₗ[(c.P.fiber r).B] K.value (c.P.fiber r) :=
  (crystals_equiv_integrable_connections c.P q).choose_spec.choose K r

private def comparison (i : M ≅ (localEquivalence c q).functor.obj K) (r : ℕ) :
    M.system.level r ≃ₗ[(c.P.fiber r).B] K.value (c.P.fiber r) :=
  (isoLevel i r).trans (evalLevel K q r)

private theorem comparison_step (i : M ≅ (localEquivalence c q).functor.obj K) (r : ℕ)
    (g : c.P.fiber (r+1) ⟶ c.P.fiber r) (hg : g.hom.toRingHom = c.P.ringStep r) (x) :
    comparison i r (M.system.step r x) = fixedRes K g (comparison i (r+1) x) :=
  (congrArg (evalLevel K q r) (mic_step i.hom r x)).trans
    ((crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.1 K r g hg _)

private theorem comparison_connection (i : M ≅ (localEquivalence c q).functor.obj K)
    (r : ℕ) (x) :
    (comparison i r).toLinearMap.rTensor (c.P.fiber r).Omega (M.connection.eval r x) =
    K.connection _ (comparison i r (M.system.proj r x)) := by
  let e := evalLevel K q r
  change (e.toLinearMap.comp (i.hom.app r)).rTensor _ _ =
    K.connection _ (e (i.hom.app r _))
  rw [LinearMap.rTensor_comp_apply, i.hom.horizontal, i.hom.commutes]
  exact (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.2.1 K _ _

private theorem realize (v : ∀ r, M.system.level r ≃ₗ[(c.P.fiber r).B] K.value (c.P.fiber r))
    (s : ∀ r (g : c.P.fiber (r+1) ⟶ c.P.fiber r), g.hom.toRingHom = c.P.ringStep r →
      ∀ x, v r (M.system.step r x) = fixedRes K g (v (r+1) x))
    (h : ∀ r x, (v r).toLinearMap.rTensor (c.P.fiber r).Omega (M.connection.eval r x) =
      K.connection _ (v r (M.system.proj r x))) :
    ∃ i : M ≅ (localEquivalence c q).functor.obj K, ∀ r x, comparison i r x = v r x := by
  let N := (localEquivalence c q).functor.obj K
  let e := evalLevel K q
  let l := fun r ↦ (v r).trans (e r).symm
  have hl (r : ℕ) (x) : e r (l r x) = v r x := (e r).apply_symm_apply _
  suffices t : ∃ i : M ≅ N, ∀ r x, i.hom.app r x = l r x by
    obtain ⟨i, hi⟩ := t
    exact ⟨i, fun r x ↦ (congrArg (e r) (hi r x)).trans (hl r x)⟩
  refine mic_iso l ?_ ?_
  · intro r x
    apply (e r).injective
    obtain ⟨g, hg⟩ := c.P.exists_fiberArrow r
    have he (m) : e r (N.system.step r m) = fixedRes K g (e (r+1) m) :=
      (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.1 K r g hg m
    rw [hl, s r g hg, he, hl]
  · intro r x y he
    apply ((e r).rTensor (c.P.fiber r).Omega).injective
    have eq : (e r).toLinearMap.comp (l r).toLinearMap = (v r).toLinearMap := LinearMap.ext (hl r)
    have hN : (e r).toLinearMap.rTensor _ (N.connection.eval r y) =
        K.connection _ (e r (N.system.proj r y)) :=
      (crystals_equiv_integrable_connections c.P q).choose_spec.choose_spec.2.1 K _ _
    change (e r).toLinearMap.rTensor _ _ = (e r).toLinearMap.rTensor _ _
    rw [← LinearMap.rTensor_comp_apply, eq, h, hN, ← he, hl]

end

private theorem closed_to_ambient (a : EmbeddedChart E) (r : ℕ) :
    closedToAmbient (a.level r) ≫ a.toAmbient r = a.U.2.fromSpec ≫ E.j := by
  have h : (a.P.fiber r).augmentation.toRingHom.comp (a.P.parameterMap r) = a.P.π.toRingHom :=
    RingHom.ext (fiber_aug_parameter a.P r)
  exact (spec_comp_to _ _ a.ambient).symm.trans
    ((congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k) ≫ a.ambient) h).trans a.square.w)

private theorem levelParameters (a b : EmbeddedChart E) (hV : a.V.1 ≤ b.V.1)
    (hU : a.U.1 ≤ b.U.1) (r : ℕ) :
    ∃ p : b.P.P →+* (a.P.fiber r).B,
      Spec.map (CommRingCat.ofHom p) ≫ b.ambient = a.toAmbient r ∧
      p.comp (algebraMap b.toChart.A b.P.P) = (algebraMap a.toChart.A (a.P.fiber r).B).comp
        (H.S.scheme.presheaf.map (homOfLE hV).op).hom ∧
      (a.P.fiber r).augmentation.toRingHom.comp p =
        (H.X.presheaf.map (homOfLE hU).op).hom.comp b.P.π.toRingHom := by
  have hY : Set.range (a.toAmbient r) ⊆ Set.range b.ambient := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, rfl⟩ := (closedToAmbient_homeomorph (a.level r)).surjective x
    have hq : a.U.2.fromSpec q ∈ a.U.1 := by
      change _ ∈ (a.U.1 : Set H.X)
      rw [← a.U.2.range_fromSpec]
      exact Set.mem_range_self q
    have e : a.toAmbient r (closedToAmbient (a.level r) q) = E.j (a.U.2.fromSpec q) :=
      congrArg (fun f : Spec Γ(H.X, a.U.1) ⟶ E.Y ↦ f q) (closed_to_ambient a r)
    rw [e]
    exact (hU.trans (embeddedChart_closed_open b).le) hq
  let d := IsOpenImmersion.lift b.ambient (a.toAmbient r) hY
  let p := (Spec.preimage d).hom
  have hd : Spec.map (CommRingCat.ofHom p) ≫ b.ambient = a.toAmbient r := by
    change Spec.map (Spec.preimage d) ≫ b.ambient = a.toAmbient r
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨p, hd, ?_, ?_⟩
  · apply spec_map_ring_injective
    let av : Spec (CommRingCat.of a.toChart.A) ⟶ H.S.scheme := a.V.2.fromSpec
    let bv : Spec (CommRingCat.of b.toChart.A) ⟶ H.S.scheme := b.V.2.fromSpec
    let v : CommRingCat.of b.toChart.A ⟶ CommRingCat.of a.toChart.A :=
      CommRingCat.ofHom (H.S.scheme.presheaf.map (homOfLE hV).op).hom
    let ia := CommRingCat.ofHom (algebraMap a.toChart.A (a.P.fiber r).B)
    let ib := CommRingCat.ofHom (algebraMap b.toChart.A b.P.P)
    have ha : Spec.map ia ≫ av = a.toAmbient r ≫ E.g  := by
      change Spec.map (CommRingCat.ofHom ((a.P.parameterMap r).comp (algebraMap a.toChart.A a.P.P))) ≫ av = _
      rw [spec_comp_to, ← a.overBase, ← Category.assoc]
      rfl
    have hb : Spec.map ib ≫ bv = b.ambient ≫ E.g := b.overBase.symm
    have hv : Spec.map v ≫ bv = av := b.V.2.map_fromSpec a.V.2 (homOfLE hV).op
    change Spec.map (ib ≫ CommRingCat.ofHom p) = Spec.map (v ≫ ia)
    rw [Spec.map_comp, Spec.map_comp]
    have : IsOpenImmersion bv := IsAffineOpen.isOpenImmersion_fromSpec b.V.2
    apply (cancel_mono bv).mp
    rw [Category.assoc, hb, ← Category.assoc, hd, Category.assoc, hv, ha]
  · apply spec_map_ring_injective
    let au : Spec (CommRingCat.of a.toChart.base.R) ⟶ H.X := a.U.2.fromSpec
    let bu : Spec (CommRingCat.of b.toChart.base.R) ⟶ H.X := b.U.2.fromSpec
    let w : CommRingCat.of b.toChart.base.R ⟶ CommRingCat.of a.toChart.base.R :=
      CommRingCat.ofHom (H.X.presheaf.map (homOfLE hU).op).hom
    let πa := CommRingCat.ofHom (a.P.fiber r).augmentation.toRingHom
    let πb := CommRingCat.ofHom b.P.π.toRingHom
    have ha : Spec.map πa ≫ a.toAmbient r = au ≫ E.j := closed_to_ambient a r
    have hb : Spec.map πb ≫ b.ambient = bu ≫ E.j := b.square.w
    have hw : Spec.map w ≫ bu = au := b.U.2.map_fromSpec a.U.2 (homOfLE hU).op
    change Spec.map (CommRingCat.ofHom p ≫ πa) = Spec.map (πb ≫ w)
    rw [Spec.map_comp, Spec.map_comp]
    apply (cancel_mono b.ambient).mp
    rw [Category.assoc, hd, ha, Category.assoc, hb, ← Category.assoc, hw]
private theorem aligned_exists (a b : EmbeddedChart E) (hV : a.V.1 ≤ b.V.1)
    (hU : a.U.1 ≤ b.U.1) (r : ℕ) :
    ∃ f : a.level r ⟶ b.level r, Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r := by
  obtain ⟨t, ht, hbase, haug⟩ := levelParameters a b hV hU r
  let w := (H.X.presheaf.map (homOfLE hU).op).hom
  let A := b.toChart.A
  let B := (a.P.fiber r).B
  let i := algebraMap A b.P.P
  let T : CompatibleTarget A i (RingHom.ker b.P.π.toRingHom) := {
    object := B
    map := t
    carries := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change t x ∈ B.ideal
      rw [← (a.P.fiber r).ker_eq]
      exact RingHom.mem_ker.mpr ((RingHom.congr_fun haug x).trans
        ((congrArg w (RingHom.mem_ker.mp hx)).trans (map_zero w)))
    compat := hbase.symm ▸ compatible_restrict_base (base_ideal_restrict H.S b.V a.V hV)
      (H.S.dividedPowers.naturality (homOfLE hV).op) (a.P.fiber r).compatible }
  obtain ⟨l, ⟨hl, hpd⟩, _⟩ := truncatedCompatibleEnvelope_existsUnique A i
    (RingHom.ker b.P.π.toRingHom) ⟨(r+1).factorial, Nat.factorial_pos _⟩
    ⟨r+1, Nat.zero_lt_succ _⟩ T (fiber_factorial_bound a.P r r le_rfl)
  have hl' : l.comp (b.P.parameterMap r) = t := hl
  have ha : (a.P.fiber r).augmentation.toRingHom.comp l =
      w.comp (b.P.fiber r).augmentation.toRingHom := by
    apply fiber_map_aug b.P r
    · intro y hy
      change l y ∈ RingHom.ker (a.P.fiber r).augmentation.toRingHom
      rw [(a.P.fiber r).ker_eq]
      exact hpd.ideal_comp (Ideal.mem_map_of_mem l hy)
    · intro y hy
      apply RingHom.mem_ker.mpr
      exact (congrArg w (RingHom.mem_ker.mp ((b.P.fiber r).ker_eq.symm ▸ hy))).trans (map_zero _)
    · apply RingHom.ext
      intro y
      change (a.P.fiber r).augmentation (l (b.P.parameterMap r y)) =
        w ((b.P.fiber r).augmentation (b.P.parameterMap r y))
      have he : l (b.P.parameterMap r y) = t y := RingHom.congr_fun hl' y
      rw [he, fiber_aug_parameter b.P]
      exact RingHom.congr_fun haug y
  let f : a.level r ⟶ b.level r :=
    ⟨hV, hU, l, hpd, fun x ↦ (RingHom.congr_fun hl' (i x)).trans
      (RingHom.congr_fun hbase x), RingHom.congr_fun ha⟩
  exact ⟨f, (spec_comp_to l (b.P.parameterMap r) b.ambient).symm.trans
    ((congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k) ≫ b.ambient) hl').trans ht)⟩

section
variable {R B : Type u} [CommRing R] [CommRing B] {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}

private theorem universal_equiv_map {V' : ModuleCat.{u} R} (e : V ≃ₗ[R] V') :
    Universal e.toLinearMap := by
  intro C _ v N l
  refine ⟨seqMap (f := RingHom.id _) (g := v) e.symm.toLinearMap l, fun x ↦
    congrArg l (e.symm_apply_apply x), fun b hb ↦ LinearMap.ext fun x ↦ ?_⟩
  exact (congrArg b (e.apply_symm_apply x).symm).trans (hb _)

private theorem universal_induction {f : R →+* B} (i : V →ₛₗ[f] W) (hi : Universal i)
    (P : W → Prop) (v : ∀ x, P (i x)) (s : ∀ (a : B) x, P x → P (a • x))
    (h : ∀ x y, P x → P y → P (x+y)) (y : W) : P y := by
  let := f.toAlgebra
  have hbc := iso_of_universal f i hi
  let adj := (ModuleCat.extendRestrictScalarsAdj f).homEquiv V W
  let e : B ⊗[R] V ≃ₗ[B] W := (asIso (adj.symm (semiHom f i))).toLinearEquiv
  have he (m : V) : e (1 ⊗ₜ[R] m) = i m := congrArg
    (fun k : V ⟶ (ModuleCat.restrictScalars f).obj W ↦ k m) (adj.apply_symm_apply (semiHom f i))
  obtain ⟨t, rfl⟩ := e.surjective y
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact h _ _ hx hy
  | tmul a m =>
    rw [show a ⊗ₜ[R] m = a • (1 ⊗ₜ[R] m) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, he]
    exact s _ _ (v _)

end

section
variable {a b : EmbeddedChart E} {qa : a.P.Frame} {qb : b.P.Frame}
  {K : Masullo.Crystal b.toChart.base} {L : Masullo.Crystal a.toChart.base}
  {M : GlobalMIC E}

private theorem compareLevel (D : Transition K L)
    (i : M.mic b qb ≅ (localEquivalence b qb).functor.obj K)
    (r : ℕ) (f : a.level r ⟶ b.level r) (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r)
    (qa : a.P.Frame) :
    ∃ e : (M.mic a qa).system.level r ≃ₗ[(a.P.fiber r).B] L.value (a.P.fiber r),
      ∀ x, e (M.res qa qb r f hf x) = D.send f (comparison i r x) := by
  let j := comparison i r
  let l := seqMap j.toLinearMap (D.send f)
  have hu : Universal l := Universal.comp (universal_equiv_map j) (D.bc f) l (fun _ ↦ rfl)
  exact universal_equiv (M.res qa qb r f hf) l (tensorUniversal _ (M.baseChange qa qb r f hf)) hu

private theorem compareStep (D : Transition K L)
    (i : M.mic b qb ≅ (localEquivalence b qb).functor.obj K)
    (v : ∀ r, (M.mic a qa).system.level r ≃ₗ[(a.P.fiber r).B] L.value (a.P.fiber r))
    (c : ∀ r (f : a.level r ⟶ b.level r) hf x,
      v r (M.res qa qb r f hf x) = D.send f (comparison i r x))
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1)
    (r : ℕ) (t : a.P.fiber (r+1) ⟶ a.P.fiber r) (ht : t.hom.toRingHom = a.P.ringStep r) (x) :
    v r ((M.mic a qa).system.step r x) = fixedRes L t (v (r+1) x) := by
  obtain ⟨f, hf⟩ := aligned_exists a b hv hu r
  obtain ⟨g, hg⟩ := aligned_exists a b hv hu (r+1)
  let u := (b.P.exists_fiberArrow r).choose
  have ht' : a.toChart.fixed.map t.op = stepArrow a r :=
    Hom.ext (ht.trans (stepArrow_ring a r).symm)
  have eq : f ≫ b.toChart.fixed.map u.op = a.toChart.fixed.map t.op ≫ g := by
    rw [ht']
    apply level_ext_over_ambient (Nat.le_succ r)
    exact (spec_comp_triangle f.ring (stepArrow b r).ring _ _ _ (stepArrow_ambient b r) hf).trans
      (spec_comp_triangle (stepArrow a r).ring g.ring _ _ _ hg (stepArrow_ambient a r)).symm
  refine universal_induction (M.res qa qb (r+1) g hg) (tensorUniversal _ (M.baseChange _ _ _ _ _))
    (fun y ↦ v r ((M.mic a qa).system.step r y) = fixedRes L t (v (r+1) y)) ?_ ?_ ?_ x
  · intro m
    rw [← M.reduction qa qb r f g hf hg, c r f hf, c _ g hg,
      comparison_step i r u (b.P.exists_fiberArrow r).choose_spec]
    exact (D.pre f u _).symm.trans <| (congrArg
      (fun p : a.level r ⟶ b.level (r+1) ↦ D.send p (comparison i (r+1) m)) eq).trans (D.post g t _)
  · intro s y hy
    rw [map_smulₛₗ, map_smul, hy, map_smul, map_smulₛₗ, RingHom.congr_fun ht s]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz, map_add, map_add]

private theorem compareHorizontal (D : Transition K L)
    (i : M.mic b qb ≅ (localEquivalence b qb).functor.obj K)
    (r : ℕ) (f : a.level r ⟶ b.level r)
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.toAmbient r = a.toAmbient r)
    (v : (M.mic a qa).system.level r ≃ₗ[(a.P.fiber r).B] L.value (a.P.fiber r))
    (c : ∀ x, v (M.res qa qb r f hf x) = D.send f (comparison i r x))
    (x) : v.toLinearMap.rTensor (a.P.fiber r).Omega ((M.mic a qa).connection.eval r x) =
      L.connection _ (v ((M.mic a qa).system.proj r x)) := by
  let X := b.P.fiber r
  let Y := a.P.fiber r
  let u := comparison i r
  obtain ⟨C, hC⟩ := (M.mic a qa).cartesian r
  rw [← hC]
  refine universal_induction (M.res qa qb r f hf) (tensorUniversal _ (M.baseChange _ _ _ _ _))
    (fun y ↦ v.toLinearMap.rTensor Y.Omega (C y) = L.connection Y (v y)) ?_ ?_ ?_ _
  · intro m
    obtain ⟨z, rfl⟩ := (M.mic b qb).system.proj_surjective r m
    obtain ⟨y, hy⟩ := (M.mic a qa).system.proj_surjective r (M.res qa qb r f hf ((M.mic b qb).system.proj r z))
    obtain ⟨t, ht, ht'⟩ := M.horizontal qa qb r f hf
    obtain ⟨τ, hτ⟩ := omegaMap (X := X) (Y := Y) f
    have he := ht' z y hy.symm
    let p := (v.toLinearMap.rTensor Y.Omega).toAddMonoidHom.comp t
    let w := (TensorProduct.map (D.send f) τ).toAddMonoidHom.comp
      (u.toLinearMap.rTensor X.Omega).toAddMonoidHom
    have hp : p = w := by
      apply tensor_omega_addMonoidHom_ext (X := X)
      intro n b'
      change v.toLinearMap.rTensor _ (t _) = TensorProduct.map (D.send f) τ (u.toLinearMap.rTensor X.Omega (n ⊗ₜ[X.B] X.d b'))
      rw [ht, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul, hτ]
      exact congrArg (· ⊗ₜ[Y.B] Y.d (f.ring b')) (c n)
    rw [c, ← hy, hC, ← he]
    exact (DFunLike.congr_fun hp _).trans <|
      (congrArg (TensorProduct.map (D.send f) τ) (comparison_connection i r z)).trans
        (transition_natural D f τ hτ _)
  · intro s y hy
    rw [C.leibniz, map_add, map_smul, hy, LinearMap.rTensor_tmul, map_smul, (L.connection Y).leibniz]
    rfl
  · intro y z hy hz
    rw [map_add, map_add, hy, hz, map_add, map_add]

end

section
variable {a b : EmbeddedChart E} {qa : a.P.Frame} {qb : b.P.Frame}
  {K : Masullo.Crystal b.toChart.base} {L L' : Masullo.Crystal a.toChart.base}
  {M : GlobalMIC E}

/-- Identify the pullback crystal with the prescribed connection on the
smaller chart. Levelwise base change gives the isomorphisms, and the
horizontal restriction law identifies their connections. -/
private theorem pullIso (D : Transition K L)
    (i : M.mic b qb ≅ (localEquivalence b qb).functor.obj K)
    (qa : a.P.Frame) (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) :
    ∃ j : M.mic a qa ≅ (localEquivalence a qa).functor.obj L,
    ∀ r (f : a.level r ⟶ b.level r) hf x,
      comparison j r (M.res qa qb r f hf x) = D.send f (comparison i r x) := by
  choose p hp using aligned_exists a b hv hu
  choose v hv' using fun r ↦ compareLevel D i r (p r) (hp r) qa
  have c (r) (f : a.level r ⟶ b.level r) hf x :
      v r (M.res qa qb r f hf x) = D.send f (comparison i r x) := by
    have e : f = p r := level_ext_over_ambient le_rfl (hf.trans (hp r).symm)
    subst f
    exact hv' _ _
  obtain ⟨j, hj⟩ := realize (M := M.mic a qa) (K := L) v (compareStep D i v c hv hu)
    (fun r ↦ compareHorizontal D i r (p r) (hp r) (v r) (hv' r))
  exact ⟨j, fun r f hf x ↦ (hj _ _).trans (c r f hf x)⟩

private def crystalLevelIso (e : L ≅ L') (Y : Cris a.toChart.base) : L.value Y ≃ₗ[Y.B] L'.value Y :=
  LinearEquiv.ofLinearMap (e.hom.hom.app (op (op Y))).hom (e.inv.hom.app (op (op Y))).hom
    (congrArg (fun f : L' ⟶ L' ↦ (f.hom.app (op (op Y))).hom) e.inv_hom_id)
    (congrArg (fun f : L ⟶ L ↦ (f.hom.app (op (op Y))).hom) e.hom_inv_id)

private def transitionIso (D : Transition K L) (e : L ≅ L') : Transition K L' where
  send {_ Y} f := seqMap (g := RingHom.id _) (D.send f)
    ((crystalLevelIso e Y).toLinearMap)
  bc {_ Y} f := Universal.comp (D.bc f)
    (universal_equiv_map (crystalLevelIso e Y)) _ (fun _ ↦ rfl)
  pre {_ _ Y} f g x := congrArg (e.hom.hom.app (op (op Y))) (D.pre f g x)
  post {_ _ Y} f g x := (congrArg (e.hom.hom.app (op (op Y))) (D.post f g x)).trans
    (ConcreteCategory.congr_hom (e.hom.hom.naturality g.op.op) _)

private theorem fixed_iso {N : CrystalMIC qa}
    (i : N ≅ (localEquivalence a qa).functor.obj L)
    (j : N ≅ (localEquivalence a qa).functor.obj L') :
    ∃ e : L ≅ L', ∀ r x, e.hom.hom.app (op (op (a.P.fiber r))) (comparison i r x) =
      comparison j r x := by
  let Φ := (localEquivalence a qa).functor
  let e := Φ.preimageIso (i.symm ≪≫ j)
  refine ⟨e, fun r x ↦ ?_⟩
  have he : i.hom ≫ Φ.map e.hom = j.hom := by
    change i.hom ≫ Φ.map (Φ.preimage (i.symm ≪≫ j).hom) = _
    rw [Φ.map_preimage, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  exact ((crystals_equiv_integrable_connections a.P qa).choose_spec.choose_spec.2.2
    _ _ e.hom r (i.hom.app r x)).symm.trans
      (congrArg (fun f : N ⟶ Φ.obj L' ↦ evalLevel L' qa r (f.app r x)) he)

private theorem transition_exists
    (i : M.mic b qb ≅ (localEquivalence b qb).functor.obj K)
    (j : M.mic a qa ≅ (localEquivalence a qa).functor.obj L)
    (hv : a.V.1 ≤ b.V.1) (hu : a.U.1 ≤ b.U.1) :
    ∃ D : Transition K L, ∀ r (f : a.level r ⟶ b.level r) hf x,
      D.send f (comparison i r x) = comparison j r (M.res qa qb r f hf x) := by
  obtain ⟨L', ⟨D⟩⟩ := pullCrystal (a := a.toChart) K hv hu
  obtain ⟨j', hj'⟩ := pullIso D i qa hv hu
  obtain ⟨e, he⟩ := fixed_iso j' j
  exact ⟨transitionIso D e, fun r f hf x ↦
    (congrArg (e.hom.hom.app (op (op (a.P.fiber r)))) (hj' r f hf x).symm).trans (he r _)⟩

end

section
variable {a b c : Chart H} [Algebra.FiniteType a.A a.base.R]
  [Algebra.FiniteType b.A b.base.R] [Algebra.FiniteType c.A c.base.R]
  {A : Masullo.Crystal a.base} {B : Masullo.Crystal b.base} {C : Masullo.Crystal c.base}
  {X : Cris a.base} {Y : Cris b.base} {Z : Cris c.base}

/-- Given the source and an intermediate thickening, test the composition
identity on just one target. The change-of-chart factorization makes every
other test a consequence by base change. -/
private theorem comp_right (ab : Transition B A) (bc : Transition C B) (ac : Transition C A)
    (f : (Object.mk a X : Object H) ⟶ Object.mk b Y)
    (g : (Object.mk b Y : Object H) ⟶ Object.mk c Z)
    (h : ∀ x, ab.send f (bc.send g x) = ac.send (f ≫ g) x)
    {Z' : Cris c.base} (g' : (Object.mk b Y : Object H) ⟶ Object.mk c Z') (x) :
    ab.send f (bc.send g' x) = ac.send (f ≫ g') x := by
  obtain ⟨W, p, hp⟩ := factor_fixed (Object.mk b Y) c ⟨g.baseLE, g.openLE⟩
  obtain ⟨i, hi, _⟩ := hp Z g
  obtain ⟨j, rfl, _⟩ := hp Z' g'
  have e : ∀ m, ab.send f (bc.send p m) = ac.send (f ≫ p) m := by
    refine Universal.ext (fixedRes_bc C i) (seqMap (bc.send p) (ab.send f)) (ac.send (f ≫ p)) ?_
    intro z
    exact (congrArg (ab.send f) (bc.pre p i z).symm).trans <|
      (ac.pre (f ≫ p) i z).symm ▸ (by subst g; exact h z)
  exact (congrArg (ab.send f) (bc.pre p j x)).trans ((e _).trans (ac.pre (f ≫ p) j x).symm)

private theorem comp_left (ab : Transition B A) (bc : Transition C B) (ac : Transition C A)
    (f : (Object.mk a X : Object H) ⟶ Object.mk b Y)
    (g : (Object.mk b Y : Object H) ⟶ Object.mk c Z)
    (h : ∀ x, ab.send f (bc.send g x) = ac.send (f ≫ g) x)
    {Y' : Cris b.base} {Z' : Cris c.base}
    (f' : (Object.mk a X : Object H) ⟶ Object.mk b Y')
    (g' : (Object.mk b Y' : Object H) ⟶ Object.mk c Z') (x) :
    ab.send f' (bc.send g' x) = ac.send (f' ≫ g') x := by
  obtain ⟨W, p, hp⟩ := factor_fixed (Object.mk a X) b ⟨f.baseLE, f.openLE⟩
  obtain ⟨i, rfl, _⟩ := hp Y f
  obtain ⟨j, rfl, _⟩ := hp Y' f'
  have e (m) : ab.send p (bc.send (b.fixed.map i.op ≫ g) m) = ac.send (p ≫ b.fixed.map i.op ≫ g) m :=
    (congrArg (ab.send p) (bc.post g i m)).trans ((ab.pre p i _).symm.trans (h m))
  exact (ab.pre p j _).trans <| (congrArg (ab.send p) (bc.post g' j x).symm).trans
    (comp_right ab bc ac p _ e (b.fixed.map j.op ≫ g') x)

end

private structure Framed (E : Embedding H) where
  c : EmbeddedChart E
  q : c.P.Frame

private def model (M : GlobalMIC E) (a : Framed E) : Masullo.Crystal a.c.toChart.base :=
  (localEquivalence a.c a.q).inverse.obj (M.mic a.c a.q)

private def modelIso (M : GlobalMIC E) (a : Framed E) :
    M.mic a.c a.q ≅ (localEquivalence a.c a.q).functor.obj (model M a) :=
  ((localEquivalence a.c a.q).counitIso.app _).symm

private def changeChart (M : GlobalMIC E) (a b : Framed E)
    (hv : a.c.V.1 ≤ b.c.V.1) (hu : a.c.U.1 ≤ b.c.U.1) :=
  (transition_exists (modelIso M b) (modelIso M a) hv hu).choose

private theorem change_level (M : GlobalMIC E) (a b : Framed E) (r : ℕ)
    (f : a.c.level r ⟶ b.c.level r)
    (hf : Spec.map (CommRingCat.ofHom f.ring) ≫ b.c.toAmbient r = a.c.toAmbient r) (x) :
    (changeChart M a b f.baseLE f.openLE).send f (comparison (modelIso M b) r x) =
      comparison (modelIso M a) r (M.res a.q b.q r f hf x) :=
  (transition_exists (modelIso M b) (modelIso M a) f.baseLE f.openLE).choose_spec r f hf x

private theorem fixedPoint (a : Framed E) (Z : Cris a.c.toChart.base) :
    ∃ r, Nonempty (a.c.P.fiber r ⟶ Z) := by
  obtain ⟨m, n, hb⟩ := Z.bounded
  obtain ⟨f, hf⟩ := Z.exists_lift a.c.P.π a.c.P.surjective
  obtain ⟨g, _⟩ := (Z.lift_from_factorial_envelope a.c.P.π a.c.P.surjective m n hb f hf).exists
  let N := max m n
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero N.ne_zero
  have he : N = (⟨r+1, Nat.zero_lt_succ _⟩ : ℕ+) := Subtype.ext hr
  change Cris.ofPresentation _ a.c.P.π a.c.P.surjective
    ⟨(N : ℕ).factorial, Nat.factorial_pos _⟩ N ⟶ Z at g
  rw [he] at g
  exact ⟨r, ⟨g⟩⟩

/-- Test composition first on a triple of aligned levels. The two
factorization lemmas then extend the result to arbitrary thickenings. -/
private theorem change_comp (M : GlobalMIC E) (a b c : Framed E)
    {X : Cris a.c.toChart.base} {Y : Cris b.c.toChart.base} {Z : Cris c.c.toChart.base}
    (f : (Object.mk a.c.toChart X : Object H) ⟶ Object.mk b.c.toChart Y)
    (g : (Object.mk b.c.toChart Y : Object H) ⟶ Object.mk c.c.toChart Z) (x) :
    (changeChart M a b f.baseLE f.openLE).send f ((changeChart M b c g.baseLE g.openLE).send g x) =
      (changeChart M a c (f ≫ g).baseLE (f ≫ g).openLE).send (f ≫ g) x := by
  let ab := changeChart M a b f.baseLE f.openLE
  let bc := changeChart M b c g.baseLE g.openLE
  let ac := changeChart M a c (f ≫ g).baseLE (f ≫ g).openLE
  obtain ⟨r, ⟨p⟩⟩ := fixedPoint a X
  obtain ⟨u, hu⟩ := aligned_exists a.c b.c f.baseLE f.openLE r
  obtain ⟨v, hv⟩ := aligned_exists b.c c.c g.baseLE g.openLE r
  have huv := spec_comp_triangle u.ring v.ring _ _ _ hv hu
  have eq (m) : ab.send u (bc.send v m) = ac.send (u ≫ v) m := by
    obtain ⟨m, rfl⟩ := (comparison (modelIso M c) r).surjective m
    exact (congrArg (ab.send u) (change_level M b c r v hv m)).trans <|
      (change_level M a b r u hu _).trans <|
        (congrArg (comparison (modelIso M a) r) (M.compose a.q b.q c.q r u v hu hv huv m).symm).trans
          (change_level M a c r (u ≫ v) huv _).symm
  refine comp_left ab bc ac (a.c.toChart.fixed.map p.op ≫ u) v (fun y ↦ ?_) f g x
  exact (ab.post u p _).trans <| (congrArg (fixedRes (model M a) p) (eq y)).trans
    (ac.post (u ≫ v) p _).symm

private structure Point (E : Embedding H) where
  a : Framed E
  X : Cris a.c.toChart.base

private def Point.base (p : Point E) : Object H := ⟨p.a.c.toChart, p.X⟩

private def Point.val (p : Point E) (M : GlobalMIC E) : ModuleCat.{u} p.base.D.B :=
  (model M p.a).value p.X

private def Point.map (M : GlobalMIC E) (a b : Point E) (f : a.base ⟶ b.base) :
    b.val M →ₛₗ[f.ring] a.val M :=
  (changeChart M a.a b.a f.baseLE f.openLE).send f

private theorem Point.bc (M : GlobalMIC E) (a b : Point E) (f : a.base ⟶ b.base) :
    Universal (Point.map M a b f) :=
  (changeChart M a.a b.a f.baseLE f.openLE).bc f

private theorem Point.comp (M : GlobalMIC E) (a b c : Point E)
    (f : a.base ⟶ b.base) (g : b.base ⟶ c.base) (x) :
    Point.map M a b f (Point.map M b c g x) = Point.map M a c (f ≫ g) x :=
  change_comp M a.a b.a c.a f g x

private theorem Point.id (M : GlobalMIC E) (a : Point E) (x) :
    Point.map M a a (𝟙 a.base) x = x :=
  Universal.ext (Point.bc M a a (𝟙 _)) (g := RingHom.id _) (Point.map M a a (𝟙 _))
    LinearMap.id (fun y ↦ Point.comp M a a a (𝟙 _) (𝟙 _) y) x

section
variable {R B : Type u} [CommRing R] [CommRing B] {V : ModuleCat.{u} R} {W : ModuleCat.{u} B}
  {φ : R →+* B}

/-- Clearing denominators and testing equality after principal localization. -/
private structure Clears (i : V →ₛₗ[φ] W) (b : R) : Prop where
  surj (y : W) : ∃ (n : ℕ) (x : V), i x = φ (b ^ n) • y
  eq (x y : V) : i x = i y → ∃ n : ℕ, b ^ n • x = b ^ n • y

private theorem clears_iff {b : R} (h : Away φ b) (i : V →ₛₗ[φ] W) :
    Clears i b ↔ Universal i := by
  let := φ.toAlgebra
  have : IsLocalization.Away b B := h
  let : Module R W := Module.compHom W φ
  have : IsScalarTower R B W := IsScalarTower.of_compHom R B W
  let l : V →ₗ[R] W := { toFun := i, map_add' := i.map_add, map_smul' := i.map_smulₛₗ }
  have hloc : Clears i b ↔ IsLocalizedModule (.powers b) l := by
    constructor
    · intro e
      constructor
      · intro r
        rw [← (Algebra.lsmul R (A := B) R W).commutes]
        exact (IsLocalization.map_units B r).map _
      · intro y
        obtain ⟨n, x, hx⟩ := e.surj y
        exact ⟨⟨x, ⟨b^n, n, rfl⟩⟩, hx.symm⟩
      · intro x y he
        obtain ⟨n, hn⟩ := e.eq x y he
        exact ⟨⟨b^n, n, rfl⟩, hn⟩
    · intro e
      constructor
      · intro y
        obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (.powers b) l y
        exact ⟨n, x, hx.symm⟩
      · intro x y he
        obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers b) (f := l) he
        exact ⟨n, hn⟩
  rw [hloc, isLocalizedModule_iff_isBaseChange (.powers b) B]
  constructor
  · intro hi
    exact tensorUniversal i ⟨hi.equiv, fun x ↦ (hi.equiv_tmul 1 x).trans (one_smul _ _)⟩
  · intro hi
    have := iso_of_universal φ i hi
    let e := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv V W
    exact IsBaseChange.of_equiv (asIso (e.symm (semiHom φ i))).toLinearEquiv fun x ↦
      congrArg (fun k : V ⟶ (ModuleCat.restrictScalars φ).obj W ↦ k x) (e.apply_symm_apply _)

/-- A predicate closed under addition and scalar multiplication can be
tested after multiplication by elements outside each prime. -/
private theorem supported (P : R → Prop) (z : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ a x, P x → P (a*x))
    (h : ∀ p : PrimeSpectrum R, ∃ b : R, b ∉ p.asIdeal ∧ P b) : P 1 := by
  let I : Ideal R := {
    carrier := {x | P x}, add_mem' := fun hx hy ↦ add _ _ hx hy,
    zero_mem' := z, smul_mem' := fun a x hx ↦ mul a x hx }
  by_contra hn
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal I fun e ↦ hn ((Ideal.eq_top_iff_one _).mp e)
  obtain ⟨b, hb, hb'⟩ := h ⟨m, hm.isPrime⟩
  exact hb (hm' hb')

private theorem local_eq {M : Type*} [AddCommGroup M] [Module R M] (x y : M)
    (h : ∀ p : PrimeSpectrum R, ∃ b : R, b ∉ p.asIdeal ∧ b • x = b • y) : x = y := by
  have he := supported (fun b : R ↦ b • x = b • y) (by rw [zero_smul, zero_smul])
    (fun a b ha hb ↦ by rw [add_smul, add_smul, ha, hb])
    (fun a b hb ↦ by rw [mul_smul, mul_smul, hb]) h
  rwa [one_smul, one_smul] at he

private theorem common_power {ι : Type u} [Finite ι]
    (P : ι → ℕ → Prop) (mono : ∀ i n, P i n → P i (n+1)) (h : ∀ i, ∃ n, P i n) :
    ∃ n, ∀ i, P i n := by
  choose m hm using h
  obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
  exact ⟨n, fun i ↦ Nat.le_induction (hm i) (fun n _ ↦ mono i n) _ (hn (Set.mem_range_self i))⟩

end

/-- A cartesian family on a collection of affine objects. We single out
objects stable under the principal restrictions used in the cover. -/
private structure Atlas (H : Situation.{u}) where
  I : Type (u+1)
  t : I → Object H
  good : I → Prop
  V (i : I) : ModuleCat.{u} (t i).D.B
  res (i j : I) (f : t i ⟶ t j) : V j →ₛₗ[f.ring] V i
  bc (i j : I) (f : t i ⟶ t j) : Universal (res i j f)
  id (i : I) (x) : res i i (𝟙 _) x = x
  comp (i j k : I) (f : t i ⟶ t j) (g : t j ⟶ t k) (x) :
    res i j f (res j k g x) = res i k (f ≫ g) x

/-- A principal restriction with pullbacks along arrows from good charts.
The pullbacks again have good sources and localize at the pulled-back element. -/
private structure Piece (D : Atlas H) (T : Object H) where
  i : D.I
  good : D.good i
  f : D.t i ⟶ T
  b : T.D.B
  loc : Away f.ring b
  mono : Mono f
  pull (j : D.I) (_ : D.good j) (g : D.t j ⟶ T) :
    ∃ (k : D.I) (l : D.t k ⟶ D.t j) (d : D.t k ⟶ D.t i),
      D.good k ∧ Away l.ring (g.ring b) ∧ l ≫ g = d ≫ f ∧
      ∀ (r : D.I) (u : D.t r ⟶ D.t j) (v : D.t r ⟶ D.t i), u ≫ g = v ≫ f →
        ∃ h : D.t r ⟶ D.t k, h ≫ l = u ∧ h ≫ d = v

private structure Pieces (D : Atlas H) (T : Object H) where
  J : Type u
  [fin : Finite J]
  atJ : J → Piece D T
  cov (p : PrimeSpectrum T.D.B) : ∃ j, (atJ j).b ∉ p.asIdeal

attribute [local instance] Pieces.fin

section
variable {T U : Object H}

private theorem selectPieces {D : Atlas H} (P : Piece D T → Prop)
    (h : ∀ p : PrimeSpectrum T.D.B, ∃ w : Piece D T, w.b ∉ p.asIdeal ∧ P w) :
    ∃ c : Pieces D T, ∀ j, P (c.atJ j) := by
  choose w hw hp using h
  let O (p : PrimeSpectrum T.D.B) : Set (PrimeSpectrum T.D.B) := PrimeSpectrum.basicOpen (w p).b
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O
    (fun p ↦ (PrimeSpectrum.basicOpen (w p).b).isOpen)
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hw p⟩)
  refine ⟨⟨s, fun j ↦ w j.val, fun p ↦ ?_⟩, fun j ↦ hp j.val⟩
  obtain ⟨j, hj, hp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  exact ⟨⟨j, hj⟩, hp⟩

private theorem pieces_ext {D : Atlas H} {i : D.I} (c : Pieces D (D.t i)) (x y : D.V i)
    (h : ∀ j, D.res _ i (c.atJ j).f x = D.res _ i (c.atJ j).f y) : x = y := by
  refine local_eq (R := (D.t i).D.B) x y fun p ↦ ?_
  obtain ⟨j, hj⟩ := c.cov p
  let w := c.atJ j
  obtain ⟨n, hn⟩ := ((clears_iff w.loc _).mpr (D.bc _ i w.f)).eq x y (h j)
  exact ⟨w.b^n, fun he ↦ hj (p.isPrime.mem_of_pow_mem n he), hn⟩

private def Match {D : Atlas H} (c : Pieces D T) (x : ∀ j, D.V (c.atJ j).i) : Prop :=
  ∀ j k i, D.good i → ∀ (f : D.t i ⟶ D.t (c.atJ j).i) (g : D.t i ⟶ D.t (c.atJ k).i),
    f ≫ (c.atJ j).f = g ≫ (c.atJ k).f →
      D.res i _ f (x j) = D.res i _ g (x k)

private theorem match_scalar {D : Atlas H} (c : Pieces D T) (x : ∀ j, D.V (c.atJ j).i) (hx : Match c x)
    (b : T.D.B) : Match c (fun j ↦ (c.atJ j).f.ring b • x j) := by
  intro j k i hi f g e
  rw [map_smulₛₗ, map_smulₛₗ, hx j k i hi f g e]
  exact congrArg (· • _) (RingHom.congr_fun (congrArg Hom.ring e) b)

private theorem glue_power {D : Atlas H} {i : D.I} (c : Pieces D (D.t i))
    (x : ∀ j, D.V (c.atJ j).i) (hx : Match c x) (k : c.J) :
    ∃ (n : ℕ) (y : D.V i), ∀ j, D.res _ i (c.atJ j).f y =
      (c.atJ j).f.ring ((c.atJ k).b ^ n) • x j := by
  let w := c.atJ k
  obtain ⟨n, y, hy⟩ := ((clears_iff w.loc _).mpr (D.bc _ i w.f)).surj (x k)
  let z (j : c.J) := (c.atJ j).f.ring (w.b ^ n) • x j
  have hz : Match c z := match_scalar c x hx _
  let P (j : c.J) (m : ℕ) := (c.atJ j).f.ring w.b ^ m • D.res _ i (c.atJ j).f y =
    (c.atJ j).f.ring w.b ^ m • z j
  have hp (j : c.J) : ∃ m, P j m := by
    let v := c.atJ j
    obtain ⟨l, f, g, hl, hf, e, _⟩ := w.pull v.i v.good v.f
    refine ((clears_iff hf _).mpr (D.bc _ _ f)).eq _ _ ?_
    exact (D.comp _ _ i f v.f y).trans ((congrArg (fun u ↦ D.res l i u y) e).trans
      ((D.comp _ _ i g w.f y).symm.trans ((congrArg (D.res l _ g) hy).trans
        (hz k j l hl g f e.symm))))
  obtain ⟨m, hm⟩ := common_power P (fun j m he ↦ by
    dsimp only [P] at *
    rw [pow_succ', mul_smul, mul_smul, he]) hp
  refine ⟨m+n, w.b ^ m • y, fun j ↦ ?_⟩
  rw [map_smulₛₗ, map_pow, hm, pow_add, map_mul, map_pow, mul_smul]

private theorem pieces_glue {D : Atlas H} {i : D.I} (c : Pieces D (D.t i))
    (x : ∀ j, D.V (c.atJ j).i) (hx : Match c x) :
    ∃ y : D.V i, ∀ j, D.res _ i (c.atJ j).f y = x j := by
  let P (b : (D.t i).D.B) := ∃ y : D.V i, ∀ j, D.res _ i (c.atJ j).f y = (c.atJ j).f.ring b • x j
  suffices h : P 1 by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, fun j ↦ by rw [hy, map_one, one_smul]⟩
  apply supported P
  · exact ⟨0, fun j ↦ by rw [map_zero, map_zero, zero_smul]⟩
  · rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y+z, fun j ↦ by rw [map_add, hy, hz, map_add, add_smul]⟩
  · rintro a b ⟨y, hy⟩
    exact ⟨a • y, fun j ↦ by rw [map_smulₛₗ, hy, map_mul, mul_smul]⟩
  · intro p
    obtain ⟨k, hk⟩ := c.cov p
    obtain ⟨n, y, hy⟩ := glue_power c x hx k
    exact ⟨_, fun he ↦ hk (p.isPrime.mem_of_pow_mem n he), y, hy⟩

end

section
variable {T U : Object H}

private theorem check_universal {D : Atlas H} {R : Type u} [CommRing R] {V : ModuleCat.{u} R}
    {W : ModuleCat.{u} T.D.B} {φ : R →+* T.D.B} (p : V →ₛₗ[φ] W) (c : Pieces D T)
    (a : ∀ j, W →ₛₗ[(c.atJ j).f.ring] D.V (c.atJ j).i)
    (ha : ∀ j, Universal (a j)) (hp : ∀ j, Universal (seqMap p (a j))) :
    Universal p := by
  obtain ⟨W', i, hi⟩ := baseModule φ V
  obtain ⟨l, hl, _⟩ := hi (RingHom.id _) W p
  have h (j) : Clears (seqMap l (a j)) (c.atJ j).b := by
    apply (clears_iff (c.atJ j).loc _).mpr
    exact universal_cancel i _ (seqMap p (a j)) hi (hp j) (fun x ↦ congrArg (a j) (hl x))
  have hinj : Function.Injective l := by
    intro x y he
    apply local_eq (R := T.D.B)
    intro q
    obtain ⟨j, hj⟩ := c.cov q
    obtain ⟨n, hn⟩ := (h j).eq x y (congrArg (a j) he)
    exact ⟨_, fun hq ↦ hj (q.isPrime.mem_of_pow_mem n hq), hn⟩
  have hsurj : Function.Surjective l := by
    intro y
    suffices he : ∃ x, l x = (1 : T.D.B) • y by rwa [one_smul] at he
    apply supported (fun b : T.D.B ↦ ∃ x, l x = b • y)
    · exact ⟨0, by rw [map_zero, zero_smul]⟩
    · rintro a b ⟨x, hx⟩ ⟨z, hz⟩
      exact ⟨x+z, by rw [map_add, hx, hz, add_smul]⟩
    · rintro a b ⟨x, hx⟩
      exact ⟨a • x, by rw [map_smul, hx, mul_smul]⟩
    · intro q
      obtain ⟨j, hj⟩ := c.cov q
      let w := c.atJ j
      obtain ⟨n, x, hx⟩ := (h j).surj (a j y)
      obtain ⟨m, hm⟩ := ((clears_iff w.loc _).mpr (ha j)).eq (l x) (w.b^n • y)
        (hx.trans (map_smulₛₗ _ _ _).symm)
      exact ⟨w.b^(m+n), fun hq ↦ hj (q.isPrime.mem_of_pow_mem _ hq), w.b^m • x,
        by rw [map_smul, hm, pow_add, mul_smul]⟩
  intro C _ v U a'
  exact Universal.comp (L := W) (g := RingHom.id _) hi
    (universal_equiv_map (V' := W) (LinearEquiv.ofBijective l ⟨hinj, hsurj⟩)) p hl v U a'

private def vectors {D : Atlas H} (c : Pieces D T) :
    letI : ∀ j, Module T.D.B (D.V (c.atJ j).i) := fun j ↦ Module.compHom _ (c.atJ j).f.ring
    Submodule T.D.B (∀ j, D.V (c.atJ j).i) :=
  letI : ∀ j, Module T.D.B (D.V (c.atJ j).i) := fun j ↦ Module.compHom _ (c.atJ j).f.ring
  { carrier := {x | Match c x}
    add_mem' := by
      intro x y hx hy j k i hi f g e
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (hx j k i hi f g e)
        (hy j k i hi f g e)).trans (map_add _ _ _).symm)
    zero_mem' := fun _ _ _ _ _ _ _ ↦ (map_zero _).trans (map_zero _).symm
    smul_mem' := fun b x hx ↦ match_scalar c x hx b }

private def sections {D : Atlas H} (c : Pieces D T) : ModuleCat.{u} T.D.B :=
  letI : ∀ j, Module T.D.B (D.V (c.atJ j).i) := fun j ↦ Module.compHom _ (c.atJ j).f.ring
  ModuleCat.of _ ↥(vectors c)

private def coord {D : Atlas H} (c : Pieces D T) (j : c.J) :
    sections c →ₛₗ[(c.atJ j).f.ring] D.V (c.atJ j).i where
  toFun x := x.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sectionMk {D : Atlas H} (c : Pieces D T) (x : ∀ j, D.V (c.atJ j).i) (hx : Match c x) :
    sections c := ⟨x, hx⟩

private theorem coord_match {D : Atlas H} (c : Pieces D T) (x : sections c) :
    Match c (fun j ↦ coord c j x) := x.property

private theorem coord_ext {D : Atlas H} (c : Pieces D T) (x y : sections c)
    (h : ∀ j, coord c j x = coord c j y) : x = y := Subtype.ext (funext h)

private theorem res_scalar {D : Atlas H} (i j : D.I) (f : D.t i ⟶ D.t j) (g : D.t j ⟶ T)
    (b : T.D.B) (x : D.V j) :
    D.res i j f (g.ring b • x) = (f ≫ g).ring b • D.res i j f x :=
  map_smulₛₗ _ _ _

private theorem coord_eq {D : Atlas H} (c : Pieces D T) (k : c.J) (x y : sections c)
    (he : coord c k x = coord c k y) :
    ∃ n : ℕ, (c.atJ k).b^n • x = (c.atJ k).b^n • y := by
  let w := c.atJ k
  let P (j : c.J) (n : ℕ) := (c.atJ j).f.ring w.b ^ n • coord c j x =
    (c.atJ j).f.ring w.b ^ n • coord c j y
  have hp (j) : ∃ n, P j n := by
    let v := c.atJ j
    obtain ⟨r, f, g, hr, hf, e, _⟩ := w.pull v.i v.good v.f
    refine ((clears_iff hf _).mpr (D.bc _ _ f)).eq _ _ ?_
    exact (coord_match c x j k r hr f g e).trans <| (congrArg (D.res r _ g) he).trans
      (coord_match c y j k r hr f g e).symm
  obtain ⟨n, hn⟩ := common_power P (fun j m h ↦ by
    dsimp only [P] at *
    rw [pow_succ', mul_smul, mul_smul, h]) hp
  refine ⟨n, coord_ext c _ _ fun j ↦ ?_⟩
  rw [map_smulₛₗ, map_smulₛₗ, map_pow]
  exact hn j

/-- Extend a section on one piece to every other piece after clearing a
common power of its denominator. The extensions agree over the given piece. -/
private theorem coord_lifts {D : Atlas H} (c : Pieces D T) (k : c.J) (x : D.V (c.atJ k).i) :
    ∃ (n : ℕ) (y : ∀ j, D.V (c.atJ j).i), ∀ j i, D.good i →
      ∀ (f : D.t i ⟶ D.t (c.atJ j).i) (g : D.t i ⟶ D.t (c.atJ k).i),
      f ≫ (c.atJ j).f = g ≫ (c.atJ k).f →
      D.res i _ f (y j) = (f ≫ (c.atJ j).f).ring ((c.atJ k).b^n) • D.res i _ g x := by
  let w := c.atJ k
  let P (j : c.J) (n : ℕ) := ∃ y : D.V (c.atJ j).i, ∀ i, D.good i →
      ∀ (f : D.t i ⟶ D.t (c.atJ j).i) (g : D.t i ⟶ D.t w.i),
      f ≫ (c.atJ j).f = g ≫ w.f →
      D.res i _ f y = (f ≫ (c.atJ j).f).ring (w.b^n) • D.res i _ g x
  have mono (j n) : P j n → P j (n+1) := by
    rintro ⟨y, hy⟩
    refine ⟨(c.atJ j).f.ring w.b • y, fun i hi f g e ↦ ?_⟩
    rw [res_scalar, hy i hi f g e, pow_succ', map_mul, mul_smul]
  have hp (j) : ∃ n, P j n := by
    let v := c.atJ j
    obtain ⟨r, l, d, _, hl, _, lift⟩ := w.pull v.i v.good v.f
    obtain ⟨n, y, hy⟩ := ((clears_iff hl _).mpr (D.bc _ _ l)).surj (D.res _ _ d x)
    refine ⟨n, y, fun i _ f g e ↦ ?_⟩
    obtain ⟨h, rfl, rfl⟩ := lift i f g e
    rw [← D.comp, hy, ← map_pow, res_scalar, D.comp]
    rfl
  obtain ⟨n, hn⟩ := common_power P mono hp
  choose y hy using hn
  exact ⟨n, y, hy⟩

/-- Multiply the extensions by one more common power, chosen on the
finitely many pairwise overlaps, so that they agree everywhere. -/
private theorem coord_adjust {D : Atlas H} (c : Pieces D T) (k : c.J) (x : D.V (c.atJ k).i)
    (n : ℕ) (y : ∀ j, D.V (c.atJ j).i)
    (hy : ∀ j i, D.good i → ∀ (f : D.t i ⟶ D.t (c.atJ j).i) (g : D.t i ⟶ D.t (c.atJ k).i),
      f ≫ (c.atJ j).f = g ≫ (c.atJ k).f →
      D.res i _ f (y j) = (f ≫ (c.atJ j).f).ring ((c.atJ k).b^n) • D.res i _ g x) :
    ∃ m : ℕ, Match c (fun j ↦ (c.atJ j).f.ring ((c.atJ k).b^m) • y j) := by
  let w := c.atJ k
  let z (j : c.J) (m : ℕ) := (c.atJ j).f.ring (w.b^m) • y j
  let P (p : c.J × c.J) (m : ℕ) := ∀ i, D.good i →
    ∀ (f : D.t i ⟶ D.t (c.atJ p.1).i) (g : D.t i ⟶ D.t (c.atJ p.2).i),
    f ≫ (c.atJ p.1).f = g ≫ (c.atJ p.2).f →
      D.res i _ f (z p.1 m) = D.res i _ g (z p.2 m)
  have mono (p m) (h : P p m) : P p (m+1) := by
    intro i hi f g e
    have hz (j) : z j (m+1) = (c.atJ j).f.ring w.b • z j m := by
      dsimp only [z]
      rw [pow_succ', map_mul, mul_smul]
    rw [hz, hz, res_scalar, res_scalar _ _ g, e, h i hi f g e]
  have hp (p) : ∃ m, P p m := by
    let u := c.atJ p.1
    let v := c.atJ p.2
    obtain ⟨r, l, d, hr, _, e, lift⟩ := v.pull u.i u.good u.f
    obtain ⟨s, a, b, hs, ha, ea, _⟩ := w.pull r hr (l ≫ u.f)
    have hb : (a ≫ d) ≫ v.f = b ≫ w.f := by rw [Category.assoc, ← e, ea]
    have he : D.res s _ a (D.res r _ l (y p.1)) = D.res s _ a (D.res r _ d (y p.2)) := by
      rw [D.comp, D.comp, hy p.1 s hs _ b (by rw [Category.assoc]; exact ea),
        hy p.2 s hs _ b hb, hb, Category.assoc, ea]
    obtain ⟨m, hm⟩ := ((clears_iff ha _).mpr (D.bc _ _ a)).eq _ _ he
    have he' : D.res r _ l (z p.1 m) = D.res r _ d (z p.2 m) := by
      dsimp only [z]
      rw [res_scalar, res_scalar, ← e, map_pow]
      exact hm
    refine ⟨m, fun i _ f g h ↦ ?_⟩
    obtain ⟨a, rfl, rfl⟩ := lift i f g h
    rw [← D.comp, ← D.comp, he']
  obtain ⟨m, hm⟩ := common_power P mono hp
  exact ⟨m, fun j j' ↦ hm (j, j')⟩

private theorem coord_bc {D : Atlas H} (c : Pieces D T) (k : c.J) : Universal (coord c k) := by
  let w := c.atJ k
  intro C _ v U a'
  refine (clears_iff w.loc (coord c k)).mp ⟨fun x ↦ ?_, coord_eq c k⟩ v U a'
  obtain ⟨n, y, hy⟩ := coord_lifts c k x
  obtain ⟨m, hm⟩ := coord_adjust c k x n y hy
  refine ⟨m+n, sectionMk c _ hm, ?_⟩
  have he := hy k _ w.good (𝟙 _) (𝟙 _) rfl
  rw [D.id, D.id, Category.id_comp] at he
  change w.f.ring (w.b^m) • y k = w.f.ring (w.b^(m+n)) • x
  rw [he, pow_add, map_mul, mul_smul]

private theorem pull_ext {D : Atlas H} (i : D.I) (hi : D.good i) (g : D.t i ⟶ T) (c : Pieces D T)
    (x y : D.V i)
    (h : ∀ j r, D.good r → ∀ (f : D.t r ⟶ D.t i) (a : D.t r ⟶ D.t (c.atJ j).i),
      f ≫ g = a ≫ (c.atJ j).f → D.res r i f x = D.res r i f y) : x = y := by
  apply local_eq (R := (D.t i).D.B)
  intro p
  obtain ⟨j, hj⟩ := c.cov (PrimeSpectrum.comap g.ring p)
  obtain ⟨r, f, a, hr, hf, e, _⟩ := (c.atJ j).pull i hi g
  obtain ⟨n, hn⟩ := ((clears_iff hf _).mpr (D.bc _ _ f)).eq x y (h j r hr f a e)
  exact ⟨_, fun he ↦ hj (p.isPrime.mem_of_pow_mem n he), hn⟩

private structure Cover (D : Atlas H) (T : Object H) extends Pieces D T where
  refineCover (i : D.I) (g : D.t i ⟶ T) :
    ∃ d : Pieces D (D.t i), ∀ k, ∃ (j : J) (f : D.t (d.atJ k).i ⟶ D.t (atJ j).i),
      (d.atJ k).f ≫ g = f ≫ (atJ j).f

/-- Evaluate a matching family on any chart over the covered object by
gluing along a refinement. Uniqueness makes this independent of the refinement. -/
private theorem restrict_section {D : Atlas H} (c : Cover D T) (i : D.I) (g : D.t i ⟶ T)
    (x : sections c.toPieces) :
    ∃! y : D.V i, ∀ j r, D.good r → ∀ (f : D.t r ⟶ D.t i) (a : D.t r ⟶ D.t (c.atJ j).i),
      f ≫ g = a ≫ (c.atJ j).f → D.res r i f y = D.res r _ a (coord c.toPieces j x) := by
  obtain ⟨d, hd⟩ := c.refineCover i g
  choose j a ha using hd
  let z (k : d.J) := D.res _ _ (a k) (coord c.toPieces (j k) x)
  have hz : Match d z := by
    intro k l r hr f h e
    dsimp only [z]
    rw [D.comp, D.comp]
    apply coord_match _ x _ _ r hr
    rw [Category.assoc, Category.assoc, ← ha, ← ha, ← Category.assoc, ← Category.assoc, e]
  obtain ⟨y, hy⟩ := pieces_glue d z hz
  refine ⟨y, ?_, fun y' hy' ↦ pieces_ext d _ _ fun k ↦
    (hy' (j k) _ (d.atJ k).good _ _ (ha k)).trans (hy k).symm⟩
  intro l r hr f b e
  apply pull_ext r hr f d
  intro k s hs u v h
  rw [D.comp, h, ← D.comp, hy, D.comp, D.comp]
  apply coord_match _ x _ _ s hs
  rw [Category.assoc, ← ha, ← Category.assoc, ← h, Category.assoc, e, Category.assoc]

private def restrictTo {D : Atlas H} (c : Cover D T) (i : D.I) (g : D.t i ⟶ T) :
    sections c.toPieces →ₛₗ[g.ring] D.V i where
  toFun x := (restrict_section c i g x).exists.choose
  map_add' x y := (ExistsUnique.unique (restrict_section c i g (x+y)) (by
    intro j r hr f a e
    rw [map_add, (restrict_section c i g x).exists.choose_spec j r hr f a e,
      (restrict_section c i g y).exists.choose_spec j r hr f a e, map_add, map_add])
    (restrict_section c i g (x+y)).exists.choose_spec).symm
  map_smul' b x := (ExistsUnique.unique (restrict_section c i g (b • x)) (by
    intro j r hr f a e
    rw [res_scalar, e, (restrict_section c i g x).exists.choose_spec j r hr f a e,
      map_smulₛₗ, res_scalar]) (restrict_section c i g (b • x)).exists.choose_spec).symm

private theorem restrict_spec {D : Atlas H} (c : Cover D T) (i : D.I) (g : D.t i ⟶ T) (x : sections c.toPieces)
    (j : c.J) (r : D.I) (hr : D.good r) (f : D.t r ⟶ D.t i) (a : D.t r ⟶ D.t (c.atJ j).i)
    (e : f ≫ g = a ≫ (c.atJ j).f) :
    D.res r i f (restrictTo c i g x) = D.res r _ a (coord c.toPieces j x) :=
  (restrict_section c i g x).exists.choose_spec j r hr f a e

private theorem restrict_nat {D : Atlas H} (c : Cover D T) (i j : D.I) (f : D.t i ⟶ D.t j)
    (g : D.t j ⟶ T) (x : sections c.toPieces) :
    D.res i j f (restrictTo c j g x) = restrictTo c i (f ≫ g) x := by
  apply (restrict_section c i (f ≫ g) x).unique _ (restrict_section c i (f ≫ g) x).exists.choose_spec
  intro k r hr l a e
  rw [D.comp]
  exact restrict_spec c _ _ x k r hr _ a (by rwa [Category.assoc])

private theorem restrict_coord {D : Atlas H} (c : Cover D T) (j : c.J) (x : sections c.toPieces) :
    restrictTo c _ (c.atJ j).f x = coord c.toPieces j x := by
  have h := restrict_spec c _ (c.atJ j).f x j _ (c.atJ j).good (𝟙 _) (𝟙 _) rfl
  rwa [D.id, D.id] at h

private theorem restrict_bc {D : Atlas H} (c : Cover D T) (i : D.I) (g : D.t i ⟶ T) :
    Universal (restrictTo c i g) := by
  obtain ⟨d, hd⟩ := c.refineCover i g
  refine check_universal _ d (fun j ↦ D.res _ i (d.atJ j).f) (fun _ ↦ D.bc _ _ _) ?_
  intro k
  obtain ⟨j, f, e⟩ := hd k
  rw [show seqMap (restrictTo c i g) (D.res _ i (d.atJ k).f) =
    restrictTo c _ ((d.atJ k).f ≫ g) from LinearMap.ext (restrict_nat c _ _ _ g)]
  change Universal (restrictTo c _ ((d.atJ k).f ≫ g))
  rw [e]
  exact Universal.comp (coord_bc c.toPieces j) (D.bc _ _ f) _ fun x ↦
    (congrArg (D.res _ _ f) (restrict_coord c j x).symm).trans (restrict_nat c _ _ f _ x)

private def glueMap {D : Atlas H} (c : Cover D T) (d : Cover D U) (f : U ⟶ T) :
    sections c.toPieces →ₛₗ[f.ring] sections d.toPieces where
  toFun x := sectionMk d.toPieces (fun j ↦ restrictTo c _ ((d.atJ j).f ≫ f) x) (by
    intro j k i _ a b e
    rw [restrict_nat, restrict_nat, ← Category.assoc, e, Category.assoc])
  map_add' x y := coord_ext d.toPieces _ _ fun j ↦ (restrictTo c _ ((d.atJ j).f ≫ f)).map_add x y
  map_smul' b x := coord_ext d.toPieces _ _ fun j ↦
    (restrictTo c _ ((d.atJ j).f ≫ f)).map_smulₛₗ b x

private theorem glueMap_coord {D : Atlas H} (c : Cover D T) (d : Cover D U) (f : U ⟶ T)
    (x : sections c.toPieces) (j : d.J) :
    coord d.toPieces j (glueMap c d f x) = restrictTo c _ ((d.atJ j).f ≫ f) x := rfl

private theorem glueMap_bc {D : Atlas H} (c : Cover D T) (d : Cover D U) (f : U ⟶ T) :
    Universal (glueMap c d f) :=
  check_universal _ d.toPieces (coord _) (coord_bc _) (fun j ↦ restrict_bc c _ ((d.atJ j).f ≫ f))

private theorem glueMap_res {D : Atlas H} (c : Cover D T) (d : Cover D U) (f : U ⟶ T)
    (i : D.I) (g : D.t i ⟶ U) (x : sections c.toPieces) :
    restrictTo d i g (glueMap c d f x) = restrictTo c i (g ≫ f) x := by
  obtain ⟨v, hv⟩ := d.refineCover i g
  apply pieces_ext v
  intro k
  obtain ⟨j, l, e⟩ := hv k
  rw [restrict_spec d i g _ j _ (v.atJ k).good _ l e, glueMap_coord,
    restrict_nat, restrict_nat, ← Category.assoc, ← Category.assoc, e]

private def globalModules {D : Atlas H} (c : ∀ T : Object H, Cover D T) : PresheafOfModules.{u} (rings H) where
  obj X := sections (c X.unop).toPieces
  map {X Y} f := semiHom f.unop.ring (glueMap (c X.unop) (c Y.unop) f.unop)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change glueMap (c X.unop) (c X.unop) (𝟙 _) x = x
    apply coord_ext
    intro j
    rw [glueMap_coord, Category.comp_id, restrict_coord]
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change glueMap (c X.unop) (c Z.unop) (g.unop ≫ f.unop) x =
      glueMap (c Y.unop) (c Z.unop) g.unop (glueMap (c X.unop) (c Y.unop) f.unop x)
    apply coord_ext
    intro j
    rw [glueMap_coord, glueMap_coord, glueMap_res, Category.assoc]

private theorem globalModules_cart {D : Atlas H} (c : ∀ T : Object H, Cover D T) (f : U ⟶ T) :
    CartesianAt (globalModules c) f :=
  iso_of_universal f.ring _ (glueMap_bc (c T) (c U) f)

private theorem restrict_iso {D : Atlas H} (c : ∀ T : Object H, Cover D T) (i : D.I) :
    ∃ e : sections (c (D.t i)).toPieces ≃ₗ[(D.t i).D.B] D.V i,
      ∀ x, e x = restrictTo (c (D.t i)) i (𝟙 _) x := by
  let W := sections (c (D.t i)).toPieces
  exact universal_equiv (f := RingHom.id _) (LinearEquiv.refl _ W).toLinearMap _
    (universal_equiv_map (V := W) (V' := W) _) (restrict_bc _ i (𝟙 _))

end

section
variable {T U V W : Object H}

private theorem restriction_mono (f : U ⟶ T) (hf : IsRestriction f) : Mono f := by
  constructor
  intro Z a b e
  have : IsOpenImmersion ((ambientSpec H).map f) := hf.1
  have he := congrArg (ambientSpec H).map e
  rw [Functor.map_comp, Functor.map_comp, cancel_mono] at he
  exact Hom.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective he))

private theorem factor_range (f : U ⟶ T) (hf : IsRestriction f) (g : V ⟶ T)
    (hV : V.chart.V.1 ≤ U.chart.V.1)
    (hr : Set.range (PrimeSpectrum.comap g.ring) ⊆ Set.range (PrimeSpectrum.comap f.ring)) :
    ∃ k : V ⟶ U, k ≫ f = g := by
  refine restriction_factor f hf g hV ?_ hr
  intro x hx
  change x ∈ (V.chart.U.1 : Set H.X) at hx
  rw [← V.chart.U.2.range_fromSpec] at hx
  obtain ⟨q, rfl⟩ := hx
  exact closed_point_in_chart f g q (hr (Set.mem_range_self _))

private theorem range_pull (f : U ⟶ T) (b : T.D.B)
    (hf : Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen b)
    (g : V ⟶ T) (l : W ⟶ V) :
    Set.range (PrimeSpectrum.comap (l ≫ g).ring) ⊆ Set.range (PrimeSpectrum.comap f.ring) ↔
      Set.range (PrimeSpectrum.comap l.ring) ⊆ PrimeSpectrum.basicOpen (g.ring b) := by
  rw [hf]
  constructor
  · rintro h _ ⟨p, rfl⟩
    exact h (Set.mem_range_self p)
  · rintro h _ ⟨p, rfl⟩
    exact h (Set.mem_range_self p)

/-- A principal open in the thickening together with a compatible
principal open on the base has the expected pullbacks in the site. -/
private def basicPiece (D : Atlas H) (i : D.I) (hi : D.good i) (f : D.t i ⟶ T)
    (a : T.chart.A) (b : T.D.B) (hab : algebraMap T.chart.A T.D.B a ∣ b)
    (hv : (D.t i).chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) a)
    (hf : IsRestriction f) (hr : Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen b)
    (hloc : Away f.ring b)
    (stable : ∀ j, D.good j → ∀ (g : D.t j ⟶ T) (Z : Object H),
      Z.chart.V.1 = H.S.scheme.basicOpen
        (H.S.scheme.presheaf.map (homOfLE g.baseLE).op a) →
      Z.chart.U.1 = H.X.basicOpen (U := (D.t j).chart.U.1) ((D.t j).D.augmentation (g.ring b)) →
      ∃ k, D.good k ∧ D.t k = Z) : Piece D T where
  i := i
  good := hi
  f := f
  b := b
  loc := hloc
  mono := restriction_mono f hf
  pull j hj g := by
    let a' : (D.t j).chart.A := H.S.scheme.presheaf.map (homOfLE g.baseLE).op a
    have hab' : algebraMap (D.t j).chart.A (D.t j).D.B a' ∣ g.ring b :=
      g.base_comm a ▸ map_dvd g.ring hab
    obtain ⟨Z, l, hV, hU, hl, hR, hL⟩ := exists_basicRestriction_away (D.t j) a' (g.ring b) hab'
    obtain ⟨k, hk, rfl⟩ := stable j hj g Z hV hU
    have hv' : (D.t k).chart.V.1 = (D.t j).chart.V.1 ⊓ (D.t i).chart.V.1 := by
      rw [hV, hv]
      exact Scheme.basicOpen_res _ _ _
    obtain ⟨d, e⟩ := factor_range f hf (l ≫ g) (hv'.le.trans inf_le_right)
      ((range_pull f b hr g l).mpr hR.le)
    refine ⟨k, l, d, hk, hL, e.symm, ?_⟩
    intro r u v he
    have hu : (D.t r).chart.V.1 ≤ (D.t k).chart.V.1 := (le_inf u.baseLE v.baseLE).trans hv'.ge
    have hrr : Set.range (PrimeSpectrum.comap u.ring) ⊆ Set.range (PrimeSpectrum.comap l.ring) := by
      rw [hR, ← range_pull f b hr g u, he]
      rintro _ ⟨p, rfl⟩
      exact ⟨PrimeSpectrum.comap v.ring p, rfl⟩
    obtain ⟨t, ht⟩ := factor_range l hl u hu hrr
    have : Mono f := restriction_mono f hf
    exact ⟨t, ht, (cancel_mono f).mp (by rw [Category.assoc, e, ← Category.assoc, ht, he])⟩

end

section
variable (P : PresheafOfModules.{u} (rings H))

private def allAtlas (hP : ∀ ⦃T U : Object H⦄ (f : T ⟶ U), CartesianAt P f) : Atlas H where
  I := Object H
  t := id
  good _ := True
  V T := P.obj (op T)
  res _ _ f := P.restrictₛₗ f.op
  bc i j f := universal_of_iso (R := j.D.B) (S := i.D.B) (M := P.obj (op j)) (N := P.obj (op i)) (f := f.ring)
    (P.map f.op) (hP f) _ fun _ ↦ rfl
  id T x := by
    change P.map (𝟙 (op T)) x = _
    rw [P.map_id]
    rfl
  comp _ _ _ f g x := (P.map_comp_apply g.op f.op x).symm

private theorem sieve_pieces (hP : ∀ ⦃T U : Object H⦄ (f : T ⟶ U), CartesianAt P f)
    {T U : Object H} (s : Sieve T)
    (hs : ∀ p : PrimeSpectrum T.D.B, ∃ (T' : Object H) (f : T' ⟶ T),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring)) (g : U ⟶ T) :
    ∃ c : Pieces (allAtlas P hP) U, ∀ j, s ((c.atJ j).f ≫ g) := by
  apply selectPieces (fun w ↦ s (w.f ≫ g))
  intro p
  obtain ⟨V, f, hf, hf', hp⟩ := hs (PrimeSpectrum.comap g.ring p)
  obtain ⟨Z, l, k, hl, hp', hk, a, b, hab, hV, hr, hL⟩ := exists_local_factor_away f hf' g p hp
  let w := basicPiece (allAtlas P hP) Z trivial l a b hab hV hl hr hL
    (fun _ _ _ W _ _ ↦ ⟨W, trivial, rfl⟩)
  refine ⟨w, ?_, hk ▸ s.downward_closed hf k⟩
  change p ∈ Set.range (PrimeSpectrum.comap l.ring) at hp'
  rw [hr] at hp'
  exact hp'

/-- For a cartesian module every generating sieve, even after pullback,
admits descent by passage to a finite principal cover. -/
private theorem cartesian_sections (hP : ∀ ⦃T U : Object H⦄ (f : T ⟶ U), CartesianAt P f) :
    Presieve.IsSheaf (zariski H) (P.presheaf ⋙ forget AddCommGrpCat.{u}) := by
  let Q := P.presheaf ⋙ forget AddCommGrpCat.{u}
  apply Presieve.isSheaf_of_le Q (J₂ := Sheaf.finestTopology {Q})
  · apply sInf_le
    intro X s hs
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    rintro F hF T g
    rw [Set.mem_singleton_iff.mp hF]
    intro t ht
    let D := allAtlas P hP
    obtain ⟨c, hc⟩ := sieve_pieces P hP s hs g
    let x (j : c.J) : D.V (c.atJ j).i := t (c.atJ j).f (hc j)
    have hx : Match c x := fun j k _ _ a b e ↦ ht a b (hc j) (hc k) e
    obtain ⟨y, hy⟩ := pieces_glue (i := (show D.I from T)) c x hx
    refine ⟨y, ?_, fun z hz ↦ pieces_ext (i := (show D.I from T)) c z y
      (fun j ↦ (hz (c.atJ j).f (hc j)).trans (hy j).symm)⟩
    intro U f hf
    apply pull_ext (D := D) U trivial f c (D.res _ T f y) (t f hf)
    intro j r _ l a e
    refine (D.comp r U T l f y).trans ((congrArg (fun u : D.t r ⟶ D.t T ↦ D.res r T u y) e).trans ?_)
    refine (D.comp r _ T a (c.atJ j).f y).symm.trans ((congrArg (D.res r _ a) (hy j)).trans ?_)
    exact ht a l (hc j) hf e.symm
  · exact Sheaf.sheaf_for_finestTopology {Q} (Set.mem_singleton Q)

private theorem additive_sections_sheaf (Q : (Object H)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (hsheaf : Presieve.IsSheaf (zariski H) (Q ⋙ forget AddCommGrpCat.{u})) :
    Presheaf.IsSheaf (zariski H) Q := by
  intro A T s hs t ht
  let R := Q ⋙ forget AddCommGrpCat.{u}
  have h := hsheaf s hs
  let τ {W : Object H} (f : W ⟶ T) (hf : s f) : A ⟶ Q.obj (op W) := t f hf
  let family (x : A) : Presieve.FamilyOfElements R s.arrows := fun _ f hf ↦ τ f hf x
  have hc (x : A) : (family x).Compatible := by
    intro V W Z f g a b ha hb e
    have he : τ a ha ≫ Q.map f.op = τ b hb ≫ Q.map g.op :=
      ht f g ha hb e
    exact ConcreteCategory.congr_hom he x
  let r (x : A) : Q.obj (op T) := h.amalgamate (family x) (hc x)
  have hr (x : A) {W : Object H} (f : W ⟶ T) (hf : s f) :
      Q.map f.op (r x) = τ f hf x := h.valid_glue (hc x) f hf
  have ext (x y : Q.obj (op T)) (hh : ∀ {W : Object H} (f : W ⟶ T), s f →
      Q.map f.op x = Q.map f.op y) : x = y :=
    h.isSeparatedFor.ext (fun _ _ hf ↦ hh _ hf)
  let g : A →+ Q.obj (op T) := {
    toFun := r
    map_zero' := ext _ _ fun f hf ↦ by rw [hr _ f hf, map_zero, map_zero]
    map_add' := fun x y ↦ ext _ _ fun f hf ↦ by
      rw [hr _ f hf, map_add, map_add, hr _ f hf, hr _ f hf] }
  refine ⟨AddCommGrpCat.ofHom g, ?_, ?_⟩
  · intro W f hf
    exact ConcreteCategory.hom_ext _ _ fun x ↦ hr x f hf
  · intro e he
    apply ConcreteCategory.hom_ext
    intro x
    apply ext
    intro W f hf
    have h' : e ≫ Q.map f.op = τ f hf := he f hf
    exact (ConcreteCategory.congr_hom h' x).trans (hr x f hf).symm
private theorem cartesian_sheaf (hP : ∀ ⦃T U : Object H⦄ (f : T ⟶ U), CartesianAt P f) :
    Presheaf.IsSheaf (zariski H) P.presheaf := by
  exact additive_sections_sheaf _ (cartesian_sections P hP)

end

/-- The charts used for descent are cut out in standard smooth affine opens. -/
private def standardChart (E : Embedding H) (V : H.S.scheme.Opens) (U : H.X.Opens) : Prop :=
  ∃ (W : E.Y.Opens) (_ : IsAffineOpen W) (h : W ≤ E.g ⁻¹ᵁ V),
    (E.g.appLE V W h).hom.IsStandardSmooth ∧ U = E.j ⁻¹ᵁ W

private theorem standard_cut {V : H.S.scheme.Opens} {U : H.X.Opens}
    (h : standardChart E V U) (a : Γ(H.X, U)) : standardChart E V (H.X.basicOpen a) := by
  obtain ⟨W, hW, hw, hs, rfl⟩ := h
  obtain ⟨b, rfl⟩ := E.j.app_surjective W hW a
  refine ⟨E.Y.basicOpen b, hW.basicOpen b, (E.Y.basicOpen_le b).trans hw, ?_,
    (Scheme.preimage_basicOpen E.j b).symm⟩
  rw [← E.g.appLE_map hw (homOfLE (E.Y.basicOpen_le b)).op]
  have : IsLocalization.Away b Γ(E.Y, E.Y.basicOpen b) := hW.isLocalization_basicOpen b
  exact RingHom.isStandardSmooth_stableUnderCompositionWithLocalizationAway.2 _ b _ hs

private theorem standard_point {T : Object H}
    (h : standardChart E T.chart.V.1 T.chart.U.1) :
    ∃ i : Point E, i.base = T := by
  obtain ⟨W, hW, hw, hs, hU⟩ := h
  obtain ⟨c, hc, ⟨q⟩, hv, _⟩ := framed_of_smooth E _ W T.chart.V.2 hW hw hs
  have e : c.toChart = T.chart := by
    have he : c.V = T.chart.V := Subtype.ext hv
    have he' : c.U = T.chart.U := Subtype.ext (hc.trans hU.symm)
    exact (show ∀ a b : Chart H, a.V = b.V → a.U = b.U → a = b from
      by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl; rfl) _ _ he he'
  obtain ⟨a, X⟩ := T
  change c.toChart = a at e
  subst a
  exact ⟨⟨⟨c, q⟩, X⟩, rfl⟩

private theorem standard_around (E : Embedding H) (T : Object H)
    (p : PrimeSpectrum T.D.B) (b : T.D.B) (hp : b ∉ p.asIdeal) :
    ∃ d : T.D.B, d ∉ p.asIdeal ∧
      (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum T.D.B)) ⊆ PrimeSpectrum.basicOpen b ∧
      standardChart E T.chart.V.1 (H.X.basicOpen (U := T.chart.U.1) (T.D.augmentation d)) := by
  obtain ⟨q, rfl⟩ := (closedToAmbient_homeomorph T).surjective p
  let x := T.chart.U.2.fromSpec q
  let a : Γ(H.X, T.chart.U.1) := T.D.augmentation b
  have hx : x ∈ H.X.basicOpen a := (mem_basicOpen_augmentation T b q).mp hp
  have hx' : E.j x ∈ E.g ⁻¹ᵁ T.chart.V.1 := by
    change (E.j ≫ E.g) x ∈ T.chart.V.1
    rw [E.over]
    exact T.chart.over (H.X.basicOpen_le a hx)
  obtain ⟨O, hO, hxO, hOV⟩ := exists_isAffineOpen_mem_and_subset hx'
  obtain ⟨W, hW, hxW, hWV, hs, _⟩ := smallSmooth E.g T.chart.V.2 hO hOV _ hxO
  obtain ⟨f, g, he, hxf⟩ := exists_basicOpen_le_affine_inter (T.chart.U.2.basicOpen a)
    (hW.preimage E.j) x ⟨hx, hxW⟩
  obtain ⟨c, hc⟩ := T.chart.U.2.basicOpen_basicOpen_is_basicOpen a f
  obtain ⟨d, hd⟩ := T.D.surjective c
  have hdc : H.X.basicOpen (U := T.chart.U.1) (T.D.augmentation d) = H.X.basicOpen f :=
    (congrArg (H.X.basicOpen (U := T.chart.U.1)) hd).trans hc
  refine ⟨d, (mem_basicOpen_augmentation T d q).mpr (hdc.symm ▸ hxf), ?_, ?_⟩
  · intro r hr
    obtain ⟨z, rfl⟩ := (closedToAmbient_homeomorph T).surjective r
    exact (mem_basicOpen_augmentation T b z).mpr ((hdc.le.trans (H.X.basicOpen_le f))
      ((mem_basicOpen_augmentation T d z).mp hr))
  · rw [hdc, he]
    exact standard_cut ⟨W, hW, hWV, hs, rfl⟩ g

/-- These covers keep the full base open. An arrow into the covered
object can therefore be lifted locally without shrinking its base. -/
private def overBase {T : Object H} {D : Atlas H} (w : Piece D T) : Prop :=
  (D.t w.i).chart.V.1 = T.chart.V.1 ∧ IsRestriction w.f ∧
    Set.range (PrimeSpectrum.comap w.f.ring) = PrimeSpectrum.basicOpen w.b

private theorem standard_piece (E : Embedding H) (D : Atlas H)
    (good : ∀ i, D.good i → standardChart E (D.t i).chart.V.1 (D.t i).chart.U.1)
    (enough : ∀ Z : Object H, standardChart E Z.chart.V.1 Z.chart.U.1 →
      ∃ i, D.good i ∧ D.t i = Z)
    (T : Object H) (p : PrimeSpectrum T.D.B) (b : T.D.B) (hp : b ∉ p.asIdeal) :
    ∃ w : Piece D T, w.b ∉ p.asIdeal ∧ overBase w ∧
      (PrimeSpectrum.basicOpen w.b : Set (PrimeSpectrum T.D.B)) ⊆ PrimeSpectrum.basicOpen b := by
  obtain ⟨d, hd, hd', hs⟩ := standard_around E T p b hp
  have hab : algebraMap T.chart.A T.D.B 1 ∣ d := by rw [map_one]; exact one_dvd _
  obtain ⟨Z, l, hV, hU, hl, hR, hL⟩ := exists_basicRestriction_away T 1 d hab
  have he : Z.chart.V.1 = T.chart.V.1 := hV.trans (Scheme.basicOpen_one _)
  obtain ⟨i, hi, rfl⟩ := enough Z (by rw [he, hU]; exact hs)
  have stable (j) (hj : D.good j) (g : D.t j ⟶ T) (W : Object H)
      (hv : W.chart.V.1 = H.S.scheme.basicOpen
        (H.S.scheme.presheaf.map (homOfLE g.baseLE).op 1))
      (hu : W.chart.U.1 = H.X.basicOpen (U := (D.t j).chart.U.1) ((D.t j).D.augmentation (g.ring d))) :
      ∃ k, D.good k ∧ D.t k = W := by
    apply enough
    rw [hv, map_one, Scheme.basicOpen_one, hu]
    exact standard_cut (good j hj) _
  exact ⟨basicPiece D i hi l 1 d hab hV hl hR hL stable, hd, ⟨he, hl, hR⟩, hd'⟩

private theorem standard_cover (E : Embedding H) (D : Atlas H)
    (good : ∀ i, D.good i → standardChart E (D.t i).chart.V.1 (D.t i).chart.U.1)
    (enough : ∀ Z : Object H, standardChart E Z.chart.V.1 Z.chart.U.1 →
      ∃ i, D.good i ∧ D.t i = Z) (T : Object H) : Nonempty (Cover D T) := by
  obtain ⟨c, hc⟩ := selectPieces (T := T) (D := D) overBase (fun p ↦ by
    obtain ⟨w, hw, hw', _⟩ := standard_piece E D good enough T p 1 p.isPrime.one_notMem
    exact ⟨w, hw, hw'⟩)
  refine ⟨⟨c, fun i g ↦ ?_⟩⟩
  apply selectPieces (fun w ↦ ∃ (j : c.J) (f : D.t w.i ⟶ D.t (c.atJ j).i),
    w.f ≫ g = f ≫ (c.atJ j).f)
  intro p
  obtain ⟨j, hj⟩ := c.cov (PrimeSpectrum.comap g.ring p)
  let v := c.atJ j
  obtain ⟨w, hw, hw', hs⟩ := standard_piece E D good enough (D.t i) p (g.ring v.b) hj
  obtain ⟨hv, hf, hr⟩ := hc j
  obtain ⟨l, hl⟩ := factor_range v.f hf (w.f ≫ g) ((w.f ≫ g).baseLE.trans hv.ge)
    ((range_pull _ _ hr g _).mpr (hw'.2.2.le.trans hs))
  exact ⟨w, hw, j, l, hl.symm⟩
/-- Extend a cartesian family to a crystal on the site and recover the
original family by restriction, with its transition maps. -/
private theorem atlas_descent (D : Atlas H) (c : ∀ T, Cover D T) :
    ∃ (F : Crystal H) (v : ∀ i, valAt F (D.t i) ≃ₗ[(D.t i).D.B] D.V i),
      ∀ i j (f : D.t i ⟶ D.t j) x, v i (resAt F f x) = D.res i j f (v j x) := by
  have hc : ∀ ⦃T U : Object H⦄ (f : T ⟶ U), CartesianAt (globalModules c) f :=
    fun _ _ f ↦ globalModules_cart c f
  let F : Crystal H := ⟨globalModules c, ⟨⟨cartesian_sheaf _ hc, fun _ _ f _ ↦ hc f⟩, hc⟩⟩
  choose v hv using restrict_iso c
  refine ⟨F, v, fun i j f x ↦ ?_⟩
  change sections (c (D.t j)).toPieces at x
  change v i (glueMap (c (D.t j)) (c (D.t i)) f x) = D.res i j f (v j x)
  rw [hv, hv, glueMap_res, restrict_nat, Category.id_comp, Category.comp_id]

private theorem point_descent (M : GlobalMIC E) :
    ∃ (F : Crystal H) (v : ∀ i : Point E, valAt F i.base ≃ₗ[i.base.D.B] i.val M),
      ∀ (i j : Point E) (f : i.base ⟶ j.base) x,
        v i (resAt F f x) = Point.map M i j f (v j x) := by
  let D : Atlas H := {
    I := Point E
    t := Point.base
    good i := standardChart E i.base.chart.V.1 i.base.chart.U.1
    V i := i.val M
    res := Point.map M
    bc := Point.bc M
    id := Point.id M
    comp := Point.comp M }
  have he (Z : Object H) (h : standardChart E Z.chart.V.1 Z.chart.U.1) :
      ∃ i, D.good i ∧ D.t i = Z := by
    obtain ⟨i, rfl⟩ := standard_point h
    exact ⟨i, h, rfl⟩
  exact atlas_descent D (fun T ↦ Classical.choice (standard_cover E D (fun _ h ↦ h) he T))

private theorem point_fixed (M : GlobalMIC E) (a : Framed E)
    {X Y : Cris a.c.toChart.base} (g : X ⟶ Y) (x : (model M a).value X) :
    Point.map M ⟨a, Y⟩ ⟨a, X⟩ (a.c.toChart.fixed.map g.op) x = fixedRes (model M a) g x := by
  let t := changeChart M a a le_rfl le_rfl
  exact (t.post (𝟙 (Object.mk a.c.toChart X : Object H)) g x).trans
    (congrArg (fixedRes (model M a) g) (Point.id M ⟨a, X⟩ x))

private theorem descend_fixed (M : GlobalMIC E) (F : Crystal H)
    (v : ∀ i : Point E, valAt F i.base ≃ₗ[i.base.D.B] i.val M)
    (hv : ∀ (i j : Point E) (f : i.base ⟶ j.base) x,
      v i (resAt F f x) = Point.map M i j f (v j x)) (a : Framed E) :
    ∃ e : fixedCrystal F a.c.toChart ≅ model M a, ∀ X x,
      e.hom.hom.app (op (op X)) x = v ⟨a, X⟩ x := by
  let i (X : Cris a.c.toChart.base) :
      (fixedCrystal F a.c.toChart).value X ≅ (model M a).value X := (v ⟨a, X⟩).toModuleIso
  let j : (fixedCrystal F a.c.toChart).obj ≅ (model M a).obj :=
    PresheafOfModules.isoMk (fun X ↦ i X.unop.unop) (by
      intro X Y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hv ⟨a, Y.unop.unop⟩ ⟨a, X.unop.unop⟩ (a.c.toChart.fixed.map f.unop) x).trans
        (point_fixed M a f.unop.unop _))
  exact ⟨ObjectProperty.isoMk (Masullo.IsCrystal (S := a.c.toChart.base)) j, fun _ _ ↦ rfl⟩

private theorem descend_mic (M : GlobalMIC E) (F : Crystal H) (a : Framed E)
    (e : fixedCrystal F a.c.toChart ≅ model M a) :
    ∃ i : M.mic a.c a.q ≅ ((evaluationFunctor E).obj F).mic a.c a.q, ∀ r x,
      e.hom.hom.app (op (op (a.c.P.fiber r))) (evaluation F a.c a.q r (i.hom.app r x)) =
        comparison (modelIso M a) r x := by
  let Φ := (localEquivalence a.c a.q).functor
  let i := modelIso M a ≪≫ Φ.mapIso e.symm
  refine ⟨i, fun r x ↦ ?_⟩
  have he : i.hom ≫ Φ.map e.hom = (modelIso M a).hom := by
    dsimp only [i, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, ← Φ.map_comp, e.inv_hom_id, Φ.map_id, Category.comp_id]
  exact ((crystals_equiv_integrable_connections a.c.P a.q).choose_spec.choose_spec.2.2
    _ _ e.hom r (i.hom.app r x)).symm.trans
      (congrArg (fun f : M.mic a.c a.q ⟶ Φ.obj (model M a) ↦
        evalLevel (model M a) a.q r (f.app r x)) he)

private theorem evaluation_essSurj (E : Embedding H) : (evaluationFunctor E).EssSurj where
  mem_essImage M := by
    obtain ⟨F, v, hv⟩ := point_descent M
    choose e he using descend_fixed M F v hv
    choose i hi using fun a ↦ descend_mic M F a (e a)
    have hc (a : Framed E) (r : ℕ) (x) :
        v ⟨a, a.c.P.fiber r⟩ (evaluation F a.c a.q r ((i a).hom.app r x)) =
          comparison (modelIso M a) r x :=
      (he a _ _).symm.trans (hi a r x)
    refine ⟨F, ⟨(chartIso (M := M) (N := (evaluationFunctor E).obj F)
      (fun c q ↦ i ⟨c, q⟩) ?_).symm⟩⟩
    intro a b qa qb r f hf x
    let A : Point E := ⟨⟨a, qa⟩, a.P.fiber r⟩
    let B : Point E := ⟨⟨b, qb⟩, b.P.fiber r⟩
    apply (evaluation F a qa r).injective
    apply (v A).injective
    exact (hc A.a r _).trans <| (change_level M A.a B.a r f hf x).symm.trans <|
      (congrArg (Point.map M A B f) (hc B.a r x).symm).trans <|
      (hv A B f _).symm.trans <| congrArg (v A) (evaluation_res F qa qb r f _).symm

end GlobalEquivalence

/-- Paper: GB Proposition 6.1.6, p. 31. Evaluation at the positive factorial
levels gives the equivalence. The local identifications intertwine the
connections, chart restrictions, level reductions and maps of crystals. -/
theorem globalmic (E : Embedding H) :
    ∃ e : Crystal H ≌ GlobalMIC E,
    ∃ v : ∀ (F : Crystal H) (c : EmbeddedChart E) (q : c.P.Frame) (r : ℕ),
      ((e.functor.obj F).mic c q).system.level r ≃ₗ[(c.P.fiber r).B]
        (fixedCrystal F c.toChart).value (c.P.fiber r),
      (∀ F c q r m, ((v F c q r).toLinearMap.rTensor (c.P.fiber r).Omega)
          (((e.functor.obj F).mic c q).connection.eval r m) =
        (fixedCrystal F c.toChart).connection (c.P.fiber r)
          (v F c q r (((e.functor.obj F).mic c q).system.proj r m))) ∧
      (∀ F (a b : EmbeddedChart E) qa qb r (f : a.level r ⟶ b.level r) h m,
        v F a qa r ((e.functor.obj F).res qa qb r f h m) =
          ((coefficients H).obj F).map (X := op (b.level r)) (Y := op (a.level r)) f.op (v F b qb r m)) ∧
      (∀ F (c : EmbeddedChart E) q r (f : c.level r ⟶ c.level (r+1)), f.ring = c.P.ringStep r → ∀ m,
        v F c q r (((e.functor.obj F).mic c q).system.step r m) =
          ((coefficients H).obj F).map f.op (v F c q (r+1) m)) ∧
      (∀ F G (g : F ⟶ G) c q r m,
        v G c q r (((e.functor.map g).app c q).app r m) =
          ((coefficients H).map g).app (op (c.level r)) (v F c q r m)) := by
  have : (evaluationFunctor E).IsEquivalence :=
    ⟨evaluation_faithful E, evaluation_full E, evaluation_essSurj E⟩
  exact ⟨(evaluationFunctor E).asEquivalence, evaluation, evaluation_connection,
    fun F _ _ qa qb r f _ ↦ evaluation_res F qa qb r f, evaluation_step, fun _ _ g ↦ evaluation_map g⟩


section
/-- Simultaneous refinement on the two schemes. Around a point of the source,
restrict the target into the chosen opens of X and S, and pull that restriction
back to a neighbourhood of the original point. -/
theorem Object.restrict_pair {W T : Object H} (f : W ⟶ T) (p : PrimeSpectrum W.D.B) :
    ∃ x : H.X, x ∈ W.chart.U.1 ∧ ∀ (U : H.X.Opens) (V : H.S.scheme.Opens), x ∈ U → H.f x ∈ V →
      ∃ (Y : Object H) (g : Y ⟶ T), IsRestriction g ∧ Y.chart.U.1 ≤ U ∧ Y.chart.V.1 ≤ V ∧
        PrimeSpectrum.comap f.ring p ∈ Set.range (PrimeSpectrum.comap g.ring) ∧
        ∃ (Z : Object H) (l : Z ⟶ W) (k : Z ⟶ Y), IsRestriction l ∧
          p ∈ Set.range (PrimeSpectrum.comap l.ring) ∧ k ≫ g = l ≫ f := by
  obtain ⟨q, rfl⟩ := (closedToAmbient_homeomorph W).surjective p
  let x := W.chart.U.2.fromSpec q
  have hx : x ∈ W.chart.U.1 := W.chart.U.2.range_fromSpec.le (Set.mem_range_self q)
  refine ⟨x, hx, fun U V hu hv ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := T.chart.V.2.exists_basicOpen_le (⟨H.f x, hv⟩ : V) (T.chart.over (f.openLE hx))
  obtain ⟨b, hb, hxb⟩ := T.chart.U.2.exists_basicOpen_le (⟨x, hu⟩ : U) (f.openLE hx)
  obtain ⟨c, hc⟩ := T.D.surjective b
  let d := algebraMap T.chart.A T.D.B a
  have he : T.D.augmentation d = H.f.appLE T.chart.V.1 T.chart.U.1 T.chart.over a :=
    T.D.augmentation.commutes a
  obtain ⟨Y, g, hyV, hyU, hg, hr⟩ := exists_basicRestriction T a (d * c) (dvd_mul_right _ _)
  have he' : (T.D.augmentation (d * c) : Γ(H.X,T.chart.U.1)) =
      H.f.appLE T.chart.V.1 T.chart.U.1 T.chart.over a * b :=
    (map_mul T.D.augmentation d c).trans (congrArg₂ (· * ·) he hc)
  have hU : Y.chart.U.1 ≤ U := by
    rw [hyU, he', H.X.basicOpen_mul]
    exact inf_le_right.trans hb
  have hp : (ambientSpec H).map f (closedToAmbient W q) ∈ Set.range ((ambientSpec H).map g) := by
    change _ ∈ Set.range (PrimeSpectrum.comap g.ring)
    rw [hr, ← Scheme.Hom.comp_apply, ← closedMap_toAmbient, Scheme.Hom.comp_apply]
    apply (mem_basicOpen_augmentation T _ _).2
    rw [← Scheme.Hom.comp_apply, closedMap_fromSpec, he', H.X.basicOpen_mul,
      Scheme.basicOpen_appLE]
    exact ⟨⟨f.openLE hx, hxa⟩, hxb⟩
  exact ⟨Y, g, hg, hU, hyV.le.trans ha, hp, exists_local_factor g hg f _ hp⟩

/-- Localizing a thickening without changing its base chart gives the principal
open in the ambient spectrum. Its universal property also holds for test
objects whose base chart has shrunk. -/
theorem Object.principal (X : Object H) (a : X.D.B) :
    ∃ (U : Object H) (l : U ⟶ X), IsRestriction l ∧
      Set.range (PrimeSpectrum.comap l.ring) = PrimeSpectrum.basicOpen a ∧
      (letI := l.ring.toAlgebra; IsLocalization.Away a U.D.B) ∧
      ∀ (W : Object H) (g : W ⟶ X), IsUnit (g.ring a) → ∃ k, k ≫ l = g := by
  obtain ⟨U, l, hv, hu, hl, hr, ha⟩ := exists_basicRestriction_away X 1 a (by
    rw [map_one]; exact one_dvd _)
  refine ⟨U, l, hl, hr, ha, ?_⟩
  intro W g h
  have ht : Set.range ((ambientSpec H).map g) ⊆ Set.range ((ambientSpec H).map l) := by
    change Set.range (PrimeSpectrum.comap g.ring) ⊆ Set.range (PrimeSpectrum.comap l.ring)
    rw [hr]
    rintro _ ⟨p, rfl⟩
    have := p.isPrime
    exact p.asIdeal.notMem_of_isUnit h
  apply restriction_factor l hl g _ _ ht
  · rw [hv]
    change W.chart.V.1 ≤ H.S.scheme.basicOpen (U := X.chart.V.1) 1
    rw [Scheme.basicOpen_one]
    exact g.baseLE
  · intro x hx
    have hx' : x ∈ Set.range W.chart.U.2.fromSpec := W.chart.U.2.range_fromSpec.symm ▸ hx
    obtain ⟨q, rfl⟩ := hx'
    exact closed_point_in_chart l g q (ht (Set.mem_range_self _))

/-- A universal principal localization does not shrink the affine base.
Test its universal property on the restriction constructed over the full base. -/
theorem Object.principal_base {X Y : Object H} (l : Y ⟶ X) (a : X.D.B)
    (h : ∀ (W : Object H) (g : W ⟶ X), IsUnit (g.ring a) → ∃ k, k ≫ l = g) :
    Y.chart.V.1 = X.chart.V.1 := by
  obtain ⟨W, g, hv, _, _, _, ha⟩ := exists_basicRestriction_away X 1 a (by
    rw [map_one]; exact one_dvd _)
  let := g.ring.toAlgebra
  have : IsLocalization.Away a W.D.B := ha
  obtain ⟨k, _⟩ := h W g (IsLocalization.Away.algebraMap_isUnit (S := W.D.B) a)
  erw [Scheme.basicOpen_one] at hv
  exact le_antisymm l.baseLE (hv ▸ k.baseLE)

/-- A covering sieve on the global basis contains principal restrictions
around each point. These may have a smaller affine base chart. -/
theorem Object.covering_principal {X : Object H} (s : Sieve X) (hs : s ∈ zariski H X)
    (p : PrimeSpectrum X.D.B) :
    ∃ (Y : Object H) (f : Y ⟶ X) (a : X.D.B), s f ∧ IsRestriction f ∧
      p ∈ Set.range (PrimeSpectrum.comap f.ring) ∧
      Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen a ∧ IsUnit (f.ring a) := by
  let D := ambientSpec H
  let J : GrothendieckTopology (Object H) := {
    sieves T := {s | ∀ p : PrimeSpectrum T.D.B, ∃ (Y : Object H) (f : Y ⟶ T),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (D.map f)}
    top_mem' T := by
      intro p
      refine ⟨T, 𝟙 T, trivial, ⟨?_, Ideal.map_id _⟩, p, rfl⟩
      change IsOpenImmersion (Spec.map (𝟙 _))
      infer_instance
    pullback_stable' := by
      intro T W s g h p
      obtain ⟨Y, f, hsf, hf, hp⟩ := h (D.map g p)
      obtain ⟨Z, l, k, hl, hp', hk⟩ := exists_local_factor f hf g p hp
      exact ⟨Z, l, show s (l ≫ g) from hk ▸ s.downward_closed hsf k, hl, hp'⟩
    transitive' := by
      intro T s h t ht p
      obtain ⟨Y, f, hsf, hf, y, rfl⟩ := h p
      obtain ⟨Z, g, htg, hg, z, hz⟩ := ht hsf y
      refine ⟨Z, g ≫ f, htg, ⟨?_, ?_⟩, z, congrArg (D.map f) hz⟩
      · have : IsOpenImmersion (D.map f) := hf.1
        have : IsOpenImmersion (D.map g) := hg.1
        change IsOpenImmersion (D.map (g ≫ f))
        rw [Functor.map_comp]
        infer_instance
      · exact (Ideal.map_map _ _).symm.trans ((congrArg (Ideal.map g.ring) hf.2).trans hg.2) }
  obtain ⟨Y, f, hsf, hf, hp⟩ :=
    (show s ∈ J X from (sInf_le (show J ∈ _ from fun _ _ h ↦ h) : zariski H ≤ J) X hs) p
  obtain ⟨Z, l, k, hl, hp', hk, _, b, _, _, hr, ha⟩ := exists_local_factor_away f hf (𝟙 X) p hp
  rw [Category.comp_id] at hk
  let := l.ring.toAlgebra
  have : IsLocalization.Away b Z.D.B := ha
  exact ⟨Z, l, b, hk ▸ s.downward_closed hsf k, hl, hp', hr,
    IsLocalization.Away.algebraMap_isUnit (S := Z.D.B) b⟩

section

/-- A principal refinement, with a simultaneous principal change of base. -/
private structure BasicRefinement {T : Object H} (s : Sieve T) where
  U : Object H
  f : U ⟶ T
  mem : s f
  a : T.chart.A
  b : T.D.B
  hab : algebraMap T.chart.A T.D.B a ∣ b
  hv : U.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) a
  openImm : IsRestriction f
  hr : Set.range (PrimeSpectrum.comap f.ring) = PrimeSpectrum.basicOpen b
  loc : Away f.ring b

private theorem BasicRefinement.pull {T W : Object H} {s : Sieve T}
    (d : BasicRefinement s) (g : W ⟶ T) :
    ∃ (Z : Object H) (l : Z ⟶ W) (k : Z ⟶ d.U) (a : W.chart.A),
      l ≫ g = k ≫ d.f ∧ IsRestriction l ∧
      Z.chart.V.1 = H.S.scheme.basicOpen (U := W.chart.V.1) a ∧ Away l.ring (g.ring d.b) := by
  let a' : W.chart.A := H.S.scheme.presheaf.map (homOfLE g.baseLE).op d.a
  have ha' : algebraMap W.chart.A W.D.B a' ∣ g.ring d.b :=
    g.base_comm d.a ▸ map_dvd g.ring d.hab
  obtain ⟨Z, l, hv, _, hl, hr, he⟩ := exists_basicRestriction_away W a' (g.ring d.b) ha'
  have hv' : Z.chart.V.1 = W.chart.V.1 ⊓ d.U.chart.V.1 := by
    rw [hv, d.hv]
    exact Scheme.basicOpen_res _ _ _
  obtain ⟨k, hk⟩ := factor_range d.f d.openImm (l ≫ g) (hv'.le.trans inf_le_right)
    ((range_pull d.f d.b d.hr g l).mpr hr.le)
  exact ⟨Z, l, k, a', hk.symm, hl, hv, he⟩

private theorem basicRefinement_cover {T : Object H} (s : Sieve T) (hs : s ∈ zariski H T) :
    ∃ (J : Type u) (_ : Finite J) (d : J → BasicRefinement s),
      ∀ p : PrimeSpectrum T.D.B, ∃ j, (d j).b ∉ p.asIdeal := by
  have h (p : PrimeSpectrum T.D.B) : ∃ w : BasicRefinement s, w.b ∉ p.asIdeal := by
    obtain ⟨Y, f, _, hf, ho, hp, _⟩ := Object.covering_principal s hs p
    obtain ⟨Z, l, k, hl, hp', hk, a, b, hab, hv, hr, ha⟩ :=
      exists_local_factor_away f ho (𝟙 T) p hp
    rw [Category.comp_id] at hk
    refine ⟨⟨Z, l, hk ▸ s.downward_closed hf k, a, b, hab, hv, hl, hr, ha⟩, ?_⟩
    change p ∈ Set.range (PrimeSpectrum.comap l.ring) at hp'
    rw [hr] at hp'
    exact hp'
  choose w hw using h
  let O (p : PrimeSpectrum T.D.B) : Set (PrimeSpectrum T.D.B) := PrimeSpectrum.basicOpen (w p).b
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O
    (fun p ↦ (PrimeSpectrum.basicOpen (w p).b).isOpen)
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hw p⟩)
  refine ⟨t, inferInstance, fun j ↦ w j.val, fun p ↦ ?_⟩
  obtain ⟨j, hj, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact ⟨⟨j, hj⟩, hp⟩

variable (P : (Object H)ᵒᵖ ⥤ AddCommGrpCat.{u})
  [∀ X : Object H, Module X.D.B (P.obj (op X))]

private def GoodLocalizations : Prop :=
  ∀ {W T : Object H} (f : W ⟶ T) (a : T.chart.A) (b : T.D.B), IsRestriction f →
    W.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) a → Away f.ring b →
    (∀ y, ∃ n : ℕ, ∃ x, P.map f.op x = f.ring (b^n) • y) ∧
    ∀ x y, P.map f.op x = P.map f.op y → ∃ n : ℕ, b^n • x = b^n • y

private theorem principal_separated (h : GoodLocalizations P)
    {T : Object H} {s : Sieve T} {J : Type u} (d : J → BasicRefinement s)
    (cov : ∀ p : PrimeSpectrum T.D.B, ∃ j, (d j).b ∉ p.asIdeal)
    {W : Object H} (g : W ⟶ T) (x y : P.obj (op W))
    (he : ∀ (j : J) {Z : Object H} (l : Z ⟶ W) (k : Z ⟶ (d j).U),
      l ≫ g = k ≫ (d j).f → P.map l.op x = P.map l.op y) : x = y := by
  apply local_eq (R := W.D.B)
  intro p
  obtain ⟨j, hj⟩ := cov (PrimeSpectrum.comap g.ring p)
  obtain ⟨Z, l, k, a, e, hl, hv, ha⟩ := (d j).pull g
  obtain ⟨n, hn⟩ := (h l a _ hl hv ha).2 x y (he j l k e)
  exact ⟨_, fun h' ↦ hj (p.isPrime.mem_of_pow_mem n h'), hn⟩

private theorem principal_glue (h : GoodLocalizations P)
    (hm : ∀ {W T : Object H} (f : W ⟶ T) (a : T.D.B) (x : P.obj (op T)),
      P.map f.op (a • x) = f.ring a • P.map f.op x)
    {T : Object H} {s : Sieve T} {J : Type u} [Finite J] (d : J → BasicRefinement s)
    (cov : ∀ p : PrimeSpectrum T.D.B, ∃ j, (d j).b ∉ p.asIdeal)
    (x : ∀ j, P.obj (op (d j).U))
    (hx : ∀ (j k : J) {Z : Object H} (f : Z ⟶ (d j).U) (g : Z ⟶ (d k).U),
      f ≫ (d j).f = g ≫ (d k).f → P.map f.op (x j) = P.map g.op (x k)) :
    ∃ y, ∀ j, P.map (d j).f.op y = x j := by
  let Q (b : T.D.B) := ∃ y, ∀ j, P.map (d j).f.op y = (d j).f.ring b • x j
  suffices hQ : Q 1 by
    obtain ⟨y, hy⟩ := hQ
    exact ⟨y, fun j ↦ by rw [hy, map_one, one_smul]⟩
  apply supported Q
  · exact ⟨0, fun j ↦ by rw [map_zero, map_zero, zero_smul]⟩
  · rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y+z, fun j ↦ by rw [map_add, hy, hz, map_add, add_smul]⟩
  · rintro a b ⟨y, hy⟩
    exact ⟨a • y, fun j ↦ by rw [hm, hy, map_mul, mul_smul]⟩
  intro p
  obtain ⟨k, hk⟩ := cov p
  let w := d k
  obtain ⟨n, y, hy⟩ := (h w.f w.a w.b w.openImm w.hv w.loc).1 (x k)
  let z (j : J) := (d j).f.ring (w.b ^ n) • x j
  let R (j : J) (m : ℕ) := (d j).f.ring w.b ^ m • P.map (d j).f.op y =
    (d j).f.ring w.b ^ m • z j
  have hp (j : J) : ∃ m, R j m := by
    obtain ⟨Z, l, g, a, e, hl, hv, ha⟩ := w.pull (d j).f
    refine (h l a _ hl hv ha).2 _ _ ?_
    have he : P.map l.op (P.map (d j).f.op y) = P.map g.op (P.map w.f.op y) := by
      simpa only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using
        congrArg (fun f ↦ P.map f.op y) e
    rw [he, hy, hm, hx k j g l e.symm]
    dsimp only [z]
    rw [hm]
    exact congrArg (· • _) (RingHom.congr_fun (congrArg Hom.ring e.symm) _)
  obtain ⟨m, hm'⟩ := common_power R (fun j m he ↦ by
    dsimp only [R] at *
    rw [pow_succ', mul_smul, mul_smul, he]) hp
  refine ⟨w.b ^ (m+n), fun he ↦ hk (p.isPrime.mem_of_pow_mem _ he), w.b ^ m • y, fun j ↦ ?_⟩
  rw [hm, map_pow, hm', pow_add, map_mul, map_pow, mul_smul]

/-- Paper: GB §6.1, p. 31. A semilinear presheaf is a sheaf when simultaneous
principal restrictions of the base and the thickening localize its modules. -/
theorem isSheaf_of_principal
    (hm : ∀ {W T : Object H} (f : W ⟶ T) (a : T.D.B) (x : P.obj (op T)),
      P.map f.op (a • x) = f.ring a • P.map f.op x)
    (hl : ∀ {W T : Object H} (f : W ⟶ T) (a : T.chart.A) (b : T.D.B), IsRestriction f →
      W.chart.V.1 = H.S.scheme.basicOpen (U := T.chart.V.1) a →
      (letI := f.ring.toAlgebra; IsLocalization.Away b W.D.B) →
      (∀ y, ∃ n : ℕ, ∃ x, P.map f.op x = f.ring (b^n) • y) ∧
      ∀ x y, P.map f.op x = P.map f.op y → ∃ n : ℕ, b^n • x = b^n • y) :
    Presheaf.IsSheaf (zariski H) P := by
  apply additive_sections_sheaf
  intro T s hs t ht
  obtain ⟨J, hJ, d, cov⟩ := basicRefinement_cover s hs
  let x (j : J) : P.obj (op (d j).U) := t (d j).f (d j).mem
  obtain ⟨y, hy⟩ := principal_glue P hl hm d cov x
    (fun i j _ f g he ↦ ht f g (d i).mem (d j).mem he)
  refine ⟨y, ?_, ?_⟩
  · intro W g hg
    apply principal_separated P hl d cov g
    intro j Z l k e
    have h : P.map l.op (P.map g.op y) = P.map k.op (P.map (d j).f.op y) := by
      simpa only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using
        congrArg (fun f ↦ P.map f.op y) e
    exact h.trans ((congrArg (P.map k.op) (hy j)).trans (ht k l (d j).mem hg e.symm))
  · intro z hz
    apply principal_separated P hl d cov (𝟙 T)
    intro j Z l k e
    rw [Category.comp_id] at e
    subst l
    rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hy]
    exact congrArg (P.map k.op) (hz (d j).f (d j).mem)

end

/-- Framed charts can be chosen inside any neighbourhood, keeping a
prescribed affine base open. -/
theorem framed_chart_within (E : Embedding H) (V : H.S.scheme.affineOpens)
    (U : H.X.Opens) (x : H.X) (hx : x ∈ U) (hv : H.f x ∈ V.1) :
    ∃ c : EmbeddedChart E, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ c.V.1 = V.1 ∧ Nonempty c.P.Frame := by
  obtain ⟨O, hO, he⟩ := E.j.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  obtain ⟨c, hx', hq, ha, hw⟩ := subchart E V.1 V.2 x hv ⟨O, hO⟩
    (show x ∈ E.j ⁻¹' O from he.symm ▸ hx)
  refine ⟨c, hx', ?_, ha, hq⟩
  rw [embeddedChart_closed_open]
  intro y hy
  change y ∈ (U : Set H.X)
  exact he ▸ (show y ∈ E.j ⁻¹' O from hw hy)

/-- Arrows to all thickenings of a fixed chart are represented by one
thickening of that chart, even if the test object has a smaller closed open. -/
theorem Chart.represent (c : Chart H) (T : Object H) (hv : T.chart.V.1 ≤ c.V.1)
    (hu : T.chart.U.1 ≤ c.U.1) :
    ∃ (Z : Cris c.base) (p : T ⟶ Object.mk c Z),
      ∀ (X : Cris c.base) (f : T ⟶ Object.mk c X), ∃! g : X ⟶ Z, p ≫ c.fixed.map g.op = f :=
  factor_fixed T c ⟨hv, hu⟩
end

namespace FirstOrder

/-- The base change of a cover of an enlarged thickening is a cover if the
enlargement admits a section surjective on the underlying affine spectra. -/
theorem cover (D : Object H ⥤ Object H) (σ : 𝟭 _ ⟶ D)
    (hv : ∀ X, (D.obj X).chart.V.1 ≤ X.chart.V.1)
    (hp : ∀ X, Function.Surjective (PrimeSpectrum.comap (σ.app X).ring))
    (X : Object H) (s : Sieve (D.obj X)) (hs : s ∈ zariski H (D.obj X)) :
    Sieve.functorPullback D s ∈ zariski H X := by
  apply (GrothendieckTopology.mem_sInf _ _).2
  intro J hJ
  apply hJ
  intro p
  obtain ⟨V, f, _, hsf, hf, hfp, _⟩ :=
    Object.covering_principal s hs (PrimeSpectrum.comap (σ.app X).ring p)
  obtain ⟨W, l, k, hl, hpl, he⟩ := exists_local_factor f hf (σ.app X) p hfp
  refine ⟨W, l, ?_, hl, hpl⟩
  change s (D.map l)
  obtain ⟨g, hg⟩ := factor_range f hf (D.map l) ((hv W).trans k.baseLE) (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hp W z
    have hw : σ.app W ≫ D.map l = k ≫ f := (σ.naturality l).symm.trans he.symm
    exact ⟨PrimeSpectrum.comap k.ring w,
      (congrArg (fun t : W ⟶ D.obj X ↦ PrimeSpectrum.comap t.ring w) hw).symm⟩)
  exact hg ▸ s.downward_closed hsf g

variable (T : Object H) [Algebra.FiniteType T.chart.A T.chart.base.R]

/-- The first-order infinitesimal neighbourhood of the diagonal. -/
@[expose] def obj : Object H := ⟨T.chart, T.D.firstOrder⟩

/-- The diagonal into the first-order neighbourhood. -/
@[expose] def diagonal : T ⟶ obj T :=
  T.chart.fixed.map T.D.firstOrder_sections.choose.op

/-- The two projections of the first-order neighbourhood. -/
@[expose] def face (s : WalkingPair) : obj T ⟶ T :=
  T.chart.fixed.map (T.D.firstOrder_sections.choose_spec.2 s).choose.op

theorem diagonal_ring (x : (obj T).D.B) :
    (diagonal T).ring x = (T.D.exists_principalParts_coordinates.choose x).1 :=
  principalProjection_coord T.D _ T.D.firstOrder_sections.choose_spec.1 x

theorem face_left (x : T.D.B) :
    T.D.exists_principalParts_coordinates.choose ((face T .left).ring x) = (x, T.D.d x) :=
  (congrArg T.D.exists_principalParts_coordinates.choose
    (RingHom.congr_fun (T.D.firstOrder_sections.choose_spec.2 .left).choose_spec.1 x)).trans
      (principalLeftCoordinates T.D x)

theorem face_right (x : T.D.B) :
    T.D.exists_principalParts_coordinates.choose ((face T .right).ring x) = (x, 0) :=
  (congrArg T.D.exists_principalParts_coordinates.choose
    (RingHom.congr_fun (T.D.firstOrder_sections.choose_spec.2 .right).choose_spec.1 x)).trans
      (T.D.exists_principalParts_coordinates.choose_spec.2.1 x)

/-- The map on the first-order neighbourhoods is given by the ring map on
the diagonal and its differential in the square-zero direction. -/
theorem lift {X Y : Object H} [Algebra.FiniteType X.chart.A X.chart.base.R]
    [Algebra.FiniteType Y.chart.A Y.chart.base.R] (f : X ⟶ Y) :
    ∃ (τ : Y.D.Omega →ₛₗ[f.ring] X.D.Omega) (g : obj X ⟶ obj Y),
      (∀ y, τ (Y.D.d y) = X.D.d (f.ring y)) ∧
      (∀ s, g ≫ face Y s = face X s ≫ f) ∧
      ∀ y, X.D.exists_principalParts_coordinates.choose (g.ring y) =
        (f.ring (Y.D.exists_principalParts_coordinates.choose y).1,
          τ (Y.D.exists_principalParts_coordinates.choose y).2) := by
  obtain ⟨τ, hτ⟩ := omegaMap (a := X.chart) (b := Y.chart) (X := Y.D) (Y := X.D) f
  obtain ⟨g, hl, hr, hg⟩ := firstOrderMap (a := X.chart) (b := Y.chart) (X := Y.D) (Y := X.D)
    f τ hτ _ _ Y.D.firstOrder_sections.choose_spec.1 X.D.firstOrder_sections.choose_spec.1
    _ _ _ _ (Y.D.firstOrder_sections.choose_spec.2 .left).choose_spec.1
    (Y.D.firstOrder_sections.choose_spec.2 .right).choose_spec.1
    (X.D.firstOrder_sections.choose_spec.2 .left).choose_spec.1
    (X.D.firstOrder_sections.choose_spec.2 .right).choose_spec.1
  exact ⟨τ, g, hτ, fun s ↦ s.casesOn hl hr, hg⟩

end FirstOrder

end Masullo.GlobalCris
