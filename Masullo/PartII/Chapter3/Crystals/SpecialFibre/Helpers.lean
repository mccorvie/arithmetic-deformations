module

public import Masullo.PartII.Chapter3.Crystals.Parameters
public import Masullo.PartII.Chapter3.Crystals.ResiduePDBase
import Masullo.PartII.Chapter3.Crystals.SpecialFibre.Helpers_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4. Present the affine crystalline basis by lists of lifts
on the factorial quotients of the polynomial diagonals.

For a test object `T`, the objects of the costructured arrow category are
evaluations of quotient diagrams in `T`. The evaluation is determined by its
list of lifts. To compare a list with a fixed vertex, first raise its order
to at least the factorial bound of `T`. Prepending a reference lift then
gives a simplex containing both the original list and the reference vertex.
Finally take a union of generators on the test open. These comparisons
commute with substitutions, so they identify the values of any diagram of
isomorphisms on this category. -/

public section
noncomputable section
namespace Masullo.ADIV.SpecialFibre

open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry Pointwise
attribute [local instance] CrystalSpace.smooth
universe u

section Quotients

private theorem compatible {A D : DividedPowerRing.{u}} (h : A.ideal = ⊥) (a : A →+* D) :
    DividedPowerRing.IsCompatible A D a := by
  have hd : A.dividedPowers.IsDPMorphism D.dividedPowers a := by
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨by rw [h, Ideal.map_bot]; exact bot_le, fun n hn z hz => ?_⟩
    have hz' : z = 0 := Ideal.mem_bot.mp (h ▸ hz)
    rw [hz', map_zero, A.dividedPowers.dpow_eval_zero hn, map_zero,
      D.dividedPowers.dpow_eval_zero hn]
  have he : D.ideal + A.ideal.map a = D.ideal :=
    Ideal.add_eq_sup.trans (sup_eq_left.mpr hd.ideal_comp)
  show ∃ δ : DividedPowers (D.ideal + A.ideal.map a), _
  rw [he]
  exact ⟨_, hd, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

/-- The quotient retains the augmentation and factors evaluations in bounded PD rings. -/
private theorem quotient {A : DividedPowerRing.{u}} {S : CrisBase A} (hA : A.ideal = ⊥)
    (D : DividedPowerRing.{u}) (a : A →+* D) (b : D →+* S.R)
    (ha : b.comp a = algebraMap A S.R) (hs : Function.Surjective b)
    (hk : RingHom.ker b = D.ideal) (n : ℕ+) :
    ∃ (Y : Cris S) (π : D ⟶ Y.B),
      Function.Surjective π.toRingHom ∧
      RingHom.ker π.toRingHom = (pdSystem D.dividedPowers).level n.val ∧
      π.toRingHom.comp a = algebraMap A Y.B ∧
      Y.augmentation.toRingHom.comp π.toRingHom = b ∧
      (pdSystem Y.B.dividedPowers).level n.val = ⊥ ∧
      ∀ (U : DividedPowerRing.{u}) (k : D ⟶ U), (pdSystem U.dividedPowers).level n.val = ⊥ →
        ∃ q : Y.B ⟶ U, q.toRingHom.comp π.toRingHom = k.toRingHom := by
  let K := truncationIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  have h := truncationIdeal_isSubDPIdeal D ⟨n.val.factorial, Nat.factorial_pos _⟩ n
  let T := Cris.pdQuotient D (.mk' h)
  let q : D →+* T := Ideal.Quotient.mk K
  have hq : D.dividedPowers.IsDPMorphism T.dividedPowers q :=
    DividedPowers.Quotient.isDPMorphism D.dividedPowers
      ((inf_eq_left.mpr h.isSubideal).symm ▸ h)
  let p : T →+* S.R := Ideal.Quotient.lift K b (fun _ hx =>
    RingHom.mem_ker.mp (hk.symm ▸ h.isSubideal hx))
  have hp : p.comp q = b := rfl
  have hq' : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker p = T.ideal := by
    have hm := RingHom.comap_ker p q
    rw [hp, hk] at hm
    exact (Ideal.map_comap_of_surjective q hq' _).symm.trans (congrArg (Ideal.map q) hm)
  let : Algebra A T := (q.comp a).toAlgebra
  have ht : (pdSystem T.dividedPowers).level n.val = ⊥ := by
    have hi : T.ideal = D.ideal.map q := rfl
    change (n.val.factorial : T) • T.dividedPowers.pdFiltration n = ⊥
    rw [← hq.map_pdFiltration_eq hi.symm n, ← map_natCast q, ← Ideal.map_pointwise_smul]
    exact Ideal.map_quotient_self _
  let Y : Cris S := {
    B := T
    compatible := compatible hA (q.comp a)
    augmentation := { toRingHom := p, commutes' := fun z => RingHom.congr_fun ha z }
    surjective := fun x => by obtain ⟨y, hy⟩ := hs x; exact ⟨q y, hy⟩
    ker_eq := hker
    bounded := ⟨⟨n.val.factorial, Nat.factorial_pos _⟩, n, ht⟩ }
  refine ⟨Y, .mk' hq, hq', Ideal.mk_ker, rfl, hp, ht, fun U k hu => ?_⟩
  let g : T →+* U := Ideal.Quotient.lift K k.toRingHom (fun _ hx =>
    Ideal.mem_bot.mp (hu ▸ pd_le k.isDPMorphism n.val hx))
  have hg := DividedPowers.IsDPMorphism.of_comp _ T.dividedPowers _ q g rfl hq k.isDPMorphism
  exact ⟨.mk' hg, rfl⟩

end Quotients

section Comparisons

variable {I : Type*} [Category I]

/-- Raise precision, prepend a common list, take its first vertex, then enlarge
the generating set on the test open. -/
private structure Chain (o i : I) where
  raised : I
  both : I
  vertex : I
  union : I
  l : raised ⟶ i
  a : raised ⟶ both
  b : vertex ⟶ both
  r : vertex ⟶ union
  u : o ⟶ union

private theorem connected {o : I} (c : ∀ i, Chain o i) : IsConnected I := by
  have : Nonempty I := ⟨o⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h
  have ht (i : I) : F i = F o :=
    (h (c i).l).symm.trans ((h (c i).a).trans ((h (c i).b).symm.trans
      ((h (c i).r).trans (h (c i).u).symm)))
  exact fun s t => (ht s).trans (ht t).symm

private theorem contract {L : Type*} [Category L] (F : I ⥤ L)
    [∀ {x y} (p : x ⟶ y), IsIso (F.map p)] {o : I} (c : ∀ i, Chain o i)
    (hc : ∀ i j (p : i ⟶ j),
      ∃ (l : (c i).raised ⟶ (c j).raised) (b : (c i).both ⟶ (c j).both)
        (r : (c i).vertex ⟶ (c j).vertex) (u : (c i).union ⟶ (c j).union),
        (c i).l ≫ p = l ≫ (c j).l ∧ (c i).a ≫ b = l ≫ (c j).a ∧
        (c i).b ≫ b = r ≫ (c j).b ∧ (c i).r ≫ u = r ≫ (c j).r ∧ (c i).u ≫ u = (c j).u) :
    ∃ (M : L) (e : ∀ i, F.obj i ≅ M), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom := by
  let last i := asIso (F.map (c i).r) ≪≫ (asIso (F.map (c i).u)).symm
  let e i := (asIso (F.map (c i).l)).symm ≪≫ asIso (F.map (c i).a) ≪≫
    (asIso (F.map (c i).b)).symm ≪≫ last i
  refine ⟨F.obj o, e, ?_⟩
  intro i j p
  obtain ⟨l, b, r, u, hl, ha, hb, hr, hu⟩ := hc i j p
  have sq {x y z w : I} (f : x ⟶ y) (g : y ⟶ w) (h : x ⟶ z) (k : z ⟶ w) (hs : f ≫ g = h ≫ k) :
      asIso (F.map f) ≪≫ asIso (F.map g) = asIso (F.map h) ≪≫ asIso (F.map k) :=
    Iso.ext ((F.map_comp f g).symm.trans ((congrArg F.map hs).trans (F.map_comp h k)))
  have hlast : (last i).hom = F.map r ≫ (last j).hom := by
    apply (cancel_mono (F.map (c j).u)).mp
    simp only [last, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    rw [← hu, F.map_comp, IsIso.inv_hom_id_assoc, ← F.map_comp, hr, F.map_comp]
  have eq : asIso (F.map p) ≪≫ e j = e i := ChartDescent.square_chain _ _ _ (last i)
    _ _ _ (last j) _ _ _ _ (sq _ _ _ _ hl) (sq _ _ _ _ ha) (sq _ _ _ _ hb) hlast
  exact congrArg Iso.hom eq

end Comparisons

section Presentation

variable {B : CrystalSpace.{u}}
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "R₀" => botDPRing (B.ring ⧸ B.prism.I)
local notation "H" => residuePDSituation (B := R₀) B.toBase
  (RingHom.id _) (bot_le : (⊥ : Ideal _) ≤ _)
local notation "J" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "D" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i)) (SimplexCategory.len (Prod.snd (Prod.fst i)))

private def chart (C : DiagonalChart B.toBase) : GlobalCris.Chart H where
  V := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A₀))⟩
  U := ⟨C.U, C.affine⟩
  over := fun _ _ => trivial

private def scalar (c : GlobalCris.Chart H) : A₀ →+* c.A :=
  DividedPowerScheme.specSectionHom R₀ c.V.1

private theorem scalar_over (c : GlobalCris.Chart H) :
    (algebraMap c.A c.base.R).comp (scalar c) = openScalars B.toBase c.U.1 := by
  refine (DividedPowerScheme.appLE_comp_specSectionHom B.scheme R₀ (H).f
    c.V.1 c.U.1 c.over).trans ?_
  have hf : (H).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  rw [hf]
  rfl

private theorem scalar_top (C : DiagonalChart B.toBase) :
    scalar (chart C) = (Scheme.ΓSpecIso (CommRingCat.of A₀)).inv.hom := by
  change ((Spec (CommRingCat.of A₀)).presheaf.map (𝟙 (op ⊤))).hom.comp _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem scalar_id (c : GlobalCris.Chart H) :
    scalar c = openScalars (G := B.prism) (𝟙 _) c.V.1 := by
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  rfl

private theorem scalar_surj (C : DiagonalChart B.toBase) :
    Function.Surjective (scalar (chart C)) := by
  rw [scalar_top]
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective

private theorem scalar_restrict (c : GlobalCris.Chart H) (C : DiagonalChart B.toBase)
    (z : A₀) :
    (H).S.scheme.presheaf.map (homOfLE (show c.V.1 ≤ (chart C).V.1 from le_top)).op
      (scalar (chart C) z) = scalar c z := by
  rw [scalar_top]
  rfl

private theorem base_bot (c : GlobalCris.Chart H) : c.A.ideal = ⊥ := by
  change Crystalline.sectionIdeal (Spec (CommRingCat.of R₀)).sheaf
    (DividedPowerScheme.specDividedPowerIdeal R₀) (op c.V.1) = _
  rw [← DividedPowerScheme.specDividedPowerIdeal_affine R₀ c.V]
  exact Ideal.map_bot

/-- A factorial quotient regarded as a GB thickening over the full base.
The scalar identity uses the global sections map of the affine spectrum. -/
private structure Rep (i : J) where
  Y : Cris (chart i.1.1).base
  π : (D i).object ⟶ Y.B
  surj : Function.Surjective π.toRingHom
  ker : RingHom.ker π.toRingHom =
    (pdSystem (D i).object.dividedPowers).level (OrderDual.ofDual i.2).val
  base : π.toRingHom.comp (D i).structureMap.toRingHom =
    (algebraMap (chart i.1.1).A Y.B).comp (scalar (chart i.1.1))
  aug : (Y.augmentation.toRingHom.comp π.toRingHom).comp (D i).algebraMap.toRingHom =
    MvPolynomial.eval₂Hom (openScalars B.toBase i.1.1.U) (fun x => x.2.val)
  bound : (pdSystem Y.B.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥
  factor (U : DividedPowerRing.{u}) (k : (D i).object ⟶ U)
    (hu : (pdSystem U.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥) :
    ∃ q : Y.B ⟶ U, q.toRingHom.comp π.toRingHom = k.toRingHom

private theorem rep_exists (i : J) : Nonempty (Rep i) := by
  let c := chart i.1.1
  let e : c.A ≃+* (A₀) := (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  let a := (D i).structureMap.toRingHom.comp e.toRingHom
  have ha : a.comp (scalar c) = (D i).structureMap.toRingHom := by
    rw [scalar_top]
    exact RingHom.ext fun z => congrArg (D i).structureMap.toRingHom (e.apply_symm_apply z)
  obtain ⟨ε, hs, hk, hp⟩ := DiagonalChart.pdEnvelope_residue i.1.1 i.1.2.len
  have hb : ε.comp a = algebraMap c.A c.base.R := by
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := scalar_surj i.1.1 z
    have he : ε.comp (a.comp (scalar c)) = openScalars B.toBase i.1.1.U := by
      rw [ha, ← (D i).algebraMap_comp]
      exact RingHom.ext fun w => (RingHom.congr_fun hp (MvPolynomial.C w)).trans
        (MvPolynomial.eval₂Hom_C _ _ w)
    exact RingHom.congr_fun (he.trans (scalar_over c).symm) x
  obtain ⟨Y, π, hπ, hker, ha', hb', ht, hf⟩ := quotient (S := c.base)
    (base_bot c) (D i).object a ε hb hs hk (OrderDual.ofDual i.2)
  refine ⟨⟨Y, π, hπ, hker, ?_, ?_, ht, hf⟩⟩
  · rw [← ha]
    exact RingHom.ext fun z => RingHom.congr_fun ha' (scalar c z)
  · rw [hb']
    exact hp

variable {i j : (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ}

private def Rep.obj (P : Rep i) : GlobalCris.Object H := ⟨chart i.1.1, P.Y⟩

private def Rep.coord (P : Rep i) (k : Fin (i.1.2.len+1)) (v : i.1.1.V) : P.Y.B :=
  P.π.toRingHom ((D i).algebraMap.toRingHom (MvPolynomial.X (k,v)))

private theorem Rep.over (P : Rep i) (k : Fin (i.1.2.len+1)) (v : i.1.1.V) :
    P.Y.augmentation (P.coord k v) = v.val :=
  (RingHom.congr_fun P.aug (MvPolynomial.X (k,v))).trans (MvPolynomial.eval₂Hom_X' _ _ _)

/-- A map into the universal thickening is determined by the images of the variables. -/
private theorem Rep.ext (P : Rep i) {T : GlobalCris.Object H} {g h : T ⟶ P.obj}
    (w : ∀ k v, g.ring (P.coord k v) = h.ring (P.coord k v)) : g = h := by
  let f := P.π ≫ (DividedPowers.DPMorphism.mk' g.pd : P.Y.B ⟶ T.D.B)
  let f' := P.π ≫ (DividedPowers.DPMorphism.mk' h.pd : P.Y.B ⟶ T.D.B)
  have hb : f.toRingHom.comp (D i).structureMap.toRingHom =
      f'.toRingHom.comp (D i).structureMap.toRingHom := by
    apply RingHom.ext
    intro z
    have e := RingHom.congr_fun P.base z
    exact (congrArg g.ring e).trans ((g.base_comm _).trans
      ((h.base_comm _).symm.trans (congrArg h.ring e).symm))
  have he : f = f' := by
    apply envelopeHom_ext (D i) T.D.B
    · exact DividedPowers.DPMorphism.ext (funext fun x => RingHom.congr_fun hb x)
    · apply MvPolynomial.ringHom_ext
      · rw [← (D i).algebraMap_comp] at hb
        exact fun z => RingHom.congr_fun hb z
      · exact fun x => w x.1 x.2
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := P.surj x
  exact congrArg (fun l => l.toRingHom y) he

private theorem restrict_scalars {U V : B.scheme.Opens} (h : V ≤ U) :
    (B.scheme.presheaf.map (homOfLE h).op).hom.comp (openScalars B.toBase U) =
      openScalars B.toBase V := by
  have he : ((Scheme.ΓSpecIso _).inv ≫ B.toBase.appTop ≫
      B.scheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫
      B.scheme.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso _).inv ≫ B.toBase.appTop ≫
      B.scheme.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  exact congrArg CommRingCat.Hom.hom he

private theorem Rep.evaluate (P : Rep i) (T : GlobalCris.Object H) (h : T.chart.U.1 ≤ i.1.1.U)
    (ht : (pdSystem T.D.B.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥)
    (x : Fin (i.1.2.len+1) → i.1.1.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val) :
    ∃ q : P.Y.B ⟶ T.D.B,
      q.toRingHom.comp (P.π.toRingHom.comp (D i).algebraMap.toRingHom) =
        MvPolynomial.eval₂Hom ((algebraMap T.chart.A T.D.B).comp (scalar T.chart))
          (fun v => x v.1 v.2) := by
  let a := (algebraMap T.chart.A T.D.B).comp (scalar T.chart)
  let b : MvPolynomial (Fin (i.1.2.len+1) × i.1.1.V) (A₀) →+* T.D.B :=
    MvPolynomial.eval₂Hom a (fun v => x v.1 v.2)
  let ε := MvPolynomial.eval₂Hom (openScalars B.toBase i.1.1.U)
    (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val)
  let r := (B.scheme.presheaf.map (homOfLE h).op).hom
  have he : T.D.augmentation.toRingHom.comp b = r.comp ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (T.D.augmentation.commutes (scalar T.chart z)).trans
        ((RingHom.congr_fun (scalar_over T.chart) z).trans
          ((RingHom.congr_fun (restrict_scalars (B := B) h) z).symm.trans
            (congrArg r (MvPolynomial.eval₂Hom_C (openScalars B.toBase i.1.1.U)
              (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val) z)).symm))
    · intro v
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact (hx v.1 v.2).trans (congrArg r (MvPolynomial.eval₂Hom_X'
        (openScalars B.toBase i.1.1.U) (fun v : Fin (i.1.2.len+1) × i.1.1.V => v.2.val) v)).symm
  have hK : (RingHom.ker ε).map b ≤ T.D.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← T.D.ker_eq]
    intro z hz
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he z).trans
      ((congrArg r (RingHom.mem_ker.mp hz)).trans (map_zero r)))
  obtain ⟨k, hk, hd⟩ := AffineCharts.envelope_exists (D i) T.D.B b hK
    (AffineCharts.isDPMorphism_bot _ _)
  obtain ⟨q, hq⟩ := P.factor T.D.B (.mk' hd) ht
  exact ⟨q, RingHom.ext fun z => (RingHom.congr_fun hq ((D i).algebraMap.toRingHom z)).trans
    (RingHom.congr_fun hk z)⟩

/-- Polynomial evaluation gives the required geometric arrow once its base
and residue maps have been checked. The target may restrict both opens. -/
private theorem Rep.lift (P : Rep i) (T : GlobalCris.Object H) (h : T.chart.U.1 ≤ i.1.1.U)
    (ht : (pdSystem T.D.B.dividedPowers).level (OrderDual.ofDual i.2).val = ⊥)
    (x : Fin (i.1.2.len+1) → i.1.1.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val) :
    ∃ g : T ⟶ P.obj, ∀ k v, g.ring (P.coord k v) = x k v := by
  obtain ⟨q, hq⟩ := P.evaluate T h ht x hx
  have hvar (k v) : q.toRingHom (P.coord k v) = x k v :=
    (RingHom.congr_fun hq (MvPolynomial.X (k, v))).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have hbase (z : A₀) : q.toRingHom (P.π.toRingHom ((D i).structureMap.toRingHom z)) =
      algebraMap T.chart.A T.D.B (scalar T.chart z) := by
    rw [← (D i).algebraMap_comp]
    exact (RingHom.congr_fun hq (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _)
  let r := (B.scheme.presheaf.map (homOfLE h).op).hom
  refine ⟨⟨le_top, h, q.toRingHom, q.isDPMorphism, ?_, ?_⟩, hvar⟩
  · intro a
    obtain ⟨z, rfl⟩ := scalar_surj i.1.1 a
    exact (congrArg q.toRingHom (RingHom.congr_fun P.base z)).symm.trans
      ((hbase z).trans (congrArg (algebraMap T.chart.A T.D.B)
        (scalar_restrict T.chart i.1.1 z).symm))
  · intro b
    obtain ⟨d, rfl⟩ := P.surj b
    have zero {U : DividedPowerRing.{u}} (k : (D i).object ⟶ U)
        {R : Type u} [CommRing R] (p : U →+* R) (hp : U.ideal ≤ RingHom.ker p) :
        (D i).object.ideal ≤ RingHom.ker (p.comp k.toRingHom) :=
      fun _ hz => hp (k.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hz))
    have hs : P.Y.B.ideal ≤ RingHom.ker (r.comp P.Y.augmentation.toRingHom) := by
      intro w hw
      exact RingHom.mem_ker.mpr ((congrArg r (RingHom.mem_ker.mp (P.Y.ker_eq.ge hw))).trans
        (map_zero r))
    refine RingHom.congr_fun (FactorialCharts.augmentation_ext (D i) _ _
      (zero (P.π ≫ q) T.D.augmentation.toRingHom T.D.ker_eq.ge)
      (zero P.π _ hs) ?_) d
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz := (congrArg T.D.augmentation (hbase z)).trans
        ((T.D.augmentation.commutes _).trans (RingHom.congr_fun (scalar_over T.chart) z))
      rw [← (D i).algebraMap_comp] at hz
      exact hz.trans ((RingHom.congr_fun (restrict_scalars (B := B) h) z).symm.trans
        (congrArg r ((RingHom.congr_fun P.aug (MvPolynomial.C z)).trans
          (MvPolynomial.eval₂Hom_C _ _ _))).symm)
    · exact fun v => (congrArg T.D.augmentation (hvar v.1 v.2)).trans
        ((hx _ _).trans (congrArg r (P.over _ _)).symm)

private def res {C E : DiagonalChart B.toBase} (h : C.Refines E) (v : C.V) : E.V :=
  ⟨B.scheme.presheaf.map (homOfLE h.subset).op v.val, h.members _ v.property⟩

private theorem res_id {C : DiagonalChart B.toBase} (v : C.V) :
    res C.refines_refl v = v :=
  Subtype.ext (ConcreteCategory.congr_hom (B.scheme.presheaf.map_id (op C.U)) v.val)

private theorem res_comp {C E G : DiagonalChart B.toBase}
    (h : C.Refines E) (g : E.Refines G) (v : C.V) :
    res (h.trans g) v = res g (res h v) :=
  Subtype.ext (ConcreteCategory.congr_hom
    (B.scheme.presheaf.map_comp (homOfLE h.subset).op (homOfLE g.subset).op) v.val)

private theorem Rep.transition (P : Rep i) (Q : Rep j) (t : i ⟶ j) :
    ∃ g : Q.obj ⟶ P.obj, ∀ k v, g.ring (P.coord k v) =
      Q.coord (t.1.2.toOrderHom k) (res (leOfHom t.1.1) v) := by
  have h : i.1.1.Refines j.1.1 := leOfHom t.1.1
  have hn : OrderDual.ofDual j.2 ≤ OrderDual.ofDual i.2 := leOfHom t.2
  exact P.lift Q.obj h.subset (le_bot_iff.mp (((pdSystem Q.Y.B.dividedPowers).anti
    (show (OrderDual.ofDual j.2).val ≤ (OrderDual.ofDual i.2).val from hn)).trans Q.bound.le))
    (fun k v => Q.coord (t.1.2.toOrderHom k) (res h v)) (fun k v => Q.over _ _)

private def rep (i : J) : Rep i := (rep_exists i).some

private def diagram : (J)ᵒᵖ ⥤ GlobalCris.Object H where
  obj i := (rep i.unop).obj
  map {i j} t := ((rep j.unop).transition (rep i.unop) t.unop).choose
  map_id i := by
    refine (rep i.unop).ext (fun k v => ?_)
    exact (((rep i.unop).transition (rep i.unop) (𝟙 _)).choose_spec k v).trans
      (congrArg ((rep i.unop).coord k) (res_id v))
  map_comp {i j l} s t := by
    refine (rep l.unop).ext (fun k v => ?_)
    let g := ((rep j.unop).transition (rep i.unop) s.unop).choose
    refine (((rep l.unop).transition (rep i.unop) (t.unop ≫ s.unop)).choose_spec k v).trans ?_
    refine (congrArg ((rep i.unop).coord _) (res_comp (leOfHom t.unop.1.1)
      (leOfHom s.unop.1.1) v)).trans ?_
    exact ((congrArg g.ring (((rep l.unop).transition (rep j.unop) t.unop).choose_spec k v)).trans
      (((rep j.unop).transition (rep i.unop) s.unop).choose_spec _ _)).symm

local notation "I" T:max => CostructuredArrow (CategoryTheory.Functor.op (diagram (B := B))) (op T)
local notation "idx" s:max => Opposite.unop (Opposite.unop (CostructuredArrow.left s))
variable {T : GlobalCris.Object (residuePDSituation (B := botDPRing (B.ring ⧸ B.prism.I))
  B.toBase (RingHom.id _) (show (⊥ : Ideal _) ≤ _ from bot_le))}

private def val (s : I T) (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) : T.D.B :=
  s.hom.unop.ring ((rep (idx s)).coord k v)

private theorem val_over (s : I T) (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) :
    T.D.augmentation (val s k v) =
      B.scheme.presheaf.map (homOfLE s.hom.unop.openLE).op v.val :=
  (s.hom.unop.aug_comm _).trans (congrArg _ ((rep (idx s)).over k v))

private def step (s t : I T) (h : (idx s).1.1.Refines (idx t).1.1)
    (θ : (idx s).1.2 ⟶ (idx t).1.2)
    (hr : OrderDual.ofDual (idx t).2 ≤ OrderDual.ofDual (idx s).2)
    (hx : ∀ k v, val t (θ.toOrderHom k) (res h v) = val s k v) : s ⟶ t :=
  let p : (idx s) ⟶ (idx t) := ((homOfLE h, θ), homOfLE hr)
  CostructuredArrow.homMk p.op.op (by
    apply Quiver.Hom.unop_inj
    refine (rep (idx s)).ext (fun k v => ?_)
    exact (congrArg t.hom.unop.ring (((rep (idx s)).transition (rep (idx t)) p).choose_spec k v)).trans
      (hx k v))

private theorem step_val {s t : I T} (p : s ⟶ t)
    (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) :
    val t (p.left.unop.unop.1.2.toOrderHom k) (res (leOfHom p.left.unop.unop.1.1) v) =
      val s k v :=
  (congrArg t.hom.unop.ring (((rep (idx s)).transition (rep (idx t))
    p.left.unop.unop).choose_spec k v)).symm.trans
    (congrArg (fun g => g.unop.ring ((rep (idx s)).coord k v)) (CostructuredArrow.w p))

private theorem arrow_ext {s t : I T} {p q : s ⟶ t}
    (h : p.left.unop.unop.1.2 = q.left.unop.unop.1.2) : p = q := by
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _) h) (Subsingleton.elim _ _)

private def level (T : GlobalCris.Object H) : ℕ+ := T.factorial_bound.choose

private def make (T : GlobalCris.Object H) (C : DiagonalChart B.toBase) (h : T.chart.U.1 ≤ C.U)
    (a : SimplexCategory) (r : ℕ+) (hr : level T ≤ r) (x : Fin (a.len+1) → C.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val) : I T :=
  let i : J := ((C, a), OrderDual.toDual r)
  have ht : (pdSystem T.D.B.dividedPowers).level r.val = ⊥ :=
    le_bot_iff.mp (((pdSystem T.D.B.dividedPowers).anti
      (show (level T).val ≤ r.val from hr)).trans T.factorial_bound.choose_spec.le)
  CostructuredArrow.mk (Y := op (op i)) ((rep i).lift T h ht x hx).choose.op

private theorem make_val (T : GlobalCris.Object H) (C : DiagonalChart B.toBase)
    (h : T.chart.U.1 ≤ C.U) (a : SimplexCategory) (r : ℕ+) (hr : level T ≤ r)
    (x : Fin (a.len+1) → C.V → T.D.B)
    (hx : ∀ k v, T.D.augmentation (x k v) = B.scheme.presheaf.map (homOfLE h).op v.val)
    (k : Fin (a.len+1)) (v : C.V) :
    val (make T C h a r hr x hx) k v = x k v := by
  have ht : (pdSystem T.D.B.dividedPowers).level r.val = ⊥ :=
    le_bot_iff.mp (((pdSystem T.D.B.dividedPowers).anti
      (show (level T).val ≤ r.val from hr)).trans T.factorial_bound.choose_spec.le)
  exact ((rep ((C,a), OrderDual.toDual r)).lift T h ht x hx).choose_spec k v

private def skip (a : SimplexCategory) : a ⟶ .mk (a.len+1) :=
  SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

private def prepend {a b : SimplexCategory} (θ : a ⟶ b) :
    SimplexCategory.mk (a.len+1) ⟶ .mk (b.len+1) :=
  SimplexCategory.mkHom ⟨Fin.cons 0 (fun i => (θ.toOrderHom i).succ), by
    intro i j hij
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_le.mpr (Fin.succ_pos i)) hij)
      | succ j =>
        simp only [Fin.cons_succ]
        exact Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))⟩

/-- Restrict the generators to the test open and adjoin them to its chosen presentation. -/
private theorem enlargement (E C : DiagonalChart B.toBase) (h : E.U ≤ C.U) :
    ∃ G : DiagonalChart B.toBase, G.U = E.U ∧ E.Refines G ∧ C.Refines G ∧
      ∀ L : DiagonalChart B.toBase, E.Refines L → C.Refines L → G.Refines L := by
  classical
  let f : Γ(B.scheme, C.U) → Γ(B.scheme, E.U) := B.scheme.presheaf.map (homOfLE h).op
  let V := E.V ∪ C.V.image f
  let j : E.V → V := fun i => ⟨i.val, Finset.mem_union_left _ i.property⟩
  have hv : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars B.toBase E.U) (Subtype.val : V → Γ(B.scheme, E.U))) := by
    intro z
    obtain ⟨p, hp⟩ := E.generates z
    refine ⟨MvPolynomial.rename j p, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hp
  refine ⟨⟨E.U, E.affine, V, hv⟩, rfl, ⟨le_rfl, ?_⟩, ⟨h, ?_⟩, ?_⟩
  · intro v hv
    exact (congrArg (fun w => w ∈ V)
      (ConcreteCategory.congr_hom (B.scheme.presheaf.map_id (op E.U)) v)).mpr
        (Finset.mem_union_left _ hv)
  · exact fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem f hv)
  · intro L e c
    refine ⟨e.subset, fun v hv => ?_⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · exact e.members _ hv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (congrArg (fun z => z ∈ L.V) (ConcreteCategory.congr_hom
        (B.scheme.presheaf.map_comp (homOfLE h).op (homOfLE e.subset).op) w)).mp
          (c.members _ hw)

private def baseChart (T : GlobalCris.Object H) : DiagonalChart B.toBase :=
  (diagonalChart_exists (f := B.toBase) B.normalization T.chart.U.1 T.chart.U.2).choose

private theorem base_eq (T : GlobalCris.Object H) : (baseChart T).U = T.chart.U.1 :=
  (diagonalChart_exists (f := B.toBase) B.normalization T.chart.U.1 T.chart.U.2).choose_spec

private theorem enlarged (s : I T) :
    ∃ G : DiagonalChart B.toBase, G.U = (baseChart T).U ∧
      (baseChart T).Refines G ∧ (idx s).1.1.Refines G ∧
      ∀ L : DiagonalChart B.toBase, (baseChart T).Refines L → (idx s).1.1.Refines L →
        G.Refines L :=
  enlargement (baseChart T) (idx s).1.1 ((base_eq T).le.trans s.hom.unop.openLE)

/-- Choose the lift from the restricted section alone. This choice still
commutes with refinements that identify two generators. -/
private def reference (T : GlobalCris.Object H) {C : DiagonalChart B.toBase}
    (h : T.chart.U.1 ≤ C.U) (v : C.V) : T.D.B :=
  (T.D.surjective (B.scheme.presheaf.map (homOfLE h).op v.val)).choose

private theorem reference_over (T : GlobalCris.Object H) {C : DiagonalChart B.toBase}
    (h : T.chart.U.1 ≤ C.U) (v : C.V) :
    T.D.augmentation (reference T h v) = B.scheme.presheaf.map (homOfLE h).op v.val :=
  (T.D.surjective (B.scheme.presheaf.map (homOfLE h).op v.val)).choose_spec

private theorem reference_res {C E : DiagonalChart B.toBase} (h : C.Refines E)
    (e : T.chart.U.1 ≤ E.U) (v : C.V) :
    reference T e (res h v) = reference T (e.trans h.subset) v :=
  congrArg (fun z => (T.D.surjective z).choose)
    (ConcreteCategory.congr_hom (B.scheme.presheaf.map_comp (homOfLE h.subset).op
      (homOfLE e).op) v.val).symm

private def vertex (T : GlobalCris.Object H) (C : DiagonalChart B.toBase)
    (h : T.chart.U.1 ≤ C.U) (n : ℕ+) (hn : level T ≤ n) : I T :=
  make T C h (.mk 0) n hn (fun _ => reference T h) (fun _ => reference_over T h)

private def vertexMap {C E : DiagonalChart B.toBase} (h : C.Refines E)
    {c : T.chart.U.1 ≤ C.U} {e : T.chart.U.1 ≤ E.U}
    {n m : ℕ+} {hn : level T ≤ n} {hm : level T ≤ m} (hle : m ≤ n) :
    vertex T C c n hn ⟶ vertex T E e m hm :=
  step _ _ h (𝟙 _) hle (fun k v =>
    (make_val T E e (.mk 0) m hm (fun _ => reference T e) (fun _ => reference_over T e)
      k (res h v)).trans ((reference_res h e v).trans
        (make_val T C c (.mk 0) n hn (fun _ => reference T c) (fun _ => reference_over T c)
          k v).symm))

private def origin (T : GlobalCris.Object H) : I T :=
  vertex T (baseChart T) (base_eq T).ge (level T) le_rfl

private def orderOfTest (s : I T) := max (level T) (OrderDual.ofDual (idx s).2)

private def raised (s : I T) : I T :=
  make T (idx s).1.1 s.hom.unop.openLE (idx s).1.2 (orderOfTest s) (le_max_left _ _)
    (val s) (val_over s)

private theorem raised_val (s : I T) (k : Fin ((idx s).1.2.len+1)) (v : (idx s).1.1.V) :
    val (raised s) k v = val s k v :=
  make_val T (idx s).1.1 s.hom.unop.openLE (idx s).1.2 (orderOfTest s) (le_max_left _ _)
    (val s) (val_over s) k v

private def longer (s : I T) (k : Fin ((idx s).1.2.len+2)) : (idx s).1.1.V → T.D.B :=
  Fin.cons (α := fun _ => (idx s).1.1.V → T.D.B)
    (reference T (C := (idx s).1.1) s.hom.unop.openLE) (val s) k

private theorem longer_over (s : I T) (k : Fin ((idx s).1.2.len+2)) (v : (idx s).1.1.V) :
    T.D.augmentation (longer s k v) = B.scheme.presheaf.map (homOfLE s.hom.unop.openLE).op v.val := by
  cases k using Fin.cases with
  | zero => exact reference_over T (C := (idx s).1.1) s.hom.unop.openLE v
  | succ k => exact val_over s k v

private def both (s : I T) : I T :=
  make T (idx s).1.1 s.hom.unop.openLE (.mk ((idx s).1.2.len+1)) (orderOfTest s) (le_max_left _ _)
    (longer s) (longer_over s)

private theorem both_val (s : I T) (k : Fin ((idx s).1.2.len+2)) (v : (idx s).1.1.V) :
    val (both s) k v = longer s k v :=
  make_val T (idx s).1.1 s.hom.unop.openLE (.mk ((idx s).1.2.len+1)) (orderOfTest s) (le_max_left _ _)
    (longer s) (longer_over s) k v

/-- The five arrows compare an arbitrary evaluation with the fixed one on
the test open. The last two arrows both restrict to the union of generators. -/
private def chain (s : I T) : Chain (origin T) s where
  raised := raised s
  both := both s
  vertex := vertex T (idx s).1.1 s.hom.unop.openLE (orderOfTest s) (le_max_left _ _)
  union := vertex T (enlarged s).choose ((base_eq T).ge.trans (enlarged s).choose_spec.1.ge)
    (level T) le_rfl
  l := step _ _ (idx s).1.1.refines_refl (𝟙 _) (le_max_right _ _)
    (fun k v => (congrArg (val s k) (res_id v)).trans (raised_val s k v).symm)
  a := step _ _ (idx s).1.1.refines_refl (skip _) le_rfl (fun k v =>
    (both_val s k.succ _).trans ((congrArg (val s k) (res_id v)).trans
      (raised_val s k v).symm))
  b := step _ _ (idx s).1.1.refines_refl (SimplexCategory.const _ _ 0) le_rfl (fun k v =>
    (both_val s 0 _).trans ((congrArg (reference T (C := (idx s).1.1) s.hom.unop.openLE)
      (res_id v)).trans (make_val T (idx s).1.1 s.hom.unop.openLE (.mk 0) (orderOfTest s)
        (le_max_left _ _) _ (fun _ => reference_over T _) k v).symm))
  r := vertexMap (enlarged s).choose_spec.2.2.1 (le_max_left _ _)
  u := vertexMap (enlarged s).choose_spec.2.1 le_rfl

private theorem trivialization (T : GlobalCris.Object H) {L : Type*} [Category L] (F : I T ⥤ L)
    [∀ {x y} (p : x ⟶ y), IsIso (F.map p)] :
    ∃ (M : L) (e : ∀ i, F.obj i ≅ M), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom := by
  apply contract F (chain (T := T))
  intro s t p
  let θ := p.left.unop.unop.1.2
  have h : (idx s).1.1.Refines (idx t).1.1 := leOfHom p.left.unop.unop.1.1
  have hn : orderOfTest t ≤ orderOfTest s :=
    max_le_max le_rfl (show OrderDual.ofDual (idx t).2 ≤ OrderDual.ofDual (idx s).2 from
      leOfHom p.left.unop.unop.2)
  have he : (enlarged s).choose.Refines (enlarged t).choose :=
    (enlarged s).choose_spec.2.2.2 _ (enlarged t).choose_spec.2.1
      (h.trans (enlarged t).choose_spec.2.2.1)
  have hl (k v) : val (raised t) (θ.toOrderHom k) (res h v) = val (raised s) k v :=
    (raised_val t _ _).trans ((step_val p k v).trans (raised_val s _ _).symm)
  have hb (k v) : val (both t) ((prepend θ).toOrderHom k) (res h v) = val (both s) k v := by
    refine (both_val t _ _).trans (Eq.trans ?_ (both_val s _ _).symm)
    cases k using Fin.cases with
    | zero => exact reference_res (T := T) h t.hom.unop.openLE v
    | succ k => exact step_val p k v
  refine ⟨step _ _ h θ hn hl, step _ _ h (prepend θ) hn hb,
    vertexMap h (hn := le_max_left _ _) (hm := le_max_left _ _) hn,
    vertexMap he (hn := le_rfl) (hm := le_rfl) le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · apply arrow_ext
    exact (Category.id_comp θ).trans (Category.comp_id θ).symm
  · apply arrow_ext
    rfl
  · apply arrow_ext
    rfl
  · apply arrow_ext
    rfl
  · apply arrow_ext
    exact Category.id_comp _

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The universal lists on the PD quotients
present all affine thickenings. Above each thickening the comparison of
lists trivializes any diagram whose transition maps are isomorphisms. -/
theorem presentation (B : CrystalSpace.{u}) :
    let H₁ := residuePDSituation (B := botDPRing (B.ring ⧸ B.prism.I)) B.toBase
      (RingHom.id _) (show (⊥ : Ideal _) ≤ _ from bot_le)
    let J₁ := (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
    let D₁ := fun i : J₁ => i.1.1.pdEnvelope i.1.2.len
    ∃ (V : J₁ᵒᵖ ⥤ GlobalCris.Object H₁) (π : ∀ i : J₁, (D₁ i).object ⟶ (V.obj (op i)).D.B),
      (∀ i : J₁, let n := OrderDual.ofDual i.2
        let T := V.obj (op i)
        T.chart.V.1 = ⊤ ∧ Function.Surjective (π i).toRingHom ∧
        RingHom.ker (π i).toRingHom = truncationIdeal (D₁ i).object ⟨n.val.factorial, Nat.factorial_pos _⟩ n ∧
        (∀ z : B.ring ⧸ B.prism.I, (π i).toRingHom ((D₁ i).structureMap.toRingHom z) =
          algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)) ∧
        ∃ hU : T.chart.U.1 = i.1.1.U, ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
          T.D.augmentation ((π i).toRingHom ((D₁ i).algebraMap.toRingHom (MvPolynomial.X x))) =
            B.scheme.presheaf.map (eqToHom hU).op x.2.val) ∧
      (∀ {i j : J₁} (t : i ⟶ j), let h : i.1.1.Refines j.1.1 := leOfHom t.1.1
        ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
          (V.map t.op).ring ((π i).toRingHom ((D₁ i).algebraMap.toRingHom (MvPolynomial.X x))) =
            (π j).toRingHom ((D₁ j).algebraMap.toRingHom (MvPolynomial.X (t.1.2.toOrderHom x.1,
              ⟨(B.scheme.presheaf.map (homOfLE h.subset).op) x.2.val, h.members _ x.2.property⟩)))) ∧
      V.op.Initial ∧
      ∀ (T : GlobalCris.Object H₁) {L : Type (u+1)} [Category.{u} L]
        (F : CostructuredArrow V.op (op T) ⥤ L)
        [∀ {x y} (p : x ⟶ y), IsIso (F.map p)],
        ∃ (M : L) (e : ∀ i, F.obj i ≅ M), ∀ {i j} (p : i ⟶ j), F.map p ≫ (e j).hom = (e i).hom := by
  intro H₁ J₁ D₁
  refine ⟨diagram, fun i => (rep i).π, ?_, ?_, ?_, fun T {_} _ F _ => trivialization T F⟩
  · intro i
    refine ⟨rfl, (rep i).surj, (rep i).ker, ?_, rfl, ?_⟩
    · intro z
      exact (RingHom.congr_fun (rep i).base z).trans
        (congrArg (algebraMap (chart i.1.1).A (rep i).Y.B)
          (RingHom.congr_fun (scalar_id (chart i.1.1)) z))
    · intro x
      exact ((rep i).over x.1 x.2).trans
        (ConcreteCategory.congr_hom (B.scheme.presheaf.map_id (op i.1.1.U)) x.2.val).symm
  · exact fun {i j} t x => ((rep i).transition (rep j) t).choose_spec x.1 x.2
  · exact ⟨fun Y => connected (chain (T := Y.unop))⟩

end Presentation
end Masullo.ADIV.SpecialFibre
