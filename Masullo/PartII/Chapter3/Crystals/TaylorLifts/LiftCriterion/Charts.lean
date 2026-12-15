module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts
import Masullo.PartII.Chapter3.Crystals.SpecialFibre.Helpers
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4 and Corollary 4.1.6, pp. 20–21.
The factorial presentations in two Taylor witnesses can differ. Compare
each with the initial diagram of universal lists, keeping track of the
ring map on every thickening. -/

noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
universe u

namespace FactorialCharts
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "J" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i))
  (SimplexCategory.len (Prod.snd (Prod.fst i)))
local notation "A₀" => B.ring ⧸ B.prism.I

section Scalars

private theorem scalar_restrict {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A₀)))
    {U V : X.Opens} (h : V ≤ U) (z : A₀) :
    X.presheaf.map (homOfLE h).op (openScalars (G := B.prism) f U z) =
      openScalars (G := B.prism) f V z := by
  have eq : ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    simp only [Category.assoc, ← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom eq z

private theorem scalar_onto (U : (Sp).S.scheme.Opens) (hu : U = ⊤) :
    Function.Surjective (openScalars (G := B.prism) (𝟙 _) U) := by
  subst U
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  change Function.Surjective (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of (A₀))).inv ≫
    (Spec (CommRingCat.of (A₀))).presheaf.map (𝟙 (op ⊤))))
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective

private theorem scalar_over (c : GlobalCris.Chart Sp) (z : A₀) :
    algebraMap c.A c.base.R (openScalars (G := B.prism) (𝟙 _) c.V.1 z) =
      openScalars B.toBase c.U.1 z := by
  have e : openScalars (G := B.prism) (𝟙 _) c.V.1 =
      DividedPowerScheme.specSectionHom (botDPRing (A₀)) c.V.1 := by
    unfold openScalars
    rw [Scheme.Hom.id_appTop, Category.id_comp]
    rfl
  rw [e]
  refine (RingHom.congr_fun (DividedPowerScheme.appLE_comp_specSectionHom B.scheme
    (botDPRing (A₀)) (Sp).f c.V.1 c.U.1 c.over) z).trans ?_
  have hf : (Sp).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  rw [hf]
  rfl

end Scalars

/-- A presentation of a single thickening by the given polynomial envelope. -/
private structure Point (i : J) (T : GlobalCris.Object Sp) where
  π : (Env i).object ⟶ T.D.B
  top : T.chart.V.1 = ⊤
  onto : Function.Surjective π.toRingHom
  ker : RingHom.ker π.toRingHom = (pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val
  base (z : A₀) : π.toRingHom ((Env i).structureMap.toRingHom z) =
    algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)
  open_eq : T.chart.U.1 = i.1.1.U
  aug (x : Fin (i.1.2.len+1) × i.1.1.V) :
    T.D.augmentation (π.toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X x))) =
      B.scheme.presheaf.map (eqToHom open_eq).op x.2.val

namespace Point
variable {i : (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ}
  {T U : GlobalCris.Object (specialFibreSituation B)} (P : Point i T) (Q : Point i U)

private def coord (x : Fin (i.1.2.len+1) × i.1.1.V) : T.D.B :=
  P.π.toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X x))

/-- The augmentation is forced on the entire envelope, including divided powers. -/
private theorem residue (ε : (Env i).object →+* Γ(B.scheme, i.1.1.U))
    (hk : RingHom.ker ε = (Env i).object.ideal)
    (he : ε.comp (Env i).algebraMap.toRingHom =
      MvPolynomial.eval₂Hom (openScalars B.toBase i.1.1.U) (fun v => v.2.val)) :
    T.D.augmentation.toRingHom.comp P.π.toRingHom =
      (B.scheme.presheaf.map (eqToHom P.open_eq).op).hom.comp ε := by
  let r := (B.scheme.presheaf.map (eqToHom P.open_eq).op).hom
  apply augmentation_ext (Env i)
  · intro x hx
    exact RingHom.mem_ker.mpr (RingHom.mem_ker.mp (T.D.ker_eq.ge
      (P.π.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hx))))
  · intro x hx
    exact RingHom.mem_ker.mpr ((congrArg r (RingHom.mem_ker.mp (hk.ge hx))).trans (map_zero r))
  · apply MvPolynomial.ringHom_ext
    · intro z
      have h := (congrArg T.D.augmentation (P.base z)).trans
        ((T.D.augmentation.commutes _).trans (scalar_over T.chart z))
      rw [← (Env i).algebraMap_comp] at h
      exact h.trans ((scalar_restrict B.toBase P.open_eq.le z).symm.trans
        (congrArg r ((RingHom.congr_fun he (MvPolynomial.C z)).trans
          (MvPolynomial.eval₂Hom_C _ _ _))).symm)
    · intro x
      exact (P.aug x).trans (congrArg r ((RingHom.congr_fun he (MvPolynomial.X x)).trans
        (MvPolynomial.eval₂Hom_X' _ _ _))).symm

private theorem ker_transport {X : Scheme.{u}} {V W : X.Opens} (h : V = W)
    {R : Type u} [CommRing R] (ε : R →+* Γ(X, W)) :
    RingHom.ker ((X.presheaf.map (eqToHom h).op).hom.comp ε) = RingHom.ker ε := by
  subst V
  rw [eqToHom_refl, op_id, X.presheaf.map_id]
  rfl

private theorem ideal : T.D.B.ideal = (Env i).object.ideal.map P.π.toRingHom := by
  obtain ⟨ε, _, hk, he⟩ := DiagonalChart.pdEnvelope_residue i.1.1 i.1.2.len
  have eq : T.D.B.ideal.comap P.π.toRingHom = (Env i).object.ideal := by
    refine ((congrArg (Ideal.comap P.π.toRingHom) T.D.ker_eq.symm).trans
      (RingHom.comap_ker _ _)).trans (Eq.trans ?_ hk)
    rw [P.residue ε hk he]
    exact ker_transport P.open_eq ε
  exact (Ideal.map_comap_of_surjective _ P.onto _).symm.trans (congrArg (Ideal.map _) eq)

/-- The common quotient induces a morphism of thickenings in the opposite direction. -/
private theorem comparison : ∃ f : U ⟶ T, f.ring.comp P.π.toRingHom = Q.π.toRingHom := by
  have hk := P.ker.trans Q.ker.symm
  let p := Ideal.Quotient.lift _ Q.π.toRingHom
    (fun x hx => RingHom.mem_ker.mp (hk.le hx))
  let e := RingHom.quotientKerEquivOfSurjective P.onto
  let q := p.comp e.symm.toRingHom
  have hq : q.comp P.π.toRingHom = Q.π.toRingHom := by
    apply RingHom.ext
    intro x
    have hx : e (Ideal.Quotient.mk _ x) = P.π.toRingHom x :=
      RingHom.quotientKerEquivOfSurjective_apply_mk P.onto x
    exact congrArg p (e.symm_apply_eq.mpr hx.symm)
  have hd := DividedPowers.IsDPMorphism.of_comp _ _ U.D.B.dividedPowers _ q P.ideal
    P.π.isDPMorphism (by rw [hq]; exact Q.π.isDPMorphism)
  have hv := (Q.top.trans P.top.symm).le
  have hu := (Q.open_eq.trans P.open_eq.symm).le
  refine ⟨⟨hv, hu, q, hd, ?_, ?_⟩, hq⟩
  · intro a
    obtain ⟨z, rfl⟩ := scalar_onto _ P.top a
    exact (congrArg q (P.base z)).symm.trans
      ((RingHom.congr_fun hq _).trans ((Q.base z).trans
        (congrArg (algebraMap U.chart.A U.D.B)
          (scalar_restrict (B := B) (𝟙 _) hv z).symm)))
  · intro b
    obtain ⟨x, rfl⟩ := P.onto b
    obtain ⟨ε, _, hε, he⟩ := DiagonalChart.pdEnvelope_residue i.1.1 i.1.2.len
    refine (congrArg U.D.augmentation (RingHom.congr_fun hq x)).trans
      ((RingHom.congr_fun (Q.residue ε hε he) x).trans ?_)
    refine Eq.trans ?_ (congrArg (B.scheme.presheaf.map (homOfLE hu).op)
      (RingHom.congr_fun (P.residue ε hε he) x)).symm
    exact ConcreteCategory.congr_hom (B.scheme.presheaf.map_comp (eqToHom P.open_eq).op
      (homOfLE hu).op) (ε x)

private def arrow : U ⟶ T := (P.comparison Q).choose

private theorem arrow_π (x : (Env i).object) : (P.arrow Q).ring (P.π.toRingHom x) = Q.π.toRingHom x :=
  RingHom.congr_fun (P.comparison Q).choose_spec x

private theorem arrow_inv : P.arrow Q ≫ Q.arrow P = 𝟙 U := by
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro b
  obtain ⟨x, rfl⟩ := Q.onto b
  exact (congrArg (P.arrow Q).ring (Q.arrow_π P x)).trans (P.arrow_π Q x)

/-- Uniqueness on coordinates will give naturality for every map of the diagram. -/
private theorem ext {X : GlobalCris.Object Sp} {f g : X ⟶ T}
    (h : ∀ x, f.ring (P.coord x) = g.ring (P.coord x)) : f = g := by
  let a := P.π ≫ (DividedPowers.DPMorphism.mk' f.pd : T.D.B ⟶ X.D.B)
  let b := P.π ≫ (DividedPowers.DPMorphism.mk' g.pd : T.D.B ⟶ X.D.B)
  have hb : a.toRingHom.comp (Env i).structureMap.toRingHom =
      b.toRingHom.comp (Env i).structureMap.toRingHom := by
    apply RingHom.ext
    intro z
    exact (congrArg f.ring (P.base z)).trans ((f.base_comm _).trans
      ((g.base_comm _).symm.trans (congrArg g.ring (P.base z)).symm))
  have hab : a = b := by
    apply envelopeHom_ext (Env i) X.D.B
    · exact DividedPowers.DPMorphism.ext (funext fun z => RingHom.congr_fun hb z)
    · apply MvPolynomial.ringHom_ext
      · rw [← (Env i).algebraMap_comp] at hb
        exact fun z => RingHom.congr_fun hb z
      · exact h
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := P.onto x
  exact congrArg (fun k => k.toRingHom z) hab

end Point

section Diagrams

private structure Presentation (V : (J)ᵒᵖ ⥤ GlobalCris.Object Sp) where
  pt (i : J) : Point i (V.obj (op i))
  natural {i j : J} (t : i ⟶ j) (x : Fin (i.1.2.len+1) × i.1.1.V) :
    let h : i.1.1.Refines j.1.1 := leOfHom t.1.1
    (V.map t.op).ring ((pt i).coord x) = (pt j).coord (t.1.2.toOrderHom x.1,
      ⟨B.scheme.presheaf.map (homOfLE h.subset).op x.2.val, h.members _ x.2.property⟩)

private def compare {V W : (J)ᵒᵖ ⥤ GlobalCris.Object Sp}
    (P : Presentation V) (Q : Presentation W) : W ≅ V := by
  refine NatIso.ofComponents (fun i =>
    ⟨(P.pt i.unop).arrow (Q.pt i.unop), (Q.pt i.unop).arrow (P.pt i.unop),
      Point.arrow_inv _ _, Point.arrow_inv _ _⟩) ?_
  intro j i t
  apply (P.pt i.unop).ext
  intro x
  exact (congrArg (W.map t).ring ((P.pt i.unop).arrow_π (Q.pt i.unop) _)).trans
    ((Q.natural t.unop x).trans
      ((congrArg ((P.pt j.unop).arrow (Q.pt j.unop)).ring (P.natural t.unop x)).trans
        ((P.pt j.unop).arrow_π (Q.pt j.unop) _)).symm)

private def quotient (i : J) :
    (Env i).object →+* RelativeDiagonal.factorialPDBase i.1.1 i.1.2 (OrderDual.ofDual i.2) :=
  Ideal.Quotient.mk ((pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val)

private theorem projection_of (i : J) (x : (Env i).object) :
    RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)
      ((pdSystem (Env i).object.dividedPowers).of x) = quotient i x := by
  rw [RelativeDiagonal.pdProjection_def]
  rfl

private def point (V : FactorialCharts B) (hV : V.Compatible) (i : J) :
    Point i (V.chart.obj (op i)) := by
  have h := V.compatible_iff.mp hV
  let q := (V.identify i).toRingHom.comp (quotient i)
  have hd : (Env i).object.dividedPowers.IsDPMorphism (V.chart.obj (op i)).D.B.dividedPowers q :=
    (h.1 i).comp _ (RelativeDiagonal.factorialPDBase_powers _ _ _)
  refine ⟨.mk' hd, h.2.1 i, (V.identify i).surjective.comp Ideal.Quotient.mk_surjective,
    ?_, h.2.2.choose_spec.1 i, h.2.2.choose i, h.2.2.choose_spec.2.1 i⟩
  refine Eq.trans ?_ (Ideal.mk_ker (I := (pdSystem (Env i).object.dividedPowers).level
    (OrderDual.ofDual i.2).val))
  ext x
  show V.identify i (quotient i x) = 0 ↔ quotient i x = 0
  exact ⟨fun h => (V.identify i).injective (h.trans (map_zero _).symm),
    fun h => (congrArg (V.identify i) h).trans (map_zero _)⟩

/-- Pass from the completed substitution in compatibility to the actual
images of the coordinate lists at each finite order. -/
private def ofCompatible (V : FactorialCharts B) (hV : V.Compatible) : Presentation V.chart := by
  refine ⟨point V hV, ?_⟩
  intro i j t x
  let g : i.1.1.Refines j.1.1 := leOfHom t.1.1
  let k := (DiagonalChart.pdMap_exists g t.1.2).exists.choose
  let y := (Env i).algebraMap.toRingHom (MvPolynomial.X x)
  have hx : k y = (Env j).algebraMap.toRingHom (MvPolynomial.X (t.1.2.toOrderHom x.1,
      ⟨B.scheme.presheaf.map (homOfLE g.subset).op x.2.val, g.members _ x.2.property⟩)) :=
    (RingHom.congr_fun (DiagonalChart.pdMap_exists g t.1.2).exists.choose_spec.2
      (MvPolynomial.X x)).trans (congrArg (Env j).algebraMap.toRingHom (MvPolynomial.rename_X _ _))
  have hn := (V.compatible_iff.mp hV).2.2.choose_spec.2.2 t
  have hm : DiagonalChart.completedPDMap g t.1.2 ((pdSystem (Env i).object.dividedPowers).of y) =
      (pdSystem (Env j).object.dividedPowers).of (k y) :=
    pdMap_of (DiagonalChart.pdMap_exists g t.1.2).exists.choose_spec.1 y
  exact (congrArg (fun z => (V.chart.map t.op).ring (V.identify i z))
    (projection_of i y).symm).trans ((RingHom.congr_fun hn _).trans
      ((congrArg (fun z => V.identify j
          (RelativeDiagonal.pdProjection j.1.1 j.1.2 (OrderDual.ofDual j.2) z)) hm).trans
        (congrArg (V.identify j) ((projection_of j _).trans (congrArg (quotient j) hx)))))

end Diagrams

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Every compatible choice of the factorial
charts presents the same crystalline basis as the universal lists of lifts. -/
public theorem initial (V : FactorialCharts B) (hV : V.Compatible) : V.chart.op.Initial := by
  obtain ⟨W, π, hπ, hmap, hi, _⟩ := SpecialFibre.presentation B
  let Q : Presentation (B := B) W :=
    ⟨fun i => ⟨π i, (hπ i).1, (hπ i).2.1, (hπ i).2.2.1, (hπ i).2.2.2.1,
      (hπ i).2.2.2.2.choose, (hπ i).2.2.2.2.choose_spec⟩, fun {_ _} t => hmap t⟩
  exact (Functor.initial_natIso_iff (NatIso.op (compare Q (ofCompatible V hV)))).mp hi

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. Changing the factorial presentation gives
a natural isomorphism of thickenings inducing the prescribed ring identifications. -/
public theorem comparison_iso (V W : FactorialCharts B) (hV : V.Compatible) (hW : W.Compatible) :
    ∃ e : W.chart ≅ V.chart, ∀ i : J, ∀ x,
      (e.hom.app (op i)).ring (V.identify i x) = W.identify i x := by
  refine ⟨compare (ofCompatible V hV) (ofCompatible W hW), fun i x => ?_⟩
  have hs : Function.Surjective (quotient i) := Ideal.Quotient.mk_surjective
  obtain ⟨y, rfl⟩ := hs x
  exact (point V hV i).arrow_π (point W hW i) y

end FactorialCharts
end Masullo.ADIV
