module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Crystal
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Crystalline Opposite ChartDescent ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i)) (SimplexCategory.len (Prod.snd (Prod.fst i)))

section Evaluation

private theorem scalar_surj (U : (Spec (CommRingCat.of (A₀))).Opens) (h : U = ⊤) :
    Function.Surjective (openScalars (G := B.prism) (𝟙 _) U) := by
  subst U
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp, show homOfLE (le_top : (⊤ : (Spec
    (CommRingCat.of (A₀))).Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective


/-- Pulling base sections back along the structural map recovers the original scalars. -/
private theorem base_open (c : GlobalCris.Chart Sp) (z : A₀) :
    algebraMap c.A c.base.R (openScalars (𝟙 _) c.V.1 z) = openScalars B.toBase c.U.1 z := by
  have h := DividedPowerScheme.appLE_comp_specSectionHom B.scheme (botDPRing (A₀))
    (Sp).f c.V.1 c.U.1 c.over
  have hf : (Sp).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  have h' : (algebraMap c.A c.base.R).comp (DividedPowerScheme.specSectionHom
      (botDPRing (A₀)) c.V.1) = openScalars B.toBase c.U.1 := by
    refine h.trans ?_
    rw [hf]
    rfl
  unfold openScalars
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  exact RingHom.congr_fun h' z

private theorem restrict_eq {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    {U V : X.Opens} (h : U = V) (z : R) :
    X.presheaf.map (eqToHom h).op (((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) z) =
      ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) z := by
  subst V
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) _

/-- A morphism evaluating a list at a fixed affine open. -/
structure ListMap (i : Tower) (T : GlobalCris.Object Sp) where
  k : (Env i).object ⟶ T.D.B
  closed : T.chart.U.1 = i.1.1.U
  base : ∀ z : A₀, k.toRingHom ((Env i).structureMap.toRingHom z) =
    algebraMap T.chart.A T.D.B (openScalars (𝟙 _) T.chart.V.1 z)
  coord : ∀ x : Fin (i.1.2.len+1) × i.1.1.V,
    T.D.augmentation (k.toRingHom ((Env i).algebraMap.toRingHom (MvPolynomial.X x))) =
      B.scheme.presheaf.map (eqToHom closed).op x.2.val

private def Presentation.list (P : Presentation B) (i : Tower) :
    ListMap i (P.V.obj (op i)) := ⟨P.π i, P.closed i, P.base i, P.coord i⟩

private theorem ListMap.aug {i : Tower} {T : GlobalCris.Object Sp} (L : ListMap i T)
    (ε : (Env i).object →+* Γ(B.scheme, i.1.1.U))
    (hk : RingHom.ker ε = (Env i).object.ideal)
    (hp : ε.comp (Env i).algebraMap.toRingHom =
      MvPolynomial.eval₂Hom (openScalars B.toBase i.1.1.U) (fun v => v.2.val)) :
    T.D.augmentation.toRingHom.comp L.k.toRingHom =
      (B.scheme.presheaf.map (eqToHom L.closed).op).hom.comp ε := by
  apply FactorialCharts.augmentation_ext (Env i)
  · exact fun _ hx => T.D.ker_eq.ge (L.k.isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hx))
  · exact fun _ hx => RingHom.mem_ker.mpr ((congrArg (B.scheme.presheaf.map
      (eqToHom L.closed).op).hom (RingHom.mem_ker.mp (hk.ge hx))).trans (map_zero _))
  · let r := (B.scheme.presheaf.map (eqToHom L.closed).op).hom
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz := (congrArg T.D.augmentation (L.base z)).trans
        ((T.D.augmentation.commutes _).trans (base_open T.chart z))
      rw [← (Env i).algebraMap_comp] at hz
      exact hz.trans ((restrict_eq B.toBase L.closed z).symm.trans (congrArg r
        ((RingHom.congr_fun hp (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _))).symm)
    · intro v
      exact (L.coord v).trans (congrArg r
        ((RingHom.congr_fun hp (MvPolynomial.X v)).trans (MvPolynomial.eval₂Hom_X' _ _ _))).symm

private theorem Presentation.ideal (P : Presentation B) (i : Tower) :
    (P.V.obj (op i)).D.B.ideal = (Env i).object.ideal.map (P.π i).toRingHom := by
  obtain ⟨ε, _, hk, hp⟩ := i.1.1.pdEnvelope_residue i.1.2.len
  have h := (P.list i).aug ε hk hp
  let r := B.scheme.presheaf.map (eqToHom (P.closed i)).op
  have hr : Function.Injective r.hom :=
    (B.scheme.presheaf.mapIso (eqToIso (P.closed i)).op).commRingCatIsoToRingEquiv.injective
  refine le_antisymm ?_ (P.π i).isDPMorphism.ideal_comp
  intro b hb
  obtain ⟨x, rfl⟩ := P.surj i b
  have hx : ε x = 0 := hr (((RingHom.congr_fun h x).symm.trans
    (RingHom.mem_ker.mp ((P.V.obj (op i)).D.ker_eq.ge hb))).trans (map_zero r.hom).symm)
  exact Ideal.mem_map_of_mem _ (hk.le (RingHom.mem_ker.mpr hx))

/-- Factor a bounded list through the quotient diagram. -/
theorem Presentation.factor (P : Presentation B) {i : Tower} {T : GlobalCris.Object Sp}
    (L : ListMap i T)
    (hl : (pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val ≤
      RingHom.ker L.k.toRingHom) :
    ∃ f : T ⟶ P.V.obj (op i), f.ring.comp (P.π i).toRingHom = L.k.toRingHom := by
  let q := (P.π i).toRingHom.liftOfSurjective (P.surj i)
    ⟨L.k.toRingHom, (P.ker i).le.trans hl⟩
  have hq : q.comp (P.π i).toRingHom = L.k.toRingHom :=
    RingHom.liftOfSurjective_comp _ _ _
  have h : T.chart.U.1 ≤ (P.V.obj (op i)).chart.U.1 := L.closed.le.trans (P.closed i).ge
  have hv : T.chart.V.1 ≤ (P.V.obj (op i)).chart.V.1 := le_top.trans (P.top i).ge
  refine ⟨⟨hv, h, q, DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ (P.ideal i)
    (P.π i).isDPMorphism (hq.symm ▸ L.k.isDPMorphism), ?_, ?_⟩, hq⟩
  · intro a
    obtain ⟨z, rfl⟩ := scalar_surj (B := B) _ (P.top i) a
    exact (congrArg q (P.base i z).symm).trans ((RingHom.congr_fun hq _).trans
      ((L.base z).trans (congrArg (algebraMap T.chart.A T.D.B)
        (scalar_res (G := B.prism) hv z).symm)))
  · intro b
    obtain ⟨x, rfl⟩ := P.surj i b
    obtain ⟨ε, _, hk, hp⟩ := i.1.1.pdEnvelope_residue i.1.2.len
    have he := RingHom.congr_fun ((P.list i).aug ε hk hp) x
    exact (congrArg T.D.augmentation (RingHom.congr_fun hq x)).trans
      ((RingHom.congr_fun (L.aug ε hk hp) x).trans
        ((ConcreteCategory.congr_hom (B.scheme.presheaf.map_comp
          (eqToHom (P.closed i)).op (homOfLE h).op) (ε x)).trans
          (congrArg (B.scheme.presheaf.map (homOfLE h).op) he.symm)))

private theorem compose_extension {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    {q : R →+* S} (r : S →+* T) (e : (extendScalars q).obj M ≅ N)
    (v : N ⟶ (restrictScalars r).obj L)
    (hv : IsIso (((extendRestrictScalarsAdj r).homEquiv _ _).symm v)) :
    ∃ g : (extendScalars (r.comp q)).obj M ≅ L,
      ∀ x : M, onGen (r.comp q) g x = v (onGen q e x) := by
  let adj := (extendRestrictScalarsAdj r).homEquiv N L
  obtain ⟨a, ha⟩ := comp_iso q r _ rfl e
  exact ⟨a ≪≫ asIso (adj.symm v), fun x =>
    (congrArg (adj.symm v) (ha x)).trans
      (congrArg (fun k => k (e.hom (gen q x))) (adj.apply_symm_apply v))⟩

/-- Change the evaluation of a crystal by an arrow of thickenings. -/
theorem crystal_change {H : GlobalCris.Situation.{u}} (E : GlobalCris.Crystal H)
    {X Y : GlobalCris.Object H} (f : X ⟶ Y)
    {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {q : R →+* Y.D.B}
    (e : (extendScalars q).obj M ≅ ((GlobalCris.coefficients H).obj E).obj (op Y)) :
    let L := (GlobalCris.coefficients H).obj E
    ∃ g : (extendScalars (f.ring.comp q)).obj M ≅ L.obj (op X),
      ∀ x : M, onGen (R := R) (S := X.D.B) (f.ring.comp q) g x = L.map f.op (onGen (R := R) (S := Y.D.B) q e x) := by
  intro L
  exact compose_extension (R := R) (S := Y.D.B) (T := X.D.B) (N := L.obj (op Y)) (L := L.obj (op X)) f.ring e
    (L.map f.op) ((GlobalCris.coefficients_isCrystal E).2 f)

end Evaluation

section Factorial

/-- The map from the discrete PD envelope to a specified factorial chart. -/
private def quotientMap (V : FactorialCharts B) (i : Tower) :
    (Env i).object →+* (V.chart.obj (op i)).D.B :=
  (V.identify i).toRingHom.comp (Ideal.Quotient.mk
    ((pdSystem (Env i).object.dividedPowers).level (OrderDual.ofDual i.2).val))

private theorem quotientMap_proj (V : FactorialCharts B) (i : Tower) (x : (Env i).object) :
    V.identify i (RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)
      ((pdSystem (Env i).object.dividedPowers).of x)) = quotientMap V i x := by
  rw [RelativeDiagonal.pdProjection_def]
  rfl

private theorem quotientMap_natural (V : FactorialCharts B) (hV : V.Compatible)
    {i j : Tower} (t : i ⟶ j) (x : (Env i).object) :
    (V.chart.map t.op).ring (quotientMap V i x) = quotientMap V j
      ((DiagonalChart.pdMap_exists (leOfHom t.1.1) t.1.2).exists.choose x) := by
  obtain ⟨_, _, _, _, _, hn⟩ := V.compatible_iff.mp hV
  have h := RingHom.congr_fun (hn t) ((pdSystem (Env i).object.dividedPowers).of x)
  rw [← quotientMap_proj, ← quotientMap_proj]
  rw [RelativeDiagonal.pdProjection_def, RelativeDiagonal.pdProjection_def] at h ⊢
  exact h

private theorem Presentation.arrows (P : Presentation B) (V : FactorialCharts B) (hV : V.Compatible) :
    ∃ f : ∀ i, V.chart.obj (op i) ⟶ P.V.obj (op i),
      (∀ i x, (f i).ring ((P.π i).toRingHom x) = quotientMap V i x) ∧
      ∀ {i j : Tower} (t : i ⟶ j), V.chart.map t.op ≫ f i = f j ≫ P.V.map t.op := by
  obtain ⟨hd, _, hu, hb, hx, _⟩ := V.compatible_iff.mp hV
  have h (i : Tower) : ∃ f : V.chart.obj (op i) ⟶ P.V.obj (op i),
      f.ring.comp (P.π i).toRingHom = quotientMap V i := by
    have hp : (Env i).object.dividedPowers.IsDPMorphism
        (V.chart.obj (op i)).D.B.dividedPowers (quotientMap V i) :=
      (hd i).comp _ (RelativeDiagonal.factorialPDBase_powers i.1.1 i.1.2 (OrderDual.ofDual i.2))
    refine P.factor (i := i) ⟨.mk' hp, hu i, hb i, hx i⟩ ?_
    intro x h
    exact RingHom.mem_ker.mpr ((congrArg (V.identify i)
      (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans (map_zero _))
  choose f hf using h
  refine ⟨f, fun i => RingHom.congr_fun (hf i), ?_⟩
  intro i j t
  apply GlobalCris.Hom.ext
  refine RingHom.ext fun z => ?_
  obtain ⟨x, rfl⟩ := P.surj i z
  exact (congrArg (V.chart.map t.op).ring (RingHom.congr_fun (hf i) x)).trans
    ((quotientMap_natural V hV t x).trans ((RingHom.congr_fun (hf j) _).symm.trans
      (congrArg (f j).ring (RingHom.congr_fun (P.natural t) x).symm)))

private theorem Presentation.project (P : Presentation B) (i : Tower)
    (x : i.1.1.completedEnvelope i.1.2.len B.normalization) :
    ∃ y : i.1.1.envelope i.1.2.len B.normalization,
      P.scalar i ((Scheme.ΓSpecIso _).inv
        (i.1.1.project i.1.2.len B.normalization 1 (OrderDual.ofDual i.2) x)) =
        (P.π i).toRingHom (i.1.1.reduction i.1.2.len B.normalization y) ∧
      RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)
        (i.1.1.completedReduction i.1.2.len B.normalization x) =
        Ideal.Quotient.mk _ (i.1.1.reduction i.1.2.len B.normalization y) := by
  let n := OrderDual.ofDual i.2
  let m := max (1 : ℕ+).natPred n.natPred
  let A := i.1.1.precisionSystem i.1.2.len B.normalization
  let x' : A.limit := x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x'.val n.val)
  have hm : m ≤ n.val := max_le (Nat.zero_le _) (Nat.sub_le _ _)
  have he : x'.val m = Ideal.Quotient.mk (A.level m) y := by
    rw [← A.compat x' hm, ← hy, Ideal.Quotient.factor_mk]
  refine ⟨y, ?_, ?_⟩
  · have proj : i.1.1.project i.1.2.len B.normalization 1 n x =
        Ideal.Quotient.mk (i.1.1.precisionIdeal i.1.2.len B.normalization 1 n) y := by
      let h₁ : (1 : ℕ+) ≤ m.succPNat :=
        (PNat.succPNat_natPred 1) ▸ Nat.succPNat_mono (le_max_left _ _)
      let h₂ : n ≤ m.succPNat :=
        (PNat.succPNat_natPred n) ▸ Nat.succPNat_mono (le_max_right _ _)
      exact congrArg (Ideal.Quotient.factor
        (i.1.1.precisionIdeal_le i.1.2.len B.normalization h₁ h₂)) he
    exact (congrArg (fun z => P.scalar i ((Scheme.ΓSpecIso _).inv z)) proj).trans
      (P.scalar_apply i y)
  · rw [RelativeDiagonal.pdProjection_def]
    change Ideal.quotientMap _ _
      (i.1.1.precision_le_pd i.1.2.len B.normalization n.val) (x'.val n.val) = _
    rw [← hy]
    rfl


/-- Paper: Complete Theorem II.3.4.1.3, p. 182. At every factorial quotient the reduced crystal
is obtained from the finite-precision values of F. On completed sections the
scalar map is the projection of the completed PD reduction. -/
structure Reduction (F : Bundle) (E : GlobalCris.Crystal Sp) (V : FactorialCharts B) where
  q : ∀ i : Tower, (site i).sections →+* (V.chart.obj (op i)).D.B
  project : ∀ i x, q i ((Scheme.ΓSpecIso _).inv (i.1.1.project i.1.2.len B.normalization
    1 (OrderDual.ofDual i.2) x)) = V.identify i (RelativeDiagonal.pdProjection i.1.1 i.1.2
      (OrderDual.ofDual i.2) (i.1.1.completedReduction i.1.2.len B.normalization x))
  e : ∀ i : Tower, (extendScalars (R := (site i).sections)
    (S := (V.chart.obj (op i)).D.B) (q i)).obj (F.obj.obj (op (site i))) ≅
      ((GlobalCris.coefficients Sp).obj E).obj (op (V.chart.obj (op i)))
  natural : ∀ {i j : Tower} (t : i ⟶ j) x,
    ((GlobalCris.coefficients Sp).obj E).map (V.chart.map t.op).op (onGen (R := (site i).sections) (S := (V.chart.obj (op i)).D.B) (q i) (e i) x) =
      onGen (R := (site j).sections) (S := (V.chart.obj (op j)).D.B) (q j) (e j) (F.obj.map (siteMap t).op x)

/-- The evaluation is compatible with any choice of factorial charts. -/
theorem Evaluation.restrict {P : Presentation B} {F : Bundle} {E : GlobalCris.Crystal Sp}
    (A : Evaluation P F E) (V : FactorialCharts B) (hV : V.Compatible) :
    Nonempty (Reduction F E V) := by
  obtain ⟨f, hf, ht⟩ := P.arrows V hV
  choose e he using fun i => crystal_change E (f i) (R := (site i).sections) (q := P.scalar i)
    (M := F.obj.obj (op (site i))) (A.e i)
  refine ⟨⟨fun i => (f i).ring.comp (P.scalar i), ?_, e, ?_⟩⟩
  · intro i x
    obtain ⟨y, hy, hz⟩ := P.project i x
    exact (congrArg (f i).ring hy).trans ((hf i _).trans (congrArg (V.identify i) hz.symm))
  · intro i j t x
    let L := (GlobalCris.coefficients Sp).obj E
    let y := onGen (R := (site i).sections) (S := (P.V.obj (op i)).D.B) (P.scalar i) (A.e i) x
    exact (congrArg (L.map (V.chart.map t.op).op) (he i x)).trans
      ((L.map_comp_apply (f i).op (V.chart.map t.op).op y).symm.trans
        ((L.congr_map_apply (congrArg Quiver.Hom.op (ht t)) y).trans
          ((L.map_comp_apply (P.V.map t.op).op (f j).op y).trans
            ((congrArg (L.map (f j).op) (A.natural t x)).trans (he j _).symm))))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A single finite projective crystalline
coefficient realizes the reduction on every compatible factorial diagram,
independently of any adic realization. -/
theorem reduction_exists (hc : B.prism.IsICrystalline) (F : Bundle) :
    ∃ E : GlobalCris.Crystal Sp, FiniteCrystal E ∧
      ∀ V : FactorialCharts B, V.Compatible → Nonempty (Reduction F E V) := by
  obtain ⟨_, E, hE, ⟨A⟩⟩ := crystal_exists hc F
  exact ⟨E, hE, A.restrict⟩

end Factorial
end Masullo.ADIV.FibreConnection
