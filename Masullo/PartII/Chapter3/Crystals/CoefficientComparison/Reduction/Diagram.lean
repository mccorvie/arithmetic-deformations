module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Enriched
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Limit
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Crystalline coefficients on the diagram of factorial thickenings

ADIV v1, Corollary 4.1.5, p. 21, and Complete II.3.4.1.4, p. 184.
Keep the actual restrictions of the crystalline sheaf. Its base ring here
is the quotient, with no change of the crystal by a Frobenius pullback.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ModuleCat
open AdicComparison ChartDescent
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

section Limits

variable {I : Type} [SmallCategory I] {A : Type u} [CommRing A]
  {S : CommRingCat.{u}} {R : I → CommRingCat.{u}} {M : ModuleCat.{u} S}
  {N : ∀ i, ModuleCat.{u} (R i)}

/-- Compute a limit from a finite projective lift. The projections are
specified on the whole diagram, even if completeness is only given along
a countable cofinal sequence. -/
theorem limit_of_projective (D : I ⥤ ModuleCat.{u} A)
    (s : A →+* S) (r : ∀ i, A →+* R i) (p : ∀ i, S →+* R i)
    (hp : ∀ i z, p i (s z) = r i z)
    (hf : Module.Finite S M ∧ Module.Projective S M)
    (e : ∀ i, (extendScalars (p i)).obj M ≅ N i)
    (b : ∀ i, D.obj i ≅ (restrictScalars (r i)).obj (N i))
    (h : ∀ {i j} (g : i ⟶ j) (x : M),
      D.map g ((b i).inv ((e i).hom (gen (p i) x))) =
        (b j).inv ((e j).hom (gen (p j) x)))
    (d : ℕ → I) (step : ∀ n, d (n+1) ⟶ d n) (hd : ∀ i, ∃ n, Nonempty (d n ⟶ i))
    (hl : ScalarLimit (A := S) (B := fun n => R (d n)) (fun n => p (d n))) :
    ∃ a : (restrictScalars s).obj M ≅ limit D, ∀ i (x : M),
      (b i).hom (limit.π D i (a.hom x)) = (e i).hom (gen (p i) x) := by
  let V := (restrictScalars s).obj M
  let v (i : I) := (extendRestrictScalarsAdj (p i)).homEquiv M (N i) (e i).hom
  let m (i : I) : V ⟶ D.obj i := ofHom (X := V) (Y := (restrictScalars (r i)).obj (N i))
    { toFun := v i
      map_add' := (v i).hom.map_add
      map_smul' := fun z x => ((v i).hom.map_smul (s z) x).trans
        (congrArg (fun a : R i => a • (show N i from v i x)) (hp i z)) } ≫ (b i).inv
  let c : Cone D :=
    { pt := V
      π :=
        { app := m
          naturality := fun i j g => (Category.id_comp _).trans
            (ModuleCat.hom_ext (LinearMap.ext fun x => (h g x).symm)) } }
  let a := limit.lift D c
  have ha (i : I) (x : V) : (b i).hom (limit.π D i (a x)) = v i x :=
    (congrArg (b i).hom (ConcreteCategory.congr_hom (limit.lift_π c i) x)).trans
      ((b i).inv_hom_id_apply _)
  let t (n : ℕ) (x : N (d (n+1))) : N (d n) :=
    (b (d n)).hom (D.map (step n) ((b (d (n+1))).inv x))
  let L : Lift (A := S) (B := fun n => R (d n)) (fun n => p (d n)) (fun n => N (d n)) t :=
    ⟨M, hf, fun n => e (d n), fun n x =>
      (congrArg (b (d n)).hom (h (step n) x)).trans ((b (d n)).inv_hom_id_apply _)⟩
  have inj : Function.Injective a := by
    intro x y hxy
    exact L.ext hl fun n => (ha (d n) x).symm.trans
      ((congrArg (fun w => (b (d n)).hom (limit.π D (d n) w)) hxy).trans (ha (d n) y))
  have sur : Function.Surjective a := by
    intro y
    have hw {i j} (g : i ⟶ j) : D.map g (limit.π D i y) = limit.π D j y :=
      ConcreteCategory.congr_hom (limit.w D g) y
    obtain ⟨x, hx, _⟩ := L.glue hl (fun n => (b (d n)).hom (limit.π D (d n) y)) (fun n =>
      congrArg (b (d n)).hom ((congrArg (D.map (step n))
        ((b (d (n+1))).hom_inv_id_apply _)).trans (hw (step n))))
    refine ⟨x, Concrete.limit_ext D _ _ fun i => ?_⟩
    obtain ⟨n, ⟨g⟩⟩ := hd i
    have he := (b (d n)).toLinearEquiv.injective ((ha (d n) x).trans (hx n))
    exact (ConcreteCategory.congr_hom (limit.w D g) (a x)).symm.trans
      ((congrArg (D.map g) he).trans (hw g))
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr ⟨inj, sur⟩
  exact ⟨asIso a, ha⟩

end Limits

variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ

/-- The action of a base residue class on a crystalline thickening.
The base open of the thickening need not be the entire spectrum. -/
@[expose] def crystalScalar (T : GlobalCris.Object Sp) : A₀ →+* T.D.B :=
  (algebraMap T.chart.A T.D.B).comp
    (((Sp).S.scheme.presheaf.map (homOfLE (le_top : T.chart.V.1 ≤ ⊤)).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (A₀))).inv.hom)

/-- Crystalline restrictions respect the residue scalars. -/
theorem crystalScalar_map {T U : GlobalCris.Object Sp} (f : T ⟶ U) (z : A₀) :
    f.ring (crystalScalar U z) = crystalScalar T z :=
  (f.base_comm _).trans (congrArg (algebraMap T.chart.A T.D.B)
    (ConcreteCategory.congr_hom ((Sp).S.scheme.presheaf.map_comp
      (homOfLE (le_top : U.chart.V.1 ≤ ⊤)).op (homOfLE f.baseLE).op)
        ((Scheme.ΓSpecIso _).inv z)).symm)

/-- The coefficient presheaf over the residue ring, with its actual
crystalline restriction maps. -/
@[expose] def crystalModules (E : GlobalCris.Crystal Sp) :
    (GlobalCris.Object Sp)ᵒᵖ ⥤ ModuleCat.{u} (A₀) :=
  let L := (GlobalCris.coefficients Sp).obj E
  let V (i : (GlobalCris.Object Sp)ᵒᵖ) :=
    (restrictScalars (crystalScalar i.unop)).obj (L.obj i)
  { obj := V
    map := fun {i j} g => ofHom (X := V i) (Y := V j)
      { toFun := L.presheaf.map g
        map_add' := (L.presheaf.map g).hom.map_add
        map_smul' := fun z x =>
          letI : Module j.unop.D.B (L.obj j) := (L.obj j).isModule
          (L.map_smul g (crystalScalar i.unop z) x).trans
            (congrArg (fun a : j.unop.D.B => a • (show L.obj j from L.map g x))
              (crystalScalar_map g.unop z)) }
    map_id := fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (L.presheaf.map_id i) x)
    map_comp := fun f g => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (L.presheaf.map_comp f g) x) }

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The finite crystalline coefficient
diagram indexed by presentations, simplices and positive factorial orders. -/
@[expose] def factorialDiagram (V : FactorialCharts B) (E : GlobalCris.Crystal Sp) :
    Tower ⥤ ModuleCat.{u} (A₀) :=
  opOp _ ⋙ V.chart.op ⋙ crystalModules E

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Completed crystalline coefficients
for the Čech–Alexander diagram, before taking the chart limit. -/
@[expose] def crystallineLimit (V : FactorialCharts B) (E : GlobalCris.Crystal Sp) :
    Pairs ⥤ ModuleCat.{u} (A₀) :=
  Functor.curry.obj (factorialDiagram V E) ⋙ lim

/-- The linear GB realization is the same coefficient presheaf after
identifying global base sections and lifting the universe. -/
theorem crystalModules_gb {E : GlobalCris.Crystal Sp}
    {D : GlobalCris.TensorTower (GlobalCris.selfEmbedding Sp)}
    (L : GlobalCris.LinearRealization D E) :
    let U := restrictScalars.{u} (Scheme.ΓSpecIso (CommRingCat.of (A₀))).hom.hom
    Nonempty (crystalModules E ⋙ U ⋙ uliftFunctor.{u+1,u} Γ((Sp).S.scheme, ⊤) ≅ L.sheaf.obj) := by
  intro U
  obtain ⟨v, hv, hs⟩ := L.laws.coefficient
  let F := crystalModules E ⋙ U ⋙ uliftFunctor.{u+1,u} Γ((Sp).S.scheme, ⊤)
  let e (T : GlobalCris.Object Sp) : L.sheaf.obj.obj (op T) ≃ₗ[Γ((Sp).S.scheme, ⊤)] F.obj (op T) :=
    { toFun := fun x => ULift.up (v T x)
      invFun := fun y => (v T).symm y.down
      left_inv := (v T).symm_apply_apply
      right_inv := fun y => congrArg ULift.up ((v T).apply_symm_apply y.down)
      map_add' := fun x y => congrArg ULift.up ((v T).map_add x y)
      map_smul' := fun a x => congrArg ULift.up ((hs T a x).trans
        (congrArg (fun b : Γ((Sp).S.scheme, ⊤) =>
          (show (GlobalCris.rings Sp).obj (op T) from
            algebraMap T.chart.A T.D.B ((Sp).S.scheme.presheaf.map (homOfLE le_top).op b)) • v T x)
          ((Scheme.ΓSpecIso (CommRingCat.of (A₀))).hom_inv_id_apply a).symm)) }
  refine ⟨(NatIso.ofComponents (F := L.sheaf.obj) (G := F) (fun i =>
    (e i.unop).toModuleIso) ?_).symm⟩
  intro i j g
  exact ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up (hv _ _ g.unop x))

section First
variable {D : AdicCharts B}
  {M : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (Y : TaylorIdentification D M conn T)
local notation "R" => Functor.op (Functor.op (adicFirst B)) ⋙ D.rings
local notation "ix" i:max => op (op i)

/-- The quotient ring acts on the first adic level through the
identified completed PD envelope. -/
@[expose] def firstScalar (D : AdicCharts B) (i : Pairs) :
    A₀ →+* D.rings.obj (ix ((adicFirst B).obj i)) :=
  (D.fibre i).symm.toRingHom.comp (algebraMap (A₀) (i.1.completedPD i.2.len))

private theorem factorial_base (i : Tower) (z : A₀) :
    factorialScalar D Y.charts i (firstScalar D i.1 z) =
      crystalScalar (Y.charts.chart.obj (op i)) z := by
  obtain ⟨_, _, _, h, _, _⟩ := Y.charts.compatible_iff.mp Y.compatible
  let U := Y.charts.chart.obj (op i)
  have hs : openScalars (G := B.prism) (𝟙 _) U.chart.V.1 z =
      (Sp).S.scheme.presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso _).inv z) := by
    unfold openScalars
    rw [Scheme.Hom.id_appTop, Category.id_comp]
    rfl
  let π := RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)
  refine (congrArg (fun a => Y.charts.identify i (π a))
    ((D.fibre i.1).apply_symm_apply (algebraMap (A₀) (i.1.1.completedPD i.1.2.len) z))).trans ?_
  refine Eq.trans ?_ ((h i z).trans (congrArg (algebraMap U.chart.A U.D.B) hs))
  dsimp only [π]
  rw [RelativeDiagonal.pdProjection_def]
  rfl

private theorem factorial_complete (i : Pairs) :
    let P := factorialTower D Y.charts Y.compatible
    let S := Y.charts.chart.op ⋙ crystallineRings Sp
    let j := fun n : ℕ => (i, OrderDual.toDual n.succPNat)
    ScalarLimit (A := (R).obj (ix i)) (B := fun n => S.obj (ix (j n))) (fun n => P.q (j n)) := by
  intro P S j
  have reduce (a b : (R).obj (ix i)) (m n : ℕ+) (hm : m ≤ n)
      (h : P.q (i, OrderDual.toDual n) a = P.q (i, OrderDual.toDual n) b) :
      P.q (i, OrderDual.toDual m) a = P.q (i, OrderDual.toDual m) b := by
    let t : (i, OrderDual.toDual n) ⟶ (i, OrderDual.toDual m) := (𝟙 _, homOfLE hm)
    have w (x : (R).obj (ix i)) := (RingHom.congr_fun (P.natural t) x).trans
      (congrArg (P.q (i, OrderDual.toDual m)) (ConcreteCategory.congr_hom
        ((R).map_id (ix i)) x))
    exact (w a).symm.trans ((congrArg (S.map t.op.op) h).trans (w b))
  refine ⟨fun n => P.onto (j n), fun a ha => ?_⟩
  have he (m n : ℕ) (hm : m ≤ n) : P.q (j m) (a n) = P.q (j m) (a m) := by
    induction n, hm using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (reduce _ _ _ _ (Nat.succPNat_mono hmn) (ha n)).trans ih
  obtain ⟨z, hz⟩ := P.glue i (fun n => a n.natPred) (fun m n hmn => by
    have h := he m.natPred n.natPred (Nat.sub_le_sub_right hmn 1)
    exact reduce _ _ _ _ (PNat.succPNat_natPred m).ge h)
  refine ⟨z, fun n => hz n.succPNat, fun w hw => P.sep i _ _ fun n => ?_⟩
  have h := hw n.natPred
  exact (reduce _ _ _ _ (PNat.succPNat_natPred n).ge h).trans (hz n).symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The actual first adic coefficient is
the limit of the evaluations of the associated crystal. Every projection
is the evaluation specified by the Taylor identification. -/
theorem first_limit (i : Pairs) :
    ∃ a : (restrictScalars (firstScalar D i)).obj (T.obj (ix i)) ≅
        (crystallineLimit Y.charts Y.crystal).obj i,
      ∀ (n : ℕ+ᵒᵈ) (x : T.obj (ix i)),
        limit.π ((Functor.curry.obj (factorialDiagram Y.charts Y.crystal)).obj i) n (a.hom x) =
          Y.eval (i, n) x := by
  let P := factorialTower D Y.charts Y.compatible
  let S := Y.charts.chart.op ⋙ crystallineRings Sp
  let N := factorialCoefficients Y.charts Y.crystal
  let W := (Functor.curry.obj (factorialDiagram Y.charts Y.crystal)).obj i
  let e (n : ℕ+ᵒᵈ) := (PresheafOfModules.evaluation _ (ix (i, n))).mapIso Y.iso
  refine limit_of_projective (S := (R).obj (ix i)) («R» := fun n => S.obj (ix (i, n)))
    (M := T.obj (ix i)) (N := fun n => N.obj (ix (i, n))) W (firstScalar D i)
    (fun n => crystalScalar (Y.charts.chart.obj (op (i, n)))) (fun n => P.q (i, n))
    (fun n => factorial_base Y (i, n)) (Y.finite.1 _) e (fun _ => Iso.refl _) ?_
    (fun n => OrderDual.toDual n.succPNat) (fun _ => homOfLE (Nat.le_succ _))
    (fun n => ⟨(OrderDual.ofDual n).natPred, ⟨homOfLE (PNat.succPNat_natPred _).ge⟩⟩)
    (factorial_complete Y i)
  intro m n g x
  exact (Y.eval_natural (i := (i, m)) (j := (i, n)) (𝟙 i, g) x).trans
    (congrArg (Y.eval (i, n)) (T.map_id_apply (ix i) x))

/-- The limit identification respects both simplex operators and changes
of presentation. The maps on the left use the first adic stratification. -/
theorem first_limit_natural {i j : Pairs} (g : i ⟶ j) (x : T.obj (ix i)) :
    (crystallineLimit Y.charts Y.crystal).map g ((first_limit Y i).choose.hom x) =
      (first_limit Y j).choose.hom (T.map g.op.op x) := by
  let U := Functor.curry.obj (factorialDiagram Y.charts Y.crystal)
  apply Concrete.limit_ext (U.obj j)
  intro n
  exact (ConcreteCategory.congr_hom (limit.map_π (U.map g) n) _).trans
    ((congrArg ((U.map g).app n) ((first_limit Y i).choose_spec n x)).trans
      ((Y.eval_natural (i := (i, n)) (j := (j, n)) (g, 𝟙 n) x).trans
        ((first_limit Y j).choose_spec n _).symm))

end First
end Masullo.ADIV.CoefficientReduction
