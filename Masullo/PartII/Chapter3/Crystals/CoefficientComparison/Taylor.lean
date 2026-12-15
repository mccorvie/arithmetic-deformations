module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence

/-! Identify the first level in any adic realization using the same reduced crystal. -/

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

section Adic

variable (D : AdicCharts B)
local notation "Sys" => ObjectProperty.FullSubcategory (FiniteCartesian D.rings)
local notation "firstRings" => (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings)


private theorem first_finite (S : Sys) : FiniteCartesian (firstRings) ((firstLevel D).obj S) := by
  refine ⟨fun _ => S.property.1 _, fun {_ _} g => ?_⟩
  change IsIso (chartPullback (firstRings)
    ((PresheafOfModules.pushforward₀OfCommRingCat (adicFirst B).op D.rings).obj S.obj) g)
  rw [chartPullback_pushforward₀ D.rings (adicFirst B).op S.obj g]
  exact S.property.2 _

private theorem first_eval (F : Bundle) (e : Sys ≌ Bundle) (he : IsAdicRealization D e.functor) :
    let T := (e.inverse ⋙ firstLevel D).obj F
    ∃ q : ∀ i : Tower, D.rings.obj (op (op ((adicFirst B).obj i.1))) →+* (site i).sections,
      (∀ i x, q i (D.project ((adicFirst B).obj i.1) x) =
        (Scheme.ΓSpecIso _).inv (i.1.1.project i.1.2.len B.normalization
          1 (OrderDual.ofDual i.2) x)) ∧
      ∃ b : ∀ i : Tower, (extendScalars (q i)).obj (T.obj (op (op i.1))) ≅
        F.obj.obj (op (site i)), ∀ {i j : Tower} (t : i ⟶ j) x,
          F.obj.map (siteMap t).op (onGen (R := D.rings.obj (op (op ((adicFirst B).obj i.1)))) (S := (site i).sections) (q i) (b i) x) =
            onGen (R := D.rings.obj (op (op ((adicFirst B).obj j.1)))) (S := (site j).sections) (q j) (b j) (T.map t.1.op.op x) := by
  intro T
  obtain ⟨q, hq, a, ha, _⟩ := (isAdicRealization_iff D _).mp he
  let S := e.inverse.obj F
  let c := (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).ι.mapIso (e.counitIso.app F)
  refine ⟨fun i => q (index i), fun i => hq (index i), fun i => a S (index i) ≪≫
    (PresheafOfModules.evaluation _ (op (site i))).mapIso c, ?_⟩
  intro i j t x
  exact (PresheafOfModules.naturality_apply c.hom (siteMap t).op
    (onGen (R := D.rings.obj (op (op ((adicFirst B).obj i.1)))) (S := (site i).sections) (q (index i)) (a S (index i)) x)).symm.trans (congrArg (c.hom.app (op (site j)))
      (ha S (i := index i) (j := index j) (siteMap t) x))

private theorem gen_comp {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {M : ModuleCat.{u} R₁} {N : ModuleCat.{u} R₂} {L : ModuleCat.{u} R₃}
    (p : R₁ →+* R₂) (q : R₂ →+* R₃) (r : R₁ →+* R₃) (hr : q.comp p = r)
    (a : (extendScalars p).obj M ≅ N) (b : (extendScalars q).obj N ≅ L) :
    ∃ c : (extendScalars r).obj M ≅ L, ∀ x : M,
      ((extendRestrictScalarsAdj r).homEquiv _ _ c.hom) x = onGen q b (onGen p a x) := by
  obtain ⟨e, he⟩ := comp_iso p q r hr a
  exact ⟨e ≪≫ b, fun x => congrArg b.hom (he x)⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Once the connection is identified with
the common crystal, every adic realization has this Taylor fibre. -/
theorem Reduction.taylor {E : GlobalCris.Crystal Sp} {F : Bundle} {V : FactorialCharts B}
    (a : Reduction F E V) (hV : V.Compatible)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (assoc : GlobalCris.Association E M conn)
    (e : Sys ≌ Bundle) (he : IsAdicRealization D e.functor) :
    IsTaylorFibre D M conn ((e.inverse ⋙ firstLevel D).obj F) := by
  let T := (e.inverse ⋙ firstLevel D).obj F
  obtain ⟨p, hp, b, hb⟩ := first_eval D F e he
  let r := fun i : Tower => (V.identify i).toRingHom.comp
    ((RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)).comp (D.fibre i.1).toRingHom)
  have hr (i : Tower) : (a.q i).comp (p i) = r i := by
    refine RingHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := D.onto ((adicFirst B).obj i.1) x
    exact (congrArg (a.q i) (hp i y)).trans ((a.project i y).trans
      (congrArg ((V.identify i).toRingHom.comp
        (RelativeDiagonal.pdProjection i.1.1 i.1.2 (OrderDual.ofDual i.2)))
        (RingHom.congr_fun (D.reduce i.1) y).symm))
  let L := (GlobalCris.coefficients Sp).obj E
  choose c hc using fun (i : Tower) => gen_comp (R₁ := D.rings.obj (op (op ((adicFirst B).obj i.1)))) (R₂ := (site i).sections)
    (R₃ := (V.chart.obj (op i)).D.B) (M := T.obj (op (op i.1)))
    (N := F.obj.obj (op (site i))) (L := L.obj (op (V.chart.obj (op i))))
    (p i) (a.q i) (r i) (hr i) (b i) (a.e i)
  refine (isTaylorFibre_iff D M conn T).mpr
    ⟨first_finite D (e.inverse.obj F), E, assoc, V, hV, c, ?_⟩
  intro i j t x
  exact (congrArg (L.map (V.chart.map t.op).op) (hc i x)).trans
    ((a.natural t _).trans ((congrArg (onGen (R := (site j).sections) (S := (V.chart.obj (op j)).D.B) (a.q j) (a.e j)) (hb t x)).trans (hc j _).symm))

end Adic
end Masullo.ADIV.FibreConnection
