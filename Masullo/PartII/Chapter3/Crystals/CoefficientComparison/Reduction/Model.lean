module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Adic

/-!
# The completed chart model of the coefficient diagram
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ModuleCat
open AdicComparison ChartDescent
attribute [local instance] CrystalSpace.smooth
universe u

variable {B : CrystalSpace.{u}}
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "FiniteIdx" => PrecisionIndex B.toBase
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "R" => unopUnop _ ⋙ completed B
local notation "Cart" => ObjectProperty.FullSubcategory (FiniteCartesian R)
local notation "ix" i:max => op (op i)

local notation "site" i:max => Functor.obj (CoverCharts.chart B.toBase B.normalization) i
local notation "Sc" i:max =>
  (Functor.obj (PrismaticOpen.crystalRings B.toBase B.normalization) (site i) : CommRingCat)
local notation "lvl" i:max => ((Prod.fst i, Prod.fst (Prod.snd i)) : Tower)

section Finite

private def finiteValue (F : Bundle) (i : FiniteIdx) : ModuleCat.{u} (Sc i) :=
  F.obj.obj (site i)

private def finiteReduction (P : Cart) (i : FiniteIdx) : ModuleCat.{u} (Sc i) :=
  (extendScalars (finiteScalar (B := B) i)).obj (P.obj.obj (ix i.1))

private def finiteEval {P : Cart} {F : Bundle} (i : FiniteIdx)
    (a : finiteReduction (B := B) P i ≅ finiteValue (B := B) F i)
    (x : P.obj.obj (ix i.1)) : finiteValue (B := B) F i := by
  let y : finiteReduction (B := B) P i := gen (M := P.obj.obj (ix i.1)) (finiteScalar (B := B) i) x
  exact a.hom y

private theorem through_iso {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
    (p : A →+* S) (q : S →+* T) (r : A →+* T) (h : q.comp p = r)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    (a : (extendScalars p).obj M ≅ N) (b : (extendScalars q).obj N ≅ L) :
    ∃ c : (extendScalars r).obj M ≅ L, ∀ x : M,
      c.hom (gen r x) = (extendRestrictScalarsAdj q).homEquiv _ _ b.hom (a.hom (gen p x)) := by
  obtain ⟨v, hv⟩ := comp_iso p q r h a
  exact ⟨v ≪≫ b, fun x => congrArg b.hom (hv x)⟩

private theorem transport_finite {F G : Bundle} (P : Cart)
    (c : G.obj ≅ F.obj)
    (v : ∀ i : FiniteIdx, P.obj.obj (ix i.1) → G.obj.obj (site i))
    (hv : ∀ {i j : FiniteIdx} (t : i ⟶ j) x,
      G.obj.map ((CoverCharts.chart B.toBase B.normalization).map t) (v i x) =
        v j (P.obj.map t.1.op.op x))
    (h : ∀ i : FiniteIdx, ∃ k : finiteReduction (B := B) P i ≅ finiteValue (B := B) G i,
      ∀ x : P.obj.obj (ix i.1), finiteEval (B := B) (P := P) (F := G) i k x = v i x) :
    ∃ b : ∀ i : FiniteIdx, finiteReduction (B := B) P i ≅ finiteValue (B := B) F i,
      ∀ {i j : FiniteIdx} (t : i ⟶ j) (x : P.obj.obj (ix i.1)),
        F.obj.presheaf.map ((CoverCharts.chart B.toBase B.normalization).map t)
          (finiteEval (B := B) (P := P) (F := F) i (b i) x) =
            finiteEval (B := B) (P := P) (F := F) j (b j) (P.obj.map t.1.op.op x) := by
  choose k hk using h
  refine ⟨fun i => k i ≪≫ (PresheafOfModules.evaluation _ (site i)).mapIso c, ?_⟩
  intro i j t x
  let g := (CoverCharts.chart B.toBase B.normalization).map t
  refine (PresheafOfModules.naturality_apply c.hom g _).symm.trans
    (congrArg (c.hom.app (site j)) ?_)
  exact (congrArg (G.obj.map g) (hk i x)).trans ((hv t x).trans (hk j _).symm)

private theorem finite_from_quotients {F G : Bundle} {D : AdicCharts B}
    (S : ObjectProperty.FullSubcategory (FiniteCartesian D.rings))
    (c : G.obj ≅ F.obj)
    (q : ∀ i : FiniteIdx, D.rings.obj (ix (lvl i)) →+* (site i).unop.sections)
    (hq : ∀ i, (q i).comp (D.project (lvl i)) = finiteScalar (B := B) i)
    (u : ∀ i, (extendScalars (q i)).obj (S.obj.obj (ix (lvl i))) ≅ G.obj.obj (site i))
    (hu : let v := fun i => (extendRestrictScalarsAdj (q i)).homEquiv _ _ (u i).hom
      ∀ {i j : FiniteIdx} (t : i ⟶ j) x,
        G.obj.map ((CoverCharts.chart B.toBase B.normalization).map t) (v i x) =
          v j (S.obj.map (show lvl i ⟶ lvl j from
            (t.1, homOfLE (leOfHom t.2).1)).op.op x))
    (P : Cart) (a : ∀ i : Tower, (extendScalars (D.project i)).obj
      (P.obj.obj (ix i.1)) ≅ S.obj.obj (ix i))
    (ha : ∀ {i j : Tower} (t : i ⟶ j) x,
        S.obj.map t.op.op ((a i).hom (gen (D.project i) x)) =
          (a j).hom (gen (D.project j) (P.obj.map t.1.op.op x))) :
    ∃ b : ∀ i : FiniteIdx, finiteReduction (B := B) P i ≅ finiteValue (B := B) F i,
      ∀ {i j : FiniteIdx} (t : i ⟶ j) (x : P.obj.obj (ix i.1)),
        F.obj.presheaf.map ((CoverCharts.chart B.toBase B.normalization).map t)
          (finiteEval (B := B) (P := P) (F := F) i (b i) x) =
            finiteEval (B := B) (P := P) (F := F) j (b j) (P.obj.map t.1.op.op x) := by
  let v (i : FiniteIdx) := (extendRestrictScalarsAdj (q i)).homEquiv _ _ (u i).hom
  let z (i : FiniteIdx) (x : P.obj.obj (ix i.1)) :=
    (a (lvl i)).hom (gen (D.project (lvl i)) (M := P.obj.obj (ix i.1)) x)
  refine transport_finite (B := B) (F := F) (G := G) P c
    (fun i x => v i (z i x)) ?_ ?_
  · intro i j t x
    let f : lvl i ⟶ lvl j := (t.1, homOfLE (leOfHom t.2).1)
    have hz : S.obj.map f.op.op (z i x) = z j (P.obj.map t.1.op.op x) := ha f x
    exact (hu t (z i x)).trans (congrArg (v j) hz)
  · intro i
    exact through_iso (D.project (lvl i)) (q i) (finiteScalar (B := B) i) (hq i)
      (a (lvl i)) (u i)

private theorem finite_lift {F : Bundle} {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor)
    (P : Cart) (a : ∀ i : Tower, (extendScalars (D.project i)).obj
      (P.obj.obj (ix i.1)) ≅ (e.inverse.obj F).obj.obj (ix i))
    (ha : ∀ {i j : Tower} (t : i ⟶ j) x,
        (e.inverse.obj F).obj.map t.op.op ((a i).hom (gen (D.project i) x)) =
          (a j).hom (gen (D.project j) (P.obj.map t.1.op.op x))) :
    ∃ b : ∀ i : FiniteIdx, finiteReduction (B := B) P i ≅ finiteValue (B := B) F i,
      ∀ {i j : FiniteIdx} (t : i ⟶ j) (x : P.obj.obj (ix i.1)),
        F.obj.presheaf.map ((CoverCharts.chart B.toBase B.normalization).map t)
          (finiteEval (B := B) (P := P) (F := F) i (b i) x) =
            finiteEval (B := B) (P := P) (F := F) j (b j) (P.obj.map t.1.op.op x) := by
  obtain ⟨q, hq, u, hu, _⟩ := (isAdicRealization_iff D _).mp he
  let S := e.inverse.obj F
  let c := (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).ι.mapIso (e.counitIso.app F)
  exact finite_from_quotients (B := B) (F := F) (G := e.functor.obj S) (D := D) S c q
    (fun i => RingHom.ext (hq i)) (u S)
    (fun {i j} t => hu S (i := i) (j := j)
      ((CoverCharts.chart B.toBase B.normalization).map t).unop) P a ha

/-- Sections of the completed cartesian module with the base action. -/
@[expose] def modelSections (P : Cart) (i : Pairs) : ModuleCat.{u} B.ring :=
  (restrictScalars (algebraMap B.ring (i.1.completedEnvelope i.2.len B.normalization))).obj
    (P.obj.obj (ix i))

private theorem finite_rep {F : Bundle} (H : CoefficientSheaf F) {P : Cart}
    (b : ∀ i : FiniteIdx, finiteReduction (B := B) P i ≅ finiteValue (B := B) F i)
    (hb : ∀ {i j : FiniteIdx} (t : i ⟶ j) (x : P.obj.obj (ix i.1)),
        F.obj.presheaf.map ((CoverCharts.chart B.toBase B.normalization).map t)
          (finiteEval (B := B) (P := P) (F := F) i (b i) x) =
            finiteEval (B := B) (P := P) (F := F) j (b j) (P.obj.map t.1.op.op x)) (i : Pairs)
    {r s : Prec} (g : r ⟶ s) (x : P.obj.obj (ix i)) :
    (coefficientTower H i.1 i.2).map g ((finiteModuleIso H (i, r)).inv
      (finiteEval (B := B) (P := P) (F := F) (i, r) (b (i, r)) x)) =
        (finiteModuleIso H (i, s)).inv (finiteEval (B := B) (P := P) (F := F) (i, s) (b (i, s)) x) := by
  let t : (i, r) ⟶ (i, s) := (𝟙 i, g)
  apply (finiteModuleIso H (i, s)).toLinearEquiv.injective
  refine (finiteModuleIso_map H t _).trans ?_
  refine (congrArg (F.obj.presheaf.map ((CoverCharts.chart B.toBase B.normalization).map t))
    ((finiteModuleIso H (i, r)).inv_hom_id_apply _)).trans ?_
  refine Eq.trans ?_ ((finiteModuleIso H (i, s)).inv_hom_id_apply _).symm
  exact (hb t x).trans (congrArg (fun z => finiteEval (B := B) (P := P) (F := F) (i, s) (b (i, s)) z)
    (P.obj.map_id_apply (ix i) x))

private theorem finite_limit {F : Bundle} (H : CoefficientSheaf F) {P : Cart}
    (b : ∀ i : FiniteIdx, finiteReduction (B := B) P i ≅ finiteValue (B := B) F i)
    (hb : ∀ {i j : FiniteIdx} (t : i ⟶ j) (x : P.obj.obj (ix i.1)),
        F.obj.presheaf.map ((CoverCharts.chart B.toBase B.normalization).map t)
          (finiteEval (B := B) (P := P) (F := F) i (b i) x) =
            finiteEval (B := B) (P := P) (F := F) j (b j) (P.obj.map t.1.op.op x)) (i : Pairs) :
    ∃ w : modelSections (B := B) P i ≅ (completedDiagram H).obj i,
      ∀ (r : Prec) (x : P.obj.obj (ix i)), (finiteModuleIso H (i, r)).hom
        (limit.π (coefficientTower H i.1 i.2) r (w.hom x)) =
          finiteEval (B := B) (P := P) (F := F) (i, r) (b (i, r)) x := by
  let d (n : ℕ) : Prec := (n.succPNat, n.succPNat)
  have hd (r : Prec) : ∃ n, Nonempty (d n ⟶ r) := by
    let n := max r.1.natPred r.2.natPred
    have h₁ : r.1 ≤ n.succPNat :=
      (PNat.succPNat_natPred r.1) ▸ Nat.succPNat_mono (le_max_left _ _)
    have h₂ : r.2 ≤ n.succPNat :=
      (PNat.succPNat_natPred r.2) ▸ Nat.succPNat_mono (le_max_right _ _)
    exact ⟨n, ⟨homOfLE (show d n ≤ r from ⟨h₁, h₂⟩)⟩⟩
  exact limit_of_projective (S := (completed B).obj i) («R» := fun r => Sc (i, r))
    (M := P.obj.obj (ix i)) (N := fun r => finiteValue (B := B) F (i, r)) (coefficientTower H i.1 i.2)
    (algebraMap B.ring (i.1.completedEnvelope i.2.len B.normalization))
    (fun r => algebraMap B.ring (site (i, r)).unop.sections) (fun r => finiteScalar (B := B) (i, r))
    (fun r => finite_base (B := B) (i, r)) (P.property.1 (ix i)) (fun r => b (i, r))
    (fun r => finiteModuleIso H (i, r))
    (fun {_ _} g x => finite_rep (B := B) H (P := P) b hb i g x) d
    (fun n => homOfLE (show d (n+1) ≤ d n from ⟨Nat.le_succ _, Nat.le_succ _⟩)) hd
    (finite_complete (B := B) i)

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Effectivity for the actual coefficient
diagram, simultaneously over charts and simplex degrees. Its comparison
with the chosen adic realization is given by scalar extension, with
commutation on every representative. -/
theorem completed_model {F : Bundle} (H : CoefficientSheaf F) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor) :
    ∃ (P : Cart) (w : ∀ i : Pairs, modelSections (B := B) P i ≅ (completedDiagram H).obj i)
      (a : ∀ i : Tower, (extendScalars (D.project i)).obj
        (P.obj.obj (ix i.1)) ≅ (e.inverse.obj F).obj.obj (ix i)),
      (∀ {i j : Pairs} (g : i ⟶ j) x, (completedDiagram H).map g ((w i).hom x) =
        (w j).hom (P.obj.map g.op.op x)) ∧
      ∀ {i j : Tower} (t : i ⟶ j) x,
        (e.inverse.obj F).obj.map t.op.op ((a i).hom (gen (D.project i) x)) =
          (a j).hom (gen (D.project j) (P.obj.map t.1.op.op x)) := by
  obtain ⟨Q, a, ha⟩ := lift_adic D (e.inverse.obj F)
  obtain ⟨c, hc⟩ := finite_lift (B := B) (F := F) e he Q a ha
  choose w hw using finite_limit (B := B) (F := F) H (P := Q) c hc
  refine ⟨Q, w, a, ?_, ha⟩
  intro i j g x
  refine Concrete.limit_ext (coefficientTower H j.1 j.2) _ _ fun r => ?_
  apply (finiteModuleIso H (j, r)).toLinearEquiv.injective
  let t : (i, r) ⟶ (j, r) := (g, 𝟙 r)
  exact (congrArg (finiteModuleIso H (j, r)).hom
    (ConcreteCategory.congr_hom (completedDiagram_map H g r) ((w i).hom x))).trans
    ((finiteModuleIso_map H t _).trans ((congrArg (F.obj.presheaf.map
      ((CoverCharts.chart B.toBase B.normalization).map t)) (hw i r x)).trans
        ((hc t x).trans (hw j r _).symm)))

end Finite
end Masullo.ADIV.CoefficientReduction
