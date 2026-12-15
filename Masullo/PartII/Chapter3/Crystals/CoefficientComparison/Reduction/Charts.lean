module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Adic
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Specialization

/-!
# Reduction on the actual completed coefficient diagram

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
The crystal in the comparison is the one attached to the connection
of Theorem 4.1.4. The reductions are maps on the entire diagram.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ModuleCat
open AdicComparison ChartDescent
attribute [local instance] CrystalSpace.smooth specialFibre_smooth HasDerivedCategory.standard
universe u

section
variable {A R : Type u} [CommRing A] [CommRing R] {C : Type u} [SmallCategory C]
    {P : C ⥤ ModuleCat.{u} A} {L : C ⥤ ModuleCat.{u} R} (q : A →+* R)
    (V : C → ModuleCat.{u} A) (w : ∀ i, V i ≅ P.obj i)
    (k : ∀ i, (extendScalars q).obj (V i) ≅ L.obj i)

private theorem assemble
    (h : ∀ {i j} (g : i ⟶ j) (x : V i),
      L.map g ((k i).hom (gen q x)) =
        (k j).hom (gen q ((w j).inv (P.map g ((w i).hom x))))) :
    ∃ e : P ⋙ extendScalars q ≅ L,
      ∀ i, e.hom.app i = (extendScalars q).map (w i).inv ≫ (k i).hom := by
  let E := extendScalars.{u,u,u} q
  let b (i : C) := E.mapIso (w i).symm ≪≫ k i
  refine ⟨NatIso.ofComponents b ?_, fun _ => rfl⟩
  intro i j g
  apply ext_gen q
  intro y
  let x := (w i).inv y
  have hx : (w i).hom x = y := (w i).inv_hom_id_apply _
  have hb (i : C) (z : P.obj i) :
      (b i).hom (gen q z) = (k i).hom (gen q ((w i).inv z)) :=
    congrArg (k i).hom (map_gen q (w i).inv z)
  exact (congrArg (b j).hom (map_gen q (P.map g) y)).trans ((hb j _).trans
    ((congrArg (fun z => (k j).hom (gen q ((w j).inv (P.map g z)))) hx.symm).trans
      ((h g x).symm.trans (congrArg (L.map g) (hb i y).symm))))

end

private theorem assemble_points {A : Type u} [CommRing A] (G : GlobalPrism A)
    {C : Type u} [SmallCategory C] (P : C ⥤ ModuleCat.{u} A) (W : C ⥤ ModuleCat.{u} (A ⧸ G.I))
    (V : C → ModuleCat.{u} A) (w : ∀ i, V i ≅ P.obj i)
    (t : ∀ {i j}, (i ⟶ j) → V i → V j)
    (hw : ∀ {i j} (g : i ⟶ j) x, P.map g ((w i).hom x) = (w j).hom (t g x))
    (v : ∀ i, V i → W.obj i)
    (hv : ∀ {i j} (g : i ⟶ j) x, W.map g (v i x) = v j (t g x))
    (h : ∀ i, ∃ u : (extendScalars (Ideal.Quotient.mk G.I)).obj (V i) ≅ W.obj i,
      (∀ x : V i, u.hom (gen (Ideal.Quotient.mk G.I) x) = v i x) ∧
      IsIso (liftReduction (G := G) ((extendScalars (Ideal.Quotient.mk G.I)).map (w i).inv ≫ u.hom))) :
    ∃ k : P ⋙ extendScalars (Ideal.Quotient.mk G.I) ≅ W,
      ∀ i, IsIso (liftReduction (G := G) (k.hom.app i)) := by
  let q := Ideal.Quotient.mk G.I
  choose u hu hδ using h
  have hn {i j : C} (g : i ⟶ j) (x : V i) :
      W.map g ((u i).hom (gen q x)) =
        (u j).hom (gen q ((w j).inv (P.map g ((w i).hom x)))) := by
    rw [hu, hu, hw, (w j).hom_inv_id_apply]
    exact hv g x
  obtain ⟨d, hd⟩ := assemble (P := P) (L := W) q V w u hn
  refine ⟨d, fun i => ?_⟩
  rw [hd]
  exact hδ i

variable {B : CrystalSpace.{u}}
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "q" => Ideal.Quotient.mk B.prism.I
local notation "ix" i:max => op (op i)

private theorem specialize_point (hc : B.prism.IsICrystalline)
    {D : AdicCharts B} {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    {T : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
    (Y : TaylorIdentification D M conn T) (i : Pairs)
    (N : ModuleCat.{u} (i.1.completedEnvelope i.2.len B.normalization))
    (hf : Module.Finite (i.1.completedEnvelope i.2.len B.normalization) N ∧
      Module.Projective (i.1.completedEnvelope i.2.len B.normalization) N)
    {X : ModuleCat.{u} B.ring}
    (w : (restrictScalars (algebraMap B.ring
      (i.1.completedEnvelope i.2.len B.normalization))).obj N ≅ X)
    (a : (extendScalars (D.project ((adicFirst B).obj i))).obj N ≅ T.obj (ix i)) :
    let V := (restrictScalars (algebraMap B.ring
      (i.1.completedEnvelope i.2.len B.normalization))).obj N
    ∃ u : (extendScalars q).obj V ≅ (crystallineLimit Y.charts Y.crystal).obj i,
      (∀ x : V, u.hom (gen q x) = (first_limit Y i).choose.hom
        (a.hom (gen (D.project ((adicFirst B).obj i)) (M := N) x))) ∧
      IsIso (liftReduction (G := B.prism) ((extendScalars q).map w.inv ≫ u.hom)) := by
  intro V
  obtain ⟨k, hk, hδ⟩ := projective_specialization D hc i N hf
  let b := (restrictScalars (firstScalar D i)).mapIso a ≪≫ (first_limit Y i).choose
  exact ⟨k ≪≫ b, fun x => congrArg b.hom (hk x),
    lift_conjugate B.prism k.hom hδ w.symm b⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For a given adic realization and
Taylor identification the ordinary reduction of the two-precision
limit is the limit of the specified crystalline evaluations. The derived
lift of this very map is invertible at every chart and simplex. -/
theorem completed_crystalline_iso (hc : B.prism.IsICrystalline)
    {F : Bundle} (H : CoefficientSheaf F) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (P : ObjectProperty.FullSubcategory (FiniteCartesian (unopUnop _ ⋙ completed B)))
    (w : ∀ i : Pairs,
      (restrictScalars (algebraMap B.ring (i.1.completedEnvelope i.2.len B.normalization))).obj
        (P.obj.obj (ix i)) ≅ (completedDiagram H).obj i)
    (a : ∀ i : (Pairs) × ℕ+ᵒᵈ, (extendScalars (D.project i)).obj
        (P.obj.obj (ix i.1)) ≅ (e.inverse.obj F).obj.obj (ix i))
    (hw : ∀ {i j : Pairs} (g : i ⟶ j) x, (completedDiagram H).map g ((w i).hom x) =
        (w j).hom (P.obj.map g.op.op x))
    (ha : ∀ {i j : (Pairs) × ℕ+ᵒᵈ} (t : i ⟶ j) x,
        (e.inverse.obj F).obj.map t.op.op ((a i).hom (gen (D.project i) x)) =
          (a j).hom (gen (D.project j) (P.obj.map t.1.op.op x)))
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F)) :
    ∃ k : completedDiagram H ⋙ extendScalars q ≅ crystallineLimit Y.charts Y.crystal,
      ∀ i, IsIso (liftReduction (G := B.prism) (k.hom.app i)) := by
  let T := (e.inverse ⋙ firstLevel D).obj F
  let V (i : Pairs) := (restrictScalars (algebraMap B.ring
    (i.1.completedEnvelope i.2.len B.normalization))).obj (P.obj.obj (ix i))
  let r := adicFirst B
  let W := crystallineLimit Y.charts Y.crystal
  let v (i : Pairs) (x : V i) : T.obj (ix i) :=
    (a (r.obj i)).hom (gen (D.project (r.obj i)) (M := P.obj.obj (ix i)) x)
  refine assemble_points B.prism (completedDiagram H) W V w (fun {_ _} g x => P.obj.map g.op.op x)
    hw (fun i x => (first_limit Y i).choose.hom (v i x)) ?_ ?_
  · intro i j g x
    have hv : T.map g.op.op (v i x) = v j (P.obj.map g.op.op x) := ha (r.map g) x
    exact (first_limit_natural Y g _).trans (congrArg (first_limit Y j).choose.hom hv)
  · intro i
    exact specialize_point hc Y i (P.obj.obj (ix i)) (P.property.1 (ix i)) (w i) (a (r.obj i))

end Masullo.ADIV.CoefficientReduction
