module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Complete II.3.8.4.1, p. 211. Restriction of torsion sections of injectives
for the construction of complexes of sections with support. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcRestriction
open CategoryTheory Limits Opposite Preadditive
universe u v w

section

private def modulo (m : ℕ) : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj A := cokernel (m • 𝟙 A)
  map {A B} f := cokernel.map (m • 𝟙 A) (m • 𝟙 B) f f (by
    rw [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id])
  map_id A := cokernel.map_id _ _ _
  map_comp {A B D} f g := by
    apply (cancel_epi (cokernel.π (m • 𝟙 A))).mp
    simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]

private theorem projection (m : ℕ) {A B : AddCommGrpCat.{w}} (f : A ⟶ B) :
    cokernel.π (m • 𝟙 A) ≫ (modulo m).map f = f ≫ cokernel.π (m • 𝟙 B) := by
  exact cokernel.π_desc _ _ _

-- The retraction need only exist at each object of the site separately.
private theorem freeMono (m : ℕ) {A B : Type w} (f : A ⟶ B) (hf : Function.Injective f) :
    Mono ((modulo m).map (AddCommGrpCat.free.map f)) := by
  let g := Function.extend f FreeAddCommGroup.of (fun _ ↦ (0 : FreeAddCommGroup A))
  let r : AddCommGrpCat.free.obj B ⟶ AddCommGrpCat.free.obj A :=
    AddCommGrpCat.ofHom (FreeAddCommGroup.lift g)
  have hr : AddCommGrpCat.free.map f ≫ r = 𝟙 _ := by
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    intro x
    change FreeAddCommGroup.lift g (FreeAddCommGroup.of (f x)) = FreeAddCommGroup.of x
    rw [FreeAddCommGroup.lift_apply_of]
    exact hf.extend_apply _ _ x
  refine @mono_of_mono _ _ _ _ _ _ ((modulo m).map r) ?_
  rw [← Functor.map_comp, hr, (modulo m).map_id]
  infer_instance

variable {C : Type u} [Category.{v} C]

private def free (X : C) : Cᵒᵖ ⥤ AddCommGrpCat.{max v w} :=
  yoneda.obj X ⋙ uliftFunctor.{w,v} ⋙ AddCommGrpCat.free

private def inc {X Y : C} (m : ℕ) (i : X ⟶ Y) :
    free.{u,v,w} X ⋙ modulo m ⟶ free Y ⋙ modulo m :=
  CategoryTheory.Functor.whiskerRight
    (CategoryTheory.Functor.whiskerRight (yoneda.map i) (uliftFunctor.{w,v} ⋙ AddCommGrpCat.free))
    (modulo m)

private theorem incMono {X Y : C} (m : ℕ) (i : X ⟶ Y) [Mono i] :
    Mono (inc.{u,v,w} m i) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  apply freeMono m (uliftFunctor.{w,v}.map ((yoneda.map i).app U))
  intro a b h
  apply ULift.ext
  apply (cancel_mono i).mp
  exact congrArg ULift.down h

private def point {X : C} (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v w}) (x : F.obj (op X)) :
    free X ⟶ F where
  app U := AddCommGrpCat.ofHom
    (FreeAddCommGroup.lift (fun v : ULift.{w} (U.unop ⟶ X) ↦ F.map v.down.op x))
  naturality U V g := by
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    intro v
    change FreeAddCommGroup.lift (fun r : ULift.{w} (V.unop ⟶ X) ↦ F.map r.down.op x)
        (FreeAddCommGroup.of (ULift.up (g.unop ≫ v.down))) =
      F.map g (FreeAddCommGroup.lift (fun r : ULift.{w} (U.unop ⟶ X) ↦ F.map r.down.op x)
        (FreeAddCommGroup.of v))
    rw [FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of]
    exact ConcreteCategory.congr_hom (F.map_comp v.down.op g) x


private theorem killed {X : C} (m : ℕ) (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v w})
    (x : F.obj (op X)) (hx : m • x = 0) (U : Cᵒᵖ) :
    (m • 𝟙 ((free.{u,v,w} X).obj U)) ≫ (point F x).app U = 0 := by
  rw [nsmul_comp, Category.id_comp]
  apply AddCommGrpCat.hom_ext
  apply FreeAddCommGroup.lift_ext
  intro v
  change m • FreeAddCommGroup.lift (fun r : ULift.{w} (U.unop ⟶ X) ↦ F.map r.down.op x)
    (FreeAddCommGroup.of v) = 0
  rw [FreeAddCommGroup.lift_apply_of, ← map_nsmul, hx, map_zero]

-- A section killed by m gives a map out of the free presheaf modulo m.
private def fromPoint {X : C} (m : ℕ) (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v w})
    (x : F.obj (op X)) (hx : m • x = 0) : free.{u,v,w} X ⋙ modulo m ⟶ F where
  app U := cokernel.desc _ _ (killed m F x hx U)
  naturality U V g := by
    apply (cancel_epi (cokernel.π (m • 𝟙 ((free.{u,v,w} X).obj U)))).mp
    dsimp only [CategoryTheory.Functor.comp_map]
    erw [← Category.assoc, projection, Category.assoc, cokernel.π_desc,
      ← Category.assoc, cokernel.π_desc]
    exact (point F x).naturality g

-- Sheafification preserves monomorphisms, so we can extend at the presheaf level.
private theorem extend (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{max v w}]
    (F : Sheaf J AddCommGrpCat.{max v w}) [Injective F]
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{max v w}} (f : P ⟶ Q) [Mono f] (p : P ⟶ F.obj) :
    ∃ q : Q ⟶ F.obj, f ≫ q = p := by
  let adj := sheafificationAdjunction J AddCommGrpCat.{max v w}
  obtain ⟨g, hg⟩ := Injective.factors ((adj.homEquiv P F).symm p)
    ((presheafToSheaf J AddCommGrpCat.{max v w}).map f)
  refine ⟨adj.homEquiv Q F g, ?_⟩
  rw [← adj.homEquiv_naturality_left, hg, Equiv.apply_symm_apply]

private def generator (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    (free.{u,v,w} Y ⋙ modulo m).obj (op X) :=
  cokernel.π (m • 𝟙 ((free.{u,v,w} Y).obj (op X))) (FreeAddCommGroup.of (ULift.up f))

private theorem generatorKilled (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    m • generator.{u,v,w} m f = 0 := by
  let A := (free.{u,v,w} Y).obj (op X)
  have h := cokernel.condition (m • 𝟙 A)
  rw [nsmul_comp, Category.id_comp] at h
  exact ConcreteCategory.congr_hom h (FreeAddCommGroup.of (ULift.up f))

private theorem generatorRestriction (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    (free.{u,v,w} Y ⋙ modulo m).map f.op (generator m (𝟙 Y)) =
      (inc m f).app (op X) (generator m (𝟙 X)) := by
  let a := (free.{u,v,w} Y).map f.op
  let b := (CategoryTheory.Functor.whiskerRight (yoneda.map f)
    (uliftFunctor.{w,v} ⋙ AddCommGrpCat.free)).app (op X)
  have ha := ConcreteCategory.congr_hom (projection m a)
    (FreeAddCommGroup.of (ULift.up (𝟙 Y)))
  have hb := ConcreteCategory.congr_hom (projection m b)
    (FreeAddCommGroup.of (ULift.up (𝟙 X)))
  refine ha.trans (Eq.trans ?_ hb.symm)
  change generator.{u,v,w} m (f ≫ 𝟙 Y) = generator.{u,v,w} m (𝟙 X ≫ f)
  rw [Category.id_comp, Category.comp_id]

private theorem generatorPoint (m : ℕ) {X : C} (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v w})
    (x : F.obj (op X)) (hx : m • x = 0) :
    (fromPoint m F x hx).app (op X) (generator m (𝟙 X)) = x := by
  have h := cokernel.π_desc _ _ (killed m F x hx (op X))
  refine (ConcreteCategory.congr_hom h (FreeAddCommGroup.of (ULift.up (𝟙 X)))).trans ?_
  change FreeAddCommGroup.lift (fun r : ULift.{w} (X ⟶ X) ↦ F.map r.down.op x)
    (FreeAddCommGroup.of (ULift.up (𝟙 X))) = _
  rw [FreeAddCommGroup.lift_apply_of]
  exact ConcreteCategory.congr_hom (F.map_id (op X)) x

-- Evaluate the extension on the class of the identity of Y.
private theorem liftSection (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{max v w}]
    (m : ℕ) (F : Sheaf J AddCommGrpCat.{max v w}) [Injective F]
    {X Y : C} (i : X ⟶ Y) [Mono i] (x : F.obj.obj (op X)) (hx : m • x = 0) :
    ∃ y : F.obj.obj (op Y), m • y = 0 ∧ F.obj.map i.op y = x := by
  have := incMono.{u,v,w} m i
  obtain ⟨q, hq⟩ := extend J F (inc.{u,v,w} m i) (fromPoint m F.obj x hx)
  refine ⟨q.app (op Y) (generator m (𝟙 Y)), ?_, ?_⟩
  · rw [← map_nsmul, generatorKilled, map_zero]
  have h := ConcreteCategory.congr_hom (q.naturality i.op) (generator m (𝟙 Y))
  rw [AddCommGrpCat.comp_apply, generatorRestriction] at h
  exact h.symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hq (op X))
    (generator m (𝟙 X))).trans (generatorPoint m F.obj x hx))

private theorem torsionEpi (m : ℕ) {A B : AddCommGrpCat.{w}} (f : A ⟶ B)
    (h : ∀ x : B, m • x = 0 → ∃ y : A, m • y = 0 ∧ f y = x) :
    Epi ((TorsionTotal.torsion m _).map f) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro z
  let x := kernel.ι (m • 𝟙 B) z
  have hx : m • x = 0 := ConcreteCategory.congr_hom (kernel.condition (m • 𝟙 B)) z
  obtain ⟨y, hy, hfy⟩ := h x hx
  let t : (m • 𝟙 A).hom.ker := ⟨y, hy⟩
  let e := AddCommGrpCat.kernelIsoKer (m • 𝟙 A)
  refine ⟨e.inv t, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective (kernel.ι (m • 𝟙 B))).mp inferInstance
  have ht : kernel.ι (m • 𝟙 A) (e.inv t) = y :=
    ConcreteCategory.congr_hom (AddCommGrpCat.kernelIsoKer_inv_comp_ι (m • 𝟙 A)) t
  exact (ConcreteCategory.congr_hom (TorsionTotal.part_natural m f) (e.inv t)).trans
    ((congrArg f ht).trans hfy)

end

/-- Restriction along a monomorphism is surjective on the sections killed by
`m` of any injective sheaf of abelian groups. -/
public theorem epi {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max v w}] (m : ℕ)
    (F : Sheaf J AddCommGrpCat.{max v w}) [Injective F] {X Y : C} (i : X ⟶ Y) [Mono i] :
    Epi ((TorsionTotal.torsion m _).map (F.obj.map i.op)) :=
  torsionEpi m _ (liftSection J m F i)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcRestriction
