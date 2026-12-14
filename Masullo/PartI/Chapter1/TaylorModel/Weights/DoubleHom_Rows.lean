module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.DoubleHom_Transpose
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Row Hom complexes

For a bicosimplicial diagram of unbounded complexes, retain the first
simplicial variable and take the linear Hom complex in the second.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Interchange

open CategoryTheory
variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
open CochainComplex HomComplex
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Wt" => CochainComplex (Δ ⥤ (ModuleCat R : Type 1)) ℤ

/-- Regard a diagram of complexes as a complex of diagrams, degree by degree. -/
@[expose] def diagramComplex (R : Type) [CommRing R] :
    (Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤ CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ where
  obj F := {
    X := fun i => F ⋙ HomologicalComplex.eval _ _ i
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun a => (F.obj a).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun a => (F.obj a).d_comp_d i j k) }
  map t := {
    f := fun i => Functor.whiskerRight t (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun a => (t.app a).comm i j) }
  map_id _ := rfl
  map_comp _ _ := rfl

section

variable {A : Type 1} [Category.{0} A] [Preadditive A] [Linear R A]
  {P P' P'' Q Q' Q'' : CochainComplex A ℤ}

/-- Pre- and postcomposition at a fixed degree of the Hom complex. -/
@[expose] def cochainMap (R : Type) [CommRing R] [Linear R A]
    (f : P' ⟶ P) (g : Q ⟶ Q') (n : ℤ) :
    Cochain P Q n →ₗ[R] Cochain P' Q' n where
  toFun z := Cochain.mk fun i j h => f.f i ≫ z.v i j h ≫ g.f j
  map_add' _ _ := by
    apply Cochain.ext
    intros
    simp only [Cochain.mk_v, Cochain.add_v, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' _ _ := by
    apply Cochain.ext
    intros
    simp only [Cochain.mk_v, Cochain.smul_v, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

theorem cochainMap_v (f : P' ⟶ P) (g : Q ⟶ Q') (n : ℤ) (z : Cochain P Q n)
    (i j : ℤ) (h : i + n = j) :
    (cochainMap R f g n z).v i j h = f.f i ≫ z.v i j h ≫ g.f j := rfl

theorem δ_cochainMap (f : P' ⟶ P) (g : Q ⟶ Q') (n m : ℤ) (z : Cochain P Q n) :
    δ n m (cochainMap R f g n z) = cochainMap R f g m (δ n m z) := by
  have e : ∀ (k : ℤ) (w : Cochain P Q k), cochainMap R f g k w =
      (Cochain.ofHom f).comp (w.comp (Cochain.ofHom g) (add_zero k)) (zero_add k) := by
    intro k w
    apply Cochain.ext
    intros
    rw [cochainMap_v, Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
      Cochain.ofHom_v, Cochain.ofHom_v]
  rw [e, δ_ofHom_comp, δ_comp_ofHom, e]

/-- The map of Mathlib linear Hom complexes induced by two chain maps. -/
@[expose] def homMap (R : Type) [CommRing R] [Linear R A]
    (f : P' ⟶ P) (g : Q ⟶ Q') : linearHomComplex R P Q ⟶ linearHomComplex R P' Q' where
  f n := ModuleCat.ofHom (cochainMap R f g n)
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun z => δ_cochainMap (R := R) f g n m z)

theorem homMap_id (P Q : CochainComplex A ℤ) :
    homMap R (𝟙 P) (𝟙 Q) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  change cochainMap R _ _ n z = z
  apply Cochain.ext
  intros
  rw [cochainMap_v, HomologicalComplex.id_f, HomologicalComplex.id_f, Category.id_comp,
    Category.comp_id]

theorem homMap_comp (f : P' ⟶ P) (g : Q ⟶ Q') (f' : P'' ⟶ P') (g' : Q' ⟶ Q'') :
    homMap R f g ≫ homMap R f' g' = homMap R (f' ≫ f) (g ≫ g') := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  change cochainMap R f' g' n (cochainMap R f g n z) = cochainMap R _ _ n z
  apply Cochain.ext
  intros
  simp only [cochainMap_v, HomologicalComplex.comp_f, Category.assoc]

end

variable {K K' L L' : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ}
  {B B' : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

/-- The diagram of inner Hom complexes, indexed by the outer simplex. -/
@[expose] def rowHom (L : Wt) (B : Δ ⥤ Δ ⥤ Ch) : Δ ⥤ Ch where
  obj a := linearHomComplex R L ((diagramComplex R).obj (B.obj a))
  map f := homMap R (𝟙 L) ((diagramComplex R).map (B.map f))
  map_id a := by rw [B.map_id, (diagramComplex R).map_id, homMap_id]
  map_comp f g := by rw [Functor.map_comp, Functor.map_comp, homMap_comp, Category.id_comp]

/-- The complex of cosimplicial modules used as the second argument
of the outer `linearHomComplex`. -/
@[expose] def rows (L : Wt) (B : Δ ⥤ Δ ⥤ Ch) : Wt :=
  (diagramComplex R).obj (rowHom L B)

/-- Changing the inner weight and the bicosimplicial coefficients. -/
@[expose] def rowsMap (g : L' ⟶ L) (t : B ⟶ B') : rows L B ⟶ rows L' B' :=
  (diagramComplex R).map (show rowHom L B ⟶ rowHom L' B' from {
    app := fun a => homMap R g ((diagramComplex R).map (t.app a))
    naturality := by
      intro a a' f
      dsimp only [rowHom]
      rw [homMap_comp, homMap_comp, Category.comp_id, Category.id_comp,
        ← Functor.map_comp, ← Functor.map_comp, t.naturality] })

/-- Simultaneously change both weights and the coefficient diagram. -/
@[expose] def doubleMap (f : K' ⟶ K) (g : L' ⟶ L) (t : B ⟶ B') :
    linearHomComplex R K (rows L B) ⟶ linearHomComplex R K' (rows L' B') :=
  homMap R f (rowsMap g t)

end Masullo.ADII.Higher.Weighted.Interchange
