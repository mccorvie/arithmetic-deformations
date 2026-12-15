module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.DoubleHom_Rows

/-!
# Components of the two Hom complexes

The product defining a row ranges over every integral source degree. Using an
explicit target degree with a proof of its value avoids transporting
module elements along equalities when the input degrees are permuted.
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

variable {K K' L L' : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ}
  {B B' : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

/-- Fix the target degree in the bicosimplicial complex. -/
@[expose] def degree (B : Δ ⥤ Δ ⥤ Ch) (k : ℤ) : Δ ⥤ Δ ⥤ (ModuleCat R : Type 1) :=
  B ⋙ (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.eval _ _ k)

/-- The induced transformation in each coefficient degree. -/
@[expose] def degreeMap (t : B ⟶ B') (k : ℤ) : degree B k ⟶ degree B' k :=
  Functor.whiskerRight t ((Functor.whiskeringRight _ _ _).obj (HomologicalComplex.eval _ _ k))

section

variable {U U' : Δ ⥤ ModuleCat.{0} R} {p : ℤ}

/-- Project from a map into row cochains to a map into a single Hom module. -/
def rowComponent (z : U ⟶ (rows L B).X p) (j k : ℤ) (h : j + p = k) :
    U ⟶ homDiagram (L.X j) (degree B k) where
  app a := ModuleCat.ofHom {
    toFun := fun x => (z.app a x : Cochain L ((diagramComplex R).obj (B.obj a)) p).v j k h
    map_add' := fun x x' => by rw [map_add]; rfl
    map_smul' := fun r x => by rw [map_smul]; rfl }
  naturality a a' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have e := Cochain.congr_v (F := L) (G := (diagramComplex R).obj (B.obj a')) (n := p)
      (ConcreteCategory.congr_hom (z.naturality f) x) j k h
    exact e.trans (Category.id_comp ((z.app a x :
      Cochain L ((diagramComplex R).obj (B.obj a)) p).v j k h ≫
        ((diagramComplex R).map (B.map f)).f k))

theorem rowComponent_apply (z : U ⟶ (rows L B).X p) (j k : ℤ) (h : j + p = k)
    (a : Δ) (x : U.obj a) :
    (rowComponent z j k h).app a x =
      (z.app a x : Cochain L ((diagramComplex R).obj (B.obj a)) p).v j k h := by
  rfl

theorem rowComponent_ext {z w : U ⟶ (rows L B).X p}
    (h : ∀ j k hjk, rowComponent z j k hjk = rowComponent w j k hjk) : z = w := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine Cochain.ext _ _ fun j k hjk => ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j k hjk) a) x

/-- The map into the product of shifted Hom modules determined by all
its degree projections. -/
def rowAssemble
    (z : ∀ j k : ℤ, j + p = k → (U ⟶ homDiagram (L.X j) (degree B k))) :
    U ⟶ (rows L B).X p where
  app a := ModuleCat.ofHom {
    toFun := fun x => Cochain.mk (F := L) (G := (diagramComplex R).obj (B.obj a)) (n := p)
      fun j k h => (z j k h).app a x
    map_add' := fun x x' => Cochain.ext _ _ fun j k h => map_add ((z j k h).app a).hom x x'
    map_smul' := fun r x => Cochain.ext _ _ fun j k h => map_smul ((z j k h).app a).hom r x }
  naturality a a' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine Cochain.ext _ _ fun j k h => ?_
    exact (ConcreteCategory.congr_hom ((z j k h).naturality f) x).trans
      (Category.id_comp (((z j k h).app a x : L.X j ⟶ (degree B k).obj a) ≫
        (degree B k).map f)).symm

theorem rowComponent_rowAssemble
    (z : ∀ j k : ℤ, j + p = k → (U ⟶ homDiagram (L.X j) (degree B k))) (j k : ℤ)
    (h : j + p = k) :
    rowComponent (rowAssemble z) j k h = z j k h :=
  value_ext fun _ _ _ _ => by rfl

theorem rowAssemble_rowComponent (z : U ⟶ (rows L B).X p) :
    rowAssemble (rowComponent z) = z :=
  rowComponent_ext fun _ _ _ => rowComponent_rowAssemble _ _ _ _

theorem rowComponent_add (z w : U ⟶ (rows L B).X p) (j k : ℤ) (h : j + p = k) :
    rowComponent (z + w) j k h = rowComponent z j k h + rowComponent w j k h := by
  exact value_ext fun _ _ _ _ => rfl

theorem rowComponent_smul (r : R) (z : U ⟶ (rows L B).X p) (j k : ℤ) (h : j + p = k) :
    rowComponent (r • z) j k h = r • rowComponent z j k h := by
  exact value_ext fun _ _ _ _ => rfl

/-- Projection commutes with changing the weights and coefficients. -/
theorem rowComponent_natural (f : U' ⟶ U) (g : L' ⟶ L) (t : B ⟶ B')
    (z : U ⟶ (rows L B).X p) (j k : ℤ) (h : j + p = k) :
    rowComponent (f ≫ z ≫ (rowsMap g t).f p) j k h =
      mapInputs f (g.f j) (degreeMap t k) (rowComponent z j k h) := by
  apply value_ext
  intro a b x y
  rw [value_mapInputs]
  rfl

/-- The module of maps with inner input in degree `j` and target in degree `k`. -/
@[expose] def rowFactor (U : Δ ⥤ (ModuleCat R : Type 1)) (L : Wt) (B : Δ ⥤ Δ ⥤ Ch) (j k : ℤ) :
    ModuleCat.{0} R := ModuleCat.of R (U ⟶ homDiagram (L.X j) (degree B k))

/-- A natural map to a row in degree `p` is a family of natural maps
to the shifted Hom modules, indexed by the inner source degree. -/
def rowEquiv (U : Δ ⥤ (ModuleCat R : Type 1)) (L : Wt) (B : Δ ⥤ Δ ⥤ Ch) (p : ℤ) :
    (U ⟶ (rows L B).X p) ≃ₗ[R]
      (∀ j : ℤ, rowFactor U L B j (j + p)) where
  toFun z j := rowComponent z j (j + p) rfl
  invFun z := rowAssemble fun j k h => h ▸ z j
  left_inv z := by
    apply rowComponent_ext
    intro j k h
    subst k
    rw [rowComponent_rowAssemble]
  right_inv z := by
    funext j
    exact rowComponent_rowAssemble (U := U) (L := L) (B := B) (p := p)
      (fun j k h => h ▸ z j) j (j + p) rfl
  map_add' z w := funext fun j => rowComponent_add z w j (j + p) rfl
  map_smul' r z := funext fun j => rowComponent_smul r z j (j + p) rfl

theorem rowEquiv_apply (z : U ⟶ (rows L B).X p) (j : ℤ) :
    rowEquiv U L B p z j = rowComponent z j (j + p) rfl := by rfl

theorem rowComponent_rowEquiv_symm (z : ∀ j : ℤ, rowFactor U L B j (j + p)) (j : ℤ) :
    rowComponent ((rowEquiv U L B p).symm z) j (j + p) rfl = z j := by
  exact congrFun ((rowEquiv U L B p).apply_symm_apply z) j

end

variable {n : ℤ}

/-- The degree `(i,j)` component, with the common target degree left explicit. -/
def component (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k) :
    K.X i ⟶ homDiagram (L.X j) (degree B k) :=
  rowComponent (z.v i (i + n) rfl) j k (by omega)

theorem component_natural (f : K' ⟶ K) (g : L' ⟶ L) (t : B ⟶ B')
    (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k) :
    component ((doubleMap f g t).f n z) i j k h =
      mapInputs (f.f i) (g.f j) (degreeMap t k) (component z i j k h) :=
  rowComponent_natural (f.f i) g t (z.v i (i + n) rfl) j k (by omega)

/-- Evaluate a double cochain on the two homogeneous inputs. -/
def evaluate (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k)
    (a b : Δ) (x : (K.X i).obj a) (y : (L.X j).obj b) : ((B.obj a).obj b).X k :=
  value (component z i j k h) a b x y

theorem evaluate_eq (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k)
    (a b : Δ) (x : (K.X i).obj a) (y : (L.X j).obj b) :
    evaluate z i j k h a b x y = value (component z i j k h) a b x y := by rfl

theorem evaluate_v (z : Cochain K (rows L B) n) (i j k : ℤ) (h : i + j + n = k)
    (p : ℤ) (hp : i + n = p) (a b : Δ) (x : (K.X i).obj a) (y : (L.X j).obj b) :
    evaluate z i j k h a b x y =
      (((z.v i p hp).app a x : Cochain L ((diagramComplex R).obj (B.obj a)) p).v j k
        (by omega)).app b y := by
  subst p
  rfl

theorem evaluate_ext {z w : Cochain K (rows L B) n}
    (h : ∀ i j k hijk a b x y, evaluate z i j k hijk a b x y =
      evaluate w i j k hijk a b x y) : z = w := by
  refine Cochain.ext _ _ fun i p hip => ?_
  subst p
  refine rowComponent_ext fun j k hjk => value_ext fun a b x y => ?_
  exact h i j k (by omega) a b x y

/-- Assemble arbitrary compatible-degree components. Naturality in both
simplicial variables is already encoded in each component. -/
def assemble (K L : Wt) (B : Δ ⥤ Δ ⥤ Ch) (n : ℤ)
    (z : ∀ i j k : ℤ, i + j + n = k → (K.X i ⟶ homDiagram (L.X j) (degree B k))) :
    Cochain K (rows L B) n :=
  Cochain.mk fun i p hip => rowAssemble fun j k _ => z i j k (by omega)

theorem component_assemble
    (z : ∀ i j k : ℤ, i + j + n = k → (K.X i ⟶ homDiagram (L.X j) (degree B k)))
    (i j k : ℤ) (h : i + j + n = k) :
    component (assemble K L B n z) i j k h = z i j k h := by
  unfold component assemble
  rw [Cochain.mk_v, rowComponent_rowAssemble]

theorem assemble_component (z : Cochain K (rows L B) n) :
    assemble K L B n (component z) = z := by
  apply evaluate_ext
  intro i j k h a b x y
  rw [evaluate_eq, component_assemble, evaluate_eq]

end Masullo.ADII.Higher.Weighted.Interchange
