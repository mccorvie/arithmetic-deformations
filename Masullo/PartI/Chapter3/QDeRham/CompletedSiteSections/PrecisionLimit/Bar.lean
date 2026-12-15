module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.AffineBar

/-! Cosimplicial replacement with large hom types.

The coefficients in Sec7g_AffineBar and Sec7i_BarLinear have hom types
in Type 0, whereas morphisms of ℐ-algebras live in Type 1. We retain
the small Index, append and uniqueness theorems of Sec7g_AffineBar and
adapt its product and contraction formulas and the coefficient functor
of Sec7i_BarLinear to these larger hom types. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision.Bar

open CategoryTheory Limits Opposite
open Descent.AffineBar (Index)
open scoped Simplicial

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  {E : Type 1} [Category.{1} E] [HasProducts.{0} E]
  (U : C ⥤ D) (F : Cᵒᵖ ⥤ E)
  {Y Z : D} {a b : SimplexCategory}

/-- The coefficient at the first vertex of the chain. -/
@[expose] def coeff {U : C ⥤ D} (s : Index U Y a) : E := F.obj (op (s.chain.obj 0))

/-- Cosimplicial replacement over a fixed base, with product indexed by all chains. -/
@[expose] def atBase (Y : D) : SimplexCategory ⥤ E where
  obj a := ∏ᶜ (coeff F : Index U Y a → E)
  map θ := Pi.lift fun s => Pi.π (coeff F) (s.restrict θ) ≫ F.map (s.first θ).op
  map_id a := by
    apply Pi.hom_ext
    intro s
    erw [Pi.lift_comp_π, Index.first_id, op_id, F.map_id, Category.id_comp]
    exact Pi.π_comp_eqToHom (coeff F) (s.restrict_id)
  map_comp θ φ := by
    apply Pi.hom_ext
    intro s
    erw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      Index.first_comp, op_comp, Functor.map_comp, Category.assoc]
    have h := Pi.π_comp_eqToHom (coeff F) (s.restrict_comp θ φ)
    erw [eqToHom_refl, Category.comp_id] at h
    erw [h]
    rfl

/-- Pullback along any base map. -/
@[expose] def pullback (f : Y ⟶ Z) : atBase U F Z ⟶ atBase U F Y where
  app a := Pi.lift fun s => Pi.π (coeff F) (s.post f)
  naturality a b θ := by
    apply Pi.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc]
    dsimp only [atBase]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    have h := Pi.π_comp_eqToHom (coeff F) (s.restrict_post θ f)
    erw [eqToHom_refl, Category.comp_id] at h
    erw [h]
    rfl

/-- The product diagram on all chains, contravariantly functorial in the base. -/
@[expose] def bar : Dᵒᵖ ⥤ SimplexCategory ⥤ E where
  obj Y := atBase U F Y.unop
  map f := pullback U F f.unop
  map_id Y := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Pi.hom_ext
    intro s
    erw [NatTrans.id_app, Category.id_comp]
    dsimp only [pullback]
    erw [Pi.lift_comp_π]
    have h := Pi.π_comp_eqToHom (coeff F) s.post_id
    erw [eqToHom_refl, Category.comp_id] at h
    exact h
  map_comp f g := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Pi.hom_ext
    intro s
    erw [NatTrans.comp_app, Category.assoc]
    dsimp only [pullback]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
    have h := Pi.π_comp_eqToHom (coeff F) (s.post_comp g.unop f.unop)
    erw [eqToHom_refl, Category.comp_id] at h
    exact h

/-- Projection to the value at a chain's first chart. -/
@[expose] def π {U : C ⥤ D} (s : Index U Y a) :
    ((bar U F).obj (op Y)).obj a ⟶ F.obj (op (s.chain.obj 0)) :=
  Pi.π (coeff F) s

/-- Maps into a level are determined by all their projections. -/
theorem hom_ext {U : C ⥤ D} {F : Cᵒᵖ ⥤ E} {P : E}
    {f g : P ⟶ ((bar U F).obj (op Y)).obj a}
    (h : ∀ s : Index U Y a, f ≫ π F s = g ≫ π F s) : f = g :=
  Pi.hom_ext f g h

/-- Projecting after a simplex operator restricts the chain and pulls the
coefficient back along its first edge. -/
@[reassoc] theorem map_π {U : C ⥤ D} (θ : a ⟶ b) (s : Index U Y b) :
    ((bar U F).obj (op Y)).map θ ≫ π F s =
      π F (s.restrict θ) ≫ F.map (s.first θ).op :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y b =>
    Pi.π (coeff F) (i.restrict θ) ≫ F.map (i.first θ).op) s

/-- Projection after pullback only changes the map to the base. -/
@[reassoc] theorem pullback_π {U : C ⥤ D} (f : Y ⟶ Z) (s : Index U Y a) :
    ((bar U F).map f.op).app a ≫ π F s = π F (s.post f) :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y a => Pi.π (coeff F) (i.post f)) s

section Augmentation

variable [U.Full] [U.Faithful]

/-- Over a base in the image of `U`, the first vertex's structure map
induces the cone on the cosimplicial diagram. -/
@[expose] def augmentationAt (X : C) :
    (Functor.const SimplexCategory).obj (F.obj (op X)) ⟶ (bar U F).obj (op (U.obj X)) where
  app a := Pi.lift fun s : Index U (U.obj X) a => F.map (U.preimage s.base).op
  naturality a b θ := by
    apply hom_ext
    intro s
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, map_π]
    dsimp only [π]
    erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc, ← F.map_comp, ← op_comp]
    erw [← s.first_base θ, Functor.preimage_comp, Functor.preimage_map]

/-- The augmentation is natural for all maps between charts. -/
@[expose] def augmentation :
    F ⋙ Functor.const SimplexCategory ⟶ U.op ⋙ bar U F where
  app X := augmentationAt U F X.unop
  naturality X X' f := by
    refine NatTrans.ext (funext fun a => ?_)
    dsimp only [Functor.comp_map, NatTrans.comp_app, Functor.const_map_app, Functor.op_map]
    apply hom_ext
    intro s
    rw [Category.assoc, Category.assoc, pullback_π]
    dsimp only [π, augmentationAt]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, ← F.map_comp]
    erw [Index.base_post, Functor.preimage_comp s.base (U.map f.unop),
      Functor.preimage_map f.unop, op_comp]
    rfl

/-- The augmentation pulls back along the unique lift of the
structure map from the first chart. -/
@[reassoc] theorem augmentation_π (X : C) (s : Index U (U.obj X) a) :
    ((augmentation U F).app (op X)).app a ≫ π F s = F.map (U.preimage s.base).op :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U (U.obj X) a =>
    F.map (U.preimage i.base).op) s

end Augmentation

open SimplexCategory

/-- The last coface, on projections, just forgets the last chart of the chain. -/
@[reassoc] theorem last_map_π {n : ℕ} (s : Index U Y ⦋n + 1⦌) :
    ((bar U F).obj (op Y)).map (δ (Fin.last (n + 1))) ≫ π F s =
      π F (s.restrict (Index.incl n)) := by
  rw [← Index.incl_eq, map_π]
  have h : s.first (Index.incl n) = 𝟙 (s.chain.obj 0) := s.chain.map_id _
  erw [h, op_id, F.map_id, Category.comp_id]

section Contraction

variable (X : C) {m n : ℕ}

local notation "B" => Functor.obj (bar U F) (op (Functor.obj U X))

/-- Evaluate at the identity chart in degree zero. -/
@[expose] def retraction : (B).obj ⦋0⦌ ⟶ F.obj (op X) :=
  π F (Index.point U X)

variable [U.Full] [U.Faithful]

/-- Evaluation at the identity retracts the augmentation. -/
@[reassoc] theorem augmentation_retraction :
    ((augmentation U F).app (op X)).app ⦋0⦌ ≫ retraction U F X = 𝟙 (F.obj (op X)) := by
  unfold retraction
  erw [augmentation_π]
  change F.map (U.preimage (U.map (𝟙 X) ≫ 𝟙 _)).op = _
  rw [Category.comp_id, Functor.preimage_map, op_id, F.map_id]

/-- Extra codegeneracy in degree `n + 1`, evaluating cochains on strings extended
by the identity chart. -/
def extra (n : ℕ) : (B).obj ⦋n + 1⦌ ⟶ (B).obj ⦋n⦌ :=
  Pi.lift fun s : Index U (U.obj X) ⦋n⦌ =>
    π F s.append ≫ eqToHom (congrArg (coeff F : Index U (U.obj X) ⦋n⦌ → E) s.append_incl)

/-- On any input chain the extra codegeneracy selects its extension. The transport
identifies the unchanged first vertex with the original first vertex. -/
@[reassoc] theorem extra_π_append (s : Index U (U.obj X) ⦋n⦌) :
    extra U F X n ≫ π F s = π F s.append ≫
      eqToHom (congrArg (coeff F : Index U (U.obj X) ⦋n⦌ → E) s.append_incl) := by
  dsimp only [extra, π]
  erw [Pi.lift_comp_π]

/-- Projection formula for the extra codegeneracy, indexed by the extended chain. -/
@[reassoc] theorem extra_π (s : Index U (U.obj X) ⦋n + 1⦌) (hs : s.EndsAtId) :
    extra U F X n ≫ π F (s.restrict (Index.incl n)) = π F s := by
  have h : (s.restrict (Index.incl n)).append = s := by
    rw [Index.incl_eq, hs.restrict_append]
  rw [extra_π_append]
  exact Pi.π_comp_eqToHom (coeff F) h

section

private theorem hom_ext_terminal {P : E} {f g : P ⟶ (B).obj ⦋n⦌}
    (h : ∀ s : Index U (U.obj X) ⦋n + 1⦌, s.EndsAtId →
      f ≫ π F (s.restrict (Index.incl n)) = g ≫ π F (s.restrict (Index.incl n))) :
    f = g := by
  apply hom_ext
  intro r
  exact r.append_incl ▸ h _ r.append_endsAtId

end

/-- The last coface is split by the extra codegeneracy. -/
@[reassoc] theorem last_comp_extra (n : ℕ) :
    (B).map (δ (Fin.last (n + 1))) ≫ extra U F X n = 𝟙 _ := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, extra_π U F X s hs, last_map_π, Category.id_comp]

/-- The extra codegeneracy commutes with any simplex operator extended to
the larger ordinals by sending the new last vertex to the new last vertex. -/
@[reassoc] theorem map_comp_extra (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h : δ (Fin.last (m + 1)) ≫ φ = θ ≫ δ (Fin.last (n + 1)))
    (e : φ.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1)) :
    (B).map φ ≫ extra U F X n = extra U F X m ≫ (B).map θ := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, extra_π U F X s hs, Category.assoc, ← last_map_π U F s,
    ← (B).map_comp_assoc, ← h, (B).map_comp_assoc, map_π, last_map_π_assoc,
    extra_π_assoc U F X _ (hs.restrict φ e)]
  rfl

/-- Cofaces other than the last commute with the contraction. -/
@[reassoc] theorem δ_comp_extra (i : Fin (n + 2)) :
    (B).map (δ i.castSucc) ≫ extra U F X (n + 1) = extra U F X n ≫ (B).map (δ i) := by
  apply map_comp_extra
  · exact (δ_comp_δ (Fin.le_last i)).symm
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))

/-- In degree zero the first coface followed by the contraction factors
through evaluation at the identity and the augmentation. -/
@[reassoc] theorem first_comp_extra :
    (B).map (δ (0 : Fin 2)) ≫ extra U F X 0 =
      retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ := by
  apply hom_ext_terminal
  intro s hs
  have h := (hs.restrict (δ (0 : Fin 2)) rfl).eq_point
  have hn (i : Fin 2) :
      ((augmentation U F).app (op X)).app ⦋0⦌ ≫ (B).map (δ i) =
        ((augmentation U F).app (op X)).app ⦋1⦌ := by
    exact (CategoryTheory.NatTrans.naturality ((augmentation U F).app (op X)) (δ i)).symm.trans
      (Category.id_comp _)
  erw [Category.assoc, extra_π U F X s hs, Category.assoc, ← last_map_π U F s,
    ← Category.assoc (((augmentation U F).app (op X)).app ⦋0⦌), hn, ← hn 0, Category.assoc,
    map_π]
  have hp (i : Index U (U.obj X) ⦋0⦌) (hi : i = Index.point U X) :
      retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ ≫ π F i = π F i := by
    subst i
    change retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ ≫ retraction U F X =
      retraction U F X
    erw [augmentation_retraction, Category.comp_id]
  erw [← Category.assoc (((augmentation U F).app (op X)).app ⦋0⦌), ← Category.assoc, hp _ h]
  rfl

end Contraction

local notation "Δ" => SimplexCategory
variable {F} {G : Cᵒᵖ ⥤ E}

/-- Change coefficients on every chain using the map at its first vertex. -/
@[expose] def barMap (τ : F ⟶ G) : bar U F ⟶ bar U G where
  app Y :=
    { app a := Limits.Pi.map (f := coeff F) (g := coeff G)
        (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
      naturality := by
        intro a b θ
        apply Bar.hom_ext
        intro s
        erw [Category.assoc, Pi.map_π, ← Category.assoc, map_π, Category.assoc,
          τ.naturality, Category.assoc, map_π, Pi.map_π_assoc]
        rfl }
  naturality Y Z f := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Bar.hom_ext
    intro s
    dsimp only [NatTrans.comp_app]
    erw [Category.assoc, Pi.map_π, ← Category.assoc, pullback_π, Category.assoc,
      pullback_π, Pi.map_π]
    rfl

/-- Projection after a coefficient change evaluates the given map on that chart. -/
@[reassoc] theorem barMap_π (τ : F ⟶ G) {Y : D} {a : Δ} (s : Index U Y a) :
    ((barMap U τ).app (op Y)).app a ≫ π G s = π F s ≫ τ.app (op (s.chain.obj 0)) :=
  Pi.map_π (f := coeff F) (g := coeff G) (fun i => τ.app (op (i.chain.obj 0))) s

/-- The bar construction as a functor of the coefficient presheaf. -/
@[expose] def barFunctor (E : Type 1) [Category.{1} E] [HasProducts.{0} E] :
    (Cᵒᵖ ⥤ E) ⥤ Dᵒᵖ ⥤ Δ ⥤ E where
  obj := bar U
  map := barMap U
  map_id F := by
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
    exact Limits.Pi.map_id (f := (coeff F : Index U Y.unop a → E))
  map_comp {F G H} τ σ := by
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
    exact (Limits.Pi.map_comp_map (f := coeff F) (g := coeff G) (h := coeff H)
      (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
      (fun s => σ.app (op (s.chain.obj 0)))).symm

end Masullo.ADII.Higher.IAlgebra.Precision.Bar
