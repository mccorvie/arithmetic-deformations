module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Sections
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf

/-!
# Totalizing the two rows of small étale sections

ADIV v1, Theorem 5.5.1, p. 32 (`eq:p-et`, lines 1816–1838).
Complete, II.3.8.4.1, p. 211 (`2:eq:p-etale-affine`, lines 17494–17521).

We can take the alternating cofaces directly on the sections of the
two additive sheaves in the larger universe. We prove compatibility
with the termwise lift of the smaller total complex as a natural chain
isomorphism, keeping the maps on both rows.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open CategoryTheory CochainComplex AlgebraicGeometry Opposite AlgebraicTopology
open Stacks.ArtinSchreier Stacks.Cohomology.HigherDirectImagePresheaf

universe u

section Change

private theorem paste {D : Type*} [Category* D] {U V W U' V' W' : D}
    {a : U ⟶ V} {b : V ⟶ W} {a' : U' ⟶ V'} {b' : V' ⟶ W'}
    {x : U ⟶ U'} {y : V ⟶ V'} {z : W ⟶ W'}
    (h : x ≫ a' = a ≫ y) (h' : y ≫ b' = b ≫ z) :
    x ≫ (a' ≫ b') = (a ≫ b) ≫ z := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} {M N : CochainComplex D ℤ}
    (f : K ⟶ K) (g : L ⟶ L) (s : M ⟶ M) (t : N ⟶ N)

local notation "H" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

private theorem cone_natural (x : K ⟶ L) (h : f ≫ x = x ≫ g)
    (h' : (H).map f ≫ (H).map x = (H).map x ≫ (H).map g) :
    (H).map (mappingCone.map f g x x h) ≫ (mappingCone.mapHomologicalComplexIso g F).hom =
      (mappingCone.mapHomologicalComplexIso f F).hom ≫
        mappingCone.map _ _ ((H).map x) ((H).map x) h' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n
  apply mappingCone.ext_from _ (n + 1) n rfl
  · simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]
  · simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]

private def transportCone {A B : CochainComplex D ℤ} (a : A ⟶ A) (b : B ⟶ B)
    (i : A ≅ B) (h : a ≫ i.hom = i.hom ≫ b) : mappingCone a ≅ mappingCone b where
  hom := mappingCone.map a b i.hom i.hom h
  inv := mappingCone.map b a i.inv i.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, h, i.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [i.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [i.inv_hom_id, mappingCone.map_id]

variable (e : (F.mapHomologicalComplex (.up ℤ)).obj K ≅ M)
    (d : (F.mapHomologicalComplex (.up ℤ)).obj L ≅ N)

private def transportFibre (he : (H).map f ≫ e.hom = e.hom ≫ s) :
    (H).obj (mappingCocone f) ≅ mappingCocone s := by
  exact ((F.mapHomologicalComplex (.up ℤ)).commShiftIso (-1 : ℤ)).app (mappingCone f) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso f F ≪≫ transportCone ((H).map f) s e he)

private theorem transportFibre_natural (he : (H).map f ≫ e.hom = e.hom ≫ s)
    (hd : (H).map g ≫ d.hom = d.hom ≫ t) (x : K ⟶ L) (y : M ⟶ N)
    (hx : f ≫ x = x ≫ g) (hy : s ≫ y = y ≫ t)
    (w : (H).map x ≫ d.hom = e.hom ≫ y) :
    (H).map ((mappingCone.map f g x x hx)⟦(-1 : ℤ)⟧') ≫ (transportFibre F g t d hd).hom =
      (transportFibre F f s e he).hom ≫ (mappingCone.map s t y y hy)⟦(-1 : ℤ)⟧' := by
  have hx' : (H).map f ≫ (H).map x = (H).map x ≫ (H).map g := by
    rw [← Functor.map_comp, hx, Functor.map_comp]
  have h : (H).map (mappingCone.map f g x x hx) ≫
        (mappingCone.mapHomologicalComplexIso g F ≪≫ transportCone _ _ d hd).hom =
      (mappingCone.mapHomologicalComplexIso f F ≪≫ transportCone _ _ e he).hom ≫
        mappingCone.map s t y y hy := by
    simp only [Iso.trans_hom, transportCone]
    rw [← Category.assoc, cone_natural F f g x hx hx', Category.assoc, Category.assoc,
      ← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 2
  have h' := congrArg (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  let c := ((H).commShiftIso (-1 : ℤ)).hom
  have hc := c.naturality (mappingCone.map f g x x hx)
  dsimp only [Functor.comp_map] at hc
  exact paste hc h'

end Change

section Rows

variable (C : Type*) [Category* C] [Abelian C]

/-- Alternating cofaces of a diagram of abelian groups, extended by zero. -/
@[expose] def alternate : CosimplicialObject C ⥤ CochainComplex C ℤ :=
  alternatingCofaceMapComplex C ⋙ ComplexShape.embeddingUpNat.extendFunctor C

private theorem alternate_sub {X Y : CosimplicialObject C} (a b : X ⟶ Y) :
    (alternate C).map (a - b) = (alternate C).map a - (alternate C).map b := by
  have h : (alternatingCofaceMapComplex C).map (a - b) =
      (alternatingCofaceMapComplex C).map a - (alternatingCofaceMapComplex C).map b := by
    ext n
    rfl
  rw [alternate, Functor.comp_map, h, Functor.map_sub]
  rfl

variable {C} {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

private def changeRows :
    alternate C ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      (Functor.whiskeringRight _ _ _).obj F ⋙ alternate D := by
  let a := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F
  let E := ComplexShape.embeddingUpNat.extendFunctor D
  refine NatIso.ofComponents (fun X =>
    derivedMapExtendIso F ComplexShape.embeddingUpNat ((alternatingCofaceMapComplex C).obj X) ≪≫
    E.mapIso (a.app X)) ?_
  intro X Y f
  have h := congrArg E.map (a.hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact paste (derivedMapExtendIso_naturality F ((alternatingCofaceMapComplex C).map f)) h

end Rows

variable (p : Nat.Primes)

/-- The terms of both rows are sections of the additive étale sheaf on
the identity étale object. Maps are pullbacks of global functions. -/
@[expose] def etaleRow : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
  functions p ⋙ additiveCoefficients.{u,u+1}

/-- Negative of the Artin–Schreier map, evaluated on the identity
étale object of each affine. This is the arrow whose fibre we take. -/
@[expose] def etaleArrow : etaleRow.{u} p ⟶ etaleRow p where
  app R :=
    let Y := Spec ((modPrime p).obj R)
    (-((artinSchreierMap.{u,u+1} Y p.property (prime_zero_functions p R)).hom.app
      (op (Scheme.Etale.mk (𝟙 Y)))))
  naturality R S f := by
    ext x
    apply ULift.ext
    let a : (functions p).obj R := x.down
    let g := ((functions p).map f).hom
    change -(g a ^ p.val - g a) = g (-(a ^ p.val - a))
    rw [map_neg, map_sub, map_pow]

/-- Totalization with the two actual rows of sections taken in the
larger universe. We take the cone on alternating cochains of
`etaleArrow`, shifted by −1 as in `finiteFixedPoints`. -/
@[expose] def etaleTotal :
    CosimplicialObject CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℤ where
  obj X := (mappingCone ((alternate _).map (Functor.whiskerLeft X (etaleArrow p))))⟦(-1 : ℤ)⟧
  map {X Y} f :=
    let x := (alternate _).map (Functor.whiskerRight f (etaleRow p))
    (mappingCone.map ((alternate _).map (Functor.whiskerLeft X (etaleArrow p)))
      ((alternate _).map (Functor.whiskerLeft Y (etaleArrow p))) x x (by
      dsimp only [x]
      rw [← Functor.map_comp, ← Functor.map_comp, Functor.whiskerLeft_comp_whiskerRight]))⟦(-1 : ℤ)⟧'
  map_id X := by
    simp only [Functor.whiskerRight_id', CategoryTheory.Functor.map_id, mappingCone.map_id]
  map_comp {X Y Z} f g := by
    dsimp only
    rw [← Functor.map_comp, ← mappingCone.map_comp]
    congr 2 <;> rw [Functor.whiskerRight_comp, Functor.map_comp]

section Lift

local notation "U" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

private theorem change_sub {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (V : C ⥤ D) [V.Additive] {K : C} {L : D} (e : V.obj K ⟶ L)
    {a : K ⟶ K} {b : L ⟶ L} (h : V.map a ≫ e = e ≫ b) :
    V.map (𝟙 _ - a) ≫ e = e ≫ (𝟙 _ - b) := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, Category.id_comp,
    h, Preadditive.comp_sub, Category.comp_id]

/-- The column of the two-row complex on one affine. Both maps of
groups in a change of affine are the pullback on sections. -/
@[expose] def etaleColumn :
    CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℤ where
  obj R := (mappingCone ((singleFunctor _ 0).map ((etaleArrow p).app R)))⟦(-1 : ℤ)⟧
  map {R S} f :=
    let x := (singleFunctor _ 0).map ((etaleRow p).map f)
    (mappingCone.map ((singleFunctor _ 0).map ((etaleArrow p).app R))
      ((singleFunctor _ 0).map ((etaleArrow p).app S)) x x (by
      dsimp only [x]
      rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]))⟦(-1 : ℤ)⟧'
  map_id R := by
    simp only [CategoryTheory.Functor.map_id, mappingCone.map_id]
  map_comp {R S T} f g := by
    dsimp only
    rw [← Functor.map_comp, ← mappingCone.map_comp]
    congr 2 <;> rw [Functor.map_comp, Functor.map_comp]

private theorem change_column (R : CommRingCat.{u}) :
    let V := AddCommGrpCat.uliftFunctor.{u+1,u}
    let F := (U).map ((sectionFrobenius p).app R)
    let e := (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).app
      ((U).obj ((functions p).obj R))
    let s := singleFunctor AddCommGrpCat.{u+1} 0
    (V.mapHomologicalComplex _).map (𝟙 _ - (singleFunctor _ 0).map F) ≫ e.hom =
      e.hom ≫ s.map ((etaleArrow p).app R) := by
  intro V F e s
  have h : (etaleArrow p).app R = 𝟙 _ - V.map F := (section_differential p R).symm
  have hh : s.map ((etaleArrow p).app R) = 𝟙 _ - s.map (V.map F) :=
    (congrArg s.map h).trans ((s.map_sub (f := 𝟙 _) (g := V.map F)).trans
      (congrArg (· - s.map (V.map F)) (s.map_id _)))
  have hw : (V.mapHomologicalComplex _).map ((singleFunctor _ 0).map F) ≫ e.hom =
      e.hom ≫ s.map (V.map F) :=
    (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).hom.naturality F
  exact (change_sub (V.mapHomologicalComplex (.up ℤ)) e.hom hw).trans
    (congrArg (e.hom ≫ ·) hh.symm)

/-- The two-term model lifts to the actual étale section groups
compatibly with maps on both terms of the resolution. -/
def liftedColumnIso :
    sectionColumn.{u} p ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _ ≅
      etaleColumn p := by
  let V := AddCommGrpCat.uliftFunctor.{u+1,u}
  let E := HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0
  let e := fun R => E.app ((U).obj ((functions p).obj R))
  let a := fun R => 𝟙 _ - singleGroup.map ((sectionFrobenius p).app R)
  let b := fun R => (singleFunctor _ 0).map ((etaleArrow p).app R)
  refine NatIso.ofComponents (fun R =>
    transportFibre V (a R) (b R) (e R) (change_column p R)) ?_
  intro R S f
  let g := singleGroup.map ((functions p).map f)
  let h := (singleFunctor _ 0).map ((etaleRow p).map f)
  have hg : a R ≫ g = g ≫ a S :=
    FiniteFixed.sub_comm _ _ _
      ((Functor.whiskerRight (sectionFrobenius p) singleGroup).naturality f).symm
  have hh : b R ≫ h = h ≫ b S := by
    dsimp only [b, h]
    rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]
  exact transportFibre_natural V _ _ _ _ (e R) (e S)
    (change_column p R) (change_column p S) g h hg hh
    (E.hom.naturality ((U).map ((functions p).map f)))

attribute [local instance] HasDerivedCategory.standard

/-- Each actual column in the total computes the derived étale sections
of the constant mod-p sheaf on the corresponding affine scheme. -/
def etaleColumnIso (X : CosimplicialObject CommRingCat.{u}) (a : SimplexCategory) :
    EtaleCoefficients.value ((reducedAffine p X).obj (op a)) p.val ≅
      DerivedCategory.Q.obj ((X ⋙ etaleColumn p).obj a) :=
  degreeSectionsIso p X a ≪≫ DerivedCategory.Q.mapIso ((liftedColumnIso p).app (X.obj a))

private theorem change_differential (X : CosimplicialObject CommRingCat.{u}) :
    let A := alternate AddCommGrpCat.{u}
    let B := alternate AddCommGrpCat.{u+1}
    let V := AddCommGrpCat.uliftFunctor.{u+1,u}
    let W := (X ⋙ functions p) ⋙ U
    let F := Functor.whiskerRight (Functor.whiskerLeft X (sectionFrobenius p)) U
    let e := (changeRows V).app W
    (V.mapHomologicalComplex _).map (𝟙 _ - A.map F) ≫ e.hom =
      e.hom ≫ B.map (Functor.whiskerLeft X (etaleArrow p)) := by
  intro A B V W F e
  have h : Functor.whiskerLeft X (etaleArrow p) = 𝟙 _ - Functor.whiskerRight F V :=
    NatTrans.ext (funext fun a => (section_differential p (X.obj a)).symm)
  have h' : (V.mapHomologicalComplex _).map (A.map F) ≫ e.hom =
      e.hom ≫ B.map (Functor.whiskerRight F V) := (changeRows V).hom.naturality F
  have hB : B.map (Functor.whiskerLeft X (etaleArrow p)) =
      𝟙 (B.obj (W ⋙ V)) - B.map (Functor.whiskerRight F V) := by
    have he := congrArg (B.map (X := W ⋙ V) (Y := W ⋙ V)) h
    exact he.trans ((alternate_sub _ _ _).trans
      (congrArg (· - B.map (Functor.whiskerRight F V)) (B.map_id _)))
  exact (change_sub (V.mapHomologicalComplex (.up ℤ)) e.hom h').trans (congrArg (e.hom ≫ ·) hB.symm)

/-- Taking the larger étale sections before forming the cofaces and
the shifted cone gives the same total complex, naturally for all maps
of cosimplicial rings. -/
def liftedTotalIso :
    sectionTotal.{u} p ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex _ ≅
      etaleTotal p := by
  let A := alternate AddCommGrpCat.{u}
  let B := alternate AddCommGrpCat.{u+1}
  let V := AddCommGrpCat.uliftFunctor.{u+1,u}
  let W := fun X : CosimplicialObject CommRingCat.{u} => X ⋙ functions p ⋙ U
  let F := fun X : CosimplicialObject CommRingCat.{u} =>
    Functor.whiskerRight (Functor.whiskerLeft X (sectionFrobenius p)) U
  let a := fun X => 𝟙 _ - A.map (F X)
  let b := fun X => B.map (Functor.whiskerLeft X (etaleArrow p))
  let e := fun X => (changeRows V).app (W X)
  refine NatIso.ofComponents (fun X =>
    transportFibre V (a X) (b X) (e X) (change_differential p X)) ?_
  intro X Y f
  let g := Functor.whiskerRight f (functions p ⋙ U)
  let h := Functor.whiskerRight f (etaleRow p)
  have hg : a X ≫ A.map g = A.map g ≫ a Y :=
    FiniteFixed.sub_comm _ _ _ ((rows.map (sectionFrobenius p)).naturality f).symm
  have hh : b X ≫ B.map h = B.map h ≫ b Y := by
    dsimp only [b, h]
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.whiskerLeft_comp_whiskerRight]
  exact transportFibre_natural V _ _ _ _ (e X) (e Y)
    (change_differential p X) (change_differential p Y) (A.map g) (B.map h) hg hh
    ((changeRows V).hom.naturality g)

end Lift

end Masullo.ADIV.PrimeComparison.ArtinSchreier
