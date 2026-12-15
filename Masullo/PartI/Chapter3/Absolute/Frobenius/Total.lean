module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Differentials
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Cech
import Masullo.PartI.Chapter3.Absolute.Frobenius.Total.Totalization

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`). A semilinear action
on the two successive completions of the affine total complex and
compatibility with the first-row augmentation of (I.1.7.1.3). -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal

open CategoryTheory Masullo.ADII.Affine PrimeAction ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "F(" p ")" => hCompletion ⋙ modulePrimeCompletion p
local notation "T(" p ")" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)

local notation "W(" b ")" => (Fin b ↪o Fin l)

local notation "Hh" => hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "σC(" p ")" => Functor.mapHomologicalComplex (T(p)) (ComplexShape.up ℕ)

local notation "E" => completedFiniteIdentification p U
local notation "D" => finiteCech U ⋙ primeCompletionFunctor p
local notation "old" => normalizedCochains U.cech

private def oldCoeff (a : ℕ) :
    (F(p)).obj ((old).X a) →ₗ[Sh] PC(U.blocks a,p) :=
  (normalizedTerm (D) a).subtype.comp ((E).hom.f a).hom

private theorem oldCoeff_unit (a : ℕ) (x : normalizedCoeff U.cech a) :
    oldCoeff p U a (unit p ((old).X a) x) = toricUnit (U.blocks a) p x.val := by
  let e := (exists_finiteIdentification U).exists.choose
  let y := AdicCompletion.of Ih ((old).X a) x
  let j := (Functor.rightUnitor (finiteCech U)).inv ≫
    Functor.whiskerLeft (finiteCech U) (completionUnit p)
  have he := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (completedFiniteIdentification_unit p U) a) y
  refine (congrArg (fun z : (normalize (D)).X a => z.val) he).trans ?_
  exact (normalizeMap_apply_val j a (e.hom.f a y)).trans
    (congrArg (j.app ⦋a⦌) ((exists_finiteIdentification U).exists.choose_spec a x))

local notation "act" => Iso.hom (E) ≫ ToricCochains.normalizedMap p U ≫
  CategoryTheory.Functor.map (σC(p)) (Iso.inv (E))

private theorem oldCoeff_phi (a : ℕ) (x : (F(p)).obj ((old).X a)) :
    oldCoeff p U a ((act).f a x) =
      toricOperation (U.blocks a) p (oldCoeff p U a x) := by
  have he : (act) ≫ (σC(p)).map (E).hom = (E).hom ≫ ToricCochains.normalizedMap p U := by
    rw [Category.assoc, Category.assoc, ← (σC(p)).map_comp, Iso.inv_hom_id,
      (σC(p)).map_id, Category.comp_id]
  have hv := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he a) x
  refine (congrArg (fun z : (normalize (D)).X a => z.val) hv).trans ?_
  exact ToricCochains.normalizedMap_apply_val p U a ((E).hom.f a x)

attribute [local instance] affineTensorSigns

private def oldRow (a : ℕ) : (old).X a ⟶ (U.column a).X 0 :=
  ModuleCat.ofHom (X := ((old).X a : Type)) (Y := ((U.column a).X 0 : Type))
    { toFun := fun x _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem a x⟩
      map_add' := fun x y => funext fun _ => Subtype.ext
        (map_add (U.blockMap Fin.castSucc) x.val y.val)
      map_smul' := fun s x => funext fun _ => Subtype.ext
        (map_smul (U.blockMap Fin.castSucc) s x.val) }

private theorem iota_row (a : ℕ) :
    U.iota.f a = oldRow U a ≫ U.bicomplex.ιTotal (.up ℕ) a 0 a rfl := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact U.iota_apply a x

private theorem oldRow_val (a : ℕ) (J : W(0)) (y : normalizedCoeff U.cech a) :
    ((oldRow U a y) J).val = U.blockMap (Fin.castSucc : Fin (a+1) → Fin (a+2)) y.val := rfl

private theorem oldRow_unit_value (a : ℕ) (J : W(0)) (y : normalizedCoeff U.cech a) :
    toricUnit (U.blocks (a+1)) p ((oldRow U a y) J).val =
      blocksMap p U Fin.castSucc (toricUnit (U.blocks a) p y.val) := by
  refine (congrArg (toricUnit (U.blocks (a+1)) p) (oldRow_val U a J y)).trans ?_
  exact (blocksMap_unit p U (a := a) (c := a+1) Fin.castSucc y.val).symm

private theorem oldRow_coeff_unit (a : ℕ) (J : W(0)) (y : normalizedCoeff U.cech a) :
    coeff p U a 0 J ((F(p)).map (oldRow U a) (unit p ((old).X a) y)) =
      blocksMap p U Fin.castSucc (oldCoeff p U a (unit p ((old).X a) y)) := by
  refine (congrArg (coeff p U a 0 J) (map_unit p (oldRow U a) y)).trans ?_
  refine (coeff_unit p U a 0 J (oldRow U a y)).trans ?_
  refine (oldRow_unit_value p U a J y).trans ?_
  exact congrArg (blocksMap p U (a := a) (c := a+1) Fin.castSucc) (oldCoeff_unit p U a y).symm

private theorem oldRow_coeff (a : ℕ) (J : W(0)) (x : (F(p)).obj ((old).X a)) :
    coeff p U a 0 J ((F(p)).map (oldRow U a) x) =
      blocksMap p U Fin.castSucc (oldCoeff p U a x) := by
  refine joint_ext p (U.blocks (a+1)) ((old).X a)
    (U.termwise_h_complete (old) (Or.inl rfl) a).surjective
    (fun y => coeff p U a 0 J ((F(p)).map (oldRow U a) y))
    (fun y => blocksMap p U Fin.castSucc (oldCoeff p U a y)) ?_ ?_ ?_ x
  · intro y z
    rw [map_add ((F(p)).map (oldRow U a)).hom, map_add]
  · intro y z
    rw [map_add, map_add]
  · exact oldRow_coeff_unit p U a J

private theorem oldRow_phi (a : ℕ) :
    (F(p)).map (oldRow U a) ≫ component p U a 0 =
      (act).f a ≫ (T(p)).map ((F(p)).map (oldRow U a)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply coeff_ext p U (a := a) (b := 0)
  intro J
  refine (component_coeff p U a 0 J ((F(p)).map (oldRow U a) x)).trans ?_
  refine Eq.trans ?_ (oldRow_coeff p U a J ((act).f a x)).symm
  rw [oldRow_coeff, weighted_old, oldCoeff_phi]

local notation "G(" p ")" => (F(p)) ⋙ (T(p))
attribute [local instance] completion_additive

private theorem horizontal_step (a b : ℕ) :
    (F(p)).map ((U.bicomplex.d a (a+1)).f b) ≫ component p U (a+1) b =
      component p U a b ≫ (G(p)).map ((U.bicomplex.d a (a+1)).f b) := by
  simp only [bicomplex, ofColumns, CochainComplex.of_d]
  exact horizontal p U a b

/-- Paper: Proposition I.3.5.2.2, p. 101. The semilinear Frobenius of
the termwise p-completion of the h-completed total complex of (I.1.7.1.3).
The operation is defined separately on each normalized starred wedge. -/
public def totalFrobenius :
    let Z := (P(p)).obj ((Hh).obj U.affineTotal)
    Z ⟶ (σC(p)).obj Z :=
  CochainComplex.ofHom (diagonal (F(p)) (G(p)) U.bicomplex (component p U))
    (diagonal_comm (F(p)) (G(p)) U.bicomplex (component p U)
      (horizontal_step p U) (vertical p U))

/-- The action on each completed summand is precisely the weighted
bidegree action, including in column zero. -/
public theorem ιTotal_frobenius (a b n : ℕ) (h : a+b = n) :
    (F(p)).map (U.bicomplex.ιTotal (.up ℕ) a b n h) ≫ (totalFrobenius p U).f n =
      component p U a b ≫ (G(p)).map (U.bicomplex.ιTotal (.up ℕ) a b n h) :=
  ι_diagonal (F(p)) (G(p)) U.bicomplex (component p U) a b n h

private theorem paste {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (F G : C₁ ⥤ C₂)
    {X Y Z : C₁} (f : X ⟶ Y) (g : Y ⟶ Z) (m : X ⟶ Z) (e : m = f ≫ g)
    (u : F.obj X ⟶ G.obj X) (v : F.obj Y ⟶ G.obj Y) (w : F.obj Z ⟶ G.obj Z)
    (hf : F.map f ≫ v = u ≫ G.map f) (hg : F.map g ≫ w = v ≫ G.map g) :
    F.map m ≫ w = u ≫ G.map m := by
  rw [e, F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private theorem iota_f (a : ℕ) :
    (F(p)).map (U.iota.f a) ≫ (totalFrobenius p U).f a =
      (act).f a ≫ (G(p)).map (U.iota.f a) :=
  paste (F(p)) (G(p)) (oldRow U a) (U.bicomplex.ιTotal (.up ℕ) a 0 a rfl) (U.iota.f a)
    (iota_row U a) ((act).f a) (component p U a 0) ((totalFrobenius p U).f a)
    (oldRow_phi p U a) (ιTotal_frobenius p U a 0 a rfl)

/-- Paper: Proposition I.3.5.2.2, p. 101. The completed ι square, with
the Čech morphism written as its defining composite through the finite
identification and coefficientwise normalization. -/
public theorem iota_frobenius :
    (P(p)).map ((Hh).map U.iota) ≫ totalFrobenius p U =
      ((E).hom ≫ ToricCochains.normalizedMap p U ≫ (σC(p)).map (E).inv) ≫
        (σC(p)).map ((P(p)).map ((Hh).map U.iota)) := by
  apply HomologicalComplex.hom_ext
  intro a
  exact iota_f p U a

local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Proposition I.3.5.2.2, p. 101. Under localization the completed
first-row inclusion intertwines the total action and `cechFrobenius`. -/
public theorem iota_cechFrobenius_derived :
    (Qh).map ((P(p)).map ((Hh).map U.iota)) ≫ (Qh).map (totalFrobenius p U) =
      (Qh).map (cechFrobenius p U) ≫ (Qh).map ((σC(p)).map ((P(p)).map ((Hh).map U.iota))) := by
  rw [← (Qh).map_comp, iota_frobenius, (Qh).map_comp, cech_formula_derived]

end Masullo.ADII.Scholze.FrobeniusTotal
