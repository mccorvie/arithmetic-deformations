module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Imports
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Resolution
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-! Theorem I.1.6.4.3, p. 46. Functorial homotopy limits in the integral
commutative ℐ-chain algebra model. -/

public section
noncomputable section
namespace Masullo.ADII.Higher

open CategoryTheory Limits IAlgebra Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emptyI" => FintypeCat.of (Fin 0)

/-- Paper: Theorem I.1.6.4.3, p. 46. Discrete commutative algebras in the
integral model. Each level is concentrated in degree zero. The identifications
carry injections to identities, and carry units, products and algebra maps
to their ordinary counterparts. -/
structure DiscreteAlgebras (R : CommRingCat.{0}) where
  embed : CommAlgCat.{0} R ⥤ ChainAlgebra R
  zero_off (A : CommAlgCat.{0} R) (I : FintypeCat.{0}) (p : ℤ) (hp : p ≠ 0) :
    IsZero (((embed.obj A).level I).X p)
  value (A : CommAlgCat.{0} R) (I : FintypeCat.{0}) :
    ((embed.obj A).level I).X 0 ≅ ModuleCat.of R A
  injection (A : CommAlgCat.{0} R) {I J : FintypeCat.{0}} (u : I ↪ J) :
    ((embed.obj A).rename u).f 0 ≫ (value A J).hom = (value A I).hom
  map_value {A B : CommAlgCat.{0} R} (f : A ⟶ B) (I : FintypeCat.{0}) :
    ((embed.map f).app I).f 0 ≫ (value B I).hom = (value A I).hom ≫ ModuleCat.ofHom f.hom.toLinearMap
  unit_value (A : CommAlgCat.{0} R) : (value A emptyI).hom (embed.obj A).unit = 1
  mul_value (A : CommAlgCat.{0} R) (I J : FintypeCat.{0}) (x : ((embed.obj A).level I).X 0)
      (y : ((embed.obj A).level J).X 0) :
    (value A (FintypeCat.of (I ⊕ J))).hom ((embed.obj A).mul I J 0 0 x y) =
      (value A I).hom x * (value A J).hom y

section DiscreteAlgebraConstruction

variable {R : CommRingCat.{0}}

/-- In degree zero every coefficient is allowed. In other degrees the
coefficient must vanish. This lets multiplication use the same formula in
every degree. -/
private def discreteTerm (A : CommAlgCat.{0} R) (p : ℤ) : Submodule R A where
  carrier := {x | p ≠ 0 → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' hx hy hp := by rw [hx hp, hy hp, add_zero]
  smul_mem' _ _ hx hp := by rw [hx hp, smul_zero]

private def discreteComplex (A : CommAlgCat.{0} R) : CochainComplex (ModuleCat R) ℤ where
  X p := ModuleCat.of R (discreteTerm A p)
  d _ _ := 0

private def discreteValue (A : CommAlgCat.{0} R) :
    (discreteComplex A).X 0 ≅ ModuleCat.of R A where
  hom := ModuleCat.ofHom (discreteTerm A 0).subtype
  inv := ModuleCat.ofHom {
    toFun := fun x => ⟨x, fun hp => (hp rfl).elim⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

private theorem discreteTerm_heq {A : CommAlgCat.{0} R} {p q : ℤ}
    (h : p = q) (x : (discreteComplex A).X p) (y : (discreteComplex A).X q)
    (hxy : x.val = y.val) : HEq x y := by
  subst q
  exact heq_of_eq (Subtype.ext hxy)

private def discreteMul (A : CommAlgCat.{0} R) (p q : ℤ) :
    (discreteComplex A).X p →ₗ[R] (discreteComplex A).X q →ₗ[R] (discreteComplex A).X (p + q) :=
  LinearMap.mk₂ R
    (fun x y => ⟨x.val * y.val, fun hn => by
      by_cases hp : p = 0
      · have hq : q ≠ 0 := fun hq => hn (by rw [hp, hq, add_zero])
        rw [y.property hq, mul_zero]
      · rw [x.property hp, zero_mul]⟩)
    (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
    (fun r x y => Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
    (fun r x y => Subtype.ext (mul_smul_comm r x.val y.val))

private def discreteProduct (A : CommAlgCat.{0} R) : ExternalProduct R where
  level _ := discreteComplex A
  rename _ := 𝟙 _
  rename_id _ := rfl
  rename_comp _ _ := (Category.id_comp _).symm
  positive _ _ := inferInstance
  unit := ⟨1, fun hp => (hp rfl).elim⟩
  mul _ _ := discreteMul A

private theorem discreteProduct_laws (A : CommAlgCat.{0} R) : (discreteProduct A).Laws where
  unit_closed := rfl
  natural _ _ _ _ _ _ := rfl
  left_unit _ p x := discreteTerm_heq (zero_add p) _ x (one_mul x.val)
  right_unit _ p x := discreteTerm_heq (add_zero p) _ x (mul_one x.val)
  assoc _ _ _ p q r x y z :=
    discreteTerm_heq (add_assoc p q r) _ _ (mul_assoc x.val y.val z.val)
  comm _ _ p q x y := by
    apply discreteTerm_heq (add_comm p q)
    by_cases h : Even (p * q)
    · rw [ite_eq_left h, one_smul]
      exact mul_comm x.val y.val
    · have hp : p ≠ 0 := fun hp => h (by rw [hp, zero_mul]; exact ⟨0, rfl⟩)
      have hx := x.property hp
      rw [ite_eq_right h]
      change x.val * y.val = (-1 : ℤ) • (y.val * x.val)
      rw [hx, mul_zero, zero_mul, smul_zero]
  leibniz I J p q x y := by
    have hd (K : FintypeCat.{0}) (i j : ℤ) (z : ((discreteProduct A).level K).X i) :
        ((discreteProduct A).level K).d i j z = 0 := rfl
    rw [hd _ _ _ _, hd I p (p + 1) x, hd J q (q + 1) y]
    simp only [discreteProduct]
    have hx : discreteMul A (p + 1) q 0 y = 0 :=
      LinearMap.map_zero₂ (discreteMul A (p + 1) q) y
    have hy : discreteMul A p (q + 1) x 0 = 0 :=
      LinearMap.map_zero (discreteMul A p (q + 1) x)
    erw [hx, hy]
    have hz {X Y Z : ModuleCat R} (f : X ⟶ Z) (g : Y ⟶ Z) (sign : ℤ) :
        (0 : Z) = f 0 + sign • g 0 := by
      rw [f.hom.map_zero, g.hom.map_zero, smul_zero, add_zero]
    exact hz _ _ _

private def discreteAlgebra (A : CommAlgCat.{0} R) : ChainAlgebra R :=
  ⟨discreteProduct A, discreteProduct_laws A⟩

private def discreteComplexMap {A B : CommAlgCat.{0} R} (f : A ⟶ B) :
    discreteComplex A ⟶ discreteComplex B where
  f p := ModuleCat.ofHom {
    toFun := fun x => ⟨f.hom x.val, fun hp => by rw [x.property hp, map_zero]⟩
    map_add' := fun x y => Subtype.ext (map_add f.hom x.val y.val)
    map_smul' := fun r x => Subtype.ext (f.hom.toLinearMap.map_smul r x.val) }
  comm' _ _ _ := by simp only [discreteComplex, comp_zero, zero_comp]

private def discreteAlgebraMap {A B : CommAlgCat.{0} R} (f : A ⟶ B) :
    ChainAlgebra.Hom (discreteAlgebra A) (discreteAlgebra B) where
  app _ := discreteComplexMap f
  natural _ := (Category.id_comp _).trans (Category.comp_id _).symm
  unit := Subtype.ext (map_one f.hom)
  mul _ _ _ _ x y := Subtype.ext (map_mul f.hom x.val y.val)

private def discreteAlgebras (R : CommRingCat.{0}) : DiscreteAlgebras R where
  embed := {
    obj := discreteAlgebra
    map := discreteAlgebraMap
    map_id _ := ChainAlgebra.Hom.ext (by funext I; ext p x; rfl)
    map_comp _ _ := ChainAlgebra.Hom.ext (by funext I; ext p x; rfl) }
  zero_off _ _ _ hp := ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y => Subtype.ext ((x.property hp).trans (y.property hp).symm)⟩
  value A _ := discreteValue A
  injection A {_} {_} _ := Category.id_comp (discreteValue A).hom
  map_value _ _ := by ext x; rfl
  unit_value _ := rfl
  mul_value _ _ _ _ _ := rfl

end DiscreteAlgebraConstruction

/-- Paper: Theorem I.1.6.4.3, p. 46. For a nonzero coefficient ring, the discrete
base algebra has a nonzero unit. Its external square maps to one and the
inclusion of a singleton into a two-element index is a quasi-isomorphism. -/
theorem discrete_base_witness (R : CommRingCat.{0}) [Nontrivial R] :
    ∃ M : DiscreteAlgebras R,
      let B := CommAlgCat.of R R
      let A := M.embed.obj B
      A.toExternalProduct.Laws ∧ A.unit ≠ 0 ∧
        (M.value B (FintypeCat.of (Fin 0 ⊕ Fin 0))).hom (A.mul emptyI emptyI 0 0 A.unit A.unit) = 1 ∧
        QuasiIso (A.rename (I := FintypeCat.of (Fin 1)) (J := FintypeCat.of (Fin 2)) Fin.castSuccEmb) := by
  refine ⟨discreteAlgebras R, discreteProduct_laws _, ?_, ?_, ?_⟩
  · intro he
    exact one_ne_zero (congrArg Subtype.val he)
  · exact mul_one _
  · exact (inferInstance : QuasiIso (𝟙 (discreteComplex (CommAlgCat.of R R))))

/-- Paper: Theorem I.1.6.4.3, p. 46. The discrete algebra models at Ŝ. -/
structure DiscreteModel where
  presentation : DiscreteAlgebras (CommRingCat.of Sh)

/-- Paper: Theorem I.1.6.4.3, p. 46. Regard an ordinary Ŝ-algebra as a discrete
algebra in the completed-base category. -/
def DiscreteModel.embed (M : DiscreteModel) : CommAlgCat.{0} Sh ⥤ IAlgebra :=
  (DiscreteModel.presentation M).embed ⋙ IAlgebra.presentation.inverse

/-- Paper: Theorem I.1.6.4.3, p. 46. The presentation of the discrete embedding is
naturally the given diagram of degree-zero algebras. -/
theorem DiscreteModel.embed_presentation (M : DiscreteModel) :
    Nonempty (M.embed ⋙ IAlgebra.presentation.functor ≅ (DiscreteModel.presentation M).embed) := by
  exact ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ IAlgebra.presentation.counitIso ≪≫ Functor.rightUnitor _⟩

/-- Paper: Theorem I.1.6.4.3, p. 46. The discrete algebra construction exists
simultaneously for all maps of completed-base algebras. -/
theorem exists_discreteModel : Nonempty DiscreteModel := by
  exact ⟨⟨discreteAlgebras (CommRingCat.of Sh)⟩⟩

/-- Paper: Theorem I.1.6.4.3, p. 46. Algebra totalization, including its universal
property for families of diagrams. For every family the cone represents maps
in the localization of the entire diagram category. Its underlying complex is
naturally equivalent to normalized cochains by a zigzag of quasi-isomorphisms. -/
structure Totalization (M : DiscreteModel) where
  total : (SimplexCategory ⥤ CommAlgCat.{0} Sh) ⥤ IAlgebra
  limit_family (J : Type 1) [Category.{0} J] (F : J ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    IsHomotopyLimit (diagramEquivalences weakEquivalences J)
      ((F ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip) (F ⋙ total)
  comparison : ∃ (W : (SimplexCategory ⥤ CommAlgCat.{0} Sh) ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (l : total ⋙ underlying ⟶ W)
    (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶ W),
    (∀ D, QuasiIso (l.app D)) ∧ (∀ D, QuasiIso (r.app D))

section ChangeDiscreteModel

namespace DiscreteAlgebras

variable {R : CommRingCat.{0}} (P Q : DiscreteAlgebras R)

private def levelMap (A : CommAlgCat.{0} R) (I : FintypeCat.{0}) :
    (P.embed.obj A).level I ⟶ (Q.embed.obj A).level I where
  f p := if hp : p = 0 then by subst p; exact (P.value A I).hom ≫ (Q.value A I).inv else 0
  comm' p q hpq := by
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by
        change p + 1 = q at hpq
        omega
      exact (Q.zero_off A I q hq).eq_of_tgt _ _
    · exact (P.zero_off A I p hp).eq_of_src _ _

private theorem levelMap_value (A : CommAlgCat.{0} R) (I : FintypeCat.{0}) :
    (P.levelMap Q A I).f 0 ≫ (Q.value A I).hom = (P.value A I).hom := by
  change ((P.value A I).hom ≫ (Q.value A I).inv) ≫ (Q.value A I).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem level_ext {A B : CommAlgCat.{0} R} {I J : FintypeCat.{0}}
    {f g : (P.embed.obj A).level I ⟶ (Q.embed.obj B).level J}
    (h : f.f 0 ≫ (Q.value B J).hom = g.f 0 ≫ (Q.value B J).hom) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext p
  by_cases hp : p = 0
  · subst p
    exact (cancel_mono (Q.value B J).hom).mp h
  · exact (P.zero_off A I p hp).eq_of_src _ _

private theorem levelMap_mul (A : CommAlgCat.{0} R) (I J : FintypeCat.{0}) (p q : ℤ)
    (x : ((P.embed.obj A).level I).X p) (y : ((P.embed.obj A).level J).X q) :
    (P.levelMap Q A (FintypeCat.of (I ⊕ J))).f (p + q) ((P.embed.obj A).mul I J p q x y) =
      (Q.embed.obj A).mul I J p q ((P.levelMap Q A I).f p x) ((P.levelMap Q A J).f q y) := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      apply (ModuleCat.mono_iff_injective (Q.value A (FintypeCat.of (I ⊕ J))).hom).mp inferInstance
      have hv (K : FintypeCat.{0}) (z : ((P.embed.obj A).level K).X 0) :
          (Q.value A K).hom ((P.levelMap Q A K).f 0 z) = (P.value A K).hom z :=
        ConcreteCategory.congr_hom (P.levelMap_value Q A K) z
      erw [hv, P.mul_value, Q.mul_value, hv, hv]
    · have := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A J q hq)
      rw [Subsingleton.elim y 0]
      simp only [map_zero]
  · have := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A I p hp)
    rw [Subsingleton.elim x 0]
    simp only [map_zero, LinearMap.zero_apply]

private def algebraMap (A : CommAlgCat.{0} R) :
    P.embed.obj A ⟶ Q.embed.obj A where
  app := P.levelMap Q A
  natural u := by
    apply P.level_ext Q
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, levelMap_value,
      injection, Category.assoc, injection, levelMap_value]
  unit := by
    apply (ModuleCat.mono_iff_injective (Q.value A emptyI).hom).mp inferInstance
    rw [← ModuleCat.comp_apply, levelMap_value, P.unit_value, Q.unit_value]
  mul := P.levelMap_mul Q A

private theorem algebraMap_inv (A : CommAlgCat.{0} R) :
    P.algebraMap Q A ≫ Q.algebraMap P A = 𝟙 _ := by
  apply ChainAlgebra.Hom.ext
  funext I
  change P.levelMap Q A I ≫ Q.levelMap P A I = 𝟙 _
  apply P.level_ext P
  rw [HomologicalComplex.comp_f, Category.assoc, levelMap_value, levelMap_value,
    HomologicalComplex.id_f, Category.id_comp]

/-- The degree-zero identifications determine an isomorphism of discrete embeddings.
It respects every injection and every external product, including opposite nonzero degrees. -/
def embedIso : P.embed ≅ Q.embed := by
  refine NatIso.ofComponents (fun A => ⟨P.algebraMap Q A, Q.algebraMap P A,
    P.algebraMap_inv Q A, Q.algebraMap_inv P A⟩) ?_
  intro A B f
  apply ChainAlgebra.Hom.ext
  funext I
  change (P.embed.map f).app I ≫ P.levelMap Q B I = P.levelMap Q A I ≫ (Q.embed.map f).app I
  apply P.level_ext Q
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, levelMap_value,
    map_value, Category.assoc, map_value, ← Category.assoc, levelMap_value]

end DiscreteAlgebras

/-- Any two discrete models give naturally isomorphic functors to integral ℐ-algebras. -/
def DiscreteModel.embedIso (M N : DiscreteModel) : M.embed ≅ N.embed :=
  Functor.isoWhiskerRight (M.presentation.embedIso N.presentation) IAlgebra.presentation.inverse

end ChangeDiscreteModel

section TransportTotalization

private theorem limit_of_diagram_iso {C J : Type*} [Category* C] [Category* J]
    (W : MorphismProperty C) {D E : J ⥤ C} {A : C} (e : D ≅ E)
    (h : IsHomotopyLimit W D A) : IsHomotopyLimit W E A := by
  obtain ⟨c, hc⟩ := h
  let i := (diagramEquivalences W J).Q.mapIso e
  refine ⟨c ≫ i.hom, fun B => ?_⟩
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Category.assoc] using (Iso.homCongr (Iso.refl _) i).bijective.comp (hc B)

/-- Changing the discrete embedding transports the universal cone in the localization
of the whole family. The total functor and both comparison maps are unchanged. -/
def Totalization.changeModel {M : DiscreteModel} (T : Totalization M) (N : DiscreteModel) :
    Totalization N where
  total := T.total
  limit_family J _ F := by
    let e := (Functor.whiskeringRight SimplexCategory _ _).mapIso (M.embedIso N)
    let i := (flipFunctor J SimplexCategory IAlgebra).mapIso (Functor.isoWhiskerLeft F e)
    exact limit_of_diagram_iso _ i (T.limit_family J F)
  comparison := T.comparison

/-- The discrete model with identity renamings and the original algebra in degree zero. -/
def DiscreteModel.standard : DiscreteModel := ⟨discreteAlgebras (CommRingCat.of Sh)⟩

/-- It suffices to construct one totalization for the explicit degree-zero model. -/
theorem totalization_iff_explicit (M : DiscreteModel) :
    Nonempty (Totalization M) ↔ Nonempty (Totalization DiscreteModel.standard) :=
  ⟨fun ⟨T⟩ => ⟨T.changeModel _⟩, fun ⟨T⟩ => ⟨T.changeModel M⟩⟩

end TransportTotalization

section OrdinalSum

open AugmentedSimplexCategory
local notation "Δ" => SimplexCategory

private theorem sum_id (m n : Δ) : tensorHomOf (𝟙 m) (𝟙 n) = 𝟙 (tensorObjOf m n) :=
  tensor_id (.of m) (.of n)

private theorem sum_comp {i j k m n p : Δ}
    (f : i ⟶ j) (g : m ⟶ n) (u : j ⟶ k) (v : n ⟶ p) :
    tensorHomOf f g ≫ tensorHomOf u v = tensorHomOf (f ≫ u) (g ≫ v) :=
  tensorHom_comp_tensorHom (inclusion.map f) (inclusion.map g) (inclusion.map u) (inclusion.map v)

private theorem front_sum {i j m n : Δ} (f : i ⟶ j) (g : m ⟶ n) :
    inl' i m ≫ tensorHomOf f g = f ≫ inl' j n :=
  inl_comp_tensorHom (inclusion.map f) (inclusion.map g)

private theorem back_sum {i j m n : Δ} (f : i ⟶ j) (g : m ⟶ n) :
    inr' i m ≫ tensorHomOf f g = g ≫ inr' j n :=
  inr_comp_tensorHom (inclusion.map f) (inclusion.map g)

/-- The diagram of ordinal sums. Each variable ranges over nonempty finite ordinals. -/
def ordinalSum : Δ ⥤ Δ ⥤ Δ where
  obj i := {
    obj := tensorObjOf i
    map := fun f => tensorHomOf (𝟙 i) f
    map_id := sum_id i
    map_comp := fun f g => by rw [sum_comp, Category.id_comp] }
  map {i j} f := {
    app := fun m => tensorHomOf f (𝟙 m)
    naturality := fun m n g => by
      change tensorHomOf (𝟙 i) g ≫ tensorHomOf f (𝟙 n) = tensorHomOf f (𝟙 m) ≫ tensorHomOf (𝟙 j) g
      rw [sum_comp, sum_comp, Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp] }
  map_id i := NatTrans.ext (funext (sum_id i))
  map_comp f g := by
    apply NatTrans.ext
    funext m
    exact (sum_comp f (𝟙 m) g (𝟙 m) |>.trans (by rw [Category.id_comp])).symm

/-- The ordinal sum concatenates the two nonempty lists of vertices. -/
theorem ordinalSum_obj (m n : Δ) : (ordinalSum.obj m).obj n = .mk (m.len + n.len + 1) := by rfl

/-- Inclusion of the first block of vertices. -/
def firstBlock (m n : Δ) : m ⟶ (ordinalSum.obj m).obj n := inl' m n

/-- Inclusion of the second block of vertices. -/
def secondBlock (m n : Δ) : n ⟶ (ordinalSum.obj m).obj n := inr' m n

/-- The first block preserves vertex numbers. -/
theorem firstBlock_val (m n : Δ) (i : Fin (m.len + 1)) :
    ((firstBlock m n).toOrderHom i).val = i.val := by
  change ((inl' m n).toOrderHom i).val = _
  rw [inl'_eval]
  rfl

/-- The second block starts just after the last vertex of the first block. -/
theorem secondBlock_val (m n : Δ) (i : Fin (n.len + 1)) :
    ((secondBlock m n).toOrderHom i).val = m.len + 1 + i.val := by
  change ((inr' m n).toOrderHom i).val = _
  rw [inr'_eval]
  rfl

/-- An arrow out of the sum is determined by its two restrictions. -/
theorem ordinalSum_hom_ext {m n k : Δ} (f g : (ordinalSum.obj m).obj n ⟶ k)
    (h₁ : firstBlock m n ≫ f = firstBlock m n ≫ g)
    (h₂ : secondBlock m n ≫ f = secondBlock m n ≫ g) : f = g :=
  tensorObj_hom_ext (x := .of m) (y := .of n) (z := .of k) f g h₁ h₂

/-- The first block is natural in both arguments. -/
theorem firstBlock_map {m n m' n' : Δ} (f : m ⟶ m') (g : n ⟶ n') :
    firstBlock m n ≫ (ordinalSum.map f).app n ≫ (ordinalSum.obj m').map g =
      f ≫ firstBlock m' n' := by
  change inl' m n ≫ tensorHomOf f (𝟙 n) ≫ tensorHomOf (𝟙 m') g = f ≫ inl' m' n'
  rw [sum_comp, Category.comp_id, Category.id_comp, front_sum]

/-- The second block is natural in both arguments. -/
theorem secondBlock_map {m n m' n' : Δ} (f : m ⟶ m') (g : n ⟶ n') :
    secondBlock m n ≫ (ordinalSum.map f).app n ≫ (ordinalSum.obj m').map g =
      g ≫ secondBlock m' n' := by
  change inr' m n ≫ tensorHomOf f (𝟙 n) ≫ tensorHomOf (𝟙 m') g = g ≫ inr' m' n'
  rw [sum_comp, Category.comp_id, Category.id_comp, back_sum]

variable {C : Type*} [Category* C]

/-- The map from the constant diagram on X(m) into the m-th row. -/
def frontRow (X : Δ ⥤ C) (m : Δ) :
    (Functor.const Δ).obj (X.obj m) ⟶ ordinalSum.obj m ⋙ X where
  app n := X.map (inl' m n)
  naturality n n' f := by
    change 𝟙 (X.obj m) ≫ X.map (inl' m n') = X.map (inl' m n) ≫ X.map (tensorHomOf (𝟙 m) f)
    rw [Category.id_comp, ← X.map_comp, front_sum, Category.id_comp]

/-- The map from the constant diagram on X(n) into the n-th column. -/
def backColumn (X : Δ ⥤ C) (n : Δ) :
    (Functor.const Δ).obj (X.obj n) ⟶ ordinalSum.flip.obj n ⋙ X where
  app m := X.map (inr' m n)
  naturality m m' f := by
    change 𝟙 (X.obj n) ≫ X.map (inr' m' n) = X.map (inr' m n) ≫ X.map (tensorHomOf f (𝟙 n))
    rw [Category.id_comp, ← X.map_comp, back_sum, Category.id_comp]

/-- The augmentation of a row is induced by the first block. -/
theorem frontRow_app (X : Δ ⥤ C) (m n : Δ) : (frontRow X m).app n = X.map (firstBlock m n) := by rfl

/-- The augmentation of a column is induced by the second block. -/
theorem backColumn_app (X : Δ ⥤ C) (m n : Δ) : (backColumn X n).app m = X.map (secondBlock m n) := by rfl

variable (T : (Δ ⥤ C) ⥤ C)

/-- Resolve a diagram X at m by totalizing n ↦ X([m] + [n]), with ordinal sum. -/
private def sumResolution : (Δ ⥤ C) ⥤ Δ ⥤ C :=
  Functor.whiskeringRight Δ Δ C ⋙ (Functor.whiskeringLeft _ _ _).obj ordinalSum ⋙
    (Functor.whiskeringRight Δ _ _).obj T

private def fromDiagram (η : 𝟭 C ⟶ Functor.const Δ ⋙ T) :
    𝟭 _ ⟶ sumResolution T where
  app X := {
    app := fun m => η.app (X.obj m) ≫ T.map (frontRow X m)
    naturality := fun m n f => by
      let g := (Functor.whiskeringRight Δ _ _).obj X
      have h : (Functor.const Δ).map (X.map f) ≫ frontRow X n =
          frontRow X m ≫ g.map (ordinalSum.map f) := by
        apply NatTrans.ext
        funext k
        change X.map f ≫ X.map (inl' n k) = X.map (inl' m k) ≫ X.map (tensorHomOf f (𝟙 k))
        rw [← X.map_comp, ← X.map_comp, front_sum]
      change X.map f ≫ η.app _ ≫ _ = (_ ≫ _) ≫ T.map (g.map (ordinalSum.map f))
      have hη := η.naturality (X.map f)
      rw [Functor.id_map, Functor.comp_map] at hη
      rw [← Category.assoc, hη, Category.assoc, ← T.map_comp, h,
        T.map_comp, Category.assoc] }
  naturality X Y f := by
    apply NatTrans.ext
    funext m
    let g := Functor.whiskerLeft (ordinalSum.obj m) f
    have h : (Functor.const Δ).map (f.app m) ≫ frontRow Y m =
        frontRow X m ≫ g := by
      apply NatTrans.ext
      funext n
      exact (f.naturality (inl' m n)).symm
    change f.app m ≫ η.app _ ≫ _ = (_ ≫ _) ≫ T.map g
    have hη := η.naturality (f.app m)
    rw [Functor.id_map, Functor.comp_map] at hη
    rw [← Category.assoc, hη, Category.assoc, ← T.map_comp, h,
      T.map_comp, Category.assoc]

private def secondInclusion (X : Δ ⥤ C) :
    (Functor.const Δ).obj X ⟶ ordinalSum ⋙ (Functor.whiskeringRight _ _ _).obj X where
  app m := {
    app := fun n => X.map (inr' m n)
    naturality := fun n n' f => by
      change X.map f ≫ X.map (inr' m n') = X.map (inr' m n) ≫ X.map (tensorHomOf (𝟙 m) f)
      rw [← X.map_comp, ← X.map_comp, back_sum] }
  naturality m m' f := by
    apply NatTrans.ext
    funext n
    change 𝟙 (X.obj n) ≫ X.map (inr' m' n) = X.map (inr' m n) ≫ X.map (tensorHomOf f (𝟙 n))
    rw [Category.id_comp, ← X.map_comp, back_sum, Category.id_comp]

private def fromTotal : T ⋙ Functor.const Δ ⟶ sumResolution T where
  app X := (Functor.constComp Δ X T).inv ≫ Functor.whiskerRight (secondInclusion X) T
  naturality X Y f := by
    apply NatTrans.ext
    funext m
    change T.map f ≫ 𝟙 _ ≫ T.map ((secondInclusion Y).app m) =
      (𝟙 _ ≫ T.map ((secondInclusion X).app m)) ≫ T.map (Functor.whiskerLeft (ordinalSum.obj m) f)
    rw [Category.id_comp, Category.id_comp]
    rw [← T.map_comp, ← T.map_comp]
    apply congrArg T.map
    apply NatTrans.ext
    funext n
    exact (f.naturality (inr' m n)).symm

/-- A cosimplicial total functor computes coherent limits of families if it preserves
weak equivalences, has a weak unit on constants, inverts the two ordinal-sum
augmentations, and detects the same weak equivalences in either order of iteration. -/
theorem limit_family_of_ordinalSum (W : MorphismProperty C) [W.IsMultiplicative]
    (hT : ∀ {X Y} (f : X ⟶ Y), diagramEquivalences W Δ f → W (T.map f))
    (η : 𝟭 C ⟶ Functor.const Δ ⋙ T) (hη : ∀ A, W (η.app A))
    (hfront : ∀ X m, W (T.map (frontRow X m)))
    (hback : ∀ X n, W (T.map (backColumn X n)))
    (hswap : ∀ {X Y : Δ ⥤ Δ ⥤ C} (f : X ⟶ Y),
      W (T.map (Functor.whiskerRight ((flipFunctor _ _ _).map f) T)) →
      W (T.map (Functor.whiskerRight f T)))
    {J : Type*} [Category* J] (X : J ⥤ Δ ⥤ C) :
    IsHomotopyLimit (diagramEquivalences W J) X.flip (X ⋙ T) := by
  refine limit_family_of_resolution W T hT η hη (sumResolution T) (fromTotal T)
    (fromDiagram T η) ?_ ?_ ?_ X
  · exact fun Y m => W.comp_mem _ _ (hη (Y.obj m)) (hfront Y m)
  · intro A m
    exact W.comp_mem _ _ (W.id_mem _) (hT ((secondInclusion ((Functor.const Δ).obj A)).app m)
      (fun _ => W.id_mem A))
  · intro Y
    change W (T.map ((Functor.constComp Δ Y T).inv ≫ Functor.whiskerRight (secondInclusion Y) T))
    rw [T.map_comp]
    exact W.comp_mem _ _ (hT _ (fun _ => W.id_mem _))
      (hswap (secondInclusion Y) (hT _ (fun n => hback Y n)))

end OrdinalSum

section IntegralTotalization

local notation "Δ" => SimplexCategory

private theorem multiplicative_weak : weakEquivalences.IsMultiplicative :=
  inferInstanceAs
    (((HomologicalComplex.quasiIso (ModuleCat Sh) (ComplexShape.up ℤ)).inverseImage underlying).IsMultiplicative)

/-- Restrict a homotopical total functor on integral ℐ-algebras to the explicit discrete
model, then transport to any discrete model. The iterated-total test is on weak equivalences,
so an interchange isomorphism on the underlying complexes suffices. -/
theorem totalization_of_ordinalSum
    (T : (Δ ⥤ IAlgebra) ⥤ IAlgebra)
    (hT : ∀ {X Y} (f : X ⟶ Y), diagramEquivalences weakEquivalences Δ f →
      weakEquivalences (T.map f))
    (η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ T) (hη : ∀ A, weakEquivalences (η.app A))
    (hfront : ∀ X m, weakEquivalences (T.map (frontRow X m)))
    (hback : ∀ X n, weakEquivalences (T.map (backColumn X n)))
    (hswap : ∀ {X Y : Δ ⥤ Δ ⥤ IAlgebra} (f : X ⟶ Y),
      weakEquivalences (T.map (Functor.whiskerRight ((flipFunctor _ _ _).map f) T)) →
      weakEquivalences (T.map (Functor.whiskerRight f T)))
    (comparison : ∃ (W : (Δ ⥤ CommAlgCat.{0} Sh) ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (l : (Functor.whiskeringRight Δ _ _).obj DiscreteModel.standard.embed ⋙ T ⋙ underlying ⟶ W)
      (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶ W),
      (∀ D, QuasiIso (l.app D)) ∧ (∀ D, QuasiIso (r.app D)))
    (M : DiscreteModel) : Nonempty (Totalization M) := by
  have := multiplicative_weak
  apply (totalization_iff_explicit M).mpr
  let E := (Functor.whiskeringRight Δ _ _).obj DiscreteModel.standard.embed
  exact ⟨⟨E ⋙ T, fun J _ F => limit_family_of_ordinalSum T weakEquivalences hT η hη
    hfront hback hswap (F ⋙ E), comparison⟩⟩

end IntegralTotalization

section DegreeZeroComparison

open HomologicalComplex

/-- The ordinary underlying module functor followed by extension to a complex
supported in degree zero. This description has no dependence on a discrete model. -/
@[expose] def discreteModules : CommAlgCat.{0} Sh ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  forget₂ (CommAlgCat.{0} Sh) (AlgCat.{0} Sh) ⋙ forget₂ (AlgCat.{0} Sh) (ModuleCat.{0} Sh) ⋙
    single (ModuleCat Sh) (ComplexShape.up ℤ) 0

variable (P : DiscreteAlgebras (CommRingCat.of Sh))
local notation "oneI" => FintypeCat.of (Fin 1)

private def singleIso (A : CommAlgCat.{0} Sh) :
    (P.embed.obj A).level oneI ≅ discreteModules.obj A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => if hp : p = 0 then by
        subst p
        exact P.value A oneI ≪≫ (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of Sh A)).symm
      else (P.zero_off A oneI p hp).iso
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of Sh A) p hp))
    (fun i j hij => by
      by_cases hi : i = 0
      · change i + 1 = j at hij
        exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of Sh A) j
          (by omega)).eq_of_tgt _ _
      · exact (P.zero_off A oneI i hi).eq_of_src _ _)

private def singleNatIso : P.embed ⋙ ChainAlgebra.evaluation (CommRingCat.of Sh) ≅ discreteModules := by
  refine NatIso.ofComponents (singleIso P) ?_
  intro A B f
  apply to_single_hom_ext
  let S₀ := single (ModuleCat Sh) (ComplexShape.up ℤ) 0
  let i (Z : CommAlgCat.{0} Sh) := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of Sh Z)
  change ((P.embed.map f).app oneI).f 0 ≫ (P.value B oneI).hom ≫ (i B).inv =
    ((P.value A oneI).hom ≫ (i A).inv) ≫ (S₀.map (ModuleCat.ofHom f.hom.toLinearMap)).f 0
  rw [← Category.assoc, P.map_value]
  simp only [S₀, single_map_f_self, i, Category.assoc, Iso.inv_hom_id_assoc]

/-- All discrete presentations recover the same degree-zero complex, naturally
in ordinary algebra maps. -/
def DiscreteModel.underlyingIso (M : DiscreteModel) : M.embed ⋙ underlying ≅ discreteModules :=
  Functor.isoWhiskerRight (M.embed_presentation.some) (ChainAlgebra.evaluation (CommRingCat.of Sh)) ≪≫
    singleNatIso M.presentation

end DegreeZeroComparison

section WeightedTotalization

local notation "Δ" => SimplexCategory
local notation "oneI" => FintypeCat.of (Fin 1)

/-- Total functors indexed by finite sets. For example, the intended weights are
tensor powers of simplex chains. Only maps from a singleton must induce
quasi-isomorphisms when varying the weight. -/
structure SimplexWeights (R : CommRingCat.{0}) where
  total (I : FintypeCat.{0}) :
    (Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) ⥤ CochainComplex (ModuleCat.{0} R) ℤ
  extend {I J : FintypeCat.{0}} (u : I ↪ J) : total I ⟶ total J
  extend_id (I : FintypeCat.{0}) : extend (I := I) (J := I) (Function.Embedding.refl I) = 𝟙 _
  extend_comp {I J K : FintypeCat.{0}} (u : I ↪ J) (v : J ↪ K) :
    extend (I := I) (J := K) (u.trans v) = extend (I := I) (J := J) u ≫ extend (I := J) (J := K) v
  point {I : FintypeCat.{0}} (u : oneI ↪ I) (X) : QuasiIso ((extend u).app X)
  invariant {X Y : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) :
    (∀ m, QuasiIso (f.app m)) → QuasiIso ((total oneI).map f)

namespace SimplexWeights

variable {R : CommRingCat.{0}} (P : SimplexWeights R)

private def pick (I : FintypeCat.{0}) (hI : Nonempty I) : oneI ↪ I :=
  ⟨fun _ => Classical.choice hI, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Keeping the coefficients fixed, every injection with nonempty source
induces a quasi-isomorphism of totals. -/
theorem extend_positive {I J : FintypeCat.{0}} (u : I ↪ J) (hI : Nonempty I)
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    QuasiIso ((P.extend u).app X) := by
  let i := pick I hI
  have hi := P.point i X
  have hu := P.point (I := J) (i.trans u) X
  rw [P.extend_comp i u, NatTrans.comp_app] at hu
  exact (quasiIso_iff_comp_left _ _).mp hu

/-- At every nonempty index the total preserves objectwise quasi-isomorphisms,
by naturality with respect to any point of that index. -/
theorem invariant_positive (I : FintypeCat.{0}) (hI : Nonempty I)
    {X Y : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) (hf : ∀ m, QuasiIso (f.app m)) :
    QuasiIso ((P.total I).map f) := by
  let i := pick I hI
  have := P.point i X
  have := P.point i Y
  have := P.invariant f hf
  rw [← quasiIso_iff_comp_left ((P.extend i).app X), ← (P.extend i).naturality f]
  infer_instance

/-- Retain the finite-set index I in each cosimplicial degree. -/
@[expose] def coefficients (I : FintypeCat.{0}) :
    ChainAlgebra R ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj A := A.level I
  map f := f.app I

/-- Change the finite-set index in all cosimplicial degrees at once. -/
@[expose] def changeIndex {I J : FintypeCat.{0}} (u : I ↪ J) :
    coefficients (R := R) I ⟶ coefficients J where
  app A := A.rename u
  naturality _ _ f := (f.natural u).symm

/-- Apply the total of weight I to the diagram of coefficients at I. -/
@[expose] def level (I : FintypeCat.{0}) :
    (Δ ⥤ ChainAlgebra R) ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  (Functor.whiskeringRight Δ _ _).obj (coefficients I) ⋙ P.total I

/-- In changing index, first rename coefficients and then change the weight. -/
@[expose] def rename {I J : FintypeCat.{0}} (u : I ↪ J) : P.level I ⟶ P.level J :=
  Functor.whiskerRight ((Functor.whiskeringRight Δ _ _).map (changeIndex u)) (P.total I) ≫
    Functor.whiskerLeft _ (P.extend u)

private theorem rename_app {I J : FintypeCat.{0}} (u : I ↪ J) (X : Δ ⥤ ChainAlgebra R) :
    (P.rename u).app X =
      (P.total I).map (Functor.whiskerLeft X (changeIndex u)) ≫ (P.extend u).app (X ⋙ coefficients J) :=
  rfl

/-- Identity injections act by the identity on the total. -/
theorem rename_id (I : FintypeCat.{0}) (X : Δ ⥤ ChainAlgebra R) :
    (P.rename (I := I) (J := I) (Function.Embedding.refl I)).app X = 𝟙 _ := by
  have h : Functor.whiskerLeft X (changeIndex (I := I) (J := I) (Function.Embedding.refl I)) =
      𝟙 (X ⋙ coefficients I) := by
    apply NatTrans.ext
    funext m
    exact (X.obj m).rename_id I
  rw [rename_app, h, (P.total I).map_id, P.extend_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- Functoriality in injections uses naturality of the extension of weights. -/
theorem rename_comp {I J K : FintypeCat.{0}} (u : I ↪ J) (v : J ↪ K)
    (X : Δ ⥤ ChainAlgebra R) :
    (P.rename (I := I) (J := K) (u.trans v)).app X =
      (P.rename u).app X ≫ (P.rename v).app X := by
  have h : Functor.whiskerLeft X (changeIndex (I := I) (J := K) (u.trans v)) =
      Functor.whiskerLeft X (changeIndex u) ≫ Functor.whiskerLeft X (changeIndex v) := by
    apply NatTrans.ext
    funext m
    exact (X.obj m).rename_comp u v
  rw [rename_app, rename_app, rename_app, h, (P.total I).map_comp, P.extend_comp u v, NatTrans.comp_app]
  erw [Category.assoc, Category.assoc, (P.extend u).naturality_assoc (Functor.whiskerLeft X (changeIndex v))]
  rfl

/-- Positivity uses the original diagram's positivity for the coefficient map and
the singleton comparison for the change of weights. -/
theorem rename_positive {I J : FintypeCat.{0}} (u : I ↪ J) (hI : Nonempty I)
    (X : Δ ⥤ ChainAlgebra R) : QuasiIso ((P.rename u).app X) := by
  rw [rename_app]
  have := P.invariant_positive I hI (Functor.whiskerLeft X (changeIndex u))
    (fun m => (X.obj m).positive u hI)
  have := P.extend_positive u hI (X ⋙ coefficients J)
  exact quasiIso_comp ((P.total I).map (Functor.whiskerLeft X (changeIndex u)))
    ((P.extend u).app (X ⋙ coefficients J))

/-- The positive diagram on which to supply a closed unit and external products.
All its level maps are functorial in X and natural for the renamings. -/
@[expose] def diagram (X : Δ ⥤ ChainAlgebra R) : InjectionDiagram R where
  level I := (P.level I).obj X
  rename u := (P.rename u).app X
  rename_id I := P.rename_id I X
  rename_comp u v := P.rename_comp u v X
  positive u hI := P.rename_positive u hI X

/-- The additional operations needed on the positive diagram. The laws are precisely
the external product laws in Section 7.2, with compatibility for maps of inputs. -/
structure Operations where
  unit (X : Δ ⥤ ChainAlgebra R) : ((P.level emptyI).obj X).X 0
  mul (X : Δ ⥤ ChainAlgebra R) (I J : FintypeCat.{0}) (p q : ℤ) :
    ((P.level I).obj X).X p →ₗ[R] ((P.level J).obj X).X q →ₗ[R]
      ((P.level (FintypeCat.of (I ⊕ J))).obj X).X (p + q)
  laws (X : Δ ⥤ ChainAlgebra R) :
    ExternalProduct.Laws (R := R) ⟨P.diagram X, unit X, mul X⟩
  map_unit {X Y : Δ ⥤ ChainAlgebra R} (f : X ⟶ Y) :
    ((P.level emptyI).map f).f 0 (unit X) = unit Y
  map_mul {X Y : Δ ⥤ ChainAlgebra R} (f : X ⟶ Y) (I J : FintypeCat.{0}) (p q : ℤ)
      (x : ((P.level I).obj X).X p) (y : ((P.level J).obj X).X q) :
    ((P.level (FintypeCat.of (I ⊕ J))).map f).f (p + q) (mul X I J p q x y) =
      mul Y I J p q (((P.level I).map f).f p x) (((P.level J).map f).f q y)

variable (op : P.Operations)

/-- Assembly of a positive commutative ℐ-algebra from the weighted totals. -/
@[expose] def algebra (X : Δ ⥤ ChainAlgebra R) : ChainAlgebra R :=
  ⟨⟨P.diagram X, op.unit X, op.mul X⟩, op.laws X⟩

/-- The external operations yield strict functoriality in cosimplicial algebras. -/
@[expose] def functor : (Δ ⥤ ChainAlgebra R) ⥤ ChainAlgebra R where
  obj := P.algebra op
  map f := {
    app := fun I => (P.level I).map f
    natural := fun u => ((P.rename u).naturality f).symm
    unit := op.map_unit f
    mul := op.map_mul f }
  map_id X := ChainAlgebra.Hom.ext (funext (fun I => (P.level I).map_id X))
  map_comp f g := ChainAlgebra.Hom.ext (funext (fun I => (P.level I).map_comp f g))

/-- The underlying complex of the assembled algebra is the singleton total,
naturally in the entire cosimplicial algebra. -/
theorem evaluation_functor :
    P.functor op ⋙ ChainAlgebra.evaluation R =
      (Functor.whiskeringRight Δ _ _).obj (ChainAlgebra.evaluation R) ⋙ P.total oneI := rfl

section CompletedBase

variable (D : SimplexWeights (CommRingCat.of Sh)) (operations : D.Operations)

/-- The weighted algebra functor over the completed base. -/
@[expose] def integral : (Δ ⥤ IAlgebra) ⥤ IAlgebra :=
  (Functor.whiskeringRight Δ _ _).obj IAlgebra.presentation.functor ⋙
    D.functor operations ⋙ IAlgebra.presentation.inverse

/-- At a singleton, the presentation equivalence cancels and only the total functor
on unbounded complexes remains. -/
def integralUnderlying : D.integral operations ⋙ underlying ≅
    (Functor.whiskeringRight Δ _ _).obj underlying ⋙ D.total oneI :=
  Functor.isoWhiskerLeft
    ((Functor.whiskeringRight Δ _ _).obj IAlgebra.presentation.functor ⋙ D.functor operations)
    (Functor.isoWhiskerRight IAlgebra.presentation.counitIso
      (ChainAlgebra.evaluation (CommRingCat.of Sh)))

/-- Weak equivalence of the algebra map can be read off on the singleton total. -/
theorem integral_weak_iff {X Y : Δ ⥤ IAlgebra} (f : X ⟶ Y) :
    weakEquivalences ((D.integral operations).map f) ↔
      QuasiIso ((D.total oneI).map (Functor.whiskerRight f underlying)) := by
  let e := D.integralUnderlying operations
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)

/-- Iteration commutes with passing to the underlying complexes. This identification
is only used to detect weak equivalences. It requires no algebra structure on a swap. -/
private theorem iterated_weak_iff {X Y : Δ ⥤ Δ ⥤ IAlgebra} (f : X ⟶ Y) :
    weakEquivalences ((D.integral operations).map (Functor.whiskerRight f (D.integral operations))) ↔
      QuasiIso ((D.total oneI).map (Functor.whiskerRight
        (Functor.whiskerRight f ((Functor.whiskeringRight Δ _ _).obj underlying)) (D.total oneI))) := by
  rw [integral_weak_iff]
  let e := D.integralUnderlying operations
  let i := (Functor.whiskeringRight Δ _ _).mapIso e
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((D.total oneI).mapIso (i.app X)) ((D.total oneI).mapIso (i.app Y))
      (by
        have h := congrArg (D.total oneI).map (i.hom.naturality f).symm
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
        exact h))

private theorem front_weak
    (h : ∀ X m, QuasiIso ((D.total oneI).map (frontRow X m)))
    (X : Δ ⥤ IAlgebra) (m : Δ) :
    weakEquivalences ((D.integral operations).map (frontRow X m)) := by
  rw [integral_weak_iff]
  have hcomp : Functor.whiskerRight (frontRow X m) underlying =
      (Functor.constComp Δ (X.obj m) underlying).hom ≫ frontRow (X ⋙ underlying) m := by
    apply NatTrans.ext
    funext n
    exact (Category.id_comp _).symm
  rw [hcomp, CategoryTheory.Functor.map_comp, quasiIso_iff_comp_left]
  exact h _ _

private theorem back_weak
    (h : ∀ X n, QuasiIso ((D.total oneI).map (backColumn X n)))
    (X : Δ ⥤ IAlgebra) (n : Δ) :
    weakEquivalences ((D.integral operations).map (backColumn X n)) := by
  rw [integral_weak_iff]
  have hcomp : Functor.whiskerRight (backColumn X n) underlying =
      (Functor.constComp Δ (X.obj n) underlying).hom ≫ backColumn (X ⋙ underlying) n := by
    apply NatTrans.ext
    funext m
    exact (Category.id_comp _).symm
  rw [hcomp, CategoryTheory.Functor.map_comp, quasiIso_iff_comp_left]
  exact h _ _

/-- Sufficient data for integral totalization. The two ordinal-sum contractions and
interchange are purely additive tests on the singleton total. A single map from normalized
cochains to that total on discrete inputs supplies the comparison for every model. -/
theorem totalization
    (η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ D.integral operations)
    (hη : ∀ A, weakEquivalences (η.app A))
    (hfront : ∀ X m, QuasiIso ((D.total oneI).map (frontRow X m)))
    (hback : ∀ X n, QuasiIso ((D.total oneI).map (backColumn X n)))
    (hswap : ∀ {X Y : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (f : X ⟶ Y),
      QuasiIso ((D.total oneI).map
        (Functor.whiskerRight ((flipFunctor _ _ _).map f) (D.total oneI))) →
      QuasiIso ((D.total oneI).map (Functor.whiskerRight f (D.total oneI))))
    (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ D.total oneI)
    (hr : ∀ X, QuasiIso (r.app X)) (M : DiscreteModel) : Nonempty (Totalization M) := by
  refine totalization_of_ordinalSum (D.integral operations) ?_ η hη (D.front_weak operations hfront)
    (D.back_weak operations hback) ?_ ?_ M
  · intro X Y f hf
    exact (D.integral_weak_iff operations f).mpr (D.invariant _ (fun n => hf n))
  · intro X Y f hf
    apply (D.iterated_weak_iff operations f).mpr
    apply hswap
    exact (D.iterated_weak_iff operations ((flipFunctor _ _ _).map f)).mp hf
  · let E := (Functor.whiskeringRight Δ _ _).obj DiscreteModel.standard.embed
    let i := Functor.isoWhiskerLeft E (D.integralUnderlying operations)
    let j := (Functor.whiskeringRight Δ _ _).mapIso DiscreteModel.standard.underlyingIso
    let e := i ≪≫ Functor.isoWhiskerRight j (D.total oneI)
    exact ⟨_, e.hom, r, fun X => quasiIso_of_isIso (e.hom.app X), hr⟩

end CompletedBase

end SimplexWeights

end WeightedTotalization

end Masullo.ADII.Higher
