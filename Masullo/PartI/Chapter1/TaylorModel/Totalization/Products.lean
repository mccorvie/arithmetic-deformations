module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras

/-!
# Small products of positive fibrant ℐ-chain algebras

Theorems I.1.6.4.3 and I.3.2.1.4, pp. 46 and 84. For the disjoint unions in a hypercover we construct the
strict product at every finite set and in every degree. Exact products of
modules keep the diagram positive fibrant. The resulting product functor
preserves objectwise weak equivalences.

The final comparison lemma applies to the zigzag relating algebra
totalization to normalized cochains. It leaves localization of the
constant diagram adjunction separate.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher

open CategoryTheory Limits
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "oneI" => FintypeCat.of (Fin 1)

namespace ChainAlgebra

variable {R : CommRingCat.{0}} {ι : Type}

section Complexes

variable (K : ι → CochainComplex (ModuleCat.{0} R) ℤ)

/-- The cochain complex of tuples, with differential acting on each coordinate. -/
@[expose] def productComplex : CochainComplex (ModuleCat.{0} R) ℤ where
  X p := ModuleCat.of R (∀ i, (K i).X p)
  d p q := ModuleCat.ofHom (LinearMap.piMap fun i => ((K i).d p q).hom)
  shape p q h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    exact ConcreteCategory.congr_hom ((K i).shape p q h) (x i)
  d_comp_d' p q r _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    exact ConcreteCategory.congr_hom ((K i).d_comp_d p q r) (x i)

/-- The coordinate projections of the product complex. -/
@[expose] def productComplexπ (i : ι) : productComplex K ⟶ K i where
  f p := ModuleCat.ofHom (LinearMap.proj (φ := fun i => (K i).X p) i)
  comm' _ _ _ := rfl

/-- Tupling a family of cochain maps. -/
@[expose] def productComplexLift {B : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : ∀ i, B ⟶ K i) : B ⟶ productComplex K where
  f p := ModuleCat.ofHom (LinearMap.pi fun i => ((f i).f p).hom)
  comm' p q _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    exact ConcreteCategory.congr_hom ((f i).comm p q) x

/-- The product complex with these projections represents all families of cochain maps. -/
def productComplexIsLimit : IsLimit (Fan.mk _ (productComplexπ K)) :=
  Fan.IsLimit.mk _ (fun s => productComplexLift K s.proj)
    (fun _ _ => rfl) (by
      intro s m hm
      apply HomologicalComplex.hom_ext
      intro p
      refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
      exact ConcreteCategory.congr_hom (congrArg (fun g => g.f p) (hm i)) x)

variable {K} {L : ι → CochainComplex (ModuleCat.{0} R) ℤ}

/-- Apply cochain maps coordinatewise. -/
@[expose] def productComplexMap (f : ∀ i, K i ⟶ L i) :
    productComplex K ⟶ productComplex L :=
  productComplexLift L (fun i => productComplexπ K i ≫ f i)

/-- Exactness of small products of modules preserves quasi-isomorphisms of unbounded complexes. -/
theorem quasiIso_productComplexMap (f : ∀ i, K i ⟶ L i) (hf : ∀ i, QuasiIso (f i)) :
    QuasiIso (productComplexMap f) := by
  have h := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} R) (I := ι)
  exact h.condition _ _ _ _ (productComplexIsLimit K) (productComplexIsLimit L)
    (Discrete.natTrans fun j => f j.as) (fun j => hf j.as)
    (productComplexMap f) (fun _ => rfl)

end Complexes

variable (A : ι → ChainAlgebra R)

/-- The injection maps, unit and multiplication on tuples all act coordinatewise. -/
@[expose] def productOperations : ExternalProduct R where
  level I := productComplex fun i => (A i).level I
  rename {I J} u := productComplexMap fun i => (A i).rename (I := I) (J := J) u
  rename_id I := by
    apply HomologicalComplex.hom_ext
    intro p
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    exact ConcreteCategory.congr_hom (congrArg (fun g => g.f p) ((A i).rename_id I)) (x i)
  rename_comp {I J K} u v := by
    apply HomologicalComplex.hom_ext
    intro p
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    exact ConcreteCategory.congr_hom (congrArg (fun g => g.f p)
      ((A i).rename_comp (I := I) (J := J) (K := K) u v)) (x i)
  positive {I J} u hI := quasiIso_productComplexMap _ fun i =>
    (A i).positive (I := I) (J := J) u hI
  unit := fun i => (A i).unit
  mul I J p q := LinearMap.mk₂ R
    (fun x y i => (A i).mul I J p q (x i) (y i))
    (fun x x' y => funext fun i =>
      DFunLike.congr_fun (map_add ((A i).mul I J p q) (x i) (x' i)) (y i))
    (fun c x y => funext fun i =>
      DFunLike.congr_fun (map_smul ((A i).mul I J p q) c (x i)) (y i))
    (fun x y y' => funext fun i => map_add ((A i).mul I J p q (x i)) (y i) (y' i))
    (fun c x y => funext fun i => map_smul ((A i).mul I J p q (x i)) c (y i))

section Laws

private theorem heq_productComplex (K : ι → CochainComplex (ModuleCat.{0} R) ℤ)
    {p q : ℤ} (e : p = q) {x : (productComplex K).X p} {y : (productComplex K).X q}
    (h : ∀ i, HEq (x i) (y i)) : HEq x y := by
  subst q
  exact heq_of_eq (funext fun i => eq_of_heq (h i))

private theorem productComplex_XIsoOfEq_apply (K : ι → CochainComplex (ModuleCat.{0} R) ℤ)
    {p q : ℤ} (e : p = q) (x : (productComplex K).X p) (i : ι) :
    ((productComplex K).XIsoOfEq e).hom x i = ((K i).XIsoOfEq e).hom (x i) := by
  subst q
  rfl

private theorem product_laws : (productOperations A).Laws where
  unit_closed := funext fun i => (A i).laws.unit_closed
  natural {I J K L} u v p q x y := funext fun i =>
    (A i).laws.natural (I := I) (J := J) (K := K) (L := L) u v p q (x i) (y i)
  left_unit I p x :=
    heq_productComplex (fun i => (A i).level I) (zero_add p)
      (fun i => (A i).laws.left_unit I p (x i))
  right_unit I p x :=
    heq_productComplex (fun i => (A i).level I) (add_zero p)
      (fun i => (A i).laws.right_unit I p (x i))
  assoc I J K p q r x y z :=
    heq_productComplex (fun i => (A i).level sumI(I,sumI(J,K))) (add_assoc p q r)
      (fun i => (A i).laws.assoc I J K p q r (x i) (y i) (z i))
  comm I J p q x y :=
    heq_productComplex (fun i => (A i).level sumI(J,I)) (add_comm p q)
      (fun i => (A i).laws.comm I J p q (x i) (y i))
  leibniz I J p q x y := by
    refine funext fun i => ?_
    let K := fun i => (A i).level sumI(I,J)
    exact ((A i).laws.leibniz I J p q (x i) (y i)).trans
      (congrArg₂ (· + ·)
        (productComplex_XIsoOfEq_apply K (show p+1+q = p+q+1 by omega)
          ((productOperations A).mul I J (p+1) q
            (((productOperations A).level I).d p (p+1) x) y) i).symm
        (congrArg ((if Even p then (1:ℤ) else -1) • ·)
          (productComplex_XIsoOfEq_apply K (show p+(q+1) = p+q+1 by omega)
            ((productOperations A).mul I J p (q+1) x
              (((productOperations A).level J).d q (q+1) y)) i).symm))

end Laws

/-- Paper: Theorem I.3.2.1.4, p. 84. The strict product of a small family of positive
fibrant ℐ-chain algebras, including the empty family. -/
@[expose] def product : ChainAlgebra R where
  toExternalProduct := productOperations A
  laws := by exact product_laws A

/-- Projection of ℐ-chain algebras to one factor. -/
@[expose] def productπ (i : ι) : product A ⟶ A i where
  app I := productComplexπ (fun j => (A j).level I) i
  natural _ := rfl
  unit := rfl
  mul _ _ _ _ _ _ := rfl

/-- Tuple a family of algebra maps at every finite set. -/
@[expose] def productLift {B : ChainAlgebra R} (f : ∀ i, B ⟶ A i) : B ⟶ product A where
  app I := productComplexLift (fun i => (A i).level I) (fun i => (f i).app I)
  natural {I J} u := by
    apply HomologicalComplex.hom_ext
    intro p
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    exact ConcreteCategory.congr_hom (congrArg (fun g => g.f p)
      ((f i).natural (I := I) (J := J) u)) x
  unit := funext fun i => (f i).unit
  mul I J p q x y := funext fun i => (f i).mul I J p q x y

@[reassoc (attr := simp)]
theorem productLift_π {B : ChainAlgebra R} (f : ∀ i, B ⟶ A i) (i : ι) :
    productLift A f ≫ productπ A i = f i := rfl

/-- At each finite set the projections exhibit a product of complexes. -/
def productLevelIsLimit (I : FintypeCat.{0}) :
    IsLimit (Fan.mk ((product A).level I) (fun i => (productπ A i).app I) :
      Fan fun i => (A i).level I) :=
  productComplexIsLimit (fun i => (A i).level I)

/-- The coordinate projections jointly detect equality of algebra maps. -/
theorem product_hom_ext {B : ChainAlgebra R} {f g : B ⟶ product A}
    (h : ∀ i, f ≫ productπ A i = g ≫ productπ A i) : f = g := by
  apply Hom.ext
  funext I
  exact (productLevelIsLimit A I).hom_ext fun j =>
    congrArg (fun m => m.app I) (h j.as)

/-- Paper: Theorem I.3.2.1.4, p. 84. The algebra projections form a universal cone. -/
def productIsLimit : IsLimit (Fan.mk _ (productπ A)) :=
  Fan.IsLimit.mk _ (fun s => productLift A s.proj)
    (fun s i => productLift_π A s.proj i)
    (fun s _ h => product_hom_ext A fun i => (h i).trans (productLift_π A s.proj i).symm)

section Maps

variable {A} {B : ι → ChainAlgebra R}

/-- Coordinatewise algebra map between the explicit products. -/
@[expose] def productMap (f : ∀ i, A i ⟶ B i) : product A ⟶ product B :=
  productLift B fun i => productπ A i ≫ f i

@[reassoc (attr := simp)]
theorem productMap_π (f : ∀ i, A i ⟶ B i) (i : ι) :
    productMap f ≫ productπ B i = productπ A i ≫ f i :=
  productLift_π B (fun j => productπ A j ≫ f j) i

/-- A product map is a quasi-isomorphism at any fixed level where all its factors are. -/
theorem quasiIso_productMap_app (f : ∀ i, A i ⟶ B i) (I : FintypeCat.{0})
    (hf : ∀ i, QuasiIso ((f i).app I)) : QuasiIso ((productMap f).app I) :=
  quasiIso_productComplexMap (fun i => (f i).app I) hf

end Maps

instance instHasProductsChainAlgebra (R : CommRingCat.{0}) : HasProducts.{0} (ChainAlgebra R) :=
  hasProducts_of_limit_fans (fun A => Fan.mk _ (productπ A)) productIsLimit

/-- Evaluation of an algebra at an arbitrary finite set. -/
@[expose] def levelFunctor (R : CommRingCat.{0}) (I : FintypeCat.{0}) :
    ChainAlgebra R ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj B := B.level I
  map f := f.app I

/-- All levels preserve small products, even the empty level. -/
instance instPreservesProductsLevelFunctor (R : CommRingCat.{0}) (I : FintypeCat.{0}) (ι : Type) :
    PreservesLimitsOfShape (Discrete ι) (levelFunctor R I) := by
  have : ∀ A : ι → ChainAlgebra R, PreservesLimit (Discrete.functor A) (levelFunctor R I) :=
    fun A => preservesLimit_of_preserves_limit_cone (productIsLimit A)
      ((isLimitMapConeFanMkEquiv (levelFunctor R I) A (productπ A)).symm (productLevelIsLimit A I))
  exact preservesLimitsOfShape_of_discrete (levelFunctor R I)

/-- Singleton evaluation preserves small products. -/
instance instPreservesProductsEvaluation (R : CommRingCat.{0}) (ι : Type) :
    PreservesLimitsOfShape (Discrete ι) (evaluation R) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete ι) (levelFunctor R oneI))

-- With `CommRingCat.of R` the inferred module category uses the ring structure
-- on R directly. Give instance search this form as well as the bundled one.
instance instPreservesProductsLevelFunctorOf (R : Type) [CommRing R]
    (I : FintypeCat.{0}) (ι : Type) :
    PreservesLimitsOfShape (Discrete ι) (levelFunctor (CommRingCat.of R) I) :=
  instPreservesProductsLevelFunctor (CommRingCat.of R) I ι

instance instPreservesProductsEvaluationOf (R : Type) [CommRing R] (ι : Type) :
    PreservesLimitsOfShape (Discrete ι) (evaluation (CommRingCat.of R)) :=
  instPreservesProductsEvaluation (CommRingCat.of R) ι

end ChainAlgebra

namespace IAlgebra

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

variable {ι : Type}

/-- Products in the completed-base model are transported along its presentation. -/
instance instHasProductsIAlgebra : HasProducts.{0} IAlgebra where
  hasLimitsOfShape_discrete _ := Adjunction.hasLimitsOfShape_of_equivalence presentation.functor

/-- Paper: Theorem I.1.6.4.3, p. 46. The underlying complex functor preserves small products. -/
instance instPreservesProductsUnderlying (ι : Type) :
    PreservesLimitsOfShape (Discrete ι) underlying :=
  comp_preservesLimitsOfShape presentation.functor (ChainAlgebra.evaluation (CommRingCat.of Sh))

/-- Products of singleton quasi-isomorphisms are singleton quasi-isomorphisms. -/
instance instWeakEquivalencesProducts (ι : Type) :
    weakEquivalences.IsStableUnderProductsOfShape ι := by
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} Sh) (I := ι)
  exact inferInstanceAs (((HomologicalComplex.quasiIso (ModuleCat.{0} Sh) (.up ℤ)).inverseImage
    underlying).IsStableUnderProductsOfShape ι)

/-- Objectwise weak equivalences of arbitrary discrete diagrams induce weak equivalences
on the chosen limits. -/
theorem weakEquivalences_limMap {X Y : Discrete ι ⥤ IAlgebra} (f : X ⟶ Y)
    (hf : diagramEquivalences weakEquivalences (Discrete ι) f) :
    weakEquivalences (limMap f) :=
  MorphismProperty.limMap (W := weakEquivalences) f hf

/-- The product map of a family of weak equivalences is a weak equivalence. -/
theorem weakEquivalences_piMap {X Y : ι → IAlgebra} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, weakEquivalences (f i)) : weakEquivalences (Limits.Pi.map f) :=
  weakEquivalences_limMap (Discrete.natTrans (F := Discrete.functor X) (G := Discrete.functor Y)
    (fun j => f j.as)) (fun j => hf j.as)

/-- The product functor followed by localization inverts the diagram equivalences of §I.1.6.4. -/
theorem product_inverts (ι : Type) :
    (diagramEquivalences weakEquivalences (Discrete ι)).IsInvertedBy
      (lim ⋙ weakEquivalences.Q) := by
  intro X Y f hf
  exact weakEquivalences.Q_inverts _ (weakEquivalences_limMap f hf)

/-- The underlying complexes of the chosen projections form a product cone. -/
def underlyingProductIsLimit (A : ι → IAlgebra) :
    IsLimit (Fan.mk (underlying.obj (∏ᶜ A)) (fun i => underlying.map (Pi.π A i)) :
      Fan fun i => underlying.obj (A i)) :=
  isLimitOfHasProductOfPreservesLimit underlying A

/-- Test a cone's comparison with the product using its actual underlying maps. -/
theorem weakEquivalences_piLift_iff {A : ι → IAlgebra} {B : IAlgebra} (f : ∀ i, B ⟶ A i) :
    weakEquivalences (Pi.lift f) ↔ QuasiIso (Pi.lift fun i => underlying.map (f i)) := by
  rw [← map_lift_piComparison underlying A B f, quasiIso_iff_comp_right]
  rfl

/-- A comparison with the algebra product is a weak equivalence precisely when each
family of maps on cohomology exhibits a product of modules. -/
theorem weakEquivalences_piLift_iff_isLimit_homology {A : ι → IAlgebra} {B : IAlgebra}
    (f : ∀ i, B ⟶ A i) :
    weakEquivalences (Pi.lift f) ↔ ∀ n : ℤ,
      Nonempty (IsLimit (Fan.mk ((underlying.obj B).homology n)
        (fun i => HomologicalComplex.homologyMap (underlying.map (f i)) n) :
        Fan fun i => (underlying.obj (A i)).homology n)) := by
  rw [weakEquivalences_piLift_iff, quasiIso_iff]
  refine forall_congr' fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, Fan.nonempty_isLimit_iff_isIso_piLift]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (.up ℤ) n
  have : PreservesLimitsOfShape (Discrete ι) H :=
    Stacks.DerivedProducts.preservesLimitsOfShape_homologyFunctor n
  let K := fun i => underlying.obj (A i)
  let g := fun i => underlying.map (f i)
  exact (isIso_comp_right_iff (H.map (Pi.lift g)) (piComparison H K)).symm.trans
    (iff_of_eq (congrArg IsIso (map_lift_piComparison H K _ g)))

section Comparison

variable {C : Type*} [Category* C]

private theorem quasiIso_piComparison_iff
    {F G : C ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    (α : F ⟶ G) (hα : ∀ X, QuasiIso (α.app X)) (D : ι → C) [HasProduct D] :
    QuasiIso (piComparison F D) ↔ QuasiIso (piComparison G D) := by
  let a := fun i => α.app (D i)
  have hs := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} Sh) (I := ι)
  have ha : QuasiIso (Limits.Pi.map a) :=
    hs.condition _ _ _ _ (productIsProduct (fun i => F.obj (D i)))
      (productIsProduct (fun i => G.obj (D i))) (Discrete.natTrans (fun j => a j.as))
      (fun j => hα (D j.as)) _ (fun j => Pi.map_π a j.as)
  have comm : piComparison F D ≫ Limits.Pi.map a = α.app (∏ᶜ D) ≫ piComparison G D := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.map_π, piComparison_comp_π_assoc, Category.assoc, piComparison_comp_π]
    exact α.naturality (Pi.π D i)
  rw [← quasiIso_iff_comp_right _ (Limits.Pi.map a), comm, quasiIso_iff_comp_left]

/-- Paper: Theorem I.3.2.1.4, p. 84. A natural zigzag of underlying quasi-isomorphisms
transfers the product comparison for a complex-valued functor to the corresponding
algebra-valued functor. The comparison uses the original component projections. -/
theorem weakEquivalences_piComparison_iff_of_zigzag (T : C ⥤ IAlgebra)
    {F W : C ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ}
    (l : T ⋙ underlying ⟶ W) (r : F ⟶ W)
    (hl : ∀ X, QuasiIso (l.app X)) (hr : ∀ X, QuasiIso (r.app X))
    (D : ι → C) [HasProduct D] :
    weakEquivalences (piComparison T D) ↔ QuasiIso (piComparison F D) :=
  (weakEquivalences_piLift_iff (fun i => T.map (Pi.π D i))).trans
    ((quasiIso_piComparison_iff l hl D).trans (quasiIso_piComparison_iff r hr D).symm)

end Comparison

end IAlgebra
end Masullo.ADII.Higher
