module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
# Filtered colimits of positive fibrant ℐ-chain algebras

ADII v1, Theorem 8.2.1, p. 18 (`thm:s2-site`, lines 1151–1182).
The projection forgetting the finite generating set has filtered comma
categories. Here we construct the filtered colimits needed for that argument
in the strict model of §7.2. They are computed at every finite set.
Exactness for modules gives positivity and stability of weak equivalences.
The external product descends by the tensor product of filtered colimits.
The algebra laws can then be tested on representatives at a single stage.
-/

public section
noncomputable section

namespace Masullo.ADII.Higher

open CategoryTheory Limits

local notation "sumI(" I "," K ")" => FintypeCat.of (Sum I K)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "oneI" => FintypeCat.of (Fin 1)

namespace ChainAlgebra

variable {R : CommRingCat.{0}} {J : Type} [SmallCategory J] [IsFiltered J]

namespace FilteredColimit

section Modules

/-- Exactness of filtered colimits of modules tests the comparison on
homology in every degree, including for unbounded complexes. -/
theorem quasiIso_stable (R : CommRingCat.{0}) (J : Type) [SmallCategory J] [IsFiltered J] :
    (HomologicalComplex.quasiIso (ModuleCat.{0} R) (.up ℤ)).IsStableUnderColimitsOfShape J where
  condition X Y c d hc hd f hf g hg := by
    rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) n
    have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
    have hs : ((MorphismProperty.isomorphisms (ModuleCat.{0} R)).inverseImage H).IsStableUnderColimitsOfShape J :=
      inferInstance
    exact hs.condition X Y c d hc hd f (fun j =>
      (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hf j) n)) g hg

open MonoidalCategory TensorProduct

attribute [local instance] IsFiltered.isSifted

/-- Compatible bilinear maps on a filtered diagram induce a bilinear map
on its colimits. The diagonal is final, so only equal-stage compatibility
is needed for the tensor product cocone. -/
theorem exists_bilinear {F G H : J ⥤ ModuleCat.{0} R}
    {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d) (e : Cocone H)
    (m : ∀ j, F.obj j →ₗ[R] G.obj j →ₗ[R] H.obj j)
    (hm : ∀ ⦃i j⦄ (f : i ⟶ j) x y, H.map f (m i x y) = m j (F.map f x) (G.map f y)) :
    ∃ b : c.pt →ₗ[R] d.pt →ₗ[R] e.pt, ∀ j x y,
      b (c.ι.app j x) (d.ι.app j y) = e.ι.app j (m j x y) := by
  let t : F ⊗ G ⟶ H :=
    { app := fun j => ModuleCat.ofHom (TensorProduct.lift (m j))
      naturality := fun i j f => by
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        exact (hm f x y).symm }
  let s : Cocone (F ⊗ G) := ⟨e.pt, t ≫ e.ι⟩
  have h := hc.tensor hd
  refine ⟨TensorProduct.curry (h.desc s).hom, fun j x y => ?_⟩
  exact ConcreteCategory.congr_hom (h.fac s j) (x ⊗ₜ[R] y)

end Modules

variable (A : J ⥤ ChainAlgebra R)

local notation "diagram(" I ")" => (A ⋙ levelFunctor R I)
local notation "levelColim(" I ")" => colimit diagram(I)
local notation "inc(" j "," I ")" => colimit.ι diagram(I) j

section Levels

/-- Evaluation at a cochain degree preserves the colimit at each level. -/
def degreeIsColimit (I : FintypeCat.{0}) (p : ℤ) :
    IsColimit ((HomologicalComplex.eval (ModuleCat.{0} R) (.up ℤ) p).mapCocone
      (colimit.cocone diagram(I))) :=
  isColimitOfPreserves _ (colimit.isColimit diagram(I))

/-- A cochain is represented at a stage. -/
theorem exists_rep (I : FintypeCat.{0}) (p : ℤ) (x : levelColim(I).X p) :
    ∃ (j : J) (a : ((A.obj j).level I).X p), (inc(j,I)).f p a = x :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (ModuleCat.{0} R)) (degreeIsColimit A I p)) x

/-- The same cochain after a transition is still a representative. -/
theorem inc_map {i j : J} (f : i ⟶ j) (I : FintypeCat.{0}) (p : ℤ)
    (x : ((A.obj i).level I).X p) :
    (inc(j,I)).f p (((A.map f).app I).f p x) = (inc(i,I)).f p x :=
  ConcreteCategory.congr_hom (congrArg (fun g => g.f p) (colimit.w diagram(I) f)) x

/-- Two cochains at possibly different levels and degrees have representatives
at the same stage. -/
theorem exists_rep₂ (I K : FintypeCat.{0}) (p q : ℤ)
    (x : levelColim(I).X p) (y : levelColim(K).X q) :
    ∃ (j : J) (a : ((A.obj j).level I).X p) (b : ((A.obj j).level K).X q),
      (inc(j,I)).f p a = x ∧ (inc(j,K)).f q b = y := by
  obtain ⟨i, a, rfl⟩ := exists_rep A I p x
  obtain ⟨j, b, rfl⟩ := exists_rep A K q y
  exact ⟨IsFiltered.max i j, _, _, inc_map A (IsFiltered.leftToMax i j) I p a,
    inc_map A (IsFiltered.rightToMax i j) K q b⟩

/-- A common stage for testing associativity. -/
theorem exists_rep₃ (I K L : FintypeCat.{0}) (p q r : ℤ)
    (x : levelColim(I).X p) (y : levelColim(K).X q) (z : levelColim(L).X r) :
    ∃ (j : J) (a : ((A.obj j).level I).X p) (b : ((A.obj j).level K).X q) (c : ((A.obj j).level L).X r),
      (inc(j,I)).f p a = x ∧ (inc(j,K)).f q b = y ∧ (inc(j,L)).f r c = z := by
  obtain ⟨i, a, b, rfl, rfl⟩ := exists_rep₂ A I K p q x y
  obtain ⟨j, c, rfl⟩ := exists_rep A L r z
  exact ⟨IsFiltered.max i j, _, _, _, inc_map A (IsFiltered.leftToMax i j) I p a,
    inc_map A (IsFiltered.leftToMax i j) K q b, inc_map A (IsFiltered.rightToMax i j) L r c⟩

end Levels

section Operations

/-- The injection between two finite sets acts naturally in the diagram. -/
@[expose] def renameNat {I K : FintypeCat.{0}} (u : I ↪ K) : diagram(I) ⟶ diagram(K) where
  app j := (A.obj j).rename (I := I) (J := K) u
  naturality _ _ f := ((A.map f).natural (I := I) (J := K) u).symm

/-- The colimit diagram has the injection maps induced by those of its terms.
Positivity follows by passing their quasi-isomorphisms to the colimit. -/
@[expose] def injections : InjectionDiagram R where
  level I := levelColim(I)
  rename {I K} u := colimMap (renameNat A (I := I) (K := K) u)
  rename_id I := by
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap, Category.comp_id]
    exact (congrArg (· ≫ inc(j,I)) ((A.obj j).rename_id I)).trans (Category.id_comp _)
  rename_comp {I K L} u v := by
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap, ← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap]
    exact (congrArg (· ≫ inc(j,L)) ((A.obj j).rename_comp (I := I) (J := K) (K := L) u v)).trans
      (Category.assoc _ _ _)
  positive {I K} u hI := by
    have := quasiIso_stable R J
    exact MorphismProperty.colimMap (W := HomologicalComplex.quasiIso (ModuleCat.{0} R) (.up ℤ))
      (renameNat A (I := I) (K := K) u) (fun j => (A.obj j).positive (I := I) (J := K) u hI)

/-- The images of the units agree at every stage. -/
theorem inc_unit_eq (i j : J) :
    (inc(i,emptyI)).f 0 (A.obj i).unit = (inc(j,emptyI)).f 0 (A.obj j).unit := by
  rw [← inc_map A (IsFiltered.leftToMax i j), ← inc_map A (IsFiltered.rightToMax i j),
    (A.map (IsFiltered.leftToMax i j)).unit, (A.map (IsFiltered.rightToMax i j)).unit]

/-- Descend each component of the external product along the filtered colimit. -/
theorem exists_mul (I K : FintypeCat.{0}) (p q : ℤ) :
    ∃ b : levelColim(I).X p →ₗ[R] levelColim(K).X q →ₗ[R] levelColim(sumI(I,K)).X (p+q),
      ∀ j x y, b ((inc(j,I)).f p x) ((inc(j,K)).f q y) =
        (inc(j,sumI(I,K))).f (p+q) ((A.obj j).mul I K p q x y) :=
  exists_bilinear (degreeIsColimit A I p) (degreeIsColimit A K q)
    ((HomologicalComplex.eval (ModuleCat.{0} R) (.up ℤ) (p+q)).mapCocone
      (colimit.cocone diagram(sumI(I,K))))
    (fun j => (A.obj j).mul I K p q) (fun _ _ f => (A.map f).mul I K p q)

/-- The induced external operations. The unit can be taken from any stage. -/
@[expose] def operations : ExternalProduct R where
  toInjectionDiagram := injections A
  unit :=
    let j := Classical.choice (IsFiltered.nonempty (C := J))
    (inc(j,emptyI)).f 0 (A.obj j).unit
  mul I K p q := (exists_mul A I K p q).choose

end Operations

section Representatives

/-- The naturality square for every leg of the colimit diagram. -/
theorem inc_natural (j : J) {I K : FintypeCat.{0}} (u : I ↪ K) :
    (A.obj j).rename (I := I) (J := K) u ≫ inc(j,K) =
      inc(j,I) ≫ (operations A).rename (I := I) (J := K) u :=
  (ι_colimMap (renameNat A (I := I) (K := K) u) j).symm

/-- Apply an injection to a representative. -/
theorem rename_inc (j : J) {I K : FintypeCat.{0}} (u : I ↪ K) (p : ℤ)
    (x : ((A.obj j).level I).X p) :
    ((operations A).rename (I := I) (J := K) u).f p ((inc(j,I)).f p x) =
      (inc(j,K)).f p (((A.obj j).rename (I := I) (J := K) u).f p x) :=
  ConcreteCategory.congr_hom
    (congrArg (fun g => g.f p) (inc_natural A j (I := I) (K := K) u).symm) x

/-- Every stage represents the unit. -/
theorem unit_eq_inc (j : J) :
    (operations A).unit = (inc(j,emptyI)).f 0 (A.obj j).unit :=
  inc_unit_eq A (Classical.choice (IsFiltered.nonempty (C := J))) j

/-- Multiply representatives from one stage. -/
theorem mul_inc (j : J) (I K : FintypeCat.{0}) (p q : ℤ)
    (x : ((A.obj j).level I).X p) (y : ((A.obj j).level K).X q) :
    (operations A).mul I K p q ((inc(j,I)).f p x) ((inc(j,K)).f q y) =
      (inc(j,sumI(I,K))).f (p+q) ((A.obj j).mul I K p q x y) :=
  (exists_mul A I K p q).choose_spec j x y

/-- Differentiate a representative. -/
theorem d_inc (j : J) (I : FintypeCat.{0}) (p q : ℤ) (x : ((A.obj j).level I).X p) :
    ((operations A).level I).d p q ((inc(j,I)).f p x) =
      (inc(j,I)).f q (((A.obj j).level I).d p q x) :=
  ConcreteCategory.congr_hom ((inc(j,I)).comm p q) x

/-- Degree transport in the Leibniz law commutes with the colimit leg. -/
theorem transport_inc (j : J) (I : FintypeCat.{0}) {p q : ℤ} (e : p = q)
    (x : ((A.obj j).level I).X p) :
    (((operations A).level I).XIsoOfEq e).hom ((inc(j,I)).f p x) =
      (inc(j,I)).f q ((((A.obj j).level I).XIsoOfEq e).hom x) := by
  subst q
  rfl

/-- An equality in two propositionally equal degrees descends along a cochain map. -/
theorem map_heq {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)
    {p q : ℤ} (e : p = q) {x : K.X p} {y : K.X q} (hxy : HEq x y) :
    HEq (f.f p x) (f.f q y) := by
  subst q
  exact heq_of_eq (congrArg (f.f p) (eq_of_heq hxy))

end Representatives

/-- All the strict external product identities hold on the filtered colimit. -/
theorem laws : (operations A).Laws where
  unit_closed := by
    obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    rw [unit_eq_inc A j, d_inc, (A.obj j).laws.unit_closed]
    exact map_zero ((inc(j,emptyI)).f 1).hom
  natural {I K L M} u v p q x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_rep₂ A I K p q x y
    rw [mul_inc, rename_inc, rename_inc, rename_inc, mul_inc,
      (A.obj j).laws.natural (I := I) (J := K) (K := L) (L := M) u v]
  left_unit I p x := by
    obtain ⟨j, a, rfl⟩ := exists_rep A I p x
    rw [unit_eq_inc A j, mul_inc, rename_inc]
    exact map_heq (inc(j,I)) (zero_add p) ((A.obj j).laws.left_unit I p a)
  right_unit I p x := by
    obtain ⟨j, a, rfl⟩ := exists_rep A I p x
    rw [unit_eq_inc A j, mul_inc, rename_inc]
    exact map_heq (inc(j,I)) (add_zero p) ((A.obj j).laws.right_unit I p a)
  assoc I K L p q r x y z := by
    obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := exists_rep₃ A I K L p q r x y z
    rw [mul_inc, mul_inc, rename_inc, mul_inc, mul_inc]
    exact map_heq (inc(j,sumI(I,sumI(K,L)))) (add_assoc p q r)
      ((A.obj j).laws.assoc I K L p q r a b c)
  comm I K p q x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_rep₂ A I K p q x y
    rw [mul_inc, rename_inc, mul_inc]
    exact (map_heq (inc(j,sumI(K,I))) (add_comm p q) ((A.obj j).laws.comm I K p q a b)).trans
      (heq_of_eq (map_zsmul ((inc(j,sumI(K,I))).f (q+p)).hom _ _))
  leibniz I K p q x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_rep₂ A I K p q x y
    rw [mul_inc, d_inc, d_inc, d_inc, mul_inc, mul_inc, transport_inc, transport_inc,
      (A.obj j).laws.leibniz]
    let f := ((inc(j,sumI(I,K))).f (p+q+1)).hom
    exact (map_add f _ _).trans (congrArg (_ + ·) (map_zsmul f _ _))

/-- The strict algebra obtained by taking colimits at all finite sets. -/
@[expose] def algebra : ChainAlgebra R where
  toExternalProduct := operations A
  laws := laws A

/-- The levelwise colimit legs respect the injections and the external product. -/
@[expose] def leg (j : J) : A.obj j ⟶ algebra A where
  app I := inc(j,I)
  natural {I K} u := inc_natural A j (I := I) (K := K) u
  unit := (unit_eq_inc A j).symm
  mul I K p q x y := (mul_inc A j I K p q x y).symm

/-- The cocone in the strict algebra category. -/
@[expose] def cocone : Cocone A where
  pt := algebra A
  ι.app := leg A
  ι.naturality i j f := by
    erw [Functor.const_obj_map, Category.comp_id]
    exact Hom.ext (funext fun I => colimit.w diagram(I) f)

section Descent

variable (s : Cocone A)

/-- The factorization at a finite set. -/
def descLevel (I : FintypeCat.{0}) : levelColim(I) ⟶ s.pt.level I :=
  colimit.desc diagram(I) ((levelFunctor R I).mapCocone s)

/-- The factorization agrees with the given cocone on each stage. -/
theorem inc_descLevel (j : J) (I : FintypeCat.{0}) :
    inc(j,I) ≫ descLevel A s I = (s.ι.app j).app I :=
  colimit.ι_desc ((levelFunctor R I).mapCocone s) j

/-- The factorization evaluated on a representative. -/
theorem descLevel_inc (j : J) (I : FintypeCat.{0}) (p : ℤ) (x : ((A.obj j).level I).X p) :
    (descLevel A s I).f p ((inc(j,I)).f p x) = ((s.ι.app j).app I).f p x :=
  ConcreteCategory.congr_hom (congrArg (fun g => g.f p) (inc_descLevel A s j I)) x

/-- The factorization at each level gives an algebra map. Multiplicativity
is tested on pairs of representatives with common source. -/
@[expose] def desc : algebra A ⟶ s.pt where
  app := descLevel A s
  natural {I K} u := by
    apply colimit.hom_ext (F := diagram(I))
    intro j
    erw [← Category.assoc, ← inc_natural A j (I := I) (K := K) u, Category.assoc,
      inc_descLevel, ← Category.assoc, inc_descLevel]
    exact (s.ι.app j).natural (I := I) (J := K) u
  unit := by
    obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    erw [unit_eq_inc A j, descLevel_inc]
    exact (s.ι.app j).unit
  mul I K p q x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ := exists_rep₂ A I K p q x y
    erw [mul_inc, descLevel_inc, descLevel_inc, descLevel_inc]
    exact (s.ι.app j).mul I K p q a b

end Descent

/-- The algebra cocone represents all compatible families of strict maps. -/
def isColimit : IsColimit (cocone A) where
  desc := desc A
  fac s j := Hom.ext (funext fun I => inc_descLevel A s j I)
  uniq s m hm := by
    apply Hom.ext
    funext I
    apply colimit.hom_ext (F := diagram(I))
    intro j
    exact (congrArg (fun g => g.app I) (hm j)).trans (inc_descLevel A s j I).symm

/-- The cocone still computes a colimit after evaluation at any finite set. -/
def levelIsColimit (I : FintypeCat.{0}) :
    IsColimit ((levelFunctor R I).mapCocone (cocone A)) :=
  colimit.isColimit diagram(I)

end FilteredColimit

/-- Existence of all small filtered colimits of strict positive ℐ-algebras,
for use as a local instance. -/
theorem hasFilteredColimits (R : CommRingCat.{0}) :
    HasFilteredColimitsOfSize.{0,0} (ChainAlgebra R) where
  HasColimitsOfShape _ _ _ :=
    { has_colimit := fun A =>
        HasColimit.mk ⟨FilteredColimit.cocone A, FilteredColimit.isColimit A⟩ }

/-- Evaluation at each finite set, including the empty set, preserves these colimits. -/
theorem levelFunctor_preservesFilteredColimits (R : CommRingCat.{0}) (I : FintypeCat.{0}) :
    PreservesFilteredColimitsOfSize.{0,0} (levelFunctor R I) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := fun {A} => preservesColimit_of_preserves_colimit_cocone
        (FilteredColimit.isColimit A) (FilteredColimit.levelIsColimit A I) }

/-- Singleton evaluation is the particular case used to detect equivalences. -/
theorem evaluation_preservesFilteredColimits (R : CommRingCat.{0}) :
    PreservesFilteredColimitsOfSize.{0,0} (evaluation R) :=
  levelFunctor_preservesFilteredColimits R oneI

end ChainAlgebra

namespace IAlgebra

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The strict completed-base model admits
small filtered colimits by transport along its presentation. -/
theorem hasFilteredColimits : HasFilteredColimitsOfSize.{0,0} IAlgebra where
  HasColimitsOfShape _ _ _ := by
    let := ChainAlgebra.hasFilteredColimits (CommRingCat.of Sh)
    exact Adjunction.hasColimitsOfShape_of_equivalence presentation.functor

/-- The underlying complex of an algebra filtered colimit is the filtered
colimit of the underlying complexes. -/
theorem underlying_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} underlying := by
  let := ChainAlgebra.evaluation_preservesFilteredColimits (CommRingCat.of Sh)
  exact comp_preservesFilteredColimits presentation.functor (ChainAlgebra.evaluation (CommRingCat.of Sh))

attribute [local instance] hasFilteredColimits underlying_preservesFilteredColimits

/-- Stability for comparison maps on arbitrary filtered colimit cocones. -/
theorem weakEquivalences_filteredColimits :
    MorphismProperty.IsStableUnderFilteredColimits.{0,0} weakEquivalences where
  isStableUnderColimitsOfShape J _ _ := by
    have : (HomologicalComplex.quasiIso (ModuleCat.{0} Sh) (.up ℤ)).IsStableUnderColimitsOfShape J :=
      ChainAlgebra.FilteredColimit.quasiIso_stable (CommRingCat.of Sh) J
    exact inferInstanceAs (((HomologicalComplex.quasiIso (ModuleCat.{0} Sh) (.up ℤ)).inverseImage
      underlying).IsStableUnderColimitsOfShape J)

attribute [local instance] weakEquivalences_filteredColimits

variable {J : Type} [SmallCategory J] [IsFiltered J]

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. A map of filtered diagrams which is a weak
equivalence at each object induces a weak equivalence of the colimits. -/
theorem weakEquivalences_colimMap {X Y : J ⥤ IAlgebra} (f : X ⟶ Y)
    (hf : diagramEquivalences weakEquivalences J f) : weakEquivalences (colimMap f) :=
  MorphismProperty.colimMap (W := weakEquivalences) f hf

/-- The filtered colimit functor followed by localization inverts the
diagram equivalences of §7.2. -/
theorem filteredColimit_inverts (J : Type) [SmallCategory J] [IsFiltered J] :
    (diagramEquivalences weakEquivalences J).IsInvertedBy (colim ⋙ weakEquivalences.Q) := by
  intro X Y f hf
  exact weakEquivalences.Q_inverts _ (weakEquivalences_colimMap f hf)

/-- If all transitions are weak equivalences, every stage represents the
filtered colimit up to weak equivalence. This is the algebra version of
the argument with finite generating sets in Lemma 7.1.2. -/
theorem weakEquivalences_colimit_ι (X : J ⥤ IAlgebra)
    (hX : ∀ ⦃i j : J⦄ (f : i ⟶ j), weakEquivalences (X.map f)) (j : J) :
    weakEquivalences (colimit.ι X j) := by
  rw [weakEquivalences, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Sh) (.up ℤ) n
  have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have he : ((X ⋙ underlying) ⋙ H).IsEventuallyConstantFrom j := fun _ u =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hX u) n)
  exact he.isIso_ι_of_isColimit
    (isColimitOfPreserves H (isColimitOfPreserves underlying (colimit.isColimit X)))

end IAlgebra
end Masullo.ADII.Higher
