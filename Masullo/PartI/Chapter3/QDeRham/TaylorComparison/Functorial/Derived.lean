module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Universal

/-! Complete, Part I, Chapter 3.

ADII v1, (10.1.2) and Proposition 10.1.1, pp. 32–33.
Complete, Theorem I.1.6.4.3, p. 46 and Proposition I.3.2.1.3, p. 84.

Functorial derived cyclotomic completion over the Habiro ring. We choose
objects and universal arrows, then extend maps uniquely along these arrows.
All natural transformations below are in the ordinary derived category. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "H" => algebraMap S Habiro h

section UniversalArrows

variable {B : Type*} [Category* B] (L : B → B) (u : (X : B) → (X ⟶ L X))

private def extension
    (hu : ∀ X Y, Function.Bijective (fun g : L X ⟶ L Y => u X ≫ g))
    {X Y : B} (f : X ⟶ Y) : L X ⟶ L Y :=
  ((hu X Y).surjective (f ≫ u Y)).choose

private theorem extension_fac
    (hu : ∀ X Y, Function.Bijective (fun g : L X ⟶ L Y => u X ≫ g))
    {X Y : B} (f : X ⟶ Y) :
    u X ≫ extension L u hu f = f ≫ u Y :=
  ((hu X Y).surjective (f ≫ u Y)).choose_spec

private def reflection
    (hu : ∀ X Y, Function.Bijective (fun g : L X ⟶ L Y => u X ≫ g)) : B ⥤ B where
  obj := L
  map := extension L u hu
  map_id X := by
    apply (hu X X).injective
    simp only [extension_fac, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    apply (hu X Z).injective
    change u X ≫ extension L u hu (f ≫ g) = u X ≫ extension L u hu f ≫ extension L u hu g
    rw [extension_fac, ← Category.assoc (u X), extension_fac, Category.assoc f (u Y), extension_fac,
      Category.assoc]

private def reflectionUnit
    (hu : ∀ X Y, Function.Bijective (fun g : L X ⟶ L Y => u X ≫ g)) :
    𝟭 B ⟶ reflection L u hu where
  app := u
  naturality _ _ f := (extension_fac L u hu f).symm

end UniversalArrows

/-! ### Cyclotomic completion -/

/-- Paper: Complete (I.1.6.1.2), p. 42. Derived cyclotomic completion as an endofunctor.
Its map on arrows is determined by the universal property of the unit. -/
def cyclotomicCompletionFunctor : D ⥤ D :=
  reflection (fun K => (exists_isCyclotomicCompletion K).choose)
    (fun K => (exists_isCyclotomicCompletion K).choose_spec.unit)
    (fun K L => (exists_isCyclotomicCompletion K).choose_spec.unit_bijective
      (exists_isCyclotomicCompletion L).choose_spec.complete)

/-- Each value of the completion functor is a derived limit of the specified tower. -/
theorem isCyclotomicCompletion_obj (K : D) :
    IsCyclotomicCompletion K (cyclotomicCompletionFunctor.obj K) :=
  (exists_isCyclotomicCompletion K).choose_spec

/-- Paper: Complete, Theorem I.1.6.4.3 (proof), p. 46. The natural arrow from
the identity to derived cyclotomic completion. -/
def cyclotomicCompletionUnit : 𝟭 D ⟶ cyclotomicCompletionFunctor :=
  reflectionUnit (fun K => (exists_isCyclotomicCompletion K).choose)
    (fun K => (exists_isCyclotomicCompletion K).choose_spec.unit)
    (fun K L => (exists_isCyclotomicCompletion K).choose_spec.unit_bijective
      (exists_isCyclotomicCompletion L).choose_spec.complete)

/-- The natural transformation uses the simultaneous quotient equivalence. -/
theorem cyclotomicCompletionUnit_app (K : D) :
    cyclotomicCompletionUnit.app K = (isCyclotomicCompletion_obj K).unit := by
  exact Eq.refl _

/-- Precomposition with the functorial unit is bijective for every complete target. -/
theorem cyclotomicCompletionUnit_bijective (K : D) {Y : D} (hY : IsCyclotomicallyComplete Y) :
    Function.Bijective (fun f : cyclotomicCompletionFunctor.obj K ⟶ Y =>
      cyclotomicCompletionUnit.app K ≫ f) :=
  (isCyclotomicCompletion_obj K).unit_bijective hY

/-- Applying completion to an already complete object preserves it via the unit. -/
theorem isIso_cyclotomicCompletionUnit_app {K : D} (hK : IsCyclotomicallyComplete K) :
    IsIso (cyclotomicCompletionUnit.app K) :=
  (isCyclotomicCompletion_obj K).isIso_unit hK

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The unit gives a natural
isomorphism on simultaneous Taylor and cyclotomic reductions at each precision. -/
theorem isIso_cyclotomicCompletionUnit_reduction {t : S} (ht : IsTaylorOrCyclotomic t)
    {s : ℕ} (hs : 1 ≤ s) :
    IsIso (Functor.whiskerRight cyclotomicCompletionUnit (derivedReduction (ι (t ^ s)))) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  exact fun K => (isCyclotomicCompletion_obj K).unit_reduction ht hs

/-- The same natural isomorphism for every reduction in the aᵣ tower. -/
theorem isIso_cyclotomicCompletionUnit_reduction_a (n : ℕ) :
    IsIso (Functor.whiskerRight cyclotomicCompletionUnit (derivedReduction (ι (a n)))) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  exact fun K => (isCyclotomicCompletion_obj K).unit_reduction_a n

/-! ### Taylor completion -/

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Derived h-adic completion. -/
def taylorCompletionFunctor : D ⥤ D :=
  reflection (fun K => (exists_isTaylorCompletion K).choose)
    (fun K => (exists_isTaylorCompletion K).choose_spec.unit)
    (fun K L => (exists_isTaylorCompletion K).choose_spec.unit_bijective
      (taylorCompletion_complete (exists_isTaylorCompletion L).choose_spec _
        (Ideal.mem_span_singleton_self _)))

/-- The functor computes the actual derived Taylor quotient tower. -/
theorem isTaylorCompletion_obj (K : D) :
    IsTaylorCompletion K (taylorCompletionFunctor.obj K) :=
  (exists_isTaylorCompletion K).choose_spec

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Natural Taylor completion unit. -/
def taylorCompletionUnit : 𝟭 D ⟶ taylorCompletionFunctor :=
  reflectionUnit (fun K => (exists_isTaylorCompletion K).choose)
    (fun K => (exists_isTaylorCompletion K).choose_spec.unit)
    (fun K L => (exists_isTaylorCompletion K).choose_spec.unit_bijective
      (taylorCompletion_complete (exists_isTaylorCompletion L).choose_spec _
        (Ideal.mem_span_singleton_self _)))

/-- Components of the natural Taylor unit. -/
theorem taylorCompletionUnit_app (K : D) :
    taylorCompletionUnit.app K = (isTaylorCompletion_obj K).unit := by
  exact Eq.refl _

/-- Precomposition with the natural Taylor unit is bijective for derived
h-complete targets. -/
theorem taylorCompletionUnit_bijective (K : D) {Y : D} (hY : IsDerivedCompleteAt Y H) :
    Function.Bijective (fun f : taylorCompletionFunctor.obj K ⟶ Y =>
      taylorCompletionUnit.app K ≫ f) :=
  (isTaylorCompletion_obj K).unit_bijective hY

private theorem taylorComplete (K : D) : IsDerivedCompleteAt (taylorCompletionFunctor.obj K) H :=
  taylorCompletion_complete (isTaylorCompletion_obj K) _ (Ideal.mem_span_singleton_self _)

/-- The Taylor unit is an isomorphism on derived h-complete objects. -/
theorem isIso_taylorCompletionUnit_app {K : D} (hK : IsDerivedCompleteAt K H) :
    IsIso (taylorCompletionUnit.app K) := by
  obtain ⟨g, hg⟩ := (taylorCompletionUnit_bijective K hK).surjective (𝟙 K)
  change taylorCompletionUnit.app K ≫ g = 𝟙 K at hg
  refine ⟨g, hg, (taylorCompletionUnit_bijective K (taylorComplete K)).injective ?_⟩
  change taylorCompletionUnit.app K ≫ g ≫ taylorCompletionUnit.app K =
    taylorCompletionUnit.app K ≫ 𝟙 _
  erw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- Taylor completion sends any derived equivalence modulo h to an isomorphism. -/
theorem isIso_taylorCompletionFunctor_map {K L : D} {f : K ⟶ L}
    (hf : IsIso ((derivedReduction H).map f)) :
    IsIso (taylorCompletionFunctor.map f) := by
  let T := taylorCompletionFunctor
  let u := taylorCompletionUnit
  obtain ⟨g, hg⟩ := (bijective_precomp_of_taylor_reduction hf
    (taylorComplete K)).surjective (u.app K)
  obtain ⟨k, hk⟩ := (taylorCompletionUnit_bijective L (taylorComplete K)).surjective g
  change f ≫ g = u.app K at hg
  change u.app L ≫ k = g at hk
  have hu : u.app K ≫ T.map f = f ≫ u.app L := (u.naturality f).symm
  refine ⟨k, (taylorCompletionUnit_bijective K (taylorComplete K)).injective ?_,
    (taylorCompletionUnit_bijective L (taylorComplete L)).injective ?_⟩
  · change u.app K ≫ T.map f ≫ k = u.app K ≫ 𝟙 _
    rw [← Category.assoc, hu, Category.assoc, hk, hg, Category.comp_id]
  · apply (bijective_precomp_of_taylor_reduction hf (taylorComplete L)).injective
    change f ≫ u.app L ≫ k ≫ T.map f = f ≫ u.app L ≫ 𝟙 _
    rw [← Category.assoc (u.app L), hk, ← Category.assoc, hg, hu, Category.comp_id]

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. Taylor completion of the
cyclotomic unit is a natural isomorphism on the entire derived category. -/
theorem isIso_taylorCompletion_cyclotomicUnit :
    IsIso (Functor.whiskerRight cyclotomicCompletionUnit taylorCompletionFunctor) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro K
  apply isIso_taylorCompletionFunctor_map
  have hi := (isCyclotomicCompletion_obj K).unit_reduction isTaylorOrCyclotomic_h (le_refl 1)
  rw [pow_one] at hi
  exact hi

/-- Taylor completion before and after cyclotomic completion, identified
by applying Taylor completion to the natural cyclotomic unit. -/
def taylorCompletionCyclotomicIso :
    taylorCompletionFunctor ≅ cyclotomicCompletionFunctor ⋙ taylorCompletionFunctor :=
  letI := isIso_taylorCompletion_cyclotomicUnit
  asIso (Functor.whiskerRight cyclotomicCompletionUnit taylorCompletionFunctor)

section Diagrams

variable {B : Type*} [Category* B] {F L Y : B ⥤ D}

private theorem bijective_on_diagrams (u : F ⟶ L)
    (hu : ∀ i j, Function.Bijective (fun g : L.obj i ⟶ Y.obj j => u.app i ≫ g)) :
    Function.Bijective (fun g : L ⟶ Y => u ≫ g) := by
  constructor
  · intro f g he
    exact NatTrans.ext (funext fun i => (hu i i).injective (NatTrans.congr_app he i))
  · intro f
    choose g hg using fun i => (hu i i).surjective (f.app i)
    change ∀ i, u.app i ≫ g i = f.app i at hg
    refine ⟨{ app := g, naturality := ?_ }, NatTrans.ext (funext hg)⟩
    intro i j k
    apply (hu i j).injective
    change u.app i ≫ L.map k ≫ g j = u.app i ≫ g i ≫ Y.map k
    rw [← Category.assoc, ← u.naturality, Category.assoc, hg, ← Category.assoc, hg, f.naturality]

/-- The cyclotomic universal property holds on entire diagrams, with no
assumption of functorial choices of distinguished triangles. -/
theorem cyclotomicCompletionUnit_bijective_diagram (F : B ⥤ D)
    (hY : ∀ i, IsCyclotomicallyComplete (Y.obj i)) :
    Function.Bijective (fun g : F ⋙ cyclotomicCompletionFunctor ⟶ Y =>
      Functor.whiskerLeft F cyclotomicCompletionUnit ≫ g) :=
  bijective_on_diagrams (F := F) _ (fun i j => cyclotomicCompletionUnit_bijective (F.obj i) (hY j))

private theorem unique_comparison {U V W : B ⥤ D} (u : U ⟶ V) (v : U ⟶ W)
    (huv : Function.Bijective (fun g : V ⟶ V => u ≫ g))
    (huw : Function.Bijective (fun g : V ⟶ W => u ≫ g))
    (hvv : Function.Bijective (fun g : W ⟶ V => v ≫ g))
    (hvw : Function.Bijective (fun g : W ⟶ W => v ≫ g)) :
    ∃! e : V ≅ W, u ≫ e.hom = v := by
  obtain ⟨f, hf⟩ := huw.surjective v
  obtain ⟨g, hg⟩ := hvv.surjective u
  change u ≫ f = v at hf
  change v ≫ g = u at hg
  refine ⟨⟨f, g, huv.injective ?_, hvw.injective ?_⟩, hf,
    fun e he => Iso.ext (huw.injective (he.trans hf.symm))⟩
  · simp only [← Category.assoc, hf, hg, Category.comp_id]
  · simp only [← Category.assoc, hg, hf, Category.comp_id]

/-- A diagram of complete targets equipped with a simultaneous quotient
equivalence from F is uniquely isomorphic to its functorial completion over F. -/
theorem existsUnique_cyclotomicCompletionIso (u : F ⟶ L)
    (hL : ∀ i, IsCyclotomicallyComplete (L.obj i))
    (hu : ∀ i n, IsIso ((derivedReduction (ι (a n))).map (u.app i))) :
    ∃! e : F ⋙ cyclotomicCompletionFunctor ≅ L,
      Functor.whiskerLeft F cyclotomicCompletionUnit ≫ e.hom = u := by
  have hc (i : B) := (isCyclotomicCompletion_obj (F.obj i)).complete
  exact unique_comparison _ u (cyclotomicCompletionUnit_bijective_diagram F hc)
    (cyclotomicCompletionUnit_bijective_diagram F hL)
    (bijective_on_diagrams _ (fun i j => bijective_precomp_of_cyclotomic_reduction (hu i) (hc j)))
    (bijective_on_diagrams _ (fun i j => bijective_precomp_of_cyclotomic_reduction (hu i) (hL j)))

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The composite unit
into Taylor completion of cyclotomic completion is universal on diagrams
of derived h-complete objects. -/
theorem taylorCyclotomicUnit_bijective_diagram (F : B ⥤ D)
    (hY : ∀ i, IsDerivedCompleteAt (Y.obj i) H) :
    Function.Bijective (fun g : (F ⋙ cyclotomicCompletionFunctor) ⋙ taylorCompletionFunctor ⟶ Y =>
      (Functor.whiskerLeft F cyclotomicCompletionUnit ≫
        Functor.whiskerLeft (F ⋙ cyclotomicCompletionFunctor) taylorCompletionUnit) ≫ g) := by
  simp only [Category.assoc]
  exact (cyclotomicCompletionUnit_bijective_diagram F
    (fun i => isCyclotomicallyComplete_of_taylor (hY i))).comp
    (bijective_on_diagrams (Functor.whiskerLeft (F ⋙ cyclotomicCompletionFunctor)
      taylorCompletionUnit) (fun i j => taylorCompletionUnit_bijective
        (cyclotomicCompletionFunctor.obj (F.obj i)) (hY j)))

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. A natural map from
the uncompleted diagram to a derived h-complete diagram that is invertible
modulo h induces a unique natural comparison after both completions.
The equation specifies the comparison on the original diagram. -/
theorem existsUnique_taylorComparisonIso (u : F ⟶ L)
    (hL : ∀ i, IsDerivedCompleteAt (L.obj i) H)
    (hu : ∀ i, IsIso ((derivedReduction H).map (u.app i))) :
    ∃! e : (F ⋙ cyclotomicCompletionFunctor) ⋙ taylorCompletionFunctor ≅ L,
      (Functor.whiskerLeft F cyclotomicCompletionUnit ≫
        Functor.whiskerLeft (F ⋙ cyclotomicCompletionFunctor) taylorCompletionUnit) ≫ e.hom =
          u := by
  have hc (i : B) := taylorComplete (cyclotomicCompletionFunctor.obj (F.obj i))
  exact unique_comparison _ u (taylorCyclotomicUnit_bijective_diagram F hc)
    (taylorCyclotomicUnit_bijective_diagram F hL)
    (bijective_on_diagrams _ (fun i j => bijective_precomp_of_taylor_reduction (hu i) (hc j)))
    (bijective_on_diagrams _ (fun i j => bijective_precomp_of_taylor_reduction (hu i) (hL j)))

end Diagrams
end Masullo.ADII.Hab
