module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Coinduction
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Derived restriction of injective diagrams

Every injective diagram is a retract of a product of diagrams coinduced
from individual objects. We take this product in the larger coefficient
universe, even if the indexing category for sections is small.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u v w
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

section
variable {I : Type u} [Category.{v} I] {A : Type*} [Category* A] [Abelian A]
  [HasProducts.{v} A] [HasProducts.{u} A] [EnoughInjectives A]

private theorem embedProduct (F : I ⥤ A) :
    ∃ i : F ⟶ ∏ᶜ fun c : I => (evaluationRightAdjoint A c).obj (Injective.under (F.obj c)),
      Mono i := by
  let Q (c : I) := (evaluationRightAdjoint A c).obj (Injective.under (F.obj c))
  let a (c : I) : F ⟶ Q c :=
    ((evaluationAdjunctionLeft A c).homEquiv F _) (Injective.ι (F.obj c))
  let i : F ⟶ ∏ᶜ Q := Pi.lift a
  have hi (c : I) : i.app c ≫ (Pi.π Q c).app c ≫
      (evaluationAdjunctionLeft A c).counit.app (Injective.under (F.obj c)) =
        Injective.ι (F.obj c) := by
    rw [← Category.assoc]
    have hh : i.app c ≫ (Pi.π Q c).app c = (a c).app c :=
      NatTrans.congr_app (Pi.lift_comp_π a c) c
    rw [hh]
    exact ((evaluationAdjunctionLeft A c).homEquiv F _).symm_apply_apply _
  have (c : I) : Mono (i.app c) := mono_of_mono_fac (hi c)
  exact ⟨i, NatTrans.mono_of_mono_app i⟩

/-- Enough injectives for diagrams even when the category of indices
and the modules live in different universes. -/
theorem enoughDiagrams : EnoughInjectives (I ⥤ A) := by
  constructor
  intro F
  obtain ⟨i, hi⟩ := embedProduct F
  have (c : I) : Injective ((evaluationRightAdjoint A c).obj (Injective.under (F.obj c))) :=
    (evaluationAdjunctionLeft A c).map_injective _ inferInstance
  exact ⟨⟨_, inferInstance, i, hi⟩⟩

/-- Postcomposition preserves injective diagrams if it preserves
injectives and the products indexed by the objects and arrows. -/
theorem whisker_injectives {B : Type*} [Category* B] [Abelian B]
    [HasProducts.{v} B] [HasProducts.{u} B]
    (G : A ⥤ B) [G.PreservesInjectiveObjects]
    [PreservesLimitsOfSize.{v,v} G] [PreservesLimitsOfSize.{u,u} G] :
    ((Functor.whiskeringRight I A B).obj G).PreservesInjectiveObjects := by
  let W := (Functor.whiskeringRight I A B).obj G
  constructor
  intro F hF
  let Q (c : I) := (evaluationRightAdjoint A c).obj (Injective.under (F.obj c))
  obtain ⟨i, hi⟩ := embedProduct F
  let r : Retract F (∏ᶜ Q) :=
    ⟨i, Injective.factorThru (𝟙 F) i, Injective.comp_factorThru (𝟙 F) i⟩
  have e (c : I) (M : A) : W.obj ((evaluationRightAdjoint A c).obj M) ≅
      (evaluationRightAdjoint B c).obj (G.obj M) := by
    refine NatIso.ofComponents (fun t => PreservesProduct.iso G (fun _ : t ⟶ c => M)) ?_
    intro x y f
    refine Pi.hom_ext _ _ fun g => ?_
    dsimp only [W, Functor.whiskeringRight_obj_obj, Functor.comp_map,
      evaluationRightAdjoint_obj_map, PreservesProduct.iso_hom]
    erw [Category.assoc, piComparison_comp_π, Category.assoc, Pi.lift_comp_π,
      piComparison_comp_π, ← G.map_comp, Pi.lift_comp_π]
    rfl
  have (c : I) : Injective (W.obj (Q c)) := Injective.of_iso (e c _).symm
    ((evaluationAdjunctionLeft B c).map_injective _ (G.injective_obj _))
  have : Injective (W.obj (∏ᶜ Q)) :=
    Injective.of_iso (asIso (piComparison W Q)).symm inferInstance
  exact (r.map W).injective

end

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasProducts.{w} A] [HasProducts.{w} B]

private theorem discrete_injective {S : Type w} (c : Discrete S) :
    ((evaluation (Discrete S) A).obj c).PreservesInjectiveObjects := by
  classical
  constructor
  intro F hF
  constructor
  intro X Y f i hi
  let m : (Functor.const (Discrete S)).obj X ⟶ F :=
    Discrete.natTrans fun t => if h : c = t then f ≫ F.map (eqToHom h) else 0
  have : Mono ((Functor.const (Discrete S)).map i) := NatTrans.mono_of_mono_app _
  refine ⟨(Injective.factorThru m ((Functor.const (Discrete S)).map i)).app c, ?_⟩
  have h := NatTrans.congr_app (Injective.comp_factorThru m ((Functor.const (Discrete S)).map i)) c
  exact h.trans (by simp [m])

private theorem product_zero (G : A ⥤ B) [G.Additive] {S : Type w}
    [HasExactLimitsOfShape (Discrete S) A] [HasExactLimitsOfShape (Discrete S) B]
    [PreservesLimitsOfShape (Discrete S) G] (M : S → A) (n : ℕ)
    (h : ∀ s, IsZero ((G.rightDerived n).obj (M s))) :
    IsZero ((G.rightDerived n).obj (∏ᶜ M)) := by
  have : EnoughInjectives (Discrete S ⥤ A) := enoughDiagrams
  let W := (Functor.whiskeringRight (Discrete S) A B).obj G
  let L := lim (J := Discrete S) (C := A)
  let L' := lim (J := Discrete S) (C := B)
  let Y := Discrete.functor M
  have : L.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms constLimAdj
  have hz : IsZero ((W.rightDerived n).obj Y) := by
    rw [CategoryTheory.Functor.isZero_iff]
    intro s
    let E := (evaluation (Discrete S) A).obj s
    let E' := (evaluation (Discrete S) B).obj s
    have : E.PreservesInjectiveObjects := discrete_injective s
    exact IsZero.of_iso (h s.as) (((Functor.rightDerivedCompIso W E' n).app Y).symm ≪≫
      Functor.rightDerivedCompIsoOfPreservesInjectiveObjects E G Y n)
  exact IsZero.of_iso (L'.map_isZero hz)
    ((Functor.rightDerivedCompIsoOfPreservesInjectiveObjects L G Y n).symm ≪≫
      (Functor.rightDerivedIsoOfNatIso (preservesLimitNatIso G) n).app Y ≪≫
        (Functor.rightDerivedCompIso W L' n).app Y)

end

section
variable {I : Type u} [SmallCategory I] {D : Type (u+1)} [Category.{u} D]
    {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
    [HasLimitsOfSize.{u,u} A] [HasLimitsOfSize.{u+1,u+1} A]
    [∀ S : Type u, HasExactLimitsOfShape (Discrete S) A]
    [∀ S : Type (u+1), HasExactLimitsOfShape (Discrete S) A]

/-- Higher limits of the restriction of an injective presheaf vanish
when the nonempty categories of charts mapping to each object contract.
The empty categories contribute zero in every degree. -/
theorem restriction_zero (F : I ⥤ D)
    (h : ∀ t : D, Nonempty (CostructuredArrow F t) →
      ∃ o : CostructuredArrow F t, Zigzag (𝟭 _) ((Functor.const _).obj o))
    (Y : D ⥤ A) [Injective Y] (n : ℕ) (hn : 0 < n) :
    letI : EnoughInjectives (I ⥤ A) := enoughDiagrams
    IsZero ((lim.rightDerived n).obj (F ⋙ Y)) := by
  let : EnoughInjectives (I ⥤ A) := enoughDiagrams
  let Q (t : D) := (evaluationRightAdjoint A t).obj (Injective.under (Y.obj t))
  obtain ⟨i, hi⟩ := embedProduct Y
  let r : Retract Y (∏ᶜ Q) :=
    ⟨i, Injective.factorThru (𝟙 Y) i, Injective.comp_factorThru (𝟙 Y) i⟩
  let W := (Functor.whiskeringLeft _ _ A).obj F
  let L := lim (J := I) (C := A)
  have hz (t : D) : IsZero ((L.rightDerived n).obj (W.obj (Q t))) := by
    have : EnoughInjectives (CostructuredArrow F t ⥤ A) := enoughDiagrams
    exact coinduced_zero F t (h t) _ n hn
  have hz' : IsZero ((L.rightDerived n).obj (W.obj (∏ᶜ Q))) :=
    IsZero.of_iso (product_zero L (fun t => W.obj (Q t)) n hz)
      ((L.rightDerived n).mapIso (PreservesProduct.iso W Q))
  let r' := r.map (W ⋙ L.rightDerived n)
  exact IsZero.of_mono r'.i hz'

end
end Masullo.ADIV.CoefficientReduction
