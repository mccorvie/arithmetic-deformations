module

public import Masullo.ArithmeticDeformations.II.Sec7d_WeightedHom
public import Masullo.ArithmeticDeformations.II.Sec7d_SimplexChains
public import Masullo.ArithmeticDeformations.II.Sec7e_Core

/-!
# Augmented projective weights for totalization

ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–854).
The usual resolution of the constant diagram on Δ can be replaced by any
augmented family as below. Precomposition makes the totals covariant in
injections. The comparison with simplex chains is made before totalizing,
so it applies naturally to unbounded coefficient diagrams.

Only nonempty indices need resolutions. In particular no projectivity
assumption on the constant diagram is needed at the empty index.
-/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted

open CategoryTheory CochainComplex HomologicalComplex

local notation "Δ" => SimplexCategory
local notation "oneI" => FintypeCat.of (Fin 1)

section ResolutionComparison

variable {C : Type*} [Category* C] [Abelian C]
variable {P L M : CochainComplex C ℤ} {A : C}
local notation "Q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- Left orthogonality gives both existence and uniqueness up to homotopy
of lifts along a quasi-isomorphism. -/
private theorem postcompBijective (P : CochainComplex C ℤ) [P.IsKProjective]
    (f : L ⟶ M) (hf : QuasiIso f) :
    Function.Bijective (fun g : (Q).obj P ⟶ (Q).obj L => g ≫ (Q).map f) := by
  have h := IsKProjective.leftOrthogonal P
  rw [← ObjectProperty.isColocal_trW, ← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  exact h ((Q).map f) ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf)

/-- Keep the given chain map as the forward map of the equivalence. -/
private def equivOfQuasiIso [L.IsKProjective] [M.IsKProjective]
    (f : L ⟶ M) (hf : QuasiIso f) : HomotopyEquiv L M := by
  let g := ((postcompBijective M f hf).surjective (𝟙 _)).choose
  have hg : g ≫ (Q).map f = 𝟙 _ :=
    ((postcompBijective M f hf).surjective (𝟙 _)).choose_spec
  refine ⟨f, g.out, HomotopyCategory.homotopyOfEq _ _ ?_, HomotopyCategory.homotopyOfEq _ _ ?_⟩
  · rw [Functor.map_comp, HomotopyCategory.quotient_map_out, (Q).map_id]
    apply (postcompBijective L f hf).injective
    dsimp only
    rw [Category.assoc, hg, Category.comp_id, Category.id_comp]
  · rw [Functor.map_comp, HomotopyCategory.quotient_map_out, hg, (Q).map_id]

/-- At degree zero both terms of the homotopy formula vanish. Thus an
augmentation comparison up to homotopy already commutes strictly. -/
private theorem eqToSingle [P.IsStrictlyLE 0]
    {f g : P ⟶ (singleFunctor C 0).obj A} (h : Homotopy f g) : f = g := by
  apply to_single_hom_ext
  have hd : P.d 0 1 = 0 := (P.isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _
  rw [h.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl), hd,
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    single_obj_d, Limits.zero_comp, Limits.comp_zero, zero_add, zero_add]

/-- An inverse up to homotopy also respects the augmentation strictly. -/
private theorem inv_augmentation [L.IsStrictlyLE 0] (e : HomotopyEquiv P L)
    {p : P ⟶ (singleFunctor C 0).obj A} {q : L ⟶ (singleFunctor C 0).obj A}
    (h : e.hom ≫ q = p) : e.inv ≫ p = q := by
  rw [← h, ← Category.assoc]
  exact eqToSingle ((e.homotopyInvHomId.compRight q).trans (.ofEq (Category.id_comp _)))

private theorem existsLift [P.IsKProjective] [P.IsStrictlyLE 0]
    (p : P ⟶ (singleFunctor C 0).obj A) (q : L ⟶ (singleFunctor C 0).obj A)
    (hq : QuasiIso q) : ∃ f : P ⟶ L, f ≫ q = p := by
  obtain ⟨g, hg⟩ := (postcompBijective P q hq).surjective ((Q).map p)
  refine ⟨g.out, eqToSingle (HomotopyCategory.homotopyOfEq _ _ ?_)⟩
  rw [Functor.map_comp, HomotopyCategory.quotient_map_out]
  exact hg

end ResolutionComparison

/-- Paper: Theorem 7.2.1, pp. 14–15. A contravariant family of augmented
weights on Δ. At every nonempty finite set the weight is a projective
resolution of the constant unit. Injections preserve the augmentation
even when their source is empty. -/
structure WeightDiagram (R : CommRingCat.{0}) where
  K (I : FintypeCat.{0}) : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ
  pull {I J : FintypeCat.{0}} (u : I ↪ J) : K J ⟶ K I
  pull_id (I : FintypeCat.{0}) :
    pull (I := I) (J := I) (Function.Embedding.refl I) = 𝟙 _
  pull_comp {I J L : FintypeCat.{0}} (u : I ↪ J) (v : J ↪ L) :
    pull (I := I) (J := L) (u.trans v) = pull (I := J) (J := L) v ≫ pull (I := I) (J := J) u
  ε (I : FintypeCat.{0}) : K I ⟶ (singleFunctor _ 0).obj (simplexUnit R)
  pull_ε {I J : FintypeCat.{0}} (u : I ↪ J) : pull u ≫ ε I = ε J
  bounded (I : FintypeCat.{0}) (hI : Nonempty I) : (K I).IsStrictlyLE 0
  projective (I : FintypeCat.{0}) (hI : Nonempty I) (n : ℤ) : Projective ((K I).X n)
  quasiIso_ε (I : FintypeCat.{0}) (hI : Nonempty I) : QuasiIso (ε I)

namespace WeightDiagram

variable {R : CommRingCat.{0}} (D : WeightDiagram R)
variable {I J : FintypeCat.{0}}

/-- Nonempty weights are K-projective in the category of diagrams. -/
theorem isKProjective (I : FintypeCat.{0}) (hI : Nonempty I) : (D.K I).IsKProjective := by
  have := D.bounded I hI
  have := D.projective I hI
  exact isKProjective_of_projective _ 0

/-- The two augmentations detect the quasi-isomorphism of the pull map. -/
theorem quasiIso_pull (u : I ↪ J) (hI : Nonempty I) : QuasiIso (D.pull u) := by
  have := D.quasiIso_ε I hI
  rw [← quasiIso_iff_comp_right _ (D.ε I), D.pull_ε]
  exact D.quasiIso_ε J (hI.map u)

/-- The given pull map itself is a homotopy equivalence. -/
def pullEquiv (u : I ↪ J) (hI : Nonempty I) : HomotopyEquiv (D.K J) (D.K I) := by
  have := D.isKProjective I hI
  have := D.isKProjective J (hI.map u)
  exact equivOfQuasiIso _ (D.quasiIso_pull u hI)

@[simp] theorem pullEquiv_hom (u : I ↪ J) (hI : Nonempty I) :
    (D.pullEquiv u hI).hom = D.pull u := by rfl

/-- The inverse of a pull map also lies over the augmentation. -/
theorem pullEquiv_inv_ε (u : I ↪ J) (hI : Nonempty I) :
    (D.pullEquiv u hI).inv ≫ D.ε J = D.ε I := by
  have := D.bounded I hI
  exact inv_augmentation (D.pullEquiv u hI) (D.pull_ε u)

/-- Extension of weights preserves the total up to quasi-isomorphism
for every injection with nonempty source. -/
theorem quasiIso_precomp_pull (u : I ↪ J) (hI : Nonempty I)
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    QuasiIso ((precomp (D.pull u)).app X) :=
  quasiIso_precomp_app X (D.pullEquiv u hI)

/-- Paper: Theorem 7.2.1, pp. 14–15. Weighted totals with extension by
precomposition. The singleton tests follow from the resolution hypotheses. -/
@[expose] def toSimplexWeights : SimplexWeights R where
  total I := total (D.K I)
  extend u := precomp (D.pull u)
  extend_id I := by rw [D.pull_id, precomp_id]
  extend_comp u v := by rw [D.pull_comp, precomp_comp]
  point u X := D.quasiIso_precomp_pull u ⟨0⟩ X
  invariant f hf := by
    have := D.isKProjective oneI ⟨0⟩
    exact quasiIso_total_map _ f hf

theorem toSimplexWeights_total (I : FintypeCat.{0}) :
    D.toSimplexWeights.total I = total (D.K I) := rfl

theorem toSimplexWeights_extend (u : I ↪ J) :
    D.toSimplexWeights.extend u = precomp (D.pull u) := rfl

/-- The maps from the constant weight commute with every extension,
including extensions out of the empty set. -/
theorem precomp_ε_extend (u : I ↪ J) :
    precomp (D.ε I) ≫ D.toSimplexWeights.extend u = precomp (D.ε J) := by
  rw [← D.pull_ε u, precomp_comp]
  rfl

section Comparison

/-- A lift of the augmentation to the standard simplex resolution, promoted
to a homotopy equivalence. The lift is chosen once per nonempty index,
independently of the coefficients. -/
def simplexEquiv (I : FintypeCat.{0}) (hI : Nonempty I) :
    HomotopyEquiv (D.K I) (simplexChains R) := by
  have := D.isKProjective I hI
  have := D.bounded I hI
  let l := existsLift (D.ε I) (simplexChainsAugmentation R)
    (simplexChainsAugmentation_quasiIso R)
  refine equivOfQuasiIso l.choose ?_
  rw [← quasiIso_iff_comp_right _ (simplexChainsAugmentation R), l.choose_spec]
  exact D.quasiIso_ε I hI

@[reassoc (attr := simp)] theorem simplexEquiv_hom_ε (I : FintypeCat.{0}) (hI : Nonempty I) :
    (D.simplexEquiv I hI).hom ≫ simplexChainsAugmentation R = D.ε I := by
  have := D.isKProjective I hI
  have := D.bounded I hI
  exact (existsLift (D.ε I) (simplexChainsAugmentation R)
    (simplexChainsAugmentation_quasiIso R)).choose_spec

@[reassoc (attr := simp)] theorem simplexEquiv_inv_ε (I : FintypeCat.{0}) (hI : Nonempty I) :
    (D.simplexEquiv I hI).inv ≫ D.ε I = simplexChainsAugmentation R :=
  inv_augmentation (D.simplexEquiv I hI) (D.simplexEquiv_hom_ε I hI)

/-- Compatibility with injections up to chain homotopy. Both lifts
induce the same map to the constant diagram. -/
def simplexEquivHomotopy (u : I ↪ J) (hI : Nonempty I) :
    Homotopy (D.pull u ≫ (D.simplexEquiv I hI).hom)
      (D.simplexEquiv J (hI.map u)).hom := by
  have := D.isKProjective J (hI.map u)
  apply HomotopyCategory.homotopyOfEq
  apply (postcompBijective (D.K J) (simplexChainsAugmentation R)
    (simplexChainsAugmentation_quasiIso R)).injective
  dsimp only
  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    D.simplexEquiv_hom_ε, D.pull_ε, D.simplexEquiv_hom_ε]

/-- Natural comparison from the usual total to the total of a nonempty weight. -/
@[expose] def fromSimplexTotal (I : FintypeCat.{0}) (hI : Nonempty I) :
    total (simplexChains R) ⟶ D.toSimplexWeights.total I :=
  precomp (D.simplexEquiv I hI).hom

/-- Reverse comparison, using the inverse chain map of the same equivalence. -/
@[expose] def toSimplexTotal (I : FintypeCat.{0}) (hI : Nonempty I) :
    D.toSimplexWeights.total I ⟶ total (simplexChains R) :=
  precomp (D.simplexEquiv I hI).inv

theorem quasiIso_fromSimplexTotal_app (I : FintypeCat.{0}) (hI : Nonempty I)
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    QuasiIso ((D.fromSimplexTotal I hI).app X) :=
  quasiIso_precomp_app X (D.simplexEquiv I hI)

theorem quasiIso_toSimplexTotal_app (I : FintypeCat.{0}) (hI : Nonempty I)
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    QuasiIso ((D.toSimplexTotal I hI).app X) :=
  quasiIso_precomp_app X (D.simplexEquiv I hI).symm

/-- Comparing totals preserves the maps from the constant weight strictly. -/
theorem precomp_ε_fromSimplexTotal (I : FintypeCat.{0}) (hI : Nonempty I) :
    precomp (simplexChainsAugmentation R) ≫ D.fromSimplexTotal I hI = precomp (D.ε I) := by
  rw [← D.simplexEquiv_hom_ε I hI, precomp_comp]
  rfl

theorem precomp_ε_toSimplexTotal (I : FintypeCat.{0}) (hI : Nonempty I) :
    precomp (D.ε I) ≫ D.toSimplexTotal I hI = precomp (simplexChainsAugmentation R) := by
  rw [← D.simplexEquiv_inv_ε I hI, precomp_comp]
  rfl

end Comparison

section Transfer

/-- A map into the total for the constant weight can be tested after
augmentation with either resolution. This applies in particular to maps
into the total of a constant coefficient diagram. -/
theorem quasiIso_comp_precomp_ε_iff (I : FintypeCat.{0}) (hI : Nonempty I)
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) {Z : CochainComplex (ModuleCat.{0} R) ℤ}
    (a : Z ⟶ (total ((singleFunctor _ 0).obj (simplexUnit R))).obj X) :
    QuasiIso (a ≫ (precomp (D.ε I)).app X) ↔
      QuasiIso (a ≫ (precomp (simplexChainsAugmentation R)).app X) := by
  have := D.quasiIso_fromSimplexTotal_app I hI X
  rw [← quasiIso_iff_comp_right _ ((D.fromSimplexTotal I hI).app X),
    Category.assoc, ← NatTrans.comp_app, D.precomp_ε_fromSimplexTotal]
  rfl

/-- The same coefficient maps are inverted by every nonempty total and by
the usual simplex total. No condition on the map in individual degrees is needed. -/
theorem quasiIso_map_iff (I : FintypeCat.{0}) (hI : Nonempty I)
    {X Y : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) :
    QuasiIso ((D.toSimplexWeights.total I).map f) ↔
      QuasiIso ((total (simplexChains R)).map f) := by
  have := D.quasiIso_fromSimplexTotal_app I hI X
  have := D.quasiIso_fromSimplexTotal_app I hI Y
  rw [← quasiIso_iff_comp_left ((D.fromSimplexTotal I hI).app X),
    ← (D.fromSimplexTotal I hI).naturality, quasiIso_iff_comp_right]

/-- Transfer the front row test for the ordinal sum. -/
theorem front
    (hfront : ∀ X m, QuasiIso ((total (simplexChains R)).map (frontRow X m)))
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (m : Δ) :
    QuasiIso ((D.toSimplexWeights.total oneI).map (frontRow X m)) :=
  (D.quasiIso_map_iff oneI ⟨0⟩ _).mpr (hfront X m)

/-- Transfer the back column test for the ordinal sum. -/
theorem back
    (hback : ∀ X n, QuasiIso ((total (simplexChains R)).map (backColumn X n)))
    (X : Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (n : Δ) :
    QuasiIso ((D.toSimplexWeights.total oneI).map (backColumn X n)) :=
  (D.quasiIso_map_iff oneI ⟨0⟩ _).mpr (hback X n)

/-- Compare the outer total first. For the inner total, the componentwise
comparison becomes a quasi-isomorphism after applying the outer simplex total. -/
theorem quasiIso_iterated_map_iff (I : FintypeCat.{0}) (hI : Nonempty I)
    {X Y : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) :
    QuasiIso ((D.toSimplexWeights.total I).map
      (Functor.whiskerRight f (D.toSimplexWeights.total I))) ↔
      QuasiIso ((total (simplexChains R)).map
        (Functor.whiskerRight f (total (simplexChains R)))) := by
  have h (Z : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
      QuasiIso ((total (simplexChains R)).map (Functor.whiskerLeft Z (D.fromSimplexTotal I hI))) :=
    quasiIso_total_map _ _ (fun i => D.quasiIso_fromSimplexTotal_app I hI (Z.obj i))
  have := h X
  have := h Y
  rw [D.quasiIso_map_iff I hI,
    ← quasiIso_iff_comp_left ((total (simplexChains R)).map
      (Functor.whiskerLeft X (D.fromSimplexTotal I hI))),
    ← Functor.map_comp, Functor.whiskerLeft_comp_whiskerRight,
    Functor.map_comp, quasiIso_iff_comp_right]

/-- Transfer the interchange test for iterated totals. -/
theorem swap
    (hswap : ∀ {X Y : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y),
      QuasiIso ((total (simplexChains R)).map
        (Functor.whiskerRight ((flipFunctor _ _ _).map f) (total (simplexChains R)))) →
      QuasiIso ((total (simplexChains R)).map (Functor.whiskerRight f (total (simplexChains R)))))
    {X Y : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y)
    (hf : QuasiIso ((D.toSimplexWeights.total oneI).map
      (Functor.whiskerRight ((flipFunctor _ _ _).map f) (D.toSimplexWeights.total oneI)))) :
    QuasiIso ((D.toSimplexWeights.total oneI).map
      (Functor.whiskerRight f (D.toSimplexWeights.total oneI))) :=
  (D.quasiIso_iterated_map_iff oneI ⟨0⟩ f).mpr
    (hswap f ((D.quasiIso_iterated_map_iff oneI ⟨0⟩ _).mp hf))

end Transfer

section CompletedBase

open IAlgebra Masullo.ADII.Affine
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

variable (D : WeightDiagram (CommRingCat.of Sh))

/-- Transport a natural comparison from normalized cochains to the usual
simplex total along the singleton comparison, on all discrete inputs. -/
@[expose] def normalizationComparison
    (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ total (simplexChains Sh)) :
    normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ D.toSimplexWeights.total oneI :=
  r ≫ Functor.whiskerLeft _ (D.fromSimplexTotal oneI ⟨0⟩)

theorem normalizationComparison_app
    (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ total (simplexChains Sh))
    (X : Δ ⥤ CommAlgCat.{0} Sh) :
    (D.normalizationComparison r).app X =
      r.app X ≫ (D.fromSimplexTotal oneI ⟨0⟩).app (X ⋙ discreteModules) := rfl

theorem quasiIso_normalizationComparison_app
    (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ total (simplexChains Sh))
    (hr : ∀ X, QuasiIso (r.app X)) (X : Δ ⥤ CommAlgCat.{0} Sh) :
    QuasiIso ((D.normalizationComparison r).app X) := by
  have := hr X
  rw [D.normalizationComparison_app, quasiIso_iff_comp_left]
  exact D.quasiIso_fromSimplexTotal_app oneI ⟨0⟩ _

/-- Paper: Theorem 7.2.1, pp. 14–15. Given the algebra operations and the
weak equivalence on constants for this family, it suffices to verify the
additive tests and normalization comparison on ordinary simplex chains. -/
theorem totalization
    (operations : D.toSimplexWeights.Operations)
    (η : 𝟭 IAlgebra ⟶ Functor.const Δ ⋙ D.toSimplexWeights.integral operations)
    (hη : ∀ A, weakEquivalences (η.app A))
    (hfront : ∀ X m, QuasiIso ((total (simplexChains Sh)).map (frontRow X m)))
    (hback : ∀ X n, QuasiIso ((total (simplexChains Sh)).map (backColumn X n)))
    (hswap : ∀ {X Y : Δ ⥤ Δ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} (f : X ⟶ Y),
      QuasiIso ((total (simplexChains Sh)).map
        (Functor.whiskerRight ((flipFunctor _ _ _).map f) (total (simplexChains Sh)))) →
      QuasiIso ((total (simplexChains Sh)).map (Functor.whiskerRight f (total (simplexChains Sh)))))
    (r : normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⟶
      (Functor.whiskeringRight Δ _ _).obj discreteModules ⋙ total (simplexChains Sh))
    (hr : ∀ X, QuasiIso (r.app X)) (M : DiscreteModel) : Nonempty (Totalization M) :=
  D.toSimplexWeights.totalization operations η hη (D.front hfront) (D.back hback) (D.swap hswap)
    (D.normalizationComparison r) (D.quasiIso_normalizationComparison_app r hr) M

end CompletedBase

end WeightDiagram

end Masullo.ADII.Higher.Weighted
