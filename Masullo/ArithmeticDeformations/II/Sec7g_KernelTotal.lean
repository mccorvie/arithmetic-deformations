module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Masullo.ArithmeticDeformations.II.Sec7g_KernelTotal_Imports

/-!
# Kernels of augmented cosimplicial complexes

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–951).
The additive comparison is compatible with short exact sequences of augmented
diagrams. In total degree `n` there are only finitely many pairs `p + q = n`,
so the coproduct over those pairs is also a product.
-/

public section

namespace Masullo.ADII.Descent

open CategoryTheory Limits HomologicalComplex
open AlgebraicTopology HomologicalComplex₂
open scoped Simplicial

attribute [local instance] ToricPresentation.affineTensorSigns

local notation "upN" => ComplexShape.up ℕ
local notation "totalDegree" => ComplexShape.π upN upN upN

section FiniteSums

private theorem shortExact_of_evaluations {J C : Type*} [Category* J] [Category* C]
    [Abelian C] (s : ShortComplex (J ⥤ C))
    (hs : ∀ j, (s.map ((evaluation J C).obj j)).ShortExact) :
    s.ShortExact := by
  have : ∀ j, Mono (s.f.app j) := fun j => (hs j).mono_f
  have : ∀ j, Epi (s.g.app j) := fun j => (hs j).epi_g
  refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun j => ?_
  have hj := (ShortComplex.exact_iff_isZero_homology _).mp (hs j).exact
  exact hj.of_iso (s.mapHomologyIso ((evaluation J C).obj j)).symm

-- The finite discrete colimit preserves kernels via the biproduct isomorphism.
private theorem shortExact_finiteSum {C : Type*} [Category* C] [Abelian C]
    {I : Type} [Finite I] {X Y Z : I → C}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)
    (w : ∀ i, f i ≫ g i = 0) (h : ∀ i, (ShortComplex.mk (f i) (g i) (w i)).ShortExact)
    (hw : Limits.Sigma.map f ≫ Limits.Sigma.map g = 0) :
    (ShortComplex.mk (Limits.Sigma.map f) (Limits.Sigma.map g) hw).ShortExact := by
  let s : ShortComplex (Discrete I ⥤ C) :=
    { X₁ := Discrete.functor X
      X₂ := Discrete.functor Y
      X₃ := Discrete.functor Z
      f := Discrete.natTrans fun i => f i.as
      g := Discrete.natTrans fun i => g i.as
      zero := NatTrans.ext (funext fun i => w i.as) }
  have hs := shortExact_of_evaluations s (fun i => h i.as)
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : PreservesFiniteLimits (colim (J := Discrete I) (C := C)) :=
    preservesFiniteLimits_of_natIso HasBiproductsOfShape.colimIsoLim.symm
  exact hs.map_of_exact colim

private theorem finite_totalDegree (n : ℕ) : Finite ((totalDegree) ⁻¹' {n}) := by
  rw [Set.finite_coe_iff]
  exact (Finset.antidiagonal n).finite_toSet.subset fun _ h => Finset.mem_antidiagonal.mpr h

end FiniteSums

section Total

variable {B : Type} [CommRing B]
    {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}

private theorem additiveTotal_map_f (f : D ⟶ E) (n : ℕ) :
    ((additiveTotal B).map f).f n =
      Limits.Sigma.map (g := (additiveBicomplex D).toGradedObject.mapObjFun totalDegree n)
        (f := (additiveBicomplex E).toGradedObject.mapObjFun totalDegree n)
        (fun i => (f.app ⦋i.val.1⦌).f i.val.2) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  erw [Sigma.ι_map]
  exact ιTotal_map _ _ ((alternatingCofaceMapComplex _).map f) upN i.val.1 i.val.2 n i.property

/-- The induced maps on the simple complex are additive on every summand. -/
instance additiveTotal_additive (B : Type) [CommRing B] : (additiveTotal B).Additive where
  map_add {D E} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [HomologicalComplex.add_f_apply, additiveTotal_map_f, additiveTotal_map_f, additiveTotal_map_f]
    refine Sigma.hom_ext _ _ fun i => ?_
    erw [Preadditive.comp_add, Sigma.ι_map, Sigma.ι_map, Sigma.ι_map,
      NatTrans.app_add, HomologicalComplex.add_f_apply, Preadditive.add_comp]

private theorem shortExact_diagonal (s : ShortComplex (SimplexCategory ⥤
    CochainComplex (ModuleCat.{0} B) ℕ))
    (hs : ∀ j, (s.map ((evaluation _ _).obj j)).ShortExact) (n : ℕ)
    (w : ((additiveTotal B).map s.f).f n ≫ ((additiveTotal B).map s.g).f n = 0) :
    (ShortComplex.mk (((additiveTotal B).map s.f).f n)
      (((additiveTotal B).map s.g).f n) w).ShortExact := by
  have := finite_totalDegree n
  revert w
  rw [additiveTotal_map_f, additiveTotal_map_f]
  intro w
  exact shortExact_finiteSum _ _ (fun i => congrArg (fun u => u.f i.val.2)
    (NatTrans.congr_app s.zero ⦋i.val.1⦌))
    (fun i => (shortExact_iff_degreewise_shortExact _).mp (hs ⦋i.val.1⦌) i.val.2) w

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. A short sequence of cosimplicial
cochain complexes that is short exact at each simplex remains short exact
after taking the first-quadrant simple complexes. -/
theorem additiveTotal_shortExact
    (s : ShortComplex (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ))
    (hs : ∀ j, (s.map ((evaluation _ _).obj j)).ShortExact) :
    (s.map (additiveTotal B)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => shortExact_diagonal s hs n
    (congrArg (fun u => u.f n) (s.map (additiveTotal B)).zero)

/-- The additive total functor preserves short exact sequences in the diagram category. -/
theorem additiveTotal_map_shortExact
    {s : ShortComplex (SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)}
    (hs : s.ShortExact) : (s.map (additiveTotal B)).ShortExact :=
  additiveTotal_shortExact s fun j => hs.map_of_exact ((evaluation _ _).obj j)

end Total

section Comparison

open HomologySequence ComposableArrows Abelian

-- At degree zero use left exactness. At a successor degree discard the
-- first term of the six-term segment and apply the five lemma.
private theorem quasiIso_left_of_shortExact {C : Type*} [Category* C] [Abelian C]
    {s t : ShortComplex (CochainComplex C ℕ)} (φ : s ⟶ t)
    (hs : s.ShortExact) (ht : t.ShortExact) (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases n with
  | zero =>
    have := hs.mono_f
    have := ht.mono_f
    exact isIso_of_isIso_of_mono (mapComposableArrows₂ φ 0)
      (composableArrows₂_exact hs 0) (composableArrows₂_exact ht 0)
      (mono_homologyMap_of_mono_of_not_rel s.f 0 Nat.succ_ne_zero)
      (mono_homologyMap_of_mono_of_not_rel t.f 0 Nat.succ_ne_zero)
      (inferInstanceAs (IsIso (homologyMap φ.τ₂ 0)))
      (inferInstanceAs (Mono (homologyMap φ.τ₃ 0)))
  | succ n =>
    exact isIso_of_epi_of_isIso_of_isIso_of_mono
      (composableArrows₅_exact hs n (n + 1) rfl).δ₀
      (composableArrows₅_exact ht n (n + 1) rfl).δ₀
      (δ₀Functor.map (mapComposableArrows₅ φ hs ht n (n + 1) rfl))
      (inferInstanceAs (Epi (homologyMap φ.τ₂ n)))
      (inferInstanceAs (IsIso (homologyMap φ.τ₃ n)))
      (inferInstanceAs (IsIso (homologyMap φ.τ₂ (n + 1))))
      (inferInstanceAs (Mono (homologyMap φ.τ₃ (n + 1))))

end Comparison

section Augmentations

variable {B : Type} [CommRing B]
    {K L M : CochainComplex (ModuleCat.{0} B) ℕ}
    {D E F : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D)
    (b : (Functor.const SimplexCategory).obj L ⟶ E)

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. For a short exact sequence of
augmented diagrams, a quasi-isomorphism on the middle and quotient
augmentations implies a quasi-isomorphism on the kernel augmentation. -/
theorem totalAugmentation_quasiIso_of_shortExact
    (c : (Functor.const SimplexCategory).obj M ⟶ F)
    (i : K ⟶ L) (p : L ⟶ M) (f : D ⟶ E) (g : E ⟶ F)
    (hi : a ≫ f = (Functor.const SimplexCategory).map i ≫ b)
    (hp : b ≫ g = (Functor.const SimplexCategory).map p ≫ c)
    {wK : i ≫ p = 0} {wD : ∀ j, f.app j ≫ g.app j = 0}
    (hK : (ShortComplex.mk i p wK).ShortExact)
    (hD : ∀ j, (ShortComplex.mk (f.app j) (g.app j) (wD j)).ShortExact)
    (hb : QuasiIso (totalAugmentation b)) (hc : QuasiIso (totalAugmentation c)) :
    QuasiIso (totalAugmentation a) := by
  let s := ShortComplex.mk i p wK
  let t := ShortComplex.mk f g (NatTrans.ext (funext wD))
  let φ : s ⟶ t.map (additiveTotal B) :=
    { τ₁ := totalAugmentation a
      τ₂ := totalAugmentation b
      τ₃ := totalAugmentation c
      comm₁₂ := totalAugmentation_naturality a b i f hi
      comm₂₃ := totalAugmentation_naturality b c p g hp }
  exact quasiIso_left_of_shortExact φ hK (additiveTotal_shortExact t hD) hb hc

/-- Paper: ADII v1, Theorem 7.3.1, p. 16. A commuting square with a
quasi-isomorphism on the base and at every simplex transports the
quasi-isomorphism property of the total augmentation in both directions. -/
theorem totalAugmentation_quasiIso_iff_of_square (i : K ⟶ L) (f : D ⟶ E)
    (h : a ≫ f = (Functor.const SimplexCategory).map i ≫ b)
    (hi : QuasiIso i) (hf : ∀ j, QuasiIso (f.app j)) :
    QuasiIso (totalAugmentation a) ↔ QuasiIso (totalAugmentation b) := by
  have := additiveTotal_map_quasiIso f hf
  rw [← quasiIso_iff_comp_right _ ((additiveTotal B).map f),
    totalAugmentation_naturality a b i f h, quasiIso_iff_comp_left]

end Augmentations

end Masullo.ADII.Descent
