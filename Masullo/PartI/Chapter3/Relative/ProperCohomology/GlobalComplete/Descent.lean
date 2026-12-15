module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Total
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Nakayama
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.TestExact
import Masullo.PartI.Chapter3.EtaleDescent.Affine.KernelTotal
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveTransport
import Mathlib.Algebra.Category.ModuleCat.AB

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26, invoking Theorem 7.3.1 on p. 16.
Lifting affine descent from the quotient by a parameter. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite HomologicalComplex Masullo.ADII.Descent SiteTest
attribute [local instance] cochainProducts HasDerivedCategory.standard additiveTotal_linear
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable {B : Type} [CommRing B]
local notation "ModB" => (ModuleCat B : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "Cx" => CochainComplex ModB ℕ
local notation "Qn" => ComplexShape.embeddingUpNat.extendFunctor ModB ⋙ DerivedCategory.Q

section Products

private theorem exact_product {I : Type} (D : I → ShortComplex Cx)
    (h : ∀ i, (D i).ShortExact) :
    ∃ w : Limits.Pi.map (fun i => (D i).f) ≫ Limits.Pi.map (fun i => (D i).g) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let s : ShortComplex (Discrete I ⥤ Cx) :=
    { X₁ := Discrete.functor fun i => (D i).X₁
      X₂ := Discrete.functor fun i => (D i).X₂
      X₃ := Discrete.functor fun i => (D i).X₃
      f := Discrete.natTrans fun i => (D i.as).f
      g := Discrete.natTrans fun i => (D i.as).g
      zero := NatTrans.ext (funext fun i => (D i.as).zero) }
  have : ∀ i, Mono (s.f.app i) := fun i => (h i.as).mono_f
  have : ∀ i, Epi (s.g.app i) := fun i => (h i.as).epi_g
  have hs : s.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
    rw [ShortComplex.exact_iff_isZero_homology]
    refine Functor.isZero _ fun i => ?_
    have hi := (ShortComplex.exact_iff_isZero_homology _).mp (h i.as).exact
    exact hi.of_iso (s.mapHomologyIso ((evaluation _ _).obj i)).symm
  have : HasExactLimitsOfShape (Discrete I) Cx := by
    refine ⟨⟨fun J _ _ => ?_⟩⟩
    refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => ?_
    exact preservesColimitsOfShape_of_natIso
      (preservesLimitNatIso (J := Discrete I) (eval ModB upN n)).symm
  exact ⟨(s.map lim).zero, hs.map_of_exact lim⟩

private theorem quasi_product {I : Type} {K L : I → Cx}
    (f : ∀ i, K i ⟶ L i) (h : ∀ i, QuasiIso (f i)) :
    QuasiIso (Limits.Pi.map f) :=
  quasiIso_discrete_limit (D := Discrete.functor K) (E := Discrete.functor L)
    (Discrete.natTrans fun i => f i.as) (fun i => h i.as)

end Products

variable {C : Type 1} [Category.{0} C] {X : C} (T : SiteTest X)
local notation "Psh" => CochainComplex (Cᵒᵖ ⥤ ModB) ℕ
local notation "ev(" Y ")" => Functor.mapHomologicalComplex (Functor.obj (evaluation Cᵒᵖ ModB) (op Y)) upN

private theorem level_exact (S : ShortComplex Psh)
    (h : ∀ Y, (S.map (ev(Y))).ShortExact) (p : SimplexCategory) :
    ∃ w : (T.levelsMap S.f).app p ≫ (T.levelsMap S.g).app p = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  rw [T.levelsMap_app, T.levelsMap_app]
  exact exact_product (fun i => S.map (ev(((T.U.obj (op p)).obj i)))) (fun i => h _)

private theorem level_scalar {K L : Psh} (u : K ⟶ L) (i : L ⟶ K) (t : B)
    (hs : ∀ Y, evalMap u Y ≫ evalMap i Y = t • 𝟙 _) :
    T.levelsMap u ≫ T.levelsMap i = t • 𝟙 _ := by
  refine NatTrans.ext (funext fun p => ?_)
  refine Pi.hom_ext (f := fun j => evalAt K ((T.U.obj (op p)).obj j)) _ _ fun j => ?_
  erw [NatTrans.comp_app, NatTrans.app_smul, NatTrans.id_app, Linear.smul_comp,
    Category.id_comp, Category.assoc, T.levelsMap_app_π, ← Category.assoc,
    T.levelsMap_app_π, Category.assoc, hs, Linear.comp_smul, Category.comp_id]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Check descent on a given affine
hypercover after reducing modulo the parameter. Here `S.X₂` is the
complex under test, `S.X₃` is the reduction and `u` is the
factorization of multiplication through the kernel. -/
theorem satisfies_of_parameter (t : B) (S : ShortComplex Psh)
    (hs : ∀ Y, (S.map (ev(Y))).ShortExact) (u : S.X₂ ⟶ S.X₁)
    (hu : ∀ Y, QuasiIso (evalMap u Y))
    (hf : ∀ Y, evalMap u Y ≫ evalMap S.f Y = t • 𝟙 _)
    (hc : ∀ Y, IsDerivedComplete (Ideal.span {t}) ((Qn).obj (evalAt S.X₂ Y)))
    (hd : T.Satisfies S.X₃) : T.Satisfies S.X₂ := by
  choose w hw using level_exact T S hs
  let D := ShortComplex.mk (T.levelsMap S.f) (T.levelsMap S.g) (NatTrans.ext (funext w))
  let F := additiveTotal B
  let φ : S.map (ev(X)) ⟶ D.map F :=
    { τ₁ := totalAugmentation (T.augmentation S.X₁)
      τ₂ := totalAugmentation (T.augmentation S.X₂)
      τ₃ := totalAugmentation (T.augmentation S.X₃)
      comm₁₂ := totalAugmentation_naturality _ _ _ _ (T.augmentation_naturality S.f)
      comm₂₃ := totalAugmentation_naturality _ _ _ _ (T.augmentation_naturality S.g) }
  have hv : QuasiIso (F.map (T.levelsMap u)) := by
    apply additiveTotal_map_quasiIso
    intro p
    rw [T.levelsMap_app]
    exact quasi_product _ fun _ => hu _
  have hv' : F.map (T.levelsMap u) ≫ F.map (T.levelsMap S.f) = t • 𝟙 _ := by
    rw [← F.map_comp, level_scalar T u S.f t hf, F.map_smul, F.map_id]
  exact (T.satisfies_iff _).mpr
    (quasiIso_of_parameter t (hs X) (additiveTotal_shortExact D hw) φ
      (evalMap u X) (F.map (T.levelsMap u)) (hu X) hv (hf X) hv'
      (hc X) (complete_test_total T S.X₂ _ hc) ((T.satisfies_iff _).mp hd))

end Masullo.ADII.Scholze.Projectivity
