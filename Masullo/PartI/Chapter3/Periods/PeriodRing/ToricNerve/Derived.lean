module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Joint
public import StacksFrontier.Homology.DerivedComplete.CechReflection
import StacksFrontier.Homology.DerivedComplete.NakayamaModule
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete I.3.5.3.1, p. 102. Compute joint derived completion of a
diagram of regular cochain complexes by ordinary completion term by term. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory Limits PrimeAction DerivedCompletion
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {A : Type} [CommRing A]
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Q" => (Functor.comp (ComplexShape.Embedding.extendFunctor emb (ModuleCat A)) DerivedCategory.Q)

private theorem terms_complete (I : Ideal A) (C : CochainComplex (ModuleCat.{0} A) ℕ)
    (hC : ∀ n, IsAdicComplete I (C.X n)) : IsDerivedComplete I ((Q).obj C) := by
  intro r hr
  let K := C.extend ComplexShape.embeddingUpNat
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (I := ℕ) (A := (ModuleCat.{0} A))
  apply isDerivedCompleteAt_map DerivedCategory.Q K r
  rw [isDerivedCompleteAt_iff_isIso]
  have hK (j : ℤ) : IsIso ((oneSubSmulShift K r).f j) := by
    let E := HomologicalComplex.eval (ModuleCat.{0} A) (.up ℤ) j
    have : E.Linear A := ⟨fun {_ _} _ _ => rfl⟩
    have hshift : IsIso (oneSubSmulShift (K.X j) r) := by
      by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
      · obtain ⟨n, hn⟩ := hj
        rw [isIso_oneSubSmulShift_congr (C.extendXIso ComplexShape.embeddingUpNat hn),
          isIso_oneSubSmulShift_moduleCat_iff]
        have := hC n
        have hd : TauCeti.IsDerivedComplete I (C.X n) := TauCeti.IsDerivedComplete.of_isAdicComplete
        have ht : (fun a : ℕ → C.X n => fun k => a k - r • a (k+1)) =
            ⇑(TauCeti.telescope (C.X n) r) := by
          funext a k
          rw [TauCeti.telescope_apply]
        exact (congrArg Function.Bijective ht).mpr (hd.bijective hr)
      · have : Subsingleton (K.X j) := ModuleCat.isZero_iff_subsingleton.mp
          (C.isZero_extend_X ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))
        exact (isIso_oneSubSmulShift_moduleCat_iff (K.X j) r).mpr
          ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a, Subsingleton.elim _ _⟩⟩
    change IsIso (E.map (oneSubSmulShift K r))
    let p := piComparison E (fun _ : ℕ => K)
    have hc : E.map (oneSubSmulShift K r) ≫ p = p ≫ oneSubSmulShift (E.obj K) r := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, piComparison_comp_π, ← E.map_comp, oneSubSmulShift_π,
        Functor.map_sub, Functor.map_smul, Category.assoc, oneSubSmulShift_π,
        Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
    rw [← isIso_comp_right_iff _ p, hc, isIso_comp_left_iff]
    exact hshift
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem reflection {J C : Type*} [Category* J] [Category* C]
    (P : C → Prop) (F G : J ⥤ C) (η : F ⟶ G)
    (H : C ⥤ C) (u : 𝟭 C ⟶ H)
    (hc : ∀ X, P (H.obj X))
    (hu : ∀ X Y, P Y → Function.Bijective (fun a : H.obj X ⟶ Y => u.app X ≫ a))
    (hg : ∀ X, P (G.obj X))
    (he : ∀ X Y, P Y → Function.Bijective (fun a : G.obj X ⟶ Y => η.app X ≫ a)) :
    ∃ e : F ⋙ H ≅ G, ∀ X, u.app (F.obj X) ≫ e.hom.app X = η.app X := by
  choose f hf using fun X => (hu (F.obj X) _ (hg X)).surjective (η.app X)
  choose g hge using fun X => (he X _ (hc (F.obj X))).surjective (u.app (F.obj X))
  change ∀ X, u.app (F.obj X) ≫ f X = η.app X at hf
  change ∀ X, η.app X ≫ g X = u.app (F.obj X) at hge
  have hfg (X) : f X ≫ g X = 𝟙 _ := by
    apply (hu _ _ (hc (F.obj X))).injective
    change u.app _ ≫ f X ≫ g X = u.app _ ≫ 𝟙 _
    rw [← Category.assoc, hf, hge, Category.comp_id]
  have hgf (X) : g X ≫ f X = 𝟙 _ := by
    apply (he X _ (hg X)).injective
    change η.app X ≫ g X ≫ f X = η.app X ≫ 𝟙 _
    rw [← Category.assoc, hge, hf, Category.comp_id]
  refine ⟨NatIso.ofComponents (fun X => ⟨f X, g X, hfg X, hgf X⟩) ?_, hf⟩
  intro X Y a
  apply (hu _ _ (hg Y)).injective
  change u.app (F.obj X) ≫ H.map (F.map a) ≫ f Y = u.app (F.obj X) ≫ f X ≫ G.map a
  rw [← Category.assoc, ← u.naturality, Category.assoc, hf, ← Category.assoc, hf]
  exact η.naturality a


variable (t a : A)
local notation "I" => Ideal.span {(t : A), a}
local notation "W" => Functor.mapHomologicalComplex (complete I) (ComplexShape.up ℕ)
local notation "η" => NatTrans.mapHomologicalComplex (unit I) (ComplexShape.up ℕ)

/-- The natural comparison for a whole diagram of complexes. Its component
on precomposition with the derived completion unit is induced by the
ordinary cochain completion map. -/
theorem derivedTermwise {J : Type*} [Category* J] (F : J ⥤ CochainComplex (ModuleCat.{0} A) ℕ)
    (hf : ∀ X n, PairRegular t a ((F.obj X).X n))
    (hg : ∀ X n, PairRegular t a ((complete I).obj ((F.obj X).X n))) :
    ∃ e : (F ⋙ (Q)) ⋙ derivedCompletionFunctor A ![t,a] ≅ (F ⋙ (W)) ⋙ (Q),
      ∀ X, (derivedCompletionUnit A ![t,a]).app ((Q).obj (F.obj X)) ≫ e.hom.app X =
        (Q).map ((η).app (F.obj X)) := by
  have hr : Set.range ![t,a] = ({t,a} : Set A) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rintro (rfl | h)
      · exact ⟨0, rfl⟩
      · obtain rfl : x = a := h
        exact ⟨1, rfl⟩
  obtain ⟨hc, hu⟩ := derivedCompletion_isReflection A ![t,a]
  rw [hr] at hc hu
  let v : (F ⋙ (Q)) ⟶ ((F ⋙ (W)) ⋙ (Q)) :=
    Functor.whiskerRight (Functor.whiskerLeft F (η)) (Q)
  refine reflection (IsDerivedComplete I) _ _ v _ (derivedCompletionUnit A ![t,a]) hc hu ?_ ?_
  · intro X
    apply terms_complete
    intro n
    exact AdicCompletion.isAdicComplete («I» := I) (M := (F.obj X).X n) (Submodule.fg_span (Set.toFinite _))
  · intro X Y hy
    exact universal_joint t a ((η).app (F.obj X))
      (fun n => unit_pair t a _ (hf X n) (hg X n)) Y hy

end Masullo.ADII.Scholze.ToricNerve
