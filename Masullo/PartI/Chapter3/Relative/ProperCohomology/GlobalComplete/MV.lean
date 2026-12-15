module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SiteTest
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.ZariskiRestriction
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. Finite Mayer–Vietoris on the small
étale site. We evaluate a single complex of injectives on all the opens. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated Masullo.ADII.Descent
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {B : Type} [CommRing B]

local notation "ModB" => (ModuleCat B : Type 1)
local notation "Qn" => ComplexShape.embeddingUpNat.extendFunctor ModB ⋙ DerivedCategory.Q

section Exact

/-- Extending by zero from nonnegative to integer degrees preserves short exact sequences. -/
theorem extend_shortExact {D : ShortComplex (CochainComplex ModB ℕ)}
    (hd : D.ShortExact) :
    (D.map (ComplexShape.embeddingUpNat.extendFunctor ModB)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact ShortComplex.shortExact_of_iso
      (D.mapNatIso (e.extendFunctorCompEvalIso ModB hn).symm)
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hd n)
  · have hz (K : CochainComplex ModB ℕ) := K.isZero_extend_X e i (fun n h => hi ⟨n,h⟩)
    exact (ShortComplex.Splitting.ofIsZeroOfIsIso _ (hz D.X₁)
      ((hz D.X₂).isIso (hz D.X₃) _)).shortExact

private theorem complete_sum (J : Ideal B) (K L : CochainComplex ModB ℕ)
    (hk : IsDerivedComplete J ((Qn).obj K)) (hl : IsDerivedComplete J ((Qn).obj L)) :
    IsDerivedComplete J ((Qn).obj (K ⊞ L)) := by
  have hs := extend_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct K L).shortExact
  have ht := DerivedCategory.triangleOfSES_distinguished hs
  intro r hr
  exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ ht) (hl r hr)
    (isDerivedComplete_shift J hk 1 r hr)

private theorem complete_of_pullback (J : Ideal B) {K L M N : CochainComplex ModB ℕ}
    {a : K ⟶ L} {b : K ⟶ M} {c : L ⟶ N} {d : M ⟶ N}
    (p : IsPullback a b c d) (hc : Epi c)
    (hl : IsDerivedComplete J ((Qn).obj L)) (hm : IsDerivedComplete J ((Qn).obj M))
    (hn : IsDerivedComplete J ((Qn).obj N)) : IsDerivedComplete J ((Qn).obj K) := by
  have h : p.shortComplex'.ShortExact :=
    { exact := p.exact_shortComplex'
      mono_f := p.mono_shortComplex'_f
      epi_g := epi_of_epi_fac (biprod.inl_desc c (-d)) }
  have ht := DerivedCategory.triangleOfSES_distinguished (extend_shortExact h)
  exact fun r hr => isDerivedCompleteAt_of_distTriang ht (complete_sum J L M hl hm r hr) (hn r hr)

end Exact

section Site

variable {C : Type 1} [Category.{0} C] {T : GrothendieckTopology C}
    [HasSheafify T (ModuleCat.{0} B)]

private theorem restriction_epi {U V : C} (j : U ⟶ V) [Mono j]
    (I : Sheaf T ModB) [Injective I] : Epi (I.obj.map j.op) := by
  let F := (Functor.whiskeringRight Cᵒᵖ _ _).obj (ModuleCat.free B)
  let L := F ⋙ presheafToSheaf T ModB
  let adj := ((ModuleCat.adj B).whiskerRight Cᵒᵖ).comp (sheafificationAdjunction T ModB)
  have hm : Mono (F.map (yoneda.map j)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro W
    apply (ModuleCat.mono_iff_injective _).mpr
    exact Finsupp.mapDomain_injective (f := fun g : W.unop ⟶ U => g ≫ j)
      (fun _ _ h => (cancel_mono j).mp h)
  have : Mono (L.map (yoneda.map j)) := (presheafToSheaf T ModB).map_mono _
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  let P := I.obj ⋙ forget ModB
  let u : yoneda.obj U ⟶ P := yonedaEquiv.symm x
  let a := (adj.homEquiv _ I).symm u
  let b := Injective.factorThru a (L.map (yoneda.map j))
  refine ⟨yonedaEquiv (adj.homEquiv _ I b), ?_⟩
  change P.map j.op (yonedaEquiv (adj.homEquiv _ I b)) = _
  rw [yonedaEquiv_naturality, ← adj.homEquiv_naturality_left]
  have h : L.map (yoneda.map j) ≫ b = a := Injective.comp_factorThru _ _
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable [HasWeakSheafify T (Type 0)]

private def diagram (I : CochainComplex (Sheaf T ModB) ℕ) :=
  sectionDiagram (((sheafToPresheaf T ModB).mapHomologicalComplex (.up ℕ)).obj I)

private theorem complete_square (J : Ideal B) (sq : T.MayerVietorisSquare) [Mono sq.f₁₂]
    (I : CochainComplex (Sheaf T ModB) ℕ) (hi : ∀ n, Injective (I.X n))
    (h₂ : IsDerivedComplete J ((Qn).obj ((diagram I).obj (op sq.X₂))))
    (h₃ : IsDerivedComplete J ((Qn).obj ((diagram I).obj (op sq.X₃))))
    (h₁ : IsDerivedComplete J ((Qn).obj ((diagram I).obj (op sq.X₁)))) :
    IsDerivedComplete J ((Qn).obj ((diagram I).obj (op sq.X₄))) := by
  have hp : (sq.toSquare.op.map (diagram I)).IsPullback := by
    apply Square.IsPullback.mk
    apply HomologicalComplex.isLimitOfEval
    intro n
    refine (isLimitMapConePullbackConeEquiv (HomologicalComplex.eval _ _ n)
      (sq.toSquare.op.map (diagram I)).fac).symm ?_
    exact (sq.sheafCondition_of_sheaf (I.X n)).isLimit
  have he : Epi ((diagram I).map sq.f₁₂.op) :=
    HomologicalComplex.epi_of_epi_f _ (fun n => restriction_epi _ (I.X n))
  exact complete_of_pullback J hp he h₂ h₃ h₁

end Site

section Opens

variable {X : Scheme.{0}}

private def square (U V : X.Opens) : Square X.Etale :=
  ({ X₁ := U ⊓ V
     X₂ := U
     X₃ := V
     X₄ := U ⊔ V
     f₁₂ := homOfLE inf_le_left
     f₁₃ := homOfLE inf_le_right
     f₂₄ := homOfLE le_sup_left
     f₃₄ := homOfLE le_sup_right
     fac := Subsingleton.elim _ _ } : Square X.Opens).map (opensToEtale X)

private theorem mono_open {U V : X.Opens} (a : U ≤ V) :
    Mono ((opensToEtale X).map (homOfLE a)) := by
  apply Functor.mono_of_mono_map (Scheme.Etale.forget X ⋙ Over.forget X)
  change Mono (X.homOfLE a)
  infer_instance

private theorem open_cover (U V : X.Opens) :
    Sieve.ofTwoArrows (square U V).f₂₄ (square U V).f₃₄ ∈
      X.smallEtaleTopology (square U V).X₄ := by
  rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  have aux (W : X.Opens) (a : W ≤ U ⊔ V) (hx : x.val ∈ W) :
      ((opensToEtale X).map (homOfLE a)).left ⟨x.val, hx⟩ = x :=
    Scheme.homOfLE_apply' a x.val hx
  rcases x.property with hx | hx
  · exact ⟨WalkingPair.left, ⟨x.val, hx⟩, aux U le_sup_left hx⟩
  · exact ⟨WalkingPair.right, ⟨x.val, hx⟩, aux V le_sup_right hx⟩

private theorem open_pullback (U V : X.Opens) : (square U V).IsPullback := by
  apply Square.IsPullback.of_map (Scheme.Etale.forget X ⋙ Over.forget X)
  change IsPullback (X.homOfLE inf_le_left) (X.homOfLE inf_le_right)
    (X.homOfLE (show U ≤ U ⊔ V from le_sup_left)) (X.homOfLE le_sup_right)
  exact isPullback_opens_inf_le _ _

/-- Sections of the given nonnegative complex on an object of the small étale
site of `X`, placed in the derived category by extension by zero. -/
@[expose] def sectionsAt (I : CochainComplex (Sheaf X.smallEtaleTopology ModB) ℕ)
    (U : X.Etale) : DerivedCategory ModB :=
  let Γ := sheafToPresheaf X.smallEtaleTopology ModB ⋙ (evaluation _ _).obj (op U)
  (Qn).obj ((Γ.mapHomologicalComplex (.up ℕ)).obj I)

/-- Changing the representative of an étale object preserves completeness. -/
theorem complete_sections_iso (J : Ideal B)
    (I : CochainComplex (Sheaf X.smallEtaleTopology ModB) ℕ) {U V : X.Etale} (e : U ≅ V)
    (hu : IsDerivedComplete J (sectionsAt I U)) : IsDerivedComplete J (sectionsAt I V) :=
  DerivedCompleteRecurrence.isDerivedComplete_of_iso
    ((diagram I ⋙ (Qn)).mapIso e.symm.op) hu

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The Mayer–Vietoris step for derived
completeness of sections of a complex of injective étale sheaves. -/
theorem complete_sections_sup (J : Ideal B)
    (I : CochainComplex (Sheaf X.smallEtaleTopology ModB) ℕ) (hi : ∀ n, Injective (I.X n))
    (U V : X.Opens)
    (hu : IsDerivedComplete J (sectionsAt I ((opensToEtale X).obj U)))
    (hv : IsDerivedComplete J (sectionsAt I ((opensToEtale X).obj V)))
    (hw : IsDerivedComplete J (sectionsAt I ((opensToEtale X).obj (U ⊓ V)))) :
    IsDerivedComplete J (sectionsAt I ((opensToEtale X).obj (U ⊔ V))) := by
  have : Mono (square U V).f₂₄ := mono_open (show U ≤ U ⊔ V from le_sup_left)
  have : Mono (square U V).f₃₄ := mono_open (show V ≤ U ⊔ V from le_sup_right)
  let sq := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
    (square U V) (open_pullback U V) (open_cover U V)
  have : Mono sq.f₁₂ := mono_open (show U ⊓ V ≤ U from inf_le_left)
  exact complete_square J sq I hi hu hv hw

private theorem compact_induction [X.IsSeparated] (P : X.Opens → Prop)
    (ha : ∀ U, IsAffineOpen U → P U)
    (hs : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V)) (U : X.Opens)
    (hu : IsCompact (U : Set X)) : P U := by
  suffices P U ∧ ∀ W : X.Opens, IsAffineOpen W → P (U ⊓ W) from this.1
  refine compact_open_induction_on U hu ?_ ?_
  · exact ⟨ha _ (isAffineOpen_bot X), fun W _ => by rw [bot_inf_eq]; exact ha _ (isAffineOpen_bot X)⟩
  · rintro V _ ⟨A, hA⟩ ⟨hV, h⟩
    refine ⟨hs V A hV (ha _ hA) (h A hA), fun W hW => ?_⟩
    change P ((V ⊔ A) ⊓ W)
    rw [inf_sup_right]
    refine hs _ _ (h W hW) (ha _ (hA.inf hW)) ?_
    rw [inf_assoc, ← inf_assoc W, inf_comm W A, inf_assoc A, inf_idem]
    exact h _ (hA.inf hW)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. On a quasi-compact separated scheme
it suffices to check completeness on the affine opens of the same small étale
site. The induction also handles the intersections with a new affine open. -/
theorem complete_sections_of_affine [CompactSpace X] [X.IsSeparated] (J : Ideal B)
    (I : CochainComplex (Sheaf X.smallEtaleTopology ModB) ℕ) (hi : ∀ n, Injective (I.X n))
    (ha : ∀ U : X.Opens, IsAffineOpen U →
      IsDerivedComplete J (sectionsAt I ((opensToEtale X).obj U))) :
    IsDerivedComplete J (sectionsAt I (MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance)) := by
  have h := compact_induction (fun U => IsDerivedComplete J (sectionsAt I ((opensToEtale X).obj U)))
    ha (complete_sections_sup J I hi) ⊤ isCompact_univ
  let e := X.topIso
  exact complete_sections_iso J I (MorphismProperty.Over.isoMk e (Category.comp_id e.hom)) h

end Opens
end Masullo.ADII.Scholze.Projectivity
