module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedNakayama
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import StacksFrontier.Homology.Injectives.DerivedCategory.DerivedLimit
import StacksFrontier.Homology.DerivedIndexing.Extend

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Detect changes of presentation using
the two maps into a larger simplex and the regular generator sequence. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory Stacks.Injectives
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]

private theorem derived_exists [IsGrothendieckAbelian.{u} B] (L : B ⥤ C) [L.Additive] :
    ∃ (R : DerivedCategory B ⥤ DerivedCategory C) (_ : R.CommShift ℤ)
      (_ : R.IsTriangulated)
      (η : L.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R),
      ∀ K : CochainComplex B ℤ, K.IsKInjective → IsIso (η.app K) := by
  let W := HomotopyCategory.quasiIso B (.up ℤ)
  let H := L.mapHomotopyCategory (.up ℤ) ⋙ Qh
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{_,_,0,_,_,0}
    H (exists_kInjective_resolution_of_grothendieck (C := B))).1
  let R := H.totalRightDerived Qh W
  let α := H.totalRightDerivedUnit Qh W
  exact ⟨R, Functor.IsRightDerivedFunctor.commShift R α W ℤ,
    rightDerivedFunctor_isTriangulated L R α, complexUnit L R α,
    fun K hK => isIso_complexUnit_app L R α K⟩

private theorem resolve_map (L : B ⥤ C) [L.Additive]
    (R : DerivedCategory B ⥤ DerivedCategory C)
    (η : L.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R)
    (hi : ∀ K : CochainComplex B ℤ, K.IsKInjective → IsIso (η.app K))
    {X Y : B} {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
    (φ : I.Hom J f) {D : Type*} [Category* D] (F : DerivedCategory C ⥤ D)
    (h : IsIso (F.map (R.map ((singleFunctor B 0).map f)))) :
    IsIso (F.map (Q.map (HomologicalComplex.extendMap
      ((L.mapHomologicalComplex _).map φ.hom) ComplexShape.embeddingUpNat))) := by
  let U := Q ⋙ R ⋙ F
  have : IsIso (U.map I.ι') := (R ⋙ F).map_isIso (Q.map I.ι')
  have h₁ : IsIso (U.map φ.hom') := by
    rw [← isIso_comp_left_iff (U.map I.ι'), ← U.map_comp, φ.ι'_comp_hom', U.map_comp]
    exact IsIso.comp_isIso' h ((R ⋙ F).map_isIso (Q.map J.ι'))
  have := hi I.cochainComplex inferInstance
  have := hi J.cochainComplex inferInstance
  have h₂ : IsIso (F.map (Q.map ((L.mapHomologicalComplex _).map φ.hom'))) := by
    rw [← isIso_comp_right_iff _ (F.map (η.app J.cochainComplex)), ← F.map_comp,
      dsimp% η.naturality φ.hom', F.map_comp]
    exact IsIso.comp_isIso' (F.map_isIso _) h₁
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (Stacks.DerivedIndexing.mapExtendNatIsoSymm L
      ComplexShape.embeddingUpNat) (Q ⋙ F)) φ.hom).mp h₂

end

section
variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

private theorem diagonal_iso {T U : Triangle B} (ht : T ∈ distTriang B)
    (hu : U ∈ distTriang B) (h : T ⟶ U) (zt : T.mor₁ = 0) (zu : U.mor₁ = 0)
    (e : IsIso h.hom₃) : Mono h.hom₂ ∧ Epi h.hom₁ := by
  have := T.mono₂ ht zt
  have := U.epi₃ hu zu
  have : Mono (h.hom₂ ≫ U.mor₂) := by rw [← h.comm₂]; infer_instance
  have : Epi (T.mor₃ ≫ h.hom₁⟦(1 : ℤ)⟧') := by rw [h.comm₃]; infer_instance
  have := epi_of_epi (T.mor₃) (h.hom₁⟦(1 : ℤ)⟧')
  exact ⟨mono_of_mono h.hom₂ U.mor₂, (shiftFunctor B (1 : ℤ)).epi_of_epi_map this⟩

end


variable {A : Type u} [CommRing A] {G : GlobalPrism A}

private theorem tensor_annihilates (x : A) (hx : x ∈ G.I) (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).map (x • 𝟙 M) = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change TensorProduct.tmul A (1 : A ⧸ G.I) (x • m) = 0
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    show algebraMap A (A ⧸ G.I) x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    TensorProduct.zero_tmul]

private theorem reduction_annihilates (x : A) (hx : x ∈ G.I)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (derivedReduction G).map (Q.map (x • 𝟙 K)) = 0 := by
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  let L := ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
  have h : (L.mapHomologicalComplex _).map (x • 𝟙 P) = 0 := by
    ext1 n
    exact tensor_annihilates x hx _
  have e : p ≫ (x • 𝟙 K) = (x • 𝟙 P) ≫ p := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  have hi := D.comparison_isIso_of_kFlat P hP
  change D.functor.map (Q.map (x • 𝟙 K)) = 0
  have h₀ : D.functor.map (Q.map (x • 𝟙 P)) = 0 := by
    apply (cancel_mono (D.comparison.app P)).mp
    rw [dsimp% D.comparison.naturality (x • 𝟙 P)]
    change D.comparison.app P ≫ Q.map ((L.mapHomologicalComplex _).map (x • 𝟙 P)) = _
    rw [h, Q.map_zero]
    exact comp_zero.trans zero_comp.symm
  apply (cancel_epi (D.functor.map (Q.map p))).mp
  rw [← D.functor.map_comp, ← Q.map_comp, e, Q.map_comp, D.functor.map_comp, h₀,
    zero_comp, comp_zero]


local notation "Δ" => SimplexCategory

-- Precomposition by either inclusion into a doubled simplex gives
-- exactly the same map of limits, even on a resolution.
section

private theorem lim_linear [_h : (lim (J := Δ) (C := ModuleCat.{u} A)).Additive] :
    (lim (J := Δ) (C := ModuleCat.{u} A)).Linear A := by
  constructor
  intro M K g r
  apply limit.hom_ext
  intro j
  change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
  rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]

variable [IsGrothendieckAbelian.{u} (Δ ⥤ ModuleCat.{u} A)]
    [hl : (lim (J := Δ) (C := ModuleCat.{u} A)).Additive]
    (R : DerivedCategory (Δ ⥤ ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A))
    (η : (lim (J := Δ) (C := ModuleCat.{u} A)).mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ R)

private theorem scalar_zero
    (hi : ∀ K : CochainComplex (Δ ⥤ ModuleCat.{u} A) ℤ, K.IsKInjective → IsIso (η.app K))
    (x : A) (hx : x ∈ G.I) (X : Δ ⥤ ModuleCat.{u} A) :
    (derivedReduction G).map (R.map ((singleFunctor _ 0).map (x • 𝟙 X))) = 0 := by
  let L := lim (J := Δ) (C := ModuleCat.{u} A)
  have : L.Linear A := lim_linear
  let S := CochainComplex.singleFunctor (Δ ⥤ ModuleCat.{u} A) 0
  obtain ⟨K, p, hK, hp⟩ := exists_kInjective_resolution_of_grothendieck (S.obj X)
  have h : S.map (x • 𝟙 X) ≫ p = p ≫ (x • 𝟙 K) := by
    rw [Functor.map_smul, S.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  let F := derivedReduction G
  have hK' := hi K hK
  have hz : F.map (R.map (Q.map (x • 𝟙 K))) = 0 := by
    apply (cancel_epi (F.map (η.app K))).mp
    rw [← F.map_comp, ← dsimp% η.naturality (x • 𝟙 K), F.map_comp, Functor.map_smul
      (L.mapHomologicalComplex _), CategoryTheory.Functor.map_id]
    rw [show F.map (Q.map (x • 𝟙 ((L.mapHomologicalComplex _).obj K))) = 0 from
      reduction_annihilates x hx _, zero_comp, comp_zero]
  apply (cancel_mono (F.map (R.map (Q.map p)))).mp
  change F.map (R.map (Q.map (S.map _))) ≫ _ = _
  rw [← F.map_comp, ← R.map_comp, ← Q.map_comp, h, Q.map_comp, R.map_comp, F.map_comp, hz,
    comp_zero, zero_comp]

private theorem same_legs
    (hi : ∀ K : CochainComplex (Δ ⥤ ModuleCat.{u} A) ℤ, K.IsKInjective → IsIso (η.app K))
    (D : Δ ⥤ Δ) (α β : 𝟭 Δ ⟶ D) (X : Δ ⥤ ModuleCat.{u} A) :
    R.map ((singleFunctor _ 0).map (Functor.whiskerRight α X)) =
      R.map ((singleFunctor _ 0).map (Functor.whiskerRight β X)) := by
  let L := lim (J := Δ) (C := ModuleCat.{u} A)
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj D
  let S := CochainComplex.singleFunctor (Δ ⥤ ModuleCat.{u} A) 0
  obtain ⟨K, p, hK, hp⟩ := exists_kInjective_resolution_of_grothendieck (S.obj X)
  let t (a : 𝟭 Δ ⟶ D) : K ⟶ (W.mapHomologicalComplex _).obj K :=
    { f n := Functor.whiskerRight a (K.X n)
      comm' n m _ := NatTrans.ext (funext fun i => (K.d n m).naturality (a.app i)) }
  let q := (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).inv.app X ≫
    (W.mapHomologicalComplex _).map p
  have : QuasiIso q := by dsimp only [q]; infer_instance
  have ht (a : 𝟭 Δ ⟶ D) : S.map (Functor.whiskerRight a X) ≫ q = p ≫ t a := by
    apply HomologicalComplex.from_single_hom_ext
    ext1 j
    change X.map (a.app j) ≫ 𝟙 _ ≫ (p.f 0).app (D.obj j) =
      (p.f 0).app j ≫ (K.X 0).map (a.app j)
    rw [Category.id_comp]
    exact (p.f 0).naturality (a.app j)
  have he : (L.mapHomologicalComplex _).map (t α) = (L.mapHomologicalComplex _).map (t β) := by
    ext1 n
    apply limit.hom_ext
    intro j
    change limMap (Functor.whiskerRight α (K.X n)) ≫ _ =
      limMap (Functor.whiskerRight β (K.X n)) ≫ _
    erw [limMap_π, limMap_π]
    exact (limit.w (K.X n) (α.app j)).trans (limit.w (K.X n) (β.app j)).symm
  have := hi K hK
  have he' : R.map (Q.map (t α)) = R.map (Q.map (t β)) := by
    apply (cancel_epi (η.app K)).mp
    rw [← dsimp% η.naturality (t α), ← dsimp% η.naturality (t β), he]
  apply (cancel_mono (R.map (Q.map q))).mp
  change R.map (Q.map (S.map _)) ≫ _ = R.map (Q.map (S.map _)) ≫ _
  rw [← R.map_comp, ← R.map_comp, ← Q.map_comp, ← Q.map_comp, ht, ht, Q.map_comp, Q.map_comp,
    R.map_comp, R.map_comp, he']

end


section

variable {P Q' X Y : Δ ⥤ ModuleCat.{u} A}

/-- A homotopy obtained by assigning two blocks of simplex positions.
Both inclusions into the larger simplex induce the same map on limits. -/
@[expose] public def BlockHomotopic (f g : P ⟶ Q') : Prop :=
  ∃ (D : Δ ⥤ Δ) (α β : 𝟭 Δ ⟶ D) (t : D ⋙ P ⟶ Q'),
    f = Functor.whiskerRight α P ≫ t ∧ g = Functor.whiskerRight β P ≫ t

private theorem block_iso {C : Type*} [Category* C] (L : (Δ ⥤ ModuleCat.{u} A) ⥤ C)
    (hL : ∀ (D : Δ ⥤ Δ) (α β : 𝟭 Δ ⟶ D) (M : Δ ⥤ ModuleCat.{u} A),
      L.map (Functor.whiskerRight α M) = L.map (Functor.whiskerRight β M))
    (a : P ⟶ Q') (b : Q' ⟶ P) (hab : BlockHomotopic (a ≫ b) (𝟙 P))
    (hba : BlockHomotopic (b ≫ a) (𝟙 Q')) : IsIso (L.map a) := by
  have h {M : Δ ⥤ ModuleCat.{u} A} {f : M ⟶ M} (hf : BlockHomotopic f (𝟙 M)) :
      L.map f = 𝟙 _ := by
    obtain ⟨D, α, β, t, rfl, e⟩ := hf
    rw [L.map_comp, hL D α β, ← L.map_comp, ← e]
    exact L.map_id M
  exact ⟨L.map b, (L.map_comp a b).symm.trans (h hab), (L.map_comp b a).symm.trans (h hba)⟩

private theorem triangle_test (U : DerivedCategory (Δ ⥤ ModuleCat.{u} A) ⥤
    DerivedCategory (ModuleCat.{u} (A ⧸ G.I))) [U.CommShift ℤ] [U.IsTriangulated]
    (f : X ⟶ Y) (a : P ⟶ Q') (p : X ⟶ P) (q : Y ⟶ Q') (e : f ≫ q = p ≫ a)
    (x : A) (hp : (x • 𝟙 X) ≫ p = 0) (hq : (x • 𝟙 Y) ≫ q = 0)
    (h₁ : (ShortComplex.mk _ _ hp).ShortExact) (h₂ : (ShortComplex.mk _ _ hq).ShortExact)
    (hz : ∀ Z, U.map ((singleFunctor _ 0).map (x • 𝟙 Z)) = 0)
    (ha : IsIso (U.map ((singleFunctor _ 0).map a))) :
    IsIso (U.map ((singleFunctor _ 0).map f)) := by
  let φ : ShortComplex.mk _ _ hp ⟶ ShortComplex.mk _ _ hq :=
    { τ₁ := f, τ₂ := f, τ₃ := a
      comm₁₂ := by
        change f ≫ (x • 𝟙 _) = (x • 𝟙 _) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := e }
  let k := U.mapTriangle.map (ShortComplex.ShortExact.singleTriangle.map h₁ h₂ φ)
  have d := diagonal_iso (U.map_distinguished _ h₁.singleTriangle_distinguished)
    (U.map_distinguished _ h₂.singleTriangle_distinguished) k (hz X) (hz Y) ha
  have : Mono (U.map ((singleFunctor _ 0).map f)) := d.1
  have : Epi (U.map ((singleFunctor _ 0).map f)) := d.2
  exact isIso_of_mono_of_epi _

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Suppose the reduction of the completed
cosimplicial map has an inverse up to block homotopies. The given lift to
injective resolutions then induces an isomorphism on reduced totals.
The exact sequences are over A, with the special fibre viewed by restriction
of scalars. The first alternative covers the zero ideal. -/
public theorem reduced_limit_of_blocks
    {I : InjectiveResolution X} {J : InjectiveResolution Y} {f : X ⟶ Y}
    (φ : I.Hom J f) (p : X ⟶ P) (q : Y ⟶ Q') (a : P ⟶ Q') (b : Q' ⟶ P)
    (e : f ≫ q = p ≫ a)
    (h : (IsIso p ∧ IsIso q) ∨ ∃ (x : A) (_ : x ∈ G.I)
      (hp : (x • 𝟙 X) ≫ p = 0) (hq : (x • 𝟙 Y) ≫ q = 0),
      (ShortComplex.mk _ _ hp).ShortExact ∧ (ShortComplex.mk _ _ hq).ShortExact)
    (hab : BlockHomotopic (a ≫ b) (𝟙 P)) (hba : BlockHomotopic (b ≫ a) (𝟙 Q')) :
    IsIso ((derivedReduction G).map (DerivedCategory.Q.map (HomologicalComplex.extendMap
      ((lim.mapHomologicalComplex _).map φ.hom) ComplexShape.embeddingUpNat))) := by
  let L := lim (J := Δ) (C := ModuleCat.{u} A)
  let : AB5OfSize.{u,u} (Δ ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Δ ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence Δ).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (Δ ⥤ ModuleCat.{u} A) := {}
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  obtain ⟨R, hs, ht, η, hi⟩ := derived_exists.{u} L
  apply resolve_map L R η hi φ
  let V := singleFunctor _ 0 ⋙ R
  have ha : IsIso (V.map a) := block_iso V (same_legs R η hi) a b hab hba
  rcases h with ⟨hp, hq⟩ | ⟨x, hx, hp, hq, h₁, h₂⟩
  · have : IsIso (V.map f) := by
      rw [← isIso_comp_right_iff _ (V.map q), ← V.map_comp, e, V.map_comp]
      infer_instance
    exact (derivedReduction G).map_isIso (V.map f)
  · let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk G.I)
    exact triangle_test (G := G) (R ⋙ D.functor) f a p q e x hp hq h₁ h₂
      (scalar_zero R η hi x hx) ((derivedReduction G).map_isIso (V.map a))

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
