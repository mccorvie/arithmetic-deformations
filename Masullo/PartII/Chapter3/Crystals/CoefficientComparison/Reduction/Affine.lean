module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Examples
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. The finite-precision affine charts. -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

section
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- A cartesian module takes surjective ring maps to surjective restrictions. -/
theorem restriction_surjective {M : PresheafOfModulesOfCommRing.{u} R}
    (hM : FiniteCartesian R M) {i j : Cᵒᵖ} (g : i ⟶ j)
    (hg : Function.Surjective (R.map g)) : Function.Surjective (M.map g) := by
  let _ := (R.map g).hom.toAlgebra
  obtain ⟨e, he⟩ := DiagonalChart.scalar_extension_tmul (R.map g).hom
    (Q := M.obj j) (M.map g) (by rw [← chartPullback_eq]; exact hM.2 g)
  intro y
  obtain ⟨v, hv⟩ := e.surjective y
  subst y
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨s, rfl⟩ := hg r
    exact ⟨s • x, (M.map_smul g s x).trans (he _ _).symm⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add e a b).symm)⟩

/-- A surjective ring map induces a surjection on sections of the whole spectra. -/
theorem spec_surjective {S T : CommRingCat.{u}} (g : S ⟶ T) (hg : Function.Surjective g) :
    Function.Surjective ((Spec.map g).appLE ⊤ ⊤ le_top) := by
  have ht : (Spec.map g).appLE ⊤ ⊤ le_top = (Spec.map g).appTop := (Spec.map g).appLE_eq_app
  rw [ht]
  intro y
  obtain ⟨x, hx⟩ := hg ((Scheme.ΓSpecIso T).hom y)
  refine ⟨(Scheme.ΓSpecIso S).inv x, ?_⟩
  apply (Scheme.ΓSpecIso T).commRingCatIsoToRingEquiv.injective
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality g)
    ((Scheme.ΓSpecIso S).inv x)).trans
    ((congrArg g ((Scheme.ΓSpecIso S).inv_hom_id_apply x)).trans hx)

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}

/-- At fixed chart and simplex, lowering either precision gives a quotient map. -/
theorem precision_surjective (N : Normalization G) (C : DiagonalChart f)
    (a : SimplexCategory) {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    Function.Surjective (DiagonalChart.coefficientMap N C.refines_refl (𝟙 a) hm hr) := by
  let j : PrecisionIndex f := ((C, a), (m', r'))
  have h : CommRingCat.ofHom (DiagonalChart.coefficientMap N C.refines_refl (𝟙 a)
      (le_refl m') (le_refl r')) = 𝟙 _ :=
    Spec.map_eq_id.mp (PrecisionIndex.schemeMap_id N j)
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  have he := ConcreteCategory.congr_hom h (Ideal.Quotient.mk _ x)
  exact he

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The actual coefficient restrictions on
whole charts are surjective in both precision variables (Complete II.3.4.1.4). -/
theorem coefficient_precision_surjective (H : CoefficientSheaf F)
    (C : DiagonalChart f) (a : SimplexCategory) {p q : (ℕ+ × ℕ+)ᵒᵈ} (g : p ⟶ q) :
    Function.Surjective (H.sheaf.obj.map ((CoverCharts.chart f N).map
      (X := ((C, a), p)) (Y := ((C, a), q)) ((𝟙 C, 𝟙 a), g))) := by
  let i : PrecisionIndex f := ((C, a), p)
  let j : PrecisionIndex f := ((C, a), q)
  let t : i ⟶ j := ((𝟙 C, 𝟙 a), g)
  let u := (CoverCharts.chart f N).map t
  have h : Function.Surjective ((PrismaticOpen.crystalRings f N).map u) :=
    spec_surjective _ (precision_surjective N C a (leOfHom g).1 (leOfHom g).2)
  intro y
  obtain ⟨x, hx⟩ := restriction_surjective F.property.2 u h (H.forgetIso.hom.app _ y)
  refine ⟨H.forgetIso.inv.app _ x, ?_⟩
  exact (ConcreteCategory.congr_hom (H.forgetIso.inv.naturality u).symm x).trans
    ((congrArg (H.forgetIso.inv.app _) hx).trans ((H.forgetIso.app _).hom_inv_id_apply y))

end

section
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- A map out of a cartesian presheaf is equivalent to a linear map on the
terminal object. This uses chart descent for the inclusion of that object. -/
theorem cartesian_globalHom {M P : PresheafOfModulesOfCommRing.{u} R}
    (hM : FiniteCartesian R M) {t : C} (ht : IsTerminal t) :
    Function.Bijective (fun g : M ⟶ P => g.app (op t)) := by
  let V := (Functor.const (PUnit.{1})).obj t
  have : V.Final := Functor.final_const_of_isTerminal ht
  have b := restriction_bijective V R (M' := P) hM
  constructor
  · intro g k h
    apply b.1
    apply PresheafOfModules.hom_ext
    exact fun _ => h
  · intro g
    let h : (PresheafOfModules.pushforward₀OfCommRingCat V R).obj M ⟶
        (PresheafOfModules.pushforward₀OfCommRingCat V R).obj P :=
      { app := fun _ => g
        naturality := fun {_ _} _ => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact (congrArg g (M.map_id_apply _ x)).trans (P.map_id_apply _ (g x)).symm }
    obtain ⟨k, hk⟩ := b.2 h
    exact ⟨k, congrArg (fun l => l.app (op PUnit.unit)) hk⟩

/-- A finite cartesian module on an affine Zariski chart is a direct summand
of a finite free module. Hence any additive functor killing the unit kills it. -/
theorem cartesian_vanishing {S : Scheme.{u}} (M : _root_.SheafOfModules.{u} S.ringCatSheaf)
    (hM : FiniteCartesian S.presheaf M.val)
    {D : Type*} [Category D] [Preadditive D] (T : _root_.SheafOfModules.{u} S.ringCatSheaf ⥤ D) [T.Additive]
    (hT : IsZero (T.obj (SheafOfModules.unit S.ringCatSheaf))) : IsZero (T.obj M) := by
  let U : _root_.SheafOfModules.{u} S.ringCatSheaf := SheafOfModules.unit S.ringCatSheaf
  let E := SheafOfModules.evaluation.{u} S.ringCatSheaf (op ⊤)
  have lift (P Q : _root_.SheafOfModules.{u} S.ringCatSheaf) (hP : FiniteCartesian S.presheaf P.val)
      (g : E.obj P ⟶ E.obj Q) : ∃ a : P ⟶ Q, E.map a = g := by
    obtain ⟨a, ha⟩ := (cartesian_globalHom (P := Q.val) hP isTerminalTop).2 g
    exact ⟨⟨a⟩, ha⟩
  obtain ⟨hf, hp⟩ := hM.1 (op ⊤)
  obtain ⟨n, b, d, hd⟩ := dual_frame (A := Γ(S, ⊤)) (M.val.obj (op ⊤))
  choose p h₁ using fun l => lift M U hM (d l)
  choose i h₂ using fun l => lift U M (finiteCartesian_unit S.presheaf)
    (ModuleCat.ofHom (LinearMap.id.smulRight (b l)))
  have hs : ∑ l, p l ≫ i l = 𝟙 M := by
    apply SheafOfModules.hom_ext
    apply (cartesian_globalHom (P := M.val) hM isTerminalTop).1
    change E.map (∑ l, p l ≫ i l) = E.map (𝟙 M)
    simp only [Functor.map_sum, Functor.map_comp, h₁, h₂]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_sum]
    ext x
    rw [LinearMap.sum_apply]
    exact hd x
  rw [IsZero.iff_id_eq_zero]
  rw [← T.map_id, ← hs, T.map_sum]
  exact Finset.sum_eq_zero fun l _ => by
    rw [T.map_comp, hT.eq_of_src (T.map (i l)) 0, comp_zero]

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) [Smooth f]

/-- The ordinary Zariski opens of one finite thickening in the site. -/
@[expose] def fibreInclusion (i : PrecisionIndex f) : (i.scheme N).Opens ⥤ PrismaticOpen N f where
  obj W := ⟨i, W⟩
  map g := PrismaticOpen.inclusion ⟨i, _⟩ _ (leOfHom g)
  map_id _ := (PrismaticOpen.Hom.eq_iff _ _).2 rfl
  map_comp _ _ := (PrismaticOpen.Hom.eq_iff _ _).2 (Category.id_comp (𝟙 i)).symm

/-- The scalar diagram on a single chart is its structure presheaf. -/
theorem fibreRings (i : PrecisionIndex f) :
    (fibreInclusion f N i).op ⋙ PrismaticOpen.crystalRings f N = (i.scheme N).presheaf := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro U V k
  have aux {S : Scheme.{u}} {p : S ⟶ S} (hp : p = 𝟙 S)
      {W Z : S.Opensᵒᵖ} (r : W ⟶ Z) (h : Z.unop ≤ p ⁻¹ᵁ W.unop) :
      p.appLE W.unop Z.unop h = S.presheaf.map r := by
    subst p
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact congrArg S.presheaf.map (Subsingleton.elim _ _)
  change (PrecisionIndex.schemeMap N (𝟙 i)).appLE U.unop V.unop _ =
    𝟙 _ ≫ (i.scheme N).presheaf.map k ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact aux (PrecisionIndex.schemeMap_id N i) k _

/-- The Zariski restriction of the bundle to each finite affine is a
finite cartesian module over the usual structure presheaf. -/
theorem onChart (F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory)
    (i : PrecisionIndex f) :
    ∃ M : (i.scheme N).Modules, FiniteCartesian (i.scheme N).presheaf M.val ∧
      M.val.presheaf = (fibreInclusion f N i).op ⋙ F.obj.presheaf := by
  let V := fibreInclusion f N i
  let R := PrismaticOpen.crystalRings f N
  have h : ∃ P : PresheafOfModulesOfCommRing.{u} (V.op ⋙ R), FiniteCartesian (V.op ⋙ R) P ∧
      P.presheaf = V.op ⋙ F.obj.presheaf := by
    let P := (PresheafOfModules.pushforward₀OfCommRingCat V R).obj F.obj
    refine ⟨P, ⟨fun j => F.property.2.1 (V.op.obj j), ?_⟩, rfl⟩
    intro j k g
    rw [chartPullback_pushforward₀]
    exact F.property.2.2 _
  have he : V.op ⋙ R = (i.scheme N).presheaf := fibreRings f N i
  rw [he] at h
  obtain ⟨P, hp, e⟩ := h
  refine ⟨⟨P, ?_⟩, hp, e⟩
  let S := i.scheme N
  let J := Opens.grothendieckTopology S
  have hS := (Presheaf.isSheaf_iff_isSheaf_forget J S.presheaf (forget CommRingCat.{u})).1
    S.sheaf.property
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  exact fun W T hT => projective_sheafFor P hp T ((isSheaf_iff_isSheaf_of_type J _).1 hS T hT)

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}

/-- Right-derived functors respect finite sums. Use the sum of the two lifts
as a lift of the sum before passing to homology. -/
theorem derived_additive {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (E : C ⥤ D) [E.Additive] (n : ℕ) : (E.rightDerived n).Additive where
  map_add := by
    intro X Y a b
    let I := InjectiveResolution.of X
    let J := InjectiveResolution.of Y
    let f := InjectiveResolution.desc a J I
    let g := InjectiveResolution.desc b J I
    have hf := InjectiveResolution.desc_commutes a J I
    have hg := InjectiveResolution.desc_commutes b J I
    have h : I.ι ≫ (f + g) = (CochainComplex.single₀ C).map (a + b) ≫ J.ι := by
      rw [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp, ← hf, ← hg]
    rw [E.rightDerived_map_eq n (a + b) (f + g) h, E.rightDerived_map_eq n a f hf,
      E.rightDerived_map_eq n b g hg, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The underlying additive sheaf of any
realization, restricted to one finite chart, is acyclic for global sections
on that chart. This computes ordinary Zariski cohomology of the restriction. -/
theorem coefficient_affine_acyclic (H : CoefficientSheaf F) (i : PrecisionIndex f) :
    let S := i.scheme N
    let J := Opens.grothendieckTopology S
    let E := (sheafSections J AddCommGrpCat.{u}).obj (op ⊤)
    letI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ P : Sheaf J AddCommGrpCat.{u},
      Nonempty (P.obj ≅ (fibreInclusion f N i).op ⋙ H.sheaf.obj ⋙ forget₂ _ AddCommGrpCat) ∧
      ∀ (I : InjectiveResolution P) (n : ℕ),
        IsZero (((E.mapHomologicalComplex _).obj I.cocomplex).homology (n + 1)) := by
  intro S J E
  obtain ⟨M, hM, e⟩ := onChart f N F i
  let V := SheafOfModules.toSheaf.{u} S.ringCatSheaf
  refine ⟨V.obj M, ⟨eqToIso e ≪≫ Functor.isoWhiskerLeft _ H.forgetIso.symm⟩, ?_⟩
  intro I n
  have : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := {}
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) := IsGrothendieckAbelian.enoughInjectives.{u}
  have : E.Additive := { map_add := fun {_ _ _ _} => rfl }
  have : IsAffine S := inferInstanceAs (IsAffine (Spec (CommRingCat.of
    (i.1.1.coefficient i.1.2.len N i.2.1 i.2.2))))
  have : (SheafOfModules.unit S.ringCatSheaf).IsQuasicoherent := by
    change (SheafOfModules.unit (Spec (CommRingCat.of
      (i.1.1.coefficient i.1.2.len N i.2.1 i.2.2))).ringCatSheaf).IsQuasicoherent
    exact (AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ _).2 inferInstance
  have hzero : IsZero ((E.rightDerived (n + 1)).obj (V.obj (SheafOfModules.unit S.ringCatSheaf))) :=
    (Functor.map_isZero (forget₂ (ModuleCat.{u} (S.ringCatSheaf.obj.obj (op ⊤))) AddCommGrpCat.{u})
      ((Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
          S.ringCatSheaf ⊤ (n + 1) (SheafOfModules.unit S.ringCatSheaf)).2
        (Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen
          S (SheafOfModules.unit S.ringCatSheaf) ⊤ (isAffineOpen_top S) (n + 1)
          (Nat.succ_pos n)))).of_iso
      ((Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso
          S.ringCatSheaf ⊤ (n + 1)).app (SheafOfModules.unit S.ringCatSheaf)).symm
  have : (E.rightDerived (n + 1)).Additive := derived_additive E _
  exact (cartesian_vanishing M hM (V ⋙ E.rightDerived (n + 1)) hzero).of_iso
    (I.isoRightDerivedObj E (n + 1)).symm

end

end Masullo.ADIV.CoefficientReduction
