module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Core
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellNatural
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellUnit
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAssoc
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAug
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Imports
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Resolution
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-! Theorem I.1.6.4.3, p. 46. Functorial homotopy limits in the integral
commutative ℐ-chain algebra model.

These results concern the complex after Taylor expansion over the
h-adic completion of ℤ[q]. Comparing this strict model with the limit
over the Habiro ring in the manuscript requires a separate argument. -/

public section
noncomputable section
namespace Masullo.ADII.Higher

open CategoryTheory Limits IAlgebra Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emptyI" => FintypeCat.of (Fin 0)

/-- Paper: Theorem I.1.6.4.3, p. 46. Homotopy limits of the discrete algebra
diagrams can be taken functorially and have the specified underlying normalization. -/
theorem exists_totalization (M : DiscreteModel) : Nonempty (Totalization M) := by
  let B := CommRingCat.of Sh
  let o : Weighted.Cell.Orders := fun I => by
    letI : Fintype I := FintypeCat.fintype
    exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P := Weighted.Cell.products B o
  refine Weighted.WeightDiagram.totalization_of_pairings (Weighted.Cell.diagram B o) P
    (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_) (P.symmetric_iff.mpr ?_)
    (P.associative_iff.mpr ?_) (Weighted.Cell.diagram_bounded B o) (P.augmented_iff.mpr ?_) M
  · exact fun {_ _ _ _} => Weighted.Cell.products_compatible_apply B o
  · exact Weighted.Cell.products_unital_explicit B o
  · exact Weighted.Cell.products_symmetric B o
  · exact Weighted.Cell.products_associative B o
  · exact Weighted.Cell.products_augmented B o

/-- Paper: Theorem I.1.6.4.3, p. 46. The affine algebra functor is the homotopy
limit of the common cosimplicial algebra in commutative algebra objects. -/
@[expose] def algebraFunctor {M : DiscreteModel} (T : Totalization M) := commonFunctor ⋙ T.total

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Theorem I.1.6.4.3, p. 46. The algebra functor forms the limit of the
entire cosimplicial diagram on smooth integral algebras, coherently in A. -/
theorem algebraFunctor_limit {M : DiscreteModel} (T : Totalization M) :
    IsHomotopyLimit (diagramEquivalences weakEquivalences smoothRings.FullSubcategory)
      ((commonFunctor ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip) (algebraFunctor T) := by
  exact T.limit_family smoothRings.FullSubcategory commonFunctor

section TotalizationComparison

private theorem totalization_comparison {M : DiscreteModel} (T : Totalization M) :
    Nonempty ((T.total ⋙ underlying) ⋙ DerivedCategory.Q ≅
      (normalization ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)) ⋙ DerivedCategory.Q) := by
  obtain ⟨W, l, r, hl, hr⟩ := T.comparison
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  let _ : ∀ D, IsIso ((Functor.whiskerRight l Q).app D) := fun D =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat Sh) (l.app D)).mpr (hl D)
  let _ : ∀ D, IsIso ((Functor.whiskerRight r Q).app D) := fun D =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat Sh) (r.app D)).mpr (hr D)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight l Q)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight r Q)
  exact ⟨asIso (Functor.whiskerRight l Q) ≪≫ (asIso (Functor.whiskerRight r Q)).symm⟩

end TotalizationComparison

/-- Paper: Theorem I.1.6.4.3, p. 46. The underlying equivalence with the common
cochain complex is natural on all smooth integral algebras. -/
theorem underlying_comparison {M : DiscreteModel} (T : Totalization M) :
    Nonempty (algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ≅
      cochains ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q) := by
  obtain ⟨e⟩ := totalization_comparison T
  exact ⟨Functor.isoWhiskerLeft commonFunctor e⟩

/-- Paper: Theorem I.1.6.4.3, p. 46. Via the specified framed equivalence, a
framed representative carries the underlying object of the totalized algebra.
One natural comparison with common cochains works for all frames. -/
theorem framed_transport {M : DiscreteModel} (T : Totalization M) :
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
    let H := ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ e : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ≅ cochains ⋙ Q,
      ∀ {R : Type} [CommRing R] [Algebra S R] {d k : ℕ} (F : FramedPresentation d k R)
        (A : smoothRings.FullSubcategory) (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj),
        ∃ u : Q.obj (H.obj F.L) ≅ DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A)),
          u ≪≫ e.app A = framedEquiv F A φ := by
  obtain ⟨e⟩ := underlying_comparison T
  refine ⟨e, ?_⟩
  intro R _ _ d k F A φ
  exact ⟨framedEquiv F A φ ≪≫ (e.app A).symm,
    by simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]⟩

/-- Paper: Theorem I.1.6.4.3, p. 46. The normalized cochain map detects exactly
when an induced map of algebra totalizations is an equivalence. -/
theorem total_weak_iff {M : DiscreteModel} (T : Totalization M)
    {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh} (f : D ⟶ E) :
    weakEquivalences (T.total.map f) ↔ QuasiIso (normalizeMap f) := by
  obtain ⟨e⟩ := totalization_comparison T
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  let j := ComplexShape.embeddingUpNat
  calc
    weakEquivalences (T.total.map f) ↔ IsIso (Q.map (underlying.map (T.total.map f))) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat Sh) _).symm
    _ ↔ IsIso (Q.map (HomologicalComplex.extendMap (normalizeMap f) j)) :=
      NatIso.isIso_map_iff e f
    _ ↔ QuasiIso (HomologicalComplex.extendMap (normalizeMap f) j) :=
      DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat Sh) _
    _ ↔ QuasiIso (normalizeMap f) := HomologicalComplex.quasiIso_extendMap_iff _ _

section SingletonLocalization

private theorem singleton_derivedConst_equivalence {C : Type*} [Category* C]
    (W : MorphismProperty C) : (derivedConst W (Discrete Unit)).IsEquivalence := by
  let J := Discrete Unit
  let j : J := Discrete.mk ()
  let V := diagramEquivalences W J
  let K : C ⥤ J ⥤ C := Functor.const J
  let E := (evaluation J C).obj j
  have hE : V.IsInvertedBy (E ⋙ W.Q) := fun _ _ f hf =>
    Localization.inverts W.Q W (f.app j) (hf j)
  let L := Localization.Construction.lift (E ⋙ W.Q) hE
  have hK := const_inverts W J
  have : Localization.Lifting W.Q W (K ⋙ V.Q) (derivedConst W J) :=
    ⟨eqToIso (Localization.Construction.fac _ hK)⟩
  have : Localization.Lifting V.Q V (E ⋙ W.Q) L :=
    ⟨eqToIso (Localization.Construction.fac _ hE)⟩
  have evConst : E ⋙ K ≅ 𝟭 (J ⥤ C) := by
    refine NatIso.ofComponents (fun D => ?_) ?_
    · refine NatIso.ofComponents (fun i => ?_) ?_
      · obtain rfl : i = j := Subsingleton.elim _ _
        exact Iso.refl _
      · intro i i' f
        obtain rfl : i = j := Subsingleton.elim _ _
        obtain rfl : i' = j := Subsingleton.elim _ _
        obtain rfl : f = 𝟙 j := Subsingleton.elim _ _
        simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    · intro D D' f
      ext i
      obtain rfl : i = j := Subsingleton.elim _ _
      simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.refl_hom,
        Category.id_comp, Category.comp_id]
      rfl
  refine Localization.isEquivalence W.Q W V.Q V (K ⋙ V.Q) (derivedConst W J) (E ⋙ W.Q) L ?_ ?_
  · exact Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft K (Localization.Lifting.iso V.Q V (E ⋙ W.Q) L) ≪≫ Iso.refl _
  · exact Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft E (Localization.Lifting.iso W.Q W (K ⋙ V.Q) (derivedConst W J)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight evConst V.Q ≪≫ Functor.leftUnitor _

private theorem singleton_cone_bijective_iff {C : Type*} [Category* C]
    (W : MorphismProperty C) {A B : C}
    (c : (derivedConst W (Discrete Unit)).obj (W.Q.obj A) ⟶
      (derivedConst W (Discrete Unit)).obj (W.Q.obj B)) :
    (∀ X : C, Function.Bijective
      (fun f : W.Q.obj X ⟶ W.Q.obj A => (derivedConst W (Discrete Unit)).map f ≫ c)) ↔ IsIso c := by
  let F := derivedConst W (Discrete Unit)
  have : F.IsEquivalence := singleton_derivedConst_equivalence W
  let g := F.preimage c
  have hg : F.map g = c := F.map_preimage c
  have hcomp (X : C) (f : W.Q.obj X ⟶ W.Q.obj A) : F.map f ≫ c = F.map (f ≫ g) := by
    rw [Functor.map_comp, hg]
  constructor
  · intro hc
    have hs := (hc B).surjective (𝟙 (F.obj (W.Q.obj B)))
    obtain ⟨k, hk⟩ := hs
    have hkg : k ≫ g = 𝟙 _ := F.map_injective (by
      rw [← hcomp, F.map_id]
      exact hk)
    have hgk : g ≫ k = 𝟙 _ := (hc A).injective (by
      rw [hcomp, hcomp, Category.assoc, hkg, Category.comp_id, Category.id_comp])
    have : IsIso g := ⟨⟨k, hgk, hkg⟩⟩
    rw [← hg]
    infer_instance
  · intro hc X
    simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      asIso_hom] using
        (Iso.homCongr (Iso.refl (F.obj (W.Q.obj X))) (asIso c)).bijective.comp
          ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective (W.Q.obj X) (W.Q.obj A))

private theorem singleton_limit_iff {C : Type*} [Category* C] (W : MorphismProperty C) (A B : C) :
    IsHomotopyLimit W ((Functor.const (Discrete Unit)).obj B) A ↔
      Nonempty (W.Q.obj A ≅ W.Q.obj B) := by
  let F := derivedConst W (Discrete Unit)
  let V := diagramEquivalences W (Discrete Unit)
  let K : C ⥤ Discrete Unit ⥤ C := Functor.const _
  let e : W.Q ⋙ F ≅ K ⋙ V.Q := eqToIso (Localization.Construction.fac _ (const_inverts W _))
  have : F.IsEquivalence := singleton_derivedConst_equivalence W
  constructor
  · rintro ⟨c, hc⟩
    have : IsIso (c ≫ (e.app B).inv) :=
      (singleton_cone_bijective_iff W _).mp (fun X => by
        have h := (Iso.homCongr (Iso.refl _) (e.app B).symm).bijective.comp (hc X)
        simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
          Iso.symm_hom, Category.assoc] using h)
    exact ⟨F.preimageIso (asIso (c ≫ (e.app B).inv))⟩
  · rintro ⟨i⟩
    refine ⟨F.map i.hom ≫ (e.app B).hom, fun X => ?_⟩
    have h := (singleton_cone_bijective_iff W (F.map i.hom)).mpr (by infer_instance) X
    simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc] using (Iso.homCongr (Iso.refl _) (e.app B)).bijective.comp h

end SingletonLocalization

section DiscreteHomology

private def discrete_homology_zero (M : DiscreteModel) (A : CommAlgCat.{0} Sh) :
    (underlying.obj (M.embed.obj A)).homology 0 ≅ ModuleCat.of Sh A := by
  let i := FintypeCat.of (Fin 1)
  let P := DiscreteModel.presentation M
  let e := (M.embed_presentation).some.app A
  let K := (P.embed.obj A).level i
  have hin : K.d (-1) 0 = 0 := (P.zero_off A i (-1) (by decide)).eq_of_src _ _
  have hout : K.d 0 1 = 0 := (P.zero_off A i 1 (by decide)).eq_of_tgt _ _
  let H := HomologicalComplex.homologyFunctor (ModuleCat Sh) (ComplexShape.up ℤ) 0
  exact H.mapIso ((ChainAlgebra.evaluation (CommRingCat.of Sh)).mapIso e) ≪≫
    (K.isoHomologyπ (-1) 0 (ComplexShape.prev_eq' _ (by decide)) hin).symm ≪≫
    K.iCyclesIso 0 1 (ComplexShape.next_eq' _ (by decide)) hout ≪≫ P.value A i

private theorem underlying_inverts :
    weakEquivalences.IsInvertedBy (underlying ⋙ DerivedCategory.Q) := fun _ _ f hf =>
  (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat Sh) (underlying.map f)).mpr hf

private def localized_underlying :
    weakEquivalences.Localization ⥤ DerivedCategory (ModuleCat Sh) :=
  Localization.Construction.lift (underlying ⋙ DerivedCategory.Q) underlying_inverts

private def localized_homology_zero (M : DiscreteModel) (A : CommAlgCat.{0} Sh) :
    (DerivedCategory.homologyFunctor (ModuleCat Sh) 0).obj
      (localized_underlying.obj (weakEquivalences.Q.obj (M.embed.obj A))) ≅ ModuleCat.of Sh A :=
  let e : weakEquivalences.Q ⋙ localized_underlying ≅ underlying ⋙ DerivedCategory.Q :=
    eqToIso (Localization.Construction.fac _ underlying_inverts)
  (DerivedCategory.homologyFunctor (ModuleCat Sh) 0).mapIso (e.app _) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat Sh) 0).app _ ≪≫ discrete_homology_zero M A

end DiscreteHomology

/-- Paper: Theorem I.1.6.4.3, p. 46. The singleton diagram on the discrete
completed base has a homotopy limit and also an algebra that fails its
universal property. -/
theorem discrete_limit_witness :
    ∃ (M : DiscreteModel) (C : IAlgebra), let B := M.embed.obj (CommAlgCat.of Sh Sh)
      let D := (Functor.const (Discrete Unit)).obj B
      IsHomotopyLimit weakEquivalences D B ∧ ¬ IsHomotopyLimit weakEquivalences D C := by
  obtain ⟨M⟩ := exists_discreteModel
  let B := CommAlgCat.of Sh Sh
  let Z := CommAlgCat.of Sh PUnit
  refine ⟨M, M.embed.obj Z, (singleton_limit_iff _ _ _).mpr ⟨Iso.refl _⟩, ?_⟩
  intro h
  obtain ⟨e⟩ := (singleton_limit_iff _ _ _).mp h
  let H := localized_underlying ⋙ DerivedCategory.homologyFunctor (ModuleCat Sh) 0
  let u := (localized_homology_zero M Z).symm ≪≫ H.mapIso e ≪≫ localized_homology_zero M B
  have hz : IsZero (ModuleCat.of Sh PUnit) := ModuleCat.isZero_of_subsingleton _
  have hSh := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso u.symm)
  exact Int.zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg completedBaseAug (hSh.elim (0 : Sh) 1))

/-- Paper: Theorem I.1.6.4.3, p. 46. The underlying object of the multiplicative
totalization is derived h-complete. -/
theorem algebraFunctor_complete {M : DiscreteModel} (T : Totalization M)
    (A : smoothRings.FullSubcategory) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) := by
  obtain ⟨e⟩ := underlying_comparison T
  let i := e.app A
  intro x hx
  rw [isDerivedCompleteAt_iff_isIso]
  have : IsIso (oneSubSmulShift
      ((cochains ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q).obj A) x) :=
    (isDerivedCompleteAt_iff_isIso).mp (cochains_complete A x hx)
  have hm : IsIso (Limits.Pi.map (fun _ : ℕ => i.hom)) := by infer_instance
  have : IsIso (oneSubSmulShift
      (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) x ≫
        Limits.Pi.map (fun _ : ℕ => i.hom)) := by
    rw [oneSubSmulShift_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Limits.Pi.map (fun _ : ℕ => i.hom))

section PointWitness

open scoped Pointwise Simplicial

private def coefficient_augmentation {R : Type} [CommRing R] [Algebra S R] {n : ℕ}
    (U : ToricPresentation n R) : coefficient U →+* R ⧸ Ideal.span {algebraMap S R h} := by
  let B := U.toPresentation
  let X := OrderRing.localD B ⟨n, ⟨AlgEquiv.refl⟩⟩
  let H := X.HSystem
  let f := B.specialAug.comp X.rho
  have hkill (x) (hx : x ∈ H.level 1) : f x = 0 := by
    have hx' : X.rho x ∈ (pdSystem B.specialEnvelope.object.dividedPowers).level 1 := hx.2
    have hm : X.rho x ∈ B.specialEnvelope.object.ideal := by
      change X.rho x ∈ ((1 : ℕ).factorial : B.specialEnvelope.object) •
        B.specialEnvelope.object.dividedPowers.pdFiltration 1 at hx'
      rwa [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one] at hx'
    exact RingHom.mem_ker.mp (B.specialAug_spec.2 hm)
  let proj := (Pi.evalRingHom (fun m => _ ⧸ H.level m) 1).comp H.limit.subtype
  exact (Ideal.quotEquivOfEq (pow_one _)).toRingHom.comp
    ((Ideal.Quotient.lift (H.level 1) f hkill).comp proj)

private theorem normalization_homology_zero_nonzero
    (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) [Nontrivial (D.obj ⦋0⦌)] :
    ¬ IsZero ((normalize D).homology 0) := by
  let K := normalize D
  let z : normalizedTerm D 0 := ⟨1, Submodule.mem_top⟩
  have hz : z ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have hd : K.d 0 1 z = 0 := by
    apply Subtype.ext
    change (differential D 0 z).val = 0
    simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • D.map (SimplexCategory.δ i) (1 : D.obj ⦋0⦌)) = 0
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_zsmul, map_one, add_neg_cancel]
  let u : ModuleCat.of Sh Sh ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton Sh _ z)
  have hu : u ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (K.d 0 1).hom (a • z) = 0
    exact ((K.d 0 1).hom.map_smul (a : Sh) (z : K.X 0)).trans
      ((congrArg ((a : Sh) • ·) hd).trans (smul_zero _))
  intro hzero
  have hn : (ComplexShape.up ℕ).next 0 = 1 := ComplexShape.next_eq' _ (by decide)
  have hv : K.liftCycles u 1 hn hu = 0 := (hzero.of_iso K.isoHomologyπ₀).eq_of_tgt _ _
  have hu0 : u = 0 := by rw [← K.liftCycles_i u 1 hn hu, hv, zero_comp]
  apply hz
  have hz' : (z : K.X 0) = u.hom 1 := (LinearMap.toSpanSingleton_apply_one Sh _ z).symm
  exact hz'.trans (congrArg (fun f : ModuleCat.of Sh Sh ⟶ K.X 0 => f.hom (1 : Sh)) hu0)

private theorem cochains_nonzero_at_point (A : smoothRings.FullSubcategory) [Nontrivial A.obj] :
    ¬ IsZero (DerivedCategory.Q.obj ((cochains.obj A).extend ComplexShape.embeddingUpNat)) := by
  let V : generatingSets A.obj := (generatingSets_filtered A).nonempty.some
  let U := stage A V
  let D := finiteCech U
  let b := (U.blocks 0)
  let F := fiberEquiv A
  have : Nontrivial (D.obj ⦋0⦌) :=
    (F.toRingHom.comp (coefficient_augmentation b)).domain_nontrivial
  let ff := normalizeMap (colimit.ι (stages A) V)
  have : QuasiIso ff := quasiIso_stage A V
  have hff : IsIso (HomologicalComplex.homologyMap ff 0) :=
    (quasiIsoAt_iff_isIso_homologyMap ff 0).mp ((quasiIso_iff ff).mp ‹QuasiIso ff› 0)
  intro hz
  let H := DerivedCategory.homologyFunctor (ModuleCat Sh) 0
  have hz' := H.map_isZero hz
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat Sh) 0).app
    ((cochains.obj A).extend ComplexShape.embeddingUpNat) ≪≫
      (cochains.obj A).extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl
  exact normalization_homology_zero_nonzero D
    (hz'.of_iso ((@asIso _ _ _ _ _ hff) ≪≫ e.symm))

private theorem completed_h_nonzero : algebraMap S Sh h ≠ 0 := by
  intro hh
  have hx := congrArg (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) 2) hh
  rw [map_zero, (AdicCompletion.evalₐ (Ideal.span (Set.singleton h)) 2).commutes] at hx
  have hmem : h ∈ Ideal.span {h} ^ 2 := Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hh' : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hunit : 1 = h * t := mul_left_cancel₀ hh' (by rw [mul_one, ← mul_assoc, ← pow_two, ← ht])
  have he := congrArg (Polynomial.evalRingHom (1 : ℤ)) hunit
  simp only [map_one, map_mul, h, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, sub_self, zero_mul, one_ne_zero] at he

private theorem augmentation_not_iso (M : DiscreteModel) :
    letI := completedBaseAug.toAlgebra
    ¬ Nonempty (weakEquivalences.Q.obj (M.embed.obj (CommAlgCat.of Sh Sh)) ≅
      weakEquivalences.Q.obj (M.embed.obj (CommAlgCat.of Sh ℤ))) := by
  let _ : Algebra Sh ℤ := completedBaseAug.toAlgebra
  rintro ⟨e⟩
  let H := localized_underlying ⋙ DerivedCategory.homologyFunctor (ModuleCat Sh) 0
  let v := ((localized_homology_zero M (CommAlgCat.of Sh Sh)).symm ≪≫ H.mapIso e ≪≫
    localized_homology_zero M (CommAlgCat.of Sh ℤ)).toLinearEquiv
  have haug : completedBaseAug (algebraMap S Sh h) = 0 := empty_derivedFiber_witness.2.2.2.1
  have hv : v (algebraMap S Sh h) = 0 := by
    calc
      v (algebraMap S Sh h) = v ((algebraMap S Sh h) • (1 : Sh)) := by rw [smul_eq_mul, mul_one]
      _ = (algebraMap S Sh h) • v 1 := v.map_smul _ _
      _ = 0 := by
        rw [Algebra.smul_def]
        change completedBaseAug (algebraMap S Sh h) * v 1 = 0
        rw [haug, zero_mul]
  exact completed_h_nonzero (v.injective (hv.trans v.map_zero.symm))

private theorem singleton_identity_cone {C : Type*} [Category* C]
    (W : MorphismProperty C) (B : C) :
    IsHomotopyLimitCone W ((Functor.const (Discrete Unit)).map (𝟙 B)) := by
  let J := Discrete Unit
  let K : C ⥤ J ⥤ C := Functor.const J
  let F := derivedConst W J
  let fac : W.Q ⋙ F = K ⋙ (diagramEquivalences W J).Q :=
    Localization.Construction.fac _ (const_inverts W J)
  let e := eqToIso (Functor.congr_obj fac B)
  have : F.IsEquivalence := singleton_derivedConst_equivalence W
  intro X
  have he : e.hom ≫ (diagramEquivalences W J).Q.map (K.map (𝟙 B)) = e.hom := by
    rw [K.map_id, (diagramEquivalences W J).Q.map_id]
    exact Category.comp_id _
  change Function.Bijective (fun f : W.Q.obj X ⟶ W.Q.obj B => F.map f ≫ e.hom ≫
    (diagramEquivalences W J).Q.map (K.map (𝟙 B)))
  simp only [he]
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp] using
      (Iso.homCongr (Iso.refl (F.obj (W.Q.obj X))) e).bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective (W.Q.obj X) (W.Q.obj B))

end PointWitness

/-- Paper: Theorem I.1.6.4.3, p. 46. The point gives a nonzero algebra limit.
The identity cone over a singleton is universal. The map to the discrete
special fibre fails the singleton-cone test and the diagram equivalence test. -/
theorem totalization_point_witness :
    ∃ (M : DiscreteModel) (T : Totalization M) (A : smoothRings.FullSubcategory) (_ : A.obj ≃+* ℤ),
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) ∧
      letI := completedBaseAug.toAlgebra
      let f := CommAlgCat.ofHom (Algebra.ofId Sh ℤ)
      let c := Functor.const (Discrete Unit)
      IsHomotopyLimitCone weakEquivalences (c.map (𝟙 (M.embed.obj (CommAlgCat.of Sh Sh)))) ∧
      ¬ IsHomotopyLimitCone weakEquivalences (c.map (M.embed.map f)) ∧
      ¬ weakEquivalences (M.embed.map f) ∧
      ¬ diagramEquivalences weakEquivalences SimplexCategory ((Functor.const _).map (M.embed.map f)) := by
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  let A : smoothRings.FullSubcategory := ⟨CommRingCat.of ℤ, show Algebra.Smooth ℤ ℤ from ⟨inferInstance, inferInstance⟩⟩
  have : Nontrivial A.obj := Int.instNontrivial
  let _ : Algebra Sh ℤ := completedBaseAug.toAlgebra
  let B := M.embed.obj (CommAlgCat.of Sh Sh)
  let Z := M.embed.obj (CommAlgCat.of Sh ℤ)
  let f := CommAlgCat.ofHom (Algebra.ofId Sh ℤ)
  have hne : ¬ Nonempty (weakEquivalences.Q.obj B ≅ weakEquivalences.Q.obj Z) :=
    augmentation_not_iso M
  have hw : ¬ weakEquivalences (M.embed.map f) := fun hf =>
    hne ⟨@asIso _ _ _ _ _ (Localization.inverts weakEquivalences.Q weakEquivalences _ hf)⟩
  refine ⟨M, T, A, RingEquiv.refl _, ?_, singleton_identity_cone weakEquivalences B, ?_, hw, ?_⟩
  · obtain ⟨e⟩ := underlying_comparison T
    exact fun hz => cochains_nonzero_at_point A (hz.of_iso (e.app A).symm)
  · intro hc
    have hlim : IsHomotopyLimit weakEquivalences ((Functor.const (Discrete Unit)).obj Z) B :=
      ⟨_, hc⟩
    exact hne ((singleton_limit_iff _ _ _).mp hlim)
  · exact fun h => hw (h (SimplexCategory.mk 0))

end Masullo.ADII.Higher
