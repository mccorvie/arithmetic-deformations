module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
import Masullo.PartI.Chapter3.EtaleFrames.Comparison_Imports
import Masullo.PartI.Chapter3.EtaleFrames.Transport

/-! Lemma I.1.6.4.2 and Theorem I.3.2.4.1, pp. 45 and 88. The affine zigzag and change of framing.

These computations use the Taylor model over Ŝ. The affine comparison
works with ordinary derived categories. The Habiro comparison and the
higher compatibilities of the completed structure sheaf require separate
arguments. -/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Theorem I.3.2.4.1, p. 88. The fibre at q = 1 of a smooth S-algebra is smooth over ℤ. -/
theorem smooth_specialFiber (R : CommAlgCat.{0} S) (hr : Algebra.Smooth S R) :
    Algebra.Smooth ℤ (red(R)) := by
  let J : Ideal S := Ideal.span {h}
  have hJ : J.map (algebraMap S R) = Ideal.span {algebraMap S R h} := by
    simp only [J, Ideal.map_span, Set.image_singleton]
  let e₁ : (R ⧸ J.map (algebraMap S R)) ≃+* TensorProduct S R (S ⧸ J) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (R : Type) J).toRingEquiv
  let e₂ : red(R) ≃+* (R ⧸ J.map (algebraMap S R)) := Ideal.quotEquivOfEq hJ.symm
  let e₃ : TensorProduct S (S ⧸ J) R ≃+* TensorProduct S R (S ⧸ J) :=
    (Algebra.TensorProduct.comm S (S ⧸ J) R).toRingEquiv
  have hJ1 : J = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    simp only [J, h, map_one]
  let e₄ : (S ⧸ J) ≃+* ℤ := (Ideal.quotEquivOfEq hJ1).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  let g : (S ⧸ J) →+* red(R) := ((e₂.trans e₁).symm.toRingHom.comp e₃.toRingHom).comp
    (algebraMap (S ⧸ J) (TensorProduct S (S ⧸ J) R))
  have hg : g.Smooth :=
    RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance)
      (RingHom.Smooth.comp (RingHom.Smooth.of_bijective e₃.bijective)
        (RingHom.Smooth.of_bijective (e₂.trans e₁).symm.bijective))
  have hc := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (f := e₄.symm.toRingHom) e₄.symm.bijective) hg
  rw [← RingHom.smooth_algebraMap,
    RingHom.ext_int (algebraMap ℤ (red(R))) (g.comp e₄.symm.toRingHom)]
  exact hc

/-- Paper: Theorem I.3.2.4.1, p. 88. Smooth S-algebras with arbitrary algebra maps. -/
@[expose] def smoothLifts : ObjectProperty (CommAlgCat.{0} S) := fun R => Algebra.Smooth S R

/-- Paper: Theorem I.3.2.4.1, p. 88. Quotienting by h is strictly functorial. -/
@[expose] def specialFiber : smoothLifts.FullSubcategory ⥤ SmoothZ where
  obj R := ⟨CommRingCat.of (red(R.obj)), smooth_specialFiber _ R.property⟩
  map {X Y} f := ObjectProperty.homMk (CommRingCat.ofHom
    (Ideal.quotientMap _ f.hom.hom.toRingHom (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (by change f.hom.hom (algebraMap S X.obj h) ∈ Ideal.span {algebraMap S Y.obj h}
          rw [AlgHom.commutes]
          exact Ideal.subset_span (Set.mem_singleton _))))))
  map_id R := by
    apply ObjectProperty.hom_ext smoothRings
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext smoothRings
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

variable {R : Type} [CommRing R] [Algebra S R] {d k l : ℕ}

/-- Paper: Lemma I.1.6.4.2, p. 45. Every finite lift presentation admits target
labels compatible with its given identification of the special fibre. -/
theorem exists_liftLabels (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ (W : generatingSets A.obj) (v : Fin l → Fin W.val.card), ∀ i,
      ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom) (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i))) := by
  classical
  obtain ⟨W₀⟩ := (generatingSets_filtered A).nonempty
  let a : Fin l → A.obj := fun i => φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))
  let Wset : Finset A.obj := W₀.val ∪ Finset.univ.image a
  have ha (i : Fin l) : a i ∈ Wset :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hW : Wset ∈ generatingSets A.obj := by
    have h₀ : Algebra.adjoin ℤ (W₀.val : Set A.obj) = ⊤ := W₀.property
    refine eq_top_iff.mpr (h₀.symm.le.trans (Algebra.adjoin_mono ?_))
    exact Finset.coe_subset.mpr Finset.subset_union_left
  refine ⟨⟨Wset, hW⟩, fun i => Wset.equivFin ⟨a i, ha i⟩, fun i => ?_⟩
  apply (fiberEquiv A).injective
  rw [stage_label]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, Equiv.symm_apply_apply, a]

section

private theorem lift_enlarge (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    {W Z : generatingSets A.obj} (j : W ⟶ Z) (v : Fin l → Fin W.val.card)
    (hv : ∀ i, ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i)))) :
    ∃ (w : Fin l → Fin Z.val.card) (hw : ∀ i, ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A Z).ε (MvPolynomial.X (w i)))),
      substitution _ _ _ v hv ≫ colimit.ι (stages A) W =
        substitution _ _ _ w hw ≫ colimit.ι (stages A) Z := by
  let hj : ∀ x ∈ W.val, x ∈ Z.val := fun _ hx => leOfHom j hx
  let w := labelMap (𝟙 A) W Z hj ∘ v
  have hw (i) : ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A Z).ε (MvPolynomial.X (w i))) := by
    rw [hv]
    apply (fiberEquiv A).injective
    rw [stage_label, stage_label]
    simp only [w, Function.comp_apply, labelMap, Equiv.symm_apply_apply]
    rfl
  refine ⟨w, hw, ?_⟩
  erw [← colimit.w (stages A) j, ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (stages A) Z) (substitution_comp_of_labels U
    (stage A W) (stage A Z) _ _ _ v _ w hv (labelMap_eval (𝟙 A) W Z hj) hw (fun _ => rfl))

end

/-- Paper: Lemma I.1.6.4.2, p. 45. The canonical comparison from a finite
polynomial presentation of any smooth lift is specified by its special-fibre
labels in every target stage containing them. -/
theorem exists_liftMap (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃! η : finiteCech U ⟶ common A, ∀ (W : generatingSets A.obj)
      (v : Fin l → Fin W.val.card)
      (hv : ∀ i, ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
        (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i)))),
      η = substitution _ _ _ v hv ≫ colimit.ι (stages A) W := by
  obtain ⟨W, v, hv⟩ := exists_liftLabels U A φ
  refine ⟨substitution _ _ _ v hv ≫ colimit.ι (stages A) W, ?_, fun η hη => hη W v hv⟩
  intro W' v' hv'
  let := generatingSets_filtered A
  obtain ⟨w, hw, he⟩ := lift_enlarge U A φ (IsFiltered.leftToMax W W') v hv
  obtain ⟨w', hw', he'⟩ := lift_enlarge U A φ (IsFiltered.rightToMax W W') v' hv'
  have hww : w = w' := by
    funext i
    apply (IsFiltered.max W W').val.equivFin.symm.injective
    apply Subtype.ext
    rw [← stage_label, ← stage_label, ← hw, ← hw']
  subst w'
  exact he.trans he'.symm

/-- Paper: Lemma I.1.6.4.2, p. 45. The comparison for a lift with a specified
identification of its special fibre. -/
def liftMap (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :=
  (exists_liftMap U A φ).exists.choose

/-- Paper: Lemma I.1.6.4.2, p. 45. The normalized comparison for an arbitrary
finite polynomial presentation of a smooth lift is a quasi-isomorphism. -/
theorem quasiIso_lift (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    QuasiIso (normalizeMap (liftMap U A φ)) := by
  obtain ⟨W, v, hv⟩ := exists_liftLabels U A φ
  rw [liftMap, (exists_liftMap U A φ).exists.choose_spec W v hv]
  erw [normalizeMap_comp]
  have hsub := quasiIso_substitution U (stage A W) ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
    ((fiberEquiv A).symm.bijective.comp φ.bijective) v hv
  have hst := quasiIso_stage A W
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ hsub hst

section Sweep181Identification

local notation "Ih" => Ideal.span (Set.singleton h)

private theorem sweep181_of_smul {M : Type} [AddCommGroup M] [Module S M] [Module Sh M]
    (hS : ∀ (r : S) (m : M), (algebraMap S Sh r) • m = r • m) (s : Sh) (m : M) :
    AdicCompletion.of Ih M (s • m) = s • AdicCompletion.of Ih M m := by
  apply AdicCompletion.ext
  intro k
  rw [AdicCompletion.smul_eval]
  obtain ⟨s₀, hs₀⟩ := Submodule.Quotient.mk_surjective _ (s.val k)
  have hfg : (Ih : Ideal S).FG := ⟨{h}, by rw [Finset.coe_singleton]; rfl⟩
  have hdiff : s - algebraMap S Sh s₀ ∈ ((Ih) ^ k • ⊤ : Submodule S Sh) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_apply, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of,
      Algebra.algebraMap_self, RingHom.id_apply, ← hs₀, Submodule.mkQ_apply, sub_self]
  have hmem : (s - algebraMap S Sh s₀) • m ∈ ((Ih) ^ k • ⊤ : Submodule S M) := by
    refine Submodule.smul_induction_on hdiff (fun r hr t _ => ?_) (fun a b ha hb => ?_)
    · rw [Algebra.smul_def, mul_smul, hS]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [add_smul]
      exact add_mem ha hb
  rw [AdicCompletion.of_apply, AdicCompletion.of_apply, ← hs₀, Submodule.mkQ_apply,
    Submodule.mkQ_apply]
  change _ = Ideal.Quotient.mk _ s₀ • _
  rw [AdicCompletion.mk_smul_mk, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← hS, ← sub_smul]
  exact hmem

private theorem sweep181_baseMap {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℕ) (r : S) :
    (algebraMap Sh (coefficient (U.blocks n)) (algebraMap S Sh r) : (U.blocks n).coeff) =
      algebraMap S (U.blocks n).coeff r := by
  change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S r) = _
  exact congrArg (OrderRing.localD _ _).HSystem.of
    ((AdicCompletion.mapₐ_of _ _ r).trans
      ((toCompletion ((U.blocks n).Bf (U.blocks n).J)).commutes (algebraMap S _ r)))

private theorem sweep181_degreeEquiv {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (n : ℕ) :
    ∃ ψ : AdicCompletion Ih (normalizedCoeff U.cech n) ≃ₗ[Sh] normalizedTerm (finiteCech U) n,
      ∀ x : normalizedCoeff U.cech n, (ψ (AdicCompletion.of Ih _ x)).val = x.val := by
  have F1 (r : S) (x : U.cech.obj ⦋n⦌) :
      @Eq (U.cech.obj ⦋n⦌) (show U.cech.obj ⦋n⦌ from
        algebraMap S Sh r • (show (finiteCech U).obj ⦋n⦌ from x)) (r • x) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact congrArg (· * x) (sweep181_baseMap U n r)
  have hmem (x : U.cech.obj ⦋n⦌) : x ∈ normalizedCoeff U.cech n ↔
      (show (finiteCech U).obj ⦋n⦌ from x) ∈ normalizedTerm (finiteCech U) n := by
    cases n with
    | zero => exact Iff.rfl
    | succ m =>
      rw [mem_normalizedCoeff]
      rw [normalizedTerm, Submodule.mem_iInf]
      exact Iff.rfl
  let M := normalizedCoeff U.cech n
  let N := normalizedTerm (finiteCech U) n
  let _ : Module S N := Module.compHom N (algebraMap S Sh)
  let e₁ : M ≃ₗ[S] N :=
    { toFun := fun m => ⟨m.1, (hmem m.1).1 m.2⟩
      invFun := fun y => ⟨y.1, (hmem y.1).2 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => Subtype.ext (F1 r m.1).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hofM : Function.Bijective (AdicCompletion.of Ih M) :=
    U.termwise_h_complete (normalizedCochains U.cech) (Or.inl rfl) n
  let ofN : N →ₗ[Sh] AdicCompletion Ih N :=
    { toFun := AdicCompletion.of Ih N
      map_add' := map_add _
      map_smul' := sweep181_of_smul (fun _ _ => rfl) }
  let c := AdicCompletion.congr Ih e₁
  have hnat (m : M) : ofN (e₁ m) = c (AdicCompletion.of Ih M m) := rfl
  have hbij : Function.Bijective ofN := by
    refine ⟨fun y y' hyy => ?_, fun z => ?_⟩
    · have h₁ : AdicCompletion.of Ih M (e₁.symm y) = AdicCompletion.of Ih M (e₁.symm y') := by
        apply c.injective
        rw [← hnat, ← hnat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact hyy
      exact e₁.symm.injective (hofM.1 h₁)
    · obtain ⟨m, hm⟩ := hofM.2 (c.symm z)
      exact ⟨e₁ m, by rw [hnat, hm, LinearEquiv.apply_symm_apply]⟩
  let o := LinearEquiv.ofBijective ofN hbij
  refine ⟨c.trans o.symm, fun x => ?_⟩
  have hx : o (e₁ x) = c (AdicCompletion.of Ih M x) := hnat x
  rw [LinearEquiv.trans_apply, ← hx, LinearEquiv.symm_apply_apply]
  rfl

private theorem sweep181_normalize_d {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R) (i : ℕ)
    (y : normalizedTerm (finiteCech U) i) :
    ((normalize (finiteCech U)).d i (i+1)).hom y = differential (finiteCech U) i y := by
  have hd := CochainComplex.of_d (fun n => ModuleCat.of Sh (normalizedTerm (finiteCech U) n))
    (fun n => ModuleCat.ofHom (differential (finiteCech U) n))
    i
  have hd₂ : (normalize (finiteCech U)).d i (i+1) =
      ModuleCat.ofHom (differential (finiteCech U) i) := hd
  exact congrArg (fun f => ModuleCat.Hom.hom f y) hd₂

private theorem sweep181_completed_d {l : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation l R) (i : ℕ)
    (y : ((H).obj (normalizedCochains U.cech)).X i) :
    (((H).obj (normalizedCochains U.cech)).d i (i+1)).hom y =
      AdicCompletion.map Ih (normalizedStep U.cech i) y := by
  have hd := CochainComplex.of_d (fun a => ModuleCat.of S (normalizedCoeff U.cech a))
    (fun a => ModuleCat.ofHom (normalizedStep U.cech a))
    i
  have hd₂ : (normalizedCochains U.cech).d i (i+1) = ModuleCat.ofHom (normalizedStep U.cech i) := hd
  rw [CategoryTheory.Functor.mapHomologicalComplex_obj_d]
  exact congrArg (fun f : (normalizedCochains U.cech).X i ⟶ (normalizedCochains U.cech).X (i+1) =>
    ModuleCat.Hom.hom (ToricPresentation.hCompletion.map f) y) hd₂

end Sweep181Identification

/-- Paper: Theorem I.3.2.4.1, p. 88. On a finite presentation the completed-base
complex of §I.1.7.1 agrees with normalization using the §I.1.4.2 action of completed scalars.
The identification fixes every normalized coefficient. -/
theorem exists_finiteIdentification (U : ToricPresentation l R) :
    ∃! e : (H).obj (normalizedCochains U.cech) ≅ normalize (finiteCech U),
      ∀ n (x : normalizedCoeff U.cech n),
        (e.hom.f n (AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n) x)).val =
          x.val := by
  choose ψ₀ hψ using sweep181_degreeEquiv U
  let ψ : ∀ n, AdicCompletion (Ideal.span (Set.singleton h)) ((normalizedCochains U.cech).X n) ≃ₗ[Sh]
      normalizedTerm (finiteCech U) n := ψ₀
  have hsurj (n : ℕ) : Function.Surjective
      (AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n)) :=
    (U.termwise_h_complete _ (Or.inl rfl) n).2
  let φ : (H).obj (normalizedCochains U.cech) ⟶ normalize (finiteCech U) :=
    { f := fun n => ModuleCat.ofHom (ψ n).toLinearMap
      comm' := by
        rintro i j (rfl : i + 1 = j)
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := hsurj i z
        apply Subtype.ext
        let x' : normalizedCoeff U.cech i := x
        have e1 := sweep181_normalize_d U i (ψ i (AdicCompletion.of (Ideal.span (Set.singleton h)) _ x'))
        have e2 := sweep181_completed_d U i (AdicCompletion.of (Ideal.span (Set.singleton h)) _ x')
        have mid : (differential (finiteCech U) i (ψ i (AdicCompletion.of (Ideal.span (Set.singleton h)) _ x'))).val =
            (ψ (i+1) (AdicCompletion.map (Ideal.span (Set.singleton h)) (normalizedStep U.cech i)
              (AdicCompletion.of (Ideal.span (Set.singleton h)) _ x'))).val := by
          rw [AdicCompletion.map_of]
          refine Eq.trans ?_ (hψ (i+1) (normalizedStep U.cech i x')).symm
          have h1 : (ψ i (AdicCompletion.of (Ideal.span (Set.singleton h)) _ x')).val = x'.val := hψ i x'
          simp only [differential, normalizedStep, LinearMap.codRestrict_apply,
            LinearMap.comp_apply, Submodule.subtype_apply, cofaceSum, h1, LinearMap.sum_apply,
            LinearMap.smul_apply]
          erw [LinearMap.sum_apply]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          erw [LinearMap.smul_apply]
          rfl
        exact (congrArg Subtype.val e1).trans (mid.trans
          (congrArg (fun w => (ψ (i+1) w).val) e2).symm) }

  have hiso : IsIso φ := by
    have (n : ℕ) : IsIso (φ.f n) := (ψ n).toModuleIso.isIso_hom
    exact HomologicalComplex.Hom.isIso_of_components φ
  refine ⟨asIso φ, fun n x => hψ n x, fun e' he' => ?_⟩
  ext n z
  obtain ⟨x, rfl⟩ := hsurj n z
  apply Subtype.ext
  rw [he' n x, asIso_hom]
  exact (hψ n x).symm

section LiftComparison

/-- The component formula for the chosen normalized map in §I.1.6.4.
The proof in the common presentation module is private. -/
@[expose] def NormalizationFormula : Prop :=
  ∀ {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh} (f : D ⟶ E) (a : ℕ)
    (x : normalizedTerm D a), ((normalizeMap f).f a x).val = f.app ⦋a⦌ x.val

private theorem identification_natural (U : ToricPresentation k R) (V : ToricPresentation l R)
    (n : normalizedCochains U.cech ⟶ normalizedCochains V.cech)
    (f : finiteCech U ⟶ finiteCech V)
    (hn : ∀ a (x : normalizedCoeff U.cech a), (n.f a x).val = f.app ⦋a⦌ x.val)
    (g : normalize (finiteCech U) ⟶ normalize (finiteCech V))
    (hg : ∀ a (x : normalizedTerm (finiteCech U) a), (g.f a x).val = f.app ⦋a⦌ x.val) :
    (H).map n ≫ (exists_finiteIdentification V).exists.choose.hom =
      (exists_finiteIdentification U).exists.choose.hom ≫ g := by
  ext a z : 3
  obtain ⟨x, rfl⟩ := (U.termwise_h_complete _ (Or.inl rfl) a).2 z
  apply Subtype.ext
  let e := (exists_finiteIdentification U).exists.choose
  let y := e.hom.f a (AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X a) x)
  change ((exists_finiteIdentification V).exists.choose.hom.f a
    (AdicCompletion.map (Ideal.span {h}) (n.f a).hom (AdicCompletion.of _ _ x))).val =
      (g.f a y).val
  rw [AdicCompletion.map_of]
  refine ((exists_finiteIdentification V).exists.choose_spec a (n.f a x)).trans ?_
  refine (hn a x).trans ?_
  exact (congrArg (fun w => f.app ⦋a⦌ w)
    ((exists_finiteIdentification U).exists.choose_spec a x).symm).trans
      (hg a y).symm

-- Changing labels over the identity fixes η if one leaves the starred block alone.
private theorem quasiIso_relabel (U : ToricPresentation l R) (v : Fin l → Fin l)
    (hv : ∀ i, Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (v i))))
    (g : normalize (finiteCech U) ⟶ normalize (finiteCech U))
    (hg : ∀ a (x : normalizedTerm (finiteCech U) a),
      (g.f a x).val = (substitution U U (RingHom.id _) v hv).app ⦋a⦌ x.val) :
    QuasiIso g := by
  obtain ⟨m, n, hm, hn, hval⟩ := exists_fixed_star_transport U v hv
  have heta := U.quasiIso_eta_completedBase
  have hiota := U.quasiIso_iota_completedBase
  have htotal : QuasiIso ((H).map m) := by
    rw [← quasiIso_iff_comp_left ((H).map U.eta), ← Functor.map_comp, hm]
    exact heta
  have hnorm : QuasiIso ((H).map n) := by
    rw [← quasiIso_iff_comp_right _ ((H).map U.iota), ← Functor.map_comp, ← hn,
      Functor.map_comp]
    exact quasiIso_comp _ _
  let e := (exists_finiteIdentification U).exists.choose
  rw [← quasiIso_iff_comp_left e.hom, ← identification_natural U U n _ hval g hg]
  exact quasiIso_comp _ _

private theorem quasiIso_two_composites {X Y : CochainComplex (ModuleCat.{0} Sh) ℕ}
    (f : X ⟶ Y) (g : Y ⟶ X) (hf : QuasiIso (f ≫ g)) (hg : QuasiIso (g ≫ f)) : QuasiIso f := by
  apply (quasiIso_iff _).mpr
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h₁ := (quasiIsoAt_iff_isIso_homologyMap (f ≫ g) i).mp (hf.quasiIsoAt i)
  have h₂ := (quasiIsoAt_iff_isIso_homologyMap (g ≫ f) i).mp (hg.quasiIsoAt i)
  rw [HomologicalComplex.homologyMap_comp] at h₁ h₂
  have := mono_of_mono (HomologicalComplex.homologyMap f i) (HomologicalComplex.homologyMap g i)
  have := epi_of_epi (HomologicalComplex.homologyMap g i) (HomologicalComplex.homologyMap f i)
  exact isIso_of_mono_of_epi _

private theorem composite_components {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (f : D ⟶ E) (g : E ⟶ D) (p : D ⟶ D) (he : f ≫ g = p)
    (m : normalize D ⟶ normalize E) (n : normalize E ⟶ normalize D)
    (hm : ∀ a (x : normalizedTerm D a), (m.f a x).val = f.app ⦋a⦌ x.val)
    (hn : ∀ a (x : normalizedTerm E a), (n.f a x).val = g.app ⦋a⦌ x.val)
    (a : ℕ) (x : normalizedTerm D a) : ((m ≫ n).f a x).val = p.app ⦋a⦌ x.val := by
  subst p
  exact (hn a (m.f a x)).trans (congrArg (fun z => g.app ⦋a⦌ z) (hm a x))

/-- Paper: Lemma I.1.6.4.2, p. 45. For presentations with the same set of
special-fibre labels, repetitions may be collapsed after normalization.
The reverse substitution need only recover the label of each variable. -/
theorem quasiIso_substitution_surjective {T : Type} [CommRing T] [Algebra S T]
    (U : ToricPresentation k R) (V : ToricPresentation l T) (φ : red(R) ≃+* red(T))
    (v : Fin k → Fin l) (hv : ∀ i, φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) (hs : Function.Surjective v)
    (m : normalize (finiteCech U) ⟶ normalize (finiteCech V))
    (hm : ∀ a (x : normalizedTerm (finiteCech U) a),
      (m.f a x).val = (substitution U V φ.toRingHom v hv).app ⦋a⦌ x.val) :
    QuasiIso m := by
  obtain ⟨w, hw⟩ := hs.hasRightInverse
  have hw' (j) : φ.symm (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (w j))) := by
    rw [RingEquiv.symm_apply_eq, hv, hw j]
  have hU (i) : Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (U.ε (MvPolynomial.X ((w ∘ v) i))) := by
    rw [Function.comp_apply, ← hw', ← hv, RingEquiv.symm_apply_apply]
  have hV (j) : Ideal.Quotient.mk (Ideal.span {algebraMap S T h}) (V.ε (MvPolynomial.X j)) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X ((v ∘ w) j))) := by rw [Function.comp_apply, hw j]
  obtain ⟨n, hn⟩ := (exists_normalizeMap (substitution V U φ.symm.toRingHom w hw')).exists
  refine quasiIso_two_composites m n ?_ ?_
  · exact quasiIso_relabel U _ hU _ (composite_components _ _ _
      (substitution_comp_of_labels U V U _ _ (RingHom.id _) v w (w ∘ v) hv hw' hU
        (fun _ => rfl)) m n hm hn)
  · exact quasiIso_relabel V _ hV _ (composite_components _ _ _
      (substitution_comp_of_labels V U V _ _ (RingHom.id _) w v (v ∘ w) hw' hv hV
        (fun _ => rfl)) n m hn hm)

private theorem lift_values_generate (U : ToricPresentation l R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    Algebra.adjoin ℤ (Set.range fun i => φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))) = ⊤ := by
  let π := φ.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap S R h}))
  have hc : π.comp (algebraMap S R) = (algebraMap ℤ A.obj).comp (Polynomial.evalRingHom 1) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
      have hq : Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (algebraMap S R Polynomial.X) = 1 := by
        apply sub_eq_zero.mp
        rw [← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_one (algebraMap S R), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      exact (congrArg φ hq).trans (map_one _)
  apply top_unique
  intro a _
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ.symm a)
  obtain ⟨p, rfl⟩ := U.onto r
  rw [← φ.apply_symm_apply a, ← hr]
  change π (U.ε p) ∈ _
  clear hr
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← RingHom.comp_apply, hc,
      RingHom.comp_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem exists_surjective_liftLabels (U : ToricPresentation l R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) :
    ∃ (W : generatingSets A.obj) (v : Fin l → Fin W.val.card), Function.Surjective v ∧ ∀ i,
      ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom) (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i))) := by
  classical
  let a : Fin l → A.obj := fun i => φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))
  let W := Finset.univ.image a
  have hw : W ∈ generatingSets A.obj := by
    change Algebra.adjoin ℤ (W : Set A.obj) = ⊤
    rw [show (W : Set A.obj) = Set.range a by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]]
    exact lift_values_generate U A φ
  have ha (i) : a i ∈ W := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨⟨W, hw⟩, fun i => W.equivFin ⟨a i, ha i⟩, ?_, fun i => ?_⟩
  · intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (W.equivFin.symm j).property
    refine ⟨i, W.equivFin.symm.injective ?_⟩
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hi
  · apply (fiberEquiv A).injective
    rw [stage_label]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, Equiv.symm_apply_apply, a]

/-- Paper: Lemma I.1.6.4.2, p. 45. To compare a lift with the common complex
it suffices to compare one normalized label substitution and the corresponding
structure map. Only the chosen stage is needed. -/
theorem quasiIso_lift_of_substitution (U : ToricPresentation l R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) (W : generatingSets A.obj) (v : Fin l → Fin W.val.card)
    (hv : ∀ i, ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i))))
    (hsub : QuasiIso (normalizeMap (substitution _ _ _ v hv)))
    (hst : QuasiIso (normalizeMap (colimit.ι (stages A) W))) :
    QuasiIso (normalizeMap (liftMap U A φ)) := by
  erw [liftMap, (exists_liftMap U A φ).exists.choose_spec W v hv, normalizeMap_comp]
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ hsub hst

/-- Paper: Lemma I.1.6.4.2, p. 45. Take precisely the special-fibre values of
the variables as the finite stage. The lift factors through this stage by
a substitution whose componentwise normalization is a quasi-isomorphism. -/
theorem exists_liftStage (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ (W : generatingSets A.obj) (v : Fin l → Fin W.val.card)
      (hv : ∀ i, ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
        (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i)))),
      Function.Surjective v ∧
      liftMap U A φ = substitution _ _ _ v hv ≫ colimit.ι (stages A) W ∧
      ∀ m : normalize (finiteCech U) ⟶ normalize (finiteCech (stage A W)),
        (∀ a (x : normalizedTerm (finiteCech U) a),
          (m.f a x).val = (substitution _ _ _ v hv).app ⦋a⦌ x.val) → QuasiIso m := by
  obtain ⟨W, v, hs, hv⟩ := exists_surjective_liftLabels U A φ
  exact ⟨W, v, hv, hs, (exists_liftMap U A φ).exists.choose_spec W v hv,
    quasiIso_substitution_surjective U (stage A W) (φ.trans (fiberEquiv A).symm) v hv hs⟩

/-- Paper: Lemma I.1.6.4.2, p. 45. With the component formula for the common presentation,
it suffices to know the structure map for the stage of actual variable values. -/
theorem quasiIso_lift_of_normalization (hN : NormalizationFormula)
    (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ W : generatingSets A.obj, QuasiIso (normalizeMap (colimit.ι (stages A) W)) →
      QuasiIso (normalizeMap (liftMap U A φ)) := by
  obtain ⟨W, v, hv, -, -, hsub⟩ := exists_liftStage U A φ
  exact ⟨W, quasiIso_lift_of_substitution U A φ W v hv (hsub _ (hN _))⟩

end LiftComparison

/-- Paper: Theorem I.3.2.4.1, p. 88. The last cochain arrow, from the §I.1.7.1
presentation cochains to the common complex. -/
def lastArrow (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (H).obj (normalizedCochains U.cech) ⟶ cochains.obj A :=
  (exists_finiteIdentification U).exists.choose.hom ≫ normalizeMap (liftMap U A φ)

/-- Paper: Lemma I.1.6.4.2, p. 45. With its completed-base scalar action, the
last arrow of the zigzag of Theorem I.3.2.4.1 is a quasi-isomorphism for each lift presentation. -/
theorem quasiIso_lastArrow (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    QuasiIso (lastArrow U A φ) := by
  have h₂ := quasiIso_lift U A φ
  rw [lastArrow]
  have h₁ : QuasiIso (exists_finiteIdentification U).exists.choose.hom := quasiIso_of_isIso _
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- Paper: Theorem I.3.2.4.1, p. 88. Every étale frame on a smooth lift extends
to a finite presentation with the frame as its first coordinates. -/
theorem exists_framedPresentation (hr : Algebra.Smooth S R) (E : EtaleFrame d R) :
    ∃ (k : ℕ) (F : FramedPresentation d k R), F.toEtaleFrame = E := by
  obtain ⟨k, f₀, hf₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType S R)
  let ε : MvPolynomial (Fin (d+k)) S →ₐ[S] R :=
    MvPolynomial.aeval (Fin.append (fun i => E.g (MvPolynomial.X i)) (fun j => f₀ (MvPolynomial.X j)))
  have hε : ε.comp (MvPolynomial.rename (Fin.natAdd d)) = f₀ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [ε, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      Fin.append_right]
  have onto : Function.Surjective ε := fun r => by
    obtain ⟨p, rfl⟩ := hf₀ r
    exact ⟨MvPolynomial.rename (Fin.natAdd d) p, (AlgHom.congr_fun hε p)⟩
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval hr ε onto
  refine ⟨k, ⟨E, U, fun i => ?_⟩, rfl⟩
  rw [hU]
  simp only [ε, MvPolynomial.aeval_X, Fin.append_left]

/-- Paper: Theorem I.3.2.4.1, p. 88. The four specified arrows in the zigzag
are integral quasi-isomorphisms over the completed base. -/
theorem affine_zigzag (F : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    QuasiIso ((H).map F.comparison) ∧ QuasiIso ((H).map F.presentation.eta) ∧
    QuasiIso ((H).map F.presentation.iota) ∧ QuasiIso (lastArrow F.presentation A φ) :=
  ⟨F.quasiIso_comparison_completedBase, F.presentation.quasiIso_eta_completedBase,
    F.presentation.quasiIso_iota_completedBase, quasiIso_lastArrow _ _ _⟩

local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

/-- Paper: Theorem I.3.2.4.1, p. 88. The framed equivalence in the derived category
is characterized by composing the zigzag of Theorem I.3.2.4.1, inverting only the incoming arrow to the total. -/
theorem exists_framedEquiv (F : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃! e : (Qh).obj ((H).obj F.L) ≅ (Qh).obj (cochains.obj A),
      ∃ m : (Qh).obj ((H).obj F.presentation.affineTotal) ⟶ (Qh).obj (cochains.obj A),
        (Qh).map ((H).map F.presentation.iota) ≫ m = (Qh).map (lastArrow F.presentation A φ) ∧
        e.hom = (Qh).map ((H).map F.comparison) ≫ (Qh).map ((H).map F.presentation.eta) ≫ m := by
  have key : ∀ {X Y : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : X ⟶ Y),
      QuasiIso f → IsIso ((Qh).map f) := fun f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff f _).mpr hf)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := affine_zigzag F A φ
  have := key _ h₁
  have := key _ h₂
  have := key _ h₃
  have := key _ h₄
  let m := inv ((Qh).map ((H).map F.presentation.iota)) ≫
    (Qh).map (lastArrow F.presentation A φ)
  refine ⟨asIso ((Qh).map ((H).map F.comparison) ≫ (Qh).map ((H).map F.presentation.eta) ≫ m),
    ⟨m, IsIso.hom_inv_id_assoc _ _, rfl⟩, ?_⟩
  rintro e ⟨m', hm', he⟩
  ext1
  rw [he, asIso_hom, (IsIso.eq_inv_comp _).mpr hm']

/-- Paper: Theorem I.3.2.4.1, p. 88. The specified equivalence through the chosen
presentation from the framed complex to the common object. -/
def framedEquiv (F : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :=
  (exists_framedEquiv F A φ).exists.choose

/-- Paper: Theorem I.3.2.4.1, p. 88. On coefficients the final arrow in
the comparison is precisely the substitution specified by the lift. -/
theorem lastArrow_apply_val (U : ToricPresentation l R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    (n : ℕ) (x : normalizedCoeff U.cech n) :
    (((lastArrow U A φ).f n)
      (AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n) x)).val =
      (liftMap U A φ).app ⦋n⦌ x.val := by
  let e := (exists_finiteIdentification U).exists.choose
  let y := AdicCompletion.of (Ideal.span {h}) ((normalizedCochains U.cech).X n) x
  exact (normalizeMap_apply_val (liftMap U A φ) n (e.hom.f n y)).trans
    (congrArg ((liftMap U A φ).app ⦋n⦌) ((exists_finiteIdentification U).exists.choose_spec n x))

/-- Paper: Theorem I.3.2.4.1, p. 88. The chosen framed equivalence is the
composite of the four arrows in the zigzag of Theorem I.3.2.4.1, with the incoming arrow inverted. -/
theorem framedEquiv_spec (F : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ m : (Qh).obj ((H).obj F.presentation.affineTotal) ⟶ (Qh).obj (cochains.obj A),
      (Qh).map ((H).map F.presentation.iota) ≫ m = (Qh).map (lastArrow F.presentation A φ) ∧
      (framedEquiv F A φ).hom = (Qh).map ((H).map F.comparison) ≫
        (Qh).map ((H).map F.presentation.eta) ≫ m :=
  (exists_framedEquiv F A φ).exists.choose_spec

section Enlargement

variable {k' : ℕ}

private def secondList (d k l : ℕ) : Fin (d+l) ↪o Fin (d+(k+l)) :=
  OrderEmbedding.ofStrictMono
    (fun i => (⟨if i.val < d then i.val else i.val + k, by split <;> omega⟩ : Fin (d+(k+l))))
    (fun i j hij => by
      change i.val < j.val at hij
      apply Fin.lt_def.mpr
      dsimp only
      split <;> split <;> omega)

private theorem secondList_coord (d k l : ℕ) (i : Fin d) :
    secondList d k l (Fin.castAdd l i) = Fin.castAdd (k+l) i := by
  apply Fin.ext
  change (if i.val < d then i.val else i.val + k) = i.val
  rw [ite_eq_left i.isLt]

private theorem secondList_aux (d k l : ℕ) (j : Fin l) :
    secondList d k l (Fin.natAdd d j) = Fin.natAdd d (Fin.natAdd k j) := by
  apply Fin.ext
  change (if d + j.val < d then d + j.val else d + j.val + k) = d + (k + j.val)
  split <;> omega

-- Keep two disjoint copies of the auxiliary variables, even for equal values.
private theorem common_enlargement (F : FramedPresentation d k R)
    (G : FramedPresentation d k' R) (hg : F.toEtaleFrame = G.toEtaleFrame) :
    ∃ (J : FramedPresentation d (k+k') R)
      (s : Fin (d+k) ↪o Fin (d+(k+k'))) (t : Fin (d+k') ↪o Fin (d+(k+k'))),
      F.toEtaleFrame = J.toEtaleFrame ∧
      (∀ i, J.presentation.ε (MvPolynomial.X (s i)) = F.presentation.ε (MvPolynomial.X i)) ∧
      (∀ i, s (Fin.castAdd k i) = Fin.castAdd (k+k') i) ∧
      (∀ i, J.presentation.ε (MvPolynomial.X (t i)) = G.presentation.ε (MvPolynomial.X i)) ∧
      (∀ i, t (Fin.castAdd k' i) = Fin.castAdd (k+k') i) := by
  let s := Fin.castLEOrderEmb (show d+k ≤ d+(k+k') by omega)
  let t := secondList d k k'
  let ε : MvPolynomial (Fin (d+(k+k'))) S →ₐ[S] R :=
    MvPolynomial.aeval (Fin.append (fun i => F.g (MvPolynomial.X i))
      (Fin.append (fun j : Fin k => F.presentation.ε (MvPolynomial.X (Fin.natAdd d j)))
        (fun j : Fin k' => G.presentation.ε (MvPolynomial.X (Fin.natAdd d j)))))
  have hc (i : Fin d) : ε (MvPolynomial.X (Fin.castAdd (k+k') i)) = F.g (MvPolynomial.X i) := by
    simp only [ε, MvPolynomial.aeval_X, Fin.append_left]
  have hs (i) : ε (MvPolynomial.X (s i)) = F.presentation.ε (MvPolynomial.X i) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact (hc i).trans (F.coord i).symm
    · have he : s (Fin.natAdd d j) = Fin.natAdd d (Fin.castAdd k' j) := Fin.ext rfl
      simp only [he, ε, MvPolynomial.aeval_X, Fin.append_right, Fin.append_left]
  have ht (i) : ε (MvPolynomial.X (t i)) = G.presentation.ε (MvPolynomial.X i) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [show t (Fin.castAdd k' i) = _ from secondList_coord d k k' i, hc, G.coord]
      exact congrArg (fun E : EtaleFrame d R => E.g (MvPolynomial.X i)) hg
    · simp only [t, secondList_aux, ε, MvPolynomial.aeval_X, Fin.append_right]
  have he : ε.comp (MvPolynomial.rename s) = F.presentation.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, hs]
  have onto : Function.Surjective ε := by
    intro x
    obtain ⟨p, rfl⟩ := F.presentation.onto x
    exact ⟨MvPolynomial.rename s p, AlgHom.congr_fun he p⟩
  obtain ⟨J, hJ⟩ := ToricPresentation.exists_of_eval F.presentation.smooth ε onto
  refine ⟨⟨F.toEtaleFrame, J, ?_⟩, s, t, rfl, ?_, fun _ => rfl, ?_, secondList_coord d k k'⟩
  · rw [hJ]; exact hc
  · change ∀ i, J.ε _ = _
    rw [hJ]; exact hs
  · change ∀ i, J.ε _ = _
    rw [hJ]; exact ht

private theorem liftMap_natural (U : ToricPresentation k R) (V : ToricPresentation l R)
    (s : Fin k → Fin l) (hs : ∀ i, V.ε (MvPolynomial.X (s i)) = U.ε (MvPolynomial.X i))
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    substitution U V (RingHom.id _) s (fun i => congrArg (Ideal.Quotient.mk _) (hs i).symm) ≫
      liftMap V A φ = liftMap U A φ := by
  obtain ⟨W, v, hv⟩ := exists_liftLabels V A φ
  have hu (i) : ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X ((v ∘ s) i))) := by
    rw [← hs, hv, Function.comp_apply]
  erw [liftMap, liftMap, (exists_liftMap V A φ).exists.choose_spec W v hv,
    (exists_liftMap U A φ).exists.choose_spec W _ hu, ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (stages A) W)
    (substitution_comp_of_labels U V (stage A W) (RingHom.id _) _ _ s v _
      (fun i => congrArg (Ideal.Quotient.mk _) (hs i).symm) hv hu (fun _ => rfl))

private theorem lastArrow_natural (hN : NormalizationFormula)
    (U : ToricPresentation k R) (V : ToricPresentation l R)
    (s : Fin k → Fin l) (hs : ∀ i, V.ε (MvPolynomial.X (s i)) = U.ε (MvPolynomial.X i))
    (n : normalizedCochains U.cech ⟶ normalizedCochains V.cech)
    (hn : ∀ a (x : normalizedCoeff U.cech a),
      (n.f a x).val = (substitution U V (RingHom.id _) s
        (fun i => congrArg (Ideal.Quotient.mk _) (hs i).symm)).app ⦋a⦌ x.val)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (H).map n ≫ lastArrow V A φ = lastArrow U A φ := by
  erw [lastArrow, lastArrow, ← Category.assoc, identification_natural U V n _ hn _ (hN _),
    Category.assoc, ← normalizeMap_comp, liftMap_natural U V s hs]

-- Only the incoming Čech arrow needs cancellation. Keep the argument
-- independent of the implementation of the derived category.
private theorem zigzag_agree {B C D : Type*} [Category B] [Category C] [Category D]
    (P : B ⥤ C) (Q : C ⥤ D)
    {L L' K K' M M' N N' : B} {A : C} (h : L = L')
    (c : L ⟶ K) (c' : L' ⟶ K') (a : K ⟶ M) (a' : K' ⟶ M')
    (i : N ⟶ M) (i' : N' ⟶ M') (b : P.obj N ⟶ A) (b' : P.obj N' ⟶ A)
    (j : K ⟶ K') (m : M ⟶ M') (n : N ⟶ N')
    (hj : c ≫ j = eqToHom h ≫ c') (hm : a ≫ m = j ≫ a') (hn : i ≫ m = n ≫ i')
    (hb : P.map n ≫ b' = b) (hi : IsIso (Q.map (P.map i)))
    (u : Q.obj (P.obj M) ⟶ Q.obj A) (v : Q.obj (P.obj M') ⟶ Q.obj A)
    (hu : Q.map (P.map i) ≫ u = Q.map b) (hv : Q.map (P.map i') ≫ v = Q.map b') :
    Q.map (P.map c) ≫ Q.map (P.map a) ≫ u =
      eqToHom (congrArg (fun X => Q.obj (P.obj X)) h) ≫ Q.map (P.map c') ≫ Q.map (P.map a') ≫ v := by
  cases h
  have huv : u = Q.map (P.map m) ≫ v := by
    apply (cancel_epi (Q.map (P.map i))).mp
    rw [hu, ← Category.assoc, ← Q.map_comp, ← P.map_comp, hn, P.map_comp, Q.map_comp,
      Category.assoc, hv, ← Q.map_comp, hb]
  rw [eqToHom_refl, Category.id_comp] at hj ⊢
  rw [huv, ← Category.assoc (Q.map (P.map a)), ← Q.map_comp, ← P.map_comp, hm,
    P.map_comp, Q.map_comp, Category.assoc, ← Category.assoc (Q.map (P.map c)),
    ← Q.map_comp, ← P.map_comp, hj]

private theorem isIso_derived_iota (U : ToricPresentation l R) :
    IsIso ((Qh).map ((H).map U.iota)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr U.quasiIso_iota_completedBase)

private theorem framedEquiv_enlarge (hN : NormalizationFormula) (F : FramedPresentation d k R)
    (G : FramedPresentation d l R) (hg : F.toEtaleFrame = G.toEtaleFrame)
    (s : Fin (d+k) ↪o Fin (d+l))
    (hs : ∀ i, G.presentation.ε (MvPolynomial.X (s i)) = F.presentation.ε (MvPolynomial.X i))
    (hc : ∀ i, s (Fin.castAdd k i) = Fin.castAdd l i)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (framedEquiv F A φ).hom =
      eqToHom (congrArg (fun E : EtaleFrame d R => (Qh).obj ((H).obj E.L)) hg) ≫
        (framedEquiv G A φ).hom := by
  obtain ⟨j, m, n, hj, hm, hn, hn'⟩ := exists_framed_transport F G hg s hs hc
  have hlast := lastArrow_natural hN _ _ s hs n hn' A φ
  obtain ⟨u, hu, he⟩ := (exists_framedEquiv F A φ).exists.choose_spec
  obtain ⟨v, hv, he'⟩ := (exists_framedEquiv G A φ).exists.choose_spec
  rw [framedEquiv, framedEquiv, he, he']
  exact zigzag_agree (H) (Qh) (congrArg EtaleFrame.L hg) F.comparison G.comparison
    F.presentation.eta G.presentation.eta F.presentation.iota G.presentation.iota
    (lastArrow F.presentation A φ) (lastArrow G.presentation A φ) j m n hj hm hn hlast
    (isIso_derived_iota F.presentation) u v hu hv

end Enlargement

/-- Paper: Theorem I.3.2.4.1, p. 88. With the component formula for the common presentation,
the actual comparison squares give the same derived arrow for both lists. -/
theorem framedEquiv_independent_of_normalization (hN : NormalizationFormula) {k' : ℕ}
    (F : FramedPresentation d k R)
    (G : FramedPresentation d k' R) (hg : F.toEtaleFrame = G.toEtaleFrame)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (framedEquiv F A φ).hom =
      eqToHom (congrArg (fun E : EtaleFrame d R => (Qh).obj ((H).obj E.L)) hg) ≫
        (framedEquiv G A φ).hom := by
  obtain ⟨J, s, t, hF, hs, hcs, ht, hct⟩ := common_enlargement F G hg
  rw [framedEquiv_enlarge hN F J hF s hs hcs, framedEquiv_enlarge hN G J (hg.symm.trans hF) t ht hct,
    eqToHom_trans_assoc]

/-- Paper: Theorem I.3.2.4.1, p. 88. Two auxiliary presentations extending the same
étale coordinates give the same derived arrow to the common complex. -/
theorem framedEquiv_independent {k' : ℕ} (F : FramedPresentation d k R)
    (G : FramedPresentation d k' R) (hg : F.toEtaleFrame = G.toEtaleFrame)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (framedEquiv F A φ).hom =
      eqToHom (congrArg (fun E : EtaleFrame d R => (Qh).obj ((H).obj E.L)) hg) ≫
        (framedEquiv G A φ).hom := by
  exact framedEquiv_independent_of_normalization
    (fun {_ _} f => normalizeMap_apply_val f) F G hg A φ

/-- Paper: Theorem I.3.2.4.1, p. 88. Through the common functor the comparison
along two successive morphisms of smooth lifts equals the comparison along
their composite. Identity morphisms give the change-of-framing cocycle. -/
theorem framed_pullback_comp {R₁ R₂ R₃ : smoothLifts.FullSubcategory} {d₁ k₁ d₂ k₂ d₃ k₃ : ℕ}
    (F : FramedPresentation d₁ k₁ R₁.obj) (G : FramedPresentation d₂ k₂ R₂.obj)
    (J : FramedPresentation d₃ k₃ R₃.obj) (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
    let e := framedEquiv F (specialFiber.obj R₁) (RingEquiv.refl _)
    let e' := framedEquiv G (specialFiber.obj R₂) (RingEquiv.refl _)
    let e'' := framedEquiv J (specialFiber.obj R₃) (RingEquiv.refl _)
    let K := specialFiber ⋙ cochains ⋙ Qh
    (e.hom ≫ K.map f ≫ e'.inv) ≫ (e'.hom ≫ K.map g ≫ e''.inv) =
      e.hom ≫ K.map (f ≫ g) ≫ e''.inv := by
  intro e e' e'' K
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

/-- Paper: Theorem I.3.2.4.1, p. 88. The translation presentation gives
an instance of all four comparisons whose framed degree-zero coordinate
has nonzero Jackson derivative. -/
theorem framed_line_witness :
    let F := Translation.frame
    ∃ (A : SmoothZ) (φ : red(MvPolynomial (Fin 1) S) ≃+* A.obj),
      F.partialOp 0 (F.t 0) ≠ 0 ∧ QuasiIso (lastArrow F.presentation A φ) ∧
      ¬ Limits.IsZero ((Qh).obj (cochains.obj A)) := by
  intro F
  obtain ⟨-, -, -, hs, hp, -⟩ := Translation.frame_witness
  have hnt := Nontrivial.mk ⟨_, _, hs⟩
  let A : SmoothZ := ⟨CommRingCat.of (red(MvPolynomial (Fin 1) S)),
    smooth_specialFiber (CommAlgCat.of S (MvPolynomial (Fin 1) S)) inferInstance⟩
  refine ⟨A, RingEquiv.refl _, by rw [hp]; exact one_ne_zero, quasiIso_lastArrow _ _ _, ?_⟩
  intro hz
  have hz' := hz.of_iso (framedEquiv F A (RingEquiv.refl _))
  let X := (H).obj F.L
  let c : F.L.X 0 := fun _ => 1
  have hd1 : F.partialOp 0 1 = 0 :=
    F.ht_regular 0 (by beta_reduce; rw [F.partial_difference, map_one, sub_self, mul_zero])
  have hc : F.L.d 0 1 c = 0 := by
    change jacksonDifferential F.partialOp 0 c = 0
    funext I
    rw [jacksonDifferential, LinearMap.pi_apply, Fin.sum_univ_one, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Subsingleton.elim (I 0) 0]
    simp only [hd1, smul_zero]
    rfl
  have hex : X.ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have h₁ := Functor.map_isZero (DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0) hz'
    have h₂ := h₁.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app
      (X.extend ComplexShape.embeddingUpNat)).symm
    exact h₂.of_iso (X.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl).symm
  let y : X.X 0 := AdicCompletion.of (Ideal.span {h}) (F.L.X 0) c
  have hy : X.d 0 1 y = 0 := by
    change AdicCompletion.map _ (F.L.d 0 1).hom (AdicCompletion.of _ _ c) = 0
    rw [AdicCompletion.map_of, hc, map_zero]
  have hy0 : y = 0 := by
    rw [HomologicalComplex.exactAt_iff' X 0 0 1 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    obtain ⟨x, hxy⟩ := hex y hy
    have h0 : (X.sc' 0 0 1).f = 0 := X.shape 0 0 (by simp)
    rw [← hxy, h0]
    rfl
  have hc0 : c = 0 := (F.etale_terms_complete 0).1 (hy0.trans (map_zero _).symm)
  exact one_ne_zero (congrFun hc0 (OrderEmbedding.ofIsEmpty))

end Masullo.ADII.Affine
