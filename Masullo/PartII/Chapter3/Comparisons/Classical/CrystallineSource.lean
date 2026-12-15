module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineSource.Tower
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import Masullo.PartII.Chapter3.Comparisons.Classical.AdamsDeRham
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Linear
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
ADIV v1, Theorem 5.3.1, pp. 30–31, equation (5.3.1).
Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.3).

Change of coefficients on the global source. The crystalline specialization
uses the ordinary quotient B → B/IB. The two-term resolution proves that
the specialization of a derived p-complete complex is already complete.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Quotient

open scoped Pointwise
variable {T : Type u} [CommRing T] (I : Ideal T)
local notation "q" => Ideal.Quotient.mk I
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars q) (ComplexShape.up ℤ)
local notation "U" => ModuleCat.restrictScalars q
local notation "R" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "unitQ" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj q)

private theorem quotient_exact (d : T) (hd : I = Ideal.span {d}) (M : ModuleCat.{u} T) :
    Function.Exact (fun x : M => d • x) ((unitQ).app M) ∧
      Function.Surjective ((unitQ).app M) := by
  let e : ((ModuleCat.extendScalars q ⋙ U).obj M) ≃ₗ[T] (M ⧸ (I • (⊤ : Submodule T M))) :=
    TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((unitQ).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hd,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def quotientMapComplex (P : CochainComplex (ModuleCat.{u} T) ℤ) :
    P ⟶ (R).obj ((E).obj P) where
  f i := (unitQ).app (P.X i)
  comm' i j _ := ((unitQ).naturality (P.d i j)).symm

private theorem quotientMapComplex_bot (hI : I = ⊥) (P : CochainComplex (ModuleCat.{u} T) ℤ) :
    IsIso (quotientMapComplex I P) := by
  have h (i : ℤ) : IsIso ((quotientMapComplex I P).f i) := by
    have h0 : I = Ideal.span {(0 : T)} := by rw [hI, Ideal.span_singleton_eq_bot.mpr rfl]
    obtain ⟨he, hs⟩ := quotient_exact I 0 h0 (P.X i)
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, hs⟩
    apply (injective_iff_map_eq_zero ((unitQ).app (P.X i)).hom).mpr
    intro x hx
    obtain ⟨y, hy⟩ := (he x).mp hx
    exact hy.symm.trans (zero_smul T y)
  exact HomologicalComplex.Hom.isIso_of_components _

-- Tensor the length-one free resolution of the quotient with the flat terms of P.
private theorem quotientMapComplex_shortExact (d : T) (hd : IsRegular d)
    (he : I = Ideal.span {d}) (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (hP : ∀ i, Module.Flat T (P.X i)) :
    ∃ w : (d • 𝟙 P) ≫ quotientMapComplex I P = 0, (ShortComplex.mk _ _ w).ShortExact := by
  have w : (d • 𝟙 P) ≫ quotientMapComplex I P = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((quotient_exact I d he (P.X i)).1 _).mpr ⟨x, rfl⟩)
  refine ⟨w, HomologicalComplex.shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  have := hP i
  obtain ⟨hex, hsurj⟩ := quotient_exact I d he (P.X i)
  exact ModuleCat.shortComplex_shortExact _ hex
    (Module.Flat.isSMulRegular_of_isRegular (M := P.X i) hd) hsurj

private theorem complete_quotient_complex
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d})
    (P : CochainComplex (ModuleCat.{u} T) ℤ) (hP : ∀ i, Module.Flat T (P.X i))
    {J : Ideal T} (hc : IsDerivedComplete J (Q.obj P)) :
    IsDerivedComplete J (Q.obj ((R).obj ((E).obj P))) := by
  rcases hI with h | ⟨d, hd, he⟩
  · have := quotientMapComplex_bot I h P
    exact DerivedCompleteRecurrence.isDerivedComplete_of_iso (Q.mapIso (asIso (quotientMapComplex I P))) hc
  obtain ⟨_, hs⟩ := quotientMapComplex_shortExact I d hd he P hP
  have hΔ := DerivedCategory.triangleOfSES_distinguished hs
  intro r hr
  have h := isDerivedComplete_shift J hc 1 r hr
  exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hΔ)) h h

-- On a K-flat model the identification with derived scalar extension
-- carries the degreewise quotient map to the derived adjunction unit.
private theorem quotientMapComplex_derived (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (hp : CochainComplex.KFlat.{u,u} P) :
    ∃ i : Q.obj ((R).obj ((E).obj P)) ≅
        (U).mapDerivedCategory.obj ((scalarExtension q).obj (Q.obj P)),
      Q.map (quotientMapComplex I P) ≫ i.hom =
        (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit.app (Q.obj P) := by
  let D := totalDerivedExtensionScalars.{u,u,0} q
  have := D.comparison_isIso_of_kFlat P hp
  let c := (U).mapDerivedCategory.mapIso (asIso (D.comparison.app P))
  let j := (U).mapDerivedCategoryFactors.symm.app ((E).obj P)
  have h := @derivedExtensionScalarsAdjunction_unit_app.{u,u,0} _ _ _ _ q _ _
    D.functor D.comparison D.isLeftDerived P
  refine ⟨j ≪≫ c.symm, ?_⟩
  apply (cancel_mono c.hom).mp
  erw [Category.assoc, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.symm

/-- Derived scalar extension by a regular principal quotient or the quotient
by zero preserves derived completeness for the image of any ideal. -/
public theorem isDerivedComplete_scalarExtension_quotient
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d})
    {J : Ideal T} {X : DerivedCategory (ModuleCat.{u} T)} (hX : IsDerivedComplete J X) :
    IsDerivedComplete (J.map q) ((scalarExtension q).obj X) := by
  apply (isDerivedComplete_restrictScalars_iff T _ q J _).mp
  obtain ⟨P, f, hP, hflat, hf, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u,u} (Q.objPreimage X)
  let e := asIso (Q.map f) ≪≫ Q.objObjPreimageIso X
  have hc := DerivedCompleteRecurrence.isDerivedComplete_of_iso e.symm hX
  obtain ⟨i, _⟩ := quotientMapComplex_derived I P hP
  exact DerivedCompleteRecurrence.isDerivedComplete_of_iso
    (i ≪≫ (U).mapDerivedCategory.mapIso ((scalarExtension q).mapIso e))
    (complete_quotient_complex I hI P hflat hc)

open CategoryTheory.Limits

-- Comparing the two cokernels fixes the isomorphism on the projection.
private theorem powerReduction_derived (d : T) (hd : IsRegular d) (n : ℕ)
    (he : I = Ideal.span {d ^ (n+1)}) (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (hp : CochainComplex.KFlat.{u,u} P) (hP : ∀ i, Module.Flat T (P.X i)) :
    ∃ i : Q.obj ((powerReductionTower d P).obj ⟨n⟩) ≅
        (U).mapDerivedCategory.obj ((scalarExtension q).obj (Q.obj P)),
      Q.map ((powerReductionProjection d P).app ⟨n⟩) ≫ i.hom =
        (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit.app (Q.obj P) := by
  obtain ⟨_, h₁⟩ := powerReduction_shortExact d P hd hP n
  obtain ⟨_, h₂⟩ := quotientMapComplex_shortExact I _ (hd.pow _) he P hP
  let c := h₁.gIsCokernel.coconePointUniqueUpToIso h₂.gIsCokernel
  have h : (powerReductionProjection d P).app ⟨n⟩ ≫ c.hom = quotientMapComplex I P :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁.gIsCokernel h₂.gIsCokernel WalkingParallelPair.one
  obtain ⟨i, hi⟩ := quotientMapComplex_derived I P hp
  refine ⟨Q.mapIso c ≪≫ i, ?_⟩
  erw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp, h]
  exact hi

end Quotient

variable (p : Nat.Primes)
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "pComp" T:arg => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)
local notation:max "η" T:arg => completionUnit (pIdeal T) (Submodule.fg_span_singleton _)

section Completion

variable {T V : Type u} [CommRing T] [CommRing V]

private theorem pComplete_reflection (T : Type u) [CommRing T] :
    (∀ X, IsDerivedComplete (pIdeal T) ((pComp T).obj X)) ∧
    ∀ X Y, IsDerivedComplete (pIdeal T) Y → Function.Bijective
      (fun g : (pComp T).obj X ⟶ Y => (η T).app X ≫ g) := by
  let h : (pIdeal T).FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection T
    (completionGenerators (pIdeal T) h).val
  rw [(completionGenerators (pIdeal T) h).property] at H
  exact H

private theorem pComplete_unit {X : DerivedCategory (ModuleCat.{u} T)}
    (hc : IsDerivedComplete (pIdeal T) X) : IsIso ((η T).app X) := by
  have H := pComplete_reflection p T
  obtain ⟨g, hg : (η T).app X ≫ _ = 𝟙 X⟩ := (H.2 X X hc).surjective (𝟙 X)
  refine ⟨g, hg, (H.2 X _ (H.1 X)).injective ?_⟩
  change (η T).app X ≫ g ≫ (η T).app X = (η T).app X ≫ 𝟙 _
  rw [← Category.assoc, hg, Category.comp_id]
  exact Category.id_comp _

private def completedUnitIso (f : T →+* V) :
    scalarExtension f ⋙ pComp V ≅ (pComp T ⋙ scalarExtension f) ⋙ pComp V := by
  let m := Functor.whiskerRight (Functor.whiskerRight (η T) (scalarExtension f)) (pComp V)
  have h (X) : IsIso (m.app X) := isIso_pCompletion_scalarExtension_unit p f X
  have := NatIso.isIso_of_isIso_app m
  exact asIso m

variable (I : Ideal T)
local notation "q" => Ideal.Quotient.mk I
local notation "L" => scalarExtension q

private theorem complete_after_quotient
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d})
    {X : DerivedCategory (ModuleCat.{u} T)} (hX : IsDerivedComplete (pIdeal T) X) :
    IsDerivedComplete (pIdeal (T ⧸ I)) ((L).obj X) := by
  have h := isDerivedComplete_scalarExtension_quotient I hI hX
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

/-- Derived p-completion commutes with a regular principal quotient and with
the quotient by zero. The forward map is the target unit followed by the
inverse of the completed extension of the source unit. -/
public def pCompletionQuotientIso
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d}) :
    pComp T ⋙ L ≅ L ⋙ pComp (T ⧸ I) := by
  let m := Functor.whiskerLeft (pComp T ⋙ L) (η (T ⧸ I))
  have h (X) : IsIso (m.app X) :=
    pComplete_unit p (complete_after_quotient p I hI ((pComplete_reflection p T).1 X))
  have := NatIso.isIso_of_isIso_app m
  exact asIso m ≪≫ (completedUnitIso p q).symm

/-- The quotient comparison identifies the two maps out of the uncompleted
scalar extension. In particular it is independent of the regular generator. -/
public theorem pCompletionQuotientIso_unit
    (hI : I = ⊥ ∨ ∃ d : T, IsRegular d ∧ I = Ideal.span {d})
    (X : DerivedCategory (ModuleCat.{u} T)) :
    (L).map ((η T).app X) ≫ (pCompletionQuotientIso p I hI).hom.app X =
      (η (T ⧸ I)).app ((L).obj X) := by
  let e := completedUnitIso p q
  apply (cancel_mono (e.hom.app X)).mp
  rw [Category.assoc]
  change (L).map ((η T).app X) ≫ ((η (T ⧸ I)).app _ ≫ e.inv.app X) ≫ e.hom.app X = _
  rw [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  exact (η (T ⧸ I)).naturality ((L).map ((η T).app X))

end Completion

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk IB
local notation "aS" => RingHom.comp π aB

section Source

private theorem completed_I (N : Normalization G) :
    IB = ⊥ ∨ ∃ d : B, IsRegular d ∧ IB = Ideal.span {d} := by
  rcases N.principal with h | ⟨d, hd, he⟩
  · exact Or.inl (by rw [h, Ideal.map_bot])
  · let : IsNoetherianRing A := N.noetherian
    let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
    refine Or.inr ⟨aB d, isLeftRegular_iff_isRegular.mp (hd.isSMulRegular.of_flat («S» := B)), ?_⟩
    rw [he, Ideal.map_span, Set.image_singleton]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Specializing any derived p-complete
B-complex along B → S gives a derived p-complete S-complex. -/
public theorem crystallineSource_complete (N : Normalization G)
    {Y : DerivedCategory (ModuleCat.{u} B)} (hY : IsDerivedComplete (pIdeal B) Y) :
    IsDerivedComplete (pIdeal S) ((scalarExtension π).obj Y) :=
  complete_after_quotient p IB (completed_I p N) hY

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. On all of D(A), extending to B,
completing at p and specializing to S agrees naturally with extending
directly to S along the ordinary quotient and completing there. -/
public def crystallineSourceIso (N : Normalization G) :
    scalarExtension aB ⋙ pComp B ⋙ scalarExtension π ≅ scalarExtension aS ⋙ pComp S :=
  Functor.isoWhiskerLeft (scalarExtension aB) (pCompletionQuotientIso p IB (completed_I p N)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (totalDerivedExtensionScalarsComp.{u,0} aB π) (pComp S)

/-- The source comparison over S carries the extension of the B-completion
unit to the S-completion unit via transitivity of derived scalar extension. -/
public theorem crystallineSourceIso_unit (N : Normalization G)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (scalarExtension π).map ((η B).app ((scalarExtension aB).obj X)) ≫
      (crystallineSourceIso p N).hom.app X =
        (totalDerivedExtensionScalarsComp.{u,0} aB π).hom.app X ≫
          (η S).app ((scalarExtension aS).obj X) := by
  let e := totalDerivedExtensionScalarsComp.{u,0} aB π
  let Y := (scalarExtension aB).obj X
  let i := pCompletionQuotientIso p IB (completed_I p N)
  change (scalarExtension π).map ((η B).app Y) ≫
    i.hom.app Y ≫ 𝟙 _ ≫ (pComp S).map (e.hom.app X) = _
  rw [Category.id_comp, ← Category.assoc, pCompletionQuotientIso_unit]
  exact ((η S).naturality (e.hom.app X)).symm

/-- The specialized B-completion unit exhibits the global source as the
p-completion in D(S). This characterizes the comparison by its unit formula
and gives existence and uniqueness of extensions to any complete target. -/
public theorem crystallineSource_universal (N : Normalization G)
    (X : DerivedCategory (ModuleCat.{u} A)) {Y : DerivedCategory (ModuleCat.{u} S)}
    (hY : IsDerivedComplete (pIdeal S) Y) :
    let U := (scalarExtension aB).obj X
    Function.Bijective (fun g : (scalarExtension π).obj ((pComp B).obj U) ⟶ Y =>
      (scalarExtension π).map ((η B).app U) ≫ g) := by
  intro U
  let i := (crystallineSourceIso p N).app X
  let c := (totalDerivedExtensionScalarsComp.{u,0} aB π).app X
  let j := (scalarExtension π).map ((η B).app U)
  have he : j ≫ i.hom = c.hom ≫ (η S).app ((scalarExtension aS).obj X) :=
    crystallineSourceIso_unit p N X
  apply (Function.Bijective.of_comp_iff _ (Iso.homFromEquiv (Z := Y) i.symm).bijective).mp
  change Function.Bijective (fun g : (pComp S).obj ((scalarExtension aS).obj X) ⟶ Y =>
    j ≫ i.hom ≫ g)
  have h (g : (pComp S).obj ((scalarExtension aS).obj X) ⟶ Y) :
      j ≫ i.hom ≫ g = c.hom ≫ (η S).app ((scalarExtension aS).obj X) ≫ g :=
    (Category.assoc j i.hom g).symm.trans
      ((congrArg (fun m => m ≫ g) he).trans (Category.assoc c.hom _ g))
  rw [funext h]
  exact (Iso.homFromEquiv (Z := Y) c.symm).bijective.comp
    ((pComplete_reflection p S).2 _ Y hY)

open AlgebraicGeometry

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. The actual global source in
`crystalline_comparison`, before changing the module universe. -/
@[expose] public def crystallineSourceRGammaIso {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) :
    let C := PrismaticOpen.RGamma f N
    let K := (pComp B).obj ((scalarExtension aB).obj C)
    (scalarExtension π).obj K ≅ (pComp S).obj ((scalarExtension aS).obj C) :=
  (crystallineSourceIso p N).app (PrismaticOpen.RGamma f N)

end Source

section Precision

variable {T V W : Type u} [CommRing T] [CommRing V] [CommRing W]

private theorem pComplete_nilpotent (hp : IsNilpotent (p.val : V))
    (Y : DerivedCategory (ModuleCat.{u} V)) : IsDerivedComplete (pIdeal V) Y := by
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨n, hn⟩ := (Commute.all _ y).isNilpotent_mul_right hp
  apply isDerivedCompleteAt_of_isNilpotent
  exact ⟨n, by rw [smul_pow, hn, zero_smul]⟩

/-- After extending to any coefficient ring in which p is nilpotent, the
completion unit itself becomes invertible, with no flatness requirement. -/
public theorem isIso_scalarExtension_pCompletion_unit (r : T →+* V)
    (hp : IsNilpotent (p.val : V)) (Y : DerivedCategory (ModuleCat.{u} T)) :
    IsIso ((scalarExtension r).map ((η T).app Y)) := by
  let g := (scalarExtension r).map ((η T).app Y)
  have h (Z : DerivedCategory (ModuleCat.{u} V)) : IsIso ((η V).app Z) :=
    pComplete_unit p (pComplete_nilpotent p hp Z)
  have : IsIso ((pComp V).map g) := isIso_pCompletion_scalarExtension_unit p r Y
  have hcomp : IsIso (g ≫ (η V).app _) := by
    erw [(η V).naturality g]
    infer_instance
  exact IsIso.of_isIso_comp_right g ((η V).app _)

private theorem p_nilpotent_quotient (T : Type u) [CommRing T] (n : ℕ) :
    IsNilpotent (p.val : T ⧸ pIdeal T ^ n) := by
  refine ⟨n, ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (pIdeal T ^ n)), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)

-- Keep the inverse of the extended unit as the first arrow. This pins
-- down the natural comparison and makes it compatible with further reduction.
private def reduceCompletionIso (a : A →+* T) (r : T →+* V)
    (hp : IsNilpotent (p.val : V)) :
    (scalarExtension a ⋙ pComp T) ⋙ scalarExtension r ≅ scalarExtension (r.comp a) := by
  let j := Functor.whiskerRight (Functor.whiskerLeft (scalarExtension a) (η T)) (scalarExtension r)
  have h (X) : IsIso (j.app X) :=
    isIso_scalarExtension_pCompletion_unit p r hp ((scalarExtension a).obj X)
  have := NatIso.isIso_of_isIso_app j
  exact (asIso j).symm ≪≫ totalDerivedExtensionScalarsComp.{u,0} a r

private theorem reduceCompletionIso_unit (a : A →+* T) (r : T →+* V)
    (hp : IsNilpotent (p.val : V)) (X : DerivedCategory (ModuleCat.{u} A)) :
    (scalarExtension r).map ((η T).app ((scalarExtension a).obj X)) ≫
      (reduceCompletionIso p a r hp).hom.app X =
        (totalDerivedExtensionScalarsComp.{u,0} a r).hom.app X := by
  let j := Functor.whiskerRight (Functor.whiskerLeft (scalarExtension a) (η T)) (scalarExtension r)
  have h (Y) : IsIso (j.app Y) :=
    isIso_scalarExtension_pCompletion_unit p r hp ((scalarExtension a).obj Y)
  have := NatIso.isIso_of_isIso_app j
  exact Iso.hom_inv_id_app_assoc (asIso j) X _

private theorem reduceCompletionIso_comp (a : A →+* T) (r : T →+* V) (s : V →+* W)
    (hp : IsNilpotent (p.val : V)) (hp' : IsNilpotent (p.val : W))
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (scalarExtension s).map ((reduceCompletionIso p a r hp).hom.app X) ≫
        (totalDerivedExtensionScalarsComp.{u,0} (r.comp a) s).hom.app X =
      (totalDerivedExtensionScalarsComp.{u,0} r s).hom.app
        ((pComp T).obj ((scalarExtension a).obj X)) ≫
        (reduceCompletionIso p a (s.comp r) hp').hom.app X := by
  let Y := (scalarExtension a).obj X
  let g := (scalarExtension r).map ((η T).app Y)
  have : IsIso g := isIso_scalarExtension_pCompletion_unit p r hp Y
  apply (cancel_epi ((scalarExtension s).map g)).mp
  let e := totalDerivedExtensionScalarsComp.{u,0} r s
  have h : (scalarExtension s).map g ≫ e.hom.app ((pComp T).obj Y) =
      e.hom.app Y ≫ (scalarExtension (s.comp r)).map ((η T).app Y) :=
    e.hom.naturality ((η T).app Y)
  erw [← Category.assoc, ← Functor.map_comp, reduceCompletionIso_unit p a r hp X,
    ← Category.assoc, h, Category.assoc, reduceCompletionIso_unit p a (s.comp r) hp' X]
  exact totalDerivedExtensionScalarsComp_assoc.{u,0} a r s X

end Precision

section FiniteSource

local notation "F₀" => scalarExtension aB ⋙ pComp B ⋙ scalarExtension π
local notation:max "red" n:arg => Ideal.Quotient.mk (pIdeal S ^ n)
local notation:max "aRed" n:arg => RingHom.comp (red n) aS

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At precision pⁿ the global source is
ordinary derived scalar extension directly from A to S/pⁿ. The comparison
is natural on all of D(A), including unbounded complexes. -/
public def crystallineSourceModIso (N : Normalization G) (n : ℕ) :
    (F₀) ⋙ scalarExtension (red n) ≅ scalarExtension (aRed n) :=
  Functor.isoWhiskerRight (crystallineSourceIso p N) (scalarExtension (red n)) ≪≫
    reduceCompletionIso p aS (red n) (p_nilpotent_quotient p S n)

/-- The finite comparison agrees with reduction of the integral one.
Precomposing with the reduced completion unit gives derived transitivity. -/
public theorem crystallineSourceModIso_unit (N : Normalization G) (n : ℕ)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (scalarExtension (red n)).map
        ((η S).app ((scalarExtension aS).obj X) ≫ (crystallineSourceIso p N).inv.app X) ≫
      (crystallineSourceModIso p N n).hom.app X =
        (totalDerivedExtensionScalarsComp.{u,0} aS (red n)).hom.app X := by
  let e := crystallineSourceIso p N
  let L := scalarExtension (red n)
  let i := reduceCompletionIso p aS (red n) (p_nilpotent_quotient p S n)
  change L.map (_ ≫ e.inv.app X) ≫ L.map (e.hom.app X) ≫ i.hom.app X = _
  erw [← Category.assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact reduceCompletionIso_unit p aS (red n) _ X

/-- All changes of precision m ≥ n commute with the comparison, via the
canonical transitivity isomorphisms on both sides of the square. -/
public theorem crystallineSourceModIso_transition (N : Normalization G)
    {m n : ℕ} (hmn : n ≤ m) (X : DerivedCategory (ModuleCat.{u} A)) :
    let s := Ideal.Quotient.factorPow (pIdeal S) hmn
    (scalarExtension s).map ((crystallineSourceModIso p N m).hom.app X) ≫
        (totalDerivedExtensionScalarsComp.{u,0} (aRed m) s).hom.app X =
      (totalDerivedExtensionScalarsComp.{u,0} (red m) s).hom.app ((F₀).obj X) ≫
        (crystallineSourceModIso p N n).hom.app X := by
  intro s
  let e := crystallineSourceIso p N
  let L := scalarExtension s
  let r := red m
  let i := reduceCompletionIso p aS r (p_nilpotent_quotient p S m)
  let j := reduceCompletionIso p aS (s.comp r) (p_nilpotent_quotient p S n)
  let c := totalDerivedExtensionScalarsComp.{u,0} r s
  change L.map ((scalarExtension r).map (e.hom.app X) ≫ i.hom.app X) ≫ _ =
    c.hom.app ((F₀).obj X) ≫ (scalarExtension (s.comp r)).map (e.hom.app X) ≫ j.hom.app X
  have h := reduceCompletionIso_comp p aS r s (p_nilpotent_quotient p S m)
    (p_nilpotent_quotient p S n) X
  erw [Functor.map_comp, Category.assoc, h]
  exact c.hom.naturality_assoc (e.hom.app X) _

open AlgebraicGeometry

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At every finite precision the source
on the given smooth scheme is computed from its global site cohomology
by the ordinary composite A → B → S → S/pⁿ. -/
@[expose] public def crystallineSourceRGammaModIso {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) (n : ℕ) :
    let C := PrismaticOpen.RGamma f N
    let K := (pComp B).obj ((scalarExtension aB).obj C)
    (scalarExtension (red n)).obj ((scalarExtension π).obj K) ≅
      (scalarExtension (aRed n)).obj C :=
  (crystallineSourceModIso p N n).app (PrismaticOpen.RGamma f N)

open CategoryTheory.Limits

private theorem powerReduction_stage {T : Type u} [CommRing T]
    (hr : IsRegular (p.val : T)) (P : CochainComplex (ModuleCat.{u} T) ℤ)
    (hp : CochainComplex.KFlat.{u,u} P) (hP : ∀ i, Module.Flat T (P.X i))
    {Y : DerivedCategory (ModuleCat.{u} T)} (e : Y ≅ Q.obj P) (n : ℕ) :
    let q := Ideal.Quotient.mk (pIdeal T ^ (n+1))
    ∃ i : Q.obj ((powerReductionTower (p.val : T) P).obj ⟨n⟩) ≅
        (ModuleCat.restrictScalars q).mapDerivedCategory.obj ((scalarExtension q).obj Y),
      e.hom ≫ Q.map ((powerReductionProjection (p.val : T) P).app ⟨n⟩) ≫ i.hom =
        (totalDerivedExtensionScalars.{u,u,0} q).adjunction.unit.app Y := by
  intro q
  obtain ⟨i, hi⟩ := powerReduction_derived (pIdeal T ^ (n+1)) _ hr n
    (Ideal.span_singleton_pow _ _) P hp hP
  let D := totalDerivedExtensionScalars.{u,u,0} q
  let j := D.functor ⋙ (ModuleCat.restrictScalars q).mapDerivedCategory
  refine ⟨i ≪≫ j.mapIso e.symm, ?_⟩
  erw [Iso.trans_hom, ← Category.assoc (Q.map _), hi, Functor.mapIso_hom, Iso.symm_hom,
    ← D.adjunction.unit.naturality, ← Category.assoc, Functor.id_map, Iso.hom_inv_id, Category.id_comp]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The source is the derived limit of its
finite reductions. A single K-flat complex with flat terms supplies
all quotient maps. The projection at index n is the derived unit for
S → S/pⁿ⁺¹ followed by the finite comparison, after restriction to S. -/
public theorem crystallineSource_milnor (N : Normalization G)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    let Y := (F₀).obj X
    ∃ (P : CochainComplex (ModuleCat.{u} S) ℤ) (e : Y ≅ Q.obj P),
      CochainComplex.KFlat.{u,u} P ∧ (∀ i, Module.Flat S (P.X i)) ∧
      let F := powerReductionTower (p.val : S) P
      let u := fun n : ℕ => e.hom ≫ Q.map ((powerReductionProjection (p.val : S) P).app ⟨n⟩)
      (∃ δ, Triangle.mk (Pi.lift u)
        (milnorMap (fun n : ℕ => Q.obj (F.obj ⟨n⟩))
          (fun n => Q.map (F.map (homOfLE (Nat.le_succ n)).op))) δ ∈
            distTriang (DerivedCategory (ModuleCat.{u} S))) ∧
      ∀ n : ℕ, let R := (ModuleCat.restrictScalars.{u} (red (n+1))).mapDerivedCategory
        ∃ i : Q.obj (F.obj ⟨n⟩) ≅ R.obj ((scalarExtension (aRed (n+1))).obj X),
          u n ≫ i.hom = (totalDerivedExtensionScalars.{u,u,0} (red (n+1))).adjunction.unit.app Y ≫
            R.map ((crystallineSourceModIso p N (n+1)).hom.app X) := by
  intro Y
  have hc : IsDerivedComplete (pIdeal S) Y :=
    crystallineSource_complete p N ((pComplete_reflection p B).1 _)
  have hr := isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N)
  obtain ⟨P, f, hp, hP, hf, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u,u} (Q.objPreimage Y)
  let e := (asIso (Q.map f) ≪≫ Q.objObjPreimageIso Y).symm
  refine ⟨P, e, hp, hP, powerReduction_milnor _ P hr hP e
    (hc _ (Ideal.mem_span_singleton_self _)), ?_⟩
  intro n R
  obtain ⟨i, hi⟩ := powerReduction_stage p hr P hp hP e n
  refine ⟨i ≪≫ R.mapIso ((crystallineSourceModIso p N (n+1)).app X), ?_⟩
  erw [Iso.trans_hom, Category.assoc, ← Category.assoc (Q.map _), ← Category.assoc, hi]
  rfl

-- Pin the module universe before synthesizing countable products.
private theorem module_products.{v} (T : Type u) [CommRing T] :
    HasProductsOfShape ℕ (ModuleCat.{v} T) := by infer_instance

attribute [local instance] module_products

-- The source of crystalline_comparison lives in the larger module universe.
-- Only products of explicit cochain models are needed for the tower.
private theorem ulift_product {T : Type u} [CommRing T]
    (P : ℕ → CochainComplex (ModuleCat.{u} T) ℤ) :
    IsIso (piComparison (ModuleCat.uliftFunctor.{u+1,u} T).mapDerivedCategory
      (fun n => Q.obj (P n))) := by
  let L := ModuleCat.uliftFunctor.{u+1,u} T
  have := preservesSmallestLimits_of_preservesLimits (F := L)
  have : PreservesLimitsOfShape (Discrete ℕ) (Q («C» := ModuleCat.{u} T)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have : PreservesLimitsOfShape (Discrete ℕ) (Q («C» := ModuleCat.{u+1} T)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have : PreservesLimitsOfShape (Discrete ℕ) (Q ⋙ L.mapDerivedCategory) :=
    preservesLimitsOfShape_of_natIso L.mapDerivedCategoryFactors.symm
  have h : IsIso (piComparison (Q ⋙ L.mapDerivedCategory) P) := by infer_instance
  rw [Stacks.DerivedProducts.piComparison_comp_eq] at h
  exact IsIso.of_isIso_comp_left (L.mapDerivedCategory.map (piComparison Q P)) _

private theorem ulift_milnor {T : Type u} [CommRing T]
    (P : ℕ → CochainComplex (ModuleCat.{u} T) ℤ)
    (d : ∀ n, Q.obj (P (n+1)) ⟶ Q.obj (P n))
    {Y : DerivedCategory (ModuleCat.{u} T)} (a : ∀ n, Y ⟶ Q.obj (P n))
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap (fun n => Q.obj (P n)) d) δ ∈
      distTriang (DerivedCategory (ModuleCat.{u} T)))
    (Z : ℕ → DerivedCategory (ModuleCat.{u} T)) (b : ∀ n, Y ⟶ Z n)
    (i : ∀ n, Q.obj (P n) ≅ Z n) (hi : ∀ n, a n ≫ (i n).hom = b n) :
    let L := (ModuleCat.uliftFunctor.{u+1,u} T).mapDerivedCategory
    ∃ δ, Triangle.mk (Pi.lift (fun n => L.map (b n)))
      (milnorMap (fun n => L.obj (Z n))
        (fun n => L.map ((i (n+1)).inv ≫ d n ≫ (i n).hom))) δ ∈
          distTriang (DerivedCategory (ModuleCat.{u+1} T)) := by
  intro L
  obtain ⟨δ, hδ⟩ := h
  let V := fun n => Q.obj (P n)
  let Δ := Triangle.mk (Pi.lift a) (milnorMap V d) δ
  have := ulift_product P
  let j := asIso (piComparison L V) ≪≫ Pi.mapIso (fun n => L.mapIso (i n))
  have hj (n : ℕ) : j.hom ≫ Pi.π (fun k => L.obj (Z k)) n =
      L.map (Pi.π V n ≫ (i n).hom) := by
    change (piComparison L V ≫ Limits.Pi.map (fun k => L.map (i k).hom)) ≫ _ = _
    rw [Category.assoc, Pi.map_π, ← Category.assoc, piComparison_comp_π, ← L.map_comp]
  refine ⟨j.inv ≫ (L.mapTriangle.obj Δ).mor₃, isomorphic_distinguished _
    (L.map_distinguished Δ hδ) _ (Iso.symm (Triangle.isoMk _ _ (Iso.refl (L.obj Y)) j j ?_ ?_ ?_))⟩
  · apply Pi.hom_ext
    intro n
    change (L.map (Pi.lift a) ≫ j.hom) ≫ _ = (𝟙 _ ≫ Pi.lift _) ≫ _
    rw [Category.assoc, hj, ← L.map_comp, Pi.lift_comp_π_assoc, hi, Category.id_comp,
      Pi.lift_comp_π]
  · apply Pi.hom_ext
    intro n
    change (L.map (milnorMap V d) ≫ j.hom) ≫ _ = (j.hom ≫ milnorMap _ _) ≫ _
    rw [Category.assoc, hj, ← L.map_comp, ← Category.assoc, milnorMap_π,
      Preadditive.sub_comp, Category.assoc, L.map_sub, Category.assoc, milnorMap_π,
      Preadditive.comp_sub, ← Category.assoc j.hom, hj, hj, ← L.map_comp, Category.assoc,
      Iso.hom_inv_id_assoc]
  · simp only [Triangle.mk_mor₃, Iso.refl_hom, Iso.hom_inv_id_assoc]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. In the module universe of the small
crystalline site, the source on X is the derived limit of the direct
reductions of its prismatic sections. The transitions come from strict
quotient maps on one flat model. The projections are the canonical
derived units followed by the finite comparisons. -/
public theorem crystallineSourceRGamma_milnor {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) :
    let C := PrismaticOpen.RGamma f N
    let Y := (F₀).obj C
    letI : HasProductsOfShape ℕ (ModuleCat.{u+1} S) := ModuleCat.hasLimitsOfShape
    let L := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
    let R := fun n : ℕ => (ModuleCat.restrictScalars.{u} (red (n+1))).mapDerivedCategory
    let Z := fun n : ℕ => (R n).obj ((scalarExtension (aRed (n+1))).obj C)
    let b := fun n : ℕ => (totalDerivedExtensionScalars.{u,u,0} (red (n+1))).adjunction.unit.app Y ≫
      (R n).map (crystallineSourceRGammaModIso p f N (n+1)).hom
    ∃ (P : CochainComplex (ModuleCat.{u} S) ℤ) (e : Y ≅ Q.obj P),
      CochainComplex.KFlat.{u,u} P ∧ (∀ j, Module.Flat S (P.X j)) ∧
      let F := powerReductionTower (p.val : S) P
      ∃ i : ∀ n : ℕ, Q.obj (F.obj ⟨n⟩) ≅ Z n,
        (∀ n, (e.hom ≫ Q.map ((powerReductionProjection (p.val : S) P).app ⟨n⟩)) ≫
          (i n).hom = b n) ∧
        ∃ δ, Triangle.mk (Pi.lift (fun n => L.map (b n)))
          (milnorMap (fun n => L.obj (Z n)) (fun n => L.map
            ((i (n+1)).inv ≫ Q.map (F.map (homOfLE (Nat.le_succ n)).op) ≫ (i n).hom))) δ ∈
              distTriang (DerivedCategory (ModuleCat.{u+1} S)) := by
  intro C Y L R Z b
  obtain ⟨P, e, hp, hP, hm, hs⟩ := crystallineSource_milnor p N C
  let F := powerReductionTower (p.val : S) P
  let a := fun n : ℕ => e.hom ≫ Q.map ((powerReductionProjection (p.val : S) P).app ⟨n⟩)
  have hi (n : ℕ) : ∃ i : Q.obj (F.obj ⟨n⟩) ≅ Z n, a n ≫ i.hom = b n := hs n
  choose i hi using hi
  exact ⟨P, e, hp, hP, i, hi, ulift_milnor (fun n => F.obj ⟨n⟩)
    (fun n => Q.map (F.map (homOfLE (Nat.le_succ n)).op)) a hm Z b i hi⟩

end FiniteSource

section Comparison

open AlgebraicGeometry
attribute [local instance] HasExt.standard crystallineBaseFactPrime

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The exact goal of `crystalline_comparison`
is equivalent to the comparison over the fixed canonical PD base with
the completed ordinary scalar extension of global site cohomology. -/
public theorem crystalline_comparison_iff_completed_source {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) :
    let ρ := Ideal.quotientMap IB aB (Ideal.le_comap_map (I := G.I))
    let κ := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    let C := PrismaticOpen.RGamma f N
    let K := (pComp B).obj ((scalarExtension aB).obj C)
    let lift := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
    (∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
      ∃ γ : DividedPowers (pIdeal S),
        (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
        Nonempty (lift.obj ((scalarExtension π).obj K) ≅
          crystallineSections p γ fibre (Ideal.mem_span_singleton_self _))) ↔
    (letI := crystallineBaseAlgebra p N
     Nonempty (lift.obj ((pComp S).obj ((scalarExtension aS).obj C)) ≅
       crystallineSections p (crystallineBasePowers p N) fibre
         (Ideal.mem_span_singleton_self _))) := by
  intro ρ κ fibre C K lift
  refine (crystalline_comparison_iff_canonical p f N).trans ?_
  let e := lift.mapIso (crystallineSourceRGammaIso p f N)
  exact ⟨fun ⟨i⟩ => ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ => ⟨e ≪≫ i⟩⟩

end Comparison

end Masullo.ADIV.PrimeComparison
