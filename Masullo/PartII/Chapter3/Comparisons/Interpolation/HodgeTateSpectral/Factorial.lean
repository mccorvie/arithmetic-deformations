module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Adams
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagonal

/-!
# The two completion maps on the site diagram

Use the uncompleted envelopes of ADIV §3, with the proof of their
functoriality from the private proof in Sec3d, lines 252–307. The maps
to the factorial limit and to the completed Adams diagonal are maps
of diagrams. On each pair of a chart and a simplex the former is
inverted by derived p-completion and the latter realizes it with its unit.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open AlgebraicGeometry CategoryTheory PrimeComparison Opposite
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

section EnvelopeMapFunctorial

private theorem substitution_id (C : DiagonalChart f) (a : SimplexCategory) :
    DiagonalChart.substitution (leOfHom (𝟙 C)) (𝟙 a) = AlgHom.id A _ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [DiagonalChart.substitution, MvPolynomial.rename_X, AlgHom.id_apply]
  congr 1
  ext1
  · rfl
  · refine Subtype.ext ?_
    change (X.presheaf.map (𝟙 (op C.U))) i.2.val = i.2.val
    rw [CategoryTheory.Functor.map_id]
    rfl

private theorem envelopeMap_id [Smooth f] (C : DiagonalChart f) (a : SimplexCategory) :
    DiagonalChart.envelopeMap N (leOfHom (𝟙 C)) (𝟙 a) = AlgHom.id A _ := by
  have huniq := DiagonalChart.envelopeMap_exists N (leOfHom (𝟙 C)) (𝟙 a)
  refine huniq.unique huniq.exists.choose_spec ?_
  rw [substitution_id f C a]
  rfl

private theorem substitution_comp {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g₁ : C.Refines D) (g₂ : D.Refines E) (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.substitution (g₁.trans g₂) (θ₁ ≫ θ₂) =
      (DiagonalChart.substitution g₂ θ₂).comp (DiagonalChart.substitution g₁ θ₁) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [DiagonalChart.substitution, AlgHom.comp_apply, MvPolynomial.rename_X]
  congr 1
  ext1
  · rfl
  · refine Subtype.ext ?_
    change (X.presheaf.map (homOfLE (g₁.trans g₂).subset).op) i.2.val =
      (X.presheaf.map (homOfLE g₂.subset).op) ((X.presheaf.map (homOfLE g₁.subset).op) i.2.val)
    have hle : (homOfLE (g₁.trans g₂).subset).op =
        (homOfLE g₁.subset).op ≫ (homOfLE g₂.subset).op := Subsingleton.elim _ _
    rw [hle, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

private theorem envelopeMap_comp [Smooth f] {C D E : DiagonalChart f} {a b c : SimplexCategory}
    (g₁ : C.Refines D) (g₂ : D.Refines E) (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    DiagonalChart.envelopeMap N (g₁.trans g₂) (θ₁ ≫ θ₂) =
      (DiagonalChart.envelopeMap N g₂ θ₂).comp (DiagonalChart.envelopeMap N g₁ θ₁) := by
  have h1 : (DiagonalChart.envelopeMap N g₁ θ₁).toRingHom.comp (C.polynomialMap a.len N) =
      (D.polynomialMap b.len N).comp (DiagonalChart.substitution g₁ θ₁).toRingHom :=
    (DiagonalChart.envelopeMap_exists N g₁ θ₁).exists.choose_spec
  have h2 : (DiagonalChart.envelopeMap N g₂ θ₂).toRingHom.comp (D.polynomialMap b.len N) =
      (E.polynomialMap c.len N).comp (DiagonalChart.substitution g₂ θ₂).toRingHom :=
    (DiagonalChart.envelopeMap_exists N g₂ θ₂).exists.choose_spec
  have h12 := DiagonalChart.envelopeMap_exists N (g₁.trans g₂) (θ₁ ≫ θ₂)
  refine h12.unique h12.exists.choose_spec ?_
  change ((DiagonalChart.envelopeMap N g₂ θ₂).toRingHom.comp
      (DiagonalChart.envelopeMap N g₁ θ₁).toRingHom).comp (C.polynomialMap a.len N) = _
  rw [RingHom.comp_assoc, h1, ← RingHom.comp_assoc, h2, RingHom.comp_assoc,
    substitution_comp f g₁ g₂ θ₁ θ₂]
  rfl

end EnvelopeMapFunctorial

local notation "pairs" => DiagonalChart f × SimplexCategory
variable [Smooth f]

/-- The original envelope modules on the full site index, before
the factorial or the primewise completion. -/
@[expose] public def envelopes : pairs ⥤ ModuleCat.{u} A where
  obj i := ModuleCat.of A (i.1.envelope i.2.len N)
  map u := ModuleCat.ofHom (DiagonalChart.envelopeMap N (leOfHom u.1) u.2).toLinearMap
  map_id i := by
    apply ModuleCat.hom_ext
    exact congrArg AlgHom.toLinearMap (envelopeMap_id f N i.1 i.2)
  map_comp i j := by
    apply ModuleCat.hom_ext
    exact congrArg AlgHom.toLinearMap (envelopeMap_comp f N (leOfHom i.1) (leOfHom j.1) i.2 j.2)

/-- The canonical map from the envelope diagram to the site diagram. -/
@[expose] public def toFactorial : envelopes f N ⟶ PrismaticOpen.completedDiagram f N where
  app i :=
    let r : i.1.envelope i.2.len N →ₐ[A] i.1.completedEnvelope i.2.len N :=
      { (i.1.precisionSystem i.2.len N).of with commutes' := fun _ => rfl }
    ModuleCat.ofHom r.toLinearMap
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl))

variable (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "res" => ModuleCat.restrictScalars (toCompletedBase G p)
local notation "P" => Ideal.span {(p.val : A)}
local notation "pComp" => completionFunctor P (Submodule.fg_span_singleton _)
local notation "unitP" => completionUnit P (Submodule.fg_span_singleton _)
local notation "D" i:arg => adamsChart f N p (Prod.fst i)
local notation "hD" i:arg => adamsChart_spec f N p (Prod.fst i)

private theorem complete_factorial (U : DiagonalChart f) (a : ℕ) :
    IsIso (completeMap p (algebraMap A (U.envelope a N)) (U.precisionSystem a N).of) := by
  have h : U.precisionSystem a N = (envelopeChart f N U).factorialSystem N a := rfl
  rw [h]
  exact p_factorial N (envelopeChart f N U) p a

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Termwise application
of Lemma II.3.7.1.1 to the actual factorial comparison map of the site. -/
public theorem toFactorial_isIso (i : pairs) :
    IsIso ((pComp).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map ((toFactorial f N).app i))) :=
  complete_factorial f N p i.1 i.2.len

private def dmap (i : pairs) :
    i.1.envelope i.2.len N →+* (D i).algebras.obj i.2 :=
  ((hD i).choose i.2).toRingHom.comp
    (algebraMap (N.envelope ((envelopeChart f N i.1).toric i.2.len)
      (RingHom.ker ((envelopeChart f N i.1).augmentation i.2.len))) _)

private theorem dmap_commutes (i : pairs) (x : A) :
    dmap f N p i (algebraMap A (i.1.envelope i.2.len N) x) =
      algebraMap B ((D i).algebras.obj i.2) (algebraMap A B x) :=
  (hD i).choose_spec.1 i.2 x

private theorem dmap_natural {i j : pairs} (g : i ⟶ j) :
    (dmap f N p j).comp (DiagonalChart.envelopeMap N (leOfHom g.1) g.2).toRingHom =
      ((Functor.uncurry.obj (adamsDiagram f N p)).map g).hom.toRingHom.comp (dmap f N p i) := by
  let m := ((Functor.uncurry.obj (adamsDiagram f N p)).map g).hom
  let k := DiagonalChart.envelopeMap N (leOfHom g.1) g.2
  have hk := (DiagonalChart.envelopeMap_exists N (leOfHom g.1) g.2).exists.choose_spec
  refine envelope_to_adams_ext N (envelopeChart f N i.1) i.2.len
    (D j) (hD j) j.2 (j.1.envelope_flat j.2.len N) ?_ ?_
  · exact RingHom.ext fun x => (congrArg m (dmap_commutes f N p i x)).trans (m.commutes _)
  · apply MvPolynomial.ringHom_ext
    · intro x
      change dmap f N p j (k (algebraMap A (i.1.envelope i.2.len N) x)) =
        m (dmap f N p i (algebraMap A (i.1.envelope i.2.len N) x))
      erw [k.commutes, dmap_commutes, dmap_commutes, m.commutes]
      rfl
    · intro v
      refine ((congrArg (dmap f N p j) (RingHom.congr_fun hk (MvPolynomial.X v))).trans ?_)
      have hs := MvPolynomial.rename_X (R := A)
        (fun t : Fin (i.2.len+1) × i.1.V =>
          ((g.2.toOrderHom t.1, ⟨chartMap f g.1 t.2.val,
            (show i.1.Refines j.1 from leOfHom g.1).members t.2.val t.2.property⟩) :
              Fin (j.2.len+1) × j.1.V)) v
      exact (congrArg (fun z => dmap f N p j (j.1.polynomialMap j.2.len N z)) hs).trans
        (adams_substitution f N p g.1 g.2 v).symm

/-- Map to the marked diagonal over the completed base, restricted back
to the original coefficient ring. -/
public def toAdams : envelopes f N ⟶ adamsModules f N p ⋙ res where
  app i := ModuleCat.ofHom (X := (envelopes f N).obj i) (Y := (adamsModules f N p ⋙ res).obj i)
    { toFun := dmap f N p i
      map_add' := map_add _
      map_smul' := by
        intro c x
        change dmap f N p i (c • (x : i.1.envelope i.2.len N)) =
          algebraMap A B c • (dmap f N p i x)
        exact (congrArg (dmap f N p i)
          (Algebra.smul_def c (show i.1.envelope i.2.len N from x))).trans
          ((map_mul (dmap f N p i) _ _).trans ((congrArg (· * dmap f N p i x)
            (dmap_commutes f N p i c)).trans (Algebra.smul_def _ _).symm)) }
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext (RingHom.congr_fun (dmap_natural f N p g)))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The map to the Adams
diagonal realizes derived p-completion on each object, with the unit
specified. This uses the comparison of II.3.7.1 before forming a limit. -/
public theorem toAdams_completion (i : pairs) :
    ∃ e : (pComp).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ((envelopes f N).obj i)) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ((adamsModules f N p ⋙ res).obj i),
      (unitP).app ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ((envelopes f N).obj i)) ≫ e.hom =
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map ((toAdams f N p).app i) := by
  let V := envelopeChart f N i.1
  let Q := MvPolynomial (Fin (i.2.len + 1) × V.generators) A
  let E := N.envelope (V.toric i.2.len) (RingHom.ker (V.augmentation i.2.len))
  let c := (algebraMap Q E).comp (algebraMap A Q)
  let H := Ideal.map (algebraMap Q E) (Ideal.map (algebraMap A Q) (P ⊔ G.I))
  let T := AdicCompletion H E
  let := c.toAlgebra
  let := ((algebraMap E T).comp c).toAlgebra
  obtain ⟨e, he⟩ := Chart.primewise_completion N V p i.2.len
  let b := (hD i).choose i.2
  let t : T ≃ₗ[A] (adamsModules f N p ⋙ res).obj i :=
    { b.toAddEquiv with
      map_smul' := fun s x => by
        change b (algebraMap E T (c s) * x) = algebraMap A B s • b x
        exact (map_mul b _ x).trans ((congrArg (· * b x)
          ((hD i).choose_spec.1 i.2 s)).trans (Algebra.smul_def _ _).symm) }
  refine ⟨e ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso t.toModuleIso, ?_⟩
  erw [Iso.trans_hom, ← Category.assoc, he, Functor.mapIso_hom, ← Functor.map_comp]
  rfl


private theorem complete_naturally {I : Type u} [Category.{u} I]
    {U V : I ⥤ DerivedCategory (ModuleCat.{u} A)} (a : U ⟶ V)
    (ha : ∀ i, ∃ e : (pComp).obj (U.obj i) ≅ V.obj i,
      (unitP).app (U.obj i) ≫ e.hom = a.app i) :
    Nonempty (U ⋙ (pComp) ≅ V) := by
  choose e he using ha
  refine ⟨NatIso.ofComponents e ?_⟩
  intro i j g
  have H := DerivedCompletion.derivedCompletion_isReflection A
    (completionGenerators P (Submodule.fg_span_singleton _)).val
  rw [(completionGenerators P (Submodule.fg_span_singleton _)).property] at H
  apply (cancel_mono (e j).inv).mp
  apply (H.2 (U.obj i) _ (H.1 (U.obj j))).injective
  change (unitP).app (U.obj i) ≫ ((pComp).map (U.map g) ≫ (e j).hom) ≫ (e j).inv =
    (unitP).app (U.obj i) ≫ ((e i).hom ≫ V.map g) ≫ (e j).inv
  have hu : (unitP).app (U.obj i) ≫ (pComp).map (U.map g) =
      U.map g ≫ (unitP).app (U.obj j) := ((unitP).naturality (U.map g)).symm
  have hw : (unitP).app (U.obj i) ≫ ((pComp).map (U.map g) ≫ (e j).hom) =
      (unitP).app (U.obj i) ≫ ((e i).hom ≫ V.map g) := by
    rw [← Category.assoc, hu, Category.assoc, he, a.naturality,
      ← Category.assoc ((unitP).app (U.obj i)), he]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (e j).inv) hw).trans (Category.assoc _ _ _))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The termwise derived
p-completion of the actual site diagram identifies naturally with the
Adams diagram over the original ring. This comparison is in the category
of diagrams valued in the derived category. -/
public theorem completed_diagrams :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    Nonempty ((PrismaticOpen.completedDiagram f N ⋙ S) ⋙ (pComp) ≅
      (adamsModules f N p ⋙ res) ⋙ S) := by
  intro S
  let a := Functor.whiskerRight (Functor.whiskerRight (toFactorial f N) S) (pComp)
  have : IsIso a := (NatTrans.isIso_iff_isIso_app _).mpr (toFactorial_isIso f N p)
  exact ⟨(asIso a).symm ≪≫
    (complete_naturally p (Functor.whiskerRight (toAdams f N p) S)
      (toAdams_completion f N p)).some⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
