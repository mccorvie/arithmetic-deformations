module

public import Masullo.PartII.Chapter3.Comparisons.Classical.FinitePDDiagram.Charts
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
ADIV v1, Theorem 5.3.1, pp. 30–31 and §6.1, p. 33.
Complete, Theorem II.3.8.2.1, p. 208 and §II.3.9.3, p. 214.

At finite precision the completed source diagram can be computed with the
ordinary PD envelopes. The index includes changes of affine open and of
generators as well as all simplex maps. We work before taking derived sections.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
local notation "A₀" => A ⧸ G.I
local notation:max "PD" i:arg => DiagonalChart.pdEnvelope (Prod.fst i) (SimplexCategory.len (Prod.snd i))

variable (p : Nat.Primes) (N : Normalization G)
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk IB
local notation "ρ" => Ideal.quotientMap IB aB (Ideal.le_comap_map (I := G.I))
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pIdeal S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pIdeal S ^ m)
local notation:max "aRed" m:arg => RingHom.comp (red m) (RingHom.comp π aB)
local notation:max "pdRed" m:arg => RingHom.comp (red m) ρ

variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "Index" => DiagonalChart f × SimplexCategory

section Diagram

/-- The ordinary PD diagram after extension along A/I → S → S/pᵐ. -/
@[expose] public def finitePDDiagram (m : ℕ) :
    (DiagonalChart f × SimplexCategory) ⥤ ModuleCat.{u} (R m) :=
  ordinaryPDDiagram f ⋙ ModuleCat.extendScalars (pdRed m)

/-- Every arrow at finite precision acts by the specified PD substitution. -/
public theorem finitePDDiagram_map (m : ℕ) {i j : Index} (g : i ⟶ j) (x : (PD i).object) :
    (finitePDDiagram p f m).map g (finitePDClass p i.1 i.2.len m x) =
      finitePDClass p j.1 j.2.len m (ordinaryPDMap (leOfHom g.1) g.2 x) := rfl

variable [Smooth f]

private theorem completedMap_chartMap {i j : Index} (g : i ⟶ j) (x : i.1.envelope i.2.len N) :
    (PrismaticOpen.completedDiagram f N).map g (crystallineChartMap N i.1 i.2.len x) =
      crystallineChartMap N j.1 j.2.len (DiagonalChart.envelopeMap N (leOfHom g.1) g.2 x) := by
  apply Subtype.ext
  funext n
  rfl

private theorem finitePDChartIso_natural (m : ℕ) {i j : Index} (g : i ⟶ j) :
    (ModuleCat.extendScalars (aRed m)).map ((PrismaticOpen.completedDiagram f N).map g) ≫
        (finitePDChartIso p N j.1 j.2.len m).hom =
      (finitePDChartIso p N i.1 i.2.len m).hom ≫ (finitePDDiagram p f m).map g := by
  have := crystallineSourceMod_chartMap_ordinary_isIso p N i.1 i.2.len m
  let L := ModuleCat.extendScalars.{u,u,u} (aRed m)
  apply (cancel_epi (L.map (crystallineChartMap N i.1 i.2.len))).mp
  refine ModuleCat.ExtendScalars.hom_ext fun x => ?_
  let y := DiagonalChart.envelopeMap N (leOfHom g.1) g.2 x
  have h := completedMap_chartMap N f g x
  let e := finitePDChartIso p N j.1 j.2.len m
  exact (congrArg (fun z : j.1.completedEnvelope j.2.len N =>
    e.hom ((1 : R m) ⊗ₜ[A,aRed m] z)) h).trans
    ((finitePDChartIso_apply p N j.1 j.2.len m y).trans
      ((congrArg (finitePDClass p j.1 j.2.len m)
        (RingHom.congr_fun (DiagonalChart.reduction_natural N (leOfHom g.1) g.2) x).symm).trans
        (congrArg ((finitePDDiagram p f m).map g) (finitePDChartIso_apply p N i.1 i.2.len m x).symm)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Ordinary finite extension of the completed
source is naturally the uncompleted PD diagram extended over A/I. -/
public def finitePDDiagramIso (m : ℕ) :
    PrismaticOpen.completedDiagram f N ⋙ ModuleCat.extendScalars (aRed m) ≅
      finitePDDiagram p f m :=
  NatIso.ofComponents (fun i => finitePDChartIso p N i.1 i.2.len m)
    (fun g => finitePDChartIso_natural p N f m g)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The finite *derived* extension is the
same ordinary PD diagram placed in degree zero, on the full index. -/
@[expose] public def crystallineSourceMod_pdDiagramIso (m : ℕ) :
    PrismaticOpen.completedDiagram f N ⋙ DerivedCategory.singleFunctor _ 0 ⋙
      scalarExtension (aRed m) ≅
    finitePDDiagram p f m ⋙ DerivedCategory.singleFunctor _ 0 :=
  crystallineSourceMod_diagramIso p N f m ≪≫
    Functor.isoWhiskerRight (finitePDDiagramIso p N f m) (DerivedCategory.singleFunctor _ 0)

end Diagram

section Formulas

variable [Smooth f]

/-- The components of the natural isomorphism are the chart comparisons. -/
public theorem finitePDDiagramIso_app (m : ℕ) (i : Index) :
    (finitePDDiagramIso p N f m).app i = finitePDChartIso p N i.1 i.2.len m := by
  apply Iso.ext
  rfl

/-- On the full diagram, a completed representative maps to the class of
its image in the uncompleted PD envelope. -/
public theorem finitePDDiagramIso_apply (m : ℕ) (i : Index) (x : i.1.envelope i.2.len N) :
    (finitePDDiagramIso p N f m).hom.app i
        ((1 : R m) ⊗ₜ[A,aRed m] (crystallineChartMap N i.1 i.2.len x)) =
      finitePDClass p i.1 i.2.len m (i.1.reduction i.2.len N x) :=
  finitePDChartIso_apply p N i.1 i.2.len m x

/-- The inverse sends a PD class to the completion of any Adams lift. -/
public theorem finitePDDiagramIso_inv_apply (m : ℕ) (i : Index) (x : i.1.envelope i.2.len N) :
    (finitePDDiagramIso p N f m).inv.app i (finitePDClass p i.1 i.2.len m (i.1.reduction i.2.len N x)) =
      (1 : R m) ⊗ₜ[A,aRed m] (crystallineChartMap N i.1 i.2.len x) :=
  (congrArg ((finitePDDiagramIso p N f m).inv.app i)
    (finitePDDiagramIso_apply p N f m i x).symm).trans
      (Iso.hom_inv_id_apply ((finitePDDiagramIso p N f m).app i) _)

/-- In particular all polynomial representatives reduce coefficientwise
along A → A/I before passage to the finite PD diagram. -/
public theorem finitePDDiagramIso_polynomial (m : ℕ) (i : Index)
    (P : MvPolynomial (Fin (i.2.len + 1) × i.1.V) A) :
    (finitePDDiagramIso p N f m).hom.app i
        ((1 : R m) ⊗ₜ[A,aRed m] (crystallineChartMap N i.1 i.2.len (i.1.polynomialMap i.2.len N P))) =
      finitePDClass p i.1 i.2.len m
        ((PD i).algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) P)) :=
  (finitePDDiagramIso_apply p N f m i _).trans
    (congrArg (finitePDClass p i.1 i.2.len m)
      (RingHom.congr_fun (i.1.reduction_exists i.2.len N).exists.choose_spec P))

end Formulas

section Quotients

open scoped TensorProduct

-- Retain the action of the specified target ring, even when it is only
-- isomorphic to the quotient of the source.
private theorem quotient_tensor_iso {U V W : Type u} [CommRing U] [CommRing V]
    [CommRing W] [Algebra U W] (I : Ideal U) (J : Ideal W) (r : U →+* V)
    (v : V →+* W ⧸ J) (e : (U ⧸ I) ≃+* V) (he : ∀ x, e (Ideal.Quotient.mk I x) = r x)
    (hJ : I.map (algebraMap U W) = J)
    (hv : ∀ x, v (r x) = Ideal.Quotient.mk J (algebraMap U W x)) :
    letI := v.toAlgebra
    ∃ b : ModuleCat.of V (W ⧸ J) ≅ (ModuleCat.extendScalars r).obj (ModuleCat.of U W),
      ∀ x : W, b.hom (Ideal.Quotient.mk J x) = (1 : V) ⊗ₜ[U,r] x := by
  subst J
  let := v.toAlgebra
  let := r.toAlgebra
  let a : (U ⧸ I) ≃ₐ[U] V := AlgEquiv.ofCommutes e he
  let t := Algebra.TensorProduct.quotIdealMapEquivQuotTensor W I
  let k := Algebra.TensorProduct.congr a (AlgEquiv.refl : W ≃ₐ[U] W)
  let l := t.toRingEquiv.trans k.toRingEquiv
  have hl (x : W) : l (Ideal.Quotient.mk _ x) = (1 : V) ⊗ₜ[U] x :=
    congrArg (fun z : V => z ⊗ₜ[U] x) (map_one a)
  have hscalar (y : V) : l (v y) = algebraMap V (V ⊗[U] W) y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [he, hv, hl]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := V) («B» := W) x).symm
  let b : (W ⧸ I.map (algebraMap U W)) ≃ₐ[V] V ⊗[U] W := AlgEquiv.ofCommutes l hscalar
  exact ⟨b.toLinearEquiv.toModuleIso, hl⟩

variable (m : ℕ) (T : CommAlgCat.{u} (A ⧸ G.I))
local notation "J" => pIdeal T ^ m

/-- The scalar action on T/pᵐT, transported from (A/I)/pᵐ by the
actual equivalence of the finite coefficient rings. -/
@[expose] public def finitePDQuotientScalars : R m →+* (T ⧸ J) :=
  (Ideal.quotientMap J (algebraMap A₀ T) (I := pIdeal A₀ ^ m) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span,
      Set.image_singleton, map_natCast])).comp (crystallineBaseModEquiv p N m).symm.toRingHom

/-- The scalar change uses the ordinary reduction of each coefficient. -/
public theorem finitePDQuotientScalars_apply (x : A₀) :
    finitePDQuotientScalars p N m T (pdRed m x) =
      Ideal.Quotient.mk J (algebraMap A₀ T x) := by
  let e := crystallineBaseModEquiv p N m
  have h : e.symm (pdRed m x) = Ideal.Quotient.mk _ x :=
    (congrArg e.symm (crystallineBaseModEquiv_mk p N m x).symm).trans (e.symm_apply_apply _)
  exact (congrArg (Ideal.quotientMap J (algebraMap A₀ T) (I := pIdeal A₀ ^ m) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span,
      Set.image_singleton, map_natCast])) h).trans Ideal.quotientMap_mk

/-- The quotient by pᵐ with its S/pᵐ-algebra structure. -/
@[expose] public def finitePDQuotient : CommAlgCat.{u} (R m) :=
  letI := (finitePDQuotientScalars p N m T).toAlgebra
  CommAlgCat.of (R m) (T ⧸ J)

private theorem quotient_iso_exists :
    ∃ e : ModuleCat.of (R m) (finitePDQuotient p N m T) ≅
        (ModuleCat.extendScalars (pdRed m)).obj (ModuleCat.of A₀ T),
      ∀ x : T, e.hom (Ideal.Quotient.mk J x) = (1 : R m) ⊗ₜ[A₀,pdRed m] x :=
  quotient_tensor_iso (pIdeal A₀ ^ m) J (pdRed m) (finitePDQuotientScalars p N m T)
    (crystallineBaseModEquiv p N m) (crystallineBaseModEquiv_mk p N m)
    (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast])
    (finitePDQuotientScalars_apply p N m T)

end Quotients

section QuotientDiagram

local notation:max "D" i:arg => ordinaryPDAlgebra (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation:max "mk" m:arg T:arg => Ideal.Quotient.mk (pIdeal T ^ m)

/-- Paper: Complete §II.3.9.3. The algebras Dᵃ/pᵐDᵃ and their substitutions.
The scalar action uses (A/I)/pᵐ ≃ S/pᵐ. -/
@[expose] public def finitePDQuotientAlgebras (m : ℕ) :
    Index ⥤ CommAlgCat.{u} (R m) where
  obj i := finitePDQuotient p N m (D i)
  map {i j} g := by
    let l : D i →ₐ[A₀] D j := ((ordinaryPDAlgebras f).map g).hom
    let k := Ideal.quotientMap (pIdeal (D j) ^ m) l.toRingHom (I := pIdeal (D i) ^ m)
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span,
        Set.image_singleton, map_natCast])
    let t : finitePDQuotient p N m (D i) →ₐ[R m] finitePDQuotient p N m (D j) :=
      { k with
        commutes' := fun y => by
          obtain ⟨z, rfl⟩ := (crystallineBaseModEquiv p N m).surjective y
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          rw [crystallineBaseModEquiv_mk]
          exact (congrArg k (finitePDQuotientScalars_apply p N m (D i) x)).trans
            ((congrArg (mk m (D j)) (l.commutes x)).trans
              (finitePDQuotientScalars_apply p N m (D j) x).symm) }
    exact CommAlgCat.ofHom (X := finitePDQuotient p N m (D i))
      (Y := finitePDQuotient p N m (D j)) t
  map_id i := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (mk m (D i)) (RingHom.congr_fun (ordinaryPDMap_id (leOfHom (𝟙 i.1)) i.2) x)
  map_comp {i j k} g h := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (mk m (D k))
      (RingHom.congr_fun (ordinaryPDMap_comp (leOfHom g.1) (leOfHom h.1) g.2 h.2) x)

/-- Every quotient arrow is induced by the corresponding PD morphism. -/
public theorem finitePDQuotientAlgebras_map (m : ℕ) {i j : Index} (g : i ⟶ j)
    (x : (PD i).object) :
    ((finitePDQuotientAlgebras p N f m).map g).hom (mk m (D i) x) =
      mk m (D j) (ordinaryPDMap (leOfHom g.1) g.2 x) := rfl

/-- The module diagram of the literal quotients by pᵐ. -/
@[expose] public def finitePDQuotientDiagram (m : ℕ) : Index ⥤ ModuleCat.{u} (R m) :=
  finitePDQuotientAlgebras p N f m ⋙ forget₂ (CommAlgCat (R m)) (AlgCat (R m)) ⋙
    forget₂ _ (ModuleCat (R m))

private def quotientDiagramIso (m : ℕ) :
    finitePDQuotientDiagram p N f m ≅ finitePDDiagram p f m :=
  NatIso.ofComponents (fun i => (quotient_iso_exists p N m (D i)).choose) (by
    intro i j g
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ((quotient_iso_exists p N m (D j)).choose_spec
      (ordinaryPDMap (leOfHom g.1) g.2 x)).trans
        (congrArg ((finitePDDiagram p f m).map g)
          ((quotient_iso_exists p N m (D i)).choose_spec x).symm))

/-- Paper: Complete §II.3.9.3. Extension over A/I to S/pᵐ is naturally quotient
by pᵐ on the ordinary PD diagram, including precision zero. -/
public def finitePDQuotientIso (m : ℕ) :
    finitePDDiagram p f m ≅ finitePDQuotientDiagram p N f m :=
  (quotientDiagramIso p N f m).symm

/-- The class of an ordinary PD element corresponds to its residue. -/
public theorem finitePDQuotientIso_apply (m : ℕ) (i : Index) (x : (PD i).object) :
    (finitePDQuotientIso p N f m).hom.app i (finitePDClass p i.1 i.2.len m x) = mk m (D i) x := by
  let e := (quotient_iso_exists p N m (D i)).choose
  exact (congrArg e.inv ((quotient_iso_exists p N m (D i)).choose_spec x).symm).trans
    (Iso.hom_inv_id_apply e _)

/-- At finite precision every class has an uncompleted representative. -/
public theorem finitePDClass_surjective (N : Normalization G) {f : X ⟶ Spec (CommRingCat.of A₀)}
    (C : DiagonalChart f) (a m : ℕ) :
    Function.Surjective (finitePDClass p C a m) := by
  let T := ordinaryPDAlgebra C a
  let e := (quotient_iso_exists p N m T).choose
  intro z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.inv z)
  exact ⟨x, ((quotient_iso_exists p N m T).choose_spec x).symm.trans
    ((congrArg e.hom hx).trans (Iso.inv_hom_id_apply e z))⟩

end QuotientDiagram

section Precision

variable {U V W : Type u} [CommRing U] [CommRing V] [CommRing W]

/-- For U → V → W, the ordinary extension step is the unit for V → W
followed by the transitivity isomorphism. -/
@[expose] public def moduleExtensionStep (r : U →+* V) (s : V →+* W) :
    ModuleCat.extendScalars.{u,u,u} r ⟶
      ModuleCat.extendScalars (s.comp r) ⋙ ModuleCat.restrictScalars s :=
  Functor.whiskerLeft (ModuleCat.extendScalars r) (ModuleCat.extendRestrictScalarsAdj s).unit ≫
    Functor.whiskerRight (ModuleCat.extendScalarsComp r s).inv (ModuleCat.restrictScalars s)

/-- The extension step preserves the image of every original element. -/
public theorem moduleExtensionStep_apply (r : U →+* V) (s : V →+* W)
    (M : ModuleCat.{u} U) (x : M) :
    (moduleExtensionStep r s).app M ((1 : V) ⊗ₜ[U,r] x) = (1 : W) ⊗ₜ[U,s.comp r] x :=
  (congrArg ((ModuleCat.extendScalarsComp.{u,u} r s).inv.app M)
    (ModuleCat.extendScalarsComp_hom_app_one_tmul r s M x).symm).trans
      (ConcreteCategory.congr_hom (Iso.hom_inv_id_app (ModuleCat.extendScalarsComp r s) M) _)

local notation:max "step" h:arg => Ideal.Quotient.factorPow (pIdeal S) h
local notation:max "D" i:arg => ordinaryPDAlgebra (Prod.fst i) (SimplexCategory.len (Prod.snd i))

variable {m n : ℕ}

/-- Transition of the ordinary PD diagram from pᵐ to pⁿ. -/
@[expose] public def finitePDTransition (h : n ≤ m) :
    finitePDDiagram p f m ⟶ finitePDDiagram p f n ⋙ ModuleCat.restrictScalars (step h) :=
  Functor.whiskerLeft (ordinaryPDDiagram f) (moduleExtensionStep (pdRed m) (step h))

/-- The same uncompleted representative computes the new class. -/
public theorem finitePDTransition_apply (h : n ≤ m) (i : Index) (x : (PD i).object) :
    (finitePDTransition p f h).app i (finitePDClass p i.1 i.2.len m x) =
      finitePDClass p i.1 i.2.len n x :=
  moduleExtensionStep_apply (pdRed m) (step h) ((ordinaryPDDiagram f).obj i) x

/-- The transition in the tensor description is precisely the quotient
map Dᵃ/pᵐDᵃ → Dᵃ/pⁿDᵃ under the finite quotient isomorphisms. -/
public theorem finitePDQuotientIso_transition (h : n ≤ m) (i : Index)
    (z : (finitePDDiagram p f m).obj i) :
    (finitePDQuotientIso p N f n).hom.app i ((finitePDTransition p f h).app i z) =
      Ideal.Quotient.factorPow (pIdeal (D i)) h ((finitePDQuotientIso p N f m).hom.app i z) := by
  obtain ⟨x, rfl⟩ := finitePDClass_surjective p N i.1 i.2.len m z
  exact (congrArg ((finitePDQuotientIso p N f n).hom.app i)
    (finitePDTransition_apply p f h i x)).trans
      ((finitePDQuotientIso_apply p N f n i x).trans
        (congrArg (Ideal.Quotient.factorPow (pIdeal (D i)) h)
          (finitePDQuotientIso_apply p N f m i x).symm))

variable [Smooth f]

/-- Transition of the completed source diagram after ordinary finite extension. -/
@[expose] public def finiteSourceTransition (h : n ≤ m) :
    PrismaticOpen.completedDiagram f N ⋙ ModuleCat.extendScalars (aRed m) ⟶
      (PrismaticOpen.completedDiagram f N ⋙ ModuleCat.extendScalars (aRed n)) ⋙
        ModuleCat.restrictScalars (step h) :=
  Functor.whiskerLeft (PrismaticOpen.completedDiagram f N)
    (moduleExtensionStep (aRed m) (step h))

/-- Every element of the finite source comes from an element of the
uncompleted Adams envelope, even if the completed chart is not flat. -/
public theorem finitePDSource_surjective (m : ℕ) (i : Index) :
    Function.Surjective (fun x : i.1.envelope i.2.len N =>
      ((1 : R m) ⊗ₜ[A,aRed m] (crystallineChartMap N i.1 i.2.len x) :
        (ModuleCat.extendScalars (aRed m)).obj ((PrismaticOpen.completedDiagram f N).obj i))) := by
  intro z
  let t := (finitePDDiagramIso p N f m).app i
  obtain ⟨y, hy⟩ := finitePDClass_surjective p N i.1 i.2.len m (t.hom z)
  obtain ⟨e, he⟩ := i.1.discrete_fibre i.2.len N
  obtain ⟨v, rfl⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨x, t.toLinearEquiv.injective ?_⟩
  exact (finitePDDiagramIso_apply p N f m i x).trans
    ((congrArg (finitePDClass p i.1 i.2.len m) (RingHom.congr_fun he x).symm).trans hy)

/-- All changes of precision commute with the finite diagram comparison.
Both transitions are defined independently by ordinary extension of scalars. -/
public theorem finitePDDiagramIso_transition (h : n ≤ m) :
    finiteSourceTransition p N f h ≫ Functor.whiskerRight
        (finitePDDiagramIso p N f n).hom (ModuleCat.restrictScalars (step h)) =
      (finitePDDiagramIso p N f m).hom ≫ finitePDTransition p f h := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  obtain ⟨x, rfl⟩ := finitePDSource_surjective p N f m i z
  have hs := moduleExtensionStep_apply (aRed m) (step h)
    ((PrismaticOpen.completedDiagram f N).obj i) (crystallineChartMap N i.1 i.2.len x)
  exact (congrArg ((finitePDDiagramIso p N f n).hom.app i) hs).trans
    ((finitePDDiagramIso_apply p N f n i x).trans
      ((finitePDTransition_apply p f h i (i.1.reduction i.2.len N x)).symm.trans
        (congrArg ((finitePDTransition p f h).app i) (finitePDDiagramIso_apply p N f m i x).symm)))

/-- Equivalently, base changing the comparison from S/pᵐ to S/pⁿ
gives the comparison at n via the transitivity maps of scalar extension. -/
public theorem finitePDDiagramIso_baseChange (h : n ≤ m) (i : Index) :
    let s := step h
    (ModuleCat.extendScalars s).map ((finitePDDiagramIso p N f m).hom.app i) ≫
        (ModuleCat.extendScalarsComp (pdRed m) s).inv.app ((ordinaryPDDiagram f).obj i) =
      (ModuleCat.extendScalarsComp (aRed m) s).inv.app ((PrismaticOpen.completedDiagram f N).obj i) ≫
        (finitePDDiagramIso p N f n).hom.app i := by
  intro s
  refine ModuleCat.ExtendScalars.hom_ext fun x => ?_
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (finitePDDiagramIso_transition p N f h) i) x).symm

end Precision

section Towers

variable {U V W : Type u} [CommRing U] [CommRing V] [CommRing W]

/-- The extension step reduces the coefficient of a pure tensor. -/
public theorem moduleExtensionStep_tmul (r : U →+* V) (s : V →+* W)
    (M : ModuleCat.{u} U) (y : V) (x : M) :
    (moduleExtensionStep r s).app M (y ⊗ₜ[U,r] x) = (s y) ⊗ₜ[U,s.comp r] x := by
  let g := (moduleExtensionStep r s).app M
  let u : (ModuleCat.extendScalars r).obj M := (1 : V) ⊗ₜ[U,r] x
  have h : y • u = y ⊗ₜ[U,r] x :=
    (ModuleCat.ExtendScalars.smul_tmul r y 1 x).trans
      (congrArg (fun z => z ⊗ₜ[U,r] x) (mul_one y))
  refine (congrArg g h.symm).trans ((map_smul g.hom y _).trans ?_)
  let L := (ModuleCat.extendScalars (s.comp r)).obj M
  exact (congrArg (fun z : L => s y • z) (moduleExtensionStep_apply r s M x)).trans
    ((ModuleCat.ExtendScalars.smul_tmul (s.comp r) (s y) 1 x).trans
      (congrArg (fun z => z ⊗ₜ[U,s.comp r] x) (mul_one (s y))))

/-- Maps from a scalar extension, restricted to a third ring, are
determined by pure tensors. -/
public theorem restrictedTensor_ext (r : U →+* V) (s : W →+* V) (M : ModuleCat.{u} U)
    {L : ModuleCat.{u} W}
    {a b : (ModuleCat.restrictScalars s).obj ((ModuleCat.extendScalars r).obj M) ⟶ L}
    (h : ∀ (y : V) (x : M), a (y ⊗ₜ[U,r] x) = b (y ⊗ₜ[U,r] x)) : a = b := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul y x => exact h y x
  | add z w hz hw =>
    exact (map_add a.hom z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add b.hom z w).symm)

variable (r : U →+* V) (I : Ideal V)
local notation:max "vred" m:arg => Ideal.Quotient.mk (I ^ m)

/-- The ordinary extension step viewed over the fixed ring V. -/
@[expose] public def modulePowerTransition {m n : ℕ} (h : n ≤ m) :
    ModuleCat.extendScalars.{u,u,u} ((vred m).comp r) ⋙ ModuleCat.restrictScalars (vred m) ⟶
      ModuleCat.extendScalars ((vred n).comp r) ⋙ ModuleCat.restrictScalars (vred n) :=
  Functor.whiskerRight (moduleExtensionStep ((vred m).comp r) (Ideal.Quotient.factorPow I h))
    (ModuleCat.restrictScalars (vred m))

/-- On an original coefficient and module element the quotient transition
only changes the modulus. -/
public theorem modulePowerTransition_apply {m n : ℕ} (h : n ≤ m)
    (M : ModuleCat.{u} U) (y : V) (x : M) :
    (modulePowerTransition r I h).app M ((vred m y) ⊗ₜ[U,(vred m).comp r] x) =
      (vred n y) ⊗ₜ[U,(vred n).comp r] x :=
  moduleExtensionStep_tmul ((vred m).comp r) (Ideal.Quotient.factorPow I h) M (vred m y) x

/-- Extension of modules along U → V → V/Iᵐ, as an inverse system
over the common ring V. Its arrows are the ordinary extension steps. -/
@[expose] public def moduleExtensionTower : ℕᵒᵖ ⥤ ModuleCat.{u} U ⥤ ModuleCat.{u} V where
  obj m := ModuleCat.extendScalars ((vred m.unop).comp r) ⋙ ModuleCat.restrictScalars (vred m.unop)
  map h := modulePowerTransition r I (leOfHom h.unop)
  map_id m := by
    refine NatTrans.ext (funext fun M =>
      restrictedTensor_ext ((vred m.unop).comp r) (vred m.unop) M fun y x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact modulePowerTransition_apply r I (le_refl m.unop) M y x
  map_comp {m n k} h l := by
    refine NatTrans.ext (funext fun M =>
      restrictedTensor_ext ((vred m.unop).comp r) (vred m.unop) M fun y x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (modulePowerTransition_apply r I (leOfHom (h ≫ l).unop) M y x).trans
      ((modulePowerTransition_apply r I (leOfHom l.unop) M y x).symm.trans
        (congrArg ((modulePowerTransition r I (leOfHom l.unop)).app M)
          (modulePowerTransition_apply r I (leOfHom h.unop) M y x).symm))

end Towers

section DiagramTowers

/-- The finite extensions of the completed diagram, with scalars
restricted to S for the inverse system. -/
@[expose] public def finiteSourceTower [Smooth f] : ℕᵒᵖ ⥤ Index ⥤ ModuleCat.{u} S :=
  moduleExtensionTower (RingHom.comp π aB) (pIdeal S) ⋙
    (Functor.whiskeringLeft _ _ _).obj (PrismaticOpen.completedDiagram f N)

/-- The ordinary PD envelopes reduced to all finite precisions over S. -/
@[expose] public def finitePDTower : ℕᵒᵖ ⥤ Index ⥤ ModuleCat.{u} S :=
  moduleExtensionTower ρ (pIdeal S) ⋙
    (Functor.whiskeringLeft _ _ _).obj (ordinaryPDDiagram f)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The finite comparisons assemble to an
isomorphism of towers of diagrams of S-modules. -/
public def finitePDTowerIso [Smooth f] :
    finiteSourceTower p N f ≅ finitePDTower p f :=
  NatIso.ofComponents (fun m => Functor.isoWhiskerRight (finitePDDiagramIso p N f m.unop)
    (ModuleCat.restrictScalars (red m.unop))) (by
      intro m n h
      let L := (Functor.whiskeringRight Index _ _).obj
        (ModuleCat.restrictScalars.{u} (red m.unop))
      have e := congrArg L.map (finitePDDiagramIso_transition p N f (leOfHom h.unop))
      rw [L.map_comp, L.map_comp] at e
      exact e)

/-- The tower isomorphism is the specified comparison at every level. -/
public theorem finitePDTowerIso_app [Smooth f] (m : ℕ) :
    (finitePDTowerIso p N f).hom.app (Opposite.op m) =
      Functor.whiskerRight (finitePDDiagramIso p N f m).hom (ModuleCat.restrictScalars (red m)) := by
  apply NatTrans.ext
  rfl

end DiagramTowers

end Masullo.ADIV.PrimeComparison
