module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Reduction
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Cofaces
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.QuotientMap
import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal

/-!
# Completed base change on the Laurent chart

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), p. 210 (`2:eq:p-etale-scalar`, lines 17471–17482).

The degreewise completion step in the canonical comparison passes the
Koszul test. The source for this step is ordinary scalar extension of
the alternating complex. The comparison from derived scalar extension
to ordinary scalar extension is treated separately. It passes the test
for regular (A/I)/p. Over general bases a sufficient condition is a
uniform bound on the cohomology of the ordinary prime quotients.
The bound can also be checked using the coface factorization of §5.1.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory HomologicalComplex AlgebraicTopology
open CochainComplex.DerivedExtensionScalars
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Completion

variable {S : Type u} [CommRing S] {e r : S} {X Y : DerivedCategory (ModuleCat.{u} S)}

/-- A Koszul equivalence to a complete target realizes derived completion,
compatibly with the specified map from the uncompleted complex. -/
theorem KoszulAcyclic.completion_iso {f : X ⟶ Y} (hf : KoszulAcyclic e r f)
    (hY : IsDerivedComplete (Ideal.span {r, e}) Y) :
    let I := Ideal.span {r, e}
    let hI : I.FG := Submodule.fg_span ((Set.finite_singleton e).insert r)
    ∃ i : (completionFunctor I hI).obj X ≅ Y, (completionUnit I hI).app X ≫ i.hom = f := by
  intro I hI
  have H := DerivedCompletion.derivedCompletion_isReflection S (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  let η := (completionUnit I hI).app X
  obtain ⟨a, ha : η ≫ _ = f⟩ := (H.2 X _ hY).surjective f
  obtain ⟨b, hb : f ≫ _ = η⟩ := (hf.bijective (H.1 X)).surjective η
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply (H.2 X _ (H.1 X)).injective
    change η ≫ a ≫ b = η ≫ 𝟙 _
    erw [← Category.assoc, ha, hb, Category.comp_id]
  · apply (hf.bijective hY).injective
    change f ≫ b ≫ a = f ≫ 𝟙 _
    erw [← Category.assoc, hb, ha, Category.comp_id]

end Completion

section Flat

variable {S Z : Type u} [CommRing S] [CommRing Z]

private theorem comparison_flat (q : S →+* Z) (hq : q.Flat)
    (C : CochainComplex (ModuleCat.{u} S) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app C) := by
  let L := totalDerivedExtensionScalars.{u,u,0} q
  let E := ModuleCat.extendScalars.{u,u,u} q
  let : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj q).isLeftAdjoint
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hq
  obtain ⟨P, f, hp, _, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} C
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hp
  have h : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map f) := by infer_instance
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,0,u} q).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app C) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

end Flat

section Diagram

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local notation "B" => CompletedBase G p
local notation "q" => algebraMap B B'
local notation "U(" S ")" => forget₂ (CommAlgCat S) (AlgCat S) ⋙
  forget₂ (AlgCat S) (ModuleCat S)
local notation "E" => ModuleCat.extendScalars q
local notation "ι" => ComplexShape.embeddingUpNat
local notation "C" => Functor.obj (affineCochains B) D.algebras
local notation "m" => Ideal.span {(p.val : B'), T.e}
local notation "hm" => Submodule.fg_span (Set.Finite.insert (p.val : B') (Set.finite_singleton T.e))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The part of the comparison from the
termwise scalar extension to the complex of bounded-prism pushouts. -/
@[expose] def ordinaryBaseChange :
    (extensionOfScalarsComplexGeneral.{u,0,u} q).obj ((C).extend ι) ⟶ affineComplex L.charts := by
  let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (ModuleCat.extendScalars.{u,u,u} q)
  let f := e.hom.app (D.algebras ⋙ U(B)) ≫ (alternatingCofaceMapComplex _).map L.tensorComparison
  exact DerivedCategory.Q.map ((mapHomologicalComplexExtendIso E C ι).inv ≫ extendMap f ι)

/-- Factor the canonical map through ordinary scalar extension. -/
theorem chartBaseChange_factor :
    L.chartBaseChange =
      (totalDerivedExtensionScalars.{u,u,0} q).comparison.app ((C).extend ι) ≫
        L.ordinaryBaseChange := rfl

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On the actual alternating complex of
pushouts the second factor passes the test for e and p. -/
theorem ordinaryBaseChange_koszul (hD : D.IsCechAlexander) :
    KoszulAcyclic T.e (p.val : B') L.ordinaryBaseChange := by
  let : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (ModuleCat.extendScalars.{u,u,u} q)
  let g := (alternatingCofaceMapComplex _).map L.tensorComparison
  have hg : KoszulAcyclic T.e (p.val : B') (DerivedCategory.Q.map (extendMap g ι)) :=
    koszul_of_exactMod_extend _ _ g
      (fun i => (L.tensorComparison_regular ⦋i⦌ hD).1)
      (fun i => (L.tensorComparison_regular ⦋i⦌ hD).2)
      (fun i => by
        have ht := L.tensorComparison_exactMod ⦋i⦌ hD 1
        rw [pow_one] at ht
        exact ht)
  let b := e.app (D.algebras ⋙ U(B))
  let a := mapHomologicalComplexExtendIso E C ι
  change KoszulAcyclic T.e _ (DerivedCategory.Q.map (a.inv ≫ extendMap (b.hom ≫ g) ι))
  erw [extendMap_comp, Functor.map_comp, Functor.map_comp]
  have : IsIso (extendMap b.hom ι) := ((ι).extendFunctor _).map_isIso b.hom
  have h₁ := DerivedCategory.Q.map_isIso (extendMap b.hom ι)
  have h₂ := DerivedCategory.Q.map_isIso a.inv
  have h' := @KoszulAcyclic.precomp_iso _ _ _ _ _ _ _ _ hg _ h₁
  exact @KoszulAcyclic.precomp_iso _ _ _ _ _ _ _ _ h' _ h₂

/-- The derived comparison for the ordinary cochains holds at
every pair of powers of the two generators. -/
theorem ordinaryBaseChange_koszul_pow (hD : D.IsCechAlexander) (k n : ℕ) :
    KoszulAcyclic (T.e ^ k) ((p.val : B') ^ n) L.ordinaryBaseChange :=
  (L.ordinaryBaseChange_koszul hD).powers k n

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The ordinary scalar extension of the
cochains completes in the derived sense to the actual Laurent chart
before inverting e. The comparison here includes its unit equation. -/
theorem ordinaryBaseChange_completion (hD : D.IsCechAlexander) :
    let X := (extensionOfScalarsComplexGeneral.{u,0,u} q).obj ((C).extend ι)
    ∃ i : (completionFunctor m hm).obj X ≅ affineComplex L.charts,
      (completionUnit m hm).app X ≫ i.hom = L.ordinaryBaseChange := by
  exact (L.ordinaryBaseChange_koszul hD).completion_iso L.derivedComplete

/-- For a flat coefficient map the canonical comparison itself passes
the Koszul test, without a boundedness assumption on the cochains. -/
theorem chartBaseChange_koszul_of_flat (hD : D.IsCechAlexander) (hq : (q).Flat) :
    KoszulAcyclic T.e (p.val : B') L.chartBaseChange := by
  have h := L.ordinaryBaseChange_koszul hD
  rw [L.chartBaseChange_factor]
  have hi := comparison_flat q hq ((C).extend ι)
  exact @KoszulAcyclic.precomp_iso _ _ _ _ _ _ _ _ h _ hi

/-- K-flatness of the source cochains also suffices and allows an
arbitrary perfect target. -/
theorem chartBaseChange_koszul_of_kFlat (hD : D.IsCechAlexander)
    (hK : CochainComplex.KFlat.{u,u} ((C).extend ι)) :
    KoszulAcyclic T.e (p.val : B') L.chartBaseChange := by
  have h := L.ordinaryBaseChange_koszul hD
  rw [L.chartBaseChange_factor]
  have hi := (totalDerivedExtensionScalars.{u,u,0} q).comparison_isIso_of_kFlat _ hK
  exact @KoszulAcyclic.precomp_iso _ _ _ _ _ _ _ _ h _ hi

local notation "I₀" => Ideal.map (toCompletedBase G p) G.I
local notation "J₀" => I₀ ⊔ Ideal.span {(p.val : B)}
local notation "red" => CochainComplex.extendScalars (Ideal.Quotient.mk (J₀))

local notation "k₀" => (A ⧸ G.I) ⧸ Ideal.span {(p.val : A ⧸ G.I)}

/-- The closed fibre of the completed base is the reduction of the
original special fibre modulo p. -/
def closedFibreEquiv : (B ⧸ (J₀)) ≃+* k₀ := by
  let H := Ideal.span {(p.val : A)} ⊔ G.I
  let f := (completedBaseEquiv G p).toRingEquiv
  have hi : (J₀) = H.map (toCompletedBase G p) := by
    dsimp only [H]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, sup_comm]
  have hf : H.map (algebraMap A (AdicCompletion H A)) = (J₀).map f.toRingHom := by
    rw [hi, Ideal.map_map]
    exact congrArg (fun g : A →+* AdicCompletion H A => H.map g)
      (RingHom.ext fun a => ((completedBaseEquiv G p).commutes a).symm)
  have hfg : H.FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
  let a := (Ideal.quotientEquiv (J₀) _ f hf).trans
    ((Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map H hfg)).symm.trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective H)))
  have hp : (Ideal.span {(p.val : A)}).map (Ideal.Quotient.mk G.I) =
      Ideal.span {(p.val : A ⧸ G.I)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact a.trans ((Ideal.quotEquivOfEq (sup_comm _ _)).trans
    ((DoubleQuot.quotQuotEquivQuotSup G.I (Ideal.span {(p.val : A)})).symm.trans
      (Ideal.quotEquivOfEq hp)))

include N in
private theorem closed_regular :
    (I₀ = ⊥ ∨ ∃ d, IsLeftRegular d ∧ I₀ = Ideal.span {d}) ∧
    IsSMulRegular (B ⧸ I₀) (p.val : B) := by
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  constructor
  · rcases N.principal with h | ⟨d, hd, h⟩
    · left
      rw [h, Ideal.map_bot]
    · right
      refine ⟨toCompletedBase G p d, hd.isSMulRegular.of_flat (S := B), ?_⟩
      rw [h, Ideal.map_span, Set.image_singleton]
  · let g := Ideal.quotientMap I₀ (toCompletedBase G p) Ideal.le_comap_map
    let := g.toAlgebra
    have hf : (toCompletedBase G p).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
    have : Module.Flat (A ⧸ G.I) (B ⧸ I₀) := RingHom.flat_quotientMap _ hf G.I
    have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
    have hp : IsLeftRegular (p.val : A ⧸ G.I) := by
      rw [isLeftRegular_iff_right_eq_zero_of_mul]
      intro x hx
      exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
    apply (isSMulRegular_algebraMap_iff (B ⧸ I₀)).mp
    simpa only [map_natCast] using hp.isSMulRegular.of_flat (S := B ⧸ I₀)

private theorem closed_power (T : PerfectTarget p N B') :
    ∃ n : ℕ, (J₀) ^ n ≤ (Ideal.span {q (p.val : B), T.e}).comap q := by
  let H := Ideal.span {(p.val : A)} ⊔ G.I
  let J := Ideal.span {(p.val : A)} ⊔ G.J p
  have h : H.radical = J.radical := G.radical_eq p
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ H.le_radical : H ≤ J.radical)
    ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
  have hi : H.map (toCompletedBase G p) = J₀ := by
    dsimp only [H]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      sup_comm]
  have hj : (J.map (toCompletedBase G p)).map q = Ideal.span {q (p.val : B), T.e} := by
    dsimp only [J]
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_span, Set.image_singleton, T.extended, T.generated, Ideal.span_insert]
  refine ⟨n, Ideal.map_le_iff_le_comap.mp ?_⟩
  rw [← hj, ← hi, ← Ideal.map_pow]
  exact Ideal.map_mono (Ideal.map_mono hn)

private theorem flat_extend {S : Type u} [CommRing S]
    (X : CochainComplex (ModuleCat.{u} S) ℕ) (hX : ∀ i, Module.Flat S (X.X i)) (j : ℤ) :
    Module.Flat S ((X.extend ι).X j) := by
  by_cases hj : ∃ i, (ι).f i = j
  · obtain ⟨i, hi⟩ := hj
    have := hX i
    exact Module.Flat.of_linearEquiv (X.extendXIso ι hi).toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (X.isZero_extend_X ι j (fun n hn => hj ⟨n, hn⟩))
    exact Module.Flat.of_retract (0 : (X.extend ι).X j →ₗ[S] S) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. It suffices to check K-flatness of
the ordinary reduction of the marked cochains over B/(p,I), or
a common upper bound on their cohomology over prime quotients.
When (A/I)/p is a regular ring no additional conditions on the cochains
or on the morphism of prisms are needed. -/
theorem chartBaseChange_koszul_of_closed (hD : D.IsCechAlexander)
    (h : IsRegularRing (k₀) ∨ CochainComplex.KFlat.{u,u} ((red).obj ((C).extend ι)) ∨
      ∃ n, PrimeQuotientBound ((red).obj ((C).extend ι)) n) :
    KoszulAcyclic T.e (p.val : B') L.chartBaseChange := by
  have hf : ∀ i, Module.Flat B (((C).extend ι).X i) :=
    flat_extend (C) fun i => cechAlexander_flat_completedBase D hD ⦋i⦌
  let : Fact p.val.Prime := ⟨p.property⟩
  let := T.delta
  let o : T.prism.Orientation := ⟨T.e, T.generated⟩
  obtain ⟨hd, hr⟩ := closed_regular (N := N) (p := p)
  let := N.noetherian
  let a := (closedFibreEquiv (G := G) (p := p)).symm
  have : IsNoetherianRing (B ⧸ (J₀)) := isNoetherianRing_of_surjective _ _ a.toRingHom a.surjective
  have ha := koszul_comparison_of_closed q T.e (p.val : B) I₀ ((C).extend ι)
    hd hr o.isRegular (closed_power T) hf
    (h.imp_left fun hreg => by
      let := hreg
      exact IsRegularRing.of_ringEquiv (closedFibreEquiv (G := G) (p := p)).symm)
  have hb := L.ordinaryBaseChange_koszul hD
  rw [map_natCast] at ha
  rw [L.chartBaseChange_factor]
  exact ha.comp hb

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The closed-fibre factorization from
the proof of Theorem 5.1.2 allows the prime-quotient cohomology bound
to be checked on the target of evaluation. -/
theorem chartBaseChange_koszul_of_factorization (hD : D.IsCechAlexander)
    (D' : MarkedDiagram N V p) (α : D.algebras ⟶ D'.algebras)
    (hf : HasCofaceFactorization (Functor.whiskerRight
      (Functor.whiskerRight α (crystallineReduction I₀ p.val)) (U(B))))
    (n : ℕ) (h : ∀ J : Ideal B, J.IsPrime → (J₀) ≤ J → CofaceBound J D'.algebras n) :
    KoszulAcyclic T.e (p.val : B') L.chartBaseChange :=
  L.chartBaseChange_koszul_of_closed hD
    (.inr (.inr ⟨n, primeQuotientBound_of_factorization I₀ p.val α hf n h⟩))

variable (T D)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The affine base change assertion for
a flat map of the completed base to a perfect prism. -/
theorem laurentChart_exists_of_flat (hD : D.IsCechAlexander)
    (hq : (algebraMap (CompletedBase G p) B').Flat) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) :=
  laurentChart_exists_of_koszul T D hD
    ((T.laurentChart D hD).chartBaseChange_koszul_of_flat hD hq)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The affine Laurent comparison with
an arbitrary perfect target under the closed-fibre criterion. -/
theorem laurentChart_exists_of_closed (hD : D.IsCechAlexander)
    (h : IsRegularRing (k₀) ∨ CochainComplex.KFlat.{u,u} ((red).obj ((C).extend ι)) ∨
      ∃ n, PrimeQuotientBound ((red).obj ((C).extend ι)) n) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) :=
  laurentChart_exists_of_koszul T D hD
    ((T.laurentChart D hD).chartBaseChange_koszul_of_closed hD h)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A sufficient condition involving
only the ordinary alternating cofaces of the original algebras modulo
primes containing (p,I). The bound is independent of the target. -/
theorem laurentChart_exists_of_cofaces (hD : D.IsCechAlexander)
    (n : ℕ) (h : ∀ J : Ideal B, J.IsPrime → (J₀) ≤ J → CofaceBound J D.algebras n) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) :=
  laurentChart_exists_of_closed T D hD
    (.inr (.inr ⟨n, primeQuotientBound_of_cofaces (J₀) D.algebras n h⟩))

end Diagram

section Cyclotomic

variable {G : GlobalPrism (PowerSeries ℤ)} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{0} (CompletedBase G p)}
    {R : Type} [CommRing R] [Algebra (PowerSeries ℤ ⧸ G.I) R] {V : Chart G R}

/-- Paper: Complete Theorem II.3.8.4.1, p. 211, over the base of Example 1.3.2,
p. 6. For the cyclotomic parameter ideal the closed fibre is the
prime field. The affine comparison holds for every perfect target
and every marked Čech–Alexander chart over this base. -/
theorem laurentChart_exists_cyclotomic
    (hI : G.I = Ideal.span {PowerSeries.X})
    (T : PerfectTarget p N B') (D : MarkedDiagram N V p) (hD : D.IsCechAlexander) :
    let I := Ideal.span {(p.val : B'), T.e}
    ∃ L : LaurentChart T D,
      Nonempty (affineComplex L.charts ≅
        (completionFunctor I (Submodule.fg_span ((Set.finite_singleton _).insert _))).obj
          ((scalarExtension (algebraMap (CompletedBase G p) B')).obj (affineComplex D.algebras))) := by
  apply laurentChart_exists_of_closed T D hD
  left
  have he : G.I = RingHom.ker PowerSeries.constantCoeff := by
    rw [hI]
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  let a : (PowerSeries ℤ ⧸ G.I) ≃+* ℤ := (Ideal.quotEquivOfEq he).trans
    (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
  let b := Ideal.quotientEquiv (Ideal.span {(p.val : PowerSeries ℤ ⧸ G.I)})
    (Ideal.span {(p.val : ℤ)}) a (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  let : Fact p.val.Prime := ⟨p.property⟩
  exact IsRegularRing.of_ringEquiv (b.trans (Int.quotientSpanNatEquivZMod p.val)).symm

end Cyclotomic

end Masullo.ADIV.PrimeComparison.LaurentChart
