module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PDCompletion
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Complete I.3.5.5.1. Étale charts with no fibre variables. The section
of a finite presentation after Taylor expansion and its value on the
factorially completed divided power envelope. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable (E : (smoothAlgebras R).FullSubcategory)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. An étale frame on
the chart whose coordinates are the images of the base coordinates. -/
structure CompatibleFrame where
  val : ZFrame d E.obj
  property : ∀ i, val.x (MvPolynomial.X i) = baseValue F E i

variable (G : CompatibleFrame F E)

open _root_.Masullo.ADII.Affine.ClassicalCech
open MvPolynomial (C X rename_X)
local notation "D(" V "," a ")" => Crystalline.DividedPowerEnvelope.object (ordinary F V a)
local notation "P(" V "," a ")" => pdCompletion D(V,a)
local notation "B(" V "," a ")" =>
  MvPolynomial (Fin ((SimplexCategory.len a) + 1) × {v // v ∈ Subtype.val V}) (MvPolynomial (Fin d) ℤ)

section
variable (V : generators F E) (a : SimplexCategory)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The common coordinates
already frame the target on a chart with no fibre variables. -/
@[expose] def chart :
    FramedPresentation d ((a.len+1)*V.val.card) (S ⊗[ℤ] E.obj) where
  toEtaleFrame := G.val.lift
  presentation := toric F V a
  coord i := by
    have he := evaluation_base F V a i
    rw [basePolynomial, rename_X] at he
    rw [toric_eval, ZFrame.lift_g_X, G.property]
    exact he

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Specialize the
formally étale section on this stage, including its completed PD coordinates. -/
def sectionPD :
    E.obj →+* P(V,a) :=
  (stagePD F V a).toRingHom.comp
    ((residue.app (toric F V a).habiroEnvelope).hom.toRingHom.comp
      ((stageLift (chart F E G V a)).comp (constIncl E.obj)))

/-- Reduction at the first Taylor level computes the specialized section. -/
theorem sectionPD_apply (x : E.obj) :
    sectionPD F E G V a x = stagePD F V a
      (residue.app (toric F V a).habiroEnvelope
        (stageLift (chart F E G V a) (constIncl E.obj x))) := by rfl

private def toPD : completeAlgebra.obj (toric F V a).habiroEnvelope →+* P(V,a) :=
  (stagePD F V a).toRingHom.comp
    (residue.app (toric F V a).habiroEnvelope).hom.toRingHom

private theorem toPD_poly (p : MvPolynomial (Fin (d+(a.len+1)*V.val.card)) S) :
    toPD F E V a (expand.app _ (coefficient F V a p)) =
      pdCoefficient F V a (reducePolynomial F V a p) := by
  refine (congrArg (stagePD F V a) (residue_expand _ _)).trans ?_
  exact stageSpecialize_polynomial F V a p

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The section acts on the
common block by the given polynomial coefficients. -/
theorem sectionPD_base (p : MvPolynomial (Fin d) ℤ) :
    sectionPD F E G V a ((algebraMap R E.obj) (F.x p)) =
      pdCoefficient F V a (C p) := by
  suffices he : (sectionPD F E G V a).comp ((algebraMap R E.obj).comp F.x.toRingHom) =
      (pdCoefficient F V a).comp C from RingHom.congr_fun he p
  apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
  intro i
  let U := chart F E G V a
  have hh : U.g (X i) = (1 : S) ⊗ₜ[ℤ] baseValue F E i := by
    change G.val.lift.g (X i) = _
    rw [ZFrame.lift_g_X, G.property]
  have hs := stageLift_coord U i
  rw [hh] at hs
  exact (congrArg (toPD F E V a) hs).trans
    ((toPD_poly F E V a (X (indices F V a (.inl i)))).trans
      (congrArg (pdCoefficient F V a) (reducePolynomial_base F V a i)))
private theorem toPD_mem (p : MvPolynomial (Fin (d+(a.len+1)*V.val.card)) S)
    (hp : p ∈ (toric F V a).a) :
    toPD F E V a (expand.app _ (coefficient F V a p)) ∈ (P(V,a)).ideal := by
  rw [toPD_poly]
  have he : reducePolynomial F V a p ∈ RingHom.ker (evaluation₀ F V a) := by
    rw [← reduced_kernel, ← polynomialEquiv_mk]
    apply Ideal.mem_map_of_mem
    let U := toric F V a
    let B := MvPolynomial (Fin (d+(a.len+1)*V.val.card)) S
    let Q := trunc (CommAlgCat.of B B) 1
    have hs : U.a ≤ (U.J.map (algebraMap B Q)).comap (algebraMap B Q) := by
      refine sup_le (Ideal.le_comap_map) ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      have hz : algebraMap B Q (algebraMap S B h) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [level, pow_one]
          exact Ideal.mem_span_singleton_self _)
      rw [hz]
      exact Ideal.zero_mem _
    exact hs hp
  have hmem := (ordinary F V a).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ he)
  exact (toPDCompletion D(V,a)).isDPMorphism.ideal_comp (Ideal.mem_map_of_mem _ hmem)

private theorem lift_congr {T B : Type} [CommRing T] [CommRing B]
    (I : Ideal B) (hI : I.FG) (J : Ideal T) (u : AdicCompletion I B →+* T)
    (hu : ∀ p ∈ I, u (AdicCompletion.of I B p) ∈ J) (x : AdicCompletion I B) (p : B)
    (hx : AdicCompletion.evalOneₐ I x = Ideal.Quotient.mk I p) :
    u x - u (AdicCompletion.of I B p) ∈ J := by
  have hk : x - AdicCompletion.of I B p ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom :=
    RingHom.mem_ker.mpr ((map_sub (AdicCompletion.evalOneₐ I) _ _).trans
      (sub_eq_zero.mpr (hx.trans (AdicCompletion.evalOneₐ_of I p).symm)))
  rw [AdicCompletion.ker_evalOneₐ_eq_map I hI] at hk
  rw [← map_sub]
  exact (show I.map (algebraMap B (AdicCompletion I B)) ≤ J.comap u from
    Ideal.map_le_iff_le_comap.mpr fun p hp => hu p hp) hk

/-- The polynomial coefficients in the bundled completed PD ring. -/
@[expose] def coeff : B(V,a) →+* P(V,a) := pdCoefficient F V a

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Every moving label
has the same PD residue as its image under the étale section. -/
theorem sectionPD_label (j : Fin (a.len+1)) (v : V.val) :
    sectionPD F E G V a v.val - coeff F E V a (X (j,v)) ∈ (P(V,a)).ideal := by
  let U := chart F E G V a
  let p := Y F V a j v
  have he : U.presentation.ε p = (1 : S) ⊗ₜ[ℤ] v.val := by
    rw [show U.presentation = toric F V a from rfl, toric_eval]
    exact evaluation_Y F V a j v
  let u := (toPD F E V a).comp (ordinaryLift U)
  have hu : ∀ t ∈ U.presentation.a, u (AdicCompletion.of _ _ t) ∈ (P(V,a)).ideal := by
    intro t ht
    have ht' : u (AdicCompletion.of _ _ t) = toPD F E V a (expand.app _ (coefficient F V a t)) :=
      congrArg (toPD F E V a) (ordinaryLift_of U t)
    rw [ht']
    exact toPD_mem F E V a t ht
  have ht : u (AdicCompletion.of _ _ p) = coeff F E V a (X (j,v)) := by
    refine (congrArg (toPD F E V a) (ordinaryLift_of U p)).trans ?_
    exact (toPD_poly F E V a p).trans (congrArg (pdCoefficient F V a)
      (reducePolynomial_Y F V a j v))
  have hz := lift_congr _ U.presentation.a.fg_of_isNoetherianRing _ u hu _ p
    (U.exists_section.exists.choose_spec.2 p)
  have hs : sectionPD F E G V a v.val = u (U.sectionMap (U.presentation.ε p)) := by
    rw [he]
    exact congrArg (toPD F E V a) (stageLift_of U _)
  rw [hs, ← ht]
  exact hz

end
section
variable (V W : generators F E) {a b : SimplexCategory}
local notation "Q[" n "]" => MvPolynomial (Fin n) S

private theorem base_evaluation (u : V ⟶ W) (θ : a ⟶ b)
    (p : Q[d+(a.len+1)*V.val.card]) :
    (toric F W b).ε (MvPolynomial.rename
      (reindex F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ) p) =
        (toric F V a).ε p := by
  rw [toric_eval, toric_eval]
  refine (AlgHom.congr_fun
    (evaluation_substitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ) p).trans ?_
  change Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id ℤ E.obj)
    (evaluation F V a p) = _
  rw [Algebra.TensorProduct.map_id]
  rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Independence of simplex operators and enlargement of the base presentation. -/
theorem chart_map (u : V ⟶ W) (θ : a ⟶ b) (x : Ah(E.obj)) :
    completeAlgebra.map (envelopeMap F (𝟙 E) V W
      (fun _ hv => leOfHom u hv) θ) (stageLift (chart F E G V a) x) =
    stageLift (chart F E G W b) x := by
  let f := 𝟙 E
  let hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val := fun _ hv => leOfHom u hv
  let g := substitution F f V W hw θ
  let v : Q[d+(a.len+1)*V.val.card] →ₐ[S] Q[d+(b.len+1)*W.val.card] :=
    MvPolynomial.rename (reindex F f V W hw θ)
  have hg (p : Q[d+(a.len+1)*V.val.card]) : g.toPresentationMap.toRingHom p = v p :=
    RingHom.congr_fun g.toPresentationMap_toRingHom p
  have ha : (toric F V a).a ≤ (toric F W b).a.comap v := by
    refine sup_le ?_ ?_
    · intro p hp
      change v p ∈ (toric F W b).a
      rw [← hg]
      exact (show (toric F W b).J ≤ (toric F W b).a from le_sup_left)
        (substitution_J F f V W hw θ p hp)
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change v (algebraMap S _ h) ∈ (toric F W b).a
      rw [AlgHom.commutes]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  refine stageLift_map (chart F E G V a) (chart F E G W b) g.toPresentationMap v ha hg ?_
    (base_evaluation F E V W u θ) rfl x
  intro i
  dsimp only [v]
  rw [MvPolynomial.rename_X]
  exact congrArg MvPolynomial.X (reindex_base F f V W hw θ i)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The specialized sections
agree under all simplex maps and all enlargements of the label set. -/
theorem sectionPD_map (u : V ⟶ W) (θ : a ⟶ b) (x : E.obj) :
    pdSubstitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ (sectionPD F E G V a x) =
      sectionPD F E G W b x := by
  let f := envelopeMap F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ
  let t := stageLift (chart F E G V a) (constIncl E.obj x)
  have ht : residue.app _ (completeAlgebra.map f t) =
      habiroFibre.map f (residue.app _ t) :=
    ConcreteCategory.congr_hom (residue.naturality f) t
  refine Eq.trans ?_ (congrArg (toPD F E W b) (chart_map F E G V W u θ (constIncl E.obj x)))
  refine Eq.trans ?_ (congrArg (stagePD F W b) ht.symm)
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective
    (show (toric F V a).habiroEnvelope ⧸ fibreIdeal _ from residue.app _ t)
  let g := pdSubstitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ
  exact (congrArg (fun z => g (stagePD F V a z)) hp.symm).trans
    ((stageSpecialize_natural F (𝟙 E) V W (fun _ hv => leOfHom u hv) θ p).trans
      (congrArg (fun z => stagePD F W b (habiroFibre.map f z)) hp))

end
end Masullo.ADII.Scholze.RelativeTotal.Framed
