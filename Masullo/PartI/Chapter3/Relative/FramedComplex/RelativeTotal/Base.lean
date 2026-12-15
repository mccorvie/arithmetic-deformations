module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Etale

/-! The Taylor-expanded base action. ADII v1 Theorem 9.3.1, p. 26,
and Complete Theorem I.3.5.5.1, pp. 107–108. Use the formally étale
section only on stages of the base object, then use the map R → E. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

section
variable (V W : generators F (baseObject R)) {a b : SimplexCategory}

/-- At the base object the entire presentation is framed by the common block. -/
@[expose] def framed (a : SimplexCategory) :
    FramedPresentation d ((a.len+1)*V.val.card) (RQ) where
  toEtaleFrame := F.lift
  presentation := toric F V a
  coord i := by
    have he := evaluation_base F V a i
    rw [basePolynomial, MvPolynomial.rename_X] at he
    rw [toric_eval, ZFrame.lift_g_X]
    exact he

private theorem base_evaluation (u : V ⟶ W) (θ : a ⟶ b)
    (p : P[d+(a.len+1)*V.val.card]) :
    (toric F W b).ε (MvPolynomial.rename
      (reindex F (𝟙 (baseObject R)) V W (fun _ hv => leOfHom u hv) θ) p) =
        (toric F V a).ε p := by
  rw [toric_eval, toric_eval]
  refine (AlgHom.congr_fun
    (evaluation_substitution F (𝟙 (baseObject R)) V W (fun _ hv => leOfHom u hv) θ) p).trans ?_
  change Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.id ℤ R)
    (evaluation F V a p) = _
  rw [Algebra.TensorProduct.map_id]
  rfl

/-- Independence of simplex operators and enlargement of the base presentation. -/
theorem framed_map (u : V ⟶ W) (θ : a ⟶ b) (x : A) :
    completeAlgebra.map (envelopeMap F (𝟙 (baseObject R)) V W
      (fun _ hv => leOfHom u hv) θ) (stageLift (framed F V a) x) =
    stageLift (framed F W b) x := by
  let f := 𝟙 (baseObject R)
  let hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val := fun _ hv => leOfHom u hv
  let g := substitution F f V W hw θ
  let v : P[d+(a.len+1)*V.val.card] →ₐ[S] P[d+(b.len+1)*W.val.card] :=
    MvPolynomial.rename (reindex F f V W hw θ)
  have hg (p : P[d+(a.len+1)*V.val.card]) : g.toPresentationMap.toRingHom p = v p :=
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
  refine stageLift_map (framed F V a) (framed F W b) g.toPresentationMap v ha hg ?_
    (base_evaluation F V W u θ) rfl x
  intro i
  dsimp only [v]
  rw [MvPolynomial.rename_X]
  exact congrArg MvPolynomial.X (reindex_base F f V W hw θ i)

/-- Send a section with any one set of generators into the expanded base nerve. -/
def sectionAt (a : SimplexCategory) :
    (A) →+* ((expandedNerve F).obj (baseObject R)).obj a :=
  ((completeAlgebra.map ((RelativeNerve.inclusion F V).app a)).hom.toRingHom).comp
    (stageLift (framed F V a))

private theorem inclusion_comp {X Y Z : CommAlgCat.{0} Habiro}
    (g : X ⟶ Y) (h : Y ⟶ Z) (f : X ⟶ Z) (he : g ≫ h = f) (x : completeAlgebra.obj X) :
    completeAlgebra.map h (completeAlgebra.map g x) = completeAlgebra.map f x :=
  ConcreteCategory.congr_hom ((completeAlgebra.map_comp g h).symm.trans
    (congrArg completeAlgebra.map he)) x

private theorem sectionAt_transition (u : V ⟶ W) (a : SimplexCategory) (x : A) :
    sectionAt F W a x = sectionAt F V a x := by
  let t := stageMap F (𝟙 (baseObject R)) V W (fun _ hv => leOfHom u hv)
  refine (congrArg (completeAlgebra.map ((RelativeNerve.inclusion F W).app a))
    (framed_map F V W u (𝟙 a) x).symm).trans ?_
  exact inclusion_comp (t.app a) _ _ (NatTrans.congr_app (transition_inclusion F u) a) _

theorem sectionAt_independent (a : SimplexCategory) : sectionAt F V a = sectionAt F W a := by
  let := generators_filtered F (baseObject R)
  apply RingHom.ext
  intro x
  exact (sectionAt_transition F V _ (IsFiltered.leftToMax V W) a x).symm.trans
    (sectionAt_transition F W _ (IsFiltered.rightToMax V W) a x)

theorem sectionAt_simplex (θ : a ⟶ b) (x : A) :
    ((expandedNerve F).obj (baseObject R)).map θ (sectionAt F V a x) =
      sectionAt F V b x := by
  let i := RelativeNerve.inclusion F V
  have he := congrArg completeAlgebra.map (i.naturality θ).symm
  rw [completeAlgebra.map_comp, completeAlgebra.map_comp] at he
  exact (ConcreteCategory.congr_hom he (stageLift (framed F V a) x)).trans
    (congrArg (completeAlgebra.map (i.app b)) (framed_map F V V (𝟙 V) θ x))

end

section

private def baseGenerators : generators F (baseObject R) :=
  let := generators_filtered F (baseObject R)
  Classical.choice (IsFiltered.nonempty (C := generators F (baseObject R)))

end

/-- Paper: Complete Theorem I.3.5.5.1, pp. 107–108. Transfer the base
section to every smooth algebra using the original structural map. -/
def scalars (E : Sm) (a : SimplexCategory) :
    (A) →+* ((expandedNerve F).obj E).obj a :=
  (((expandedNerve F).map (fromBase E)).app a).hom.toRingHom.comp
    (sectionAt F (baseGenerators F) a)

/-- Any finite set of generators for R gives this same map. -/
theorem scalars_apply (E : Sm) (a : SimplexCategory) (V : generators F (baseObject R))
    (x : A) :
    scalars F E a x = completeAlgebra.map ((baseAction F).app E |>.app a)
      (completeAlgebra.map ((RelativeNerve.inclusion F V).app a)
        (stageLift (framed F V a) x)) := by
  unfold scalars
  rw [sectionAt_independent F (baseGenerators F) V]
  rfl

theorem scalars_simplex (E : Sm) {a b : SimplexCategory} (θ : a ⟶ b) (x : A) :
    ((expandedNerve F).obj E).map θ (scalars F E a x) = scalars F E b x := by
  let f := (expandedNerve F).map (fromBase E)
  exact (ConcreteCategory.congr_hom (f.naturality θ).symm
    (sectionAt F (baseGenerators F) a x)).trans
      (congrArg (f.app b) (sectionAt_simplex F (baseGenerators F) θ x))

theorem scalars_natural {E E' : Sm} (f : E ⟶ E') (a : SimplexCategory) (x : A) :
    ((expandedNerve F).map f).app a (scalars F E a x) = scalars F E' a x := by
  have e := ((expandedNerve F).map_comp (fromBase E) f).symm.trans
    (congrArg (expandedNerve F).map (fromBase_comp f))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e a)
    (sectionAt F (baseGenerators F) a x)

theorem scalars_parameter (E : Sm) (a : SimplexCategory) (s : S) :
    scalars F E a (algebraMap (RQ) (A) (algebraMap S (RQ) s)) =
      algebraMap Habiro (((expandedNerve F).obj E).obj a) (algebraMap S Habiro s) := by
  let V := baseGenerators F
  let g := completeAlgebra.map ((RelativeNerve.inclusion F V).app a)
  let f := ((expandedNerve F).map (fromBase E)).app a
  rw [scalars_apply F E a V]
  exact (congrArg f (congrArg g (stageLift_parameter (framed F V a) s))).trans
    ((congrArg f (g.hom.commutes _)).trans (f.hom.commutes _))

/-- The R⟦h⟧ action restricts to the original common coordinate block. -/
theorem scalars_coord (E : Sm) (a : SimplexCategory) (i : Fin d) :
    scalars F E a (algebraMap (RQ) (A) (F.liftMap (MvPolynomial.X i))) =
      expand.app ((nerve F E).obj a)
        (nerveBase F E a ((baseSystem d).of (MvPolynomial.X i))) := by
  let V := baseGenerators F
  let j := (RelativeNerve.inclusion F V).app a
  let f := (nerveMap F (fromBase E)).app a
  let r := (baseSystem d).of (MvPolynomial.X i)
  have hc : stageLift (framed F V a)
      (algebraMap (RQ) (A) (F.liftMap (MvPolynomial.X i))) =
      expand.app (toric F V a).habiroEnvelope (stageBase F V a r) := by
    dsimp only [r]
    rw [stageBase_of, basePolynomial, MvPolynomial.rename_X]
    exact stageLift_coord (framed F V a) i
  have he : f (j (stageBase F V a r)) = nerveBase F E a r := by
    refine (congrArg f (nerveBase_apply F V a r).symm).trans ?_
    exact nerveMap_nerveBase F (fromBase E) a r
  rw [scalars_apply F E a V, hc]
  refine (congrArg (completeAlgebra.map f)
    (ConcreteCategory.congr_hom (expand.naturality j).symm _)).trans ?_
  exact (ConcreteCategory.congr_hom (expand.naturality f).symm _).trans
    (congrArg (expand.app ((nerve F E).obj a)) he)

end Masullo.ADII.Scholze.RelativeTotal
