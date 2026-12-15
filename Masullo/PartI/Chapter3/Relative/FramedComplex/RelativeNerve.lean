module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve.Colimit
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Coefficients

/-! Complete, Part I, Chapter 3.

ADII v1, proof of Theorem 9.3.1, p. 26, and Complete §I.3.5.4, pp. 105–106.

`RelativeNerve.nerveFunctor F` is the first line of (I.3.5.4.2) on the full
subcategory of smooth algebras. The map from the completed polynomial base
below is already defined on finite envelopes. It descends to the nerve and
commutes with all its maps. The same substitutions on Taylor coefficients
commute with the base derivatives. Over a nonzero smooth algebra every
moving coordinate in the colimit is distinct from every completed base
scalar, including when the label comes from the base.

Totalization, derived completion for the `a_r` and the subsequent Taylor
expansion of (I.3.5.5.1) are separate steps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}

variable {a b : SimplexCategory}

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The ideals `(a_r)` in
`A₀[q]` defining the completed polynomial base. -/
@[expose] def baseSystem (d : ℕ) : Masullo.System P[d] where
  level r := Ideal.span {algebraMap S P[d] (Hab.a r)}
  anti := antitone_nat_of_succ_le fun r =>
    Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (Hab.a_dvd_succ r))

/-- Paper: Complete (I.3.5.4.1–2), p. 106. The base algebra in the
primewise coproduct before completion. -/
@[expose] def fractionalBase (V : generators F E) (a : SimplexCategory) :
    P[d] →+* (toric F V a).toAmbient.Bf (toric F V a).J :=
  (algebraMap _ _).comp (basePolynomial F V a).toRingHom

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The base
action factors through `A₀[q]/(a_r)` at every precision `H_r`. -/
theorem fractionalBase_level (V : generators F E) (a : SimplexCategory) (r : ℕ) :
    (baseSystem d).level r ≤
      ((toric F V a).fractional.H r).comap (fractionalBase F V a) := by
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change algebraMap _ ((toric F V a).toAmbient.Bf (toric F V a).J)
    ((basePolynomial F V a) (algebraMap S P[d] (Hab.a r))) ∈ (toric F V a).fractional.H r
  rw [AlgHom.commutes]
  exact Hab.a_mem_H (toric F V a).fractional r

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. On the
fractional algebras every substitution commutes with the base action. -/
theorem fractionalMap_base (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (x : P[d]) :
    ToricPresentation.fractionalMap (substitution F f V W hw θ).toPresentationMap
      (fractionalBase F V a x) = fractionalBase F W b x := by
  let u := substitution F f V W hw θ
  refine (fractional_coeff (U := toric F V a) (U' := toric F W b)
    u.toPresentationMap (basePolynomial F V a x)).trans ?_
  exact congrArg (algebraMap _ _)
    ((RingHom.congr_fun u.toPresentationMap_toRingHom _).trans (substitution_base F f V W hw θ x))

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The map from
`lim_r A₀[q]/(a_r)` to each finite h-factorial envelope. -/
@[expose] def stageBase (V : generators F E) (a : SimplexCategory) :
    (baseSystem d).limit →+* (toric F V a).habiroEnvelope :=
  (baseSystem d).map (toric F V a).fractional.HSystem (fractionalBase F V a) id
    monotone_id (fractionalBase_level F V a)

/-- Paper: Complete (I.3.5.4.2), p. 106. On polynomials the map from
the completed base is the previously specified coefficient. -/
theorem stageBase_of (V : generators F E) (a : SimplexCategory) (p : P[d]) :
    stageBase F V a ((baseSystem d).of p) =
      coefficient F V a (basePolynomial F V a p) :=
  (baseSystem d).map_of (toric F V a).fractional.HSystem (fractionalBase F V a) id
    monotone_id (fractionalBase_level F V a) p

section

private theorem system_triangle {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (X : Masullo.System A) (Y : Masullo.System B) (Z : Masullo.System C)
    (u : A →+* B) (v : B →+* C) (w : A →+* C) (eq : ∀ x, v (u x) = w x)
    (hu : ∀ n, X.level n ≤ (Y.level n).comap u)
    (hv : ∀ n, Y.level n ≤ (Z.level n).comap v)
    (hw : ∀ n, X.level n ≤ (Z.level n).comap w) (x : X.limit) :
    Y.map Z v id monotone_id hv (X.map Y u id monotone_id hu x) =
      X.map Z w id monotone_id hw x := by
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ v (hv n) (Ideal.quotientMap _ u (hu n) (x.val n)) =
    Ideal.quotientMap _ w (hw n) (x.val n)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, eq]

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Substitutions,
cofaces and codegeneracies preserve the completed common base. -/
theorem envelopeMap_stageBase (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (x : (baseSystem d).limit) :
    envelopeMap F f V W hw θ (stageBase F V a x) = stageBase F W b x :=
  system_triangle (baseSystem d) (toric F V a).fractional.HSystem
    (toric F W b).fractional.HSystem (fractionalBase F V a)
    (ToricPresentation.fractionalMap (substitution F f V W hw θ).toPresentationMap)
    (fractionalBase F W b) (fractionalMap_base F f V W hw θ)
    (fractionalBase_level F V a)
    (ToricPresentation.fractionalMap_H (substitution F f V W hw θ).toPresentationMap)
    (fractionalBase_level F W b) x

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The inclusion of
Habiro scalars into the completed polynomial base. -/
@[expose] def habiroBase (d : ℕ) : Habiro →+* (baseSystem d).limit :=
  habiroSystem.map (baseSystem d) (algebraMap S P[d]) id monotone_id fun _ =>
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. On Habiro scalars this
action is exactly the ground-ring structure of the envelope. -/
theorem stageBase_habiro (V : generators F E) (a : SimplexCategory) (x : Habiro) :
    stageBase F V a (habiroBase d x) = algebraMap Habiro (toric F V a).habiroEnvelope x := by
  let U := toric F V a
  let t := (algebraMap P[d + (a.len + 1) * V.val.card] (U.toAmbient.Bf U.J)).comp
    (algebraMap S P[d + (a.len + 1) * V.val.card])
  exact system_triangle habiroSystem (baseSystem d) U.fractional.HSystem (algebraMap S P[d])
    (fractionalBase F V a) t
    (fun s => congrArg (algebraMap _ (U.toAmbient.Bf U.J)) ((basePolynomial F V a).commutes s))
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)))
    (fractionalBase_level F V a)
    (fun r => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Hab.a_mem_H U.fractional r))) x

section

private theorem stageBase_transition {V W : generators F E} (u : V ⟶ W) (a : SimplexCategory)
    (x : (baseSystem d).limit) :
    (inclusion F V).app a (stageBase F V a x) = (inclusion F W).app a (stageBase F W a x) := by
  refine (transition_inclusion_apply F u a _).symm.trans ?_
  exact congrArg ((inclusion F W).app a)
    (envelopeMap_stageBase F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a) x)

private theorem exists_base (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    ∃ ρ : (baseSystem d).limit →+* (nerve F E).obj a,
      ∀ (V : generators F E) (x : (baseSystem d).limit),
        ρ x = (inclusion F V).app a (stageBase F V a x) := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  refine ⟨((inclusion F V).app a).hom.toRingHom.comp (stageBase F V a), fun W x => ?_⟩
  exact (stageBase_transition F (IsFiltered.leftToMax V W) a x).trans
    (stageBase_transition F (IsFiltered.rightToMax V W) a x).symm

end

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The completed common
base acts on every degree of the relative nerve. -/
def nerveBase (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    (baseSystem d).limit →+* (nerve F E).obj a :=
  (exists_base F E a).choose

/-- Paper: Complete (I.3.5.4.2), p. 106. Compute this action in any stage. -/
theorem nerveBase_apply (V : generators F E) (a : SimplexCategory) (x : (baseSystem d).limit) :
    nerveBase F E a x = (inclusion F V).app a (stageBase F V a x) :=
  (exists_base F E a).choose_spec V x

/-- Paper: Complete (I.3.5.4.1–2), p. 106. On polynomials the common action
in the colimit is the coefficient obtained from the single base block. -/
theorem nerveBase_of (V : generators F E) (a : SimplexCategory) (p : P[d]) :
    nerveBase F E a ((baseSystem d).of p) =
      (inclusion F V).app a (coefficient F V a (basePolynomial F V a p)) := by
  rw [nerveBase_apply F V, stageBase_of]

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The completed action
extends the specified Habiro algebra structure. -/
theorem nerveBase_habiro (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (x : Habiro) :
    nerveBase F E a (habiroBase d x) = algebraMap Habiro ((nerve F E).obj a) x := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  rw [nerveBase_apply F V, stageBase_habiro]
  exact ((inclusion F V).app a).hom.commutes x

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The scalar
action commutes with every simplex map on the nerve. -/
theorem simplex_nerveBase (E : (smoothAlgebras R).FullSubcategory) (θ : a ⟶ b)
    (x : (baseSystem d).limit) :
    (nerve F E).map θ (nerveBase F E a x) = nerveBase F E b x := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  rw [nerveBase_apply F V a, nerveBase_apply F V b, simplex_inclusion_apply]
  exact congrArg ((inclusion F V).app b)
    (envelopeMap_stageBase F (𝟙 E) V V (fun _ hv => hv) θ x)

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The scalar
action commutes with every map of smooth algebras. -/
theorem nerveMap_nerveBase (f : E ⟶ E') (a : SimplexCategory) (x : (baseSystem d).limit) :
    (nerveMap F f).app a (nerveBase F E a x) = nerveBase F E' a x := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  obtain ⟨W, hw⟩ := exists_target F f V
  rw [nerveBase_apply F V, nerveBase_apply F W, nerveMap_inclusion_apply F f V W hw]
  exact congrArg ((inclusion F W).app a) (envelopeMap_stageBase F f V W hw (𝟙 a) x)

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The completed common
base as a Habiro algebra. -/
@[expose] def completedBase (d : ℕ) : CommAlgCat.{0} Habiro :=
  letI := (habiroBase d).toAlgebra
  CommAlgCat.of Habiro (baseSystem d).limit

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The completed
base maps from the constant cosimplicial algebra to the relative nerve. -/
@[expose] def baseScalars (E : (smoothAlgebras R).FullSubcategory) :
    (Functor.const SimplexCategory).obj (completedBase d) ⟶ nerve F E where
  app a := CommAlgCat.ofHom (R := Habiro) (X := (completedBase d : Type))
    (Y := ((nerve F E).obj a : Type))
    (show completedBase d →ₐ[Habiro] (nerve F E).obj a from
      { nerveBase F E a with commutes' := nerveBase_habiro F E a })
  naturality a b θ := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun x => (simplex_nerveBase F E θ x).symm

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Morphisms
of relative nerves respect the completed base algebra structure. -/
theorem baseScalars_natural (f : E ⟶ E') :
    baseScalars F E ≫ nerveMap F f = baseScalars F E' := by
  apply NatTrans.ext
  funext a
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun x => nerveMap_nerveBase F f a x

/-! ### Polynomial coefficients in the colimit -/

/-- Paper: Complete (I.3.5.4.1–2), p. 106. Evaluate polynomials in the
common coordinates and any finite collection of moving labels in the
colimit, without first choosing a generating set. -/
@[expose] def nerveCoefficient (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    MvPolynomial (Fin d ⊕ (Fin (a.len + 1) × E.obj)) S →+* (nerve F E).obj a :=
  MvPolynomial.eval₂Hom ((algebraMap Habiro _).comp (algebraMap S Habiro))
    (Sum.elim (fun i => nerveBase F E a ((baseSystem d).of (MvPolynomial.X i)))
      (fun p => nerveY F E a p.1 p.2))

/-- The polynomial coefficient of a scalar is its Habiro image. -/
theorem nerveCoefficient_C (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) (s : S) :
    nerveCoefficient F E a (MvPolynomial.C s) =
      algebraMap Habiro ((nerve F E).obj a) (algebraMap S Habiro s) :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The left summand maps into the common completed base. -/
theorem nerveCoefficient_base (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) :
    nerveCoefficient F E a (MvPolynomial.X (.inl i)) =
      nerveBase F E a ((baseSystem d).of (MvPolynomial.X i)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The right summand maps to the moving coordinates of the colimit. -/
theorem nerveCoefficient_Y (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : E.obj) :
    nerveCoefficient F E a (MvPolynomial.X (.inr (j, v))) = nerveY F E a j v :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Paper: Complete (I.3.5.4.1–2), p. 106. The finite coefficient formula
agrees with evaluation on arbitrary labels after forgetting membership in
the chosen generating set. -/
theorem inclusion_coefficient (V : generators F E) (a : SimplexCategory)
    (p : P[d + (a.len + 1) * V.val.card]) :
    (inclusion F V).app a (coefficient F V a p) =
      nerveCoefficient F E a (MvPolynomial.rename
        ((Sum.map id (Prod.map id Subtype.val)) ∘ (indices F V a).symm) p) := by
  let u := (Sum.map (id : Fin d → Fin d)
    (Prod.map (id : Fin (a.len + 1) → _) (Subtype.val : V.val → E.obj))) ∘ (indices F V a).symm
  have he : ((inclusion F V).app a).hom.toRingHom.comp (coefficient F V a) =
      (nerveCoefficient F E a).comp (MvPolynomial.rename u).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun k => ?_)
    · change (inclusion F V).app a (coefficient F V a (MvPolynomial.C s)) =
        nerveCoefficient F E a (MvPolynomial.rename u (MvPolynomial.C s))
      rw [MvPolynomial.rename_C, coefficient_C, nerveCoefficient_C]
      exact ((inclusion F V).app a).hom.commutes (algebraMap S Habiro s)
    · obtain ⟨i, rfl⟩ := (indices F V a).surjective k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, u, Function.comp_apply, Equiv.symm_apply_apply]
      rcases i with i | ⟨j, v⟩
      · rw [Sum.map_inl, id_eq, nerveCoefficient_base, nerveBase_of F V, basePolynomial,
          MvPolynomial.rename_X]
        rfl
      · exact (inclusion_Y F V a j v).trans (nerveCoefficient_Y F E a j v.val).symm
  exact RingHom.congr_fun he p

/-- Paper: Complete (I.3.5.4.2), p. 106. The simultaneous simplex and
algebra map acts on every polynomial by renaming just its moving labels. -/
theorem nerveMap_coefficient (f : E ⟶ E') (θ : a ⟶ b)
    (p : MvPolynomial (Fin d ⊕ (Fin (a.len + 1) × E.obj)) S) :
    (nerveMap F f).app b ((nerve F E).map θ (nerveCoefficient F E a p)) =
      nerveCoefficient F E' b (MvPolynomial.rename
        (Sum.map id (Prod.map θ.toOrderHom f.hom.hom)) p) := by
  let g := (nerve F E).map θ ≫ (nerveMap F f).app b
  let u := Sum.map (id : Fin d → Fin d) (Prod.map θ.toOrderHom f.hom.hom)
  have he : g.hom.toRingHom.comp (nerveCoefficient F E a) =
      (nerveCoefficient F E' b).comp (MvPolynomial.rename u).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun k => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, nerveCoefficient_C]
      exact g.hom.commutes _
    · change (nerveMap F f).app b ((nerve F E).map θ (nerveCoefficient F E a (MvPolynomial.X k))) =
        nerveCoefficient F E' b (MvPolynomial.rename u (MvPolynomial.X k))
      rw [MvPolynomial.rename_X]
      rcases k with i | ⟨j, v⟩
      · rw [nerveCoefficient_base, simplex_nerveBase, nerveMap_nerveBase]
        exact (nerveCoefficient_base F E' b i).symm
      · rw [nerveCoefficient_Y, simplex_Y, nerveMap_Y]
        exact (nerveCoefficient_Y F E' b _ _).symm
  exact RingHom.congr_fun he p

/-! ### The corresponding maps on the §7 Taylor coefficients -/

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The same substitution
on the §4 coefficients used for Jackson operators in the Taylor model. -/
@[expose] def taylorMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    (toric F V a).coeff →+* (toric F W b).coeff :=
  (toric F V a).localCompletedMap (toric F W b).toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ (substitution F f V W hw θ).toPresentationMap

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107, and Proposition 10.1.1,
p. 33. Taylor expansion on a single coefficient ring intertwines the two
substitutions. -/
theorem taylor_envelopeMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b)
    (x : (toric F V a).habiroEnvelope) :
    Taylor.map (toric F W b) (envelopeMap F f V W hw θ x) =
      taylorMap F f V W hw θ (Taylor.map (toric F V a) x) :=
  Taylor.natural (toric F V a) (toric F W b)
    (substitution F f V W hw θ).toPresentationMap x

/-- Paper: Complete proof of Theorem I.3.5.5.1, p. 107. The §5 base Jackson
operators commute with all maps on the §7 completed coefficients. -/
theorem taylorMap_partial (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d)
    (x : (toric F V a).coeff) :
    (toric F W b).partialOp (indices F W b (.inl i)) (taylorMap F f V W hw θ x) =
      taylorMap F f V W hw θ ((toric F V a).partialOp (indices F V a (.inl i)) x) := by
  let g : PresentationMap (toric F V a).toAmbient (toric F V a).J
      (toric F W b).toAmbient (toric F W b).J := (substitution F f V W hw θ).toPresentationMap
  have hX (k) : g.toRingHom (MvPolynomial.X k) =
      MvPolynomial.X (reindex F f V W hw θ k) :=
    (RingHom.congr_fun (substitution F f V W hw θ).toPresentationMap_toRingHom _).trans
      (MvPolynomial.rename_X _ _)
  refine Presentation.jacksonCcD_natural (U := (toric F V a).toPresentation)
    (U' := (toric F W b).toPresentation) (toric F V a).toric (toric F W b).toric g
    (indices F V a (.inl i)) (indices F W b (.inl i)) ?_ ?_ x
  · rw [hX, reindex_base]
  · intro k hk
    rw [hX, MvPolynomial.vars_X, Finset.mem_singleton]
    exact fun he => hk ((reindex_eq_base_iff F f V W hw θ i k).mp he.symm)

/-! ### A moving variable stays distinct from every completed base scalar

Equality in the completion forces equality of the rational jets of order
two. A single differentiation in the moving variable distinguishes its jet
from the jet of every base polynomial. This tests the case of labels which
come from the base, without any independence assumption on the labels. -/

section

private theorem firstJet_nontrivial {n : ℕ} {A : Type} [CommRing A] [Nontrivial A]
    [Module.Flat ℤ A] (U : ToricPresentation n (S ⊗[ℤ] A)) :
    Nontrivial (U.toPresentation.T 1) := by
  let aug : S ⊗[ℤ] A →+* A :=
    (Algebra.TensorProduct.lift (Polynomial.aeval (1 : A)) (AlgHom.id ℤ A)
      (fun _ _ => Commute.all _ _)).toRingHom
  let f := aug.comp U.ε.toRingHom
  have ha : U.toPresentation.a ^ 1 ≤ RingHom.ker f := by
    rw [pow_one, Presentation.a]
    refine sup_le (fun x hx => RingHom.mem_ker.mpr ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ?_)))
    · exact (congrArg aug (RingHom.mem_ker.mp hx)).trans (map_zero _)
    · change aug (U.ε (algebraMap S P[n] h)) = 0
      rw [AlgHom.commutes]
      simp only [aug, h, Algebra.TensorProduct.algebraMap_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
        Algebra.algebraMap_self, RingHom.id_apply, map_sub, Polynomial.aeval_X, map_one, mul_one,
        sub_self]
  let q := Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (ha hx))
  let inc : A →ₐ[ℤ] ℚ ⊗[ℤ] A := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective inc := Module.Flat.tensorProduct_mk_injective ℤ A ℚ
  have : Nontrivial (ℚ ⊗[ℤ] A) := hinj.nontrivial
  let g : U.toPresentation.T 1 →ₐ[ℚ] ℚ ⊗[ℤ] A :=
    AlgHom.liftEquiv ℤ ℚ _ _ (inc.comp q.toIntAlgHom)
  exact g.toRingHom.domain_nontrivial

open scoped Pointwise in
private theorem secondJet_eq {n : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation n A) (x y : P[n])
    (he : Ideal.Quotient.mk (U.fractional.HSystem.level 6)
      (algebraMap P[n] (U.toAmbient.Bf U.J) x) =
        Ideal.Quotient.mk _ (algebraMap P[n] (U.toAmbient.Bf U.J) y)) :
    U.toPresentation.toT 2 x = U.toPresentation.toT 2 y := by
  let X := U.fractional
  have hG := X.H_three_le_G 2 (Ideal.Quotient.eq.mp he)
  have hF : algebraMap P[n] (U.toAmbient.Bf U.J) x -
      algebraMap P[n] (U.toAmbient.Bf U.J) y ∈ X.F 2 :=
    Submodule.smul_le_self_of_tower _ (X.F 2) hG
  have ht : X.tau ⟨2, by decide⟩ (algebraMap P[n] (U.toAmbient.Bf U.J) x -
      algebraMap P[n] (U.toAmbient.Bf U.J) y) = 0 := RingHom.mem_ker.mp hF
  rw [map_sub, sub_eq_zero] at ht
  exact (X.tau_coeff ⟨2, by decide⟩ x).symm.trans (ht.trans (X.tau_coeff ⟨2, by decide⟩ y))

private theorem variable_ne_jet {n m : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation n A) [Nontrivial (U.toPresentation.T 1)]
    (i : Fin n) (u : Fin m → Fin n) (hu : ∀ k, u k ≠ i) (p : P[m]) :
    U.toPresentation.toT 2 (MvPolynomial.X i) ≠
      U.toPresentation.toT 2 (MvPolynomial.rename u p) := by
  have hs : (jacksonShift i).comp (MvPolynomial.rename u) = MvPolynomial.rename u := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (hu k)]
  have hd := jacksonPolynomial_difference i (MvPolynomial.rename u p)
  rw [show jacksonShift i (MvPolynomial.rename u p) = MvPolynomial.rename u p from
    DFunLike.congr_fun hs p, sub_self, mul_eq_zero] at hd
  have hz := hd.resolve_left (mul_ne_zero
    (MvPolynomial.C_ne_zero.mpr (sub_ne_zero.mpr (by
      simpa only [map_one] using Polynomial.X_ne_C (1 : ℤ)))) (MvPolynomial.X_ne_zero _))
  have hx : jacksonPolynomial i (MvPolynomial.X i) = 1 := by
    simpa only [pow_one, Nat.sub_self, pow_zero, qInt_eq_sum, Finset.sum_range_one,
      map_one, mul_one] using jacksonPolynomial_X_pow i 1
  obtain ⟨D, hD, _⟩ := U.toPresentation.exists_jacksonTrunc i 1
  intro he
  have hD' := congrArg D he
  rw [hD, hD, hx, hz, map_one, map_zero] at hD'
  exact one_ne_zero hD'

end

/-- In the completed envelope of a nonzero smooth algebra, the distinct
variables in the ambient presentation still have distinct images. -/
theorem coefficient_X_injective [Nontrivial E.obj] (V : generators F E) (a : SimplexCategory) :
    Function.Injective (fun i => coefficient F V a (MvPolynomial.X i)) := by
  have := smooth_int F E
  let U := toric F V a
  have := firstJet_nontrivial U
  intro i k he
  by_contra hne
  have he₆ := congrArg (fun z : U.fractional.HSystem.limit => z.val 6) he
  apply variable_ne_jet U i (fun _ : Fin 1 => k) (fun _ => Ne.symm hne) (MvPolynomial.X 0)
  rw [MvPolynomial.rename_X]
  exact secondJet_eq U _ _ he₆

/-- Only the very same slot and label yield equal moving coordinates in
the completed envelope of a nonzero smooth algebra. -/
theorem coefficient_Y_eq_iff [Nontrivial E.obj] (V : generators F E) (a : SimplexCategory)
    (j k : Fin (a.len + 1)) (v w : V.val) :
    coefficient F V a (Y F V a j v) = coefficient F V a (Y F V a k w) ↔ j = k ∧ v = w := by
  refine (coefficient_X_injective F V a).eq_iff.trans ?_
  rw [Equiv.apply_eq_iff_eq, Sum.inr.injEq, Prod.mk.injEq]

/-- Even a base-valued moving label is distinct from every completed base
scalar in the h-factorial envelope of a nonzero smooth algebra. -/
theorem coefficient_Y_ne_stageBase [Nontrivial E.obj] (V : generators F E)
    (a : SimplexCategory) (j : Fin (a.len + 1)) (v : V.val) (x : (baseSystem d).limit) :
    coefficient F V a (Y F V a j v) ≠ stageBase F V a x := by
  have := smooth_int F E
  let U := toric F V a
  have := firstJet_nontrivial U
  intro he
  have he₆ := congrArg (fun z : U.fractional.HSystem.limit => z.val 6) he
  change Ideal.Quotient.mk (U.fractional.HSystem.level 6)
    (algebraMap _ (U.toAmbient.Bf U.J) (Y F V a j v)) =
    Ideal.quotientMap _ (fractionalBase F V a) (fractionalBase_level F V a 6) (x.val 6) at he₆
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val 6)
  rw [← hp, Ideal.quotientMap_mk] at he₆
  exact variable_ne_jet U (indices F V a (.inr (j, v))) (fun k => indices F V a (.inl k))
    (fun _ h => by cases (indices F V a).injective h) p
    (secondJet_eq U (Y F V a j v) (basePolynomial F V a p) he₆)

/-- In the filtered colimit of completed envelopes the coordinate of an
arbitrary label is still distinct from every completed base scalar. -/
theorem nerveY_ne_nerveBase (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj]
    (a : SimplexCategory) (j : Fin (a.len + 1)) (v : E.obj) (x : (baseSystem d).limit) :
    nerveY F E a j v ≠ nerveBase F E a x := by
  obtain ⟨V, hv⟩ := exists_label F (E := E) v
  rw [← inclusion_Y F V a j ⟨v, hv⟩, nerveBase_apply F V]
  intro he
  obtain ⟨W, u, w, hw⟩ := (inclusion_eq_iff F V V a _ _).mp he
  rw [transition_Y] at hw
  exact coefficient_Y_ne_stageBase F W a j _ x (hw.trans
    (envelopeMap_stageBase F (𝟙 E) V W (fun _ hy => leOfHom w hy) (𝟙 a) x))

/-- The filtered colimit retains the slot and the label of each moving
coordinate of a nonzero smooth algebra, including elements of the base. -/
theorem nerveY_eq_iff (E : (smoothAlgebras R).FullSubcategory) [Nontrivial E.obj]
    (a : SimplexCategory) (j k : Fin (a.len + 1)) (v w : E.obj) :
    nerveY F E a j v = nerveY F E a k w ↔ j = k ∧ v = w := by
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨V, hv⟩ := exists_label F (E := E) v
  obtain ⟨W, hw⟩ := exists_label F (E := E) w
  rw [← inclusion_Y F V a j ⟨v, hv⟩, ← inclusion_Y F W a k ⟨w, hw⟩] at he
  obtain ⟨Z, u, t, hz⟩ := (inclusion_eq_iff F V W a _ _).mp he
  rw [transition_Y, transition_Y] at hz
  obtain ⟨hjk, hvw⟩ := (coefficient_Y_eq_iff F Z a j k _ _).mp hz
  exact ⟨hjk, congrArg Subtype.val hvw⟩

end Masullo.ADII.Scholze.RelativeNerve
