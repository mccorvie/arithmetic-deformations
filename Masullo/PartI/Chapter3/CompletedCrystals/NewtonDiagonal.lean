module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEquivalence
import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonal_Imports

/-! Étale base change of the polynomial diagonal and its integral Newton coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame
open CategoryTheory Limits Opposite Masullo.ADII.Affine
open scoped Simplicial
local notation "Shape" => SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
variable (F : Frame)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The polynomial coordinate chart carries precisely
the finite set of coordinate variables as labels. -/
theorem polynomial_labels (e : ℕ) :
    smoothRings (CommRingCat.of (MvPolynomial (Fin e) ℤ)) ∧
    Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e)) ∈
      generatingSets (CommRingCat.of (MvPolynomial (Fin e) ℤ)) := by
  refine ⟨?_, ?_⟩
  · show Algebra.Smooth ℤ (MvPolynomial (Fin e) ℤ)
    infer_instance
  · show Algebra.adjoin ℤ ((Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e)) :
      Finset (MvPolynomial (Fin e) ℤ)) : Set (MvPolynomial (Fin e) ℤ)) = ⊤
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact MvPolynomial.adjoin_range_X

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. The polynomial diagonal at a simplex
and two precisions is the corresponding §8.1 ring. -/
@[expose] def polynomialStage (e : ℕ) (t : Shape) : Stage :=
  ⟨⟨_, (polynomial_labels e).1⟩, ⟨_, (polynomial_labels e).2⟩, t.1, t.2.1.unop, t.2.2.unop⟩

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. The polynomial generator at an endpoint. -/
def polyX (e : ℕ) (t : Shape) (j : Fin (t.1.len+1)) (i : Fin e) : (polynomialStage e t).ring :=
  (polynomialStage e t).variableAt j ⟨MvPolynomial.X i, by
    change MvPolynomial.X i ∈ Finset.univ.image (MvPolynomial.X (R := ℤ))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Polynomial transitions vary the simplex and
both precisions with the labels fixed. -/
@[expose] def polySubst (e : ℕ) {t u : Shape} (f : t ⟶ u) :
    (polynomialStage e t).Substitution (polynomialStage e u) :=
  ⟨𝟙 _, fun _ hx => hx, f.1, leOfHom f.2.1.unop, leOfHom f.2.2.unop⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The prescribed finite polynomial maps form a diagram. -/
theorem poly_functorial (e : ℕ) :
    (∀ t : Shape, (polySubst e (𝟙 t)).map = 𝟙 _) ∧
    ∀ {t u v : Shape} (f : t ⟶ u) (g : u ⟶ v),
      (polySubst e (f ≫ g)).map = (polySubst e f).map ≫ (polySubst e g).map := by
  refine ⟨fun t => ?_, fun {t u v} f g => ?_⟩
  · ext x
    obtain ⟨z, rfl⟩ := (polynomialStage e t).projection_surjective x
    rw [Stage.Substitution.map_projection]
    erw [stageMap_id]
    have hθ : (finiteCech (stage (polynomialStage e t).A (polynomialStage e t).V)).map
        (polySubst e (𝟙 t)).θ = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    rw [hθ]
    rfl
  · ext x
    obtain ⟨z, rfl⟩ := (polynomialStage e t).projection_surjective x
    rw [CommAlgCat.hom_comp]
    erw [AlgHom.comp_apply]
    rw [Stage.Substitution.map_projection,
      Stage.Substitution.map_projection, Stage.Substitution.map_projection]
    erw [stageMap_id]
    have hθ : (finiteCech (stage (polynomialStage e v).A (polynomialStage e v).V)).map
        (polySubst e (f ≫ g)).θ = (finiteCech (stage (polynomialStage e v).A (polynomialStage e v).V)).map
        (polySubst e f).θ ≫ (finiteCech (stage (polynomialStage e v).A (polynomialStage e v).V)).map
        (polySubst e g).θ := CategoryTheory.Functor.map_comp _ _ _
    rw [hθ]
    rfl

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The full polynomial diagram used for the étale base change. -/
@[expose] def polynomialDiagram (e : ℕ) : Shape ⥤ CommRingCat.{0} :=
  let B : Shape ⥤ CommAlgCat.{0} Sh :=
    { obj := fun t => (polynomialStage e t).algebra
      map := fun f => (polySubst e f).map
      map_id := (poly_functorial e).1
      map_comp := (poly_functorial e).2 }
  B ⋙ forget₂ _ CommRingCat

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. At every finite precision the framed ring
is the pushout along the first polynomial endpoint. All étale endpoints lift
the same residue, take parameters to the indicated variables, and commute
with substitutions including those moving the first endpoint. -/
structure Diagonal (F : Frame) where
  B : Shape ⥤ CommRingCat.{0}
  polynomial : polynomialDiagram F.dim ⟶ B
  endpoint (t : Shape) (j : Fin (t.1.len+1)) : PowerSeries F.R.obj →+* B.obj t
  residue (t : Shape) : B.obj t →+* F.R.obj
  residue_poly (t) (z) : residue t (polynomial.app t z) = F.coord ((polynomialStage F.dim t).augmentation z)
  residue_endpoint (t j z) : residue t (endpoint t j z) = PowerSeries.constantCoeff z
  parameter (t j) : endpoint t j PowerSeries.X = polynomial.app t
    (algebraMap Sh (polynomialStage F.dim t).algebra (algebraMap S Sh h))
  coordinate (t j i) : endpoint t j (F.x i) = polynomial.app t (polyX F.dim t j i)
  natural {t u : Shape} (f : t ⟶ u) (j z) :
    B.map f (endpoint t j z) = endpoint u (f.1.toOrderHom j) z
  pushout (t) : IsPushout (CommRingCat.ofHom F.coord)
    (CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _) (polyX F.dim t 0)))
    (CommRingCat.ofHom ((endpoint t 0).comp PowerSeries.C)) (polynomial.app t)

section

private theorem stage_parameter_pow (t : Stage) :
    (algebraMap Sh t.algebra (algebraMap S Sh h)) ^ t.m.val = 0 := by
  let c := CompletionPair.localPolynomial t.presentation.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD t.presentation.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  have hbase : Y.completedBaseMap (algebraMap S Sh h) = parameter Y.HLimit := by
    have hmap := AdicCompletion.mapₐ_of (I := Ideal.span {h})
      (I' := Ideal.span {parameter (t.presentation.toAmbient.Bf t.presentation.J)})
      (((algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J)).comp
        (algebraMap S _)).toIntAlgHom)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _)))) h
    exact congrArg Y.HSystem.of (hmap.trans ((toCompletion _).commutes _))
  have h1 : algebraMap Sh t.algebra (algebraMap S Sh h) =
      Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m.val, t.n.val))
        (parameter (t.presentation.toAmbient.Bf t.presentation.J)) := by
    change (c.mixedEquiv (Y.completedBaseMap (algebraMap S Sh h))).val (t.m.val, t.n.val) = _
    rw [hbase]
    exact congrArg (fun w : t.orderRing.mixedLimit => w.val (t.m.val, t.n.val))
      (c.mixedEquiv.commutes _)
  rw [h1]
  exact (map_pow (Ideal.Quotient.mk _) _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_left (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)))

end

section DiagHelpers

private theorem diagPsEval_exists {R C : Type} [CommRing R] [CommRing C] (φ : R →+* C) (ε : C)
    (hε : IsNilpotent ε) :
    ∃ g : PowerSeries R →+* C, g PowerSeries.X = ε ∧ ∀ r, g (PowerSeries.C r) = φ r := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace C := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : DiscreteTopology C := ⟨rfl⟩
  exact ⟨PowerSeries.eval₂Hom (φ := φ) continuous_of_discreteTopology hε.isTopologicallyNilpotent,
    by rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X],
    fun r => by rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]⟩

/-- Evaluation of power series at a nilpotent element. -/
private noncomputable def diagPsEval {R C : Type} [CommRing R] [CommRing C] (φ : R →+* C) (ε : C)
    (hε : IsNilpotent ε) : PowerSeries R →+* C :=
  (diagPsEval_exists φ ε hε).choose

private theorem diagPsEval_X {R C : Type} [CommRing R] [CommRing C] (φ : R →+* C) (ε : C)
    (hε : IsNilpotent ε) : diagPsEval φ ε hε PowerSeries.X = ε :=
  (diagPsEval_exists φ ε hε).choose_spec.1

private theorem diagPsEval_C {R C : Type} [CommRing R] [CommRing C] (φ : R →+* C) (ε : C)
    (hε : IsNilpotent ε) (r : R) : diagPsEval φ ε hε (PowerSeries.C r) = φ r :=
  (diagPsEval_exists φ ε hε).choose_spec.2 r

/-- Ring maps out of power series sending `X` to a nilpotent are determined by
the constants and the image of `X`. -/
private theorem diagPs_ext {R C : Type} [CommRing R] [CommRing C] (g₁ g₂ : PowerSeries R →+* C)
    (hX : g₁ PowerSeries.X = g₂ PowerSeries.X) (hn : IsNilpotent (g₁ PowerSeries.X))
    (hC : ∀ r, g₁ (PowerSeries.C r) = g₂ (PowerSeries.C r)) : g₁ = g₂ := by
  obtain ⟨N, hN⟩ := hn
  have hpoly : g₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      g₂.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, hX]
  ext f
  obtain ⟨b, hb⟩ : (PowerSeries.X : PowerSeries R) ^ N ∣
      f - (PowerSeries.trunc N f : PowerSeries R) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp only [hm, ↓reduceIte, sub_self]
  have hf : f = (PowerSeries.trunc N f : PowerSeries R) + PowerSeries.X ^ N * b := by
    rw [← hb]; ring
  have ht := RingHom.congr_fun hpoly (PowerSeries.trunc N f)
  simp only [RingHom.coe_comp, Function.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply] at ht
  have hN' : g₂ PowerSeries.X ^ N = 0 := hX ▸ hN
  rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hN, hN', ht, zero_mul, zero_mul]

/-- Ring maps out of an integral polynomial ring agree once they agree on variables. -/
private theorem diagMv_ext {σ C : Type} [CommRing C] {f g : MvPolynomial σ ℤ →+* C}
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun r =>
    RingHom.congr_fun (Subsingleton.elim (f.comp MvPolynomial.C) (g.comp MvPolynomial.C)) r) hX

/-- Existence and uniqueness of étale lifts across a nilpotent ideal. -/
private theorem diagEtaleLift {A R C : Type} [CommRing A] [CommRing R] [CommRing C]
    (c : A →+* R) (hc : c.Etale) (I : Ideal C) (hI : IsNilpotent I) (a : A →+* C)
    (φ₀ : R →+* C) (h₀ : ∀ b, φ₀ (c b) - a b ∈ I) :
    ∃! φ : R →+* C, φ.comp c = a ∧ ∀ r, φ r - φ₀ r ∈ I := by
  algebraize [c]
  let _ : Algebra A C := a.toAlgebra
  let g : R →ₐ[A] C ⧸ I :=
    { (Ideal.Quotient.mk I).comp φ₀ with
      commutes' := fun b => by
        change Ideal.Quotient.mk I (φ₀ (c b)) = Ideal.Quotient.mk I (a b)
        rw [Ideal.Quotient.eq]
        exact h₀ b }
  let L := Algebra.FormallySmooth.lift I hI g
  refine ⟨L.toRingHom, ⟨RingHom.ext fun b => L.commutes b, fun r => ?_⟩, ?_⟩
  · rw [← Ideal.Quotient.eq]
    exact Algebra.FormallySmooth.mk_lift I hI g r
  · rintro φ ⟨hφc, hφ⟩
    let Φ : R →ₐ[A] C := { φ with commutes' := fun b => RingHom.congr_fun hφc b }
    have : Φ = L := Algebra.FormallyUnramified.ext I hI (fun r => by
      rw [Algebra.FormallySmooth.mk_lift]
      change Ideal.Quotient.mk I (φ r) = Ideal.Quotient.mk I (φ₀ r)
      rw [Ideal.Quotient.eq]
      exact hφ r)
    exact RingHom.ext fun r => AlgHom.congr_fun this r

end DiagHelpers

section DiagConstruction
/-- The first-endpoint polynomial chart of the diagonal. -/
private noncomputable def diagEv (t : Shape) (k : Fin (t.1.len+1)) :
    MvPolynomial (Fin F.dim) ℤ →+* (polynomialStage F.dim t).ring :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (polyX F.dim t k)

/-- The base change of the polynomial stage along the étale chart. -/
private noncomputable def diagObj (t : Shape) : CommRingCat.{0} :=
  pushout (CommRingCat.ofHom F.coord)
    (CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _) (polyX F.dim t 0)) :
      CommRingCat.of (MvPolynomial (Fin F.dim) ℤ) ⟶ (polynomialDiagram F.dim).obj t)

private noncomputable def diagInl (t : Shape) : F.R.obj ⟶ diagObj F t := pushout.inl _ _
private noncomputable def diagInr (t : Shape) : (polynomialDiagram F.dim).obj t ⟶ diagObj F t :=
  pushout.inr _ _

/-- The polynomial leg as a ring map out of the stage ring. -/
private noncomputable def diagP (t : Shape) : (polynomialStage F.dim t).ring →+* diagObj F t :=
  (diagInr F t).hom

private theorem diagInl_coord (t : Shape) (b : MvPolynomial (Fin F.dim) ℤ) :
    (diagInl F t).hom (F.coord b) = diagP F t (diagEv F t 0 b) :=
  CategoryTheory.congr_fun (pushout.condition (f := CommRingCat.ofHom F.coord)
    (g := (CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _) (polyX F.dim t 0)) :
      CommRingCat.of (MvPolynomial (Fin F.dim) ℤ) ⟶ (polynomialDiagram F.dim).obj t))) b

/-- The endpoint differences generate a nilpotent ideal. -/
private noncomputable def diagIdeal (t : Shape) : Ideal (diagObj F t) :=
  Ideal.span (Set.range fun p : Fin (t.1.len+1) × Fin F.dim =>
    diagP F t (polyX F.dim t p.1 p.2 - polyX F.dim t 0 p.2))

/-- The augmentation of a polynomial stage, valued in the polynomial ring. -/
private noncomputable def diagAug (t : Shape) :
    (polynomialStage F.dim t).ring →+* MvPolynomial (Fin F.dim) ℤ :=
  (polynomialStage F.dim t).augmentation

private theorem diag_aug_polyX (t : Shape) (k : Fin (t.1.len+1)) (i : Fin F.dim) :
    diagAug F t (polyX F.dim t k i) = MvPolynomial.X i :=
  Stage.augmentation_variable _ _ _

private theorem polyX_sub_nilpotent (t : Shape) (k : Fin (t.1.len+1)) (i : Fin F.dim) :
    IsNilpotent (polyX F.dim t k i - polyX F.dim t 0 i) := by
  refine ⟨_, (polynomialStage F.dim t).ker_pow _ ?_⟩
  exact (RingHom.sub_mem_ker_iff _).mpr ((diag_aug_polyX F t k i).trans (diag_aug_polyX F t 0 i).symm)

private theorem diagIdeal_nilpotent (t : Shape) : IsNilpotent (diagIdeal F t) := by
  refine (Ideal.FG.isNilpotent_iff_le_nilradical ⟨(Set.finite_range _).toFinset, by
    rw [Set.Finite.coe_toFinset]; rfl⟩).mpr ?_
  rw [diagIdeal, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  exact (polyX_sub_nilpotent F t p.1 p.2).map _

private theorem diagEv_sub_mem (t : Shape) (k : Fin (t.1.len+1)) (b : MvPolynomial (Fin F.dim) ℤ) :
    diagP F t (diagEv F t 0 b) - diagP F t (diagEv F t k b) ∈ diagIdeal F t := by
  rw [← Ideal.Quotient.eq]
  have := diagMv_ext (f := (Ideal.Quotient.mk (diagIdeal F t)).comp ((diagP F t).comp (diagEv F t 0)))
    (g := (Ideal.Quotient.mk (diagIdeal F t)).comp ((diagP F t).comp (diagEv F t k)))
    (fun i => by
      change Ideal.Quotient.mk _ (diagP F t (MvPolynomial.eval₂Hom _ (polyX F.dim t 0)
        (MvPolynomial.X i))) = Ideal.Quotient.mk _ (diagP F t (MvPolynomial.eval₂Hom _
          (polyX F.dim t k) (MvPolynomial.X i)))
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', Ideal.Quotient.eq, ← map_sub,
        ← neg_sub, map_neg]
      exact neg_mem (Ideal.subset_span ⟨(k, i), rfl⟩))
  exact RingHom.congr_fun this b

private theorem diagLift_exists (t : Shape) (k : Fin (t.1.len+1)) :
    ∃! φ : F.R.obj →+* diagObj F t, φ.comp F.coord = (diagP F t).comp (diagEv F t k) ∧
      ∀ r, φ r - (diagInl F t).hom r ∈ diagIdeal F t :=
  diagEtaleLift F.coord F.etale _ (diagIdeal_nilpotent F t) _ _ (fun b => by
    rw [diagInl_coord]; exact diagEv_sub_mem F t k b)

/-- The étale lift of the chart at the endpoint `k`. -/
private noncomputable def diagLift (t : Shape) (k : Fin (t.1.len+1)) : F.R.obj →+* diagObj F t :=
  (diagLift_exists F t k).exists.choose

private theorem diagLift_coord (t : Shape) (k : Fin (t.1.len+1)) (b) :
    diagLift F t k (F.coord b) = diagP F t (diagEv F t k b) :=
  RingHom.congr_fun (diagLift_exists F t k).exists.choose_spec.1 b

private theorem diagLift_sub_mem (t : Shape) (k : Fin (t.1.len+1)) (r) :
    diagLift F t k r - (diagInl F t).hom r ∈ diagIdeal F t :=
  (diagLift_exists F t k).exists.choose_spec.2 r

private theorem diagLift_zero (t : Shape) : diagLift F t 0 = (diagInl F t).hom :=
  (diagLift_exists F t 0).unique ⟨RingHom.ext fun b => diagLift_coord F t 0 b,
    diagLift_sub_mem F t 0⟩ ⟨RingHom.ext fun b => diagInl_coord F t b, fun r => by
      rw [sub_self]; exact zero_mem _⟩

/-- The polynomial transition as a ring map of stage rings. -/
private noncomputable def diagSub {t u : Shape} (f : t ⟶ u) :
    (polynomialStage F.dim t).ring →+* (polynomialStage F.dim u).ring :=
  ((polynomialDiagram F.dim).map f).hom

private theorem diagSub_polyX {t u : Shape} (f : t ⟶ u) (j : Fin (t.1.len+1)) (i : Fin F.dim) :
    diagSub F f (polyX F.dim t j i) = polyX F.dim u (f.1.toOrderHom j) i :=
  Stage.Substitution.map_variable (polySubst F.dim f) j _

private theorem diagSub_ev {t u : Shape} (f : t ⟶ u) (j : Fin (t.1.len+1)) :
    (diagSub F f).comp (diagEv F t j) = diagEv F u (f.1.toOrderHom j) :=
  diagMv_ext fun i => by
    rw [RingHom.comp_apply, diagEv, diagEv, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      diagSub_polyX]

/-- The parameter of a polynomial stage. -/
private noncomputable def diagEps (t : Shape) : (polynomialStage F.dim t).ring :=
  algebraMap Sh (polynomialStage F.dim t).algebra (algebraMap S Sh h)

private theorem diagSub_eps {t u : Shape} (f : t ⟶ u) : diagSub F f (diagEps F t) = diagEps F u :=
  ((polySubst F.dim f).map.hom.commutes _)

private theorem diagEps_nilpotent (t : Shape) : IsNilpotent (diagEps F t) :=
  ⟨_, stage_parameter_pow (polynomialStage F.dim t)⟩

/-- The transition of base changes: the first endpoint goes to the lifted chart
at its image endpoint. -/
private noncomputable def diagMap {t u : Shape} (f : t ⟶ u) : diagObj F t ⟶ diagObj F u :=
  pushout.desc (CommRingCat.ofHom (diagLift F u (f.1.toOrderHom 0)))
    ((polynomialDiagram F.dim).map f ≫ diagInr F u) (CommRingCat.hom_ext (RingHom.ext fun b => by
      change diagLift F u _ (F.coord b) = diagP F u (diagSub F f (diagEv F t 0 b))
      rw [diagLift_coord, ← RingHom.comp_apply (diagSub F f), diagSub_ev]))

private theorem diagMap_inl {t u : Shape} (f : t ⟶ u) (r : F.R.obj) :
    (diagMap F f).hom ((diagInl F t).hom r) = diagLift F u (f.1.toOrderHom 0) r :=
  CategoryTheory.congr_fun (pushout.inl_desc _ _ _) r

private theorem diagMap_P {t u : Shape} (f : t ⟶ u) (x : (polynomialStage F.dim t).ring) :
    (diagMap F f).hom (diagP F t x) = diagP F u (diagSub F f x) :=
  CategoryTheory.congr_fun (pushout.inr_desc _ _ _) x

private theorem diagMap_ideal {t u : Shape} (f : t ⟶ u) :
    diagIdeal F t ≤ (diagIdeal F u).comap (diagMap F f).hom := by
  rw [diagIdeal, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, diagMap_P, map_sub, diagSub_polyX, diagSub_polyX,
    map_sub, ← sub_sub_sub_cancel_right _ _ (diagP F u (polyX F.dim u 0 p.2)), ← map_sub, ← map_sub]
  exact sub_mem (Ideal.subset_span ⟨(_, p.2), rfl⟩) (Ideal.subset_span ⟨(_, p.2), rfl⟩)

private theorem diagLift_natural {t u : Shape} (f : t ⟶ u) (j : Fin (t.1.len+1)) :
    (diagMap F f).hom.comp (diagLift F t j) = diagLift F u (f.1.toOrderHom j) :=
  (diagLift_exists F u _).unique
    ⟨RingHom.ext fun b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, diagLift_coord, diagMap_P,
        ← RingHom.comp_apply (diagSub F f), diagSub_ev, RingHom.comp_apply],
     fun r => by
      have h1 := diagMap_ideal F f (diagLift_sub_mem F t j r)
      rw [Ideal.mem_comap, map_sub, diagMap_inl] at h1
      rw [RingHom.comp_apply, ← sub_add_sub_cancel _ (diagLift F u (f.1.toOrderHom 0) r)]
      exact add_mem h1 (diagLift_sub_mem F u _ r)⟩
    ⟨RingHom.ext fun b => diagLift_coord F u _ b, diagLift_sub_mem F u _⟩

private theorem diagSub_id (t : Shape) (x : (polynomialStage F.dim t).ring) :
    diagSub F (𝟙 t) x = x :=
  CategoryTheory.congr_fun ((polynomialDiagram F.dim).map_id t) x

private theorem diagSub_comp {t u w : Shape} (f : t ⟶ u) (g : u ⟶ w)
    (x : (polynomialStage F.dim t).ring) : diagSub F (f ≫ g) x = diagSub F g (diagSub F f x) :=
  CategoryTheory.congr_fun ((polynomialDiagram F.dim).map_comp f g) x

private theorem diagMap_id (t : Shape) : diagMap F (𝟙 t) = 𝟙 _ := by
  apply pushout.hom_ext
  · refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    have h0 : (𝟙 t : t ⟶ t).1.toOrderHom 0 = 0 := rfl
    change (diagMap F (𝟙 t)).hom ((diagInl F t).hom r) = (diagInl F t).hom r
    rw [diagMap_inl, h0, diagLift_zero]
  · refine CommRingCat.hom_ext (RingHom.ext fun (x : (polynomialStage F.dim t).ring) => ?_)
    change (diagMap F (𝟙 t)).hom (diagP F t x) = diagP F t x
    rw [diagMap_P, diagSub_id]

private theorem diagMap_comp {t u w : Shape} (f : t ⟶ u) (g : u ⟶ w) :
    diagMap F (f ≫ g) = diagMap F f ≫ diagMap F g := by
  apply pushout.hom_ext
  · refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    have h0 : (f ≫ g).1.toOrderHom 0 = g.1.toOrderHom (f.1.toOrderHom 0) := rfl
    change (diagMap F (f ≫ g)).hom ((diagInl F t).hom r) =
      (diagMap F g).hom ((diagMap F f).hom ((diagInl F t).hom r))
    rw [diagMap_inl, diagMap_inl, h0, ← RingHom.comp_apply, diagLift_natural]
  · refine CommRingCat.hom_ext (RingHom.ext fun (x : (polynomialStage F.dim t).ring) => ?_)
    change (diagMap F (f ≫ g)).hom (diagP F t x) = (diagMap F g).hom ((diagMap F f).hom (diagP F t x))
    rw [diagMap_P, diagMap_P, diagMap_P, diagSub_comp]

/-- The diagram of base changes. -/
private noncomputable def diagFunctor : Shape ⥤ CommRingCat.{0} where
  obj := diagObj F
  map := diagMap F
  map_id := diagMap_id F
  map_comp := diagMap_comp F

/-- The residue of a base change: identity on the chart, augmentation on the stage. -/
private noncomputable def diagResidue (t : Shape) : diagObj F t ⟶ F.R.obj :=
  pushout.desc (𝟙 _) (CommRingCat.ofHom (F.coord.comp (diagAug F t)))
    (CommRingCat.hom_ext (diagMv_ext fun i => by
      change F.coord (MvPolynomial.X i) =
        F.coord (diagAug F t (diagEv F t 0 (MvPolynomial.X i)))
      rw [diagEv, MvPolynomial.eval₂Hom_X', diag_aug_polyX]))

private theorem diagResidue_inl (t : Shape) (r : F.R.obj) :
    (diagResidue F t).hom ((diagInl F t).hom r) = r :=
  CategoryTheory.congr_fun (pushout.inl_desc _ _ _) r

private theorem diagResidue_P (t : Shape) (x : (polynomialStage F.dim t).ring) :
    (diagResidue F t).hom (diagP F t x) = F.coord (diagAug F t x) :=
  CategoryTheory.congr_fun (pushout.inr_desc _ _ _) x

private theorem diagResidue_ideal (t : Shape) :
    diagIdeal F t ≤ RingHom.ker (diagResidue F t).hom := by
  rw [diagIdeal, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, diagResidue_P, map_sub, diag_aug_polyX, diag_aug_polyX,
    sub_self, map_zero]

private theorem diagResidue_lift (t : Shape) (j : Fin (t.1.len+1)) (r : F.R.obj) :
    (diagResidue F t).hom (diagLift F t j r) = r := by
  have h := diagResidue_ideal F t (diagLift_sub_mem F t j r)
  rw [RingHom.mem_ker, map_sub, diagResidue_inl, sub_eq_zero] at h
  exact h

private theorem diag_aug_eps (t : Shape) :
    diagAug F t (diagEps F t) = 0 := by
  have h : IsNilpotent (diagAug F t (diagEps F t)) :=
    (diagEps_nilpotent F t).map _
  exact h.eq_zero

private theorem diagPEps_nilpotent (t : Shape) : IsNilpotent (diagP F t (diagEps F t)) :=
  (diagEps_nilpotent F t).map _

/-- The endpoint evaluations of the base change. -/
private noncomputable def diagEndpoint (t : Shape) (j : Fin (t.1.len+1)) :
    PowerSeries F.R.obj →+* diagObj F t :=
  diagPsEval (diagLift F t j) (diagP F t (diagEps F t)) (diagPEps_nilpotent F t)

private noncomputable def diagonal : Diagonal F where
  B := diagFunctor F
  polynomial := { app := diagInr F, naturality := fun _ _ f => (pushout.inr_desc _ _ _).symm }
  endpoint := diagEndpoint F
  residue t := (diagResidue F t).hom
  residue_poly t z := diagResidue_P F t z
  residue_endpoint t j z := by
    have := diagPs_ext ((diagResidue F t).hom.comp (diagEndpoint F t j)) PowerSeries.constantCoeff
      (by rw [RingHom.comp_apply, diagEndpoint, diagPsEval_X, diagResidue_P, diag_aug_eps,
        map_zero, PowerSeries.constantCoeff_X])
      (by rw [RingHom.comp_apply, diagEndpoint, diagPsEval_X, diagResidue_P, diag_aug_eps,
        map_zero]; exact IsNilpotent.zero)
      (fun r => by rw [RingHom.comp_apply, diagEndpoint, diagPsEval_C, diagResidue_lift,
        PowerSeries.constantCoeff_C])
    exact RingHom.congr_fun this z
  parameter t j := diagPsEval_X _ _ _
  coordinate t j i := by
    change diagEndpoint F t j (F.x i) = diagP F t (polyX F.dim t j i)
    rw [Frame.x_def, diagEndpoint, diagPsEval_C, diagLift_coord, diagEv, MvPolynomial.eval₂Hom_X']
  natural {t u} f j z := by
    have := diagPs_ext ((diagMap F f).hom.comp (diagEndpoint F t j))
      (diagEndpoint F u (f.1.toOrderHom j))
      (by rw [RingHom.comp_apply, diagEndpoint, diagEndpoint, diagPsEval_X, diagPsEval_X,
        diagMap_P, diagSub_eps])
      (by rw [RingHom.comp_apply, diagEndpoint, diagPsEval_X]
          exact (diagPEps_nilpotent F t).map _)
      (fun r => by rw [RingHom.comp_apply, diagEndpoint, diagEndpoint, diagPsEval_C,
        diagPsEval_C, ← RingHom.comp_apply, diagLift_natural])
    exact RingHom.congr_fun this z
  pushout t := by
    have h : (CommRingCat.ofHom ((diagEndpoint F t 0).comp PowerSeries.C) :
        F.R.obj ⟶ (diagFunctor F).obj t) = diagInl F t := by
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      change diagEndpoint F t 0 (PowerSeries.C r) = (diagInl F t).hom r
      rw [diagEndpoint, diagPsEval_C, diagLift_zero]
    have key : IsPushout (CommRingCat.ofHom F.coord)
        (CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _) (polyX F.dim t 0)) :
          CommRingCat.of (MvPolynomial (Fin F.dim) ℤ) ⟶ (polynomialDiagram F.dim).obj t)
        (diagInl F t) (diagInr F t) := IsPushout.of_hasPushout _ _
    exact h ▸ key

end DiagConstruction

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The base changes and all lifted simplex maps exist together. -/
theorem exists_diagonal : Nonempty (Diagonal F) := ⟨diagonal F⟩

variable {F} (D : Diagonal F)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Fixing the parameter precision leaves the
inverse system in the factorial precision. -/
@[expose] def tower (a : SimplexCategory) (s : ℕ+) : (ℕ+)ᵒᵖ ⥤ CommRingCat.{0} :=
  ((Functor.const _).obj a).prod' (((Functor.const _).obj (op s)).prod' (𝟭 _)) ⋙ D.B

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The residue of a completed section at a specified
factorial precision belongs to the finite framed diagonal at those indices. -/
@[expose] def residueAt (a : SimplexCategory) (s n : ℕ+) :
    (limit (tower D a s) : CommRingCat) →+* D.B.obj (a, op s, op n) :=
  (limit.π (tower D a s) (op n)).hom

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. Newton monomials are characterized across
all factorial levels by clearing their q-factorial denominators. There is one
independent multi-index for each endpoint after the first. -/
theorem exists_gamma (a : SimplexCategory) (s : ℕ+) (ν : Fin a.len → Fin F.dim → ℕ) :
    ∃! z : (limit (tower D a s) : CommRingCat), ∀ n : ℕ+,
      let t : Shape := (a, op s, op n)
      let q := D.endpoint t 0 (1 + PowerSeries.X)
      let c := fun p : S => (D.polynomial.app t)
        (algebraMap Sh (polynomialStage F.dim t).algebra (algebraMap S Sh p))
      (∏ j, ∏ i, c (d (ν j i))) * (residueAt D a s n z) =
        ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
          (D.endpoint t j.succ (F.x i) - q ^ k * D.endpoint t 0 (F.x i)) := by sorry

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. The integral Newton element in the factorial completion. -/
def gamma (a : SimplexCategory) (s : ℕ+) (ν : Fin a.len → Fin F.dim → ℕ) :=
  (exists_gamma D a s ν).exists.choose

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. Clearing denominators recovers the
printed Newton numerator on each finite diagonal, also when ν is zero. -/
theorem gamma_spec (a : SimplexCategory) (s n : ℕ+) (ν : Fin a.len → Fin F.dim → ℕ) :
    let t : Shape := (a, op s, op n)
    let q := D.endpoint t 0 (1 + PowerSeries.X)
    let c := fun p : S => D.polynomial.app t
      (algebraMap Sh (polynomialStage F.dim t).algebra (algebraMap S Sh p))
    (∏ j, ∏ i, c (d (ν j i))) * residueAt D a s n (gamma D a s ν) =
      ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
        (D.endpoint t j.succ (F.x i) - q ^ k * D.endpoint t 0 (F.x i)) :=
  (exists_gamma D a s ν).exists.choose_spec n

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The coefficient ring Aₛ is the power series
ring modulo the sth power of its parameter. -/
@[expose] def truncation (F : Frame) (s : ℕ+) : CommRingCat :=
  CommRingCat.of (PowerSeries F.R.obj ⧸ Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ s.val})

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Endpoint evaluation factors through Aₛ at precision s. -/
theorem exists_truncatedEndpoint (t : Shape) (j : Fin (t.1.len+1)) :
    ∃! f : truncation F t.2.1.unop →+* D.B.obj t,
      ∀ z, f (Ideal.Quotient.mk _ z) = D.endpoint t j z := by
  have hz : ∀ z ∈ Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ t.2.1.unop.val},
      D.endpoint t j z = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul, map_pow, D.parameter]
    have h2 := (map_pow (D.polynomial.app t).hom
      (algebraMap Sh (polynomialStage F.dim t).algebra (algebraMap S Sh h)) t.2.1.unop.val).symm.trans
      ((congrArg (D.polynomial.app t).hom (stage_parameter_pow (polynomialStage F.dim t))).trans
        (map_zero _))
    exact (congrArg (_ * ·) h2).trans (mul_zero _)
  refine ⟨Ideal.Quotient.lift _ (D.endpoint t j) hz, fun z => Ideal.Quotient.lift_mk _ _ _,
    fun g hg => Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)⟩
  exact (hg z).trans (Ideal.Quotient.lift_mk (Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^
    t.2.1.unop.val}) (D.endpoint t j) hz).symm

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Finite-precision endpoint coefficient map. -/
def truncatedEndpoint (t : Shape) (j : Fin (t.1.len+1)) := (exists_truncatedEndpoint D t j).exists.choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The truncated endpoint sends the class of a
power series to its value at that endpoint. -/
theorem truncatedEndpoint_mk (t : Shape) (j : Fin (t.1.len+1)) (z : PowerSeries F.R.obj) :
    truncatedEndpoint D t j (Ideal.Quotient.mk _ z) = D.endpoint t j z :=
  (exists_truncatedEndpoint D t j).exists.choose_spec z

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Coefficients are divisible by every positive
integer away from a finite set which may depend on that integer. -/
@[expose] def Restricted {ι : Type*} {R : Type*} [CommRing R] (c : ι → R) : Prop :=
  ∀ k : ℕ+, {i | ¬ (k.val : R) ∣ c i}.Finite

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Unordered finite partial sums give the
prescribed section eventually in every finite factorial quotient. -/
@[expose] def Expands (a : SimplexCategory) (s : ℕ+) (z : (limit (tower D a s) : CommRingCat))
    (c : (Fin a.len → Fin F.dim → ℕ) → truncation F s) : Prop :=
  ∀ n : ℕ+, let t : Shape := (a, op s, op n)
    ∃ L : Finset (Fin a.len → Fin F.dim → ℕ), ∀ K, L ⊆ K →
      ∑ ν ∈ K, truncatedEndpoint D t 0 (c ν) *
        (residueAt D a s n (gamma D a s ν)) = residueAt D a s n z

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Each section has unique restricted coefficients. -/
theorem unique_expansion (a : SimplexCategory) (s : ℕ+) (z : (limit (tower D a s) : CommRingCat)) :
    ∃! c, Restricted c ∧ Expands D a s z c := by sorry

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Conversely every restricted coefficient
family sums to a unique section in the factorial completion. -/
theorem sum_exists (a : SimplexCategory) (s : ℕ+) (c : (Fin a.len → Fin F.dim → ℕ) → truncation F s)
    (hc : Restricted c) : ∃! z, Expands D a s z c := by sorry

section NewtonLine

private theorem nlw_rho_coeff {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R]
    [Algebra S R] (U : Presentation P R) (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (x : P) :
    (OrderRing.localB U poly).rho (algebraMap P (U.toAmbient.Bf U.J) x) = algebraMap P U.C x := by
  obtain ⟨e, he⟩ := U.localRho_factors poly
  change U.localRho poly (toCompletion _ (algebraMap P _ x)) = _
  rw [(toCompletion _).commutes, he]
  exact e.commutes x

private theorem nlw_projection_polynomial (t : Stage) (x) :
    t.projection (t.presentation.polynomial x) =
      Ideal.Quotient.mk _ (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J) x) :=
  congrArg (fun z : t.orderRing.mixedLimit => z.val (t.m.val, t.n.val))
    ((CompletionPair.localPolynomial t.presentation.toPresentation
      ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv.commutes x)

private theorem nlw_eps_sq : (Ideal.span {(DualNumber.eps : DualNumber ℤ)}) ^ 2 = 0 := by
  rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot.mpr rfl]
  rfl

private noncomputable def nlwDualRing : DividedPowerRing.{0} where
  carrier := DualNumber ℤ
  ideal := Ideal.span {DualNumber.eps}
  dividedPowers := @DividedPowers.OfSquareZero.dividedPowers _ _ _ (Classical.decPred _) nlw_eps_sq

private theorem nlwDualRing_pdFiltration_two :
    nlwDualRing.dividedPowers.pdFiltration 2 = ⊥ :=
  @DividedPowers.OfSquareZero.pdFiltration_eq_bot _ _ _ (Classical.decPred _) nlw_eps_sq 2 le_rfl

private def nlwDpMorphismOfBot (R : Type) [CommRing R] (C : DividedPowerRing.{0}) (g : R →+* C) :
    DividedPowers.DPMorphism (Crystalline.botDPRing R).dividedPowers C.dividedPowers where
  toRingHom := g
  ideal_comp := by
    change (⊥ : Ideal R).map g ≤ _
    rw [Ideal.map_bot]
    exact bot_le
  dpow_comp := by
    intro n a ha
    have ha0 : a = 0 := Ideal.mem_bot.mp ha
    subst ha0
    change C.dividedPowers.dpow n (g (0 : R)) =
      g ((Crystalline.botDPRing R).dividedPowers.dpow n (0 : R))
    rw [map_zero g]
    rcases eq_or_ne n 0 with rfl | hn
    · have h1 := (Crystalline.botDPRing R).dividedPowers.dpow_zero
        (zero_mem (Crystalline.botDPRing R).ideal)
      rw [DividedPowers.dpow_zero _ (zero_mem _)]
      exact (map_one g).symm.trans (congrArg (fun x : R => g x) h1.symm)
    · have h1 := (Crystalline.botDPRing R).dividedPowers.dpow_eval_zero hn
      rw [DividedPowers.dpow_eval_zero _ hn]
      exact (map_zero g).symm.trans (congrArg (fun x : R => g x) h1.symm)

private theorem nlw_envelope_lift {A : DividedPowerRing.{0}} {B : Type} [CommRing B] {f : A →+* B}
    {J : Ideal B} {hJ : A.ideal.map f ≤ J} (Env : Crystalline.DividedPowerEnvelope A f J hJ)
    (C : DividedPowerRing.{0}) (a : DividedPowers.DPMorphism A.dividedPowers C.dividedPowers)
    (g : Crystalline.IdealPair.Hom J C.ideal) (hg : g.toRingHom.comp f = a.toRingHom) :
    ∃ q : DividedPowers.DPMorphism Env.object.dividedPowers C.dividedPowers,
      q.toRingHom.comp Env.algebraMap.toRingHom = g.toRingHom := by
  have h := Env.homEquiv_apply C a
    ((Env.homEquiv C a).symm ⟨g, Crystalline.IdealPair.Hom.ext_toRingHom _ _ hg⟩)
  have h2 := congrArg Subtype.val ((Env.homEquiv C a).apply_symm_apply
    ⟨g, Crystalline.IdealPair.Hom.ext_toRingHom _ _ hg⟩)
  exact ⟨_, congrArg Crystalline.IdealPair.Hom.toRingHom (h.symm.trans h2)⟩

/-- The double diagonal of the line at unit parameter and factorial precision two. -/
private def nlwShape : Shape := (SimplexCategory.mk 1, op 1, op 2)

private noncomputable def nlwEquiv : MvPolynomial (Fin 1) ℤ ≃+* Polynomial ℤ :=
  (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv

private theorem nlwEquiv_X : nlwEquiv (MvPolynomial.X 0) = Polynomial.X := by
  change MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) (MvPolynomial.X 0) = Polynomial.X
  rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]

/-- On the double diagonal of the line the two endpoint variables differ. -/
private theorem nlw_polyX_ne : polyX 1 nlwShape 1 0 ≠ polyX 1 nlwShape 0 0 := by
  classical
  intro heq
  let t := polynomialStage 1 nlwShape
  let v : t.V.val := ⟨MvPolynomial.X 0, by
    change MvPolynomial.X 0 ∈ Finset.univ.image (MvPolynomial.X (R := ℤ))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  change t.variableAt 1 v = t.variableAt 0 v at heq
  obtain ⟨e, he⟩ := t.first_ring rfl
  have hvar (j : Fin (t.a.len + 1)) : t.variableAt j v = Ideal.Quotient.mk _
      (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J)
        (MvPolynomial.X (finProdFinEquiv (j, t.V.val.equivFin v)))) :=
    (t.variableAt_def j v).trans (nlw_projection_polynomial t _)
  have hrho (x) : t.orderRing.rho (algebraMap _ (t.presentation.toAmbient.Bf t.presentation.J) x) =
      algebraMap _ t.presentation.C x := nlw_rho_coeff t.presentation.toPresentation _ x
  rw [hvar, hvar] at heq
  have h1 := congrArg e heq
  rw [he, he, Ideal.Quotient.eq, hrho, hrho, ← map_sub] at h1
  let P := MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) S
  let g₀ : P →+* DualNumber ℤ := MvPolynomial.eval₂Hom
    ((algebraMap ℤ (DualNumber ℤ)).comp (Polynomial.evalRingHom 1))
    (fun s => if (finProdFinEquiv.symm s).1 = 0 then 0 else DualNumber.eps)
  have hg₀h : g₀ (algebraMap S P h) = 0 := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_evalRingHom, h,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  have hg₀X (j : Fin (t.a.len + 1)) (i' : Fin t.V.val.card) :
      g₀ (MvPolynomial.X (finProdFinEquiv (j, i'))) = if j = 0 then 0 else DualNumber.eps := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
    rw [MvPolynomial.eval₂_X, Equiv.symm_apply_apply]
  have h10 : (1 : Fin (t.a.len + 1)) ≠ 0 := by decide
  have hg₀d : g₀ (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
      MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))) =
        DualNumber.eps := by
    simp only [map_sub, hg₀X, h10, ↓reduceIte, sub_zero]
  let g : trunc (CommAlgCat.of P P) 1 →+* DualNumber ℤ :=
    Ideal.Quotient.lift _ g₀ (fun x hx => by
      rw [level, pow_one, Ideal.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_mul]
      change g₀ (algebraMap S P h) * _ = 0
      rw [hg₀h, zero_mul])
  have honly : t.V.val = {v.val} := by
    change Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin 1)) = {MvPolynomial.X 0}
    rw [Finset.univ_unique, Finset.image_singleton]
    rfl
  have hJ := (Stage.line_presentations t.A nlwEquiv t.V v nlwEquiv_X honly).2
  have hg : (t.presentation.J.map (algebraMap P (trunc (CommAlgCat.of P P) 1))).map g ≤
      nlwDualRing.ideal := by
    rw [Ideal.map_map]
    change (Ideal.map g₀ t.presentation.J) ≤ _
    have hJ' : t.presentation.J = Ideal.span
        {MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
          MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))} := hJ
    rw [hJ']
    refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    exact Ideal.mem_comap.mpr <| (congrArg (· ∈ Ideal.span {(DualNumber.eps : DualNumber ℤ)}) hg₀d).mpr
      (Ideal.mem_span_singleton_self _)
  obtain ⟨q, hq⟩ := nlw_envelope_lift t.presentation.specialEnvelope nlwDualRing
    (nlwDpMorphismOfBot (trunc (CommAlgCat.of P P) 1) nlwDualRing g)
    (Crystalline.IdealPair.Hom.ofRingHom g hg) rfl
  have hqI : q.toRingHom (algebraMap P t.presentation.C
      (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
        MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v)))) = 0 := by
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    rw [← hzx, smul_eq_mul]
    have hq2 : q.toRingHom z ∈ nlwDualRing.dividedPowers.pdFiltration 2 :=
      DividedPowers.IsDPMorphism.map_pdFiltration_le ⟨q.ideal_comp, q.dpow_comp⟩ 2
        (Ideal.mem_map_of_mem _ hz)
    rw [nlwDualRing_pdFiltration_two, Ideal.mem_bot] at hq2
    exact (map_mul q.toRingHom _ _).trans (by rw [hq2, mul_zero])
  have hval := RingHom.congr_fun hq (algebraMap P (trunc (CommAlgCat.of P P) 1)
    (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
      MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))))
  have hval' : (0 : DualNumber ℤ) = g₀
      (MvPolynomial.X (finProdFinEquiv ((1 : Fin (t.a.len + 1)), t.V.val.equivFin v)) -
        MvPolynomial.X (finProdFinEquiv ((0 : Fin (t.a.len + 1)), t.V.val.equivFin v))) :=
    hqI.symm.trans hval
  rw [hg₀d] at hval'
  have hsnd := congrArg TrivSqZeroExt.snd hval'
  rw [TrivSqZeroExt.snd_zero] at hsnd
  exact zero_ne_one hsnd

/-- The line framed by the identity chart. -/
private noncomputable def nlwFrame : Frame :=
  ⟨⟨CommRingCat.of (MvPolynomial (Fin 1) ℤ), (polynomial_labels 1).1⟩, 1, RingHom.id _,
    RingHom.Etale.of_bijective Function.bijective_id⟩

/-- For the identity chart the polynomial leg of the base change has a retraction. -/
private theorem nlw_diagP_injective (t : Shape) : Function.Injective (diagP nlwFrame t) := by
  let r : diagObj nlwFrame t ⟶ (polynomialDiagram nlwFrame.dim).obj t :=
    pushout.desc (CommRingCat.ofHom (diagEv nlwFrame t 0)) (𝟙 _)
      (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have hr : ∀ x, r.hom (diagP nlwFrame t x) = x := fun x =>
    CategoryTheory.congr_fun (pushout.inr_desc _ _ _) x
  exact Function.LeftInverse.injective hr

end NewtonLine

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. On the double diagonal of the line the
first Newton element has coefficient one in degree one and zero elsewhere. -/
theorem newton_line_witness : ∃ (F : Frame) (D : Diagonal F) (_ : F.R.obj ≃+* Polynomial ℤ)
    (c : (Fin 1 → Fin F.dim → ℕ) → truncation F 1), F.dim = 1 ∧ Restricted c ∧
    (∀ ν, c ν = if (∀ j i, ν j i = 1) then 1 else 0) ∧
    Expands D ⦋1⦌ 1 (gamma D ⦋1⦌ 1 (fun _ _ => 1)) c ∧
    gamma D ⦋1⦌ 1 (fun _ _ => 1) ≠ 0 := by
  refine ⟨nlwFrame, diagonal nlwFrame, nlwEquiv, fun ν => if (∀ j i, ν j i = 1) then 1 else 0,
    rfl, ?_, fun ν => rfl, ?_, ?_⟩
  · intro k
    refine Set.Subsingleton.finite fun ν hν μ hμ => ?_
    have hall : ∀ ρ : Fin 1 → Fin nlwFrame.dim → ℕ,
        ¬ ((k.val : truncation nlwFrame 1) ∣ if (∀ j i, ρ j i = 1) then 1 else 0) →
          ρ = fun _ _ => 1 := fun ρ hρ => by
      by_contra hne
      refine hρ ?_
      rw [ite_eq_right (fun h => hne (funext fun j => funext fun i => h j i))]
      exact dvd_zero _
    exact (hall ν hν).trans (hall μ hμ).symm
  · refine fun n => ⟨{fun _ _ => 1}, fun K hK => ?_⟩
    rw [Finset.sum_eq_single_of_mem (fun _ _ => 1) (hK (Finset.mem_singleton_self _))]
    · beta_reduce
      rw [ite_eq_left (fun _ _ => rfl), map_one, one_mul]
    · intro ν _ hν
      beta_reduce
      rw [ite_eq_right (fun h => hν (funext fun j => funext fun i => h j i)), map_zero, zero_mul]
  · intro h0
    have hs := gamma_spec (diagonal nlwFrame) ⦋1⦌ 1 2 (fun _ _ => 1)
    simp only [h0, map_zero, mul_zero, Fin.prod_univ_one, Finset.range_one,
      Finset.prod_singleton, pow_zero, one_mul] at hs
    have : Unique (Fin nlwFrame.dim) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.prod_unique, (diagonal nlwFrame).coordinate, (diagonal nlwFrame).coordinate] at hs
    have hd : (default : Fin nlwFrame.dim) = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hd] at hs
    have h1 : diagP nlwFrame nlwShape (polyX 1 nlwShape 1 0) =
        diagP nlwFrame nlwShape (polyX 1 nlwShape 0 0) := sub_eq_zero.mp hs.symm
    exact nlw_polyX_ne (nlw_diagP_injective nlwShape h1)

end Masullo.ADII.Site.Frame
