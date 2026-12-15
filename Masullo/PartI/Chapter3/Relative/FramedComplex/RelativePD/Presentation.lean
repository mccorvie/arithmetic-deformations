module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve.Presentation

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Complete, (I.3.5.4.1) and Proposition
I.3.5.4.1, p. 106. At q = 1 the common block is a coefficient ring.
We compute the actual image of the ideal of the toric presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Crystalline
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Q[" n "]" => trunc (CommAlgCat.of P[n] P[n]) 1
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "N[" V "," a "]" => d + (SimplexCategory.len a + 1) * Finset.card (Subtype.val V)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "B[" V "," a "]" =>
  MvPolynomial (Fin (SimplexCategory.len a + 1) × {v // v ∈ Subtype.val V}) A₀

open MvPolynomial

/-- Paper: Complete (I.3.5.4.1), p. 106. Evaluation of the ordinary
presentation over A₀. Every copy of a moving label has the same value. -/
@[expose] def evaluation₀ (V : generators F E) (a : SimplexCategory) :
    B[V,a] →+* E.obj :=
  eval₂Hom ((algebraMap R E.obj).comp F.x.toRingHom) (fun jv => jv.2.val)

/-- Paper: Complete (I.3.5.4.1), p. 106. Set q = 1 and place the common
variables in the coefficients of the relative polynomial ring. -/
@[expose] def reducePolynomial (V : generators F E) (a : SimplexCategory) :
    P[N[V,a]] →+* B[V,a] :=
  eval₂Hom ((algebraMap ℤ _).comp (Polynomial.evalRingHom (1 : ℤ)))
    (fun i => Sum.elim (fun j => C (X j)) X ((indices F V a).symm i))

/-- A common variable specializes to a coefficient. -/
theorem reducePolynomial_base (V : generators F E) (a : SimplexCategory) (i : Fin d) :
    reducePolynomial F V a (X (indices F V a (.inl i))) = C (X i) := by
  rw [reducePolynomial, eval₂Hom_X', Equiv.symm_apply_apply, Sum.elim_inl]

/-- A moving variable specializes to the variable with its vertex and label. -/
theorem reducePolynomial_Y (V : generators F E) (a : SimplexCategory)
    (j : Fin (a.len + 1)) (v : V.val) :
    reducePolynomial F V a (Y F V a j v) = X (j,v) := by
  rw [reducePolynomial, Y, eval₂Hom_X', Equiv.symm_apply_apply, Sum.elim_inr]

section

private theorem quotient_q (n : ℕ) :
    algebraMap P[n] Q[n] (C Polynomial.X) = 1 := by
  have hh : algebraMap P[n] Q[n] (C h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [level, pow_one]
      exact Ideal.mem_span_singleton_self _)
  rwa [h, map_sub, map_one, map_sub, map_one, sub_eq_zero] at hh

private theorem polynomial_equiv (V : generators F E) (a : SimplexCategory) :
    ∃ e : Q[N[V,a]] ≃+* B[V,a], ∀ p : P[N[V,a]],
      e (algebraMap _ _ p) = reducePolynomial F V a p := by
  let n := N[V,a]
  let π := algebraMap P[n] Q[n]
  let r := reducePolynomial F V a
  have hq : r (C Polynomial.X) = 1 := by
    simp only [r, reducePolynomial, eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_one]
  have hh : level (algebraMap S P[n] h) 1 ≤ RingHom.ker r := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      algebraMap_eq, h, map_sub, map_one, map_sub, hq, map_one, sub_self]
  let u : Q[n] →+* B[V,a] := Ideal.Quotient.lift _ r hh
  let t : A₀ →+* Q[n] := eval₂Hom (algebraMap ℤ _) (fun i => π (X (indices F V a (.inl i))))
  let w : B[V,a] →+* Q[n] := eval₂Hom t (fun jv => π (Y F V a jv.1 jv.2))
  have hu (p : P[n]) : u (π p) = r p := rfl
  have hw : w.comp r = π := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · exact (congrArg w hq).trans ((map_one _).trans (quotient_q n).symm)
    · intro k
      obtain ⟨i | ⟨j, v⟩, rfl⟩ := (indices F V a).surjective k
      · simp only [RingHom.comp_apply, r, reducePolynomial_base, w, t, eval₂Hom_C, eval₂Hom_X']
      · exact (congrArg w (reducePolynomial_Y F V a j v)).trans (eval₂Hom_X' _ _ _)
  have huw : u.comp w = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro i
        change u (w (C (X i))) = C (X i)
        simp only [w, t, eval₂Hom_C, eval₂Hom_X', hu]
        exact reducePolynomial_base F V a i
    · rintro ⟨j,v⟩
      change u (w (X (j,v))) = X (j,v)
      simp only [w, eval₂Hom_X', hu]
      exact reducePolynomial_Y F V a j v
  refine ⟨RingEquiv.ofRingHom u w huw ?_, hu⟩
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun hw p

end

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The actual
polynomial ring modulo h is A₀[Y_{j,v}]. -/
def polynomialEquiv (V : generators F E) (a : SimplexCategory) :
    Q[N[V,a]] ≃+* B[V,a] :=
  (polynomial_equiv F V a).choose

/-- Computation of the polynomial equivalence on representatives. -/
theorem polynomialEquiv_mk (V : generators F E) (a : SimplexCategory) (p : P[N[V,a]]) :
    polynomialEquiv F V a (algebraMap _ _ p) = reducePolynomial F V a p :=
  (polynomial_equiv F V a).choose_spec p

section

open _root_.Masullo.ADII.Affine

private theorem constant_fibre (F : ZFrame d R) (E : (smoothAlgebras R).FullSubcategory) :
    ∃ e : ((S ⊗[ℤ] E.obj) ⧸ level (algebraMap S (S ⊗[ℤ] E.obj) h) 1) ≃+* E.obj,
      ∀ x : E.obj, e (Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[ℤ] x)) = x := by
  let A : smoothRings.FullSubcategory := ⟨CommRingCat.of E.obj, smooth_int F E⟩
  obtain ⟨e, he, _⟩ := exists_fiberEquiv A
  let I := Ideal.span {algebraMap S (S ⊗[ℤ] E.obj) h}
  refine ⟨(Ideal.quotEquivOfEq (pow_one I)).trans e, fun x => ?_⟩
  exact (he 1 x).trans (by rw [Polynomial.eval_one, one_zsmul])

private theorem reduced_square (V : generators F E) (a : SimplexCategory) :
    ∃ e : ((S ⊗[ℤ] E.obj) ⧸ level (algebraMap S (S ⊗[ℤ] E.obj) h) 1) ≃+* E.obj,
      (evaluation₀ F V a).comp (polynomialEquiv F V a).toRingHom =
        e.toRingHom.comp (toric F V a).reducedEpsilon := by
  obtain ⟨e, he⟩ := constant_fibre F E
  let q := Ideal.Quotient.mk (level (algebraMap S (S ⊗[ℤ] E.obj) h) 1)
  let r := reducePolynomial F V a
  have hq : q (algebraMap S (S ⊗[ℤ] E.obj) Polynomial.X) = 1 := by
    have hh : q (algebraMap S (S ⊗[ℤ] E.obj) h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
    apply sub_eq_zero.mp
    rw [← map_one q, ← map_sub, ← map_one (algebraMap S (S ⊗[ℤ] E.obj)), ← map_sub]
    exact hh
  have hε : (evaluation₀ F V a).comp r =
      e.toRingHom.comp (q.comp (evaluation F V a).toRingHom) := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · change evaluation₀ F V a (r (C Polynomial.X)) =
          e (q (evaluation F V a (C Polynomial.X)))
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hq, map_one]
        simp only [r, reducePolynomial, MvPolynomial.algebraMap_eq, eval₂Hom_C, RingHom.comp_apply,
          Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
    · intro k
      change evaluation₀ F V a (reducePolynomial F V a (X k)) =
        e (q (evaluation F V a (X k)))
      obtain ⟨i | ⟨j,v⟩, rfl⟩ := (indices F V a).surjective k
      · have hi := evaluation_base F V a i
        rw [basePolynomial, rename_X] at hi
        rw [reducePolynomial_base, hi, show e (q _) = _ from he _, evaluation₀, eval₂Hom_C]
        rfl
      · change evaluation₀ F V a (reducePolynomial F V a (Y F V a j v)) =
          e (q (evaluation F V a (Y F V a j v)))
        rw [reducePolynomial_Y, evaluation_Y, show e (q _) = _ from he _, evaluation₀, eval₂Hom_X']
  refine ⟨e, RingHom.ext fun x => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change evaluation₀ F V a (polynomialEquiv F V a (algebraMap _ _ p)) =
    e (q ((toric F V a).ε p))
  rw [polynomialEquiv_mk, toric_eval]
  exact RingHom.congr_fun hε p

end

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. The image of
the equation ideal J_V(a) at q = 1 is exactly the ordinary relative kernel. -/
theorem reduced_kernel (V : generators F E) (a : SimplexCategory) :
    ((toric F V a).J.map (algebraMap P[N[V,a]] Q[N[V,a]])).map
      (polynomialEquiv F V a).toRingHom = RingHom.ker (evaluation₀ F V a) := by
  obtain ⟨e, he⟩ := reduced_square F V a
  rw [Presentation.map_J_eq_ker_reducedEpsilon, ← RingHom.ker_comp_of_injective (f := e.toRingHom)
    (toric F V a).reducedEpsilon e.injective, ← he, ← RingHom.comap_ker]
  exact Ideal.map_comap_of_surjective _ (polynomialEquiv F V a).surjective _

/-- The presentation of E over A₀ is surjective for every degree, including
degree zero and the case of an empty generating set. -/
theorem evaluation₀_surjective (V : generators F E) (a : SimplexCategory) :
    Function.Surjective (evaluation₀ F V a) := by
  obtain ⟨e, he⟩ := reduced_square F V a
  intro x
  obtain ⟨y, hy⟩ := e.surjective x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, rfl⟩ := (toric F V a).onto z
  exact ⟨_, (RingHom.congr_fun he (algebraMap P[N[V,a]] Q[N[V,a]] p)).trans hy⟩

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. The ordinary divided
power envelope of A₀[Y_{j,v}] → E over the zero PD ideal of A₀. -/
@[expose] def ordinary (V : generators F E) (a : SimplexCategory) :=
  ordinaryEnvelope (botDPRing A₀) (C : A₀ →+* B[V,a]) (RingHom.ker (evaluation₀ F V a))
    ((Ideal.map_bot (f := C)).le.trans bot_le)

section

open DividedPowers

variable {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  {i : A →+* B} {i' : A' →+* B'} {J : Ideal B} {J' : Ideal B'}
  {hi : (botDPRing A).ideal.map i ≤ J} {hi' : (botDPRing A').ideal.map i' ≤ J'}
  (L : DividedPowerEnvelope (botDPRing A) i J hi)
  (M : DividedPowerEnvelope (botDPRing A') i' J' hi')

private theorem ordinary_ext {D : DividedPowerRing.{0}} (f g : L.object ⟶ D)
    (he : ∀ x, f (L.algebraMap.toRingHom x) = g (L.algebraMap.toRingHom x)) : f = g := by
  apply envelopeHom_ext L D f g _ (RingHom.ext he)
  apply DPMorphism.ext
  funext x
  have h := RingHom.congr_fun L.algebraMap_comp x
  exact (congrArg f.toRingHom h.symm).trans ((he (i x)).trans (congrArg g.toRingHom h))

private theorem lift_to_pd (D : DividedPowerRing.{0}) (p : B →+* D) (hp : J.map p ≤ D.ideal) :
    ∃ g : L.object ⟶ D, ∀ x, g (L.algebraMap.toRingHom x) = p x := by
  have hd : (botDPRing A).dividedPowers.IsDPMorphism D.dividedPowers (p.comp i) :=
    IsDPMorphism.on_span _ _ («S» := ∅) Ideal.span_empty.symm
      (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim)
  let t := DPMorphism.mk' hd
  let y : IdealPair.HomOver (IdealPair.Hom.ofRingHom i hi) (IdealPair.Hom.ofDPMorphism t) :=
    ⟨IdealPair.Hom.ofRingHom p hp, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let g := (L.homEquiv D t).symm y
  refine ⟨g.val, fun x => ?_⟩
  have he := congrArg Subtype.val ((L.homEquiv D t).apply_symm_apply y)
  rw [L.homEquiv_apply] at he
  exact RingHom.congr_fun (congrArg IdealPair.Hom.toRingHom he) x

private theorem ordinary_lift (u : B →+* B') (hu : J.map u ≤ J') :
    ∃ g : L.object ⟶ M.object, ∀ x,
      g (L.algebraMap.toRingHom x) = M.algebraMap.toRingHom (u x) := by
  refine lift_to_pd L M.object (M.algebraMap.toRingHom.comp u) ?_
  rw [← Ideal.map_map]
  exact (Ideal.map_mono hu).trans M.algebraMap.ideal_comp

private theorem ordinary_iso (u : B ≃+* B') (hu : J.map u.toRingHom = J') :
    ∃ e : L.object ≅ M.object, ∀ x,
      e.hom (L.algebraMap.toRingHom x) = M.algebraMap.toRingHom (u x) := by
  obtain ⟨f,hf⟩ := ordinary_lift L M u.toRingHom hu.le
  have hv : J'.map u.symm.toRingHom ≤ J := by
    rw [← hu, Ideal.map_map, show u.symm.toRingHom.comp u.toRingHom = RingHom.id _ from
      RingHom.ext u.symm_apply_apply, Ideal.map_id]
  obtain ⟨g,hg⟩ := ordinary_lift M L u.symm.toRingHom hv
  have hfg : f ≫ g = 𝟙 _ := by
    apply ordinary_ext
    intro x
    change g (f _) = L.algebraMap.toRingHom x
    rw [hf, hg]
    exact congrArg L.algebraMap.toRingHom (u.symm_apply_apply x)
  have hgf : g ≫ f = 𝟙 _ := by
    apply ordinary_ext
    intro x
    change f (g _) = M.algebraMap.toRingHom x
    rw [hg, hf]
    exact congrArg M.algebraMap.toRingHom (u.apply_symm_apply x)
  exact ⟨⟨f,g,hfg,hgf⟩, hf⟩

end

/-- The ordinary relative PD envelope has the universal property for the
zero PD ideal on A₀. The structure map to the target is determined by p. -/
theorem ordinary_lift_unique (V : generators F E) (a : SimplexCategory)
    (D : DividedPowerRing.{0}) (p : B[V,a] →+* D)
    (hp : (RingHom.ker (evaluation₀ F V a)).map p ≤ D.ideal) :
    ∃! g : (ordinary F V a).object ⟶ D,
      ∀ x, g ((ordinary F V a).algebraMap.toRingHom x) = p x := by
  obtain ⟨g,hg⟩ := lift_to_pd (ordinary F V a) D p hp
  exact ⟨g,hg, fun f hf => ordinary_ext _ _ _ fun x => (hf x).trans (hg x).symm⟩

/-- Paper: Complete, Proposition I.3.5.4.1, p. 106. The PD envelope used
by §4 is canonically isomorphic to the ordinary relative one, before completion. -/
def ordinaryIso (V : generators F E) (a : SimplexCategory) :
    (toric F V a).specialEnvelope.object ≅ (ordinary F V a).object :=
  (ordinary_iso (toric F V a).specialEnvelope (ordinary F V a)
    (polynomialEquiv F V a) (reduced_kernel F V a)).choose

/-- The PD isomorphism sends the class of p to its polynomial at q = 1. -/
theorem ordinaryIso_apply (V : generators F E) (a : SimplexCategory) (p : P[N[V,a]]) :
    (ordinaryIso F V a).hom (algebraMap _ (toric F V a).C p) =
      (ordinary F V a).algebraMap.toRingHom (reducePolynomial F V a p) := by
  rw [← polynomialEquiv_mk]
  exact (ordinary_iso (toric F V a).specialEnvelope (ordinary F V a)
    (polynomialEquiv F V a) (reduced_kernel F V a)).choose_spec _

variable {a b : SimplexCategory}

/-- Paper: Complete (I.3.5.4.2), p. 106. Relabel the moving coordinates
over the fixed coefficient ring A₀, with no injectivity requirement. -/
@[expose] def rename₀ (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    B[V,a] →ₐ[A₀] B[W,b] :=
  rename (fun jv => (θ.toOrderHom jv.1, ⟨f.hom.hom jv.2.val, hw _ jv.2.property⟩))

/-- The substitution square on the ordinary relative presentations. -/
theorem evaluation₀_rename₀ (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    (evaluation₀ F W b).comp (rename₀ F f V W hw θ).toRingHom =
      f.hom.hom.toRingHom.comp (evaluation₀ F V a) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename₀,
      rename_C, evaluation₀, eval₂Hom_C, AlgHom.commutes]
  · intro jv
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename₀,
      rename_X, evaluation₀, eval₂Hom_X']

section

private theorem rename₀_kernel (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    (RingHom.ker (evaluation₀ F V a)).map (rename₀ F f V W hw θ).toRingHom ≤
      RingHom.ker (evaluation₀ F W b) := by
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, evaluation₀_rename₀]
  intro p hp
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

end

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. Ordinary
PD map induced by the given A₀-polynomial substitution. -/
def ordinaryMap (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    (ordinary F V a).object ⟶ (ordinary F W b).object :=
  (ordinary_lift (ordinary F V a) (ordinary F W b) _ (rename₀_kernel F f V W hw θ)).choose

/-- The ordinary PD map extends the given relabelling. -/
theorem ordinaryMap_apply (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (p : B[V,a]) :
    ordinaryMap F f V W hw θ ((ordinary F V a).algebraMap.toRingHom p) =
      (ordinary F W b).algebraMap.toRingHom (rename₀ F f V W hw θ p) :=
  (ordinary_lift (ordinary F V a) (ordinary F W b) _
    (rename₀_kernel F f V W hw θ)).choose_spec p

end Masullo.ADII.Scholze.RelativeNerve
