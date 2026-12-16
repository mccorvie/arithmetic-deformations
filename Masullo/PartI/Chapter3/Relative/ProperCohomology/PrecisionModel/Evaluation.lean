module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Density
import Mathlib.Algebra.Category.Ring.FilteredColimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! ADII v1 (9.3.1), p. 27. Complete (I.3.5.5.2), p. 108.
Evaluate at nearby vertices in a rational thickening, including all
fractional generators, factorial residues and the Taylor completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

variable {D : Type} [CommRing D] [Algebra ℚ D]

section

variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)
local notation "B" => U.toAmbient.Bf U.J
local notation "ι" => algebraMap P[e] B

open scoped Pointwise in
/-- Paper: Complete, Theorem I.3.5.5.1, p. 108. A map killing the r-th
power of (h,J) factors through the rational order projection at r, hence
extends using just the factorial residue at 3r. -/
theorem rational_stage (r : ℕ+) (g : P[e] →+* D) (hg : U.a ^ (r : ℕ) ≤ RingHom.ker g) :
    ∃ u : U.habiroEnvelope →+* D, StageBound U u ∧
      ∀ p, u (U.toHabiroEnvelope (ι p)) = g p := by
  let f := Ideal.Quotient.lift _ g (fun _ hx => RingHom.mem_ker.mp (hg hx))
  let v : U.toPresentation.T r →ₐ[ℚ] D := AlgHom.liftEquiv ℤ ℚ _ _ f.toIntAlgHom
  let X := U.fractional
  let L := X.HSystem
  have hle : L.level (3*r.val) ≤ RingHom.ker (X.tau r) := by
    obtain ⟨_ | k, hk⟩ := r
    · exact (Nat.lt_irrefl 0 hk).elim
    exact (X.H_three_le_G (k+1)).trans (Submodule.smul_le_self_of_tower _ (X.F (k+1)))
  let q := Ideal.Quotient.lift _ (X.tau r) (fun _ hx => RingHom.mem_ker.mp (hle hx))
  let u := (v.toRingHom.comp q).comp ((Pi.evalRingHom _ (3*r.val)).comp L.limit.subtype)
  refine ⟨u, ⟨3*r.val, fun x y he => congrArg (v.toRingHom.comp q) he⟩, fun p => ?_⟩
  change v (X.tau r (ι p)) = _
  rw [OrderRing.tau_coeff]
  change AlgHom.liftEquiv ℤ ℚ _ _ f.toIntAlgHom ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk _ p) = _
  rw [AlgHom.liftEquiv_tmul, one_smul]
  rfl

end


variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]

/-- Rational values of the parameter and the vertices. The common block
is evaluated in vertex zero. All vertices agree on constants. -/
structure Points (E : Sm) (a : SimplexCategory) (D : Type) [CommRing D] where
  s : S →+* D
  v : Fin (a.len+1) → E.obj →+* D
  over : ∀ i r, v i (algebraMap R E.obj r) = v 0 (algebraMap R E.obj r)
  nil : IsNilpotent (s h)
  near : ∃ I : Ideal D, IsNilpotent I ∧ ∀ i z, v i z - v 0 z ∈ I

variable (w : Points E a D)
open MvPolynomial

/-- Evaluation of a polynomial at the specified nearby points. -/
@[expose] def poly (V : generators F E) : p(V,a) →+* D :=
  eval₂Hom w.s (fun k => Sum.elim (fun i => w.v 0 (baseValue F E i))
    (fun p => w.v p.1 p.2.val) ((indices F V a).symm k))

theorem poly_base (V : generators F E) (i : Fin d) :
    poly F w V (basePolynomial F V a (X i)) = w.v 0 (baseValue F E i) := by
  simp only [poly, basePolynomial, rename_X, eval₂Hom_X', Equiv.symm_apply_apply, Sum.elim_inl]

theorem poly_Y (V : generators F E) (j : Fin (a.len+1)) (x : V.val) :
    poly F w V (Y F V a j x) = w.v j x.val := by
  simp only [poly, Y, eval₂Hom_X', Equiv.symm_apply_apply, Sum.elim_inr]

private theorem poly_order (V : generators F E) :
    ∃ r : ℕ+, (toric F V a).a ^ (r : ℕ) ≤ RingHom.ker (poly F w V) := by
  obtain ⟨I, ⟨l, hl⟩, hi⟩ := w.near
  obtain ⟨m, hm⟩ := w.nil
  let q := Ideal.Quotient.mk I
  let b := (Algebra.TensorProduct.lift w.s.toIntAlgHom (w.v 0).toIntAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
  have he : q.comp (poly F w V) = (q.comp b).comp (evaluation F V a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : evaluation F V a (C c) = c ⊗ₜ[ℤ] (1 : E.obj) :=
        (aeval_C _ _).trans (Algebra.TensorProduct.algebraMap_apply _)
      simp only [RingHom.comp_apply, poly, eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hc, b, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · intro k
      obtain ⟨i, rfl⟩ := (indices F V a).surjective k
      simp only [RingHom.comp_apply, poly, eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RelativeNerve.evaluation, aeval_X, Equiv.symm_apply_apply, b, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul]
      rcases i with i | ⟨j,x⟩
      · rfl
      · exact Ideal.Quotient.eq.mpr (hi j x.val)
  have hj : (toric F V a).J.map (poly F w V) ≤ I := by
    rw [toric_J, Ideal.map_le_iff_le_comap]
    intro x hx
    change poly F w V x ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q.comp (poly F w V) x = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  refine ⟨⟨l+m+1, Nat.succ_pos _⟩, (Ideal.pow_le_pow_right (Nat.le_succ (l+m))).trans ?_⟩
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
  · rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    exact bot_unique ((Ideal.pow_right_mono hj _).trans hl.le)
  · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, map_pow]
    exact (congrArg (· ^ m) (eval₂Hom_C _ _ _)).trans hm

private theorem stage_exists (V : generators F E) :
    ∃ u : (toric F V a).habiroEnvelope →+* D, StageBound (toric F V a) u ∧
      ∀ p, u (coefficient F V a p) = poly F w V p := by
  obtain ⟨r, hr⟩ := poly_order F w V
  exact rational_stage _ r _ hr

private theorem poly_transition {V W : generators F E} (u : V ⟶ W) (p : p(V,a)) :
    poly F w W ((substitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a)).toRingHom p) =
      poly F w V p := by
  let φ := substitution F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a)
  suffices (poly F w W).comp φ.toRingHom = poly F w V from RingHom.congr_fun this _
  apply MvPolynomial.ringHom_ext
  · intro s
    change poly F w W (MvPolynomial.rename
      (reindex F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a)) (C s)) = _
    rw [rename_C]
    exact (eval₂Hom_C _ _ _).trans (eval₂Hom_C _ _ _).symm
  · intro k
    obtain ⟨i, rfl⟩ := (indices F V a).surjective k
    rcases i with i | ⟨j,x⟩
    · have h₁ := substitution_base F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a) (X i)
      have h₂ := poly_base F w V i
      have h₃ := poly_base F w W i
      simp only [basePolynomial, rename_X] at h₁ h₂ h₃
      exact (congrArg (poly F w W) h₁).trans (h₃.trans h₂.symm)
    · exact (congrArg (poly F w W) (substitution_Y F (𝟙 E) V W (fun _ hv => leOfHom u hv)
        (𝟙 a) j x)).trans ((poly_Y F w W _ _).trans (poly_Y F w V j x).symm)

private theorem stage_h (V : generators F E) (u : (toric F V a).habiroEnvelope →+* D)
    (hu : ∀ p, u (coefficient F V a p) = poly F w V p) :
    u (t((toric F V a).habiroEnvelope)) = w.s h := by
  rw [← coefficient_C F V a h, hu]
  exact eval₂Hom_C _ _ _

private theorem stage_transition {V W : generators F E} (i : V ⟶ W)
    (u : ∀ V : generators F E, (toric F V a).habiroEnvelope →+* D)
    (hu : ∀ V, StageBound (toric F V a) (u V) ∧
      ∀ p, u V (coefficient F V a p) = poly F w V p)
    (x : (toric F V a).habiroEnvelope) :
    u W (((stages F E).map i).app a x) = u V x := by
  let g := ((stages F E).map i).app a
  let f : (toric F V a).habiroEnvelope →+* D := (u W).comp g.hom.toRingHom
  have hp (p : p(V,a)) : f (coefficient F V a p) = poly F w V p := by
    refine (congrArg (u W) (envelopeMap_coefficient F (𝟙 E) V W
      (fun _ hv => leOfHom i hv) (𝟙 a) p)).trans ?_
    exact ((hu W).2 _).trans (poly_transition F w i p)
  obtain ⟨n, hn⟩ := w.nil
  refine stage_ext (toric F V a) f.toAddMonoidHom (u V).toAddMonoidHom
    (stageBound_map (substitution F (𝟙 E) V W (fun _ hv => leOfHom i hv) (𝟙 a)).toPresentationMap
      (hu W).1) (hu V).1 ⟨n, ?_⟩ ⟨n, ?_⟩ (fun p => (hp p).trans ((hu V).2 p).symm) x
  · intro z
    change f _ = _
    rw [map_mul, map_pow, stage_h F w V f hp, hn, zero_mul]
  · intro z
    change u V _ = _
    rw [map_mul, map_pow, stage_h F w V (u V) (hu V).2, hn, zero_mul]

open CategoryTheory.Limits in
private theorem collect (u : ∀ V : generators F E, (toric F V a).habiroEnvelope →+* D)
    (hu : ∀ V, StageBound (toric F V a) (u V) ∧
      ∀ p, u V (coefficient F V a p) = poly F w V p) :
    ∃ g : (RelativeNerve.nerve F E).obj a →+* D, ∀ V x, g ((RelativeNerve.inclusion F V).app a x) = u V x := by
  let := generators_filtered F E
  let G := (CategoryTheory.evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a
  let U := forget₂ (CommAlgCat.{0} Habiro) CommRingCat
  let c := G.mapCocone (colimit.cocone (stages F E))
  let hc : IsColimit (U.mapCocone c) :=
    isColimitOfPreserves U (isColimitOfPreserves G (colimit.isColimit (stages F E)))
  let s : Cocone ((stages F E ⋙ G) ⋙ U) :=
    { pt := CommRingCat.of D
      ι :=
        { app := fun V => CommRingCat.ofHom (u V)
          naturality := by
            intro V W i
            erw [Functor.const_obj_map, Category.comp_id]
            apply CommRingCat.hom_ext
            exact RingHom.ext (stage_transition F w i u hu) } }
  exact ⟨(hc.desc s).hom, fun V x => ConcreteCategory.congr_hom (hc.fac s V) x⟩

private theorem extendTaylor (B : CommAlgCat.{0} Habiro) (g : B →+* D)
    (hg : IsNilpotent (g (t(B)))) :
    ∃ k : completeAlgebra.obj B →+* D, TaylorBound B k ∧ ∀ x, k (expand.app B x) = g x := by
  obtain ⟨m, hm⟩ := hg
  let I := Ideal.span {t(B)}
  have hk : I ^ m ≤ RingHom.ker g := by
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, RingHom.mem_ker, map_pow, hm]
  let k : completeAlgebra.obj B →+* D := (Ideal.Quotient.lift _ g (fun _ hx => hk hx)).comp
    (AdicCompletion.evalₐ I m).toRingHom
  have he (x : B) : k (expand.app B x) = g x := rfl
  have hh : k (t(completeAlgebra.obj B)) = g (t(B)) :=
    (congrArg k ((expand.app B).hom.commutes H).symm).trans (he _)
  exact ⟨k, ⟨m, fun x => by rw [map_mul, map_pow, hh, hm, zero_mul]⟩, he⟩

/-- Paper: Complete (I.3.5.5.2), p. 108. Evaluation of the *expanded*
nerve on arbitrary nearby vertices with rational nilpotent parameter.
Both bounds are preserved when passing through all generating sets. -/
theorem exists_evaluation :
    ∃ g : ((expandedNerve F).obj E).obj a →+* D, Bounded F E a g ∧
      ∀ (V : generators F E) p, g (insertStage F V a (coefficient F V a p)) = poly F w V p := by
  choose u hu using stage_exists F w
  obtain ⟨g, hg⟩ := collect F w u hu
  have hh : g (t((RelativeNerve.nerve F E).obj a)) = w.s h := by
    let := generators_filtered F E
    obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
    exact (congrArg g (((RelativeNerve.inclusion F V).app a).hom.commutes H).symm).trans
      ((hg V _).trans (stage_h F w V (u V) (hu V).2))
  obtain ⟨k, hk, he⟩ := extendTaylor _ g (hh.symm ▸ w.nil)
  have hv (V : generators F E) (x : (toric F V a).habiroEnvelope) :
      k (insertStage F V a x) = u V x := (he _).trans (hg V x)
  refine ⟨k, ⟨hk, fun V => ?_⟩, fun V p => (hv V _).trans ((hu V).2 p)⟩
  obtain ⟨n, hn⟩ := (hu V).1
  exact ⟨n, fun x y h => (hv V x).trans ((hn x y h).trans (hv V y).symm)⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
