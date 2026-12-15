module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
public import Masullo.AppendixA.CoordinateChange.PresentationFlags
import Masullo.AppendixA.CoordinateChange.FlagFaceMaps_Imports

/-! Complete, Appendix A.

ADI v1, §§3.3.7, 3.4, 3.6.2. Strict face maps on the complexes,
and the roofs they represent after passage to the derived category. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace PolynomialPresentation
/-- Paper: Complete Proposition A.3.3.20, p. 480. A continuous cochain map induced by polynomial
factor inclusion. On a mixed coefficient given by a fraction p/s its image has numerator
and denominator renamed by the same inclusion. The determinant inserts its exterior wedge. -/
@[expose] def IsInclusion {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars → Fin U.vars)
    (f : T.complex ⟶ U.complex) : Prop :=
  let loc := algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars]))
  let inc := MvPolynomial.rename v (R := S)
  Function.Injective v ∧
    (∀ r k, ∃ m, ∀ x : T.complex.X r, (∀ J, (x J).val m = 0) → ∀ I, (f.f r x I).val k = 0) ∧
    ∀ (z : T.data.mixedSpan) (p : P[T.vars]) (s : scalarDenoms P[T.vars]),
      z.val = IsLocalization.mk' _ p s → ∃ w : U.data.mixedSpan, loc (inc s.val) * w.val = loc (inc p) ∧
        ∀ r (J : Fin r ↪o Fin T.vars) (I : Fin r ↪o Fin U.vars),
          f.f r (fun K ↦ if K = J then T.data.toCompleted z else 0) I =
            (Matrix.of fun i j : Fin r ↦ if I i = v (J j) then (1 : S) else 0).det • U.data.toCompleted w
end PolynomialPresentation

section Sec3lHelpers
/-! Private helpers for the strict face maps: 0/1 matrices of index maps and
transport of fractions along variable renamings. -/

private theorem sec3l_det_zero {r m : ℕ} (I u : Fin r → Fin m) (i : Fin r) (hi : ∀ j, I i ≠ u j) :
    (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
    simp only [Matrix.of_apply, hi j, ↓reduceIte]

private theorem sec3l_det_self {r m : ℕ} (I : Fin r ↪o Fin m) :
    (Matrix.of fun a b : Fin r ↦ if I a = I b then (1 : S) else 0).det = 1 := by
  have h : (Matrix.of fun a b : Fin r ↦ if I a = I b then (1 : S) else 0) = 1 := by
    ext a b
    simp only [Matrix.of_apply, Matrix.one_apply, I.injective.eq_iff]
  rw [h, Matrix.det_one]

private theorem sec3l_mul {r m l : ℕ} (K : Fin r → Fin l) (w : Fin m → Fin l) (I : Fin r ↪o Fin m)
    (u : Fin r → Fin m) (hu : ∀ j, u j ∈ Set.range I) :
    (Matrix.of fun a b : Fin r ↦ if K a = w (I b) then (1 : S) else 0) *
      (Matrix.of fun a b : Fin r ↦ if I a = u b then (1 : S) else 0) =
    Matrix.of fun a b : Fin r ↦ if K a = w (u b) then (1 : S) else 0 := by
  ext a b
  obtain ⟨c, hc⟩ := hu b
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp only [Matrix.of_apply, hc, ↓reduceIte, mul_one]
  · intro d _ hd
    simp only [Matrix.of_apply, ← hc, I.injective.eq_iff, hd, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

private theorem sec3l_exists_range {r m : ℕ} (u : Fin r → Fin m) (hu : Function.Injective u) :
    ∃ I0 : Fin r ↪o Fin m, (∀ j, u j ∈ Set.range I0) ∧
      ∀ I : Fin r ↪o Fin m, I ≠ I0 → ∃ i, ∀ j, I i ≠ u j := by
  have hc : (Finset.univ.image u).card = r := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  refine ⟨(Finset.univ.image u).orderEmbOfFin hc, fun j ↦ ?_, fun I hI ↦ ?_⟩
  · rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ j))
  · by_contra h
    push Not at h
    refine hI (Finset.orderEmbOfFin_unique' hc fun x ↦ ?_)
    obtain ⟨j, hj⟩ := h x
    rw [hj]
    exact Finset.mem_image_of_mem u (Finset.mem_univ j)

private theorem sec3l_rename_mem {a b : ℕ} (v : Fin a → Fin b) {x : P[a]}
    (hx : x ∈ scalarDenoms P[a]) : MvPolynomial.rename (R := S) v x ∈ scalarDenoms P[b] := by
  have hle : scalarDenoms P[a] ≤ (scalarDenoms P[b]).comap (MvPolynomial.rename (R := S) v).toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show MvPolynomial.rename (R := S) v (algebraMap S P[a] (Masullo.ADII.qInt (k + 1))) ∈ scalarDenoms P[b]
    rw [(MvPolynomial.rename (R := S) v).commutes]
    exact Submonoid.subset_closure ⟨k, rfl⟩
  exact hle hx

private theorem sec3l_transport {a b c : ℕ} (v1 : Fin a → Fin b) (v2 : Fin b → Fin c)
    (p s : P[a]) (p' : P[b]) (s' : scalarDenoms P[b])
    (w : Localization (scalarDenoms P[b])) (w'' : Localization (scalarDenoms P[c]))
    (h1 : algebraMap P[b] (Localization (scalarDenoms P[b])) (MvPolynomial.rename v1 s) * w =
      algebraMap P[b] (Localization (scalarDenoms P[b])) (MvPolynomial.rename v1 p))
    (h2 : w = IsLocalization.mk' _ p' s')
    (h3 : algebraMap P[c] (Localization (scalarDenoms P[c])) (MvPolynomial.rename v2 s'.val) * w'' =
      algebraMap P[c] (Localization (scalarDenoms P[c])) (MvPolynomial.rename v2 p')) :
    algebraMap P[c] (Localization (scalarDenoms P[c]))
        (MvPolynomial.rename v2 (MvPolynomial.rename v1 s)) * w'' =
      algebraMap P[c] (Localization (scalarDenoms P[c]))
        (MvPolynomial.rename v2 (MvPolynomial.rename v1 p)) := by
  set lb := algebraMap P[b] (Localization (scalarDenoms P[b]))
  set lc := algebraMap P[c] (Localization (scalarDenoms P[c]))
  have hw : lb s'.val * w = lb p' := by
    rw [h2]; exact IsLocalization.mk'_spec' _ p' s'
  have heq : lb (s'.val * MvPolynomial.rename v1 p) = lb (MvPolynomial.rename v1 s * p') := by
    rw [map_mul, map_mul, ← h1, ← hw]; ring
  obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists (scalarDenoms P[b]) _).mp heq
  have hd' := congrArg (fun x ↦ lc (MvPolynomial.rename v2 x)) hd
  simp only [map_mul] at hd'
  have hu : IsUnit (lc (MvPolynomial.rename v2 d.val) * lc (MvPolynomial.rename v2 s'.val)) :=
    (IsLocalization.map_units (M := scalarDenoms P[c]) _ ⟨_, sec3l_rename_mem v2 d.property⟩).mul
      (IsLocalization.map_units (M := scalarDenoms P[c]) _ ⟨_, sec3l_rename_mem v2 s'.property⟩)
  refine (hu.mul_left_cancel ?_).symm
  rw [← h3] at hd'
  linear_combination hd'

end Sec3lHelpers

section Sec3lInclusion
/-! Private helpers: the identity and composites of strict inclusions are strict inclusions. -/

private theorem sec3l_isInclusion_id {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (v : Fin T.vars → Fin T.vars) (hv : ∀ k, v k = k) :
    T.IsInclusion T v (𝟙 _) := by
  obtain rfl : v = id := funext hv
  unfold PolynomialPresentation.IsInclusion
  refine ⟨Function.injective_id, fun r k ↦ ⟨k, fun x hx I ↦ hx I⟩, fun z p s hz ↦ ⟨z, ?_, ?_⟩⟩
  · rw [MvPolynomial.rename_id_apply, MvPolynomial.rename_id_apply, hz]
    exact IsLocalization.mk'_spec' _ p s
  · intro r J I
    obtain ⟨I0, hr, hne⟩ := sec3l_exists_range J J.injective
    have hJ : J = I0 := by
      by_contra h
      obtain ⟨i, hi⟩ := hne J h
      exact hi i rfl
    show (if I = J then _ else 0) = _
    simp only [id_eq]
    by_cases hI : I = J
    · subst hI
      rw [ite_eq_left rfl, sec3l_det_self, one_smul]
    · rw [ite_eq_right hI]
      obtain ⟨i, hi⟩ := hne I (hJ ▸ hI)
      rw [sec3l_det_zero I J i hi, zero_smul]

private theorem sec3l_isInclusion_comp {R Q W : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] [CommRing W] [Algebra S W]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (V : PolynomialPresentation W)
    (v1 : Fin T.vars → Fin U.vars) (v2 : Fin U.vars → Fin V.vars) (v3 : Fin T.vars → Fin V.vars)
    (hv : ∀ k, v3 k = v2 (v1 k)) (f : T.complex ⟶ U.complex) (g : U.complex ⟶ V.complex)
    (hf : T.IsInclusion U v1 f) (hg : U.IsInclusion V v2 g) : T.IsInclusion V v3 (f ≫ g) := by
  obtain rfl : v3 = v2 ∘ v1 := funext hv
  unfold PolynomialPresentation.IsInclusion at hf hg ⊢
  obtain ⟨hv1, hc1, hm1⟩ := hf
  obtain ⟨hv2, hc2, hm2⟩ := hg
  refine ⟨hv2.comp hv1, fun r k ↦ ?_, fun z p s hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hc2 r k
    obtain ⟨m', hm'⟩ := hc1 r m
    exact ⟨m', fun x hx I ↦ hm _ (hm' x hx) I⟩
  · obtain ⟨w, hw1, hw2⟩ := hm1 z p s hz
    obtain ⟨⟨p', s'⟩, hps'⟩ := IsLocalization.mk'_surjective (scalarDenoms P[U.vars]) w.val
    obtain ⟨w'', hw''1, hw''2⟩ := hm2 w p' s' hps'.symm
    refine ⟨w'', ?_, fun r J K ↦ ?_⟩
    · rw [← MvPolynomial.rename_rename, ← MvPolynomial.rename_rename]
      exact sec3l_transport v1 v2 p s p' s' w.val w''.val hw1 hps'.symm hw''1
    · obtain ⟨I0, hr, hne⟩ := sec3l_exists_range (fun j ↦ v1 (J j)) (hv1.comp J.injective)
      set d := (Matrix.of fun i j : Fin r ↦ if I0 i = v1 (J j) then (1 : S) else 0).det
      have hfx : f.f r (fun K ↦ if K = J then T.data.toCompleted z else 0) =
          fun I ↦ d • if I = I0 then U.data.toCompleted w else 0 := by
        funext I
        rw [hw2 r J I]
        by_cases hI : I = I0
        · subst hI
          rw [ite_eq_left rfl]
        · obtain ⟨i, hi⟩ := hne I hI
          rw [ite_eq_right hI, smul_zero, sec3l_det_zero I (fun j ↦ v1 (J j)) i hi, zero_smul]
      have hsmul : g.f r (fun I ↦ d • if I = I0 then U.data.toCompleted w else 0) K =
          d • g.f r (fun I ↦ if I = I0 then U.data.toCompleted w else 0) K :=
        congrFun ((g.f r).hom.map_smul d _) K
      show g.f r (f.f r _) K = _
      rw [hfx, hsmul, hw''2 r I0 K, smul_smul, mul_comm, ← Matrix.det_mul,
        sec3l_mul K v2 I0 (fun j ↦ v1 (J j)) hr]
      rfl

end Sec3lInclusion

section Sec3lUnique
/-! Private helpers: a strict inclusion is determined by its variable map (density of the
algebraic coefficients in the two-precision limit). -/

private theorem sec3l_val_eq_zero_of_le {R : Type*} [CommRing R] [Algebra S R]
    (T : PolynomialPresentation R) (x : T.data.completedModule) {n k : ℕ} (hnk : n ≤ k)
    (hx : x.val k = 0) : x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have hc : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← hc, hx, map_zero])

private theorem sec3l_pi_ext {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
    (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (r : ℕ)
    (φ ψ : ((Fin r ↪o Fin T.vars) → T.data.completedModule) →ₗ[S]
      ((Fin r ↪o Fin U.vars) → U.data.completedModule))
    (hφ : ∀ k, ∃ m, ∀ x : (Fin r ↪o Fin T.vars) → T.data.completedModule,
      (∀ J, (x J).val m = 0) → ∀ I, (φ x I).val k = 0)
    (hψ : ∀ k, ∃ m, ∀ x : (Fin r ↪o Fin T.vars) → T.data.completedModule,
      (∀ J, (x J).val m = 0) → ∀ I, (ψ x I).val k = 0)
    (hφψ : ∀ (J : Fin r ↪o Fin T.vars) (z : T.data.mixedSpan),
      φ (fun K ↦ if K = J then T.data.toCompleted z else 0) =
        ψ (fun K ↦ if K = J then T.data.toCompleted z else 0)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ funext fun I ↦ Subtype.ext (funext fun k ↦ ?_)
  obtain ⟨m1, hm1⟩ := hφ k
  obtain ⟨m2, hm2⟩ := hψ k
  have happ : ∀ J, ∃ d : T.data.mixedSpan, (x J - T.data.toCompleted d).val (max m1 m2) = 0 := by
    intro J
    obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ ((x J).val (max m1 m2))
    exact ⟨d, sub_eq_zero.mpr hd.symm⟩
  choose d hd using happ
  have hy : ∀ J, (∑ J' : Fin r ↪o Fin T.vars,
      fun K ↦ if K = J' then T.data.toCompleted (d J') else 0) J = T.data.toCompleted (d J) := by
    intro J
    rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ J, ite_eq_left (Finset.mem_univ _)]
  set y : (Fin r ↪o Fin T.vars) → T.data.completedModule :=
    ∑ J' : Fin r ↪o Fin T.vars, fun K ↦ if K = J' then T.data.toCompleted (d J') else 0 with hydef
  have hxy : ∀ m, m ≤ max m1 m2 → ∀ J, ((x - y) J).val m = 0 := by
    intro m hm J
    refine sec3l_val_eq_zero_of_le T _ hm ?_
    rw [Pi.sub_apply, hy J]
    exact hd J
  have e1 := hm1 (x - y) (hxy m1 (le_max_left _ _)) I
  have e2 := hm2 (x - y) (hxy m2 (le_max_right _ _)) I
  rw [map_sub] at e1 e2
  have hyy : φ y = ψ y := by
    rw [hydef, map_sum, map_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hφψ J (d J)
  have e1' : (φ x I).val k = (φ y I).val k := sub_eq_zero.mp e1
  have e2' : (ψ x I).val k = (ψ y I).val k := sub_eq_zero.mp e2
  rw [e1', e2', hyy]

private theorem sec3l_isInclusion_unique {R Q : Type*} [CommRing R] [Algebra S R] [CommRing Q]
    [Algebra S Q] (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
    (v : Fin T.vars → Fin U.vars) (f g : T.complex ⟶ U.complex)
    (hf : T.IsInclusion U v f) (hg : T.IsInclusion U v g) : f = g := by
  unfold PolynomialPresentation.IsInclusion at hf hg
  obtain ⟨-, hcf, hmf⟩ := hf
  obtain ⟨-, hcg, hmg⟩ := hg
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  refine sec3l_pi_ext T U r (f.f r).hom (g.f r).hom (hcf r) (hcg r) fun J z ↦ ?_
  obtain ⟨⟨p, t⟩, hpt⟩ := IsLocalization.mk'_surjective (scalarDenoms P[T.vars]) z.val
  obtain ⟨w, hw1, hw2⟩ := hmf z p t hpt.symm
  obtain ⟨w', hw'1, hw'2⟩ := hmg z p t hpt.symm
  have hu : IsUnit (algebraMap P[U.vars] (Localization (scalarDenoms P[U.vars]))
      (MvPolynomial.rename v t.val)) :=
    IsLocalization.map_units (M := scalarDenoms P[U.vars]) _ ⟨_, sec3l_rename_mem v t.property⟩
  have hww : w = w' := Subtype.ext (hu.mul_left_cancel (hw1.trans hw'1.symm))
  funext I
  exact (hw2 r J I).trans ((congrArg (fun u ↦ _ • U.data.toCompleted u) hww).trans (hw'2 r J I).symm)

end Sec3lUnique

namespace PresentationFlag
variable {n : ℕ} (F : PresentationFlag n) (s : F.Selectors)
local notation "Idx" => Fin (n+1)
variable {E G H : Finset (Fin (n+1))}

section Sec3lIndex
/-! Private helpers: the variable inclusions are functorial in the face. -/

private theorem sec3l_inclusion_refl (E : Finset Idx) (k : Fin (F.faceSize E)) :
    F.inclusion (le_refl E) k = k := by
  unfold PresentationFlag.inclusion
  conv_rhs => rw [← (F.faceIndex E).apply_symm_apply k]
  generalize (F.faceIndex E).symm k = e
  rcases e with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

private theorem sec3l_inclusion_trans {E G H : Finset Idx} (i : E ⊆ G) (j : G ⊆ H)
    (k : Fin (F.faceSize E)) :
    F.inclusion (fun {_} hx ↦ j (i hx)) k = F.inclusion j (F.inclusion i k) := by
  unfold PresentationFlag.inclusion
  generalize (F.faceIndex E).symm k = e
  rcases e with ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> simp only [Equiv.symm_apply_apply]

end Sec3lIndex

/-- Paper: Complete Proposition A.3.6.11, p. 504. Factor inclusion gives a unique continuous map
on all mixed coefficients and exterior symbols. -/
theorem exists_inclusion (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    ∃! f, (F.face s E hE).IsInclusion (F.face s G hG) (F.inclusion i) f := by sorry

/-- Paper: Complete Proposition A.3.6.11, p. 504. Strict face arrow in the category of complexes. -/
def map (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :=
  (F.exists_inclusion s hE hG i).exists.choose

/-- Paper: Complete Proposition A.3.6.11, p. 504. The chosen strict arrow has the prescribed
action on mixed coefficients and parameter factors. -/
theorem map_spec (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    (F.face s E hE).IsInclusion (F.face s G hG) (F.inclusion i) (F.map s hE hG i) :=
  (F.exists_inclusion s hE hG i).exists.choose_spec

/-- Paper: Complete Proposition A.3.6.11, p. 504. Identity face arrows on complexes. -/
theorem map_id (hE : E.Nonempty) : F.map s hE hE (le_refl E) = 𝟙 _ :=
  (F.exists_inclusion s hE hE (le_refl E)).unique (F.map_spec s hE hE _)
    (sec3l_isInclusion_id _ _ (F.sec3l_inclusion_refl E))

/-- Paper: Complete Proposition A.3.6.11, p. 504. All face maps compose before localization. -/
theorem map_comp (hE : E.Nonempty) (hG : G.Nonempty) (hH : H.Nonempty) (i : E ⊆ G) (j : G ⊆ H) :
    F.map s hE hG i ≫ F.map s hG hH j = F.map s hE hH (fun {_} hx ↦ j (i hx)) :=
  (F.exists_inclusion s hE hH _).unique
    (sec3l_isInclusion_comp _ _ _ _ _ _ (F.sec3l_inclusion_trans i j) _ _
      (F.map_spec s hE hG i) (F.map_spec s hG hH j))
    (F.map_spec s hE hH _)

/-- Paper: Complete Proposition A.3.6.11, p. 504. The last presentation maps by its polynomial block
into the face, giving the canonical comparison. -/
theorem exists_last (hE : E.Nonempty) :
    let b : E := ⟨E.max' hE, E.max'_mem hE⟩
    ∃! f, (F.vertex b.val).IsInclusion (F.face s E hE)
      (fun j ↦ F.faceIndex E (Sum.inl ⟨b,j⟩)) f := by sorry

/-- Paper: Complete Proposition A.3.6.11, p. 504. The actual inclusion from the last presentation. -/
def lastMap (hE : E.Nonempty) := (F.exists_last s hE).exists.choose

/-- Paper: Complete Proposition A.3.6.11, p. 504. The inclusion from the last presentation is a quasi-isomorphism. -/
theorem last_quasiIso (hE : E.Nonempty) : QuasiIso (F.lastMap s hE) := by sorry

section Sec3lLast
/-! Private helpers: the comparison from the last presentation composed with a face
inclusion keeping the last vertex is again a comparison from the last presentation. -/

private theorem sec3l_lastMap_spec (hE : E.Nonempty) :
    (F.vertex (E.max' hE)).IsInclusion (F.face s E hE)
      (fun j ↦ F.faceIndex E (Sum.inl ⟨⟨E.max' hE, E.max'_mem hE⟩,j⟩)) (F.lastMap s hE) :=
  (F.exists_last s hE).exists.choose_spec

private theorem sec3l_inclusion_inl {E G : Finset Idx} (i : E ⊆ G) (a : E)
    (j : Fin (F.vertex a.val).vars) :
    F.faceIndex G (Sum.inl ⟨⟨a.val, i a.property⟩,j⟩) =
      F.inclusion i (F.faceIndex E (Sum.inl ⟨a,j⟩)) := by
  unfold PresentationFlag.inclusion
  simp only [Equiv.symm_apply_apply]

private theorem sec3l_quasiIso_transport {G : Finset Idx} (hG : G.Nonempty) (a b : Idx)
    (hab : a = b) (ha : a ∈ G) (hb : b ∈ G)
    (f : (F.vertex a).complex ⟶ (F.face s G hG).complex)
    (hf : (F.vertex a).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨a,ha⟩,j⟩)) f)
    (hq : ∀ g, (F.vertex b).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨b,hb⟩,j⟩)) g → QuasiIso g) : QuasiIso f := by
  subst hab
  exact hq f hf

end Sec3lLast

/-- Paper: Complete Proposition A.3.6.11, p. 504. A face inclusion keeping the last vertex is a quasi-isomorphism. -/
theorem map_quasiIso (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) (_last : E.max' hE = G.max' hG) :
    QuasiIso (F.map s hE hG i) := by
  have hcomp : (F.vertex (E.max' hE)).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨E.max' hE, i (E.max'_mem hE)⟩,j⟩))
      (F.lastMap s hE ≫ F.map s hE hG i) :=
    sec3l_isInclusion_comp _ _ _ _ _ _ (F.sec3l_inclusion_inl i ⟨E.max' hE, E.max'_mem hE⟩) _ _
      (F.sec3l_lastMap_spec s hE) (F.map_spec s hE hG i)
  have hq : ∀ g, (F.vertex (G.max' hG)).IsInclusion (F.face s G hG)
      (fun j ↦ F.faceIndex G (Sum.inl ⟨⟨G.max' hG, G.max'_mem hG⟩,j⟩)) g → QuasiIso g := by
    intro g hg
    rw [sec3l_isInclusion_unique _ _ _ g _ hg (F.sec3l_lastMap_spec s hG)]
    exact F.last_quasiIso s hG
  have h1 : QuasiIso (F.lastMap s hE ≫ F.map s hE hG i) :=
    F.sec3l_quasiIso_transport s hG _ _ _last _ _ _ hcomp hq
  have h2 : QuasiIso (F.lastMap s hE) := F.last_quasiIso s hE
  exact quasiIso_of_comp_left (F.lastMap s hE) (F.map s hE hG i)

/-- Paper: Complete Proposition A.3.3.20, p. 480. For presentations of one algebra with identity
transition maps each face inclusion is termwise injective. -/
theorem constant_injective (R : CommAlgCat.{0} S) (_hc : F.rings = (Functor.const _).obj R)
    (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) (r : ℕ) :
    Function.Injective ((F.map s hE hG i).f r) := by sorry

/-- Paper: Complete Proposition A.3.3.20, p. 480. Every inclusion in this constant flag is a quasi-isomorphism. -/
theorem constant_quasiIso (R : CommAlgCat.{0} S) (_hc : F.rings = (Functor.const _).obj R)
    (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G) :
    QuasiIso (F.map s hE hG i) := by sorry

/-- Paper: Complete Proposition A.3.6.11, p. 504. Via the comparisons from the last two presentations,
the face map represents pullback by the composite between the last two algebras. -/
theorem represents_pullback (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G)
    {d e : ℕ} (g : Chart S (F.rings.obj (E.max' hE)) d) (g' : Chart S (F.rings.obj (G.max' hG)) e)
    (T : FramedPresentation g) (U : FramedPresentation g')
    (ht : T.toPolynomialPresentation = F.vertex (E.max' hE)) (hu : U.toPolynomialPresentation = F.vertex (G.max' hG)) :
    let j := T.j ≫ eqToHom (congrArg PolynomialPresentation.complex ht) ≫ F.lastMap s hE
    let j' := U.j ≫ eqToHom (congrArg PolynomialPresentation.complex hu) ≫ F.lastMap s hG
    let φ := (F.rings.map (homOfLE (Finset.le_max' G _ (i (E.max'_mem hE))))).hom
    overHat.map j ≫ overHat.map (F.map s hE hG i) =
      AffineChart.map (X := ⟨_,d,g⟩) (Y := ⟨_,e,g'⟩) φ ≫ overHat.map j' := by sorry

/-- Paper: Complete Proposition A.3.3.20, p. 480. The translated triple has a genuine subdivided edge,
strict inclusion and nonzero source and target. -/
theorem inclusion_witness :
    let E : Finset (Fin 3) := {0,2}
    let G : Finset (Fin 3) := Finset.univ
    ∃ (F : PresentationFlag 2) (s : F.Selectors) (hE : E.Nonempty) (hG : G.Nonempty) (i : E ⊆ G),
      E.max' hE = G.max' hG ∧ 1 ∉ E ∧ 1 ∈ G ∧
      (F.face s E hE).IsInclusion (F.face s G hG) (F.inclusion i) (F.map s hE hG i) ∧
      QuasiIso (F.map s hE hG i) ∧ F.map s hE hG i ≠ 0 ∧ F.lastMap s hE ≠ 0 := by sorry

end PresentationFlag
end Masullo.ADI
