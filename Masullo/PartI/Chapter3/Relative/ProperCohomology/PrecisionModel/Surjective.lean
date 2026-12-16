module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Cochain

/-! ADII (9.3.1), Complete (I.3.5.5.2). Normalizing without changing
the value on forms and lifting exterior generators. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap S Habiro h
local notation "t(" A ")" => algebraMap Habiro A H

section

variable {P : Type} [CommRing P] (T : CosimplicialObject (ModuleCat.{0} P))

private theorem earlier {n : ℕ} (i j : Fin (n+1)) (h : j < i)
    (z : T.obj ⦋n+1⦌) (hz : T.σ j z = 0) :
    T.σ j (T.δ i.succ (T.σ i z)) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let a : Fin (n+1) := ⟨j.val, by omega⟩
    let b : Fin (n+1) := ⟨i.val-1, by omega⟩
    have hj : j = a.castSucc := rfl
    have hi : i = b.succ := Fin.ext (by simp only [b, Fin.val_succ]; omega)
    have hab : a ≤ b := by simp only [a, b, Fin.le_def]; omega
    rw [hj, hi]
    rw [hj] at hz
    have hh : a.castSucc.succ < b.succ.succ := by
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_lt_succ (Nat.lt_succ_of_le hab)
    have hid : T.δ b.succ.succ ≫ T.σ a.castSucc = T.σ a ≫ T.δ b.succ :=
      T.δ_comp_σ_of_gt' hh
    have he : T.σ a (T.σ b.succ z) = T.σ b (T.σ a.castSucc z) :=
      ConcreteCategory.congr_hom (T.σ_comp_σ hab).symm z
    exact (ConcreteCategory.congr_hom hid (T.σ b.succ z)).trans
      (show T.δ b.succ (T.σ a (T.σ b.succ z)) = 0 by rw [he, hz, map_zero, map_zero])

private theorem normalize_aux {N : Type} [AddCommGroup N] (n : ℕ)
    (g : T.obj ⦋n+1⦌ →+ N) (hg : ∀ (i : Fin (n+1)) z, g (T.δ i.succ z) = 0)
    (x : T.obj ⦋n+1⦌) (k : ℕ) (hk : k ≤ n+1) :
    ∃ y, g y = g x ∧ ∀ j : Fin (n+1), j.val < k → T.σ j y = 0 := by
  induction k with
  | zero => exact ⟨x, rfl, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ k ih =>
    obtain ⟨y, hy, hs⟩ := ih (by omega)
    let i : Fin (n+1) := ⟨k, hk⟩
    refine ⟨y - T.δ i.succ (T.σ i y), by rw [map_sub, hg, sub_zero, hy], ?_⟩
    intro j hj
    rw [map_sub]
    by_cases he : j = i
    · subst j
      exact sub_eq_zero.mpr (ConcreteCategory.congr_hom (T.δ_comp_σ_succ (i := i)).symm _)
    have hl : j < i := by
      have hn : j.val ≠ k := fun h => he (Fin.ext h)
      show j.val < k
      omega
    rw [earlier T i j hl y (hs j hl), hs j hl, sub_zero]

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "hA" => algebraMap S (A) h
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}
local notation "p(" V "," a ")" => P[d + (SimplexCategory.len a+1)*Finset.card (Subtype.val V)]

open RelFrame.Precision (gen gen_smul gen_induction map_gen)
open KaehlerDifferential
variable {B : Type} [CommRing B] (f : AdicCompletion
  (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h}) (Polynomial ℤ ⊗[ℤ] R) →+* B) (q : ℚ →+* B)
local notation "c" => f.comp (constIncl R)
local notation "X[" n "]" => HomologicalComplex.X (Functor.obj (relDeRham R) E) n
local notation "Y[" n "]" => Functor.obj (ModuleCat.extendScalars c) X[n]

local notation "K" => Functor.obj (relativeComplex F) E
local notation "Z" => Functor.obj (relativeModules F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "extC(" u ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars u) (ComplexShape.up ℕ)

variable (E)

private theorem normalize (hf : IsNilpotent (f hA)) (n : ℕ)
    (x : ((expandedNerve F).obj E).obj ⦋n⦌) :
    ∃ y : term (Z) n, forms F E f q hf n y.val = forms F E f q hf n x := by
  cases n with
  | zero => exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  | succ n =>
    obtain ⟨y, hy, hσ⟩ := normalize_aux (Z) n (N := ↥(Y[n+1]))
      (forms F E f q hf (n+1)) (forms_later F E f q hf) x (n+1) le_rfl
    exact ⟨⟨y, (mem_term (Z) n y).mpr (fun i => hσ i i.isLt)⟩, hy⟩

theorem wedge_lift (hf : IsNilpotent (f hA)) {n : ℕ} (x : Fin (n+1) → E.obj) :
    ∃ y : (K).X n, degree F E f q hf n (gen f _ y) = gen c X[n] (wedge E x) := by
  obtain ⟨z, hz⟩ := normalize F E f q hf n (word F E 1 (fun i => [x i]))
  let e := ((relativeNormalizationIso F).app E)
  let y := e.hom.f n z
  have he : entry F E n y = z.val :=
    congrArg Subtype.val (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom e.hom_inv_id n) z)
  refine ⟨y, ?_⟩
  rw [degree_gen, he, hz, forms_word, map_one, one_smul]
  simp only [List.prod_singleton]

private theorem wedge_span (n : ℕ) (P : ↥(⋀[E.obj]^n (KaehlerDifferential R E.obj)) → Prop)
    (hz : P 0) (ha : ∀ y z, P y → P z → P (y + z)) (hw : ∀ x, P (wedge E x)) (y) :
    P y := by
  have hy : y ∈ Submodule.span E.obj
      (exteriorPower.ιMulti E.obj n '' {a : Fin n → KaehlerDifferential R E.obj |
        Set.range a ⊆ Set.range (D R E.obj)}) := by
    rw [exteriorPower.ιMulti_span_of_span E.obj n _ (KaehlerDifferential.span_range_derivation R E.obj)]
    exact Submodule.mem_top
  suffices ∀ r : E.obj, P (r • y) by simpa only [one_smul] using this 1
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw', rfl⟩ := hy
    have h (i : Fin n) : ∃ a : E.obj, D R E.obj a = w i := hw' (Set.mem_range_self i)
    choose a h using h
    intro r
    simpa only [wedge, Fin.cons_zero, Fin.cons_succ, h] using hw (Fin.cons r a)
  | zero =>
    intro r
    rw [smul_zero]
    exact hz
  | add y z _ _ hy hz =>
    intro r
    rw [smul_add]
    exact ha _ _ (hy r) (hz r)
  | smul t y _ hy =>
    intro r
    rw [smul_smul]
    exact hy (r*t)

/-- Every form lifts degreewise, even over a non-flat rational coefficient algebra. -/
theorem degree_surjective (hf : IsNilpotent (f hA)) (n : ℕ) :
    Function.Surjective (degree F E f q hf n) := by
  let u := (degree F E f q hf n).hom
  have hgen (x : ↥(X[n])) : ∃ y, u y = gen c X[n] x := by
    refine wedge_span E n (fun z => ∃ y, u y = gen c X[n] z) ?_ ?_ ?_ x
    · exact ⟨0, (map_zero u).trans (map_zero (gen c X[n])).symm⟩
    · rintro z w ⟨v, hv⟩ ⟨v', hv'⟩
      exact ⟨v + v', (map_add u _ _).trans
        ((congrArg₂ (· + ·) hv hv').trans (map_add (gen c X[n]) z w).symm)⟩
    · intro a
      obtain ⟨v, hv⟩ := wedge_lift F E f q hf a
      exact ⟨gen f _ v, hv⟩
  intro z
  change ∃ y, u y = z
  induction z using gen_induction c X[n] with
  | ht b x =>
    obtain ⟨v, hv⟩ := hgen x
    exact ⟨b • v, by rw [map_smul, hv]⟩
  | ha x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, hv, hw]⟩

end Masullo.ADII.Scholze.RelativeTotal.Precision
