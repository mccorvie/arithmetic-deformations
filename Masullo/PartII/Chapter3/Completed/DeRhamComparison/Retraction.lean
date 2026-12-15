module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Section
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! A graded retraction whose composite is homotopic to the identity. -/
noncomputable section
namespace Masullo.ADIV.SlotKoszul
open CategoryTheory CategoryTheory.Limits exteriorPower
open scoped Classical
universe u

private theorem retract_quasi {C : Type*} [Category C] [Abelian C]
    {K L : CochainComplex C ℕ} (a : K ⟶ L) (b : ∀ n, L.X n ⟶ K.X n)
    (hb : ∀ n, b n ≫ a.f n = 𝟙 _)
    (h : ∀ n, K.X (n+1) ⟶ K.X n)
    (hz : a.f 0 ≫ b 0 = K.d 0 1 ≫ h 0 + 𝟙 _)
    (hh : ∀ n, a.f (n+1) ≫ b (n+1) =
      K.d (n+1) (n+2) ≫ h (n+1) + h n ≫ K.d n (n+1) + 𝟙 _) :
    QuasiIso a := by
  have he (p) : a.f p ≫ b p ≫ K.d p (p+1) = K.d p (p+1) ≫ a.f (p+1) ≫ b (p+1) := by
    rw [hh p, Preadditive.comp_add, Preadditive.comp_add, K.d_comp_d_assoc, zero_comp, zero_add,
      Category.comp_id, ← Category.assoc]
    cases p with
    | zero => rw [hz, Preadditive.add_comp, Category.id_comp, Category.assoc]
    | succ p =>
      rw [hh, Preadditive.add_comp, Preadditive.add_comp, Category.id_comp, Category.assoc,
        Category.assoc, K.d_comp_d, comp_zero, add_zero]
  let g : L ⟶ K :=
    { f := b
      comm' := by
        intro i j hij
        obtain rfl : i+1 = j := hij
        have h := congrArg (b i ≫ ·) (he i)
        rwa [← Category.assoc, hb, Category.id_comp, ← Category.assoc (K.d _ _), ← a.comm,
          Category.assoc (a.f _), ← Category.assoc, hb, Category.id_comp] at h }
  have hi : g ≫ a = 𝟙 L := HomologicalComplex.Hom.ext (funext hb)
  let H : Homotopy (a ≫ g) (𝟙 K) :=
    { hom i := match i with
        | 0 => fun _ => 0
        | n+1 => Pi.single (M := fun j => K.X (n+1) ⟶ K.X j) n (h n)
      zero i j hij := by
        cases i with
        | zero => rfl
        | succ n => exact Pi.single_eq_of_ne (fun e : j = n => hij (by subst j; rfl)) _
      comm i := by
        cases i with
        | zero =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, Pi.single_eq_same, add_zero, g]
            using hz
        | succ n =>
          simpa only [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
            HomologicalComplex.id_f, HomologicalComplex.comp_f, Pi.single_eq_same, g] using hh n }
  exact homotopyEquivalences_le_quasiIso _ _ _ ⟨⟨a, g, H, Homotopy.ofEq hi⟩, rfl⟩

variable {R M ι : Type u} [CommRing R] [CommRing M] [Algebra R M] [Fintype ι]
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (a : K ⟶ L)
    (t : ∀ p, K.X p ≃ₗ[R] (⋀[M]^p (ι →₀ M)))
    (b : ∀ p, L.X p →ₗ[R] (⋀[M]^p (ι →₀ M)))
local notation "Ω" p:arg => (⋀[M]^(p) (ι →₀ M))
local notation "e" => (fun j : ι => Finsupp.single j (1 : M))

private def stepMap (p : ℕ) : Ω p →ₗ[R] Ω (p+1) :=
  (t (p+1)).toLinearMap.comp ((K.d p (p+1)).hom.comp (t p).symm.toLinearMap)

private theorem stepMap_sq (p : ℕ) (x : Ω p) :
    stepMap t (p+1) (stepMap t p x) = 0 := by
  have h : (K.d (p+1) (p+2)) (K.d p (p+1) ((t p).symm x)) = 0 :=
    ConcreteCategory.congr_hom (K.d_comp_d p (p+1) (p+2)) _
  simp only [stepMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact (congrArg (t (p+2)) h).trans (map_zero _)

private theorem via_words (hb : ∀ p x, a.f p ((t p).symm (b p x)) = x)
    (h : ∀ p, Ω (p+1) →ₗ[R] Ω p)
    (hh : ∀ p (x : M) (w : Fin p → ι), let y := x • ιMulti M p (e ∘ w)
      h p (stepMap t p y) + (match p, y with
        | 0, _ => 0
        | q+1, z => stepMap t q (h q z)) = b p (a.f p ((t p).symm y)) - y) :
    QuasiIso a := by
  let g (p) : L.X p ⟶ K.X p := ModuleCat.ofHom ((t p).symm.toLinearMap.comp (b p))
  let H (p) : K.X (p+1) ⟶ K.X p :=
    ModuleCat.ofHom ((t p).symm.toLinearMap.comp ((h p).comp (t (p+1)).toLinearMap))
  refine retract_quasi a g (fun p => ModuleCat.hom_ext (LinearMap.ext (hb p))) H ?_ ?_
  · have he (y : Ω 0) : b 0 (a.f 0 ((t 0).symm y)) = h 0 (stepMap t 0 y) + y := by
      induction y using word_induction with
      | hz => simp only [map_zero, add_zero]
      | ha x y hx hy => simp only [map_add, hx, hy]; abel
      | hw x w => exact (sub_eq_iff_eq_add.mp (by simpa only [add_zero] using (hh 0 x w).symm))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (t 0).injective
    change t 0 ((t 0).symm (b 0 (a.f 0 x))) =
      t 0 ((t 0).symm (h 0 (t 1 (K.d 0 1 x))) + x)
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have h0 := he (t 0 x)
    unfold stepMap at h0
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using h0
  · intro p
    have he (y : Ω (p+1)) : b (p+1) (a.f (p+1) ((t (p+1)).symm y)) =
        h (p+1) (stepMap t (p+1) y) + stepMap t p (h p y) + y := by
      induction y using word_induction with
      | hz => simp only [map_zero, add_zero]
      | ha x y hx hy => simp only [map_add, hx, hy]; abel
      | hw x w => exact sub_eq_iff_eq_add.mp (hh (p+1) x w).symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (t (p+1)).injective
    change t (p+1) ((t (p+1)).symm (b (p+1) (a.f (p+1) x))) =
      t (p+1) ((t (p+1)).symm (h (p+1) (t (p+2) (K.d (p+1) (p+2) x))) +
        K.d p (p+1) ((t p).symm (h p (t (p+1) x))) + x)
    rw [map_add, map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have h0 := he (t (p+1) x)
    unfold stepMap at h0
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using h0

/-- The path on coefficients gives a homotopy inverse provided the lifted forms
split evaluation and act by the endpoint gradients on coordinate words. -/
public theorem path_quasi (D : ι → M →ₗ[R] M)
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (W : ∀ p, M → (Fin p → ι) → K.X p)
    (ht : ∀ p x w, t p (W p x w) = x • ιMulti M p (e ∘ w))
    (hd : ∀ p x w, K.d p (p+1) (W p x w) =
      ∑ i, W (p+1) (D i x) (Fin.cons i w))
    (Y : ι → M) (U : M → M) (hY : ∀ i j, D i (Y j) = if i = j then 1 else 0)
    (hb : ∀ p x, a.f p ((t p).symm (b p x)) = x)
    (hb' : ∀ p x w, b p (a.f p (W p x w)) = U x • ιMulti M p (grad D ∘ U ∘ Y ∘ w))
    (hp : let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
      ∃ F : Finset ι → M → M, (∀ x, F ∅ x = x) ∧ (∀ x, F Finset.univ x = U x) ∧
      ∀ S i, i ∉ S → ∃ I : M →ₗ[R] M, (∀ x, I (D i x) = F (insert i S) x - F S x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z S j)) +
          F (insert i S) x * D k (z (insert i S) i - z S i)) : QuasiIso a := by
  let z (S : Finset ι) j := if j ∈ S then U (Y j) else Y j
  have hz (S : Finset ι) (i j) (h : j ≠ i) : z (insert i S) j = z S j := by
    simp only [z, Finset.mem_insert, h, false_or]
  have h0 : grad D ∘ Y = e := by
    funext j
    ext k
    rw [Function.comp_apply, grad_eval, hY, Finsupp.single_apply]
    by_cases he : k = j
    · subst j; rfl
    rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
  have ht' (p x w) : (t p).symm (x • ιMulti M p (e ∘ w)) = W p x w :=
    (t p).symm_apply_eq.mpr (ht p x w).symm
  have hd' (p x w) : stepMap t p (x • ιMulti M p (e ∘ w)) =
      ∑ i, D i x • wedgeLeft (e i) p (ιMulti M p (e ∘ w)) := by
    change t (p+1) (K.d p (p+1) ((t p).symm _)) = _
    rw [ht', hd, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ht, wedgeLeft_ιMulti]
    have he : e ∘ Fin.cons i w = Fin.cons (e i) (e ∘ w) := by
      funext k
      cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    rw [he]
  obtain ⟨F,he,hu,hI⟩ := hp
  obtain ⟨h,hh⟩ := moves D (stepMap t) hD hd' (stepMap_sq t) z F hz hI Finset.univ
  refine via_words a t b hb h fun p x w => ?_
  refine (hh p x w).trans ?_
  dsimp only
  have h1 : z Finset.univ = U ∘ Y := by funext j; simp [z]
  have h2 : z ∅ = Y := by funext j; simp [z]
  rw [hu, he, h1, h2, ht', hb', ← Function.comp_assoc (grad D) Y, h0]
  rfl
end Masullo.ADIV.SlotKoszul
