module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Koszul
public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.BaseChange
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Retraction
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Words

/-! Evaluation on the augmented column, before and after reduction. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open CategoryTheory HomologicalComplex exteriorPower
open scoped TensorProduct Classical

universe u

variable {S M L ι : Type u} [CommRing S] [CommRing M] [CommRing L]
    [Algebra S M] [Algebra S L] [Fintype ι]
    (D : ι → M →ₗ[S] M)
    (ε : M →ₐ[S] L) (v : ι → L)

local notation "δ" => KaehlerDifferential.D S L
local notation "DR" => KaehlerDifferential.deRhamComplex S L
local notation "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "W" B:arg q:arg w:arg =>
  ιMulti B q (fun k => Finsupp.single (w k) (1 : B))

private theorem on_basis {N : Type u} [AddCommGroup N] [Module S N]
    (q : ℕ) (a b : M ⊗[S] Ω q →ₗ[S] N)
    (h : ∀ x (w : Fin q → ι), a (x ⊗ₜ[S] W S q w) = b (x ⊗ₜ[S] W S q w)) : a = b := by
  obtain ⟨t,ht⟩ := SlotKoszul.forms_equiv S M ι q
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := t.symm.surjective z
  induction z using SlotKoszul.word_induction with
  | hz => rw [map_zero, map_zero, map_zero]
  | ha _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
  | hw x w =>
    have he : t.symm (x • W M q w) = x ⊗ₜ[S] W S q w := t.symm_apply_eq.mpr (ht x w).symm
    exact (congrArg a he).trans ((h x w).trans (congrArg b he.symm))

private theorem word_step (q : ℕ) (x : M) (w : Fin q → ι) :
    slotD D q (x ⊗ₜ[S] W S q w) =
      ∑ i, D i x ⊗ₜ[S] W S (q+1) (Fin.cons i w) := by
  rw [slotD_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedgeLeft_ιMulti]
  congr 2
  funext k
  cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

private theorem differential (hd : ∀ x, δ (ε x) = ∑ i, ε (D i x) • δ (v i))
    (q : ℕ) (x : M) (w : Fin q → ι) :
    ((DR).d q (q+1)).hom (ε x • ιMulti L q (δ ∘ v ∘ w)) =
      ∑ i, ε (D i x) • ιMulti L (q+1) (δ ∘ v ∘ Fin.cons i w) := by
  let b : Fin (q+1) → L := Fin.cons (ε x) (v ∘ w)
  have he := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := S) q b
  have hf {X Y : Type u} (a : X → Y) (u : X) (t : Fin q → X) :
      a ∘ Fin.cons u t = Fin.cons (a u) (a ∘ t) := by
    funext k
    cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
  simp only [b, Fin.cons_zero, Fin.cons_succ] at he
  refine he.trans ?_
  change ιMulti L (q+1) (δ ∘ Fin.cons (ε x) (v ∘ w)) = _
  rw [hf, hd, SlotKoszul.differential_word]
  simp only [hf]

/-- Evaluation of a coefficient and substitution of the differentials of
the lifted coordinates. The map respects multiplication by coefficients. -/
public theorem evaluation (c : ∀ i j x, D i (D j x) = D j (D i x))
    (hd : ∀ x, δ (ε x) = ∑ i, ε (D i x) • δ (v i)) :
    ∃ a : column D c ⟶ DR,
      (∀ q (x : M) (w : Fin q → ι), a.f q (x ⊗ₜ[S] W S q w) =
        ε x • ιMulti L q (δ ∘ v ∘ w)) ∧
      ∀ q (x : M) (z : M ⊗[S] Ω q), a.f q (x • z) =
        (fun y : ↥(⋀[L]^q Ω[L⁄S]) => ε x • y) (a.f q z) := by
  choose g hg using fun q => SlotKoszul.substitution ε.toLinearMap (δ ∘ v) q
    (AddMonoidHom.id (⋀[L]^q Ω[L⁄S])) (fun r w => IsScalarTower.algebraMap_smul L r w)
  refine ⟨{ f q := ModuleCat.ofHom (g q)
            comm' q k h := ?_ }, hg, ?_⟩
  · obtain rfl : q+1 = k := h
    apply ModuleCat.hom_ext
    change ((DR).d q (q+1)).hom.comp (g q) = (g (q+1)).comp ((column D c).d q (q+1)).hom
    rw [column_d]
    apply on_basis
    intro x w
    rw [KaehlerDifferential.deRhamComplex_d]
    change KaehlerDifferential.deRhamDifferential (A := S) q (g q (x ⊗ₜ[S] W S q w)) =
      g (q+1) (slotD D q (x ⊗ₜ[S] W S q w))
    simp only [word_step, map_sum, hg, AddMonoidHom.id_apply, AlgHom.toLinearMap_apply]
    have H := differential D ε v hd q x w
    rw [KaehlerDifferential.deRhamComplex_d] at H
    exact H
  · intro q x z
    have h : (g q).comp (x • (LinearMap.id (R := S) (M := M ⊗[S] Ω q))) = ε x • g q := by
      apply on_basis
      intro y w
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.smul_tmul', smul_eq_mul, hg, LinearMap.smul_apply, hg]
      simp only [AddMonoidHom.id_apply, AlgHom.toLinearMap_apply, map_mul, mul_smul]
    exact LinearMap.congr_fun h z

private theorem eval_quasi (c : ∀ i j x, D i (D j x) = D j (D i x))
    (hd : ∀ x, δ (ε x) = ∑ i, ε (D i x) • δ (v i))
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (Y : ι → M) (hY : ∀ i j, D i (Y j) = if i = j then 1 else 0)
    (he : ∀ j, ε (Y j) = v j)
    (b : L →ₐ[S] M) (hb : ∀ x, ε (b x) = x)
    (hp : let U := b.comp ε
      let z := fun (s : Finset ι) j => if j ∈ s then U (Y j) else Y j
      ∃ F : Finset ι → M → M, (∀ x, F ∅ x = x) ∧ (∀ x, F Finset.univ x = U x) ∧
      ∀ s i, i ∉ s → ∃ I : M →ₗ[S] M, (∀ x, I (D i x) = F (insert i s) x - F s x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z s j)) +
          F (insert i s) x * D k (z (insert i s) i - z s i))
    {C : CochainComplex (ModuleCat.{u} S) ℕ}
    (e : ∀ q, (⋀[L]^q Ω[L⁄S]) ≃ₗ[S] C.X q)
    (a : column D c ⟶ C)
    (ha : ∀ q (x : M) (w : Fin q → ι), a.f q (x ⊗ₜ[S] W S q w) =
      e q (ε x • ιMulti L q (δ ∘ v ∘ w))) : QuasiIso a := by
  choose t ht using SlotKoszul.forms_equiv S M ι
  have hw (q : ℕ) (x : M) (w : Fin q → ι) :
      (t q).symm (x • W M q w) = x ⊗ₜ[S] W S q w := (t q).symm_apply_eq.mpr (ht q x w).symm
  have hs (q : ℕ) := SlotKoszul.graded_section D ε b (S := S)
    (fun x => ⟨x,rfl⟩) hD v hb hd q (e q).toLinearMap.toAddMonoidHom (e q).bijective
    (fun r w => (congrArg (e q) (IsScalarTower.algebraMap_smul L r w)).trans (map_smul _ _ _))
    ((a.f q).hom.comp (t q).symm.toLinearMap)
    (fun x w => (congrArg (a.f q) (hw q x w)).trans (ha q x w))
  choose l hl hl' using hs
  refine SlotKoszul.path_quasi a t l D hD (fun q x w => x ⊗ₜ[S] W S q w)
    ht ?_ Y (b.comp ε) hY hl ?_ hp
  · intro q x w
    exact (LinearMap.congr_fun (column_d D c q) _).trans (word_step D q x w)
  · intro q x w
    have H := hl' q x w
    change l q (a.f q ((t q).symm (x • W M q w))) = _ at H
    rw [hw] at H
    have hh : (b.comp ε) ∘ Y = b ∘ v := funext fun j => congrArg b (he j)
    rw [← Function.comp_assoc (b.comp ε) Y, hh]
    exact H

variable {N : Type u} [CommRing N] [Algebra S N] (p : ℕ)
    (r : M →ₐ[S] N) (D' : ι → N →ₗ[S] N)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p : S)) (ComplexShape.up ℕ)
local notation "B" => L ⧸ Ideal.span {(p : L)}
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : L)})
local notation "δ'" => KaehlerDifferential.D S B
open scoped Pointwise
local notation:max "mk" q:arg => Submodule.mkQ ((p : S) •
  (⊤ : Submodule S (⋀[L]^q Ω[L⁄S])))

private theorem reduced_rule (hd : ∀ x, δ (ε x) = ∑ i, ε (D i x) • δ (v i))
    (hr : Function.Surjective r) (hc : ∀ i x, D' i (r x) = r (D i x))
    (ε' : N →ₐ[S] B) (he : ∀ x, ε' (r x) = π (ε x)) (x : N) :
    δ' (ε' x) = ∑ i, ε' (D' i x) • δ' (π (v i)) := by
  obtain ⟨x,rfl⟩ := hr x
  have h := congrArg (KaehlerDifferential.map S S L B) (hd x)
  simp only [KaehlerDifferential.map_D, map_sum, map_smul] at h
  simp only [hc, he]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (IsScalarTower.algebraMap_smul B (ε (D i x)) (δ' (π (v i)))).symm

/-- Evaluation on the reduced column is a quasi-isomorphism
if a section is connected to the identity by coordinate paths.
Its values on lifts agree with the integral evaluation. -/
public theorem evaluation_mod (c : ∀ i j x, D i (D j x) = D j (D i x))
    (hd : ∀ x, δ (ε x) = ∑ i, ε (D i x) • δ (v i))
    (a : column D c ⟶ DR)
    (ha : ∀ q (x : M) (w : Fin q → ι), a.f q (x ⊗ₜ[S] W S q w) =
      ε x • ιMulti L q (δ ∘ v ∘ w))
    (hr : Function.Surjective r) (hc : ∀ i x, D' i (r x) = r (D i x))
    (c' : ∀ i j x, D' i (D' j x) = D' j (D' i x))
    (hD : ∀ i x y, D' i (x*y) = x * D' i y + y * D' i x)
    (ε' : N →ₐ[S] B) (he : ∀ x, ε' (r x) = π (ε x))
    (Y : ι → N) (hY : ∀ i j, D' i (Y j) = if i = j then 1 else 0)
    (hy : ∀ j, ε' (Y j) = π (v j))
    (b : B →ₐ[S] N) (hb : ∀ x, ε' (b x) = x)
    (hp : let U := b.comp ε'
      let z := fun (s : Finset ι) j => if j ∈ s then U (Y j) else Y j
      ∃ F : Finset ι → N → N, (∀ x, F ∅ x = x) ∧ (∀ x, F Finset.univ x = U x) ∧
      ∀ s i, i ∉ s → ∃ I : N →ₗ[S] N, (∀ x, I (D' i x) = F (insert i s) x - F s x) ∧
        ∀ x k, D' k (I x) = (∑ j, I (D' j x) * D' k (z s j)) +
          F (insert i s) x * D' k (z (insert i s) i - z s i)) :
    ∃ g : column D' c' ⟶ (red).obj DR, QuasiIso g ∧
      ∀ q (x : M ⊗[S] Ω q), g.f q (r.toLinearMap.rTensor _ x) = mk q (a.f q x) := by
  choose t ht using forms_mod S L p
  let e (q) : (⋀[B]^q Ω[B⁄S]) ≃ₗ[S] ((red).obj DR).X q := (t q).symm
  choose g hg using fun q => SlotKoszul.substitution ε'.toLinearMap (δ' ∘ (π) ∘ v) q
    (e q).toLinearMap.toAddMonoidHom (fun z w =>
      (congrArg (e q) (IsScalarTower.algebraMap_smul B z w)).trans (map_smul _ _ _))
  have lift (q) (x : M ⊗[S] Ω q) :
      g q (r.toLinearMap.rTensor _ x) = mk q (a.f q x) := by
    have h : (g q).comp (r.toLinearMap.rTensor _) = (mk q).comp (a.f q).hom := by
      apply on_basis
      intro y w
      refine (congrArg (g q) (LinearMap.rTensor_tmul _ _ _ _)).trans ?_
      refine (hg q (r y) w).trans ?_
      refine Eq.trans ?_ (congrArg (mk q) (ha q y w).symm)
      change (t q).symm (ε' (r y) • ιMulti B q (δ' ∘ (π) ∘ v ∘ w)) = _
      rw [he]
      exact (t q).symm_apply_eq.mpr (ht q _ _).symm
    exact LinearMap.congr_fun h x
  have comm (q : ℕ) (x : N ⊗[S] Ω q) : ((red).obj DR).d q (q+1) (g q x) =
      g (q+1) (slotD D' q x) := by
    obtain ⟨x,rfl⟩ := LinearMap.rTensor_surjective (Ω q) (show Function.Surjective r.toLinearMap from hr) x
    rw [lift, slotD_map D D' _ hc, lift]
    have h := ConcreteCategory.congr_hom (a.comm q (q+1)) x
    change (DR).d q (q+1) (a.f q x) = a.f (q+1) (((column D c).d q (q+1)).hom x) at h
    rw [column_d] at h
    exact congrArg (mk (q+1)) h
  let b' : column D' c' ⟶ (red).obj DR :=
    { f q := ModuleCat.ofHom (g q)
      comm' q k h := by
        obtain rfl : q+1 = k := h
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (comm q x).trans (congrArg (g (q+1)) (LinearMap.congr_fun (column_d D' c' q) x).symm) }
  exact ⟨b', eval_quasi D' ε' ((π) ∘ v) c' (reduced_rule D ε v p r D' hd hr hc ε' he)
    hD Y hY hy b hb hp e b' hg, lift⟩

end Masullo.ADIV.PrimeComparison.Poincare
