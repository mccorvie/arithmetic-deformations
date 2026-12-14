module

public import Masullo.GeneralBases.Sec6_SlotInterior

/-! Generators for forms on a truncated line, valid with arbitrary crystal
coefficients. A wedge containing the new direction can be moved to put it first. -/
noncomputable section
namespace Masullo.Slot
open CategoryTheory Crystalline
open scoped TensorProduct Pointwise Classical
universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]

variable {X : Cris S} {n : ℕ} (C : Line X n) (F : Crystal S)

private theorem span_range_d_eq_top (X : Cris S) :
    Submodule.span X.B (Set.range X.d) = ⊤ := by
  let p := Submodule.span X.B (Set.range X.d)
  have hq : p.mkQ = 0 := (X.d_universal (0 : Crystalline.DividedPowerDerivation A X.B
      (algebraMap A X.B) (X.Omega ⧸ p))).unique
    (fun b ↦ Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span ⟨b, rfl⟩))
    (fun _ ↦ rfl)
  rw [eq_top_iff]
  intro ω _
  have : p.mkQ ω = 0 := by rw [hq]; rfl
  exact (Submodule.Quotient.mk_eq_zero p).mp this

private theorem polyInd (P : C.Y.B → Prop) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (hm : ∀ (r : X.B) k, P (C.incl.hom r * C.Y.B.dividedPowers.dpow k C.t))
    (y : C.Y.B) : P y := by
  obtain ⟨z,rfl⟩ := C.onto y
  have h : z ∈ Submodule.span X.B (Set.range (PDPoly.lineBasis X.B)) :=
    (PDPoly.lineBasis X.B).span_eq.symm ▸ Submodule.mem_top
  suffices ∀ r : X.B, P (C.incl.hom r * C.quot z) by simpa only [map_one, one_mul] using this 1
  induction h using Submodule.span_induction with
  | mem z hz => obtain ⟨k,rfl⟩ := hz; rw [C.basis]; exact fun r ↦ hm r k
  | zero => intro r; rwa [map_zero, mul_zero]
  | add x y _ _ hx hy => intro r; rw [map_add, mul_add]; exact ha _ _ (hx r) (hy r)
  | smul a z _ h => intro r; rw [Algebra.smul_def, map_mul, C.coeff, ← mul_assoc, ← map_mul]; exact h _

private def param (u : Option X.B) : C.Y.B := u.elim C.t C.incl.hom

private theorem param_span :
    Submodule.span C.Y.B (Set.range fun u ↦ C.Y.d (param C u)) = ⊤ := by
  let p := Submodule.span C.Y.B (Set.range fun u ↦ C.Y.d (param C u))
  refine top_unique ?_
  rw [← span_range_d_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  refine polyInd C (fun z ↦ C.Y.d z ∈ p) ?_ ?_ ?_ y
  · rw [map_zero]; exact p.zero_mem
  · intro x z hx hz; rw [map_add]; exact p.add_mem hx hz
  intro r k
  rw [C.Y.d.leibniz]
  refine p.add_mem (p.smul_mem _ ?_) (p.smul_mem _ (Submodule.subset_span ⟨some r,rfl⟩))
  cases k with
  | zero =>
    rw [C.Y.B.dividedPowers.dpow_zero C.mem, C.Y.d.toDerivation.map_one_eq_zero]; exact p.zero_mem
  | succ k =>
    rw [C.Y.d.map_dpow _ (Nat.succ_pos _) _ C.mem]
    exact p.smul_mem _ (Submodule.subset_span ⟨none,rfl⟩)

private theorem form_span (Y : Cris S) {ι : Type u} (v : ι → Y.B)
    (hv : Submodule.span Y.B (Set.range fun i ↦ Y.d (v i)) = ⊤) (k : ℕ) :
    Submodule.span Y.B (Set.range fun w : Fin k → ι ↦ Y.wedge fun i ↦ Y.d (v (w i))) = ⊤ := by
  obtain ⟨E, hE⟩ := formsEquivExteriorPower Y k
  apply Submodule.map_injective_of_injective E.injective
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr E.surjective]
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span Y.B k Y.Omega hv]
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  choose c hc using fun i ↦ hw (Set.mem_range_self i)
  exact ⟨_, Set.mem_range_self c, (hE _).trans (congrArg _ (funext hc))⟩

private theorem tensor_ext {B V W N I : Type*} [CommRing B]
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] [AddCommGroup N]
    (e : I → W) (he : Submodule.span B (Set.range e) = ⊤)
    {f g : V ⊗[B] W →+ N} (h : ∀ m i, f (m ⊗ₜ[B] e i) = g (m ⊗ₜ[B] e i)) :
    f = g := by
  refine AddMonoidHom.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul m w =>
      have hw : w ∈ Submodule.span B (Set.range e) := he ▸ Submodule.mem_top
      revert m
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨b, rfl⟩ := hw; exact fun m ↦ h m b
      | zero => intro m; rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add w w' _ _ hw hw' =>
          intro m
          rw [TensorProduct.tmul_add, map_add, map_add, hw m, hw' m]
      | smul a w _ hw =>
          intro m
          rw [← TensorProduct.smul_tmul a m w]
          exact hw (a • m)


variable {N : Type*} [AddCommGroup N]

/-- Coefficients times wedges of exact one-forms determine additive maps. -/
public theorem word_ext (Y : Cris S) (k : ℕ)
    {f g : (F.value Y ⊗[Y.B] Y.forms k) →+ N}
    (h : ∀ m w, f (word F Y m w) = g (word F Y m w)) : f = g :=
  tensor_ext _ (form_span Y id (span_range_d_eq_top Y) k) h

/-- A polynomial coefficient from the crystal over X. -/
@[expose] public def Line.coeffPow (j : ℕ) (m : F.value X) :=
  C.Y.B.dividedPowers.dpow j C.t • res F C.incl m

private theorem coeffInd (P : F.value C.Y → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hc : ∀ j m, P (C.coeffPow F j m)) (x : F.value C.Y) : P x := by
  let := C.incl.hom.toRingHom.toAlgebra
  obtain ⟨e,he⟩ := crystalBaseChange F C.incl _ rfl
  obtain ⟨v,rfl⟩ := e.surjective x
  induction v using TensorProduct.inductionOn with
  | add a b ha' hb' => rw [map_add]; exact ha _ _ ha' hb'
  | tmul y m =>
    rw [he]
    refine polyInd C (fun z ↦ P (z • res F C.incl m)) ?_ ?_ ?_ y
    · rwa [zero_smul]
    · intro a b ha' hb'; rw [add_smul]; exact ha _ _ ha' hb'
    · intro r j
      rw [mul_comm, mul_smul]
      have hr : C.incl.hom r • res F C.incl m = res F C.incl (r • m) :=
        ((res F C.incl).map_smulₛₗ r m).symm
      rw [hr]; exact hc _ _

private theorem monomial_ext (k : ℕ)
    {f g : (F.value C.Y ⊗[C.Y.B] C.Y.forms k) →+ N}
    (h : ∀ j m (w : Fin k → Option X.B),
      f (word F C.Y (C.coeffPow F j m) (param C ∘ w)) =
      g (word F C.Y (C.coeffPow F j m) (param C ∘ w))) : f = g := by
  apply tensor_ext _ (form_span _ _ (param_span C) k)
  intro m w
  refine coeffInd C F (fun x ↦ f (word F C.Y x (param C ∘ w)) =
    g (word F C.Y x (param C ∘ w))) ?_ ?_ (fun j b ↦ h j b w) m
  · rw [word, TensorProduct.zero_tmul, map_zero, map_zero]
  · intro a b ha hb
    simp only [word, TensorProduct.add_tmul, map_add] at *
    rw [ha,hb]

/-- In degree zero there is only the horizontal generator with polynomial coefficient. -/
public theorem Line.ext_zero {f g : (F.value C.Y ⊗[C.Y.B] C.Y.forms 0) →+ N}
    (h : ∀ j m (w : Fin 0 → X.B), f (word F C.Y (C.coeffPow F j m) (C.incl.hom ∘ w)) =
      g (word F C.Y (C.coeffPow F j m) (C.incl.hom ∘ w))) : f = g := by
  apply monomial_ext C F 0
  intro j m w
  rw [Subsingleton.elim (param C ∘ w) (C.incl.hom ∘ (0 : Fin 0 → X.B))]
  exact h _ _ _

private theorem move_first (k : ℕ) (w : Fin (k+1) → C.Y.B)
    (m : F.value C.Y) (i : Fin (k+1)) (hi : i ≠ 0) :
    word F C.Y m (w ∘ Equiv.swap 0 i) = -word F C.Y m w := by
  obtain ⟨e,he⟩ := formsEquivExteriorPower C.Y (k+1)
  rw [word, word, ← TensorProduct.tmul_neg]
  apply congrArg (m ⊗ₜ[C.Y.B] ·)
  apply e.injective
  rw [map_neg, he, he]
  exact (exteriorPower.ιMulti C.Y.B (k+1)).map_swap (fun j ↦ C.Y.d (w j)) (Ne.symm hi)

/-- In positive degree the generators are horizontal wedges and those beginning with dt. -/
public theorem Line.ext_succ (k : ℕ) {f g : (F.value C.Y ⊗[C.Y.B] C.Y.forms (k+1)) →+ N}
    (h : ∀ j m (w : Fin (k+1) → X.B), f (word F C.Y (C.coeffPow F j m) (C.incl.hom ∘ w)) =
      g (word F C.Y (C.coeffPow F j m) (C.incl.hom ∘ w)))
    (hv : ∀ j m (w : Fin k → X.B),
      f (word F C.Y (C.coeffPow F j m) (Fin.cons C.t (C.incl.hom ∘ w))) =
      g (word F C.Y (C.coeffPow F j m) (Fin.cons C.t (C.incl.hom ∘ w)))) : f = g := by
  apply monomial_ext C F (k+1)
  intro j m w
  have h₀ (v : Fin (k+1) → Option X.B) (h₀ : v 0 = none) :
      f (word F C.Y (C.coeffPow F j m) (param C ∘ v)) =
      g (word F C.Y (C.coeffPow F j m) (param C ∘ v)) := by
    by_cases he : ∃ i : Fin k, v i.succ = none
    · obtain ⟨i,hi⟩ := he
      obtain ⟨e,ha⟩ := formsEquivExteriorPower C.Y (k+1)
      have hz : C.Y.wedge (fun l ↦ C.Y.d ((param C ∘ v) l)) = 0 := by
        apply e.injective
        rw [ha, map_zero]
        exact (exteriorPower.ιMulti C.Y.B (k+1)).map_eq_zero_of_eq _
          (by simp only [Function.comp_apply,h₀,hi]) (Fin.succ_ne_zero i)
      rw [word, hz, TensorProduct.tmul_zero, map_zero, map_zero]
    · push Not at he
      choose z hz using fun i ↦ Option.ne_none_iff_exists'.mp (he i)
      have hv' : param C ∘ v = Fin.cons C.t (C.incl.hom ∘ z) := by
        funext i
        refine Fin.cases ?_ (fun l ↦ ?_) i
        · rw [Function.comp_apply, h₀, Fin.cons_zero]; rfl
        · rw [Function.comp_apply, hz, Fin.cons_succ]; rfl
      rw [hv']; exact hv _ _ _
  by_cases hw : ∃ i, w i = none
  · obtain ⟨i,hi⟩ := hw
    by_cases he : i = 0
    · exact h₀ w (he ▸ hi)
    have ht := h₀ (w ∘ Equiv.swap 0 i) (by rw [Function.comp_apply, Equiv.swap_apply_left,hi])
    rw [← Function.comp_assoc, move_first C F k _ _ i he, map_neg, map_neg] at ht
    exact neg_injective ht
  · push Not at hw
    choose z hz using fun i ↦ Option.ne_none_iff_exists'.mp (hw i)
    have he : param C ∘ w = C.incl.hom ∘ z := by
      funext i; rw [Function.comp_apply, hz]; rfl
    rw [he]; exact h _ _ _

end Masullo.Slot
