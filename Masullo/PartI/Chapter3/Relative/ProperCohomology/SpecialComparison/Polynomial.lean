module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Tensor
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.PolynomialColumn_Relative
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Envelope

/-! A joint PD polynomial presentation of the last tensor factor. The
coefficients are the preceding compatible envelope, before completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Crystalline PDPoly
open Affine.ClassicalCech Affine.ClassicalCech.Column
open scoped PiTensorProduct

section Polynomials

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "B" => PDPoly D d
local notation "P" => polynomialPD D d

/-- Expand in the divided monomial basis. It suffices to check positive
joint powers of the variables, coefficients, sums and products. -/
theorem joint_induction (p : B → Prop)
    (hc : ∀ a : D, p (algebraMap D B a))
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hγ : ∀ i k, p ((P).dividedPowers.dpow (k + 1) (X D d i))) (x : B) : p x := by
  have h0 : p 0 := by simpa only [map_zero] using hc 0
  have h1 : p 1 := by simpa only [map_one] using hc 1
  rw [← (basis D d).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_induction _ p hadd h0 fun α _ ↦ ?_
  rw [Algebra.smul_def, basis_apply]
  refine hmul _ _ (hc _) (Finset.prod_induction _ p hmul h1 fun i _ ↦ ?_)
  rw [← polynomial_dpow_X]
  cases α i with
  | zero => rwa [(P).dividedPowers.dpow_zero (polynomial_X_mem D d i)]
  | succ k => exact hγ i k


private theorem residue (x : P) :
    ∃ a : D, x - polynomialCoeff D d a ∈ (P).ideal := by
  let I : Ideal B := (P).ideal
  let c : D →+* B := (polynomialCoeff D d).toRingHom
  let q := Ideal.Quotient.mk I
  suffices h : q x ∈ (q.comp c).range by
    obtain ⟨a,ha⟩ := h
    exact ⟨a, Ideal.Quotient.eq.mp ha.symm⟩
  refine joint_induction D d (fun y => q y ∈ (q.comp c).range) ?_ ?_ ?_ ?_ x
  · intro a
    exact ⟨a, congrArg q (polynomialCoeff_apply D d a)⟩
  · intro y z hy hz
    rw [map_add]
    exact (q.comp c).range.add_mem hy hz
  · intro y z hy hz
    rw [map_mul]
    exact (q.comp c).range.mul_mem hy hz
  · intro i k
    have h : (P).dividedPowers.dpow (k+1) (X D d i) ∈ I :=
      (P).dividedPowers.dpow_mem (Nat.succ_ne_zero _) (polynomial_X_mem D d i)
    exact (show q _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h).symm ▸
      (q.comp c).range.zero_mem

end Polynomials

section Generated

variable {K : Type} [CommRing K]
local notation "Z₀" => botDPRing K
variable (U : Presentation K) {n : ℕ}
local notation "T" => PiTensorProduct (botDPRing K) (fun _ : Fin (n+1) => Presentation.P U)
local notation "ε" => AffineCris.tensorAugmentation (Presentation.base U) (Presentation.π U) n
local notation "D" => CompatibleTarget.object (envelope U n)
local notation "ι(" t ")" => System.of (pdSystem (DividedPowerRing.dividedPowers t))

theorem vertex_difference (i j : Fin (n+1)) (x : U.P) :
    U.vertex i x - U.vertex j x ∈ (D).ideal := by
  let v (l : Fin (n+1)) : U.P →ₐ[Z₀] T := PiTensorProduct.singleAlgHom (R := Z₀) (A := fun _ : Fin (n+1) => U.P) l
  have hv (l : Fin (n+1)) : ε (v l x) = U.π x :=
    AlgHom.congr_fun ((AffineCris.exists_tensorAugmentation U.base U.π n).exists.choose_spec l) x
  have h : v i x - v j x ∈ RingHom.ker (ε).toRingHom := by
    change ε (v i x - v j x) = 0
    rw [map_sub, hv, hv, sub_self]
  have he := (U.envelope n).carries (Ideal.mem_map_of_mem (U.envelope n).map h)
  rw [map_sub] at he
  exact he


private theorem tprod_vertex (v : Fin (n+1) → U.P) :
    (U.envelope n).map (PiTensorProduct.tprod Z₀ v) = ∏ i, U.vertex i (v i) := by
  let t : (Fin (n+1) → U.P) →* T := PiTensorProduct.tprodMonoidHom Z₀
  have h := congrArg ((U.envelope n).map.toMonoidHom.comp t) (Finset.univ_prod_mulSingle v)
  rw [map_prod] at h
  exact h.symm

private theorem scaled_vertex (r : Z₀) (v : Fin (n+1) → U.P) :
    ∃ w : Fin (n+1) → U.P,
      (U.envelope n).map (r • PiTensorProduct.tprod Z₀ v) = ∏ i, U.vertex i (w i) := by
  refine ⟨Function.update v 0 (r • v 0), ?_⟩
  rw [← tprod_vertex, MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply]


private theorem surjective {B : DividedPowerRing.{0}} (p : B ⟶ D)
    (hp : ∀ y : B, p y ∈ (D).ideal → y ∈ B.ideal)
    (hv : ∀ i x, U.vertex i x ∈ p.toRingHom.range) : Function.Surjective p.toRingHom := by
  let V := p.toRingHom.range
  have h (a : T) : (U.envelope n).map a ∈ V := by
    induction a using PiTensorProduct.induction_on with
    | add a b e e' => rw [map_add]; exact V.add_mem e e'
    | smul_tprod r v =>
      obtain ⟨w, hw⟩ := U.scaled_vertex r v
      rw [hw]
      exact V.prod_mem fun i _ => hv i _
  let γ := (D).dividedPowers
  have hu (k : ℕ) (x : D) (hx : x ∈ V) (hi : x ∈ (D).ideal) : γ.dpow k x ∈ V := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_, p.isDPMorphism.map_dpow (hp y hi)⟩
  let δ := DividedPowerRing.restrictDividedPowers (D).ideal γ V hu
  let C := DividedPowerRing.of V ((D).ideal.comap V.subtype) δ
  let inc : C ⟶ D :=
    { toRingHom := V.subtype
      ideal_comp := Ideal.map_comap_le
      dpow_comp := fun {k} x hx => by
        show γ.dpow k x.val = (δ.dpow k x).val
        dsimp only [δ, DividedPowerRing.restrictDividedPowers]
        rw [dite_eq_left hx] }
  let b := (U.envelope n).map.codRestrict V h
  have hb : (RingHom.ker (ε).toRingHom).map b ≤ C.ideal := Ideal.map_le_iff_le_comap.mpr
    fun x hx => (U.envelope n).carries (Ideal.mem_map_of_mem _ hx)
  obtain ⟨g,hg,-⟩ := U.envelopeLift C b hb
  have he : g ≫ inc = 𝟙 _ := U.vertex_ext _ _ fun i x =>
    congrArg Subtype.val (RingHom.congr_fun hg (PiTensorProduct.singleAlgHom i x))
  exact fun z => RingHom.mem_range.mp (show z ∈ V from
    (show inc (g z) = z from ConcreteCategory.congr_hom he z) ▸
      (show inc (g z) ∈ V from (g z).property))

end Generated

variable {K : Type} [CommRing K]
local notation "Z₀" => botDPRing K
variable (U : Presentation K) (n : ℕ)
local notation "D" => CompatibleTarget.object (envelope U n)
local notation "D'" => CompatibleTarget.object (envelope U (n+1))
local notation "insertOld" => substitution (refl U)
  (Fin.castSucc : Fin (n+1) → Fin (n+2))

private theorem reflects {m : ℕ} (p : polynomialPD D m ⟶ D')
    (hc : polynomialCoeff D m ≫ p = insertOld)
    (x : polynomialPD D m) (hx : p x ∈ (D').ideal) : x ∈ (polynomialPD D m).ideal := by
  let r := substitution U.refl (Fin.lastCases (0 : Fin (n+1)) id : Fin (n+2) → Fin (n+1))
  have hr : insertOld ≫ r = 𝟙 _ := by
    apply U.vertex_ext
    intro i a
    rw [ConcreteCategory.comp_apply, substitution_vertex]
    dsimp only [r]
    rw [substitution_vertex, Fin.lastCases_castSucc]
    rfl
  obtain ⟨a, ha⟩ := residue D m x
  have h := p.ideal_comp (Ideal.mem_map_of_mem _ ha)
  rw [map_sub] at h
  have hm := r.ideal_comp (Ideal.mem_map_of_mem _ ((D').ideal.sub_mem hx h))
  erw [sub_sub_cancel] at hm
  have he : r (p (polynomialCoeff D m a)) = a :=
    ConcreteCategory.congr_hom (show (polynomialCoeff D m ≫ p) ≫ r = 𝟙 _ by rw [hc, hr]) a
  erw [he] at hm
  exact ((polynomialPD D m).ideal.sub_mem_iff_left ((polynomialCoeff D m).ideal_comp
    (Ideal.mem_map_of_mem _ hm))).mp ha

/-- Present one additional vertex by its differences from vertex zero.
The projection is surjective and reflects membership in the PD ideal. -/
theorem joint_presentation [Algebra.FiniteType (botDPRing K) U.P] :
    ∃ m : ℕ, ∃ p : polynomialPD D m ⟶ D',
      polynomialCoeff D m ≫ p = insertOld ∧ Function.Surjective p.toRingHom ∧
      (D').ideal.comap p.toRingHom = (polynomialPD D m).ideal := by
  obtain ⟨m,π,hπ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := Z₀)
    (S := U.P)).mp inferInstance
  let v := U.vertex (Fin.last (n+1))
  let a := fun i => π (MvPolynomial.X i)
  obtain ⟨p, ⟨hc,hx⟩, -⟩ := polynomialPD_lift D m D' insertOld
    (fun i => ⟨v (a i) - U.vertex 0 (a i), U.vertex_difference _ _ _⟩)
  have hr := U.reflects n p hc
  refine ⟨m,p,hc,U.surjective p hr ?_,
    le_antisymm (fun x h => hr x h) (Ideal.map_le_iff_le_comap.mp p.ideal_comp)⟩
  have ho (i : Fin (n+1)) (x : U.P) : U.vertex i.castSucc x ∈ p.toRingHom.range :=
    ⟨polynomialCoeff D m (U.vertex i x), (ConcreteCategory.congr_hom hc _).trans
      (substitution_vertex _ _ _ _)⟩
  intro i
  induction i using Fin.lastCases with
  | cast j => exact ho j
  | last =>
    intro x
    obtain ⟨y, rfl⟩ := hπ x
    change v (π y) ∈ p.toRingHom.range
    induction y using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      exact (U.vertex_base (Fin.last (n+1)) c).symm ▸
        ((U.vertex_base (0 : Fin (n+1)).castSucc c) ▸ ho 0 (algebraMap Z₀ U.P c))
    | add a b ha hb =>
      rw [map_add, map_add]
      exact p.toRingHom.range.add_mem ha hb
    | mul_X y i hy =>
      rw [map_mul, map_mul]
      refine p.toRingHom.range.mul_mem hy ?_
      have hd : v (a i) - U.vertex 0 (a i) ∈ p.toRingHom.range := ⟨_, hx i⟩
      have h := p.toRingHom.range.add_mem hd (show U.vertex 0 (a i) ∈ p.toRingHom.range from ho 0 _)
      rwa [sub_add_cancel] at h

end Masullo.ADII.Scholze.SpecialComparison.Presentation
