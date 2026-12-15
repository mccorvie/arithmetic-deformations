module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.NormalCone.Translation

/-!
Complete, Theorem I.1.6.3.1, p. 44, lines 3129–3138. On points over
any algebra of the base, the normal bundle is the quotient of the
ambient vectors by the tangent vectors. In the block presentation each
tangent vector occurs at all the vertices simultaneously.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent.NormalCone

open MvPolynomial
open _root_.Masullo.ADII.Affine

section Vectors

variable {r : ℕ} {L : Type} [CommRing L]
local notation "P" => MvPolynomial (Fin r) L
variable (I : Ideal (MvPolynomial (Fin r) L))
local notation "B" => (P ⧸ I)
local notation "N" => SymmetricAlgebra B (Ideal.Cotangent I)
local notation "q" => Ideal.Quotient.mk I
local notation "lin" => SymmetricAlgebra.ι B (Ideal.Cotangent I)
variable {T : Type} [CommRing T] [Algebra (MvPolynomial (Fin r) L ⧸ I) T]
local notation "x" => (RingHom.comp (algebraMap B T) q)

private def directional (v : Fin r → T) : P →+ T where
  toFun f := ∑ i, x (pderiv i f) * v i
  map_zero' := by simp only [map_zero, zero_mul, Finset.sum_const_zero]
  map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]

private theorem directional_mul (v : Fin r → T) (f g : P) :
    directional I v (f * g) = x f * directional I v g + x g * directional I v f := by
  change (∑ i, x (pderiv i (f * g)) * v i) =
    x f * (∑ i, x (pderiv i g) * v i) + x g * (∑ i, x (pderiv i f) * v i)
  simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem directional_X (v : Fin r → T) (i : Fin r) :
    directional I v (X i) = v i := by
  change (∑ j, x (pderiv j (X i)) * v j) = _
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self, map_one, one_mul]
  · intro j _ h
    rw [pderiv_X_of_ne (Ne.symm h), map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem point_exists (v : Fin r → T) :
    ∃ F : N →ₐ[B] T, ∀ f : I, F (lin (I.toCotangent f)) = directional I v f.val := by
  have h (f : P) (hf : f ∈ I) : x f = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  obtain ⟨F, hF, hf⟩ := symmetric_lift I x h (fun f => directional I v f.val)
    (fun a b => map_add _ a.val b.val) (fun a f => by
      change directional I v (a * f.val) = _
      rw [directional_mul, h _ f.property, zero_mul, add_zero])
  have hc (b : B) : F (algebraMap B N b) = algebraMap B T b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hF f
  exact ⟨{ toRingHom := F, commutes' := hc }, hf⟩

/-- The point of the normal bundle determined by an ambient vector. -/
def normalPoint (v : Fin r → T) : N →ₐ[B] T := (point_exists I v).choose

/-- Evaluation of a linear conormal function is the directional derivative. -/
theorem normalPoint_apply (v : Fin r → T) (f : I) :
    normalPoint I v (lin (I.toCotangent f)) = ∑ i, x (pderiv i f.val) * v i :=
  (point_exists I v).choose_spec f

/-- A linear equation comparing two coordinates measures the difference
of their velocities in the same order. -/
theorem normalPoint_difference (v : Fin r → T) (i j : Fin r) (h : X j - X i ∈ I) :
    normalPoint I v (lin (I.toCotangent ⟨X j - X i, h⟩)) = v j - v i := by
  refine ((point_exists I v).choose_spec ⟨_, h⟩).trans ?_
  change directional I v (X j - X i) = _
  rw [map_sub, directional_X, directional_X]

private theorem points_ext {F G : N →ₐ[B] T}
    (h : ∀ f : I, F (lin (I.toCotangent f)) = G (lin (I.toCotangent f))) : F = G := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := I.toCotangent_surjective y
  exact h f

private theorem point_surjective [Algebra.FormallySmooth L B] :
    Function.Surjective (normalPoint I (T := T)) := by
  intro F
  obtain ⟨d, hd, hC, hf⟩ := conormal_derivation I
  let D := F.toAddMonoidHom.comp d
  have hmul (f g : P) : D (f * g) = x f * D g + x g * D f := by
    change F (d (f * g)) = _
    rw [hd, map_add, map_mul, map_mul, RingHom.comp_apply, RingHom.comp_apply,
      F.commutes, F.commutes]
    rfl
  have hc (c : L) : D (C c) = 0 := (congrArg F (hC c)).trans (map_zero F)
  refine ⟨fun i => D (X i), points_ext I (fun f => ?_)⟩
  rw [normalPoint_apply, ← derivative_expansion x D hc hmul]
  exact congrArg F (hf f)

variable [Algebra L T] [IsScalarTower L (MvPolynomial (Fin r) L ⧸ I) T]

private theorem descend (D : P →+ T) (hC : ∀ c, D (C c) = 0)
    (hmul : ∀ f g, D (f * g) = x f * D g + x g * D f)
    (h : ∀ f ∈ I, D f = 0) :
    ∃ δ : Derivation L B T, ∀ f, δ (q f) = D f := by
  choose rep hrep using (Ideal.Quotient.mk_surjective (I := I))
  let d (a : B) := D (rep a)
  have hd (f) : d (q f) = D f :=
    sub_eq_zero.mp ((map_sub D _ _).symm.trans (h _ (Ideal.Quotient.eq.mp (hrep (q f)))))
  have hprod (a b : B) : d (a * b) = a • d b + b • d a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hd, hd, hd, hmul, Algebra.smul_def, Algebra.smul_def]
    rfl
  let u : B →ₗ[L] T :=
    { toFun := d
      map_add' := by
        intro a b
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_add, hd, hd, hd, map_add]
      map_smul' := by
        intro c b
        have hc : d (algebraMap L B c) = 0 := (hd (C c)).trans (hC c)
        rw [Algebra.smul_def, hprod, hc, smul_zero, add_zero, IsScalarTower.algebraMap_smul]
        rfl }
  exact ⟨Derivation.mk' u hprod, hd⟩

/-- Equality of normal points means that the two ambient vectors differ by a
tangent vector of the closed subscheme. -/
theorem normalPoint_eq_iff (v w : Fin r → T) :
    normalPoint I v = normalPoint I w ↔
      ∃ δ : Derivation L B T, ∀ i, v i - w i = δ (q (X i)) := by
  constructor
  · intro he
    let D := directional I v - directional I w
    have hc (c : L) : D (C c) = 0 := by
      have h (u : Fin r → T) : directional I u (C c) = 0 := by
        change (∑ i, x (pderiv i (C c)) * u i) = _
        simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      rw [show D (C c) = _ - _ from rfl, h, h, sub_self]
    have hmul (f g : P) : D (f * g) = x f * D g + x g * D f := by
      simp only [D, AddMonoidHom.sub_apply, directional_mul, mul_sub, add_sub_add_comm]
    have hh (f : P) (hf : f ∈ I) : D f = 0 := by
      have e := AlgHom.congr_fun he (lin (I.toCotangent ⟨f, hf⟩))
      rw [normalPoint_apply, normalPoint_apply] at e
      exact sub_eq_zero.mpr e
    obtain ⟨δ, hd⟩ := descend I D hc hmul hh
    exact ⟨δ, fun i => by rw [hd]; simp only [D, AddMonoidHom.sub_apply, directional_X]⟩
  · rintro ⟨δ, hδ⟩
    let D := δ.toLinearMap.toAddMonoidHom.comp (q).toAddMonoidHom
    have hc (c : L) : D (C c) = 0 := δ.map_algebraMap c
    have hmul (f g : P) : D (f * g) = x f * D g + x g * D f := by
      change δ (q (f * g)) = _
      rw [map_mul, δ.leibniz, Algebra.smul_def, Algebra.smul_def]
      rfl
    apply points_ext
    intro f
    rw [normalPoint_apply, normalPoint_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hX (i) : v i - w i = D (X i) := hδ i
    simp only [← mul_sub, hX]
    rw [← derivative_expansion x D hc hmul]
    change δ (q f.val) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr f.property, map_zero]

/-- A tangent vector is determined by the values of the ambient coordinates. -/
theorem tangent_ext {δ ε : Derivation L B T} (h : ∀ i, δ (q (X i)) = ε (q (X i))) :
    δ = ε := by
  ext b
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction f using MvPolynomial.induction_on with
  | C c => exact (δ.map_algebraMap c).trans (ε.map_algebraMap c).symm
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, δ.leibniz, ε.leibniz, h, hf]

end Vectors

section Blocks

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
variable (A : SmoothZ) (W : generatingSets A.obj) (L : Type) [CommRing L] (n : ℕ)
local notation "P" => MvPolynomial (Fin ((n+1)*Finset.card (Subtype.val W))) L
local notation "I" => (Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n))
local notation "B" => (P ⧸ I)
local notation "idx(" p "," i ")" => finProdFinEquiv (p,i)
variable (T : Type) [CommRing T]
    [Algebra (MvPolynomial (Fin ((n+1)*W.val.card)) L ⧸
      Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n)) T]

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. Every point of
the normal bundle at level `n` has a representative in the ambient
space of tuples, over every algebra of the base. -/
theorem blockPoint_surjective :
    Function.Surjective (normalPoint I (T := T)) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth L B := Algebra.Smooth.of_equiv (coefficients A W L n).symm
  exact point_surjective I

open scoped TensorProduct

variable [Algebra L T]
    [IsScalarTower L (MvPolynomial (Fin ((n+1)*W.val.card)) L ⧸
      Ideal.map (MvPolynomial.map (algebraMap ℤ L)) (relations A W n)) T]

/-- Paper: Complete, Theorem I.1.6.3.1 (proof), p. 44. Two tuples have
the same image precisely when their difference is the value of a unique
tangent vector on the labels, repeated at every vertex. -/
theorem blockPoint_eq_iff (v w : Fin ((n+1)*W.val.card) → T) :
    normalPoint I v = normalPoint I w ↔
      ∃! δ : Derivation L B T, ∀ (p : Fin (n+1)) (i : Fin W.val.card),
        v idx(p,i) - w idx(p,i) =
          δ ((coefficients A W L n).symm (1 ⊗ₜ[ℤ] (W.val.equivFin.symm i).val)) := by
  rw [normalPoint_eq_iff]
  constructor
  · rintro ⟨δ, h⟩
    refine ⟨δ, fun p i => ?_, fun ε hε => ?_⟩
    · rw [← coefficients_X A W L p i, AlgEquiv.symm_apply_apply, h]
    · apply tangent_ext
      intro j
      obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective j
      have he := hε p i
      rw [← coefficients_X A W L p i, AlgEquiv.symm_apply_apply] at he
      exact he.symm.trans (h _)
  · rintro ⟨δ, h, _⟩
    refine ⟨δ, fun j => ?_⟩
    obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    have he := h p i
    rw [← coefficients_X A W L p i, AlgEquiv.symm_apply_apply] at he
    exact he

end Blocks

end Masullo.ADII.Hab.PowerDescent.NormalCone
