module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Backward
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DiagonalExact
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Overlap

/-! Complete I.3.5.7. Transport of the comparison matrix between arbitrary orders. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  {M : ModuleCat.{0} Ah(R)}
  (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)

/-- Matrix of the inverse ordinary comparison over the rational overlap. -/
@[expose] def inverseMatrix (m : ℕ) :
    C(R,m,p) ⊗[Ah(R)] M →ₗ[Ah(R)] C(R,m,p) ⊗[Ah(R)] M :=
  backward M (structure_eq R m p)
    (evaluate (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 ε)

theorem lattice_structure (R : Type) [CommRing R] (m p : ℕ) :
    π(R,m,p) = algebraMap Ah(R) L(R,m,p) := by
  rw [IsScalarTower.algebraMap_eq Ah(R) Am(R,m) L(R,m,p)]
  rfl

theorem overlap_zero (R : Type) [CommRing R] (m p : ℕ) :
    algebraMap Ah(R) C(R,m,p) (u(R)^m) = 0 := by
  have he : Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m) (u(R)^m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
  rw [← structure_eq, RingHom.comp_apply, RingHom.comp_apply, he, map_zero, map_zero]

/-- Both reductions are surjective. The inverse comparison commutes
with reduction, whose rational kernel on tensors is exactly the
truncating power times the tensor product. -/
theorem matrix_transition {m n : ℕ} (hmn : m ≤ n) :
    ∃ (t : L(R,n,p) →ₐ[Ah(R)] L(R,m,p)) (g : C(R,n,p) →ₐ[Ah(R)] C(R,m,p)),
      Function.Surjective t ∧
      g.toRingHom.comp ι(R,n,p) = (ι(R,m,p)).comp t.toRingHom ∧
      (∀ z, g.toLinearMap.rTensor M z = 0 → ∃ w, z = u(R)^m • w) ∧
      ∀ x, g.toLinearMap.rTensor M (inverseMatrix B ε n x) =
        inverseMatrix B ε m (g.toLinearMap.rTensor M x) := by
  obtain ⟨t,g,ht,hg,hd,hs,hs',hk⟩ := diagonal_exact B hmn
  have hr : g.comp r(R,n,p) = r(R,m,p) := by
    rw [← RingHom.comp_assoc,hg,RingHom.comp_assoc,ht]
  have ta : t.comp (algebraMap Ah(R) L(R,n,p)) = algebraMap Ah(R) L(R,m,p) := by
    rw [← lattice_structure,← lattice_structure,ht]
  have ga : g.comp (algebraMap Ah(R) C(R,n,p)) = algebraMap Ah(R) C(R,m,p) := by
    rw [← structure_eq,← structure_eq,hr]
  let t' : L(R,n,p) →ₐ[Ah(R)] L(R,m,p) :=
    { t with commutes' := RingHom.congr_fun ta }
  let g' : C(R,n,p) →ₐ[Ah(R)] C(R,m,p) :=
    { g with commutes' := RingHom.congr_fun ga }
  refine ⟨t',g',hs,hg,?_,?_⟩
  · rw [structure_eq R n p] at hk
    exact tensor_kernel M g' hs' _ (overlap_zero R m p) hk
  exact backward_natural ε (structure_eq R n p) (structure_eq R m p)
    _ _ (B.diagonal_spec n).1 (B.diagonal_spec n).2.1 (B.diagonal_spec m).1
    (B.diagonal_spec m).2.1 g' hr hd

end Masullo.ADII.Scholze.TaylorCrystal
