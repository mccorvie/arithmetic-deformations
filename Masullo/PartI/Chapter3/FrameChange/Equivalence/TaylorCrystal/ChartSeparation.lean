module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ChartKernel
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SpecializationKernel
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixTransition

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.FrameEvaluation
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. Order-by-order detection on the source module in the single chart. -/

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

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

local notation "D(" R ")" => S ⊗[ℤ] R
local notation "J(" p "," R ")" => Ideal.span {((p : ℕ) : D(R)),algebraMap S D(R) h}
local notation "W(" p "," R ")" => AdicCompletion J(p,R) D(R)

variable {e p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {G : ZFrame e R}
    (H : Chart G p)

theorem chart_complete : IsAdicComplete (Ideal.span {H.a u(R)}) H.T.B := by
  have := H.T.complete
  have he : H.a u(R) = H.T.q - 1 := by
    change H.a (algebraMap S _ (Polynomial.X - 1)) = _
    rw [map_sub,map_one,map_sub,map_one,H.point.first]
  rw [he]
  exact IsAdicComplete.span_singleton_of_mem (I := Ideal.span {(p : H.T.B), H.T.q - 1})
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem chart_vanish (G : ZFrame e R) (m : ℕ) : π(R,m,p) (u(R)^m) = 0 := by
  apply completed_injective G m p
  rw [map_zero,← RingHom.comp_apply,structure_eq,overlap_zero]

theorem chart_moved_kernel (M : ModuleCat.{0} Ah(R)) [Module.Flat Ah(R) M]
    (m : ℕ) (t : H.T.B →+* L(R,m,p)) (ht : t.comp H.a = π(R,m,p))
    (hs : Function.Surjective t) (x : (extendScalars H.a).obj M)
    (hx : moved (r := r(R,m,p)) H.a ((ι(R,m,p)).comp t)
      (by rw [RingHom.comp_assoc,ht]) M x = 0) :
    ∃ y : (extendScalars H.a).obj M, x = (H.a u(R))^m • y := by
  rw [← map_pow]
  refine specialization_ker M (lattice_structure R m p) (structure_eq R m p)
    t ht hs j(R,m,p) (completed_injective G m p) rfl (u(R)^m)
    (chart_vanish (G := G) m) ?_ x hx
  intro z hz
  rw [map_pow]
  exact chart_kernel H m t ht z hz

end Masullo.ADII.Scholze.TaylorCrystal
