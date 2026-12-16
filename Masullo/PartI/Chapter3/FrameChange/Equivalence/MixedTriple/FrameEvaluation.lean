module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.SelfChart
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Ambient

/-! Complete I.3.5.6.1, pp. 110–112. Evaluate a finite cartesian
module on any frame at finite precision over the integral p-adic
ring. The repeated-frame chart supplies the map to this ring. -/

noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct


local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)

variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}


namespace MixedTest

/-- The p-adic factor embeds into its rational overlap at every order. -/
public theorem completed_injective (F : ZFrame d R) (m p : ℕ) [Fact p.Prime] :
    Function.Injective ι(R, m, p) := by
  have hr : IsRegular (p : Am(R, m)) := by
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro a b hab
    apply sub_eq_zero.mp
    have h0 : (p : Am(R, m)) * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact hab
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a - b)
    rw [← hx, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_dvd_iff (constLiftEquiv R),
      map_pow, (constLiftEquiv_spec R).1, PowerSeries.X_pow_dvd_iff] at h0
    rw [← hx, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← map_dvd_iff (constLiftEquiv R), map_pow,
      (constLiftEquiv_spec R).1, PowerSeries.X_pow_dvd_iff]
    intro i hi
    apply (frame_regular F p).left
    specialize h0 i hi
    rwa [map_mul, map_natCast, PowerSeries.coeff_natCast_mul, ← mul_zero (p : R)] at h0
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr
    (isRegular_iff_mem_nonZeroDivisors.mp (regular_p p hr)))

private theorem lift_integral {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* C) (i : B →+* C) (hi : Function.Injective i) (h : ∀ x, ∃ y, f x = i y) :
    ∃ g : A →+* B, i.comp g = f := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_one' := hi (by rw [← hg, map_one, map_one])
           map_mul' := fun x y => hi (by rw [map_mul i, ← hg, ← hg, ← hg, map_mul])
           map_zero' := hi (by rw [← hg, map_zero, map_zero])
           map_add' := fun x y => hi (by rw [map_add i, ← hg, ← hg, ← hg, map_add]) },
    RingHom.ext fun x => (hg x).symm⟩

variable (A : MixedTest H H p)

/-- Integral specialization of the repeated-frame envelope. -/
public def latticeMap (m : ℕ) : A.test.B →+* L(R, m, p) :=
  (lift_integral (A.diagonal m) ι(R, m, p) (completed_injective H m p) (A.self_integral m)).choose

/-- Its rationalization is precisely the ordinary diagonal. -/
public theorem latticeMap_spec (m : ℕ) : ι(R, m, p).comp (A.latticeMap m) = A.diagonal m :=
  (lift_integral (A.diagonal m) ι(R, m, p) (completed_injective H m p) (A.self_integral m)).choose_spec

/-- Both copies of the frame specialize by the integral reduction map. -/
public theorem latticeMap_endpoints (m : ℕ) :
    (A.latticeMap m).comp A.left = π(R, m, p) ∧ (A.latticeMap m).comp A.right = π(R, m, p) := by
  constructor
  · exact RingHom.ext fun x => completed_injective H m p
      (RingHom.congr_fun ((congrArg (fun g : A.test.B →+* C(R, m, p) => g.comp A.left)
        (A.latticeMap_spec m)).trans (A.diagonal_spec m).1) x)
  · exact RingHom.ext fun x => completed_injective H m p
      (RingHom.congr_fun ((congrArg (fun g : A.test.B →+* C(R, m, p) => g.comp A.right)
        (A.latticeMap_spec m)).trans (A.diagonal_spec m).2.1) x)

/-- Evaluation on a frame over the p-complete reduction modulo h^m. -/
@[expose] public def frameEvaluation (m : ℕ) :
    (Site.finiteCartesian (PDChart.rings R p)).FullSubcategory ⥤ ModuleCat.{0} L(R, m, p) :=
  A.chart.evaluation ⋙ extendScalars (A.latticeMap m)

private theorem extend_projective {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (N : ModuleCat.{0} B) (h : Module.Finite B N ∧ Module.Projective B N) :
    Module.Finite C ((extendScalars f).obj N) ∧ Module.Projective C ((extendScalars f).obj N) := by
  obtain ⟨_, _⟩ := h
  let : Algebra B C := f.toAlgebra
  exact ⟨inferInstanceAs (Module.Finite C (C ⊗[B] N)),
    inferInstanceAs (Module.Projective C (C ⊗[B] N))⟩

/-- The integral evaluation is finite projective for every crystal. -/
public theorem frameEvaluation_finite_projective (m : ℕ)
    (U : (Site.finiteCartesian (PDChart.rings R p)).FullSubcategory) :
    Module.Finite L(R, m, p) ((A.frameEvaluation m).obj U) ∧
      Module.Projective L(R, m, p) ((A.frameEvaluation m).obj U) := by
  exact extend_projective (A.latticeMap m) (A.chart.evaluation.obj U)
    (U.property.2 (Opposite.op (Opposite.op A.chart)))

private def extendTwice {K : Type*} [Category* K] {B C D : Type}
    [CommRing B] [CommRing C] [CommRing D] (Γ : K ⥤ ModuleCat.{0} B)
    (f : B →+* C) (g : C →+* D) (k : B →+* D) (h : g.comp f = k) :
    (Γ ⋙ extendScalars f) ⋙ extendScalars g ≅ Γ ⋙ extendScalars k := by
  subst k
  exact (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft Γ (extendScalarsComp f g).symm

/-- Rationalizing the integral evaluation recovers the ordinary
specialization of the cartesian module. -/
public def frameEvaluation_open (m : ℕ) :
    A.frameEvaluation m ⋙ extendScalars ι(R, m, p) ≅
      A.chart.evaluation ⋙ extendScalars (A.diagonal m) :=
  extendTwice A.chart.evaluation (A.latticeMap m) _ _ (A.latticeMap_spec m)

/-- Both the integral lattice map and the evaluation functor are
compatible with reduction in h-precision before inverting p. -/
public theorem frameEvaluation_truncate {m n : ℕ} (h : m ≤ n) :
    ∃ t : L(R, n, p) →+* L(R, m, p), t.comp π(R, n, p) = π(R, m, p) ∧
      t.comp (A.latticeMap n) = A.latticeMap m ∧
      Nonempty (A.frameEvaluation n ⋙ extendScalars t ≅ A.frameEvaluation m) := by
  obtain ⟨t, u, ht, hu, hd⟩ := A.diagonal_truncate h
  have he : t.comp (A.latticeMap n) = A.latticeMap m := by
    have hw : ι(R, m, p).comp (t.comp (A.latticeMap n)) =
        ι(R, m, p).comp (A.latticeMap m) := by
      rw [← RingHom.comp_assoc, ← hu, RingHom.comp_assoc, A.latticeMap_spec,
        hd, A.latticeMap_spec]
    exact RingHom.ext fun x => completed_injective H m p (RingHom.congr_fun hw x)
  exact ⟨t, ht, he, ⟨extendTwice A.chart.evaluation _ _ _ he⟩⟩

end MixedTest
end Masullo.ADII.Scholze
