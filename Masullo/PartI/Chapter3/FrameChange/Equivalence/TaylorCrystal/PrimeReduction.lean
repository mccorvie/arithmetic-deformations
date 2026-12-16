module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DetectSpecial
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Complete I.3.5.6.1. Reduction of the completed special fibre
detects divisibility at arbitrary prime powers. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
variable {A B : Type} [CommRing A] [CommRing B]
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "I(" p "," n "," u ")" => Ideal.span {((p : ℕ) : A)^n,u}

private theorem detect_power (p n : ℕ) (x : B)
    (hx : algebraMap B pc(p,B) x ∈ (pI(p,B) ^ n).map (algebraMap B pc(p,B))) :
    x ∈ pI(p,B) ^ n := by
  have h := Ideal.mem_map_of_mem (AdicCompletion.evalₐ pI(p,B) n).toRingHom hx
  have he : (AdicCompletion.evalₐ pI(p,B) n).toRingHom.comp (algebraMap B pc(p,B)) =
      Ideal.Quotient.mk (pI(p,B) ^ n) :=
    RingHom.ext fun z => AdicCompletion.evalₐ_of _ _ z
  rw [Ideal.map_map,he,← RingHom.comp_apply,he] at h
  obtain ⟨z,hz,hz'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hz'.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz))

local notation "Q(" u ")" => A ⧸ (Ideal.span {u} ^ 1)
local notation "π(" p "," u ")" =>
  RingHom.comp (algebraMap Q(u) pc(p,Q(u))) (Ideal.Quotient.mk (Ideal.span {u} ^ 1))

theorem detect_power_special (p n : ℕ) (u : A) (x : A)
    (hx : π(p,u) x ∈ Ideal.map π(p,u) I(p,n,u)) : x ∈ I(p,n,u) := by
  let q := Ideal.Quotient.mk (Ideal.span {u} ^ 1)
  have hu : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [pow_one]; exact Ideal.mem_span_singleton_self _)
  have he : Ideal.map q I(p,n,u) = pI(p,Q(u)) ^ n := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow,map_natCast,hu,
      Ideal.span_insert,Ideal.span_singleton_zero,sup_bot_eq]
    exact (Ideal.span_singleton_pow _ _).symm
  rw [← Ideal.map_map,he] at hx
  have hm := detect_power p n (q x) hx
  rw [← he] at hm
  obtain ⟨z,hz,hz'⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hm
  have hw := Ideal.Quotient.eq.mp hz'.symm
  rw [pow_one] at hw
  rw [Ideal.span_insert]
  rw [Ideal.span_insert] at hz
  exact (sub_add_cancel x z) ▸ (add_mem (show x-z ∈ Ideal.span {(p : A)^n} ⊔ Ideal.span {u} from
    (show Ideal.span {u} ≤ Ideal.span {(p : A)^n} ⊔ Ideal.span {u} from le_sup_right) hw) hz)

theorem send_power (a : A →+* B) {M N : ModuleCat.{0} B} (f : M ⟶ N) (I : Ideal A) (x : M)
    (hx : letI : Module A M := Module.compHom M a
          x ∈ I • (⊤ : Submodule A M)) :
    f x ∈ Ideal.map a I • (⊤ : Submodule B N) := by
  let : Module A M := Module.compHom M a
  refine Submodule.smul_induction_on hx (fun c hc y _ => ?_) (fun v w hv hw => ?_)
  · change f (a c • y) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem a hc) Submodule.mem_top
  · rw [map_add]
    exact add_mem hv hw

end Masullo.ADII.Scholze.TaylorCrystal
