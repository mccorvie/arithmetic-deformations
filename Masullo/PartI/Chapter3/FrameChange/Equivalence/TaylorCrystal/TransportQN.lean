module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SpecialIteration
import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrimeDetection
import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coproduct

/-! Complete I.3.5.6.1. Quasi-nilpotence is detected on the order-one comparison. -/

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
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)
  (X : QObj F) (D : MixedTriple F F G p) (H : Chart G p)
  (A : MixedTest G G p) (E : MixedTriple F G G p)

open QObj
local notation "V" => System.single (system p X) H A E
local notation "η" => targetGen X B D H A E

local notation "I(" n ")" => Ideal.span {(p : Ah(R))^n,algebraMap S Ah(R) h}

include B D H A E in
theorem eventual_prime (T : QConnection G X.M)
    (hc : ∀ j v, precOf 1 (T.D j v) =
      ((precBaseChange F 1 X).changeFrame G).D j (precOf 1 v))
    (v : X.M) (j : Fin e) (n : ℕ) :
    ∃ K, ∀ k, K ≤ k → (⇑(T.D j))^[k] v ∈ I(n) • (⊤ : Submodule Ah(R) X.M) := by
  obtain ⟨f,hf⟩ := ordinary_one X B D H A E
  obtain ⟨t,ht,_,hg⟩ := chart_reduction H B A 1
  let y := f.inv (gen H.a X.M v)
  have he : gen r(R,1,p) X.M v =
      moved B.left (B.diagonal 1) (B.diagonal_spec 1).1 X.M (η y) := by
    rw [← special_coordinates B X D H A E f hf t ht hg]
    unfold y
    rw [Iso.inv_hom_id_apply,moved_gen,moved_gen]
  let : Module Ah(R) V := Module.compHom V H.a
  obtain ⟨K,hK⟩ := (system p X).singleConnection_qn H A E y j (p^n)
    (pow_pos (Fact.out : Nat.Prime p).pos n)
  refine ⟨K,fun k hk => special_detect B X D H A E f hf _ _
    (special_iterate B X D H A E T hc v y he j k) n ?_⟩
  apply Submodule.smul_mono_left _ (hK k hk)
  rw [← Nat.cast_pow,Ideal.span_insert,Ideal.span_insert]
  exact sup_le_sup ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (Nat.cast_dvd_cast (Nat.dvd_factorial (pow_pos (Fact.out : Nat.Prime p).pos n) le_rfl)))) le_rfl

/-- Paper: Complete I.3.5.6.1, p. 115. A connection agreeing with the
transported one at order one has quasi-nilpotent special fibre. -/
theorem quasiNilpotent_of_one (T : QConnection G X.M)
    (hc : ∀ j v, precOf 1 (T.D j v) =
      ((precBaseChange F 1 X).changeFrame G).D j (precOf 1 v)) :
    T.QuasiNilpotent := by
  apply T.quasiNilpotent_iff_completed.mpr
  intro U v i p hp n
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H⟩ := chart_exists (p := p) G
  obtain ⟨K,hK⟩ := eventual_prime (mixedTest F G p) X (mixedTriple F F G p)
    H (mixedTest G G p) (mixedTriple F G G p) T hc v i n
  refine ⟨K,fun k hk => Submodule.smul_top_le_comap_smul_top _ _ ?_⟩
  rw [← Submodule.mem_comap,Submodule.comap_smul_top_of_surjective _ _ U.mkQ_surjective,
    Submodule.ker_mkQ,Ideal.span_singleton_pow]
  have hm := hK k hk
  rw [Ideal.span_insert,Submodule.sup_smul] at hm
  exact hm

end Masullo.ADII.Scholze.TaylorCrystal
