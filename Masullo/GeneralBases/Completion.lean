module

public import Masullo.Foundations.Completion.Cofinal
public import Masullo.Foundations.DividedPowers.Factorial

@[expose] public section
noncomputable section
namespace Masullo
variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

def pdMap {γ : DividedPowers I} {δ : DividedPowers J} {f : R →+* S}
    (hf : DividedPowers.IsDPMorphism γ δ f) :
    (pdSystem γ).limit →+* (pdSystem δ).limit :=
  (pdSystem γ).map (pdSystem δ) f id monotone_id (pd_le hf)

/-- Naturality on representatives, hence on every reduction modulo a natural number. -/
theorem pdMap_of {γ : DividedPowers I} {δ : DividedPowers J} {f : R →+* S}
    (hf : DividedPowers.IsDPMorphism γ δ f) (x : R) :
    pdMap hf ((pdSystem γ).of x) = (pdSystem δ).of (f x) :=
  System.map_of _ _ _ _ _ _ _

theorem System.bijective_of_bot (F : System R) (n : ℕ) (hn : F.level n = ⊥) :
    Function.Bijective F.of := by
  have inj : Function.Injective (Ideal.Quotient.mk (F.level n)) := by
    intro a b h
    rw [Ideal.Quotient.eq, hn, Ideal.mem_bot, sub_eq_zero] at h
    exact h
  constructor
  · intro x y e
    exact inj (congrArg (fun z : F.limit => z.val n) e)
  · intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
    refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val (max n i))
    have e := F.compat x (le_max_left n i)
    rw [← hb, Ideal.Quotient.factor_mk, ← ha] at e
    have eb := inj e
    subst b
    change Ideal.Quotient.mk (F.level i) a = x.val i
    rw [← F.compat x (le_max_right n i), ← hb, Ideal.Quotient.factor_mk]

/-- GB following Def. 2.1.4. Finite characteristic kills an entire level. -/
theorem pd_bounded (γ : DividedPowers I) (m : ℕ) (hm : 0 < m) (e : (m : R) = 0) :
    Function.Bijective (pdSystem γ).of := by
  apply System.bijective_of_bot _ m
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hm (le_refl m)
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  simp [hk, e]

theorem pd_zero :
    Function.Bijective (pdSystem (dividedPowersBot R)).of := by
  apply System.bijective_of_bot _ 1
  unfold pdSystem System.factorial
  dsimp only
  simp [DividedPowers.pdFiltration_one]

end Masullo
