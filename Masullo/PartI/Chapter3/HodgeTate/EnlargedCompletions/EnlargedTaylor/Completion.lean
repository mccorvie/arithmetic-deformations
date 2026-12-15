module

public import Masullo.Foundations.Completion.Colon

/-!
ADII v1, Lemmas 4.1.1 and 10.4.1, pp. 7, 35–36.
Complete, Lemma I.3.1.2.1, pp. 74–75 (`1:lem:hab-prec`).

Compare the double quotients allowing a change of index in the forward
direction. In the application the source uses H, the target uses G^ν,
and the reindexing is n ↦ 3n.
-/

namespace Masullo.ADII.Hab.EnlargedTaylor

open Ideal.Quotient

variable {A B : Type*} [CommRing A] [CommRing B] (F : Masullo.System A)
  (G : Masullo.System B) (f : A →+* B) {u : ℕ → ℕ}

/-- If the inverse image of each target level is contained in the corresponding
source level, a compatible system of target classes lifts using arbitrary
representatives in the source. -/
private theorem map_bijective (hu : Monotone u)
    (hf : ∀ n, F.level (u n) ≤ (G.level n).comap f)
    (hge : ∀ n, n ≤ u n) (hr : ∀ n, (G.level n).comap f ≤ F.level n)
    (hs : ∀ n y, ∃ x, y - f x ∈ G.level n) :
    Function.Bijective (F.map G f u hu hf) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext (funext fun n => ?_)
    obtain ⟨p, hp⟩ := mk_surjective (x.val (u n))
    have he : Ideal.quotientMap _ f (hf n) (x.val (u n)) = 0 :=
      congrArg (fun w : G.limit => w.val n) hx
    rw [← hp, Ideal.quotientMap_mk, eq_zero_iff_mem] at he
    change x.val n = 0
    rw [← F.compat x (hge n), ← hp, factor_mk, eq_zero_iff_mem]
    exact hr n he
  · intro y
    have lift (n : ℕ) : ∃ x, mk (G.level n) (f x) = y.val n := by
      obtain ⟨p, hp⟩ := mk_surjective (y.val n)
      obtain ⟨x, hx⟩ := hs n p
      exact ⟨x, (Ideal.Quotient.eq.mpr hx).symm.trans hp⟩
    choose x hx using lift
    have compat {n m : ℕ} (hnm : n ≤ m) : mk (G.level n) (f (x m)) = y.val n := by
      have hy := G.compat y hnm
      rw [← hx m, factor_mk] at hy
      exact hy
    refine ⟨⟨fun n => mk (F.level n) (x n), ?_⟩, Subtype.ext (funext fun n => ?_)⟩
    · rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      rw [Masullo.System.step, factor_mk, Ideal.Quotient.eq]
      apply hr n
      rw [Ideal.mem_comap, map_sub]
      exact Ideal.Quotient.eq.mp ((compat (Nat.le_succ n)).trans (hx n).symm)
    · exact compat (hge n)

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. Suppose the two systems
satisfy the colon condition and the map lifts all classes modulo the scalar.
Reflection of the levels modulo that scalar then gives both surjectivity and
injectivity on the quotients of the completions. -/
public theorem map_modulo (hu : Monotone u)
    (hf : ∀ n, F.level (u n) ≤ (G.level n).comap f)
    (hge : ∀ n, n ≤ u n) {a : A} {b : B} (he : f a = b)
    (hc : F.ColonShrinks a) (hd : G.ColonShrinks b)
    (hr : ∀ n, (G.level n ⊔ Ideal.span {b}).comap f ≤ F.level n ⊔ Ideal.span {a})
    (hs : ∀ y, ∃ x, b ∣ y - f x) :
    (∀ y, ∃ x, G.of b ∣ y - F.map G f u hu hf x) ∧
    (∀ x, G.of b ∣ F.map G f u hu hf x → F.of a ∣ x) := by
  let K := F.addIdeal (Ideal.span {a})
  let L := G.addIdeal (Ideal.span {b})
  have hle (n : ℕ) : K.level (u n) ≤ (L.level n).comap f := by
    refine sup_le ((hf n).trans (Ideal.comap_mono le_sup_left)) ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, he]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self b)
  have hb := map_bijective K L f hu hle hge hr (fun _ y => by
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hx)⟩)
  have square (x : F.limit) :
      G.addIdealMap (Ideal.span {b}) (F.map G f u hu hf x) =
      K.map L f u hu hle (F.addIdealMap (Ideal.span {a}) x) := by
    apply Subtype.ext
    funext n
    rw [G.addIdealMap_apply]
    change factor _ (Ideal.quotientMap _ _ (hf n) (x.val (u n))) =
      Ideal.quotientMap _ _ (hle n) ((F.addIdealMap _ x).val (u n))
    obtain ⟨p, hp⟩ := mk_surjective (x.val (u n))
    rw [F.addIdealMap_apply, ← hp]
    rfl
  constructor
  · intro y
    obtain ⟨z, hz⟩ := hb.surjective (G.addIdealMap (Ideal.span {b}) y)
    obtain ⟨x, rfl⟩ := F.addIdealMap_surjective _ z
    refine ⟨x, ?_⟩
    rw [← Ideal.mem_span_singleton, ← G.ker_addIdealMap_span b hd, RingHom.mem_ker,
      map_sub, square, hz, sub_self]
  · intro x hx
    rw [← Ideal.mem_span_singleton, ← G.ker_addIdealMap_span b hd, RingHom.mem_ker, square] at hx
    rw [← Ideal.mem_span_singleton, ← F.ker_addIdealMap_span a hc, RingHom.mem_ker]
    exact hb.injective (hx.trans (map_zero _).symm)

end Masullo.ADII.Hab.EnlargedTaylor
