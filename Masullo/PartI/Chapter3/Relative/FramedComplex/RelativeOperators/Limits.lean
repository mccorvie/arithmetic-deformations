module

public import Masullo.Foundations.Completion.Tower
import Mathlib.Algebra.Module.Submodule.Map

/-! Passing a family of twisted derivatives to compatible residues.
In the factorial topology one needs a finer representative for each
differentiation. For reductions by a scalar power the same precision suffices. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

namespace Residue

variable {A A' : Type} [CommRing A] [CommRing A'] (X : Masullo.System A)
  (Y : Masullo.System A')

/-- The same representative works at every lower precision. -/
theorem lower {m n : ℕ} (hmn : m ≤ n) {x : X.limit} {a : A}
    (ha : x.val n = Ideal.Quotient.mk _ a) : x.val m = Ideal.Quotient.mk _ a :=
  (X.compat x hmn).symm.trans ((congrArg (Ideal.Quotient.factor (X.anti hmn)) ha).trans
    (Ideal.Quotient.factor_mk _ _))

/-- Compute the image of a representative under a level-preserving ring map. -/
theorem map (f : A →+* A') (hf : ∀ r, X.level r ≤ (Y.level r).comap f)
    {x : X.limit} {r : ℕ} {a : A} (ha : x.val r = Ideal.Quotient.mk _ a) :
    (X.map Y f id monotone_id hf x).val r = Ideal.Quotient.mk _ (f a) := by
  change Ideal.quotientMap _ f (hf r) (x.val r) = _
  rw [ha, Ideal.quotientMap_mk]

variable (φ : ℕ → ℕ) (D : A →+ A)

/-- A continuous extension computes its rth residue by applying D to
any representative at precision φ r. -/
@[expose] def Extends (L : X.limit →+ X.limit) : Prop :=
  ∀ (r : ℕ) (x : X.limit) (a : A), x.val (φ r) = Ideal.Quotient.mk _ a →
    (L x).val r = Ideal.Quotient.mk _ (D a)

/-- Construct the extension by mapping the system of additive quotients.
The coefficient ring itself need not act linearly on D. -/
theorem exists_extension (hφ : Monotone φ)
    (hD : ∀ r, ∀ a ∈ X.level (φ r), D a ∈ X.level r) :
    ∃ L : X.limit →+ X.limit, Extends X φ D L := by
  let g (r : ℕ) : (A ⧸ X.level (φ r)) →ₗ[ℤ] (A ⧸ X.level r) :=
    ((X.level (φ r)).restrictScalars ℤ).mapQ ((X.level r).restrictScalars ℤ)
      D.toIntLinearMap (hD r)
  have hg (r : ℕ) (a : A) :
      g r (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (D a) := rfl
  let G (x : X.limit) : X.limit := ⟨fun r => g r (x.val (φ r)), by
    change (fun r => g r (x.val (φ r))) ∈ TauCeti.ringTowerLimit X.step
    rw [TauCeti.mem_ringTowerLimit]
    intro r
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (φ (r + 1)))
    have hb := lower X (hφ (Nat.le_succ r)) ha.symm
    change X.step r (g (r + 1) (x.val (φ (r + 1)))) = g r (x.val (φ r))
    rw [← ha, hb, hg, hg]
    rfl⟩
  refine ⟨{ toFun := G
            map_zero' := Subtype.ext (funext fun r => map_zero (g r))
            map_add' := fun x y => Subtype.ext
              (funext fun r => map_add (g r) (x.val (φ r)) (y.val (φ r))) },
    fun r x a ha => (congrArg (g r) ha).trans (hg r a)⟩

variable {X Y φ D} {L : X.limit →+ X.limit}

/-- The diagonal map intertwines differentiation. -/
theorem Extends.of (hL : Extends X φ D L) (a : A) : L (X.of a) = X.of (D a) :=
  Subtype.ext (funext fun r => hL r _ a rfl)

/-- The product rule is determined on representatives. -/
theorem Extends.mul (hL : Extends X φ D L) (hφ : ∀ r, r ≤ φ r) (k : A)
    (hD : ∀ a b, D (a * b) = D a * b + (a + k * D a) * D b) (x y : X.limit) :
    L (x * y) = L x * y + (x + X.of k * L x) * L y := by
  apply Subtype.ext
  funext r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (φ r))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (φ r))
  have hab : (x * y).val (φ r) = Ideal.Quotient.mk _ (a * b) :=
    (congrArg₂ (· * ·) ha.symm hb.symm).trans (map_mul _ _ _).symm
  change (L (x * y)).val r = (L x).val r * y.val r +
    (x.val r + Ideal.Quotient.mk _ k * (L x).val r) * (L y).val r
  rw [hL r _ _ hab, hL r _ _ ha.symm, hL r _ _ hb.symm, lower X (hφ r) ha.symm,
    lower X (hφ r) hb.symm, hD]
  simp only [map_add, map_mul]

/-- Two successive differentiations use the same twice-refined representative. -/
theorem Extends.commute (hL : Extends X φ D L) {E : A →+ A} {M : X.limit →+ X.limit}
    (hM : Extends X φ E M) (he : Function.Commute D E) : Function.Commute L M := by
  intro x
  apply Subtype.ext
  funext r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (φ (φ r)))
  rw [hL r _ _ (hM _ x _ ha.symm), hM r _ _ (hL _ x _ ha.symm), he a]

/-- A level-preserving substitution commuting with differentiation
before completion commutes with its extension. -/
theorem Extends.natural (hL : Extends X φ D L) {E : A' →+ A'} {M : Y.limit →+ Y.limit}
    (hM : Extends Y φ E M) (f : A →+* A') (hf : ∀ r, X.level r ≤ (Y.level r).comap f)
    (he : ∀ a, f (D a) = E (f a)) (x : X.limit) :
    X.map Y f id monotone_id hf (L x) = M (X.map Y f id monotone_id hf x) := by
  apply Subtype.ext
  funext r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (φ r))
  rw [map X Y f hf (hL r _ _ ha.symm), hM r _ _ (map X Y f hf ha.symm), he]

end Residue

end Masullo.ADII.Scholze.RelativeNerve
