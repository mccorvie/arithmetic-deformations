module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Triangle
public import Mathlib.Data.PNat.Basic

/-! Comparing the affine étale side of ADIV Theorem 5.5.1 with a second
coefficient system. No comparison to any particular system is used. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.EtaleCoefficients

open AlgebraicGeometry CategoryTheory Category Limits Pretriangulated
attribute [local instance] HasDerivedCategory.standard

universe u

variable (η : Scheme.{u})

/-- Replacing a chosen model by the derived value is an equivalence of the
existence assertions for every proposed target in the same derived category. -/
theorem model_iff (m : ℕ) (X : DerivedCategory AddCommGrpCat.{u+1}) :
    (∃ (I : InjectiveResolution (coefficients η m)) (O : η.Etale),
      Nonempty (IsTerminal O) ∧ Nonempty (model I O ≅ X)) ↔ Nonempty (value η m ≅ X) := by
  constructor
  · rintro ⟨I, O, ⟨hO⟩, ⟨e⟩⟩
    exact ⟨(modelIso I hO).symm ≪≫ e⟩
  · rintro ⟨e⟩
    exact ⟨coefficientResolution η m, _, ⟨identityTerminal η⟩,
      ⟨modelIso (coefficientResolution η m) (identityTerminal η) ≪≫ e⟩⟩

variable (p : ℕ) [NeZero p]

/-- If the outer comparisons intertwine the two boundaries, there exists a
middle isomorphism making the two remaining squares commute. -/
theorem comparison_step (r : ℕ) {A B C : DerivedCategory AddCommGrpCat.{u+1}}
    {i : A ⟶ B} {q : B ⟶ C} {d : C ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk i q d ∈ distTriang _) (a : value η (p ^ r) ≅ A) (b : value η p ≅ C)
    (hd : boundary η p r ≫ a.hom⟦(1 : ℤ)⟧' = b.hom ≫ d) :
    ∃ e : value η (p ^ (r + 1)) ≅ B,
      includeMap η p r ≫ e.hom = a.hom ≫ i ∧ reduceMap η p r ≫ b.hom = e.hom ≫ q := by
  let t := isoTriangleOfIso₁₃ _ _ (triangle_distinguished η p r) h a b hd
  exact ⟨Triangle.π₂.mapIso t, t.hom.comm₁, t.hom.comm₂⟩

/-- The level-one coefficient value in the notation of the last vertex. -/
def modPIso : value η p ≅ value η (p ^ (1 : ℕ+).val) :=
  eqToIso (congrArg (value η) (pow_one p).symm)

/-- The three comparison squares with a distinguished target triangle at
each step. This condition makes no invertibility assumption on `c`. -/
@[expose] def Compatible (X : ℕ+ → DerivedCategory AddCommGrpCat.{u+1})
    (c : ∀ r : ℕ+, value η (p ^ r.val) ⟶ X r) : Prop :=
  ∀ r : ℕ+, ∃ (i : X r ⟶ X (r + 1)) (q : X (r + 1) ⟶ X 1)
        (d : X 1 ⟶ (X r)⟦(1 : ℤ)⟧),
      Triangle.mk i q d ∈ distTriang _ ∧
      includeMap η p r.val ≫ c (r + 1) = c r ≫ i ∧
      reduceMap η p r.val ≫ (modPIso η p).hom ≫ c 1 = c (r + 1) ≫ q ∧
      boundary η p r.val ≫ (c r)⟦(1 : ℤ)⟧' = ((modPIso η p).hom ≫ c 1) ≫ d

/-- Given maps to a second coefficient system, the mod-`p` isomorphism
suffices if the comparison respects inclusion, reduction and the boundary.
The conclusion is invertibility of the given maps at all positive levels. -/
theorem isIso_of_mod_p (X : ℕ+ → DerivedCategory AddCommGrpCat.{u+1})
    (c : ∀ r : ℕ+, value η (p ^ r.val) ⟶ X r) (h₁ : IsIso (c 1)) (h : Compatible η p X c)
    (r : ℕ+) : IsIso (c r) := by
  refine PNat.recOn r h₁ ?_
  intro n ih
  obtain ⟨i, q, d, hd, hi, hq, he⟩ := h n
  let b := (modPIso η p).hom ≫ c 1
  let t := Triangle.homMk (triangle η p n.val) (Triangle.mk i q d)
    (c n) (c (n + 1)) b hi hq he
  have hb : IsIso b := by dsimp only [b]; infer_instance
  exact isIso₂_of_isIso₁₃ t (triangle_distinguished η p n.val) hd ih hb

end Masullo.ADIV.PrimeComparison.EtaleCoefficients
