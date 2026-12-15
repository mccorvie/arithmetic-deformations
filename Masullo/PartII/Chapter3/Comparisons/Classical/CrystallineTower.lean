module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Source
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase

/-!
ADIV v1 §5.3, pp. 30–31, Complete II.3.8.2, pp. 207–208.
The small-site crystalline target and the comparison criterion at finite precision.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite
attribute [local instance] HasDerivedCategory.standard products HasExt.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
local instance comparisonFactPrime : Fact p.val.Prime := ⟨p.property⟩

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation "k" => S ⧸ pIdeal S

/-- Paper: Complete §II.3.8.2. The canonical target on the ordinary fibre is the
derived limit of finite crystalline sections (Complete II.3.8.2.2). In particular
it is derived p-complete. No smoothness is needed on this side. -/
theorem canonical_tower {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (N : Normalization G) :
    let ρ : A₀ →+* S := Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    letI := crystallineBaseAlgebra p N
    let γ := crystallineBasePowers p N
    let C := crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)
    IsDerivedLimit (tower p γ fibre) C ∧ IsDerivedComplete (pIdeal S) C := by
  intro ρ κ fibre γ C
  let := crystallineBaseAlgebra p N
  exact ⟨crystallineSections_isDerivedLimit p γ fibre (Ideal.mem_span_singleton_self _),
    crystallineSections_complete p γ fibre (Ideal.mem_span_singleton_self _)⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The source of the global comparison, in
the coefficient universe of the small crystalline site. -/
@[expose] def source {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] (N : Normalization G) : DerivedCategory (ModuleCat.{u+1} S) :=
  let K := (completionFunctor (pIdeal B) (Submodule.fg_span_singleton _)).obj
    ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))
  (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
    ((scalarExtension (Ideal.Quotient.mk IB)).obj K)

/-- Derived p-completeness of the actual global source after specialization. -/
theorem source_complete {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] (N : Normalization G) :
    IsDerivedComplete (pIdeal S) (source p f N) :=
  completedFibre_complete p N
    ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma f N))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. It suffices to identify the positive-power
Koszul reductions of the actual specialized source with the finite crystalline
terms, compatibly with each successive restriction. This implies the module
isomorphism in the statement of `crystalline_comparison`. -/
theorem crystalline_comparison_of_reductions {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) :
    let ρ : A₀ →+* S := Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    let R := reductions p (source p f N)
    (letI := crystallineBaseAlgebra p N
     let γ := crystallineBasePowers p N
     ∃ r : ∀ n : ℕ, R.obj (op n) ≅ level p γ fibre n,
       ∀ n, R.map (homOfLE (Nat.le_succ n)).op ≫ (r n).hom =
         (r (n+1)).hom ≫ transition p γ fibre n) →
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    ∃ γ : DividedPowers (pIdeal S),
      (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
      Nonempty (source p f N ≅ crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  intro ρ κ fibre R h
  let := crystallineBaseAlgebra p N
  obtain ⟨r, hr⟩ := h
  obtain ⟨e, _⟩ := comparison_of_complete p (crystallineBasePowers p N) fibre (source p f N)
    (source_complete p f N) r hr
  obtain ⟨W⟩ := crystallineFibre_exists (R := A₀) N p
  refine ⟨crystallineBaseAlgebra p N, crystallineBasePowers p N, ?_, ⟨e⟩⟩
  rw [← crystallineBasePowers_unique p N W.powers]
  exact W.canonical

end Masullo.ADIV.PrimeComparison.CrystallineTower
