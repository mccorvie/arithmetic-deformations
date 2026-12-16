module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Diagram
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Naturality

/-! Complete I.3.5.3.1, p. 102. The cosimplicial D_p-algebras
of the completed prime factors and their actual structure maps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory PeriodEnvelope TauCeti TauCeti.DeltaRing
local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
variable (p : Nat.Primes)
local instance factPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "j(" D ")" => factorBase p (Chart.setup D)

variable {D E W : Chart}

/-- The prescribed substitution of completed prime factors. -/
@[expose] def primeMap (f : D ⟶ E) : F(D) →+* F(E) :=
  factorSubstitution p D.setup E.setup D.equations.finite E.equations.finite f

/-- Identity substitutions act identically on the completed prime factor. -/
theorem primeMap_id (D : Chart) : primeMap p (𝟙 D) = RingHom.id F(D) := by
  let := primeCompletionDelta p Env(D)
  refine (exists_factorSubstitution p D.setup D.setup D.equations.finite D.equations.finite
    (𝟙 D)).unique
    (factorSubstitution_spec p D.setup D.setup D.equations.finite D.equations.finite (𝟙 D))
    ⟨isDeltaMap_id _ _, rfl, ?_, le_rfl⟩
  apply RingHom.ext
  intro x
  change algebraMap P[D] F(D) x = algebraMap P[D] F(D) ((PreLambdaHom.id _).toRingHom x)
  rw [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]

/-- Prime substitutions compose, including when labels are identified. -/
theorem primeMap_comp (f : D ⟶ E) (g : E ⟶ W) :
    primeMap p (f ≫ g) = (primeMap p g).comp (primeMap p f) := by
  let := primeCompletionDelta p Env(D)
  let := primeCompletionDelta p Env(E)
  let := primeCompletionDelta p Env(W)
  obtain ⟨hf, hfb, hfc, hfi⟩ :=
    factorSubstitution_spec p D.setup E.setup D.equations.finite E.equations.finite f
  obtain ⟨hg, hgb, hgc, hgi⟩ :=
    factorSubstitution_spec p E.setup W.setup E.equations.finite W.equations.finite g
  refine (exists_factorSubstitution p D.setup W.setup D.equations.finite W.equations.finite
    (f ≫ g)).unique
    (factorSubstitution_spec p D.setup W.setup D.equations.finite W.equations.finite (f ≫ g))
    ⟨hg.comp hf, ?_, ?_, fun _ h => hgi (hfi h)⟩
  · unfold primeMap; rw [RingHom.comp_assoc, hfb, hgb]
  · unfold primeMap; rw [RingHom.comp_assoc, hfc, ← RingHom.comp_assoc, hgc]
    apply RingHom.ext
    intro x
    change algebraMap P[W] F(W) (g.toRingHom (f.toRingHom x)) =
      algebraMap P[W] F(W) ((g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x)
    simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]

/-- Complete the p-factor of each chart over D_p. -/
@[expose] def prime : Chart ⥤ CommAlgCat.{0} Dp where
  obj D := by
    let := (j(D)).toAlgebra
    exact CommAlgCat.of Dp F(D)
  map {D E} f := by
    let := (j(D)).toAlgebra
    let := (j(E)).toAlgebra
    exact CommAlgCat.ofHom (show F(D) →ₐ[Dp] F(E) from
      { primeMap p f with commutes' := fun x =>
          RingHom.congr_fun (factorSubstitution_spec p D.setup E.setup
            D.equations.finite E.equations.finite f).2.1 x })
  map_id D := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    exact primeMap_id p D
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    exact primeMap_comp p f g

end Masullo.ADII.Scholze.ToricNerve
