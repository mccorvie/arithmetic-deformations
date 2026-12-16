module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Prime

/-! Complete I.3.5.3.1, p. 102. The complete period envelopes of
the actual toric blocks form a cosimplicial A_inf-algebra. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory PeriodEnvelope TauCeti TauCeti.DeltaRing
open scoped TensorProduct
attribute [local instance] periodDeltaRing

local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
variable (p : Nat.Primes)
local instance factPeriod : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "j(" D ")" => factorBase p (Chart.setup D)
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "uε" => WittVector.teichmuller p.val ε
local notation "μ" => mu p.val C ε
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "δβ(" e ")" => periodPadicBase_isDeltaMap p.val C ε e

local notation "D₁(" e "," D ")" =>
  AdicCompletion (tensorIdeal Dp p.val ξ(e) F(D)) (Ainf ⊗[Dp] F(D))
local notation "l(" e "," D ")" => PeriodEnvelope.left Dp p.val ξ(e) F(D)
local notation "r(" e "," D ")" => PeriodEnvelope.right Dp p.val ξ(e) F(D)

/-- The period envelope as an algebra over A_inf. -/
@[expose] def periodObj (hε : IsRootSystem p.val C ε) (D : Chart) : CommAlgCat.{0} Ainf := by
  let := (β(hε)).toAlgebra
  let := (j(D)).toAlgebra
  exact CommAlgCat.of Ainf D₁(hε,D)

/-- The actual q-PD substitution, linear over the period base. -/
@[expose] def periodMap (hε : IsRootSystem p.val C ε) {D E : Chart} (f : D ⟶ E) :
    periodObj p C ε hε D ⟶ periodObj p C ε hε E := by
  let := (β(hε)).toAlgebra
  let := (j(D)).toAlgebra
  let := (j(E)).toAlgebra
  exact CommAlgCat.ofHom (show D₁(hε,D) →ₐ[Ainf] D₁(hε,E) from
    { PeriodEnvelope.substitution p C ε D.setup E.setup hε D.equations.finite E.equations.finite f
      with commutes' := fun x => RingHom.congr_fun
                (substitution_baseChange p C ε D.setup E.setup hε D.equations.finite E.equations.finite f).1 x })

/-- Functoriality for all labelled substitutions of regular stages. -/
@[expose] def period (hε : IsRootSystem p.val C ε) : Chart ⥤ CommAlgCat.{0} Ainf where
  obj := periodObj p C ε hε
  map := periodMap p C ε hε
  map_id D := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    exact (substitution_id p C ε D.setup hε D.equations.finite)
  map_comp {D E W} f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.toRingHom_injective
    exact (substitution_comp p C ε D.setup E.setup W.setup hε D.equations.finite
      E.equations.finite W.equations.finite g f)

/-- All substitutions, including the simplicial operations, are the
completed extensions of the original p-factor maps on pure tensors. -/
theorem period_tmul (hε : IsRootSystem p.val C ε) {D E : Chart} (f : D ⟶ E)
    (x : Ainf) (y : F(D)) :
    letI := (β(hε)).toAlgebra
    letI := (j(D)).toAlgebra
    letI := (j(E)).toAlgebra
    ((period p C ε hε).map f).hom
        (algebraMap (Ainf ⊗[Dp] F(D)) D₁(hε,D) (x ⊗ₜ[Dp] y)) =
      algebraMap (Ainf ⊗[Dp] F(E)) D₁(hε,E) (x ⊗ₜ[Dp] primeMap p f y) :=
  substitution_tmul p C ε D.setup E.setup hε D.equations.finite E.equations.finite f x y

end Masullo.ADII.Scholze.ToricNerve
