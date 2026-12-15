module

public import Masullo.AppendixA.AffineDiagram.MixedModule
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Imports

/-! Complete, Appendix A.

ADI v1, §4.1.2, pp. 43–44 (proof of Proposition 4.1.10, displays (4.1.21)–(4.1.26)) and
§4.2.2, p. 53 (Lemma 4.2.19, `lem:affcomp-mixed`, displays (4.2.38)–(4.2.40), TeX lines
3413–3493), continued from `Sec4o`: the Jackson operators on the mixed module (twisted product rule
on the localized balanced tensor), the complex `J^N_{p,m} = J^•(N/hᵐN)`, the maps of complexes
induced by `a : M → N` and `b : E → N`, the divided Newton coefficients (4.1.25), the Newton
homotopy of (4.1.26), and Lemma 4.2.19 (`mixed`).

See the header of `Sec4o` for the two whole-file deviations (rectangular levels; the Newton
homotopy exposed through its structural property `IsNewton`). -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### The complex `J^N_{p,m}` and the maps `a`, `b` of (4.1.21) -/

section Complex

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

open scoped Classical in
/-- Paper: Complete Proposition A.4.1.11, p. 510 ("in a shared direction use `∇(v ⊗ w) = ∇v ⊗ αw + v ⊗ ∇w`;
in a private direction use the operator on that factor"), with the twisted product rule for
localized coefficients `∇(z/sʲ) = ∇z/α(s)ʲ − ∇(sʲ)z/(sʲα(s)ʲ)`. The Jackson operator `∇_i` of the
mixed ambient direction `i` on `N_a` is the unique additive map with
`α(s)ʲ sʲ ∇(c (z ⊗ w)/sʲ) = sʲ ∇(c (z ⊗ w)) − ∇(sʲ) c (z ⊗ w)`, where on algebraic tensors
`∇(c (z ⊗ w)) = ∇c · α(z ⊗ w) + c ∇(z ⊗ w)`, `α = 1 + h xᵢ ∇ᵢ` and
`∇(z ⊗ w) = ∇z ⊗ αw + z ⊗ ∇w` (the factor operator is `0` in a direction the factor lacks). -/
theorem exists_levelOp (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    ∃! D : mixLevel Ch f hy p m U s a →+ mixLevel Ch f hy p m U s a,
      ∀ (c : Pmix Ch f hy p U) (z : U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)) (w : (envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m) (j : ℕ),
        let xi : Pmix Ch f hy p U := algebraMap S (Pmix Ch f hy p U) h *
          (show Pmix Ch f hy p U from MvPolynomial.X i)
        let mOp : (U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)) →+ (U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule)) :=
          if hi : ∃ j', mixDir Ch f hy U j' = i then mQuotOp Ch p m U a hi.choose else 0
        let eOp : ((envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m) →+ ((envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m) :=
          if hi : (i : ℕ) < vars Ch (ofHom f) hy then eQuotOp Ch f hy p m a ⟨i, hi⟩ else 0
        let t : mixT Ch f hy p m U a :=
          ((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] z) ⊗ₜ[Pmix Ch f hy p U]
            ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] w)
        let dt : mixT Ch f hy p m U a :=
          ((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] mOp z) ⊗ₜ[Pmix Ch f hy p U]
              ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] w) +
            xi • (((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] mOp z) ⊗ₜ[Pmix Ch f hy p U]
              ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] eOp w)) +
            ((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] z) ⊗ₜ[Pmix Ch f hy p U]
              ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] eOp w)
        let nab : Pmix Ch f hy p U → Pmix Ch f hy p U := fun b ↦ polyJackson p i b
        let sc : Pmix Ch f hy p U := scaling p i s
        (sc ^ j * s ^ j) • D (LocalizedModule.mk (c • t) ⟨s ^ j, j, rfl⟩) =
          LocalizedModule.mk (s ^ j • (nab c • (t + xi • dt) + c • dt) - nab (s ^ j) • c • t) 1 := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510. The Jackson operator `∇_i` on `N_a`. -/
def levelOp (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    mixLevel Ch f hy p m U s a →+ mixLevel Ch f hy p m U s a :=
  (exists_levelOp Ch f hy p m U s a i).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510 ("compatible with the maps in `n`"). The operators on the
levels assemble into an `S`-linear operator `∇_i` on `N/hᵐN`. -/
theorem exists_nabla (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    ∃! D : nLim Ch f hy p m U s →ₗ[S] nLim Ch f hy p m U s,
      ∀ x a, nLimProj Ch f hy p m U s a (D x) = levelOp Ch f hy p m U s a i (nLimProj Ch f hy p m U s a x) := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510. `∇_i` on `N/hᵐN`. -/
def nabla (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (i : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    nLim Ch f hy p m U s →ₗ[S] nLim Ch f hy p m U s :=
  (exists_nabla Ch f hy p m U s i).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510. The operators `∇_i` on `N/hᵐN` commute. -/
theorem nabla_commute (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (i j : Fin (vars Ch (ofHom f) hy + U.data.arity)) :
    Function.Commute (nabla Ch f hy p m U s i) (nabla Ch f hy p m U s j) := by
  sorry

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.38). `J^N_{p,m} = J^•(N/hᵐN)`, the Aomoto–Jackson
complex of the mixed module in all directions of the mixed ambient, over `S`. -/
@[expose] def mixedComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : CochainComplex (ModuleCat.{0} S) ℕ :=
  ADII.jacksonComplex (nabla Ch f hy p m U s) (nabla_commute Ch f hy p m U s)

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.38). `J^N_{p,m}` as a complex of `S_m`-modules. -/
@[expose] def mixedN (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : CochainComplex (ModuleCat.{0} (Sm m)) ℕ :=
  (toSmC m).obj (mixedComplex Ch f hy p m U s)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). The coefficient map `a : M → N`,
`z ↦ z ⊗ 1`, at precision `hᵐ`. -/
theorem exists_aCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : U.data.completedModule →ₗ[S] nLim Ch f hy p m U s, ∀ z a,
      nLimProj Ch f hy p m U s a (φ z) = LocalizedModule.mk
        (((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] (Submodule.Quotient.mk z : U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule))) ⊗ₜ[Pmix Ch f hy p U]
          ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] (1 : (envelopeAlg p (idealAt Ch p (ofHom f) hy)) ⧸ rectIdeal p (envelopeAlg p (idealAt Ch p (ofHom f) hy)) a m))) 1 := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). `a : M → N` on coefficients. -/
def aCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : U.data.completedModule →ₗ[S] nLim Ch f hy p m U s :=
  (exists_aCoeff Ch f hy p m U s).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). The coefficient map `b : E → N`,
`z' ↦ 1 ⊗ z'`, at precision `hᵐ` (`1` the constant coefficient of `M`). -/
theorem exists_bCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : envelopeHPrec p (idealAt Ch p (ofHom f) hy) m →ₗ[S] nLim Ch f hy p m U s, ∀ z a,
      nLimProj Ch f hy p m U s a (φ z) = LocalizedModule.mk
        (((1 : Pmix Ch f hy p U) ⊗ₜ[P[U.vars]] (Submodule.Quotient.mk (U.coeff 1) : U.data.completedModule ⧸ (rectIdeal p P[U.vars] a m) • (⊤ : Submodule P[U.vars] U.data.completedModule))) ⊗ₜ[Pmix Ch f hy p U]
          ((1 : Pmix Ch f hy p U) ⊗ₜ[(MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))] z.val a)) 1 := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.21). `b : E → N` on coefficients. -/
def bCoeff (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : envelopeHPrec p (idealAt Ch p (ofHom f) hy) m →ₗ[S] nLim Ch f hy p m U s :=
  (exists_bCoeff Ch f hy p m U s).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510 ("the two resulting maps of Aomoto–Jackson complexes").
The map `J^•(a) : K^M → J^N` induced by `a`: the variable `xⱼ` of `U` goes to the direction
`mixDir j`, so the coefficient of `dx_I` lands on the increasing reordering `K` of `mixDir ∘ I`,
with the sign of the reordering. -/
theorem exists_aComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : U.complex ⟶ mixedComplex Ch f hy p m U s,
      (∀ (r : ℕ) (x : U.complex.X r) (I : Fin r ↪o Fin U.vars)
          (K : Fin r ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)) (π : Equiv.Perm (Fin r)),
          (∀ t, K (π t) = mixDir Ch f hy U (I t)) →
            φ.f r x K = (Equiv.Perm.sign π : ℤ) • aCoeff Ch f hy p m U s (x I)) ∧
      ∀ (r : ℕ) (x : U.complex.X r) (K : Fin r ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)),
        (∃ t, K t ∉ Set.range (mixDir Ch f hy U)) → φ.f r x K = 0 := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510. `J^•(a) : K^M → J^N`. -/
def aComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : U.complex ⟶ mixedComplex Ch f hy p m U s :=
  (exists_aComplex Ch f hy p m U s).exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510. The map `J^•(b) : J_{p,m}(P_(f), I_(f)) → J^N` induced
by `b`: the variables of `P_(f)` are the first directions of the mixed ambient. -/
theorem exists_bComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) :
    ∃! φ : primeComplex Ch p m (ofHom f) hy ⟶ mixedComplex Ch f hy p m U s,
      (∀ (r : ℕ) (x : (primeComplex Ch p m (ofHom f) hy).X r) (J : Fin r ↪o Fin (vars Ch (ofHom f) hy)),
          φ.f r x (J.trans (Fin.castAddOrderEmb U.data.arity)) = bCoeff Ch f hy p m U s (x J)) ∧
      ∀ (r : ℕ) (x : (primeComplex Ch p m (ofHom f) hy).X r)
        (K : Fin r ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)),
        (∃ t, vars Ch (ofHom f) hy ≤ (K t : ℕ)) → φ.f r x K = 0 := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510. `J^•(b)`. -/
def bComplex (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : primeComplex Ch p m (ofHom f) hy ⟶ mixedComplex Ch f hy p m U s :=
  (exists_bComplex Ch f hy p m U s).exists.choose

/-- Paper: Complete Lemma A.4.2.21, p. 523. `J^N_{p,m}` is `p`-adically complete (a limit over `pᵃ`), so its
`p`-completion map is an isomorphism. -/
theorem isIso_pUnitC_mixedN (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : IsIso (pUnitC m p (mixedN Ch f hy p m U s)) := by
  sorry

/-- Paper: Complete Lemma A.4.2.21, p. 523, displays (A.4.2.38). The map `J^M_{p,m} → J^N_{p,m}` induced by
`a`, on the `p`-completion `J^M_{p,m} = lim_a K^M_m/pᵃ` of the termwise model `K^M_m`. -/
def mixA (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj ((toSmC m).obj U.complex) ⟶
    mixedN Ch f hy p m U s :=
  ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map ((toSmC m).map (aComplex Ch f hy p m U s)) ≫
    @inv _ _ _ _ (pUnitC m p (mixedN Ch f hy p m U s)) (isIso_pUnitC_mixedN Ch f hy p m U s)

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.38). The map `J^E_{p,m} → J^N_{p,m}` induced by `b`. -/
@[expose] def mixB (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) : (toSmC m).obj (primeComplex Ch p m (ofHom f) hy) ⟶ mixedN Ch f hy p m U s :=
  (toSmC m).map (bComplex Ch f hy p m U s)

end Complex

/-! ### Displays (4.1.25)–(4.1.26): divided Newton coefficients and the Newton homotopy -/

section Newton

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

/-- Paper: Complete Proposition A.4.1.11, p. 510. The copy `xᶜ` of the `c`th source coordinate in the chosen
factor (its image under the parameter lift `l` in `U`), as a direction of the mixed ambient. -/
@[expose] def xDir (hy : SpecialNonempty Y) (T : FramedPresentation (Ch.chart X))
    (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f)) (c : Fin (Ch.dim X)) : Fin (vars Ch (ofHom f) hy + U.data.arity) :=
  mixDir Ch f hy U (l.vars (T.coord c))

/-- Paper: Complete Proposition A.4.1.11, p. 510. The copy `yᶜ` of the `c`th source coordinate in the
primewise factor, as a direction of the mixed ambient. -/
@[expose] def yDir (hy : SpecialNonempty Y) (U : FramedPresentation (Ch.chart Y)) (c : Fin (Ch.dim X)) : Fin (vars Ch (ofHom f) hy + U.data.arity) :=
  Fin.castAdd _ (srcVar Ch f hy c)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25). The divided coefficients
`(yⁿ − xⁿ)/[n]_q · 1_N` and `W_n = ∏_{j<n}(y − qʲx)/[n]_q · 1_N` exist in `N/hᵐN` (and are unique,
`[n]_q` acting injectively by flatness), for every source coordinate pair and `n ≥ 1`; `1_N` is the
tensor of the two constant coefficients. -/
theorem exists_newton (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) (n : ℕ+) :
    let x : Pmix Ch f hy p U := show Pmix Ch f hy p U from MvPolynomial.X (xDir Ch f hy T U l c)
    let y : Pmix Ch f hy p U := show Pmix Ch f hy p U from MvPolynomial.X (yDir Ch f hy U c)
    let one := bCoeff Ch f hy p m U s 1
    (∃! u : nLim Ch f hy p m U s, qInt n • u = (y ^ (n : ℕ) - x ^ (n : ℕ)) • one) ∧
    (∃! w : nLim Ch f hy p m U s, qInt n • w =
      (∏ j ∈ Finset.range n, (y - algebraMap S (Pmix Ch f hy p U) (Polynomial.X ^ j) * x)) • one) := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25). `(yⁿ − xⁿ)/[n]_q · 1_N`. -/
def newtonU (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) (n : ℕ+) : nLim Ch f hy p m U s :=
  (exists_newton Ch f hy p m T U l s hs c n).1.exists.choose

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.25). `W_n = ∏_{j<n}(y − qʲx)/[n]_q · 1_N`. -/
def newtonW (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) (n : ℕ+) : nLim Ch f hy p m U s :=
  (exists_newton Ch f hy p m T U l s hs c n).2.exists.choose

/-- Paper: Complete Lemma A.4.2.21, p. 523, display (A.4.2.40). The closed submodule of `N/hᵐN` generated by the
divided Newton coefficients of the pair `c` (closure for the limit topology: membership at every
level `a`; the ordinary completion of the mixed ambient acts at each level through a polynomial). -/
@[expose] def newtonSub (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    (c : Fin (Ch.dim X)) : Submodule (Pmix Ch f hy p U) (nLim Ch f hy p m U s) :=
  ⨅ a : ℕ, ((Submodule.span (Pmix Ch f hy p U)
      (Set.range (newtonU Ch f hy p m T U l s hs c) ∪ Set.range (newtonW Ch f hy p m T U l s hs c))).map
        (nLimProj Ch f hy p m U s a)).comap (nLimProj Ch f hy p m U s a)

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.26), with the proof of Lemma 4.2.19, p. 53.
A homotopy `H` between two maps `L_m(R₁, g₁) → J^N_{p,m}` has Newton form: at this precision
it is a sum over the source coordinate pairs `(x_c, y_c)` of
pieces whose outputs contain neither `dx_c` nor `dy_c` and whose coefficients lie in the closed
submodule generated by the divided Newton coefficients of that pair. -/
@[expose] def IsNewton (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s)
    {φ ψ : lComplex m (Ch.chart X) ⟶ mixedN Ch f hy p m U s} (H : Homotopy φ ψ) :
    Prop :=
  ∃ G : Fin (Ch.dim X) → ∀ i j, (Ch.chart X).complex.X i ⟶ (mixedComplex Ch f hy p m U s).X j,
    (∀ i j, H.hom i j = (ModuleCat.extendScalars.{0, 0, 0} (algebraMap S (Sm m))).map (∑ c, G c i j)) ∧
    ∀ c i j (x : (Ch.chart X).complex.X i) (K : Fin j ↪o Fin (vars Ch (ofHom f) hy + U.data.arity)),
      (G c i j x) K ∈ newtonSub Ch f hy p m T U l s hs c ∧
      ((∃ t, K t = xDir Ch f hy T U l c ∨ K t = yDir Ch f hy U c) → (G c i j x) K = 0)

/-- Paper: Complete Proposition A.4.2.22, p. 524. Reduce both sides of the localized tensor
modulo the next smaller power of h at fixed p-precision. -/
@[expose] def mixLevelReduce (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U) (a : ℕ) :
    mixLevel Ch f hy p (m+1) U s a →ₗ[Pmix Ch f hy p U] mixLevel Ch f hy p m U s a :=
  let u : mixM Ch f hy p (m+1) U a →ₗ[Pmix Ch f hy p U] mixM Ch f hy p m U a :=
    LinearMap.baseChange (Pmix Ch f hy p U) (Submodule.factor
      (Submodule.smul_mono_left (rectIdeal_anti p P[U.vars] (le_refl a) (Nat.le_succ m))))
  let v : mixE Ch f hy p (m+1) U a →ₗ[Pmix Ch f hy p U] mixE Ch f hy p m U a :=
    LinearMap.baseChange (Pmix Ch f hy p U)
      (Ideal.Quotient.factorₐ (MvPolynomial (Fin (vars Ch (ofHom f) hy)) (Sp p))
        (rectIdeal_anti p (envelopeAlg p (idealAt Ch p (ofHom f) hy))
          (le_refl a) (Nat.le_succ m))).toLinearMap
  (LocalizedModule.map (Submonoid.powers s) (TensorProduct.map u v)).restrictScalars (Pmix Ch f hy p U)

/-- Paper: Complete Proposition A.4.1.11, p. 510, and Proposition 4.2.20, p. 54. Choose the
reductions of one Newton homotopy, compatible at every rectangular level. -/
theorem exists_newtonTower (hy : SpecialNonempty Y) (p : Nat.Primes)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hs : IsDiagonalLift Ch f hy p U s) :
    ∃ H : ∀ m : ℕ, Homotopy ((toSmC m).map (jM1 T U l) ≫ pUnitC m p ((toSmC m).obj U.complex) ≫
        mixA Ch f hy p m U s)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫
          mixB Ch f hy p m U s),
      (∀ m, IsNewton Ch f hy p m T U l s hs (H m)) ∧
      ∃ G : ∀ m i j, (Ch.chart X).complex.X i ⟶ (mixedComplex Ch f hy p m U s).X j,
        (∀ m i j, (H m).hom i j =
          (ModuleCat.extendScalars.{0,0,0} (algebraMap S (Sm m))).map (G m i j)) ∧
        ∀ m a i j x I, mixLevelReduce Ch f hy p m U s a
          (nLimProj Ch f hy p (m+1) U s a (G (m+1) i j x I)) =
          nLimProj Ch f hy p m U s a (G m i j x I) := by sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.26) (`a j^M_1 ≃ b j^E_1`). For a lift `s` of the
diagonal idempotent and `m ≥ 1`, the two source sections into `J^N_{p,m}` (through the chosen
factor and through the arithmetic graph) are homotopic by a homotopy of Newton form (the
permutation homotopy of Proposition 3.4.14 exchanging the copies `x_c, y_c`, whose Newton
expansion converges by the estimate on `W_n`). -/
theorem exists_newtonHomotopy (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U)
    (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s) :
    ∃ H : Homotopy ((toSmC m).map (jM1 T U l) ≫ pUnitC m p ((toSmC m).obj U.complex) ≫
        mixA Ch f hy p m U s)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫
          mixB Ch f hy p m U s),
      IsNewton Ch f hy p m T U l s hs H := by
  sorry

/-- Paper: Complete Proposition A.4.1.11, p. 510, display (A.4.1.26). The Newton homotopy `a j^M_1 ≃ b j^E_1`. -/
@[expose] def newtonHomotopy (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U)
    (_hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s) :
    Homotopy ((toSmC m).map (jM1 T U l) ≫ pUnitC m p ((toSmC m).obj U.complex) ≫
        mixA Ch f hy p m U s)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫
          mixB Ch f hy p m U s) :=
  (exists_newtonTower Ch f hy p T U l s hs).choose m

/-- Paper: Complete Lemma A.4.2.21, p. 523. The chosen homotopy has Newton form. -/
theorem newtonHomotopy_spec (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : Pmix Ch f hy p U) (hm : 1 ≤ m) (hs : IsDiagonalLift Ch f hy p U s) :
    IsNewton Ch f hy p m T U l s hs (newtonHomotopy Ch f hy p m T U l s hm hs) :=
  (exists_newtonTower Ch f hy p T U l s hs).choose_spec.1 m

end Newton

/-! ### Lemma 4.2.19 -/

section Mixed

variable (Ch : Choices) {X Y : AffObj} (f : X ⟶ Y)

open scoped Classical ChangeOfRings in
/-- Paper: Complete Lemma A.4.2.21, p. 523. Ordinary evaluation on the whole mixed polynomial ambient.
Apply inverse Taylor to the coefficient, then evaluate both blocks on the last algebra. -/
@[expose] def IsMixedEval (hy : SpecialNonempty Y) (p : Nat.Primes) (m : ℕ)
    (U : FramedPresentation (Ch.chart Y)) (s : Pmix Ch f hy p U)
    (e : mixedN Ch f hy p m U s ⟶ (ratCC m).obj ((dpFunctor m p).obj Y)) : Prop :=
  let n := vars Ch (ofHom f) hy + U.data.arity
  let g := Graph.identityChart n
  let ε : P[n] →ₐ[S] Y.ring := MvPolynomial.aeval
    (Fin.append (fun j ↦ aug Ch (ofHom f) hy (MvPolynomial.X j))
      (fun i ↦ U.data.ε (MvPolynomial.X (U.auxiliary i).val)))
  ∀ (r : ℕ) (I : Fin r ↪o Fin n) (b : P[n]),
    let c : Pmix Ch f hy p U := toSp p n b
    let x : (mixedComplex Ch f hy p m U s).X r :=
      fun J ↦ if J = I then c • bCoeff Ch f hy p m U s 1 else 0
    let y : g.complex.X r := fun J ↦ if J = I then algebraMap P[n] _ b else 0
    e.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x) =
      (taylorEvalQ m g ≫ (ratCC m).map
        (dMap m ε ≫ pUnitC m p (dComplex m Y.ring))).f r
          ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] y)

/-- Paper: Complete Lemma A.4.2.21, p. 523, displays (A.4.2.38)–(A.4.2.40). The conclusion of Lemma 4.2.19 for
the mixed data `(N, a, b, H)` at every prime and an integral representative `eM` of `m!ᵏ e^M_m`:
there are cochain evaluations `e_p : J^N_{p,m} → D_{p,m}(R₂)[1/p]` assembling into
`e^N_m : ∏_p J^N_{p,m} → W_m(R₂)` (4.2.39), through which the ordinary evaluations of `J^M_{p,m}`
(via `a`) and of `J^E_{p,m}` (via `b`) factor, which annihilate the specified homotopy `H`, and which
have no denominator for `p > m` and a bounded power of `p` as denominator for `p ≤ m`. -/
@[expose] def MixedConclusion (hy : SpecialNonempty Y) (m : ℕ) (M : CochainComplex (ModuleCat.{0} (Sm m)) ℕ) (k : ℕ)
    (eM : M ⟶ (dFunctor m).obj Y)
    (N : Nat.Primes → CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (ordinary : ∀ p, (N p ⟶ (ratCC m).obj ((dpFunctor m p).obj Y)) → Prop)
    (a : ∀ p, ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj M ⟶ N p)
    (b : ∀ p, (toSmC m).obj (primeComplex Ch p m (ofHom f) hy) ⟶ N p)
    (j : lComplex m (Ch.chart X) ⟶ M)
    (H : ∀ p, Homotopy (j ≫ pUnitC m p M ≫ a p)
      (lastObjectToSource m Ch (singleton X) (specialNonempty_of_hom f hy) ≫
        biprod.snd ≫ Pi.π _ p ≫ (toSmC m).map (faceHPrecStr Ch p m (sourceFace f) hy) ≫ b p)) : Prop :=
  ∃ (e : ∀ p, N p ⟶ (ratCC m).obj ((dpFunctor m p).obj Y))
    (E : ∏ᶜ N ⟶ wComplex m Y),
    (E ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj Y) = Limits.Pi.map e) ∧
    ∀ p, ordinary p (e p) ∧ ((m.factorial ^ k : ℕ) : ℤ) • (a p ≫ e p) =
          ((pCompletion m p).mapHomologicalComplex (.up ℕ)).map eM ≫ ratUnitC m _ ∧
      b p ≫ e p = evalSm m Ch p (ofHom f) hy ∧
      (∀ i j, (H p).hom i j ≫ (e p).f j = 0) ∧
      ∃ (n : ℕ) (u : N p ⟶ (dpFunctor m p).obj Y),
        (m < p.val → n = 0) ∧ (((p.val ^ n : ℕ) : ℤ) • e p = u ≫ ratUnitC m _)

/-- Paper: Complete Lemma A.4.2.21, p. 523, `lem:affcomp-mixed`, displays (A.4.2.38)–(A.4.2.40). For `m ≥ 1`,
framed presentations `T`, `U` of the chosen charts with a parameter lift `l` of `f`, diagonal
lifts `s_p` at every prime, the prescribed evaluation `e^M_m` of Lemma 4.2.18 and an integral
representative `eM` of `m!ᵏ e^M_m`, the mixed data of Proposition 4.1.10 — `N_p = J^N_{p,m}`, the
maps induced by `a` and `b`, and the Newton homotopy — satisfy the conclusion of Lemma 4.2.19. -/
theorem mixed (hy : SpecialNonempty Y) (m : ℕ) (hm : 1 ≤ m) (T : FramedPresentation (Ch.chart X))
    (U : FramedPresentation (Ch.chart Y))
    (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
    (s : ∀ p, Pmix Ch f hy p U) (hs : ∀ p, IsDiagonalLift Ch f hy p U (s p))
    (e : (locCC m).obj ((toSmC m).obj U.complex) ⟶ (locCC m).obj (dComplex m Y.ring))
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U e)
    (he₁ : (locCC m).map ((toSmC m).map (jM1 T U l)) ≫ e =
      taylorEvalLoc m (Ch.chart X) ≫ (locCC m).map (dMap m (toAlg f)))
    (he₂ : (locCC m).map ((toSmC m).map U.j) ≫ e = taylorEvalLoc m (Ch.chart Y))
    (k : ℕ) (eM : (toSmC m).obj U.complex ⟶ (dFunctor m).obj Y)
    (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e) :
    MixedConclusion Ch f hy m ((toSmC m).obj U.complex) k eM
      (fun p ↦ mixedN Ch f hy p m U (s p)) (fun p ↦ IsMixedEval Ch f hy p m U (s p))
      (fun p ↦ mixA Ch f hy p m U (s p))
      (fun p ↦ mixB Ch f hy p m U (s p)) ((toSmC m).map (jM1 T U l))
      (fun p ↦ newtonHomotopy Ch f hy p m T U l (s p) hm (hs p)) := by
  sorry

/-- Paper: Complete Lemma A.4.2.21, p. 523, and Proposition 4.1.10, pp. 43–44. Joint non-vacuity of the mixed
data on a graph with a genuine chosen equation, at `p = m = 2` (where the denominator `[2]_q = 2 + h`
of (4.2.40) is not a unit): choices, a map `f` with nonempty target special fibre, presentations
with a parameter lift and at least one chosen equation in `U`, and diagonal lifts at every prime
exist, and the maps `a`, `b` at `p = 2`, the complex `J^N_{2,2}` and the divided coefficient
`(y² − x²)/[2]_q · 1_N` of some source coordinate pair are nonzero. -/
theorem mixed_witness :
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    ∃ (Ch : Choices) (X Y : AffObj) (f : X ⟶ Y) (hy : SpecialNonempty Y)
      (T : FramedPresentation (Ch.chart X)) (U : FramedPresentation (Ch.chart Y))
      (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation (toAlg f))
      (s : ∀ p, Pmix Ch f hy p U) (hs : ∀ p, IsDiagonalLift Ch f hy p U (s p)) (c : Fin (Ch.dim X)),
      0 < U.data.arity ∧ ¬ IsZero (mixedN Ch f hy p 2 U (s p)) ∧
      mixA Ch f hy p 2 U (s p) ≠ 0 ∧ mixB Ch f hy p 2 U (s p) ≠ 0 ∧
      newtonU Ch f hy p 2 T U l (s p) (hs p) c 2 ≠ 0 ∧
      newtonW Ch f hy p 2 T U l (s p) (hs p) c 1 ≠ 0 ∧
      (newtonHomotopy Ch f hy p 2 T U l (s p) (by decide) (hs p)).hom 1 0 ≠ 0 ∧
      ∃ (e : (locCC 2).obj ((toSmC 2).obj U.complex) ⟶ (locCC 2).obj (dComplex 2 Y.ring))
        (k : ℕ) (eM : (toSmC 2).obj U.complex ⟶ (dFunctor 2).obj Y),
        e ≠ 0 ∧ isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) 2 U e ∧
        (locCC 2).map ((toSmC 2).map (jM1 T U l)) ≫ e =
          taylorEvalLoc 2 (Ch.chart X) ≫ (locCC 2).map (dMap 2 (toAlg f)) ∧
        (locCC 2).map ((toSmC 2).map U.j) ≫ e = taylorEvalLoc 2 (Ch.chart Y) ∧
        (locCC 2).map eM = ((Nat.factorial 2 ^ k : ℕ) : ℤ) • e ∧
        (∀ r, IsNewton Ch f hy r 2 T U l (s r) (hs r)
          (newtonHomotopy Ch f hy r 2 T U l (s r) (by decide) (hs r))) ∧
        MixedConclusion Ch f hy 2 ((toSmC 2).obj U.complex) k eM
          (fun r ↦ mixedN Ch f hy r 2 U (s r)) (fun r ↦ IsMixedEval Ch f hy r 2 U (s r))
          (fun r ↦ mixA Ch f hy r 2 U (s r)) (fun r ↦ mixB Ch f hy r 2 U (s r))
          ((toSmC 2).map (jM1 T U l))
          (fun r ↦ newtonHomotopy Ch f hy r 2 T U l (s r) (by decide) (hs r)) := by
  sorry

end Mixed

end Masullo.ADI.AffineDiagram
