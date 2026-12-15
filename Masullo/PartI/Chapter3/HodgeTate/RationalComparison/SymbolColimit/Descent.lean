module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit.Products
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.SymbolColimit.BaseChange

/-!
ADII v1, Theorem 10.5.1, pp. 37–38 (`thm:hab-rat`, lines 2938–2963, 3062–3084).
Complete, Theorem I.3.1.3.1, pp. 76–78 (`1:thm:hab-rat`, lines 5638–5675, 5754–5773).

How to supply the fixed-stage hypothesis. We transport a calculation
with the explicit chart representatives along the existing equivalence
`completedDescent` and the comparison of the two completed fibres.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.SymbolColimit

open CategoryTheory AlgebraicTopology HomologicalComplex PowerDescent
open _root_.Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

attribute [local instance] rootPrime
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "k[" m "]" => CyclotomicField m ℚ
local notation "L[" U "," ν "]" => (Masullo.System.limit (ToricPresentation.GνSystem U ν))
local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "F[" ν "," A "]" => (Masullo.ADII.Hab.stages (enlargedData ν) A)
local notation "G[" f "]" =>
  (Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℕ))
local notation "Alt[" m "]" => (alternatingCofaceMapComplex (ModuleCat V[m]))
local notation "D[" A "," W "," m "]" => (PowerDescent.chart V[m] A W (algebraMap S K (cycl m)))
local notation "e[" ν "," m "]" => PowerDescent.exponent ν m
local notation "B[" m "," A "]" => (k[m] ⊗[ℤ] (ObjectProperty.FullSubcategory.obj A : CommRingCat))
local notation "Forms[" m "," A "," n "]" => (⋀[B[m,A]]^n Ω[B[m,A]⁄k[m]])

variable (ν : Enlargement) (A : SmoothZ) (W : generatingSets A.obj) {m : ℕ} [NeZero m]

local notation "U[" n "]" => ToricPresentation.blocks (stage A W) n

section Local

/-- The same hypothesis on the completed stage specialized over the local
ring as in `PowerDescent.completedDescent`. -/
@[expose] def LocalCalculation (m : ℕ) [NeZero m] (n : ℕ) : Prop :=
  ∃ φ : Forms[m,A,n] ≃ₗ[k[m]] (localFibre ν A W m).homology n,
    ∀ j, ∃ u, Edges ν A W m n j u ∧ ∀ l : List (Fin W.val.card),
      Represents (localFibre ν A W m) n
        (localReduce ν A W m n (weightedProduct ν A W m n j u l))
        (φ (weightedForm A W m n j l))

private theorem inverse_apply {k : Type} [CommRing k]
    {X Y : CochainComplex (ModuleCat.{0} k) ℕ} (e : X ≅ Y) (n : ℕ) (x : X.X n) (y : Y.X n)
    (h : e.hom.f n x = y) : e.inv.f n y = x := by
  subst y
  exact ConcreteCategory.congr_hom
    (congrArg (fun f : X ⟶ X => f.f n) e.hom_inv_id) x

/-- The local calculation gives the required fixed-stage calculation
over Habiro with the same integral representatives. -/
theorem stageCalculation_of_local (hm : 1 < m) (n : ℕ) (h : LocalCalculation ν A W m n) :
    StageCalculation ν A W m n := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, he⟩ := completedFibreIso ν A W hm
  refine ⟨φ.trans (homologyMapIso e.symm n).toLinearEquiv, fun j => ?_⟩
  obtain ⟨u, hu, hr⟩ := hφ j
  refine ⟨u, hu, fun l => ?_⟩
  have hy := (hr l).map e.inv
  rw [inverse_apply e n _ _ (he n (weightedProduct ν A W m n j u l))] at hy
  exact hy

end Local

section Chart

/-- The specialized alternating complex of the chart downstairs, before
any substitution. -/
@[expose] def chartFibre (m : ℕ) [NeZero m] : CochainComplex (ModuleCat.{0} k[m]) ℕ :=
  G[NormalCone.residue m].obj (Alt[m].obj D[A,W,m].modules)

/-- The initial coordinate used to multiply a chart symbol. -/
@[expose] def initial (m : ℕ) [NeZero m] (n : ℕ) (i : Fin W.val.card) : D[A,W,m].ring n :=
  ⟨MvPolynomial.X (finProdFinEquiv ((0 : Fin (n+1)), i)), D[A,W,m].hasX n _⟩

/-- The chart product with a monomial factor on the first vertex. -/
@[expose] def chartProduct (m : ℕ) [NeZero m] (n : ℕ) (j : Fin (n+1) → Fin W.val.card)
    (l : List (Fin W.val.card)) : D[A,W,m].ring n :=
  (l.map (initial A W m n)).prod * chartSymbol A W m n j

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), pp. 77–78. A calculation
entirely on the specialized chart, independent of the enlargement.
This formulation has no scalar completion or colimit in it. -/
@[expose] def ChartCalculation (m : ℕ) [NeZero m] (n : ℕ) : Prop :=
  ∃ φ : Forms[m,A,n] ≃ₗ[k[m]] (chartFibre A W m).homology n,
    ∀ j l, Represents (chartFibre A W m) n
      ((1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] (chartProduct A W m n j l))
      (φ (weightedForm A W m n j l))

/-- A calculation over the coefficient ring on the chart only has to
identify the unweighted symbols. Multiplication by a label on cohomology
is required to be induced by the initial coordinate on representatives. -/
theorem chartCalculation_of_linear (m : ℕ) [NeZero m] (n : ℕ)
    [Module B[m,A] ((chartFibre A W m).homology n)]
    [IsScalarTower k[m] B[m,A] ((chartFibre A W m).homology n)]
    (φ : Forms[m,A,n] ≃ₗ[B[m,A]] (chartFibre A W m).homology n)
    (hφ : ∀ j, Represents (chartFibre A W m) n
      ((1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] (chartSymbol A W m n j))
      (φ (stageForm A W m n j)))
    (hact : ∀ (i : Fin W.val.card) (a : D[A,W,m].ring n) (y : (chartFibre A W m).homology n),
      Represents (chartFibre A W m) n ((1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] a) y →
      Represents (chartFibre A W m) n
        ((1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] (initial A W m n i * a))
        (TangentNerve.label k[m] A W i • y)) :
    ChartCalculation A W m n := by
  refine ⟨φ.restrictScalars k[m], fun j l => ?_⟩
  induction l with
  | nil =>
    rw [chartProduct, weightedForm, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      one_mul, one_smul]
    exact hφ j
  | cons i l ih =>
    rw [chartProduct, weightedForm, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      mul_assoc, mul_smul, LinearEquiv.restrictScalars_apply, map_smul]
    exact hact i _ _ ih

local notation "P[" hm "]" => (stagePullback ν A W hm (exponent_spec ν m))

private theorem pullback_initial (hm : 1 < m) (n : ℕ) (i : Fin W.val.card) :
    (P[hm].f n).hom (initial A W m n i) =
      (1 : V[m]) ⊗ₜ[S] (labelPower ν A W n e[ν,m] 0 i) := by
  let a := finProdFinEquiv ((0 : Fin (n+1)), i)
  let z := ofPν U[n] ν (MvPolynomial.X a ^ e[ν,m])
  have h : (((stageDescent ν A W hm (exponent_spec ν m)).hom.f n).hom (initial A W m n i)) =
      (1 : V[m]) ⊗ₜ[S] z := by
    apply localMap_injective U[n] ν m
    rw [stageDescent_hom, localMap_tmul, one_smul]
    change MvPolynomial.expand e[ν,m] (MvPolynomial.X a : MvPolynomial _ K) =
      realize _ (U[n].toCommon (algebraMap _ _ (MvPolynomial.X a ^ e[ν,m])))
    rw [U[n].toCommon.commutes, realize_poly, map_pow, MvPolynomial.map_X, MvPolynomial.expand_X]
  rw [stagePullback_f, h, completion_tmul]
  rfl

private theorem pullback_mul (hm : 1 < m) (n : ℕ) (x y : D[A,W,m].ring n) :
    (P[hm].f n).hom (x*y) = (show V[m] ⊗[S] L[U[n],ν] from (P[hm].f n).hom x) *
      (show V[m] ⊗[S] L[U[n],ν] from (P[hm].f n).hom y) := by
  let p := (completion ν U[n] m).comp (stagePower ν A W hm (exponent_spec ν m) n)
  have hp (a : D[A,W,m].ring n) : (P[hm].f n).hom a = p a := by
    rw [stagePullback_f, ← stagePower_apply]
    rfl
  rw [hp, hp, hp, map_mul]

/-- The known formula for a chart symbol extends to a monomial in the
initial coordinates by multiplicativity of the given cochain map. -/
theorem pullback_chartProduct (hm : 1 < m) (n : ℕ) (j : Fin (n+1) → Fin W.val.card)
    (u : Fin n → L[U[n],ν]) (hu : Edges ν A W m n j u) (l : List (Fin W.val.card)) :
    (P[hm].f n).hom (chartProduct A W m n j l) =
      (1 : V[m]) ⊗ₜ[S] (weightedProduct ν A W m n j u l) := by
  induction l with
  | nil =>
    rw [chartProduct, weightedProduct, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      one_mul, one_mul]
    exact stagePullback_symbol ν A W hm (exponent_spec ν m) n j u hu
  | cons i l ih =>
    have hx : chartProduct A W m n j (i :: l) =
        initial A W m n i * chartProduct A W m n j l := by
      rw [chartProduct, List.map_cons, List.prod_cons, mul_assoc]
      rfl
    rw [hx, pullback_mul, pullback_initial, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      weightedProduct, weightedProduct, List.map_cons, List.prod_cons, mul_assoc]

/-- Specializing the given cochain map at the primitive root. -/
def chartPullback (hm : 1 < m) : chartFibre A W m ⟶ localFibre ν A W m :=
  G[NormalCone.residue m].map P[hm]

/-- The existing completed descent equivalence gives a quasi-isomorphism
for the specified residue map, in both branches. -/
theorem quasiIso_chartPullback (hm : 1 < m) : QuasiIso (chartPullback ν A W hm) := by
  let _ := (evalZeta m).toAlgebra
  let _ := (NormalCone.residue m).toAlgebra
  have : IsScalarTower S V[m] k[m] := IsScalarTower.of_algebraMap_eq fun a =>
    (NormalCone.residue_algebraMap m a).symm
  have ht : algebraMap S k[m] (cycl m ^ 1) = 0 := by
    rw [pow_one, IsScalarTower.algebraMap_apply S V[m]]
    exact RingHom.mem_ker.mp (by
      rw [NormalCone.residue_ker]
      exact Ideal.mem_span_singleton_self _ :
      algebraMap S V[m] (cycl m) ∈ RingHom.ker (NormalCone.residue m))
  have hd := (completedDescent ν A W hm (exponent_spec ν m) le_rfl k[m] ht).quasiIso_hom
  rw [completedDescent_hom] at hd
  exact hd

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Transport the
chart calculation along the given power descent comparison. -/
theorem localCalculation_of_chart (hm : 1 < m) (n : ℕ) (h : ChartCalculation A W m n) :
    LocalCalculation ν A W m n := by
  obtain ⟨φ, hφ⟩ := h
  have := quasiIso_chartPullback ν A W hm
  let f := chartPullback ν A W hm
  refine ⟨φ.trans (asIso (homologyMap f n)).toLinearEquiv, fun j => ?_⟩
  choose u hu using fun i : Fin n => labelPower_difference ν A hm W n i.castSucc i.succ
    (j i.succ) (exponent_spec ν m)
  refine ⟨u, hu, fun l => ?_⟩
  have he : f.f n ((1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] (chartProduct A W m n j l)) =
      localReduce ν A W m n (weightedProduct ν A W m n j u l) :=
    congrArg (fun z : V[m] ⊗[S] L[U[n],ν] => (1 : k[m]) ⊗ₜ[V[m],NormalCone.residue m] z)
      (pullback_chartProduct ν A W hm n j u hu l)
  have hr := (hφ j l).map f
  rw [he] at hr
  exact hr

/-- The precise chart input suffices for the fixed-stage hypothesis
of the colimit comparison, with no naturality condition. -/
theorem stageCalculation_of_chart (hm : 1 < m) (n : ℕ) (h : ChartCalculation A W m n) :
    StageCalculation ν A W m n :=
  stageCalculation_of_local ν A W hm n (localCalculation_of_chart ν A W hm n h)

end Chart

end Masullo.ADII.Hab.SymbolColimit
